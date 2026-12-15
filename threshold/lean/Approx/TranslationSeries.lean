import Threshold.WaveStatement
import Approx.TranslationExactWeights
import Approx.TranslationTable

/-!
# From rational combinations to signed integer quotients

Each expression is realized with a common positive denominator and at
most one nonzero term per occurrence of a basic difference. An additional
integer multiplier is available for combining independently cleared lists.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup Threshold

variable {N k k' : ℕ} {F G : ℕ → ℚ} {xs ys : List Term}

def produces (N k : ℕ) (F : ℕ → ℚ) : Prop :=
  ∃ U : ℕ, 0 < U ∧ ∀ z : ℤ, ∃ xs : List Term,
    xs.length ≤ k ∧ allowed N xs ∧ integral N xs ∧
    ∀ t, wave N t xs = (N : ℚ)^2*U*z*F t

theorem wave_append (N t : ℕ) (xs ys : List Term) :
    wave N t (xs++ys) = wave N t xs+wave N t ys := by
  simp only [wave,List.map_append,List.sum_append,add_div]

theorem list_allowed (hx : allowed N xs) (hy : allowed N ys) : allowed N (xs++ys) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hx p) (hy p)

theorem list_integral (hx : integral N xs) (hy : integral N ys) : integral N (xs++ys) := by
  intro t ht
  obtain ⟨a,ha⟩ := hx t ht
  obtain ⟨b,hb⟩ := hy t ht
  exact ⟨a+b,by rw [wave_append,ha,hb,Int.cast_add]⟩

theorem produces.zero (N : ℕ) : produces N 0 (fun _ => 0) := by
  refine ⟨1,by decide,fun _ => ⟨[],by simp,by simp [allowed],?_,by simp [wave]⟩⟩
  exact fun _ _ => ⟨0,by simp [wave]⟩

theorem produces.change (h : produces N k F) (he : ∀ t, F t=G t) : produces N k G := by
  rw [← funext he]
  exact h

theorem produces.add (h : produces N k F) (h' : produces N k' G) :
    produces N (k+k') (fun t => F t+G t) := by
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨V,hv,hg⟩ := h'
  refine ⟨U*V,Nat.mul_pos hu hv,fun z => ?_⟩
  obtain ⟨x,hx,hax,hix,hex⟩ := hf (V*z)
  obtain ⟨y,hy,hay,hiy,hey⟩ := hg (U*z)
  refine ⟨x++y,by rw [List.length_append]; exact Nat.add_le_add hx hy,
    list_allowed hax hay,list_integral hix hiy,?_⟩
  intro t
  rw [wave_append,hex,hey,Nat.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  ring

theorem produces.scale (c : ℚ) (h : produces N k F) :
    produces N k (fun t => c*F t) := by
  obtain ⟨U,hu,hf⟩ := h
  refine ⟨U*c.den,Nat.mul_pos hu c.den_pos,fun z => ?_⟩
  obtain ⟨x,hx,hax,hix,hex⟩ := hf (c.num*z)
  refine ⟨x,hx,hax,hix,?_⟩
  intro t
  rw [hex,Nat.cast_mul,Int.cast_mul,← Rat.den_mul_eq_num]
  ring

theorem produces.sum (m : ℕ) (f : ℕ → ℕ → ℚ)
    (h : ∀ j, produces N k (f j)) :
    produces N (m*k) (fun t => ∑ j ∈ range m, f j t) := by
  induction m with
  | zero => simpa using produces.zero N
  | succ m ih =>
    rw [Nat.succ_mul]
    exact (ih.add (h m)).change (fun t => (sum_range_succ _ _).symm)

theorem basic_integral (hN : 0 < N) (r t : ℕ) :
    ∃ z : ℤ, (N : ℚ)^2*difference ((r : ℚ)/N) t = z := by
  obtain ⟨j,hj⟩ := bern_integer_grid hN (dvd_mul_right N r) t
  obtain ⟨i,hi⟩ := bern_integer_grid hN (dvd_mul_right N r) (t+1)
  refine ⟨i*(i-N)-j*(j-N),?_⟩
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,difference]
  unfold phase at hj hi
  rw [Nat.cast_succ] at hi
  rw [show (r : ℚ)/N*(t+1 : ℚ) = r*((t+1 : ℚ)/N) by ring,
      show (r : ℚ)/N*t = r*((t : ℚ)/N) by ring]
  linarith only [hj,hi]

theorem wave_singleton (N r t : ℕ) (z : ℤ) :
    wave N t [(r,2*(N : ℤ)^2*z)] = (N : ℚ)^2*z*difference ((r : ℚ)/N) t := by
  simp only [wave,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,difference]
  rw [show (r : ℚ)/N*(t+1 : ℚ) = r*((t+1 : ℚ)/N) by ring,
      show (r : ℚ)/N*t = r*((t : ℚ)/N) by ring]
  ring

theorem produces.basic (hN : 0 < N) (r : ℕ) :
    produces N 1 (difference ((r : ℚ)/N)) := by
  refine ⟨1,by decide,fun z => ?_⟩
  by_cases hz : z=0
  · exact ⟨[],by simp,by simp [allowed],fun _ _ => ⟨0,by simp [wave]⟩,by simp [hz,wave]⟩
  refine ⟨[(r,2*(N : ℤ)^2*z)],by simp,?_,?_,?_⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    simp only
    refine ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ (by omega))) hz,?_⟩
    simp only [Int.natAbs_mul,Int.natAbs_natCast,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
  · intro t _
    obtain ⟨u,hu⟩ := basic_integral hN r t
    refine ⟨z*u,?_⟩
    rw [wave_singleton,Int.cast_mul,← hu]
    ring
  · intro t
    rw [wave_singleton,Nat.cast_one,mul_one]

end Approx.Translation
