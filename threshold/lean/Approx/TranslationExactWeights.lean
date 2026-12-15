import Approx.TranslationExactBlock

/-!
# Integer signals without an extra factor of two

At odd denominator m, the product j(j-m) is even at every integer j.
Thus a designated quotient divisible by m² already suffices for exact
unit spacing of the paired signal. This applies at different denominators
in a single list, including denominator N itself.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N m r V : ℕ}

def validWeight (N : ℕ) (a : Tone) : Prop :=
  ∃ m : ℕ, m%2=1 ∧ N ∣ m*a.rate ∧ m^2 ∣ a.mag+1

theorem weighted_multiple {a : Tone} (h : validWeight N a) : N ∣ (a.mag+1)*a.rate := by
  obtain ⟨m,_,hm,f,hf⟩ := h
  rw [hf,pow_two,show m*m*f*a.rate=m*a.rate*(m*f) by ring]
  exact dvd_mul_of_dvd_left hm _

theorem bern_integer_grid (hN : 0 < N) (hr : N ∣ m*r) (t : ℕ) :
    ∃ j : ℤ, ((m : ℚ)^2)*(bern (r*phase N t)-1/6) = j*((j : ℚ)-m) := by
  obtain ⟨d,hd⟩ := hr
  let s := (r : ℚ)*phase N t
  let j := (d : ℤ)*t-m*⌊s⌋
  have he : (m : ℚ)*r=N*(d : ℚ) := by exact_mod_cast hd
  have hh : (m : ℚ)*s=d*(t : ℚ) := by
    have hn := (pos_cast hN).ne'
    unfold s phase
    rw [← mul_assoc,he]
    field_simp
  have hj : (j : ℚ)=m*Int.fract s := by
    simp only [j,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.fract,mul_sub,hh]
  refine ⟨j,?_⟩
  rw [hj]
  change ((m : ℚ)^2)*(quad (Int.fract s)-1/6)=_
  unfold quad
  ring

theorem bern_half_grid (hN : 0 < N) (hodd : m%2=1) (hr : N ∣ m*r) (t : ℕ) :
    ∃ z : ℤ, ((m : ℚ)^2)*(bern (r*phase N t)-1/6) = 2*z := by
  obtain ⟨j,hj⟩ := bern_integer_grid hN hr t
  have h : (2 : ℤ) ∣ j*(j-m) := by
    rcases (show (2 : ℤ) ∣ j ∨ (2 : ℤ) ∣ j-m by omega) with hz|hz
    · exact dvd_mul_of_dvd_left hz _
    · exact dvd_mul_of_dvd_right hz _
  obtain ⟨z,hz⟩ := h
  refine ⟨z,hj.trans ?_⟩
  exact_mod_cast hz

theorem weight_integral (hN : 0 < N) {a : Tone} (h : validWeight N a) (t : ℕ) :
    ∃ z : ℤ, signed a.positive*((a.mag : ℚ)+1)*(bern (a.rate*phase N t)-1/6) = 2*z := by
  obtain ⟨m,ho,hr,f,hf⟩ := h
  obtain ⟨z,hz⟩ := bern_half_grid hN ho hr t
  have hq : (a.mag : ℚ)+1 = (m : ℚ)^2*f := by exact_mod_cast hf
  have he : ((a.mag : ℚ)+1)*(bern (a.rate*phase N t)-1/6) = 2*(f : ℚ)*z := by
    rw [hq]
    linarith only [congrArg (fun x : ℚ => x*f) hz]
  rw [mul_assoc,he]
  cases a.positive
  · exact ⟨-((f : ℤ)*z),by simp only [show signed false = -1 by rfl,Int.cast_neg,Int.cast_mul,Int.cast_natCast]; ring⟩
  · exact ⟨(f : ℤ)*z,by simp only [signed,ite_true,Int.cast_mul,Int.cast_natCast]; ring⟩

theorem integral_signal (hN : 0 < N) (as : List Tone)
    (h : ∀ a ∈ as, validWeight N a) : integralData N as := by
  intro t ht
  induction as with
  | nil => exact ⟨0,by simp [paired,synth]⟩
  | cons a as ih =>
    obtain ⟨v,hv⟩ := ih (fun b hb => h b (by simp [hb]))
    obtain ⟨z,hz⟩ := weight_integral hN (h a (by simp)) t
    obtain ⟨w,hw⟩ := weight_integral hN (h a (by simp)) (t+1)
    refine ⟨v+w-z,?_⟩
    simp only [paired,synth,Int.cast_sub,Int.cast_add]
    unfold phase at hz hw
    unfold paired at hv
    linarith only [hz,hw,hv]

theorem exact_weighted_block (hN : 5 ≤ N) (hodd : Nat.Coprime 2 N) (hV : 3 < V)
    (hv : N ∣ V) (as : List Tone) (ha : ∀ a ∈ as, validWeight N a)
    (hscale : 2*complexity as ≤ V) (p : Bool) :
    ∃ (qs : List ℕ) (L : ℕ) (H : ℤ), exactResult N V as p qs L H :=
  exact_block hN hodd hV hv as (fun a h => weighted_multiple (ha a h))
    (integral_signal (by omega) as ha) hscale p

end Approx.Translation
