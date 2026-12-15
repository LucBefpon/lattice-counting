import Approx.TranslationAmount
import Approx.TranslationInterpolation

/-!
# Exact rational recursion on the grid

At the entrance to a connector the subtracted product has precisely the
value that will cancel the product at the preceding designated step.
No estimate or restriction on the size of a designated quotient occurs.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N r d q : ℕ} {qs : List ℕ}

def phase (N t : ℕ) : ℚ := (t : ℚ)/N

def hit (N t : ℕ) : ℚ := if Int.fract (phase N t) = 0 then 1 else 0

def scale (qs : List ℕ) : ℚ := 1/((den qs).a*(den qs).b : ℚ)

def core (qs : List ℕ) (x y : ℚ) : ℚ :=
  2*ded (den qs).a (den qs).b x y - ((den qs).a : ℚ)/(den qs).b*bern y

def atGrid (N : ℕ) (qs : List ℕ) (p r t : ℕ) : ℚ :=
  core qs (r*phase N t) (p*phase N t)

def residual (N : ℕ) (qs : List ℕ) (d t : ℕ) : ℚ :=
  atGrid N qs d 1 t - 2*tooth (phase N t)*tooth (d*phase N t)

theorem scale_bounds (qs : List ℕ) : 0 ≤ scale qs ∧ scale qs ≤ 1 := by
  have h := den_good qs
  have hh : (1 : ℚ) ≤ (den qs).a*((den qs).b : ℚ) := by exact_mod_cast Nat.mul_pos h.1 h.2.1
  exact ⟨div_nonneg zero_le_one (zero_le_one.trans hh),
    div_le_self zero_le_one hh⟩

theorem core_cons (q : ℕ) (qs : List ℕ) (x y : ℚ) :
    let p := den (q::qs)
    core (q::qs) x y = 2*tooth x*tooth y + scale (q::qs)*bern ((p.b : ℚ)*x+p.a*y)
       + q*bern x - core qs (y+q*x) x := by
  have h := remainder_cons 0 q qs x y
  simp only [remainder,waves] at h
  unfold core scale
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem core_period (qs : List ℕ) (x y : ℚ) (u : ℤ) :
    core qs (x+u) y = core qs x y := by
  simp only [core,ded,tooth,←add_assoc,Int.fract_add_intCast]

theorem total_bern (hN : 0 < N) {b : ℕ} (hb : b ≡ N-1 [MOD N]) (t : ℕ) :
    bern (b*phase N t) = bern (phase N t) := by
  obtain ⟨v,hv⟩ := antipodal_mod hN hb
  have h : (b : ℚ)+1=N*(v : ℚ) := by exact_mod_cast hv
  rw [show (b : ℚ)*phase N t = -phase N t+(↑(v*t : ℤ) : ℚ) by
    have hn := (pos_cast hN).ne'
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,phase]
    field_simp
    linarith only [congrArg (fun z : ℚ => z*t) h],bern_integer,bern_even]

theorem atGrid_step (hN : 0 < N) {p r' : ℕ}
    (hb : total (q::qs) p r ≡ N-1 [MOD N]) (hr : p+q*r ≡ r' [MOD N]) (t : ℕ) :
    let s := phase N t
    atGrid N (q::qs) p r t = 2*tooth (r*s)*tooth (p*s) +
      scale (q::qs)*bern s+q*bern (r*s) - atGrid N qs r r' t := by
  obtain ⟨u,hu⟩ := phase_mod hN hr t
  change r'*phase N t = (↑(p+q*r : ℕ) : ℚ)*phase N t+u at hu
  have he : ((den (q::qs)).b : ℚ)*(r*phase N t)+(den (q::qs)).a*(p*phase N t) =
      (total (q::qs) p r)*phase N t := by
    simp only [total,Nat.cast_add,Nat.cast_mul]
    ring
  dsimp only [atGrid]
  rw [core_cons,he,total_bern hN hb,hu,core_period,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc (q : ℚ)]

theorem tooth_square (s : ℚ) : tooth s * tooth s = bern s+1/12 := by
  unfold tooth bern lin quad
  ring

theorem tooth_reflect (N t : ℕ) :
    2*tooth (phase N t)*tooth (-phase N t) =
      -2*bern (phase N t)-1/6+hit N t := by
  let s := phase N t
  by_cases hz : Int.fract s = 0
  · have hi : s = (⌊s⌋ : ℚ) := sub_eq_zero.mp hz
    have hh : Int.fract (-s) = 0 := by
      rw [hi, ← Int.cast_neg,Int.fract_intCast]
    change 2*tooth s*tooth (-s) = -2*bern s-1/6+(if Int.fract s = 0 then 1 else 0)
    norm_num [tooth,lin,bern,quad,hz,hh]
  · change 2*tooth s*tooth (-s) = -2*bern s-1/6+(if Int.fract s = 0 then 1 else 0)
    rw [ite_eq_right hz]
    unfold tooth lin bern quad
    rw [Int.fract_neg hz]
    ring

theorem last_grid (hN : 3 ≤ N) (t : ℕ) :
    atGrid N [] 1 (N-2) t = -3*bern (phase N t)-1/6+hit N t := by
  have hn : 0 < N := by omega
  have he : (↑(N-2 : ℕ) : ℚ)*phase N t+phase N t = -phase N t+(t : ℚ) := by
    have hp := (pos_cast hn).ne'
    rw [Nat.cast_sub (by omega : 2 ≤ N),Nat.cast_ofNat,phase]
    field_simp
    ring
  simp only [atGrid,core,den,Nat.cast_one,one_mul,div_one,ded_one,he]
  have ht : tooth (-phase N t+(t : ℚ)) = tooth (-phase N t) :=
    congrArg lin (Int.fract_add_natCast _ _)
  rw [ht,← mul_assoc,tooth_reflect]
  ring

theorem link_step (hN : 0 < N)
    (hb : total qs 1 r ≡ N-1 [MOD N]) (d t : ℕ) :
    residual N (connect N d r::qs) d t =
      (connect N d r + scale (connect N d r::qs))*bern (phase N t) - atGrid N qs 1 r t := by
  have hh := (total_link hN qs d r).trans hb
  have hr : d+connect N d r*1 ≡ r [MOD N] := by
    rw [mul_one]
    exact (connect_ok hN d r).2.2
  rw [residual,atGrid_step hN hh hr,Nat.cast_one,one_mul]
  ring

theorem link_extra (hN : 0 < N)
    (hb : total qs 1 1 ≡ N-1 [MOD N]) (d t : ℕ) :
    residual N (connect N d 1::qs) d t =
      (connect N d 1 + scale (connect N d 1::qs)-2)*bern (phase N t)
      -1/6-residual N qs 1 t := by
  rw [link_step hN hb,residual,Nat.cast_one,one_mul,mul_assoc (2 : ℚ),tooth_square]
  ring

theorem pair_step (hN : 0 < N) (hq : N ∣ q*r)
    (hb : total qs r 1 ≡ N-1 [MOD N]) (d t : ℕ) :
    residual N (connect N d r::q::qs) d t =
      (connect N d r+scale (connect N d r::q::qs)-scale (q::qs))*bern (phase N t)
      - q*bern (r*phase N t)+residual N qs r t := by
  have hr : 1+q*r ≡ 1 [MOD N] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hq).add_left 1
  have hh : total (q::qs) 1 r ≡ N-1 [MOD N] := by
    rw [total_step]
    exact (total_mod _ (Nat.ModEq.refl _) hr).trans hb
  rw [link_step hN hh,atGrid_step hN hh hr,residual,Nat.cast_one,one_mul]
  ring

end Approx.Translation
