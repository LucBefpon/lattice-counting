import Approx.TranslationDigits
import Threshold.Waves

/-!
# One multiplicity band for arbitrary bounded local tests

On accepted samples the multiplicity minus the baseline is exactly the
output address. Every other sample lies at or above the upper cutoff.
All amounts before the block lie below the baseline, and all amounts
after the block lie at or above the upper cutoff.
-/

namespace Approx.Translation
set_option autoImplicit false
open Threshold

variable {N E P K G t : ℕ} {S H b c T : ℤ}
  {xs : List LocalTable} {ds : List InputDigit} {ys : List Term}

theorem rejected_score (h : readout N E xs ds G S ys) (ht : t < N)
    (hp : testScore xs t ≤ P) (hbad : ¬accepted E xs P t) :
    wave N t ys ≤ S+(G : ℚ)*P-G := by
  have hn := Nat.cast_nonneg (α := ℚ) (address ds t)
  have hh := h.2.2.2.2 t ht
  by_cases hs : E ∣ t+1
  · have hp' : (testScore xs t : ℚ)+1 ≤ P := by
      have he : testScore xs t ≠ (P : ℤ) := fun he => hbad ⟨hs,he⟩
      exact_mod_cast (by omega : testScore xs t+1 ≤ (P : ℤ))
    rw [hh.1 hs]
    linarith only [hn,mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℚ) G)]
  · linarith only [hn,hh.2 hs,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) G) (Nat.cast_nonneg (α := ℚ) P)]

theorem sample_address (hE : 2 ≤ E) (hK : K ≤ N^2)
    (h : readout N E xs ds G S ys) (ht : t < N) (hp : testScore xs t ≤ P)
    (he : ((coins N b c (T+t)).card : ℚ) =
       H-wave N t ys+if t=0 then 1 else 0) :
    let κ := H-(S+(G : ℤ)*P)
    (accepted E xs P t → multiplicity N b c (T+t)=κ+address ds t) ∧
    (¬accepted E xs P t → κ+K ≤ multiplicity N b c (T+t)) := by
  intro κ
  have hk : (κ : ℚ) = H-(S+(G : ℚ)*P) := by
    simp only [κ,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hm : (multiplicity N b c (T+t) : ℚ) =
      H-wave N t ys+if t=0 then 1 else 0 := by
    rw [multiplicity,Int.cast_natCast,he]
  constructor
  · rintro ⟨hs,ha⟩
    have hz : t ≠ 0 := by have := Nat.le_of_dvd (Nat.succ_pos _) hs; omega
    have hh := (h.2.2.2.2 t ht).1 hs
    rw [ha,Int.cast_natCast] at hh
    have hc : (multiplicity N b c (T+t) : ℚ) = κ+(address ds t : ℚ) := by
      rw [hm,ite_eq_right hz,hh,hk]
      ring
    exact_mod_cast hc
  · intro hb
    have hh := rejected_score h ht hp hb
    have hg : (K : ℚ) ≤ G := by exact_mod_cast hK.trans h.1
    have hc : (κ : ℚ)+K ≤ (multiplicity N b c (T+t) : ℚ) := by
      rw [hm,hk]
      split <;> linarith only [hh,hg]
    exact_mod_cast hc

theorem slackSize (hN : 0 < N) (A : ℕ) (xs : List Term) : 4*A < magnitude N A xs := by
  let m := xs.length+2+A+energy xs
  have h : m ≤ N*m := Nat.le_mul_of_pos_left _ hN
  unfold magnitude
  rw [mul_assoc]
  unfold m at h
  omega

/-- Arbitrary integer-valued periodic tests and arbitrary positive
    weights on the output digits, with a common three-coin instance. -/
theorem circuit : circuitStatement := by
  intro N E P K xs ds hN hodd hE hd hK hx hds hp
  obtain ⟨G,S,ys,hr⟩ := table_readout (by omega) hd xs hx hds
  let M := S+(G : ℤ)*P
  let A := M.natAbs+K
  let V := magnitude N A ys
  obtain ⟨a,b,L,H,_,_,_,_,_,_,_,hm,ht,hH,he,hleft,hright⟩ :=
    Threshold.waves N A ys hN hodd hr.2.2.1 hr.2.2.2.1
  let c := 2*(b : ℤ)-N*a
  let T := bottom N c ((L : ℤ)-1)
  let κ := H-M
  have hv : 4*(A : ℤ) < V := by exact_mod_cast slackSize (by omega : 0 < N) A ys
  have ha : (A : ℤ) = |M|+K := by rw [show A = M.natAbs+K by rfl,Int.natCast_add,Int.natCast_natAbs]
  have h₁ := le_abs_self M
  have h₂ := neg_le_abs M
  have hH' : (V : ℤ) < H := hH
  refine ⟨b,c,T,κ,hm,ht,by unfold κ; omega,?_,?_,?_⟩
  · intro t hte
    exact sample_address hE hK hr hte (hp t hte) (he t hte)
  · intro y hy
    have hl : 4*multiplicity N b c y < 4*H-(V : ℤ) := hleft y hy
    unfold κ
    omega
  · intro y hy
    have hh : 4*H+(V : ℤ) < 4*multiplicity N b c y := hright y hy
    unfold κ
    omega

end Approx.Translation
