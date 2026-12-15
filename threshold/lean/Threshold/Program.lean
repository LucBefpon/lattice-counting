import Threshold.WaveStatement
import Approx.TranslationExactWeights

/-! Conversion from signed quotients and a uniform bound for the whole list. -/

namespace Threshold
set_option autoImplicit false
open Approx.Translation Lookup

def asTone (p : Term) : Tone := ⟨p.1,p.2.natAbs-1,decide (0 < p.2)⟩

theorem tone_norm {p : Term} (hp : p.2 ≠ 0) :
    (asTone p).mag+1 = p.2.natAbs := by
  simp only [asTone]
  omega

theorem tone_signed {p : Term} (hp : p.2 ≠ 0) :
    signed (asTone p).positive * ((asTone p).mag+1 : ℚ) = (p.2 : ℚ) := by
  have hq : ((asTone p).mag+1 : ℚ) = (p.2.natAbs : ℚ) := by exact_mod_cast tone_norm hp
  rw [hq]
  by_cases h : 0 < p.2
  · simp only [asTone,signed,decide_eq_true_eq,h,ite_true,one_mul]
    rw [← Int.cast_natCast (R:=ℚ), Int.natCast_natAbs,abs_of_pos h]
  · simp only [asTone,signed,decide_eq_true_eq,h,ite_false,neg_mul,one_mul]
    rw [← Int.cast_natCast (R:=ℚ), Int.natCast_natAbs,abs_of_nonpos (le_of_not_gt h),
      Int.cast_neg,neg_neg]

theorem admissible_list {N : ℕ} {xs : List Term} (ha : allowed N xs) :
    admissible N (xs.map asTone) := by
  intro a h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  rw [tone_norm (ha p hp).1]
  exact (ha p hp).2

theorem paired_list {N : ℕ} {xs : List Term} (ha : allowed N xs) (t : ℕ) :
    paired N t (xs.map asTone) = wave N t xs := by
  induction xs with
  | nil => simp [paired,synth,wave]
  | cons p ps ih =>
    have h := tone_signed (ha p (by simp)).1
    have hh := ih (fun q hq => ha q (by simp [hq]))
    simp only [paired,wave,List.map_cons,List.sum_cons,synth,h,Nat.cast_add,Nat.cast_one] at hh ⊢
    rw [show (asTone p).rate = p.1 by rfl]
    linarith only [hh]

theorem valid_list (N : ℕ) (hN : 0 < N) (xs : List Term)
    (hv : ∀ p ∈ xs, p.2 ≠ 0 ∧
      ∃ m : ℕ, m%2=1 ∧ N ∣ m*p.1 ∧ m^2 ∣ p.2.natAbs) :
    allowed N xs ∧ integral N xs := by
  have all : ∀ a ∈ xs.map asTone, validWeight N a := by
    intro a h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    unfold validWeight
    rw [tone_norm (hv p hp).1]
    exact (hv p hp).2
  have ha : allowed N xs := by
    intro p hp
    refine ⟨(hv p hp).1,?_⟩
    have h := weighted_multiple (all (asTone p) (List.mem_map_of_mem hp))
    rw [tone_norm (hv p hp).1] at h
    exact h
  refine ⟨ha,fun t ht => ?_⟩
  rw [← paired_list ha]
  exact integral_signal hN _ all t ht

theorem abs_weight (w : ℤ) : |(w : ℚ)| = (w.natAbs : ℚ) := by
  rw [← Int.cast_natCast (R:=ℚ), Int.natCast_natAbs, Int.cast_abs]

theorem wave_bound (N t : ℕ) (xs : List Term) : |wave N t xs| ≤ (energy xs : ℚ) := by
  induction xs with
  | nil => simp [wave,energy]
  | cons p ps ih =>
    let u := (p.1 : ℚ)*(((t : ℚ)+1)/N)
    let v := (p.1 : ℚ)*((t : ℚ)/N)
    have h : |bern u-bern v| ≤ 1 := by
      have hu := abs_le.mp (bern_bound u)
      have hv := abs_le.mp (bern_bound v)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh : |(p.2 : ℚ)*(bern u-bern v)/2| ≤ (p.2.natAbs : ℚ) := by
      rw [abs_div,abs_mul,abs_weight,abs_of_pos (by decide : (0 : ℚ)<2)]
      have h' := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℚ) p.2.natAbs) h
      linarith only [h',Nat.cast_nonneg (α := ℚ) p.2.natAbs]
    have hw : wave N t (p::ps) = (p.2 : ℚ)*(bern u-bern v)/2+wave N t ps := by
      simp only [wave,List.map_cons,List.sum_cons,add_div,u,v]
    rw [hw]
    simp only [energy,List.map_cons,List.sum_cons,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hh ih)

end Threshold
