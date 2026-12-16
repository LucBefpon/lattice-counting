import PathSum.Source
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PathSum
set_option autoImplicit false
open Finset

variable {ι : Type} [Fintype ι] {q : ι → ℕ} {h : ι → ℤ}
variable {b C l r t : ℕ}

theorem Frame.factor (H : Frame b C q h) (i : ι) : q i ∣ b := by
  rw [←H.product]
  exact dvd_prod_of_mem _ (mem_univ i)

theorem Frame.miss (H : Frame b C q h) (i : ι) : ¬ q i ∣ C := by
  obtain ⟨p,k,hp,hk,he⟩ := H.powers i
  have hd : p ∣ q i := he.symm ▸ dvd_pow_self p hk.ne'
  have hc := Nat.Coprime.of_dvd_left (dvd_trans hd (H.factor i)) H.coprime
  exact fun hh => (hp.coprime_iff_not_dvd.mp hc) (dvd_trans hd hh)

theorem Frame.either (H : Frame b C q h) (ht : oriented b C l r t) (i : ι) :
    q i ∣ t ∨ q i ∣ C-t := by
  obtain ⟨p,k,hp,hk,he⟩ := H.powers i
  have hd : p ∣ q i := he.symm ▸ dvd_pow_self p hk.ne'
  have hc := Nat.Coprime.of_dvd_left (dvd_trans hd (H.factor i)) H.coprime
  have hh := dvd_trans (H.factor i) ht.2.2.1
  rw [he] at hh ⊢
  by_cases hi : p ∣ t
  · have hs : ¬p ∣ C-t := by
      intro h₁
      have h₂ := Nat.dvd_add hi h₁
      rw [Nat.add_sub_of_le ht.2.1.le] at h₂
      exact hp.coprime_iff_not_dvd.mp hc h₂
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hs).pow_left k).dvd_of_dvd_mul_right hh)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hi).pow_left k).dvd_of_dvd_mul_left hh)

theorem Frame.collect (H : Frame b C q h) {x : ℤ} (hw : ∀ i, (q i : ℤ) ∣ x) :
    (b : ℤ) ∣ x := by
  classical
  have hprod (s : Finset ι) : (∏ i ∈ s, q i) ∣ x.natAbs := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hnot ih =>
      rw [prod_insert hnot]
      have hc : (q i).Coprime (∏ j ∈ s, q j) :=
        Nat.coprime_prod_right_iff.mpr fun j hj =>
          H.separate i j (by intro he; exact hnot (he.symm ▸ hj))
      exact hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hw i)) ih
  rw [Int.natCast_dvd,←H.product]
  exact hprod univ

theorem Frame.leaves (H : Frame b C q h) (s : Finset ι) :
    2*|∑ i ∈ s, h i| < (b : ℤ) := by
  have h₁ : |∑ i ∈ s, h i| ≤ ∑ i ∈ s, |h i| := abs_sum_le_sum_abs _ _
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun i => |h i|) (subset_univ s)
    (fun i _ _ => abs_nonneg (h i))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by decide)) H.size

theorem exact_mod {x y : ℤ} (hw : (b : ℤ) ∣ x-y)
    (hx : 2*|x| < (b : ℤ)) (hy : 2*|y| < (b : ℤ)) : x = y := by
  have ha : |x-y| < (b : ℤ) := by
    have := abs_sub x y
    omega
  have : x-y = 0 := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ha ((dvd_abs _ _).mpr hw))
  omega

end PathSum
