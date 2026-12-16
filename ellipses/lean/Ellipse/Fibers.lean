import Ellipse.GridRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ellipse
open Finset
set_option autoImplicit false

variable {J : Finset ℤ} {D B : ℤ}

/-- An integer subset controlled by its diameter, with no division. -/
theorem spread (hD : 0 ≤ D) (hB : 0 ≤ B)
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≤ j → (j-i)*D ≤ B) :
    (J.card:ℤ)*D ≤ B+D := by
  by_cases he : J.Nonempty
  · let a := J.min' he
    let b := J.max' he
    have ha : a ∈ J := J.min'_mem he
    have hb : b ∈ J := J.max'_mem he
    have hab : a ≤ b := J.min'_le _ hb
    have hsub : J ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨J.min'_le _ hi,J.le_max' _ hi⟩
    have hc := card_le_card hsub
    rw [Int.card_Icc] at hc
    have hm := mul_le_mul_of_nonneg_right (show (J.card:ℤ) ≤ b-a+1 by omega) hD
    linarith only [hm,h a ha b hb hab]
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp only [card_empty,Nat.cast_zero,zero_mul]
    omega

/-- Sum a uniform bound on a fiber over the image of the map. -/
theorem fibers (f : ℤ → ℤ)
    (hu : ∀ i ∈ J.image f, (↑(J.filter (fun j => f j = i)).card:ℤ)*D ≤ B) :
    (J.card:ℤ)*D ≤ ((J.image f).card:ℤ)*B := by
  have he : ∑ i ∈ J.image f, ((J.filter (fun j => f j = i)).card:ℤ) = J.card := by
    rw [←Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (s := J) (t := J.image f)
      (f := f) (fun _ hj => mem_image_of_mem f hj)).symm
  have hm := sum_le_sum hu
  rwa [←sum_mul,he,sum_const,nsmul_eq_mul] at hm

theorem bounded (hc : ∀ j ∈ J, 0 ≤ j ∧ j < B) (hb : 0 ≤ B) :
    (J.card:ℤ) ≤ B := by
  have hm : J ⊆ Ico 0 B := fun j hj => mem_Ico.mpr (hc j hj)
  have hu := card_le_card hm
  rw [Int.card_Ico] at hu
  omega

end Ellipse
