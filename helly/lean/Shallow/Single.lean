import Shallow.Forms

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p : ℕ} [NeZero p]

theorem one (x : Pt d) (S : Finset (Pt d)) (a : Form d p) :
    1 ≤ (∑ b, if exposed x S a b then 1 else 0) +
        ∑ y ∈ S.erase x, if value a x = value a y then 1 else 0 := by
  by_cases h : ∀ y ∈ S, y ≠ x → value a y ≠ value a x
  · have he : exposed x S a (value a x) := ⟨rfl,h⟩
    apply le_trans _ (Nat.le_add_right _ _)
    have g := single_le_sum (f := fun b => if exposed x S a b then 1 else 0)
      (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ (value a x))
    simpa only [ite_eq_left he] using g
  · push Not at h
    obtain ⟨y,hy,hn,he⟩ := h
    apply le_trans _ (Nat.le_add_left _ _)
    have g := single_le_sum (f := fun z => if value a x = value a z then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hn,hy⟩)
    simpa only [ite_eq_left he.symm] using g

theorem single : singleLaw := by
  intro d p inst hp x S hx hs hsize
  let F := Fintype.card (Form d p)
  let G (a : Form d p) := ∑ b, if exposed x S a b then 1 else 0
  let H (a : Form d p) (y : Pt d) := if value a x = value a y then 1 else 0
  have hl : F ≤ (∑ a, G a) + ∑ a, ∑ y ∈ S.erase x, H a y := by
    rw [← sum_add_distrib]
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) fun (a : Form d p) _ => one x S a)
  have he : p * (∑ a, ∑ y ∈ S.erase x, H a y) = (S.erase x).card * F := by
    rw [sum_comm, mul_sum]
    have q : ∀ y ∈ S.erase x, p * (∑ a, H a y) = F := by
      intro y hy
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      exact collisions hp (separated hs (by omega) hx hy hn.symm)
    rw [sum_congr rfl q, sum_const, smul_eq_mul]
  have hu : 2*(S.erase x).card ≤ p :=
    (Nat.mul_le_mul_left 2 (card_le_card (erase_subset _ _))).trans hsize
  have hn := Nat.mul_le_mul_right F hu
  have hm := Nat.mul_le_mul_left p hl
  rw [mul_add, he] at hm
  rw [mul_assoc] at hn
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [mul_left_comm]
  change p * F ≤ 2 * (p * ∑ a, G a)
  omega

end
end Shallow
