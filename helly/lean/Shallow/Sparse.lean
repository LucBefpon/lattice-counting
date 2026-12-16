import Shallow.Single

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p : ℕ} [NeZero p]

theorem population (a : Form d p) (X : Finset (Pt d)) :
    (∑ b, (sample X a b).card) = X.card := by
  have he (b : ZMod p) : (sample X a b).card =
      ∑ x ∈ X, if value a x = b then 1 else 0 := by
    simp only [sample,← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp_rw [he]
  rw [sum_comm]
  simp

theorem many (hp : p.Prime) {ι : Type} [Fintype ι]
    (x : ι → Pt d) (S : ι → Finset (Pt d))
    (hs : ∀ i, x i ∈ S i ∧ straight (S i) ∧ 2*(S i).card ≤ p) :
    Fintype.card ι * Fintype.card (Form d p) ≤ 2 * ∑ a : Form d p, ∑ b, quiet x S a b := by
  have hm := sum_le_sum (s := univ) fun (i : ι) _ =>
    single d p hp (x i) (S i) (hs i).1 (hs i).2.1 (hs i).2.2
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_comm] at hm
  refine hm.trans (le_of_eq (congrArg (2 * ·) ?_))
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [quiet,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem sparse : sparseLaw := by
  intro d p inst hp ι ft x S X B hs he
  let F := Fintype.card (Form d p)
  let N := X.card
  have hr (a : Form d p) :
      (N+p) * (∑ b, quiet x S a b) ≤ B * (p*(N+p)+p*N) := by
    have ha := sum_le_sum (s := univ) fun b _ => he a b
    rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,population,
      sum_const,card_univ,smul_eq_mul,ZMod.card] at ha
    exact ha
  have hu := sum_le_sum (s := univ) fun a _ => hr a
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at hu
  have ht := Nat.mul_le_mul_left (N+p) (many hp x S hs)
  have hpos : 0 < F := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N+p by have := hp.pos; omega)
  refine ht.trans ?_
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left 2 hu).trans ?_
  change 2 * (F * (B * (p*(N+p)+p*N))) ≤ (N+p) * (4*p*B*F)
  calc
    _ ≤ 2 * (F * (B * (p*(N+p)+p*(N+p)))) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left F (Nat.mul_le_mul_left B
       (Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.le_add_right _ _)) _)))
    _ = _ := by ring

end
end Shallow
