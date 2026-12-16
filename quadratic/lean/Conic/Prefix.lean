import Conic.Rule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conic
set_option autoImplicit false

variable {l i : ℕ} {q b p : Seq}

theorem data (h : valid l q b p) (hi : i < l) :
    0 < q i ∧ b i = q i * b (i+1) + b (i+2) ∧
    p (i+2) = q i * p (i+1) + p i := h.2.2.2.2 i hi

theorem tail (h : valid l q b p) (hi : i ≤ l) :
    0 < b (i+1) ∧ b (i+1) ≤ b i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [h.1, h.2.1]; omega
  | of_succ j hj ih =>
    obtain ⟨hq,hb,_⟩ := data h hj
    have h1 := lt_of_lt_of_le ih.1 ih.2
    exact ⟨h1, by nlinarith only [hb, hq, h1, ih.1]⟩

theorem init (h : valid l q b p) (hi : i ≤ l) :
    0 ≤ p i ∧ 0 < p (i+1) ∧ p i ≤ p (i+1) := by
  induction i with
  | zero => rw [h.2.2.1, h.2.2.2.1]; omega
  | succ j ih =>
    obtain ⟨hq,_,hp⟩ := data h (show j < l by omega)
    obtain ⟨hp0,hp1,_⟩ := ih (by omega)
    exact ⟨hp1.le, by nlinarith only [hp,hq,hp0,hp1],
      by nlinarith only [hp,hq,hp0,hp1]⟩

theorem identity (h : valid l q b p) (hi : i ≤ l) :
    b 0 = p (i+1) * b i + p i * b (i+1) := by
  induction i with
  | zero => simp [h.2.2.1, h.2.2.2.1]
  | succ j ih =>
    obtain ⟨_,hb,hp⟩ := data h (show j < l by omega)
    calc
      _ = p (j+1) * b j + p j * b (j+1) := ih (by omega)
      _ = _ := by rw [hb,hp]; ring

theorem priced (h : valid l q b p) (hi : i < l) :
    0 < price b p i ∧ q i * price b p i ≤ b 0 ∧
    b 0 ≤ (q i + 2) * price b p i := by
  obtain ⟨hb1,_⟩ := tail h hi.le
  obtain ⟨hb2,hb⟩ := tail h hi
  obtain ⟨hp0,hp1,hp⟩ := init h hi.le
  have e := identity h hi.le
  rw [(data h hi).2.1] at e
  unfold price
  refine ⟨mul_pos hb1 hp1,?_,?_⟩
  · linarith only [e,mul_nonneg hp0 hb1.le,mul_pos hp1 hb2]
  · linarith only [e,mul_le_mul_of_nonneg_left hb hp1.le,
      mul_le_mul_of_nonneg_right hp hb1.le]

end Conic
