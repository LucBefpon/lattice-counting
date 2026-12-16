import Shallow.Distinct
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p : ℕ} {x y : Pt d}

def shift (j : Fin d) (c : ZMod p) : Form d p ≃ Form d p where
  toFun a i := a i + if i = j then c else 0
  invFun a i := a i - if i = j then c else 0
  left_inv _ := funext fun _ => add_sub_cancel_right _ _
  right_inv _ := funext fun _ => sub_add_cancel _ _

theorem shift_add (j : Fin d) (c : ZMod p) (x : Pt d) (a : Form d p) :
    value (shift j c a) x = value a x + c*(x j : ZMod p) := by
  simp [value,shift,add_mul,ite_mul,sum_add_distrib]

theorem collisions [NeZero p] (hp : p.Prime) (hxy : ∃ j, (x j : ZMod p) ≠ y j) :
    p * (∑ a : Form d p, if value a x = value a y then 1 else 0) =
       Fintype.card (Form d p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := hxy
  let f := fun a : Form d p => value a x - value a y
  have he (b : ZMod p) :
      (∑ a : Form d p, if value a x = value a y then 1 else 0) =
      ∑ a, if f a = b then 1 else 0 := by
    let c := b / ((x j : ZMod p) - y j)
    have hc : c*((x j : ZMod p)-y j) = b := div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
    apply Fintype.sum_equiv (shift j c)
    intro a
    have hd : f (shift j c a) = value a x - value a y + b := by
      unfold f
      rw [shift_add,shift_add,←hc]
      ring
    simp [hd,sub_eq_zero]
  have ha := congrArg (fun g : ZMod p → ℕ => ∑ b, g b) (funext he)
  simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul] using
    ha.trans (show (∑ b : ZMod p, ∑ a, if f a = b then 1 else 0) =
       Fintype.card (Form d p) by rw [sum_comm]; simp)

end
end Shallow

