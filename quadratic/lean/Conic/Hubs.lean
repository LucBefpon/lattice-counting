import Conic.Bilinear
import Conic.Box

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {E : Form k} {T : ℤ} {w : Inputs k}

theorem mass_pos (he : E.good) : 0 < coeff E := mul_pos he.1 he.2.1

theorem hub_pos (he : E.good) (ht : 0 < T) : 0 < hub E T := by
  have hc := mass_pos he
  unfold hub
  positivity

theorem dominates (he : E.good) (ht : 0 < T) (hw : solves E T w) : w.u = 1 ∧ w.v = 1 := by
  obtain ⟨hx,hz,hu,hv,hw'⟩ := hw
  have hb := hub_pos he ht
  have hh : 0 ≤ ∑ i, (w.u * E.A i * (w.x i).1 + w.v * E.B i * (w.x i).2) := by
    apply sum_nonneg
    intro i _
    have ha := (he.2.2.2 i).1
    have hc := (he.2.2.2 i).2.2.1
    obtain ⟨h₁,h₂⟩ := hx i
    positivity
  have h₁ := mul_nonneg (mass_pos he).le (baseline hx)
  have h₂ := mul_pos hu (mul_pos he.1 hz)
  have h₃ : hub E T * (w.u * w.v) ≤ coeff E * (T+1) + hub E T := by
    rw [←hw',bilateral]
    exact le_trans (le_add_of_nonneg_left h₁)
      (le_trans (le_add_of_nonneg_right h₂.le) (le_add_of_nonneg_right hh))
  have h₄ : w.u * w.v < 2 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    refine h₃.trans_lt ?_
    unfold hub
    omega
  have h₅ := le_mul_of_one_le_right hu.le (show 1 ≤ w.v from hv)
  have h₆ := le_mul_of_one_le_left hv.le (show 1 ≤ w.u from hu)
  omega

theorem balance_hubs (hu : w.u = 1) (hv : w.v = 1) :
    bilateral E T w = coeff E * (T+1) + hub E T ↔
    linear E w.x + E.N * w.z = coeff E * (T+1-value w.x) := by
  simp only [bilateral,hu,hv,one_mul,linear,mul_sub]
  omega

theorem profile (he : E.good) (ht : 0 < T) (hw : solves E T w) :
    linear E w.x + E.N * w.z = coeff E * (T+1-value w.x) := by
  obtain ⟨hu,hv⟩ := dominates he ht hw
  exact (balance_hubs hu hv).mp hw.2.2.2.2

theorem bound_match (he : E.good) (ht : 0 < T) (hw : solves E T w) : value w.x ≤ T := by
  have hp := add_pos (linear_pos he hw.1) (mul_pos he.1 hw.2.1)
  rw [profile he ht hw] at hp
  have := pos_of_mul_pos_right hp (mass_pos he).le
  omega

theorem from_match (h : Ready G D) (hd : disjoint D) (hw : solves (packet D) (budget D) w) :
    feasible D w.x := by
  apply (to_system h hd).mpr
  refine ⟨hw.1,(packet D).U * (budget D+1-value w.x) - w.z,?_⟩
  have hz := profile h.good h.budget_pos hw
  rw [coeff,mul_assoc] at hz
  rw [mul_sub,←hz,add_sub_cancel_right]

end
end Conic
