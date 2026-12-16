import Conic.Linear
import Conic.Transfer

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k}

def strictly (x : Point k) : Prop := ∀ i, 0 < (x i).1 ∧ 0 < (x i).2

def radius (D : Book k n) : ℤ := budget D + Conic.whole D + 1

def bounded_by (x : Point k) (e : ℤ) : Prop :=
  ∀ i, (x i).1 ≤ e ∧ (x i).2 ≤ e

theorem Ready.bpos (h : Ready G D) (i : Pos k) : 0 < D.b i 0 := by
  obtain ⟨h1,h2⟩ := tail (h.chart i) (Nat.zero_le _)
  exact h1.trans_le h2

theorem mod_value (h : Ready G D) :
    (↑(Conic.modulus D none) : ℤ) = D.M^k ∧
    ∀ i, (↑(Conic.modulus D (some i)) : ℤ) = D.b i 0 := by
  constructor
  · rw [modulus,Int.natCast_natAbs,abs_of_pos (pow_pos h.modulus k)]
  · intro i
    rw [modulus,Int.natCast_natAbs,abs_of_pos (h.bpos i)]

theorem Ready.whole (h : Ready G D) : 0 < Conic.whole D := by
  have hm (i : Option (Pos k)) : 0 < Conic.modulus D i := by
    have he : (0:ℤ) < Conic.modulus D i := by
      cases i with
      | none => rw [(mod_value h).1]; exact pow_pos h.modulus k
      | some i => rw [(mod_value h).2]; exact h.bpos i
    exact_mod_cast he
  have hp : 0 < ∏ i, Conic.modulus D i := Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mpr fun i _ => (hm i).ne')
  exact Int.natCast_pos.mpr hp

theorem Ready.budget_pos (h : Ready G D) : 0 < budget D := by
  have hw := h.scale
  unfold budget
  positivity

theorem Ready.upper_pos (h : Ready G D) : 0 < upper D :=
  h.budget_pos.trans_le h.cap

theorem Ready.room (h : Ready G D) :
    budget D < radius D ∧ Conic.whole D < radius D ∧ 0 < radius D ∧ radius D ≤ (packet D).U := by
  have h₁ := h.budget_pos
  have h₂ := h.whole
  have hp : 0 < radius D := by unfold radius; omega
  refine ⟨by unfold radius; omega,by unfold radius; omega,hp,?_⟩
  exact le_mul_of_one_le_left hp.le (show 1 ≤ 4*((k:ℤ)+1) by omega)

theorem Ready.good (h : Ready G D) : (packet D).good :=
  ⟨h.whole,h.room.2.2.1.trans_le h.room.2.2.2,
    show 0 < upper D + 1 by have := h.upper_pos; omega,
    fun i => ⟨(lift_pos h.whole _).1,(lift_pos h.whole _).2,lift_pos h.whole _⟩⟩

theorem to_system (h : Ready G D) (hd : disjoint D) :
    feasible D x ↔ strictly x ∧ (packet D).N ∣ linear (packet D) x := by
  rw [compressed hd]
  constructor
  · intro hx
    refine ⟨fun i => ⟨(hx.1 i).1,(hx.1 i).2.1⟩,?_⟩
    intro i
    cases i with
    | none => rw [(mod_value h).1]; exact hx.2
    | some i => rw [(mod_value h).2]; exact (hx.1 i).2.2
  · rintro ⟨hx,hc⟩
    refine ⟨fun i => ⟨(hx i).1,(hx i).2,?_⟩,?_⟩
    · rw [←(mod_value h).2 i]
      exact hc (some i)
    · rw [←(mod_value h).1]
      exact hc none

theorem within (h : Ready G D) (hx : feasible D x) (hc : value x ≤ budget D) :
    bounded_by x (radius D) := by
  intro i
  obtain ⟨h₁,h₂,_⟩ := hx.1 i
  have hp := ((each hx i).trans hc).trans h.room.1.le
  exact ⟨(le_mul_of_one_le_right h₁.le h₂).trans hp,
         (le_mul_of_one_le_left h₂.le h₁).trans hp⟩

theorem baseline (hx : strictly x) : 0 ≤ value x :=
  sum_nonneg fun i _ => mul_nonneg (hx i).1.le (hx i).2.le

end
end Conic
