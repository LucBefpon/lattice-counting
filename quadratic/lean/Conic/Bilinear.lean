import Conic.Quadratic

/-!
# One homogeneous positive bilinear equation

The unknowns are the k+1 pairs, a positive slack and two hubs.
Take the first coordinate of every pair, v and z on one side
and the second coordinates and u on the other. Every term
uses one variable from each side.
-/
namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k : ℕ}

structure Inputs (k : ℕ) where
  x : Point k
  z : ℤ
  u : ℤ
  v : ℤ

def coeff (E : Form k) : ℤ := E.N * E.U
def hub (E : Form k) (T : ℤ) : ℤ := coeff E * (T+1) + 1

def bilateral (E : Form k) (T : ℤ) (w : Inputs k) : ℤ :=
  coeff E * value w.x + hub E T * (w.u * w.v) + w.u * (E.N * w.z) +
    ∑ i, (w.u * E.A i * (w.x i).1 + w.v * E.B i * (w.x i).2)

def solves (E : Form k) (T : ℤ) (w : Inputs k) : Prop :=
  (∀ i, 0 < (w.x i).1 ∧ 0 < (w.x i).2) ∧ 0 < w.z ∧ 0 < w.u ∧ 0 < w.v ∧
    bilateral E T w = coeff E * (T+1) + hub E T

def squarefreeLaw : Prop :=
  ∀ (k n : ℕ) (G : Gr n) (D : Book k n), Ready G D → disjoint D →
    ∃ E : Form k, E.good ∧ 0 < coeff E ∧ 0 < hub E (budget D) ∧
      Nonempty ({v : Choice k n // clique G v} ≃
        {w : Inputs k // solves E (budget D) w})

end
end Conic
