import Conic.Certificate
import Mathlib.Data.Fintype.Option

/-!
# A positive equation and a box with a quadratic objective

The finite certificate supplies k+1 local moduli and a final one.
Pairwise coprimality is the only additional hypothesis. We count
positive solutions with a matching cost below the chosen budget.
In the box formulation the linear form is multiplied by H before
it is squared. The same data work for both formulations.
-/

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ}

def modulus (D : Book k n) : Option (Pos k) → ℕ
  | none => (D.M^k).natAbs
  | some i => (D.b i 0).natAbs

def disjoint (D : Book k n) : Prop :=
  ∀ i j, i ≠ j → (modulus D i).Coprime (modulus D j)

structure Form (k : ℕ) where
  A : Pos k → ℤ
  B : Pos k → ℤ
  N : ℤ
  U : ℤ
  H : ℤ

def Form.good (E : Form k) : Prop :=
  0 < E.N ∧ 0 < E.U ∧ 0 < E.H ∧
    ∀ i, 0 < E.A i ∧ E.A i < 2*E.N ∧ 0 < E.B i ∧ E.B i < 2*E.N

def linear (E : Form k) (x : Point k) : ℤ :=
  ∑ i, (E.A i * (x i).1 + E.B i * (x i).2)

abbrev WithSlack (k : ℕ) := Point k × ℤ

def equation (E : Form k) (w : WithSlack k) : Prop :=
  (∀ i, 0 < (w.1 i).1 ∧ 0 < (w.1 i).2) ∧ 0 < w.2 ∧
  linear E w.1 + E.N * w.2 = E.N * E.U

def box (E : Form k) (w : WithSlack k) : Prop :=
  (∀ i, 0 < (w.1 i).1 ∧ (w.1 i).1 ≤ E.U ∧ 0 < (w.1 i).2 ∧ (w.1 i).2 ≤ E.U) ∧
  0 < w.2 ∧ w.2 ≤ E.U

def quadratic (E : Form k) (w : WithSlack k) : ℤ :=
  value w.1 + (E.H * (linear E w.1 - E.N * w.2))^2

def equationLaw : Prop :=
  ∀ (k n : ℕ) (G : Gr n) (D : Book k n), Ready G D → disjoint D →
  ∃ E : Form k, E.good ∧ (∃ w, equation E w) ∧ (∃ w, box E w) ∧
    Nonempty ({v : Choice k n // clique G v} ≃
       {w : WithSlack k // equation E w ∧ value w.1 ≤ budget D}) ∧
    Nonempty ({v : Choice k n // clique G v} ≃
       {w : WithSlack k // box E w ∧ quadratic E w ≤ budget D}) ∧
    ((¬∃ v : Choice k n, clique G v) →
      (∀ w, equation E w → upper D < value w.1) ∧
      (∀ w, box E w → upper D < quadratic E w))

end
end Conic
