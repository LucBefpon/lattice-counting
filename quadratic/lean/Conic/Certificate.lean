import Conic.Network
import Mathlib.Data.Int.ModEq

/-!
# A finite certificate for the quadratic reduction

The local conditions refer to one line at a time. They do not
quantify over choices of graph vertices or small feasible points.
The cutoffs L and V bracket the sizes of the private factors.
All target products use the same scale W.
-/

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

abbrev Point (k : ℕ) := Pos k → ℤ × ℤ

structure Book (k n : ℕ) where
  P : Site k n → ℕ
  q : Pos k → Seq
  b : Pos k → Seq
  p : Pos k → Seq
  L : ℕ
  V : ℕ
  W : ℤ
  C : ℤ
  M : ℤ
  R : ℤ

variable {k n : ℕ}

def index (u : Fin n) : ℕ := 2*(u.val+1)
def length (n : ℕ) : ℕ := 2*n+2

def budget (D : Book k n) : ℤ := 2*((k : ℤ)+1)*D.W

def upper (D : Book k n) : ℤ := D.R * budget D

def value (x : Point k) : ℤ := ∑ i, (x i).1 * (x i).2

def read {α : Type} [Zero α] (f : Pos k → α) (i : ℕ) : α :=
  if h : i < k+1 then f ⟨i,h⟩ else 0

def feasible (D : Book k n) (x : Point k) : Prop :=
  (∀ i, 0 < (x i).1 ∧ 0 < (x i).2 ∧
       D.b i 0 ∣ (x i).1 - D.b i 1 * (x i).2) ∧
       D.M^k ∣ word k D.M (read fun i => (x i).2)

def amount (G : Gr n) (D : Book k n) (a : Site k n) : ℤ :=
  price (D.b a.1) (D.p a.1) (index a.2) * (mass G D.P a : ℤ)^2

structure Ready (G : Gr n) (D : Book k n) : Prop where
  lo : 1 ≤ D.L
  bounds : ∀ x, D.L < D.P x ∧ D.P x ≤ D.V
  coprime : independent D.P
  scale : 0 < D.W
  large : 1 ≤ D.R
  digit : 0 < D.C
  radix : 2 * D.C * (global D.P : ℤ) < D.M
  gap : 4 * D.R * ((k : ℤ)+1) < (D.L : ℤ)^2
  chart : ∀ i, valid (length n) (D.q i) (D.b i) (D.p i)
  cutoff : ∀ i, 4*upper D < D.b i 0
  skip : ∀ i j, j < length n → (∀ u : Fin n, j ≠ index u) →
         upper D < price (D.b i) (D.p i) j
  step : ∀ i u, upper D <
         D.C^2 * price (D.b i) (D.p i) (index (n:=n) u)
  residue : ∀ i u, D.p i (index u+1) ≡
         (↑(global D.P / mass G D.P (i,u) : ℕ) : ℤ) [ZMOD D.M^k]
  lower : ∀ x, 3 * D.W * ((D.V : ℤ)^(k+1))^2 ≤ 4 * amount G D x
  higher : ∀ x, 2 * amount G D x ≤ 3 * D.W * ((D.L : ℤ)^(k+1))^2

def transferLaw : Prop :=
  ∀ (k n : ℕ) (G : Gr n) (D : Book k n), Ready G D →
    Nonempty ({v : Choice k n // clique G v} ≃
               {x : Point k // feasible D x ∧ value x ≤ budget D}) ∧
    ((¬∃ v : Choice k n, clique G v) → ∀ x, feasible D x → upper D < value x)

end
end Conic
