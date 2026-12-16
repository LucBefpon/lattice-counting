import PathSum.Source
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Centered binary forms

The oracle shell is a difference of two concentric ellipses.
The auxiliary tests use the same second coefficient. The only
assumptions on the analytic scale below are integer inequalities.
-/
namespace Ellipse
open Finset
set_option autoImplicit false

structure Data where
  b : ℤ
  h : ℤ
  T : ℤ
  s : ℤ
  L : ℤ

namespace Data

def A (d : Data) : ℤ := 256*d.L^4
def H (d : Data) : ℤ := d.b*(d.T-1)^2 + d.h^2
def z (d : Data) (y : ℤ) := d.A - |y|
def w (d : Data) (x y : ℤ) := d.b*d.z y - x^2 - d.s
def E (d : Data) (t : ℚ) (x y : ℤ) : ℚ :=
  (2*d.A+t)*x^2 + d.b*y^2 + 2*(d.A:ℚ)*d.s - (d.b:ℚ)*d.A^2

structure Valid (d : Data) : Prop where
  bpos : 0 < d.b
  hpos : 0 < d.h
  Tpos : 0 < d.T
  spos : 0 < d.s
  slt : d.s < d.b
  residue : d.h^2 + d.s = d.b*d.T
  Lmin : 2 ≤ d.L
  large : 5*d.H + 2*d.b ≤ d.L^2

def near (d : Data) (t : ℚ) (x y : ℤ) : Prop :=
  -5*(d.H:ℚ) ≤ d.E t x y ∧ d.E t x y ≤ 5*(d.H:ℚ)

def main (d : Data) (t : ℚ) (x y : ℤ) : Prop :=
  0 ≤ d.E t x y ∧ d.E t x y ≤ d.H

def check (d : Data) (t : ℚ) (x y : ℤ) : Prop :=
  -4*(d.H:ℚ) ≤ d.E t x y ∧ d.E t x y ≤ -(d.H:ℚ)

def root (d : Data) (x : ℤ) : Prop :=
  -d.h < x ∧ x < d.h ∧ d.b ∣ d.h^2-x^2

def safe (d : Data) (t : ℚ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∀ x y : ℤ, ¬d.check (t - 2*(d.H:ℚ)/p) x y

def covers (d : Data) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, 2*d.H ≤ (p : ℤ)) ∧
  ∀ X : ℤ, d.L^2 ≤ X → X ≤ d.b*d.A →
    ∃ p ∈ P, (p : ℤ) ≤ X ∧ X < 2*(p : ℤ)

abbrev Roots (d : Data) := {x : ℤ // d.root x}
abbrev Shell (d : Data) (t : ℚ) := {u : ℤ × ℤ // d.main t u.1 u.2}

end Data
open Data

def distanceLaw : Prop :=
  ∀ (d : Data) (t : ℚ) (x y : ℤ), Valid d → -1 ≤ t → t ≤ 1 → d.near t x y →
    d.w x y ≠ 0 → 1 ≤ d.w x y ∧ 1 ≤ d.z y ∧ d.z y ≤ d.A ∧
    d.L^2 ≤ x^2 ∧ x^2 ≤ d.b*d.A ∧ (|y| < d.L^3 → d.b*d.A ≤ 4*x^2)

def guardLaw : Prop :=
  ∀ (d : Data) (t : ℚ) (P : Finset ℕ), Valid d → 0 ≤ t → t ≤ 1 → d.covers P →
    d.safe t P → ∀ x y : ℤ, d.main t x y → d.w x y = 0

def shellLaw : Prop :=
  ∀ (d : Data) (t : ℚ) (P : Finset ℕ), Valid d → 0 ≤ t → t ≤ 1 → d.covers P →
    d.safe t P → Nonempty ((d.Roots × Bool) ≃ d.Shell t)

def markerLaw : Prop :=
  ∀ (d : Data) (n : ℕ) (v : Fin n → ℕ) (g b h : ℕ) (q : PathSum.Label n → ℕ)
    (u : PathSum.Label n → ℤ) (D e : ℤ),
    d.b = b → d.h = h → PathSum.Record v g b (2*h) 1 3 q u D e →
    Nonempty (({I : Finset (Fin n) // ∑ i ∈ I, v i = g} × Bool) ≃ d.Roots)

def solveLaw : Prop :=
  ∀ (d : Data) (n : ℕ) (v : Fin n → ℕ) (g b h : ℕ) (q : PathSum.Label n → ℕ)
    (u : PathSum.Label n → ℤ) (D e : ℤ) (t : ℚ) (P : Finset ℕ),
    d.b = b → d.h = h → PathSum.Record v g b (2*h) 1 3 q u D e →
    Valid d → 0 ≤ t → t ≤ 1 → d.covers P → d.safe t P →
    Nonempty ((({I : Finset (Fin n) // ∑ i ∈ I, v i = g} × Bool) × Bool) ≃ d.Shell t)

end Ellipse
