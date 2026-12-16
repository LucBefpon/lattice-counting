import Ellipse.Construction
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

namespace Ellipse
open Finset
set_option autoImplicit false

open Data
open scoped Classical
noncomputable section

def disk (a b c : ℤ) := {z : ℤ × ℤ | a*z.1^2 + b*z.2^2 ≤ c}
def oracle (a b c : ℤ) := (disk a b c).ncard

def radius (d : Data) (D u : ℤ) : ℤ := (d.b*d.A^2-2*d.A*d.s+u)*D
def count (d : Data) (D j lo hi : ℤ) : ℕ :=
  oracle (2*d.A*D+j) (d.b*D) (radius d D hi) -
    oracle (2*d.A*D+j) (d.b*D) (radius d D lo-1)

def legal (d : Data) (D j lo hi : ℤ) : Prop :=
  0 < 2*d.A*D+j ∧ 0 < d.b*D ∧ 0 < radius d D lo-1 ∧ radius d D lo-1 < radius d D hi

def interval (d : Data) (t : ℚ) (lo hi : ℤ) :=
  {z : ℤ × ℤ | (lo:ℚ) ≤ d.E t z.1 z.2 ∧ d.E t z.1 z.2 ≤ (hi:ℚ)}

def trial (d : Data) (M j : ℤ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, count d (M*p) (j*p-2*d.H*M) (-4*d.H) (-d.H) = 0

def countLaw : Prop :=
  ∀ (d : Data) (D j lo hi : ℤ), Valid d → 0 < D → -D ≤ j → j ≤ D →
    -4*d.H ≤ lo → lo ≤ hi → legal d D j lo hi ∧
    (interval d ((j:ℚ)/D) lo hi).Finite ∧
    count d D j lo hi = (interval d ((j:ℚ)/D) lo hi).ncard

def trialLaw : Prop :=
  ∀ (d : Data) (M j : ℤ) (P : Finset ℕ), Valid d → 0 ≤ j → j < M → d.covers P →
    (∀ p ∈ P, legal d (M*p) (j*p-2*d.H*M) (-4*d.H) (-d.H)) ∧
    (trial d M j P ↔ j ∉ rejects d M P)

def oracleLaw : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℕ) (g b h : ℕ) (q : PathSum.Label n → ℕ)
    (u : PathSum.Label n → ℤ) (D e : ℤ), PathSum.Record v g b (2*h) 1 3 q u D e →
    let d := system b h
    let M := meshSize d
    let P := tests d
    0 < M ∧ M ≤ (2:ℤ)^(769+128*length b) ∧ P.card ≤ 385+65*length b ∧
    4*(((Ico 0 M).filter (fun j => ¬trial d M j P)).card:ℤ) ≤ M ∧
    ∀ j ∈ Ico 0 M, legal d M j 0 d.H ∧
      (∀ p ∈ P, legal d (M*p) (j*p-2*d.H*M) (-4*d.H) (-d.H)) ∧
      (trial d M j P → count d M j 0 d.H =
        4*Nat.card {I : Finset (Fin n) // ∑ i ∈ I, v i = g})

end

end Ellipse
