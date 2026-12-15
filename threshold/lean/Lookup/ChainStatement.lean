import Lookup.Statement

/-!
# A table in one pair of coprime integers

A list of even-index Euclidean quotients, interleaved with quotients equal
to one, encodes a periodic table of mean zero. Entry z is stored as G(-z).
The denominator of the second Bernoulli correction is left in recursive
form, so the statement does not depend on any simplification of continuants.
-/

namespace Lookup
set_option autoImplicit false
open Finset

structure Code where
  a : ℕ
  b : ℕ
  gamma : ℚ

def combine (q : ℕ) (p : Code) : Code :=
  let a := p.a + p.b
  let b := p.b + q*a
  ⟨a, b, p.gamma + (q : ℚ)/((b : ℚ)*p.b)⟩

def chain (Q : ℕ → ℕ) (j : ℕ) : ℕ → Code
  | 0 => ⟨1,1,0⟩
  | n+1 => combine (Q j) (chain Q (j+1) n)

def periodic (m : ℕ) (G : ℤ → ℤ) : Prop := ∀ j : ℤ, G (j+m) = G j
def second (G : ℤ → ℤ) (j : ℤ) : ℤ := G (j+1) - 2*G j + G (j-1)

def tableStatement : Prop :=
  ∀ (m : ℕ) (G : ℤ → ℤ) (C : ℤ) (Q : ℕ → ℕ),
    0 < m → periodic m G → (∑ j ∈ range m, G j) = 0 →
    (∀ j, m ∣ Q j) →
    (∀ j, (Q j : ℤ) = C - m * second G j) →
    ∀ z : ℕ,
      let p := chain Q 0 m
      let y := 1/(m : ℚ)
      let t := ((z : ℚ)+1)/m
      0 < p.a ∧ 0 < p.b ∧ Nat.Coprime p.a p.b ∧
        2 * ded p.a p.b ((z : ℚ)/m) y =
          2 * tooth y * tooth t + ((p.a : ℚ)/p.b - m - 1) * bern y +
          (C : ℚ) * bern 0 / m - p.gamma * bern t + 2 * (G (-(z : ℤ)) : ℚ)

end Lookup
