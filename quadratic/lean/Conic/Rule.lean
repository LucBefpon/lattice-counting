import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Integer products under a congruence

The quotient stream q is read up to length l. Tail values b are
initialized at b l = b (l+1) = 1. The shifted prefix p j is U (j−1).
Line j has integral coordinates ((−1)^j b (j+1), p (j+1)).
The second law expresses synchronization across k+1 positions.
-/

namespace Conic
set_option autoImplicit false
open Finset

abbrev Seq := ℕ → ℤ

def valid (l : ℕ) (q b p : Seq) : Prop :=
  b l = 1 ∧ b (l+1) = 1 ∧ p 0 = 0 ∧ p 1 = 1 ∧
  ∀ i, i < l → 0 < q i ∧ b i = q i * b (i+1) + b (i+2) ∧
    p (i+2) = q i * p (i+1) + p i

def first (b : Seq) (j : ℕ) : ℤ := (-1)^j * b (j+1)

def price (b p : Seq) (j : ℕ) : ℤ := b (j+1) * p (j+1)

def ray (b p : Seq) (x y : ℤ) (j : ℕ) : Prop :=
  ∃ r : ℤ, r ≠ 0 ∧ x = r * first b j ∧ y = r * p (j+1)

def smallProducts : Prop :=
  ∀ (l : ℕ) (q b p : Seq), valid l q b p →
    (∀ i, i < l → 0 < price b p i ∧
      b 0 ∣ first b i - b 1 * p (i+1) ∧
      q i * price b p i ≤ b 0 ∧ b 0 ≤ (q i + 2) * price b p i) ∧
    (∀ x y : ℤ, x ≠ 0 → y ≠ 0 → b 0 ∣ x - b 1 * y →
      4*|x*y| < b 0 → ∃! j : ℕ, j < l ∧ ray b p x y j)

def word (k : ℕ) (M : ℤ) (z : Seq) : ℤ :=
  ∑ i ∈ range k, M^i * (z i - z k)

def syncLaw : Prop :=
  ∀ (k : ℕ) (M Q : ℤ) (m : ℕ → ℕ) (r z : Seq),
    0 < M → Q ≠ 0 →
    (∀ i, i ≤ k → 0 < m i ∧ r i ≠ 0 ∧ z i * (m i : ℤ) = r i * Q) →
    (∀ i, i < k → |z i-z k| < M) → M^k ∣ word k M z →
    ∃! t : ℤ, t ≠ 0 ∧
      ∀ i, i ≤ k → r i * (↑((range (k+1)).gcd m : ℕ) : ℤ) = t * (m i : ℤ)

end Conic
