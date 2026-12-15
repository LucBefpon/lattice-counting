import Threshold.Statement

/-!
# Reversals in a three-generator denumerant

The last amount at an exact multiplicity is required to exist.  Quantifying
over all integers includes the usual value −1 for the last gap of a system
with a coin of value one. Negative amounts have no representations.
-/

namespace Reversal
set_option autoImplicit false

def f (a b c t : ℤ) := (Threshold.coins a b c t).card

def Last (a b c : ℤ) (k : ℕ) (t : ℤ) : Prop :=
  f a b c t = k ∧ ∀ s : ℤ, t < s → f a b c s ≠ k

def Drop (a b c : ℤ) (k : ℕ) : Prop :=
  ∃ t u : ℤ, Last a b c k t ∧ Last a b c (k+1) u ∧ u < t

def Primitive (a b c : ℤ) : Prop :=
  ∃ x y z : ℤ, x*a + y*b + z*c = 1

def Pairwise (a b c : ℤ) : Prop :=
  a.gcd b = 1 ∧ a.gcd c = 1 ∧ b.gcd c = 1

def Irredundant (a b c : ℤ) : Prop :=
  ∀ x y : ℤ, 0 ≤ x → 0 ≤ y →
    a ≠ b*x+c*y ∧ b ≠ a*x+c*y ∧ c ≠ a*x+b*y

def statement : Prop :=
  (∀ (a b c : ℤ) (k : ℕ), 0 < a → 0 < b → 0 < c →
      Primitive a b c → Drop a b c k → 14 ≤ k) ∧
  (Primitive 8 9 15 ∧ Irredundant 8 9 15 ∧ Last 8 9 15 14 172 ∧ Last 8 9 15 15 169) ∧
  (∀ (a b c : ℤ) (k : ℕ), 1 < a → a < b → b < c → Pairwise a b c →
      Drop a b c k → k ≤ 14 → a=3 ∧ b=5 ∧ c=8 ∧ k=14) ∧
  (∀ (a b c : ℤ) (k : ℕ), 0 < a → a ≤ b → b ≤ c →
      Pairwise a b c → Drop a b c k → c ≤ 2*(k : ℤ) + 1)

end Reversal
