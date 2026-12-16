import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Finite, rational reciprocity for shifted Dedekind sums

Both factors use fractional part minus one half at every argument.
In particular an integral argument has value minus one half. Threshold
ties in the proof then have cancelling weights.
-/

namespace Lookup
set_option autoImplicit false
open Finset

def lin (u : ℚ) : ℚ := u - 1/2
def quad (u : ℚ) : ℚ := u^2 - u + 1/6
def tooth (u : ℚ) : ℚ := lin (Int.fract u)
def bern (u : ℚ) : ℚ := quad (Int.fract u)
def grid (b : ℕ) (y : ℚ) (j : ℕ) : ℚ := ((j : ℚ) + Int.fract y) / b

def ded (a b : ℕ) (x y : ℚ) : ℚ :=
  ∑ j ∈ range b, lin (grid b y j) * tooth (a * grid b y j + x)

def statement : Prop :=
  ∀ (a b : ℕ) (x y : ℚ), 0 < a → 0 < b → Nat.Coprime a b →
    2 * (ded a b x y + ded b a y x) =
      2 * tooth x * tooth y + (a : ℚ)/b * bern y + (b : ℚ)/a * bern x +
        bern ((b : ℚ)*x + (a : ℚ)*y) / (a*b)

end Lookup
