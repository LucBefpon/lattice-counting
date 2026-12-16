import Ridge.Statement
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The top forward difference of a product of affine functions

The identity uses no division and no field interpolation. It suffices for the
small-data reduction, where the scale stays fixed throughout the difference.
-/

namespace Ridge
set_option autoImplicit false
open Finset

theorem diff_congr {f g : ℕ → ℤ} (m r : ℕ)
    (h : ∀ t, r ≤ t → t ≤ r+m → f t = g t) : diff m f r = diff m g r := by
  induction m generalizing r with
  | zero => exact h r le_rfl le_rfl
  | succ m ih =>
    rw [diff, diff, ih (r+1) (by intro t ht ht'; exact h t (by omega) (by omega)),
      ih r (by intro t ht ht'; exact h t ht (by omega))]

theorem diff_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℤ) (m r : ℕ) :
    diff m (fun t => ∑ i ∈ s, f i t) r = ∑ i ∈ s, diff m (f i) r := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    simp only [diff, ih, sum_sub_distrib]

private theorem diff_linear (a b : ℤ) (f : ℕ → ℤ) (m r : ℕ) :
    diff (m+1) (fun t => (a + (t : ℤ)*b)*f t) r =
      (a+(r : ℤ)*b)*diff (m+1) f r + ((m : ℤ)+1)*b*diff m f (r+1) := by
  induction m generalizing r with
  | zero =>
    simp only [diff, Int.natCast_add, Int.natCast_one, Int.natCast_zero]
    ring
  | succ m ih =>
    rw [diff, ih, ih]
    simp only [diff, Int.natCast_succ]
    ring

theorem diff_product {α : Type*} (s : Finset α) (a b : α → ℤ) :
    ∀ r, diff s.card (fun t => ∏ i ∈ s, (a i + (t : ℤ)*b i)) r =
      (s.card.factorial : ℤ) * ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r
    simp [diff]
  | @insert i s hi ih =>
    intro r
    simp only [card_insert_of_notMem hi, prod_insert hi, diff_linear]
    have zero : diff (s.card+1) (fun t => ∏ j ∈ s, (a j + (t : ℤ)*b j)) r = 0 := by
      rw [diff, ih, ih, sub_self]
    rw [zero, ih, Nat.factorial_succ, Int.natCast_mul, Int.natCast_succ]
    ring

end Ridge
