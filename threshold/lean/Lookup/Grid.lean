import Lookup.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The first two moments on a uniformly spaced rational grid. -/

namespace Lookup
set_option autoImplicit false
open Finset

variable {n : ℕ}

theorem pos_cast (hn : 0 < n) : 0 < (n : ℚ) := by exact_mod_cast hn

theorem grid_bounds (x : ℚ) (i : ℕ) (hi : i ∈ range n) :
    0 ≤ grid n x i ∧ grid n x i < 1 := by
  have h := mem_range.mp hi
  have hp := pos_cast (Nat.zero_lt_of_lt h)
  have h₁ : (i : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast h
  unfold grid
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg x)) hp.le, ?_⟩
  rw [div_lt_iff₀ hp]
  linarith [Int.fract_lt_one x]

theorem indices (n : ℕ) : (∑ i ∈ range n, (i : ℚ)) = n*((n : ℚ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem squares (n : ℕ) :
    (∑ i ∈ range n, (i : ℚ)^2) = n*((n : ℚ)-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem divide_sum (f : ℕ → ℚ) (c : ℚ) (n : ℕ) :
    (∑ i ∈ range n, f i / c) = (∑ i ∈ range n, f i) / c := by
  simp only [div_eq_mul_inv,← sum_mul]

theorem grid_lin (hn : 0 < n) (x : ℚ) :
    (∑ i ∈ range n, lin (grid n x i)) = tooth x := by
  have np := (pos_cast hn).ne'
  simp only [lin,grid,tooth,sum_sub_distrib,divide_sum,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,indices]
  field_simp
  ring

theorem grid_quad (hn : 0 < n) (x : ℚ) :
    (∑ i ∈ range n, quad (grid n x i)) = bern x / n := by
  have np := (pos_cast hn).ne'
  simp only [grid,quad,bern,div_pow,add_sq,sum_add_distrib,sum_sub_distrib,divide_sum,
    ←sum_mul,←mul_sum,sum_const,card_range,nsmul_eq_mul,indices,squares]
  field_simp
  ring

theorem periodic_reduce (hn : 0 < n) (x : ℚ) :
    (∑ i ∈ range n, bern (((i : ℚ) + Int.fract x)/n)) = bern x/n := by
  rw [←grid_quad hn]
  refine sum_congr rfl (fun i hi => ?_)
  exact congrArg quad (Int.fract_eq_self.mpr (grid_bounds x i hi))

/-- Adding an integral period to a whole grid permutes its terms. -/
theorem grid_translate (hn : 0 < n) (x : ℚ) :
    (∑ i ∈ range n, bern (((i : ℚ) + (x+1))/n)) =
      ∑ i ∈ range n, bern (((i : ℚ) + x)/n) := by
  have hp := (pos_cast hn).ne'
  let f (i : ℕ) := bern (((i : ℚ) + x)/n)
  have h : f n = f 0 := by
    unfold f bern
    rw [add_div,div_self hp,add_comm,Int.fract_add_one,Nat.cast_zero,zero_add]
  have ht := sum_range_succ' f n
  rw [sum_range_succ,h] at ht
  refine Eq.trans ?_ (add_right_cancel ht).symm
  refine sum_congr rfl (fun i _ => ?_)
  unfold f
  rw [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : ℚ)]

theorem grid_periodic (hn : 0 < n) (x : ℚ) (hx : 0 ≤ x) :
    (∑ i ∈ range n, bern (((i : ℚ) + x)/n)) = bern x/n := by
  have h : ∀ t : ℕ, (∑ i ∈ range n, bern (((i : ℚ) + (Int.fract x + t))/n)) =
      bern x/n := by
    intro t
    induction t with
    | zero => rw [Nat.cast_zero,add_zero]; exact periodic_reduce hn x
    | succ t ih =>
      rw [Nat.cast_succ,←add_assoc,grid_translate hn,ih]
  have eq : Int.fract x + (⌊x⌋.toNat : ℚ) = x := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)]
    exact sub_add_cancel x _
  simpa only [eq] using h ⌊x⌋.toNat

end Lookup
