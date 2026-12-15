import Lookup.Periodic
import Lookup.Thresholds

/-! Reciprocity by summation on the two finite grids. -/

namespace Lookup
set_option autoImplicit false
open Finset

variable {a b : ℕ}

theorem off_diagonal (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (x y : ℚ) :
    2 * ((∑ j ∈ range b, ∑ i ∈ range a, cell (grid b y j) (grid a x i)) +
      ∑ i ∈ range a, ∑ j ∈ range b, cell (grid a x i) (grid b y j)) =
    (a : ℚ)/b * bern y + (b : ℚ)/a * bern x - 2*tooth x * tooth y +
      bern ((b : ℚ)*x + (a : ℚ)*y)/(a*b) := by
  rw [sum_comm (s := range b) (t := range a)]
  calc
    _ = ∑ i ∈ range a, ∑ j ∈ range b,
        (quad (grid a x i) + quad (grid b y j) - 2*lin (grid a x i)*lin (grid b y j) +
          bern (grid a x i + grid b y j)) := by
      rw [←sum_add_distrib,mul_sum]
      refine sum_congr rfl (fun i hi => ?_)
      rw [←sum_add_distrib,mul_sum]
      refine sum_congr rfl (fun j hj => ?_)
      rw [add_comm (cell _ _)]
      exact triangle_identity (grid_bounds x i hi) (grid_bounds y j hj)
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
        ←mul_sum,←sum_mul,grid_quad ha,grid_quad hb,grid_lin ha,grid_lin hb,
        mixed ha hb hab]
      ring

theorem solution : statement := by
  intro a b x y ha hb hab
  rw [ded_split ha x y hb, ded_split hb y x ha]
  linarith only [off_diagonal ha hb hab x y]

/-- Reducing a Euclidean quotient moves the shift to the other argument. -/
theorem euclidean (ha : 0 < a) (r q : ℕ) (x y : ℚ) :
    ded (r+q*a) a y x = ded r a (y+q*x) x := by
  unfold ded
  refine sum_congr rfl (fun i _ => ?_)
  have h := (pos_cast ha).ne'
  have e : ((↑(r+q*a : ℕ) : ℚ) * grid a x i + y) =
      (r * grid a x i + (y+q*x)) + (((q : ℤ)*((i : ℤ)-⌊x⌋) : ℤ) : ℚ) := by
    simp only [grid, Int.fract, Nat.cast_add, Nat.cast_mul, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    field_simp
    ring
  rw [e,tooth,Int.fract_add_intCast]
  rfl

end Lookup
