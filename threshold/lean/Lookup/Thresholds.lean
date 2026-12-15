import Lookup.Grid
import Mathlib.Order.Interval.Finset.Nat

/-!
# The triangle in the unit square

An upper triangle count is a floor. In the sum with its transpose the
weights of the two copies add to zero on the diagonal, including cases
where a shift is an integer.
-/

namespace Lookup
set_option autoImplicit false
open Finset

def gate (u v : ℚ) : ℚ := if 1 ≤ u+v then 1 else 0

variable {a b : ℕ} {u v : ℚ}

theorem gate_sum (ha : 0 < a) (x : ℚ) (hu : 0 ≤ u ∧ u < 1) :
    (∑ i ∈ range a, gate u (grid a x i)) = (⌊(a : ℚ)*u + Int.fract x⌋ : ℚ) := by
  let t := (a : ℚ)*u + Int.fract x
  have hp := pos_cast ha
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hp.le hu.1) (Int.fract_nonneg _)
  have hk : ⌊t⌋₊ ≤ a := by
    have h : ⌊t⌋₊ < a+1 := by
      rw [Nat.floor_lt ht,Nat.cast_succ]
      unfold t
      linarith [Int.fract_lt_one x,mul_lt_mul_of_pos_left hu.2 hp]
    omega
  have eq : ((range a).filter (fun i => 1 ≤ u + grid a x i)) = Ico (a-⌊t⌋₊) a := by
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    by_cases h : i < a
    · have e : a-⌊t⌋₊ ≤ i ↔ a-i ≤ ⌊t⌋₊ := by omega
      rw [e,Nat.le_floor_iff ht,Nat.cast_sub h.le]
      have step : 1 ≤ u + grid a x i ↔ (a : ℚ)-i ≤ t := by
        rw [grid, ←sub_le_iff_le_add',le_div_iff₀ hp]
        unfold t
        constructor <;> intro c <;> linarith
      rw [step]
      exact and_comm
    · exact ⟨fun h' => (h h'.1).elim,fun h' => (h h'.2).elim⟩
  unfold gate
  rw [sum_boole,eq,Nat.card_Ico,Nat.sub_sub_self hk]
  rw [←Int.cast_natCast, Int.natCast_floor_eq_floor ht]

def cell (u v : ℚ) := lin u * (u - gate u v)

theorem decompose (ha : 0 < a) (x : ℚ) (hu : 0 ≤ u ∧ u < 1) :
    lin u * tooth (a*u+x) =
      lin u * tooth x + ∑ i ∈ range a, cell u (grid a x i) := by
  have e : Int.fract (a*u+x) = Int.fract (a*u+Int.fract x) := by
    rw [show a*u+Int.fract x = (a*u+x) - (⌊x⌋ : ℚ) by exact (add_sub_assoc _ _ _).symm,
      Int.fract_sub_intCast]
  simp only [cell,←mul_sum,sum_sub_distrib,gate_sum ha x hu,sum_const,card_range,nsmul_eq_mul]
  have ef : Int.fract ((a : ℚ)*u+Int.fract x) = a*u+Int.fract x - (⌊a*u+Int.fract x⌋ : ℚ) := rfl
  rw [tooth,e,ef,tooth]
  unfold lin
  ring

theorem triangle_identity (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1) :
    2*(cell u v + cell v u) = quad u + quad v - 2*lin u * lin v + bern (u+v) := by
  have exchange : gate v u = gate u v := by unfold gate; rw [add_comm]
  rw [cell,cell,exchange]
  by_cases h : 1 ≤ u+v
  · have e : Int.fract (u+v) = u+v-1 := by
      rw [← Int.fract_sub_one]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    unfold gate bern
    rw [ite_eq_left h,e]
    unfold lin quad
    ring
  · have e : Int.fract (u+v) = u+v :=
      Int.fract_eq_self.mpr ⟨add_nonneg hu.1 hv.1,lt_of_not_ge h⟩
    unfold gate bern
    rw [ite_eq_right h,e]
    unfold lin quad
    ring

theorem ded_split (ha : 0 < a) (x y : ℚ) (hb : 0 < b) :
    ded a b x y = tooth y * tooth x +
      ∑ j ∈ range b, ∑ i ∈ range a, cell (grid b y j) (grid a x i) := by
  unfold ded
  rw [←grid_lin hb y, sum_mul, ←sum_add_distrib]
  exact sum_congr rfl fun j hj => decompose ha x (grid_bounds y j hj)

end Lookup
