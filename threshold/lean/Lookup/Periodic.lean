import Lookup.Grid

/-! Coprime multiplication on a fractional grid and the mixed Bernoulli sum. -/

namespace Lookup
set_option autoImplicit false
open Finset

variable {a b : ℕ}

theorem mod_inj (hab : Nat.Coprime a b) :
    Set.InjOn (fun i => b*i % a) ↑(range a) := by
  intro i hi j hj heq
  have h := Nat.ModEq.cancel_left_of_coprime hab (show b*i ≡ b*j [MOD a] from heq)
  exact h.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

theorem permute (ha : 0 < a) (hab : Nat.Coprime a b) (f : ℕ → ℚ) :
    (∑ i ∈ range a, f (b*i % a)) = ∑ i ∈ range a, f i := by
  have into : Set.MapsTo (fun i => b*i % a) ↑(range a) ↑(range a) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ ha)
  have sur := surjOn_of_injOn_of_card_le _ into (mod_inj hab) le_rfl
  refine sum_bij (fun i _ => b*i % a) (fun i hi => into hi)
    (fun _ hi _ hj he => mod_inj hab hi hj he) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i, hi, h⟩ := sur hj
  exact ⟨i,hi,h⟩

theorem remove_period (ha : 0 < a) (u : ℕ) (x : ℚ) :
    (((u : ℚ) + x)/a) = (((u%a : ℕ) : ℚ) + x)/a + ((u/a : ℕ) : ℚ) := by
  have h : ((u%a : ℕ) : ℚ) + (a : ℚ)*((u/a : ℕ) : ℚ) = u := by
    exact_mod_cast Nat.mod_add_div u a
  have hp := (pos_cast ha).ne'
  field_simp
  linarith

theorem stride_bern (ha : 0 < a) (hab : Nat.Coprime a b) (x : ℚ) (hx : 0 ≤ x) :
    (∑ i ∈ range a, bern (((b : ℚ) * i + x)/a)) = bern x/a := by
  rw [←grid_periodic ha x hx, ←permute ha hab (fun i => bern (((i : ℚ)+x)/a))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [←Nat.cast_mul,remove_period ha]
  exact congrArg quad (Int.fract_add_natCast _ _)

theorem fract_mix (a b : ℕ) (x y : ℚ) :
    Int.fract ((b : ℚ)*Int.fract x + (a : ℚ)*Int.fract y) =
      Int.fract ((b : ℚ)*x + (a : ℚ)*y) := by
  have e : (b : ℚ)*Int.fract x + (a : ℚ)*Int.fract y =
      (b : ℚ)*x + (a : ℚ)*y - (((b : ℤ)*⌊x⌋ + (a : ℤ)*⌊y⌋ : ℤ) : ℚ) := by
    simp only [Int.fract, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [e,Int.fract_sub_intCast]

theorem mixed (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (x y : ℚ) :
    (∑ i ∈ range a, ∑ j ∈ range b, bern (grid a x i + grid b y j)) =
      bern ((b : ℚ)*x + (a : ℚ)*y)/(a*b) := by
  have hp := (pos_cast ha).ne'
  have hq := (pos_cast hb).ne'
  let s := (b : ℚ)*Int.fract x + (a : ℚ)*Int.fract y
  have hs : 0 ≤ s := add_nonneg (mul_nonneg (pos_cast hb).le (Int.fract_nonneg x))
    (mul_nonneg (pos_cast ha).le (Int.fract_nonneg y))
  calc
    _ = ∑ i ∈ range a, bern (((b : ℚ) * i + s)/a)/b := by
      refine sum_congr rfl (fun i _ => ?_)
      have h : 0 ≤ ((b : ℚ)*i+s)/a :=
        div_nonneg (add_nonneg (mul_nonneg (pos_cast hb).le (Nat.cast_nonneg _)) hs)
          (pos_cast ha).le
      rw [←grid_periodic hb _ h]
      refine sum_congr rfl (fun j _ => ?_)
      apply congrArg bern
      unfold grid s
      field_simp
      ring
    _ = _ := by
      rw [divide_sum,stride_bern ha hab s hs]
      unfold s bern
      rw [fract_mix]
      ring

end Lookup
