import Lookup.Chain

/-! Summation by parts and the single exceptional second difference on a circle. -/

namespace Lookup
set_option autoImplicit false
open Finset

variable {m : ℕ}

def cyc (m : ℕ) (x : ℤ) := bern ((x : ℚ)/m)

theorem cyc_period (hm : 0 < m) (x : ℤ) : cyc m (x+m) = cyc m x := by
  have hp := (pos_cast hm).ne'
  unfold cyc bern
  rw [Int.cast_add,Int.cast_natCast,add_div,div_self hp,Int.fract_add_one]

theorem bern_closed {x : ℚ} (hl : 0 ≤ x) (hu : x ≤ 1) : bern x = quad x := by
  rcases hu.eq_or_lt with rfl|h
  · have h := Int.fract_add_one (0 : ℚ)
    rw [zero_add,Int.fract_eq_self.mpr ⟨le_rfl,zero_lt_one⟩] at h
    unfold bern
    rw [h]
    unfold quad
    ring
  · exact congrArg quad (Int.fract_eq_self.mpr ⟨hl,h⟩)

theorem delta_quad (hm : 0 < m) (i : ℕ) (hi : i ∈ range m) :
    cyc m ((i : ℤ)+1) - 2 * cyc m i + cyc m ((i : ℤ)-1) =
      2/(m : ℚ)^2 - if i = 0 then 2/(m : ℚ) else 0 := by
  have h := mem_range.mp hi
  have hp := pos_cast hm
  have ha : (i : ℚ)+1 ≤ m := by exact_mod_cast h
  have hi' := (Nat.cast_nonneg (α := ℚ) i)
  have e₁ : cyc m ((i : ℤ)+1) = quad (((i : ℚ)+1)/m) := by
    rw [cyc,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact bern_closed (div_nonneg (by linarith) hp.le) ((div_le_iff₀ hp).mpr (by linarith))
  have e₂ : cyc m i = quad ((i : ℚ)/m) := by
    rw [cyc,Int.cast_natCast]
    exact bern_closed (div_nonneg hi' hp.le) ((div_le_iff₀ hp).mpr (by linarith))
  rw [e₁,e₂]
  by_cases hz : i = 0
  · subst i
    rw [ite_eq_left rfl,Nat.cast_zero,Nat.cast_zero,←cyc_period hm]
    have one : (1 : ℚ) ≤ m := by exact_mod_cast hm
    simp only [cyc,Int.cast_add,Int.cast_sub,Int.cast_zero,Int.cast_one,Int.cast_natCast]
    rw [bern_closed (div_nonneg (by linarith) hp.le) ((div_le_iff₀ hp).mpr (by linarith))]
    unfold quad
    field_simp
    ring
  · have one : (1 : ℚ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    rw [ite_eq_right hz,cyc,Int.cast_sub,Int.cast_natCast,Int.cast_one]
    rw [bern_closed (div_nonneg (by linarith) hp.le) ((div_le_iff₀ hp).mpr (by linarith))]
    unfold quad
    ring

def wraps (m : ℕ) (f : ℤ → ℚ) : Prop := ∀ i, f (i+m) = f i

theorem one_turn (f : ℤ → ℚ) (hf : wraps m f) (z : ℤ) :
    (∑ i ∈ range m, f ((i : ℤ)+z+1)) = ∑ i ∈ range m, f ((i : ℤ)+z) := by
  let g (i : ℕ) := f ((i : ℤ)+z)
  have h := sum_range_succ' g m
  have eq : g m = g 0 := by
    unfold g
    rw [add_comm,hf,Int.natCast_zero,zero_add]
  rw [sum_range_succ,eq] at h
  refine Eq.trans ?_ (add_right_cancel h).symm
  refine sum_congr rfl (fun i _ => ?_)
  unfold g
  rw [Int.natCast_add,Int.natCast_one]
  congr 1
  omega

theorem rotate (f : ℤ → ℚ) (hf : wraps m f) (z : ℕ) :
    (∑ i ∈ range m, f ((i : ℤ)+z)) = ∑ i ∈ range m, f i := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Int.natCast_succ]
    simp only [←add_assoc,one_turn f hf (z : ℤ),ih]

theorem transpose_shift (f g : ℤ → ℚ) (hf : wraps m f) (hg : wraps m g) :
    (∑ i ∈ range m, f ((i : ℤ)+1) * g i) = ∑ i ∈ range m, f i * g ((i : ℤ)-1) := by
  let h := fun j : ℤ => f j * g (j-1)
  have wh : wraps m h := by
    intro i
    unfold h
    rw [hf,show i + m - 1 = i-1 + m by omega,hg]
  simpa only [h,add_zero,add_sub_cancel_right] using one_turn h wh 0

theorem transpose_delta (f g : ℤ → ℚ) (hf : wraps m f) (hg : wraps m g) :
    (∑ i ∈ range m, (f ((i : ℤ)+1) - 2*f i + f ((i : ℤ)-1))*g i) =
      ∑ i ∈ range m, f i * (g ((i : ℤ)+1) - 2*g i + g ((i : ℤ)-1)) := by
  have eq := transpose_shift g f hg hf
  have eq' := transpose_shift f g hf hg
  simp only [add_mul,sub_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ←mul_assoc]
  have e : (∑ i ∈ range m, f ((i : ℤ)-1)*g i) =
      ∑ i ∈ range m, f i*g ((i : ℤ)+1) := by
    simpa only [mul_comm] using eq.symm
  have t : (∑ i ∈ range m, f i * 2 * g i) = 2 * ∑ i ∈ range m, f i*g i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq',e,t,mul_sum]
  ring

end Lookup
