import Lookup.Reciprocity

/-!
# Sawtooth prefixes and the change of a shifted Dedekind sum

All arguments are rational. Endpoint ties use the convention of
Lookup.Statement throughout. The prefix length may exceed the period.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup

variable {a b : ℕ}

def toothSum (a b L : ℕ) (s : ℚ) : ℚ :=
  ∑ i ∈ range L, tooth ((a : ℚ)*i/b+s)

theorem tooth_translate (hb : 0 < b) (x : ℚ) :
    (∑ i ∈ range b, tooth (((i : ℚ) + (x+1))/b)) =
      ∑ i ∈ range b, tooth (((i : ℚ) + x)/b) := by
  let f (i : ℕ) := tooth (((i : ℚ)+x)/b)
  have h : f b = f 0 := by
    unfold f tooth
    rw [add_div, div_self (pos_cast hb).ne', add_comm, Int.fract_add_one,
      Nat.cast_zero, zero_add]
  have ht := sum_range_succ' f b
  rw [sum_range_succ, h] at ht
  refine Eq.trans ?_ (add_right_cancel ht).symm
  refine sum_congr rfl (fun i _ => ?_)
  unfold f
  rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℚ)]

theorem tooth_grid (hb : 0 < b) (x : ℚ) :
    (∑ i ∈ range b, tooth (((i : ℚ)+x)/b)) = tooth x := by
  let g (u : ℚ) := ∑ i ∈ range b, tooth (((i : ℚ)+u)/b)
  have ht (u : ℚ) (j : ℕ) : g (u+j) = g u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (tooth_translate hb (u+j)).trans ih
  have he : g x = g (Int.fract x) := by
    rcases le_total 0 ⌊x⌋ with h | h
    · have hz : Int.fract x + (⌊x⌋.toNat : ℚ) = x := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
        exact sub_add_cancel _ _
      have ee := ht (Int.fract x) ⌊x⌋.toNat
      rw [hz] at ee
      exact ee
    · have hz : x + ((-⌊x⌋).toNat : ℚ) = Int.fract x := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h), Int.cast_neg]
        exact (sub_eq_add_neg _ _).symm
      rw [← hz]
      exact (ht x _).symm
  apply he.trans
  rw [← grid_lin hb x]
  exact sum_congr rfl (fun i hi =>
    congrArg lin (Int.fract_eq_self.mpr (grid_bounds x i hi)))

theorem complete (hb : 0 < b) (hab : Nat.Coprime a b) (s : ℚ) :
    toothSum a b b s = tooth (b*s) := by
  rw [← tooth_grid hb (b*s), ← permute hb hab.symm
    (fun i => tooth (((i : ℚ)+b*s)/b))]
  refine sum_congr rfl (fun i _ => ?_)
  have he : (a : ℚ)*i/b+s = (((a*i : ℕ) : ℚ)+b*s)/b := by
    rw [Nat.cast_mul, add_div, mul_div_cancel_left₀ _ (pos_cast hb).ne']
  rw [he, remove_period hb]
  exact congrArg lin (Int.fract_add_natCast _ _)

theorem ded_zero (a b : ℕ) (s : ℚ) :
    ded a b s 0 = ∑ i ∈ range b, ((i : ℚ)/b-1/2)*tooth ((a : ℚ)*i/b+s) := by
  simp only [ded, grid, lin, Int.fract_zero, add_zero, mul_div_assoc]

theorem ded_step (hb : 0 < b) (hab : Nat.Coprime a b) (s : ℚ) :
    ded a b (s+a/b) 0 - ded a b s 0 = tooth s - tooth (b*s)/b := by
  let f (i : ℕ) := tooth ((a : ℚ)*i/b+s)
  let g (i : ℕ) := ((i : ℚ)/b-1/2)*f i - f i/b
  have hb' := (pos_cast hb).ne'
  have hf : f b = tooth s := by
    rw [show f b = tooth ((a : ℚ)*b/b+s) from rfl, mul_div_cancel_right₀ _ hb', add_comm]
    exact congrArg lin (Int.fract_add_natCast _ _)
  have hend : g b - g 0 = tooth s := by
    have hf0 : f 0 = tooth s := by simp [f]
    unfold g
    rw [hf, hf0, div_self hb', Nat.cast_zero, zero_div]
    ring
  have hbase : (∑ i ∈ range b, g i) = ded a b s 0 - tooth (b*s)/b := by
    rw [ded_zero, ← complete hb hab s]
    unfold g
    rw [sum_sub_distrib, divide_sum]
    rfl
  have hnext : (∑ i ∈ range b, g (i+1)) = ded a b (s+a/b) 0 := by
    rw [ded_zero]
    refine sum_congr rfl (fun i _ => ?_)
    unfold g f
    rw [Nat.cast_add, Nat.cast_one, show (a : ℚ)*(i+1)/b+s = a*i/b+(s+a/b) by ring]
    ring
  have hsum := sum_range_succ' g b
  rw [sum_range_succ, hbase, hnext] at hsum
  linarith only [hsum, hend]

theorem prefix_identity (hb : 0 < b) (hab : Nat.Coprime a b) (L : ℕ) (s : ℚ) :
    toothSum a b L s =
      ded a b (s+a*L/b) 0 - ded a b s 0 + (L : ℚ)/b*tooth (b*s) := by
  induction L with
  | zero => simp [toothSum]
  | succ L ih =>
    have h := ded_step hb hab (s+a*L/b)
    have he : tooth ((b : ℚ)*(s+a*L/b)) = tooth (b*s) := by
      have hb' := (pos_cast hb).ne'
      rw [show (b : ℚ)*(s+a*L/b) = b*s + ((↑(a*L : ℕ)) : ℚ) by
        rw [Nat.cast_mul]; field_simp]
      exact congrArg lin (Int.fract_add_natCast _ _)
    rw [he] at h
    rw [show toothSum a b (L+1) s = toothSum a b L s + tooth ((a : ℚ)*L/b+s) from
      sum_range_succ _ _, ih, Nat.cast_add, Nat.cast_one,
      show s+(a : ℚ)*(L+1)/b = s+a*L/b+a/b by ring, add_comm ((a : ℚ)*L/b) s]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]

theorem prefix_slide (a b L : ℕ) (s : ℚ) :
    toothSum a b L (s+a/b) = toothSum a b L s + tooth ((a : ℚ)*L/b+s) - tooth s := by
  let f (i : ℕ) := tooth ((a : ℚ)*i/b+s)
  have h := sum_range_succ' f L
  rw [sum_range_succ] at h
  have h' : toothSum a b L (s+a/b) = ∑ i ∈ range L, f (i+1) := by
    refine sum_congr rfl (fun i _ => ?_)
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hf0 : f 0 = tooth s := by simp [f]
  rw [h', ← hf0]
  exact eq_sub_of_add_eq h.symm

end Approx.Translation
