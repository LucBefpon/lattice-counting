import Approx.TranslationGrid

/-!
# Exact formulae for closed and right-limit counts

For the closed grid count the two endpoint sawteeth are added.
For the right limit the lower one changes sign. Their difference
is exactly the number of complete periods of the lower slope.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup Threshold

variable {N a b L : ℕ} {u : ℤ}

theorem tooth_period (a b L : ℕ) (s : ℚ) (z : ℤ) :
    toothSum a b L (s+z) = toothSum a b L s := by
  unfold toothSum
  refine sum_congr rfl fun i _ => ?_
  rw [← add_assoc]
  exact congrArg lin (Int.fract_add_intCast _ _)

theorem whole_periods (hN : 0 < N) (ha : Nat.Coprime a N)
    (hL : N ∣ L) (z : ℤ) :
    toothSum a N L ((z : ℚ)/N) = -(L : ℚ)/(2*N) := by
  obtain ⟨d,rfl⟩ := hL
  have hn := (pos_cast hN).ne'
  have h : ((a : ℚ)*(↑(N*d : ℕ)) / N) = ((↑(a*d : ℕ)) : ℚ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [prefix_identity hN ha, h, mul_div_cancel₀ _ hn]
  have he : ded a N ((z : ℚ)/N + (↑(a*d : ℕ))) 0 = ded a N ((z : ℚ)/N) 0 := by
    rw [ded_zero,ded_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_assoc]
    simp only [tooth, Int.fract_add_natCast]
  rw [he,sub_self,zero_add,tooth,lin,Int.fract_intCast]
  ring

theorem lower_periods (hN : 0 < N) (ha : Nat.Coprime 2 N) (hL : N ∣ L) (u : ℤ) :
    (∑ v ∈ range L, tooth (foot N u v)) = -(L : ℚ)/(2*N) := by
  rw [← whole_periods hN ha hL (-u)]
  refine sum_congr rfl fun v _ => ?_
  rw [foot,Nat.cast_ofNat,Int.cast_neg,sub_div,neg_div,sub_eq_add_neg]

theorem reverse_periods (hN : 0 < N) (ha : Nat.Coprime 2 N) (hL : N ∣ L) (u : ℤ) :
    (∑ v ∈ range L, tooth (-foot N u v)) = -(L : ℚ)/(2*N) := by
  rw [← whole_periods hN ha hL (u-2*((L : ℤ)-1))]
  unfold toothSum
  refine sum_bij (fun v _ => L-1-v) ?_ ?_ ?_ ?_
  · simp only [mem_range]; omega
  · simp only [mem_range]; omega
  · intro i hi
    have h := mem_range.mp hi
    exact ⟨L-1-i, mem_range.mpr (by omega),by omega⟩
  · intro v hv
    have h := mem_range.mp hv
    simp only [foot,Nat.cast_ofNat,Nat.cast_sub (by omega : v ≤ L-1),
      Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_one]
    congr 1
    ring

def initial (N a b L : ℕ) (u : ℤ) : ℚ :=
  (2*((L : ℚ)-1)-u)/N-(a : ℚ)*L/b+(a : ℚ)/b

def headTerm (N a b L : ℕ) : ℚ :=
  (2/(N : ℚ)-a/b)*L*((L : ℚ)-1)/2-(L : ℚ)/(2*N)

theorem upper_periods (N a b L : ℕ) (u : ℤ) :
    (∑ v ∈ range L, tooth (peak N a b L u v)) = toothSum a b L (initial N a b L u) := by
  refine sum_congr rfl fun v _ => ?_
  unfold peak initial
  congr 1
  ring

theorem sum_indices (L : ℕ) :
    (∑ v ∈ range L, (v : ℚ)) = (L : ℚ)*((L : ℚ)-1)/2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem widths (N a b L : ℕ) :
    (∑ v ∈ range L, (2/(N : ℚ)-a/b)*((L : ℚ)-1-v)) =
      (2/(N : ℚ)-a/b)*L*((L : ℚ)-1)/2 := by
  rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_indices]
  ring

def rightCount (N a b L : ℕ) (u : ℤ) : ℤ :=
  ∑ v ∈ range L, (⌊peak N a b L u v⌋-⌊foot N u v⌋)

theorem right_formula (hN : 0 < N) (ha : Nat.Coprime 2 N) (hL : N ∣ L)
    (a b : ℕ) (u : ℤ) :
    (rightCount N a b L u : ℚ) = headTerm N a b L - toothSum a b L (initial N a b L u) := by
  have h (v : ℕ) : ((↑(⌊peak N a b L u v⌋-⌊foot N u v⌋ : ℤ)) : ℚ) =
      (2/(N : ℚ)-a/b)*((L : ℚ)-1-v)-tooth (peak N a b L u v)+tooth (foot N u v) := by
    rw [← width N a b L v u]
    simp only [Int.cast_sub,tooth,lin,Int.fract]
    ring
  rw [rightCount, Int.cast_sum]
  simp only [h,sum_add_distrib,sum_sub_distrib]
  rw [widths,upper_periods,lower_periods hN ha hL,headTerm]
  ring

theorem closed_formula (hN : 0 < N) (ha : Nat.Coprime 2 N) (hL : N ∣ L)
    (hb : 0 < b) (hc : 0 < 2*(b : ℤ)-N*a) (hu : 0 ≤ u) :
    ((gridSites N a b L u).card : ℚ) =
      (rightCount N a b L u : ℚ)+(L : ℚ)/N := by
  rw [grid_card hN hb hc hu, Nat.cast_sum, right_formula hN ha hL]
  have h := sum_congr (s₁ := range L) rfl (fun v hv =>
    level_card hN hb hc (mem_range.mp hv) u)
  rw [h,sum_sub_distrib,sum_sub_distrib,widths,upper_periods,reverse_periods hN ha hL,headTerm]
  ring

end Approx.Translation
