import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary bit-length utilities and rational denominator bounds

All lemmas use only Lean core `Nat.log2` and modules already present in the
transitive closure of `Threshold.Waves` and `Verifier.Universal`.
-/

namespace Followup
set_option autoImplicit false
open Finset

/-- Binary bit-length of a natural number: `⌊log₂ n⌋ + 1` for `n ≥ 1`, and `1` for `n = 0`. -/
def bitLen (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Binary bit-length of the magnitude of an integer. -/
def intBitLen (z : ℤ) : ℕ := bitLen z.natAbs

theorem bitLen_pos (n : ℕ) : 0 < bitLen n := Nat.succ_pos _

theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  unfold bitLen
  rw [Nat.log2_def]
  split
  next h =>
    have ih := lt_two_pow_bitLen (n / 2)
    unfold bitLen at ih
    rw [pow_succ']
    omega
  next h =>
    simp only [zero_add, pow_one]
    omega
decreasing_by exact Nat.log2_terminates _ ‹_›

theorem two_pow_log2_le {n : ℕ} (hn : 0 < n) : 2 ^ Nat.log2 n ≤ n := by
  rw [Nat.log2_def]
  split
  next h =>
    have h2 : 0 < n / 2 := by omega
    have ih := two_pow_log2_le h2
    rw [pow_succ']
    omega
  next h =>
    simp only [pow_zero]
    omega
decreasing_by exact Nat.log2_terminates _ ‹_›

theorem bitLen_le_of_lt_two_pow {n k : ℕ} (hk : 0 < k) (h : n < 2 ^ k) : bitLen n ≤ k := by
  unfold bitLen
  by_cases hn : n = 0
  · subst hn
    have h0 : Nat.log2 0 = 0 := by rw [Nat.log2_def]; simp
    omega
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hle : 2 ^ Nat.log2 n < 2 ^ k := lt_of_le_of_lt (two_pow_log2_le hpos) h
    have hlt : Nat.log2 n < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hle
    omega

theorem bitLen_mono {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b :=
  bitLen_le_of_lt_two_pow (bitLen_pos b) (lt_of_le_of_lt h (lt_two_pow_bitLen b))

theorem bitLen_zero : bitLen 0 = 1 := by
  unfold bitLen
  rw [Nat.log2_def]
  simp

theorem bitLen_one : bitLen 1 = 1 := by
  unfold bitLen
  rw [Nat.log2_def]
  simp

theorem bitLen_two_pow (k : ℕ) : bitLen (2 ^ k) = k + 1 := by
  apply le_antisymm
  · exact bitLen_le_of_lt_two_pow (Nat.succ_pos k) (by rw [pow_succ']; have : 0 < 2 ^ k := pow_pos (by decide) k; omega)
  · have h : 2 ^ k < 2 ^ bitLen (2 ^ k) := lt_two_pow_bitLen (2 ^ k)
    have hlt : k < bitLen (2 ^ k) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    omega

theorem bitLen_mul (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  apply bitLen_le_of_lt_two_pow (by have := bitLen_pos a; omega)
  rw [pow_add]
  exact Nat.mul_lt_mul'' (lt_two_pow_bitLen a) (lt_two_pow_bitLen b)

theorem bitLen_pow (a k : ℕ) (hk : 0 < k) : bitLen (a ^ k) ≤ k * bitLen a := by
  apply bitLen_le_of_lt_two_pow (Nat.mul_pos hk (bitLen_pos a))
  rw [mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (lt_two_pow_bitLen a) (Nat.ne_of_gt hk)

theorem bitLen_pow_le (a k : ℕ) : bitLen (a ^ k) ≤ k * bitLen a + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [bitLen_one]
  · exact (bitLen_pow a k hk).trans (Nat.le_succ _)

theorem bitLen_add (a b : ℕ) : bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 := by
  apply bitLen_le_of_lt_two_pow (Nat.succ_pos _)
  have ha : a < 2 ^ max (bitLen a) (bitLen b) :=
    lt_of_lt_of_le (lt_two_pow_bitLen a) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ max (bitLen a) (bitLen b) :=
    lt_of_lt_of_le (lt_two_pow_bitLen b) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ']
  omega

theorem bitLen_add_le (a b : ℕ) : bitLen (a + b) ≤ bitLen a + bitLen b := by
  have h := bitLen_add a b
  have ha := bitLen_pos a
  have hb := bitLen_pos b
  omega

theorem bitLen_succ (a : ℕ) : bitLen (a + 1) ≤ bitLen a + 1 := by
  have h := bitLen_add a 1
  rw [bitLen_one] at h
  have ha := bitLen_pos a
  omega

theorem bitLen_le_succ (n : ℕ) : bitLen n ≤ n + 1 := by
  unfold bitLen
  have := Nat.log2_le_self n
  omega

theorem bitLen_of_le_pow {n B k : ℕ} (hk : 0 < k) (h : n ≤ B ^ k) :
    bitLen n ≤ k * bitLen B :=
  (bitLen_mono h).trans (bitLen_pow B k hk)

theorem bitLen_list_prod_le (xs : List ℕ) :
    bitLen xs.prod ≤ (xs.map bitLen).sum + 1 := by
  induction xs with
  | nil => simp [bitLen_one]
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have h1 := bitLen_mul x xs.prod
    omega

theorem intBitLen_ofNat (n : ℕ) : intBitLen (n : ℤ) = bitLen n := by
  simp [intBitLen]

theorem intBitLen_mono {z : ℤ} {n : ℕ} (h : z.natAbs ≤ n) : intBitLen z ≤ bitLen n :=
  bitLen_mono h

theorem intBitLen_nonneg_le {z : ℤ} {n : ℕ} (h0 : 0 ≤ z) (h : z ≤ (n : ℤ)) :
    intBitLen z ≤ bitLen n :=
  bitLen_mono (by omega)

/-- If `(M : ℚ) * q` is an integer for `M > 0`, then `q.den ∣ M`. -/
theorem rat_den_dvd_of_mul_int {q : ℚ} {M : ℕ} (h : ∃ z : ℤ, (M : ℚ) * q = z) :
    q.den ∣ M := by
  obtain ⟨z, hz⟩ := h
  have hq : (M : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have hd := Rat.den_mul_eq_num q
    calc
      (M : ℚ) * (q.num : ℚ) = (M : ℚ) * ((q.den : ℚ) * q) := by rw [hd]
      _ = (q.den : ℚ) * ((M : ℚ) * q) := by ring
      _ = (q.den : ℚ) * (z : ℚ) := by rw [hz]
      _ = (z : ℚ) * (q.den : ℚ) := by ring
  have hzi : (M : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hq
  have habs : M * q.num.natAbs = z.natAbs * q.den := by
    have := congrArg Int.natAbs hzi
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ M * q.num.natAbs := ⟨z.natAbs, by rw [habs, mul_comm]⟩
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

theorem rat_den_le_of_mul_int {q : ℚ} {M : ℕ} (hM : 0 < M)
    (h : ∃ z : ℤ, (M : ℚ) * q = z) : q.den ≤ M :=
  Nat.le_of_dvd hM (rat_den_dvd_of_mul_int h)

/-- If `|q| ≤ B` for a natural number `B`, then `q.num.natAbs ≤ B * q.den`. -/
theorem rat_num_natAbs_le {q : ℚ} {B : ℕ} (h : |q| ≤ (B : ℚ)) :
    q.num.natAbs ≤ B * q.den := by
  have hd : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
  have h1 : (q.num.natAbs : ℚ) = (q.den : ℚ) * |q| := by
    have h2 : |(q.num : ℚ)| = (q.num.natAbs : ℚ) := by
      rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
    rw [← h2, ← hd, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h3 : (q.num.natAbs : ℚ) ≤ (B : ℚ) * (q.den : ℚ) := by
    rw [h1, mul_comm (B : ℚ)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  exact_mod_cast h3

end Followup
