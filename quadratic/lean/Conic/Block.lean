import Conic.Certificate
import Conic.Sync

namespace Conic
set_option autoImplicit false
open Finset

variable {k n : ℕ} {G : Gr n} {D : Book k n}

theorem read_at {α : Type} [Zero α] (f : Pos k → α) {i : ℕ} (hi : i ≤ k) :
    read f i = f ⟨i,Nat.lt_succ_of_le hi⟩ := dite_eq_left (Nat.lt_succ_of_le hi)

@[simp] theorem read_val {α : Type} [Zero α] (f : Pos k → α) (i : Pos k) :
    read f i.val = f i := by rw [read_at f (Nat.lt_succ_iff.mp i.isLt)]

theorem gcd_read (m : Pos k → ℕ) :
    (range (k+1)).gcd (read m) = univ.gcd m := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro i _
    have hd := Finset.gcd_dvd (s := range (k+1)) (f := read m)
      (mem_range.mpr i.isLt)
    simpa only [read_val] using hd
  · apply Finset.dvd_gcd
    intro i hi
    rw [read_at m (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    exact Finset.gcd_dvd (mem_univ _)

theorem replace_word (M : ℤ) (x z : Pos k → ℤ)
    (he : ∀ i, x i ≡ z i [ZMOD M^k]) :
    word k M (read x) ≡ word k M (read z) [ZMOD M^k] := by
  rw [Int.modEq_iff_dvd,word,word,←sum_sub_distrib]
  apply dvd_sum
  intro i hi
  have hi' := (mem_range.mp hi).le
  rw [←mul_sub,read_at x hi',read_at x le_rfl,read_at z hi',read_at z le_rfl]
  exact dvd_mul_of_dvd_right ((he _).sub (he _)).dvd _

theorem same_word {M : ℤ} (x z : Pos k → ℤ)
    (he : ∀ i, x i ≡ z i [ZMOD M^k]) (hz : ∀ i j, z i = z j) :
    M^k ∣ word k M (read x) := by
  apply Int.modEq_zero_iff_dvd.mp
  have h : word k M (read z) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [read_at z (mem_range.mp hi).le,read_at z le_rfl,hz _ ⟨k,by omega⟩,sub_self,mul_zero]
  have ht := replace_word M x z he
  rwa [h] at ht

theorem block_sync {M Q : ℤ} (m : Pos k → ℕ) (r x z : Pos k → ℤ)
    (hm : 0 < M) (hq : Q ≠ 0)
    (hr : ∀ i, 0 < m i ∧ r i ≠ 0 ∧ z i * (m i : ℤ) = r i * Q)
    (he : ∀ i, x i ≡ z i [ZMOD M^k])
    (hb : ∀ i j, |z i - z j| < M) (hw : M^k ∣ word k M (read x)) :
    ∃ t : ℤ, t ≠ 0 ∧ ∀ i, r i * (↑(univ.gcd m : ℕ) : ℤ) = t * (m i : ℤ) := by
  have h := Int.modEq_zero_iff_dvd.mp
    ((replace_word M x z he).symm.trans (Int.modEq_zero_iff_dvd.mpr hw))
  obtain ⟨t,⟨ht,hg⟩,_⟩ :=
    synchronize k M Q (read m) (read r) (read z) hm hq
      (by intro j hj; rw [read_at m hj,read_at r hj,read_at z hj]; exact hr _)
      (by intro j hj; rw [read_at z hj.le,read_at z le_rfl]; exact hb _ _) h
  refine ⟨t,ht,?_⟩
  intro i
  simpa only [gcd_read,read_val] using hg i.val (Nat.lt_succ_iff.mp i.isLt)

end Conic
