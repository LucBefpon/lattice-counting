import Conic.Rule
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace Conic
set_option autoImplicit false
open Finset

theorem zero_digits {M : ℤ} (hM : 0 < M) (k : ℕ) (c : Seq)
    (hs : ∀ i, i < k → |c i| < M)
    (hd : M^k ∣ ∑ i ∈ range k, M^i*c i) : ∀ i, i < k → c i = 0 := by
  induction k generalizing c with
  | zero => intro i hi; omega
  | succ k ih =>
    have eq : ∑ i ∈ range (k+1), M^i*c i =
        M * (∑ j ∈ range k, M^j*c (j+1)) + c 0 := by
      rw [sum_range_succ',pow_zero,one_mul,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [pow_succ',mul_assoc]
    obtain ⟨r,hr⟩ := hd
    rw [eq,pow_succ',mul_assoc] at hr
    have hh : M ∣ c 0 := by
      rw [eq_sub_of_add_eq' hr]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hz : c 0 = 0 := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
      (abs_nonneg _) (hs 0 (by omega)) ((dvd_abs _ _).mpr hh))
    rw [hz,add_zero] at hr
    have hd' : M^k ∣ ∑ j ∈ range k, M^j*c (j+1) :=
      ⟨r,mul_left_cancel₀ hM.ne' hr⟩
    rintro (_ | i) hi
    · exact hz
    · exact ih (fun j => c (j+1)) (fun j hj => hs _ (by omega)) hd' i (by omega)

theorem common {k : ℕ} {m : ℕ → ℕ} {r : Seq}
    (he : ∀ i, i ≤ k → r k * (m i : ℤ) = r i * (m k : ℤ)) :
    (m k : ℤ) ∣ r k * (↑((range (k+1)).gcd m : ℕ) : ℤ) := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  have hh : m k ∣ (range (k+1)).gcd (fun i => (r k).natAbs * m i) := by
    apply Finset.dvd_gcd
    intro i hi
    have h := congrArg Int.natAbs (he i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    exact ⟨(r i).natAbs,h.trans (mul_comm _ _)⟩
  simpa [Finset.gcd_mul_left] using hh

theorem synchronize : syncLaw := by
  intro k M Q m r z hM hQ h hs hd
  have hz : ∀ i, i ≤ k → z i = z k := by
    intro i hi
    rcases hi.eq_or_lt with e | hi
    · rw [e]
    · exact sub_eq_zero.mp (zero_digits hM k (fun j => z j-z k) hs hd i hi)
  have he : ∀ i, i ≤ k → r k * (m i : ℤ) = r i * (m k : ℤ) := by
    intro i hi
    apply mul_right_cancel₀ hQ
    calc
      _ = (r k * Q) * (m i : ℤ) := by ring
      _ = (r i * Q) * (m k : ℤ) := by
        rw [← (h k le_rfl).2.2, ← (h i hi).2.2, hz i hi]
        ring
      _ = _ := by ring
  let g : ℤ := (↑((range (k+1)).gcd m : ℕ) : ℤ)
  have hm : (m k : ℤ) ≠ 0 := by exact_mod_cast (h k le_rfl).1.ne'
  have hg : g ≠ 0 := by
    have hg' : (range (k+1)).gcd m ≠ 0 :=
      gcd_ne_zero_iff.mpr ⟨k,mem_range.mpr (by omega),(h k le_rfl).1.ne'⟩
    unfold g
    exact_mod_cast hg'
  obtain ⟨t,ht⟩ := common he
  change r k * g = m k * t at ht
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · intro ht0
    exact mul_ne_zero (h k le_rfl).2.1 hg (by rw [ht,ht0,mul_zero])
  · intro i hi
    apply mul_left_cancel₀ hm
    change (m k : ℤ) * (r i * g) = _
    calc
      _ = (r i * (m k : ℤ))*g := by ring
      _ = (r k * g)*(m i : ℤ) := by rw [←he i hi]; ring
      _ = _ := by rw [ht]; ring
  · rintro t' ⟨_,hh⟩
    apply mul_right_cancel₀ hm
    rw [← hh k le_rfl]
    exact ht.trans (mul_comm _ _)

end Conic
