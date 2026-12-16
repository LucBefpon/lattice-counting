import Conic.Network
import Mathlib.Data.Int.GCD

namespace Conic
set_option autoImplicit false
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

def cofactor (d : α → ℕ) (i : α) : ℕ := ∏ j ∈ univ.erase i, d j

theorem attach (d : α → ℕ) (i : α) : (∏ j, d j) = d i * cofactor d i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem side (d : α → ℕ) {i j : α} (e : j ≠ i) : d i ∣ cofactor d j :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩)

theorem cancel (d : α → ℕ) (h : ∀ i j, i ≠ j → (d i).Coprime (d j)) (i : α)
    (z : ℤ) (hz : (d i : ℤ) ∣ (cofactor d i : ℤ) * z) : (d i : ℤ) ∣ z := by
  have hp : (d i).Coprime (cofactor d i) :=
    Nat.coprime_prod_right_iff.mpr fun j hj => h _ _ (Ne.symm (mem_erase.mp hj).1)
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hz
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_mul_left hz)

theorem merge (d : α → ℕ) (h : ∀ i j, i ≠ j → (d i).Coprime (d j)) (z : α → ℤ) :
    (↑(∏ j, d j) : ℤ) ∣ ∑ j, (cofactor d j : ℤ) * z j ↔
    ∀ i, (d i : ℤ) ∣ z i := by
  constructor
  · intro he i
    apply cancel d h i
    have h₁ : (d i : ℤ) ∣ ∑ j, (cofactor d j : ℤ) * z j :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem d (mem_univ i))) he
    have h₂ : (d i : ℤ) ∣ ∑ j ∈ univ.erase i, (cofactor d j : ℤ) * z j :=
      dvd_sum fun _ hj => dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (side d (mem_erase.mp hj).1)) _
    rw [←sum_erase_add _ _ (mem_univ i)] at h₁
    exact (dvd_add_right h₂).mp h₁
  · intro he
    refine dvd_sum fun i _ => ?_
    rw [attach d i,Nat.cast_mul,mul_comm (d i : ℤ)]
    exact mul_dvd_mul_left _ (he i)

end Conic
