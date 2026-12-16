import Ellipse.Disks
import Ellipse.Verified

namespace Ellipse
open Finset
set_option autoImplicit false

open Data
open scoped Classical
variable {d : Data} {j M : ℤ} {P : Finset ℕ}

theorem one_test (v : Valid d) (hj : 0 ≤ j) (hu : j < M)
    {p : ℕ} (hp : 2*d.H ≤ (p:ℤ)) :
    legal d (M*p) (j*p-2*d.H*M) (-4*d.H) (-d.H) ∧
    (count d (M*p) (j*p-2*d.H*M) (-4*d.H) (-d.H) = 0 ↔
        ∀ x y : ℤ, ¬d.check (slope M j 0 - 2*(d.H:ℚ)/p) x y) := by
  have h₀ := hpos v
  have h₁ : (0:ℤ) < p := by omega
  have h₂ : 0 < M := by omega
  have h₃ : -(M*(p:ℤ)) ≤ j*p-2*d.H*M := by
    linarith only [mul_nonneg hj h₁.le,mul_le_mul_of_nonneg_right hp h₂.le]
  have h₄ : j*p-2*d.H*M ≤ M*(p:ℤ) := by
    linarith only [mul_le_mul_of_nonneg_right hu.le h₁.le,mul_pos h₀ h₂]
  obtain ⟨hl,hf,he⟩ := oracle_count d _ _ (-4*d.H) (-d.H) v
    (mul_pos h₂ h₁) h₃ h₄ le_rfl (by omega)
  refine ⟨hl,?_⟩
  rw [he,Set.ncard_eq_zero hf]
  have eq : ((↑(j*(p:ℤ)-2*d.H*M):ℚ) / ↑(M*(p:ℤ))) =
      slope M j 0 - 2*(d.H:ℚ)/p := by
    have h₅ : (M:ℚ) ≠ 0 := (show (0:ℚ) < M by exact_mod_cast h₂).ne'
    have h₆ : (p:ℚ) ≠ 0 := (show (0:ℚ) < p by exact_mod_cast h₁).ne'
    unfold slope
    push_cast
    field_simp
    ring
  rw [eq,Set.eq_empty_iff_forall_notMem]
  simp only [interval,Set.mem_ofPred_eq,Prod.forall,check]
  push_cast
  rfl

theorem trials : trialLaw := by
  intro d M j P v hj hu hc
  refine ⟨fun p hp => (one_test v hj hu (hc.1 p hp)).1,?_⟩
  have hmem : j ∈ Ico 0 M := mem_Ico.mpr ⟨hj,hu⟩
  have hr : (j ∉ rejects d M P) ↔ d.safe (slope M j 0) P := by
    simp only [rejects,mem_filter,hmem,true_and,not_not]
  rw [hr]
  exact forall_congr' (fun p => forall_congr' (fun hp => (one_test v hj hu (hc.1 p hp)).2))

end Ellipse
