import Shallow.Branch

namespace Shallow.Branch
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {X ι κ : Type} [Fintype ι] [Fintype κ]
variable {F T : ℕ} {L : ι → Finset X} {S : κ → Finset X}
variable {r : ι → ℕ} {s : κ → ℕ} {f : ι → κ}

def cost (F : ℕ) (r : ι → ℕ) (f : ι → κ) (j : κ) :=
  ∑ i, if f i = j then (F+1)^(r i) else 0

theorem charge (hf : ∀ i, f i ∈ heavy T S) :
    (∑ j ∈ heavy T S, cost F r f j) = potential F r := by
  unfold cost potential
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [hf i]

omit [Fintype κ] in
theorem discount (hc : Fintype.card ι ≤ F) (j : κ) (n : ℕ)
    (hh : ∀ i, f i = j → r i < n) : cost F r f j < (F+1)^n := by
  cases n with
  | zero =>
    have hn (i : ι) : f i ≠ j := fun e => Nat.not_lt_zero _ (hh i e)
    simp [cost,hn]
  | succ k =>
    calc
      _ ≤ ∑ _i : ι, (F+1)^k := by
        refine sum_le_sum fun i _ => ?_
        split
        · next e =>
          exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (hh i e))
        · exact Nat.zero_le _
      _ ≤ F*(F+1)^k := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ hc
      _ < _ := by
        rw [pow_succ',add_mul,one_mul]
        exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))

theorem large (hk : Fintype.card κ ≤ F) (hg : F*(T-1) < gains L S) :
    ∃ j ∈ heavy T S, ∃ x ∈ S j, ∀ i, x ∉ L i := by
  by_contra! hn
  have hu : gains L S ≤ ∑ _j : κ, (T-1) := by
    refine sum_le_sum fun j _ => ?_
    by_cases h : j ∈ heavy T S
    · have he : ((S j).filter fun x => ∀ i, x ∉ L i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,hno⟩ := mem_filter.mp hx
        obtain ⟨i,hi⟩ := hn j h x hx
        exact hno i hi
      rw [he,card_empty]
      exact Nat.zero_le _
    · have hl : (S j).card < T := by simpa [heavy] using h
      exact (card_filter_le _ _).trans (show (S j).card ≤ T-1 by omega)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  exact (Nat.not_lt.mpr (hu.trans (Nat.mul_le_mul_right _ hk))) hg

theorem growth : growthLaw := by
  intro X ι κ ft gt F T d L S r s f hc hk hs hf hr he hg
  have hd (j : κ) (hn : ∀ i, f i = j → r i ≠ s (f i)) :
      cost F r f j < (F+1)^(s j) := by
    apply discount hc
    intro i e
    rw [← e]
    exact lt_of_le_of_ne (hr i) (hn i e)
  constructor
  · rw [← charge (F := F) (r := r) hf]
    apply sum_lt_sum
    · intro j _
      by_cases hm : ∃ i, f i = j ∧ r i = s (f i)
      · obtain ⟨i,rfl,hi⟩ := hm
        unfold cost
        rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hn =>
          ite_eq_right (fun e => hn ((he i hi).2 k e)))]
        simp [hi]
      · push Not at hm
        exact (hd j hm).le
    · obtain ⟨j,hj,x,hx,hno⟩ := large hk hg
      refine ⟨j,hj,hd j ?_⟩
      intro i e hi
      apply hno i
      exact (he i hi).1 (e.symm ▸ hx)
  · calc
      _ ≤ ∑ _j ∈ heavy T S, (F+1)^d :=
        sum_le_sum fun j _ => Nat.pow_le_pow_right (by omega) (hs j)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply Nat.mul_le_mul_right
        exact (card_le_univ _).trans hk

end
end Shallow.Branch
