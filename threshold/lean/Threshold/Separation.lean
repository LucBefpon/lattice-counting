import Threshold.Growth

/-! An entire initial interval and tail are controlled by one block. -/

namespace Threshold
set_option autoImplicit false
open Finset

theorem separated : separatedStatement := by
  intro N b c T lo hi D hn hb hc hcop hsize hband sample
  constructor
  · intro t ht
    let x := (t-T)%N
    let q := (t-T)/N
    have hx : 0 ≤ x := Int.emod_nonneg _ hn.ne'
    have hx' : x < N := Int.emod_lt_of_pos _ hn
    have he : x+N*q=t-T := Int.emod_add_mul_ediv _ _
    have hq : q < 0 := by
      by_contra! hh
      have := mul_nonneg hn.le hh
      omega
    have a := increase hn hb hc (show 0 ≤ -q-1 by omega)
      (show T+x-N=t+N*(-q-1) by linarith)
    have g := growth hn hb hc hcop (hsize.trans (show T ≤ T+x by omega))
    have h := (sample x hx hx').2
    omega
  · intro t ht
    let x := (t-T)%N
    let q := (t-T)/N
    have hx : 0 ≤ x := Int.emod_nonneg _ hn.ne'
    have hx' : x < N := Int.emod_lt_of_pos _ hn
    have he : x+N*q=t-T := Int.emod_add_mul_ediv _ _
    have hq : 0 < q := by
      by_contra! hh
      have := mul_nonpos_of_nonneg_of_nonpos hn.le hh
      omega
    have a := increase hn hb hc (show 0 ≤ q-1 by omega)
      (show t=T+x+N+N*(q-1) by linarith)
    have g := growth hn hb hc hcop (hsize.trans (show T ≤ T+x+N by omega))
    rw [add_sub_cancel_right] at g
    have h := (sample x hx hx').1
    omega

theorem levels : levelStatement := by
  intro N b c T k D wins hn hb hc hcop hsize hs sample level deficient
  have ht : 0 ≤ T :=
    (mul_nonneg (mul_nonneg (Int.natCast_nonneg D) hb.le) hc.le).trans hsize
  have h := separated hn hb hc hcop hsize (le_refl (k+(D : ℤ))) (fun x h₁ h₂ =>
    ⟨(sample x h₁ h₂).1,(sample x h₁ h₂).2.1⟩)
  have hD := sample 0 le_rfl hn
  have hit (t : ℤ) : t ∈ level ↔ 0 ≤ t ∧ multiplicity N b c t = k := by
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      have ⟨hl,hu⟩ := mem_Ico.mp (hs hx)
      exact ⟨add_nonneg ht hl,(sample x hl hu).2.2.mpr hx⟩
    · rintro ⟨_,eq⟩
      have hl : T ≤ t := by
        by_contra! hh
        have := h.1 t hh
        omega
      have hu : t < T+N := by
        by_contra! hh
        have := h.2 t hh
        omega
      apply mem_image.mpr
      refine ⟨t-T,(sample _ (by omega : 0 ≤ t-T) (by omega)).2.2.mp ?_,by omega⟩
      rwa [add_sub_cancel]
  have cover (t : ℤ) : t ∈ deficient ↔ 0 ≤ t ∧ multiplicity N b c t < k+1 := by
    change t ∈ Ico 0 T ∪ level ↔ _
    rw [mem_union,mem_Ico,hit]
    by_cases ht' : t < T
    · have := h.1 _ ht'
      omega
    by_cases hu : t < T+N
    · have a := (sample (t-T) (by omega) (by omega)).1
      rw [add_sub_cancel] at a
      omega
    · have := h.2 _ (by omega : T+N ≤ t)
      omega
  have unique : level.card = wins.card :=
    card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  refine ⟨hit,cover,unique,?_⟩
  have disj : Disjoint (Ico 0 T) level := by
    rw [disjoint_left]
    intro t hx hy
    have he := ((hit _).mp hy).2
    exact (h.1 t (mem_Ico.mp hx).2).ne he
  unfold deficient
  rw [card_union_of_disjoint disj,unique,Int.card_Ico,sub_zero]

end Threshold
