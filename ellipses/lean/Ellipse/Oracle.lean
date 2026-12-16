import Ellipse.Trial
import Ellipse.Reduction

namespace Ellipse
open Finset
set_option autoImplicit false

open Data
open scoped Classical

theorem oracle_reduction : oracleLaw := by
  intro n v g b h q u D e r
  let d := system b h
  let M := meshSize d
  let P := tests d
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := reduction n v g b h q u D e r
  have hh : 0 < h := by
    by_contra! hn
    have hm := r.frame.miss (PathSum.aTag n)
    rw [show h = 0 by omega,mul_zero] at hm
    exact hm (dvd_zero _)
  have a : Valid d := valid_system hh (by have := r.frame.small; omega) r.frame.coprime
  have hc : d.covers P := covered a
  refine ⟨h₀,h₁,h₂,?_,?_⟩
  · have he : (Ico 0 M).filter (fun j => ¬trial d M j P) = rejects d M P := by
      ext j
      rw [mem_filter]
      by_cases hj : j ∈ Ico 0 M
      · obtain ⟨hl,hu⟩ := mem_Ico.mp hj
        rw [(trials d M j P a hl hu hc).2,not_not,and_iff_right hj]
      · exact iff_of_false (fun h => hj h.1) (fun h => hj (mem_filter.mp h).1)
    rw [he]
    exact h₃
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hp := hpos a
  have htest := trials d M j P a hl hu hc
  change j < M at hu
  have hpM : 0 < M := h₀
  obtain ⟨hlegal,_,he⟩ := oracle_count d M j 0 d.H a h₀ (by omega) hu.le (by omega) hp.le
  refine ⟨hlegal,htest.1,?_⟩
  intro ht
  obtain ⟨f⟩ := h₄ j hj (htest.2.mp ht)
  rw [he]
  have hq : (interval d ((j:ℚ)/M) 0 d.H).ncard = Nat.card (d.Shell (slope M j 0)) := by
    unfold interval Shell main slope
    rw [sub_zero,Int.cast_zero,Set.ncard_ofPred]
  rw [hq,← Nat.card_congr f,Nat.card_prod,Nat.card_prod]
  have hb : Nat.card Bool = 2 := by simp
  rw [hb]
  ring

end Ellipse
