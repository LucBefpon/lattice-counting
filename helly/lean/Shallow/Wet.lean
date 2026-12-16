import Shallow.Sparse
import Shallow.Window

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p : ℕ} [NeZero p]

theorem score_line (u x v : Pt d) (m : ℕ) :
    score u (fun i => x i + m*v i) = score u x + m*score u v := by
  unfold score
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem straight_cap {X : Finset (Pt d)} (h : straight X) (u x : Pt d) :
    straight (cap X u x) := by
  intro y hy z hz v m hv j hj
  obtain ⟨hy,hs⟩ := mem_filter.mp hy
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨h y hy z hz v m hv j hj, ?_⟩
  rw [score_line]
  by_cases hg : 0 ≤ score u v
  · exact hs.trans (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hg))
  · rw [show z = fun i => y i + m*v i from funext hv,score_line] at ht
    have he := mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr hj) (le_of_not_ge hg)
    omega

theorem wet : wetLaw := by
  intro d p inst hp X t B hx ht hv
  let ι := ↥(shallow X t)
  have aux (i : ι) := (mem_filter.mp i.prop).2
  choose u hu using aux
  let f (i : ι) := i.val
  let S (i : ι) := cap X (u i) (f i)
  have hi (i : ι) : f i ∈ X := (mem_filter.mp i.prop).1
  have hs (i : ι) : f i ∈ S i ∧ straight (S i) ∧ 2*(S i).card ≤ p :=
    ⟨mem_filter.mpr ⟨hi i, le_rfl⟩,straight_cap hx _ _,
      (Nat.mul_le_mul_left 2 (hu i)).trans ht⟩
  have he (a : Form d p) (b : ZMod p) :
      quiet f S a b ≤ (vertices (sample X a b)).card := by
    refine card_le_card_of_injOn f ?_ (fun _ _ _ _ eq => Subtype.ext eq)
    intro i hg
    obtain ⟨hb,hn⟩ := (mem_filter.mp hg).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi i,hb⟩,u i,?_⟩
    intro y hy hne
    obtain ⟨hy,hyb⟩ := mem_filter.mp hy
    exact lt_of_not_ge fun h => hn y (mem_filter.mpr ⟨hy,h⟩) hne hyb
  have hl := sparse d p hp ι f S X B hs fun a b =>
    (Nat.mul_le_mul_left _ (he a b)).trans (hv a b)
  simpa only [ι,Fintype.card_coe] using hl

end
end Shallow
