import Shallow.Sparse
import Shallow.Window
import Mathlib.Data.Fintype.Prod

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p m : ℕ}

theorem needed {W : Finset (Pt d)} {A : Fin m → Finset (Pt d)} {I : Finset (Fin m)}
    {a : Form d p} {b : ZMod p} (he : trace (sample W a b) A I =
      sample (trace W A univ) a b) {i : Fin m} {x : Pt d}
    (hx : x ∈ exclusive W A i) (hb : value a x = b) : i ∈ I := by
  obtain ⟨hw,hn,hy⟩ := mem_filter.mp hx
  by_contra h
  have hz : x ∈ trace (sample W a b) A I :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hb⟩,fun j hj => hy j (by
      intro eq
      exact h (eq ▸ hj))⟩
  rw [he] at hz
  exact hn ((mem_filter.mp (mem_filter.mp hz).1).2 i (mem_univ _))

theorem rows : rowLaw := by
  intro d p inst hp m W A t B ht hr
  let J := ↥(costly W A t)
  have aux (i : J) := (mem_filter.mp i.prop).2
  choose Y hy using aux
  let e (i : J) := (Finset.equivFinOfCardEq (hy i).2.2).symm
  let ι := J × Fin t
  let f (q : ι) := (e q.1 q.2).val
  let S (q : ι) := Y q.1
  let g (q : ι) := q.1.val
  let X := trace W A univ
  have hi (q : ι) : f q ∈ S q := (e q.1 q.2).prop
  have hs (q : ι) : f q ∈ S q ∧ straight (S q) ∧ 2*(S q).card ≤ p :=
    ⟨hi q,(hy q.1).2.1,by unfold S; rw [(hy q.1).2.2]; exact ht⟩
  have hq (a : Form d p) (b : ZMod p) :
      (X.card+p) * quiet f S a b ≤ B * (X.card+p+p*(sample X a b).card) := by
    obtain ⟨I,he,hI⟩ := hr a b
    refine le_trans (Nat.mul_le_mul_left _ ?_) hI
    refine card_le_card_of_injOn g ?_ ?_
    · intro q h
      exact needed he ((hy q.1).1 (hi q)) (mem_filter.mp h).2.1
    · rintro ⟨i,v⟩ hv ⟨j,w⟩ hw hij
      have eq : i = j := Subtype.ext hij
      subst j
      obtain ⟨_,hn⟩ := (mem_filter.mp hv).2
      have hpw := (mem_filter.mp hw).2.1
      have hyw : f (i,w) = f (i,v) := by
        by_contra hh
        exact hn _ (hi (i,w)) hh hpw
      have h : w = v := (e i).injective (Subtype.ext hyw)
      rw [h]
  have hl := sparse d p hp ι f S X B hs hq
  simpa only [ι,J,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using hl

end
end Shallow
