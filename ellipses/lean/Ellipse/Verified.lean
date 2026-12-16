import Ellipse.Grid
import Ellipse.Shell

namespace Ellipse
open Finset
set_option autoImplicit false

open Data
open scoped Classical

variable {d : Data} {K M : ℤ} {P : Finset ℕ}

def shift (d : Data) (p : ℕ) : ℚ := 2*(d.H:ℚ)/p

theorem move (v : Valid d) (hp : d.covers P) {p : ℕ} (h : p ∈ P) :
    0 ≤ shift d p ∧ shift d p ≤ 1 := by
  have hs : 0 < 2*(d.H:ℚ) := by
    have ht : (0:ℚ) < d.H := by exact_mod_cast hpos v
    linarith only [ht]
  have hm : 2*(d.H:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp.1 p h
  have hn := hs.trans_le hm
  exact ⟨div_nonneg hs.le hn.le,(div_le_iff₀ hn).mpr (by rwa [one_mul])⟩

theorem normalized (d : Data) (t : ℚ) (x y : ℤ) :
    d.w |x| |y| = d.w x y ∧ d.E t |x| |y| = d.E t x y := by
  simp [w,z,E,sq_abs]

theorem subcover (v : Valid d) (M : ℤ) (hp : d.covers P) :
    rejects d M P ⊆ P.biUnion (fun p => bad d M (shift d p)) := by
  intro j hj
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  unfold safe at hh
  push Not at hh
  obtain ⟨p,hm,x,y,hx⟩ := hh
  have hs : d.check (slope M j (shift d p)) x y := by
    simpa only [slope,shift,sub_zero] using hx
  obtain ⟨hl,hr⟩ := move v hp hm
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  have ht := (grid_slope hj₁ hj₂ hl hr).1
  obtain ⟨he,hw⟩ := (near_check v hs).resolve_right (not_lt.mpr ht)
  apply mem_biUnion.mpr
  refine ⟨p,hm,mem_filter.mpr ⟨hj,|x|,|y|,hj₁,hj₂,abs_nonneg _,abs_nonneg _,?_,?_⟩⟩
  · rwa [(normalized d 0 x y).1]
  · unfold near
    rw [(normalized d _ x y).2]
    exact he

theorem rejection : rejectionLaw := by
  intro d K M P G hp
  have hh := card_le_card (subcover G.valid M hp)
  have h₁ : (↑(rejects d M P).card:ℤ) ≤
      ∑ p ∈ P, ((bad d M (shift d p)).card:ℤ) := by
    rw [←Nat.cast_sum]
    exact Int.ofNat_le.mpr (hh.trans card_biUnion_le)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ K by have := G.pos; omega)
  rw [sum_mul] at h₂
  apply h₂.trans
  have hu (p : ℕ) (h : p ∈ P) := grid d K M (shift d p) G
    (move G.valid hp h).1 (move G.valid hp h).2
  have hv := sum_le_sum hu
  rwa [sum_const,nsmul_eq_mul] at hv

theorem verified : verifiedLaw := by
  intro d K M P G hp hK
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < K from G.pos)
    linarith only [rejection d K M P G hp,mul_le_mul_of_nonneg_right hK G.positive.le]
  intro j hj hn
  have hs : d.safe (slope M j 0) P := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hj,h⟩)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  have ht : 0 ≤ slope M j 0 := by
    rw [slope,sub_zero]
    exact div_nonneg (by exact_mod_cast h₁) (by exact_mod_cast G.positive.le)
  exact shell d _ P G.valid ht (grid_slope h₁ h₂ le_rfl (show (0:ℚ) ≤ 1 by decide)).2 hp hs

end Ellipse
