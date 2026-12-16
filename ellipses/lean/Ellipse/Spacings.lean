import Ellipse.GridFacts

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {d : Data} {K M i j x y u z : ℤ} {δ : ℚ}

theorem Grid.Lpos (G : Grid d K M) : 0 < d.L := by have := G.valid.Lmin; omega

theorem xgap (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (h₁ : hit d δ M i x y) (h₂ : hit d δ M j u y) (hu : x ≤ u) :
    (u-x)*1 ≤ 2*d.b := by
  have ha := slice hl hr h₁
  have hb := slice hl hr h₂
  have hx := (grid_bounds G hl hr h₁).2.1
  have hy := (grid_bounds G hl hr h₂).2.1
  have hq : u-x ≤ u^2-x^2 := by
    have hh : u-x = 0 ∨ 1 ≤ u-x := by omega
    rcases hh with he | he
    · have : u = x := by omega
      rw [this,sub_self,sub_self]
    · have ht : 1 ≤ u+x := by have := h₁.2.2.1; omega
      linarith only [le_mul_of_one_le_right (sub_nonneg.mpr hu) ht]
  have hp : 0 < d.A := by have := apos G.valid; omega
  have h₀ : 5*d.H ≤ d.b*d.A := by
    have := margin G.valid
    have := G.valid.bpos
    have := bA G.valid
    omega
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha.1,hb.2,hx,hy,h₀,mul_le_mul_of_nonneg_left hq hp.le]

theorem ygap (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (h₁ : hit d δ M i x y) (h₂ : hit d δ M j x z)
    (hy : d.L^3 ≤ y) (hz : y ≤ z) : (z-y)*d.L^3 ≤ 2*x^2 := by
  have h₀ := grid_bounds G hl hr h₁
  have ha := slice hl hr h₁
  have hb := slice hl hr h₂
  have hp := mul_le_mul_of_nonneg_left
    (show 2*d.L^3 ≤ z+y by omega) (sub_nonneg.mpr hz)
  have hn : 0 ≤ z^2-y^2 := by
    have := h₁.2.2.2.1
    nlinarith only [hz,this]
  have hq := le_mul_of_one_le_left hn (show 1 ≤ d.b from G.valid.bpos)
  linarith only [ha.1,hb.2,hp,hq,h₀.1,G.valid.large,G.valid.bpos]

theorem top (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (h : hit d δ M i x y) : x < 16*d.b*d.L^2+1 := by
  have he := (grid_bounds G hl hr h).2.1
  have hp := G.valid.bpos
  have hb : d.b ≤ d.b^2 := by
    have hb' : 1 ≤ d.b := hp
    nlinarith only [hb']
  have hq : x^2 ≤ (16*d.b*d.L^2)^2 := by
    unfold A at he
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ d.L^4 by
      exact (pow_pos G.Lpos _).le)]
  have hn : 0 ≤ 16*d.b*d.L^2 := mul_nonneg (by omega) (sq_nonneg _)
  by_contra! hx
  nlinarith only [hq,hn,hx]

end Ellipse
