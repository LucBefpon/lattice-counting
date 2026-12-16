import Ellipse.Spacings

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {J : Finset ℤ} {d : Data} {K M x y : ℤ} {δ : ℚ}

theorem small_y (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) y) (hy : y < d.L^3) :
    (J.card:ℤ)*d.A ≤ 132*d.b*d.H*M := by
  have hb := G.valid.bpos
  have hn : 0 ≤ d.H*M := mul_nonneg (hpos G.valid).le G.positive.le
  have im : ((J.image f).card:ℤ) ≤ 3*d.b := by
    have hm := spread (J := J.image f) (D := 1) (B := 2*d.b) (by decide) (by omega)
      (by
        rintro _ ha _ hb hu
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        exact xgap G hl hr (hh i hi) (hh j hj) hu)
    omega
  have bound (u : ℤ) (hu : u ∈ J.image f) :
      (↑(J.filter (fun j => f j = u)).card:ℤ)*d.A ≤ 44*d.H*M := by
    have hs : ∀ j ∈ J.filter (fun j => f j = u), hit d δ M j u y := by
      intro j hj
      obtain ⟨hm,he⟩ := mem_filter.mp hj
      exact he ▸ hh j hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    have hq := (grid_bounds G hl hr (hh j hj)).2.2 hy
    have hd := mul_le_mul_of_nonneg_left ((bA G.valid).trans hq)
      (Int.natCast_nonneg (J.filter (fun i => f i = f j)).card)
    linarith only [hd,point_card G hl hr hs]
  have h₁ := fibers f bound
  linarith only [h₁,mul_le_mul_of_nonneg_right im hn]

theorem large_y (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i x (g i)) (hy : ∀ i ∈ J, d.L^3 ≤ g i) :
    (J.card:ℤ)*x^2 ≤ ((J.image g).card:ℤ)*(11*d.H*M) ∧
    ((J.image g).card:ℤ)*d.L^3 ≤ 2*x^2+d.L^3 := by
  constructor
  · apply fibers
    intro y _
    apply point_card G hl hr (y := y)
    intro j hj
    obtain ⟨hm,he⟩ := mem_filter.mp hj
    exact he ▸ hh j hm
  · apply spread (pow_pos G.Lpos _).le (show 0 ≤ 2*x^2 by linarith only [sq_nonneg x])
    rintro _ ha _ hb hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact ygap G hl hr (hh i hi) (hh j hj) (hy i hi) hu

end Ellipse
