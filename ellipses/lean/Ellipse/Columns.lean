import Ellipse.Totals

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {J : Finset ℤ} {d : Data} {K M x : ℤ} {δ : ℚ}

theorem column (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i x (g i)) (hy : ∀ i ∈ J, d.L^3 ≤ g i)
    (hx : d.L^2 ≤ x^2) :
    (x < K^3 → 0 ≤ x → (J.card:ℤ)*d.L^2 ≤ 33*d.H*M) ∧
    (K^3 ≤ x → (J.card:ℤ)*d.L^3 ≤ 33*d.H*M) := by
  obtain ⟨h₁,h₂⟩ := large_y G hl hr g hh hy
  have hp := G.pos
  have hk : d.L^3 = (K^3)^2 := by rw [G.cut]; ring
  have ha : 0 < x^2 := (pow_pos G.Lpos 2).trans_le hx
  have hn : 0 ≤ d.H*M := mul_nonneg (hpos G.valid).le G.positive.le
  constructor
  · intro hx₁ hx₂
    have hc : x^2 ≤ d.L^3 := by rw [hk]; nlinarith only [hx₁,hx₂]
    have hi : ((J.image g).card:ℤ) ≤ 3 := by
      apply le_of_mul_le_mul_right _ (pow_pos G.Lpos 3)
      linarith only [h₂,hc]
    linarith only [h₁,mul_le_mul_of_nonneg_right hi hn,
      mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg J.card)]
  · intro hx₁
    have hc : d.L^3 ≤ x^2 := by
      rw [hk]
      nlinarith only [hx₁,pow_pos (show 0 < K by omega) 3]
    have hi : ((J.image g).card:ℤ)*d.L^3 ≤ 3*x^2 := by linarith only [h₂,hc]
    apply le_of_mul_le_mul_right _ ha
    linarith only [mul_le_mul_of_nonneg_right hi hn,
      mul_le_mul_of_nonneg_right h₁ (pow_pos G.Lpos 3).le]

theorem fiber_column (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) (g i))
    (hy : ∀ i ∈ J, d.L^3 ≤ g i) (hx : x ∈ J.image f) :
    (x < K^3 → (↑(J.filter (fun i => f i = x)).card:ℤ)*d.L^2 ≤ 33*d.H*M) ∧
    (K^3 ≤ x → (↑(J.filter (fun i => f i = x)).card:ℤ)*d.L^3 ≤ 33*d.H*M) := by
  have he : ∀ i ∈ J.filter (fun i => f i = x), hit d δ M i x (g i) := by
    intro i hi
    obtain ⟨hm,ht⟩ := mem_filter.mp hi
    exact ht ▸ hh i hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hm := column G hl hr g he (fun i hi => hy i (mem_filter.mp hi).1)
      (grid_bounds G hl hr (hh j hj)).1
  exact ⟨fun h => hm.1 h (hh j hj).2.2.1,hm.2⟩

end Ellipse
