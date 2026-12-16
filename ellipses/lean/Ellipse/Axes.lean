import Ellipse.Scale

namespace Ellipse.Data
open Finset
set_option autoImplicit false

variable {d : Data} {t : ℚ} {x y : ℤ}

theorem axes (v : Valid d) (ht : -1 ≤ t) (hu : t ≤ 1) (he : d.near t x y) :
    1 ≤ d.z y ∧ d.z y ≤ d.A ∧ x^2 ≤ d.b*d.A := by
  have h₀ := margin v
  have hb := v.bpos
  have ha : 1 ≤ d.A := by have := apos v; omega
  have hc : 5*d.H < 2*d.A*d.s := by
    have hs : 1 ≤ d.s := v.spos
    have hh := le_mul_of_one_le_right (show 0 ≤ 2*d.A by omega) hs
    omega
  have h₁ := (int_bounds ht hu he).2
  unfold w z at h₁
  have h₂ : d.A*x^2 + d.b*|y|^2 < d.b*d.A^2 := by
    have hl := le_mul_of_one_le_left (sq_nonneg x) ha
    linarith only [hc,h₁,hl]
  have h₃ : |y| < d.A := by
    by_contra! h
    have hs : d.A^2 ≤ |y|^2 := by nlinarith only [h,ha]
    linarith only [h₂,mul_le_mul_of_nonneg_left hs hb.le,
      mul_nonneg (show 0 ≤ d.A by omega) (sq_nonneg x)]
  refine ⟨by unfold z; omega,by unfold z; have := abs_nonneg y; omega,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < d.A by omega)
  linarith only [h₂,mul_nonneg hb.le (sq_nonneg |y|)]

theorem nonnegative (v : Valid d) (ht : -1 ≤ t) (hu : t ≤ 1)
    (he : d.near t x y) : 0 ≤ d.w x y := by
  by_contra! hn
  have h₁ : 1 ≤ -d.w x y := by omega
  have h₂ := (int_bounds ht hu he).2
  have h₃ := (axes v ht hu he).1
  have ha : 0 ≤ 2*d.A-1 := by have := apos v; omega
  have h₄ := le_mul_of_one_le_right ha h₁
  have h₅ := mul_nonneg v.bpos.le (mul_nonneg (show 0 ≤ d.z y by omega)
      (show 0 ≤ d.z y - 1 by omega))
  unfold w at h₂ h₄
  linarith only [h₄,h₂,h₅,margin v,v.bpos,v.spos,apos v]

theorem right_side (v : Valid d) (ht : -1 ≤ t) (hu : t ≤ 1)
    (he : d.near t x y) : d.b*d.z y ≤ 3*x^2 + 2*d.s + 5*d.H := by
  have h₁ := (int_bounds ht hu he).1
  have ⟨h₂,h₃,_⟩ := axes v ht hu he
  have h₄ := mul_nonneg v.bpos.le (mul_nonneg (show 0 ≤ d.z y by omega)
    (show 0 ≤ d.A-d.z y by omega))
  have ha : 1 ≤ d.A := by have := apos v; omega
  have h₅ := le_mul_of_one_le_left
    (show 0 ≤ x^2+5*d.H by have := sq_nonneg x; have := hpos v; omega) ha
  unfold w at h₁
  apply le_of_mul_le_mul_left _ (show 0 < d.A by omega)
  linarith only [h₁,h₄,h₅,le_mul_of_one_le_left (sq_nonneg x) ha]

end Ellipse.Data
