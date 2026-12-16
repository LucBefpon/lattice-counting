import Ellipse.Axes

namespace Ellipse.Data
open Finset
set_option autoImplicit false

variable {d : Data} {t : ℚ} {x y : ℤ}

theorem xlower (v : Valid d) (ht : -1 ≤ t) (hu : t ≤ 1)
    (he : d.near t x y) (hw : 1 ≤ d.w x y) : d.L^2 ≤ x^2 := by
  by_contra! hx
  have hz := (axes v ht hu he).1
  have h₀ := right_side v ht hu he
  have h₁ : d.b*d.z y ≤ 4*d.L^2 := by
    linarith only [hx,h₀,v.large,v.slt]
  have h₂ := le_mul_of_one_le_left (show 0 ≤ d.z y by omega)
    (show 1 ≤ d.b from v.bpos)
  have h₃ := mul_le_mul h₁ (le_trans h₂ h₁) (show 0 ≤ d.z y by omega)
    (show 0 ≤ 4*d.L^2 by nlinarith only [sq_nonneg d.L])
  have h₄ := le_mul_of_one_le_right (show 0 ≤ 2*d.A by have := apos v; omega) hw
  have h₅ : d.b*(d.z y)^2*16 ≤ d.A := by
    unfold A
    linarith only [h₃]
  linarith only [h₅,h₄,(int_bounds ht hu he).1,hx,scale v,v.large,v.bpos,lb v]

theorem ysmall (v : Valid d) (ht : -1 ≤ t) (hu : t ≤ 1)
    (he : d.near t x y) (hy : |y| < d.L^3) : d.b*d.A ≤ 4*x^2 := by
  have ha : 1 ≤ d.A := by have := apos v; omega
  have h₀ : d.L^3 ≤ d.L^4 := pow_le_pow_right₀ (by have := v.Lmin; omega) (by decide)
  have h₁ : 4*|y| ≤ d.A := by unfold A; have := abs_nonneg y; omega
  have h₂ : 8*|y|^2 ≤ d.A^2 := by nlinarith only [h₁,abs_nonneg y]
  have h₃ := mul_le_mul_of_nonneg_left h₂ v.bpos.le
  have h₄ : 16*d.s + 8*5*d.H ≤ d.b*d.A := by
    have hh := bA v
    have := scale v
    have := v.large
    have := v.slt
    have := v.bpos
    omega
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ d.A by omega)
  have h₆ := (int_bounds ht hu he).1
  unfold w z at h₆
  apply le_of_mul_le_mul_left _ (show 0 < d.A by omega)
  linarith only [h₃,h₅,h₆,le_mul_of_one_le_left (hpos v).le ha,
    le_mul_of_one_le_left (sq_nonneg x) ha]

theorem distance : distanceLaw := by
  intro d t x y v ht hu he hn
  obtain ⟨h₁,h₂,h₃⟩ := axes v ht hu he
  have hw : 1 ≤ d.w x y := by have := nonnegative v ht hu he; omega
  exact ⟨hw,h₁,h₂,xlower v ht hu he hw,h₃,ysmall v ht hu he⟩

end Ellipse.Data
