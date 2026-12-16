import Ellipse.Distance

namespace Ellipse.Data
open Finset
set_option autoImplicit false

variable {d : Data} {t : ℚ} {x y : ℤ} {P : Finset ℕ}

theorem good_positive (v : Valid d) (ht : -1 ≤ t) (hw : d.w x y = 0) :
    0 < d.E t x y := by
  rw [local_eq,hw]
  unfold w at hw
  have hz : 1 ≤ d.z y := by
    have : 0 < d.b*d.z y := by linarith only [hw,sq_nonneg x,v.spos]
    exact pos_of_mul_pos_right this v.bpos.le
  have hp : 0 < d.b*(d.z y)^2 - x^2 := by
    have hc := mul_nonneg v.bpos.le (mul_nonneg (by omega : 0 ≤ d.z y)
      (show 0 ≤ d.z y-1 by omega))
    linarith only [hw,hc,v.spos]
  have hp' : (0:ℚ) < (d.b:ℚ)*(d.z y)^2 - (x:ℚ)^2 := by exact_mod_cast hp
  push_cast
  linarith only [hp',mul_le_mul_of_nonneg_right ht (sq_nonneg (x:ℚ))]

theorem near_main (v : Valid d) (hm : d.main t x y) : d.near t x y := by
  have hp : (0:ℚ) < d.H := by exact_mod_cast hpos v
  constructor <;> linarith only [hp,hm.1,hm.2]

theorem near_check (v : Valid d) (hm : d.check t x y) : d.near t x y ∧ d.w x y ≠ 0 ∨ t < -1 := by
  by_cases ht : t < -1
  · exact Or.inr ht
  have hp : (0:ℚ) < d.H := by exact_mod_cast hpos v
  refine Or.inl ⟨⟨?_,?_⟩,?_⟩
  · linarith only [hp,hm.1]
  · linarith only [hp,hm.2]
  · intro hw
    linarith only [hp,hm.2,good_positive v (le_of_not_gt ht) hw]

theorem slide (v : Valid d) (hm : d.main t x y) {p : ℕ} (hl : (p:ℤ) ≤ x^2)
    (hu : x^2 < 2*(p:ℤ)) : d.check (t-2*(d.H:ℚ)/p) x y := by
  have hp : 0 < (p:ℚ) := by
    have hi : 0 < (p:ℤ) := by have := sq_nonneg x; omega
    exact_mod_cast hi
  have hh : 0 < 2*(d.H:ℚ) := by
    have hx : (0:ℚ) < d.H := by exact_mod_cast hpos v
    linarith only [hx]
  have h₁ := (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hl : (p:ℚ) ≤ (x:ℚ)^2) hh.le)
  have h₂ : 2*(d.H:ℚ)*x^2/(p:ℚ) < 4*(d.H:ℚ) := by
    rw [div_lt_iff₀ hp]
    linarith only [mul_lt_mul_of_pos_left
      (by exact_mod_cast hu : (x:ℚ)^2 < 2*(p:ℚ)) hh]
  rw [mul_div_right_comm] at h₁ h₂
  unfold check E
  obtain ⟨ha,hb⟩ := hm
  unfold E at ha hb
  constructor <;> linarith only [ha,hb,h₁,h₂]

theorem guard : guardLaw := by
  intro d t P v ht hu hc hs x y hm
  by_contra hn
  have he := distance d t x y v (by linarith only [ht]) hu (near_main v hm) hn
  obtain ⟨p,hp,h₁,h₂⟩ := hc.2 (x^2) he.2.2.2.1 he.2.2.2.2.1
  exact hs p hp x y (slide v hm h₁ h₂)

end Ellipse.Data
