import Ellipse.GridRule
import Ellipse.Fibers
import Ellipse.Guard
import Mathlib.Tactic.FieldSimp

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {d : Data} {M K j x y : ℤ} {δ : ℚ}

theorem Grid.positive (G : Grid d K M) : 0 < M := by
  have := G.mesh
  have := bA G.valid
  have := apos G.valid
  omega

theorem grid_slope (h₁ : 0 ≤ j) (h₂ : j < M) (hl : 0 ≤ δ) (hr : δ ≤ 1) :
    -1 ≤ slope M j δ ∧ slope M j δ ≤ 1 := by
  have h₀ : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by omega)
  have ha : 0 ≤ (j:ℚ)/M := div_nonneg (by exact_mod_cast h₁) h₀.le
  have hb : (j:ℚ)/M ≤ 1 := (div_le_iff₀ h₀).mpr (by rw [one_mul]; exact_mod_cast h₂.le)
  unfold slope
  constructor <;> linarith only [ha,hb,hl,hr]

theorem grid_bounds (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (h : hit d δ M j x y) :
    d.L^2 ≤ x^2 ∧ x^2 ≤ d.b*d.A ∧ (y < d.L^3 → d.b*d.A ≤ 4*x^2) := by
  obtain ⟨h₁,h₂,_,hy,hw,he⟩ := h
  obtain ⟨ha,hb⟩ := grid_slope h₁ h₂ hl hr
  have hh := (distance d _ x y G.valid ha hb he hw).2.2.2
  rwa [abs_of_nonneg hy] at hh

theorem slice (hl : 0 ≤ δ) (hr : δ ≤ 1) (h : hit d δ M j x y) :
    -5*d.H-x^2 ≤ 2*d.A*x^2 + d.b*y^2 + 2*d.A*d.s - d.b*d.A^2 ∧
    2*d.A*x^2 + d.b*y^2 + 2*d.A*d.s - d.b*d.A^2 ≤ 5*d.H+x^2 := by
  obtain ⟨h₁,h₂,_,hy,_,he⟩ := h
  obtain ⟨ha,hb⟩ := grid_slope h₁ h₂ hl hr
  have hh := int_bounds ha hb he
  unfold w z at hh
  rw [abs_of_nonneg hy] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem same_point (G : Grid d K M) {i : ℤ}
    (h₁ : hit d δ M i x y) (h₂ : hit d δ M j x y) :
    (j-i)*x^2 ≤ 10*d.H*M := by
  have hp : (0:ℚ) < M := by exact_mod_cast G.positive
  have hh := h₁.2.2.2.2.2.1
  have hu := h₂.2.2.2.2.2.2
  unfold E slope at hh hu
  apply (Int.cast_le (R := ℚ)).mp
  push_cast
  have he : (((j:ℚ)-i)*x^2)/M ≤ 10*(d.H:ℚ) := by
    rw [mul_div_right_comm,sub_div]
    linarith only [hh,hu]
  exact (div_le_iff₀ hp).mp he

theorem point_card (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1) {J : Finset ℤ}
    (hu : ∀ j ∈ J, hit d δ M j x y) : (J.card:ℤ)*x^2 ≤ 11*d.H*M := by
  have hp : M ≤ d.H*M :=
    le_mul_of_one_le_left G.positive.le (show 1 ≤ d.H from hpos G.valid)
  by_cases hn : J.Nonempty
  · obtain ⟨j,hj⟩ := hn
    have hh := (grid_bounds G hl hr (hu j hj)).2.1
    have h₁ : 0 ≤ 10*d.H*M := by linarith only [hp,G.positive]
    have h₂ := spread (J := J) (sq_nonneg x) h₁
      (fun a ha b hb _ => same_point G (hu a ha) (hu b hb))
    linarith only [G.mesh,hh,h₂,hp]
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]
    linarith only [hp,G.positive]

end Ellipse
