import Ellipse.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ellipse.Data
open Finset
set_option autoImplicit false

variable {d : Data} {t : ℚ} {x y : ℤ}

theorem hpos (v : Valid d) : 0 < d.H := by
  unfold H
  exact add_pos_of_nonneg_of_pos (mul_nonneg v.bpos.le (sq_nonneg _)) (pow_pos v.hpos _)

theorem htop (v : Valid d) : d.H < d.b*d.T^2 := by
  have hh := mul_nonneg v.bpos.le (show 0 ≤ d.T-1 by have := v.Tpos; omega)
  unfold H
  linarith only [v.residue,v.spos,hh]

theorem lb (v : Valid d) : 1 ≤ d.L^2 := by
  have hh := v.Lmin
  nlinarith only [hh]

theorem scale (v : Valid d) : 256*d.L^2 ≤ d.A := by
  unfold A
  have hu := mul_le_mul_of_nonneg_left (lb v) (sq_nonneg d.L)
  linarith only [hu]

theorem margin (v : Valid d) : 5*d.H+2*d.b+2 < d.A := by
  have := v.large
  have := lb v
  have := scale v
  omega

theorem apos (v : Valid d) : 4 ≤ d.A := by
  have := lb v
  have := scale v
  omega

theorem bA (v : Valid d) : d.A ≤ d.b*d.A :=
  le_mul_of_one_le_left (by have := apos v; omega) v.bpos

theorem cap (v : Valid d) : d.T < d.A := by
  have hm : d.T ≤ d.H+1 := by
    have h₁ : 0 ≤ d.T-1 := by have := v.Tpos; omega
    have h₂ : d.T-1 ≤ (d.T-1)^2 := by
      have h₃ : d.T-1 = 0 ∨ 1 ≤ d.T-1 := by omega
      rcases h₃ with hz | hp
      · rw [hz]
        decide
      · nlinarith only [hp]
    have h₄ := le_mul_of_one_le_left (sq_nonneg (d.T-1)) (show 1 ≤ d.b from v.bpos)
    unfold H
    linarith only [h₄,h₂,sq_nonneg d.h]
  have := margin v
  have := v.bpos
  have := hpos v
  omega

theorem local_eq (d : Data) (t : ℚ) (x y : ℤ) :
    d.E t x y = ((d.b*(d.z y)^2 - 2*d.A*d.w x y : ℤ) : ℚ) + t*x^2 := by
  unfold E w z
  push_cast
  rw [← sq_abs (y:ℚ)]
  ring

theorem int_bounds (ht : -1 ≤ t) (hu : t ≤ 1) (he : d.near t x y) :
    -5*d.H-x^2 ≤ d.b*(d.z y)^2-2*d.A*d.w x y ∧
    d.b*(d.z y)^2-2*d.A*d.w x y ≤ 5*d.H+x^2 := by
  obtain ⟨ha,hb⟩ := he
  rw [local_eq] at ha hb
  have hs := sq_nonneg (x:ℚ)
  constructor
  · apply Int.cast_le (R := ℚ) |>.mp
    push_cast at ha ⊢
    linarith only [ha,mul_le_mul_of_nonneg_right hu hs]
  · apply Int.cast_le (R := ℚ) |>.mp
    push_cast at hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_right ht hs]

end Ellipse.Data
