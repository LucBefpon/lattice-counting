import Ellipse.OracleRule
import Ellipse.Scale
import Mathlib.Tactic.FieldSimp

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

theorem finite_disk {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (c : ℤ) :
    (disk a b c).Finite := by
  have hh := Finset.finite_toSet (Icc (-c) c)
  refine (hh.prod hh).subset ?_
  rintro ⟨x,y⟩ h
  change a*x^2+b*y^2 ≤ c at h
  have hx := le_mul_of_one_le_left (sq_nonneg x) (show 1 ≤ a from ha)
  have hy := le_mul_of_one_le_left (sq_nonneg y) (show 1 ≤ b from hb)
  have hs (z : ℤ) : -z ≤ z^2 ∧ z ≤ z^2 := by
    have hz : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z := by omega
    rcases hz with hn | hn | hn
    · constructor <;> nlinarith only [hn]
    · subst z; decide
    · constructor <;> nlinarith only [hn]
  refine ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩
  all_goals have := hs x; have := hs y; omega

theorem shift_eq (d : Data) (j x y u : ℤ) {D : ℤ} (hp : 0 < D) :
    (d.E ((j:ℚ)/D) x y - (u:ℚ)) * D =
     (((2*d.A*D+j)*x^2 + d.b*D*y^2-radius d D u:ℤ):ℚ) := by
  have hn : (D:ℚ) ≠ 0 := (show (0:ℚ) < D by exact_mod_cast hp).ne'
  unfold E radius
  push_cast
  field_simp
  ring

theorem band_eq (d : Data) {D : ℤ} (hp : 0 < D) (j lo hi : ℤ) :
    interval d ((j:ℚ)/D) lo hi =
      disk (2*d.A*D+j) (d.b*D) (radius d D hi) \
      disk (2*d.A*D+j) (d.b*D) (radius d D lo-1) := by
  have hd : (0:ℚ) < D := by exact_mod_cast hp
  ext ⟨x,y⟩
  simp only [interval,disk,Set.mem_ofPred_eq,Set.mem_sdiff]
  have aux (x : ℚ) : x * D ≤ 0 ↔ x ≤ 0 := by
    constructor
    · intro h
      exact le_of_mul_le_mul_right (by rwa [zero_mul]) hd
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg h hd.le
  rw [← sub_nonneg, ← sub_nonpos (a := d.E _ _ _),
      ← mul_nonneg_iff_of_pos_right hd,← aux,
      shift_eq d j x y lo hp, shift_eq d j x y hi hp,
      Int.cast_nonneg_iff,← Int.cast_zero (R := ℚ),Int.cast_le]
  omega

theorem good_parameters {d : Data} {D j lo hi : ℤ} (v : Valid d)
    (hD : 0 < D) (hj : -D ≤ j) (hl : -4*d.H ≤ lo) (hh : lo ≤ hi) :
    legal d D j lo hi := by
  have ha := apos v
  have hm : 2 < d.b*d.A - 2*d.s := by
    linarith only [bA v,margin v,v.slt,hpos v]
  have hs := mul_lt_mul_of_pos_right hm (show 0 < d.A by omega)
  have ht : 2 ≤ d.b*d.A^2-2*d.A*d.s+lo := by
    linarith only [hs,margin v,hl,hpos v,v.bpos]
  have h₁ := le_mul_of_one_le_right (show 0 ≤ d.b*d.A^2-2*d.A*d.s+lo by omega)
    (show 1 ≤ D from hD)
  have h₂ := mul_le_mul_of_nonneg_right hh hD.le
  refine ⟨?_,mul_pos v.bpos hD,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ha hD.le,hj,hD]
  · unfold radius
    omega
  · unfold radius
    linarith only [h₂]

theorem oracle_count : countLaw := by
  intro d D j lo hi v hD hj _ hl hh
  have he := good_parameters v hD hj hl hh
  have ⟨ha,hb,_,hc⟩ := he
  have hs : disk (2*d.A*D+j) (d.b*D) (radius d D lo-1) ⊆
      disk (2*d.A*D+j) (d.b*D) (radius d D hi) :=
    fun _ h => le_trans h hc.le
  rw [band_eq d hD j lo hi]
  have hf := finite_disk ha hb (radius d D hi)
  exact ⟨he,hf.sdiff,(Set.ncard_sdiff' hs hf).symm⟩

end Ellipse
