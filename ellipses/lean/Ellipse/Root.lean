import Ellipse.Guard

namespace Ellipse.Data
open Finset
set_option autoImplicit false

variable {d : Data} {t : ℚ} {x y : ℤ}

def height (d : Data) (x : ℤ) := d.A - (x^2 + d.s)/d.b

theorem square (v : Valid d) : x^2 < d.h^2 ↔ -d.h < x ∧ x < d.h := by
  constructor
  · intro hx
    constructor
    · by_contra! hn
      nlinarith only [hx,hn,v.hpos]
    · by_contra! hn
      nlinarith only [hx,hn,v.hpos]
  · intro h
    linarith only [mul_pos (sub_pos.mpr h.2) (show 0 < d.h+x by omega)]

theorem quotient (v : Valid d) (hr : d.root x) :
    d.b*((x^2+d.s)/d.b)=x^2+d.s ∧ 1 ≤ (x^2+d.s)/d.b ∧
    (x^2+d.s)/d.b ≤ d.T-1 := by
  have hdiv : d.b ∣ x^2+d.s := by
    have h₁ : d.b ∣ d.h^2+d.s := ⟨_,v.residue⟩
    have hd := Int.dvd_sub h₁ hr.2.2
    rwa [show d.h^2 + d.s - (d.h^2-x^2) = x^2+d.s by ring] at hd
  have he := Int.mul_ediv_cancel' hdiv
  have hx := (square v).mpr ⟨hr.1,hr.2.1⟩
  refine ⟨he,?_,?_⟩
  · exact pos_of_mul_pos_right (by rw [he]; exact add_pos_of_nonneg_of_pos (sq_nonneg x) v.spos)
      v.bpos.le
  · have hq : (x^2+d.s)/d.b < d.T :=
      lt_of_mul_lt_mul_left (by rw [he,←v.residue]; omega) v.bpos.le
    omega

theorem height_pos (v : Valid d) (hr : d.root x) : 0 < d.height x := by
  have := (quotient v hr).2.2
  have := cap v
  unfold height
  omega

theorem root_main (v : Valid d) (ht : 0 ≤ t) (hu : t ≤ 1) (hr : d.root x)
    (hy : |y| = d.height x) : d.main t x y := by
  obtain ⟨hb,hp,hl⟩ := quotient v hr
  have hz : d.z y = (x^2+d.s)/d.b := by unfold z; rw [hy]; unfold height; omega
  have hw : d.w x y = 0 := by unfold w; rw [hz,hb]; omega
  have hx := (square v).mpr ⟨hr.1,hr.2.1⟩
  have ht' : -1 ≤ t := by linarith only [ht]
  refine ⟨(good_positive v ht' hw).le,?_⟩
  have he : d.b*(d.z y)^2 + x^2 ≤ d.H := by
    rw [hz,H]
    exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith only [hl,hp]) v.bpos.le) hx.le
  have he' : (d.b:ℚ)*(d.z y)^2 + (x:ℚ)^2 ≤ d.H := by exact_mod_cast he
  rw [local_eq,hw]
  push_cast
  linarith only [he',mul_le_mul_of_nonneg_right hu (sq_nonneg (x:ℚ))]

theorem main_root (v : Valid d) (ht : 0 ≤ t) (hm : d.main t x y) (hw : d.w x y = 0) :
    d.root x ∧ |y| = d.height x := by
  have hq := hm.2
  rw [local_eq,hw] at hq
  push_cast at hq
  have hh : d.b*(d.z y)^2 ≤ d.H := by
    apply (Int.cast_le (R := ℚ)).mp
    push_cast
    linarith only [hq,mul_nonneg ht (sq_nonneg (x:ℚ))]
  have hz : d.z y < d.T := by
    by_contra! hn
    have hs : d.T^2 ≤ (d.z y)^2 := by nlinarith only [hn,v.Tpos]
    exact (not_le_of_gt (htop v)) ((mul_le_mul_of_nonneg_left hs v.bpos.le).trans hh)
  unfold w at hw
  have he : x^2+d.s = d.b*d.z y := by omega
  have hx : x^2 < d.h^2 := by
    linarith only [he,v.residue,mul_lt_mul_of_pos_left hz v.bpos]
  obtain ⟨h₁,h₂⟩ := (square v).mp hx
  refine ⟨⟨h₁,h₂,d.T-d.z y,?_⟩,?_⟩
  · linarith only [he,v.residue]
  · unfold height
    rw [he,Int.mul_ediv_cancel_left _ v.bpos.ne']
    unfold z
    omega

end Ellipse.Data
