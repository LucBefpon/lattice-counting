import Conic.Base
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Basic

namespace Conic
set_option autoImplicit false

variable {l i j : ℕ} {q b p : Seq}

theorem left_abs (h : valid l q b p) (hi : i ≤ l) :
    |left b (i+1)| = b (i+1) := by
  rw [next,first,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (tail h hi).1]

theorem strict_tail (h : valid l q b p) (hi : i < l) : b (i+1) < b i := by
  obtain ⟨hq,hb,_⟩ := data h hi
  nlinarith only [hq,hb,(tail h hi.le).1,(tail h hi).1]

theorem monotone (h : valid l q b p) (hij : i < j) (hj : j ≤ l) :
    b j < b i ∧ p i ≤ p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hb := strict_tail h (show j < l from hj)
    have hp := (init h (show j ≤ l by omega)).2.2
    rcases Nat.lt_succ_iff.mp hij |>.eq_or_lt with e | hlt
    · subst i
      exact ⟨hb,hp⟩
    · obtain ⟨h₁,h₂⟩ := ih hlt (by omega)
      exact ⟨hb.trans h₁,h₂.trans hp⟩

theorem balance (h : valid l q b p) (hi : i < l)
    {x y : ℤ} (hr : ray b p x y i) : |x| * p (i+1) = b (i+1) * |y| := by
  obtain ⟨r,_,hx,hy⟩ := hr
  rw [hx,hy,←next,abs_mul,abs_mul,left_abs h hi.le,abs_of_pos (init h hi.le).2.1]
  ring

theorem no_two (h : valid l q b p) (hij : i < j) (hj : j < l)
    {x y : ℤ} (hy : y ≠ 0) (h₁ : ray b p x y i) (h₂ : ray b p x y j) : False := by
  obtain ⟨hb,hp⟩ := monotone h (Nat.succ_lt_succ hij) hj
  have hx := mul_le_mul_of_nonneg_left hp (abs_nonneg x)
  have hz := mul_lt_mul_of_pos_right hb (abs_pos.mpr hy)
  rw [balance h (hij.trans hj) h₁,balance h hj h₂] at hx
  exact not_lt.mpr hx hz

theorem div_small {d a : ℤ} (hd : d ∣ a) (ha : |a| < d) : a = 0 :=
  abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ha ((dvd_abs d a).mpr hd))

theorem separated (h : valid l q b p) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : 4*|x*y| < b 0) :
    ∃ i, i < l ∧ 2*|y| *b (i+1) ≤ b 0 ∧ p (i+1) < 2*|y| := by
  have ha : 1 ≤ |x| := abs_pos.mpr hx
  have hc : 1 ≤ |y| := abs_pos.mpr hy
  rw [abs_mul] at hs
  have h2 : 2*|y| < b 0 := by nlinarith only [ha,hc,hs]
  have hl : 0 < l := by
    by_contra hn
    have : l = 0 := by omega
    subst l
    have := h.1
    omega
  have hex : ∃ i : ℕ, i < l ∧ 2*|y| *b (i+1) ≤ b 0 := by
    use l-1
    rw [Nat.sub_add_cancel hl, h.1, mul_one]
    exact ⟨by omega,h2.le⟩
  let j := Nat.find hex
  obtain ⟨hj,hb⟩ := Nat.find_spec hex
  refine ⟨j,hj,hb,?_⟩
  have hbig : b 0 < 2*|y| *b j := by
    by_cases h0 : j = 0
    · rw [h0]
      nlinarith only [hc,h2]
    · have e := Nat.find_min hex (show j-1 < Nat.find hex from Nat.sub_lt (by omega) (by decide))
      rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at e
      exact lt_of_not_ge fun hu => e ⟨by unfold j at *; omega,hu⟩
  have hi := identity h hj.le
  have ht := mul_nonneg (init h hj.le).1 (tail h hj.le).1.le
  have lt : p (j+1)*b j < 2*|y| *b j := by
    dsimp only [j] at *
    linarith only [hbig,hi,ht]
  exact lt_of_mul_lt_mul_right lt (le_trans (tail h hj.le).1.le (tail h hj.le).2)

theorem on_line (h : valid l q b p) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : b 0 ∣ x-b 1*y) (hs : 4*|x*y| < b 0) :
    ∃ i, i < l ∧ ray b p x y i := by
  obtain ⟨j,hj,hb,hp⟩ := separated h hx hy hs
  refine ⟨j,hj,line_of_det h hj.le hy hg ?_⟩
  apply div_small (det_dvd hg (in_lattice h hj.le).2)
  have ha := abs_sub_le (x*p (j+1)) 0 (left b (j+1)*y)
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (init h hj.le).2.1,
    left_abs h hj.le] at ha
  rw [abs_mul] at hs
  linarith only [ha,hb,hs,mul_lt_mul_of_pos_left hp (abs_pos.mpr hx)]

theorem rigid : smallProducts := by
  intro l q b p hv
  constructor
  · intro i hi
    have he := (in_lattice hv hi.le).2
    rw [next] at he
    exact ⟨(priced hv hi).1,he,(priced hv hi).2⟩
  · intro x y hx hy hg hs
    obtain ⟨i,hi,hr⟩ := on_line hv hx hy hg hs
    refine ⟨i,⟨hi,hr⟩,?_⟩
    rintro j ⟨hj,hq⟩
    rcases lt_trichotomy i j with h | h | h
    · exact (no_two hv h hj hy hr hq).elim
    · exact h.symm
    · exact (no_two hv h hi hy hq hr).elim

end Conic
