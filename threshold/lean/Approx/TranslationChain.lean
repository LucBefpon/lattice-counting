import Approx.TranslationPrefix
import Mathlib.Data.Nat.GCD.Basic

/-!
# Signed-frequency approximation by a continued fraction

The recursion computes consecutive denominators and carries both
rational shifts. Quotients at most 3N are connectors. Removing them
costs a uniform error independent of all retained quotients.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

structure Pair where
  a : ℕ
  b : ℕ

def addQ (q : ℕ) (p : Pair) : Pair := ⟨p.b, p.a+q*p.b⟩

def den : List ℕ → Pair
  | [] => ⟨1,1⟩
  | q::qs => addQ q (den qs)

theorem den_good (qs : List ℕ) :
    0 < (den qs).a ∧ 0 < (den qs).b ∧ Nat.Coprime (den qs).a (den qs).b := by
  induction qs with
  | nil => simp [den]
  | cons q qs ih =>
    simp only [den, addQ, Nat.coprime_add_mul_right_right]
    exact ⟨ih.2.1, Nat.add_pos_left ih.1 _, ih.2.2.symm⟩

theorem den_ordered {qs : List ℕ} (h : ∀ q ∈ qs, 0 < q) :
    (den qs).a ≤ (den qs).b := by
  cases qs with
  | nil => simp [den]
  | cons q qs =>
    have hq := h q (by simp)
    exact (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_add_left _ _)

theorem tooth_bound (x : ℚ) : |tooth x| ≤ 1/2 := by
  unfold tooth lin
  exact abs_le.mpr ⟨by linarith only [Int.fract_nonneg x],
    by linarith only [Int.fract_lt_one x]⟩

theorem bern_bound (x : ℚ) : |bern x| ≤ 1/6 := by
  have h := mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
  unfold bern quad
  exact abs_le.mpr ⟨by linarith only [sq_nonneg (Int.fract x-1/2)],
    by linarith only [h]⟩

theorem quad_range {u v : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |quad u - quad v| ≤ |u-v| := by
  have h : |u+v-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show quad u - quad v = (u-v)*(u+v-1) by unfold quad; ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h

theorem bern_le {x y : ℚ} (h : x ≤ y) : |bern x - bern y| ≤ y-x := by
  have hx := Int.fract_nonneg x
  have hx' := (Int.fract_lt_one x).le
  have hy := Int.fract_nonneg y
  have hy' := (Int.fract_lt_one y).le
  unfold bern
  rcases (Int.floor_mono h).eq_or_lt with he | hl
  · refine (quad_range hx hx' hy hy').trans ?_
    rw [Int.fract, Int.fract, he, sub_sub_sub_cancel_right, abs_of_nonpos (sub_nonpos.mpr h)]
    ring_nf
    exact le_rfl
  · have h₁ := quad_range hx hx' zero_le_one le_rfl
    have h₂ := quad_range le_rfl zero_le_one hy hy'
    rw [abs_of_nonpos (sub_nonpos.mpr hx')] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr hy)] at h₂
    rw [show quad 1 = quad 0 by unfold quad; norm_num] at h₁
    refine (abs_sub_le _ (quad 0) _).trans ((add_le_add h₁ h₂).trans ?_)
    have hh : (⌊x⌋ : ℚ)+1 ≤ (⌊y⌋ : ℚ) := by exact_mod_cast hl
    unfold Int.fract
    linarith only [hh]

theorem bern_lipschitz (x y : ℚ) : |bern x - bern y| ≤ |x-y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact bern_le h
  · rw [abs_sub_comm (bern x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact bern_le h

def keep (N q : ℕ) (x : ℚ) : ℚ :=
  if 3*N < q then (q : ℚ)*bern x else 0

def waves (N : ℕ) : List ℕ → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | q::qs, x, y => keep N q x - waves N qs (y+q*x) x

def remainder (N : ℕ) (qs : List ℕ) (x y : ℚ) : ℚ :=
  2*ded (den qs).a (den qs).b x y -
    ((den qs).a : ℚ)/(den qs).b*bern y - waves N qs x y

theorem remainder_cons (N q : ℕ) (qs : List ℕ) (x y : ℚ) :
    let p := den (q::qs)
    remainder N (q::qs) x y =
      2*tooth x*tooth y +
      bern ((p.b : ℚ)*x+p.a*y) / ((p.a : ℚ)*p.b) +
      ((q : ℚ)*bern x - keep N q x) - remainder N qs (y+q*x) x := by
  let p := den (q::qs)
  have hg := den_good (q::qs)
  have e := solution p.a p.b x y hg.1 hg.2.1 hg.2.2
  have he : (p.b : ℚ)/p.a * bern x =
      ((den qs).a : ℚ)/(den qs).b * bern x + q*bern x := by
    have hh := (pos_cast (den_good qs).2.1).ne'
    simp only [p, den, addQ, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hd : ded p.b p.a y x = ded (den qs).a (den qs).b (y+q*x) x :=
    euclidean hg.1 _ _ x y
  rw [hd, he] at e
  dsimp only
  change 2*ded p.a p.b x y - (p.a : ℚ)/p.b*bern y -
    (keep N q x - waves N qs (y+q*x) x) = _
  unfold remainder
  linarith only [e]

theorem small_quotient (N q : ℕ) (x : ℚ) :
    |(q : ℚ)*bern x - keep N q x| ≤ N/2 := by
  unfold keep
  split
  · rw [sub_self, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) zero_le_two
  · next h =>
    have hq : (q : ℚ) ≤ 3*N := by exact_mod_cast le_of_not_gt h
    rw [sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
    linarith only [mul_le_mul_of_nonneg_left (bern_bound x) (Nat.cast_nonneg (α := ℚ) q), hq]

theorem remainder_bound (N : ℕ) (qs : List ℕ) (x y : ℚ) :
    |remainder N qs x y| ≤ (N+1 : ℚ)*qs.length + 1 := by
  induction qs generalizing x y with
  | nil =>
    have h : ded 1 1 x y = tooth y * tooth (Int.fract y+x) := by
      simp [ded, grid, tooth]
    have h₁ := mul_le_mul (tooth_bound y) (tooth_bound (Int.fract y+x))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₁
    simp only [remainder,den,h,Nat.cast_one,div_one,one_mul,waves,sub_zero,List.length_nil,
      Nat.cast_zero,mul_zero,zero_add]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp (bern_bound y)).2],
      by linarith only [(abs_le.mp h₁).2,(abs_le.mp (bern_bound y)).1]⟩
  | cons q qs ih =>
    let p := den (q::qs)
    have h₁ := mul_le_mul (tooth_bound x) (tooth_bound y) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₁
    have h₂ : |bern ((p.b : ℚ)*x+p.a*y) / ((p.a : ℚ)*p.b)| ≤ 1/6 := by
      have hpos : (1 : ℚ) ≤ (p.a : ℚ)*p.b := by
        exact_mod_cast Nat.mul_pos (den_good (q::qs)).1 (den_good (q::qs)).2.1
      rw [abs_div, abs_of_nonneg (zero_le_one.trans hpos)]
      exact (div_le_self (abs_nonneg _) hpos).trans (bern_bound _)
    have h₃ := small_quotient N q x
    have h₄ := ih (y+q*x) x
    rw [remainder_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hn := Nat.cast_nonneg (α := ℚ) N
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,
      (abs_le.mp h₃).1,(abs_le.mp h₄).2, hn], by linarith only [(abs_le.mp h₁).2,
      (abs_le.mp h₂).2,(abs_le.mp h₃).2,(abs_le.mp h₄).1, hn]⟩

theorem waves_bound (N : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, 0 < q) (x y : ℚ) :
    |2*ded (den qs).a (den qs).b x y - waves N qs x y| ≤ (N+1 : ℚ)*qs.length + 2 := by
  have hr := remainder_bound N qs x y
  have hg := den_good qs
  have hp := pos_cast hg.2.1
  have hq : ((den qs).a : ℚ)/(den qs).b ≤ 1 := (div_le_one hp).mpr
    (Nat.cast_le.mpr (den_ordered h))
  have ht : |((den qs).a : ℚ)/(den qs).b*bern y| ≤ 1/6 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans (bern_bound _)
  unfold remainder at hr
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hr).1,(abs_le.mp ht).1],
    by linarith only [(abs_le.mp hr).2,(abs_le.mp ht).2]⟩

theorem keep_lipschitz (N q : ℕ) (x x' : ℚ) :
    |keep N q x - keep N q x'| ≤ (q : ℚ)*|x-x'| := by
  unfold keep
  split
  · rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
    exact mul_le_mul_of_nonneg_left (bern_lipschitz _ _) (Nat.cast_nonneg _)
  · rw [sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- No large frequency can multiply the phase error by more than the
    original denominator after accounting for its quotient. -/
theorem waves_stable (N : ℕ) (qs : List ℕ) (x y x' y' : ℚ)
    (h : (den qs).b*|x-x'| + (den qs).a*|y-y'| ≤ (1 : ℚ)) :
    |waves N qs x y - waves N qs x' y'| ≤ qs.length := by
  induction qs generalizing x y x' y' with
  | nil => simp [waves]
  | cons q qs ih =>
    have hg := den_good qs
    have hy : |y+q*x-(y'+q*x')| ≤ |y-y'| + (q : ℚ)*|x-x'| := by
      rw [show y+q*x-(y'+q*x') = (y-y')+q*(x-x') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
    simp only [den, addQ, Nat.cast_add, Nat.cast_mul] at h
    have h' : (den qs).b*|y+q*x-(y'+q*x')| + (den qs).a*|x-x'| ≤ (1 : ℚ) := by
      linarith only [h, mul_le_mul_of_nonneg_left hy (pos_cast hg.2.1).le]
    have hb : (1 : ℚ) ≤ ((den qs).b : ℚ) := by exact_mod_cast hg.2.1
    have hc : (q : ℚ)*|x-x'| ≤ 1 := by
      linarith only [h, mul_le_mul_of_nonneg_left hb
        (mul_nonneg (Nat.cast_nonneg (α := ℚ) q) (abs_nonneg (x-x'))),
        mul_nonneg (pos_cast hg.1).le (abs_nonneg (x-x')),
        mul_nonneg (pos_cast hg.2.1).le (abs_nonneg (y-y'))]
    rw [waves, waves, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    rw [List.length_cons, Nat.cast_succ, add_comm ((qs.length : ℚ))]
    exact add_le_add ((keep_lipschitz _ _ _ _).trans hc) (ih _ _ _ _ h')

theorem waves_periodic (N : ℕ) (qs : List ℕ) (x y : ℚ) (u v : ℤ) :
    waves N qs (x+u) (y+v) = waves N qs x y := by
  induction qs generalizing x y u v with
  | nil => rfl
  | cons q qs ih =>
    rw [waves, waves, show y+v+(q : ℚ)*(x+u) = y+q*x+((↑(v+q*u : ℤ)) : ℚ) by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring, ih]
    simp only [keep, bern, Int.fract_add_intCast]

end Approx.Translation
