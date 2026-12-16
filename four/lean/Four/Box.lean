import Four.Frobenius

/-! The exact maximum among unique two-generator expressions with a prescribed shift excluded. -/
namespace Four
set_option autoImplicit false
variable {A B u v x y r s t n : ℤ}

structure Box (A B u v x y : ℤ) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  xb : x < B
  ya : y < A
  cut : x < u ∨ y < v

def top (A B u v : ℤ) := frob A B + contribution A B u v

theorem Box.bound (h : Box A B u v x y) (ha : 0 < A) (hb : 0 < B) :
    A*x+B*y ≤ top A B u v := by
  have hi := mul_le_mul_of_nonneg_left (show x ≤ B-1 by have := h.xb; omega) ha.le
  have hj := mul_le_mul_of_nonneg_left (show y ≤ A-1 by have := h.ya; omega) hb.le
  unfold top frob contribution
  split
  · rcases h.cut with g|g
    · have hh := mul_le_mul_of_nonneg_left (show x ≤ u-1 by omega) ha.le
      linarith [le_max_left (A*u) (B*v)]
    · have hh := mul_le_mul_of_nonneg_left (show y ≤ v-1 by omega) hb.le
      linarith [le_max_right (A*u) (B*v)]
  · linarith

theorem attain (ha : 0 < A) (hb : 0 < B) (_hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hub : u < B) (ht : 0 < A*u+B*v) :
    ∃ x y, Box A B u v x y ∧ A*x+B*y=top A B u v := by
  unfold top frob contribution
  by_cases h : v < A
  · simp only [h,↓reduceIte]
    rcases le_total (A*u) (B*v) with le|le
    · have hpos : 0 < v := by
        by_contra! hn
        have := mul_nonpos_of_nonneg_of_nonpos hb.le hn
        omega
      refine ⟨B-1,v-1,⟨by omega,by omega,by omega,by omega,.inr (by omega)⟩,?_⟩
      rw [max_eq_right le]
      ring
    · have hpos : 0 < u := by
        by_contra! hn
        have := mul_nonpos_of_nonneg_of_nonpos ha.le hn
        omega
      refine ⟨u-1,A-1,⟨by omega,by omega,by omega,by omega,.inl (by omega)⟩,?_⟩
      rw [max_eq_left le]
      ring
  · refine ⟨B-1,A-1,⟨by omega,by omega,by omega,by omega,.inr (by omega)⟩,?_⟩
    simp only [h,↓reduceIte]
    ring

theorem shift_sign (hb : 0 < B) (hx : x < B) (hr : 0 ≤ r) (eq : x-r=B*n) : n ≤ 0 := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) hb.le
  rw [mul_one] at this
  omega

theorem Box.unique (h : Box A B u v x y) (ha : 0 < A) (hb : 0 < B)
    (hc : IsCoprime A B) (hr : 0 ≤ r) (hs : 0 ≤ s) (e : A*x+B*y=A*r+B*s) :
    x=r ∧ y=s := by
  obtain ⟨k,em,en⟩ := exchange hb hc e
  have hi := shift_sign hb h.xb hr em
  have hj := shift_sign ha h.ya hs (show y-s=A*(-k) by linarith)
  have hz : k=0 := by omega
  rw [hz,mul_zero] at em en
  omega

theorem Box.no_shift (h : Box A B u v x y) (ha : 0 < A) (hb : 0 < B)
    (hc : IsCoprime A B) (hu : 0 ≤ u) (hv : 0 ≤ v) (het : t=A*u+B*v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 < n) (e : A*x+B*y=A*r+B*s+t*n) : False := by
  obtain ⟨e₁,e₂⟩ := h.unique ha hb hc (add_nonneg hr (mul_nonneg hu hn.le))
    (add_nonneg hs (mul_nonneg hv hn.le)) (by rw [e,het]; ring)
  have hi := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) hu
  have hj := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) hv
  rw [mul_one] at hi hj
  rcases h.cut with g|g <;> omega

end Four
