import PathSum.Core

namespace PathSum
set_option autoImplicit false

variable {b C l r A : ℕ} {v : Quad}

theorem row_unpack {f x : ℕ} (ha : b < A) (h : A*x + f = A*C+b) :
    x ≤ C ∧ (f < A → x = C ∧ f = b) := by
  have hx : x ≤ C := by
    by_contra! hn
    have ht := Nat.mul_le_mul_left A (show C+1 ≤ x from hn)
    rw [Nat.mul_add,mul_one] at ht
    omega
  refine ⟨hx,?_⟩
  intro hf
  by_cases he : x = C
  · subst x
    exact ⟨rfl,Nat.add_left_cancel h⟩
  · have ht := Nat.mul_le_mul_left A (show x+1 ≤ C by omega)
    rw [Nat.mul_add,mul_one] at ht
    omega

theorem small_factor (h : basic b C l r) (hv : v.pos) (hs : l*v.U + r*v.V ≤ C) :
    v.F ≤ C^2 := by
  have hu : v.U ≤ l*v.U := Nat.le_mul_of_pos_left _ h.2.1
  have hw : v.V ≤ r*v.V := Nat.le_mul_of_pos_left _ h.2.2.1
  have hp : 0 < v.U*v.V :=
    Nat.mul_pos (Nat.mul_pos hv.1 hv.2.1) (Nat.mul_pos hv.2.2.1 hv.2.2.2)
  rw [pow_two]
  exact (Nat.le_of_dvd hp (divides v)).trans (Nat.mul_le_mul (by omega) (by omega))

theorem row_iff (h : basic b C l r) (hb : b < A) (hc : C^2 < A) (v : Quad) :
    path (l*A) 1 (r*A) (A*C+b) v ↔ core b C l r v := by
  rw [path,show l*A*v.U + 1*v.F + r*A*v.V = A*(l*v.U+r*v.V)+v.F by ring]
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨hx,hf⟩ := row_unpack hb he
    exact ⟨hv,hf ((small_factor h hv hx).trans_lt hc)⟩
  · rintro ⟨hv,he,hf⟩
    exact ⟨hv,by rw [he,hf]⟩

theorem path_exact : pathLaw := by
  intro b C l r A h hb hc
  have he : path (l*A) 1 (r*A) (A*C+b) = core b C l r :=
    funext fun v => propext (row_iff h hb hc v)
  rw [he]
  exact split _ _ _ _ h

end PathSum
