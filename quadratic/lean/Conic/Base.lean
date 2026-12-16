import Conic.Prefix

namespace Conic
set_option autoImplicit false

variable {l i : ℕ} {q b p : Seq}

def left (b : Seq) (i : ℕ) : ℤ := -((-1)^i * b i)

theorem next (b : Seq) (i : ℕ) : left b (i+1) = first b i := by
  unfold left first
  rw [pow_succ]
  ring

theorem leftrule (h : valid l q b p) (hi : i < l) :
    left b (i+2) = q i * left b (i+1) + left b i := by
  unfold left
  rw [pow_succ, pow_succ, (data h hi).2.1]
  ring

theorem in_lattice (h : valid l q b p) (hi : i ≤ l) :
    b 0 ∣ left b i - b 1 * p i ∧
    b 0 ∣ left b (i+1) - b 1 * p (i+1) := by
  induction i with
  | zero => simp [left, h.2.2.1, h.2.2.2.1]
  | succ j ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    have hj : j < l := hi
    refine ⟨h1,?_⟩
    rw [leftrule h hj, (data h hj).2.2,
      show q j * left b (j+1) + left b j - b 1 * (q j * p (j+1) + p j) =
        q j * (left b (j+1) - b 1 * p (j+1)) + (left b j - b 1 * p j) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) h0

theorem determinant (h : valid l q b p) (hi : i ≤ l) :
    left b i * p (i+1) - left b (i+1) * p i = (-1)^(i+1) * b 0 := by
  rw [next,identity h hi]
  unfold left first
  rw [pow_succ]
  ring

theorem det_dvd {x y u v a B : ℤ} (h : B ∣ x - a*y) (g : B ∣ u - a*v) :
    B ∣ x*v-u*y := by
  rw [show x*v-u*y = (x-a*y)*v-(u-a*v)*y by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left g _)

theorem line_of_det (h : valid l q b p) (hi : i ≤ l)
    {x y : ℤ} (hy : y ≠ 0) (hg : b 0 ∣ x-b 1*y)
    (hd : x*p (i+1) - left b (i+1)*y = 0) : ray b p x y i := by
  have hb : b 0 ≠ 0 := (lt_of_lt_of_le (tail h (Nat.zero_le _)).1 (tail h (Nat.zero_le _)).2).ne'
  have hu := (init h hi).2.1.ne'
  obtain ⟨d,he⟩ := det_dvd (in_lattice h hi).1 hg
  let r := d * (-1)^(i+1)
  have hd' : left b i * y - x * p i =
      r * (left b i * p (i+1) - left b (i+1) * p i) := by
    rw [he, determinant h hi]
    have hs : ((-1 : ℤ)^(i+1))^2 = 1 := by rw [←pow_mul, mul_comm, pow_mul]; simp
    change b 0 * d = d * (-1)^(i+1) * ((-1)^(i+1) * b 0)
    calc
      _ = d*b 0*((-1 : ℤ)^(i+1))^2 := by rw [hs,mul_one,mul_comm]
      _ = _ := by ring
  have hy' : y = r * p (i+1) := by
    have nz : left b i * p (i+1) - left b (i+1) * p i ≠ 0 := by
      rw [determinant h hi]
      exact mul_ne_zero (pow_ne_zero _ (by decide)) hb
    apply mul_left_cancel₀ nz
    calc
      _ = (left b i * y - x * p i)*p (i+1) + (x*p (i+1) - left b (i+1)*y)*p i := by ring
      _ = _ := by rw [hd',hd]; ring
  refine ⟨r,?_,?_,hy'⟩
  · exact fun hr => hy (by rw [hy', hr,zero_mul])
  · apply mul_right_cancel₀ hu
    rw [sub_eq_zero.mp hd, hy', next]
    ring

end Conic
