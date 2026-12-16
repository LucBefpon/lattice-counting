import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Packing equations and transferring to a right simplex

This file covers the last compression step. It separates the numerical
bound forcing two exact rows from the determinant condition making
their positive combination pairwise coprime. A final lemma gives the
single right-simplex reduction at the level of fibre lengths.
-/
namespace Upper.Compression
set_option autoImplicit false
open Finset

structure Column where
  s : ℕ
  r : ℕ

def weight (T t : ℕ) (x : Column) := T*x.s + t*x.r

/-- The first row bounds the second on every possible solution. -/
theorem scalar_iff {T t S J u v : ℕ}
    (ht : t*J < T) (hp : 0 < t) (cap : u ≤ S → t*v < T) :
    T*u+t*v = T*S+t*J ↔ u=S ∧ v=J := by
  refine ⟨fun h => ?_, fun e => by rw [e.1,e.2]⟩
  have h₁ : u ≤ S := by
    by_contra bad
    have less := Nat.mul_le_mul_left T (show S+1 ≤ u by omega)
    rw [Nat.mul_succ] at less
    omega
  have h₂ := cap h₁
  have eq : u = S := by
    by_contra bad
    have less := Nat.mul_le_mul_left T (show u+1 ≤ S by omega)
    rw [Nat.mul_succ] at less
    omega
  rw [eq] at h
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)⟩

theorem pack {I : Type} [Fintype I] {T t S J : ℕ}
    (a : I → Column) (x : I → ℕ)
    (ht : t*J < T) (hp : 0 < t)
    (cap : (∑ i, (a i).s * x i) ≤ S → t*(∑ i, (a i).r*x i) < T) :
    (∑ i, weight T t (a i) * x i) = T*S+t*J ↔
    (∑ i, (a i).s * x i) = S ∧ (∑ i, (a i).r*x i) = J := by
  simp only [weight,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  exact scalar_iff ht hp cap

/-- Eliminate the first component from two congruences. The statement
works for either orientation of the truncated determinant. -/
theorem determinant {p T t : ℕ} {x y : Column}
    (hx : p ∣ weight T t x) (hy : p ∣ weight T t y) :
    p ∣ t*(x.r*y.s - y.r*x.s) := by
  have h : weight T t y*x.s ≡ weight T t x*y.s [MOD p] := by
    exact (dvd_mul_of_dvd_left hy _).modEq_zero_nat.trans
      (dvd_mul_of_dvd_left hx _).zero_modEq_nat
  have e : t*(y.r*x.s) ≡ t*(x.r*y.s) [MOD p] := by
    apply Nat.ModEq.add_left_cancel' (T*x.s*y.s)
    convert h using 1 <;> unfold weight <;> ring
  rw [Nat.mul_sub]
  exact e.dvd'

private theorem div_normalized {p P T t : ℕ} {x : Column}
    (hx : p ∣ weight T t x) (hP : p ∣ P)
    (hT : T ≡ 1 [MOD P]) (ht : t ≡ 1 [MOD P]) : p ∣ x.s+x.r := by
  have e : weight T t x ≡ x.s+x.r [MOD p] := by
    simpa only [weight,one_mul] using
      ((hT.of_dvd hP).mul_right x.s).add ((ht.of_dvd hP).mul_right x.r)
  exact Nat.modEq_zero_iff_dvd.mp (e.symm.trans hx.modEq_zero_nat)

/-- No prime has to be found during the construction. The two premises
on prime factors can be supplied by gcd stripping and the tag choices. -/
theorem coprime {P T t : ℕ} {x y : Column}
    (hT : T ≡ 1 [MOD P]) (ht : t ≡ 1 [MOD P])
    (h₁ : Nat.Coprime (x.s+x.r) P)
    (h₂ : Nat.Coprime (t*x.r) T)
    (shared : ∀ p : ℕ, p.Prime → p ∣ x.s → p ∣ y.s → p ∣ P)
    (strip : ∀ p : ℕ, p.Prime → (¬p ∣ P) → p ∣ x.r*y.s-y.r*x.s → p ∣ t) :
    Nat.Coprime (weight T t x) (weight T t y) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have hn : ¬p ∣ P := by
    intro h
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,div_normalized hx h hT ht,h⟩ h₁
  have hu : ¬p ∣ T := by
    intro h
    have e : weight T t x ≡ t*x.r [MOD p] := by
      simpa only [weight,zero_add] using
        (dvd_mul_of_dvd_left h x.s).modEq_zero_nat.add_right (t*x.r)
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,Nat.modEq_zero_iff_dvd.mp (e.symm.trans hx.modEq_zero_nat),h⟩ h₂
  have small : p ∣ t := (hp.dvd_or_dvd (determinant hx hy)).elim id (strip p hp hn)
  have leading (z : Column) (hz : p ∣ weight T t z) : p ∣ z.s := by
    have e : weight T t z ≡ T*z.s [MOD p] := by
      simpa only [weight,add_zero] using
        (dvd_mul_of_dvd_left small z.r).modEq_zero_nat.add_left (T*z.s)
    exact (hp.dvd_or_dvd
      (Nat.modEq_zero_iff_dvd.mp (e.symm.trans hz.modEq_zero_nat))).resolve_left hu
  exact hn (shared p hp (leading x hx) (leading y hy))

/-- One more axis turns equality into a congruence of fibre counts. -/
theorem slack {M J q u : ℕ} (hm : 0<M) (hj : 0<J) (hu : u<q) :
    (M*J*q-1)*u/q + 1 = M*J*u + if u=0 then 1 else 0 := by
  by_cases hz : u=0
  · simp [hz]
  have hq : 0<q := by omega
  have hp : 0<M*J*q := Nat.mul_pos (Nat.mul_pos hm hj) hq
  have hv : 0<M*J*u := Nat.mul_pos (Nat.mul_pos hm hj) (by omega)
  have e : (M*J*q-1)*u+u = M*J*u*q := by
    calc
      _ = (M*J*q-1+1)*u := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp]; ring
  have low : M*J*u-1 ≤ (M*J*q-1)*u/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.sub_mul,one_mul]
    omega
  have high : (M*J*q-1)*u/q < M*J*u :=
    (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  rw [ite_eq_right hz]
  omega

theorem fibres {I : Type} {M J q : ℕ} (hm : 0<M) (hj : 0<J)
    (xs : Finset I) (u h : I → ℕ) (hu : ∀ x ∈ xs, u x < q) :
    (∑ x ∈ xs, (M*h x + ((M*J*q-1)*u x/q + 1))) ≡
      (xs.filter fun x => u x=0).card [MOD M] := by
  have e : (∑ x ∈ xs, (M*h x + ((M*J*q-1)*u x/q + 1))) =
      ∑ x ∈ xs, (M*(h x+J*u x) + if u x=0 then 1 else 0) := by
    apply sum_congr rfl
    intro x hx
    rw [slack hm hj (hu x hx)]
    ring
  rw [e,sum_add_distrib,← mul_sum,sum_boole]
  exact Nat.ModEq.modulus_mul_add

end Upper.Compression
