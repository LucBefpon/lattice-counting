import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Consecutive levels from designated variable quotients

A periodic second Bernoulli polynomial is represented by integer
numerators after removing its constant term. At frequency N/p the
quotient w p² restores the desired pair modulo N. Its signed contribution
to the count is exactly w times the centered residue modulo the odd p.

The second part assumes a separated block identity and a coding of the
accepted samples by verifier pairs. It proves that each level of the
resulting consecutive interval is equivalent to the corresponding
witness type. The continued-fraction and circuit constructions supplying
these hypotheses are separate mathematical arguments.
-/
namespace Upper.Projections
set_option autoImplicit false
open Finset

/-- N² times B(x/N) minus its constant contribution N²/6. -/
def quad (N x : ℕ) : ℤ :=
  ((x % N : ℕ) : ℤ) * (((x % N : ℕ) : ℤ) - (N : ℤ))

def wave (N r x : ℕ) : ℤ := quad N (r * (x+1)) - quad N (r*x)

/-- The final residue is included, with its forward neighbor zero. -/
theorem forward {p : ℕ} (hp : 0 < p) (x : ℕ) :
    quad p (x+1) - quad p x = 2 * ((x % p : ℕ) : ℤ) + 1 - (p : ℤ) := by
  have small := Nat.mod_lt x hp
  unfold quad
  rw [← Nat.mod_add_mod x p 1]
  rcases (show x % p + 1 = p ∨ x % p + 1 < p by omega) with h | h
  · rw [h,Nat.mod_self,Nat.cast_zero]
    have e : (p : ℤ) = ((x % p : ℕ) : ℤ) + 1 := by omega
    rw [e]
    ring
  · rw [Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
    ring

theorem scaled (r p x : ℕ) :
    quad (r*p) (r*x) = (r : ℤ)^2 * quad p x := by
  simp only [quad, Nat.mul_mod_mul_left,Nat.cast_mul]
  ring

/-- A designated quotient need only annihilate its frequency modulo N. -/
theorem restore {N p r : ℕ} (e : r*p=N) (w : ℕ) :
    N ∣ w*p^2*r := by
  exact ⟨w*p,by rw [← e]; ring⟩

theorem restore_pair {N p r : ℕ} (hN : 1 < N) (e : r*p=N) (w : ℕ) :
    (1+w*p^2*r)%N=1 := by
  obtain ⟨k,hk⟩ := restore e w
  rw [hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hN]

/-- The denominator-cleared unit-step identity at every sample. -/
theorem unit_stride {N p r h : ℕ} (e : r*p=N) (odd : p=2*h+1) (w x : ℕ) :
    ((w*p^2 : ℕ) : ℤ) * wave N r x =
      2 * (N : ℤ)^2 * ((w : ℤ) * (((x%p : ℕ) : ℤ) - (h : ℤ))) := by
  have hp : 0 < p := by omega
  have hcast : (p : ℤ)=2*(h : ℤ)+1 := by omega
  have step : quad p (x+1) - quad p x =
      2 * (((x%p : ℕ) : ℤ) - (h : ℤ)) := by
    rw [forward hp, hcast]
    ring
  rw [← e,wave,scaled,scaled,← mul_sub,step]
  simp only [Nat.cast_mul,Nat.cast_pow]
  ring

structure Digits (I : Type) where
  N : ℕ
  pos : 0 < N
  p : I → ℕ
  h : I → ℕ
  r : I → ℕ
  w : I → ℕ
  odd : ∀ i, p i = 2 * h i + 1
  divides : ∀ i, r i * p i = N

namespace Digits
variable {I : Type} [Fintype I] (d : Digits I)

def index (x : ℕ) := ∑ i, d.w i * (x % d.p i)
def center := ∑ i, d.w i * d.h i

/-- Integer evaluation of the explicitly weighted quadratic differences. -/
def contribution (x : ℕ) : ℤ :=
  (∑ i, ((d.w i * d.p i ^ 2 : ℕ) : ℤ) * wave d.N (d.r i) x) / (2*(d.N : ℤ)^2)

theorem decode (x : ℕ) :
    d.contribution x = (d.index x : ℤ) - (d.center : ℤ) := by
  have hz : 2*(d.N : ℤ)^2 ≠ 0 :=
    Int.mul_ne_zero (by decide) (pow_ne_zero _ (ne_of_gt (Int.natCast_pos.mpr d.pos)))
  have step (i : I) := unit_stride (d.divides i) (d.odd i) (d.w i) x
  unfold contribution
  simp only [step,← mul_sum,Int.mul_ediv_cancel_left _ hz]
  simp only [mul_sub,sum_sub_distrib,index,center,Nat.cast_sum,Nat.cast_mul]

end Digits

/-- A separated central block with an endpoint correction.
The quantity penalty is zero exactly for the valid encodings.
The function f will be the integer-valued denumerant in the application. -/
structure Block (I : Type) [Fintype I] where
  d : Digits I
  T : ℕ
  width : ℕ
  k : ℤ
  f : ℕ → ℤ
  penalty : ℕ → ℤ
  gap : ∀ x, x < d.N → penalty x = 0 ∨ (width : ℤ) ≤ penalty x
  endpoint : penalty 0 ≠ 0
  profile : ∀ x, x < d.N →
    f (T+x) = k + penalty x + d.center + d.contribution x + if x=0 then 1 else 0
  outside : ∀ t, t < T ∨ T+d.N ≤ t → f t < k ∨ k + (width : ℤ) ≤ f t

namespace Block
variable {I : Type} [Fintype I] (b : Block I)

def Level (y : Fin b.width) := {t : ℕ // b.f t = b.k + y.val}
def Accepted := {x : ℕ // x < b.d.N ∧ b.penalty x = 0}
def Sample (y : Fin b.width) := {x : b.Accepted // b.d.index x.val = y.val}

/-- Neither rejected samples nor amounts outside the block can hit a level. -/
theorem level_iff (y : Fin b.width) (t : ℕ) :
    b.f t = b.k + y.val ↔
      b.T ≤ t ∧ t-b.T < b.d.N ∧ b.penalty (t-b.T) = 0 ∧
        b.d.index (t-b.T) = y.val := by
  have hy := y.isLt
  constructor
  · intro hit
    have inside : b.T ≤ t ∧ t-b.T < b.d.N := by
      by_contra h
      have bad := b.outside t (by omega)
      omega
    have e := b.profile (t-b.T) inside.2
    rw [Nat.add_sub_of_le inside.1,b.d.decode] at e
    have valid := b.gap (t-b.T) inside.2
    have hn := b.endpoint
    split at e
    · next hz => rw [hz] at valid e; omega
    · omega
  · rintro ⟨ht,hs,hp,hd⟩
    have hn : t-b.T ≠ 0 := fun h => b.endpoint (h ▸ hp)
    have e := b.profile (t-b.T) hs
    rw [Nat.add_sub_of_le ht,b.d.decode,hp,hd,ite_eq_right hn] at e
    omega

def locate (y : Fin b.width) : b.Level y ≃ b.Sample y where
  toFun u :=
    let h := (b.level_iff y u.val).mp u.property
    ⟨⟨u.val-b.T,h.2.1,h.2.2.1⟩,h.2.2.2⟩
  invFun x := ⟨b.T+x.val.val,by
    rw [b.level_iff,Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _,x.val.property.1,x.val.property.2,x.property⟩⟩
  left_inv u := Subtype.ext (Nat.add_sub_of_le ((b.level_iff y u.val).mp u.property).1)
  right_inv _ := Subtype.ext (Subtype.ext (Nat.add_sub_cancel_left _ _))

variable {Z : Type} (R : Fin b.width → Z → Prop)

/-- An accepted sample records a free input and its accepting witness. -/
structure Coding where
  pair : b.Accepted ≃ {v : Fin b.width × Z // R v.1 v.2}
  digits : Fin b.width → I → ℕ
  rank : ∀ y, (∑ i, b.d.w i * digits y i) = y.val
  record : ∀ x i, x.val % b.d.p i = digits (pair x).val.1 i

namespace Coding
variable {b R} (a : b.Coding R)

theorem index_eq (x : b.Accepted) :
    b.d.index x.val = (a.pair x).val.1.val := by
  simp only [Digits.index,a.record,a.rank]

def read (y : Fin b.width) : b.Sample y ≃ {z : Z // R y z} where
  toFun x := ⟨(a.pair x.val).val.2,by
    have e : (a.pair x.val).val.1 = y := Fin.ext ((a.index_eq x.val).symm.trans x.property)
    exact Eq.mp (congrArg (fun q => R q (a.pair x.val).val.2) e) (a.pair x.val).property⟩
  invFun z :=
    let v : {v : Fin b.width × Z // R v.1 v.2} := ⟨(y,z.val),z.property⟩
    ⟨a.pair.symm v,by rw [a.index_eq,Equiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply a.pair.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact Prod.ext (Fin.ext (x.property.symm.trans (a.index_eq x.val))) rfl
  right_inv z := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

def verifier (y : Fin b.width) : b.Level y ≃ {z : Z // R y z} :=
  (b.locate y).trans (a.read y)

include a in
theorem histogram (y : Fin b.width) :
    Nat.card {t : ℕ // b.f t = b.k + y.val} = Nat.card {z : Z // R y z} :=
  Nat.card_congr (a.verifier y)

include a in
theorem attained (y : Fin b.width) :
    (∃ t, b.f t = b.k + y.val) ↔ ∃ z, R y z := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,(a.verifier y ⟨t,ht⟩).property⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,((a.verifier y).symm ⟨z,hz⟩).property⟩

include a in
theorem coverage :
    (∀ k : ℤ, b.k ≤ k → k < b.k + b.width → ∃ t, b.f t = k) ↔
      ∀ y, ∃ z, R y z := by
  constructor
  · intro all y
    have h := y.isLt
    exact (a.attained y).mp (all _ (by omega) (by omega))
  · intro all k lo hi
    let y : Fin b.width := ⟨(k-b.k).toNat,by omega⟩
    have rank : b.k + (y.val : ℤ) = k := by change b.k + ((k-b.k).toNat : ℤ) = k; omega
    simpa only [rank] using (a.attained y).mpr (all y)

/-- A bijection of distinct attained values with the projection onto
the verifier's free inputs, with no multiplicity from the witnesses. -/
def image :
    {k : ℤ // b.k ≤ k ∧ k < b.k + b.width ∧ ∃ t, b.f t = k} ≃
      {y : Fin b.width // ∃ z, R y z} where
  toFun k :=
    let y : Fin b.width := ⟨(k.val-b.k).toNat,by have := k.property.2.1; omega⟩
    ⟨y,by
      apply (a.attained y).mp
      have rank : b.k + (y.val : ℤ) = k.val := by
        change b.k + ((k.val-b.k).toNat : ℤ) = k.val
        have := k.property.1
        omega
      rw [rank]
      exact k.property.2.2⟩
  invFun y := ⟨b.k + (y.val.val : ℤ), by
    have := y.val.isLt
    exact ⟨by omega, by omega, (a.attained y.val).mpr y.property⟩⟩
  left_inv k := by
    apply Subtype.ext
    change b.k + ((k.val-b.k).toNat : ℤ) = k.val
    have := k.property.1
    omega
  right_inv y := by
    apply Subtype.ext
    apply Fin.ext
    change (b.k + (y.val.val : ℤ) - b.k).toNat = y.val.val
    omega

include a in
theorem distinct_values :
    Nat.card {k : ℤ // b.k ≤ k ∧ k < b.k + b.width ∧ ∃ t, b.f t = k} =
      Nat.card {y : Fin b.width // ∃ z, R y z} :=
  Nat.card_congr a.image

end Coding
end Block
end Upper.Projections
