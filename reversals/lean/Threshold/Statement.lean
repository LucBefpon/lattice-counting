import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Ring.Int

/-!
# One triangle and three positive coin weights

At a shift −u/N write w = Ny+u−rv. The triangle in the coordinates
(v,y) is given by v ≥ 0, w ≥ 0 and bw+cv ≤ cM. The three coin values
are N, b, c with c = rb+Na. The signed integer a allows both signs of
the top slope. In particular r=2 and a negative give irredundant examples.
-/

namespace Threshold
set_option autoImplicit false
open Finset

abbrev Site := ℤ × ℤ
abbrev Coins := ℤ × ℤ × ℤ

def third (N r a b : ℤ) := r*b + N*a
def bottom (N c M : ℤ) := c*M-N+1
def column (N r u : ℤ) (p : Site) := N*p.2+u-r*p.1

def sites (N r b c M u : ℤ) :=
  (Icc 0 M ×ˢ Icc (-u) ((c+r)*M)).filter (fun p : Site =>
    0 ≤ column N r u p ∧ b*column N r u p+c*p.1 ≤ c*M)

def coins (N b c t : ℤ) :=
  (Icc 0 t ×ˢ Icc 0 t ×ˢ Icc 0 t).filter (fun x : Coins =>
      N*x.1 + b*x.2.1 + c*x.2.2 = t)

def block (N b c M u : ℤ) := c*M - (c*M-b*u) % N

def statement : Prop :=
  ∀ (N r a b M : ℤ), 0 < N → 0 ≤ r → 0 < b → 0 ≤ M → IsCoprime b N →
    let c := third N r a b
    0 < c →
    (∀ u : ℤ, 0 ≤ u → u < N →
      (sites N r b c M u).card = (coins N b c (block N b c M u)).card) ∧
    (∀ k : ℕ,
      (∃ u : ℤ, 0 ≤ u ∧ u < N ∧ (sites N r b c M u).card < k) ↔
      ∃ t : ℤ, bottom N c M ≤ t ∧ (coins N b c t).card < k)

end Threshold
