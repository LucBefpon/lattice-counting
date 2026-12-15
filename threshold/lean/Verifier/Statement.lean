import Threshold.WaveStatement
import Mathlib.Data.Fintype.Pi

/-!
# Boolean predicates encoded by consecutive levels of a three-coin count

Each local predicate is given with a support. The list of output wires
is in order of increasing significance. A level counts whole satisfying
assignments that induce the specified output. Variable values, internal
wire values and witness bits are all Boolean. No oracle hypotheses or
uninterpreted counting functions occur in the conclusion.
-/

namespace Verifier
set_option autoImplicit false
open Finset

structure Check (ι : Type) where
  scope : Finset ι
  accept : (ι → Bool) → Prop
  depends : ∀ v w, (∀ i ∈ scope, v i = w i) → (accept v ↔ accept w)

variable {ι : Type}

def Satisfies (cs : List (Check ι)) (v : ι → Bool) := ∀ c ∈ cs, c.accept v

def code (v : ι → Bool) : List ι → ℕ
  | [] => 0
  | i::is => (v i).toNat+2*code v is

def Assignments (cs : List (Check ι)) (output : List ι) (y : ℕ) :=
  {v : ι → Bool // Satisfies cs v ∧ code v output = y}

def Level (N b c k : ℤ) := {t : ℤ // 0 ≤ t ∧ Threshold.multiplicity N b c t = k}

structure Factors (ι : Type) where
  p : ι → ℕ
  large : ∀ i, 2 ≤ p i
  odd : ∀ i, p i % 2 = 1
  coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)

def base [Fintype ι] (f : Factors ι) : ℕ := ∏ i, f.p i
def selector [Fintype ι] (f : Factors ι) : ℕ := 4*base f+1
def size [Fintype ι] (f : Factors ι) : ℕ := selector f * base f

def statement : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : Factors ι) (cs : List (Check ι)) (output : List ι),
    output.Nodup →
    let N := size f
    ∃ b c T k : ℤ, Threshold.minimal N b c ∧ (N : ℤ) < T ∧ 0 < k ∧
      (∀ t : ℤ, t < T → Threshold.multiplicity N b c t < k) ∧
      (∀ t : ℤ, T+N ≤ t → k+↑(2^output.length : ℕ) ≤ Threshold.multiplicity N b c t) ∧
      (∀ x : ℕ, x < N → k ≤ Threshold.multiplicity N b c (T+x)) ∧
      (∀ y : ℕ, y < 2^output.length →
        Nonempty (Level N b c (k+y) ≃ Assignments cs output y))

end Verifier
