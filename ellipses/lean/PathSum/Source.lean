import PathSum.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Local, finite hypotheses for the path encoding

The ordinary items are indexed by Fin n. The two additional
indices none and some none carry the first and second markers.
The certificate tests one entry or pair at a time, along with
sums or products over the whole list. It mentions no solutions.
-/
namespace PathSum
set_option autoImplicit false
open Finset

section
variable {ι : Type} [Fintype ι]

structure Frame (b C : ℕ) (q : ι → ℕ) (h : ι → ℤ) : Prop where
  coprime : b.Coprime C
  positive : 0 < b
  small : 2*C < b
  product : (∏ i, q i) = b
  powers : ∀ i, ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ q i = p^k
  separate : ∀ i j, i ≠ j → (q i).Coprime (q j)
  support : ∀ i j, i ≠ j → (q i : ℤ) ∣ h j
  full : (∑ i, h i) = (C : ℤ)
  size : 2*(∑ i, |h i|) < (b : ℤ)

def good (C l r : ℕ) (h : ι → ℤ) (s : Finset ι) : Prop :=
  0 < ∑ i ∈ s, h i ∧ (∑ i ∈ s, h i) < (C : ℤ) ∧
   (r : ℤ) ∣ ∑ i ∈ s, h i ∧ (l : ℤ) ∣ ((C : ℤ) - ∑ i ∈ s, h i)

def residueLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b C l r : ℕ) (q : ι → ℕ) (h : ι → ℤ),
    Frame b C q h → Nonempty
      ({s : Finset ι // good C l r h s} ≃ {t : ℕ // oriented b C l r t})

end

abbrev Label (n : ℕ) := Option (Option (Fin n))

variable {n : ℕ}

def item (i : Fin n) : Label n := some (some i)
def aTag (n : ℕ) : Label n := none
def bTag (n : ℕ) : Label n := some none

def signed (w : Fin n → ℕ) (T : ℕ) : Label n → ℤ
  | none => 1-4*(T : ℤ)
  | some none => 1-4*((↑(∑ i, w i) : ℤ)-(T : ℤ))
  | some (some i) => 4*(w i : ℤ)

structure Record (w : Fin n → ℕ) (T b C l r : ℕ) (q : Label n → ℕ)
    (h : Label n → ℤ) (D e : ℤ) : Prop where
  frame : Frame b C q h
  conditions : basic b C l r
  weights : ∀ i, 0 < w i
  scale : 0 < D
  width : 0 ≤ e
  total : ((n:ℤ)+2) * e < (b : ℤ)
  steps : ∀ i, 0 ≤ D*h i - (b : ℤ)*signed w T i ∧
            D*h i - (b : ℤ)*signed w T i ≤ e
  ordinary : ∀ i, (r : ℤ) ∣ h (item i) ∧ (l : ℤ) ∣ h (item i)
  first : (r : ℤ) ∣ h (aTag n)
  second : (l : ℤ) ∣ h (bTag n)
  direction : ¬ (r : ℤ) ∣ h (bTag n)

def subsetLaw : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℕ) (T b C l r : ℕ) (q : Label n → ℕ)
    (h : Label n → ℤ) (D e : ℤ), Record w T b C l r q h D e →
    Nonempty ({s : Finset (Fin n) // ∑ i ∈ s, w i = T} ≃
      {s : Finset (Label n) // good C l r h s})

def encodingLaw : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℕ) (T b C l r A : ℕ) (q : Label n → ℕ)
    (h : Label n → ℤ) (D e : ℤ), Record w T b C l r q h D e →
    b < A → C^2 < A →
    Nonempty ({s : Finset (Fin n) // ∑ i ∈ s, w i = T} ≃
      {v : Quad // path (l*A) 1 (r*A) (A*C+b) v})

end PathSum
