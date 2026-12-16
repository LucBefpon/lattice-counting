import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.ZMod

/-!
A random affine slice of the integer lattice. For each local event
the distinguished point must hit the target residue and no competitor
in its list can hit it. The lists may intersect arbitrarily. The upper
bound is a linear majorant for the simultaneous number of events in
any one congruence class, in terms of its actual population.
-/

namespace Shallow
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

abbrev Pt (d : ℕ) := Fin d → ℤ
abbrev Form (d p : ℕ) := Fin d → ZMod p

variable {d p : ℕ} [NeZero p]

def value (a : Form d p) (x : Pt d) : ZMod p := ∑ i, a i * (x i : ZMod p)
def sample (X : Finset (Pt d)) (a : Form d p) (b : ZMod p) : Finset (Pt d) :=
  X.filter fun x => value a x = b
def exposed (x : Pt d) (S : Finset (Pt d)) (a : Form d p) (b : ZMod p) : Prop :=
  value a x = b ∧ ∀ y ∈ S, y ≠ x → value a y ≠ b

def quiet {ι : Type} [Fintype ι] (x : ι → Pt d) (S : ι → Finset (Pt d))
    (a : Form d p) (b : ZMod p) : ℕ :=
  (univ.filter fun i => exposed (x i) (S i) a b).card

def straight (S : Finset (Pt d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (u : Pt d) (m : ℕ),
    (∀ i, y i = x i + m * u i) →
    ∀ j ≤ m, (fun i => x i + (j : ℕ) * u i) ∈ S

def singleLaw : Prop :=
  ∀ (d p : ℕ) [NeZero p], p.Prime →
    ∀ (x : Pt d) (S : Finset (Pt d)), x ∈ S → straight S → 2*S.card ≤ p →
      Fintype.card (Form d p) ≤
        2 * ∑ a : Form d p, ∑ b, if exposed x S a b then 1 else 0

def sparseLaw : Prop :=
  ∀ (d p : ℕ) [NeZero p], p.Prime → ∀ (ι : Type) [Fintype ι]
    (x : ι → Pt d) (S : ι → Finset (Pt d)) (X : Finset (Pt d)) (B : ℕ),
    (∀ i, x i ∈ S i ∧ straight (S i) ∧ 2*(S i).card ≤ p) →
    (∀ (a : Form d p) (b : ZMod p),
     (X.card+p) * quiet x S a b ≤ B * (X.card+p+p*(sample X a b).card)) →
    Fintype.card ι ≤ 4 * p * B

end
end Shallow

