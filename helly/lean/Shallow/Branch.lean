import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A recorded piece of a lattice decomposition persists on coarsening
in its affine span, or is absorbed into a higher rank piece. The
mass of all gains outside recorded spans is spread over the new
pieces. This formulation uses finite sets of sites for the traces
of all affine spans on a fixed finite support.
-/

namespace Shallow.Branch
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

def potential {ι : Type} [Fintype ι] (F : ℕ) (r : ι → ℕ) : ℕ :=
  ∑ i, (F+1)^(r i)

def heavy {X κ : Type} [Fintype κ] (T : ℕ) (S : κ → Finset X) : Finset κ :=
  univ.filter fun j => T ≤ (S j).card

def gains {X ι κ : Type} [Fintype ι] [Fintype κ] (L : ι → Finset X)
    (S : κ → Finset X) : ℕ :=
  ∑ j, ((S j).filter fun x => ∀ i, x ∉ L i).card

def growthLaw : Prop :=
  ∀ (X ι κ : Type) [Fintype ι] [Fintype κ] (F T d : ℕ)
    (L : ι → Finset X) (S : κ → Finset X)
    (r : ι → ℕ) (s : κ → ℕ) (f : ι → κ),
    Fintype.card ι ≤ F → Fintype.card κ ≤ F →
    (∀ j, s j ≤ d) → (∀ i, f i ∈ heavy T S) →
    (∀ i, r i ≤ s (f i)) →
    (∀ i, r i = s (f i) → S (f i) ⊆ L i ∧ ∀ k, f k = f i → k = i) →
    F*(T-1) < gains L S →
    potential F r < ∑ j ∈ heavy T S, (F+1)^(s j) ∧
    (∑ j ∈ heavy T S, (F+1)^(s j)) ≤ F*(F+1)^d

end
end Shallow.Branch
