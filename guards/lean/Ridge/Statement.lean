import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# A three-variable packing system

Use `k` abscissae and one nonnegative height for each increasing pair of
positions. Every row has the form `a*x + b*y + z ≤ c`. The two slopes and
the right-hand side will be proved nonnegative. The box for the heights is
redundant, but makes the counting specification finite by construction.
The ordered test uses each undirected clique exactly once.
-/

namespace Ridge
set_option autoImplicit false
open Finset

abbrev Grid (n : ℕ) := Fin (2 * n + 1)
abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
abbrev Face := Bool × Bool
abbrev Graph (n : ℕ) := Fin n → Fin n → Prop
abbrev Pos (n k : ℕ) := Fin k → Grid n
abbrev Heights (k : ℕ) := Edge k → ℕ

variable {n k : ℕ}

def numEdges (k : ℕ) := Fintype.card (Edge k)
def K (n : ℕ) := (2*n+1)^2 + 1
def limit (n S t : ℕ) := 2*S*K n + t + 1
def centre (i : Fin n) : ℤ := 2 * (i.val : ℤ) + 1
def sign (s : Bool) : ℤ := if s then 1 else -1
def u (f : Face) : ℤ := if f.1 then sign f.2 else 0
def v (f : Face) : ℤ := if f.1 then 0 else sign f.2

def accepted (G : Graph n) (i j : Fin n) : Prop := i < j ∧ G i j

instance {G : Graph n} [DecidableRel G] : DecidableRel (accepted G) :=
  fun i j => inferInstanceAs (Decidable (i < j ∧ G i j))

def bump (G : Graph n) [DecidableRel G] (t : ℕ) (i j : Fin n) : ℤ :=
  if accepted G i j then (t : ℤ) else 0

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ

def row (G : Graph n) [DecidableRel G] (S t : ℕ) (i j : Fin n) (f : Face) : Row :=
  let T := bump G t i j
  ⟨2 * (S : ℤ) * centre i - T * u f,
   2 * (S : ℤ) * centre j - T * v f,
   (S : ℤ) * (2 * (K n : ℤ) - 2 + centre i ^ 2 + centre j ^ 2) +
     T * (1 - u f * centre i - v f * centre j) - 1⟩

def Row.holds (r : Row) (x y z : ℕ) : Prop :=
  r.a * (x : ℤ) + r.b * (y : ℤ) + (z : ℤ) ≤ r.c

instance (r : Row) (x y z : ℕ) : Decidable (r.holds x y z) := by
  unfold Row.holds
  infer_instance

def valid (G : Graph n) [DecidableRel G] (S t : ℕ) (x : Pos n k) (z : Heights k) : Prop :=
  ∀ (e : Edge k) (i j : Fin n) (f : Face),
    (row G S t i j f).holds (x e.val.1).val (x e.val.2).val (z e)

instance (G : Graph n) [DecidableRel G] (S t : ℕ) (x : Pos n k) :
    DecidablePred (valid G S t x) := by
  intro z
  unfold valid
  infer_instance

def box (n k S t : ℕ) := Fintype.piFinset (fun _ : Edge k => range (limit n S t))

def count (G : Graph n) [DecidableRel G] (k S t : ℕ) : ℕ :=
  ∑ x : Pos n k, ((box n k S t).filter (valid G S t x)).card

def clique (G : Graph n) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G i j

instance (G : Graph n) [DecidableRel G] : DecidablePred (clique G) := by
  intro s
  unfold clique
  infer_instance

def cliques (G : Graph n) [DecidableRel G] (k : ℕ) : ℕ :=
  ((univ.powersetCard k).filter (clique G)).card

/-- Forward differences of a sequence of integers, including order zero. -/
def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, r => f r
  | m+1, f, r => diff m f (r+1) - diff m f r

def binaryStatement : Prop :=
  ∀ (n k : ℕ) (G : Graph n) [DecidableRel G], 0 < n → 2 ≤ k →
    (∀ ⦃i j⦄, G i j → G j i) →
    count G k (n^k+1) 1 % (n^k+1) = cliques G k

def unaryStatement : Prop :=
  ∀ (n k : ℕ) (G : Graph n) [DecidableRel G], 0 < n → 2 ≤ k →
    (∀ ⦃i j⦄, G i j → G j i) →
    let e := numEdges k
    diff e (fun t => (count G k (e+1) t : ℤ)) 0 =
      (Nat.factorial e : ℤ) * (cliques G k : ℤ)

end Ridge
