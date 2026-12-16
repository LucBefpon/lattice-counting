import Ridge.Statement

/-!
# An integral packing family in twice the clique size

The parameter z selects a member of the family and m is an integer dilation.
The unreflected coordinates X,Y are nonnegative and the upper bounds are
included. Reflecting Y in its upper bound gives packing rows. The theorem
statement concerns counts of the displayed integer inequalities. The real
integrality of every vertex and bit-complexity claims are separate arguments.
-/

namespace Guards
open Finset
set_option autoImplicit false

def Xmax (n k m : ℕ) := 2 * (2*n+1) * m * (k+3)
def Ymax (n k m : ℕ) := (2*n+1) * Xmax n k m + 3*m

abbrev Cell (n k m : ℕ) := Fin (Xmax n k m + 1) × Fin (Ymax n k m + 1)
abbrev Points (n k m : ℕ) := Fin k → Cell n k m

variable {n k m : ℕ}

def index (i : Fin n) : ℤ := 2 * ((i.val : ℤ)+1)
def scale (k m : ℕ) : ℤ := (m : ℤ) * ((k : ℤ)+3)

def slack (p : Cell n k m) (i : ℤ) : ℤ :=
  (p.2.val : ℤ) - i * p.1.val + scale k m * i^2

def height (p : Cell n k m) (i : Fin n) := slack p (index i)

def offset (p : Cell n k m) (i : Fin n) : ℤ :=
  (p.1.val : ℤ) - 2 * scale k m * index i

def radius (k m z : ℕ) (h : ℤ) := scale k m + h + (z : ℤ) * (h - m)

/-- Neighboring odd rows may be repeated. Every label has both neighbors. -/
def block (z : ℕ) (p : Cell n k m) : Prop :=
  ∀ i : Fin n, 0 ≤ height p i ∧
    0 ≤ slack p (index i - 1) ∧ 0 ≤ slack p (index i + 1) ∧
    -radius k m z (height p i) ≤ offset p i ∧ offset p i ≤ radius k m z (height p i)

instance (z : ℕ) (p : Cell n k m) : Decidable (block z p) := by
  unfold block
  infer_instance

def valid (G : Ridge.Graph n) (z : ℕ) (x : Points n k m) : Prop :=
  (∀ a, block z (x a)) ∧ ∀ a b : Fin k, a < b → ∀ i j : Fin n,
    ¬ Ridge.accepted G i j → 2*(m : ℤ) ≤ height (x a) i + height (x b) j

instance (G : Ridge.Graph n) [DecidableRel G] (z : ℕ) :
    DecidablePred (valid (k := k) (m := m) G z) := by
  intro x
  unfold valid
  infer_instance

def count (G : Ridge.Graph n) [DecidableRel G] (k m z : ℕ) :=
  ((univ : Finset (Points n k m)).filter (valid G z)).card

/-- The kth forward difference of the counts at z = 0,...,k. -/
def statement : Prop :=
  ∀ (n k m : ℕ) (G : Ridge.Graph n) [DecidableRel G], 0 < m →
    (∀ ⦃i j⦄, G i j → G j i) →
    Ridge.diff k (fun z => (count G k m z : ℤ)) 0 =
      (k.factorial : ℤ) * (-(m : ℤ) * ((m : ℤ)+1))^k * (Ridge.cliques G k : ℤ)

end Guards
