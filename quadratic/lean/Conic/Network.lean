import Conic.Rule
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Basic

/-!
# Incidence products for a graph

There are k+1 positions. Each position and label has a private positive factor.
The divisor attached to a site is the product of the factors at compatible sites.
-/
namespace Conic
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

abbrev Pos (k : ℕ) := Fin (k+1)
abbrev Site (k n : ℕ) := Pos k × Fin n
abbrev Choice (k n : ℕ) := Pos k → Fin n
abbrev Gr (n : ℕ) := Fin n → Fin n → Prop

variable {k n : ℕ}

def clique (G : Gr n) (v : Choice k n) : Prop :=
  ∀ i j, i < j → v i < v j ∧ G (v i) (v j)

def near (G : Gr n) (x y : Site k n) : Prop :=
  (x.1 = y.1 → x.2 = y.2) ∧
  (x.1 < y.1 → x.2 < y.2 ∧ G x.2 y.2) ∧
  (y.1 < x.1 → y.2 < x.2 ∧ G y.2 x.2)

def neighbourhood (G : Gr n) (x : Site k n) : Finset (Site k n) :=
  univ.filter (near G x)

def site (v : Choice k n) (i : Pos k) : Site k n := (i,v i)

def hits (v : Choice k n) : Finset (Site k n) := univ.image (site v)

def mass (G : Gr n) (P : Site k n → ℕ) (x : Site k n) : ℕ :=
  ∏ y ∈ neighbourhood G x, P y

def shared (G : Gr n) (P : Site k n → ℕ) (v : Choice k n) : ℕ :=
  univ.gcd fun i => mass G P (site v i)

def total (P : Site k n → ℕ) (v : Choice k n) : ℕ := ∏ x ∈ hits v, P x

def global (P : Site k n → ℕ) : ℕ := ∏ x, P x

def independent (P : Site k n → ℕ) : Prop :=
  ∀ x y, x ≠ y → Nat.Coprime (P x) (P y)

def labelLaw : Prop :=
  ∀ (k n L : ℕ) (G : Gr n) (P : Site k n → ℕ) (v : Choice k n),
    1 ≤ L → (∀ x, L < P x) → independent P →
    0 < shared G P v ∧ shared G P v ∣ total P v ∧
    (clique G v ↔ shared G P v = total P v) ∧
    (¬clique G v → L * shared G P v < total P v)

end
end Conic
