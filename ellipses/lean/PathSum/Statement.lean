import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Positive solutions of quadratic equations on a short path

The four consecutive vertices are a, x, y and d. An oriented
residue t is a multiple of r, and C−t is a multiple of l.
The last law includes the closing edge and uses all four
entries of a positive two by two bilinear form.
-/
namespace PathSum
set_option autoImplicit false

structure Quad where
  a : ℕ
  x : ℕ
  y : ℕ
  d : ℕ

def Quad.pos (v : Quad) : Prop := 0 < v.a ∧ 0 < v.x ∧ 0 < v.y ∧ 0 < v.d

def Quad.U (v : Quad) : ℕ := v.a * v.x
def Quad.F (v : Quad) : ℕ := v.x * v.y
def Quad.V (v : Quad) : ℕ := v.y * v.d
def Quad.Z (v : Quad) : ℕ := v.a * v.d

def basic (b C l r : ℕ) : Prop :=
  0 < b ∧ 0 < l ∧ 0 < r ∧ b.Coprime C ∧ b.Coprime (l*r)

def oriented (b C l r t : ℕ) : Prop :=
  0 < t ∧ t < C ∧ b ∣ t * (C-t) ∧ r ∣ t ∧ l ∣ C-t

def core (b C l r : ℕ) (v : Quad) : Prop :=
  v.pos ∧ l*v.U + r*v.V = C ∧ v.F = b

def path (p q r N : ℕ) (v : Quad) : Prop :=
  v.pos ∧ p*v.U + q*v.F + r*v.V = N

def cycle (b C : ℕ) (v : Quad) : Prop :=
  v.pos ∧ v.U + 3*v.V + 4*v.Z = C ∧ v.U + v.F + v.V + v.Z = b

def splitLaw : Prop :=
  ∀ b C l r : ℕ, basic b C l r →
    Nonempty ({t : ℕ // oriented b C l r t} ≃ {v : Quad // core b C l r v})

def pathLaw : Prop :=
  ∀ b C l r A : ℕ, basic b C l r → b < A → C^2 < A →
    Nonempty ({t : ℕ // oriented b C l r t} ≃
      {v : Quad // path (l*A) 1 (r*A) (A*C+b) v})

def cycleLaw : Prop :=
  ∀ b C : ℕ, basic b C 1 3 → C < b →
    Nonempty ({t : ℕ // oriented b C 1 3 t} ≃ {v : Quad // cycle b C v})

end PathSum
