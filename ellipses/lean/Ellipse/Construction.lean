import Ellipse.GridRule
import Mathlib.Data.Nat.Log

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

def length (n : ℤ) : ℕ := Nat.log 2 n.toNat + 1
def tests (d : Data) : Finset ℕ :=
  ((range (length (d.b*d.A))).image (fun i => 2^i)).filter (fun p => 2*d.H ≤ (p:ℤ))

def base (b : ℕ) : ℤ := 2^47*(b:ℤ)^8
def system (b h : ℕ) : Data where
  b := b
  h := h
  T := (h:ℤ)^2 / b + 1
  s := b - (h:ℤ)^2 % b
  L := (base b)^2

def meshSize (d : Data) : ℤ := 2^(length (d.A^2-1))

def constructionLaw : Prop :=
  ∀ (b h : ℕ), 0 < h → 4*h < b → b.Coprime (2*h) →
    let d := system b h
    Grid d (base b) (meshSize d) ∧ d.covers (tests d) ∧
    (tests d).card ≤ 385+65*length b ∧
    4000 * ((tests d).card:ℤ) * d.b * d.H ≤ base b

def reductionLaw : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℕ) (g b h : ℕ) (q : PathSum.Label n → ℕ)
    (u : PathSum.Label n → ℤ) (D e : ℤ), PathSum.Record v g b (2*h) 1 3 q u D e →
    let d := system b h
    let M := meshSize d
    let P := tests d
    0 < M ∧ M ≤ (2:ℤ)^(769+128*length b) ∧ P.card ≤ 385+65*length b ∧ 4*((rejects d M P).card:ℤ) ≤ M ∧
    ∀ j ∈ Ico 0 M, j ∉ rejects d M P →
      Nonempty ((({I : Finset (Fin n) // ∑ i ∈ I, v i = g} × Bool) × Bool) ≃
        d.Shell (slope M j 0))

end Ellipse
