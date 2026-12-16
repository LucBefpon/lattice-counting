import Shallow.Rule

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p : ℕ}
def score (u x : Pt d) : ℤ := ∑ i, u i * x i
def cap (X : Finset (Pt d)) (u x : Pt d) : Finset (Pt d) :=
  X.filter fun y => score u x ≤ score u y
def shallow (X : Finset (Pt d)) (t : ℕ) : Finset (Pt d) :=
  X.filter fun x => ∃ u, (cap X u x).card ≤ t
def vertices (X : Finset (Pt d)) : Finset (Pt d) :=
  X.filter fun x => ∃ u, ∀ y ∈ X, y ≠ x → score u y < score u x

def wetLaw : Prop :=
  ∀ (d p : ℕ) [NeZero p], p.Prime →
    ∀ (X : Finset (Pt d)) (t B : ℕ), straight X → 2*t ≤ p →
    (∀ (a : Form d p) (b : ZMod p),
      (X.card+p) * (vertices (sample X a b)).card ≤
       B * (X.card+p+p*(sample X a b).card)) →
    (shallow X t).card ≤ 4 * p * B

variable {m : ℕ}

def trace (W : Finset (Pt d)) (A : Fin m → Finset (Pt d)) (I : Finset (Fin m)) :=
  W.filter fun x => ∀ i ∈ I, x ∈ A i

def essential (W : Finset (Pt d)) (A : Fin m → Finset (Pt d)) (i : Fin m) : Prop :=
  ∃ x ∈ W, x ∉ A i ∧ ∀ j, j ≠ i → x ∈ A j

def exclusive (W : Finset (Pt d)) (A : Fin m → Finset (Pt d)) (i : Fin m) :=
  W.filter fun x => x ∉ A i ∧ ∀ j, j ≠ i → x ∈ A j

def costly (W : Finset (Pt d)) (A : Fin m → Finset (Pt d)) (t : ℕ) :=
  univ.filter fun i => ∃ S ⊆ exclusive W A i, straight S ∧ S.card = t

def rowLaw : Prop :=
  ∀ (d p : ℕ) [NeZero p], p.Prime →
    ∀ (m : ℕ) (W : Finset (Pt d)) (A : Fin m → Finset (Pt d)) (t B : ℕ),
    2*t ≤ p →
    (let X := trace W A univ
     ∀ (a : Form d p) (b : ZMod p), ∃ I : Finset (Fin m),
        trace (sample W a b) A I = sample X a b ∧
        (X.card+p) * I.card ≤ B * (X.card+p+p*(sample X a b).card)) →
    (costly W A t).card * t ≤ 4 * p * B

end
end Shallow
