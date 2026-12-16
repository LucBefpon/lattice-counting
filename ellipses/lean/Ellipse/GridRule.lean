import Ellipse.Statement

namespace Ellipse
open Finset
set_option autoImplicit false

open Data
open scoped Classical
noncomputable section

def slope (M j : ℤ) (δ : ℚ) := (j:ℚ)/M - δ

def hit (d : Data) (δ : ℚ) (M j x y : ℤ) : Prop :=
  0 ≤ j ∧ j < M ∧ 0 ≤ x ∧ 0 ≤ y ∧ d.w x y ≠ 0 ∧ d.near (slope M j δ) x y

structure Grid (d : Data) (K M : ℤ) : Prop where
  valid : Valid d
  pos : 1 ≤ K
  cut : d.L = K^2
  mesh : d.b*d.A ≤ M

def bad (d : Data) (M : ℤ) (δ : ℚ) : Finset ℤ :=
  (Ico 0 M).filter fun j => ∃ x y : ℤ, hit d δ M j x y

def rejects (d : Data) (M : ℤ) (P : Finset ℕ) : Finset ℤ :=
  (Ico 0 M).filter fun j => ¬d.safe (slope M j 0) P

def gridLaw : Prop :=
  ∀ (d : Data) (K M : ℤ) (δ : ℚ), Grid d K M → 0 ≤ δ → δ ≤ 1 →
    ((bad d M δ).card : ℤ)*K ≤ 1000*d.b*d.H*M

def rejectionLaw : Prop :=
  ∀ (d : Data) (K M : ℤ) (P : Finset ℕ), Grid d K M → d.covers P →
    ((rejects d M P).card : ℤ)*K ≤ (P.card:ℤ)*(1000*d.b*d.H*M)

def verifiedLaw : Prop :=
  ∀ (d : Data) (K M : ℤ) (P : Finset ℕ), Grid d K M → d.covers P →
    4000 * (P.card:ℤ) * d.b * d.H ≤ K →
    4*((rejects d M P).card : ℤ) ≤ M ∧
    ∀ j ∈ Ico 0 M, j ∉ rejects d M P →
      Nonempty ((d.Roots × Bool) ≃ d.Shell (slope M j 0))

end

end Ellipse
