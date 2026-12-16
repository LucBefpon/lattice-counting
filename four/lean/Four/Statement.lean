import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.Coprime.Basic

/-! Unique representations at gaps of four-generator numerical semigroups. -/

namespace Four
set_option autoImplicit false

abbrev I := Fin 4
abbrev Vec := I → ℤ

def wt (a x : Vec) := ∑ i, a i * x i

def Rep (a : Vec) (t : ℤ) (x : Vec) : Prop :=
  (∀ i, 0 ≤ x i) ∧ wt a x = t

def InS (a : Vec) (t : ℤ) : Prop := ∃ x, Rep a t x

def One (a : Vec) (t : ℤ) : Prop := ∃! x, Rep a t x

def Gap (a : Vec) (f : ℤ) : Prop := ¬ InS a f ∧ ∀ i, InS a (f + a i)

/-- Distinct representations of a single increment differ at
every coordinate other than the necessarily omitted generator. -/
def NoPair (a : Vec) (f : ℤ) : Prop :=
  ∀ k j, j ≠ k → ∀ x y, Rep a (f + a k) x → Rep a (f + a k) y → x j = y j → x = y

def statement : Prop :=
  (∀ (a : Vec) (f : ℤ), (∀ i, 0 < a i) → Gap a f → NoPair a f →
    ∃ t, f < t ∧ One a t) ∧
  (∀ (a : Vec) (f : ℤ), (∀ i, 0 < a i) →
    (∀ i j, i ≠ j → IsCoprime (a i) (a j)) →
    ¬ InS a f → (∀ t, f < t → InS a t) →
    ∃ g, f < g ∧ One a g ∧ ∀ t, g < t → ¬ One a t)

end Four
