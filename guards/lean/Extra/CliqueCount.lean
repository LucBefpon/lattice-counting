import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting tuples with interchangeable fillers

For natural weights depending only on the vertices and the positions occupied by
fillers, the contribution of tuples with at least one filler is divisible by the
number of filler labels. The proof includes the empty tuple and empty alphabets.
-/

set_option autoImplicit false

namespace LatticeClique

variable {V T : Type*} {k : ℕ}

/-- Forget the label on a filler while retaining every vertex. -/
def forget : V ⊕ T → Option V
  | .inl v => some v
  | .inr _ => none

private def prepend {A : Type*} (x : A) (y : Fin k → A) : Fin (k + 1) → A :=
  Fin.cons x y

private theorem sum_front {A B : Type*} [Fintype A]
    (g : A → B) (F : (Fin (k + 1) → B) → ℕ) :
    (∑ y : Fin (k + 1) → A, F (g ∘ y)) =
      ∑ x : A, ∑ y : Fin k → A, F (prepend (g x) (g ∘ y)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => A)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  change F (g ∘ prepend x y) = _
  apply congrArg F
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [prepend]

/-- In the induction step a vertex in the first position leaves the same
problem on the tail. A filler in the first position already gives the factor. -/
theorem weighted (T : Type*) [Fintype T] [Fintype V]
    (k : ℕ) (F : (Fin k → Option V) → ℕ) :
    ∃ u : ℕ, (∑ y : Fin k → V ⊕ T, F (forget ∘ y)) =
      (∑ v : Fin k → V, F (some ∘ v)) + Fintype.card T * u := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Fintype.sum_unique, Fintype.sum_unique, mul_zero, add_zero]
    exact congrArg F (Subsingleton.elim _ _)
  | succ k ih =>
    have hx (x : V) := ih (fun y => F (prepend (some x) y))
    let u (x : V) := (hx x).choose
    have hu (x : V) : (∑ y : Fin k → V ⊕ T, F (prepend (some x) (forget ∘ y))) =
        (∑ v : Fin k → V, F (prepend (some x) (some ∘ v))) + Fintype.card T * u x :=
      (hx x).choose_spec
    refine ⟨(∑ x, u x) + ∑ y : Fin k → V ⊕ T, F (prepend none (forget ∘ y)), ?_⟩
    rw [sum_front, sum_front some, Fintype.sum_sum_type]
    simp only [forget, hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add, Nat.add_assoc]

/-- Apply the weighted identity to the indicator of a predicate. -/
theorem filter_count (T : Type*) [Fintype T] [Fintype V]
    (k : ℕ) (P : (Fin k → Option V) → Prop) [DecidablePred P] :
    ∃ u : ℕ, ((Finset.univ : Finset (Fin k → V ⊕ T)).filter (fun y => P (forget ∘ y))).card =
      ((Finset.univ : Finset (Fin k → V)).filter (fun v => P (some ∘ v))).card +
      Fintype.card T * u := by
  simpa only [Finset.sum_boole, Nat.cast_id] using
    weighted T k (fun y => if P y then 1 else 0)

/-- An ordered tuple of vertices satisfying the relation on increasing pairs. -/
def good (E : V → V → Prop) (v : Fin k → V) : Prop :=
  ∀ a b, a < b → E (v a) (v b)

instance goodDecidable (E : V → V → Prop) [DecidableRel E] :
    DecidablePred (good (k := k) E) := by
  intro v
  unfold good
  infer_instance

/-- Only pairs of actual vertices are constrained. -/
def allowedOpt (E : V → V → Prop) : Option V → Option V → Prop
  | some v, some w => E v w
  | _, _ => True

instance allowedOptDecidable (E : V → V → Prop) [DecidableRel E] :
    DecidableRel (allowedOpt E) := by
  intro v w
  cases v <;> cases w <;> unfold allowedOpt <;> infer_instance

def allowed (E : V → V → Prop) (v w : V ⊕ T) : Prop :=
  allowedOpt E (forget v) (forget w)

instance allowedDecidable (E : V → V → Prop) [DecidableRel E] :
    DecidableRel (allowed (T := T) E) :=
  fun v w => allowedOptDecidable E (forget v) (forget w)

def guard (E : V → V → Prop) (y : Fin k → V ⊕ T) : Prop :=
  ∀ a b, a < b → allowed E (y a) (y b)

instance guardDecidable (E : V → V → Prop) [DecidableRel E] :
    DecidablePred (guard (k := k) (T := T) E) := by
  intro y
  unfold guard
  infer_instance

/-- No symmetry or irreflexivity of the relation is required for the identity. -/
theorem count (T : Type*) [Fintype T] [Fintype V] (E : V → V → Prop)
    [DecidableRel E] (k : ℕ) :
    ∃ u : ℕ, ((Finset.univ : Finset (Fin k → V ⊕ T)).filter (guard E)).card =
      ((Finset.univ : Finset (Fin k → V)).filter (good E)).card + Fintype.card T * u := by
  exact filter_count T k (good (allowedOpt E))

/-- When the number of filler labels is larger than the total number of
vertex tuples, the remainder is exactly the number of good vertex tuples. -/
theorem count_mod (T : Type*) [Fintype T] [Fintype V] (E : V → V → Prop)
    [DecidableRel E] (k : ℕ) (h : Fintype.card V ^ k < Fintype.card T) :
    ((Finset.univ : Finset (Fin k → V ⊕ T)).filter (guard E)).card % Fintype.card T =
      ((Finset.univ : Finset (Fin k → V)).filter (good E)).card := by
  obtain ⟨u, hu⟩ := count T E k
  rw [hu, Nat.add_mul_mod_self_left]
  refine Nat.mod_eq_of_lt ((Finset.card_filter_le _ _).trans_lt ?_)
  rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end LatticeClique

