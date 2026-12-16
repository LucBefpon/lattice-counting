import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Tangent inequalities for the lattice encoding of a graph

Each column has one point on the parabola. All other feasible lattice points
in the column are fillers. For a forbidden pair of vertices, its extra
inequality rules out just the corresponding pair of points on the parabola.
-/

set_option autoImplicit false

namespace LatticeClique

def cap (n k : ℕ) : ℕ := n ^ 2 + n ^ k + 1

variable {n k : ℕ}

def z (i : Fin n) : ℤ := (i.val : ℤ) + 1

theorem z_sq (i : Fin n) : z i ^ 2 = (((i.val + 1) ^ 2 : ℕ) : ℤ) := by
  rw [Int.natCast_pow, Int.natCast_add]
  rfl

theorem column_le_cap (k : ℕ) (i : Fin n) : (i.val + 1) ^ 2 ≤ cap n k := by
  have h := Nat.pow_le_pow_left (show i.val + 1 ≤ n from i.isLt) 2
  unfold cap
  omega

def tangent (i : Fin n) (x y : ℤ) : ℤ := y - 2 * z i * x + z i ^ 2

theorem tangent_eq (i : Fin n) (x y : ℤ) :
    tangent i x y = y - x ^ 2 + (x - z i) ^ 2 := by
  unfold tangent
  ring

theorem tangents_iff (a : Fin n) (y : ℤ) :
    (∀ i : Fin n, 0 ≤ tangent i (z a) y) ↔ z a ^ 2 ≤ y := by
  constructor
  · intro h
    have ha := h a
    rw [tangent_eq, sub_self, zero_pow (by decide : 2 ≠ 0)] at ha
    omega
  · intro h i
    rw [tangent_eq]
    have := sq_nonneg (z a - z i)
    omega

theorem tangent_zero_iff (a i : Fin n) (y : ℤ) (hy : z a ^ 2 ≤ y) :
    tangent i (z a) y = 0 ↔ y = z a ^ 2 ∧ a = i := by
  rw [tangent_eq]
  constructor
  · intro h
    have hsq := sq_nonneg (z a - z i)
    have he : (z a - z i) ^ 2 = 0 := by omega
    rw [sq_eq_zero_iff] at he
    refine ⟨by omega, Fin.ext ?_⟩
    unfold z at he
    omega
  · rintro ⟨rfl, rfl⟩
    simp

/-- The finite rectangular box is encoded by the two Fin indices.
The first index is shifted by one, the second is unshifted. -/
abbrev Cell (n k : ℕ) := Fin n × Fin (cap n k + 1)

/-- One block of lattice points satisfying all the tangent constraints. -/
abbrev B (n k : ℕ) := {p : Cell n k // z p.1 ^ 2 ≤ (p.2.val : ℤ)}

/-- The strict interior in the vertical direction above the parabola. -/
abbrev Fill (n k : ℕ) := {p : Cell n k // z p.1 ^ 2 < (p.2.val : ℤ)}

def atFloor (p : B n k) : Prop := (p.val.2.val : ℤ) = z p.val.1 ^ 2

def compatible (E : Fin n → Fin n → Prop) (p q : B n k) : Prop :=
  ∀ i j, ¬ E i j →
    1 ≤ tangent i (z p.val.1) p.val.2.val + tangent j (z q.val.1) q.val.2.val

theorem compatible_iff (E : Fin n → Fin n → Prop) (p q : B n k) :
    compatible E p q ↔ (atFloor p → atFloor q → E p.val.1 q.val.1) := by
  constructor
  · intro h hp hq
    apply Classical.byContradiction
    intro hne
    have hsum := h p.val.1 q.val.1 hne
    rw [(tangent_zero_iff _ _ _ p.property).2 ⟨hp, rfl⟩,
        (tangent_zero_iff _ _ _ q.property).2 ⟨hq, rfl⟩] at hsum
    omega
  · intro h i j hne
    have h1 := (tangents_iff _ _).2 p.property i
    have h2 := (tangents_iff _ _).2 q.property j
    by_cases hp : tangent i (z p.val.1) p.val.2.val = 0
    · by_cases hq : tangent j (z q.val.1) q.val.2.val = 0
      · obtain ⟨hp', rfl⟩ := (tangent_zero_iff _ _ _ p.property).1 hp
        obtain ⟨hq', rfl⟩ := (tangent_zero_iff _ _ _ q.property).1 hq
        exact (hne (h hp' hq')).elim
      · omega
    · omega

def onCurve (k : ℕ) (i : Fin n) : B n k :=
  ⟨(i, ⟨(i.val + 1) ^ 2, Nat.lt_add_one_of_le (column_le_cap k i)⟩), (z_sq i).le⟩

def asBlock (f : Fill n k) : B n k := ⟨f.val, f.property.le⟩

theorem atFloor_onCurve (k : ℕ) (i : Fin n) : atFloor (onCurve k i) :=
  (z_sq i).symm

theorem not_atFloor_asBlock (f : Fill n k) : ¬ atFloor (asBlock f) :=
  ne_of_gt f.property

def splitEquiv (n k : ℕ) : B n k ≃ (Fin n ⊕ Fill n k) where
  toFun p := if h : z p.val.1 ^ 2 < (p.val.2.val : ℤ) then .inr ⟨p.val, h⟩ else .inl p.val.1
  invFun := Sum.elim (onCurve k) asBlock
  left_inv p := by
    dsimp only
    split
    · rfl
    · rename_i h
      apply Subtype.ext
      refine Prod.ext rfl (Fin.ext ?_)
      change (p.val.1.val + 1) ^ 2 = p.val.2.val
      have hp := p.property
      rw [z_sq] at h hp
      omega
  right_inv s := by
    cases s with
    | inl i =>
      change (if h : z i ^ 2 < (((i.val + 1) ^ 2 : ℕ) : ℤ) then
        Sum.inr (α := Fin n) (⟨(onCurve k i).val, h⟩ : Fill n k) else .inl i) = .inl i
      rw [dite_eq_right (not_lt_of_ge (z_sq i).ge)]
    | inr f =>
      change (if h : z f.val.1 ^ 2 < (f.val.2.val : ℤ) then
        Sum.inr (α := Fin n) (⟨f.val, h⟩ : Fill n k) else .inl f.val.1) = .inr f
      rw [dite_eq_left f.property]

theorem compatible_split (E : Fin n → Fin n → Prop) (p q : B n k) :
    compatible E p q ↔
      match splitEquiv n k p, splitEquiv n k q with
      | .inl i, .inl j => E i j
      | _, _ => True := by
  obtain ⟨a, rfl⟩ := (splitEquiv n k).symm.surjective p
  obtain ⟨b, rfl⟩ := (splitEquiv n k).symm.surjective q
  rw [compatible_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases a <;> cases b
  · change (atFloor (onCurve k _) → atFloor (onCurve k _) → E _ _) ↔ E _ _
    simp only [atFloor_onCurve, true_implies]
    rfl
  · exact iff_true_intro (fun _ h => (not_atFloor_asBlock _ h).elim)
  · exact iff_true_intro (fun h => (not_atFloor_asBlock _ h).elim)
  · exact iff_true_intro (fun h => (not_atFloor_asBlock _ h).elim)

/-- Fillers in a column are indexed by their offset from the first height
strictly above the parabola. -/
def fillEquiv (n k : ℕ) : Fill n k ≃ (Σ i : Fin n, Fin (cap n k - (i.val + 1) ^ 2)) where
  toFun f := ⟨f.val.1, ⟨f.val.2.val - ((f.val.1.val + 1) ^ 2 + 1), by
    have hf := f.property
    rw [z_sq] at hf
    have hb := f.val.2.isLt
    omega⟩⟩
  invFun t := ⟨(t.1, ⟨(t.1.val + 1) ^ 2 + 1 + t.2.val, by
    have ht := t.2.isLt
    omega⟩), by
    change z t.1 ^ 2 < (((t.1.val + 1) ^ 2 + 1 + t.2.val : ℕ) : ℤ)
    rw [z_sq]
    omega⟩
  left_inv f := by
    apply Subtype.ext
    refine Prod.ext rfl (Fin.ext ?_)
    change (f.val.1.val + 1) ^ 2 + 1 + (f.val.2.val - ((f.val.1.val + 1) ^ 2 + 1)) =
      f.val.2.val
    have hf := f.property
    rw [z_sq] at hf
    omega
  right_inv t := by
    obtain ⟨i, j⟩ := t
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    change (i.val + 1) ^ 2 + 1 + j.val - ((i.val + 1) ^ 2 + 1) = j.val
    omega

theorem card_fill (n k : ℕ) :
    Fintype.card (Fill n k) = ∑ i : Fin n, (cap n k - (i.val + 1) ^ 2) := by
  rw [Fintype.card_congr (fillEquiv n k), Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem pow_lt_card_fill (n k : ℕ) (hn : 1 ≤ n) : n ^ k < Fintype.card (Fill n k) := by
  let i : Fin n := ⟨0, hn⟩
  let f : Fin (n ^ k + 1) → Fill n k := fun j =>
    ⟨(i, ⟨n ^ 2 + j.val + 1, by unfold cap; omega⟩), by
      change z i ^ 2 < ((n ^ 2 + j.val + 1 : ℕ) : ℤ)
      rw [z_sq]
      have h := Nat.pow_le_pow_left (show i.val + 1 ≤ n from i.isLt) 2
      omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have he := congrArg (fun t : Fill n k => t.val.2.val) h
    change n ^ 2 + a.val + 1 = n ^ 2 + b.val + 1 at he
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  exact hcard

private theorem six_sum_squares (n : ℕ) :
    6 * ∑ i : Fin n, (i.val + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Nat.mul_add, ih]
    ring

/-- Closed formula for the modulus, stated without natural-number division. -/
theorem card_fill_closed (n k : ℕ) :
    6 * Fintype.card (Fill n k) + n * (n + 1) * (2 * n + 1) = 6 * n * cap n k := by
  rw [card_fill, ← six_sum_squares, ← Nat.mul_add, ← Finset.sum_add_distrib]
  have h : ∀ i : Fin n, (cap n k - (i.val + 1) ^ 2) + (i.val + 1) ^ 2 = cap n k :=
    fun i => Nat.sub_add_cancel (column_le_cap k i)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Arithmetic evaluation of the modulus without enumerating the fillers. -/
def fillModulus (n k : ℕ) : ℕ :=
  (6 * n * cap n k - n * (n + 1) * (2 * n + 1)) / 6

theorem fillModulus_eq (n k : ℕ) : fillModulus n k = Fintype.card (Fill n k) := by
  have h := card_fill_closed n k
  unfold fillModulus
  omega

/-! ## Integer coordinates -/

/-- Closed rectangle with one-based horizontal coordinate. -/
def inBox (n k : ℕ) (r : ℤ × ℤ) : Prop :=
  1 ≤ r.1 ∧ r.1 ≤ (n : ℤ) ∧ 0 ≤ r.2 ∧ r.2 ≤ (cap n k : ℤ)

def pointOfCell (p : Cell n k) : ℤ × ℤ := (z p.1, (p.2.val : ℤ))

theorem pointOfCell_inBox (p : Cell n k) : inBox n k (pointOfCell p) := by
  have hx := p.1.isLt
  have hy := p.2.isLt
  unfold inBox pointOfCell z
  dsimp only
  omega

def cellOfPoint {r : ℤ × ℤ} (hr : inBox n k r) : Cell n k :=
  (⟨(r.1 - 1).toNat, by unfold inBox at hr; omega⟩,
   ⟨r.2.toNat, by unfold inBox at hr; omega⟩)

theorem pointOfCell_cellOfPoint {r : ℤ × ℤ} (hr : inBox n k r) :
    pointOfCell (cellOfPoint hr) = r := by
  apply Prod.ext
  · change (((r.1 - 1).toNat : ℤ) + 1) = r.1
    unfold inBox at hr
    omega
  · change (r.2.toNat : ℤ) = r.2
    unfold inBox at hr
    omega

theorem cellOfPoint_pointOfCell (p : Cell n k) (h : inBox n k (pointOfCell p)) :
    cellOfPoint h = p := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · change (z p.1 - 1).toNat = p.1.val
    unfold z
    omega
  · change (p.2.val : ℤ).toNat = p.2.val
    omega

def boxEquiv (n k : ℕ) : Cell n k ≃ {r : ℤ × ℤ // inBox n k r} where
  toFun p := ⟨pointOfCell p, pointOfCell_inBox p⟩
  invFun r := cellOfPoint r.property
  left_inv p := cellOfPoint_pointOfCell p _
  right_inv r := Subtype.ext (pointOfCell_cellOfPoint r.property)

def inBlock (n k : ℕ) (r : ℤ × ℤ) : Prop :=
  inBox n k r ∧ ∀ i : Fin n, 0 ≤ tangent i r.1 r.2

abbrev IntegerBlock (n k : ℕ) := {r : ℤ × ℤ // inBlock n k r}

theorem inBlock_iff (n k : ℕ) (r : ℤ × ℤ) :
    inBlock n k r ↔ inBox n k r ∧ r.1 ^ 2 ≤ r.2 := by
  unfold inBlock
  refine and_congr_right (fun h => ?_)
  have he := pointOfCell_cellOfPoint h
  rw [← he]
  exact tangents_iff _ _

/-- The finite encoding enumerates exactly the integer solutions of the
box bounds and the tangent inequalities, each with multiplicity one. -/
def blockEquiv (n k : ℕ) : B n k ≃ IntegerBlock n k where
  toFun p :=
    ⟨pointOfCell p.val, pointOfCell_inBox p.val, (tangents_iff _ _).2 p.property⟩
  invFun r := ⟨cellOfPoint r.property.1, by
    change (pointOfCell (cellOfPoint r.property.1)).1 ^ 2 ≤
      (pointOfCell (cellOfPoint r.property.1)).2
    rw [pointOfCell_cellOfPoint]
    exact ((inBlock_iff n k _).1 r.property).2⟩
  left_inv p := Subtype.ext (cellOfPoint_pointOfCell p.val (pointOfCell_inBox p.val))
  right_inv r := Subtype.ext (pointOfCell_cellOfPoint r.property.1)

instance integerBlockFintype (n k : ℕ) : Fintype (IntegerBlock n k) :=
  Fintype.ofEquiv (B n k) (blockEquiv n k)

/-- Every pair inequality is affine in the four integer coordinates. -/
def pairConstraints (E : Fin n → Fin n → Prop) (r s : ℤ × ℤ) : Prop :=
  ∀ i j, ¬ E i j → 1 ≤ tangent i r.1 r.2 + tangent j s.1 s.2

theorem pairConstraints_iff (E : Fin n → Fin n → Prop) (p q : B n k) :
    pairConstraints E (blockEquiv n k p).val (blockEquiv n k q).val ↔ compatible E p q :=
  Iff.rfl

def splitIntegerEquiv (n k : ℕ) : IntegerBlock n k ≃ (Fin n ⊕ Fill n k) :=
  (blockEquiv n k).symm.trans (splitEquiv n k)

theorem pairConstraints_split (E : Fin n → Fin n → Prop) (r s : IntegerBlock n k) :
    pairConstraints E r.val s.val ↔
      match splitIntegerEquiv n k r, splitIntegerEquiv n k s with
      | .inl i, .inl j => E i j
      | _, _ => True := by
  obtain ⟨p, rfl⟩ := (blockEquiv n k).surjective r
  obtain ⟨q, rfl⟩ := (blockEquiv n k).surjective s
  simp only [pairConstraints_iff, compatible_split, splitIntegerEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]

end LatticeClique

#print axioms LatticeClique.tangents_iff
#print axioms LatticeClique.tangent_zero_iff
#print axioms LatticeClique.compatible_iff
#print axioms LatticeClique.splitEquiv
#print axioms LatticeClique.compatible_split
#print axioms LatticeClique.fillEquiv
#print axioms LatticeClique.card_fill
#print axioms LatticeClique.card_fill_closed
#print axioms LatticeClique.fillModulus_eq
#print axioms LatticeClique.pow_lt_card_fill
#print axioms LatticeClique.boxEquiv
#print axioms LatticeClique.inBlock_iff
#print axioms LatticeClique.blockEquiv
#print axioms LatticeClique.integerBlockFintype
#print axioms LatticeClique.pairConstraints_split
