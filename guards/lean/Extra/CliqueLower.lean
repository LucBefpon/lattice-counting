import Extra.CliqueFacet
import Extra.CliqueCount
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-!
# Recovering clique counts from lattice tuples

The block equivalence preserves every pair condition. After taking a remainder
we count increasing vertex tuples. Each unordered clique has a unique increasing
enumeration, including the empty clique.
-/

set_option autoImplicit false

namespace LatticeClique

variable {n k : ℕ}

instance pairConstraintsDecidable (E : Fin n → Fin n → Prop) [DecidableRel E] :
    DecidableRel (pairConstraints E) := by
  intro r s
  unfold pairConstraints
  infer_instance

/-- All pair inequalities on the tuple of integer points. -/
def blockGood (E : Fin n → Fin n → Prop) (r : Fin k → IntegerBlock n k) : Prop :=
  ∀ a b, a < b → pairConstraints E (r a).val (r b).val

instance blockGoodDecidable (E : Fin n → Fin n → Prop) [DecidableRel E] :
    DecidablePred (blockGood (k := k) E) := by
  intro r
  unfold blockGood
  infer_instance

theorem pairConstraints_allowed (E : Fin n → Fin n → Prop) (r s : IntegerBlock n k) :
    pairConstraints E r.val s.val ↔
      allowed E (splitIntegerEquiv n k r) (splitIntegerEquiv n k s) := by
  rw [pairConstraints_split]
  cases splitIntegerEquiv n k r <;> cases splitIntegerEquiv n k s <;> rfl

theorem blockGood_iff (E : Fin n → Fin n → Prop) (r : Fin k → IntegerBlock n k) :
    blockGood E r ↔ guard E (splitIntegerEquiv n k ∘ r) := by
  unfold blockGood guard
  simp only [Function.comp_apply, pairConstraints_allowed]

theorem block_count (E : Fin n → Fin n → Prop) [DecidableRel E] (k : ℕ) :
    ((Finset.univ : Finset (Fin k → IntegerBlock n k)).filter (blockGood E)).card =
      ((Finset.univ : Finset (Fin k → Fin n ⊕ Fill n k)).filter (guard E)).card := by
  refine Finset.card_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) (splitIntegerEquiv n k)) ?_
  intro r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact blockGood_iff E r

/-- Reduction to ordered tuples for any decidable binary relation. -/
theorem block_count_mod (E : Fin n → Fin n → Prop) [DecidableRel E] (k : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin k → IntegerBlock n k)).filter (blockGood E)).card %
        Fintype.card (Fill n k) =
      ((Finset.univ : Finset (Fin k → Fin n)).filter (good E)).card := by
  rw [block_count]
  exact count_mod (Fill n k) E k (by rw [Fintype.card_fin]; exact pow_lt_card_fill n k hn)

/-- Orient the edges by vertex index, removing loops. -/
def orderedEdge (adjacent : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  i < j ∧ adjacent i j

instance orderedEdgeDecidable (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent] :
    DecidableRel (orderedEdge adjacent) := by
  intro i j
  unfold orderedEdge
  infer_instance

/-- Pairwise adjacency of distinct members, independent of any enumeration. -/
def isClique (adjacent : Fin n → Fin n → Prop) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adjacent i j

instance isCliqueDecidable (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent] :
    DecidablePred (isClique adjacent) := by
  intro s
  unfold isClique
  infer_instance

theorem good_strictMono {adjacent : Fin n → Fin n → Prop} {v : Fin k → Fin n}
    (hv : good (orderedEdge adjacent) v) : StrictMono v :=
  fun {_ _} hab => (hv _ _ hab).1

theorem good_image_clique {adjacent : Fin n → Fin n → Prop}
    (hsymm : ∀ ⦃i j⦄, adjacent i j → adjacent j i)
    {v : Fin k → Fin n} (hv : good (orderedEdge adjacent) v) :
    isClique adjacent (Finset.univ.image v) := by
  intro i hi j hj hij
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
  rcases lt_or_gt_of_ne (show a ≠ b from fun h => hij (congrArg v h)) with hab | hba
  · exact (hv a b hab).2
  · exact hsymm (hv b a hba).2

/-- Increasing order gives every unordered clique exactly one tuple. -/
theorem ordered_count (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent]
    (k : ℕ) (hsymm : ∀ ⦃i j⦄, adjacent i j → adjacent j i) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter (good (orderedEdge adjacent))).card =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (isClique adjacent)).card := by
  refine Finset.card_bij (fun v _ => Finset.univ.image v) ?_ ?_ ?_
  · intro v hv
    have hg := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      good_image_clique hsymm hg⟩
    rw [Finset.card_image_of_injective _ (good_strictMono hg).injective,
      Finset.card_univ, Fintype.card_fin]
  · intro v hv w hw he
    have mv := good_strictMono (Finset.mem_filter.mp hv).2
    have mw := good_strictMono (Finset.mem_filter.mp hw).2
    have hc : (Finset.univ.image v).card = k := by
      rw [Finset.card_image_of_injective _ mv.injective, Finset.card_univ, Fintype.card_fin]
    have hv' := Finset.orderEmbOfFin_unique hc
      (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) mv
    have hw' := Finset.orderEmbOfFin_unique hc
      (fun i => by rw [he]; exact Finset.mem_image_of_mem w (Finset.mem_univ i)) mw
    exact hv'.trans hw'.symm
  · intro s hs
    obtain ⟨hs', hc⟩ := Finset.mem_filter.mp hs
    have hcard := (Finset.mem_powersetCard.mp hs').2
    refine ⟨s.orderEmbOfFin hcard, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      s.image_orderEmbOfFin_univ hcard⟩
    intro a b hab
    have hab' := (s.orderEmbOfFin hcard).strictMono hab
    exact ⟨hab', hc _ (s.orderEmbOfFin_mem hcard a) _ (s.orderEmbOfFin_mem hcard b) hab'.ne⟩

/-- The lattice count recovers the number of unordered cliques of size k.
No restriction on k or the values of the diagonal of adjacency is needed. -/
theorem clique_count_mod (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent]
    (k : ℕ) (hn : 1 ≤ n) (hsymm : ∀ ⦃i j⦄, adjacent i j → adjacent j i) :
    ((Finset.univ : Finset (Fin k → IntegerBlock n k)).filter
        (blockGood (orderedEdge adjacent))).card % Fintype.card (Fill n k) =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (isClique adjacent)).card :=
  (block_count_mod (orderedEdge adjacent) k hn).trans (ordered_count adjacent k hsymm)

theorem clique_count_formula (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent]
    (k : ℕ) (hn : 1 ≤ n) (hsymm : ∀ ⦃i j⦄, adjacent i j → adjacent j i) :
    ((Finset.univ : Finset (Fin k → IntegerBlock n k)).filter
        (blockGood (orderedEdge adjacent))).card % fillModulus n k =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (isClique adjacent)).card := by
  rw [fillModulus_eq]
  exact clique_count_mod adjacent k hn hsymm

/-- Exactly one empty subset is a clique. -/
theorem clique_count_zero (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent]
    (hn : 1 ≤ n) (hsymm : ∀ ⦃i j⦄, adjacent i j → adjacent j i) :
    ((Finset.univ : Finset (Fin 0 → IntegerBlock n 0)).filter
        (blockGood (orderedEdge adjacent))).card % fillModulus n 0 = 1 := by
  rw [clique_count_formula adjacent 0 hn hsymm]
  simp [Finset.powersetCard_zero, Finset.filter_singleton, isClique]

/-- There are no cliques with more vertices than the graph. -/
theorem clique_count_gt (adjacent : Fin n → Fin n → Prop) [DecidableRel adjacent]
    (k : ℕ) (hn : 1 ≤ n) (hsymm : ∀ ⦃i j⦄, adjacent i j → adjacent j i) (hk : n < k) :
    ((Finset.univ : Finset (Fin k → IntegerBlock n k)).filter
        (blockGood (orderedEdge adjacent))).card % fillModulus n k = 0 := by
  rw [clique_count_formula adjacent k hn hsymm,
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)]
  rfl

end LatticeClique

