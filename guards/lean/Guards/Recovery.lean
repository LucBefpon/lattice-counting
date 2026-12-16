import Guards.Fibres
import Ridge.Difference
import Extra.CliqueLower
import Mathlib.Algebra.BigOperators.Fin

/-!
# The leading difference of the lattice counts

All remaining marks have zero slope. An all-low tuple satisfies the
pair rows exactly when its sequence of labels is an increasing clique.
Summing the affine slopes over its heights finishes the extraction.
-/

namespace Guards
open Finset
set_option autoImplicit false
variable {n k m : ℕ}

private def tuple (v : Fin k → Fin n) (u : Fin k → Fin m) : Marks n k m :=
  fun a => .inl (v a,u a)

private theorem tuple_good (G : Ridge.Graph n) (v : Fin k → Fin n) (u : Fin k → Fin m) :
    good G (tuple v u) ↔ LatticeClique.good (LatticeClique.orderedEdge G) v := by
  constructor
  · intro h a b hab
    by_contra hn
    have t := h a b hab (v a) (v b) hn
    simp [tuple,cap] at t
    omega
  · intro h a b hab i j hij
    have ht : Ridge.accepted G (v a) (v b) := h a b hab
    simp only [tuple,cap]
    split
    · rename_i hi
      split
      · rename_i hj
        exact (hij (hi.symm ▸ hj.symm ▸ ht)).elim
      · omega
    · split <;> omega

private theorem height_sum (m : ℕ) :
    ∑ h : Fin m, 2*((h.val : ℤ)-m) = -(m : ℤ) * ((m : ℤ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Int.natCast_zero,Int.natCast_succ,
      add_sub_add_right_eq_sub,ih]
    ring

private theorem height_product (k m : ℕ) :
    ∑ u : Fin k → Fin m, ∏ a, 2*(((u a).val : ℤ)-m) =
      (-(m : ℤ) * ((m : ℤ)+1))^k := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin m)
    (fun _ (h : Fin m) => 2*((h.val : ℤ)-m))]
  simp only [height_sum,prod_const,card_univ,Fintype.card_fin]

theorem slope_sum (G : Ridge.Graph n) [DecidableRel G] (k m : ℕ)
    (hs : ∀ ⦃i j⦄, G i j → G j i) :
    ∑ w ∈ tags G k m, ∏ a, slope (w a) =
      (-(m : ℤ) * ((m : ℤ)+1))^k * (Ridge.cliques G k : ℤ) := by
  classical
  let low := fun w : Marks n k m => ∀ a, ∃ p, w a = Sum.inl p
  let s := (tags G k m).filter low
  let t := (univ : Finset (Fin k → Fin n)).filter
    (LatticeClique.good (LatticeClique.orderedEdge G))
  have hsub : ∑ w ∈ s, ∏ a, slope (w a) = ∑ w ∈ tags G k m, ∏ a, slope (w a) := by
    refine sum_subset (filter_subset _ _) ?_
    intro w hw hn
    have hl : ¬ low w := fun h => hn (mem_filter.mpr ⟨hw,h⟩)
    obtain ⟨a,ha⟩ := not_forall.mp hl
    apply prod_eq_zero (mem_univ a)
    cases e : w a with
    | inl p => exact (ha ⟨p,e⟩).elim
    | inr q => rfl
  have bij : ∑ p ∈ t ×ˢ (univ : Finset (Fin k → Fin m)),
      ∏ a, 2*(((p.2 a).val : ℤ)-m) = ∑ w ∈ s, ∏ a, slope (w a) := by
    refine sum_bij (fun p _ => tuple p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hg := (mem_filter.mp (mem_product.mp hp).1).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(tuple_good G p.1 p.2).mpr hg⟩,
        fun a => ⟨(p.1 a,p.2 a),rfl⟩⟩
    · intro p _ q _ he
      have h (a : Fin k) : (p.1 a,p.2 a) = (q.1 a,q.2 a) :=
        Sum.inl.inj (congrFun he a)
      exact Prod.ext (funext fun a => congrArg Prod.fst (h a))
        (funext fun a => congrArg Prod.snd (h a))
    · intro w hw
      obtain ⟨hg,hl⟩ := mem_filter.mp hw
      let v := fun a => (hl a).choose.1
      let u := fun a => (hl a).choose.2
      have he : tuple v u = w := funext fun a => (hl a).choose_spec.symm
      refine ⟨(v,u),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩,he⟩
      apply (tuple_good G v u).mp
      rw [he]
      exact (mem_filter.mp hg).2
    · intro p _
      rfl
  have hc : t.card = Ridge.cliques G k := LatticeClique.ordered_count G k hs
  rw [← hsub,← bij,sum_product]
  simp only [height_product,sum_const,nsmul_eq_mul,hc]
  ring

/-- The forward difference identity holds for every size and graph.
No positivity assumption on the dilation is needed for this identity. -/
theorem recovery (G : Ridge.Graph n) [DecidableRel G] (k m : ℕ)
    (hs : ∀ ⦃i j⦄, G i j → G j i) :
    Ridge.diff k (fun z => (count G k m z : ℤ)) 0 =
      (k.factorial : ℤ) * (-(m : ℤ)*((m : ℤ)+1))^k * (Ridge.cliques G k : ℤ) := by
  let f := fun (w : Marks n k m) (z : ℕ) =>
    ∏ a, (((fibre 0 (w a)).card : ℤ) + (z : ℤ)*slope (w a))
  have h : Ridge.diff k (fun z => (count G k m z : ℤ)) 0 =
      Ridge.diff k (fun z => ∑ w ∈ tags G k m, f w z) 0 := by
    apply Ridge.diff_congr
    intro z _ hz
    rw [count_fibres]
    simp only [Nat.cast_sum,Nat.cast_prod,affine (show z ≤ k by omega),f]
  have lead (w : Marks n k m) :
      Ridge.diff k (f w) 0 = (k.factorial : ℤ) * ∏ a, slope (w a) := by
    simpa only [card_univ,Fintype.card_fin,f] using
      Ridge.diff_product univ (fun a => ((fibre 0 (w a)).card : ℤ))
        (fun a => slope (w a)) 0
  rw [h,Ridge.diff_sum]
  simp only [lead,← Finset.mul_sum,slope_sum G k m hs,mul_assoc]

theorem solution : statement := by
  intro n k m G _ _ hs
  exact recovery G k m hs

end Guards
