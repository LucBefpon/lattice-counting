import Guards.Width
import Mathlib.Data.Fintype.Sum

/-!
# Partition by the unique low label, or by the full remaining point

A mark records its label and height below m, or keeps the original point
when all heights are at least m. Feasibility of the pair rows depends on
the marks alone. This separates the cardinality into products of affine
functions of z over an index set independent of z.
-/

namespace Guards
open Finset
set_option autoImplicit false
variable {n k m z : ℕ}

abbrev Mark (n k m : ℕ) := (Fin n × Fin m) ⊕ Cell n k m
abbrev Marks (n k m : ℕ) := Fin k → Mark n k m

def represents (p : Cell n k m) : Mark n k m → Prop
  | .inl (i,h) => height p i = h.val
  | .inr q => p = q ∧ ∀ i, (m : ℤ) ≤ height p i

instance (p : Cell n k m) : DecidablePred (represents p) := by
  intro t
  cases t <;> simp only [represents] <;> infer_instance

private theorem has_mark {p : Cell n k m} (hp : block z p) : ∃ t, represents p t := by
  by_cases h : ∀ i, (m : ℤ) ≤ height p i
  · exact ⟨.inr p,rfl,h⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hh := (hp i).1
  exact ⟨.inl (i,⟨(height p i).toNat,by omega⟩),
    (Int.toNat_of_nonneg hh).symm⟩

private theorem unique_mark {p : Cell n k m} (hp : block z p) {s t : Mark n k m}
    (hs : represents p s) (ht : represents p t) : s = t := by
  rcases s with ⟨i,h⟩|q <;> rcases t with ⟨j,u⟩|r <;> simp only [represents] at hs ht
  · by_cases eq : j = i
    · subst j
      have hu : h = u := by apply Fin.ext; omega
      rw [hu]
    have hf := other_even hp (i := i) (by omega) eq
    omega
  · have hq := ht.2 i
    omega
  · have hq := hs.2 j
    omega
  · rw [← hs.1,← ht.1]

private noncomputable def classify (p : Cell n k m) : Mark n k m := by
  classical
  exact if h : ∃ t, represents p t then h.choose else .inr p

private theorem mark_classify {p : Cell n k m} (hp : block z p) :
    represents p (classify p) := by
  have h := has_mark hp
  rw [classify,dite_eq_left h]
  exact h.choose_spec

private theorem classify_eq {p : Cell n k m} (hp : block z p) (t : Mark n k m) :
    classify p = t ↔ represents p t := by
  constructor
  · intro h
    rw [← h]
    exact mark_classify hp
  · exact unique_mark hp (mark_classify hp)

def cap : Mark n k m → Fin n → ℤ
  | .inl (i,h), j => if j = i then h.val else 2*(m : ℤ)
  | .inr p, j => min (2*(m : ℤ)) (height p j)

private theorem cap_eq {p : Cell n k m} (hp : block z p) {t : Mark n k m}
    (ht : represents p t) (j : Fin n) :
    cap t j = min (2*(m : ℤ)) (height p j) := by
  rcases t with ⟨i,h⟩|q <;> simp only [represents] at ht
  · simp only [cap]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right e]
      exact (min_eq_left (other_even hp (i := i) (by omega) e)).symm
  · rw [← ht.1]
    rfl

def good (G : Ridge.Graph n) (w : Marks n k m) : Prop :=
  ∀ a b : Fin k, a < b → ∀ i j : Fin n,
    ¬ Ridge.accepted G i j → 2*(m : ℤ) ≤ cap (w a) i + cap (w b) j

instance (G : Ridge.Graph n) [DecidableRel G] : DecidablePred (good (k := k) (m := m) G) := by
  intro w
  unfold good
  infer_instance

def tags (G : Ridge.Graph n) [DecidableRel G] (k m : ℕ) : Finset (Marks n k m) :=
  univ.filter (good G)

def fibre (z : ℕ) (t : Mark n k m) : Finset (Cell n k m) :=
  univ.filter (fun p => block z p ∧ represents p t)

private theorem valid_iff {x : Points n k m} {w : Marks n k m}
    (G : Ridge.Graph n) (hx : ∀ a, block z (x a)) (hw : ∀ a, represents (x a) (w a)) :
    valid G z x ↔ good G w := by
  constructor
  · intro hv a b hab i j hij
    rw [cap_eq (hx a) (hw a),cap_eq (hx b) (hw b)]
    have h1 := (hx a i).1
    have h2 := (hx b j).1
    have h3 := hv.2 a b hab i j hij
    omega
  · intro hg
    refine ⟨hx,?_⟩
    intro a b hab i j hij
    have h := hg a b hab i j hij
    rw [cap_eq (hx a) (hw a),cap_eq (hx b) (hw b)] at h
    omega

theorem count_fibres (G : Ridge.Graph n) [DecidableRel G] (k m z : ℕ) :
    count G k m z = ∑ w ∈ tags G k m, ∏ a, (fibre z (w a)).card := by
  let f : Points n k m → Marks n k m := fun x a => classify (x a)
  let s := (univ : Finset (Points n k m)).filter (valid G z)
  have hf : Set.MapsTo f ↑s ↑(tags G k m) := by
    intro x hx
    have hv := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (valid_iff (w := f x) G hv.1
      (fun a => mark_classify (hv.1 a))).mp hv⟩
  refine (card_eq_sum_card_fiberwise hf).trans (sum_congr rfl ?_)
  intro w hw
  have hg := (mem_filter.mp hw).2
  have he : s.filter (fun x => f x = w) = Fintype.piFinset (fun a => fibre z (w a)) := by
    ext x
    simp only [s,fibre,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨hv,rfl⟩ a
      exact ⟨hv.1 a,mark_classify (hv.1 a)⟩
    · intro h
      exact ⟨(valid_iff G (fun a => (h a).1) (fun a => (h a).2)).mpr hg,
        funext fun a => (classify_eq (h a).1 (w a)).mpr (h a).2⟩
  rw [he,Fintype.card_piFinset]

def slope : Mark n k m → ℤ
  | .inl (_,h) => 2*((h.val : ℤ)-m)
  | .inr _ => 0

theorem affine (hz : z ≤ k) (t : Mark n k m) :
    ((fibre z t).card : ℤ) = ((fibre 0 t).card : ℤ) + (z : ℤ)*slope t := by
  rcases t with ⟨i,h⟩|q
  · change ((lowCells k z i h).card : ℤ) =
      ((lowCells k 0 i h).card : ℤ) + (z : ℤ)*(2*((h.val : ℤ)-m))
    rw [width hz,width (Nat.zero_le k)]
    simp only [radius,Int.natCast_zero]
    ring
  · have he : fibre z (.inr q) = fibre 0 (.inr q) := by
      ext p
      simp only [fibre,mem_filter,mem_univ,true_and]
      simp only [represents]
      exact ⟨fun h => ⟨(block_at_high z h.2.2).mp h.1,h.2⟩,
        fun h => ⟨(block_at_high z h.2.2).mpr h.1,h.2⟩⟩
    rw [he,slope,mul_zero,add_zero]

end Guards
