import PathSum.Source
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace PathSum
set_option autoImplicit false
open Finset

variable {n : ℕ} {w : Fin n → ℕ} {s : Finset (Label n)} {T : ℕ}

def ordinary (s : Finset (Label n)) : Finset (Fin n) :=
  univ.filter fun i => item i ∈ s

def mark (s : Finset (Fin n)) : Finset (Label n) :=
  insert (aTag n) (s.image item)

theorem by_cases_labels (s t : Finset (Label n))
    (h₁ : aTag n ∈ s ↔ aTag n ∈ t) (h₂ : bTag n ∈ s ↔ bTag n ∈ t)
    (h₃ : ordinary s = ordinary t) : s = t := by
  ext i
  cases i with
  | none => exact h₁
  | some a =>
    cases a with
    | none => exact h₂
    | some u =>
      have he : u ∈ ordinary s ↔ u ∈ ordinary t := by rw [h₃]
      constructor
      · intro hs
        have h : u ∈ ordinary s := mem_filter.mpr ⟨mem_univ _,hs⟩
        exact (mem_filter.mp (he.mp h)).2
      · intro ht
        have h : u ∈ ordinary t := mem_filter.mpr ⟨mem_univ _,ht⟩
        exact (mem_filter.mp (he.mpr h)).2

@[simp] theorem first_mark (s : Finset (Fin n)) : aTag n ∈ mark s := mem_insert_self _ _

@[simp] theorem miss_mark (s : Finset (Fin n)) : bTag n ∉ mark s := by
  simp [mark,bTag,aTag,item]

@[simp] theorem ordinary_mark (s : Finset (Fin n)) : ordinary (mark s) = s := by
  ext i
  simp [ordinary,mark,aTag,item]

theorem marked (ha : aTag n ∈ s) (hb : bTag n ∉ s) : mark (ordinary s) = s := by
  exact by_cases_labels _ _ (iff_of_true (first_mark _) ha)
    (iff_of_false (miss_mark _) hb) (ordinary_mark _)

theorem sum_tags (s : Finset (Label n)) (f : Label n → ℤ) :
    ∑ i ∈ s, f i = (if aTag n ∈ s then f (aTag n) else 0) +
      ((if bTag n ∈ s then f (bTag n) else 0) + ∑ i ∈ ordinary s, f (item i)) := by
  have he : ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
    rw [←sum_filter]
    simp
  rw [he,Fintype.sum_option,Fintype.sum_option,ordinary,sum_filter]
  rfl

theorem score (s : Finset (Label n)) (w : Fin n → ℕ) (T : ℕ) :
    ∑ i ∈ s, signed w T i =
    (if aTag n ∈ s then 1-4*(T : ℤ) else 0) +
    ((if bTag n ∈ s then 1-4*((↑(∑ i, w i) : ℤ)-(T : ℤ)) else 0) +
      4*↑(∑ i ∈ ordinary s, w i)) := by
  rw [sum_tags]
  simp only [aTag,bTag,item,signed,Nat.cast_sum,mul_sum]

theorem score_full (w : Fin n → ℕ) (T : ℕ) :
    ∑ i, signed w T i = 2 := by
  rw [score]
  simp [ordinary]
  omega

theorem score_zero (hw : ∀ i, 0 < w i)
    (he : ∑ i ∈ s, signed w T i = 0) : s = ∅ := by
  rw [score] at he
  by_cases ha : aTag n ∈ s <;> by_cases hb : bTag n ∈ s
  all_goals simp only [ha,hb,ite_true,ite_false] at he
  all_goals try omega
  have hz : ordinary s = ∅ := by
    by_contra hne
    have hp := sum_pos (fun i (_ : i ∈ ordinary s) => hw i) (nonempty_iff_ne_empty.mpr hne)
    omega
  apply by_cases_labels _ _ (by simp [ha]) (by simp [hb])
  simpa only [show ordinary (∅ : Finset (Label n)) = ∅ by ext i; simp [ordinary]] using hz

theorem score_two (hw : ∀ i, 0 < w i)
    (he : ∑ i ∈ s, signed w T i = 2) : s = univ := by
  have hh : ∑ i ∈ univ \ s, signed w T i = 0 := by
    rw [sum_sdiff_eq_sub (subset_univ s),score_full,he,sub_self]
  have hs := score_zero hw hh
  exact Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp hs)

end PathSum
