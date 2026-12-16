import PathSum.Approx
import PathSum.Residues
import PathSum.Cycle

namespace PathSum
set_option autoImplicit false
open Finset

variable {n T b C l r : ℕ} {w : Fin n → ℕ} {q : Label n → ℕ} {h : Label n → ℤ}
variable {D e : ℤ} {s : Finset (Label n)}

theorem first_implies (H : Record w T b C l r q h D e)
    {a : Finset (Fin n)} (ha : ∑ i ∈ a, w i = T) : good C l r h (mark a) := by
  have hs : ∑ i ∈ mark a, signed w T i = 1 := by
    rw [score]
    simp only [first_mark,miss_mark,ordinary_mark,ha,ite_true,ite_false]
    omega
  have he := (exactly_one H _).mpr hs
  refine ⟨he.1,he.2,?_,?_⟩
  · rw [sum_tags]
    simp only [first_mark,miss_mark,ordinary_mark,ite_true,ite_false,zero_add]
    exact Int.dvd_add H.first (dvd_sum fun i _ => (H.ordinary i).1)
  · rw [←H.frame.full,←sum_sdiff_eq_sub (subset_univ (mark a)),sum_tags]
    have h₁ : aTag n ∉ univ \ mark a := fun he' => (mem_sdiff.mp he').2 (first_mark _)
    have h₂ : bTag n ∈ univ \ mark a := mem_sdiff.mpr ⟨mem_univ _,miss_mark _⟩
    simp only [h₁,h₂,ite_true,ite_false,zero_add]
    exact Int.dvd_add H.second (dvd_sum fun i _ => (H.ordinary i).2)

theorem direction (H : Record w T b C l r q h D e) (hs : good C l r h s) :
    aTag n ∈ s ∧ bTag n ∉ s ∧ ∑ i ∈ ordinary s, w i = T := by
  have hh := (exactly_one H _).mp ⟨hs.1,hs.2.1⟩
  rw [score] at hh
  have h₁ : aTag n ∈ s := by
    by_contra h₁
    have h₂ : bTag n ∈ s := by
      by_contra h₂
      simp only [h₁,h₂,ite_false] at hh
      omega
    have he := hs.2.2.1
    rw [sum_tags] at he
    simp only [h₁,h₂,ite_true,ite_false,zero_add] at he
    have hd : (r : ℤ) ∣ ∑ i ∈ ordinary s, h (item i) :=
      dvd_sum fun i _ => (H.ordinary i).1
    exact H.direction ((dvd_add_left hd).mp he)
  have h₂ : bTag n ∉ s := by
    intro h₂
    simp only [h₁,h₂,ite_true] at hh
    omega
  simp only [h₁,h₂,ite_true,ite_false] at hh
  exact ⟨h₁,h₂,by omega⟩

def choose (H : Record w T b C l r q h D e) :
    {a : Finset (Fin n) // ∑ i ∈ a, w i = T} ≃
      {s : Finset (Label n) // good C l r h s} where
  toFun a := ⟨mark a.val,first_implies H a.property⟩
  invFun s := ⟨ordinary s.val,(direction H s.property).2.2⟩
  left_inv a := Subtype.ext (ordinary_mark a.val)
  right_inv s := Subtype.ext (marked (direction H s.property).1 (direction H s.property).2.1)

theorem subsets : subsetLaw := by
  intro n w T b C l r q h D e H
  exact ⟨choose H⟩

theorem encoding : encodingLaw := by
  intro n w T b C l r A q h D e H hb hc
  obtain ⟨f⟩ := residues _ b C l r q h H.frame
  obtain ⟨g⟩ := path_exact b C l r A H.conditions hb hc
  exact ⟨(choose H).trans (f.trans g)⟩

end PathSum
