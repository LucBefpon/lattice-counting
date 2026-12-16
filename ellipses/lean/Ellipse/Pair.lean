import Ellipse.Statement
import PathSum.Choice

namespace Ellipse
open Finset
set_option autoImplicit false

open PathSum

variable {n g b C : ℕ} {v : Fin n → ℕ} {q : Label n → ℕ} {u : Label n → ℤ}
  {D e : ℤ} {s : Finset (Label n)}

theorem mirror (r : Record v g b C 1 3 q u D e) (hs : good C 1 1 u s) :
    good C 1 1 u (univ \ s) := by
  obtain ⟨ha,hb,_⟩ := hs
  rw [good,sum_sdiff_eq_sub (subset_univ _),r.frame.full]
  exact ⟨by omega, by omega, by simp, by simp⟩

theorem plain (hs : good C 1 3 u s) : good C 1 1 u s :=
  ⟨hs.1,hs.2.1,by simp,by simp⟩

theorem back (r : Record v g b C 1 3 q u D e) (hs : good C 1 1 u s)
    (ha : aTag n ∈ s) : good C 1 3 u s := by
  have hh := (exactly_one r s).mp ⟨hs.1,hs.2.1⟩
  have hn : bTag n ∉ s := by
    intro hn
    rw [score] at hh
    simp only [ha,hn,ite_true] at hh
    omega
  refine ⟨hs.1,hs.2.1,?_,by simp⟩
  rw [sum_tags]
  simp only [ha,hn,ite_true,ite_false,zero_add]
  exact Int.dvd_add r.first (dvd_sum fun i _ => (r.ordinary i).1)

def pair (r : Record v g b C 1 3 q u D e) :
    ({s : Finset (Label n) // good C 1 3 u s} × Bool) ≃
      {s : Finset (Label n) // good C 1 1 u s} where
  toFun p := if p.2 then ⟨p.1.val,plain p.1.property⟩
    else ⟨univ \ p.1.val,mirror r (plain p.1.property)⟩
  invFun s := if ha : aTag n ∈ s.val then (⟨s.val,back r s.property ha⟩,true)
    else (⟨univ \ s.val,back r (mirror r s.property) (by simp [ha])⟩,false)
  left_inv := by
    rintro ⟨⟨s,hs⟩,i⟩
    have ha := (direction r hs).1
    cases i <;> simp [ha]
  right_inv := by
    rintro ⟨s,hs⟩
    by_cases ha : aTag n ∈ s <;> simp [ha]

end Ellipse
