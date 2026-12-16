import Shallow.Rule

namespace Shallow
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {d p : ℕ} {x y : Pt d} {S : Finset (Pt d)}

theorem line (h : straight S) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (u : Pt d) (m : ℕ) (he : ∀ i, y i = x i + m * u i) :
    m+1 ≤ S.card := by
  let f (j : ℕ) (i : Fin d) := x i + j * u i
  have hi : ∃ i, u i ≠ 0 := by
    by_contra! hh
    exact hne (funext fun i => by rw [he,hh i,mul_zero,add_zero])
  obtain ⟨i,hi⟩ := hi
  rw [← card_range (m+1)]
  refine card_le_card_of_injOn f (fun j hj => h x hx y hy u m he j (by
    exact Nat.le_of_lt_succ (mem_range.mp hj))) ?_
  intro j _ l _ hjl
  have ht : x i + j * u i = x i + l * u i := congrFun hjl i
  exact Int.ofNat_inj.mp (mul_right_cancel₀ hi (add_left_cancel ht))

theorem separated (h : straight S) (hs : S.card ≤ p)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ i, (x i : ZMod p) ≠ y i := by
  by_contra! hh
  have hd (i) := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) p).mp (hh i)
  choose u hu using hd
  have he (i) : y i = x i + p * u i := by rw [← hu]; omega
  exact Nat.not_succ_le_self p ((line h hx hy hne u p he).trans hs)

end
end Shallow

