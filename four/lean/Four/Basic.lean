import Four.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Four indices, equal-amount trades and least positive pure powers. -/
namespace Four
set_option autoImplicit false
open Finset

theorem cover : ∀ a b c d : I, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ x : I, x = a ∨ x = b ∨ x = c ∨ x = d := by decide +kernel

theorem others : ∀ a b : I, a ≠ b → ∃ c d : I,
    c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by decide +kernel

theorem other : ∀ a : I, ∃ b : I, b ≠ a := by decide +kernel

theorem fourSum (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (v : Vec) :
    ∑ i, v i = v a + (v b + (v c + v d)) := by
  have h : ({a,b,c,d} : Finset I) = univ := by
    apply eq_univ_of_forall
    intro x
    simpa only [mem_insert,mem_singleton] using cover a b c d hab hac had hbc hbd hcd x
  rw [← h, sum_insert (by simp [hab,hac,had]), sum_insert (by simp [hbc,hbd]), sum_pair hcd]

theorem least {α : Type} (p : α → Prop) (score : α → ℤ)
    (h : ∃ x, p x) (hb : ∀ x, p x → 0 ≤ score x) :
    ∃ x, p x ∧ ∀ y, p y → score x ≤ score y := by
  classical
  let q (n : ℕ) := ∃ x, p x ∧ (score x).toNat = n
  have he : ∃ n, q n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec he
  refine ⟨x,hx,fun y hy => ?_⟩
  have he' := Nat.find_min' he (show q (score y).toNat from ⟨y,hy,rfl⟩)
  have := hb y hy
  omega

variable {a x y z : Vec} {f : ℤ} {i j k : I}

def axis (i : I) (n : ℤ) : Vec := fun j => if j = i then n else 0

@[simp] theorem axis_self (i : I) (n : ℤ) : axis i n i = n := by simp [axis]
theorem axis_other (h : j ≠ i) (n : ℤ) : axis i n j = 0 := by simp [axis,h]

@[simp] theorem wt_axis (a : Vec) (i : I) (n : ℤ) : wt a (axis i n) = a i * n := by
  simp [wt,axis,mul_ite]

@[simp] theorem wt_add (a x y : Vec) : wt a (x+y) = wt a x + wt a y := by
  simp [wt,mul_add,sum_add_distrib]

@[simp] theorem wt_sub (a x y : Vec) : wt a (x-y) = wt a x - wt a y := by
  simp [wt,mul_sub,sum_sub_distrib]

@[simp] theorem wt_neg (a x : Vec) : wt a (-x) = -wt a x := by
  simp [wt,sum_neg_distrib]

@[simp] theorem wt_zero (a : Vec) : wt a 0 = 0 := by simp [wt]

theorem wt_pos (ha : ∀ i, 0 < a i) (hx : ∀ i, 0 ≤ x i) (hi : 0 < x i) : 0 < wt a x :=
  sum_pos' (fun j _ => mul_nonneg (ha j).le (hx j)) ⟨i,mem_univ _,mul_pos (ha i) hi⟩

theorem some_pos (ha : ∀ i, 0 < a i) (he : wt a x = 0) (hx : x ≠ 0) : ∃ i, 0 < x i := by
  by_contra! hn
  apply hx
  funext i
  change x i = 0
  by_contra hi
  have hl : 0 < (-x) i := neg_pos.mpr (lt_of_le_of_ne (hn i) hi)
  have hp := wt_pos (x := -x) ha (fun j => neg_nonneg.mpr (hn j)) hl
  simp [he] at hp

theorem zero_at_gap (hf : ¬ InS a f) (hx : Rep a (f+a k) x) : x k = 0 := by
  by_contra h
  apply hf
  refine ⟨x - axis k 1, fun i => ?_, by simp [hx.2]⟩
  have := hx.1 i
  by_cases hik : i=k
  · subst i
    simp only [Pi.sub_apply,axis_self]
    omega
  · simpa [axis_other hik] using this

/-- A zero-amount vector positive at one position and nonpositive elsewhere. -/
def Pure (a : Vec) (i : I) (x : Vec) : Prop :=
  wt a x = 0 ∧ 0 < x i ∧ ∀ j, j ≠ i → x j ≤ 0

structure Critical (a : Vec) where
  row : I → Vec
  pure : ∀ i, Pure a i (row i)
  min : ∀ i x, Pure a i x → row i i ≤ x i

theorem critical_exists (ha : ∀ i, 0 < a i) : Nonempty (Critical a) := by
  have hp (i : I) : ∃ v, Pure a i v := by
    obtain ⟨j,hj⟩ := other i
    refine ⟨axis i (a j)-axis j (a i),by simp [mul_comm],by simp [axis_other hj.symm,ha j],?_⟩
    intro k hk
    by_cases e : k=j
    · subst k
      simp [axis_other hk,(ha i).le]
    · simp [axis_other hk,axis_other e]
  have he (i : I) := least (Pure a i) (fun v => v i) (hp i) (fun _ h => h.2.1.le)
  choose row pure minimal using he
  exact ⟨⟨row,pure,minimal⟩⟩

theorem split_signs (ha : ∀ i, 0 < a i) (he : wt a x = 0) (hk : 0 < x k)
    (hp : ∀ j, ¬ Pure a j x) (hn : ∀ j, ¬ Pure a j (-x)) :
    ∃ h r s : I, k ≠ h ∧ r ≠ s ∧ 0 < x h ∧ x r < 0 ∧ x s < 0 := by
  have hh : ∃ h, k ≠ h ∧ 0 < x h := by
    by_contra! hc
    exact hp k ⟨he,hk,fun h e => hc h e.symm⟩
  obtain ⟨h,kh,xh⟩ := hh
  have e : wt a (-x) = 0 := by simp [he]
  have nx : -x ≠ 0 := by
    intro hx
    have := congrFun hx k
    simp only [Pi.neg_apply,Pi.zero_apply] at this
    omega
  obtain ⟨r,xr⟩ := some_pos ha e nx
  have hs : ∃ s, r ≠ s ∧ 0 < (-x) s := by
    by_contra! hc
    exact hn r ⟨e,xr,fun s h' => hc s h'.symm⟩
  obtain ⟨s,rs,xs⟩ := hs
  exact ⟨h,r,s,kh,rs,xh,neg_pos.mp xr,neg_pos.mp xs⟩

theorem opp (hi : 0 < x i) (hj : x j < 0) : i ≠ j := by
  intro h
  subst j
  omega

theorem isolated (ha : ∀ i, 0 < a i) (he : wt a x = 0) (hx : x ≠ 0)
    (hz : x k = 0) : (∃ i, Pure a i x) ∨ (∃ i, Pure a i (-x)) := by
  by_contra! hn
  obtain ⟨i,hi⟩ := some_pos ha he hx
  obtain ⟨h,r,s,ih,rs,hh,hr,hs⟩ := split_signs ha he hi hn.1 hn.2
  rcases cover i h r s ih (opp hi hr) (opp hi hs) (opp hh hr) (opp hh hs) rs k with
    e|e|e|e <;> subst k <;> omega

end Four
