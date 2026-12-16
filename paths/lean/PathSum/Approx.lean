import PathSum.Marks
import Mathlib.Tactic.Linarith

namespace PathSum
set_option autoImplicit false
open Finset

variable {n T b C l r : ℕ} {w : Fin n → ℕ} {q : Label n → ℕ} {h : Label n → ℤ}
variable {D e : ℤ} {s : Finset (Label n)}

theorem accumulated (H : Record w T b C l r q h D e) (s : Finset (Label n)) :
    0 ≤ D*(∑ i ∈ s, h i) - (b : ℤ)*(∑ i ∈ s, signed w T i) ∧
    D*(∑ i ∈ s, h i) - (b : ℤ)*(∑ i ∈ s, signed w T i) < (b : ℤ) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i _ => (H.steps i).1),?_⟩
  calc
    _ ≤ ∑ _i ∈ s, e := sum_le_sum fun i _ => (H.steps i).2
    _ ≤ ∑ _i : Label n, e := sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => H.width)
    _ < _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      have hc : Fintype.card (Label n) = n+2 := by simp [Label]
      rw [hc,Nat.cast_add,Nat.cast_ofNat]
      exact H.total

theorem unit_interval {B d a z c : ℤ} (hp : 0 < d) (hb : 0 < B)
    (hs : 0 ≤ d*z-B*a) (hl : d*z-B*a < B)
    (hu : 0 ≤ d*c-B*2) (hh : d*c-B*2 < B) :
    (a = 1 → 0 < z ∧ z < c) ∧ (0 < z ∧ z < c → 0 ≤ a ∧ a ≤ 2) := by
  constructor
  · intro he
    subst a
    constructor
    · exact pos_of_mul_pos_right (by linarith only [hs,hb] : 0 < d*z) hp.le
    · exact lt_of_mul_lt_mul_left (by linarith only [hu,hl] : d*z < d*c) hp.le
  · rintro ⟨hz,hc⟩
    constructor
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hb.le
      linarith only [ht,hl,mul_pos hp hz]
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_left (show 3 ≤ a by omega) hb.le
      linarith only [ht,hs,hh,mul_lt_mul_of_pos_left hc hp]

theorem exactly_one (H : Record w T b C l r q h D e) (s : Finset (Label n)) :
    (0 < ∑ i ∈ s, h i ∧ (∑ i ∈ s, h i) < (C : ℤ)) ↔ ∑ i ∈ s, signed w T i = 1 := by
  have h₀ := accumulated H univ
  rw [score_full,H.frame.full] at h₀
  have hp : (0:ℤ) < b := Int.natCast_pos.mpr H.frame.positive
  obtain ⟨h₁,h₂⟩ := accumulated H s
  obtain ⟨f,g⟩ := unit_interval H.scale hp h₁ h₂ h₀.1 h₀.2
  refine ⟨fun he => ?_,f⟩
  obtain ⟨hx,hy⟩ := g he
  have ha : (∑ i ∈ s, signed w T i) ≠ 0 := by
    intro e
    have := he.1
    rw [score_zero H.weights e,sum_empty] at this
    exact lt_irrefl _ this
  have hb : (∑ i ∈ s, signed w T i) ≠ 2 := by
    intro e
    have := he.2
    rw [score_two H.weights e,H.frame.full] at this
    exact lt_irrefl _ this
  omega

end PathSum
