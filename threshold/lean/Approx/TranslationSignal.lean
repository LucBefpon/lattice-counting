import Approx.TranslationChain

/-!
# Uniform approximation of both translation orientations

The same signed signal occurs for both the original triangle and the
sign change making the third coin irredundant. The extra displacement
of one column costs at most one in the unscaled sawtooth prefix.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N L : ℕ} {qs : List ℕ}

def turn (qs : List ℕ) (L : ℕ) : ℚ := (den qs).a * (L : ℚ) / (den qs).b

def entry (N : ℕ) (qs : List ℕ) (s : ℚ) : ℚ :=
  waves N qs (s + 1/N) 0 - waves N qs s 0

def errorBound (N : ℕ) (qs : List ℕ) : ℚ := 8*N*((qs.length : ℚ)+1)

theorem prefix_bound (h : ∀ q ∈ qs, 0 < q) (hL : L ≤ 2*N*(den qs).b) (s : ℚ) :
    |2*toothSum (den qs).a (den qs).b L s -
      (waves N qs (s+turn qs L) 0 - waves N qs s 0)| ≤
      2*((N+1 : ℚ)*qs.length + 2) + 2*N := by
  have hg := den_good qs
  have hdiv : (L : ℚ)/(den qs).b ≤ 2*N := (div_le_iff₀ (pos_cast hg.2.1)).mpr
    (by exact_mod_cast hL)
  have ht : |(L : ℚ)/(den qs).b * tooth ((den qs).b*s)| ≤ N := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg (α := ℚ) _) (pos_cast hg.2.1).le)]
    linarith only [hdiv, mul_le_mul_of_nonneg_left (tooth_bound ((den qs).b*s))
      (div_nonneg (Nat.cast_nonneg (α := ℚ) L) (pos_cast hg.2.1).le)]
  have h₁ := waves_bound N qs h s 0
  have h₂ := waves_bound N qs h (s+turn qs L) 0
  rw [prefix_identity hg.2.1 hg.2.2]
  unfold turn at h₂ ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp ht).1],
    by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_le.mp ht).2]⟩

theorem shift_control (N : ℕ) (qs : List ℕ) (x y : ℚ) (u : ℤ)
    (h : (den qs).b * |x-y-u| ≤ (1 : ℚ)) :
    |waves N qs x 0 - waves N qs y 0| ≤ qs.length := by
  have he : x-y-u = x-(y+u) := by ring
  rw [he] at h
  have hp := waves_periodic N qs y 0 u 0
  rw [Int.cast_zero, add_zero] at hp
  rw [← hp]
  exact waves_stable _ _ _ _ _ _ (by simpa using h)

theorem error_budget (hN : 3 ≤ N) (qs : List ℕ) :
    2*((N+1 : ℚ)*qs.length + 2) + 2*N + qs.length + 2 ≤ errorBound N qs := by
  have hn : (3 : ℚ) ≤ N := by exact_mod_cast hN
  unfold errorBound
  linarith only [hn, mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℚ) qs.length),
    Nat.cast_nonneg (α := ℚ) qs.length]

/-- The original, negative-slope upper side. -/
theorem signal_bound (hN : 3 ≤ N) (h : ∀ q ∈ qs, 0 < q)
    (hL : L ≤ 2*N*(den qs).b) (u : ℤ)
    (hu : (den qs).b * |turn qs L - 1/N - u| ≤ (1 : ℚ)) (s : ℚ) :
    |2*toothSum (den qs).a (den qs).b L s - entry N qs s| ≤ errorBound N qs := by
  have ht := shift_control N qs (s+turn qs L) (s+1/N) u
    (by rw [show s+turn qs L-(s+1/N)-u = turn qs L-1/N-u by ring]; exact hu)
  have hp := prefix_bound h hL s
  have he := error_budget hN qs
  unfold entry
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1, (abs_le.mp ht).1, he],
    by linarith only [(abs_le.mp hp).2, (abs_le.mp ht).2, he]⟩

/-- In the positive-slope version the paired waves are compared at
    the opposite endpoint of a shifted prefix. -/
theorem positive_signal_bound (hN : 3 ≤ N) (h : ∀ q ∈ qs, 0 < q)
    (hL : L ≤ 2*N*(den qs).b) (u : ℤ)
    (hu : (den qs).b * |turn qs L - 1/N - u| ≤ (1 : ℚ)) (s : ℚ) :
    |2*toothSum (den qs).a (den qs).b L
      (s+1/N-turn qs L + (den qs).a/(den qs).b) - entry N qs s| ≤ errorBound N qs := by
  let z := s+1/N-turn qs L
  have ht := shift_control N qs s z u
    (by rw [show s-z-u = turn qs L-1/N-u by dsimp [z]; ring]; exact hu)
  have hp := prefix_bound h hL z
  rw [show z+turn qs L = s+1/N by unfold z; ring] at hp
  have he := error_budget hN qs
  change |2*toothSum (den qs).a (den qs).b L
      (z+(den qs).a/(den qs).b) - entry N qs s| ≤ _
  rw [prefix_slide, entry]
  have h₁ := tooth_bound ((den qs).a * (L : ℚ) / (den qs).b + z)
  have h₂ := tooth_bound z
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1, (abs_le.mp ht).1,
    (abs_le.mp h₁).1, (abs_le.mp h₂).2, he],
    by linarith only [(abs_le.mp hp).2, (abs_le.mp ht).2,
      (abs_le.mp h₁).2, (abs_le.mp h₂).1, he]⟩

end Approx.Translation
