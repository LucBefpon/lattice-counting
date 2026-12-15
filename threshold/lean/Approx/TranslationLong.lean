import Approx.TranslationCode

/-!
# Exact cancellation of the complete periods in the long prefix

The initial frequency cancels the leading sawtooth for every grid residue,
including the tie at the right endpoint. Only the residual length contributes
an error. The estimate has no dependence on V.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N K V L a b t : ℕ} {qs : List ℕ}

theorem bern_closed {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 1) : bern x = quad x := by
  rcases h'.eq_or_lt with h₁ | h₁
  · rw [h₁]
    norm_num [bern,quad]
  · rw [bern,Int.fract_eq_self.mpr ⟨h,h₁⟩]

theorem unit_difference (ht : t < N) :
    bern (((t : ℚ)+1)/N)-bern ((t : ℚ)/N) = (2*t+1-N)/((N : ℚ)^2) := by
  have hn := pos_cast (Nat.zero_lt_of_lt ht)
  have ht' : (t : ℚ)+1 ≤ N := by exact_mod_cast ht
  have ht₀ := Nat.cast_nonneg (α := ℚ) t
  rw [bern_closed (div_nonneg (by linarith) hn.le) ((div_le_one hn).mpr ht'),
    bern_closed (div_nonneg ht₀ hn.le) ((div_le_one hn).mpr (by linarith))]
  unfold quad
  field_simp
  ring

theorem negative_tooth (ht : t < N) :
    tooth (-(((t : ℚ)+1)/N)) = 1/2-((t : ℚ)+1)/N := by
  have hn := pos_cast (Nat.zero_lt_of_lt ht)
  have ht' : (t : ℚ)+1 ≤ N := by exact_mod_cast ht
  have ht₀ := Nat.cast_nonneg (α := ℚ) t
  have h₁ := (div_le_one hn).mpr ht'
  have h₂ := div_pos (by linarith : (0 : ℚ) < t+1) hn
  unfold tooth lin
  rw [← Int.fract_add_one,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
  ring

theorem antipodal_mod (hN : 0 < N) (hb : b ≡ N-1 [MOD N]) : N ∣ b+1 := by
  have hz := hb.add_right 1
  rw [Nat.sub_add_cancel hN] at hz
  exact Nat.modEq_zero_iff_dvd.mp (hz.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)))

theorem complete_tooth (ht : t < N) (hb : b ≡ N-1 [MOD N]) (hb' : 0 < b)
    (a L : ℕ) :
    tooth ((b : ℚ)*((t : ℚ)/N+1/N-a*L/b)) = 1/2-((t : ℚ)+1)/N := by
  have hn := Nat.zero_lt_of_lt ht
  obtain ⟨v,hv⟩ := antipodal_mod hn hb
  have hh : (b : ℚ)+1 = N*(v : ℚ) := by exact_mod_cast hv
  let w : ℤ := v*(t+1 : ℤ)-a*L
  have he : (b : ℚ)*((t : ℚ)/N+1/N-a*L/b) = -(((t : ℚ)+1)/N)+(w : ℚ) := by
    simp only [w,Int.cast_sub,Int.cast_mul, Int.cast_add,Int.cast_natCast,Int.cast_one]
    have hn' := (pos_cast hn).ne'
    have hbb := (pos_cast hb').ne'
    rw [mul_sub, mul_div_cancel₀ _ hbb, ← add_div, ← mul_div_assoc]
    field_simp
    linarith only [congrArg (fun x : ℚ => x*(t+1)) hh]
  rw [he, ← negative_tooth ht]
  exact congrArg lin (Int.fract_add_intCast _ _)

theorem complete_cancellation (ht : t < N) (hb : b ≡ N-1 [MOD N]) (hb' : 0 < b)
    (a L V : ℕ) :
    (V : ℚ)*N*(bern (((t : ℚ)+1)/N)-bern ((t : ℚ)/N)) +
    2*V*tooth ((b : ℚ)*((t : ℚ)/N+1/N-a*L/b)) = -(V : ℚ)/N := by
  rw [unit_difference ht,complete_tooth ht hb hb']
  have hn := (pos_cast (Nat.zero_lt_of_lt ht)).ne'
  field_simp
  ring

theorem long_prefix_bound (h : ∀ q ∈ qs, 0 < q)
    (hL₀ : V*(den qs).b ≤ L) (hL₁ : L ≤ (V+N)*(den qs).b) (s : ℚ) :
    |2*toothSum (den qs).a (den qs).b L s -
      (waves N qs (s+turn qs L) 0 - waves N qs s 0 + 2*V*tooth ((den qs).b*s))| ≤
      2*((N+1 : ℚ)*qs.length + 2) + 2*N := by
  have hg := den_good qs
  have hl : (V : ℚ) ≤ (L : ℚ)/(den qs).b :=
    (le_div_iff₀ (pos_cast hg.2.1)).mpr (by exact_mod_cast hL₀)
  have hu : (L : ℚ)/(den qs).b ≤ V+N := (div_le_iff₀ (pos_cast hg.2.1)).mpr
    (by exact_mod_cast hL₁)
  have ht : |((L : ℚ)/(den qs).b - V) * tooth ((den qs).b*s)| ≤ N := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu, Nat.cast_nonneg (α := ℚ) N,
      mul_le_mul_of_nonneg_left (tooth_bound ((den qs).b*s)) (sub_nonneg.mpr hl)]
  have h₁ := waves_bound N qs h s 0
  have h₂ := waves_bound N qs h (s+turn qs L) 0
  rw [prefix_identity hg.2.1 hg.2.2]
  unfold turn at h₂ ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp ht).1],
    by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_le.mp ht).2]⟩

theorem long_signal_bound (hN : 3 ≤ N) (h : ∀ q ∈ qs, 0 < q)
    (hL₀ : V*(den qs).b ≤ L) (hL₁ : L ≤ (V+N)*(den qs).b) (u : ℤ)
    (hu : (den qs).b * |turn qs L - 1/N - u| ≤ (1 : ℚ)) (s : ℚ) :
    |2*toothSum (den qs).a (den qs).b L
      (s+1/N-turn qs L + (den qs).a/(den qs).b) -
      (entry N qs s + 2*V*tooth ((den qs).b*(s+1/N-turn qs L)))| ≤
      errorBound N qs := by
  let z := s+1/N-turn qs L
  have ht := shift_control N qs s z u
    (by rw [show s-z-u = turn qs L-1/N-u by dsimp [z]; ring]; exact hu)
  have hp := long_prefix_bound h hL₀ hL₁ z
  rw [show z+turn qs L = s+1/N by unfold z; ring] at hp
  have he := error_budget hN qs
  change |2*toothSum (den qs).a (den qs).b L
      (z+(den qs).a/(den qs).b) -
      (entry N qs s + 2*V*tooth ((den qs).b*z))| ≤ _
  rw [prefix_slide, entry]
  have h₁ := tooth_bound ((den qs).a * (L : ℚ) / (den qs).b + z)
  have h₂ := tooth_bound z
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1, (abs_le.mp ht).1,
    (abs_le.mp h₁).1, (abs_le.mp h₂).2, he],
    by linarith only [(abs_le.mp hp).2, (abs_le.mp ht).2,
      (abs_le.mp h₁).2, (abs_le.mp h₂).1, he]⟩

/-- Main long-prefix theorem. The error is independent of the number of
    added complete periods and every chosen table coefficient. -/
theorem encoded_bound (hN : 3 ≤ N) (hK : N ∣ K) (hk : 3*N < K) (hV : 3 < V)
    (as : List Tone) (ht : t < N) (u : ℤ) :
    let qs := program N K V as
    V*(den qs).b ≤ L → L ≤ (V+N)*(den qs).b →
    (den qs).b * |turn qs L - 1/N - u| ≤ (1 : ℚ) →
    |2*toothSum (den qs).a (den qs).b L
      ((t : ℚ)/N+1/N-turn qs L+(den qs).a/(den qs).b) -
      (K*(synth N (t+1) as-synth N t as)-(V : ℚ)/N)| ≤ errorBound N qs := by
  intro qs hL₀ hL₁ hu
  have hn := Nat.zero_lt_of_lt ht
  have h := long_signal_bound hN (program_pos hn (by omega : 0 < K) (by omega : 0 < V) as)
    hL₀ hL₁ u hu (t/N)
  have he := complete_cancellation ht (program_total hN hK V as) (den_good qs).2.1
    (den qs).a L V
  rw [program_entry hn hK hk hV] at h
  change (V : ℚ)*N*(bern (((t : ℚ)+1)/N)-bern ((t : ℚ)/N))+
    2*V*tooth ((den qs).b*((t : ℚ)/N+1/N-turn qs L)) = -(V : ℚ)/N at he
  refine Eq.mp ?_ h
  congr 3
  unfold qs at he
  rw [add_right_comm, he, neg_div, add_comm]
  simp only [sub_eq_add_neg]

end Approx.Translation
