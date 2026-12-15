import Approx.TranslationExactPrefix

/-!
# An affine residual and an integer certificate for its slope

Only two consecutive values are used for integrality. The formula at
every residue is a literal cardinality statement about the three-coin set.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup Threshold

variable {N V L t a b : ℕ} {qs : List ℕ} {as : List Tone} {p : Bool} {C D : ℚ}

def amount (N a b L t : ℕ) : ℕ :=
  let c := 2*(b : ℤ)-N*a
  (coins N b c (bottom N c ((L : ℤ)-1)+t)).card

def level (N a b L : ℕ) : ℚ :=
  headTerm N a b L+(L : ℚ)/N-constantPart N b L/2

def drift (N V b L : ℕ) (C : ℚ) : ℚ :=
  scalar N V b L C/(N : ℚ)^2

def integralData (N : ℕ) (as : List Tone) : Prop :=
  ∀ t, t < N → ∃ z : ℤ, paired N t as = (z : ℚ)

theorem amount_formula (hN : 0 < N) (hodd : Nat.Coprime 2 N)
    (hbp : 0 < b) (hc : 0 < 2*(b : ℤ)-N*a)
    (ht : t < N) (hL : N ∣ L) (hb : b ≡ N-1 [MOD N]) :
    (amount N a b L t : ℚ) = headTerm N a b L + (L : ℚ)/N -
      toothSum a b L (phase N (t+1)-(a : ℚ)*L/b+(a : ℚ)/b) := by
  have hz : 0 ≤ shiftIndex N t := Int.emod_nonneg _ (by omega)
  obtain ⟨z,he⟩ := shift_initial hN hL a b t
  dsimp only [amount]
  rw [← site_amount hN hbp hc ht hL hb,closed_formula hN hodd hL hbp hc hz,
    right_formula hN hodd hL,he,tooth_period,phase_succ,phase]
  ring

theorem affine_amount (hN : 0 < N) (hodd : Nat.Coprime 2 N)
    (h : exactExpansion N V as p qs C D) (ht : t < N)
    (hb : (den qs).b ≡ N-1 [MOD N]) (hc : 0 < 2*((den qs).b : ℤ)-N*(den qs).a)
    (hL : N ∣ L) (hf : fits N (den qs).a (den qs).b L) :
    let a := (den qs).a
    let b := (den qs).b
    (amount N a b L t : ℚ) = level N a b L - paired N t as -
      drift N V b L C*(t+((1 : ℚ)-N)/2)+correction N t p := by
  dsimp only
  rw [amount_formula hN hodd (den_good qs).2.1 hc ht hL hb,exact_prefix h ht hb hf,
    unitD_formula ht,level,drift]
  ring

theorem correction_middle (hN : 5 ≤ N) (p : Bool) :
    correction N 1 p = 0 ∧ correction N 2 p = 0 := by
  have h₁ : ¬1+1=N := by omega
  have h₂ : ¬2+1=N := by omega
  cases p <;> simp [correction,leftHit,rightHit,show 2 ≠ N by omega,show 3 ≠ N by omega]

theorem integral_drift (hN : 5 ≤ N) (hodd : Nat.Coprime 2 N)
    (h : exactExpansion N V as p qs C D) (hi : integralData N as)
    (hb : (den qs).b ≡ N-1 [MOD N]) (hc : 0 < 2*((den qs).b : ℤ)-N*(den qs).a)
    (hL : N ∣ L) (hf : fits N (den qs).a (den qs).b L) :
    ∃ j : ℤ, drift N V (den qs).b L C = j := by
  have he (t : ℕ) (ht : t < N) := affine_amount (by omega) hodd h ht hb hc hL hf
  have h₁ := he 1 (by omega)
  have h₂ := he 2 (by omega)
  obtain ⟨v,hv⟩ := hi 1 (by omega)
  obtain ⟨w,hw⟩ := hi 2 (by omega)
  obtain ⟨hc₁,hc₂⟩ := correction_middle hN p
  rw [hv,hc₁,Nat.cast_one] at h₁
  rw [hw,hc₂,Nat.cast_ofNat] at h₂
  refine ⟨(amount N (den qs).a (den qs).b L 1 : ℤ) -
    amount N (den qs).a (den qs).b L 2+v-w,?_⟩
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast]
  linarith only [h₁,h₂]

end Approx.Translation
