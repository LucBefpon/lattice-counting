import Approx.TranslationRealize
import Threshold.Program

/-!
# Separation outside the selected residue class

The first list of waves supplies an explicit bound on its unscaled
function. A single extra term creates a full unit of rejection outside
the selected residues. The common denominator also clears the offset.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup Threshold

variable {N E k t : ℕ} {F : ℕ → ℚ}

theorem produces.bounded (hN : 0 < N) (h : produces N k F) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ t, |F t| ≤ B := by
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨xs,_,_,_,he⟩ := hf 1
  have hg : (1 : ℚ) ≤ (N : ℚ)^2*U := by exact_mod_cast Nat.mul_pos (pow_pos hN 2) hu
  refine ⟨energy xs,Nat.cast_nonneg _,fun t => ?_⟩
  have hh := wave_bound N t xs
  rw [he, Int.cast_one,mul_one,abs_mul,abs_of_nonneg (zero_le_one.trans hg)] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) hg).trans hh

theorem selector_value (hE : 0 < E) (t : ℕ) :
    difference (1/(E : ℚ)) t = (2*(↑(t%E : ℕ) : ℚ)+1-E)/(E : ℚ)^2 := by
  have h := remove_period hE t 0
  simp only [add_zero] at h
  have h₁ : 1/(E : ℚ)*((t : ℚ)+1) =
      ((↑(t%E : ℕ) : ℚ)+1)/E+((↑(t/E : ℕ)) : ℚ) := by
    rw [one_div,inv_mul_eq_div,add_div,add_div,h]
    ring
  rw [difference,h₁,one_div,inv_mul_eq_div,h]
  simp only [bern,Int.fract_add_natCast]
  exact unit_difference (Nat.mod_lt t hE)

theorem selected_iff (hE : 0 < E) (t : ℕ) :
    E ∣ t+1 ↔ t%E+1 = E := by
  have h := Nat.mod_add_mod t E 1
  have ht := Nat.mod_lt t hE
  rw [Nat.dvd_iff_mod_eq_zero,← h]
  constructor
  · intro hz
    by_contra he
    rw [Nat.mod_eq_of_lt (by omega : t%E+1<E)] at hz
    omega
  · intro he
    rw [he,Nat.mod_self]

def gated (E : ℕ) (J : ℚ) (F : ℕ → ℚ) (t : ℕ) : ℚ :=
  F t+J*(E : ℚ)^2*difference (1/(E : ℚ)) t

theorem gate_formula (hE : 0 < E) (J : ℚ) (F : ℕ → ℚ) (t : ℕ) :
    gated E J F t = F t+J*(2*(↑(t%E : ℕ) : ℚ)+1-E) := by
  rw [gated,selector_value hE, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (pos_cast hE).ne')]

theorem gate_on (hE : 0 < E) (J : ℚ) (F : ℕ → ℚ) (hs : E ∣ t+1) :
    gated E J F t = F t+J*(E-1 : ℚ) := by
  have h : (↑(t%E : ℕ) : ℚ)+1 = E := by exact_mod_cast (selected_iff hE t).mp hs
  rw [gate_formula hE,show 2*(↑(t%E : ℕ) : ℚ)+1-E=E-1 by linarith only [h]]

theorem gate_off (hE : 0 < E) {J B μ : ℚ} (hj : 1+B+|μ| ≤ J)
    (hb : |F t| ≤ B) (hs : ¬ E ∣ t+1) :
    gated E J F t ≤ J*(E-1 : ℚ)-μ-1 := by
  have hi := mt (selected_iff hE t).mpr hs
  have ht := Nat.mod_lt t hE
  have he : (↑(t%E : ℕ) : ℚ)+2 ≤ E := by exact_mod_cast (by omega : t%E+2 ≤ E)
  have h₀ : 0 ≤ J := by linarith only [hj,hb,abs_nonneg (F t),abs_nonneg μ]
  rw [gate_formula hE]
  linarith only [mul_le_mul_of_nonneg_left he h₀,hj,h₀,(abs_le.mp hb).2,le_abs_self μ]

theorem produces.gated (hN : 0 < N) (hd : E ∣ N) (J : ℚ) (h : produces N k F) :
    produces N (k+1) (Approx.Translation.gated E J F) := by
  have hh := (produces.basic hN (N/E)).scale (J*(E : ℚ)^2)
  rw [inverse_rate hN hd] at hh
  exact h.add hh

def selection (N E : ℕ) (xs : List LocalTable) (U : ℕ) (H : ℤ) (ys : List Term) : Prop :=
  0 < U ∧ ys.length ≤ rows xs*3+1 ∧ allowed N ys ∧ integral N ys ∧
  ∀ t : ℕ, t < N →
    (E ∣ t+1 → wave N t ys = H+(N : ℚ)^2*U*testScore xs t) ∧
    (¬ E ∣ t+1 → wave N t ys ≤ H-(N : ℚ)^2*U)

/-- Exact signed integer terms for an arbitrary finite list of periodic
    score tables. Their size is at most three terms per row plus one. -/
theorem table_terms (hN : 0 < N) (hd : E ∣ N) (xs : List LocalTable)
    (hx : validTables N E xs) :
    ∃ (U : ℕ) (H : ℤ) (ys : List Term), selection N E xs U H ys := by
  have hE := Nat.pos_of_dvd_of_pos hd hN
  have hf := produces.merged hN hd xs hx
  obtain ⟨B,_,hb⟩ := hf.bounded hN
  let J := 1+B+|average xs|
  let C := J*(E-1 : ℚ)-average xs
  obtain ⟨D,hD,hg⟩ := hf.gated hN hd J
  obtain ⟨ys,hl,ha,hi,he⟩ := hg C.den
  let U := D*C.den
  let H := (N : ℤ)^2*D*C.num
  have hc : (H : ℚ)=(N : ℚ)^2*U*C := by
    simp only [H,U,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul]
    rw [← Rat.den_mul_eq_num]
    ring
  refine ⟨U,H,ys,Nat.mul_pos hD C.den_pos,hl,ha,hi,?_⟩
  intro t ht
  have hw : wave N t ys = (N : ℚ)^2*U*gated E J (merged E xs) t := by
    rw [he,Int.cast_natCast,show (U : ℚ)=D*(C.den : ℚ) from Nat.cast_mul _ _]
    ring
  rw [hw,hc]
  constructor
  · intro hs
    rw [gate_on hE J _ hs,merged_value hN xs hx hs ht.le]
    unfold C
    ring
  · intro hs
    have he' : gated E J (merged E xs) t ≤ C-1 := gate_off hE le_rfl (hb t) hs
    have hp : 0 ≤ (N : ℚ)^2*U := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left he' hp).trans (le_of_eq (by ring))

end Approx.Translation
