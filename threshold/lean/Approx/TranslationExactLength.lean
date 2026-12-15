import Approx.TranslationExactAffine

/-!
# Rescaling the length to remove the affine residual

Changing the length by an integer multiple of Nb preserves the phase.
The integral certificate for the slope determines that multiple exactly,
even when it is negative.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N V L a b k : ℕ} {C : ℚ}

theorem first_length (hN : 0 < N) (hb : b ≡ N-1 [MOD N]) (hbp : 0 < b)
    (hab : Nat.Coprime a b) (hv : N ∣ V) :
    ∃ L : ℕ, N ∣ L ∧ fits N a b L := by
  obtain ⟨m,hm⟩ := antipodal_mod hN hb
  obtain ⟨d,_,q,hq⟩ := length_residue hN hab hb hbp m
  refine ⟨V*b+N*d,dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_right _ _),
    (a : ℤ)*V+q,?_⟩
  have he : (a : ℚ)*N*d=m+b*(q : ℚ) := by exact_mod_cast hq
  have he' : (b : ℚ)+1=N*(m : ℚ) := by exact_mod_cast hm
  have hn := (pos_cast hN).ne'
  have hp := (pos_cast hbp).ne'
  simp only [Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,mesh]
  field_simp
  linarith only [he',congrArg (fun z : ℚ => z*N) he]

theorem drift_identity (hN : 0 < N) (hb : 0 < b) {j : ℤ}
    (hj : drift N V b L C = (j : ℚ)) :
    let R := (L : ℤ)+N*b*j
    ((R : ℚ)/b-V)*N = C := by
  intro R
  have hn := (pos_cast hN).ne'
  have hp := (pos_cast hb).ne'
  have e : (R : ℚ)/b = (L : ℚ)/b+N*(j : ℚ) := by
    simp only [R,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    field_simp
  unfold drift scalar at hj
  have h := (div_eq_iff (pow_ne_zero 2 hn)).mp hj
  rw [e]
  linarith only [h]

theorem drift_size (hN : 5 ≤ N) (hc : |C| ≤ (N+4 : ℚ)*k) {r : ℚ}
    (he : (r-V)*N=C) : |r-V| ≤ 2*(k : ℚ) := by
  have hn : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hh : (0 : ℚ) < N := by linarith
  have h : |r-V| * N ≤ (N+4 : ℚ)*k := by
    rw [← he,abs_mul,abs_of_pos hh] at hc
    exact hc
  apply le_of_mul_le_mul_right _ hh
  linarith only [h,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℚ) k),
    Nat.cast_nonneg (α := ℚ) k]

theorem preserve_fits (hbp : 0 < b) {j : ℤ} {M : ℕ}
    (h : fits N a b L) (he : (M : ℤ)=L+N*b*j) : fits N a b M := by
  obtain ⟨u,hu⟩ := h
  have hp := (pos_cast hbp).ne'
  have hm : (M : ℚ)=L+N*b*(j : ℚ) := by exact_mod_cast he
  refine ⟨u+a*N*j,?_⟩
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [hm,← add_assoc,← hu]
  field_simp

theorem remove_drift (hN : 5 ≤ N) (hb : 0 < b) (hv : 2*k ≤ V)
    (hc : |C| ≤ (N+4 : ℚ)*k) (hL : N ∣ L) (hf : fits N a b L)
    (hi : ∃ j : ℤ, drift N V b L C = j) :
    ∃ M : ℕ, N ∣ M ∧ fits N a b M ∧ |(M : ℚ)/b-V| ≤ 2*k ∧ drift N V b M C = 0 := by
  obtain ⟨j,hj⟩ := hi
  let R := (L : ℤ)+N*b*j
  have he : ((R : ℚ)/b-V)*N=C := drift_identity (by omega) hb hj
  have h := drift_size hN hc he
  have hv' : (2 : ℚ)*k ≤ V := by exact_mod_cast hv
  have hr : 0 ≤ (R : ℚ)/b := by linarith only [hv',(abs_le.mp h).1]
  have hr₀ : 0 ≤ R := by
    have h' := (le_div_iff₀ (pos_cast hb)).mp hr
    rw [zero_mul] at h'
    exact_mod_cast h'
  let M := R.toNat
  have hm : (M : ℤ)=R := Int.toNat_of_nonneg hr₀
  refine ⟨M,?_,preserve_fits hb hf hm,?_,?_⟩
  · have h₁ : (N : ℤ) ∣ L := by exact_mod_cast hL
    have h₂ : (N : ℤ) ∣ M := by
      rw [hm]
      exact dvd_add h₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact_mod_cast h₂
  · rw [←Int.cast_natCast,hm]
    exact h
  · unfold drift scalar
    have hh : (M : ℚ)=(R : ℚ) := by rw [←Int.cast_natCast,hm]
    rw [hh,← he]
    ring

end Approx.Translation
