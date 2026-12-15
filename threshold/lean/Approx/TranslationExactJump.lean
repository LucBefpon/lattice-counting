import Approx.TranslationExactCore

/-!
# Shifting the left endpoint by one mesh step

Only the first column at grid zero crosses an integer in the complete
sum. The mesh point at the other end is included, by the convention
for an integral sawtooth.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup

variable {N a b t i : ℕ}

def mesh (N b : ℕ) : ℚ := 1/((b : ℚ)*N)

theorem mesh_jump {m z : ℚ} (hm : 1 ≤ m) (v : ℤ) (hv : m=v) (u : ℤ) (hu : m*z=u) :
    tooth (z-1/m) = tooth z-1/m+(if Int.fract z=0 then 1 else 0) := by
  have hp := zero_lt_one.trans_le hm
  have hr := div_pos zero_lt_one hp
  have hr' := (div_le_one hp).mpr hm
  have hh : z-1/m = (Int.fract z-1/m)+(⌊z⌋ : ℚ) := by rw [Int.fract]; ring
  rw [hh,tooth,Int.fract_add_intCast,tooth,lin,lin]
  by_cases h : Int.fract z = 0
  · rw [ite_eq_left h,h,← Int.fract_add_one,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    ring
  · have he : 0 < Int.fract z := lt_of_le_of_ne (Int.fract_nonneg z) (Ne.symm h)
    have hi : 1/m ≤ Int.fract z := by
      rw [div_le_iff₀' hp]
      have hs : m*Int.fract z = u-m*(⌊z⌋ : ℚ) := by rw [Int.fract,mul_sub,hu]
      have hz := mul_pos hp he
      rw [hs] at hz ⊢
      rw [hv,← Int.cast_mul,← Int.cast_sub] at hz ⊢
      have hz' : (0 : ℤ) < u-v*⌊z⌋ := by exact_mod_cast hz
      exact_mod_cast hz'
    rw [ite_eq_right h,Int.fract_eq_self.mpr ⟨by linarith,by linarith [Int.fract_lt_one z]⟩]
    ring

theorem grid_integral (ht : t < N) (hi : i < b) (hab : Nat.Coprime a b)
    (hb : b ≡ N-1 [MOD N]) :
    Int.fract ((a : ℚ)*i/b+phase N t) = 0 ↔ t=0 ∧ i=0 := by
  constructor
  · intro h
    let z := ⌊(a : ℚ)*i/b+phase N t⌋
    have hz : (a : ℚ)*i/b+phase N t = (z : ℚ) := sub_eq_zero.mp h
    have hn := Nat.zero_lt_of_lt ht
    have hbp := Nat.zero_lt_of_lt hi
    have hh : (a : ℤ)*i*N+t*b = z*b*N := by
      have hh : (a : ℚ)*i*N+t*b = z*b*N := by
        have hn' := (pos_cast hn).ne'
        have hbp' := (pos_cast hbp).ne'
        unfold phase at hz
        field_simp at hz
        linarith only [hz]
      exact_mod_cast hh
    have ht' : N ∣ t := by
      have h₁ : (N : ℤ) ∣ t := by
        apply (b_coprime hn hb).symm.dvd_of_dvd_mul_left
        exact ⟨z*b-a*i,by linarith only [hh]⟩
      exact_mod_cast h₁
    have hi' : b ∣ i := by
      have h₁ : (b : ℤ) ∣ i := by
        apply ((nat_bezout hab).mul_left (b_coprime hn hb).symm).symm.dvd_of_dvd_mul_left
        exact ⟨z*N-t,by linarith only [hh]⟩
      exact_mod_cast h₁
    exact ⟨Nat.eq_zero_of_dvd_of_lt ht' ht,Nat.eq_zero_of_dvd_of_lt hi' hi⟩
  · rintro ⟨rfl,rfl⟩
    simp [phase]

theorem jump_at (ht : t < N) (hi : i < b) (hab : Nat.Coprime a b)
    (hb : b ≡ N-1 [MOD N]) :
    tooth ((a : ℚ)*i/b+(phase N t-mesh N b)) =
      tooth ((a : ℚ)*i/b+phase N t) - mesh N b+(if t=0 ∧ i=0 then 1 else 0) := by
  have hn := Nat.zero_lt_of_lt ht
  have hbp := Nat.zero_lt_of_lt hi
  have hp : (1 : ℚ) ≤ b*(N : ℚ) := by exact_mod_cast Nat.mul_pos hbp hn
  have hu : (b : ℚ)*N*((a : ℚ)*i/b+phase N t) = (↑((a : ℤ)*i*N+t*b) : ℚ) := by
    have hn' := (pos_cast hn).ne'
    have hbp' := (pos_cast hbp).ne'
    simp only [phase,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    field_simp
  rw [← add_sub_assoc,mesh,mesh_jump hp ((b : ℤ)*N) (by simp) _ hu]
  simp only [grid_integral ht hi hab hb]

theorem ded_mesh (ht : t < N) (hbp : 0 < b) (hab : Nat.Coprime a b)
    (hb : b ≡ N-1 [MOD N]) :
    ded a b (phase N t-mesh N b) 0 =
      ded a b (phase N t) 0 + mesh N b/2-(if t=0 then 1/2 else 0) := by
  have h (i : ℕ) (hi : i ∈ range b) := jump_at ht (mem_range.mp hi) hab hb
  have hsum : (∑ i ∈ range b, ((i : ℚ)/b - 1/2)) = -1/2 := by
    simpa only [grid,lin,tooth,Int.fract_zero,add_zero,zero_sub,neg_div] using grid_lin hbp 0
  rw [ded_zero,ded_zero]
  have he := sum_congr (s₁ := range b) rfl (fun i hi =>
    congrArg (fun z : ℚ => ((i : ℚ)/b-1/2)*z) (h i hi))
  rw [he]
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,hsum]
  by_cases hz : t=0
  · simp only [hz,true_and,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,
      ite_eq_left hbp,Nat.cast_zero,ite_true]
    ring
  · simp only [hz,false_and,ite_false,mul_zero,sum_const_zero]
    ring

end Approx.Translation
