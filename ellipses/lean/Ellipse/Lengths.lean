import Ellipse.Construction
import Ellipse.Verified

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {d : Data}

theorem beyond (u : ℤ) : u < (2:ℤ)^(length u) := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) u.toNat
  have he : (u.toNat:ℤ) < (2:ℤ)^(length u) := by
    unfold length
    exact_mod_cast hh
  omega

theorem len_upper {u : ℤ} {n : ℕ} (h : u ≤ (2:ℤ)^n) : length u ≤ n+1 := by
  have hp : u.toNat ≤ (2:ℕ)^n := by
    have hq : (u.toNat:ℤ) ≤ (2:ℤ)^n := by have := pow_pos (by decide : (0:ℤ)<2) n; omega
    exact_mod_cast hq
  have hu := Nat.log_mono_right (b := 2) hp
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at hu
  exact Nat.add_le_add_right hu _

theorem covered (v : Valid d) : d.covers (tests d) := by
  refine ⟨fun _ hp => (mem_filter.mp hp).2,?_⟩
  intro X ha hb
  let i := Nat.log 2 X.toNat
  let p : ℕ := 2^i
  have hp : 0 < X := by have := lb v; omega
  have hl : (p:ℤ) ≤ X := by
    have hc : p ≤ X.toNat := Nat.pow_log_le_self _ (by omega : X.toNat ≠ 0)
    omega
  have hu : X < 2*(p:ℤ) := by
    have ht : X.toNat < 2*p := by
      rw [mul_comm]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) X.toNat
    omega
  have hi : i < length (d.b*d.A) := Nat.lt_succ_of_le
    (Nat.log_mono_right (Int.toNat_le_toNat hb))
  have hq : 2*d.H ≤ (p:ℤ) := by have := v.large; have := v.bpos; have := hpos v; omega
  exact ⟨p,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,hq⟩,hl,hu⟩

theorem mesh_lower (v : Valid d) : d.b*d.A ≤ meshSize d := by
  have ha : d.b ≤ d.A := by have := margin v; have := hpos v; have := v.bpos; omega
  have hm : d.A^2 ≤ meshSize d := by
    unfold meshSize
    have := beyond (d.A^2-1)
    omega
  exact (mul_le_mul_of_nonneg_right ha (by have := apos v; omega)).trans (by rwa [←sq])

set_option exponentiation.threshold 1024 in
theorem axis_formula (b h : ℕ) : (system b h).A = (2:ℤ)^384 * (b:ℤ)^64 := by
  unfold A system base
  dsimp
  ring

set_option exponentiation.threshold 1024 in
theorem length_bounds (b h : ℕ) :
    (tests (system b h)).card ≤ 385+65*length b ∧
    meshSize (system b h) ≤ (2:ℤ)^(769+128*length b) := by
  have he := (beyond (b:ℤ)).le
  have hm : (system b h).b*(system b h).A ≤ (2:ℤ)^(384+65*length b) := by
    rw [axis_formula,pow_add,mul_comm 65,pow_mul]
    have hs := pow_le_pow_left₀ (Int.natCast_nonneg b) he 65
    change (b:ℤ)*_ ≤ _
    rw [show (b:ℤ)*(2^384*(b:ℤ)^64) = 2^384*(b:ℤ)^65 by rw [pow_succ (b:ℤ) 64, mul_comm (b:ℤ), mul_assoc]]
    exact mul_le_mul_of_nonneg_left hs (pow_nonneg (by decide) _)
  have ht : (system b h).A^2-1 ≤ (2:ℤ)^(768+128*length b) := by
    rw [axis_formula,pow_add,mul_comm 128,pow_mul]
    have hs := pow_le_pow_left₀ (Int.natCast_nonneg b) he 128
    rw [mul_pow,←pow_mul,←pow_mul]
    apply le_trans (sub_le_self _ (by decide : (0:ℤ) ≤ 1))
    exact mul_le_mul_of_nonneg_left hs (pow_nonneg (by decide) _)
  constructor
  · have hc : (tests (system b h)).card ≤ length ((system b h).b*(system b h).A) := by
      unfold tests
      exact (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
    have := len_upper hm
    omega
  · apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    have := len_upper ht
    omega

end Ellipse
