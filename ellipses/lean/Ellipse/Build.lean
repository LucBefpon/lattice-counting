import Ellipse.Lengths

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {b h : ℕ}

theorem raw (hh : 0 < h) (hb : 4*h < b) (hc : b.Coprime (2*h)) :
    let d := system b h
    0 < d.s ∧ d.s < d.b ∧ 0 < d.T ∧ d.T ≤ d.b ∧ d.h^2 + d.s = d.b*d.T := by
  have hp : 0 < (b:ℤ) := by omega
  have hu : (h:ℤ)^2 % b ≠ 0 := by
    intro hn
    have hdiv : b ∣ h^2 := by exact_mod_cast Int.dvd_of_emod_eq_zero hn
    rw [sq] at hdiv
    have hr := Nat.Coprime.of_dvd_right (dvd_mul_left h 2) hc
    have he := Nat.le_of_dvd hh (hr.dvd_of_dvd_mul_left hdiv)
    omega
  have hs := Int.emod_nonneg ((h:ℤ)^2) hp.ne'
  have ht := Int.emod_lt_of_pos ((h:ℤ)^2) hp
  have hd := Int.ediv_nonneg (sq_nonneg (h:ℤ)) hp.le
  have hw : (h:ℤ)^2/b < (b:ℤ) := by
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    have hx : (h:ℤ) < b := by omega
    nlinarith only [Int.natCast_nonneg h,hx]
  dsimp [system]
  exact ⟨by omega,by omega,by omega,by omega,
    by linarith only [Int.emod_add_mul_ediv ((h:ℤ)^2) b]⟩

theorem height_bound (hh : 0 < h) (hb : 4*h < b) (hc : b.Coprime (2*h)) :
    (system b h).H ≤ (b:ℤ)^3 := by
  let d := system b h
  obtain ⟨hs,_,ht,hu,he⟩ := raw hh hb hc
  have hp : 0 < d.b := by change 0 < (b:ℤ); omega
  have hz : d.T^2 ≤ d.b^2 := by nlinarith only [ht,hu]
  have h₁ : d.H < d.b*d.T^2 := by
    unfold H
    have h₀ := le_mul_of_one_le_right hp.le (show 1 ≤ d.T from ht)
    linarith only [he,h₀,hs]
  change d.H ≤ d.b^3
  linarith only [h₁,mul_le_mul_of_nonneg_left hz hp.le]

theorem size (hb : 0 < b) : 2 ≤ base b ∧ 2^47*(b:ℤ)^5 ≤ base b := by
  have hp : (1:ℤ) ≤ b := by omega
  have h₀ := one_le_pow₀ (n := 5) hp
  have h₁ := pow_le_pow_right₀ hp (by decide : (5:ℕ) ≤ 8)
  unfold base
  constructor <;> linarith only [h₀,h₁]

theorem valid_system (hh : 0 < h) (hb : 4*h < b) (hc : b.Coprime (2*h)) :
    Valid (system b h) := by
  obtain ⟨hs,hu,ht,_,he⟩ := raw hh hb hc
  obtain ⟨hp,hq⟩ := size (by omega : 0 < b)
  have hw : base b ≤ (system b h).L := by
    change base b ≤ base b ^ 2
    nlinarith only [hp]
  have hx : (system b h).L ≤ (system b h).L^2 := by nlinarith only [hw,hp]
  refine ⟨by change (0:ℤ) < b; omega,Int.natCast_pos.mpr hh,ht,hs,hu,he,by omega,?_⟩
  have hb' : (1:ℤ) ≤ b := by omega
  have hq₁ : (b:ℤ) ≤ (b:ℤ)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb' (by decide : (1:ℕ) ≤ 5)
  have hq₂ := pow_le_pow_right₀ hb' (by decide : (3:ℕ) ≤ 5)
  change 5*(system b h).H + 2*(b:ℤ) ≤ _
  linarith only [hq₁,hq₂,hq,hw,hx,height_bound hh hb hc,hb']

end Ellipse
