import Ellipse.Build
import Ellipse.Solve

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

theorem construction : constructionLaw := by
  intro b h hh hb hc
  let d := system b h
  have hp : 0 < b := by omega
  have v := valid_system hh hb hc
  obtain ⟨hs,ht⟩ := size hp
  have hw := (length_bounds b h).1
  refine ⟨⟨v,by omega,rfl,mesh_lower v⟩,covered v,hw,?_⟩
  have hL : length b ≤ b := by
    unfold length
    rw [Int.toNat_natCast]
    exact Nat.log_lt_self _ hp.ne'
  have hq : (↑(tests d).card:ℤ) ≤ 450*(b:ℤ) := by
    change (↑(tests (system b h)).card:ℤ) ≤ _
    omega
  have hv := height_bound hh hb hc
  have h₁ := mul_le_mul_of_nonneg_right hq (Int.natCast_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (hpos v).le
  have h₃ := mul_le_mul_of_nonneg_left hv (sq_nonneg (b:ℤ))
  have h₄ := pow_pos (Int.natCast_pos.mpr hp : (0:ℤ) < b) 5
  change 4000*(↑(tests d).card:ℤ)*(b:ℤ)*d.H ≤ base b
  linarith only [h₂,h₃,h₄,ht]

theorem reduction : reductionLaw := by
  intro n v g b h q u D e r
  have hh : 0 < h := by
    by_contra! hn
    have hm := r.frame.miss (PathSum.aTag n)
    rw [show h = 0 by omega,mul_zero] at hm
    exact hm (dvd_zero _)
  have hb : 4*h < b := by have := r.frame.small; omega
  let d := system b h
  obtain ⟨G,hp,hn,hK⟩ := construction b h hh hb r.frame.coprime
  obtain ⟨h₁,h₂⟩ := verified d (base b) (meshSize d) (tests d) G hp hK
  refine ⟨G.positive,(length_bounds b h).2,hn,h₁,?_⟩
  intro j hj hy
  obtain ⟨f⟩ := marker d n v g b h q u D e rfl rfl r
  obtain ⟨k⟩ := h₂ j hj hy
  exact ⟨(f.prodCongr (Equiv.refl Bool)).trans k⟩

end Ellipse
