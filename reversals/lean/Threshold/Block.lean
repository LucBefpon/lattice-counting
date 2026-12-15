import Threshold.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral coordinates, the residue at a grid translation, and its last representative. -/

namespace Threshold
set_option autoImplicit false
open Finset

variable {N r b c M u t : ℤ}

theorem one_multiple {x y : ℤ} (hx : 0 < x) (hy : 0 ≤ y) : y ≤ x*y := by
  have := mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) hy
  simpa only [one_mul] using this

theorem coin_mem {c : ℤ} (hn : 0 < N) (hb : 0 < b) (hc : 0 < c) (x : Coins) :
    x ∈ coins N b c t ↔ 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧
      N*x.1+b*x.2.1+c*x.2.2 = t := by
  simp only [coins,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨p,q,r⟩,e⟩
    exact ⟨p.1,q.1,r.1,e⟩
  · rintro ⟨p,q,r,e⟩
    have hh := one_multiple hn p
    have hh' := one_multiple hb q
    have hh'' := one_multiple hc r
    exact ⟨⟨⟨p,by omega⟩,⟨q,by omega⟩,⟨r,by omega⟩⟩,e⟩

theorem site_mem (hn : 0 < N) (hr : 0 ≤ r) (hb : 0 < b) (hc : 0 < c) (hu : 0 ≤ u)
    (p : Site) :
    p ∈ sites N r b c M u ↔ 0 ≤ p.1 ∧ 0 ≤ column N r u p ∧
      b*column N r u p+c*p.1 ≤ c*M := by
  simp only [sites,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨p',_⟩,h⟩
    exact ⟨p'.1,h⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have hc' := mul_nonneg hc.le h₁
    have hw := one_multiple hb h₂
    have vp : p.1 ≤ M := le_of_mul_le_mul_left (by omega) hc
    have hv := mul_le_mul_of_nonneg_left vp hr
    have hv' := mul_nonneg hr h₁
    unfold column at h₂ h₃ hw
    have yl : -u ≤ p.2 := by
      by_contra! h
      have hh := one_multiple hn (show 0 ≤ -p.2 by omega)
      rw [mul_neg] at hh
      omega
    have yr : p.2 ≤ (c+r)*M := by
      rw [add_mul]
      by_cases h : 0 ≤ p.2
      · have := one_multiple hn h
        omega
      · omega
    exact ⟨⟨⟨h₁,vp⟩,yl,yr⟩,h₂,h₃⟩

theorem representative (hn : 0 < N) (b c M u : ℤ) :
    bottom N c M ≤ block N b c M u ∧ block N b c M u ≤ c*M ∧
      N ∣ block N b c M u - b*u := by
  have lo := Int.emod_nonneg (c*M-b*u) hn.ne'
  have hi := Int.emod_lt_of_pos (c*M-b*u) hn
  have eq := Int.emod_add_mul_ediv (c*M-b*u) N
  unfold bottom block
  exact ⟨by omega,by omega,⟨(c*M-b*u)/N,by omega⟩⟩

theorem residues (hn : 0 < N) (hcop : IsCoprime b N) (t : ℤ) :
    ∃ u : ℤ, 0 ≤ u ∧ u < N ∧ N ∣ t-b*u := by
  obtain ⟨r,s,e⟩ := hcop
  let u := r*t % N
  refine ⟨u,Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn,?_⟩
  have h := Int.emod_add_mul_ediv (r*t) N
  refine ⟨s*t+b*(r*t/N),?_⟩
  unfold u
  linarith only [congrArg (fun x : ℤ => t*x) e,congrArg (fun x : ℤ => b*x) h]

end Threshold
