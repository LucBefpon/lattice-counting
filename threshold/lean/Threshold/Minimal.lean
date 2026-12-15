import Threshold.WaveStatement
import Threshold.Growth

/-! The third generator is irredundant because a residue forces at least two copies. -/

namespace Threshold
set_option autoImplicit false

variable {N a b c : ℤ}

theorem coprime_third (hab : IsCoprime a b) (hbn : IsCoprime b N)
    (h2 : IsCoprime 2 N) (he : c = 2*b-N*a) :
    IsCoprime N c ∧ IsCoprime c b := by
  obtain ⟨x,y,hxy⟩ := h2.mul_left hbn
  obtain ⟨u,v,huv⟩ := hbn.symm.mul_left hab
  rw [he]
  exact ⟨⟨y+x*a,x,by linarith only [hxy]⟩,⟨-u,v+2*u,by linarith only [huv]⟩⟩

theorem essential (hn : 2 < N) (hb : N < b) (hc : b < c)
    (hbn : IsCoprime b N) (he : c = 2*b-N*a) (ha : 0 < a)
    (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    b*i+c*j ≠ N ∧ N*i+c*j ≠ b ∧ N*i+b*j ≠ c := by
  have p : 0 < N := by omega
  have q : 0 < b := by omega
  have bc : 0 ≤ b*i := mul_nonneg q.le hi
  have nc : 0 ≤ N*i := mul_nonneg p.le hi
  have cj : 0 ≤ c*j := mul_nonneg (by omega) hj
  refine ⟨?_,?_,?_⟩
  · intro h
    by_cases h₁ : 0 < i
    · have := one_multiple h₁ q.le
      rw [mul_comm i] at this
      omega
    by_cases h₂ : 0 < j
    · have := one_multiple h₂ (show 0 ≤ c by omega)
      rw [mul_comm j] at this
      omega
    rw [show i=0 by omega,show j=0 by omega,mul_zero,mul_zero] at h
    omega
  · intro h
    by_cases h₂ : 0 < j
    · have := one_multiple h₂ (show 0 ≤ c by omega)
      rw [mul_comm j] at this
      omega
    rw [show j=0 by omega,mul_zero,add_zero] at h
    obtain ⟨x,y,hxy⟩ := hbn
    have dvd : N ∣ (1 : ℤ) := ⟨x*i+y,by rw [← h] at hxy; linarith only [hxy]⟩
    have := Int.le_of_dvd (show (0 : ℤ) < 1 by decide) dvd
    omega
  · intro h
    have eq : N ∣ (j-2) := by
      apply hbn.symm.dvd_of_dvd_mul_left
      exact ⟨-a-i,by linarith only [he,h]⟩
    obtain ⟨m,hm⟩ := eq
    have hm' : 0 ≤ m := by
      by_contra! h'
      have := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) p.le
      rw [mul_neg_one] at this
      omega
    have hj' : 2 ≤ j := by have := mul_nonneg p.le hm'; omega
    have := mul_le_mul_of_nonneg_left hj' q.le
    linarith only [h,he,this,nc,mul_pos p ha]

theorem generators (hn : 2 < N) (hb : N < b) (ha : 0 < a) (hsl : 2*N*a < b)
    (hab : IsCoprime a b) (hbn : IsCoprime b N)
    (h2 : IsCoprime 2 N) (he : c = 2*b-N*a) : minimal N b c := by
  obtain ⟨hnc,hcb⟩ := coprime_third hab hbn h2 he
  have hc : b < c := by linarith
  exact ⟨by omega,hb,hc,hbn.symm,hnc,hcb,essential hn hb hc hbn he ha⟩

end Threshold
