import Reversal.Bound

/-! A small arithmetic formula for the finite checks. -/
namespace Reversal
set_option autoImplicit false
open Finset Threshold

section IntSlice
variable {a b c : ℤ}

theorem zeroBelow (a b c : ℤ) {t : ℤ} (ht : t < 0) : f a b c t = 0 := by
  simp [f,coins,Icc_eq_empty_of_lt ht]

theorem sliceCard (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : IsCoprime a b)
    (t r : ℤ) (hr : 0 ≤ r) (hr' : r<a) (hd : a ∣ t-b*r) :
    ((coins a b c t).filter (fun x => x.2.2 = 0)).card =
      ((a*b+t-b*r)/(a*b)).toNat := by
  let m := (t-b*r)/a
  have he : a*m=t-b*r := Int.mul_ediv_cancel' hd
  let n := (a*b+t-b*r)/(a*b)
  have bound (j : ℤ) : j<n ↔ 0 ≤ m-b*j := by
    have h₁ := Int.le_ediv_iff_mul_le (a := j+1) (b := a*b+t-b*r) (mul_pos ha hb)
    unfold n
    constructor
    · intro hj
      have hw := h₁.mp (by omega)
      have hd' : a*(b*j) ≤ a*m := by linarith only [he,hw]
      have := le_of_mul_le_mul_left hd' ha
      omega
    · intro hj
      have hw := mul_le_mul_of_nonneg_left (show b*j ≤ m by omega) ha.le
      have ht := h₁.mpr (by linarith only [he,hw])
      omega
  have hs : (Ico 0 n).card = n.toNat := by rw [Int.card_Ico,sub_zero]
  change _ = n.toNat
  rw [← hs]
  symm
  refine card_bij (fun j _ => (m-b*j,r+a*j,0)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
    rw [mem_filter,coin_mem ha hb hc]
    simp only
    exact ⟨⟨(bound j).mp hj₁,add_nonneg hr (mul_nonneg ha.le hj₀),le_refl _,by linarith⟩,trivial⟩
  · intro i _ j _ heq
    simp only [Prod.mk.injEq,add_right_inj] at heq
    exact mul_left_cancel₀ ha.ne' heq.2.1
  · rintro ⟨x,y,z⟩ hp
    rw [mem_filter,coin_mem ha hb hc] at hp
    simp only at hp
    obtain ⟨⟨hx,hy,_,heq⟩,rfl⟩ := hp
    rw [mul_zero,add_zero] at heq
    have hj : a ∣ y-r := hcop.dvd_of_dvd_mul_left ⟨m-x,by linarith⟩
    obtain ⟨j,hj⟩ := hj
    have hj₀ : 0 ≤ j := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) ha.le
      rw [mul_neg,mul_one] at this
      omega
    have hm' : m-b*j=x := by
      apply mul_left_cancel₀ ha.ne'
      linarith only [he,heq,congrArg (fun i : ℤ => b*i) hj]
    refine ⟨j,mem_Ico.mpr ⟨hj₀,(bound j).mpr (by omega)⟩,?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨hm',by omega,trivial⟩

theorem nonzeroCard (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℤ) :
    ((coins a b c t).filter (fun x => ¬x.2.2 = 0)).card = f a b c (t-c) := by
  symm
  unfold f
  refine card_bij (fun p _ => (p.1,p.2.1,p.2.2+1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (coin_mem ha hb hc p).mp hp
    rw [mem_filter,coin_mem ha hb hc]
    simp only
    exact ⟨⟨h₁,h₂,by omega,by linarith⟩,by omega⟩
  · rintro ⟨x,y,z⟩ _ ⟨x',y',z'⟩ _ he
    simpa only [Prod.mk.injEq,add_left_inj] using he
  · intro p hp
    rw [mem_filter,coin_mem ha hb hc] at hp
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,hn⟩ := hp
    refine ⟨(p.1,p.2.1,p.2.2-1),?_,?_⟩
    · rw [coin_mem ha hb hc]
      simp only
      exact ⟨h₁,h₂,by omega,by linarith⟩
    · simp only [sub_add_cancel]

end IntSlice

def slice (a b e t : ℕ) := (a*b+t-b*((e*t)%a))/(a*b)

def accumulate (a b c e : ℕ) : ℕ → ℕ → ℕ
  | 0, t => slice a b e t
  | n+1, t => slice a b e t + accumulate a b c e n (t-c)

def reps (a b c e t : ℕ) := accumulate a b c e (t/c) t

variable {a b c e t : ℕ}

theorem sliceStep (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (he : b*e%a=1) (t : ℕ) :
    f a b c t = slice a b e t + f a b c ((t:ℤ)-c) := by
  have ha' : 0 < (a:ℤ) := by omega
  have hb' : 0 < (b:ℤ) := by omega
  have hc' : 0 < (c:ℤ) := by omega
  have hmul : (b:ℤ)*e%a=1 := by rw [← Int.natCast_mul,← Int.natCast_emod,he]; rfl
  have hcong := Int.emod_add_mul_ediv ((b:ℤ)*e) a
  rw [hmul] at hcong
  have hcop : IsCoprime (a:ℤ) b := ⟨-((b:ℤ)*e/a),e,by linarith⟩
  let r := (e*t)%a
  have hr : r<a := Nat.mod_lt _ (by omega)
  have hd : (a:ℤ) ∣ (t:ℤ)-b*r := by
    have h₁ : (b:ℤ)*e ≡ 1 [ZMOD a] := by
      change (b:ℤ)*e % a = (1:ℤ) % a
      rw [hmul,Int.emod_eq_of_lt (by omega) (by omega)]
    have h₂ : (r:ℤ) ≡ (e:ℤ)*t [ZMOD a] := by
      unfold r
      rw [Int.natCast_emod,Int.natCast_mul]
      exact Int.emod_emod _ _
    apply Int.modEq_iff_dvd.mp
    apply (h₂.mul_left b).trans
    simpa only [mul_assoc,one_mul] using h₁.mul_right (t:ℤ)
  have hn : b*r ≤ a*b+t := by
    have h := Nat.mul_le_mul_left b hr.le
    rw [mul_comm b a] at h
    omega
  have hs := sliceCard ha' hb' hc' hcop t r (by omega) (by omega) hd
  have hsl : (((a:ℤ)*b+t-b*r)/(a*b)).toNat = slice a b e t := by
    unfold slice
    change _ = (a*b+t-b*r)/(a*b)
    have hcast := Int.natCast_ediv (a*b+t-b*r) (a*b)
    rw [Int.natCast_sub hn,Int.natCast_add,Int.natCast_mul,Int.natCast_mul] at hcast
    rw [← hcast]
    exact Int.toNat_natCast _
  rw [hsl] at hs
  have h := card_filter_add_card_filter_not (s := coins a b c t) (fun x => x.2.2 = 0)
  rw [hs,nonzeroCard ha' hb' hc'] at h
  exact h.symm

theorem accumulateCorrect (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (he : b*e%a=1)
    (n t : ℕ) (hn : t/c=n) : f a b c t = accumulate a b c e n t := by
  induction n generalizing t with
  | zero =>
    have ht : t<c := (Nat.div_lt_iff_lt_mul hc).mp (by omega : t/c<1) |>.trans_le (by simp)
    rw [sliceStep ha hb hc he,zeroBelow _ _ _ (by omega),Nat.add_zero,accumulate]
  | succ n ih =>
    have ht : c ≤ t := by
      have := (Nat.le_div_iff_mul_le hc).mp (show 1 ≤ t/c by omega)
      omega
    have hn' : (t-c)/c=n := by
      have hh := Nat.add_mul_div_left (t-c) 1 hc
      rw [mul_one,Nat.sub_add_cancel ht,hn] at hh
      omega
    rw [sliceStep ha hb hc he,← Int.natCast_sub ht,ih _ hn',accumulate]

theorem repsCorrect (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (he : b*e%a=1) (t : ℕ) :
    f a b c t = reps a b c e t := accumulateCorrect ha hb hc he _ _ rfl

end Reversal
