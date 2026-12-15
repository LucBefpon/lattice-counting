import Reversal.Statement
import Threshold.Block

/-! An exact-level drop forces a short normalized largest generator. -/
namespace Reversal
set_option autoImplicit false
open Finset Threshold

variable {a b c t u x y : ℤ} {k : ℕ}

theorem cop {a b : ℤ} (h : a.gcd b = 1) : IsCoprime a b := by
  refine ⟨a.gcdA b,a.gcdB b,?_⟩
  have ht := Int.gcd_eq_gcd_ab a b
  rw [h] at ht
  simp only [Int.natCast_one] at ht
  linarith

theorem addCoins (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (t : ℤ) {i j l : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l) :
    f a b c t ≤ f a b c (t+a*i+b*j+c*l) := by
  unfold f
  refine card_le_card_of_injOn (fun p : Coins => (p.1+i,p.2.1+j,p.2.2+l)) ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (coin_mem ha hb hc p).mp hp
    rw [mem_coe,coin_mem ha hb hc]
    exact ⟨add_nonneg h₁ hi,add_nonneg h₂ hj,add_nonneg h₃ hl,by simp only; linarith⟩
  · rintro ⟨v,w,z⟩ _ ⟨v',w',z'⟩ _ he
    simpa only [Prod.mk.injEq,add_left_inj] using he

theorem grow (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℤ) :
    f a b c t ≤ f a b c (t+a) := by
  simpa using addCoins ha hb hc t (show (0:ℤ) ≤ 1 by omega) (le_refl 0) (le_refl 0)

theorem growMul (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (t : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    f a b c t ≤ f a b c (t+a*m) := by
  simpa using addCoins ha hb hc t hm (le_refl 0) (le_refl 0)

theorem smallUnique (hc : 0 < c) (hcop : IsCoprime c b)
    (hno : ¬ ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ t = b*c+b*i+c*j)
    {v w v' w' : ℤ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hv' : 0 ≤ v') (hw' : 0 ≤ w')
    (he : b*v+c*w=t) (he' : b*v'+c*w'=t) : v=v' ∧ w=w' := by
  have high (r s : ℤ) (hs : 0 ≤ s) (e : b*r+c*s=t) : r<c := by
    by_contra! bad
    exact hno ⟨r-c,s,by omega,hs,by linarith⟩
  have hv₀ := high v w hw he
  have hv₁ := high v' w' hw' he'
  have hd : c ∣ v-v' := hcop.dvd_of_dvd_mul_left ⟨w'-w,by linarith⟩
  have hvv : v=v' := by
    rcases lt_trichotomy v v' with heq|heq|heq
    · have hd' : c ∣ v'-v := by simpa only [neg_sub] using dvd_neg.mpr hd
      have := Int.le_of_dvd (by omega) hd'
      omega
    · exact heq
    · have := Int.le_of_dvd (by omega) hd
      omega
  subst v'
  exact ⟨rfl,mul_left_cancel₀ hc.ne' (by linarith)⟩

theorem oneMore (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : IsCoprime c b)
    (hno : ¬ ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ t+a = b*c+b*i+c*j) :
    f a b c (t+a) ≤ f a b c t + 1 := by
  let z : Coins := (-1,0,0)
  let dec : Coins → Coins := fun p =>
    if p.1 = 0 then z else (p.1-1,p.2)
  unfold f
  refine le_trans ?_ (card_insert_le z (coins a b c t))
  apply card_le_card_of_injOn dec
  · rintro ⟨i,v,w⟩ hp
    rw [mem_coe,coin_mem ha hb hc] at hp
    rcases hp with ⟨hi,hv,hw,he⟩
    simp only at hi hv hw he
    rw [mem_coe,mem_insert,coin_mem ha hb hc]
    simp only [dec]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨by simp only; omega,hv,hw,by simp only; linarith⟩
  · rintro ⟨i,v,w⟩ hp ⟨i',v',w'⟩ hp' he
    rw [mem_coe,coin_mem ha hb hc] at hp hp'
    obtain ⟨hi,hv,hw,e⟩ := hp
    obtain ⟨hi',hv',hw',e'⟩ := hp'
    simp only [dec,z] at he
    simp only at hi hv hw hi' hv' hw' e e'
    split at he <;> split at he
    · subst i i'
      simp only [mul_zero,zero_add] at e e'
      obtain ⟨rfl,rfl⟩ := smallUnique hc hcop hno hv hw hv' hw' e e'
      rfl
    · simp only [Prod.mk.injEq] at he
      omega
    · simp only [Prod.mk.injEq] at he
      omega
    · simpa only [Prod.mk.injEq,sub_left_inj] using he

theorem forced (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : IsCoprime c b)
    (ht : Last a b c k t) (hu : Last a b c (k+1) u) (hut : u<t) :
    ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ t+a = b*c+b*i+c*j := by
  by_contra hno
  have h₁ := oneMore ha hb hc hcop hno
  have h₂ := grow ha hb hc t
  have h₃ := ht.2 (t+a) (by omega)
  have h₄ := hu.2 (t+a) (by omega)
  have h₅ := ht.1
  omega

theorem reflection (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (h : Pairwise a b c) :
    c ≤ 2*(f a b c (b*c-a) : ℤ)+1 := by
  have hb := lt_of_lt_of_le ha hab
  have hc := lt_of_lt_of_le hb hbc
  let S := coins a b c (b*c-a)
  let L (p : Coins) := p.2.1
  let R (p : Coins) := c-p.2.1
  have hs : Ico 1 c ⊆ S.image L ∪ S.image R := by
    intro z hz
    obtain ⟨hz₀,hz₁⟩ := mem_Ico.mp hz
    obtain ⟨w,hw,hw',m,hm⟩ := residues ha (cop h.2.1).symm (b*c-b*z)
    have hm' : m ≠ 0 := by
      intro he
      rw [he,mul_zero] at hm
      have hd : c ∣ z := (cop h.2.2).symm.dvd_of_dvd_mul_left ⟨b-w,by linarith⟩
      have := Int.le_of_dvd (by omega) hd
      omega
    rcases lt_or_gt_of_ne hm' with hm₀|hm₀
    · apply mem_union.mpr
      right
      refine mem_image.mpr ⟨(-m-1,c-z,b-w),?_,?_⟩
      · rw [show S = coins a b c (b*c-a) from rfl,coin_mem ha hb hc]
        simp only
        exact ⟨by omega,by omega,by omega,by linarith⟩
      · simp [R]
    · apply mem_union.mpr
      left
      refine mem_image.mpr ⟨(m-1,z,w),?_,rfl⟩
      rw [show S = coins a b c (b*c-a) from rfl,coin_mem ha hb hc]
      simp only
      exact ⟨by omega,by omega,hw,by linarith⟩
  have hcard : (Ico 1 c).card ≤ S.card+S.card :=
    le_trans (card_le_card hs)
      (le_trans (card_union_le _ _) (Nat.add_le_add card_image_le card_image_le))
  rw [Int.card_Ico] at hcard
  change c ≤ 2*(S.card : ℤ)+1
  omega

theorem records (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (h : Pairwise a b c)
    (ht : Last a b c k t) (hu : Last a b c (k+1) u) (hut : u<t) :
    b*c-a ≤ t ∧ f a b c (b*c-a) ≤ k := by
  have hb := lt_of_lt_of_le ha hab
  have hc := lt_of_lt_of_le hb hbc
  obtain ⟨i,j,hi,hj,he⟩ := forced ha hb hc (cop h.2.2).symm ht hu hut
  have h₁ := addCoins ha hb hc (b*c-a) (le_refl 0) hi hj
  rw [mul_zero,add_zero,show b*c-a+b*i+c*j=t by linarith,ht.1] at h₁
  exact ⟨by linarith [mul_nonneg hb.le hi,mul_nonneg hc.le hj],h₁⟩

theorem bound (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (h : Pairwise a b c)
    (hd : Drop a b c k) : c ≤ 2*(k : ℤ)+1 := by
  obtain ⟨t,u,ht,hu,hut⟩ := hd
  have hm := (records ha hab hbc h ht hu hut).2
  have hs := reflection ha hab hbc h
  omega

end Reversal
