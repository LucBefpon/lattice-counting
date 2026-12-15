import Reversal.Bound

/-! Divide a common divisor of a pair of coins, preserving exact-level drops. -/
namespace Reversal
set_option autoImplicit false
open Finset Threshold

variable {a b c d t r : ℤ} {k : ℕ}

theorem splitCount (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : IsCoprime a d) (hr : 0 ≤ r) (hrd : r < d) (t : ℤ) :
    f a b c t = f a (d*b) (d*c) (a*r+d*t) := by
  unfold f
  refine card_bij (fun p _ => (r+d*p.1,p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hx,hy,hz,he⟩ := (coin_mem ha hb hc p).mp hp
    rw [coin_mem ha (mul_pos hd hb) (mul_pos hd hc)]
    exact ⟨add_nonneg hr (mul_nonneg hd.le hx),hy,hz,
           by simp only; linarith only [congrArg (fun i : ℤ => d*i) he]⟩
  · rintro ⟨x,p⟩ _ ⟨y,q⟩ _ he
    simp only [Prod.mk.injEq,add_right_inj] at he
    exact Prod.ext (mul_left_cancel₀ hd.ne' he.1) he.2
  · rintro ⟨x,y,z⟩ hp
    rw [coin_mem ha (mul_pos hd hb) (mul_pos hd hc)] at hp
    simp only at hp
    obtain ⟨hx,hy,hz,he⟩ := hp
    have hv : d ∣ x-r := hcop.symm.dvd_of_dvd_mul_left ⟨t-b*y-c*z,by linarith⟩
    obtain ⟨v,hv⟩ := hv
    have hv₀ : 0 ≤ v := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) hd.le
      rw [mul_neg,mul_one] at this
      omega
    refine ⟨(v,y,z),?_,?_⟩
    · rw [coin_mem ha hb hc]
      refine ⟨hv₀,hy,hz,mul_left_cancel₀ hd.ne' ?_⟩
      simp only
      linarith only [he,congrArg (fun i : ℤ => a*i) hv]
    · simp only [Prod.mk.injEq]
      exact ⟨by omega,trivial⟩

theorem downLast (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : IsCoprime a d) (ht : Last a (d*b) (d*c) k t) :
    ∃ m : ℤ, Last a b c k m ∧ t = a*(d-1)+d*m := by
  obtain ⟨u,hu,hu',m,hm⟩ := residues hd hcop t
  have hmt : f a b c m = k := by
    rw [splitCount ha hb hc hd hcop hu hu',show a*u+d*m=t by omega,ht.1]
  have high (n : ℤ) (hn : f a b c n = k) : a*(d-1)+d*n ≤ t := by
    by_contra! h
    exact (ht.2 _ h) ((splitCount ha hb hc hd hcop (show 0 ≤ d-1 by omega)
      (by omega) n).symm.trans hn)
  have h₁ := high m hmt
  have h₂ := mul_le_mul_of_nonneg_left (show u ≤ d-1 by omega) ha.le
  refine ⟨m,⟨hmt,?_⟩,by omega⟩
  intro n hn he
  have := high _ he
  have := mul_lt_mul_of_pos_left hn hd
  omega

theorem downDrop (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : IsCoprime a d) (h : Drop a (d*b) (d*c) k) : Drop a b c k := by
  obtain ⟨t,u,ht,hu,hut⟩ := h
  obtain ⟨t',ht',et⟩ := downLast ha hb hc hd hcop ht
  obtain ⟨u',hu',eu⟩ := downLast ha hb hc hd hcop hu
  refine ⟨t',u',ht',hu',?_⟩
  exact lt_of_mul_lt_mul_left (show d*u'<d*t' by omega) hd.le

structure Good (a b c : ℤ) (k : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  prim : Primitive a b c
  drop : Drop a b c k

theorem equalDrop {x y z : ℤ} (he : ∀ t, f a b c t = f x y z t)
    (h : Drop a b c k) : Drop x y z k := by
  simpa only [Drop,Last,he] using h

theorem Good.rotate (h : Good a b c k) : Good b c a k := by
  refine ⟨h.hb,h.hc,h.ha,?_,equalDrop ?_ h.drop⟩
  · obtain ⟨x,y,z,e⟩ := h.prim
    exact ⟨y,z,x,by linarith⟩
  · intro t
    unfold f
    refine card_bij (fun p _ => (p.2.1,p.2.2,p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (coin_mem h.ha h.hb h.hc p).mp hp
      exact (coin_mem h.hb h.hc h.ha _).mpr ⟨h₂,h₃,h₁,by simp only; linarith⟩
    · rintro ⟨x,y,z⟩ _ ⟨x',y',z'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.2.2,he.1,he.2.1⟩
    · intro p hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (coin_mem h.hb h.hc h.ha p).mp hp
      exact ⟨(p.2.2,p.1,p.2.1),(coin_mem h.ha h.hb h.hc _).mpr
         ⟨h₃,h₁,h₂,by simp only; linarith⟩,rfl⟩

theorem Good.flip (h : Good a b c k) : Good b a c k := by
  refine ⟨h.hb,h.ha,h.hc,?_,equalDrop ?_ h.drop⟩
  · obtain ⟨x,y,z,e⟩ := h.prim
    exact ⟨y,x,z,by linarith⟩
  · intro t
    unfold f
    refine card_bij (fun p _ => (p.2.1,p.1,p.2.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (coin_mem h.ha h.hb h.hc p).mp hp
      exact (coin_mem h.hb h.ha h.hc _).mpr ⟨h₂,h₁,h₃,by simp only; linarith⟩
    · rintro ⟨x,y,z⟩ _ ⟨x',y',z'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.2.1,he.1,he.2.2⟩
    · intro p hp
      obtain ⟨h₁,h₂,h₃,h₄⟩ := (coin_mem h.hb h.ha h.hc p).mp hp
      exact ⟨(p.2.1,p.1,p.2.2),(coin_mem h.ha h.hb h.hc _).mpr
         ⟨h₂,h₁,h₃,by simp only; linarith⟩,rfl⟩

theorem Good.ordered (h : Good a b c k) :
    ∃ x y z : ℤ, Good x y z k ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = a+b+c := by
  rcases le_total a b with h₁|h₁
  · rcases le_total b c with h₂|h₂
    · exact ⟨a,b,c,h,h₁,h₂,rfl⟩
    · rcases le_total a c with h₃|h₃
      · exact ⟨a,c,b,h.flip.rotate,h₃,h₂,by omega⟩
      · exact ⟨c,a,b,h.rotate.rotate,h₃,h₁,by omega⟩
  · rcases le_total a c with h₂|h₂
    · exact ⟨b,a,c,h.flip,h₁,h₂,by omega⟩
    · rcases le_total b c with h₃|h₃
      · exact ⟨b,c,a,h.rotate,h₃,h₂,by omega⟩
      · exact ⟨c,b,a,h.rotate.flip,h₃,h₁,by omega⟩

theorem Good.minimal (h : Good a b c k)
    (hmin : ∀ x y z : ℤ, Good x y z k → a+b+c ≤ x+y+z) :
    b.gcd c = 1 := by
  let d : ℤ := b.gcd c
  have hd : 0 < d := by
    have := Int.gcd_pos_of_ne_zero_left c h.hb.ne'
    unfold d
    omega
  have hv : d ∣ b := Int.gcd_dvd_left b c
  have hw : d ∣ c := Int.gcd_dvd_right b c
  obtain ⟨v,hv⟩ := hv
  obtain ⟨w,hw⟩ := hw
  have hv₀ := (mul_pos_iff_of_pos_left hd).mp (show 0 < d*v by rw [← hv]; exact h.hb)
  have hw₀ := (mul_pos_iff_of_pos_left hd).mp (show 0 < d*w by rw [← hw]; exact h.hc)
  obtain ⟨x,y,z,he⟩ := h.prim
  rw [hv,hw] at he
  have hcop : IsCoprime a d := ⟨x,y*v+z*w,by linarith⟩
  have hr := h.drop
  rw [hv,hw] at hr
  have h' := downDrop h.ha hv₀ hw₀ hd hcop hr
  have h'' := hmin a v w ⟨h.ha,hv₀,hw₀,⟨x,y*d,z*d,by linarith⟩,h'⟩
  by_contra hbad
  have hd' : 1 < d := by unfold d; omega
  have hv' := mul_lt_mul_of_pos_right hd' hv₀
  have hw' := mul_lt_mul_of_pos_right hd' hw₀
  rw [one_mul] at hv' hw'
  omega

theorem Good.aboveOne (h : Good a b c k) : 1 < a := by
  by_contra! hw
  have ha := h.ha
  have ea : a=1 := by omega
  subst a
  obtain ⟨t,u,ht,hu,hut⟩ := h.drop
  have hle := growMul h.ha h.hb h.hc u (show 0 ≤ t-u by omega)
  rw [one_mul,show u+(t-u)=t by omega,hu.1,ht.1] at hle
  omega

theorem normalized (h : Good a b c k) :
    ∃ x y z : ℤ, 1 < x ∧ x < y ∧ y < z ∧ Pairwise x y z ∧ Drop x y z k := by
  classical
  let P (n : ℕ) := ∃ x y z : ℤ, Good x y z k ∧ (x+y+z).toNat=n
  have hP : ∃ n, P n := ⟨_,a,b,c,h,rfl⟩
  obtain ⟨i,j,l,hi,hij⟩ := Nat.find_spec hP
  obtain ⟨x,y,z,hx,hxy,hyz,he⟩ := hi.ordered
  have hmin (r s t : ℤ) (hr : Good r s t k) : x+y+z ≤ r+s+t := by
    have h₁ := Nat.find_min' hP (m := (r+s+t).toNat) ⟨r,s,t,hr,rfl⟩
    have := hr.ha
    have := hr.hb
    have := hr.hc
    omega
  have h₁ := hx.minimal hmin
  have h₂ := hx.rotate.minimal (fun r s t hr => by linarith only [hmin r s t hr])
  have h₃ := hx.rotate.rotate.minimal (fun r s t hr => by linarith only [hmin r s t hr])
  have h₄ := hx.aboveOne
  rw [Int.gcd_comm] at h₂
  refine ⟨x,y,z,h₄,?_,?_,⟨h₃,h₂,h₁⟩,hx.drop⟩
  · by_contra! hnot
    rw [show y=x by omega,Int.gcd_self] at h₃
    omega
  · by_contra! hnot
    rw [show z=y by omega,Int.gcd_self] at h₁
    omega

end Reversal
