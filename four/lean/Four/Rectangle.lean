import Four.Link

/-! Congruences below the critical powers form a single ray. -/
namespace Four
set_option autoImplicit false
variable {a x : Vec} {f r s X Y U V : ℤ} {i j k l : I} {c : Critical a}
variable {p : Pair (a i) (a j)}

theorem Slots.forbidden (d : Slots i j k l) (u : Bad a f)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 < r ∨ 0 < s) (hm : r < c.row k k) :
    ¬ Two (a i) (a j) (a k*r - a l*s) := by
  rintro ⟨b,e,hb,he,eq⟩
  have hr' : 0 < r := by
    rcases hn with h|h
    · exact h
    by_contra! g
    have h0 : r=0 := by omega
    rw [h0,mul_zero] at eq
    have := add_nonneg (mul_nonneg (u.pos i).le hb) (mul_nonneg (u.pos j).le he)
    have := mul_pos (u.pos l) h
    omega
  let z := axis k r - axis l s - axis i b - axis j e
  have hz : z k = r := by simp [z,axis_other d.kl,axis_other d.ik.symm,axis_other d.jk.symm]
  have hp : Pure a k z := by
    refine ⟨by simp only [z,wt_sub,wt_axis]; linarith, by rw [hz]; exact hr', ?_⟩
    intro t ht
    rcases d.all t with ht'|ht'|ht'|ht' <;> subst t
    · simp [z,axis_other d.ik,axis_other d.il,axis_other d.ij,hb]
    · simp [z,axis_other d.jk,axis_other d.jl,axis_other d.ij.symm,he]
    · exact (ht rfl).elim
    · simp [z,axis_other d.kl.symm,axis_other d.il.symm,axis_other d.jl.symm,hs]
  exact hm.not_ge ((c.min _ _ hp).trans_eq hz)

theorem EndPts.guard (h : EndPts a f i j k l p X) (d : Slots i j k l) (u : Bad a f)
    (hs : 0 < s) (hu : 0 < U) (hv : V < p.A)
    (he : a k*r - a l*s = a i*U - a j*V) : X ≤ r := by
  by_contra! bad
  obtain ⟨w,hw,eq,hj⟩ := h.second
  let z := w - axis k r - axis j V + axis l s + axis i U
  apply barrier u.gap.1 (x := z) (by simp only [z,wt_sub,wt_add,wt_axis,hw.amount]; linarith)
  intro t
  rcases d.all t with ht|ht|ht|ht <;> subst t
  · simpa [z,axis_other d.ik,axis_other d.ij,axis_other d.il] using
      add_pos (hw.pos i d.il) hu
  · simp only [z,Pi.sub_apply,Pi.add_apply,axis_other d.jk,axis_other d.jl,
      axis_other d.ij.symm,axis_self]
    omega
  · simp only [z,Pi.sub_apply,Pi.add_apply,axis_other d.kl,axis_other d.ik.symm,
      axis_other d.jk.symm,axis_self]
    omega
  · simp [z,axis_other d.kl.symm,axis_other d.jl.symm,axis_other d.il.symm,hw.zero,hs]

theorem EndPts.diff (h : EndPts a f i j k l p X) (g : EndPts a f i j l k p Y) :
    p.g ∣ a k*X - a l*Y := by
  rw [show a k*X-a l*Y = (W a f-a l*Y)-(W a f-a k*X) by ring]
  exact dvd_sub g.mod h.mod

theorem rectangle (h : EndPts a f i j k l p X) (g : EndPts a f i j l k p Y)
    (d : Slots i j k l) (u : Bad a f) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hn : 0 < r ∨ 0 < s) (hm : r < c.row k k) (hm' : s < c.row l l)
    (hd : p.g ∣ a k*r-a l*s) : X ≤ r ∧ Y ≤ s := by
  have hp := d.forbidden u hr hs hn hm
  have hq := d.flip.forbidden u hs hr hn.symm hm'
  obtain ⟨b,e,hb,hb',he,he',eq⟩ := p.mixed hd hp (by simpa only [neg_sub] using hq)
  have left (hs' : 0 < s) := h.guard d u hs' hb he' eq
  have right (hr' : 0 < r) := g.rev.guard (r := s) d.rev.flip u hr' he
    (show b < p.rev.A from hb') (by linarith)
  have := h.pos
  have := g.pos
  rcases hn with hr'|hs'
  · have := right hr'
    exact ⟨left (by omega),this⟩
  · have := left hs'
    exact ⟨this,right (by omega)⟩

theorem ray (h : EndPts a f i j k l p X) (g : EndPts a f i j l k p Y)
    (d : Slots i j k l) (u : Bad a f) (hX : X ≤ r) (hY : Y ≤ s)
    (hm : r ≤ c.row k k) (hn : s ≤ c.row l l)
    (hd : p.g ∣ a k*r-a l*s) : ∃ t : ℤ, 0 < t ∧ r=X*t ∧ s=Y*t := by
  by_contra bad
  let counter (q : ℤ × ℤ) : Prop :=
    X ≤ q.1 ∧ Y ≤ q.2 ∧ q.1 ≤ c.row k k ∧ q.2 ≤ c.row l l ∧
      p.g ∣ a k*q.1-a l*q.2 ∧ ¬ ∃ t : ℤ, 0 < t ∧ q.1=X*t ∧ q.2=Y*t
  obtain ⟨⟨R,S⟩,⟨hx,hy,h₁,h₂,hd',hbad⟩,minimal⟩ :=
    least counter Prod.fst ⟨(r,s),hX,hY,hm,hn,hd,bad⟩ (fun _ hc => h.pos.le.trans hc.1)
  simp only at hx hy h₁ h₂ hd' hbad
  have nonzero : 0 < R-X ∨ 0 < S-Y := by
    by_contra! hh
    exact hbad ⟨1,by decide,by rw [mul_one]; omega,by rw [mul_one]; omega⟩
  have hx' := h.pos
  have hy' := g.pos
  have hdiv : p.g ∣ a k*(R-X)-a l*(S-Y) := by
    rw [show a k*(R-X)-a l*(S-Y) = (a k*R-a l*S)-(a k*X-a l*Y) by ring]
    exact dvd_sub hd' (h.diff g)
  have hm' : R-X < c.row k k := by omega
  have hn' : S-Y < c.row l l := by omega
  obtain ⟨h₃,h₄⟩ := rectangle h g d u (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    nonzero hm' hn' hdiv
  have hc : counter (R-X,S-Y) := by
    refine ⟨h₃,h₄,hm'.le,hn'.le,hdiv,?_⟩
    rintro ⟨t,ht,et,et'⟩
    simp only at et et'
    exact hbad ⟨t+1,by omega,by linarith,by linarith⟩
  exact (sub_lt_self R hx').not_ge (minimal _ hc)

end Four
