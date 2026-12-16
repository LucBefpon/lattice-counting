import Four.Basic

/-! A gap determines one omitted coordinate on each of four faces. -/
namespace Four
set_option autoImplicit false

variable {a x y v : Vec} {f : ℤ} {i j k : I}

def W (a : Vec) (f : ℤ) := f + wt a 1

structure Face (a : Vec) (f : ℤ) (k : I) (x : Vec) : Prop where
  amount : wt a x = W a f
  zero : x k = 0
  pos : ∀ j, j ≠ k → 0 < x j

theorem Face.nn (h : Face a f k x) (j : I) : 0 ≤ x j := by
  by_cases e : j=k
  · simp [e,h.zero]
  exact (h.pos j e).le

theorem barrier (hf : ¬ InS a f) (he : wt a x = W a f) (hx : ∀ j, 0 < x j) : False := by
  apply hf
  refine ⟨x-1,fun j => ?_,by simp [he,W]⟩
  have := hx j
  simp only [Pi.sub_apply,Pi.one_apply]
  omega

theorem to_face (hf : ¬ InS a f) (hx : Rep a (f+a k) x) :
    Face a f k (x+1-axis k 1) := by
  refine ⟨by simp [W,hx.2]; ring,by simp [zero_at_gap hf hx],fun j hj => ?_⟩
  have := hx.1 j
  simp [axis_other hj]
  omega

theorem Face.rep (hx : Face a f k x) : Rep a (f+a k) (x-1+axis k 1) := by
  refine ⟨fun j => ?_,by simp [hx.amount,W]⟩
  by_cases e : j=k
  · simp [e,hx.zero]
  have := hx.pos j e
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply,axis_other e]
  omega

structure Setup (a : Vec) (f : ℤ) : Prop where
  pos : ∀ i, 0 < a i
  gap : ¬ InS a f
  many : ∀ k, ∃ x y, Face a f k x ∧ Face a f k y ∧ x ≠ y
  rigid : ∀ {k j x y}, j ≠ k → Face a f k x → Face a f k y → x j = y j → x = y

theorem setup (ha : ∀ i, 0 < a i) (hf : Gap a f) (hp : NoPair a f)
    (h : ¬ ∃ t, f < t ∧ One a t) : Setup a f := by
  refine ⟨ha,hf.1,fun k => ?_,?_⟩
  · obtain ⟨x,hx⟩ := hf.2 k
    have hy : ∃ y, Rep a (f+a k) y ∧ x ≠ y := by
      by_contra! hn
      exact h ⟨_,lt_add_of_pos_right _ (ha k),x,hx,fun y h' => (hn y h').symm⟩
    obtain ⟨y,hy,e⟩ := hy
    exact ⟨_,_,to_face hf.1 hx,to_face hf.1 hy,fun he => e (add_right_cancel (sub_left_inj.mp he))⟩
  · intro k j x y hj hx hy e
    have hxy := hp k j hj _ _ hx.rep hy.rep (by simp [e])
    exact sub_left_inj.mp (add_right_cancel hxy)

variable {c : Critical a}

def Active (c : Critical a) (f : ℤ) (k i : I) : Prop :=
  ∃ x, Face a f k x ∧ c.row i i < x i

theorem Active.ne (h : Active c f k i) : i ≠ k := by
  rintro rfl
  obtain ⟨x,hx,e⟩ := h
  exact (c.pure _).2.1.not_ge (by rw [hx.zero] at e; exact e.le)

theorem active_of_pure (c : Critical a) (hx : Face a f k x) (hy : Face a f k y)
    (hp : Pure a i (x-y)) : Active c f k i := by
  have h := c.min i _ hp
  have hi : i ≠ k := by
    rintro rfl
    have := hp.2.1
    simp [hx.zero,hy.zero] at this
  have := hy.pos i hi
  simp only [Pi.sub_apply] at h
  exact ⟨x,hx,by omega⟩

theorem face_diff (u : Setup a f) (hx : Face a f k x) (hy : Face a f k y) (h : x ≠ y) :
    (∃ i, Pure a i (x-y)) ∨ (∃ i, Pure a i (y-x)) := by
  simpa only [neg_sub] using isolated u.pos (show wt a (x-y) = 0 by simp [hx.amount,hy.amount])
    (sub_ne_zero.mpr h) (show (x-y) k = 0 by simp [hx.zero,hy.zero])

theorem exists_active (u : Setup a f) (c : Critical a) (k : I) : ∃ i, Active c f k i := by
  obtain ⟨x,y,hx,hy,h⟩ := u.many k
  rcases face_diff u hx hy h with ⟨i,hp⟩|⟨i,hp⟩
  · exact ⟨i,active_of_pure c hx hy hp⟩
  · exact ⟨i,active_of_pure c hy hx hp⟩

theorem replace (u : Setup a f) (hx : Face a f k x) (hv : Pure a i v)
    (hi : v i < x i) : Face a f k (x-v) := by
  have hik : i ≠ k := by
    intro e
    have h := hv.2.1
    rw [e,hx.zero] at hi
    rw [e] at h
    omega
  have hwt : wt a (x-v) = W a f := by simp [hx.amount,hv.1]
  have hpos (j : I) (hj : j ≠ k) : 0 < (x-v) j := by
    rw [Pi.sub_apply]
    by_cases e : j=i
    · subst j
      omega
    exact sub_pos.mpr (lt_of_le_of_lt (hv.2.2 j e) (hx.pos j hj))
  refine ⟨hwt,?_,hpos⟩
  have he : 0 ≤ (x-v) k := by simp [hx.zero,hv.2.2 k hik.symm]
  by_contra e
  apply barrier u.gap hwt
  intro j
  by_cases hj : j=k
  · subst j
    omega
  exact hpos j hj

theorem Active.support (h : Active c f k i) (u : Setup a f) (hv : Pure a i v)
    (he : v i = c.row i i) : v k = 0 ∧ ∀ j, j ≠ i → j ≠ k → v j < 0 := by
  obtain ⟨x,hx,hi⟩ := h
  have hy := replace u hx hv (by omega)
  have hz := hy.zero
  simp only [Pi.sub_apply,hx.zero,zero_sub,neg_eq_zero] at hz
  refine ⟨hz,fun j hji hjk => ?_⟩
  have hn := hv.2.2 j hji
  by_contra! hnn
  have heq := u.rigid hjk hx hy (by simp [le_antisymm hn hnn])
  have := congrFun heq i
  have := hv.2.1
  simp only [Pi.sub_apply] at *
  omega

theorem Active.unique (h : Active c f k i) (u : Setup a f) (hv : Pure a i v)
    (he : v i = c.row i i) : v = c.row i := by
  have hik := h.ne
  obtain ⟨x,hx,hi⟩ := h
  have h₁ := replace u hx hv (by omega)
  have h₂ := replace u hx (c.pure i) hi
  exact sub_right_inj.mp (u.rigid hik h₁ h₂ (by simp [he]))

theorem Active.omission (h : Active c f k i) (u : Setup a f) (hj : Active c f j i) : k = j := by
  by_contra e
  have hg := (h.support u (c.pure i) rfl).2 j hj.ne.symm (Ne.symm e)
  exact hg.ne (hj.support u (c.pure i) rfl).1

end Four
