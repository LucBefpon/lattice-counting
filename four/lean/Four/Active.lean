import Four.Unique

/-! A reversal forces a critical relation supported on a pair. -/
namespace Four
set_option autoImplicit false
variable {a x y v : Vec} {f : ℤ} {i j k l : I} {c : Critical a}

structure Bad (a : Vec) (f : ℤ) : Prop where
  pos : ∀ i, 0 < a i
  gap : Gap a f
  none : ¬ ∃ t, f < t ∧ One a t

theorem Bad.many (u : Bad a f) (k : I) :
    ∃ x y, Face a f k x ∧ Face a f k y ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := u.gap.2 k
  have hy : ∃ y, Rep a (f+a k) y ∧ x ≠ y := by
    by_contra! hn
    exact u.none ⟨_,lt_add_of_pos_right _ (u.pos k),x,hx,fun y h' => (hn y h').symm⟩
  obtain ⟨y,hy,e⟩ := hy
  exact ⟨_,_,to_face u.gap.1 hx,to_face u.gap.1 hy,
    fun he => e (add_right_cancel (sub_left_inj.mp he))⟩

theorem Bad.covered (u : Bad a f) (c : Critical a) (k : I) : ∃ i, Active c f k i := by
  obtain ⟨x,y,hx,hy,h⟩ := u.many k
  have hd : (∃ i, Pure a i (x-y)) ∨ (∃ i, Pure a i (y-x)) := by
    simpa only [neg_sub] using isolated u.pos (show wt a (x-y) = 0 by simp [hx.amount,hy.amount])
      (sub_ne_zero.mpr h) (show (x-y) k = 0 by simp [hx.zero,hy.zero])
  rcases hd with ⟨i,hp⟩|⟨i,hp⟩
  · exact ⟨i,active_of_pure c hx hy hp⟩
  · exact ⟨i,active_of_pure c hy hx hp⟩

theorem Bad.doubled (u : Bad a f) (c : Critical a) :
    ∃ k i j, i ≠ j ∧ Active c f k i ∧ Active c f k j := by
  have hn : ¬ NoPair a f := fun h => u.none (local_result a f u.pos u.gap h)
  unfold NoPair at hn
  push Not at hn
  obtain ⟨k,l,lk,x,y,hx,hy,hl,ne⟩ := hn
  let X := x + 1 - axis k 1
  let Y := y + 1 - axis k 1
  have hX : Face a f k X := to_face u.gap.1 hx
  have hY : Face a f k Y := to_face u.gap.1 hy
  have hne : X ≠ Y := fun e => ne (add_right_cancel (sub_left_inj.mp e))
  have ek : (X-Y) k = 0 := by simp [hX.zero,hY.zero]
  have el : (X-Y) l = 0 := by simp [X,Y,hl]
  have e : wt a (X-Y) = 0 := by simp [hX.amount,hY.amount]
  have e' : wt a (Y-X) = 0 := by simp [hX.amount,hY.amount]
  obtain ⟨i,hi⟩ := some_pos u.pos e (sub_ne_zero.mpr hne)
  obtain ⟨j,hj⟩ := some_pos u.pos e' (sub_ne_zero.mpr (Ne.symm hne))
  have hj' : (X-Y) j < 0 := sub_neg.mpr (sub_pos.mp hj)
  have ij := opp hi hj'
  have ik : i ≠ k := fun g => hi.ne' ((congrArg (X-Y) g).trans ek)
  have il : i ≠ l := fun g => hi.ne' ((congrArg (X-Y) g).trans el)
  have jk : j ≠ k := fun g => hj'.ne ((congrArg (X-Y) g).trans ek)
  have jl : j ≠ l := fun g => hj'.ne ((congrArg (X-Y) g).trans el)
  have all := cover i j l k ij il ik jl jk lk
  refine ⟨k,i,j,ij,active_of_pure c hX hY ⟨e,hi,?_⟩,active_of_pure c hY hX ⟨e',hj,?_⟩⟩
  · intro t ht
    rcases all t with g|g|g|g <;> subst t
    · exact (ht rfl).elim
    · exact hj'.le
    · exact el.le
    · exact ek.le
  · intro t ht
    rw [← neg_sub,Pi.neg_apply,neg_nonpos]
    rcases all t with g|g|g|g <;> subst t
    · exact hi.le
    · exact (ht rfl).elim
    · exact el.ge
    · exact ek.ge

theorem Bad.reused (u : Bad a f) (c : Critical a) :
    ∃ i k l, k ≠ l ∧ Active c f k i ∧ Active c f l i := by
  choose g act using u.covered c
  by_contra! hn
  have only {i k l} (hk : Active c f k i) (hl : Active c f l i) : k = l := by
    by_contra e
    exact hn i k l e hk hl
  have inj : Function.Injective g := by
    intro k l e
    have h := act k
    rw [e] at h
    exact only h (act l)
  have he {i k} (h : Active c f k i) : g k = i := by
    obtain ⟨l,hl⟩ := Finite.surjective_of_injective inj i
    have h' := act l
    rw [hl] at h'
    rw [only h h',hl]
  obtain ⟨k,i,j,ij,hi,hj⟩ := u.doubled c
  exact ij ((he hi).symm.trans (he hj))

theorem step_on_face (hf : ¬ InS a f) (hx : Face a f k x) (hv : Pure a i v)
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
  apply barrier hf hwt
  intro j
  by_cases hj : j=k
  · subst j
    omega
  exact hpos j hj

theorem Active.vanish (h : Active c f k i) (hf : ¬ InS a f) : c.row i k = 0 := by
  obtain ⟨x,hx,hi⟩ := h
  have he := (step_on_face hf hx (c.pure i) hi).zero
  simpa [hx.zero] using he

structure Slots (i j k l : I) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

namespace Slots
theorem all (s : Slots i j k l) : ∀ t, t=i ∨ t=j ∨ t=k ∨ t=l := cover i j k l s.ij s.ik s.il s.jk s.jl s.kl
theorem rev (s : Slots i j k l) : Slots j i k l :=
  ⟨s.ij.symm,s.jk,s.jl,s.ik,s.il,s.kl⟩
theorem flip (s : Slots i j k l) : Slots i j l k :=
  ⟨s.ij,s.il,s.ik,s.jl,s.jk,s.kl.symm⟩
theorem swap (s : Slots i j k l) : Slots k l i j :=
  ⟨s.kl,s.ik.symm,s.jk.symm,s.il.symm,s.jl.symm,s.ij⟩
theorem sum (s : Slots i j k l) (a v : Vec) :
    wt a v = a i * v i + (a j * v j + (a k * v k + a l * v l)) :=
  fourSum i j k l s.ij s.ik s.il s.jk s.jl s.kl _
end Slots

structure Linked (c : Critical a) (f : ℤ) (i j k l : I) : Prop extends Slots i j k l where
  left : Active c f k i
  right : Active c f l i

theorem Bad.linked (u : Bad a f) (c : Critical a) : ∃ i j k l, Linked c f i j k l := by
  obtain ⟨i,k,l,kl,hk,hl⟩ := u.reused c
  obtain ⟨x,y,xk,xl,yk,yl,xy⟩ := others k l kl
  rcases cover k l x y kl xk.symm yk.symm xl.symm yl.symm xy i with g|g|g|g
  · exact (hk.ne g).elim
  · exact (hl.ne g).elim
  · subst i
    exact ⟨x,y,k,l,⟨⟨xy,xk,xl,yk,yl,kl⟩,hk,hl⟩⟩
  · subst i
    exact ⟨y,x,k,l,⟨⟨xy.symm,yk,yl,xk,xl,kl⟩,hk,hl⟩⟩

end Four
