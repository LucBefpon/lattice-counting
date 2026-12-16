import Four.Crossing

/-! Pairwise coprimality rules out the obstruction. The last unique amount exists. -/
namespace Four
set_option autoImplicit false
variable {a x y : Vec} {f t r : ℤ} {i j : I}

theorem axis_nn (i : I) (hr : 0 ≤ r) (j : I) : 0 ≤ axis i r j := by
  by_cases e : j=i
  · rw [e,axis_self]; exact hr
  rw [axis_other e]

theorem zero_unique (ha : ∀ i, 0 < a i) : One a 0 := by
  refine ⟨0,⟨fun _ => le_refl 0,wt_zero a⟩,fun y hy => ?_⟩
  by_contra h
  obtain ⟨i,hi⟩ := some_pos ha hy.2 h
  exact (wt_pos ha hy.1 hi).ne' hy.2

theorem Bad.large (u : Bad a f) (i : I) : 1 < a i := by
  by_contra! h
  have h' : a i = 1 := le_antisymm h (by have := u.pos i; omega)
  have hf : 0 ≤ f := le_of_not_gt (fun hn => u.none ⟨_,hn,zero_unique u.pos⟩)
  exact u.gap.1 ⟨_,axis_nn i hf,by rw [wt_axis,h',one_mul]⟩

theorem some_unique (ha : ∀ i, 0 < a i) (hf : Gap a f)
    (hc : ∀ i j, i ≠ j → IsCoprime (a i) (a j)) : ∃ t, f < t ∧ One a t := by
  by_contra h
  have u : Bad a f := ⟨ha,hf,h⟩
  obtain ⟨c⟩ := critical_exists ha
  obtain ⟨i,j,k,l,d⟩ := u.linked c
  let p : Pair (a i) (a j) :=
    ⟨1,a i,a j,by decide,ha i,ha j,(one_mul _).symm,(one_mul _).symm,hc i j d.ij⟩
  let q : Pair (a k) (a l) :=
    ⟨1,a k,a l,by decide,ha k,ha l,(one_mul _).symm,(one_mul _).symm,hc k l d.kl⟩
  obtain ⟨r,s,hr,hs,e⟩ := d.member u p q
  change a k*r+a l*s=1 at e
  have h₁ := mul_nonneg (ha k).le hr
  have h₂ := mul_nonneg (ha l).le hs
  rcases hr.eq_or_lt with g|g
  · rw [← g,mul_zero,zero_add] at e
    exact (u.large l).not_ge (Int.le_of_dvd (by decide) ⟨s,e.symm⟩)
  · have h₃ := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ r by omega) (ha k).le
    rw [mul_one] at h₃
    have := u.large k
    omega

theorem unique_bound (ha : ∀ i, 0 < a i) (hf : ∀ t, f < t → InS a t)
    (ht : One a t) : t ≤ f + a 0 * a 1 := by
  by_contra! bad
  obtain ⟨x,hx⟩ := hf (t - a 0*a 1) (by omega)
  have left : Rep a t (x + axis 0 (a 1)) :=
    ⟨fun i => add_nonneg (hx.1 i) (axis_nn 0 (ha 1).le i),by simp [hx.2]⟩
  have right : Rep a t (x + axis 1 (a 0)) :=
    ⟨fun i => add_nonneg (hx.1 i) (axis_nn 1 (ha 0).le i),by simp [hx.2,mul_comm (a 1)]⟩
  have e := congrFun (add_left_cancel (ExistsUnique.unique ht left right)) 0
  simp only [axis_self,axis_other (show (0:I) ≠ 1 by decide)] at e
  exact (ha 1).ne' e

theorem pairwise_result (a : Vec) (f : ℤ) (ha : ∀ i, 0 < a i)
    (hc : ∀ i j, i ≠ j → IsCoprime (a i) (a j))
    (hgap : ¬ InS a f) (hf : ∀ t, f < t → InS a t) :
    ∃ g, f < g ∧ One a g ∧ ∀ t, g < t → ¬ One a t := by
  have h := some_unique ha ⟨hgap,fun i => hf _ (lt_add_of_pos_right _ (ha i))⟩ hc
  obtain ⟨g,⟨hg,hu⟩,hm⟩ := least (fun t => f < t ∧ One a t)
    (fun t => f+a 0*a 1-t) h (fun _ h => sub_nonneg.mpr (unique_bound ha hf h.2))
  refine ⟨g,hg,hu,fun t ht hs => ?_⟩
  have := hm t ⟨hg.trans ht,hs⟩
  omega

theorem solution : statement := ⟨local_result,pairwise_result⟩

end Four
