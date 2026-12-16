import Four.Columns

/-! The critical rows add up to zero in every column. -/
namespace Four.Diagram
set_option autoImplicit false
variable {a : Vec} {f : ℤ} {i j s t u v : I}
variable (d : Diagram a f)

/-- A positive sum in the omitted column forces a small diagonal on the low face. -/
theorem squeeze (he : 0 < d.E (d.p i)) : d.L i i ≤ -d.E i := by
  by_contra! bad
  apply barrier d.u.gap (x := d.L i + d.E) (by simp [(d.low i).amount,d.err_wt])
  intro s
  rw [Pi.add_apply]
  by_cases h : s=i
  · subst s
    omega
  by_cases h' : s=d.p i
  · subst s
    simpa [(d.low i).zero] using he
  have := d.err_gt (show d.Uses i s from ⟨h,h'⟩)
  have := d.stepAt i s
  have := (d.high i).pos s h'
  omega

/-- If s precedes i but does not follow it, these positions lie in a four-cycle. -/
theorem no_triangle (h : d.Uses i s) (e : d.p s = i) : d.p (d.p i) ≠ s := by
  intro bad
  obtain ⟨r,t,ri,rk,ti,tk,rt⟩ := others i (d.p i) (d.der i)
  have lose (x : I) (xi : x ≠ i) (xk : x ≠ d.p i) (xs : x ≠ s) : False := by
    rcases cover i (d.p i) s x (d.der i) h.1.symm xi.symm h.2.symm xk.symm xs.symm (d.p x) with
      hx|hx|hx|hx
    · exact xs (d.p.injective (hx.trans e.symm))
    · exact xi (d.p.injective hx)
    · exact xk (d.p.injective (hx.trans bad.symm))
    · exact d.der x hx.symm
  by_cases hr : r=s
  · exact lose t ti tk (by rw [← hr]; exact rt.symm)
  exact lose r ri rk hr

/-- A backward substitution at the next position would fill the omitted coordinate. -/
theorem predecessor (h : d.Uses i s) (e : d.p s = i) :
    d.Uses (d.p i) i ∧ d.H i s < d.L (d.p i) s := by
  have hn : i ≠ d.p (d.p i) := fun g => h.2 (d.p.injective (e.trans g))
  have hi : d.Uses (d.p i) i := ⟨d.der i,hn⟩
  have hs := d.no_triangle h e
  refine ⟨hi,?_⟩
  by_contra! bad
  apply barrier d.u.gap (x := d.H i + d.row (d.p i))
    (by simp [(d.high i).amount,d.amt])
  intro j
  rw [Pi.add_apply]
  rcases cover i (d.p i) s (d.p (d.p i)) (d.der i) h.1.symm hn h.2.symm (d.der (d.p i))
      hs.symm j with g|g|g|g <;> subst j
  · have := d.high_diag i
    have := d.small hi
    omega
  · simpa [(d.high i).zero] using d.diag (d.p i)
  · have := (d.high (d.p i)).pos s hs.symm
    have := d.stepAt (d.p i) s
    omega
  · simpa [d.missing] using (d.high i).pos (d.p (d.p i)) (d.der (d.p i)).symm

/-- When the row at s uses i, its low diagonal dominates the residual there. -/
theorem incoming (h : d.Uses i s) (hs : d.Uses s i) (small : d.L i i ≤ -d.E i) :
    d.H i s < d.L s s := by
  by_contra! bad
  let z := d.L s - d.H i
  have hk : d.p i ≠ d.p s := d.p.injective.ne h.1.symm
  have zi : z i < 0 := sub_neg.mpr (lt_of_le_of_lt (d.low_le s i) (d.high_diag i))
  have zk : z (d.p i) = d.L s (d.p i) := by simp [z,(d.high i).zero]
  have hz : Pure a (d.p i) z := by
    refine ⟨by simp [z,(d.low s).amount,(d.high i).amount],by rw [zk]; exact (d.low s).pos _ hk,?_⟩
    intro j hj
    rcases cover i (d.p i) s (d.p s) (d.der i) h.1.symm hs.2 h.2.symm hk (d.der s) j with
      rfl|rfl|rfl|rfl
    · exact zi.le
    · exact (hj rfl).elim
    · exact sub_nonpos.mpr bad
    · exact sub_nonpos.mpr (by rw [(d.low s).zero]; exact (d.high i).nn _)
  have hm : z (d.p i) = d.row (d.p i) (d.p i) :=
    le_antisymm (zk.le.trans (d.low_le _ _)) (d.min _ _ hz)
  have he := congrFun ((d.acts (d.p i)).unique d.u hz hm) i
  by_cases e : i = d.p (d.p i)
  · have hr : d.row (d.p i) i = 0 := by
      exact (congrArg (d.row (d.p i)) e).trans (d.missing _)
    omega
  have hc := d.err_col (show d.Column i s (d.p i) from ⟨hs,⟨d.der i,e⟩,h.2⟩)
  have := d.stepAt s i
  have := d.stepAt i i
  have := (d.high s).pos i hs.2
  simp only [z,Pi.sub_apply] at he
  omega

theorem balance : d.E = 0 := by
  by_contra hn
  obtain ⟨k,hk⟩ := some_pos d.u.pos d.err_wt hn
  obtain ⟨i,rfl⟩ := d.p.surjective k
  have h := d.squeeze hk
  obtain ⟨u,v,c⟩ := d.some_column i
  apply barrier d.u.gap (x := d.L u + d.L v - d.H i)
    (by simp [(d.low u).amount,(d.low v).amount,(d.high i).amount])
  intro s
  simp only [Pi.sub_apply,Pi.add_apply]
  by_cases e : s=i
  · subst s
    have := d.err_col c
    have := d.stepAt i i
    have := d.stepAt u i
    have := d.stepAt v i
    have := (d.high u).pos i c.left.2
    have := (d.high v).pos i c.right.2
    omega
  by_cases e' : s=d.p i
  · subst s
    have := (d.low u).pos (d.p i) (d.p.injective.ne c.left.1)
    have := (d.low v).nn (d.p i)
    rw [(d.high i).zero]
    omega
  have hs : d.Uses i s := ⟨e,e'⟩
  have he : ∃ t, d.Uses t i ∧ d.H i s < d.L t s := by
    by_cases g : d.p s = i
    · exact ⟨_,d.predecessor hs g⟩
    have ht : d.Uses s i := ⟨Ne.symm e,Ne.symm g⟩
    exact ⟨s,ht,d.incoming hs ht h⟩
  obtain ⟨t,ht,ht'⟩ := he
  have := (d.low u).nn s
  have := (d.low v).nn s
  rcases d.col_one c ht with ht|ht <;> subst t <;> omega

end Four.Diagram
