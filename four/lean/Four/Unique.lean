import Four.Candidates

/-! The two-versus-two relation and the local obstruction. -/
namespace Four
set_option autoImplicit false
variable {a x y z : Vec} {f r : ℤ} {i j k s t : I}

namespace Diagram
variable (d : Diagram a f)

theorem finish (hs : d.Uses i s) (ht : d.Uses i t) (hst : s ≠ t)
    (b : d.Floor (d.p i) r) (he : wt a z = 0) (hk : z (d.p i) < r)
    (hi : z i < d.row i i) (hp : z s < d.row i s) (hn : z t < 0) : False := by
  apply barrier d.u.gap (x := d.H t + (d.row i - z))
    (by simp [(d.high t).amount,d.amt,he])
  intro j
  simp only [Pi.add_apply, Pi.sub_apply]
  rcases cover i (d.p i) s t (d.der i) hs.1.symm ht.1.symm hs.2.symm ht.2.symm hst j with
    e|e|e|e <;> subst j
  · have := (d.high t).nn i
    omega
  · have := b.residual t (d.swap ht)
    rw [d.missing]
    omega
  · have := (d.high t).nn s
    omega
  · have := d.small ht
    have := d.high_diag t
    omega

theorem short_trade (b : d.Floor (d.p i) r) (he : wt a z = 0)
    (hp : 0 < z (d.p i)) (hk : z (d.p i) < r)
    (lo : ∀ j, -z j < d.row j j) (hi : ∀ j, z j < d.row j j) : False := by
  have h₁ (j : I) (h : Pure a j z) := (hi j).not_ge (d.min j _ h)
  have h₂ (j : I) (h : Pure a j (-z)) := (lo j).not_ge (d.min j _ h)
  obtain ⟨u,s,t,ku,st,hu,hs,ht⟩ := split_signs d.u.pos he hp h₁ h₂
  have ks := opp hp hs
  have kt := opp hp ht
  have us := opp hu hs
  have ut := opp hu ht
  by_cases e : u=i
  · subst u
    have ps : d.Uses i s := ⟨us.symm,ks.symm⟩
    have pt : d.Uses i t := ⟨ut.symm,kt.symm⟩
    by_cases g : z s < d.row i s
    · exact d.finish ps pt st b he hk (hi i) g ht
    by_cases g' : z t < d.row i t
    · exact d.finish pt ps st.symm b he hk (hi i) g' hs
    have hc : Pure a i (d.row i - z) := by
      refine ⟨by simp [d.amt,he],sub_pos.mpr (hi i),fun j hj => ?_⟩
      rcases cover (d.p i) i s t ku ks kt us ut st j with ej|ej|ej|ej <;> subst j
      · exact sub_nonpos.mpr (by rw [d.missing]; exact hp.le)
      · exact (hj rfl).elim
      · exact sub_nonpos.mpr (le_of_not_gt g)
      · exact sub_nonpos.mpr (le_of_not_gt g')
    exact (sub_lt_self _ hu).not_ge (d.min i _ hc)
  apply barrier d.u.gap (x := d.H u - z) (by simp [(d.high u).amount,he])
  intro j
  rw [Pi.sub_apply]
  rcases cover (d.p i) u s t ku ks kt us ut st j with ej|ej|ej|ej <;> subst j
  · exact sub_pos.mpr (hk.trans_le (b.residual u (d.swap ⟨e,ku.symm⟩)))
  · exact sub_pos.mpr ((hi u).trans (d.high_diag u))
  · exact sub_pos.mpr (hs.trans_le ((d.high u).nn s))
  · exact sub_pos.mpr (ht.trans_le ((d.high u).nn t))

theorem unique (h : d.Uses i j) (b : d.Floor (d.p i) r) : One a (wt a (d.cand i j r)) := by
  refine ⟨d.cand i j r,⟨d.cand_nn h b,rfl⟩,fun y hy => ?_⟩
  by_contra hn
  obtain ⟨v,hv,hk,hs⟩ := d.minimize h b ⟨y,hy,hn⟩
  apply d.short_trade b (z := d.cand i j r - v) (by simp [hv.2]) (sub_pos.mpr hk)
  · rw [Pi.sub_apply,d.cand_k h]
    have := hv.1 (d.p i)
    omega
  · intro l
    have := hs l
    have := d.cand_nn h b l
    rw [Pi.sub_apply]
    omega
  · intro l
    have := d.cand_small h b l
    have := hv.1 l
    rw [Pi.sub_apply]
    omega

include d in
theorem local_one : ∃ t, f < t ∧ One a t := by
  let eligible (p : I × I) := d.Uses p.1 p.2
  let score (p : I × I) := a p.2 * d.H p.1 p.2
  obtain ⟨v,hv,_⟩ := d.floor_exists 0
  have hex : ∃ p, eligible p := ⟨(v,0),hv⟩
  have hpos (p : I × I) (_ : eligible p) : 0 ≤ score p :=
    mul_nonneg (d.u.pos _).le ((d.high _).nn _)
  obtain ⟨⟨i,j⟩,h,hmin⟩ := least eligible score hex hpos
  change d.Uses i j at h
  obtain ⟨u,hu,b⟩ := d.floor_exists (d.p i)
  refine ⟨_,?_,d.unique h b⟩
  have he : a j * d.H i j ≤ a (d.p i) * d.H u (d.p i) := hmin (u,d.p i) hu
  rw [d.cand_amount]
  have ne : a j * d.H i j ≠ a (d.p i) * d.H u (d.p i) := by
    intro e
    let z := axis (d.p i) (d.H u (d.p i)) - axis j (d.H i j)
    have hz : z (d.p i) = d.H u (d.p i) := by simp [z,axis_other h.2.symm]
    have hp : Pure a (d.p i) z := by
      refine ⟨by simp [z,e],hz.symm ▸ b.pos,fun s hs => ?_⟩
      by_cases g : s=j
      · subst s
        simpa [z,axis_other hs] using (d.high i).nn j
      · simp [z,axis_other hs,axis_other g]
    exact b.lt.not_ge ((d.min _ _ hp).trans_eq hz)
  omega

end Diagram

theorem local_result (a : Vec) (f : ℤ) (ha : ∀ i, 0 < a i)
    (hf : Gap a f) (hp : NoPair a f) : ∃ t, f < t ∧ One a t := by
  by_contra hn
  obtain ⟨d⟩ := diagram_exists (setup ha hf hp hn)
  exact hn d.local_one

end Four
