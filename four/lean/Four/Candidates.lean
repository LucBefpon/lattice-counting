import Four.Balance

/-! A candidate representation from each of the eight incidences. -/
namespace Four.Diagram
set_option autoImplicit false
variable {a x y : Vec} {f r : ℤ} {i j k s u : I}
variable (d : Diagram a f)

structure Floor (k : I) (r : ℤ) : Prop where
  pos : 0 < r
  lt : r < d.row k k
  residual : ∀ u, d.Uses u k → r ≤ d.H u k
  coeff : ∀ u, d.Uses u k → r ≤ -d.row u k

theorem floor_exists (k : I) : ∃ u, d.Uses u k ∧ d.Floor k (d.H u k) := by
  obtain ⟨v,w,c⟩ := d.some_column k
  obtain ⟨u,hu,hmin⟩ := least (fun u => d.Uses u k) (fun u => d.H u k)
    ⟨v,c.left⟩ (fun u _ => (d.high u).nn k)
  refine ⟨u,hu,(d.high u).pos k hu.2,?_,hmin,?_⟩
  · have := d.stepAt u k
    have := d.neg hu
    have := d.low_le u k
    omega
  · intro i hi
    obtain ⟨j,hj⟩ := d.second hi
    have h := d.err_col hj
    rw [d.balance,Pi.zero_apply] at h
    have := hmin j hj.right
    have := d.stepAt j k
    have := d.low_le j k
    omega

def cand (i j : I) (r : ℤ) := d.L i - axis j (d.H i j) + axis (d.p i) r - 1

theorem cand_amount (i j : I) (r : ℤ) :
    wt a (d.cand i j r) = f + a (d.p i) * r - a j * d.H i j := by
  simp [cand,(d.low i).amount,W]
  ring

theorem cand_k (h : d.Uses i j) (r : ℤ) : d.cand i j r (d.p i) = r - 1 := by
  simp [cand,(d.low i).zero,axis_other h.2.symm]

theorem cand_j (h : d.Uses i j) (r : ℤ) : d.cand i j r j = -d.row i j - 1 := by
  simp [cand,axis_other h.2,d.stepAt i j]

theorem cand_other (hs : s ≠ j) (hs' : s ≠ d.p i) (r : ℤ) :
    d.cand i j r s = d.L i s - 1 := by
  simp [cand,axis_other hs,axis_other hs']

theorem cand_nn (h : d.Uses i j) (b : d.Floor (d.p i) r) (s : I) :
    0 ≤ d.cand i j r s := by
  by_cases e : s=d.p i
  · rw [e,d.cand_k h]
    have := b.pos
    omega
  by_cases g : s=j
  · rw [g,d.cand_j h]
    have := d.neg h
    omega
  rw [d.cand_other g e]
  have := (d.low i).pos s e
  omega

theorem cand_cut (h : d.Uses i j) (r : ℤ) (hs : s ≠ d.p i) :
    d.cand i j r s < d.L i s := by
  by_cases g : s=j
  · subst s
    rw [d.cand_j h]
    have := d.stepAt i j
    have := (d.high i).pos j h.2
    omega
  rw [d.cand_other g hs]
  omega

theorem cand_small (h : d.Uses i j) (b : d.Floor (d.p i) r) (s : I) :
    d.cand i j r s < d.row s s := by
  by_cases e : s=d.p i
  · rw [e,d.cand_k h]
    have := b.lt
    omega
  exact lt_of_lt_of_le (d.cand_cut h r e) (d.low_le i s)

/-- Every competing representation must use strictly fewer copies at the omitted position. -/
theorem drop (h : d.Uses i j) (hy : Rep a (wt a (d.cand i j r)) y)
    (hne : y ≠ d.cand i j r) : y (d.p i) < d.cand i j r (d.p i) := by
  by_contra! hn
  let z := d.L i + y - d.cand i j r
  have he : wt a z = W a f := by simp [z,(d.low i).amount,hy.2]
  have hp (s : I) (hs : s ≠ d.p i) : 0 < z s := by
    have := hy.1 s
    have := d.cand_cut h r hs
    simp only [z,Pi.sub_apply,Pi.add_apply]
    omega
  have hz : Face a f (d.p i) z := by
    refine ⟨he,?_,hp⟩
    by_contra bad
    apply barrier d.u.gap he
    intro s
    by_cases g : s=d.p i
    · subst s
      simp only [z,Pi.sub_apply,Pi.add_apply,(d.low i).zero] at bad ⊢
      omega
    exact hp s g
  have hne' : z ≠ d.L i := by
    intro bad
    apply hne
    funext s
    have := congrFun bad s
    simp only [z,Pi.sub_apply,Pi.add_apply] at this
    omega
  have hc := d.cut i z hz hne' j h.1
  simp only [z,Pi.sub_apply,Pi.add_apply,d.cand_j h] at hc
  have := hy.1 j
  have := d.stepAt i j
  omega

theorem minimize (h : d.Uses i j) (b : d.Floor (d.p i) r)
    (ha : ∃ y, Rep a (wt a (d.cand i j r)) y ∧ y ≠ d.cand i j r) :
    ∃ y, Rep a (wt a (d.cand i j r)) y ∧ y (d.p i) < d.cand i j r (d.p i) ∧
      ∀ s, y s < d.row s s := by
  obtain ⟨y,⟨hy,hn⟩,hm⟩ := least _ (fun y : Vec => y i) ha (fun y hy => hy.1.1 i)
  have hk := d.drop h hy hn
  refine ⟨y,hy,hk,?_⟩
  intro s
  by_contra! bad
  let v := y - d.row s
  have hv : Rep a (wt a (d.cand i j r)) v := by
    refine ⟨fun t => ?_,by simp [v, d.amt,hy.2]⟩
    by_cases e : t=s
    · subst t
      exact sub_nonneg.mpr bad
    exact sub_nonneg.mpr (le_trans (d.off e) (hy.1 t))
  by_cases e : s=i
  · subst s
    have hneq : v ≠ d.cand i j r := by
      intro eq
      have g := congrFun eq (d.p i)
      simp only [v,Pi.sub_apply,d.missing,sub_zero] at g
      exact hk.ne g
    have hmin := hm v ⟨hv,hneq⟩
    exact (sub_lt_self (y i) (d.diag i)).not_ge hmin
  by_cases g : s=d.p i
  · subst s
    have := d.cand_small h b (d.p i)
    omega
  have hd := b.coeff s (d.swap (show d.Uses i s from ⟨e,g⟩))
  have hl : d.cand i j r (d.p i) < v (d.p i) := by
    have := hy.1 (d.p i)
    rw [d.cand_k h]
    simp only [v,Pi.sub_apply]
    omega
  exact hl.not_ge (d.drop h hv (fun heq => hl.ne (congrFun heq _).symm)).le

end Four.Diagram
