import Four.Box

/-! Unique amounts in a gluing are exactly the sums from two truncated rectangles. -/
namespace Four.Gluing
set_option autoImplicit false
variable {a x : Vec} {r s t w f : ℤ}
variable (d : Gluing a)

def swap : Gluing a :=
  ⟨d.k,d.l,d.i,d.j,d.kl,d.ik.symm,d.jk.symm,d.il.symm,d.jl.symm,d.ij,
    d.Q,d.P,d.C,d.D,d.A,d.B,d.qpos,d.ppos,d.cpos,d.dpos,d.apos,d.bpos,
    d.scales.symm,d.second,d.first,d.ak,d.al,d.ai,d.aj,
    d.w,d.z,d.u,d.v,d.hw,d.hz,d.hu,d.hv,d.wd,d.ub,d.exprP,d.exprQ⟩

theorem must_fit (hx : Rep a f x) (only : ∀ y, Rep a f y → y = x) :
    Box d.A d.B d.u d.v (x d.i) (x d.j) := by
  have e := hx.2
  rw [d.amount] at e
  refine ⟨hx.1 _,hx.1 _,?_,?_,?_⟩
  · by_contra! h
    have hy := d.build (sub_nonneg.mpr h) (add_nonneg (hx.1 d.j) d.apos.le)
      (hx.1 d.k) (hx.1 d.l) (show _ = f by linarith)
    have he := congrFun (only _ hy) d.i
    rw [d.ai'] at he
    have := d.bpos
    omega
  · by_contra! h
    have hy := d.build (add_nonneg (hx.1 d.i) d.bpos.le) (sub_nonneg.mpr h)
      (hx.1 d.k) (hx.1 d.l) (show _ = f by linarith)
    have he := congrFun (only _ hy) d.j
    rw [d.aj'] at he
    have := d.apos
    omega
  · by_contra! h
    have hy := d.build (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
      (add_nonneg (hx.1 d.k) d.hw) (add_nonneg (hx.1 d.l) d.hz)
      (show _ = f by linarith [congrArg (d.P * ·) d.exprQ,congrArg (d.Q * ·) d.exprP])
    have e₁ := congrFun (only _ hy) d.i
    have e₂ := congrFun (only _ hy) d.j
    rw [d.ai'] at e₁
    rw [d.aj'] at e₂
    have hq := d.exprQ
    rw [show d.u=0 by omega, show d.v=0 by omega,mul_zero,mul_zero,add_zero] at hq
    exact d.qpos.ne' hq

theorem box_one (h : Box d.A d.B d.u d.v r s) (g : Box d.C d.D d.w d.z t w) :
    One a (d.P*(d.A*r+d.B*s)+d.Q*(d.C*t+d.D*w)) := by
  refine ⟨_,d.build h.hx h.hy g.hx g.hy rfl,fun y hy => ?_⟩
  have he := hy.2
  rw [d.amount] at he
  obtain ⟨m,hi,hj⟩ := exchange d.qpos d.scales he.symm
  have hm : m=0 := by
    rcases lt_trichotomy m 0 with e|e|e
    · exact (g.no_shift d.cpos d.dpos d.second d.hw d.hz d.exprP
        (hy.1 d.k) (hy.1 d.l) (neg_pos.mpr e) (by linarith)).elim
    · exact e
    · exact (h.no_shift d.apos d.bpos d.first d.hu d.hv d.exprQ
        (hy.1 d.i) (hy.1 d.j) e (by linarith)).elim
  rw [hm,mul_zero] at hi hj
  obtain ⟨e₁,e₂⟩ := h.unique d.apos d.bpos d.first (hy.1 d.i) (hy.1 d.j) (sub_eq_zero.mp hi)
  obtain ⟨e₃,e₄⟩ := g.unique d.cpos d.dpos d.second (hy.1 d.k) (hy.1 d.l) (sub_eq_zero.mp hj).symm
  funext b
  rcases d.slots.all b with e|e|e|e <;> subst b
  · rw [d.ai',← e₁]
  · rw [d.aj',← e₂]
  · rw [d.ak',← e₃]
  · rw [d.al',← e₄]

def G := d.P*top d.A d.B d.u d.v + d.Q*top d.C d.D d.w d.z

theorem greatest_one : One a d.G := by
  obtain ⟨r,s,h,he⟩ := attain d.apos d.bpos d.hu d.hv d.ub (d.exprQ ▸ d.qpos)
  obtain ⟨t,w,g,ge⟩ := attain d.cpos d.dpos d.hw d.hz d.wd (d.exprP ▸ d.ppos)
  unfold G
  rw [← he,← ge]
  exact d.box_one h g

theorem at_most (h : One a f) : f ≤ d.G := by
  obtain ⟨x,hx,only⟩ := h
  have h₁ := d.must_fit hx only
  have h₂ : Box d.C d.D d.w d.z (x d.k) (x d.l) := d.swap.must_fit hx only
  rw [← hx.2,d.amount]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.bound d.apos d.bpos) d.ppos.le)
    (mul_le_mul_of_nonneg_left (h₂.bound d.cpos d.dpos) d.qpos.le)

theorem unique_eq (h : One a f) (hn : ∀ y, f < y → ¬ One a y) : f=d.G :=
  le_antisymm (d.at_most h) (le_of_not_gt (fun he => hn _ he d.greatest_one))

end Four.Gluing
