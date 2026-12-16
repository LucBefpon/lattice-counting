import Four.Division

/-! A position active at two omissions has a uniquely determined critical partner. -/
namespace Four
set_option autoImplicit false

variable {a x : Vec} {f r s : ℤ} {i j k l : I} {c : Critical a}
variable {p : Pair (a i) (a j)}

theorem bound_two (c : Critical a) (e : i ≠ j) (hr : 0 < r) (hs : 0 ≤ s)
    (he : a i*r = a j*s) : c.row i i ≤ r := by
  let z := axis i r - axis j s
  have hz : z i = r := by simp [z,axis_other e]
  have hp : Pure a i z := by
    refine ⟨by simp [z,he],by rw [hz]; exact hr,fun t ht => ?_⟩
    by_cases g : t=j
    · subst t
      simp [z,axis_other ht,hs]
    simp [z,axis_other ht,axis_other g]
  exact (c.min _ _ hp).trans_eq hz

/-- Two high points with matching remaining coordinate and omitted position l. -/
structure EndPts (a : Vec) (f : ℤ) (i j k l : I) (p : Pair (a i) (a j)) (r : ℤ) : Prop where
  pos : 0 < r
  mod : p.g ∣ W a f - a k*r
  first : ∃ x, Face a f l x ∧ x k = r ∧ p.B < x i
  second : ∃ x, Face a f l x ∧ x k = r ∧ p.A < x j

theorem EndPts.rev (h : EndPts a f i j k l p r) : EndPts a f j i k l p.rev r :=
  ⟨h.pos,h.mod,h.second,h.first⟩

namespace Linked
theorem flip (d : Linked c f i j k l) : Linked c f i j l k :=
  ⟨d.toSlots.flip,d.right,d.left⟩

theorem equation (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j)) :
    c.row i i = p.B ∧ c.row i j = -p.A := by
  have e := (c.pure i).1
  rw [d.toSlots.sum,d.left.vanish u.gap.1,d.right.vanish u.gap.1] at e
  have he : c.row i i = p.B := by
    refine le_antisymm (bound_two c d.ij p.hb p.ha.le p.cross)
      (p.min (c.pure i).2.1 ⟨-c.row i j,by linarith⟩)
  rw [he] at e
  exact ⟨he,mul_left_cancel₀ (u.pos j).ne' (by linarith [p.cross])⟩

theorem endpoints (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j)) :
    ∃ r, EndPts a f i j k l p r := by
  obtain ⟨x,hx,hi⟩ := d.right
  obtain ⟨he,hj⟩ := d.equation u p
  have hy := step_on_face u.gap.1 hx (c.pure i) hi
  refine ⟨x k,hx.pos k d.kl,?_,⟨x,hx,rfl,he ▸ hi⟩,x-c.row i,hy,?_,?_⟩
  · refine ⟨p.A*x i+p.B*x j,?_⟩
    rw [← hx.amount,d.toSlots.sum,hx.zero,mul_add,← mul_assoc,← mul_assoc,← p.left,← p.right]
    ring
  · simp [d.left.vanish u.gap.1]
  · rw [Pi.sub_apply,hj]
    have := hx.pos j d.jl
    omega

theorem rev (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j)) :
    Linked c f j i k l := by
  have hm := bound_two c d.ij.symm p.ha p.hb.le p.cross.symm
  obtain ⟨_,h⟩ := d.endpoints u p
  obtain ⟨_,g⟩ := d.flip.endpoints u p
  obtain ⟨x,hx,_,hi⟩ := g.second
  obtain ⟨y,hy,_,hj⟩ := h.second
  exact ⟨d.toSlots.rev,⟨x,hx,hm.trans_lt hi⟩,⟨y,hy,hm.trans_lt hj⟩⟩

theorem partner_excluded (d : Linked c f i j k l) (u : Bad a f)
    (p : Pair (a i) (a j)) : ¬ Active c f i j := by
  intro bad
  have h := ((d.rev u p).equation u p.rev).2
  have e := bad.vanish u.gap.1
  change c.row j i = -p.B at h
  have := p.hb
  omega

theorem other_active (d : Linked c f i j k l) (u : Bad a f)
    (p : Pair (a i) (a j)) : Active c f i k ∨ Active c f i l := by
  obtain ⟨t,ht⟩ := u.covered c i
  rcases d.toSlots.all t with e|e|e|e <;> subst t
  · exact (ht.ne rfl).elim
  · exact (d.partner_excluded u p ht).elim
  · exact Or.inl ht
  · exact Or.inr ht

theorem endpoints_cap (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j))
    (hx : Face a f j x) : x i ≤ p.B := by
  by_contra! hn
  exact (d.rev u p).partner_excluded u p.rev ⟨x,hx,by rw [(d.equation u p).1]; exact hn⟩

end Linked

end Four
