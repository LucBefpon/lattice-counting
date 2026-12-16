import Four.Rectangle

/-! The remaining two generators must themselves form a critical pair. -/
namespace Four
set_option autoImplicit false
variable {a : Vec} {f X Y : ℤ} {i j k l : I} {c : Critical a}
variable {p : Pair (a i) (a j)}

theorem Active.short (h : Active c f i k) (u : Bad a f) (hj : j ≠ i)
    (hn : ¬ Active c f i j) : -c.row k j < c.row j j := by
  obtain ⟨x,hx,he⟩ := h
  have hy := step_on_face u.gap.1 hx (c.pure k) he
  have hpos := hx.pos j hj
  by_contra! g
  exact hn ⟨_,hy,by rw [Pi.sub_apply]; omega⟩

namespace Linked
theorem crossing (d : Linked c f i j k l) (u : Bad a f)
    (h : EndPts a f i j k l p X) (g : EndPts a f i j l k p Y)
    (ha : Active c f i k) (hn : ¬ Active c f i l) : a l*Y < a k*X := by
  let v := c.row k
  have hz : v i = 0 := ha.vanish u.gap.1
  have hp : 0 < v k := (c.pure k).2.1
  have hj : -v j < p.A := by
    have hh := ha.short u d.ij.symm (d.partner_excluded u p)
    rw [((d.rev u p).equation u p.rev).1] at hh
    exact hh
  have hl : -v l < c.row l l := ha.short u d.il.symm hn
  have hy : Y ≤ -v l := by
    by_contra! bad
    obtain ⟨w,hw,he,hb⟩ := g.second
    apply barrier u.gap.1 (x := w+v) (by simp [v,hw.amount,(c.pure k).1])
    intro t
    rw [Pi.add_apply]
    rcases d.toSlots.all t with e|e|e|e <;> subst t
    · simpa [hz] using hw.pos i d.ik
    · omega
    · simpa [hw.zero] using hp
    · omega
  have hx : X ≤ c.row k k := by
    by_contra! bad
    obtain ⟨w,hw,he,_⟩ := h.first
    have hact : Active c f l k := ⟨w,hw,he.symm ▸ bad⟩
    have e : v l = 0 := hact.vanish u.gap.1
    have := g.pos
    omega
  have he : a k*v k - a l*(-v l) = a j*(-v j) := by
    have e : wt a v = 0 := (c.pure k).1
    rw [d.toSlots.sum,hz] at e
    linarith
  have hvj : 0 < -v j := by
    by_contra! bad
    have hh : v j ≤ 0 := (c.pure k).2.2 j d.jk
    have e : v j = 0 := by omega
    have hpos := g.pos
    apply hl.not_ge
    exact bound_two c d.kl.symm (by omega) hp.le (by rw [e] at he; linarith)
  have hd : p.g ∣ a k*v k-a l*(-v l) := by
    rw [he]
    exact dvd_mul_of_dvd_left ⟨p.B,p.right⟩ _
  obtain ⟨t,ht,et,et'⟩ := ray h g d.toSlots u hx hy (le_refl _) hl.le hd
  change v k = X*t at et
  rw [et,et'] at he
  by_contra! bad
  have hle := mul_le_mul_of_nonneg_right bad ht.le
  have hpos := mul_pos (u.pos j) hvj
  linarith

theorem incompatible (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j))
    (ha : Active c f i k) (hb : Active c f j l)
    (na : ¬ Active c f i l) (nb : ¬ Active c f j k) : False := by
  obtain ⟨X,h⟩ := d.endpoints u p
  obtain ⟨Y,g⟩ := d.flip.endpoints u p
  have hi := d.crossing u h g ha na
  exact hi.not_ge (((d.rev u p).flip.crossing u g.rev h.rev hb nb).le)

theorem rest (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j))
    (q : Pair (a k) (a l)) : Linked c f k l i j := by
  by_contra bad
  have ck (h : Active c f i k) (g : Active c f j k) : False :=
    bad ⟨d.toSlots.swap,h,g⟩
  have cl (h : Active c f i l) (g : Active c f j l) : False :=
    bad ((show Linked c f l k i j from ⟨d.toSlots.swap.rev,h,g⟩).rev u q.rev)
  rcases d.other_active u p with h|h <;>
    rcases (d.rev u p).other_active u p.rev with g|g
  · exact ck h g
  · exact d.incompatible u p h g (fun e => cl e g) (ck h)
  · exact d.flip.incompatible u p h g (fun e => ck e g) (cl h)
  · exact cl h g

theorem member (d : Linked c f i j k l) (u : Bad a f) (p : Pair (a i) (a j))
    (q : Pair (a k) (a l)) : Two q.A q.B p.g := by
  obtain ⟨X,h⟩ := d.endpoints u p
  obtain ⟨Y,g⟩ := d.flip.endpoints u p
  have other := d.rest u p q
  have m := (other.equation u q).1
  have n : c.row l l = q.A := ((other.rev u q).equation u q.rev).1
  have hx : X ≤ q.B := by
    obtain ⟨x,hx,ex,_⟩ := h.first
    rw [← ex]
    exact other.endpoints_cap u q hx
  have hy : Y ≤ q.A := by
    obtain ⟨y,hy,ey,_⟩ := g.first
    rw [← ey]
    exact (other.rev u q).endpoints_cap u q.rev hy
  have hd : p.g ∣ a k*q.B-a l*q.A := by rw [q.cross,sub_self]; exact dvd_zero _
  obtain ⟨t,ht,et,et'⟩ := ray h g d.toSlots u hx hy m.symm.le n.symm.le hd
  have he : a k*X = a l*Y := by
    apply mul_right_cancel₀ ht.ne'
    rw [mul_assoc,mul_assoc,← et,← et',q.cross]
  have hx' := q.min h.pos ⟨Y,he⟩
  by_contra hn
  obtain ⟨r,s,hr,hr',hs,hs',eq⟩ := q.positive p.hg hn
  have hdiv : p.g ∣ a k*r-a l*s := by
    refine ⟨q.g,?_⟩
    calc
      _ = q.g * (q.A*r-q.B*s) := by rw [mul_sub,← mul_assoc,← mul_assoc,← q.left,← q.right]
      _ = _ := by rw [← eq,mul_comm]
  have hl := rectangle h g d.toSlots u hr.le hs.le (.inl hr)
    (hr'.trans_eq m.symm) (hs'.trans_eq n.symm) hdiv
  exact hr'.not_ge (hx'.trans hl.1)

end Linked

end Four
