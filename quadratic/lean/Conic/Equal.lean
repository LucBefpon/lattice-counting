import Conic.Bound

namespace Conic
set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {w : WithSlack k}

abbrev Small (D : Book k n) := {x : Point k // feasible D x ∧ value x ≤ budget D}
abbrev Slice (D : Book k n) :=
  {w : WithSlack k // equation (packet D) w ∧ value w.1 ≤ budget D}
abbrev Sublevel (D : Book k n) :=
  {w : WithSlack k // box (packet D) w ∧ quadratic (packet D) w ≤ budget D}

theorem slicing (h : Ready G D) (hd : disjoint D) (e : equation (packet D) w) :
    feasible D w.1 := by
  apply (to_system h hd).mpr
  refine ⟨e.1,(packet D).U-w.2,?_⟩
  rw [mul_sub,←e.2.2,add_sub_cancel_right]

def forget (h : Ready G D) (hd : disjoint D) (u : Slice D) : Small D :=
  ⟨u.val.1,slicing h hd u.property.1,u.property.2⟩

theorem slice_exact (h : Ready G D) (hd : disjoint D) : Function.Bijective (forget h hd) := by
  constructor
  · intro u v huv
    have he : u.val.1 = v.val.1 := congrArg Subtype.val huv
    apply Subtype.ext
    refine Prod.ext he ?_
    have hz := u.property.1.2.2
    rw [he] at hz
    exact mul_left_cancel₀ h.good.1.ne' (add_left_cancel (hz.trans v.property.1.2.2.symm))
  · intro x
    have hb := within h x.property.1 x.property.2
    obtain ⟨hx,z,hz⟩ := (to_system h hd).mp x.property.1
    have hu := (interval h hx hb hz).2
    refine ⟨⟨(x.val,(packet D).U-z),⟨hx,sub_pos.mpr hu,?_⟩,x.property.2⟩,rfl⟩
    change linear (packet D) x.val + (packet D).N * ((packet D).U-z)
       = (packet D).N * (packet D).U
    rw [hz,mul_sub]
    omega

theorem slice_gap (h : Ready G D) (hd : disjoint D)
    (hn : ¬∃ v : Choice k n, clique G v) (w : WithSlack k) (e : equation (packet D) w) :
    upper D < value w.1 :=
  infeasible h hn _ (slicing h hd e)

end
end Conic
