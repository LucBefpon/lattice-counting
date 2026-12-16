import Conic.Hubs

namespace Conic
set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n}

abbrev Roots (D : Book k n) := {w : Inputs k // solves (packet D) (budget D) w}

def middle (h : Ready G D) (hd : disjoint D) (w : Roots D) : Small D :=
  ⟨w.val.x,from_match h hd w.property,bound_match h.good h.budget_pos w.property⟩

theorem hub_unique (h : Ready G D) (hd : disjoint D) : Function.Injective (middle h hd) := by
  rintro ⟨⟨x,z,u,v⟩,a⟩ ⟨⟨x',z',u',v'⟩,b⟩ he
  have e : x = x' := congrArg Subtype.val he
  subst x'
  obtain ⟨rfl,rfl⟩ : u = 1 ∧ v = 1 := dominates h.good h.budget_pos a
  obtain ⟨rfl,rfl⟩ : u' = 1 ∧ v' = 1 := dominates h.good h.budget_pos b
  have ha := profile h.good h.budget_pos a
  have hb := profile h.good h.budget_pos b
  have e' : z = z' := mul_left_cancel₀ h.good.1.ne' (add_left_cancel (ha.trans hb.symm))
  subst z'
  rfl

theorem hub_covers (h : Ready G D) (hd : disjoint D) : Function.Surjective (middle h hd) := by
  intro x
  let E := packet D
  let r := budget D + 1 - value x.val
  have hr : 1 ≤ r := by have hs := x.property.2; unfold r; omega
  have hb := within h x.property.1 x.property.2
  obtain ⟨hx,z,hz⟩ := (to_system h hd).mp x.property.1
  have hu : z < E.U := (interval h hx hb hz).2
  have hp : 0 < E.U * r - z := sub_pos.mpr
    (hu.trans_le (le_mul_of_one_le_right h.good.2.1.le hr))
  let w : Inputs k := ⟨x.val,E.U*r-z,1,1⟩
  have hw : solves E (budget D) w := by
    refine ⟨hx,hp,zero_lt_one,zero_lt_one,(balance_hubs rfl rfl).mpr ?_⟩
    change linear (packet D) x.val + E.N * (E.U*r-z) = E.N * E.U * r
    rw [hz]
    change E.N * z + E.N * (E.U*r-z) = E.N * E.U * r
    ring
  exact ⟨⟨w,hw⟩,rfl⟩

theorem squarefree : squarefreeLaw := by
  intro k n G D h hd
  let e := Equiv.ofBijective (send h) (exact_count h)
  have hb : Function.Bijective (middle h hd) := ⟨hub_unique h hd,hub_covers h hd⟩
  exact ⟨packet D,h.good,mass_pos h.good,hub_pos h.good h.budget_pos,
    ⟨e.trans (Equiv.ofBijective (middle h hd) hb).symm⟩⟩

end
end Conic
