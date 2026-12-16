import PathSum.Pack

namespace PathSum
set_option autoImplicit false

variable {b C : ℕ} {v : Quad}

def back (v : Quad) : Quad := ⟨v.a,v.x+v.d,v.y+v.a,v.d⟩

theorem transform (v : Quad) :
    1*(back v).U + 3*(back v).V = v.U + 3*v.V + 4*v.Z ∧
    (back v).F = v.U + v.F + v.V + v.Z := by
  unfold Quad.U Quad.F Quad.V Quad.Z back
  constructor <;> dsimp <;> ring

theorem to_core (hv : cycle b C v) : core b C 1 3 (back v) := by
  obtain ⟨⟨ha,hx,hy,hd⟩,h₁,h₂⟩ := hv
  refine ⟨⟨ha,?_,?_,hd⟩,(transform v).1.trans h₁,(transform v).2.trans h₂⟩
  · exact Nat.add_pos_left hx _
  · exact Nat.add_pos_left hy _

theorem room (hb : C < b) (hv : core b C 1 3 v) : v.d < v.x ∧ v.a < v.y := by
  have h₁ := hv.2.1
  have h₂ := hv.2.2
  have hu : v.U < v.F := by omega
  have hw : v.V < v.F := by omega
  constructor
  · rw [Quad.V,mul_comm,Quad.F] at hw
    exact lt_of_mul_lt_mul_right hw (Nat.zero_le _)
  · rw [Quad.U,mul_comm,Quad.F] at hu
    exact lt_of_mul_lt_mul_left hu (Nat.zero_le _)

def extend (v : Quad) : Quad := ⟨v.a,v.x-v.d,v.y-v.a,v.d⟩

theorem original (hb : C < b) (hv : core b C 1 3 v) : back (extend v) = v := by
  obtain ⟨hx,hy⟩ := room hb hv
  simp only [back,extend,Nat.sub_add_cancel hx.le,Nat.sub_add_cancel hy.le]

theorem modified (v : Quad) : extend (back v) = v := by
  simp only [back,extend,Nat.add_sub_cancel]

theorem to_cycle (hb : C < b) (hv : core b C 1 3 v) : cycle b C (extend v) := by
  obtain ⟨hx,hy⟩ := room hb hv
  have h := transform (extend v)
  rw [original hb hv] at h
  exact ⟨⟨hv.1.1,Nat.sub_pos_of_lt hx,Nat.sub_pos_of_lt hy,hv.1.2.2.2⟩,
    h.1.symm.trans hv.2.1,h.2.symm.trans hv.2.2⟩

def shear (hb : C < b) : {v : Quad // core b C 1 3 v} ≃ {v : Quad // cycle b C v} where
  toFun v := ⟨extend v.val,to_cycle hb v.property⟩
  invFun v := ⟨back v.val,to_core v.property⟩
  left_inv v := Subtype.ext (original hb v.property)
  right_inv v := Subtype.ext (modified v.val)

theorem cycle_exact : cycleLaw := by
  intro b C h hb
  obtain ⟨e⟩ := split b C 1 3 h
  exact ⟨e.trans (shear hb)⟩

end PathSum
