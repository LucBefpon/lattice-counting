import PathSum.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PathSum
set_option autoImplicit false

variable {b C l r t : ℕ} {v : Quad}

theorem divides (v : Quad) : v.F ∣ v.U * v.V :=
  ⟨v.Z,by unfold Quad.F Quad.U Quad.V Quad.Z; ring⟩

theorem core_range (hv : core b C l r v) (h : basic b C l r) :
    oriented b C l r (r*v.V) := by
  have hu := Nat.mul_pos h.2.1 (Nat.mul_pos hv.1.1 hv.1.2.1)
  change 0 < l*v.U at hu
  have ht := Nat.mul_pos h.2.2.1 (Nat.mul_pos hv.1.2.2.1 hv.1.2.2.2)
  have hc := hv.2.1
  rw [oriented,show C-r*v.V = l*v.U by omega]
  refine ⟨ht,by omega,?_,dvd_mul_right _ _,dvd_mul_right _ _⟩
  rw [← hv.2.2,show r*v.V*(l*v.U)=(l*r)*(v.U*v.V) by ring]
  exact dvd_mul_of_dvd_right (divides v) _

theorem coprime_cross {d e : ℕ} (h : basic b C l r) (hv : core b C l r v)
    (h₁ : d ∣ b) (h₂ : d ∣ v.U) (h₃ : e ∣ v.V) : Nat.Coprime d e := by
  have hb : d.gcd e ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) h₁
  have hc : d.gcd e ∣ C := by
    rw [←hv.2.1]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) h₂) _)
      (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) h₃) _)
  exact Nat.eq_one_of_dvd_one (h.2.2.2.1 ▸ Nat.dvd_gcd hb hc : d.gcd e ∣ 1)

theorem forced_factors (h : basic b C l r) (hv : core b C l r v) :
    b.gcd v.U = v.x ∧ b.gcd v.V = v.y := by
  have hx : v.x ∣ b := by rw [←hv.2.2,Quad.F]; exact dvd_mul_right _ _
  have ha : v.a ∣ v.U := dvd_mul_right _ _
  have hy : v.y ∣ b := by rw [←hv.2.2,Quad.F]; exact dvd_mul_left _ _
  have hd : v.d ∣ v.V := dvd_mul_left _ _
  have h₁ := coprime_cross h hv hx (dvd_mul_left _ _) hd
  have h₂ : Nat.Coprime v.a v.y := by
    have hb : v.a.gcd v.y ∣ b := dvd_trans (Nat.gcd_dvd_right _ _) hy
    have hc : v.a.gcd v.y ∣ C := by
      rw [←hv.2.1]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) ha) _)
        (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right _ _)) _)
    have e : b.gcd C = 1 := h.2.2.2.1
    exact Nat.eq_one_of_dvd_one (e ▸ Nat.dvd_gcd hb hc : v.a.gcd v.y ∣ 1)
  have e₁ : v.x.gcd v.d = 1 := h₁
  have e₂ : v.y.gcd v.a = 1 := h₂.symm
  rw [←hv.2.2,Quad.F,Quad.U,Quad.V,mul_comm v.a,Nat.gcd_mul_left,e₂,mul_one,
    mul_comm v.x,Nat.gcd_mul_left,e₁,mul_one]
  exact ⟨rfl,rfl⟩

theorem split_exists {U V : ℕ} (hb : 0 < b) (hu : 0 < U) (hv : 0 < V)
    (hd : b ∣ U*V) : ∃ v : Quad, v.pos ∧ v.U = U ∧ v.V = V ∧ v.F = b := by
  let x := b.gcd U
  have hx : 0 < x := Nat.gcd_pos_of_pos_left _ hb
  have hm : x ∣ b := Nat.gcd_dvd_left _ _
  have hn : x ∣ U := Nat.gcd_dvd_right _ _
  have hy : b/x ∣ V := by
    apply (Nat.coprime_div_gcd_div_gcd hx).dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul hm hx,←mul_assoc,Nat.mul_div_cancel' hn]
    exact hd
  have he := Nat.mul_div_cancel' hm
  have ha := Nat.div_mul_cancel hn
  have hf := Nat.mul_div_cancel' hy
  have hp : 0 < b/x := Nat.div_pos (Nat.le_of_dvd hb hm) hx
  have hp' : 0 < U/x := by exact Nat.div_pos (Nat.le_of_dvd hu hn) hx
  have hp'' : 0 < V/(b/x) := Nat.div_pos (Nat.le_of_dvd hv hy) hp
  exact ⟨⟨U/x,x,b/x,V/(b/x)⟩,⟨hp',hx,hp,hp''⟩,ha,hf,he⟩

end PathSum
