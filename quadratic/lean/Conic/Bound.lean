import Conic.Slack

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k} {E : Form k}

theorem linear_pos (he : E.good) (hx : strictly x) : 0 < linear E x := by
  apply sum_pos _ univ_nonempty
  intro i _
  exact add_pos (mul_pos (he.2.2.2 i).1 (hx i).1) (mul_pos (he.2.2.2 i).2.2.1 (hx i).2)

theorem linear_bound (h : Ready G D) (hx : strictly x) (hb : bounded_by x (radius D)) :
    linear (packet D) x < (packet D).N * (packet D).U := by
  let E := packet D
  have he : E.good := h.good
  have ht (i : Pos k) :
      E.A i * (x i).1 + E.B i * (x i).2 < 4 * E.N * radius D := by
    obtain ⟨ha,ha',hc,hc'⟩ := he.2.2.2 i
    obtain ⟨hp,hq⟩ := hx i
    have h₁ := (mul_lt_mul_of_pos_right ha' hp).trans_le
      (mul_le_mul_of_nonneg_left (hb i).1 (ha.trans ha').le)
    have h₂ := (mul_lt_mul_of_pos_right hc' hq).trans_le
      (mul_le_mul_of_nonneg_left (hb i).2 (hc.trans hc').le)
    linarith only [h₁,h₂]
  calc
    linear E x < ∑ _ : Pos k, 4 * E.N * radius D :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)
    _ = E.N * E.U := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      change _ = E.N * (4*((k:ℤ)+1)*radius D)
      ring

theorem interval (h : Ready G D) (hx : strictly x) (hb : bounded_by x (radius D))
    {z : ℤ} (hz : linear (packet D) x = (packet D).N * z) :
    0 < z ∧ z < (packet D).U := by
  have h₁ := linear_pos h.good hx
  have h₂ := linear_bound h hx hb
  rw [hz] at h₁ h₂
  exact ⟨pos_of_mul_pos_right h₁ h.good.1.le,lt_of_mul_lt_mul_left h₂ h.good.1.le⟩

theorem always (h : Ready G D) :
    ∃ w : WithSlack k, equation (packet D) w := by
  let E := packet D
  let x : Point k := fun _ => (E.N,E.N)
  have hx : strictly x := fun _ => ⟨h.whole,h.whole⟩
  have hb : bounded_by x (radius D) := fun _ => ⟨h.room.2.1.le,h.room.2.1.le⟩
  have hc : E.N ∣ linear E x := by
    apply dvd_sum
    intro i _
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  obtain ⟨z,hz⟩ := hc
  have hu : z < E.U := (interval h hx hb hz).2
  refine ⟨(x,E.U-z),hx,sub_pos.mpr hu,?_⟩
  change linear E x + E.N * (E.U-z) = E.N * E.U
  rw [hz]
  ring

theorem box_populated (he : E.good) : ∃ w : WithSlack k, box E w :=
  ⟨(fun _ => (E.U,E.U),E.U),fun _ => ⟨he.2.1,le_rfl,he.2.1,le_rfl⟩,he.2.1,le_rfl⟩

end
end Conic
