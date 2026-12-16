import Conic.Gap

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k} {v : Choice k n}
variable {r : Pos k → ℤ}

def unitScale (G : Gr n) (D : Book k n) (v : Choice k n) (i : Pos k) : ℤ :=
  ↑(mass G D.P (site v i) / shared G D.P v : ℕ)

def target (G : Gr n) (D : Book k n) (v : Choice k n) : Point k :=
  fun i => (unitScale G D v i * first (D.b i) (index (v i)),
            unitScale G D v i * D.p i (index (v i)+1))

theorem unitRatio (G : Gr n) (D : Book k n) (v : Choice k n) :
    ratio G D v (unitScale G D v) 1 := by
  intro i
  rw [unitScale,←Nat.cast_mul,Nat.div_mul_cancel (divides G D.P v i),one_mul]

theorem unitAlong (h : Ready G D) (v : Choice k n) :
    along D (target G D v) v (unitScale G D v) := by
  intro i
  refine ⟨?_,rfl,rfl⟩
  have h1 : (0:ℤ) < ↑(mass G D.P (site v i)) := by exact_mod_cast h.mass _
  have he := unitRatio G D v i
  rw [one_mul] at he
  rw [←he] at h1
  exact pos_of_mul_pos_left h1 (h.g v).le

theorem common_factor (a : along D x v r) (b : ratio G D v r 1) (i : Pos k) :
    reduced G D v r i * (shared G D.P v : ℤ) = (global D.P : ℤ) := by
  apply mul_left_cancel₀ (a i).1.ne'
  have hr := b i
  rw [one_mul] at hr
  rw [mul_left_comm,hr,cleared]

theorem legal (h : Ready G D) (a : along D x v r) (b : ratio G D v r 1) :
    feasible D x := by
  constructor
  · intro i
    have hi := index_lt (v i)
    have hc := h.chart i
    rw [(a i).2.1,(a i).2.2]
    refine ⟨mul_pos (a i).1 ?_,mul_pos (a i).1 (init hc hi.le).2.1,?_⟩
    · rw [first_index]
      exact (tail hc hi.le).1
    · rw [mul_left_comm (D.b i 1),←mul_sub]
      exact dvd_mul_of_dvd_right ((rigid _ _ _ _ hc).1 _ hi).2.1 _
  · apply same_word _ (reduced G D v r) (residue h a)
    intro i j
    exact mul_right_cancel₀ (h.g v).ne' ((common_factor a b i).trans (common_factor a b j).symm)

theorem encoding (h : Ready G D) (hv : clique G v) :
    feasible D (target G D v) ∧ value (target G D v) ≤ budget D :=
  ⟨legal h (unitAlong h v) (unitRatio G D v),
   one_copy h hv (unitAlong h v) (unitRatio G D v)⟩

end
end Conic
