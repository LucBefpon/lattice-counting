import Conic.Encode

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k} {v w : Choice k n}
variable {r s : Pos k → ℤ}

theorem on_ray (a : along D x v r) (i : Pos k) :
    ray (D.b i) (D.p i) (x i).1 (x i).2 (index (v i)) :=
  ⟨r i,(a i).1.ne',(a i).2⟩

theorem unique_choice (h : Ready G D) (hx : feasible D x)
    (a : along D x v r) (b : along D x w s) : v = w := by
  funext i
  apply index_injective
  have hy := (hx.1 i).2.1.ne'
  rcases lt_trichotomy (index (v i)) (index (w i)) with hi|hi|hi
  · exact (no_two (h.chart i) hi (index_lt _) hy (on_ray a i) (on_ray b i)).elim
  · exact hi
  · exact (no_two (h.chart i) hi (index_lt _) hy (on_ray b i) (on_ray a i)).elim

theorem coincide (h : Ready G D) (a : along D x v r) (b : ratio G D v r 1) :
    target G D v = x := by
  funext i
  have he : unitScale G D v i = r i :=
    mul_right_cancel₀ (h.g v).ne' ((unitRatio G D v i).trans (b i).symm)
  apply Prod.ext <;> simp only [target,he,(a i).2.1,(a i).2.2]

def send (h : Ready G D) (v : {v : Choice k n // clique G v}) :
    {x : Point k // feasible D x ∧ value x ≤ budget D} :=
  ⟨target G D v.val,encoding h v.property⟩

theorem exact_count (h : Ready G D) : Function.Bijective (send h) := by
  constructor
  · intro v w e
    have he : target G D v.val = target G D w.val := congrArg Subtype.val e
    have ha := unitAlong h v.val
    rw [he] at ha
    exact Subtype.ext (unique_choice h (send h w).property.1 ha (unitAlong h w.val))
  · intro x
    obtain ⟨v,r,hv,a,b⟩ := recovered h x.property.1 x.property.2
    exact ⟨⟨v,hv⟩,Subtype.ext (coincide h a b)⟩

theorem transfer : transferLaw := by
  intro k n G D h
  exact ⟨⟨Equiv.ofBijective (send h) (exact_count h)⟩,infeasible h⟩

end
end Conic
