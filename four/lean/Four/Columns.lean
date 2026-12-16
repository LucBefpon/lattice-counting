import Four.Rows

/-! Corner faces and the two incoming rows of each column. -/
namespace Four
set_option autoImplicit false
open Finset
variable {a : Vec} {f : ℤ} {i j s t u v : I}

structure Diagram (a : Vec) (f : ℤ) extends Rows a f where
  L : I → Vec
  H : I → Vec
  low : ∀ i, Face a f (p i) (L i)
  high : ∀ i, Face a f (p i) (H i)
  step : ∀ i, H i = L i + row i
  cap : ∀ i, L i i ≤ row i i
  cut : ∀ i x, Face a f (p i) x → x ≠ L i → ∀ j, j ≠ i → x j ≤ H i j

theorem diagram_exists (h : Setup a f) : Nonempty (Diagram a f) := by
  obtain ⟨d⟩ := rows_exist h
  choose L H lo hi st cap cut using d.corner
  exact ⟨⟨d,L,H,lo,hi,st,cap,cut⟩⟩

namespace Diagram
variable (d : Diagram a f)

theorem stepAt (i j : I) : d.H i j = d.L i j + d.row i j := congrFun (d.step i) j

theorem low_diag (i : I) : 0 < d.L i i := (d.low i).pos i (d.der i)
theorem high_diag (i : I) : d.row i i < d.H i i := by
  rw [d.stepAt]
  exact lt_add_of_pos_left _ (d.low_diag i)

theorem low_le (i j : I) : d.L i j ≤ d.row j j := by
  by_cases e : j=i
  · subst j
    exact d.cap i
  by_cases hj : j = d.p i
  · simpa [hj,(d.low i).zero] using (d.diag (d.p i)).le
  exact d.bounded (d.low i) ⟨e,hj⟩

theorem small (h : d.Uses i s) : -d.row s s < d.row i s := by
  have := (d.high i).pos s h.2
  have := d.low_le i s
  have := d.stepAt i s
  omega

/-- Row pair using a specified column. -/
structure Column (i u v : I) : Prop where
  left : d.Uses u i
  right : d.Uses v i
  ne : u ≠ v

theorem prev_ne (i : I) : i ≠ d.p.symm i := by
  intro e
  exact (d.der i) ((d.p.apply_symm_apply i).symm.trans (congrArg d.p e.symm))

theorem prev_ne_of (h : d.Uses u i) : d.p.symm i ≠ u := by
  intro e
  exact h.2 (by rw [← e]; simp)

theorem some_column (i : I) : ∃ u v, d.Column i u v := by
  obtain ⟨u,v,ui,up,vi,vp,uv⟩ := others i (d.p.symm i) (d.prev_ne i)
  have hh (z : I) (h : z ≠ d.p.symm i) : i ≠ d.p z := by
    intro e
    exact h (by rw [e]; simp)
  exact ⟨u,v,⟨⟨ui.symm,hh u up⟩,⟨vi.symm,hh v vp⟩,uv⟩⟩

theorem col_cover (c : d.Column i u v) (t : I) :
    t = i ∨ t = d.p.symm i ∨ t = u ∨ t = v :=
  cover i (d.p.symm i) u v (d.prev_ne i) c.left.1 c.right.1 (d.prev_ne_of c.left)
    (d.prev_ne_of c.right) c.ne t

theorem col_one (c : d.Column i u v) (h : d.Uses t i) : t = u ∨ t = v := by
  rcases d.col_cover c t with e|e|e
  · exact (h.1 e.symm).elim
  · exact (d.prev_ne_of h e.symm).elim
  exact e

theorem second (h : d.Uses u i) : ∃ v, d.Column i u v := by
  obtain ⟨p,q,c⟩ := d.some_column i
  rcases d.col_one c h with e|e
  · subst p
    exact ⟨q,c⟩
  · subst q
    exact ⟨p,⟨c.right,c.left,c.ne.symm⟩⟩

def E : Vec := fun s => ∑ i, d.row i s

theorem err_wt : wt a d.E = 0 := by
  simp only [wt,E,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun i _ => d.amt i)

theorem err_col (c : d.Column i u v) : d.E i = d.row i i + (d.row u i + d.row v i) := by
  unfold E
  rw [fourSum i (d.p.symm i) u v (d.prev_ne i) c.left.1 c.right.1 (d.prev_ne_of c.left)
    (d.prev_ne_of c.right) c.ne]
  have h := d.missing (d.p.symm i)
  rw [Equiv.apply_symm_apply] at h
  simp [h]

theorem err_gt (h : d.Uses i s) : d.row i s < d.E s := by
  obtain ⟨v,c⟩ := d.second h
  have := d.err_col c
  have := d.small c.right
  omega

end Diagram
end Four
