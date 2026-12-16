import Four.Faces

/-! The critical rows induce a permutation of the omitted positions. -/
namespace Four
set_option autoImplicit false
variable {a x y v : Vec} {f : ℤ} {i j k : I}

structure Rows (a : Vec) (f : ℤ) extends Critical a where
  u : Setup a f
  p : Equiv.Perm I
  acts : ∀ i, Active toCritical f (p i) i

theorem rows_exist (u : Setup a f) : Nonempty (Rows a f) := by
  obtain ⟨c⟩ := critical_exists u.pos
  choose g act using exists_active u c
  have inj : Function.Injective g := by
    intro k j e
    have h := act k
    rw [e] at h
    exact h.omission u (act j)
  let q := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨⟨c,u,q.symm,fun i => ?_⟩⟩
  have h : Active c f (q.symm i) (q (q.symm i)) := act (q.symm i)
  simpa using h

namespace Rows

variable (d : Rows a f)

def Uses (i j : I) := j ≠ i ∧ j ≠ d.p i

theorem swap (h : d.Uses i j) : d.Uses j (d.p i) :=
  ⟨h.2.symm,d.p.injective.ne h.1.symm⟩

theorem der (i : I) : i ≠ d.p i := (d.acts i).ne
theorem diag (i : I) : 0 < d.row i i := (d.pure i).2.1
theorem off (h : j ≠ i) : d.row i j ≤ 0 := (d.pure i).2.2 j h
theorem amt (i : I) : wt a (d.row i) = 0 := (d.pure i).1
theorem missing (i : I) : d.row i (d.p i) = 0 := ((d.acts i).support d.u (d.pure i) rfl).1
theorem neg (h : d.Uses i j) : d.row i j < 0 :=
  ((d.acts i).support d.u (d.pure i) rfl).2 j h.1 h.2

theorem identify (hx : Face a f (d.p i) x) (hy : Face a f (d.p i) y)
    (hv : Pure a j (x-y)) : j = i := by
  have h := active_of_pure d.toCritical hx hy hv
  exact d.p.injective ((d.acts j).omission d.u h)

theorem order (hx : Face a f (d.p i) x) (hy : Face a f (d.p i) y)
    (hi : y i < x i) : Pure a i (x-y) := by
  have ne : x ≠ y := fun e => hi.ne (congrFun e.symm _)
  rcases face_diff d.u hx hy ne with ⟨j,h⟩|⟨j,h⟩
  · have := d.identify hx hy h
    subst j
    exact h
  · have := d.identify hy hx h
    subst j
    have := h.2.1
    simp only [Pi.sub_apply] at this
    omega

theorem bounded (hx : Face a f (d.p i) x) (h : d.Uses i j) : x j ≤ d.row j j := by
  by_contra! hn
  have hy := replace d.u hx (d.pure j) hn
  have e := hy.zero
  have := d.neg (d.swap h)
  simp only [Pi.sub_apply,hx.zero] at e
  omega

theorem corner (i : I) :
    ∃ L H : Vec, Face a f (d.p i) L ∧ Face a f (d.p i) H ∧
      H = L + d.row i ∧ L i ≤ d.row i i ∧
      ∀ x, Face a f (d.p i) x → x ≠ L → ∀ j, j ≠ i → x j ≤ H j := by
  let T (x : Vec) := Face a f (d.p i) x ∧ d.row i i < x i
  obtain ⟨H,⟨hH,high⟩,minimal⟩ := least T (fun x => x i) (d.acts i)
    (fun x hx => hx.1.nn i)
  let L := H - d.row i
  have hL : Face a f (d.p i) L := replace d.u hH (d.pure i) high
  have hl : L i < H i := sub_lt_self _ (d.diag i)
  have low : L i ≤ d.row i i := by
    by_contra! h
    exact hl.not_ge (minimal L ⟨hL,h⟩)
  refine ⟨L,H,hL,hH,(sub_add_cancel H (d.row i)).symm,low,?_⟩
  intro x hx hne j hj
  rcases lt_trichotomy (x i) (L i) with lt|eq|gt
  · have e := d.min i _ (d.order hL hx lt)
    have hp := hx.pos i (d.der i)
    simp only [Pi.sub_apply] at e
    omega
  · exact (hne (d.u.rigid (d.der i) hx hL eq)).elim
  · have e := d.min i _ (d.order hx hL gt)
    have hp := hL.pos i (d.der i)
    simp only [Pi.sub_apply] at e
    have ge := minimal x ⟨hx,by omega⟩
    rcases ge.eq_or_lt with eq|lt
    · rw [d.u.rigid (d.der i) hH hx eq]
    · have := (d.order hx hH lt).2.2 j hj
      simp only [Pi.sub_apply] at this
      omega

end Rows
end Four
