import Four.Classification
import Four.Crossing

/-! Constructing the normalized gluing from the necessary critical relations. -/
namespace Four
set_option autoImplicit false
variable {a x : Vec} {f A B t : ℤ} {i j k l : I}

theorem canonical (ha : 0 < A) (hb : 0 < B) (h : Two A B t) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u < B ∧ t = A*u+B*v := by
  obtain ⟨b,c,hb',hc,e⟩ := h
  refine ⟨b%B,c+A*(b/B),Int.emod_nonneg _ hb.ne',
    add_nonneg hc (mul_nonneg ha.le (Int.ediv_nonneg hb' hb.le)),?_,?_⟩
  · have := Int.emod_lt b hb.ne'
    omega
  calc
    t = A*b+B*c := e.symm
    _ = A*(b%B+B*(b/B))+B*c := by rw [Int.emod_add_mul_ediv]
    _ = _ := by ring

theorem two_parts (s : Slots i j k l) (p : Pair (a i) (a j)) (q : Pair (a k) (a l))
    (v : Vec) : wt a v =
      p.g * (p.A*v i+p.B*v j) + q.g * (q.A*v k+q.B*v l) := by
  rw [s.sum,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    ← p.left,← p.right,← q.left,← q.right]
  ring

theorem force_gluing (u : Bad a f) (hf : ∀ t, f < t → InS a t) : Nonempty (Gluing a) := by
  obtain ⟨c⟩ := critical_exists u.pos
  obtain ⟨i,j,k,l,d⟩ := u.linked c
  obtain ⟨p⟩ := pairs (u.pos i) (u.pos j)
  obtain ⟨q⟩ := pairs (u.pos k) (u.pos l)
  have cp : IsCoprime p.g q.g := by
    obtain ⟨x,hx⟩ := hf (f+2) (by omega)
    obtain ⟨y,hy⟩ := hf (f+1) (by omega)
    let z := x-y
    refine ⟨p.A*z i+p.B*z j,q.A*z k+q.B*z l,?_⟩
    have he : wt a z = 1 := by rw [show z=x-y from rfl,wt_sub,hx.2,hy.2]; ring
    rw [two_parts d.toSlots p q] at he
    linarith
  obtain ⟨b,e,hb,he,hb',ep⟩ := canonical p.ha p.hb ((d.rest u p q).member u q p)
  obtain ⟨r,s,hr,hs,hr',eq⟩ := canonical q.ha q.hb (d.member u p q)
  exact ⟨⟨i,j,k,l,d.ij,d.ik,d.il,d.jk,d.jl,d.kl,p.g,q.g,p.A,p.B,q.A,q.B,
    p.hg,q.hg,p.ha,p.hb,q.ha,q.hb,cp,p.cop,q.cop,p.left,p.right,q.left,q.right,
    b,e,r,s,hb,he,hr,hs,hb',hr',ep,eq⟩⟩

namespace Gluing
variable (d : Gluing a)

theorem slots : Slots d.i d.j d.k d.l := ⟨d.ij,d.ik,d.il,d.jk,d.jl,d.kl⟩

def firstPair : Pair (a d.i) (a d.j) :=
  ⟨d.P,d.A,d.B,d.ppos,d.apos,d.bpos,d.ai,d.aj,d.first⟩
def secondPair : Pair (a d.k) (a d.l) :=
  ⟨d.Q,d.C,d.D,d.qpos,d.cpos,d.dpos,d.ak,d.al,d.second⟩

theorem amount (x : Vec) :
    wt a x = d.P*(d.A*x d.i+d.B*x d.j) + d.Q*(d.C*x d.k+d.D*x d.l) :=
  two_parts d.slots d.firstPair d.secondPair x

/-- Build a vector from the ordered coefficients in the two pairs. -/
def assign (r s t w : ℤ) : Vec := axis d.i r + axis d.j s + axis d.k t + axis d.l w

@[simp] theorem ai' (r s t w : ℤ) : d.assign r s t w d.i = r := by
  simp [assign,axis_other d.ij,axis_other d.ik,axis_other d.il]
@[simp] theorem aj' (r s t w : ℤ) : d.assign r s t w d.j = s := by
  simp [assign,axis_other d.ij.symm,axis_other d.jk,axis_other d.jl]
@[simp] theorem ak' (r s t w : ℤ) : d.assign r s t w d.k = t := by
  simp [assign,axis_other d.ik.symm,axis_other d.jk.symm,axis_other d.kl]
@[simp] theorem al' (r s t w : ℤ) : d.assign r s t w d.l = w := by
  simp [assign,axis_other d.il.symm,axis_other d.jl.symm,axis_other d.kl.symm]

theorem build {r s t w : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (he : d.P*(d.A*r + d.B*s) + d.Q*(d.C*t + d.D*w) = f) : Rep a f (d.assign r s t w) := by
  refine ⟨fun j => ?_, by rw [d.amount]; simpa using he⟩
  rcases d.slots.all j with e|e|e|e <;> subst j <;> simp [hr,hs,ht,hw]

theorem combine (h : Two d.A d.B A) (g : Two d.C d.D B) : InS a (d.P*A+d.Q*B) := by
  obtain ⟨r,s,hr,hs,er⟩ := h
  obtain ⟨t,w,ht,hw,et⟩ := g
  exact ⟨_,d.build hr hs ht hw (by rw [er,et])⟩

end Gluing
end Four
