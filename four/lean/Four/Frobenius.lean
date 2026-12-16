import Four.Gluing

/-! Two-generator gaps and the Frobenius formula for a gluing. -/
namespace Four
set_option autoImplicit false
variable {a : Vec} {A B r s u v x y t n : ℤ}

def frob (A B : ℤ) := A*B-A-B

theorem exchange (hb : 0 < B) (hc : IsCoprime A B) (e : A*x+B*y=A*r+B*s) :
    ∃ k : ℤ, x-r=B*k ∧ s-y=A*k := by
  have hd : B ∣ x-r := hc.symm.dvd_of_dvd_mul_left ⟨s-y,by linarith⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,hk,mul_left_cancel₀ hb.ne' (by linarith [congrArg (A * ·) hk])⟩

theorem two_gap (ha : 0 < A) (hb : 0 < B) (hc : IsCoprime A B) :
    ¬ Two A B (frob A B) := by
  rintro ⟨r,s,hr,hs,e⟩
  obtain ⟨k,ex,ey⟩ := exchange hb hc
    (show A*(B-1)+B*(-1) = A*r+B*s by rw [e]; unfold frob; ring)
  have hp : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ha.le h
    omega
  have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by omega) hb.le
  rw [mul_one] at this
  omega

theorem two_above (ha : 0 < A) (hb : 0 < B) (hc : IsCoprime A B)
    (h : frob A B < t) : Two A B t := by
  obtain ⟨r,s,hr,hr',e⟩ := divide_pair hb hc t
  refine ⟨r,s,hr,?_,e.symm⟩
  by_contra! g
  have hi := mul_le_mul_of_nonneg_left (show r ≤ B-1 by omega) ha.le
  have hj := mul_le_mul_of_nonneg_left (show s ≤ -1 by omega) hb.le
  unfold frob at h
  linarith

theorem two_add (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : t=A*u+B*v) (hn : 0 ≤ n) : Two A B (A*r+B*s+t*n) :=
  ⟨r+u*n,s+v*n,add_nonneg hr (mul_nonneg hu hn),add_nonneg hs (mul_nonneg hv hn),
    by rw [e]; ring⟩

namespace Gluing
variable (d : Gluing a)
def F := d.P*frob d.A d.B + d.Q*frob d.C d.D + d.P*d.Q

theorem last_gap : ¬ InS a d.F := by
  rintro ⟨x,hx,he⟩
  rw [d.amount,F] at he
  have eq : d.P*(d.A*x d.i+d.B*x d.j)+d.Q*(d.C*x d.k+d.D*x d.l) =
      d.P*frob d.A d.B + d.Q*(frob d.C d.D+d.P) := by linarith
  obtain ⟨m,em,en⟩ := exchange d.qpos d.scales eq
  rcases le_or_gt m 0 with hm|hm
  · apply two_gap d.apos d.bpos d.first
    have e : frob d.A d.B = d.A*x d.i+d.B*x d.j+d.Q*(-m) := by linarith
    rw [e]
    exact two_add (hx _) (hx _) d.hu d.hv d.exprQ (neg_nonneg.mpr hm)
  · apply two_gap d.cpos d.dpos d.second
    have e : frob d.C d.D = d.C*x d.k+d.D*x d.l+d.P*(m-1) := by linarith
    rw [e]
    exact two_add (hx _) (hx _) d.hw d.hz d.exprP (by omega)

theorem after_gap (h : d.F < t) : InS a t := by
  obtain ⟨r,s,hr,hr',e⟩ := divide_pair d.qpos d.scales (t-d.P*(frob d.A d.B+1))
  have ht : t = d.P*(frob d.A d.B+1+r) + d.Q*s := by linarith
  have hs : frob d.C d.D < s := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_left hn d.qpos.le
    have h₂ := mul_le_mul_of_nonneg_left (show r+1 ≤ d.Q by omega) d.ppos.le
    unfold F at h
    linarith
  rw [ht]
  exact d.combine (two_above d.apos d.bpos d.first (by omega))
    (two_above d.cpos d.dpos d.second hs)

theorem frobenius_eq (hn : ¬ InS a t) (hf : ∀ y, t < y → InS a y) : t=d.F := by
  rcases lt_trichotomy t d.F with h|h|h
  · exact (d.last_gap (hf _ h)).elim
  · exact h
  · exact (hn (d.after_gap h)).elim

end Gluing
end Four
