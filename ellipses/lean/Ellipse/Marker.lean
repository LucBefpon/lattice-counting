import Ellipse.Pair

namespace Ellipse
open Finset
set_option autoImplicit false

open PathSum

variable {d : Data} {b h : ℕ}

theorem translate (hb : d.b = b) (hh : d.h = h) (t : ℕ) (ht : t < 2*h) :
    (b ∣ t*(2*h-t)) ↔ d.b ∣ d.h^2-((t:ℤ)-d.h)^2 := by
  rw [hb,hh,← Int.natCast_dvd_natCast, Nat.cast_mul,Nat.cast_sub ht.le]
  push_cast
  rw [show (t:ℤ)*(2*(h:ℤ)-t) = (h:ℤ)^2 - ((t:ℤ)-h)^2 by ring]

def center (hb : d.b = b) (hh : d.h = h) :
    {t : ℕ // oriented b (2*h) 1 1 t} ≃ d.Roots where
  toFun t := ⟨(t.val:ℤ)-d.h,by
    obtain ⟨h₁,h₂,h₃,_⟩ := t.property
    exact ⟨by omega,by omega,(translate hb hh t.val h₂).mp h₃⟩⟩
  invFun x := ⟨(x.val+d.h).toNat,by
    obtain ⟨h₁,h₂,h₃⟩ := x.property
    have ht : (x.val+d.h).toNat < 2*h := by omega
    refine ⟨by omega,ht,(translate hb hh _ ht).mpr ?_,one_dvd _,one_dvd _⟩
    rwa [show ((x.val+d.h).toNat:ℤ)-d.h=x.val by omega]⟩
  left_inv t := Subtype.ext (show ((t.val:ℤ)-d.h+d.h).toNat=t.val by omega)
  right_inv x := Subtype.ext (show ((x.val+d.h).toNat:ℤ)-d.h=x.val by
    have := x.property.1
    omega)

theorem marker : markerLaw := by
  intro d n v g b h q u D e hb hh r
  obtain ⟨f⟩ := residues _ b (2*h) 1 1 q u r.frame
  exact ⟨((choose r).prodCongr (Equiv.refl Bool)).trans
    ((pair r).trans (f.trans (center hb hh)))⟩

end Ellipse
