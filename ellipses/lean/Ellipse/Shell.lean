import Ellipse.Root

namespace Ellipse.Data
open Finset
set_option autoImplicit false

variable {d : Data} {t : ℚ} {P : Finset ℕ}

def encode (v : Valid d) (ht : 0 ≤ t) (hu : t ≤ 1)
    (u : d.Roots × Bool) : d.Shell t :=
  ⟨(u.1.val, if u.2 then d.height u.1.val else -d.height u.1.val),
   root_main v ht hu u.1.property (by
     have hh := (height_pos v u.1.property).le
     change |if u.2 then _ else _| = _
     split <;> simp [abs_of_nonneg hh])⟩

theorem shell : shellLaw := by
  intro d t P v ht hu hc hs
  refine ⟨Equiv.ofBijective (encode v ht hu) ⟨?_,?_⟩⟩
  · rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ h
    have hxy : x = y := congrArg (fun z : d.Shell t => z.val.1) h
    subst y
    have hi := congrArg (fun z : d.Shell t => z.val.2) h
    have hp := height_pos v hx
    cases i <;> cases j <;> first | rfl | simp [encode] at hi; omega
  · rintro ⟨⟨x,y⟩,hm⟩
    obtain ⟨hr,hh⟩ := main_root v ht hm (guard d t P v ht hu hc hs x y hm)
    change |y| = d.height x at hh
    by_cases hp : 0 ≤ y
    · rw [abs_of_nonneg hp] at hh
      exact ⟨(⟨x,hr⟩,true),Subtype.ext (Prod.ext rfl hh.symm)⟩
    · rw [abs_of_neg (lt_of_not_ge hp)] at hh
      exact ⟨(⟨x,hr⟩,false),Subtype.ext (Prod.ext rfl (show -d.height x = y by omega))⟩

end Ellipse.Data
