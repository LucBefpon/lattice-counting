import Ellipse.Marker
import Ellipse.Shell

namespace Ellipse
open Finset
set_option autoImplicit false

theorem solve : solveLaw := by
  intro d n v g b h q u D e t P hb hh r a ht hu hc hs
  obtain ⟨f⟩ := marker d n v g b h q u D e hb hh r
  obtain ⟨k⟩ := Data.shell d t P a ht hu hc hs
  exact ⟨(f.prodCongr (Equiv.refl Bool)).trans k⟩

end Ellipse
