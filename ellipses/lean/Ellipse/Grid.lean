import Ellipse.Bands
import Mathlib.Tactic.Choose

namespace Ellipse
open Finset
set_option autoImplicit false

open Data
open scoped Classical
variable {J : Finset ℤ} {d : Data} {K M : ℤ} {δ : ℚ}

theorem partition (J : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
    ((J.filter p).card:ℤ)+((J.filter fun j => ¬p j).card:ℤ) = (J.card:ℤ) := by
  exact_mod_cast card_filter_add_card_filter_not (s := J) p

theorem upper_band (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) (g i))
    (hy : ∀ i ∈ J, d.L^3 ≤ g i) : (J.card:ℤ)*K ≤ 594*d.b*d.H*M := by
  let p := fun i => f i < K^3
  have hu := first_band G hl hr f g (J := J.filter p)
    (fun i hi => hh i (mem_filter.mp hi).1) (fun i hi => hy i (mem_filter.mp hi).1)
    (fun _ hi => (mem_filter.mp hi).2)
  have hv := final_band G hl hr f g (J := J.filter fun i => ¬ p i)
    (fun i hi => hh i (mem_filter.mp hi).1) (fun i hi => hy i (mem_filter.mp hi).1)
    (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
  rw [← partition J p,add_mul]
  linarith only [hu,hv]

theorem all_bands (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) (g i)) :
    (J.card:ℤ)*K ≤ 1000*d.b*d.H*M := by
  let p := fun i => g i < d.L^3
  have hu := low_band G hl hr f g (J := J.filter p)
    (fun i hi => hh i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have hv := upper_band G hl hr f g (J := J.filter fun i => ¬ p i)
    (fun i hi => hh i (mem_filter.mp hi).1) (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
  rw [← partition J p,add_mul]
  linarith only [hu,hv,mul_pos (mul_pos G.valid.bpos (hpos G.valid)) G.positive]

theorem grid : gridLaw := by
  intro d K M δ G hl hr
  have hx (j : ℤ) : ∃ x y : ℤ, j ∈ bad d M δ → hit d δ M j x y := by
    by_cases hj : j ∈ bad d M δ
    · obtain ⟨x,y,h⟩ := (mem_filter.mp hj).2
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨0,0,fun h => False.elim (hj h)⟩
  choose f g hf using hx
  exact all_bands G hl hr f g hf

end Ellipse
