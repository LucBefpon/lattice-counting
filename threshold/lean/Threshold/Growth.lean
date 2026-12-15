import Threshold.LevelStatement
import Threshold.Block

/-! New representations without the smallest coin, counted by an injection. -/

namespace Threshold
set_option autoImplicit false
open Finset

variable {N b c T t y : ℤ} {D : ℕ}

def shift (j : ℤ) (x : Coins) : Coins := (x.1+j, x.2)

theorem shift_injective (j : ℤ) : Function.Injective (shift j) := by
  rintro ⟨h,w,v⟩ ⟨h',w',v'⟩ eq
  simpa only [shift,Prod.mk.injEq,add_left_inj] using eq

theorem shift_mem (hn : 0 < N) (hb : 0 < b) (hc : 0 < c)
    {j : ℤ} (hj : 0 ≤ j) (hy : y = t+N*j)
    {x : Coins} (hx : x ∈ coins N b c t) : shift j x ∈ coins N b c y := by
  rw [coin_mem hn hb hc] at hx ⊢
  refine ⟨add_nonneg hx.1 hj, hx.2.1, hx.2.2.1, ?_⟩
  simp only [shift]
  rw [hy,← hx.2.2.2]
  ring

theorem increase (hn : 0 < N) (hb : 0 < b) (hc : 0 < c)
    {j : ℤ} (hj : 0 ≤ j) (hy : y = t+N*j) :
    multiplicity N b c t ≤ multiplicity N b c y := by
  unfold multiplicity
  exact Int.ofNat_le.mpr (card_le_card_of_injOn (shift j)
    (fun _ hx => shift_mem hn hb hc hj hy hx) (shift_injective j).injOn)

/-- The count grows by at least D in one step past Dbc. -/
theorem growth (hn : 0 < N) (hb : 0 < b) (hc : 0 < c) (hcop : IsCoprime c b)
    (hsize : (D : ℤ)*b*c ≤ y) :
    multiplicity N b c (y-N) + D ≤ multiplicity N b c y := by
  obtain ⟨v,hv,hv',w,hw⟩ := residues hb hcop y
  let new (i : ℕ) : Coins := (0,w-c*i,v+b*i)
  let old := coins N b c (y-N)
  let one := shift 1
  have fresh (i : ℕ) (hi : i ∈ range D) : new i ∈ coins N b c y := by
    rw [mem_range] at hi
    have hi' : (i : ℤ)+1 ≤ D := by omega
    have le : v+b*(i : ℤ) ≤ (D : ℤ)*b := by
      linarith only [hv',mul_le_mul_of_nonneg_left hi' hb.le]
    have hlow : c*(v+b*(i : ℤ)) ≤ y := by
      have := mul_le_mul_of_nonneg_left le hc.le
      linarith
    rw [coin_mem hn hb hc]
    simp only [new]
    refine ⟨le_rfl,?_,add_nonneg hv (mul_nonneg hb.le (Int.natCast_nonneg i)),?_⟩
    · apply nonneg_of_mul_nonneg_right _ hb
      linarith
    · linarith
  have inj : Function.Injective new := by
    intro i j h
    have e := congrArg (fun p : Coins => p.2.2) h
    simp only [new,add_right_inj] at e
    exact_mod_cast mul_left_cancel₀ hb.ne' e
  have apart : Disjoint (old.image one) ((range D).image new) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,e⟩ := mem_image.mp hy
    have h₁ := (coin_mem hn hb hc p).mp hp
    have h₂ := congrArg Prod.fst e
    simp only [new,one,shift] at h₂
    omega
  have sub : old.image one ∪ (range D).image new ⊆ coins N b c y := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact shift_mem hn hb hc (by decide : (0 : ℤ) ≤ 1)
        (by ring : y = y-N+N*1) hp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact fresh i hi
  have hcard := card_le_card sub
  rw [card_union_of_disjoint apart, card_image_of_injective _ (shift_injective 1),
      card_image_of_injective _ inj,card_range] at hcard
  unfold multiplicity
  exact_mod_cast hcard

end Threshold
