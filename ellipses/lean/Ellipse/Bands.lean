import Ellipse.Columns

namespace Ellipse
open Finset
set_option autoImplicit false

open Data

variable {J : Finset ℤ} {d : Data} {K M : ℤ} {δ : ℚ}

theorem low_band (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) (g i))
    (hy : ∀ i ∈ J, g i < d.L^3) :
    (J.card:ℤ)*K ≤ 132*d.b*d.H*M := by
  have hm := fibers (J := J) (D := d.A) (B := 132*d.b*d.H*M) g (by
    intro y h
    have hp : ∀ i ∈ J.filter (fun i => g i = y), hit d δ M i (f i) y := by
      intro i hi
      obtain ⟨ha,he⟩ := mem_filter.mp hi
      exact he ▸ hh i ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact small_y G hl hr f hp (hy j hj))
  have hu : ((J.image g).card:ℤ) ≤ d.L^3 := by
    apply bounded _ (pow_pos G.Lpos _).le
    intro y h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hh i hi).2.2.2.1,hy i hi⟩
  have ht : K*d.L^3 ≤ d.A := by
    have hs : K ≤ d.L := by rw [G.cut]; nlinarith only [G.pos]
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hs (pow_pos G.Lpos 3).le,
      pow_pos G.Lpos 4]
  have hp : 0 ≤ 132*d.b*d.H*M :=
    mul_nonneg (mul_nonneg (by have := G.valid.bpos; omega) (hpos G.valid).le) G.positive.le
  apply le_of_mul_le_mul_right _ (pow_pos G.Lpos 3)
  linarith only [hm,mul_le_mul_of_nonneg_right hu hp,
    mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg J.card)]

theorem first_band (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) (g i))
    (hy : ∀ i ∈ J, d.L^3 ≤ g i) (hx : ∀ i ∈ J, f i < K^3) :
    (J.card:ℤ)*K ≤ 33*d.b*d.H*M := by
  have hp : 0 < K := G.pos
  have hm := fibers (J := J) (D := d.L^2) (B := 33*d.H*M) f (by
    intro x h
    have h₁ := (fiber_column G hl hr f g hh hy h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact h₁ (hx j hj))
  have hu : ((J.image f).card:ℤ) ≤ K^3 := by
    apply bounded _ (pow_pos hp _).le
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hh i hi).2.2.1,hx i hi⟩
  have hn : 0 ≤ d.H*M := mul_nonneg (hpos G.valid).le G.positive.le
  have hv := le_mul_of_one_le_left hn (show 1 ≤ d.b from G.valid.bpos)
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  rw [G.cut] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right hu hn,
    mul_le_mul_of_nonneg_right hv (pow_pos hp 3).le]

theorem final_band (G : Grid d K M) (hl : 0 ≤ δ) (hr : δ ≤ 1)
    (f g : ℤ → ℤ) (hh : ∀ i ∈ J, hit d δ M i (f i) (g i))
    (hy : ∀ i ∈ J, d.L^3 ≤ g i) (hx : ∀ i ∈ J, K^3 ≤ f i) :
    (J.card:ℤ)*K ≤ 561*d.b*d.H*M := by
  have hm := fibers (J := J) (D := d.L^3) (B := 33*d.H*M) f (by
    intro x h
    have h₁ := (fiber_column G hl hr f g hh hy h).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact h₁ (hx j hj))
  have hb := G.valid.bpos
  have ht : 1 ≤ d.b*d.L^2 := one_le_mul_of_one_le_of_one_le hb (lb G.valid)
  have hu : ((J.image f).card:ℤ) ≤ 17*d.b*d.L^2 := by
    have h₁ : 0 ≤ 16*d.b*d.L^2+1 := by linarith only [ht]
    have h₂ : ((J.image f).card:ℤ) ≤ 16*d.b*d.L^2+1 := by
      apply bounded _ h₁
      intro x h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨(hh i hi).2.2.1,top G hl hr (hh i hi)⟩
    linarith only [ht,h₂]
  have hn : 0 ≤ d.H*M := mul_nonneg (hpos G.valid).le G.positive.le
  have hs : K ≤ d.L := by rw [G.cut]; nlinarith only [G.pos]
  have hw := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (Int.natCast_nonneg J.card) (sq_nonneg d.L))
  apply le_of_mul_le_mul_right _ (pow_pos G.Lpos 2)
  linarith only [hm,hw,mul_le_mul_of_nonneg_right hu hn]

end Ellipse
