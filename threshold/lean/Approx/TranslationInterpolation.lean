import Approx.TranslationLong
import Lookup.Table

/-!
# A selector and exact quadratic interpolation of shifted samples

The selector makes every phase at t+1 integral apart from a common
term. The other three samples all lie on one quadratic cell, including
its endpoints. The formula holds for all rational coefficients.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup

variable {m E N t : ℕ}

def difference (r : ℚ) (t : ℕ) : ℚ :=
  bern (r*(t+1 : ℚ))-bern (r*(t : ℚ))

theorem bern_integer (x : ℚ) (u : ℤ) : bern (x+u) = bern x :=
  congrArg quad (Int.fract_add_intCast _ _)

theorem bern_even (x : ℚ) : bern (-x) = bern x := by
  have h := Int.fract_nonneg x
  have h' := Int.fract_lt_one x
  rw [show -x = 1-Int.fract x+((↑(-⌊x⌋-1 : ℤ)) : ℚ) by
    rw [Int.cast_sub,Int.cast_neg,Int.cast_one,Int.fract]; ring,
    bern_integer, bern_closed (by linarith) (by linarith)]
  unfold bern quad
  ring

theorem selected_difference (_hm : 0 < m) (hE : 0 < E) (hs : E ∣ t+1) (d : ℤ) :
    difference (1/(m : ℚ)+d/E) t =
      bern (((t : ℚ)+1)/m)-bern ((t : ℚ)/m-d/E) := by
  obtain ⟨u,hu⟩ := hs
  have ht : (t : ℚ)+1=E*(u : ℚ) := by exact_mod_cast hu
  have he : (d : ℚ)/E*((t : ℚ)+1) = (↑(d*u : ℤ) : ℚ) := by
    rw [ht,Int.cast_mul,Int.cast_natCast,← mul_assoc,div_mul_cancel₀ _ (pos_cast hE).ne']
  have h₁ : (1/(m : ℚ)+d/E)*((t : ℚ)+1) =
      ((t : ℚ)+1)/m+((↑(d*u : ℤ)) : ℚ) := by rw [← he]; ring
  have h₂ : (1/(m : ℚ)+d/E)*(t : ℚ) =
      (t : ℚ)/m-d/E+((↑(d*u : ℤ)) : ℚ) := by rw [← he]; ring
  rw [difference,h₁,h₂,bern_integer,bern_integer]

theorem interpolation_cell (hm : 0 < m) (hE : 3*m ≤ E) (z j : ℕ) (α : ℚ)
    (hl : 0 ≤ α) (hu : α ≤ 3) :
    bern (shift m z j+α/E) =
      quad ((↑((z+j)%m : ℕ) : ℚ)/m+α/E) := by
  have hp := pos_cast hm
  have he : (3 : ℚ)*m ≤ E := by exact_mod_cast hE
  have he' : (0 : ℚ) < E := by linarith
  have hr := Nat.mod_lt (z+j) hm
  have hr' : (↑((z+j)%m : ℕ) : ℚ)+1 ≤ m := by exact_mod_cast hr
  have hα : α/E ≤ 1/(m : ℚ) := by
    rw [div_le_div_iff₀ he' hp]
    linarith only [he,mul_le_mul_of_nonneg_right hu hp.le]
  have h₁ : (↑((z+j)%m : ℕ) : ℚ)/m+α/E ≤ 1 := by
    have h := (div_le_one hp).mpr hr'
    rw [add_div] at h
    exact (add_le_add le_rfl hα).trans h
  have h₂ : 0 ≤ (↑((z+j)%m : ℕ) : ℚ)/m+α/E :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) (div_nonneg hl he'.le)
  have hi := remove_period hm (z+j) 0
  simp only [add_zero] at hi
  rw [shift,← Nat.cast_add,hi,add_right_comm,bern,Int.fract_add_natCast]
  exact bern_closed h₂ h₁

theorem reflected (hm : 0 < m) (hd : m ∣ N) (ht : t ≤ N) (s : ℚ) :
    bern ((t : ℚ)/m-s) = bern ((↑(N-t : ℕ) : ℚ)/m+s) := by
  obtain ⟨u,hu⟩ := hd
  have he : (N : ℚ)/m=u := by
    rw [hu,Nat.cast_mul,mul_div_cancel_left₀ _ (pos_cast hm).ne']
  rw [Nat.cast_sub ht,sub_div,he, ← bern_even ((t : ℚ)/m-s)]
  rw [show (u : ℚ)-(t : ℚ)/m+s = -((t : ℚ)/m-s)+u by ring]
  exact (congrArg quad (Int.fract_add_natCast _ _)).symm

def interpolate (α x y z : ℚ) : ℚ :=
  (α+1)*(α+2)/2*x-α*(α+2)*y+α*(α+1)/2*z

theorem interpolate_quad (c x α h : ℚ) :
    interpolate α (c-quad (x+α*h)) (c-quad (x+(α+1)*h))
      (c-quad (x+(α+2)*h)) = c-quad x := by
  unfold interpolate quad
  ring

def node (E m j : ℕ) : ℤ := ⌈(E : ℚ)*j/m⌉

def offset (E m j : ℕ) : ℚ := (node E m j : ℚ)-(E : ℚ)*j/m

def three (E m j t : ℕ) : ℚ :=
  let d := node E m j
  let D := fun e : ℤ => difference (1/(m : ℚ)+e/E) t
  interpolate (offset E m j) (D d) (D (d+1)) (D (d+2))

theorem three_value (hm : 0 < m) (hE : 3*m ≤ E) (hs : E ∣ t+1)
    (hd : m ∣ N) (ht : t ≤ N) (j : ℕ) :
    three E m j t = bern (((t : ℚ)+1)/m) - bern (shift m (N-t) j) := by
  let α := offset E m j
  let c := bern (((t : ℚ)+1)/m)
  let z := N-t
  let x := (↑((z+j)%m : ℕ) : ℚ)/m
  have he : 0 < E := by omega
  have ha : 0 ≤ α := sub_nonneg.mpr (Int.le_ceil _)
  have ha' : α < 1 := by
    unfold α offset node
    linarith only [Int.ceil_lt_add_one ((E : ℚ)*j/m)]
  have h (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2) :
      difference (1/(m : ℚ)+(↑(node E m j+i : ℤ) : ℚ)/E) t =
        c-quad (x+(α+i)*(E : ℚ)⁻¹) := by
    have hl : (0 : ℚ) ≤ i := by exact_mod_cast hi
    have hu : (i : ℚ) ≤ 2 := by exact_mod_cast hi'
    have hh : (↑(N-t : ℕ) : ℚ)/m+(↑(node E m j+i : ℤ) : ℚ)/E =
        shift m z j+(α+i)/E := by
      have hh := (pos_cast he).ne'
      have hh' := (pos_cast hm).ne'
      unfold shift z α offset
      rw [Int.cast_add]
      field_simp
      ring
    rw [selected_difference hm he hs,reflected hm hd ht,hh,
      interpolation_cell hm hE z j (α+i) (by linarith) (by linarith),div_eq_mul_inv (α+i)]
  have h₀ := h 0 le_rfl (by decide)
  have h₁ := h 1 (by decide) (by decide)
  have h₂ := h 2 (by decide) le_rfl
  rw [add_zero,Int.cast_zero,add_zero] at h₀
  rw [Int.cast_one] at h₁
  rw [Int.cast_ofNat] at h₂
  have hz := interpolation_cell hm hE z j 0 le_rfl (by decide)
  rw [zero_div,add_zero,add_zero] at hz
  unfold three
  dsimp only
  rw [h₀,h₁,h₂,interpolate_quad,hz]

end Approx.Translation
