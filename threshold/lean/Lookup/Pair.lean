import Lookup.Reciprocity
import Lookup.ChainStatement
import Mathlib.Data.Nat.GCD.Basic

/-! Combine two consecutive reciprocity steps into one table coefficient. -/

namespace Lookup
set_option autoImplicit false

def Code.good (p : Code) : Prop := 0 < p.a ∧ 0 < p.b ∧ Nat.Coprime p.a p.b

theorem good_combine {p : Code} (h : p.good) (q : ℕ) : (combine q p).good := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [Code.good,combine,Nat.coprime_add_mul_right_right,
    Nat.coprime_add_self_left]
  exact ⟨by omega,by omega,hc⟩

theorem chain_good (Q : ℕ → ℕ) (j n : ℕ) : (chain Q j n).good := by
  induction n generalizing j with
  | zero => simp [chain, Code.good]
  | succ n ih => exact good_combine (ih (j+1)) (Q j)

theorem step (r s q : ℕ) (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s)
    (x y : ℚ) (hx : ∃ z : ℤ, (q : ℚ)*x = z) :
    let a := r+s
    let b := s + q*a
    2 * ded a b x y - (a : ℚ)/b * bern y =
      2 * ded r s (x+y) y - (r : ℚ)/s * bern y +
      (q : ℚ)*bern x - bern y -
      (q : ℚ)/((b : ℚ)*s)*bern ((s : ℚ)*(x+y)+(r : ℚ)*y) := by
  let a := r+s
  let b := s+q*a
  have ha : 0 < a := Nat.add_pos_left hr _
  have hb : 0 < b := Nat.add_pos_left hs _
  have has : Nat.Coprime a s := Nat.coprime_add_self_left.mpr hc
  have hab : Nat.Coprime a b := (Nat.coprime_add_mul_right_right a s q).mpr has
  have e₁ := solution a b x y ha hb hab
  have e₂ := solution s a y x hs ha has.symm
  obtain ⟨z,hz⟩ := hx
  have d₁ : ded b a y x = ded s a y x := by
    rw [euclidean ha s q, hz]
    unfold ded
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [←add_assoc, tooth,Int.fract_add_intCast]
    rfl
  have d₂ : ded a s x y = ded r s (x+y) y := by
    have eq := euclidean hs r 1 y x
    simpa only [one_mul,Nat.cast_one] using eq
  let U := (s : ℚ)*(x+y)+(r : ℚ)*y
  have hU : (a : ℚ)*y+(s : ℚ)*x = U := by
    simp only [a,U,Nat.cast_add]
    ring
  have hV : bern ((b : ℚ)*x+(a : ℚ)*y) = bern U := by
    have e : (b : ℚ)*x+(a : ℚ)*y = U + (((a : ℤ)*z : ℤ) : ℚ) := by
      rw [Int.cast_mul,Int.cast_natCast,←hz,←hU]
      simp only [b,Nat.cast_add,Nat.cast_mul]
      ring
    rw [e,bern,Int.fract_add_intCast]
    rfl
  rw [d₁,hV] at e₁
  rw [d₂,hU] at e₂
  have ha' := (pos_cast ha).ne'
  have hb' := (pos_cast hb).ne'
  have hs' := (pos_cast hs).ne'
  have aa : (a : ℚ) = r + (s : ℚ) := Nat.cast_add _ _
  have bb : (b : ℚ) = s + (q : ℚ)*a := by simp only [b,Nat.cast_add,Nat.cast_mul]
  have e₃ : (b : ℚ)/a * bern x = (s : ℚ)/a * bern x + q * bern x := by
    rw [bb]
    field_simp
  have e₄ : (a : ℚ)/s * bern y = (r : ℚ)/s * bern y + bern y := by
    rw [aa]
    field_simp
  have e₅ : bern U / ((a : ℚ)*b) - bern U / ((s : ℚ)*a) =
      -(q : ℚ)/((b : ℚ)*s)*bern U := by
    field_simp
    rw [bb]
    ring
  change 2 * ded a b x y - (a : ℚ)/b * bern y =
      2 * ded r s (x+y) y - (r : ℚ)/s * bern y +
      (q : ℚ)*bern x - bern y - (q : ℚ)/((b : ℚ)*s)*bern U
  rw [neg_div] at e₅
  linarith only [e₁,e₂,e₃,e₄,e₅]

end Lookup
