import Conic.Quadratic
import Conic.CRT
import Conic.Block
import Mathlib.Algebra.BigOperators.Fin

namespace Conic
set_option autoImplicit false
open Finset
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n}

def weight (k : ℕ) (M : ℤ) (i : Pos k) : ℤ :=
  if i.val < k then M^i.val else -(∑ j : Fin k, M^j.val)

theorem expand (M : ℤ) (y : Pos k → ℤ) :
    word k M (read y) = ∑ i, weight k M i * y i := by
  rw [word,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_castSucc]
  have e (i : Fin k) : read y i.val = y i.castSucc := read_val y i.castSucc
  have f : read y k = y (Fin.last k) := read_val y (Fin.last k)
  simp only [e,f,weight,Fin.val_castSucc,Fin.isLt,ite_true,Fin.val_last,lt_self_iff_false,
    ite_false,mul_sub,sum_sub_distrib,←sum_mul,neg_mul]
  rw [sub_eq_add_neg]

def relation (D : Book k n) (x : Point k) : Option (Pos k) → ℤ
  | none => word k D.M (read fun i => (x i).2)
  | some i => (x i).1 - D.b i 1 * (x i).2

def whole (D : Book k n) : ℤ := ↑(∏ i, modulus D i : ℕ)

def leftCoef (D : Book k n) (i : Pos k) : ℤ := cofactor (modulus D) (some i)
def rightCoef (D : Book k n) (i : Pos k) : ℤ :=
  (cofactor (modulus D) none : ℤ) * weight k D.M i - leftCoef D i * D.b i 1

theorem expand_all (D : Book k n) (x : Point k) :
    ∑ j, (cofactor (modulus D) j : ℤ) * relation D x j =
    ∑ i, (leftCoef D i * (x i).1 + rightCoef D i * (x i).2) := by
  rw [Fintype.sum_option,relation,expand,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [relation,rightCoef,leftCoef]
  ring

def lift (N a : ℤ) : ℤ := a % N + N

theorem lift_congr (N a : ℤ) : lift N a ≡ a [ZMOD N] := by
  unfold Int.ModEq lift
  simp

theorem lift_pos {N : ℤ} (h : 0 < N) (a : ℤ) : 0 < lift N a ∧ lift N a < 2*N := by
  have h1 := Int.emod_nonneg a h.ne'
  have h2 := Int.emod_lt_of_pos a h
  unfold lift
  omega

def packet (D : Book k n) : Form k where
  A i := lift (whole D) (leftCoef D i)
  B i := lift (whole D) (rightCoef D i)
  N := whole D
  U := 4*((k : ℤ)+1)*(budget D + whole D + 1)
  H := upper D + 1

theorem packed_congr (D : Book k n) (x : Point k) :
    linear (packet D) x ≡
    ∑ j, (cofactor (modulus D) j : ℤ) * relation D x j [ZMOD whole D] := by
  rw [linear,expand_all,Int.modEq_iff_dvd,←sum_sub_distrib]
  apply dvd_sum
  intro i _
  exact (((lift_congr _ _).mul_right _).add ((lift_congr _ _).mul_right _)).dvd

theorem compressed (hd : disjoint D) (x : Point k) :
    (packet D).N ∣ linear (packet D) x ↔ ∀ i, (modulus D i : ℤ) ∣ relation D x i := by
  rw [←merge _ hd,←Int.modEq_zero_iff_dvd,←Int.modEq_zero_iff_dvd]
  exact ⟨fun h => (packed_congr D x).symm.trans h,
         fun h => (packed_congr D x).trans h⟩

end
end Conic
