import Conic.Labels
import Conic.Certificate
import Conic.Away
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

namespace Conic
set_option autoImplicit false
open Finset

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k} {v : Choice k n}

theorem index_lt (u : Fin n) : index u < length n := by unfold index length; omega

theorem index_injective : Function.Injective (index (n:=n)) := by
  intro i j e
  unfold index at e
  exact Fin.ext (by omega)

theorem first_index (b : Seq) (u : Fin n) :
    first b (index u) = b (index u+1) := by
  rw [first,index,pow_mul]
  simp

theorem Ready.positive (h : Ready G D) (a : Site k n) : 0 < D.P a :=
  lt_of_le_of_lt (Nat.zero_le _) (h.bounds a).1

theorem Ready.mass (h : Ready G D) (a : Site k n) : 0 < mass G D.P a :=
  Conic.positive h.positive (neighbourhood G a)

theorem Ready.population (h : Ready G D) : 0 < global D.P :=
  Conic.positive h.positive univ

theorem Ready.modulus (h : Ready G D) : 0 < D.M := by
  have hq : (0:ℤ) < global D.P := by exact_mod_cast h.population
  exact (mul_pos (mul_pos (by decide) h.digit) hq).trans h.radix

theorem Ready.g (h : Ready G D) (v : Choice k n) : 0 < (shared G D.P v : ℤ) := by
  exact_mod_cast (root_pos h.positive G v)

theorem Ready.cap (h : Ready G D) : budget D ≤ upper D := by
  have hw := h.scale
  exact le_mul_of_one_le_left (by unfold budget; positivity) h.large

theorem hits_count (v : Choice k n) : (hits v).card = k+1 := by
  have hi : Function.Injective (site v) := fun _ _ he => congrArg Prod.fst he
  rw [hits,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem sizes (h : Ready G D) (v : Choice k n) :
    (D.L : ℤ)^(k+1) ≤ (total D.P v : ℤ) ∧
    (total D.P v : ℤ) ≤ (D.V : ℤ)^(k+1) := by
  have a := Finset.prod_le_prod (s:=hits v) (f:=fun _ => D.L) (g:=D.P)
    (fun i _ => (h.bounds i).1.le)
  have b := Finset.prod_le_prod (s:=hits v) (g:=fun _ => D.V) (f:=D.P)
    (fun i _ => (h.bounds i).2)
  rw [prod_const,hits_count] at a b
  unfold total
  exact_mod_cast And.intro a b

def along (D : Book k n) (x : Point k) (v : Choice k n) (r : Pos k → ℤ) : Prop :=
  ∀ i, 0 < r i ∧
    (x i).1 = r i * first (D.b i) (index (v i)) ∧
    (x i).2 = r i * D.p i (index (v i)+1)

def ratio (G : Gr n) (D : Book k n) (v : Choice k n) (r : Pos k → ℤ) (t : ℤ) : Prop :=
  ∀ i, r i * (shared G D.P v : ℤ) = t * (mass G D.P (site v i) : ℤ)

theorem local_product {r : Pos k → ℤ} (a : along D x v r) (i : Pos k) :
    (x i).1 * (x i).2 = (r i)^2 * price (D.b i) (D.p i) (index (v i)) := by
  rw [(a i).2.1,(a i).2.2,first_index,price]
  ring

theorem scaled {r : Pos k → ℤ} {t : ℤ} (a : along D x v r) (b : ratio G D v r t) (i : Pos k) :
    (x i).1 * (x i).2 * (shared G D.P v : ℤ)^2 = t^2 * amount G D (site v i) := by
  rw [local_product a i,amount]
  change r i^2 * price (D.b i) (D.p i) (index (v i)) * (shared G D.P v : ℤ)^2 =
    t^2 * (price (D.b i) (D.p i) (index (v i)) * (mass G D.P (site v i) : ℤ)^2)
  calc
    _ = (r i * (shared G D.P v : ℤ))^2 * price (D.b i) (D.p i) (index (v i)) := by ring
    _ = _ := by rw [b i]; ring

end Conic
