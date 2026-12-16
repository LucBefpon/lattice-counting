import Conic.Network
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Conic
set_option autoImplicit false
open Finset
open scoped Classical

variable {k n L : ℕ} {G : Gr n} {P : Site k n → ℕ} {v : Choice k n}

theorem positive (hp : ∀ x, 0 < P x) (s : Finset (Site k n)) :
    0 < ∏ x ∈ s, P x :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun x _ => (hp x).ne')

theorem own (v : Choice k n) (i : Pos k) : site v i ∈ hits v :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem divides (G : Gr n) (P : Site k n → ℕ) (v : Choice k n) (i : Pos k) :
    shared G P v ∣ mass G P (site v i) :=
  Finset.gcd_dvd (mem_univ i)

theorem global_factor (G : Gr n) (P : Site k n → ℕ) (x : Site k n) :
    mass G P x ∣ global P :=
  prod_dvd_prod_of_subset _ _ _ (subset_univ (neighbourhood G x))

theorem avoid (hp : independent P) (i : Pos k) {x : Site k n}
    (hx : ¬ near G (site v i) x) : Nat.Coprime (shared G P v) (P x) := by
  apply Nat.Coprime.of_dvd_left (divides G P v i)
  apply Nat.coprime_prod_left_iff.mpr
  intro y hy
  apply hp
  intro e
  subst y
  exact hx (mem_filter.mp hy).2

theorem bounded (hp : independent P) (G : Gr n) (v : Choice k n) :
    shared G P v ∣ total P v := by
  have hc : Nat.Coprime (shared G P v) (∏ x ∈ univ \ hits v, P x) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    apply avoid hp x.1
    intro he
    apply (mem_sdiff.mp hx).2
    have hx' : site v x.1 = x := Prod.ext rfl (he.1 rfl)
    rw [←hx']
    exact own v _
  apply hc.dvd_of_dvd_mul_right
  rw [total, mul_comm,prod_sdiff (subset_univ _)]
  exact dvd_trans (divides G P v 0) (global_factor G P _)

theorem adjacent (h : clique G v) (i j : Pos k) : near G (site v i) (site v j) :=
  ⟨fun he => congrArg v he,h i j,h j i⟩

theorem exact_factor (hp : independent P) (h : clique G v) : shared G P v = total P v := by
  apply Nat.dvd_antisymm (bounded hp G v)
  apply Finset.dvd_gcd
  intro i _
  apply prod_dvd_prod_of_subset
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_univ _,adjacent h i j⟩

theorem root_pos (hp : ∀ x, 0 < P x) (G : Gr n) (v : Choice k n) : 0 < shared G P v := by
  have h := positive hp (neighbourhood G (site v 0))
  exact Nat.pos_of_dvd_of_pos (divides G P v 0) h

theorem missing (hp : independent P) (hb : ∀ x, L < P x)
    (h : ¬clique G v) : L * shared G P v < total P v := by
  have h0 : ∀ x, 0 < P x := fun x => lt_of_le_of_lt (Nat.zero_le L) (hb x)
  unfold clique at h
  push Not at h
  obtain ⟨i,j,hij,hn⟩ := h
  have he : ¬near G (site v i) (site v j) := fun hu => hn (hu.2.1 hij).1 (hu.2.1 hij).2
  have hd : P (site v j) * shared G P v ∣ total P v :=
    (avoid hp i he).symm.mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem P (own v j)) (bounded hp G v)
  exact (Nat.mul_lt_mul_of_pos_right (hb _) (root_pos h0 G v)).trans_le
    (Nat.le_of_dvd (positive h0 (hits v)) hd)

theorem label_test : labelLaw := by
  intro k n L G P v hL hb hp
  have h0 := root_pos (fun x => lt_of_le_of_lt (Nat.zero_le L) (hb x)) G v
  refine ⟨h0,bounded hp G v,⟨exact_factor hp,?_⟩,missing hp hb⟩
  intro ht
  by_contra hn
  have he := missing hp hb hn
  rw [←ht] at he
  exact (Nat.le_mul_of_pos_left _ hL).not_gt he

end Conic
