import Guards.Geometry

/-!
# The exact lattice width of an active interval

For a label and integer height below the dilation, every offset in the
predicted interval gives a point of the stated box. Translating that
interval to an initial segment computes its cardinality.
-/

namespace Guards
open Finset
set_option autoImplicit false
variable {n k m z : ℕ}

private theorem point_of_offset (i : Fin n) (h : Fin m) (v : ℤ)
    (hv : -radius k m z h.val ≤ v ∧ v ≤ radius k m z h.val) :
    ∃ p : Cell n k m, height p i = h.val ∧ offset p i = v := by
  let S := scale k m
  let a := index i
  let x := 2*S*a+v
  let y := a*x-S*a^2+h.val
  have hs : 3*(m : ℤ) ≤ S := scale_lower k m
  have hs0 : 0 ≤ S := by omega
  have ha : 2 ≤ a ∧ a ≤ 2*(n : ℤ) := by unfold a index; omega
  have ha0 : 0 ≤ a := by omega
  have hr : radius k m z h.val ≤ S + h.val := radius_low k z (by omega)
  have hlo : S*a ≤ x := by
    have t := mul_le_mul_of_nonneg_left ha.1 hs0
    rw [show x = S*a+S*a+v by unfold x; ring]
    omega
  have hx0 : 0 ≤ x := (mul_nonneg hs0 ha0).trans hlo
  have hxm : x ≤ (Xmax n k m : ℤ) := by
    have t := mul_le_mul_of_nonneg_left ha.2 hs0
    rw [show (Xmax n k m : ℤ) = 2*(S*(2*n))+2*S by
          simp only [Xmax,S,scale,Int.natCast_mul,Int.natCast_add,Nat.cast_ofNat,Int.natCast_one]
          ring, show x = 2*(S*a)+v by unfold x; ring]
    omega
  have hy0 : 0 ≤ y := by
    have t := mul_le_mul_of_nonneg_left hlo ha0
    rw [show a*(S*a) = S*a^2 by ring] at t
    unfold y
    omega
  have hym : y ≤ (Ymax n k m : ℤ) := by
    have t := mul_le_mul_of_nonneg_right (show a ≤ 2*(n : ℤ)+1 by omega) hx0
    have u := mul_le_mul_of_nonneg_left hxm (show 0 ≤ 2*(n : ℤ)+1 by omega)
    have b := mul_nonneg hs0 (show 0 ≤ a^2 by rw [sq]; exact mul_nonneg ha0 ha0)
    simp only [Ymax,Int.natCast_mul,Int.natCast_add,Nat.cast_ofNat,Int.natCast_one]
    unfold y
    omega
  refine ⟨(⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩), ?_, ?_⟩
  · change (y.toNat : ℤ) - a * (x.toNat : ℤ) + S*a^2 = h.val
    rw [Int.toNat_of_nonneg hx0,Int.toNat_of_nonneg hy0]
    unfold y
    ring
  · change (x.toNat : ℤ) - 2*S*a = v
    rw [Int.toNat_of_nonneg hx0]
    unfold x
    ring

def lowCells (k z : ℕ) (i : Fin n) (h : Fin m) : Finset (Cell n k m) :=
  univ.filter (fun p => block z p ∧ height p i = h.val)

private theorem offset_bounds {i : Fin n} {h : Fin m} {p : Cell n k m}
    (hp : p ∈ lowCells k z i h) :
    -radius k m z h.val ≤ offset p i ∧ offset p i ≤ radius k m z h.val := by
  obtain ⟨a,b⟩ := (mem_filter.mp hp).2
  rw [← b]
  exact (a i).2.2.2

theorem width (hz : z ≤ k) (i : Fin n) (h : Fin m) :
    ((lowCells k z i h).card : ℤ) = 2*radius k m z h.val+1 := by
  let R := radius k m z h.val
  have hr : 0 ≤ R := radius_nonneg hz (by omega)
  have bij : (lowCells k z i h).card = (range (2*R+1).toNat).card := by
    refine card_bij (fun p _ => (offset p i + R).toNat) ?_ ?_ ?_
    · intro p hp
      have t := offset_bounds hp
      apply mem_range.mpr
      omega
    · intro p hp q hq he
      have t := offset_bounds hp
      have u := offset_bounds hq
      have v : offset p i = offset q i := by omega
      have w := ((mem_filter.mp hp).2.2).trans ((mem_filter.mp hq).2.2).symm
      unfold offset at v
      have hx : p.1 = q.1 := by apply Fin.ext; omega
      refine Prod.ext hx (Fin.ext ?_)
      unfold height slack at w
      rw [hx] at w
      omega
    · intro j hj
      have t := mem_range.mp hj
      obtain ⟨p,hh,ho⟩ := point_of_offset (k := k) (z := z) i h ((j : ℤ)-R)
        (by omega)
      refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_,hh⟩,by omega⟩
      rw [block_at_low z (i := i) (by omega),hh,ho]
      omega
  rw [bij,card_range,Int.toNat_of_nonneg (by omega)]

end Guards
