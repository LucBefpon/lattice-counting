import Approx.TranslationInterpolation

/-!
# Exact recovery of every selected row of a local table

The table is an arbitrary integer-valued periodic function. Its mean is
computed from one period. The entire recovery uses only three samples
per row, with no matrix inversion or nonrational arithmetic.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup

variable {N E m t : ℕ} {G : ℤ → ℤ}

def mean (m : ℕ) (G : ℤ → ℤ) : ℚ := ((∑ j ∈ range m, G j : ℤ) : ℚ)/m

def readTable (E m : ℕ) (G : ℤ → ℤ) (t : ℕ) : ℚ :=
  (m : ℚ)/2*(∑ j ∈ range m, (second G j : ℚ)*three E m j t)

theorem delta_sum (hg : periodic m G) :
    (∑ j ∈ range m, (second G j : ℚ)) = 0 := by
  have hw : wraps m (fun i : ℤ => (G i : ℚ)) := by
    intro i
    dsimp only; rw [hg]
  have h := transpose_delta (fun i => (G i : ℚ)) (fun _ => 1) hw (fun _ => rfl)
  simpa [second, show (1 : ℚ)-2+1=0 by norm_num] using h

theorem normalized_inversion (hm : 0 < m) (hg : periodic m G) (z : ℕ) :
    -(m : ℚ)/2*(∑ j ∈ range m, (second G j : ℚ)*bern (shift m z j)) =
      (G (-(z : ℤ)) : ℚ)-mean m G := by
  let S := ∑ j ∈ range m, G j
  let H := fun i : ℤ => (m : ℤ)*G i-S
  have hp : periodic m H := by intro i; unfold H; rw [hg]
  have hz : (∑ j ∈ range m, H j) = 0 := by
    unfold H S
    rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,sub_self]
  have he (i : ℤ) : (second H i : ℚ) = (m : ℚ)*(second G i : ℚ) := by
    simp only [H,second,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  have h := rotated_value hm hp hz z
  simp only [he,mul_assoc,←mul_sum] at h
  have hh : ((H (-(z : ℤ))) : ℚ) = (m : ℚ)*G (-(z : ℤ))-(S : ℚ) := by
    simp only [H,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [hh] at h
  have hn := (pos_cast hm).ne'
  change _ = (G (-(z : ℤ)) : ℚ)-(S : ℚ)/m
  field_simp at h ⊢
  linarith only [h]

theorem wrap_many (hg : periodic m G) (hd : m ∣ N) (i : ℤ) :
    G (i+N) = G i := by
  obtain ⟨u,rfl⟩ := hd
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ,Int.natCast_add,←add_assoc,hg,ih]

theorem table_value (hm : 0 < m) (hg : periodic m G) (hE : 3*m ≤ E)
    (hs : E ∣ t+1) (hd : m ∣ N) (ht : t ≤ N) :
    readTable E m G t = G t-mean m G := by
  have hw := wrap_many hg hd (-((↑(N-t : ℕ)) : ℤ))
  rw [show -((↑(N-t : ℕ)) : ℤ)+N = (t : ℤ) by omega] at hw
  unfold readTable
  simp only [three_value hm hE hs hd ht,mul_sub,sum_sub_distrib,←sum_mul,delta_sum hg,
    zero_mul,zero_sub]
  rw [hw,←normalized_inversion hm hg (N-t)]
  ring

end Approx.Translation
