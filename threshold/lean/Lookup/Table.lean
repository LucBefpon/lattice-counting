import Lookup.Delta

/-! Read back each prescribed table value from a single shifted sum. -/

namespace Lookup
set_option autoImplicit false
open Finset

variable {m : ℕ} {G : ℤ → ℤ} {Q : ℕ → ℕ} {C : ℤ}

theorem point_recovery (hm : 0 < m) (f : ℤ → ℚ) (hf : wraps m f)
    (hz : (∑ i ∈ range m, f i) = 0) :
    (∑ i ∈ range m, (f ((i : ℤ)+1) - 2*f i + f ((i : ℤ)-1))*cyc m i) =
      -(f 0 * (2/(m : ℚ))) := by
  have h : wraps m (cyc m) := cyc_period hm
  rw [transpose_delta f (cyc m) hf h]
  calc
    _ = ∑ i ∈ range m, f i * (2/(m : ℚ)^2 - if i = 0 then 2/(m : ℚ) else 0) :=
      sum_congr rfl fun i hi => by rw [delta_quad hm i hi]
    _ = _ := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,hz,zero_mul,zero_sub,mul_ite,
        mul_zero,sum_ite_eq',mem_range,ite_eq_left hm,Nat.cast_zero]

theorem rotated_value (hm : 0 < m) (hg : periodic m G)
    (hz : (∑ j ∈ range m, G j) = 0) (z : ℕ) :
    (∑ j ∈ range m, (second G j : ℚ) * bern (shift m z j)) =
      -((G (-(z : ℤ)) : ℚ) * (2/(m : ℚ))) := by
  let f := fun i : ℤ => (G (i-z) : ℚ)
  have hf : wraps m f := by
    intro i
    unfold f
    rw [show i+m-z = i-z+m by omega,hg]
  have h0 : (∑ j ∈ range m, f j) = 0 := by
    rw [←rotate f hf z]
    simpa only [f,add_sub_cancel_right,Int.cast_sum,Int.cast_zero] using
      congrArg (fun n : ℤ => (n : ℚ)) hz
  let d := fun i : ℤ => (f (i+1)-2*f i + f (i-1))*cyc m i
  have hd : wraps m d := by
    intro i
    unfold d
    rw [show i+m+1 = i+1+m by omega,show i+m-1 = i-1+m by omega,
      hf,hf,hf,cyc_period hm]
  calc
    _ = ∑ j ∈ range m, d ((j : ℤ)+z) := by
      refine sum_congr rfl fun i _ => ?_
      unfold d f cyc shift second
      rw [show (i : ℤ)+z+1-z = i+1 by omega,show (i : ℤ)+z-1-z = i-1 by omega,
        add_sub_cancel_right,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
        Int.cast_add,Int.cast_natCast,Int.cast_natCast,add_comm (i : ℚ)]
    _ = _ := by
      rw [rotate d hd]
      simpa only [f,zero_sub] using point_recovery hm f hf h0

theorem signal_read (hm : 0 < m) (hg : periodic m G)
    (hz : (∑ j ∈ range m, G j) = 0)
    (hc : ∀ j, (Q j : ℤ) = C - m * second G j) (z : ℕ) :
    signal m z Q 0 m = (C : ℚ) * bern 0 / m + 2 * (G (-(z : ℤ)) : ℚ) := by
  have hp := (pos_cast hm).ne'
  have hb : (∑ i ∈ range m, bern (shift m z i)) = bern 0/m := by
    have h := grid_periodic hm (z : ℚ) (Nat.cast_nonneg z)
    have heq : bern (z : ℚ) = bern 0 := by
      simpa only [zero_add,bern] using congrArg quad (Int.fract_add_natCast (0 : ℚ) z)
    rw [heq] at h
    simpa only [shift,add_comm] using h
  have hq (j : ℕ) : (Q j : ℚ) = (C : ℚ) - (m : ℚ) * (second G j : ℚ) := by
    exact_mod_cast hc j
  unfold signal
  simp only [zero_add,hq,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  rw [hb,rotated_value hm hg hz]
  field_simp
  ring

theorem table : tableStatement := by
  intro m G C Q hm hg hz hq hc z
  obtain ⟨ha,hb,hab⟩ := chain_good Q 0 m
  refine ⟨ha,hb,hab,?_⟩
  have hp := (pos_cast hm).ne'
  have endeq : endpt m z 0 m = ((z : ℚ)+1)/m + 1 := by
    simp only [endpt,shift,zero_add,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have h := chain_eval hm hq z 0 m
  dsimp only at h ⊢
  rw [endeq,signal_read hm hg hz hc] at h
  have e : shift m z 0 = (z : ℚ)/m := by simp [shift]
  rw [e] at h
  simp only [tooth,bern,Int.fract_add_one] at h ⊢
  linarith only [h]

end Lookup
