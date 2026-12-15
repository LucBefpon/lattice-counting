import Approx.TranslationSelector
import Upper.Projections

/-!
# Free digits at unit spacing

A single negative quotient of magnitude w p² reads the residue of the
sample modulo p with weight w. There is no common scale on these terms.
They are appended to the list for the local tests.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup Threshold

variable {N E U : ℕ} {d : InputDigit} {ds : List InputDigit}

def digitTerm (N : ℕ) (d : InputDigit) : Term :=
  (N/d.modulus,-((↑(d.weight*d.modulus^2 : ℕ)) : ℤ))

def digitCenter (ds : List InputDigit) : ℕ :=
  (ds.map (fun d => d.weight*(d.modulus/2))).sum

theorem digit_allowed (h : validDigits N ds) : allowed N (ds.map (digitTerm N)) := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ho,hp,hw⟩ := h d hd
  have hz : 0 < d.modulus := by omega
  have hh := Nat.mul_pos hw (pow_pos hz 2)
  simp only [digitTerm,Int.natAbs_neg,Int.natAbs_natCast]
  exact ⟨by omega,Upper.Projections.restore (Nat.div_mul_cancel hp) d.weight⟩

theorem digit_contribution (hN : 0 < N) (ho : d.modulus%2=1)
    (hd : d.modulus ∣ N) (t : ℕ) :
    wave N t [digitTerm N d] =
      (d.weight : ℚ)*(↑(d.modulus/2 : ℕ) : ℚ)-d.weight*(↑(t%d.modulus : ℕ) : ℚ) := by
  have hm : 0 < d.modulus := by omega
  have hh : (d.modulus : ℚ) = 2*(↑(d.modulus/2 : ℕ) : ℚ)+1 := by
    exact_mod_cast (show d.modulus = 2*(d.modulus/2)+1 by omega)
  have h₀ : wave N t [digitTerm N d] =
      -((d.weight : ℚ)*d.modulus^2)*difference ((↑(N/d.modulus : ℕ) : ℚ)/N) t/2 := by
    simp only [wave,digitTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,difference]
    rw [show (↑(N/d.modulus : ℕ) : ℚ)/N*(t+1 : ℚ) =
          (↑(N/d.modulus : ℕ) : ℚ)*((t+1 : ℚ)/N) by ring,
        show (↑(N/d.modulus : ℕ) : ℚ)/N*t =
          (↑(N/d.modulus : ℕ) : ℚ)*((t : ℚ)/N) by ring]
  rw [h₀,inverse_rate hN hd,selector_value hm]
  have hp := (pos_cast hm).ne'
  field_simp
  linarith only [congrArg (fun z : ℚ => z*d.weight) hh]

theorem digits_value (hN : 0 < N) (h : validDigits N ds) (t : ℕ) :
    wave N t (ds.map (digitTerm N)) = digitCenter ds-(address ds t : ℚ) := by
  induction ds with
  | nil => simp [wave,digitCenter,address]
  | cons d ds ih =>
    obtain ⟨ho,hd,_⟩ := h d (by simp)
    have hx := ih (fun d hd => h d (by simp [hd]))
    rw [List.map_cons,show digitTerm N d::ds.map (digitTerm N) =
      [digitTerm N d]++ds.map (digitTerm N) from rfl,wave_append,digit_contribution hN ho hd,hx]
    simp only [digitCenter,address,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
    ring

theorem digits_integral (hN : 0 < N) (h : validDigits N ds) :
    integral N (ds.map (digitTerm N)) := by
  intro t _
  exact ⟨(digitCenter ds : ℤ)-address ds t,by
    rw [digits_value hN h,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]⟩

def readout (N E : ℕ) (xs : List LocalTable) (ds : List InputDigit)
    (G : ℕ) (H : ℤ) (ys : List Term) : Prop :=
  N^2 ≤ G ∧ ys.length ≤ rows xs*3+1+ds.length ∧ allowed N ys ∧ integral N ys ∧
  ∀ t : ℕ, t < N →
    (E ∣ t+1 → wave N t ys = H+(G : ℚ)*testScore xs t-address ds t) ∧
    (¬ E ∣ t+1 → wave N t ys ≤ H-(G : ℚ)-address ds t)

theorem table_readout (hN : 0 < N) (hd : E ∣ N) (xs : List LocalTable)
    (hx : validTables N E xs) (h : validDigits N ds) :
    ∃ (G : ℕ) (H : ℤ) (ys : List Term), readout N E xs ds G H ys := by
  obtain ⟨U,H,ys,hu,hl,ha,hi,he⟩ := table_terms hN hd xs hx
  refine ⟨N^2*U,H+digitCenter ds,ys++ds.map (digitTerm N),Nat.le_mul_of_pos_right _ hu,
    by rw [List.length_append,List.length_map]; omega,list_allowed ha (digit_allowed h),
    list_integral hi (digits_integral hN h),?_⟩
  intro t ht
  rw [wave_append,digits_value hN h,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow]
  obtain ⟨h₁,h₂⟩ := he t ht
  exact ⟨fun hs => by linarith only [h₁ hs],fun hs => by linarith only [h₂ hs]⟩

end Approx.Translation
