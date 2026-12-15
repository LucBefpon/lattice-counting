import Approx.TranslationSeries
import Approx.TranslationCircuitStatement

/-!
# Synthesis of a list of local score tables

Every row costs at most three terms. The list shares a single cleared
denominator. Each integer-valued periodic table may have its own period.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup Threshold

variable {N E m t : ℕ} {G : ℤ → ℤ}

theorem inverse_rate (hN : 0 < N) (hd : m ∣ N) :
    (↑(N/m : ℕ) : ℚ)/N = 1/(m : ℚ) := by
  have hm := Nat.pos_of_dvd_of_pos hd hN
  rw [div_eq_div_iff (pos_cast hN).ne' (pos_cast hm).ne',one_mul]
  exact_mod_cast Nat.div_mul_cancel hd

theorem produces.sampled (hN : 0 < N) (hd : m ∣ N) (hE : E ∣ N)
    (d : ℤ) (h : 0 ≤ d) :
    produces N 1 (difference (1/(m : ℚ)+d/E)) := by
  have he : (↑(N/m+d.toNat*(N/E) : ℕ) : ℚ)/N = 1/(m : ℚ)+d/E := by
    rw [Nat.cast_add,Nat.cast_mul,add_div,inverse_rate hN hd,mul_div_assoc,
      inverse_rate hN hE,←Int.cast_natCast d.toNat,Int.toNat_of_nonneg h]
    ring
  rw [← he]
  exact produces.basic hN _

theorem produces.three (hN : 0 < N) (hd : m ∣ N) (hE : E ∣ N) (j : ℕ) :
    produces N 3 (Approx.Translation.three E m j) := by
  let d := node E m j
  let α := offset E m j
  have hd₀ : 0 ≤ d := by
    have h : (0 : ℚ) ≤ (E : ℚ)*j/m := div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have ha := h.trans (Int.le_ceil _)
    change (0 : ℚ) ≤ (d : ℚ) at ha
    exact_mod_cast ha
  have h₀ := (produces.sampled hN hd hE d hd₀).scale ((α+1)*(α+2)/2)
  have h₁ := (produces.sampled hN hd hE (d+1) (by omega)).scale (-(α*(α+2)))
  have h₂ := (produces.sampled hN hd hE (d+2) (by omega)).scale (α*(α+1)/2)
  refine ((h₀.add h₁).add h₂).change ?_
  intro t
  unfold Approx.Translation.three interpolate d α
  ring

theorem produces.table (hN : 0 < N) (hd : m ∣ N) (hE : E ∣ N) (G : ℤ → ℤ) :
    produces N (m*3) (readTable E m G) :=
  (produces.sum m (fun j t => (second G j : ℚ)*Approx.Translation.three E m j t)
    (fun j => (produces.three hN hd hE j).scale _)).scale ((m : ℚ)/2)

def average (xs : List LocalTable) : ℚ := (xs.map (fun a => mean a.period a.value)).sum

def merged (E : ℕ) (xs : List LocalTable) (t : ℕ) : ℚ :=
  (xs.map (fun a => readTable E a.period a.value t)).sum

theorem merged_value (hN : 0 < N) (xs : List LocalTable) (hx : validTables N E xs)
    (hs : E ∣ t+1) (ht : t ≤ N) :
    merged E xs t = testScore xs t-average xs := by
  induction xs with
  | nil => simp [merged,testScore,average]
  | cons a xs ih =>
    obtain ⟨hd,he,hg⟩ := hx a (by simp)
    have hm := Nat.pos_of_dvd_of_pos hd hN
    have hi := ih (fun b hb => hx b (by simp [hb]))
    simp only [merged,testScore,average,List.map_cons,List.sum_cons,Int.cast_add] at hi ⊢
    rw [table_value hm hg he hs hd ht,hi]
    ring

theorem produces.merged (hN : 0 < N) (hE : E ∣ N) (xs : List LocalTable)
    (hx : validTables N E xs) :
    produces N (rows xs*3) (Approx.Translation.merged E xs) := by
  induction xs with
  | nil =>
    rw [show rows []*3=0 by simp [rows]]
    exact (produces.zero N).change (fun _ => by simp [Approx.Translation.merged])
  | cons a xs ih =>
    have h₁ := produces.table hN (hx a (by simp)).1 hE a.value
    have h₂ := ih (fun b hb => hx b (by simp [hb]))
    rw [show rows (a::xs)*3 = a.period*3+rows xs*3 by simp [rows,add_mul]]
    exact (h₁.add h₂).change (fun _ => by simp [Approx.Translation.merged])

end Approx.Translation
