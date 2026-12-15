import Approx.TranslationPrefix
import Threshold.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The actual grid count of the positive-slope triangle

The finite set in the three-coin reduction is counted by its vertical
columns. Every endpoint tie is preserved. The lower sawtooth is summed
over complete periods, with the reversed indexing for the closed count.
-/

namespace Approx.Translation
set_option autoImplicit false
open Finset Lookup Threshold

variable {N a b L v : ℕ} {u : ℤ}

def foot (N : ℕ) (u : ℤ) (v : ℕ) : ℚ := (2*v-u : ℚ)/N

def peak (N a b L : ℕ) (u : ℤ) (v : ℕ) : ℚ :=
  (2*((L : ℚ)-1)-u)/N - (a : ℚ)*((L : ℚ)-1-v)/b

def levels (N a b L : ℕ) (u : ℤ) (v : ℕ) : Finset ℤ :=
  Icc (-⌊-foot N u v⌋) ⌊peak N a b L u v⌋

def gridSites (N a b L : ℕ) (u : ℤ) : Finset Site :=
  sites N 2 b (2*(b : ℤ)-N*a) ((L : ℤ)-1) u

theorem lower_iff (hN : 0 < N) (v : ℕ) (u y : ℤ) :
    -⌊-foot N u v⌋ ≤ y ↔ 0 ≤ column N 2 u (v,y) := by
  rw [neg_le,Int.le_floor, Int.cast_neg,neg_le_neg_iff,foot,
    div_le_iff₀ (pos_cast hN),mul_comm (y : ℚ)]
  have h : (2*(v : ℚ)-u ≤ (N : ℚ)*y) ↔ (2*(v : ℤ)-u ≤ (N : ℤ)*y) := by
    norm_cast
  rw [h]
  simp only [column]
  omega

theorem upper_iff (hN : 0 < N) (hb : 0 < b) (a L v : ℕ) (u y : ℤ) :
    y ≤ ⌊peak N a b L u v⌋ ↔
      (b : ℤ)*column N 2 u (v,y)+(2*(b : ℤ)-N*a)*v ≤ (2*(b : ℤ)-N*a)*((L : ℤ)-1) := by
  rw [Int.le_floor,peak]
  have hn := pos_cast hN
  have hb' := pos_cast hb
  rw [le_sub_iff_add_le]
  have h : ((b : ℚ)*((N : ℚ)*y+u-2*v)+(2*(b : ℚ)-N*a)*v ≤
      (2*(b : ℚ)-N*a)*((L : ℚ)-1)) ↔
      (b : ℤ)*column N 2 u (v,y)+(2*(b : ℤ)-N*a)*v ≤
      (2*(b : ℤ)-N*a)*((L : ℤ)-1) := by
    simp only [column]
    norm_cast
  rw [← h]
  field_simp
  constructor <;> intro h' <;> linarith only [h']

theorem site_iff (hN : 0 < N) (hb : 0 < b) (hc : 0 < 2*(b : ℤ)-N*a) (hu : 0 ≤ u)
    (L v : ℕ) (y : ℤ) :
    ((v : ℤ),y) ∈ gridSites N a b L u ↔ v < L ∧ y ∈ levels N a b L u v := by
  have hn : 0 < (N : ℤ) := by exact_mod_cast hN
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  rw [gridSites, site_mem hn (by decide) hb' hc hu,levels,mem_Icc,lower_iff hN,
    upper_iff hN hb]
  simp only
  constructor
  · rintro ⟨_,hl,hr⟩
    have h := mul_nonneg hb'.le hl
    have hv : (v : ℤ) ≤ (L : ℤ)-1 := le_of_mul_le_mul_left (by omega) hc
    exact ⟨by omega,hl,hr⟩
  · exact fun h => ⟨by omega,h.2⟩

theorem grid_card (hN : 0 < N) (hb : 0 < b) (hc : 0 < 2*(b : ℤ)-N*a) (hu : 0 ≤ u)
    (L : ℕ) :
    (gridSites N a b L u).card = ∑ v ∈ range L, (levels N a b L u v).card := by
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ => ((p.1 : ℤ),p.2)) ?_ ?_ ?_
  · intro p hp
    rw [site_iff hN hb hc hu]
    simpa only [mem_sigma,mem_range] using hp
  · rintro ⟨v,y⟩ _ ⟨v',y'⟩ _ h
    have hh : v = v' ∧ y = y' := by simpa using h
    rw [hh.1,hh.2]
  · rintro ⟨v,y⟩ h
    have hv : 0 ≤ v := by
      have hh := (site_mem (by exact_mod_cast hN : 0 < (N : ℤ)) (by decide : (0 : ℤ) ≤ 2)
        (by exact_mod_cast hb : 0 < (b : ℤ)) hc hu _).mp h
      exact hh.1
    refine ⟨⟨v.toNat,y⟩,?_,by simp [Int.toNat_of_nonneg hv]⟩
    rw [mem_sigma,mem_range]
    exact (site_iff hN hb hc hu L v.toNat y).mp (by simpa [Int.toNat_of_nonneg hv])

theorem width (N a b L v : ℕ) (u : ℤ) :
    peak N a b L u v - foot N u v =
      (2/(N : ℚ)-a/b)*((L : ℚ)-1-v) := by
  unfold peak foot
  ring

theorem level_card (hN : 0 < N) (hb : 0 < b) (hc : 0 < 2*(b : ℤ)-N*a)
    (hv : v < L) (u : ℤ) :
    ((levels N a b L u v).card : ℚ) =
      (2/(N : ℚ)-a/b)*((L : ℚ)-1-v) -
        tooth (peak N a b L u v) - tooth (-foot N u v) := by
  have hs : (a : ℚ)/b < 2/(N : ℚ) := by
    rw [div_lt_div_iff₀ (pos_cast hb) (pos_cast hN),mul_comm (a : ℚ)]
    exact_mod_cast (sub_pos.mp hc)
  have hv' : (v : ℚ)+1 ≤ L := by exact_mod_cast hv
  have hw : 0 ≤ peak N a b L u v - foot N u v := by
    rw [width]
    exact mul_nonneg (sub_nonneg.mpr hs.le) (by linarith only [hv'])
  have hn : 0 ≤ ⌊peak N a b L u v⌋+1-(-⌊-foot N u v⌋) := by
    have hz : (-1 : ℚ) < (⌊peak N a b L u v⌋ : ℚ)+1-(- (⌊-foot N u v⌋ : ℚ)) := by
      linarith only [hw,Int.lt_floor_add_one (peak N a b L u v), Int.lt_floor_add_one (-foot N u v)]
    have hz' : (-1 : ℤ) < ⌊peak N a b L u v⌋+1-(-⌊-foot N u v⌋) := by exact_mod_cast hz
    omega
  rw [levels,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg hn,← width N a b L v u]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_neg,tooth,lin,Int.fract]
  ring

end Approx.Translation
