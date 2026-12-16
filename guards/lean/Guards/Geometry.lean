import Guards.Statement
import Mathlib.Tactic.Ring

/-!
# Isolation of the low layer

The two neighbors at odd indices give the unperturbed width exactly.
When the selected slack is below the dilation, all other even slacks are
at least twice the dilation. This makes the perturbation act on only one
interval at a time, including its endpoints.
-/

namespace Guards
set_option autoImplicit false
variable {n k m z : ℕ}

theorem scale_lower (k m : ℕ) : 3*(m : ℤ) ≤ scale k m := by
  have h := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg k)
  rw [scale, mul_add]
  omega

theorem radius_nonneg (hz : z ≤ k) {h : ℤ} (hh : 0 ≤ h) : 0 ≤ radius k m z h := by
  have ht := mul_nonneg (Int.natCast_nonneg z) hh
  have hu := mul_nonneg (Int.natCast_nonneg m) (show 0 ≤ (k : ℤ) - z by omega)
  rw [radius, scale, mul_add, mul_sub, mul_comm (z : ℤ) (m : ℤ)]
  rw [mul_sub] at hu
  omega

theorem radius_low (k z : ℕ) {h : ℤ} (hh : h < m) :
    radius k m z h ≤ scale k m + h := by
  have ht := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg z)
    (show h - (m : ℤ) ≤ 0 by omega)
  unfold radius
  omega

theorem radius_high (k z : ℕ) {h : ℤ} (hh : (m : ℤ) ≤ h) :
    scale k m + h ≤ radius k m z h := by
  have ht := mul_nonneg (Int.natCast_nonneg z) (show 0 ≤ h - (m : ℤ) by omega)
  unfold radius
  omega

theorem shift (p : Cell n k m) (i : Fin n) (j : ℤ) :
    slack p j = height p i + (j-index i) * (scale k m * (j-index i) - offset p i) := by
  unfold height offset slack
  ring

theorem neighbors (p : Cell n k m) (i : Fin n) :
    0 ≤ slack p (index i - 1) ∧ 0 ≤ slack p (index i + 1) ↔
      -(scale k m + height p i) ≤ offset p i ∧
       offset p i ≤ scale k m + height p i := by
  rw [shift p i, shift p i (index i + 1)]
  rw [show index i - 1 - index i = -1 by omega, show index i + 1 - index i = 1 by omega]
  simp only [mul_neg, neg_mul, mul_one, one_mul]
  omega

private theorem right_gap {S h v d : ℤ} (hs : 3*(m : ℤ) ≤ S)
    (hl : h < m) (hv : v ≤ S+h) (hd : 2 ≤ d) :
    2*(m : ℤ) ≤ h+d*(S*d-v) := by
  have h1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ S by omega)
  have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega)
    (show 0 ≤ S*d-v by omega)
  rw [one_mul] at h2
  omega

theorem far {p : Cell n k m} {i : Fin n} (hl : height p i < m)
    (hv : -(scale k m + height p i) ≤ offset p i ∧
      offset p i ≤ scale k m + height p i)
    {j : ℤ} (hd : j-index i ≤ -2 ∨ 2 ≤ j-index i) :
    2*(m : ℤ) ≤ slack p j := by
  rw [shift p i]
  rcases hd with hd|hd
  · have g := right_gap (scale_lower k m) hl
      (show -offset p i ≤ scale k m + height p i by omega)
      (show 2 ≤ -(j-index i) by omega)
    rw [show -(j-index i)*(scale k m * -(j-index i) - -offset p i) =
        (j-index i)*(scale k m * (j-index i) - offset p i) by ring] at g
    exact g
  · exact right_gap (scale_lower k m) hl hv.2 hd

private theorem away {p : Cell n k m} {i : Fin n} (hl : height p i < m)
    (hv : -(scale k m + height p i) ≤ offset p i ∧
      offset p i ≤ scale k m + height p i)
    {j : ℤ} (hd : j ≠ index i) : 0 ≤ slack p j := by
  have hn := (neighbors p i).mpr hv
  by_cases a : j = index i - 1
  · exact a.symm ▸ hn.1
  by_cases b : j = index i + 1
  · exact b.symm ▸ hn.2
  exact le_trans (by omega) (far hl hv (j := j) (by omega))

theorem other_even {p : Cell n k m} {i j : Fin n} (hp : block z p)
    (hl : height p i < m) (hne : j ≠ i) : 2*(m : ℤ) ≤ height p j := by
  obtain ⟨_,b,c,_⟩ := hp i
  apply far hl ((neighbors p i).mp ⟨b,c⟩)
  unfold index
  omega

theorem block_at_low {p : Cell n k m} {i : Fin n} (z : ℕ) (hl : height p i < m) :
    block z p ↔ 0 ≤ height p i ∧
    -radius k m z (height p i) ≤ offset p i ∧
    offset p i ≤ radius k m z (height p i) := by
  constructor
  · intro hp
    exact ⟨(hp i).1,(hp i).2.2.2⟩
  rintro ⟨hh,hv⟩
  have hrad := radius_low k z hl
  have hv' : -(scale k m + height p i) ≤ offset p i ∧
      offset p i ≤ scale k m + height p i := by omega
  intro j
  by_cases eq : j = i
  · subst j
    exact ⟨hh, ((neighbors p i).mpr hv').1, ((neighbors p i).mpr hv').2, hv⟩
  have hf : 2*(m : ℤ) ≤ height p j := by
    apply far hl hv'
    unfold index
    omega
  have h1 := away hl hv' (j := index j - 1) (by unfold index; omega)
  have h2 := away hl hv' (j := index j + 1) (by unfold index; omega)
  have hn := (neighbors p j).mp ⟨h1,h2⟩
  have hr := radius_high k z (show (m : ℤ) ≤ height p j by omega)
  exact ⟨by omega,h1,h2,by omega,by omega⟩

theorem block_at_high {p : Cell n k m} (z : ℕ) (hp : ∀ i, (m : ℤ) ≤ height p i) :
    block z p ↔ block 0 p := by
  have step (a b : ℕ) (ha : block a p) : block b p := by
    intro i
    obtain ⟨h0,h1,h2,_⟩ := ha i
    have hv := (neighbors p i).mp ⟨h1,h2⟩
    have hr := radius_high k b (hp i)
    exact ⟨h0,h1,h2,by omega,by omega⟩
  exact ⟨step z 0, step 0 z⟩

end Guards
