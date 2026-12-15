import Reversal.Check

/-!
The search is a closed Boolean expression reduced by the Lean kernel.
No compiler, floating-point comparison or external arithmetic result is trusted.
-/
namespace Reversal
set_option autoImplicit false

-- Separate declarations bound the memory used by reduction and replay.
section Enumeration
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private theorem nextRow {n : ℕ} (hl : every row n = true) (hr : row n = true) :
    every row (n+1) = true := by
  rw [every,Bool.and_eq_true]
  exact ⟨hl,hr⟩

private theorem rows10 : every row 10 = true := by decide +kernel
private theorem rows11 : every row 11 = true := nextRow rows10 (by decide +kernel)
private theorem rows12 : every row 12 = true := nextRow rows11 (by decide +kernel)
private theorem rows13 : every row 13 = true := nextRow rows12 (by decide +kernel)
private theorem rows14 : every row 14 = true := nextRow rows13 (by decide +kernel)
private theorem rows15 : every row 15 = true := nextRow rows14 (by decide +kernel)
private theorem rows16 : every row 16 = true := nextRow rows15 (by decide +kernel)
private theorem rows17 : every row 17 = true := nextRow rows16 (by decide +kernel)
private theorem rows18 : every row 18 = true := nextRow rows17 (by decide +kernel)
private theorem rows19 : every row 19 = true := nextRow rows18 (by decide +kernel)
private theorem rows20 : every row 20 = true := nextRow rows19 (by decide +kernel)
private theorem rows21 : every row 21 = true := nextRow rows20 (by decide +kernel)
private theorem rows22 : every row 22 = true := nextRow rows21 (by decide +kernel)
private theorem rows23 : every row 23 = true := nextRow rows22 (by decide +kernel)
private theorem rows24 : every row 24 = true := nextRow rows23 (by decide +kernel)
private theorem rows25 : every row 25 = true := nextRow rows24 (by decide +kernel)
private theorem rows26 : every row 26 = true := nextRow rows25 (by decide +kernel)
private theorem rows27 : every row 27 = true := nextRow rows26 (by decide +kernel)
private theorem rows28 : every row 28 = true := nextRow rows27 (by decide +kernel)
private theorem rows29 : every row 29 = true := nextRow rows28 (by decide +kernel)
theorem rows : every row 30 = true := nextRow rows29 (by decide +kernel)

end Enumeration

theorem classification {a b c : ℤ} {k : ℕ}
    (ha : 1 < a) (hab : a<b) (hbc : b<c)
    (hp : Pairwise a b c) (hd : Drop a b c k) (hk : k ≤ 14) :
    a=3 ∧ b=5 ∧ c=8 ∧ k=14 := by
  have hc := bound (by omega) hab.le hbc.le hp hd
  have h₀ := everySpec rows c.toNat (by omega)
  unfold row at h₀
  have h₁ := everySpec h₀ b.toNat (by omega)
  have h₂ := everySpec h₁ a.toNat (by omega)
  have ea : (a.toNat:ℤ) = a := Int.toNat_of_nonneg (by omega)
  have eb : (b.toNat:ℤ) = b := Int.toNat_of_nonneg (by omega)
  have ec : (c.toNat:ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hp' : Pairwise a.toNat b.toNat c.toNat := by rw [ea,eb,ec]; exact hp
  have hg := hp'
  simp only [Pairwise,Int.gcd_natCast_natCast] at hg
  rw [ite_eq_left ⟨by omega,hg⟩] at h₂
  have hd' : Drop a.toNat b.toNat c.toNat k := by rw [ea,eb,ec]; exact hd
  have hl := checkSpec (by omega) (by omega) (by omega) hp' h₂ hd'
  unfold limit at hl
  split at hl
  · rename_i h
    obtain ⟨h₃,h₄,h₅⟩ := h
    omega
  · omega

theorem lower (a b c : ℤ) (k : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : Primitive a b c) (hd : Drop a b c k) : 14 ≤ k := by
  obtain ⟨x,y,z,hx,hxy,hyz,hp',hd'⟩ := normalized (k := k) (a := a) (b := b) (c := c)
    ⟨ha,hb,hc,hp,hd⟩
  by_contra! hk
  have := (classification hx hxy hyz hp' hd' (by omega)).2.2.2
  omega

end Reversal
