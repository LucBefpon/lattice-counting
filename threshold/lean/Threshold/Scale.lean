import Threshold.Program
import Threshold.Minimal
import Threshold.Separation

/-! From a bound on the length of the continued fraction to a gap for every amount. -/

namespace Threshold
set_option autoImplicit false
open Approx.Translation

def radius (N A : ℕ) (xs : List Term) := 25*N*(xs.length+2+A+energy xs)

theorem radius_eq (N A : ℕ) (xs : List Term) :
    magnitude N A xs = 4*radius N A xs := by
  unfold magnitude radius
  ring

theorem radius_size {N : ℕ} (hn : 5 ≤ N) (A : ℕ) (xs : List Term) :
    N+energy xs+2+2*complexity (xs.map asTone) < radius N A xs := by
  let m := xs.length+2+A+energy xs
  have h₁ : N ≤ N*m := Nat.le_mul_of_pos_right _ (by unfold m; omega)
  have h₂ : m ≤ N*m := Nat.le_mul_of_pos_left _ (by omega)
  unfold m at h₁ h₂
  simp only [complexity,List.length_map,radius,mul_assoc]
  omega

theorem enough_length {b L V R N k : ℕ} (hb : 0 < b) (hk : 2*k < R)
    (hn : N < R) (hv : V=4*R) (hs : |(L : ℚ)/b-V| ≤ 2*k) :
    (3*R+1)*b ≤ L ∧ N*b < L := by
  have hv' : (V : ℚ) = 4*(R : ℚ) := by exact_mod_cast hv
  have hk' : 2*(k : ℚ)+1 ≤ R := by exact_mod_cast hk
  have hl : (3*(R : ℚ)+1)*b ≤ L := by
    apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℚ)<b)).mp
    linarith only [(abs_le.mp hs).1,hv',hk']
  have hL : (3*R+1)*b ≤ L := by exact_mod_cast hl
  exact ⟨hL,(Nat.mul_lt_mul_of_pos_right (show N < 3*R+1 by omega) hb).trans_le hL⟩

theorem enough_amount {N b L R : ℕ} {c : ℤ}
    (hn : 5 ≤ N) (hb : N < b) (hc : (b : ℤ) < c)
    (hl : (3*R+1)*b ≤ L) :
    ((3*R : ℕ) : ℤ)*b*c ≤ bottom N c ((L : ℤ)-1)-N := by
  have h₁ : (3*(R : ℤ)+1)*b ≤ L := by exact_mod_cast hl
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ c by omega)
  have h₃ := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ b by omega) (show 0 ≤ c by omega)
  unfold bottom
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h₂,h₃,hc,show (N : ℤ) < b by omega]

theorem within {N b : ℕ} {c T H : ℤ} {xs : List Term} {R : ℕ}
    (he : energy xs + 2 < R)
    (sample : ∀ x : ℕ, x < N →
      ((coins N b c (T+x)).card : ℚ) = H-wave N x xs+if x=0 then 1 else 0)
    (x : ℤ) (hx : 0 ≤ x) (hx' : x < N) :
    H-R ≤ multiplicity N b c (T+x) ∧ multiplicity N b c (T+x) < H+R+1 := by
  let v := x.toNat
  have hv : (v : ℤ) = x := Int.toNat_of_nonneg hx
  have hv' : v < N := by omega
  have eq := sample v hv'
  rw [hv] at eq
  obtain ⟨hl,hu⟩ := abs_le.mp (wave_bound N v xs)
  have he' : (energy xs : ℚ)+2 < R := by exact_mod_cast he
  have hleft : (H : ℚ)-R ≤ ((coins N b c (T+x)).card : ℚ) := by
    split at eq <;> linarith
  have hright : ((coins N b c (T+x)).card : ℚ) < H+R+(1 : ℚ) := by
    split at eq <;> linarith
  unfold multiplicity
  exact ⟨by exact_mod_cast hleft,by exact_mod_cast hright⟩

theorem walls {N b c T H : ℤ} {R : ℕ}
    (hn : 0 < N) (hb : 0 < b) (hc : 0 < c) (hcop : IsCoprime c b)
    (hr : 0 < R) (ht : ((3*R : ℕ) : ℤ)*b*c ≤ T-N)
    (sample : ∀ x : ℤ, 0 ≤ x → x < N →
      H-R ≤ multiplicity N b c (T+x) ∧ multiplicity N b c (T+x) < H+R+1) :
    N < T ∧ (↑(4*R : ℕ) : ℤ) < H ∧
    (∀ t : ℤ, t < T → 4*multiplicity N b c t < 4*H-↑(4*R : ℕ)) ∧
    (∀ t : ℤ, T+N ≤ t → 4*H+↑(4*R : ℕ) < 4*multiplicity N b c t) := by
  have hsize : ((3*R : ℕ) : ℤ)*b*c ≤ T := by omega
  have hp : 0 < ((3*R : ℕ) : ℤ)*b*c :=
    mul_pos (mul_pos (by omega) hb) hc
  have h₁ := growth hn hb hc hcop hsize
  have h₂ := growth hn hb hc hcop ht
  have h₃ : 0 ≤ multiplicity N b c (T-N-N) := Int.natCast_nonneg _
  have h₄ := (sample 0 le_rfl hn).2
  rw [add_zero] at h₄
  have h := separated hn hb hc hcop hsize
    (show H+R+1 ≤ H-R+((3*R : ℕ) : ℤ) by omega) sample
  exact ⟨by omega,by omega,fun t ht' => by have := h.1 _ ht'; omega,
    fun t ht' => by have := h.2 _ ht'; omega⟩

end Threshold
