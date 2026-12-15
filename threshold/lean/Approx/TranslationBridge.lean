import Approx.TranslationColumns
import Approx.TranslationLong

/-!
# Uniform approximation to the cardinality of the actual finite triangle

At the sample x the grid shift is (x+3)/N. The site description uses
the opposite representative u. The change of integer representative
is handled explicitly, so the formulas cover all endpoint residues.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup Threshold

variable {N K V L x : ℕ}

def shiftIndex (N x : ℕ) : ℤ := (-((x : ℤ)+3))%N

theorem shift_initial (hN : 0 < N) (hL : N ∣ L) (a b x : ℕ) :
    ∃ z : ℤ, initial N a b L (shiftIndex N x) =
      (x : ℚ)/N+1/N-(a : ℚ)*L/b+(a : ℚ)/b+z := by
  let u := shiftIndex N x
  let q := (-((x : ℤ)+3))/(N : ℤ)
  have he : u+(N : ℤ)*q = -((x : ℤ)+3) := Int.emod_add_mul_ediv _ _
  have hq : (u : ℚ)+(N : ℚ)*q = -((x : ℚ)+3) := by exact_mod_cast he
  obtain ⟨d,rfl⟩ := hL
  refine ⟨2*(d : ℤ)+q,?_⟩
  have hn := (pos_cast hN).ne'
  have hh : (2*((↑(N*d : ℕ) : ℚ)-1)-u)/N =
      (x : ℚ)/N+1/N+((↑(2*(d : ℤ)+q)) : ℚ) := by
    rw [Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    field_simp
    linarith only [hq]
  unfold initial
  unfold u at hh
  rw [hh]
  ring

theorem program_third (hV : 3 < V) (N K : ℕ) (as : List Tone) :
    let p := den (program N K V as)
    0 < 2*(p.b : ℤ)-N*p.a := by
  intro p
  have h : 2*(N : ℤ)*p.a < p.b := by exact_mod_cast (program_slope hV N K as).2
  have hn : 0 ≤ (N : ℤ)*p.a := by exact_mod_cast Nat.zero_le _
  linarith only [h,hn]

def forecast (N K V L : ℕ) (as : List Tone) (x : ℕ) : ℚ :=
  let p := den (program N K V as)
  headTerm N p.a p.b L + (V : ℚ)/(2*N) - K/2*(synth N (x+1) as-synth N x as)

theorem right_bound (hN : 3 ≤ N) (hodd : Nat.Coprime 2 N) (hK : N ∣ K)
    (hk : 3*N < K) (hV : 3 < V) (as : List Tone) (hx : x < N) (hL : N ∣ L) (u : ℤ) :
    let qs := program N K V as
    let p := den qs
    V*p.b ≤ L → L ≤ (V+N)*p.b →
    p.b * |turn qs L - 1/N - u| ≤ (1 : ℚ) →
    |(rightCount N p.a p.b L (shiftIndex N x) : ℚ) - forecast N K V L as x| ≤
      4*N*((qs.length : ℚ)+1) := by
  intro qs p hL₀ hL₁ hu
  have hn := Nat.zero_lt_of_lt hx
  have h := encoded_bound hN hK hk hV as hx u hL₀ hL₁ hu
  obtain ⟨z,hz⟩ := shift_initial hn hL p.a p.b x
  rw [right_formula hn hodd hL,hz,tooth_period]
  let S := toothSum p.a p.b L ((x : ℚ)/N+1/N-turn qs L+p.a/p.b)
  let w := synth N (x+1) as-synth N x as
  change |2*S-(K*w-(V : ℚ)/N)| ≤ 8*N*((qs.length : ℚ)+1) at h
  change |headTerm N p.a p.b L - S -
    (headTerm N p.a p.b L + (V : ℚ)/(2*N)-K/2*w)| ≤ _
  have he : (V : ℚ)/(2*N) = ((V : ℚ)/N)/2 := by rw [div_div, mul_comm (N : ℚ)]
  rw [he]
  simp only [div_eq_mul_inv] at h ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).2],by linarith only [(abs_le.mp h).1]⟩

/-- The long-prefix approximation in the exact finite-set convention of
    Threshold.equality. In particular this is a bound on a cardinality. -/
theorem grid_bound (hN : 3 ≤ N) (hodd : Nat.Coprime 2 N) (hK : N ∣ K)
    (hk : 3*N < K) (hV : 3 < V) (as : List Tone) (hx : x < N) (hL : N ∣ L) (u : ℤ) :
    let qs := program N K V as
    let p := den qs
    V*p.b ≤ L → L ≤ (V+N)*p.b →
    p.b * |turn qs L - 1/N - u| ≤ (1 : ℚ) →
    |((sites N 2 p.b (2*(p.b : ℤ)-N*p.a) ((L : ℤ)-1)
        (-((x : ℤ)+3) % N)).card : ℚ) - (forecast N K V L as x + (L : ℚ)/N)| ≤
      4*N*((qs.length : ℚ)+1) := by
  intro qs p hL₀ hL₁ hu
  have hn := Nat.zero_lt_of_lt hx
  have hz : 0 ≤ shiftIndex N x := Int.emod_nonneg _ (by omega)
  have h := closed_formula hn hodd hL (den_good qs).2.1 (program_third hV N K as) hz
  change |((gridSites N p.a p.b L (shiftIndex N x)).card : ℚ) - _| ≤ _
  rw [h,add_sub_add_right_eq_sub]
  exact right_bound hN hodd hK hk hV as hx hL u hL₀ hL₁ hu

end Approx.Translation
