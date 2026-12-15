import Approx.TranslationBridge
import Threshold.Transfer

/-!
# Resolved phases and actual three-coin amounts

The choice of a length uses Bézout arithmetic once. The residue of the
triangle's closed sample agrees with the block coordinate x, without
any permutation of the x values.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup Threshold

variable {N K V a b L x : ℕ}

theorem b_coprime (hN : 0 < N) (hb : b ≡ N-1 [MOD N]) :
    IsCoprime (b : ℤ) (N : ℤ) := by
  obtain ⟨v,hv⟩ := antipodal_mod hN hb
  have he : (b : ℤ)+1 = N*(v : ℤ) := by exact_mod_cast hv
  exact ⟨-1,v,by linarith only [he]⟩

theorem nat_bezout (h : Nat.Coprime a b) : IsCoprime (a : ℤ) (b : ℤ) := by
  have he := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
  rw [Int.gcd_natCast_natCast,h.gcd_eq_one,Int.natCast_one] at he
  exact ⟨Int.gcdA a b, Int.gcdB a b,by linarith only [he]⟩

theorem length_residue (hN : 0 < N) (hab : Nat.Coprime a b)
    (hb : b ≡ N-1 [MOD N]) (hbp : 0 < b) (m : ℕ) :
    ∃ d : ℕ, d < b ∧ ∃ q : ℤ, (a : ℤ)*N*d = m+b*q := by
  have hp : IsCoprime ((a : ℤ)*N) (b : ℤ) :=
    (nat_bezout hab).mul_left (b_coprime hN hb).symm
  obtain ⟨v,hv,hv',q,hq⟩ := Threshold.residues (by exact_mod_cast hbp : 0 < (b : ℤ)) hp m
  refine ⟨v.toNat,by omega,-q,?_⟩
  rw [Int.toNat_of_nonneg hv]
  linarith only [hq]

theorem phase_accuracy (hN : 0 < N) (hb : 0 < b) {d m : ℕ} {q : ℤ}
    (hd : (a : ℤ)*N*d = m+b*q)
    (hm : |(m : ℚ)-(b : ℚ)/N| ≤ 1) (V : ℕ) :
    (b : ℚ)*|a*((↑(V*b+N*d : ℕ)) : ℚ)/b-1/N-((↑((a : ℤ)*V+q)) : ℚ)| ≤ 1 := by
  have he : (a : ℚ)*N*d=m+b*(q : ℚ) := by exact_mod_cast hd
  have hn := (pos_cast hN).ne'
  have hb' := (pos_cast hb).ne'
  rw [← abs_of_pos (pos_cast hb),← abs_mul,abs_of_pos (pos_cast hb)]
  simp only [Nat.cast_add,Nat.cast_mul, Int.cast_add,Int.cast_mul,Int.cast_natCast]
  apply le_trans _ hm
  apply le_of_eq
  congr 1
  field_simp
  linarith only [congrArg (fun z : ℚ => z*N) he]

theorem floor_phase (hN : 0 < N) (b : ℕ) :
    |(↑(b/N : ℕ) : ℚ)-(b : ℚ)/N| ≤ 1 := by
  have hn := pos_cast hN
  have hl : (↑(b/N : ℕ) : ℚ) ≤ (b : ℚ)/N :=
    (le_div_iff₀' hn).mpr (by exact_mod_cast Nat.mul_div_le b N)
  have hu : (b : ℚ)/N < (↑(b/N : ℕ) : ℚ)+1 :=
    (div_lt_iff₀' hn).mpr (by exact_mod_cast Nat.lt_mul_div_succ b hN)
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩

theorem length_exists (hN : 3 ≤ N) (hK : N ∣ K) (hV : N ∣ V) (as : List Tone) :
    let qs := program N K V as
    let p := den qs
    ∃ L : ℕ, N ∣ L ∧ V*p.b ≤ L ∧ L ≤ (V+N)*p.b ∧
      ∃ u : ℤ, p.b * |turn qs L - 1/N - u| ≤ (1 : ℚ) := by
  intro qs p
  have hn : 0 < N := by omega
  have hg := den_good qs
  obtain ⟨d,hd,q,hq⟩ := length_residue hn hg.2.2 (program_total hN hK V as)
    hg.2.1 (p.b/N)
  refine ⟨V*p.b+N*d,dvd_add (dvd_mul_of_dvd_left hV _) (dvd_mul_right _ _),
    Nat.le_add_right _ _,?_,(p.a : ℤ)*V+q,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left N hd.le) _
  · exact phase_accuracy hn hg.2.1 hq (floor_phase hn p.b) V

theorem amount_index (hx : x < N) (hL : N ∣ L) (hb : b ≡ N-1 [MOD N]) (a : ℕ) :
    let c : ℤ := 2*(b : ℤ)-N*a
    block N b c ((L : ℤ)-1) (shiftIndex N x) = bottom N c ((L : ℤ)-1) + x := by
  intro c
  let u := shiftIndex N x
  let t := (-((x : ℤ)+3))/(N : ℤ)
  have ht : u+(N : ℤ)*t = -((x : ℤ)+3) := Int.emod_add_mul_ediv _ _
  obtain ⟨m,hm⟩ := antipodal_mod (Nat.zero_lt_of_lt hx) hb
  have hm' : (b : ℤ)+1 = N*(m : ℤ) := by exact_mod_cast hm
  obtain ⟨d,hd⟩ := hL
  have hd' : (L : ℤ) = N*(d : ℤ) := by exact_mod_cast hd
  have he : c*((L : ℤ)-1)-b*u =
      (N-1-(x : ℤ)) + N*(c*d+a-m*(2+u)-t-1) := by
    rw [hd']
    unfold c
    linarith only [ht,congrArg (fun z : ℤ => z*(2+u)) hm']
  unfold block bottom
  unfold u at he
  rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem site_amount (hN : 0 < N) (hbp : 0 < b) (hc : 0 < 2*(b : ℤ)-N*a)
    (hx : x < N) (hL : N ∣ L) (hb : b ≡ N-1 [MOD N]) :
    let c : ℤ := 2*(b : ℤ)-N*a
    (gridSites N a b L (shiftIndex N x)).card =
       (coins N b c (bottom N c ((L : ℤ)-1)+x)).card := by
  intro c
  have hn : 0 < (N : ℤ) := by exact_mod_cast hN
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hbp
  have he : c = third N 2 (-(a : ℤ)) b := by unfold c third; ring
  have hu : 0 ≤ shiftIndex N x := Int.emod_nonneg _ hn.ne'
  have h := Threshold.equality hn (by decide : (0 : ℤ) ≤ 2) hb' hc he (b_coprime hN hb) hu
    ((L : ℤ)-1)
  rw [amount_index hx hL hb a] at h
  exact h

theorem amount_bound (hN : 3 ≤ N) (hodd : Nat.Coprime 2 N) (hK : N ∣ K)
    (hk : 3*N < K) (hV : 3 < V) (as : List Tone) (hx : x < N) (hL : N ∣ L) (u : ℤ) :
    let qs := program N K V as
    let p := den qs
    let c : ℤ := 2*(p.b : ℤ)-N*p.a
    V*p.b ≤ L → L ≤ (V+N)*p.b →
    p.b * |turn qs L - 1/N - u| ≤ (1 : ℚ) →
    |((coins N p.b c (bottom N c ((L : ℤ)-1)+x)).card : ℚ) -
      (forecast N K V L as x + (L : ℚ)/N)| ≤ 4*N*((qs.length : ℚ)+1) := by
  intro qs p c hL₀ hL₁ hu
  have h := site_amount (Nat.zero_lt_of_lt hx) (den_good qs).2.1
    (program_third hV N K as) hx hL (program_total hN hK V as)
  rw [← h]
  exact grid_bound hN hodd hK hk hV as hx hL u hL₀ hL₁ hu

/-- The program has a single length working simultaneously at every
    coordinate of the block. All quantities in the conclusion are finite
    lists, integers, rational arithmetic, and literal coin counts. -/
theorem programmed_block (hN : 3 ≤ N) (hodd : Nat.Coprime 2 N) (hK : N ∣ K)
    (hk : 3*N < K) (hV : 3 < V) (hv : N ∣ V) (as : List Tone) :
    let qs := program N K V as
    let p := den qs
    let c : ℤ := 2*(p.b : ℤ)-N*p.a
    ∃ L : ℕ, N ∣ L ∧ V*p.b ≤ L ∧ L ≤ (V+N)*p.b ∧ ∀ x : ℕ, x < N →
    |((coins N p.b c (bottom N c ((L : ℤ)-1)+x)).card : ℚ) -
      (forecast N K V L as x + (L : ℚ)/N)| ≤ 4*N*((qs.length : ℚ)+1) := by
  obtain ⟨L,hL,hL₀,hL₁,u,hu⟩ := length_exists hN hK hv as
  exact ⟨L,hL,hL₀,hL₁,fun _ hx => amount_bound hN hodd hK hk hV as hx hL u hL₀ hL₁ hu⟩

end Approx.Translation
