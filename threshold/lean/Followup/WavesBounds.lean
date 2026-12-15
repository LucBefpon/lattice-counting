import Followup.BitLength
import Threshold.Waves

/-!
# Explicit polynomial bit-length bounds for `Threshold.waves`

Strengthens `admits.list`, `expansion_exists`, `exact_block`, and `Threshold.waves`
while preserving the exact witness constructions (`attach`, `connect`, `den`,
`remove_drift`, `level`, `bottom`, `magnitude`) and exact hypotheses.

Intermediate sizes (`qs.length`, `max q ∈ qs`, `V`, `L`) and output sizes
(`a, b, c, T, H`) are tracked separately, yielding both tight continuant product
bounds and uniform polynomial bit-length bounds in `xs.length`, `bitLen N`,
`bitLen A`, and `bitLen (energy xs)`.
-/

namespace Followup
set_option autoImplicit false
open Approx.Translation Threshold Lookup

/-! ## Continuant upper bounds -/

theorem den_b_le_prod : ∀ (qs : List ℕ), (∀ q ∈ qs, 0 < q) →
    (den qs).b ≤ (qs.map (fun q => q + 1)).prod
  | [], _ => by simp [den]
  | q :: qs, h => by
    have htail : ∀ r ∈ qs, 0 < r := fun r hr => h r (List.mem_cons_of_mem q hr)
    have hord : (den qs).a ≤ (den qs).b := den_ordered htail
    have ih := den_b_le_prod qs htail
    simp only [den, addQ, List.map_cons, List.prod_cons]
    calc
      (den qs).a + q * (den qs).b ≤ (den qs).b + q * (den qs).b :=
        Nat.add_le_add_right hord _
      _ = (q + 1) * (den qs).b := by ring
      _ ≤ (q + 1) * (qs.map (fun r => r + 1)).prod := Nat.mul_le_mul_left _ ih

theorem list_prod_succ_le_pow {qs : List ℕ} {M : ℕ} (h : ∀ q ∈ qs, q ≤ M) :
    (qs.map (fun q => q + 1)).prod ≤ (M + 1) ^ qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq : q ≤ M := h q (by simp)
    have htail := ih (fun r hr => h r (List.mem_cons_of_mem q hr))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add_right hq 1) htail

theorem den_b_le_pow {qs : List ℕ} {M : ℕ} (hpos : ∀ q ∈ qs, 0 < q) (hmax : ∀ q ∈ qs, q ≤ M) :
    (den qs).b ≤ (M + 1) ^ qs.length :=
  (den_b_le_prod qs hpos).trans (list_prod_succ_le_pow hmax)

/-! ## Bounded `admits` preserving exact continued-fraction quotients -/

def admitsBounded (N d k B P : ℕ) (F : ℕ → ℚ) : Prop :=
  ∃ (qs : List ℕ) (C D : ℚ),
    qs.length ≤ k ∧
    (∀ q ∈ qs, 0 < q ∧ q ≤ B) ∧
    (qs.map (fun q => q + 1)).prod ≤ P ∧
    total qs d 1 ≡ N - 1 [MOD N] ∧
    |C| ≤ (N + 4 : ℚ) * k ∧
    ∀ t : ℕ, residual N qs d t = F t + C * bern (phase N t) + D

theorem admitsBounded.change {N d k k' B B' P P' : ℕ} {F G : ℕ → ℚ}
    (h : admitsBounded N d k B P F) (hk : k ≤ k') (hB : B ≤ B') (hP : P ≤ P')
    (he : ∀ t, F t = G t) : admitsBounded N d k' B' P' G := by
  obtain ⟨qs, C, D, hlen, hq, hprod, hb, hc, hr⟩ := h
  refine ⟨qs, C, D, hlen.trans hk, fun q hqm => ⟨(hq q hqm).1, (hq q hqm).2.trans hB⟩,
    hprod.trans hP, hb, hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
      (add_nonneg (Nat.cast_nonneg _) (by decide))), fun t => by rw [hr, he]⟩

theorem admitsBounded.terminal {N : ℕ} (hN : 3 ≤ N) (d : ℕ) :
    admitsBounded N d 1 N (N + 1) (fun t => -hit N t) := by
  have hn : 0 < N := by omega
  let a := connect N d (N - 2)
  have hok := connect_ok hn d (N - 2)
  have hb : total [] 1 (N - 2) ≡ N - 1 [MOD N] := by
    simp only [total, den, one_mul]
    rw [show N - 2 + 1 = N - 1 by omega]
  refine ⟨[a], a + scale [a] + 3, 1 / 6, by simp, ?_, ?_, (total_link hn _ d _).trans hb, ?_, ?_⟩
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨hok.1, hok.2.1⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.add_le_add_right hok.2.1 1
  · have ha : (a : ℚ) ≤ N := Nat.cast_le.mpr hok.2.1
    obtain ⟨hl, hu⟩ := scale_bounds [a]
    rw [Nat.cast_one, mul_one]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℚ) a], by linarith⟩
  · intro t
    unfold a
    rw [link_step hn hb, last_grid hN]
    ring

theorem admitsBounded.extra {N k B P : ℕ} {F : ℕ → ℚ}
    (hN : 0 < N) (d : ℕ) (h : admitsBounded N 1 k B P F) :
    admitsBounded N d (k + 1) (max N B) ((N + 1) * P) (fun t => -F t) := by
  obtain ⟨qs, C, D, hlen, hq, hprod, hb, hc, hr⟩ := h
  let a := connect N d 1
  have hok := connect_ok hN d 1
  refine ⟨a :: qs, a + scale (a :: qs) - 2 - C, -1 / 6 - D, by simpa using hlen, ?_, ?_,
    (total_link hN _ d _).trans hb, ?_, ?_⟩
  · intro q hqm
    rcases List.mem_cons.mp hqm with rfl | hqm'
    · exact ⟨hok.1, hok.2.1.trans (le_max_left _ _)⟩
    · exact ⟨(hq q hqm').1, (hq q hqm').2.trans (le_max_right _ _)⟩
  · simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.add_le_add_right hok.2.1 1) hprod
  · have ha : (a : ℚ) ≤ N := Nat.cast_le.mpr hok.2.1
    obtain ⟨hl, hu⟩ := scale_bounds (a :: qs)
    rw [Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).2, hl, Nat.cast_nonneg (α := ℚ) a, Nat.cast_nonneg (α := ℚ) N],
      by linarith only [(abs_le.mp hc).1, hu, ha]⟩
  · intro t
    unfold a
    rw [link_extra hN hb, hr]
    ring

theorem admitsBounded.pair {N r q k B P : ℕ} {F : ℕ → ℚ}
    (hN : 0 < N) (hqpos : 0 < q) (hz : N ∣ q * r) (d : ℕ)
    (h : admitsBounded N r k B P F) :
    admitsBounded N d (k + 2) (max (max N q) B) ((N + 1) * ((q + 1) * P))
      (fun t => F t - q * bern (r * phase N t)) := by
  obtain ⟨qs, C, D, hlen, hq, hprod, hb, hc, hr⟩ := h
  let a := connect N d r
  have hok := connect_ok hN d r
  have he : 1 + q * r ≡ 1 [MOD N] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hz).add_left 1
  have hb' : total (q :: qs) 1 r ≡ N - 1 [MOD N] := by
    rw [total_step]
    exact (total_mod _ (Nat.ModEq.refl _) he).trans hb
  refine ⟨a :: q :: qs, a + scale (a :: q :: qs) - scale (q :: qs) + C, D,
    by simpa using hlen, ?_, ?_, (total_link hN _ d _).trans hb', ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hok.1, hok.2.1.trans ((le_max_left N q).trans (le_max_left _ B))⟩
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact ⟨hqpos, (le_max_right N x).trans (le_max_left _ B)⟩
      · exact ⟨(hq x hx'').1, (hq x hx'').2.trans (le_max_right _ B)⟩
  · simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.add_le_add_right hok.2.1 1) (Nat.mul_le_mul_left (q + 1) hprod)
  · have ha : (a : ℚ) ≤ N := Nat.cast_le.mpr hok.2.1
    obtain ⟨hl₁, hu₁⟩ := scale_bounds (a :: q :: qs)
    obtain ⟨hl₂, hu₂⟩ := scale_bounds (q :: qs)
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1, hl₁, hu₂, Nat.cast_nonneg (α := ℚ) a, Nat.cast_nonneg (α := ℚ) N],
      by linarith only [(abs_le.mp hc).2, hu₁, hl₂, ha, Nat.cast_nonneg (α := ℚ) N]⟩
  · intro t
    unfold a
    rw [pair_step hN hz hb, hr]
    ring

theorem admitsBounded.list {N B : ℕ} (hN : 3 ≤ N) (hNB : N ≤ B) (as : List Tone)
    (ha : admissible N as) (hB : ∀ a ∈ as, a.mag + 1 ≤ B) (d : ℕ) (e p : Bool) :
    admitsBounded N d (3 * as.length + 2) B
      ((N + 1) ^ (2 * as.length + 2) * (as.map (fun a => a.mag + 2)).prod)
      (fun t => signed e * synth N t as + signed p * hit N t) := by
  have hn : 0 < N := by omega
  induction as generalizing d e p with
  | nil =>
    cases p
    · refine (admitsBounded.terminal hN d).change (by simp) hNB ?_ (by simp [signed, synth])
      simp only [List.length_nil, List.map_nil, List.prod_nil, mul_zero, zero_add, mul_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    · refine ((admitsBounded.terminal hN 1).extra hn d).change (by simp) (max_le hNB hNB) ?_
        (by simp [signed, synth])
      simp only [List.length_nil, List.map_nil, List.prod_nil, mul_zero, zero_add, mul_one, pow_two]
      exact le_rfl
  | cons a as ih =>
    have hz := ha a (by simp)
    have hh : admissible N as := fun b hb => ha b (List.mem_cons_of_mem a hb)
    have hBa : a.mag + 1 ≤ B := hB a (by simp)
    have hBas : ∀ b ∈ as, b.mag + 1 ≤ B := fun b hb => hB b (List.mem_cons_of_mem a hb)
    have hprod_eq : (N + 1) * ((N + 1) * ((a.mag + 1 + 1) *
        ((N + 1) ^ (2 * as.length + 2) * (as.map (fun b => b.mag + 2)).prod))) =
        (N + 1) ^ (2 * (a :: as).length + 2) * ((a :: as).map (fun b => b.mag + 2)).prod := by
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      have hexp : 2 * (as.length + 1) + 2 = (2 * as.length + 2) + 2 := by omega
      rw [hexp, pow_add, pow_two]
      ring
    rcases sign_alternative e a.positive with he | he
    · have ht := ((ih hh hBas a.rate (!e) (!p)).pair hn (Nat.succ_pos _) hz 1).extra hn d
      refine ht.change (by simp only [List.length_cons]; omega)
        (max_le hNB (max_le (max_le hNB hBa) le_rfl))
        (le_of_eq hprod_eq) ?_
      intro t
      simp only [signed_neg, synth, Nat.cast_succ, phase]
      linarith only [congrArg (fun z : ℚ => z * (a.mag + 1) * bern (a.rate * ((t : ℚ) / N))) he]
    · have ht := (ih hh hBas a.rate e p).pair hn (Nat.succ_pos _) hz d
      have hprod_le : (N + 1) * ((a.mag + 1 + 1) *
          ((N + 1) ^ (2 * as.length + 2) * (as.map (fun b => b.mag + 2)).prod)) ≤
          (N + 1) ^ (2 * (a :: as).length + 2) * ((a :: as).map (fun b => b.mag + 2)).prod := by
        rw [← hprod_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
      refine ht.change (by simp only [List.length_cons]; omega)
        (max_le (max_le hNB hBa) le_rfl) hprod_le ?_
      intro t
      simp only [synth, Nat.cast_succ, phase]
      linarith only [congrArg (fun z : ℚ => z * (a.mag + 1) * bern (a.rate * ((t : ℚ) / N))) he]

/-! ## Bounded `expansion_exists`, `level` bound, and `exact_block` -/

theorem expansion_exists_bounded {N V B : ℕ} (hN : 3 ≤ N) (hV : 3 < V) (hNB : N ≤ B)
    (as : List Tone) (ha : admissible N as) (hB : ∀ a ∈ as, a.mag + 1 ≤ B) (p : Bool) :
    ∃ (qs : List ℕ) (C D : ℚ),
      qs.length ≤ complexity as ∧
      (∀ q ∈ qs, 0 < q ∧ q ≤ max (V * N) B) ∧
      (den qs).b ≤ 2 * (V * N + 1) * (N + 1) ^ (2 * as.length + 2) *
        (as.map (fun a => a.mag + 2)).prod ∧
      (den qs).b ≤ (max (V * N) B + 1) ^ complexity as ∧
      (den qs).b ≡ N - 1 [MOD N] ∧
      V * N ≤ (den qs).b ∧ 2 * N * (den qs).a < (den qs).b ∧
      |C| ≤ (N + 4 : ℚ) * complexity as ∧ exactExpansion N V as p qs C D := by
  obtain ⟨qs, C, D, hl, hq, hprod, hb, hc, hr⟩ :=
    admitsBounded.list hN hNB as ha hB 0 true p
  let full := attach N V qs
  let pair := den full
  have hn : 0 < N := by omega
  have hg := den_good (1 :: qs)
  have hh : V * N ≤ pair.b := (Nat.le_mul_of_pos_right _ hg.2.1).trans (Nat.le_add_left _ _)
  have hq2 : 2 * N ≤ V * N := Nat.mul_le_mul_right N (by omega)
  have hs : 2 * N * pair.a < pair.b :=
    (Nat.mul_le_mul_right _ hq2).trans_lt (Nat.lt_add_of_pos_left hg.1)
  have hlen : full.length ≤ complexity as := by
    simp only [full, attach, List.length_cons, complexity]
    omega
  have hfull_q : ∀ q ∈ full, 0 < q ∧ q ≤ max (V * N) B := by
    intro q hqm
    simp only [full, attach, List.mem_cons] at hqm
    rcases hqm with rfl | rfl | hqm'
    · exact ⟨Nat.mul_pos (by omega) hn, le_max_left _ _⟩
    · have h1 : 1 ≤ V * N := Nat.mul_pos (by omega) hn
      exact ⟨by decide, h1.trans (le_max_left _ _)⟩
    · exact ⟨(hq q hqm').1, (hq q hqm').2.trans (le_max_right _ _)⟩
  have hfull_pos : ∀ q ∈ full, 0 < q := fun q hqm => (hfull_q q hqm).1
  have hfull_max : ∀ q ∈ full, q ≤ max (V * N) B := fun q hqm => (hfull_q q hqm).2
  have hb_prod : pair.b ≤ 2 * (V * N + 1) * (N + 1) ^ (2 * as.length + 2) *
      (as.map (fun a => a.mag + 2)).prod := by
    have h1 := den_b_le_prod full hfull_pos
    simp only [full, attach, List.map_cons, List.prod_cons] at h1
    calc
      pair.b ≤ (V * N + 1) * (2 * (qs.map (fun q => q + 1)).prod) := h1
      _ = 2 * (V * N + 1) * (qs.map (fun q => q + 1)).prod := by ring
      _ ≤ 2 * (V * N + 1) * ((N + 1) ^ (2 * as.length + 2) *
          (as.map (fun a => a.mag + 2)).prod) := Nat.mul_le_mul_left _ hprod
      _ = 2 * (V * N + 1) * (N + 1) ^ (2 * as.length + 2) *
          (as.map (fun a => a.mag + 2)).prod := by ring
  have hb_pow : pair.b ≤ (max (V * N) B + 1) ^ complexity as := by
    have h1 := den_b_le_pow hfull_pos hfull_max
    exact h1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hlen)
  refine ⟨full, C + scale full - scale (1 :: qs), D + ((pair.a : ℚ) / pair.b - 1) * bern 0,
    hlen, hfull_q, hb_prod, hb_pow, ?_, hh, hs, ?_, ?_⟩
  · simpa only [total, mul_one, mul_zero, add_zero] using (initial_mod hb V).2
  · obtain ⟨hl₁, hu₁⟩ := scale_bounds full
    obtain ⟨hl₂, hu₂⟩ := scale_bounds (1 :: qs)
    simp only [complexity, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc ⊢
    have hh' := Nat.cast_nonneg (α := ℚ) N
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1, hl₁, hu₂, hh'],
      by linarith only [(abs_le.mp hc).2, hu₁, hl₂, hh']⟩
  · intro t
    have he := initial_value hn hb V t
    rw [hr] at he
    simp only [show signed true = 1 by rfl, one_mul] at he
    unfold pair full
    linarith only [he]

theorem level_le_sq_div {N a b L : ℕ} (hN : 0 < N) (hb : 0 < b) (hL : 0 < L) :
    (N : ℚ) * level N a b L ≤ (L : ℚ) ^ 2 := by
  have hNp : (0 : ℚ) < N := by exact_mod_cast hN
  have hbp : (0 : ℚ) < b := by exact_mod_cast hb
  have h1b : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hL1 : (0 : ℚ) ≤ (L : ℚ) - 1 := by
    have : (1 : ℚ) ≤ L := by exact_mod_cast hL
    linarith
  have hLp : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hap : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  have hmid : (N : ℚ) * level N a b L =
      (L : ℚ) ^ 2 - (N : ℚ) * (a : ℚ) / (2 * (b : ℚ)) * (L : ℚ) * ((L : ℚ) - 1) -
      1 / 2 - 1 / (2 * (b : ℚ)) - (L : ℚ) / 2 * (1 - 1 / (b : ℚ)) := by
    unfold level headTerm constantPart mesh
    have hNn := hNp.ne'
    have hbn := hbp.ne'
    field_simp
    ring
  rw [hmid]
  have t1 : (0 : ℚ) ≤ (N : ℚ) * (a : ℚ) / (2 * (b : ℚ)) * (L : ℚ) * ((L : ℚ) - 1) := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact div_nonneg (mul_nonneg hNp.le hap) (by linarith)
      · exact hLp
    · exact hL1
  have t2 : (0 : ℚ) ≤ 1 / (2 * (b : ℚ)) := div_nonneg zero_le_one (by linarith)
  have t3 : (0 : ℚ) ≤ (L : ℚ) / 2 * (1 - 1 / (b : ℚ)) := by
    apply mul_nonneg (div_nonneg hLp zero_le_two)
    have : 1 / (b : ℚ) ≤ 1 := (div_le_one hbp).mpr h1b
    linarith
  linarith

theorem exact_block_bounded {N V B : ℕ} (hN : 5 ≤ N) (hodd : Nat.Coprime 2 N)
    (hV : 3 < V) (hv : N ∣ V) (hNB : N ≤ B)
    (as : List Tone) (ha : admissible N as) (hB : ∀ a ∈ as, a.mag + 1 ≤ B)
    (hi : integralData N as) (hscale : 2 * complexity as ≤ V) (p : Bool) :
    ∃ (qs : List ℕ) (L : ℕ) (H : ℤ),
      exactResult N V as p qs L H ∧
      (∀ q ∈ qs, q ≤ max (V * N) B) ∧
      (den qs).b ≤ 2 * (V * N + 1) * (N + 1) ^ (2 * as.length + 2) *
        (as.map (fun a => a.mag + 2)).prod ∧
      (den qs).b ≤ (max (V * N) B + 1) ^ complexity as ∧
      L ≤ (V + 2 * complexity as) * (den qs).b ∧
      (N : ℤ) * H ≤ (L : ℤ) ^ 2 := by
  have hn : 0 < N := by omega
  obtain ⟨qs, C, D, hlen, hq, hb_prod, hb_pow, hb, hbig, hsl, hC, h⟩ :=
    expansion_exists_bounded (by omega) hV hNB as ha hB p
  let a := (den qs).a
  let b := (den qs).b
  have hg := den_good qs
  have hc : 0 < 2 * (b : ℤ) - N * a := by
    have h' : 2 * (N : ℤ) * a < b := by exact_mod_cast hsl
    have h'' : 0 ≤ (N : ℤ) * a := by exact_mod_cast Nat.zero_le _
    linarith only [h', h'']
  obtain ⟨M, hM, hm⟩ := first_length hn hb hg.2.1 hg.2.2 hv
  have hj := integral_drift hN hodd h hi hb hc hM hm
  obtain ⟨L, hL, hf, hs, hz⟩ := remove_drift hN hg.2.1 hscale hC hM hm hj
  have he (t : ℕ) (ht : t < N) : (amount N a b L t : ℚ) =
      level N a b L - paired N t as + correction N t p := by
    have hh := affine_amount hn hodd h ht hb hc hL hf
    dsimp only at hh
    rw [hz, zero_mul, sub_zero] at hh
    exact hh
  obtain ⟨v, hv'⟩ := hi 1 (by omega)
  let H : ℤ := (amount N a b L 1 : ℤ) + v
  have hH : (H : ℚ) = level N a b L := by
    unfold H
    rw [Int.cast_add, Int.cast_natCast, he 1 (by omega),
      (correction_middle hN p).1, hv']
    ring
  have hL_le : L ≤ (V + 2 * complexity as) * b := by
    have h1 : (L : ℚ) / b ≤ V + 2 * complexity as := by linarith [(abs_le.mp hs).2]
    have h2 : (L : ℚ) ≤ (V + 2 * complexity as : ℚ) * b :=
      (div_le_iff₀ (by exact_mod_cast hg.2.1 : (0 : ℚ) < b)).mp h1
    exact_mod_cast h2
  have hL_pos : 0 < L := by
    have h1 : (V : ℚ) - 2 * complexity as ≤ (L : ℚ) / b := by linarith [(abs_le.mp hs).1]
    by_cases heq : L = 0
    · subst heq
      -- Actually `fits N a b 0` would give `1/N + 1/(b*N) ∈ ℤ`, impossible since `N ≥ 5`, `b ≥ 1`
      obtain ⟨u, hu⟩ := hf
      simp only [Nat.cast_zero, mul_zero, zero_div, mesh] at hu
      have hNp : (0 : ℚ) < N := by exact_mod_cast hn
      have hbp : (0 : ℚ) < b := by exact_mod_cast hg.2.1
      have h1' : (0 : ℚ) < 1 / (N : ℚ) + 1 / ((b : ℚ) * N) := by positivity
      have h2' : 1 / (N : ℚ) + 1 / ((b : ℚ) * N) < 1 := by
        have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
        have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast hg.2.1
        have ha1 : 1 / (N : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hN5
        have ha2 : 1 / ((b : ℚ) * N) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      have hu_lt : (u : ℚ) < 0 := by linarith
      have hu_gt : (-1 : ℚ) < (u : ℚ) := by linarith
      have hu1 : u < 0 := by exact_mod_cast hu_lt
      have hu2 : -1 < u := by exact_mod_cast hu_gt
      omega
    · omega
  have hNH : (N : ℤ) * H ≤ (L : ℤ) ^ 2 := by
    have hq_le := level_le_sq_div (a := (den qs).a) hn hg.2.1 hL_pos
    rw [← hH] at hq_le
    exact_mod_cast hq_le
  refine ⟨qs, L, H, ⟨hlen, fun q hqm => (hq q hqm).1, hg.1, hg.2.1, hg.2.2, hb, hbig, hsl,
    hL, hs, hH, ?_⟩, fun q hqm => (hq q hqm).2, hb_prod, hb_pow, hL_le, hNH⟩
  intro t ht
  rw [hH]
  exact he t ht

/-! ## Strengthened `Threshold.waves` with explicit intermediate and output bit-length bounds -/

theorem energy_mem_le {xs : List Term} {p : Term} (hp : p ∈ xs) : p.2.natAbs ≤ energy xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [energy, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Nat.le_add_right _ _
    · exact (ih hp').trans (Nat.le_add_left _ _)

theorem tone_prod_eq {N : ℕ} {xs : List Term} (ha : allowed N xs) :
    ((xs.map asTone).map (fun a => a.mag + 2)).prod =
      (xs.map (fun p => p.2.natAbs + 1)).prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp := (ha p (by simp)).1
    have htail := ih (fun q hq => ha q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons, List.prod_cons]
    rw [htail, show (asTone p).mag + 2 = (asTone p).mag + 1 + 1 by omega, tone_norm hp]

/-- Strengthened conclusion of `Threshold.waves`, separating intermediate sizes
    (`qs`, `V`, `L`) from output sizes (`a, b, c, T, H`) while preserving the exact
    witnesses of `Threshold.waves`. -/
structure WavesResult (N A : ℕ) (xs : List Term) where
  qs : List ℕ
  a : ℕ
  b : ℕ
  L : ℕ
  H : ℤ
  -- Exact link to the continued fraction witness
  a_eq : a = (den qs).a
  b_eq : b = (den qs).b
  -- All original conclusions of `Threshold.waveStatement`
  a_pos : 0 < a
  cop : Nat.Coprime a b
  b_mod : b % N = N - 1
  b_ge : magnitude N A xs * N ≤ b
  slope : 2 * N * a < b
  L_dvd : N ∣ L
  L_gt : N * b < L
  min : minimal N b (2 * (b : ℤ) - N * a)
  T_gt : (N : ℤ) < bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1)
  H_gt : (magnitude N A xs : ℤ) < H
  samples : ∀ x : ℕ, x < N →
    ((coins N b (2 * (b : ℤ) - N * a)
      (bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1) + x)).card : ℚ) =
      H - wave N x xs + if x = 0 then 1 else 0
  left_wall : ∀ t : ℤ, t < bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1) →
    4 * multiplicity N b (2 * (b : ℤ) - N * a) t < 4 * H - magnitude N A xs
  right_wall : ∀ t : ℤ, bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1) + N ≤ t →
    4 * H + magnitude N A xs < 4 * multiplicity N b (2 * (b : ℤ) - N * a) t
  -- Intermediate size bounds
  qs_len : qs.length ≤ 3 * xs.length + 4
  qs_pos : ∀ q ∈ qs, 0 < q
  qs_max : ∀ q ∈ qs, q ≤ magnitude N A xs * N
  L_le : L ≤ 2 * magnitude N A xs * b
  -- Tight multiplicative output bounds
  a_lt_b : a < b
  b_le_prod : b ≤ 2 * (magnitude N A xs * N + 1) * (N + 1) ^ (2 * xs.length + 2) *
    (xs.map (fun p => p.2.natAbs + 1)).prod
  b_le_pow : b ≤ (magnitude N A xs * N + 1) ^ (3 * xs.length + 4)
  c_pos : 0 < 2 * (b : ℤ) - N * a
  c_lt : 2 * (b : ℤ) - N * a < 2 * (b : ℤ)
  T_pos : 0 < bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1)
  T_lt : bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1) <
    4 * (magnitude N A xs : ℤ) * (b : ℤ) ^ 2
  H_pos : 0 < H
  NH_le_Lsq : (N : ℤ) * H ≤ (L : ℤ) ^ 2
  H_le_Lsq : H ≤ (L : ℤ) ^ 2
  H_le_bound : H ≤ 4 * (magnitude N A xs : ℤ) ^ 2 * (b : ℤ) ^ 2
  -- Explicit polynomial bit-length bounds
  V_bitLen : bitLen (magnitude N A xs) ≤
    bitLen N + bitLen (xs.length + 2 + A + energy xs) + 7
  b_bitLen : bitLen b ≤ (3 * xs.length + 4) * bitLen (magnitude N A xs * N + 1)
  a_bitLen : bitLen a ≤ (3 * xs.length + 4) * bitLen (magnitude N A xs * N + 1)
  c_bitLen : intBitLen (2 * (b : ℤ) - N * a) ≤
    (3 * xs.length + 4) * bitLen (magnitude N A xs * N + 1) + 1
  L_bitLen : bitLen L ≤
    (3 * xs.length + 5) * bitLen (magnitude N A xs * N + 1) + 1
  T_bitLen : intBitLen (bottom N (2 * (b : ℤ) - N * a) ((L : ℤ) - 1)) ≤
    (6 * xs.length + 9) * bitLen (magnitude N A xs * N + 1) + 2
  H_bitLen : intBitLen H ≤
    (6 * xs.length + 10) * bitLen (magnitude N A xs * N + 1) + 2

theorem bottom_lt_helper {N b L V : ℕ} {c : ℤ}
    (hN : 5 ≤ N) (hc0 : 0 < c) (hc : c < 2 * (b : ℤ))
    (hLpos : 0 < L) (hL : L ≤ 2 * V * b) :
    bottom N c ((L : ℤ) - 1) < 4 * (V : ℤ) * (b : ℤ) ^ 2 := by
  have hLz : (L : ℤ) ≤ 2 * (V : ℤ) * (b : ℤ) := by exact_mod_cast hL
  have hL1 : (0 : ℤ) ≤ (L : ℤ) - 1 := by omega
  have h1 : c * ((L : ℤ) - 1) < 2 * (b : ℤ) * (L : ℤ) := by nlinarith
  have h2 : 2 * (b : ℤ) * (L : ℤ) ≤ 4 * (V : ℤ) * (b : ℤ) ^ 2 := by nlinarith
  unfold bottom
  omega

theorem H_le_helper {N b L V : ℕ} {H : ℤ}
    (hN : 5 ≤ N) (hHpos : 0 < H) (hNH : (N : ℤ) * H ≤ (L : ℤ) ^ 2) (hL : L ≤ 2 * V * b) :
    H ≤ (L : ℤ) ^ 2 ∧ H ≤ 4 * (V : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
  have hLz : (L : ℤ) ≤ 2 * (V : ℤ) * (b : ℤ) := by exact_mod_cast hL
  have h1 : H ≤ (N : ℤ) * H := by nlinarith
  have h2 : H ≤ (L : ℤ) ^ 2 := h1.trans hNH
  have h3 : (L : ℤ) ^ 2 ≤ 4 * (V : ℤ) ^ 2 * (b : ℤ) ^ 2 := by nlinarith
  exact ⟨h2, h2.trans h3⟩

/-- Strengthened `Threshold.waves` with explicit intermediate and output bit-length bounds
    for the exact baseline construction. -/
theorem waves_bounded (N A : ℕ) (xs : List Term)
    (hn : 5 ≤ N) (hodd : Nat.Coprime 2 N) (ha : allowed N xs) (hi : integral N xs) :
    Nonempty (WavesResult N A xs) := by
  let V := magnitude N A xs
  let as := xs.map asTone
  let R := radius N A xs
  have hR : N + energy xs + 2 + 2 * complexity as < R := radius_size hn A xs
  have hV : V = 4 * R := radius_eq N A xs
  have hv : N ∣ V := dvd_mul_of_dvd_left (dvd_mul_left N 100) _
  have hit : integralData N as := by
    intro t ht
    rw [show as = xs.map asTone by rfl, paired_list ha]
    exact hi t ht
  have hB_le : ∀ a ∈ as, a.mag + 1 ≤ V * N := by
    intro a ham
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ham
    rw [tone_norm (ha p hp).1]
    have h1 : p.2.natAbs ≤ energy xs := energy_mem_le hp
    have h2 : energy xs ≤ V := by
      have : energy xs ≤ xs.length + 2 + A + energy xs := by omega
      have h3 : xs.length + 2 + A + energy xs ≤ 100 * N * (xs.length + 2 + A + energy xs) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact this.trans h3
    exact h1.trans (h2.trans (Nat.le_mul_of_pos_right V (by omega)))
  have hNVN : N ≤ V * N := Nat.le_mul_of_pos_left N (by omega)
  obtain ⟨qs, L, H, ⟨hqlen, hqpos, ha', hb, hab, hmod, hbig, hsl, hL, hs, _, hsample⟩,
      hqmax, hb_prod, hb_pow, hL_le_raw, hNH⟩ :=
    exact_block_bounded hn hodd (by omega : 3 < V) hv hNVN as (admissible_list ha) hB_le hit
      (by omega) true
  rw [max_self] at hqmax hb_pow
  let a := (den qs).a
  let b := (den qs).b
  let c : ℤ := 2 * (b : ℤ) - N * a
  let T : ℤ := bottom N c ((L : ℤ) - 1)
  have hn' : N < b := (show N < V * N by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (show 1 < V by omega) (show 0 < N by omega)).trans_le hbig
  have hm : minimal N b c :=
    generators (by omega) (by exact_mod_cast hn') (by exact_mod_cast ha')
      (by exact_mod_cast hsl) (nat_bezout hab) (b_coprime (by omega) hmod)
      (by simpa using nat_bezout hodd) rfl
  have ⟨hl, hNl⟩ := enough_length hb (show 2 * complexity as < R by omega) (by omega : N < R)
    hV hs
  have hc := hm.2.2.1
  have ht := enough_amount hn hn' hc hl
  have hs' (x : ℕ) (hx : x < N) :
      ((coins N b c (T + x)).card : ℚ) = H - wave N x xs + if x = 0 then 1 else 0 := by
    simpa only [as, paired_list ha, correction, ite_true, leftHit] using hsample x hx
  have hwin := within (show energy xs + 2 < R by omega) hs'
  obtain ⟨ht', hH, hleft, hright⟩ := walls hm.1 (by omega) (by omega) hm.2.2.2.2.2.1
    (by omega : 0 < R) ht hwin
  have hb' : b % N = N - 1 :=
    Eq.trans (show b % N = (N - 1) % N from hmod) (Nat.mod_eq_of_lt (by omega))
  -- Clean upper bounds
  have hlen_xs : complexity as = 3 * xs.length + 4 := by simp [complexity, as]
  have hqlen' : qs.length ≤ 3 * xs.length + 4 := by rwa [hlen_xs] at hqlen
  have hb_prod' : b ≤ 2 * (V * N + 1) * (N + 1) ^ (2 * xs.length + 2) *
      (xs.map (fun p => p.2.natAbs + 1)).prod := by
    rw [← tone_prod_eq ha]
    simpa only [b, as, List.length_map] using hb_prod
  have hb_pow' : b ≤ (V * N + 1) ^ (3 * xs.length + 4) := by rwa [hlen_xs] at hb_pow
  have ha_lt_b : a < b := by
    have h1 : 1 * a ≤ 2 * N * a := Nat.mul_le_mul_right a (by omega)
    have h2 : 2 * N * a < b := hsl
    omega
  have hc_pos : 0 < c := by omega
  have hc_lt : c < 2 * (b : ℤ) := by
    have : (0 : ℤ) < (N : ℤ) * a := by exact_mod_cast Nat.mul_pos (by omega) ha'
    unfold c; omega
  have hL_le : L ≤ 2 * V * b := by
    have h2c : 2 * complexity as ≤ V := by omega
    exact hL_le_raw.trans (Nat.mul_le_mul_right b (by omega))
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hNl
  have hT_pos : 0 < T := by omega
  have hT_lt : T < 4 * (V : ℤ) * (b : ℤ) ^ 2 :=
    bottom_lt_helper hn hc_pos hc_lt hL_pos hL_le
  have hH_pos : 0 < H := by rw [← hV] at hH; omega
  have ⟨hH_le_Lsq, hH_le_bound⟩ := H_le_helper hn hH_pos hNH hL_le
  -- Bit-length bounds
  have hV_bitLen : bitLen V ≤ bitLen N + bitLen (xs.length + 2 + A + energy xs) + 7 := by
    have h100 : bitLen 100 = 7 := by decide
    have h1 := bitLen_mul (100 * N) (xs.length + 2 + A + energy xs)
    have h2 := bitLen_mul 100 N
    change bitLen (100 * N * (xs.length + 2 + A + energy xs)) ≤ _
    omega
  have hM_ge_V : V ≤ V * N + 1 := by
    have : V ≤ V * N := Nat.le_mul_of_pos_right V (by omega)
    omega
  have hV_le_VN1 : bitLen V ≤ bitLen (V * N + 1) := bitLen_mono hM_ge_V
  have hb_bitLen : bitLen b ≤ (3 * xs.length + 4) * bitLen (V * N + 1) :=
    bitLen_of_le_pow (by omega) hb_pow'
  have ha_bitLen : bitLen a ≤ (3 * xs.length + 4) * bitLen (V * N + 1) :=
    (bitLen_mono ha_lt_b.le).trans hb_bitLen
  have hc_bitLen : intBitLen c ≤ (3 * xs.length + 4) * bitLen (V * N + 1) + 1 := by
    have hcn : c.natAbs ≤ 2 * b := by omega
    have h1 := (intBitLen_mono hcn).trans (bitLen_mul 2 b)
    have h2 : bitLen 2 = 2 := by decide
    -- Better: `c < 2 * b < 2 * 2 ^ bitLen b = 2 ^ (bitLen b + 1)`
    have hlt : c.natAbs < 2 ^ (bitLen b + 1) := by
      rw [pow_succ']
      have := lt_two_pow_bitLen b
      omega
    have h3 := bitLen_le_of_lt_two_pow (Nat.succ_pos _) hlt
    exact h3.trans (Nat.add_le_add_right hb_bitLen 1)
  have hL_bitLen : bitLen L ≤ (3 * xs.length + 5) * bitLen (V * N + 1) + 1 := by
    have hlt : L < 2 ^ (bitLen V + bitLen b + 1) := by
      have h1 : V * b < 2 ^ (bitLen V + bitLen b) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' (lt_two_pow_bitLen V) (lt_two_pow_bitLen b)
      have h2 : L ≤ 2 * (V * b) := by simpa [mul_assoc] using hL_le
      rw [pow_succ']
      omega
    have h2 := bitLen_le_of_lt_two_pow (Nat.succ_pos _) hlt
    have hmul : (3 * xs.length + 5) * bitLen (V * N + 1) =
        bitLen (V * N + 1) + (3 * xs.length + 4) * bitLen (V * N + 1) := by ring
    omega
  have hT_bitLen : intBitLen T ≤ (6 * xs.length + 9) * bitLen (V * N + 1) + 2 := by
    have hTn : T.natAbs < 4 * (V * b ^ 2) := by
      have hz : (T.natAbs : ℤ) < ((4 * (V * b ^ 2) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hT_pos.le]
        push_cast
        linarith [hT_lt]
      exact_mod_cast hz
    have hlt : T.natAbs < 2 ^ (bitLen V + 2 * bitLen b + 2) := by
      have h1 : V * b ^ 2 < 2 ^ (bitLen V + 2 * bitLen b) := by
        rw [pow_add, two_mul, pow_add, pow_two]
        have hb2 : b * b < 2 ^ bitLen b * 2 ^ bitLen b :=
          Nat.mul_lt_mul'' (lt_two_pow_bitLen b) (lt_two_pow_bitLen b)
        exact Nat.mul_lt_mul'' (lt_two_pow_bitLen V) hb2
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      omega
    have h2 := bitLen_le_of_lt_two_pow (by omega) hlt
    have hmul : (6 * xs.length + 9) * bitLen (V * N + 1) =
        bitLen (V * N + 1) + 2 * ((3 * xs.length + 4) * bitLen (V * N + 1)) := by ring
    unfold intBitLen
    omega
  have hH_bitLen : intBitLen H ≤ (6 * xs.length + 10) * bitLen (V * N + 1) + 2 := by
    have hHn : H.natAbs ≤ 4 * (V ^ 2 * b ^ 2) := by
      have hz : (H.natAbs : ℤ) ≤ ((4 * (V ^ 2 * b ^ 2) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hH_pos.le]
        push_cast
        linarith [hH_le_bound]
      exact_mod_cast hz
    have hlt : H.natAbs < 2 ^ (2 * bitLen V + 2 * bitLen b + 2) := by
      have hV2 : V ^ 2 < 2 ^ (2 * bitLen V) := by
        rw [two_mul, pow_add, pow_two]
        exact Nat.mul_lt_mul'' (lt_two_pow_bitLen V) (lt_two_pow_bitLen V)
      have hb2 : b ^ 2 < 2 ^ (2 * bitLen b) := by
        rw [two_mul, pow_add, pow_two]
        exact Nat.mul_lt_mul'' (lt_two_pow_bitLen b) (lt_two_pow_bitLen b)
      have h1 : V ^ 2 * b ^ 2 < 2 ^ (2 * bitLen V + 2 * bitLen b) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' hV2 hb2
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      omega
    have h2 := bitLen_le_of_lt_two_pow (by omega) hlt
    have hmul : (6 * xs.length + 10) * bitLen (V * N + 1) =
        2 * bitLen (V * N + 1) + 2 * ((3 * xs.length + 4) * bitLen (V * N + 1)) := by ring
    unfold intBitLen
    omega
  exact ⟨{
    qs := qs, a := a, b := b, L := L, H := H,
    a_eq := rfl, b_eq := rfl,
    a_pos := ha', cop := hab, b_mod := hb', b_ge := hbig, slope := hsl,
    L_dvd := hL, L_gt := hNl, min := hm, T_gt := ht',
    H_gt := by rw [show magnitude N A xs = 4 * R from hV]; exact hH,
    samples := hs',
    left_wall := by rw [show magnitude N A xs = 4 * R from hV]; exact hleft,
    right_wall := by rw [show magnitude N A xs = 4 * R from hV]; exact hright,
    qs_len := hqlen', qs_pos := hqpos, qs_max := hqmax, L_le := hL_le,
    a_lt_b := ha_lt_b, b_le_prod := hb_prod', b_le_pow := hb_pow',
    c_pos := hc_pos, c_lt := hc_lt, T_pos := hT_pos, T_lt := hT_lt,
    H_pos := hH_pos, NH_le_Lsq := hNH, H_le_Lsq := hH_le_Lsq, H_le_bound := hH_le_bound,
    V_bitLen := hV_bitLen, b_bitLen := hb_bitLen, a_bitLen := ha_bitLen,
    c_bitLen := hc_bitLen, L_bitLen := hL_bitLen, T_bitLen := hT_bitLen,
    H_bitLen := hH_bitLen
  }⟩

/-- Direct recovery of the untouched baseline `Threshold.waveStatement`. -/
theorem waves_recovers_baseline : Threshold.waveStatement := by
  intro N A xs hn hodd ha hi
  obtain ⟨r⟩ := waves_bounded N A xs hn hodd ha hi
  exact ⟨r.a, r.b, r.L, r.H, r.a_pos, r.cop, r.b_mod, r.b_ge, r.slope, r.L_dvd, r.L_gt,
    r.min, r.T_gt, r.H_gt, r.samples, r.left_wall, r.right_wall⟩

end Followup
