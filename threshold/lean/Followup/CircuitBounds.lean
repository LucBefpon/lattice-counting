import Followup.WavesBounds
import Verifier.Universal

/-!
# Explicit polynomial bit-length bounds for `Approx.Translation.circuit` and `Verifier.solution`

Preserves the exact constructions of `TranslationSeries`, `TranslationRealize`,
`TranslationSelector`, `TranslationDigits`, `TranslationCircuit`, and `Verifier.Universal`,
tracking every intermediate parameter (`U_merged`, `B`, `J`, `D`, `C.den`, `U`, `G`,
`H_table`, `S`, `M`, `A`, `ys`, `V`, `qs`, `L`, `H`) and every output parameter
(`N, b, c, T, κ`).

Also proves a formal lower bound showing why `Verifier.statement` without a bound on
check support cardinality (`c.scope.card`) can force exponential `rows (tables f cs)`.
-/

namespace Followup
set_option autoImplicit false
open Approx.Translation Threshold Lookup Verifier Finset

/-! ## Bounded `produces` preserving exact product denominators -/

def producesBounded (N k U W : ℕ) (F : ℕ → ℚ) : Prop :=
  0 < U ∧ ∀ z : ℤ, ∃ xs : List Term,
    xs.length ≤ k ∧ allowed N xs ∧ integral N xs ∧
    energy xs ≤ 2 * N ^ 2 * U * W * z.natAbs ∧
    ∀ t, wave N t xs = (N : ℚ) ^ 2 * U * z * F t

theorem energy_append (xs ys : List Term) : energy (xs ++ ys) = energy xs + energy ys := by
  simp [energy, List.map_append, List.sum_append]

theorem producesBounded.to_produces {N k U W : ℕ} {F : ℕ → ℚ}
    (h : producesBounded N k U W F) : produces N k F := by
  obtain ⟨hU, hf⟩ := h
  refine ⟨U, hU, fun z => ?_⟩
  obtain ⟨xs, hlen, ha, hi, _, hw⟩ := hf z
  exact ⟨xs, hlen, ha, hi, hw⟩

theorem producesBounded.zero (N : ℕ) : producesBounded N 0 1 0 (fun _ => 0) := by
  refine ⟨by decide, fun _ => ⟨[], by simp, by simp [allowed], fun _ _ => ⟨0, by simp [wave]⟩,
    by simp [energy], by simp [wave]⟩⟩

theorem producesBounded.change {N k U W : ℕ} {F G : ℕ → ℚ}
    (h : producesBounded N k U W F) (he : ∀ t, F t = G t) : producesBounded N k U W G := by
  rw [← funext he]
  exact h

theorem producesBounded.weaken_W {N k U W W' : ℕ} {F : ℕ → ℚ}
    (h : producesBounded N k U W F) (hW : W ≤ W') : producesBounded N k U W' F := by
  obtain ⟨hU, hf⟩ := h
  refine ⟨hU, fun z => ?_⟩
  obtain ⟨xs, hlen, ha, hi, he, hw⟩ := hf z
  refine ⟨xs, hlen, ha, hi, he.trans ?_, hw⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW)

theorem producesBounded.add {N k k' U V W W' : ℕ} {F G : ℕ → ℚ}
    (h : producesBounded N k U W F) (h' : producesBounded N k' V W' G) :
    producesBounded N (k + k') (U * V) (W + W') (fun t => F t + G t) := by
  obtain ⟨hU, hf⟩ := h
  obtain ⟨hV, hg⟩ := h'
  refine ⟨Nat.mul_pos hU hV, fun z => ?_⟩
  obtain ⟨x, hx, hax, hix, hex, hwx⟩ := hf ((V : ℤ) * z)
  obtain ⟨y, hy, hay, hiy, hey, hwy⟩ := hg ((U : ℤ) * z)
  refine ⟨x ++ y, by rw [List.length_append]; exact Nat.add_le_add hx hy,
    list_allowed hax hay, list_integral hix hiy, ?_, ?_⟩
  · rw [energy_append]
    have hx' : energy x ≤ 2 * N ^ 2 * (U * V) * W * z.natAbs := by
      have h1 : ((V : ℤ) * z).natAbs = V * z.natAbs := by simp [Int.natAbs_mul]
      rw [h1] at hex
      exact hex.trans_eq (by ring)
    have hy' : energy y ≤ 2 * N ^ 2 * (U * V) * W' * z.natAbs := by
      have h1 : ((U : ℤ) * z).natAbs = U * z.natAbs := by simp [Int.natAbs_mul]
      rw [h1] at hey
      exact hey.trans_eq (by ring)
    calc
      energy x + energy y ≤ 2 * N ^ 2 * (U * V) * W * z.natAbs +
          2 * N ^ 2 * (U * V) * W' * z.natAbs := Nat.add_le_add hx' hy'
      _ = 2 * N ^ 2 * (U * V) * (W + W') * z.natAbs := by ring
  · intro t
    rw [wave_append, hwx, hwy, Nat.cast_mul, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast]
    ring

theorem producesBounded.scale {N k U W M : ℕ} {F : ℕ → ℚ}
    (c : ℚ) (hc : |c| ≤ (M : ℚ)) (h : producesBounded N k U W F) :
    producesBounded N k (U * c.den) (M * W) (fun t => c * F t) := by
  obtain ⟨hU, hf⟩ := h
  refine ⟨Nat.mul_pos hU c.den_pos, fun z => ?_⟩
  obtain ⟨x, hx, hax, hix, hex, hwx⟩ := hf (c.num * z)
  refine ⟨x, hx, hax, hix, ?_, ?_⟩
  · have hnum : c.num.natAbs ≤ M * c.den := rat_num_natAbs_le hc
    rw [Int.natAbs_mul] at hex
    calc
      energy x ≤ 2 * N ^ 2 * U * W * (c.num.natAbs * z.natAbs) := hex
      _ ≤ 2 * N ^ 2 * U * W * ((M * c.den) * z.natAbs) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnum)
      _ = 2 * N ^ 2 * (U * c.den) * (M * W) * z.natAbs := by ring
  · intro t
    rw [hwx, Nat.cast_mul, Int.cast_mul, ← Rat.den_mul_eq_num]
    ring

theorem producesBounded.basic {N : ℕ} (hN : 0 < N) (r : ℕ) :
    producesBounded N 1 1 1 (difference ((r : ℚ) / N)) := by
  refine ⟨by decide, fun z => ?_⟩
  by_cases hz : z = 0
  · exact ⟨[], by simp, by simp [allowed], fun _ _ => ⟨0, by simp [wave]⟩,
      by simp [energy, hz], by simp [hz, wave]⟩
  refine ⟨[(r, 2 * (N : ℤ) ^ 2 * z)], by simp, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    simp only
    refine ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ (by omega))) hz, ?_⟩
    simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
  · intro t _
    obtain ⟨u, hu⟩ := basic_integral hN r t
    refine ⟨z * u, ?_⟩
    rw [wave_singleton, Int.cast_mul, ← hu]
    ring
  · simp only [energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_one]
    change 2 * N ^ 2 * z.natAbs ≤ 2 * N ^ 2 * z.natAbs
    exact le_rfl
  · intro t
    rw [wave_singleton, Nat.cast_one, mul_one]

theorem producesBounded.sampled {N E m : ℕ} (hN : 0 < N) (hd : m ∣ N) (hE : E ∣ N)
    (d : ℤ) (h : 0 ≤ d) :
    producesBounded N 1 1 1 (difference (1 / (m : ℚ) + d / E)) := by
  have he : (↑(N / m + d.toNat * (N / E) : ℕ) : ℚ) / N = 1 / (m : ℚ) + d / E := by
    rw [Nat.cast_add, Nat.cast_mul, add_div, inverse_rate hN hd, mul_div_assoc,
      inverse_rate hN hE, ← Int.cast_natCast d.toNat, Int.toNat_of_nonneg h]
    ring
  rw [← he]
  exact producesBounded.basic hN _

theorem producesBounded.sum {N k : ℕ} (m U_max W_max : ℕ) (f : ℕ → ℕ → ℚ)
    (h : ∀ j, j < m → ∃ U, U ≤ U_max ∧ producesBounded N k U W_max (f j)) :
    ∃ U, U ≤ U_max ^ m ∧
      producesBounded N (m * k) U (m * W_max) (fun t => ∑ j ∈ range m, f j t) := by
  induction m with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    simpa using producesBounded.zero N
  | succ m ih =>
    obtain ⟨U₁, hU₁, hp₁⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨U₂, hU₂, hp₂⟩ := h m (Nat.lt_succ_self m)
    refine ⟨U₁ * U₂, ?_, ?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul hU₁ hU₂
    · rw [Nat.succ_mul, Nat.succ_mul]
      exact (hp₁.add hp₂).change (fun t => (sum_range_succ _ _).symm)

/-! ## Bounded local-table synthesis (`TranslationRealize`) -/

theorem producesBounded.three {N E m : ℕ} (hN : 0 < N) (hd : m ∣ N) (hE : E ∣ N) (j : ℕ) :
    ∃ U, U ≤ 4 * m ^ 6 ∧ producesBounded N 3 U 7 (Approx.Translation.three E m j) := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hd hN
  have hmp : (0 : ℚ) < m := by exact_mod_cast hm
  let d := node E m j
  let α := offset E m j
  have hd₀ : 0 ≤ d := by
    have h : (0 : ℚ) ≤ (E : ℚ) * j / m :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have ha := h.trans (Int.le_ceil _)
    change (0 : ℚ) ≤ (d : ℚ) at ha
    exact_mod_cast ha
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.le_ceil _)
  have hα1 : α < 1 := by
    unfold α offset node
    linarith only [Int.ceil_lt_add_one ((E : ℚ) * j / m)]
  let r : ℤ := (m : ℤ) * d - (E : ℤ) * j
  have hmα : (m : ℚ) * α = (r : ℚ) := by
    unfold α offset r d
    have hmn := hmp.ne'
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  let c₀ : ℚ := (α + 1) * (α + 2) / 2
  let c₁ : ℚ := -(α * (α + 2))
  let c₂ : ℚ := α * (α + 1) / 2
  have hc₀_abs : |c₀| ≤ (3 : ℕ) := by
    unfold c₀
    rw [abs_of_nonneg (by nlinarith)]
    norm_num
    nlinarith
  have hc₁_abs : |c₁| ≤ (3 : ℕ) := by
    unfold c₁
    rw [abs_neg, abs_of_nonneg (by nlinarith)]
    norm_num
    nlinarith
  have hc₂_abs : |c₂| ≤ (1 : ℕ) := by
    unfold c₂
    rw [abs_of_nonneg (by nlinarith)]
    norm_num
    nlinarith
  have hc₀_den : c₀.den ≤ 2 * m ^ 2 := by
    apply rat_den_le_of_mul_int (by positivity)
    refine ⟨(r + m) * (r + 2 * m), ?_⟩
    unfold c₀
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.cast_mul, Int.cast_add,
      Int.cast_natCast, Int.cast_ofNat]
    have h1 : (m : ℚ) * (α + 1) = (r : ℚ) + m := by linarith
    have h2 : (m : ℚ) * (α + 2) = (r : ℚ) + 2 * m := by linarith
    calc
      2 * (m : ℚ) ^ 2 * ((α + 1) * (α + 2) / 2)
          = ((m : ℚ) * (α + 1)) * ((m : ℚ) * (α + 2)) := by ring
      _ = ((r : ℚ) + m) * ((r : ℚ) + 2 * m) := by rw [h1, h2]
  have hc₁_den : c₁.den ≤ m ^ 2 := by
    apply rat_den_le_of_mul_int (by positivity)
    refine ⟨-(r * (r + 2 * m)), ?_⟩
    unfold c₁
    simp only [Nat.cast_pow, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
      Int.cast_natCast]
    have h2 : (m : ℚ) * (α + 2) = (r : ℚ) + 2 * m := by linarith
    calc
      (m : ℚ) ^ 2 * -(α * (α + 2))
          = -(((m : ℚ) * α) * ((m : ℚ) * (α + 2))) := by ring
      _ = -((r : ℚ) * ((r : ℚ) + 2 * m)) := by rw [hmα, h2]
  have hc₂_den : c₂.den ≤ 2 * m ^ 2 := by
    apply rat_den_le_of_mul_int (by positivity)
    refine ⟨r * (r + m), ?_⟩
    unfold c₂
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.cast_mul, Int.cast_add,
      Int.cast_natCast]
    have h1 : (m : ℚ) * (α + 1) = (r : ℚ) + m := by linarith
    calc
      2 * (m : ℚ) ^ 2 * (α * (α + 1) / 2)
          = ((m : ℚ) * α) * ((m : ℚ) * (α + 1)) := by ring
      _ = (r : ℚ) * ((r : ℚ) + m) := by rw [hmα, h1]
  have h₀ := (producesBounded.sampled hN hd hE d hd₀).scale c₀ hc₀_abs
  have h₁ := (producesBounded.sampled hN hd hE (d + 1) (by omega)).scale c₁ hc₁_abs
  have h₂ := (producesBounded.sampled hN hd hE (d + 2) (by omega)).scale c₂ hc₂_abs
  have hcomb := ((h₀.add h₁).add h₂).change (G := Approx.Translation.three E m j) (fun t => by
    unfold Approx.Translation.three interpolate c₀ c₁ c₂ d α
    ring)
  refine ⟨1 * c₀.den * (1 * c₁.den) * (1 * c₂.den), ?_, ?_⟩
  · calc
      1 * c₀.den * (1 * c₁.den) * (1 * c₂.den)
          ≤ (2 * m ^ 2) * m ^ 2 * (2 * m ^ 2) := by
            simp only [one_mul]
            exact Nat.mul_le_mul (Nat.mul_le_mul hc₀_den hc₁_den) hc₂_den
      _ = 4 * m ^ 6 := by ring
  · simpa only [Nat.mul_one] using hcomb

theorem second_natAbs_le {G : ℤ → ℤ} {M_val : ℕ} (hG : ∀ i : ℤ, (G i).natAbs ≤ M_val) (j : ℤ) :
    (second G j).natAbs ≤ 4 * M_val := by
  have h1 := hG (j + 1)
  have h2 := hG j
  have h3 := hG (j - 1)
  unfold second
  omega

theorem producesBounded.table {N E m M_val : ℕ} (hN : 0 < N) (hd : m ∣ N) (hE : E ∣ N)
    (G : ℤ → ℤ) (hG : ∀ i : ℤ, (G i).natAbs ≤ M_val) :
    ∃ U, U ≤ (8 * m ^ 6) ^ m ∧
      producesBounded N (m * 3) U (28 * m ^ 2 * M_val) (readTable E m G) := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hd hN
  obtain ⟨Us, hUs, hps⟩ :=
    producesBounded.sum m (4 * m ^ 6) (28 * M_val)
      (fun j t => (second G j : ℚ) * Approx.Translation.three E m j t) (fun j _ => by
        obtain ⟨Uj, hUj, hpj⟩ := producesBounded.three hN hd hE j
        have habs : |(second G j : ℚ)| ≤ ((4 * M_val : ℕ) : ℚ) := by
          have hs := second_natAbs_le hG j
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast hs
        have hsc := hpj.scale (second G j : ℚ) habs
        have hden1 : ((second G j : ℚ)).den = 1 := Rat.den_intCast _
        rw [hden1, mul_one, show 4 * M_val * 7 = 28 * M_val by ring] at hsc
        exact ⟨Uj, hUj, hsc⟩)
  have hm2_abs : |(m : ℚ) / 2| ≤ (m : ℚ) := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) zero_le_two)]
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hm2_den : ((m : ℚ) / 2).den ≤ 2 := by
    apply rat_den_le_of_mul_int (by decide)
    exact ⟨m, by simp; ring⟩
  have hfinal := (hps.scale ((m : ℚ) / 2) hm2_abs).change (G := readTable E m G) (fun t => rfl)
  refine ⟨Us * ((m : ℚ) / 2).den, ?_, ?_⟩
  · have h2le : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using this
    calc
      Us * ((m : ℚ) / 2).den ≤ (4 * m ^ 6) ^ m * 2 := Nat.mul_le_mul hUs hm2_den
      _ ≤ (4 * m ^ 6) ^ m * 2 ^ m := Nat.mul_le_mul_left _ h2le
      _ = (4 * m ^ 6 * 2) ^ m := (Nat.mul_pow _ _ _).symm
      _ = (8 * m ^ 6) ^ m := by ring_nf
  · exact hfinal.weaken_W (le_of_eq (by ring))

theorem producesBounded.merged {N E m_max M_val : ℕ} (hN : 0 < N) (hE : E ∣ N)
    (xs : List LocalTable) (hx : validTables N E xs)
    (hper : ∀ a ∈ xs, a.period ≤ m_max)
    (hval : ∀ a ∈ xs, ∀ t : ℤ, (a.value t).natAbs ≤ M_val) :
    ∃ U, U ≤ (8 * m_max ^ 6) ^ rows xs ∧
      producesBounded N (rows xs * 3) U (28 * m_max * rows xs * M_val)
        (Approx.Translation.merged E xs) := by
  induction xs with
  | nil =>
    refine ⟨1, by simp [rows], ?_⟩
    rw [show rows [] * 3 = 0 by simp [rows], show 28 * m_max * rows [] * M_val = 0 by simp [rows]]
    exact (producesBounded.zero N).change (fun _ => by simp [Approx.Translation.merged])
  | cons a xs ih =>
    have ha_dvd := (hx a (by simp)).1
    have ha_per : a.period ≤ m_max := hper a (by simp)
    have ha_val : ∀ t : ℤ, (a.value t).natAbs ≤ M_val := hval a (by simp)
    obtain ⟨U₁, hU₁, hp₁⟩ := producesBounded.table hN ha_dvd hE a.value ha_val
    obtain ⟨U₂, hU₂, hp₂⟩ := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
      (fun b hb => hper b (List.mem_cons_of_mem a hb))
      (fun b hb => hval b (List.mem_cons_of_mem a hb))
    refine ⟨U₁ * U₂, ?_, ?_⟩
    · have h1 : (8 * a.period ^ 6) ^ a.period ≤ (8 * m_max ^ 6) ^ a.period :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ha_per 6)) _
      have hrows : rows (a :: xs) = a.period + rows xs := by simp [rows]
      rw [hrows, pow_add]
      exact Nat.mul_le_mul (hU₁.trans h1) hU₂
    · have hrows3 : rows (a :: xs) * 3 = a.period * 3 + rows xs * 3 := by simp [rows, add_mul]
      have hW_le : 28 * a.period ^ 2 * M_val + 28 * m_max * rows xs * M_val ≤
          28 * m_max * rows (a :: xs) * M_val := by
        have hrows : rows (a :: xs) = a.period + rows xs := by simp [rows]
        rw [hrows]
        have hsq : a.period ^ 2 ≤ m_max * a.period := by
          rw [pow_two, mul_comm m_max]
          exact Nat.mul_le_mul_left a.period ha_per
        have hmul : 28 * a.period ^ 2 * M_val ≤ 28 * (m_max * a.period) * M_val :=
          Nat.mul_le_mul_right M_val (Nat.mul_le_mul_left 28 hsq)
        calc
          28 * a.period ^ 2 * M_val + 28 * m_max * rows xs * M_val
              ≤ 28 * (m_max * a.period) * M_val + 28 * m_max * rows xs * M_val :=
            Nat.add_le_add_right hmul _
          _ = 28 * m_max * (a.period + rows xs) * M_val := by ring
      rw [hrows3]
      exact ((hp₁.add hp₂).weaken_W hW_le).change (fun _ => by simp [Approx.Translation.merged])

/-! ## Bounded selector (`TranslationSelector`) and digits (`TranslationDigits`) -/

theorem average_mul_N_int {N E : ℕ} (hN : 0 < N) (xs : List LocalTable)
    (hx : validTables N E xs) : ∃ z : ℤ, (N : ℚ) * average xs = z := by
  induction xs with
  | nil => exact ⟨0, by simp [average]⟩
  | cons a xs ih =>
    obtain ⟨q, hq⟩ := (hx a (by simp)).1
    have ha_pos : 0 < a.period := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ hN
    obtain ⟨z, hz⟩ := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
    refine ⟨(q : ℤ) * (∑ j ∈ range a.period, a.value j) + z, ?_⟩
    simp only [average, List.map_cons, List.sum_cons, mul_add, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ← hz]
    congr 1
    unfold mean
    have hap : (a.period : ℚ) ≠ 0 := (by exact_mod_cast ha_pos : (0 : ℚ) < a.period).ne'
    have hNq : (N : ℚ) = (a.period : ℚ) * (q : ℚ) := by exact_mod_cast hq
    rw [hNq]
    field_simp

theorem abs_average_le {N E M_val : ℕ} (hN : 0 < N) (xs : List LocalTable)
    (hx : validTables N E xs) (hval : ∀ a ∈ xs, ∀ t : ℤ, (a.value t).natAbs ≤ M_val) :
    |average xs| ≤ ((rows xs * M_val : ℕ) : ℚ) := by
  induction xs with
  | nil => simp [average, rows]
  | cons a xs ih =>
    have ha_pos : 0 < a.period := Nat.pos_of_dvd_of_pos (hx a (by simp)).1 hN
    have hmp : (0 : ℚ) < a.period := by exact_mod_cast ha_pos
    have hsum : |(∑ j ∈ range a.period, a.value j : ℤ)| ≤ (a.period : ℤ) * (M_val : ℤ) := by
      have h1 : |(∑ j ∈ range a.period, a.value j : ℤ)| ≤
          ∑ j ∈ range a.period, |a.value j| := Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ j ∈ range a.period, |a.value j|) ≤ ∑ _j ∈ range a.period, (M_val : ℤ) := by
        refine sum_le_sum fun j _ => ?_
        have hj := hval a (by simp) j
        rw [← Int.natCast_natAbs]
        exact_mod_cast hj
      rw [sum_const, card_range, nsmul_eq_mul] at h2
      exact h1.trans h2
    have hmean : |mean a.period a.value| ≤ (a.period : ℚ) * (M_val : ℚ) := by
      unfold mean
      rw [abs_div, abs_of_pos hmp, div_le_iff₀ hmp]
      have hsum_q : |((∑ j ∈ range a.period, a.value j : ℤ) : ℚ)| ≤
          (a.period : ℚ) * (M_val : ℚ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hsum
      have h1a : (1 : ℚ) ≤ a.period := by exact_mod_cast ha_pos
      have hM0 : (0 : ℚ) ≤ M_val := Nat.cast_nonneg M_val
      have hmul : (a.period : ℚ) * (M_val : ℚ) ≤ (a.period : ℚ) * (M_val : ℚ) * (a.period : ℚ) :=
        le_mul_of_one_le_right (mul_nonneg hmp.le hM0) h1a
      exact hsum_q.trans hmul
    have htail := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
      (fun b hb => hval b (List.mem_cons_of_mem a hb))
    rw [Nat.cast_mul] at htail
    simp only [average, rows, List.map_cons, List.sum_cons, add_mul, Nat.cast_add, Nat.cast_mul]
    exact (abs_add_le _ _).trans (add_le_add hmean htail)

theorem rat_mul_abs_int {N : ℕ} {q : ℚ} (h : ∃ z : ℤ, (N : ℚ) * q = z) :
    ∃ z : ℤ, (N : ℚ) * |q| = z := by
  obtain ⟨z, hz⟩ := h
  refine ⟨|z|, ?_⟩
  rw [Int.cast_abs, ← hz, abs_mul]
  congr 1
  exact (abs_of_nonneg (Nat.cast_nonneg (α := ℚ) N)).symm

/-- Strengthened `table_terms` exposing intermediate denominator `U_merged`, final `U`,
    offset `H`, and energy of `ys`, using the exact construction of `TranslationSelector.lean`. -/
theorem table_terms_bounded {N E m_max M_val : ℕ} (hN : 0 < N) (hd : E ∣ N)
    (xs : List LocalTable) (hx : validTables N E xs)
    (hper : ∀ a ∈ xs, a.period ≤ m_max)
    (hval : ∀ a ∈ xs, ∀ t : ℤ, (a.value t).natAbs ≤ M_val) :
    ∃ (U_m U : ℕ) (H : ℤ) (ys : List Term),
      selection N E xs U H ys ∧
      0 < U_m ∧
      U_m ≤ (8 * m_max ^ 6) ^ rows xs ∧
      U ≤ N ^ 2 * U_m ∧
      let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
      H.natAbs ≤ 5 * N ^ 7 * U_m ^ 2 * W₀ ∧
      energy ys ≤ 10 * N ^ 8 * U_m ^ 2 * W₀ := by
  have hE : 0 < E := Nat.pos_of_dvd_of_pos hd hN
  have hEN : E ≤ N := Nat.le_of_dvd hN hd
  obtain ⟨U_m, hUm_le, hf⟩ := producesBounded.merged hN hd xs hx hper hval
  have hUm_pos : 0 < U_m := hf.1
  set W_m := 28 * m_max * rows xs * M_val
  set W₀ := W_m + rows xs * M_val + 1
  -- Exact `B` from `produces.bounded` (using `hf.2 1`)
  obtain ⟨xs₁, _, _, _, he₁, hw₁⟩ := hf.2 1
  let B : ℚ := (energy xs₁ : ℚ)
  have hB_nat : energy xs₁ ≤ 2 * N ^ 2 * U_m * W_m := by simpa using he₁
  have hb : ∀ t, |Approx.Translation.merged E xs t| ≤ B := by
    intro t
    have hg : (1 : ℚ) ≤ (N : ℚ) ^ 2 * U_m := by
      exact_mod_cast Nat.mul_pos (pow_pos hN 2) hUm_pos
    have hh := wave_bound N t xs₁
    rw [hw₁, Int.cast_one, mul_one, abs_mul, abs_of_nonneg (zero_le_one.trans hg)] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) hg).trans hh
  let J : ℚ := 1 + B + |average xs|
  let C : ℚ := J * (E - 1 : ℚ) - average xs
  -- Denominators of `J * E^2` and `C` both divide `N`
  obtain ⟨z_avg, hz_avg⟩ := average_mul_N_int hN xs hx
  obtain ⟨z_abs, hz_abs⟩ := rat_mul_abs_int ⟨z_avg, hz_avg⟩
  have hJ_int : ∃ z : ℤ, (N : ℚ) * J = z := by
    refine ⟨(N : ℤ) + (N : ℤ) * energy xs₁ + z_abs, ?_⟩
    unfold J B
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, ← hz_abs]
    ring
  obtain ⟨z_J, hz_J⟩ := hJ_int
  have hJE2_den : (J * (E : ℚ) ^ 2).den ≤ N := by
    apply rat_den_le_of_mul_int hN
    refine ⟨z_J * (E : ℤ) ^ 2, ?_⟩
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hz_J]
    ring
  have hC_den : C.den ≤ N := by
    apply rat_den_le_of_mul_int hN
    refine ⟨z_J * ((E : ℤ) - 1) - z_avg, ?_⟩
    unfold C
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, mul_sub, ← hz_J, ← hz_avg]
    ring
  -- Magnitude bounds on `J`, `J * E^2`, `C`
  have havg_abs := abs_average_le hN xs hx hval
  have hJ_nonneg : 0 ≤ J := by
    unfold J B
    linarith [Nat.cast_nonneg (α := ℚ) (energy xs₁), abs_nonneg (average xs)]
  have h1_le : 1 ≤ N ^ 2 * U_m * W₀ := by
    have : 1 ≤ W₀ := by omega
    have h1 : 1 ≤ N ^ 2 * U_m := Nat.mul_pos (pow_pos hN 2) hUm_pos
    exact Nat.mul_pos h1 (by omega)
  have hrm_le : rows xs * M_val ≤ N ^ 2 * U_m * W₀ := by
    have h1 : rows xs * M_val ≤ W₀ := by omega
    have h2 : 1 ≤ N ^ 2 * U_m := Nat.mul_pos (pow_pos hN 2) hUm_pos
    exact h1.trans (Nat.le_mul_of_pos_left W₀ h2)
  have hJ_le_nat : |J| ≤ ((4 * N ^ 2 * U_m * W₀ : ℕ) : ℚ) := by
    rw [abs_of_nonneg hJ_nonneg]
    have hB_q : B ≤ ((2 * N ^ 2 * U_m * W_m : ℕ) : ℚ) := Nat.cast_le.mpr hB_nat
    have hWm_q : ((2 * N ^ 2 * U_m * W_m : ℕ) : ℚ) ≤ ((2 * N ^ 2 * U_m * W₀ : ℕ) : ℚ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left (2 * N ^ 2 * U_m) (show W_m ≤ W₀ by omega))
    have h1_q : (1 : ℚ) ≤ ((N ^ 2 * U_m * W₀ : ℕ) : ℚ) := by exact_mod_cast h1_le
    have hrm_q : ((rows xs * M_val : ℕ) : ℚ) ≤ ((N ^ 2 * U_m * W₀ : ℕ) : ℚ) :=
      Nat.cast_le.mpr hrm_le
    have havg' : |average xs| ≤ ((N ^ 2 * U_m * W₀ : ℕ) : ℚ) := havg_abs.trans hrm_q
    unfold J
    push_cast at hB_q hWm_q h1_q havg' ⊢
    linarith
  have hJE2_abs : |J * (E : ℚ) ^ 2| ≤ ((4 * N ^ 4 * U_m * W₀ : ℕ) : ℚ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (E : ℚ))]
    have hE2 : (E : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 := by
      have : (E : ℚ) ≤ N := by exact_mod_cast hEN
      nlinarith
    have h1 := mul_le_mul hJ_le_nat hE2 (sq_nonneg _) (by positivity)
    push_cast at h1 ⊢
    linarith
  have hC_abs : |C| ≤ ((5 * N ^ 3 * U_m * W₀ : ℕ) : ℚ) := by
    unfold C
    have h1 : |J * (E - 1 : ℚ) - average xs| ≤ |J * (E - 1 : ℚ)| + |average xs| :=
      abs_sub _ _
    have hE1 : |(E - 1 : ℚ)| ≤ (N : ℚ) := by
      have h1' : (1 : ℚ) ≤ E := by exact_mod_cast hE
      have h2' : (E : ℚ) ≤ N := by exact_mod_cast hEN
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : |J * (E - 1 : ℚ)| ≤ ((4 * N ^ 2 * U_m * W₀ : ℕ) : ℚ) * (N : ℚ) := by
      rw [abs_mul]
      exact mul_le_mul hJ_le_nat hE1 (abs_nonneg _) (by positivity)
    have h3 : |average xs| ≤ ((N ^ 3 * U_m * W₀ : ℕ) : ℚ) := by
      have hle : N ^ 2 * U_m * W₀ ≤ N ^ 3 * U_m * W₀ := by
        have : N ^ 2 ≤ N ^ 3 := by
          rw [pow_succ]
          exact Nat.le_mul_of_pos_right _ hN
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      exact havg_abs.trans (Nat.cast_le.mpr (hrm_le.trans hle))
    push_cast at h2 h3 ⊢
    have hmul4 : 4 * (N : ℚ) ^ 2 * U_m * W₀ * N = 4 * (N : ℚ) ^ 3 * U_m * W₀ := by ring
    linarith
  -- Gated step preserving exact `D` and `ys` of `TranslationSelector.lean`
  have hsel_base := (producesBounded.basic hN (N / E)).scale (J * (E : ℚ) ^ 2) hJE2_abs
  rw [inverse_rate hN hd] at hsel_base
  have hgated : producesBounded N (rows xs * 3 + 1) (U_m * (J * (E : ℚ) ^ 2).den)
      (W_m + 4 * N ^ 4 * U_m * W₀ * 1) (Approx.Translation.gated E J (Approx.Translation.merged E xs)) := by
    have h := (hf.add hsel_base).change (G := Approx.Translation.gated E J (Approx.Translation.merged E xs))
      (fun _ => rfl)
    simpa only [one_mul] using h
  let D := U_m * (J * (E : ℚ) ^ 2).den
  have hD_pos : 0 < D := hgated.1
  have hD_le : D ≤ U_m * N := Nat.mul_le_mul_left U_m hJE2_den
  obtain ⟨ys, hl, ha, hi, he_ys, hw_ys⟩ := hgated.2 (C.den : ℤ)
  let U := D * C.den
  let H : ℤ := (N : ℤ) ^ 2 * D * C.num
  have hc : (H : ℚ) = (N : ℚ) ^ 2 * U * C := by
    simp only [H, U, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]
    rw [← Rat.den_mul_eq_num]
    ring
  have hsel : selection N E xs U H ys := by
    refine ⟨Nat.mul_pos hD_pos C.den_pos, hl, ha, hi, ?_⟩
    intro t ht
    have hw : wave N t ys = (N : ℚ) ^ 2 * U * gated E J (Approx.Translation.merged E xs) t := by
      rw [hw_ys, Int.cast_natCast, show (U : ℚ) = D * (C.den : ℚ) from Nat.cast_mul _ _]
      ring
    rw [hw, hc]
    constructor
    · intro hs
      rw [gate_on hE J _ hs, merged_value hN xs hx hs ht.le]
      unfold C
      ring
    · intro hs
      have he' : gated E J (Approx.Translation.merged E xs) t ≤ C - 1 :=
        gate_off hE le_rfl (hb t) hs
      have hp : 0 ≤ (N : ℚ) ^ 2 * U := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left he' hp).trans (le_of_eq (by ring))
  have hU_le : U ≤ N ^ 2 * U_m := by
    calc
      U = D * C.den := rfl
      _ ≤ (U_m * N) * N := Nat.mul_le_mul hD_le hC_den
      _ = N ^ 2 * U_m := by ring
  have hH_le : H.natAbs ≤ 5 * N ^ 7 * U_m ^ 2 * W₀ := by
    have hCnum : C.num.natAbs ≤ (5 * N ^ 3 * U_m * W₀) * C.den := rat_num_natAbs_le hC_abs
    have hHabs : H.natAbs = N ^ 2 * D * C.num.natAbs := by
      simp [H, Int.natAbs_mul, Int.natAbs_pow]
    rw [hHabs]
    calc
      N ^ 2 * D * C.num.natAbs
          ≤ N ^ 2 * D * ((5 * N ^ 3 * U_m * W₀) * C.den) := Nat.mul_le_mul_left _ hCnum
      _ = N ^ 2 * U * (5 * N ^ 3 * U_m * W₀) := by unfold U; ring
      _ ≤ N ^ 2 * (N ^ 2 * U_m) * (5 * N ^ 3 * U_m * W₀) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU_le)
      _ = 5 * N ^ 7 * U_m ^ 2 * W₀ := by ring
  have hWg_le : W_m + 4 * N ^ 4 * U_m * W₀ * 1 ≤ 5 * N ^ 4 * U_m * W₀ := by
    have h1 : W_m ≤ W₀ := by omega
    have h2 : 1 ≤ N ^ 4 * U_m := Nat.mul_pos (pow_pos hN 4) hUm_pos
    have h3 : W_m ≤ N ^ 4 * U_m * W₀ := h1.trans (Nat.le_mul_of_pos_left W₀ h2)
    have h4 : N ^ 4 * U_m * W₀ + 4 * N ^ 4 * U_m * W₀ * 1 = 5 * N ^ 4 * U_m * W₀ := by ring
    omega
  have hys_le : energy ys ≤ 10 * N ^ 8 * U_m ^ 2 * W₀ := by
    have hCden_abs : ((C.den : ℤ)).natAbs = C.den := Int.natAbs_natCast C.den
    rw [hCden_abs] at he_ys
    calc
      energy ys ≤ 2 * N ^ 2 * D * (W_m + 4 * N ^ 4 * U_m * W₀ * 1) * C.den := he_ys
      _ = 2 * N ^ 2 * U * (W_m + 4 * N ^ 4 * U_m * W₀ * 1) := by unfold U; ring
      _ ≤ 2 * N ^ 2 * (N ^ 2 * U_m) * (5 * N ^ 4 * U_m * W₀) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hU_le) hWg_le
      _ = 10 * N ^ 8 * U_m ^ 2 * W₀ := by ring
  exact ⟨U_m, U, H, ys, hsel, hUm_pos, hUm_le, hU_le, hH_le, hys_le⟩

/-- Total weight energy contributed by the output digit terms. -/
def digitEnergy (ds : List InputDigit) : ℕ :=
  (ds.map (fun d => d.weight * d.modulus ^ 2)).sum

theorem energy_digitTerms (N : ℕ) (ds : List InputDigit) :
    energy (ds.map (digitTerm N)) = digitEnergy ds := by
  induction ds with
  | nil => simp [energy, digitEnergy]
  | cons d ds ih =>
    simp only [energy, digitEnergy, digitTerm, List.map_cons, List.sum_cons,
      Int.natAbs_neg, Int.natAbs_natCast] at ih ⊢
    omega

theorem digitCenter_le_digitEnergy (ds : List InputDigit) :
    digitCenter ds ≤ digitEnergy ds := by
  induction ds with
  | nil => simp [digitCenter, digitEnergy]
  | cons d ds ih =>
    simp only [digitCenter, digitEnergy, List.map_cons, List.sum_cons]
    have h1 : d.modulus / 2 ≤ d.modulus ^ 2 := by
      have : d.modulus / 2 ≤ d.modulus := Nat.div_le_self _ _
      have : d.modulus ≤ d.modulus ^ 2 := by
        rw [pow_two]
        rcases Nat.eq_zero_or_pos d.modulus with h0 | hp
        · simp [h0]
        · exact Nat.le_mul_of_pos_left _ hp
      omega
    have h2 : d.weight * (d.modulus / 2) ≤ d.weight * d.modulus ^ 2 :=
      Nat.mul_le_mul_left _ h1
    exact Nat.add_le_add h2 ih

theorem table_readout_bounded {N E m_max M_val : ℕ} (hN : 0 < N) (hd : E ∣ N)
    (xs : List LocalTable) (ds : List InputDigit)
    (hx : validTables N E xs) (hds : validDigits N ds)
    (hper : ∀ a ∈ xs, a.period ≤ m_max)
    (hval : ∀ a ∈ xs, ∀ t : ℤ, (a.value t).natAbs ≤ M_val) :
    ∃ (U_m G : ℕ) (S : ℤ) (ys : List Term),
      readout N E xs ds G S ys ∧
      0 < U_m ∧
      U_m ≤ (8 * m_max ^ 6) ^ rows xs ∧
      G ≤ N ^ 4 * U_m ∧
      let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
      S.natAbs ≤ 5 * N ^ 7 * U_m ^ 2 * W₀ + digitEnergy ds ∧
      energy ys ≤ 10 * N ^ 8 * U_m ^ 2 * W₀ + digitEnergy ds := by
  obtain ⟨U_m, U, H, ys, ⟨hu, hl, ha, hi, he⟩, hUm_pos, hUm_le, hU_le, hH_le, hys_le⟩ :=
    table_terms_bounded hN hd xs hx hper hval
  refine ⟨U_m, N ^ 2 * U, H + digitCenter ds, ys ++ ds.map (digitTerm N),
    ⟨Nat.le_mul_of_pos_right _ hu, by rw [List.length_append, List.length_map]; omega,
      list_allowed ha (digit_allowed hds), list_integral hi (digits_integral hN hds), ?_⟩,
    hUm_pos, hUm_le, ?_, ?_, ?_⟩
  · intro t ht
    rw [wave_append, digits_value hN hds, Int.cast_add, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_pow]
    obtain ⟨h₁, h₂⟩ := he t ht
    exact ⟨fun hs => by linarith only [h₁ hs], fun hs => by linarith only [h₂ hs]⟩
  · calc
      N ^ 2 * U ≤ N ^ 2 * (N ^ 2 * U_m) := Nat.mul_le_mul_left _ hU_le
      _ = N ^ 4 * U_m := by ring
  · have h1 : (H + (digitCenter ds : ℤ)).natAbs ≤ H.natAbs + digitCenter ds := by omega
    exact h1.trans (Nat.add_le_add hH_le (digitCenter_le_digitEnergy ds))
  · rw [energy_append, energy_digitTerms]
    exact Nat.add_le_add_right hys_le _

/-! ## Strengthened `Approx.Translation.circuit` with intermediate and output bit-length bounds -/

structure CircuitResult (N E P K m_max M_val : ℕ)
    (xs : List LocalTable) (ds : List InputDigit) where
  -- Exact witnesses of `Approx.Translation.circuit`
  b : ℤ
  c : ℤ
  T : ℤ
  κ : ℤ
  -- Intermediate witnesses
  U_m : ℕ
  G : ℕ
  S : ℤ
  ys : List Term
  qs : List ℕ
  L : ℕ
  H : ℤ
  -- Original conclusions of `Approx.Translation.circuitStatement`
  min : minimal N b c
  T_gt : (N : ℤ) < T
  κ_pos : 0 < κ
  samples : ∀ t : ℕ, t < N →
    (accepted E xs P t → multiplicity N b c (T + t) = κ + address ds t) ∧
    (¬ accepted E xs P t → κ + K ≤ multiplicity N b c (T + t))
  left_wall : ∀ y : ℤ, y < T → multiplicity N b c y < κ
  right_wall : ∀ y : ℤ, T + N ≤ y → κ + K ≤ multiplicity N b c y
  -- Intermediate size bounds
  Um_le : U_m ≤ (8 * m_max ^ 6) ^ rows xs
  Um_bitLen : bitLen U_m ≤ rows xs * (6 * bitLen m_max + 4) + 1
  G_le : G ≤ N ^ 4 * U_m
  ys_len : ys.length ≤ 3 * rows xs + 1 + ds.length
  qs_len : qs.length ≤ 9 * rows xs + 3 * ds.length + 7
  -- Unified intermediate bit-length parameter `B_V` bounding `bitLen (V * N + 1)`
  V_bitLen :
    let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
    let A := (S + (G : ℤ) * P).natAbs + K
    let V := magnitude N A ys
    bitLen (V * N + 1) ≤
      10 * bitLen N + 2 * (rows xs * (6 * bitLen m_max + 4) + 1) +
      bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
      bitLen (3 * rows xs + ds.length + 4) + 16
  -- Explicit polynomial output bit-length bounds
  b_bitLen :
    let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
    let BV := 10 * bitLen N + 2 * (rows xs * (6 * bitLen m_max + 4) + 1) +
      bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
      bitLen (3 * rows xs + ds.length + 4) + 16
    intBitLen b ≤ (9 * rows xs + 3 * ds.length + 7) * BV
  c_bitLen :
    let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
    let BV := 10 * bitLen N + 2 * (rows xs * (6 * bitLen m_max + 4) + 1) +
      bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
      bitLen (3 * rows xs + ds.length + 4) + 16
    intBitLen c ≤ (9 * rows xs + 3 * ds.length + 7) * BV + 1
  T_bitLen :
    let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
    let BV := 10 * bitLen N + 2 * (rows xs * (6 * bitLen m_max + 4) + 1) +
      bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
      bitLen (3 * rows xs + ds.length + 4) + 16
    intBitLen T ≤ (18 * rows xs + 6 * ds.length + 15) * BV + 2
  κ_bitLen :
    let W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
    let BV := 10 * bitLen N + 2 * (rows xs * (6 * bitLen m_max + 4) + 1) +
      bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
      bitLen (3 * rows xs + ds.length + 4) + 16
    intBitLen κ ≤ (18 * rows xs + 6 * ds.length + 16) * BV + 3

theorem bitLen_add4_le {a₁ a₂ a₃ a₄ B : ℕ}
    (h1 : bitLen a₁ ≤ B) (h2 : bitLen a₂ ≤ B) (h3 : bitLen a₃ ≤ B) (h4 : bitLen a₄ ≤ B) :
    bitLen (a₁ + a₂ + a₃ + a₄) ≤ B + 2 := by
  have h12 : bitLen (a₁ + a₂) ≤ B + 1 := (bitLen_add a₁ a₂).trans (by omega)
  have h34 : bitLen (a₃ + a₄) ≤ B + 1 := (bitLen_add a₃ a₄).trans (by omega)
  have hall : bitLen ((a₁ + a₂) + (a₃ + a₄)) ≤ B + 2 :=
    (bitLen_add (a₁ + a₂) (a₃ + a₄)).trans (by omega)
  rwa [← add_assoc] at hall

theorem circuit_bounded (N E P K m_max M_val : ℕ)
    (xs : List LocalTable) (ds : List InputDigit)
    (hN : 5 ≤ N) (hodd : Nat.Coprime 2 N) (hE : 2 ≤ E) (hd : E ∣ N) (hK : K ≤ N ^ 2)
    (hx : validTables N E xs) (hds : validDigits N ds)
    (hp : ∀ t : ℕ, t < N → testScore xs t ≤ P)
    (hper : ∀ a ∈ xs, a.period ≤ m_max)
    (hval : ∀ a ∈ xs, ∀ t : ℤ, (a.value t).natAbs ≤ M_val) :
    Nonempty (CircuitResult N E P K m_max M_val xs ds) := by
  obtain ⟨U_m, G, S, ys, hr, hUm_pos, hUm_le, hG_le, hS_le, hys_le⟩ :=
    table_readout_bounded (by omega) hd xs ds hx hds hper hval
  let M : ℤ := S + (G : ℤ) * P
  let A : ℕ := M.natAbs + K
  let V : ℕ := magnitude N A ys
  obtain ⟨w⟩ := waves_bounded N A ys hN hodd hr.2.2.1 hr.2.2.2.1
  let c : ℤ := 2 * (w.b : ℤ) - N * w.a
  let T : ℤ := bottom N c ((w.L : ℤ) - 1)
  let κ : ℤ := w.H - M
  have hv : 4 * (A : ℤ) < V := by exact_mod_cast slackSize (by omega : 0 < N) A ys
  have ha : (A : ℤ) = |M| + K := by
    rw [show A = M.natAbs + K by rfl, Int.natCast_add, Int.natCast_natAbs]
  have h₁ := le_abs_self M
  have h₂ := neg_le_abs M
  have hH' : (V : ℤ) < w.H := w.H_gt
  have hκ_pos : 0 < κ := by unfold κ; omega
  have hκ_lt : κ < 2 * w.H := by unfold κ; omega
  -- Bit-length of `U_m`
  have hUm_bitLen : bitLen U_m ≤ rows xs * (6 * bitLen m_max + 4) + 1 := by
    have hbase : bitLen (8 * m_max ^ 6) ≤ 6 * bitLen m_max + 4 := by
      have h8 : bitLen 8 = 4 := by decide
      have h1 := bitLen_mul 8 (m_max ^ 6)
      have h2 := bitLen_pow m_max 6 (by decide)
      omega
    have hpow := (bitLen_mono hUm_le).trans (bitLen_pow_le (8 * m_max ^ 6) (rows xs))
    have hmul : rows xs * bitLen (8 * m_max ^ 6) ≤ rows xs * (6 * bitLen m_max + 4) :=
      Nat.mul_le_mul_left _ hbase
    omega
  -- Bit-length of `V * N + 1`
  set W₀ := 28 * m_max * rows xs * M_val + rows xs * M_val + 1
  set LU := rows xs * (6 * bitLen m_max + 4) + 1
  set Bsum := 8 * bitLen N + 2 * LU + bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
    bitLen (3 * rows xs + ds.length + 4) + 5
  have hM_le : M.natAbs ≤ 5 * N ^ 7 * U_m ^ 2 * W₀ + digitEnergy ds + N ^ 4 * U_m * P := by
    have h1 : M.natAbs ≤ S.natAbs + G * P := by
      unfold M
      have hGP : ((G : ℤ) * P).natAbs = G * P := by simp [Int.natAbs_mul]
      omega
    exact h1.trans (Nat.add_le_add hS_le (Nat.mul_le_mul_right P hG_le))
  have hys_len : ys.length ≤ 3 * rows xs + 1 + ds.length := by
    have := hr.2.1; omega
  have hinner : ys.length + 2 + A + energy ys ≤
      15 * N ^ 8 * U_m ^ 2 * W₀ + N ^ 4 * U_m * P + 2 * digitEnergy ds +
      (3 * rows xs + ds.length + 4 + N ^ 2) := by
    have hN7 : 5 * N ^ 7 * U_m ^ 2 * W₀ ≤ 5 * N ^ 8 * U_m ^ 2 * W₀ := by
      have : N ^ 7 ≤ N ^ 8 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))
    have hA_le : A ≤ 5 * N ^ 8 * U_m ^ 2 * W₀ + digitEnergy ds + N ^ 4 * U_m * P + N ^ 2 := by
      unfold A
      omega
    have h15 : 5 * N ^ 8 * U_m ^ 2 * W₀ + 10 * N ^ 8 * U_m ^ 2 * W₀ =
        15 * N ^ 8 * U_m ^ 2 * W₀ := by ring
    omega
  have ha1 : bitLen (15 * N ^ 8 * U_m ^ 2 * W₀) ≤ Bsum := by
    have h15 : bitLen 15 = 4 := by decide
    have h1 := bitLen_mul (15 * N ^ 8 * U_m ^ 2) W₀
    have h2 := bitLen_mul (15 * N ^ 8) (U_m ^ 2)
    have h3 := bitLen_mul 15 (N ^ 8)
    have h4 := bitLen_pow N 8 (by decide)
    have h5 := bitLen_pow U_m 2 (by decide)
    omega
  have ha2 : bitLen (N ^ 4 * U_m * P) ≤ Bsum := by
    have h1 := bitLen_mul (N ^ 4 * U_m) P
    have h2 := bitLen_mul (N ^ 4) U_m
    have h3 := bitLen_pow N 4 (by decide)
    omega
  have ha3 : bitLen (2 * digitEnergy ds) ≤ Bsum := by
    have h1 := bitLen_mul 2 (digitEnergy ds)
    have h2 : bitLen 2 = 2 := by decide
    omega
  have ha4 : bitLen (3 * rows xs + ds.length + 4 + N ^ 2) ≤ Bsum := by
    have h1 := bitLen_add_le (3 * rows xs + ds.length + 4) (N ^ 2)
    have h2 := bitLen_pow N 2 (by decide)
    omega
  have hinner_bit : bitLen (ys.length + 2 + A + energy ys) ≤ Bsum + 2 :=
    (bitLen_mono hinner).trans (bitLen_add4_le ha1 ha2 ha3 ha4)
  have hVN1_bit : bitLen (V * N + 1) ≤ Bsum + 2 * bitLen N + 11 := by
    have hVN_le : V * N + 1 ≤ 101 * N ^ 2 * (ys.length + 2 + A + energy ys) := by
      have hpos : 1 ≤ ys.length + 2 + A + energy ys := by omega
      have hN2 : 1 ≤ N ^ 2 := by nlinarith
      have h1 : 1 ≤ N ^ 2 * (ys.length + 2 + A + energy ys) := Nat.mul_pos hN2 hpos
      change 100 * N * (ys.length + 2 + A + energy ys) * N + 1 ≤ _
      nlinarith
    have h101 : bitLen 101 = 7 := by decide
    have h1 := (bitLen_mono hVN_le).trans (bitLen_mul (101 * N ^ 2) (ys.length + 2 + A + energy ys))
    have h2 := bitLen_mul 101 (N ^ 2)
    have h3 := bitLen_pow N 2 (by decide)
    omega
  set BV := 10 * bitLen N + 2 * LU + bitLen W₀ + bitLen P + bitLen (digitEnergy ds) +
    bitLen (3 * rows xs + ds.length + 4) + 16
  have hVN1_le_BV : bitLen (V * N + 1) ≤ BV := by
    unfold BV Bsum at *; omega
  have h3ys : 3 * ys.length + 4 ≤ 9 * rows xs + 3 * ds.length + 7 := by omega
  have h6ys : 6 * ys.length + 9 ≤ 18 * rows xs + 6 * ds.length + 15 := by omega
  have h6ys10 : 6 * ys.length + 10 ≤ 18 * rows xs + 6 * ds.length + 16 := by omega
  have hb_bit : intBitLen (w.b : ℤ) ≤ (9 * rows xs + 3 * ds.length + 7) * BV := by
    rw [intBitLen_ofNat]
    exact w.b_bitLen.trans (Nat.mul_le_mul h3ys hVN1_le_BV)
  have hc_bit : intBitLen c ≤ (9 * rows xs + 3 * ds.length + 7) * BV + 1 := by
    have h1 : intBitLen c ≤ (3 * ys.length + 4) * bitLen (V * N + 1) + 1 := w.c_bitLen
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul h3ys hVN1_le_BV) 1)
  have hT_bit : intBitLen T ≤ (18 * rows xs + 6 * ds.length + 15) * BV + 2 := by
    have h1 : intBitLen T ≤ (6 * ys.length + 9) * bitLen (V * N + 1) + 2 := w.T_bitLen
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul h6ys hVN1_le_BV) 2)
  have hκ_bit : intBitLen κ ≤ (18 * rows xs + 6 * ds.length + 16) * BV + 3 := by
    have hκ_abs : κ.natAbs < 2 ^ (intBitLen w.H + 1) := by
      have hlt := lt_two_pow_bitLen w.H.natAbs
      rw [pow_succ']
      change κ.natAbs < 2 * 2 ^ bitLen w.H.natAbs
      have hHpos := w.H_pos
      omega
    have h1 : intBitLen κ ≤ intBitLen w.H + 1 :=
      bitLen_le_of_lt_two_pow (Nat.succ_pos _) hκ_abs
    have h2 : intBitLen w.H ≤ (6 * ys.length + 10) * bitLen (V * N + 1) + 2 := w.H_bitLen
    have h3 : (6 * ys.length + 10) * bitLen (V * N + 1) ≤
        (18 * rows xs + 6 * ds.length + 16) * BV :=
      Nat.mul_le_mul h6ys10 hVN1_le_BV
    omega
  exact ⟨{
    b := w.b, c := c, T := T, κ := κ,
    U_m := U_m, G := G, S := S, ys := ys, qs := w.qs, L := w.L, H := w.H,
    min := w.min, T_gt := w.T_gt, κ_pos := hκ_pos,
    samples := fun t ht => sample_address hE hK hr ht (hp t ht) (w.samples t ht),
    left_wall := fun y hy => by
      have hl : 4 * multiplicity N w.b c y < 4 * w.H - (V : ℤ) := w.left_wall y hy
      unfold κ; omega,
    right_wall := fun y hy => by
      have hh : 4 * w.H + (V : ℤ) < 4 * multiplicity N w.b c y := w.right_wall y hy
      unfold κ; omega,
    Um_le := hUm_le, Um_bitLen := hUm_bitLen, G_le := hG_le,
    ys_len := hys_len, qs_len := w.qs_len.trans h3ys,
    V_bitLen := hVN1_le_BV,
    b_bitLen := hb_bit, c_bitLen := hc_bit, T_bitLen := hT_bit, κ_bitLen := hκ_bit
  }⟩

theorem circuit_recovers_baseline : Approx.Translation.circuitStatement := by
  intro N E P K xs ds hN hodd hE hd hK hx hds hp
  -- For any finite list `xs`, take `m_max = E` and `M_val` = max value over periods
  -- (Or simpler: directly use `Approx.Translation.circuit` or instantiate `m_max`/`M_val`.)
  -- Here we instantiate `m_max = E` and `M_val` from the finite period of each table.
  have hper : ∀ a ∈ xs, a.period ≤ E := fun a ha => by
    have := (hx a ha).2.1; omega
  have hval_ex : ∃ M_val : ℕ, ∀ a ∈ xs, ∀ t : ℤ, (a.value t).natAbs ≤ M_val := by
    clear hp hper
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨M₁, hM₁⟩ := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
      have ha_pos : 0 < a.period := Nat.pos_of_dvd_of_pos (hx a (by simp)).1 (by omega)
      have ha_per := (hx a (by simp)).2.2
      let Ma := ∑ j ∈ range a.period, (a.value j).natAbs
      have hMa : ∀ t : ℤ, (a.value t).natAbs ≤ Ma := by
        intro t
        have hmod : a.value t = a.value ((t % (a.period : ℤ)).toNat : ℤ) := by
          have hpz : (0 : ℤ) < a.period := by exact_mod_cast ha_pos
          have hrem_nn : 0 ≤ t % (a.period : ℤ) := Int.emod_nonneg t hpz.ne'
          have hdiv := Int.emod_add_mul_ediv t (a.period : ℤ)
          have hper_z : ∀ k : ℤ, ∀ x : ℤ, a.value (x + (a.period : ℤ) * k) = a.value x := by
            intro k x
            induction k using Int.induction_on with
            | zero => simp
            | succ k ihk =>
              rw [mul_add, mul_one, ← add_assoc, ha_per, ihk]
            | pred k ihk =>
              have := ha_per (x + (a.period : ℤ) * (-(k : ℤ) - 1))
              have heq : x + (a.period : ℤ) * (-(k : ℤ) - 1) + (a.period : ℤ) =
                  x + (a.period : ℤ) * (-(k : ℤ)) := by ring
              rw [heq, ihk] at this
              exact this.symm
          have hto : ((t % (a.period : ℤ)).toNat : ℤ) = t % (a.period : ℤ) :=
            Int.toNat_of_nonneg hrem_nn
          rw [hto, ← hper_z (t / (a.period : ℤ)) (t % (a.period : ℤ)), hdiv]
        rw [hmod]
        have hlt : (t % (a.period : ℤ)).toNat < a.period := by
          have hpz : (0 : ℤ) < a.period := by exact_mod_cast ha_pos
          have := Int.emod_lt_of_pos t hpz
          omega
        exact Finset.single_le_sum (f := fun j : ℕ => (a.value j).natAbs)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr hlt)
      refine ⟨max Ma M₁, fun b hb t => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hMa t).trans (le_max_left _ _)
      · exact (hM₁ b hb' t).trans (le_max_right _ _)
  obtain ⟨M_val, hM_val⟩ := hval_ex
  obtain ⟨r⟩ := circuit_bounded N E P K E M_val xs ds hN hodd hE hd hK hx hds hp hper hM_val
  exact ⟨r.b, r.c, r.T, r.κ, r.min, r.T_gt, r.κ_pos, r.samples, r.left_wall, r.right_wall⟩

/-! ## Strengthened `Verifier.solution` with explicit support & prime bounds -/

theorem base_le_pow {ι : Type} [Fintype ι] (f : Factors ι) {B_p : ℕ}
    (hB : ∀ i, f.p i ≤ B_p) : base f ≤ B_p ^ Fintype.card ι := by
  unfold base
  calc
    ∏ i : ι, f.p i ≤ ∏ _i : ι, B_p := Finset.prod_le_prod (fun i _ => hB i)
    _ = B_p ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

theorem size_bitLen_le {ι : Type} [Fintype ι] (f : Factors ι) {B_p : ℕ}
    (hB : ∀ i, f.p i ≤ B_p) :
    bitLen (size f) ≤ 2 * Fintype.card ι * bitLen B_p + 5 := by
  have hb : base f ≤ B_p ^ Fintype.card ι := base_le_pow f hB
  have hb_bit : bitLen (base f) ≤ Fintype.card ι * bitLen B_p + 1 :=
    (bitLen_mono hb).trans (bitLen_pow_le B_p (Fintype.card ι))
  have hs_le : size f ≤ 5 * (base f) ^ 2 := by
    unfold size selector
    have hpos := base_pos f
    nlinarith
  have h5 : bitLen 5 = 3 := by decide
  have h1 := (bitLen_mono hs_le).trans (bitLen_mul 5 ((base f) ^ 2))
  have h2 := bitLen_pow (base f) 2 (by decide)
  have hmul : 2 * (Fintype.card ι * bitLen B_p) = 2 * Fintype.card ι * bitLen B_p := by ring
  omega

theorem table_period_le {ι : Type} (f : Factors ι) {B_p : ℕ} (hB : ∀ i, f.p i ≤ B_p)
    (r : Test ι) : (Verifier.table f r).period ≤ B_p ^ r.scope.card := by
  simp only [Verifier.table]
  calc
    ∏ i ∈ r.scope, f.p i ≤ ∏ _i ∈ r.scope, B_p :=
      Finset.prod_le_prod (fun i _ => hB i)
    _ = B_p ^ r.scope.card := by rw [Finset.prod_const]

theorem rows_tables_le {ι : Type} [Fintype ι] (f : Factors ι) {B_p r_max : ℕ}
    (hBp : 1 ≤ B_p) (hB : ∀ i, f.p i ≤ B_p)
    (cs : List (Check ι)) (hr : ∀ c ∈ cs, c.scope.card ≤ r_max) :
    rows (tables f cs) ≤ Fintype.card ι * B_p + cs.length * B_p ^ r_max := by
  unfold tables tests rows
  rw [List.map_append, List.map_append, List.sum_append]
  have h1 : (((univ : Finset ι).toList.map binary).map (Verifier.table f) |>.map LocalTable.period).sum ≤
      Fintype.card ι * B_p := by
    have hlen : (univ : Finset ι).toList.length = Fintype.card ι := by
      rw [Finset.length_toList, Finset.card_univ]
    rw [← hlen]
    generalize (univ : Finset ι).toList = l
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
      have hbi : (Verifier.table f (binary i)).period = f.p i := by simp [Verifier.table, binary]
      rw [hbi]
      have := hB i
      omega
  have h2 : ((cs.map liftTest).map (Verifier.table f) |>.map LocalTable.period).sum ≤
      cs.length * B_p ^ r_max := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
      have hc : (Verifier.table f (liftTest c)).period ≤ B_p ^ r_max := by
        have hle := table_period_le f hB (liftTest c)
        have hsc : (liftTest c).scope.card ≤ r_max := hr c (by simp)
        exact hle.trans (Nat.pow_le_pow_right hBp hsc)
      have htail := ih (fun c' hc' => hr c' (List.mem_cons_of_mem c hc'))
      omega
  omega

theorem digits_length {ι : Type} (f : Factors ι) (output : List ι) (w : ℕ) :
    (digits f output w).length = output.length := by
  induction output generalizing w with
  | nil => simp [digits]
  | cons i is ih => simp [digits, ih]

theorem digitEnergy_verifier_geom {ι : Type} (f : Factors ι) {B_p : ℕ}
    (hB : ∀ i, f.p i ≤ B_p) (output : List ι) (w : ℕ) :
    digitEnergy (digits f output w) + w * B_p ^ 2 ≤ w * 2 ^ output.length * B_p ^ 2 := by
  induction output generalizing w with
  | nil => simp [digits, digitEnergy]
  | cons i is ih =>
    simp only [digits, digitEnergy, List.map_cons, List.sum_cons, List.length_cons]
    have h1 : w * (f.p i) ^ 2 ≤ w * B_p ^ 2 :=
      Nat.mul_le_mul_left w (Nat.pow_le_pow_left (hB i) 2)
    have h2 : (List.map (fun d => d.weight * d.modulus ^ 2) (digits f is (2 * w))).sum +
        2 * w * B_p ^ 2 ≤ 2 * w * 2 ^ is.length * B_p ^ 2 := ih (2 * w)
    have h2w : w * B_p ^ 2 + w * B_p ^ 2 = 2 * w * B_p ^ 2 := by ring
    have hpow : 2 * w * 2 ^ is.length * B_p ^ 2 = w * 2 ^ (is.length + 1) * B_p ^ 2 := by
      rw [pow_succ]; ring
    omega

/-- Strengthened `Verifier.solution` with explicit polynomial bit-length bounds
    parameterized by `(Fintype.card ι, cs.length, B_p)` for checks of support at most `r_max`. -/
structure VerifierResult {ι : Type} [Fintype ι] (f : Factors ι)
    (cs : List (Check ι)) (output : List ι) (B_p r_max : ℕ) where
  b : ℤ
  c : ℤ
  T : ℤ
  k : ℤ
  -- Original conclusions of `Verifier.statement`
  min : minimal (size f) b c
  T_gt : (size f : ℤ) < T
  k_pos : 0 < k
  left_wall : ∀ t : ℤ, t < T → multiplicity (size f) b c t < k
  right_wall : ∀ t : ℤ, T + size f ≤ t →
    k + ↑(2 ^ output.length : ℕ) ≤ multiplicity (size f) b c t
  block_lower : ∀ x : ℕ, x < size f → k ≤ multiplicity (size f) b c (T + x)
  levels : ∀ y : ℕ, y < 2 ^ output.length →
    Nonempty (Level (size f) b c (k + y) ≃ Assignments cs output y)
  -- Intermediate size metrics
  U_m : ℕ
  ys : List Term
  qs : List ℕ
  L : ℕ
  H : ℤ
  rows_le : rows (tables f cs) ≤ Fintype.card ι * B_p + cs.length * B_p ^ r_max
  Um_bitLen :
    let R := Fintype.card ι * B_p + cs.length * B_p ^ r_max
    bitLen U_m ≤ R * (6 * max 1 r_max * bitLen B_p + 10) + 1
  qs_len :
    let R := Fintype.card ι * B_p + cs.length * B_p ^ r_max
    qs.length ≤ 9 * R + 3 * Fintype.card ι + 7
  -- Output bit-length bounds (explicitly polynomial in `card ι`, `cs.length`, `B_p ^ r_max`)
  N_bitLen : bitLen (size f) ≤ 2 * Fintype.card ι * bitLen B_p + 5
  b_bitLen :
    let v := Fintype.card ι
    let R := v * B_p + cs.length * B_p ^ r_max
    let BV := 24 * v * bitLen B_p + 2 * (R * (6 * max 1 r_max * bitLen B_p + 10) + 1) +
      bitLen (29 * B_p ^ max 1 r_max * R + 1) + bitLen (v + cs.length) +
      bitLen (3 * R + v + 4) + 75
    intBitLen b ≤ (9 * R + 3 * v + 7) * BV
  c_bitLen :
    let v := Fintype.card ι
    let R := v * B_p + cs.length * B_p ^ r_max
    let BV := 24 * v * bitLen B_p + 2 * (R * (6 * max 1 r_max * bitLen B_p + 10) + 1) +
      bitLen (29 * B_p ^ max 1 r_max * R + 1) + bitLen (v + cs.length) +
      bitLen (3 * R + v + 4) + 75
    intBitLen c ≤ (9 * R + 3 * v + 7) * BV + 1
  T_bitLen :
    let v := Fintype.card ι
    let R := v * B_p + cs.length * B_p ^ r_max
    let BV := 24 * v * bitLen B_p + 2 * (R * (6 * max 1 r_max * bitLen B_p + 10) + 1) +
      bitLen (29 * B_p ^ max 1 r_max * R + 1) + bitLen (v + cs.length) +
      bitLen (3 * R + v + 4) + 75
    intBitLen T ≤ (18 * R + 6 * v + 15) * BV + 2
  k_bitLen :
    let v := Fintype.card ι
    let R := v * B_p + cs.length * B_p ^ r_max
    let BV := 24 * v * bitLen B_p + 2 * (R * (6 * max 1 r_max * bitLen B_p + 10) + 1) +
      bitLen (29 * B_p ^ max 1 r_max * R + 1) + bitLen (v + cs.length) +
      bitLen (3 * R + v + 4) + 75
    intBitLen k ≤ (18 * R + 6 * v + 16) * BV + 3

theorem verifier_bounded {ι : Type} [Fintype ι] (f : Factors ι)
    (cs : List (Check ι)) (output : List ι) (hd : output.Nodup)
    (B_p r_max : ℕ) (hBp : 1 ≤ B_p) (hB : ∀ i, f.p i ≤ B_p)
    (hr : ∀ c ∈ cs, c.scope.card ≤ r_max) :
    Nonempty (VerifierResult f cs output B_p r_max) := by
  let N := size f
  have hn : 5 ≤ N := large f
  have hE : selector f ∣ N := dvd_mul_right _ _
  let m_max := B_p ^ max 1 r_max
  have hper : ∀ a ∈ tables f cs, a.period ≤ m_max := by
    intro a ha
    obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp ha
    have hle := table_period_le f hB r
    have hsc : r.scope.card ≤ max 1 r_max := by
      unfold tests at hr_mem
      rcases List.mem_append.mp hr_mem with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        simp only [binary, Finset.card_singleton]
        exact le_max_left 1 r_max
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
        exact (hr c hc).trans (le_max_right 1 r_max)
    exact hle.trans (Nat.pow_le_pow_right hBp hsc)
  have hval : ∀ a ∈ tables f cs, ∀ t : ℤ, (a.value t).natAbs ≤ 1 := by
    intro a ha t
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    simp only [Verifier.table, reward]
    split <;> decide
  obtain ⟨cr⟩ := circuit_bounded N (selector f) (tests cs).length (2 ^ output.length)
    m_max 1 (tables f cs) (digits f output 1)
    hn (odd f) (selector_pos f) hE (range_bound f output hd)
    (valid f cs) (valid_digits f output (by decide))
    (fun t _ => (score f (tests cs) t).1) hper hval
  have hrows : rows (tables f cs) ≤ Fintype.card ι * B_p + cs.length * B_p ^ r_max :=
    rows_tables_le f hBp hB cs hr
  set v := Fintype.card ι
  set R := v * B_p + cs.length * B_p ^ r_max
  have hout_le : output.length ≤ v := hd.length_le_card
  have hds_len : (digits f output 1).length = output.length := digits_length f output 1
  have htests_len : (tests cs).length = v + cs.length := by
    simp [tests, Finset.length_toList, Finset.card_univ, v]
  have hN_bit : bitLen N ≤ 2 * v * bitLen B_p + 5 := size_bitLen_le f hB
  have hm_bit : bitLen m_max ≤ max 1 r_max * bitLen B_p + 1 :=
    bitLen_pow_le B_p (max 1 r_max)
  have h6m : 6 * bitLen m_max + 4 ≤ 6 * max 1 r_max * bitLen B_p + 10 := by
    have hmul : 6 * (max 1 r_max * bitLen B_p) = 6 * max 1 r_max * bitLen B_p := by ring
    omega
  have hUm_bit : bitLen cr.U_m ≤ R * (6 * max 1 r_max * bitLen B_p + 10) + 1 := by
    have h1 := cr.Um_bitLen
    have h3 : rows (tables f cs) * (6 * bitLen m_max + 4) ≤
        R * (6 * max 1 r_max * bitLen B_p + 10) := Nat.mul_le_mul hrows h6m
    omega
  have hdig_le : digitEnergy (digits f output 1) ≤ 2 ^ v * B_p ^ 2 := by
    have h1 := digitEnergy_verifier_geom f hB output 1
    have h2 : 2 ^ output.length ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hout_le
    have h3 : 1 * 2 ^ output.length * B_p ^ 2 ≤ 2 ^ v * B_p ^ 2 := by
      rw [one_mul]; exact Nat.mul_le_mul_right _ h2
    omega
  have hdig_bit : bitLen (digitEnergy (digits f output 1)) ≤ v + 2 * bitLen B_p + 1 := by
    have h1 := (bitLen_mono hdig_le).trans (bitLen_mul (2 ^ v) (B_p ^ 2))
    rw [bitLen_two_pow] at h1
    have h2 := bitLen_pow B_p 2 (by decide)
    omega
  have hW0_le : 28 * m_max * rows (tables f cs) * 1 + rows (tables f cs) * 1 + 1 ≤
      29 * B_p ^ max 1 r_max * R + 1 := by
    have hm1 : 1 ≤ m_max := Nat.one_le_pow _ _ hBp
    have h1 : rows (tables f cs) ≤ m_max * rows (tables f cs) := Nat.le_mul_of_pos_left _ hm1
    have h2 : m_max * rows (tables f cs) ≤ B_p ^ max 1 r_max * R :=
      Nat.mul_le_mul_left _ hrows
    have h29 : 28 * (B_p ^ max 1 r_max * R) + B_p ^ max 1 r_max * R =
        29 * B_p ^ max 1 r_max * R := by ring
    have h28 : 28 * m_max * rows (tables f cs) * 1 = 28 * (m_max * rows (tables f cs)) := by ring
    omega
  -- Compare `BV_circuit` to `BV_verifier`
  set BV_c := 10 * bitLen N + 2 * (rows (tables f cs) * (6 * bitLen m_max + 4) + 1) +
    bitLen (28 * m_max * rows (tables f cs) * 1 + rows (tables f cs) * 1 + 1) +
    bitLen (tests cs).length + bitLen (digitEnergy (digits f output 1)) +
    bitLen (3 * rows (tables f cs) + (digits f output 1).length + 4) + 16
  set BV_v := 24 * v * bitLen B_p + 2 * (R * (6 * max 1 r_max * bitLen B_p + 10) + 1) +
    bitLen (29 * B_p ^ max 1 r_max * R + 1) + bitLen (v + cs.length) +
    bitLen (3 * R + v + 4) + 75
  have hBV_le : BV_c ≤ BV_v := by
    have hW0_b := bitLen_mono hW0_le
    have h3R_b : bitLen (3 * rows (tables f cs) + (digits f output 1).length + 4) ≤
        bitLen (3 * R + v + 4) := bitLen_mono (by omega)
    have hU_b : rows (tables f cs) * (6 * bitLen m_max + 4) + 1 ≤
        R * (6 * max 1 r_max * bitLen B_p + 10) + 1 := by
      have h3 := Nat.mul_le_mul hrows h6m
      omega
    have hv_b : v ≤ v * bitLen B_p := Nat.le_mul_of_pos_right v (bitLen_pos B_p)
    have hdig_v : bitLen (digitEnergy (digits f output 1)) ≤ 3 * v * bitLen B_p + 2 := by
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · have hout0 : output = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hout0, digits, digitEnergy, bitLen_zero]
      · have h2v : 2 * bitLen B_p ≤ 2 * v * bitLen B_p := by
          have : 2 ≤ 2 * v := by omega
          exact Nat.mul_le_mul_right _ this
        have h3v : v * bitLen B_p + 2 * v * bitLen B_p = 3 * v * bitLen B_p := by ring
        omega
    have h24 : 10 * (2 * v * bitLen B_p) + 3 * v * bitLen B_p ≤ 24 * v * bitLen B_p := by
      have : 10 * (2 * v * bitLen B_p) + 3 * v * bitLen B_p = 23 * v * bitLen B_p := by ring
      have : 23 * v * bitLen B_p ≤ 24 * v * bitLen B_p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    have htests_b : bitLen (tests cs).length = bitLen (v + cs.length) := by rw [htests_len]
    unfold BV_c BV_v
    omega
  have h9 : 9 * rows (tables f cs) + 3 * (digits f output 1).length + 7 ≤ 9 * R + 3 * v + 7 := by
    omega
  have h18_15 : 18 * rows (tables f cs) + 6 * (digits f output 1).length + 15 ≤
      18 * R + 6 * v + 15 := by omega
  have h18_16 : 18 * rows (tables f cs) + 6 * (digits f output 1).length + 16 ≤
      18 * R + 6 * v + 16 := by omega
  exact ⟨{
    b := cr.b, c := cr.c, T := cr.T, k := cr.κ,
    min := cr.min, T_gt := cr.T_gt, k_pos := cr.κ_pos,
    left_wall := cr.left_wall, right_wall := cr.right_wall,
    block_lower := fun x hx => by
      by_cases h : accepted (selector f) (tables f cs) (tests cs).length x
      · rw [(cr.samples x hx).1 h]; omega
      · exact (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans ((cr.samples x hx).2 h),
    levels := level_bijection f cs output cr.T_gt cr.samples cr.left_wall cr.right_wall,
    U_m := cr.U_m, ys := cr.ys, qs := cr.qs, L := cr.L, H := cr.H,
    rows_le := hrows, Um_bitLen := hUm_bit, qs_len := cr.qs_len.trans h9,
    N_bitLen := hN_bit,
    b_bitLen := cr.b_bitLen.trans (Nat.mul_le_mul h9 hBV_le),
    c_bitLen := cr.c_bitLen.trans (Nat.add_le_add_right (Nat.mul_le_mul h9 hBV_le) 1),
    T_bitLen := cr.T_bitLen.trans (Nat.add_le_add_right (Nat.mul_le_mul h18_15 hBV_le) 2),
    k_bitLen := cr.κ_bitLen.trans (Nat.add_le_add_right (Nat.mul_le_mul h18_16 hBV_le) 3)
  }⟩

theorem verifier_recovers_baseline : Verifier.statement := by
  intro ι inst f cs output hd
  let B_p := (univ : Finset ι).sup f.p + 1
  have hBp : 1 ≤ B_p := by omega
  have hB : ∀ i : ι, f.p i ≤ B_p := fun i =>
    (Finset.le_sup (f := f.p) (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hr : ∀ c ∈ cs, c.scope.card ≤ Fintype.card ι := fun c _ => Finset.card_le_univ c.scope
  obtain ⟨r⟩ := verifier_bounded f cs output hd B_p (Fintype.card ι) hBp hB hr
  exact ⟨r.b, r.c, r.T, r.k, r.min, r.T_gt, r.k_pos, r.left_wall, r.right_wall,
    r.block_lower, r.levels⟩

/-! ## Formal necessity of bounded check support in `Verifier.statement` -/

/-- Without a bound on `c.scope.card`, a single check with full support `univ` forces
    `rows (tables f [c]) ≥ 3 ^ Fintype.card ι` (exponential in wire count), so
    `Verifier.statement` alone cannot yield polynomial bit-length bounds without
    restricting check arity and factor size. -/
theorem unbounded_scope_exponential_rows {ι : Type} [Fintype ι] (f : Factors ι)
    (c : Check ι) (hfull : c.scope = univ) :
    3 ^ Fintype.card ι ≤ rows (tables f [c]) := by
  have h3 : ∀ i : ι, 3 ≤ f.p i := fun i => by
    have h2 := f.large i
    have ho := f.odd i
    omega
  have hbase : 3 ^ Fintype.card ι ≤ base f := by
    unfold base
    calc
      3 ^ Fintype.card ι = ∏ _i : ι, (3 : ℕ) := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i : ι, f.p i := Finset.prod_le_prod (fun i _ => h3 i)
  have htab : (Verifier.table f (liftTest c)).period = base f := by
    simp [Verifier.table, liftTest, hfull, base]
  unfold tables tests rows
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  rw [htab]
  omega

end Followup
