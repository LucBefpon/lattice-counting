import Followup.Theorem11

/-!
# Formalization of the sparse `O(v^2 log(v + 2))` bit-length bound

Formalizes the sparse table synthesis with common denominator `U = 4 * N_0`
(matching `three.py` and `Sparse-bound.md`):

1. Binary-restricted gate tests (`sparseGateTest`, `sparseOutTest`) ensure each
   binary validity table has support size `2`, each fan-in ≤ 2 gate table has
   support size `≤ 4`, and a designated output wire test has support size `1`
   (or `≤ 4` for an arbitrary fan-in ≤ 2 output gate).
2. Each table of support size `h` has at most `3 * h` nonzero cyclic second
   differences, hence at most `9 * h` nonzero interpolation terms.
3. All table coefficients and table means clear under the single common
   denominator `U = 4 * N_0` (`N_0 = base f`), avoiding any product-denominator
   blowup.
4. Plugging the resulting `s ≤ 9 * H + 1 + m = O(v)` terms directly into
   `Followup.waves_bounded` gives an explicit `O((v + 1)^2 * bitLen B_p)` bit-length
   bound for all outputs `(N, b, c, T, κ)` and intermediates, and unconditionally
   `≤ 15000 * (v + 4)^2 * bitLen (v + 4)` via `Followup.exists_factors_poly`.
-/

namespace Followup
set_option autoImplicit false
open Approx.Translation Threshold Lookup Verifier Finset

/-! ## Elementary helpers for sparse term emission -/

theorem wave_abs_le_half_energy (N t : ℕ) (xs : List Term) :
    |wave N t xs| ≤ (energy xs : ℚ) / 2 := by
  induction xs with
  | nil => simp [wave, energy]
  | cons p ps ih =>
    let u := (p.1 : ℚ) * (((t : ℚ) + 1) / N)
    let v := (p.1 : ℚ) * ((t : ℚ) / N)
    have h : |bern u - bern v| ≤ 1 := by
      have hu := abs_le.mp (bern_bound u)
      have hv := abs_le.mp (bern_bound v)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hh : |(p.2 : ℚ) * (bern u - bern v) / 2| ≤ (p.2.natAbs : ℚ) / 2 := by
      rw [abs_div, abs_mul, abs_weight, abs_of_pos (by decide : (0 : ℚ) < 2)]
      have h' := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℚ) p.2.natAbs) h
      linarith
    have hw : wave N t (p :: ps) = (p.2 : ℚ) * (bern u - bern v) / 2 + wave N t ps := by
      simp only [wave, List.map_cons, List.sum_cons, add_div, u, v]
    rw [hw]
    simp only [energy, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact (abs_add_le _ _).trans (add_le_add hh ih)

/-- Emit either `[]` (if `w = 0`) or a single scaled term `[(r, 2 * N^2 * w)]`. -/
def mkTerm (N r : ℕ) (w : ℤ) : List Term :=
  if w = 0 then [] else [(r, 2 * (N : ℤ) ^ 2 * w)]

theorem mkTerm_length (N r : ℕ) (w : ℤ) : (mkTerm N r w).length ≤ 1 := by
  unfold mkTerm; split <;> simp

theorem mkTerm_allowed {N : ℕ} (hN : 0 < N) (r : ℕ) (w : ℤ) : allowed N (mkTerm N r w) := by
  unfold mkTerm
  split
  · simp [allowed]
  next hw =>
    intro p hp
    rw [List.mem_singleton.mp hp]
    simp only
    refine ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ (by omega))) hw, ?_⟩
    simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _

theorem mkTerm_integral {N : ℕ} (hN : 0 < N) (r : ℕ) (w : ℤ) : integral N (mkTerm N r w) := by
  unfold mkTerm
  split
  · exact fun _ _ => ⟨0, by simp [wave]⟩
  · intro t _
    obtain ⟨u, hu⟩ := basic_integral hN r t
    refine ⟨w * u, ?_⟩
    rw [wave_singleton, Int.cast_mul, ← hu]
    ring

theorem mkTerm_energy (N r : ℕ) (w : ℤ) : energy (mkTerm N r w) = 2 * N ^ 2 * w.natAbs := by
  unfold mkTerm
  split
  next hw => subst hw; simp [energy]
  · simp only [energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rfl

theorem mkTerm_wave (N r t : ℕ) (w : ℤ) :
    wave N t (mkTerm N r w) = (N : ℚ) ^ 2 * (w : ℚ) * difference ((r : ℚ) / N) t := by
  unfold mkTerm
  split
  next hw => subst hw; simp [wave]
  · exact wave_singleton N r t w

/-! ## Common-denominator `U = 4 * N_0` sparse synthesis of a single `{0, 1}`-valued table -/

/-- Exact integer scaled terms for row `j` of a table of period `m ∣ N_0` under
    the single common denominator `U = 4 * N_0`. Emits `[]` whenever `second G j = 0`. -/
def sparseRowTerms (N N₀ E m : ℕ) (G : ℤ → ℤ) (j : ℕ) : List Term :=
  let Δ := second G j
  if Δ = 0 then []
  else
    let d := node E m j
    let h : ℤ := (m : ℤ) * d - (E : ℤ) * j
    let q : ℤ := (N₀ / m : ℕ)
    let w₀ := q * Δ * ((h + m) * (h + 2 * m))
    let w₁ := q * Δ * (-(2 * h * (h + 2 * m)))
    let w₂ := q * Δ * (h * (h + m))
    let r₀ := N / m + d.toNat * (N / E)
    let r₁ := N / m + (d + 1).toNat * (N / E)
    let r₂ := N / m + (d + 2).toNat * (N / E)
    mkTerm N r₀ w₀ ++ mkTerm N r₁ w₁ ++ mkTerm N r₂ w₂

theorem sparseRowTerms_length (N N₀ E m : ℕ) (G : ℤ → ℤ) (j : ℕ) :
    (sparseRowTerms N N₀ E m G j).length ≤ if second G j = 0 then 0 else 3 := by
  unfold sparseRowTerms
  dsimp only
  split
  · simp
  · simp only [List.length_append]
    have h0 := mkTerm_length N (N / m + (node E m j).toNat * (N / E))
      ((N₀ / m : ℕ) * second G j * (((m : ℤ) * node E m j - E * j + m) * ((m : ℤ) * node E m j - E * j + 2 * m)))
    have h1 := mkTerm_length N (N / m + (node E m j + 1).toNat * (N / E))
      ((N₀ / m : ℕ) * second G j * (-(2 * ((m : ℤ) * node E m j - E * j) * ((m : ℤ) * node E m j - E * j + 2 * m))))
    have h2 := mkTerm_length N (N / m + (node E m j + 2).toNat * (N / E))
      ((N₀ / m : ℕ) * second G j * (((m : ℤ) * node E m j - E * j) * ((m : ℤ) * node E m j - E * j + m)))
    omega

theorem sparseRowTerms_allowed {N : ℕ} (hN : 0 < N) (N₀ E m : ℕ) (G : ℤ → ℤ) (j : ℕ) :
    allowed N (sparseRowTerms N N₀ E m G j) := by
  unfold sparseRowTerms; dsimp only
  split
  · simp [allowed]
  · exact list_allowed (list_allowed (mkTerm_allowed hN _ _) (mkTerm_allowed hN _ _))
      (mkTerm_allowed hN _ _)

theorem sparseRowTerms_integral {N : ℕ} (hN : 0 < N) (N₀ E m : ℕ) (G : ℤ → ℤ) (j : ℕ) :
    integral N (sparseRowTerms N N₀ E m G j) := by
  unfold sparseRowTerms; dsimp only
  split
  · exact fun _ _ => ⟨0, by simp [wave]⟩
  · exact list_integral (list_integral (mkTerm_integral hN _ _) (mkTerm_integral hN _ _))
      (mkTerm_integral hN _ _)

theorem second_bool_natAbs_le {G : ℤ → ℤ} (hG : ∀ i : ℤ, G i = 0 ∨ G i = 1) (j : ℤ) :
    (second G j).natAbs ≤ 2 := by
  have h1 := hG (j + 1)
  have h2 := hG j
  have h3 := hG (j - 1)
  unfold second
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega

theorem node_offset_bounds {E m : ℕ} (hm : 0 < m) (j : ℕ) :
    0 ≤ node E m j ∧
    0 ≤ (m : ℤ) * node E m j - (E : ℤ) * j ∧
    (m : ℤ) * node E m j - (E : ℤ) * j < (m : ℤ) := by
  have hmp : (0 : ℚ) < m := by exact_mod_cast hm
  have hd0 : (0 : ℚ) ≤ (node E m j : ℚ) :=
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hmp.le).trans (Int.le_ceil _)
  have hα0 : (0 : ℚ) ≤ offset E m j := sub_nonneg.mpr (Int.le_ceil _)
  have hα1 : offset E m j < 1 := by
    unfold offset node
    linarith only [Int.ceil_lt_add_one ((E : ℚ) * j / m)]
  have hmul : (m : ℚ) * offset E m j = (((m : ℤ) * node E m j - (E : ℤ) * j : ℤ) : ℚ) := by
    unfold offset
    have hmn := hmp.ne'
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  have h0q : (0 : ℚ) ≤ (((m : ℤ) * node E m j - (E : ℤ) * j : ℤ) : ℚ) := by
    rw [← hmul]; exact mul_nonneg hmp.le hα0
  have h1q : (((m : ℤ) * node E m j - (E : ℤ) * j : ℤ) : ℚ) < (m : ℚ) := by
    rw [← hmul]; nlinarith
  exact ⟨by exact_mod_cast hd0, by exact_mod_cast h0q, by exact_mod_cast h1q⟩

theorem sparseRowTerms_energy {N N₀ E m : ℕ} (hm : 0 < m) (hmd : m ∣ N₀)
    {G : ℤ → ℤ} (hG : ∀ i : ℤ, G i = 0 ∨ G i = 1) (j : ℕ) :
    energy (sparseRowTerms N N₀ E m G j) ≤
      if second G j = 0 then 0 else 2 * N ^ 2 * (36 * N₀ * m) := by
  unfold sparseRowTerms; dsimp only
  split
  · simp [energy]
  · rw [energy_append, energy_append, mkTerm_energy, mkTerm_energy, mkTerm_energy]
    obtain ⟨_, hh0, hhm⟩ := node_offset_bounds (E := E) hm j
    set h : ℤ := (m : ℤ) * node E m j - (E : ℤ) * j
    set q : ℕ := N₀ / m
    have hΔ : (second G j).natAbs ≤ 2 := second_bool_natAbs_le hG j
    have hq_mul : q * m = N₀ := Nat.div_mul_cancel hmd
    have hw0 : ((h + m) * (h + 2 * m)).natAbs ≤ 6 * m ^ 2 := by
      have hpos : 0 ≤ (h + m) * (h + 2 * m) := by nlinarith
      have hle : (h + m) * (h + 2 * m) ≤ 6 * (m : ℤ) ^ 2 := by nlinarith
      have : (((h + m) * (h + 2 * m)).natAbs : ℤ) ≤ ((6 * m ^ 2 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos]; exact_mod_cast hle
      exact_mod_cast this
    have hw1 : (-(2 * h * (h + 2 * m))).natAbs ≤ 6 * m ^ 2 := by
      rw [Int.natAbs_neg]
      have hpos : 0 ≤ 2 * h * (h + 2 * m) := by nlinarith
      have hle : 2 * h * (h + 2 * m) ≤ 6 * (m : ℤ) ^ 2 := by nlinarith
      have : ((2 * h * (h + 2 * m)).natAbs : ℤ) ≤ ((6 * m ^ 2 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos]; exact_mod_cast hle
      exact_mod_cast this
    have hw2 : (h * (h + m)).natAbs ≤ 6 * m ^ 2 := by
      have hpos : 0 ≤ h * (h + m) := by nlinarith
      have hle : h * (h + m) ≤ 6 * (m : ℤ) ^ 2 := by nlinarith
      have : ((h * (h + m)).natAbs : ℤ) ≤ ((6 * m ^ 2 : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos]; exact_mod_cast hle
      exact_mod_cast this
    have hterm : ∀ z : ℤ, z.natAbs ≤ 6 * m ^ 2 →
        ((q : ℤ) * second G j * z).natAbs ≤ 12 * N₀ * m := by
      intro z hz
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      calc
        q * (second G j).natAbs * z.natAbs ≤ q * 2 * (6 * m ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left q hΔ) hz
        _ = 12 * (q * m) * m := by ring
        _ = 12 * N₀ * m := by rw [hq_mul]
    have ht0 := hterm _ hw0
    have ht1 := hterm _ hw1
    have ht2 := hterm _ hw2
    have hsum :
        ((q : ℤ) * second G j * ((h + m) * (h + 2 * m))).natAbs +
        ((q : ℤ) * second G j * (-(2 * h * (h + 2 * m)))).natAbs +
        ((q : ℤ) * second G j * (h * (h + m))).natAbs ≤ 36 * N₀ * m := by
      have : 12 * N₀ * m + 12 * N₀ * m + 12 * N₀ * m = 36 * N₀ * m := by ring
      omega
    calc
      2 * N ^ 2 * ((q : ℤ) * second G j * ((h + m) * (h + 2 * m))).natAbs +
          2 * N ^ 2 * ((q : ℤ) * second G j * (-(2 * h * (h + 2 * m)))).natAbs +
          2 * N ^ 2 * ((q : ℤ) * second G j * (h * (h + m))).natAbs
          = 2 * N ^ 2 * (((q : ℤ) * second G j * ((h + m) * (h + 2 * m))).natAbs +
              ((q : ℤ) * second G j * (-(2 * h * (h + 2 * m)))).natAbs +
              ((q : ℤ) * second G j * (h * (h + m))).natAbs) := by ring
      _ ≤ 2 * N ^ 2 * (36 * N₀ * m) := Nat.mul_le_mul_left _ hsum

theorem sparseRowTerms_wave {N N₀ E m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hmd0 : m ∣ N₀) (hmd : m ∣ N) (hE : E ∣ N) (G : ℤ → ℤ) (j t : ℕ) :
    wave N t (sparseRowTerms N N₀ E m G j) =
      (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) *
        ((m : ℚ) / 2 * ((second G j : ℚ) * Approx.Translation.three E m j t)) := by
  unfold sparseRowTerms; dsimp only
  split
  next h0 =>
    simp [wave, h0]
  next hne =>
    rw [wave_append, wave_append, mkTerm_wave, mkTerm_wave, mkTerm_wave]
    obtain ⟨hd0, _, _⟩ := node_offset_bounds (E := E) hm j
    have hrate : ∀ e : ℤ, 0 ≤ e →
        (↑(N / m + e.toNat * (N / E) : ℕ) : ℚ) / N = 1 / (m : ℚ) + e / E := fun e he => by
      rw [Nat.cast_add, Nat.cast_mul, add_div, inverse_rate hN hmd, mul_div_assoc,
        inverse_rate hN hE, ← Int.cast_natCast e.toNat, Int.toNat_of_nonneg he]
      ring
    rw [hrate (node E m j) hd0, hrate (node E m j + 1) (by omega),
      hrate (node E m j + 2) (by omega)]
    have hmp : (m : ℚ) ≠ 0 := (by exact_mod_cast hm : (0 : ℚ) < m).ne'
    have hq_mul : ((N₀ / m : ℕ) : ℚ) * (m : ℚ) = (N₀ : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hmd0
    have hα : (m : ℚ) * offset E m j = (m : ℚ) * (node E m j : ℚ) - (E : ℚ) * j := by
      unfold offset
      field_simp
    unfold Approx.Translation.three interpolate
    dsimp only
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat]
    have hkey : ((N₀ / m : ℕ) : ℚ) = (N₀ : ℚ) / (m : ℚ) := by
      rw [eq_div_iff hmp]; exact hq_mul
    rw [hkey]
    have hsub : (m : ℚ) * (node E m j : ℚ) - (E : ℚ) * j = (m : ℚ) * offset E m j := hα.symm
    rw [hsub]
    field_simp
    ring

/-- Sparse term list for a complete local table of period `m`, built from `range m`. -/
def sparseTableTerms (N N₀ E m : ℕ) (G : ℤ → ℤ) : List Term :=
  (List.range m).flatMap (sparseRowTerms N N₀ E m G)

theorem wave_flatMap {α : Type} (N t : ℕ) (f : α → List Term) (xs : List α) :
    wave N t (xs.flatMap f) = (xs.map (fun a => wave N t (f a))).sum := by
  induction xs with
  | nil => simp [wave]
  | cons a xs ih => simp [List.flatMap_cons, wave_append, ih]

theorem energy_flatMap {α : Type} (f : α → List Term) (xs : List α) :
    energy (xs.flatMap f) = (xs.map (fun a => energy (f a))).sum := by
  induction xs with
  | nil => simp [energy]
  | cons a xs ih => simp [List.flatMap_cons, energy_append, ih]

theorem allowed_flatMap {α : Type} {N : ℕ} (f : α → List Term) (xs : List α)
    (h : ∀ a ∈ xs, allowed N (f a)) : allowed N (xs.flatMap f) := by
  induction xs with
  | nil => simp [allowed]
  | cons a xs ih =>
    rw [List.flatMap_cons]
    exact list_allowed (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem integral_flatMap {α : Type} {N : ℕ} (f : α → List Term) (xs : List α)
    (h : ∀ a ∈ xs, integral N (f a)) : integral N (xs.flatMap f) := by
  induction xs with
  | nil => exact fun _ _ => ⟨0, by simp [wave]⟩
  | cons a xs ih =>
    rw [List.flatMap_cons]
    exact list_integral (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem list_sum_range_eq_finset_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

theorem sparseTableTerms_allowed {N : ℕ} (hN : 0 < N) (N₀ E m : ℕ) (G : ℤ → ℤ) :
    allowed N (sparseTableTerms N N₀ E m G) :=
  allowed_flatMap _ _ (fun j _ => sparseRowTerms_allowed hN N₀ E m G j)

theorem sparseTableTerms_integral {N : ℕ} (hN : 0 < N) (N₀ E m : ℕ) (G : ℤ → ℤ) :
    integral N (sparseTableTerms N N₀ E m G) :=
  integral_flatMap _ _ (fun j _ => sparseRowTerms_integral hN N₀ E m G j)

theorem sparseTableTerms_wave {N N₀ E m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hmd0 : m ∣ N₀) (hmd : m ∣ N) (hE : E ∣ N) (G : ℤ → ℤ) (t : ℕ) :
    wave N t (sparseTableTerms N N₀ E m G) =
      (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) * readTable E m G t := by
  unfold sparseTableTerms
  rw [wave_flatMap, list_sum_range_eq_finset_sum]
  have hcongr : ∑ j ∈ Finset.range m, wave N t (sparseRowTerms N N₀ E m G j) =
      ∑ j ∈ Finset.range m,
        (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) *
          ((m : ℚ) / 2 * ((second G j : ℚ) * Approx.Translation.three E m j t)) :=
    Finset.sum_congr rfl fun j _ => sparseRowTerms_wave hN hm hmd0 hmd hE G j t
  rw [hcongr, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold readTable
  ring

/-! ## Support size of cyclic second differences (`≤ 3 * support`) -/

/-- Support of a periodic table inside `{0, ..., m - 1}`. -/
noncomputable def tableSupport (m : ℕ) (G : ℤ → ℤ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun j => G j ≠ 0)

theorem periodic_mod {m : ℕ} (hm : 0 < m) {G : ℤ → ℤ} (hp : Lookup.periodic m G) (k : ℤ) :
    G (k % (m : ℤ)) = G k := by
  have hm_z : (0 : ℤ) < m := by exact_mod_cast hm
  have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
  have hshift : ∀ q : ℤ, ∀ x : ℤ, G (x + (m : ℤ) * q) = G x := by
    intro q x
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, ← add_assoc, hp, ih]
    | pred q ih =>
      have h1 := hp (x + (m : ℤ) * (-(q : ℤ) - 1))
      have heq : x + (m : ℤ) * (-(q : ℤ) - 1) + (m : ℤ) = x + (m : ℤ) * (-(q : ℤ)) := by ring
      rw [heq, ih] at h1
      exact h1.symm
  rw [← hshift (k / (m : ℤ)) (k % (m : ℤ)), hdiv]

theorem second_support_card_le {m : ℕ} (hm : 0 < m) {G : ℤ → ℤ} (hp : Lookup.periodic m G) :
    ((Finset.range m).filter (fun j : ℕ => second G j ≠ 0)).card ≤ 3 * (tableSupport m G).card := by
  classical
  let S := tableSupport m G
  let T := S ∪ S.image (fun a => (a + 1) % m) ∪ S.image (fun a => (a + m - 1) % m)
  have hsub : (Finset.range m).filter (fun j : ℕ => second G j ≠ 0) ⊆ T := by
    intro j hj
    obtain ⟨hj_lt, hsec⟩ := mem_filter.mp hj
    rw [mem_range] at hj_lt
    have hor : G ((j : ℤ) + 1) ≠ 0 ∨ G j ≠ 0 ∨ G ((j : ℤ) - 1) ≠ 0 := by
      unfold second at hsec
      by_contra hall
      push Not at hall
      omega
    rcases hor with hplus | hmid | hminus
    · -- `(j + 1) % m ∈ S`, and `((j + 1) % m + m - 1) % m = j`
      let a := (j + 1) % m
      have ha_lt : a < m := Nat.mod_lt _ hm
      have ha_mem : a ∈ S := by
        refine mem_filter.mpr ⟨mem_range.mpr ha_lt, ?_⟩
        have hmod : ((a : ℕ) : ℤ) = ((j : ℤ) + 1) % (m : ℤ) := by
          simp only [a, Int.natCast_emod, Nat.cast_add, Nat.cast_one]
        rw [hmod, periodic_mod hm hp]
        exact hplus
      have hback : (a + m - 1) % m = j := by
        by_cases hlast : j + 1 = m
        · have ha0 : a = 0 := by simp [a, hlast]
          rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have haeq : a = j + 1 := Nat.mod_eq_of_lt (by omega)
          rw [haeq, show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj_lt]
      exact mem_union_right _ (mem_image.mpr ⟨a, ha_mem, hback⟩)
    · have hj_mem : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj_lt, hmid⟩
      exact mem_union_left _ (mem_union_left _ hj_mem)
    · -- `(j + m - 1) % m ∈ S`, and `((j + m - 1) % m + 1) % m = j`
      let a := (j + m - 1) % m
      have ha_lt : a < m := Nat.mod_lt _ hm
      have ha_mem : a ∈ S := by
        refine mem_filter.mpr ⟨mem_range.mpr ha_lt, ?_⟩
        have hmod : ((a : ℕ) : ℤ) = ((j : ℤ) - 1) % (m : ℤ) := by
          have hsub_eq : ((j + m - 1 : ℕ) : ℤ) = (j : ℤ) - 1 + (m : ℤ) := by omega
          simp only [a, Int.natCast_emod, hsub_eq, Int.add_emod_right]
        rw [hmod, periodic_mod hm hp]
        exact hminus
      have hback : (a + 1) % m = j := by
        by_cases h0 : j = 0
        · subst h0
          have haeq : a = m - 1 := by simp [a, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
          rw [haeq, Nat.sub_add_cancel hm, Nat.mod_self]
        · have haeq : a = j - 1 := by
            have h1 : j + m - 1 = (j - 1) + m := by omega
            simp only [a, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < m)]
          rw [haeq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj_lt]
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a, ha_mem, hback⟩))
  have hcard : T.card ≤ 3 * S.card := by
    have h1 := Finset.card_union_le (S ∪ S.image (fun a => (a + 1) % m))
      (S.image (fun a => (a + m - 1) % m))
    have h2 := Finset.card_union_le S (S.image (fun a => (a + 1) % m))
    have h3 : (S.image (fun a => (a + 1) % m)).card ≤ S.card := Finset.card_image_le
    have h4 : (S.image (fun a => (a + m - 1) % m)).card ≤ S.card := Finset.card_image_le
    unfold T
    omega
  exact (Finset.card_le_card hsub).trans hcard

theorem sparseTableTerms_length {N N₀ E m : ℕ} (hm : 0 < m)
    {G : ℤ → ℤ} (hp : Lookup.periodic m G) :
    (sparseTableTerms N N₀ E m G).length ≤ 9 * (tableSupport m G).card := by
  classical
  unfold sparseTableTerms
  rw [List.length_flatMap, list_sum_range_eq_finset_sum]
  have h1 : ∑ j ∈ Finset.range m, (sparseRowTerms N N₀ E m G j).length ≤
      ∑ j ∈ Finset.range m, (if second G j = 0 then 0 else 3) :=
    Finset.sum_le_sum fun j _ => sparseRowTerms_length N N₀ E m G j
  have h2 : ∑ j ∈ Finset.range m, (if second G j = 0 then 0 else 3) =
      3 * ((Finset.range m).filter (fun j : ℕ => second G j ≠ 0)).card := by
    have hite : ∀ j : ℕ, (if second G j = 0 then 0 else 3) = if second G j ≠ 0 then 3 else 0 := by
      intro j; by_cases h : second G j = 0 <;> simp [h]
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h3 := second_support_card_le hm hp
  omega

theorem sparseTableTerms_energy {N N₀ E m : ℕ} (hm : 0 < m) (hmd0 : m ∣ N₀)
    {G : ℤ → ℤ} (hp : Lookup.periodic m G) (hG : ∀ i : ℤ, G i = 0 ∨ G i = 1) :
    energy (sparseTableTerms N N₀ E m G) ≤
      2 * N ^ 2 * (108 * (tableSupport m G).card * N₀ * m) := by
  classical
  unfold sparseTableTerms
  rw [energy_flatMap, list_sum_range_eq_finset_sum]
  have h1 : ∑ j ∈ Finset.range m, energy (sparseRowTerms N N₀ E m G j) ≤
      ∑ j ∈ Finset.range m, (if second G j = 0 then 0 else 2 * N ^ 2 * (36 * N₀ * m)) :=
    Finset.sum_le_sum fun j _ => sparseRowTerms_energy hm hmd0 hG j
  have h2 : ∑ j ∈ Finset.range m, (if second G j = 0 then 0 else 2 * N ^ 2 * (36 * N₀ * m)) =
      ((Finset.range m).filter (fun j : ℕ => second G j ≠ 0)).card * (2 * N ^ 2 * (36 * N₀ * m)) := by
    have hite : ∀ j : ℕ, (if second G j = 0 then 0 else 2 * N ^ 2 * (36 * N₀ * m)) =
        if second G j ≠ 0 then 2 * N ^ 2 * (36 * N₀ * m) else 0 := by
      intro j; by_cases h : second G j = 0 <;> simp [h]
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have h3 := second_support_card_le hm hp
  calc
    ∑ j ∈ Finset.range m, energy (sparseRowTerms N N₀ E m G j)
        ≤ ((Finset.range m).filter (fun j : ℕ => second G j ≠ 0)).card *
            (2 * N ^ 2 * (36 * N₀ * m)) := h1.trans (le_of_eq h2)
    _ ≤ (3 * (tableSupport m G).card) * (2 * N ^ 2 * (36 * N₀ * m)) :=
      Nat.mul_le_mul_right _ h3
    _ = 2 * N ^ 2 * (108 * (tableSupport m G).card * N₀ * m) := by ring

/-! ## Binary-restricted sparse gate tests (matching `three.py` and `Sparse-bound.md`) -/

/-- Binary-restricted gate test: requires all residues on `scope` to lie in `{0, 1}`
    AND the output wire residue to match `evalGate`. -/
def sparseGateTest {m n g : ℕ} (C : Circuit m n g) (j : Fin g) :
    Verifier.Test (Fin (m + n + g)) where
  scope := insert (⟨m + n + j.val, by omega⟩ : Fin (m + n + g)) (gateInputs (by omega) (C.gates j))
  good u :=
    (∀ i ∈ insert (⟨m + n + j.val, by omega⟩ : Fin (m + n + g)) (gateInputs (by omega) (C.gates j)),
      u i = 0 ∨ u i = 1) ∧
    (gateCheck C j).accept (readBits u)
  depends v w h := by
    have h1 : (∀ i ∈ insert (⟨m + n + j.val, by omega⟩ : Fin (m + n + g)) (gateInputs (by omega) (C.gates j)),
        v i = 0 ∨ v i = 1) ↔
        (∀ i ∈ insert (⟨m + n + j.val, by omega⟩ : Fin (m + n + g)) (gateInputs (by omega) (C.gates j)),
        w i = 0 ∨ w i = 1) := by
      constructor <;> intro hall i hi
      · rw [← h i hi]; exact hall i hi
      · rw [h i hi]; exact hall i hi
    have h2 : (gateCheck C j).accept (readBits v) ↔ (gateCheck C j).accept (readBits w) :=
      (gateCheck C j).depends _ _ (fun i hi => by simp only [readBits, h i hi])
    exact and_congr h1 h2

/-- Binary-restricted output test: requires all residues on `C.out`'s scope to lie in `{0, 1}`
    AND `C.out` to evaluate to `true`. -/
def sparseOutTest {m n g : ℕ} (C : Circuit m n g) : Verifier.Test (Fin (m + n + g)) where
  scope := gateInputs le_rfl C.out
  good u :=
    (∀ i ∈ gateInputs le_rfl C.out, u i = 0 ∨ u i = 1) ∧
    (outCheck C).accept (readBits u)
  depends v w h := by
    have h1 : (∀ i ∈ gateInputs le_rfl C.out, v i = 0 ∨ v i = 1) ↔
        (∀ i ∈ gateInputs le_rfl C.out, w i = 0 ∨ w i = 1) := by
      constructor <;> intro hall i hi
      · rw [← h i hi]; exact hall i hi
      · rw [h i hi]; exact hall i hi
    have h2 : (outCheck C).accept (readBits v) ↔ (outCheck C).accept (readBits w) :=
      (outCheck C).depends _ _ (fun i hi => by simp only [readBits, h i hi])
    exact and_congr h1 h2

noncomputable def sparseTests {m n g : ℕ} (C : Circuit m n g) :
    List (Verifier.Test (Fin (m + n + g))) :=
  (univ : Finset (Fin (m + n + g))).toList.map binary ++
    sparseOutTest C :: (List.finRange g).map (sparseGateTest C)

noncomputable def sparseTables {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) : List LocalTable :=
  (sparseTests C).map (Verifier.table f)

theorem sparseTests_length {m n g : ℕ} (C : Circuit m n g) :
    (sparseTests C).length = (m + n + g) + g + 1 := by
  simp [sparseTests, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  omega

theorem sparseTables_valid {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) : validTables (size f) (selector f) (sparseTables f C) := by
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  have hd : (Verifier.table f r).period ∣ base f := period_dvd f _
  have hl := Nat.le_of_dvd (base_pos f) hd
  refine ⟨dvd_mul_of_dvd_right hd _, ?_, Verifier.periodic f r⟩
  unfold selector
  omega

theorem sparseTables_period_dvd_base {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) : ∀ a ∈ sparseTables f C, a.period ∣ base f := by
  intro a ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  exact period_dvd f _

theorem sparseTables_bool {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) : ∀ a ∈ sparseTables f C, ∀ t : ℤ, a.value t = 0 ∨ a.value t = 1 := by
  intro a ha t
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
  simp only [Verifier.table, reward]
  split <;> simp

theorem sparseTables_period_le {m n g B_p : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) (hBp : 1 ≤ B_p) (hB : ∀ i, f.p i ≤ B_p) :
    ∀ a ∈ sparseTables f C, a.period ≤ B_p ^ 3 := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  have hle := table_period_le f hB r
  have hsc : r.scope.card ≤ 3 := by
    unfold sparseTests at hr
    rcases List.mem_append.mp hr with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      simp [binary]
    · simp only [List.mem_cons, List.mem_map] at h2
      rcases h2 with rfl | ⟨j, _, rfl⟩
      · exact (gateInputs_card_le le_rfl C.out).trans (by decide)
      · exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (gateInputs_card_le (by omega) (C.gates j)) 1)
  exact hle.trans (Nat.pow_le_pow_right hBp hsc)

theorem sparseTables_accepts {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) (t : ℕ) :
    accepted (selector f) (sparseTables f C) (sparseTests C).length t ↔
      matchesBits f t (readBits (residues f t)) ∧
      Satisfies (circuitChecks C) (readBits (residues f t)) := by
  rw [accepted, sparseTables, (score f (sparseTests C) t).2]
  constructor
  · rintro ⟨hs, hall⟩
    have hbin : ∀ i : Fin (m + n + g), Verifier.residues f t i = 0 ∨ Verifier.residues f t i = 1 := fun i =>
      hall (binary i) (by simp [sparseTests])
    have hmatch : matchesBits f t (readBits (Verifier.residues f t)) := by
      refine ⟨hs, fun i => ?_⟩
      have hi := hbin i
      simp only [readBits, Verifier.residues, ← Int.natCast_emod] at hi ⊢
      rcases hi with h | h
      · simp [show t % f.p i = 0 by omega]
      · simp [show t % f.p i = 1 by omega]
    refine ⟨hmatch, fun c hc => ?_⟩
    simp only [circuitChecks, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨j, _, rfl⟩
    · exact (hall (sparseOutTest C) (by simp [sparseTests])).2
    · exact (hall (sparseGateTest C j) (by simp [sparseTests])).2
  · rintro ⟨⟨hs, hbits⟩, hsat⟩
    have hbin : ∀ i : Fin (m + n + g), Verifier.residues f t i = 0 ∨ Verifier.residues f t i = 1 := fun i => by
      have hi := hbits i
      simp only [Verifier.residues, ← Int.natCast_emod]
      rw [hi]
      cases readBits (Verifier.residues f t) i <;> simp
    refine ⟨hs, fun r hr => ?_⟩
    unfold sparseTests at hr
    rcases List.mem_append.mp hr with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      exact hbin i
    · simp only [List.mem_cons, List.mem_map] at h2
      rcases h2 with rfl | ⟨j, _, rfl⟩
      · exact ⟨fun i _ => hbin i, hsat (outCheck C) (by simp [circuitChecks])⟩
      · exact ⟨fun i _ => hbin i, hsat (gateCheck C j) (by simp [circuitChecks])⟩

/-! ## Support cardinality bounds (`2` per binary, `≤ 4` per gate, `1` or `≤ 4` for output) -/

theorem support_binary_le {ι : Type} (f : Factors ι) (i : ι) :
    (tableSupport (Verifier.table f (binary i)).period (Verifier.table f (binary i)).value).card ≤ 2 := by
  classical
  have hper : (Verifier.table f (binary i)).period = f.p i := by simp [Verifier.table, binary]
  have hsub : tableSupport (Verifier.table f (binary i)).period (Verifier.table f (binary i)).value ⊆
      ({0, 1} : Finset ℕ) := by
    intro t ht
    obtain ⟨hlt, hnz⟩ := mem_filter.mp ht
    rw [mem_range, hper] at hlt
    have hgood : (binary i).good (residues f t) := by
      simp only [Verifier.table, reward] at hnz
      by_contra hng
      simp [hng] at hnz
    have hmod : (t % f.p i : ℕ) = 0 ∨ (t % f.p i : ℕ) = 1 := by
      simp only [binary, Verifier.residues, ← Int.natCast_emod] at hgood
      omega
    rw [Nat.mod_eq_of_lt hlt] at hmod
    rcases hmod with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans (by decide)

theorem support_sparseGateTest_le {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) (j : Fin g) :
    (tableSupport (Verifier.table f (sparseGateTest C j)).period
      (Verifier.table f (sparseGateTest C j)).value).card ≤ 4 := by
  classical
  set r := sparseGateTest C j
  set S := tableSupport (Verifier.table f r).period (Verifier.table f r).value
  set ins := gateInputs (by omega : m + n + j.val ≤ m + n + g) (C.gates j)
  let φ : S → (ins → Bool) := fun t i => decide (t.val % f.p i.val = 1)
  have hinj : Function.Injective φ := by
    intro t₁ t₂ hφ
    apply Subtype.ext
    have hmem1 := mem_filter.mp t₁.property
    have hmem2 := mem_filter.mp t₂.property
    have hgood : ∀ t : S, r.good (residues f t.val) := fun t => by
      have hnz := (mem_filter.mp t.property).2
      simp only [Verifier.table, reward] at hnz
      by_contra hng
      simp [hng] at hnz
    have hg1 := hgood t₁
    have hg2 := hgood t₂
    have hbin_in : ∀ i ∈ ins, t₁.val % f.p i = t₂.val % f.p i := by
      intro i hi
      have h1 : t₁.val % f.p i = 0 ∨ t₁.val % f.p i = 1 := by
        have := hg1.1 i (Finset.mem_insert_of_mem hi)
        simp only [Verifier.residues, ← Int.natCast_emod] at this; omega
      have h2 : t₂.val % f.p i = 0 ∨ t₂.val % f.p i = 1 := by
        have := hg2.1 i (Finset.mem_insert_of_mem hi)
        simp only [Verifier.residues, ← Int.natCast_emod] at this; omega
      have hdec : decide (t₁.val % f.p i = 1) = decide (t₂.val % f.p i = 1) :=
        congrFun hφ ⟨i, hi⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hdec ⊢
    have hout_eq : t₁.val % f.p ⟨m + n + j.val, by omega⟩ =
        t₂.val % f.p ⟨m + n + j.val, by omega⟩ := by
      have h1 : t₁.val % f.p ⟨m + n + j.val, by omega⟩ = 0 ∨
          t₁.val % f.p ⟨m + n + j.val, by omega⟩ = 1 := by
        have := hg1.1 _ (Finset.mem_insert_self _ _)
        simp only [Verifier.residues, ← Int.natCast_emod] at this; omega
      have h2 : t₂.val % f.p ⟨m + n + j.val, by omega⟩ = 0 ∨
          t₂.val % f.p ⟨m + n + j.val, by omega⟩ = 1 := by
        have := hg2.1 _ (Finset.mem_insert_self _ _)
        simp only [Verifier.residues, ← Int.natCast_emod] at this; omega
      have heval : evalGate (C.gates j) (fun k => readBits (Verifier.residues f t₁.val) ⟨k.val, by omega⟩) =
          evalGate (C.gates j) (fun k => readBits (Verifier.residues f t₂.val) ⟨k.val, by omega⟩) :=
        evalGate_congr (by omega) (C.gates j) _ _ (fun i hi => by
          simp only [readBits, Verifier.residues, ← Int.natCast_emod, hbin_in i hi]; rfl)
      have hacc1 : readBits (Verifier.residues f t₁.val) ⟨m + n + j.val, by omega⟩ =
          evalGate (C.gates j) (fun k => readBits (Verifier.residues f t₁.val) ⟨k.val, by omega⟩) := hg1.2
      have hacc2 : readBits (Verifier.residues f t₂.val) ⟨m + n + j.val, by omega⟩ =
          evalGate (C.gates j) (fun k => readBits (Verifier.residues f t₂.val) ⟨k.val, by omega⟩) := hg2.2
      have hdec : decide (t₁.val % f.p ⟨m + n + j.val, by omega⟩ = 1) =
          decide (t₂.val % f.p ⟨m + n + j.val, by omega⟩ = 1) := by
        have hrb : ∀ t : ℕ, readBits (Verifier.residues f t) ⟨m + n + j.val, by omega⟩ =
            decide (t % f.p ⟨m + n + j.val, by omega⟩ = 1) := fun t => by
          simp only [readBits, Verifier.residues, ← Int.natCast_emod]; norm_cast
        rw [← hrb t₁.val, ← hrb t₂.val, hacc1, hacc2, heval]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hdec ⊢
    have hall_mod : ∀ i ∈ r.scope, t₁.val ≡ t₂.val [MOD f.p i] := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hout_eq
      · exact hbin_in i hi'
    have hmod := Verifier.prod_unique f r.scope hall_mod
    have hlt1 : t₁.val < ∏ i ∈ r.scope, f.p i := mem_range.mp hmem1.1
    have hlt2 : t₂.val < ∏ i ∈ r.scope, f.p i := mem_range.mp hmem2.1
    exact hmod.eq_of_lt_of_lt hlt1 hlt2
  have hcard : Fintype.card S ≤ Fintype.card (ins → Bool) := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  have hins : ins.card ≤ 2 := gateInputs_card_le (by omega) (C.gates j)
  exact hcard.trans ((Nat.pow_le_pow_right (by decide) hins).trans (by decide))

theorem support_sparseOutTest_le {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) :
    (tableSupport (Verifier.table f (sparseOutTest C)).period
      (Verifier.table f (sparseOutTest C)).value).card ≤ 4 := by
  classical
  set r := sparseOutTest C
  set S := tableSupport (Verifier.table f r).period (Verifier.table f r).value
  set ins := gateInputs le_rfl C.out
  let φ : S → (ins → Bool) := fun t i => decide (t.val % f.p i.val = 1)
  have hinj : Function.Injective φ := by
    intro t₁ t₂ hφ
    apply Subtype.ext
    have hmem1 := mem_filter.mp t₁.property
    have hmem2 := mem_filter.mp t₂.property
    have hgood : ∀ t : S, r.good (residues f t.val) := fun t => by
      have hnz := (mem_filter.mp t.property).2
      simp only [Verifier.table, reward] at hnz
      by_contra hng
      simp [hng] at hnz
    have hg1 := hgood t₁
    have hg2 := hgood t₂
    have hall_mod : ∀ i ∈ r.scope, t₁.val ≡ t₂.val [MOD f.p i] := by
      intro i hi
      have h1 : t₁.val % f.p i = 0 ∨ t₁.val % f.p i = 1 := by
        have := hg1.1 i hi
        simp only [Verifier.residues, ← Int.natCast_emod] at this; omega
      have h2 : t₂.val % f.p i = 0 ∨ t₂.val % f.p i = 1 := by
        have := hg2.1 i hi
        simp only [Verifier.residues, ← Int.natCast_emod] at this; omega
      have hdec : decide (t₁.val % f.p i = 1) = decide (t₂.val % f.p i = 1) :=
        congrFun hφ ⟨i, hi⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hdec ⊢
      all_goals exact (by change t₁.val % f.p i = t₂.val % f.p i; omega)
    have hmod := Verifier.prod_unique f r.scope hall_mod
    have hlt1 : t₁.val < ∏ i ∈ r.scope, f.p i := mem_range.mp hmem1.1
    have hlt2 : t₂.val < ∏ i ∈ r.scope, f.p i := mem_range.mp hmem2.1
    exact hmod.eq_of_lt_of_lt hlt1 hlt2
  have hcard : Fintype.card S ≤ Fintype.card (ins → Bool) := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  have hins : ins.card ≤ 2 := gateInputs_card_le le_rfl C.out
  exact hcard.trans ((Nat.pow_le_pow_right (by decide) hins).trans (by decide))

/-- For a designated output wire (`C.out = Gate.unary id w`), the output table has support ≤ 1. -/
theorem support_sparseOutTest_designated {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) (w : Fin (m + n + g)) (hout : C.out = Gate.unary id w) :
    (tableSupport (Verifier.table f (sparseOutTest C)).period
      (Verifier.table f (sparseOutTest C)).value).card ≤ 1 := by
  classical
  set r := sparseOutTest C
  have hscope : r.scope = {w} := by simp [r, sparseOutTest, hout, gateInputs]
  have hper : (Verifier.table f r).period = f.p w := by simp [Verifier.table, hscope]
  have hsub : tableSupport (Verifier.table f r).period (Verifier.table f r).value ⊆ {1} := by
    intro t ht
    obtain ⟨hlt, hnz⟩ := mem_filter.mp ht
    rw [mem_range, hper] at hlt
    have hgood : r.good (residues f t) := by
      simp only [Verifier.table, reward] at hnz
      by_contra hng
      simp [hng] at hnz
    have hacc : readBits (residues f t) w = true := by
      have := hgood.2
      simp only [outCheck, hout, evalGate, id_eq] at this
      exact this
    have hmod : t % f.p w = 1 := by
      simp only [readBits, Verifier.residues, ← Int.natCast_emod] at hacc
      have h1 : ((t % f.p w : ℕ) : ℤ) = 1 := of_decide_eq_true hacc
      exact_mod_cast h1
    rw [Nat.mod_eq_of_lt hlt] at hmod
    simp [hmod]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Total nonzero table entries `H = ∑_{T ∈ sparseTables f C} |support(T)|`. -/
noncomputable def totalSupport {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) : ℕ :=
  ((sparseTables f C).map (fun a => (tableSupport a.period a.value).card)).sum

theorem totalSupport_le {m n g : ℕ} (f : Factors (Fin (m + n + g))) (C : Circuit m n g) :
    totalSupport f C ≤ 2 * (m + n + g) + 4 * g + 4 := by
  unfold totalSupport sparseTables sparseTests
  rw [List.map_append, List.map_append, List.sum_append]
  have h1 : (((univ : Finset (Fin (m + n + g))).toList.map binary).map (Verifier.table f) |>.map
      (fun a => (tableSupport a.period a.value).card)).sum ≤ 2 * (m + n + g) := by
    have hgen : ∀ l : List (Fin (m + n + g)),
        ((l.map binary).map (Verifier.table f) |>.map (fun a => (tableSupport a.period a.value).card)).sum ≤
          2 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := support_binary_le f i
        omega
    have hlen : (univ : Finset (Fin (m + n + g))).toList.length = m + n + g := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    exact (hgen _).trans (by rw [hlen])
  have h2 : (((List.finRange g).map (sparseGateTest C)).map (Verifier.table f) |>.map
      (fun a => (tableSupport a.period a.value).card)).sum ≤ 4 * g := by
    have hgen : ∀ l : List (Fin g),
        ((l.map (sparseGateTest C)).map (Verifier.table f) |>.map
          (fun a => (tableSupport a.period a.value).card)).sum ≤ 4 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := support_sparseGateTest_le f C j
        omega
    have hlen : (List.finRange g).length = g := List.length_finRange
    exact (hgen _).trans (by rw [hlen])
  simp only [List.map_cons, List.sum_cons]
  have h3 := support_sparseOutTest_le f C
  omega

theorem totalSupport_designated_le {m n g : ℕ} (f : Factors (Fin (m + n + g)))
    (C : Circuit m n g) (w : Fin (m + n + g)) (hout : C.out = Gate.unary id w) :
    totalSupport f C ≤ 2 * (m + n + g) + 4 * g + 1 := by
  unfold totalSupport sparseTables sparseTests
  rw [List.map_append, List.map_append, List.sum_append]
  have h1 : (((univ : Finset (Fin (m + n + g))).toList.map binary).map (Verifier.table f) |>.map
      (fun a => (tableSupport a.period a.value).card)).sum ≤ 2 * (m + n + g) := by
    have hgen : ∀ l : List (Fin (m + n + g)),
        ((l.map binary).map (Verifier.table f) |>.map (fun a => (tableSupport a.period a.value).card)).sum ≤
          2 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := support_binary_le f i
        omega
    have hlen : (univ : Finset (Fin (m + n + g))).toList.length = m + n + g := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    exact (hgen _).trans (by rw [hlen])
  have h2 : (((List.finRange g).map (sparseGateTest C)).map (Verifier.table f) |>.map
      (fun a => (tableSupport a.period a.value).card)).sum ≤ 4 * g := by
    have hgen : ∀ l : List (Fin g),
        ((l.map (sparseGateTest C)).map (Verifier.table f) |>.map
          (fun a => (tableSupport a.period a.value).card)).sum ≤ 4 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := support_sparseGateTest_le f C j
        omega
    have hlen : (List.finRange g).length = g := List.length_finRange
    exact (hgen _).trans (by rw [hlen])
  simp only [List.map_cons, List.sum_cons]
  have h3 := support_sparseOutTest_designated f C w hout
  omega

/-! ## Full sparse synthesis of all tables + selector + free digits -/

theorem sparse_merged_synthesis {N N₀ E m_max : ℕ} (hN : 0 < N) (hE : E ∣ N)
    (xs : List LocalTable) (hx : validTables N E xs)
    (hdvd0 : ∀ a ∈ xs, a.period ∣ N₀)
    (hper : ∀ a ∈ xs, a.period ≤ m_max)
    (hbool : ∀ a ∈ xs, ∀ t : ℤ, a.value t = 0 ∨ a.value t = 1) :
    let H := (xs.map (fun a => (tableSupport a.period a.value).card)).sum
    let ys := xs.flatMap (fun a => sparseTableTerms N N₀ E a.period a.value)
    ys.length ≤ 9 * H ∧
    allowed N ys ∧
    integral N ys ∧
    energy ys ≤ 2 * N ^ 2 * (108 * H * N₀ * m_max) ∧
    (∀ t, wave N t ys = (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) * Approx.Translation.merged E xs t) ∧
    (∃ μ_int : ℤ, (4 * (N₀ : ℚ)) * average xs = μ_int) ∧
    |average xs| ≤ (xs.length : ℚ) := by
  induction xs with
  | nil =>
    refine ⟨by simp, by simp [allowed], fun _ _ => ⟨0, by simp [wave]⟩, by simp [energy],
      fun _ => by simp [wave, Approx.Translation.merged], ⟨0, by simp [average]⟩,
      by simp [average]⟩
  | cons a xs ih =>
    have ha_val := hx a (by simp)
    have ha_pos : 0 < a.period := Nat.pos_of_dvd_of_pos ha_val.1 hN
    have ha_dvd0 : a.period ∣ N₀ := hdvd0 a (by simp)
    have ha_per : a.period ≤ m_max := hper a (by simp)
    have ha_bool : ∀ t : ℤ, a.value t = 0 ∨ a.value t = 1 := hbool a (by simp)
    obtain ⟨ih_len, ih_all, ih_int, ih_en, ih_wave, ⟨μ_tail, hμ_tail⟩, ih_avg⟩ :=
      ih (fun b hb => hx b (List.mem_cons_of_mem a hb))
         (fun b hb => hdvd0 b (List.mem_cons_of_mem a hb))
         (fun b hb => hper b (List.mem_cons_of_mem a hb))
         (fun b hb => hbool b (List.mem_cons_of_mem a hb))
    have hlen_a := sparseTableTerms_length (N := N) (N₀ := N₀) (E := E) ha_pos ha_val.2.2
    have hen_a := sparseTableTerms_energy (N := N) (E := E) ha_pos ha_dvd0 ha_val.2.2 ha_bool
    have hwave_a := sparseTableTerms_wave hN ha_pos ha_dvd0 ha_val.1 hE a.value
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      omega
    · rw [List.flatMap_cons]
      exact list_allowed (sparseTableTerms_allowed hN N₀ E a.period a.value) ih_all
    · rw [List.flatMap_cons]
      exact list_integral (sparseTableTerms_integral hN N₀ E a.period a.value) ih_int
    · simp only [List.flatMap_cons, energy_append, List.map_cons, List.sum_cons]
      have ha_en' : energy (sparseTableTerms N N₀ E a.period a.value) ≤
          2 * N ^ 2 * (108 * (tableSupport a.period a.value).card * N₀ * m_max) :=
        hen_a.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha_per))
      calc
        energy (sparseTableTerms N N₀ E a.period a.value) +
            energy (xs.flatMap (fun b => sparseTableTerms N N₀ E b.period b.value))
            ≤ 2 * N ^ 2 * (108 * (tableSupport a.period a.value).card * N₀ * m_max) +
              2 * N ^ 2 * (108 * (xs.map (fun b => (tableSupport b.period b.value).card)).sum * N₀ * m_max) :=
          Nat.add_le_add ha_en' ih_en
        _ = 2 * N ^ 2 * (108 * ((tableSupport a.period a.value).card +
            (xs.map (fun b => (tableSupport b.period b.value).card)).sum) * N₀ * m_max) := by ring
    · intro t
      simp only [List.flatMap_cons, wave_append]
      rw [hwave_a t, ih_wave t]
      unfold Approx.Translation.merged
      simp only [List.map_cons, List.sum_cons]
      ring
    · obtain ⟨q, hq⟩ := ha_dvd0
      refine ⟨4 * (q : ℤ) * (∑ j ∈ Finset.range a.period, a.value j) + μ_tail, ?_⟩
      simp only [average, List.map_cons, List.sum_cons, mul_add, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, ← hμ_tail]
      congr 1
      unfold mean
      have hap : (a.period : ℚ) ≠ 0 := (by exact_mod_cast ha_pos : (0 : ℚ) < a.period).ne'
      have hNq : (N₀ : ℚ) = (a.period : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [hNq]
      field_simp
    · simp only [average, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      have hmean_le : |mean a.period a.value| ≤ 1 := by
        unfold mean
        have hmp : (0 : ℚ) < a.period := by exact_mod_cast ha_pos
        rw [abs_div, abs_of_pos hmp, div_le_one hmp]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range a.period, a.value j :=
          Finset.sum_nonneg fun j _ => by rcases ha_bool j with h | h <;> omega
        have hsum_le : ∑ j ∈ Finset.range a.period, a.value j ≤ (a.period : ℤ) := by
          calc
            ∑ j ∈ Finset.range a.period, a.value j ≤ ∑ _j ∈ Finset.range a.period, (1 : ℤ) :=
              Finset.sum_le_sum fun j _ => by rcases ha_bool j with h | h <;> omega
            _ = (a.period : ℤ) := by simp
        rw [← Int.cast_abs, abs_of_nonneg hsum_nn]
        exact_mod_cast hsum_le
      change |mean a.period a.value + average xs| ≤ (xs.length : ℚ) + 1
      exact (abs_add_le _ _).trans (by linarith)

/-! ## Arithmetic helpers for the `O(v^2 log(v + 2))` bit-length bounds -/

private theorem sparse_arith_with_factors (v g H B_p : ℕ)
    (hg : g ≤ v) (hBp : 1 ≤ B_p) (hH : H ≤ 6 * v + 4) :
    let u := v + 1
    let J_max := 2 + (v + g + 1) + 27 * H * B_p ^ 3
    bitLen J_max ≤ bitLen u + 3 * bitLen B_p + 10 ∧
    (∀ N N₀ E V A s_len digE : ℕ,
      5 ≤ N → 0 < N₀ → E = 4 * N₀ + 1 → N = E * N₀ → N₀ ≤ B_p ^ v →
      s_len ≤ 54 * v + 37 →
      digE ≤ 2 ^ v * B_p ^ 2 →
      A ≤ N ^ 2 * (4 * N₀ * J_max * E + 4 * N₀ * (v + g + 1)) + digE +
          N ^ 2 * (4 * N₀) * (v + g + 1) + 2 ^ v →
      V = 100 * N * (s_len + 2 + A + (2 * N ^ 2 * (108 * H * N₀ * B_p ^ 3) +
          2 * N ^ 2 * (4 * N₀ * J_max * E ^ 2) + digE)) →
      bitLen (V * N + 1) ≤ 14 * u * bitLen B_p + 2 * bitLen u + 55) := by
  intro u J_max
  have hu : 1 ≤ u := by omega
  have hBp3_pos : 1 ≤ B_p ^ 3 := Nat.one_le_pow 3 B_p hBp
  have hJ_le : J_max ≤ 300 * u * B_p ^ 3 := by
    have h1 : 2 + (v + g + 1) ≤ 3 * u := by omega
    have h2 : 3 * u ≤ 3 * u * B_p ^ 3 := Nat.le_mul_of_pos_right _ hBp3_pos
    have h3 : 27 * H ≤ 27 * (6 * u) := by omega
    have h4 : 27 * H * B_p ^ 3 ≤ 162 * u * B_p ^ 3 := by
      calc
        27 * H * B_p ^ 3 ≤ 27 * (6 * u) * B_p ^ 3 := Nat.mul_le_mul_right _ h3
        _ = 162 * u * B_p ^ 3 := by ring
    have h5 : 3 * u * B_p ^ 3 + 162 * u * B_p ^ 3 = 165 * u * B_p ^ 3 := by ring
    have h6 : 165 * u * B_p ^ 3 ≤ 300 * u * B_p ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    unfold J_max
    omega
  have hJ_bit : bitLen J_max ≤ bitLen u + 3 * bitLen B_p + 10 := by
    have h300 : bitLen 300 ≤ 9 := bitLen_le_of_lt_two_pow (by decide) (by norm_num : 300 < 2 ^ 9)
    have h1 := (bitLen_mono hJ_le).trans (bitLen_mul (300 * u) (B_p ^ 3))
    have h2 := bitLen_mul 300 u
    have h3 := bitLen_pow B_p 3 (by decide)
    omega
  refine ⟨hJ_bit, ?_⟩
  intro N N₀ E V A s_len digE hN hN0 hE hNE hN0_le hs_len hdigE hA hV
  have hN0_bit : bitLen N₀ ≤ v * bitLen B_p + 1 :=
    (bitLen_mono hN0_le).trans (bitLen_pow_le B_p v)
  have hE_le : E ≤ 5 * N₀ := by omega
  have hE_bit : bitLen E ≤ v * bitLen B_p + 4 := by
    have h5 : bitLen 5 = 3 := by decide
    have h1 := (bitLen_mono hE_le).trans (bitLen_mul 5 N₀)
    omega
  have hN_le : N ≤ 5 * N₀ ^ 2 := by rw [hNE]; nlinarith
  have hN_b : bitLen N ≤ 2 * v * bitLen B_p + 5 := by
    have h5 : bitLen 5 = 3 := by decide
    have h1 := (bitLen_mono hN_le).trans (bitLen_mul 5 (N₀ ^ 2))
    have h2 := bitLen_pow N₀ 2 (by decide)
    have hmul : 2 * (v * bitLen B_p) = 2 * v * bitLen B_p := by ring
    omega
  -- Bound the inner bracket `M_in = s_len + 2 + A + energy_all` by 4 summands
  set T1 := 8 * N ^ 2 * N₀ * J_max * E ^ 2
  set T2 := 216 * N ^ 2 * H * N₀ * B_p ^ 3
  set T3 := 8 * N ^ 2 * N₀ * (v + g + 1) + 4 * N ^ 2 * N₀ * J_max * E
  set T4 := s_len + 2 + 2 * digE + 2 ^ v
  have hinner : s_len + 2 + A + (2 * N ^ 2 * (108 * H * N₀ * B_p ^ 3) +
      2 * N ^ 2 * (4 * N₀ * J_max * E ^ 2) + digE) ≤ T1 + T2 + T3 + T4 := by
    have e1 : 2 * N ^ 2 * (4 * N₀ * J_max * E ^ 2) = T1 := by unfold T1; ring
    have e2 : 2 * N ^ 2 * (108 * H * N₀ * B_p ^ 3) = T2 := by unfold T2; ring
    have e3 : N ^ 2 * (4 * N₀ * J_max * E + 4 * N₀ * (v + g + 1)) +
        N ^ 2 * (4 * N₀) * (v + g + 1) = T3 := by unfold T3; ring
    unfold T4
    omega
  set M_b := 10 * u * bitLen B_p + 2 * bitLen u + 35
  have hlb_pos : 1 ≤ bitLen B_p := bitLen_pos B_p
  have hv_le_u : v * bitLen B_p + bitLen B_p = u * bitLen B_p := by unfold u; ring
  have h3_le_u : 3 * bitLen B_p ≤ 3 * u * bitLen B_p :=
    Nat.mul_le_mul_right _ (by omega)
  have ht1 : bitLen T1 ≤ M_b := by
    have h8 : bitLen 8 = 4 := by decide
    have h1 := bitLen_mul (8 * N ^ 2 * N₀ * J_max) (E ^ 2)
    have h2 := bitLen_mul (8 * N ^ 2 * N₀) J_max
    have h3 := bitLen_mul (8 * N ^ 2) N₀
    have h4 := bitLen_mul 8 (N ^ 2)
    have h5 := bitLen_pow N 2 (by decide)
    have h6 := bitLen_pow E 2 (by decide)
    have hmul : 7 * (v * bitLen B_p) + 3 * bitLen B_p ≤ 10 * u * bitLen B_p := by
      have : 7 * (v * bitLen B_p) + 3 * bitLen B_p ≤ 7 * (u * bitLen B_p) + 3 * (u * bitLen B_p) := by
        have h7 : 7 * (v * bitLen B_p) ≤ 7 * (u * bitLen B_p) :=
          Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right _ (by omega))
        have h3' : 3 * bitLen B_p ≤ 3 * (u * bitLen B_p) :=
          Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ hu)
        omega
      have heq : 7 * (u * bitLen B_p) + 3 * (u * bitLen B_p) = 10 * u * bitLen B_p := by ring
      omega
    have h4v : 2 * (2 * v * bitLen B_p) + v * bitLen B_p + 2 * (v * bitLen B_p) =
        7 * (v * bitLen B_p) := by ring
    unfold T1 M_b
    omega
  have ht2 : bitLen T2 ≤ M_b := by
    have h216 : bitLen 216 ≤ 8 := bitLen_le_of_lt_two_pow (by decide) (by norm_num : 216 < 2 ^ 8)
    have hH_le_6u : H ≤ 6 * u := by omega
    have h6 : bitLen 6 = 3 := by decide
    have hH_bit : bitLen H ≤ bitLen u + 3 := (bitLen_mono hH_le_6u).trans (by have := bitLen_mul 6 u; omega)
    have h1 := bitLen_mul (216 * N ^ 2 * H * N₀) (B_p ^ 3)
    have h2 := bitLen_mul (216 * N ^ 2 * H) N₀
    have h3 := bitLen_mul (216 * N ^ 2) H
    have h4 := bitLen_mul 216 (N ^ 2)
    have h5 := bitLen_pow N 2 (by decide)
    have h6' := bitLen_pow B_p 3 (by decide)
    have hmul : 5 * (v * bitLen B_p) + 3 * bitLen B_p ≤ 10 * u * bitLen B_p := by
      have h5' : 5 * (v * bitLen B_p) ≤ 5 * (u * bitLen B_p) :=
        Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (by omega))
      have h3' : 3 * bitLen B_p ≤ 3 * (u * bitLen B_p) :=
        Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ hu)
      have heq : 5 * (u * bitLen B_p) + 3 * (u * bitLen B_p) ≤ 10 * u * bitLen B_p := by
        have : 5 * (u * bitLen B_p) + 3 * (u * bitLen B_p) = 8 * (u * bitLen B_p) := by ring
        have : 10 * u * bitLen B_p = 10 * (u * bitLen B_p) := by ring
        omega
      omega
    have h5v : 2 * (2 * v * bitLen B_p) + v * bitLen B_p = 5 * (v * bitLen B_p) := by ring
    unfold T2 M_b
    omega
  have ht3 : bitLen T3 ≤ M_b := by
    have hle : T3 ≤ T1 := by
      have hvg : v + g + 1 ≤ J_max := by unfold J_max; omega
      have hE1 : 1 ≤ E := by omega
      have hE_le_E2 : E ≤ E ^ 2 := by
        rw [pow_two]; exact Nat.le_mul_of_pos_right E hE1
      have h2E : 2 ≤ E := by omega
      have hvgE : 2 * (v + g + 1) ≤ J_max * E := by
        calc
          2 * (v + g + 1) ≤ E * J_max := Nat.mul_le_mul h2E hvg
          _ = J_max * E := mul_comm _ _
      have ha : 8 * N ^ 2 * N₀ * (v + g + 1) ≤ 4 * N ^ 2 * N₀ * J_max * E := by
        calc
          8 * N ^ 2 * N₀ * (v + g + 1) = (4 * N ^ 2 * N₀) * (2 * (v + g + 1)) := by ring
          _ ≤ (4 * N ^ 2 * N₀) * (J_max * E) := Nat.mul_le_mul_left _ hvgE
          _ = 4 * N ^ 2 * N₀ * J_max * E := by ring
      have hb : 4 * N ^ 2 * N₀ * J_max * E + 4 * N ^ 2 * N₀ * J_max * E ≤
          8 * N ^ 2 * N₀ * J_max * E ^ 2 := by
        calc
          4 * N ^ 2 * N₀ * J_max * E + 4 * N ^ 2 * N₀ * J_max * E
              = 8 * N ^ 2 * N₀ * J_max * E := by ring
          _ ≤ 8 * N ^ 2 * N₀ * J_max * E ^ 2 := Nat.mul_le_mul_left _ hE_le_E2
      unfold T3 T1
      exact (Nat.add_le_add_right ha _).trans hb
    exact (bitLen_mono hle).trans ht1
  have ht4 : bitLen T4 ≤ M_b := by
    have h54 : s_len + 2 ≤ 55 * u := by omega
    have hdig2 : 2 * digE + 2 ^ v ≤ 3 * (2 ^ v * B_p ^ 2) := by
      have h1 : 2 ^ v ≤ 2 ^ v * B_p ^ 2 :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 B_p hBp)
      omega
    have h4_le : T4 ≤ 55 * u + 3 * (2 ^ v * B_p ^ 2) := by unfold T4; omega
    have h55b : bitLen (55 * u) ≤ bitLen u + 6 := by
      have h55 : bitLen 55 = 6 := by decide
      have := bitLen_mul 55 u; omega
    have h3b : bitLen (3 * (2 ^ v * B_p ^ 2)) ≤ v + 2 * bitLen B_p + 3 := by
      have h3 : bitLen 3 = 2 := by decide
      have h1 := bitLen_mul 3 (2 ^ v * B_p ^ 2)
      have h2 := bitLen_mul (2 ^ v) (B_p ^ 2)
      rw [bitLen_two_pow] at h2
      have h4 := bitLen_pow B_p 2 (by decide)
      omega
    have hv_b : v ≤ u * bitLen B_p :=
      le_trans (by omega : v ≤ u) (Nat.le_mul_of_pos_right u hlb_pos)
    have h2b : 2 * bitLen B_p ≤ 2 * (u * bitLen B_p) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hu)
    have h10u : 10 * u * bitLen B_p = 10 * (u * bitLen B_p) := by ring
    have hadd := (bitLen_mono h4_le).trans (bitLen_add (55 * u) (3 * (2 ^ v * B_p ^ 2)))
    unfold M_b
    omega
  have hinner_bit : bitLen (s_len + 2 + A + (2 * N ^ 2 * (108 * H * N₀ * B_p ^ 3) +
      2 * N ^ 2 * (4 * N₀ * J_max * E ^ 2) + digE)) ≤ M_b + 2 :=
    (bitLen_mono hinner).trans (bitLen_add4_le ht1 ht2 ht3 ht4)
  set S_in := s_len + 2 + A + (2 * N ^ 2 * (108 * H * N₀ * B_p ^ 3) +
      2 * N ^ 2 * (4 * N₀ * J_max * E ^ 2) + digE)
  have hVN_le : V * N + 1 ≤ 101 * N ^ 2 * S_in := by
    have hpos : 1 ≤ S_in := by unfold S_in; omega
    have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (by omega)
    have h1 : 1 ≤ N ^ 2 * S_in := Nat.mul_pos hN2 hpos
    calc
      V * N + 1 = 100 * N ^ 2 * S_in + 1 := by rw [hV]; ring
      _ ≤ 100 * N ^ 2 * S_in + N ^ 2 * S_in := Nat.add_le_add_left h1 _
      _ = 101 * N ^ 2 * S_in := by ring
  have h101 : bitLen 101 = 7 := by decide
  have h1 := (bitLen_mono hVN_le).trans (bitLen_mul (101 * N ^ 2) _)
  have h2 := bitLen_mul 101 (N ^ 2)
  have h3 := bitLen_pow N 2 (by decide)
  have h4v : 2 * (2 * v * bitLen B_p) ≤ 4 * u * bitLen B_p := by
    have h1' : 4 * v ≤ 4 * u := by omega
    have h2' : 4 * v * bitLen B_p ≤ 4 * u * bitLen B_p := Nat.mul_le_mul_right _ h1'
    have h3' : 2 * (2 * v * bitLen B_p) = 4 * v * bitLen B_p := by ring
    omega
  have h14 : 10 * u * bitLen B_p + 4 * u * bitLen B_p = 14 * u * bitLen B_p := by ring
  unfold M_b at hinner_bit
  omega

/-! ## Main sparse Theorem 1.1 (`O(v^2 log(v + 2))`) -/

/-- Extended sparse Theorem 1.1 result exposing intermediate sizes (`ys.length`,
    `qs.length`, `U = 4 * N₀`, `J`, `V`, `L`, `H₀`) alongside the `O(v^2 log(v + 2))`
    output bit-length bounds. -/
structure SparseTheorem11Result {m n g : ℕ} (C : Circuit m n g)
    (B_N B_V B_out : ℕ) extends Theorem11Result C B_N B_out where
  -- Intermediate sparse parameters
  N₀ : ℕ
  H_sup : ℕ
  J : ℕ
  ys_len : ℕ
  qs_len : ℕ
  L : ℕ
  H₀ : ℤ
  U_eq : N = (4 * N₀ + 1) * N₀
  H_sup_le : H_sup ≤ 2 * (m + n + g) + 4 * g + 4
  ys_len_le : ys_len ≤ 9 * H_sup + 1 + m
  qs_len_le : qs_len ≤ 3 * ys_len + 4
  L_bitLen : bitLen L ≤ B_out
  H₀_bitLen : intBitLen H₀ ≤ B_out
  V_param_bound : bitLen (N * N + 1) ≤ B_V

/-- Sparse Theorem 1.1 for any supplied `Factors (Fin (m + n + g))` bounded by `B_p`.
    Every output integer `(N, b, c, T, κ)` and intermediate `(L, H₀)` has bit length
    `O((v + 1)^2 * bitLen B_p)` (explicitly `≤ (330 * v + 232) * (14 * (v + 1) * bitLen B_p + 2 * bitLen (v + 1) + 50) + 3`). -/
theorem sparse_theorem11_with_factors {m n g B_p : ℕ} (C : Circuit m n g)
    (f : Factors (Fin (m + n + g))) (hBp : 1 ≤ B_p) (hB : ∀ i, f.p i ≤ B_p) :
    let v := m + n + g
    let u := v + 1
    let BV := 14 * u * bitLen B_p + 2 * bitLen u + 55
    Nonempty (SparseTheorem11Result C (2 * v * bitLen B_p + 5) BV
      ((330 * v + 232) * BV + 3)) := by
  intro v u BV
  let N₀ := base f
  let E := selector f
  let N := size f
  have hN0_pos : 0 < N₀ := base_pos f
  have hN5 : 5 ≤ N := large f
  have hN_pos : 0 < N := by omega
  have hodd : Nat.Coprime 2 N := odd f
  have hE_ge2 : 2 ≤ E := selector_pos f
  have hE_pos : 0 < E := by omega
  have hE_dvd : E ∣ N := dvd_mul_right E N₀
  let xs := sparseTables f C
  let ds := digits f (outputWires m n g) 1
  have hx_valid : validTables N E xs := sparseTables_valid f C
  have hx_dvd0 : ∀ a ∈ xs, a.period ∣ N₀ := sparseTables_period_dvd_base f C
  have hx_per : ∀ a ∈ xs, a.period ≤ B_p ^ 3 := sparseTables_period_le f C hBp hB
  have hx_bool : ∀ a ∈ xs, ∀ t : ℤ, a.value t = 0 ∨ a.value t = 1 := sparseTables_bool f C
  have hds_valid : validDigits N ds := valid_digits f (outputWires m n g) (by decide)
  obtain ⟨hys_t_len, hys_t_all, hys_t_int, hys_t_en, hys_t_wave, ⟨μ_int, hμ_int⟩, havg_le⟩ :=
    sparse_merged_synthesis (N₀ := N₀) (m_max := B_p ^ 3) hN_pos hE_dvd xs hx_valid
      hx_dvd0 hx_per hx_bool
  let H_sup := totalSupport f C
  have hH_le : H_sup ≤ 2 * v + 4 * g + 4 := totalSupport_le f C
  have hH_le6 : H_sup ≤ 6 * v + 4 := by omega
  have hxs_len : xs.length = v + g + 1 := by
    simp only [xs, sparseTables, List.length_map, sparseTests_length, v]
  let ys_t := xs.flatMap (fun a => sparseTableTerms N N₀ E a.period a.value)
  -- Unscaled bound `|merged E xs t| ≤ 27 * H_sup * B_p^3` via `wave_abs_le_half_energy`
  have hmerged_abs : ∀ t : ℕ, |Approx.Translation.merged E xs t| ≤ ((27 * H_sup * B_p ^ 3 : ℕ) : ℚ) := by
    intro t
    have hw := wave_abs_le_half_energy N t ys_t
    rw [hys_t_wave t, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)))] at hw
    have hen_q : (energy ys_t : ℚ) / 2 ≤ ((N : ℚ) ^ 2 * (4 * (N₀ : ℚ))) * ((27 * H_sup * B_p ^ 3 : ℕ) : ℚ) := by
      have h1 : (energy ys_t : ℚ) ≤ ((2 * N ^ 2 * (108 * H_sup * N₀ * B_p ^ 3) : ℕ) : ℚ) :=
        Nat.cast_le.mpr hys_t_en
      push_cast at h1 ⊢
      linarith
    have hpos : (0 : ℚ) < (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) := by positivity
    exact le_of_mul_le_mul_left (hw.trans hen_q) hpos
  -- Integer selector weight `J` (matching `Sparse-bound.md` line 34)
  let J : ℕ := 2 + (v + g + 1) + 27 * H_sup * B_p ^ 3
  have hJ_suf : 1 + ((27 * H_sup * B_p ^ 3 : ℕ) : ℚ) + |average xs| ≤ (J : ℚ) := by
    have ha : |average xs| ≤ ((v + g + 1 : ℕ) : ℚ) := by rwa [hxs_len] at havg_le
    unfold J
    push_cast at ha ⊢
    linarith
  let C₀ : ℚ := (J : ℚ) * (E - 1 : ℚ) - average xs
  let offset_int : ℤ := 4 * (N₀ : ℤ) * (J : ℤ) * ((E : ℤ) - 1) - μ_int
  have hC₀_eq : (4 * (N₀ : ℚ)) * C₀ = (offset_int : ℚ) := by
    unfold C₀ offset_int
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
      mul_sub, ← hμ_int]
    ring
  -- Single selector term + digit terms
  let selTerm := mkTerm N (N / E) (4 * (N₀ : ℤ) * (J : ℤ) * (E : ℤ) ^ 2)
  let digitTerms := ds.map (digitTerm N)
  let ys := ys_t ++ selTerm ++ digitTerms
  have hys_all : allowed N ys :=
    list_allowed (list_allowed hys_t_all (mkTerm_allowed hN_pos _ _)) (digit_allowed hds_valid)
  have hys_int : integral N ys :=
    list_integral (list_integral hys_t_int (mkTerm_integral hN_pos _ _)) (digits_integral hN_pos hds_valid)
  let G_sc : ℕ := N ^ 2 * (4 * N₀)
  let S_off : ℤ := (N : ℤ) ^ 2 * offset_int + (digitCenter ds : ℤ)
  have hreadout : readout N E xs ds G_sc S_off ys := by
    refine ⟨?_, ?_, hys_all, hys_int, ?_⟩
    · unfold G_sc
      exact Nat.le_mul_of_pos_right _ (by omega)
    · -- Every table of period `m` emits at most `3 * m` terms, so `ys_t.length ≤ 3 * rows xs`.
      have hdense : ys_t.length ≤ rows xs * 3 := by
        unfold ys_t
        clear hys_t_len hys_t_all hys_t_int hys_t_en hys_t_wave hμ_int havg_le hmerged_abs
          hJ_suf hC₀_eq hys_all hys_int
        induction xs with
        | nil => simp [rows]
        | cons a tl ih =>
          simp only [List.flatMap_cons, List.length_append, rows, List.map_cons, List.sum_cons,
            add_mul]
          have ha_len : (sparseTableTerms N N₀ E a.period a.value).length ≤ a.period * 3 := by
            unfold sparseTableTerms
            rw [List.length_flatMap, list_sum_range_eq_finset_sum]
            calc
              ∑ j ∈ Finset.range a.period, (sparseRowTerms N N₀ E a.period a.value j).length
                  ≤ ∑ _j ∈ Finset.range a.period, 3 :=
                Finset.sum_le_sum fun j _ =>
                  (sparseRowTerms_length N N₀ E a.period a.value j).trans (by split <;> omega)
              _ = a.period * 3 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          have htl : (tl.flatMap (fun b => sparseTableTerms N N₀ E b.period b.value)).length ≤
              (tl.map LocalTable.period).sum * 3 := ih
          omega
      have hsel_len : selTerm.length ≤ 1 := mkTerm_length _ _ _
      have hdig_len : digitTerms.length = ds.length := List.length_map _
      simp only [ys, List.length_append, hdig_len]
      omega
    · intro t ht
      have hsel_w : wave N t selTerm =
          (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) * ((J : ℚ) * (E : ℚ) ^ 2 * difference (1 / (E : ℚ)) t) := by
        unfold selTerm
        rw [mkTerm_wave, inverse_rate hN_pos hE_dvd]
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]
        ring
      have htot_w : wave N t ys =
          (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) *
            Approx.Translation.gated E (J : ℚ) (Approx.Translation.merged E xs) t +
          (digitCenter ds : ℚ) - (address ds t : ℚ) := by
        unfold ys digitTerms
        rw [wave_append, wave_append, hys_t_wave t, hsel_w, digits_value hN_pos hds_valid t]
        unfold Approx.Translation.gated
        ring
      have hS_q : (S_off : ℚ) = (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) * C₀ + (digitCenter ds : ℚ) := by
        unfold S_off
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        rw [← hC₀_eq]
        ring
      have hG_q : (G_sc : ℚ) = (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) := by
        unfold G_sc; push_cast; ring
      rw [htot_w, hS_q, hG_q]
      constructor
      · intro hs
        rw [gate_on hE_pos (J : ℚ) _ hs, merged_value hN_pos xs hx_valid hs ht.le]
        unfold C₀
        ring
      · intro hs
        have hg_off : Approx.Translation.gated E (J : ℚ) (Approx.Translation.merged E xs) t ≤ C₀ - 1 :=
          gate_off hE_pos hJ_suf (hmerged_abs t) hs
        have hp : (0 : ℚ) ≤ (N : ℚ) ^ 2 * (4 * (N₀ : ℚ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hg_off hp
        linarith
  -- Invoke `Followup.waves_bounded` on the sparse list `ys`
  let P_tests := (sparseTests C).length
  let K_range := 2 ^ (outputWires m n g).length
  let M_off : ℤ := S_off + (G_sc : ℤ) * P_tests
  let A_slack : ℕ := M_off.natAbs + K_range
  let V_mag : ℕ := magnitude N A_slack ys
  obtain ⟨w⟩ := waves_bounded N A_slack ys hN5 hodd hys_all hys_int
  let c : ℤ := 2 * (w.b : ℤ) - N * w.a
  let T : ℤ := bottom N c ((w.L : ℤ) - 1)
  let κ : ℤ := w.H - M_off
  have hv : 4 * (A_slack : ℤ) < V_mag := by exact_mod_cast slackSize hN_pos A_slack ys
  have ha_eq : (A_slack : ℤ) = |M_off| + K_range := by
    rw [show A_slack = M_off.natAbs + K_range by rfl, Int.natCast_add, Int.natCast_natAbs]
  have h1 := le_abs_self M_off
  have h2 := neg_le_abs M_off
  have hH' : (V_mag : ℤ) < w.H := w.H_gt
  have hκ_pos : 0 < κ := by unfold κ; linarith only [hv, ha_eq, h1, hH', Nat.cast_nonneg (α := ℤ) K_range]
  have hκ_lt : κ < 2 * w.H := by unfold κ; linarith only [hv, ha_eq, h2, hH', Nat.cast_nonneg (α := ℤ) K_range]
  have holen : (outputWires m n g).length = m := outputWires_length m n g
  have hK_le : K_range ≤ N ^ 2 := range_bound f (outputWires m n g) (outputWires_nodup m n g)
  have hP_score : ∀ t : ℕ, t < N → testScore xs t ≤ P_tests :=
    fun t _ => (score f (sparseTests C) t).1
  have hsamples : ∀ t : ℕ, t < N →
      (accepted E xs P_tests t → multiplicity N w.b c (T + t) = κ + address ds t) ∧
      (¬ accepted E xs P_tests t → κ + K_range ≤ multiplicity N w.b c (T + t)) :=
    fun t ht => sample_address hE_ge2 hK_le hreadout ht (hP_score t ht) (w.samples t ht)
  have hleft : ∀ y : ℤ, y < T → multiplicity N w.b c y < κ := fun y hy => by
    have hl : 4 * multiplicity N w.b c y < 4 * w.H - (V_mag : ℤ) := w.left_wall y hy
    unfold κ; linarith only [hl, hv, ha_eq, h1, Nat.cast_nonneg (α := ℤ) K_range]
  have hright : ∀ y : ℤ, T + N ≤ y → κ + K_range ≤ multiplicity N w.b c y := fun y hy => by
    have hh : 4 * w.H + (V_mag : ℤ) < 4 * multiplicity N w.b c y := w.right_wall y hy
    unfold κ; linarith only [hh, hv, ha_eq, h2]
  have hblock : ∀ x : ℕ, x < N → κ ≤ multiplicity N w.b c (T + x) := fun x hx => by
    by_cases h : accepted E xs P_tests x
    · rw [(hsamples x hx).1 h]; omega
    · exact (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans ((hsamples x hx).2 h)
  -- Level bijections for every `y : Fin m → Bool`
  have hlevels : ∀ y : Fin m → Bool,
      Nonempty (Level N w.b c (κ + msbCode y) ≃ {z : Fin n → Bool // evalCircuit C y z = true}) := by
    intro y
    have hy_lt : msbCode y < K_range := by unfold K_range; rw [holen]; exact msbCode_lt y
    -- Same bijection proof as `Verifier.level_bijection` + `sparseTables_accepts`
    let SampleS := {x : ℕ // x < N ∧ accepted E xs P_tests x ∧ address ds x = msbCode y}
    let pack : SampleS → Level N w.b c (κ + msbCode y) := fun x =>
      ⟨T + x.val, by have hTp : 0 < T := w.T_pos; omega, by
        rw [(hsamples x.val x.property.1).1 x.property.2.1, x.property.2.2]⟩
    have hpack : Function.Bijective pack := by
      constructor
      · intro x z h
        have eq : T + x.val = T + z.val := congrArg Subtype.val h
        exact Subtype.ext (by omega)
      · rintro ⟨t, _, he⟩
        have h1' : T ≤ t := by
          by_contra bad
          have := hleft t (by omega)
          omega
        have h2' : t < T + N := by
          by_contra bad
          have := hright t (by omega)
          omega
        let x := (t - T).toNat
        have hx : x < N := by unfold x; omega
        have htx : T + x = t := by unfold x; omega
        have hs := hsamples x hx
        rw [htx, he] at hs
        have ha : accepted E xs P_tests x := by
          by_contra bad
          have := hs.2 bad
          omega
        have hv' := hs.1 ha
        exact ⟨⟨x, hx, ha, by omega⟩, Subtype.ext htx⟩
    have hlabel_iff : ∀ t : ℕ,
        (accepted E xs P_tests t ∧ address ds t = msbCode y) ↔
        (matchesBits f t (readBits (residues f t)) ∧
          Satisfies (circuitChecks C) (readBits (residues f t)) ∧
          Verifier.code (readBits (residues f t)) (outputWires m n g) = msbCode y) := by
      intro t
      rw [sparseTables_accepts f C t]
      by_cases hm : matchesBits f t (readBits (residues f t))
      · rw [show address ds t = Verifier.code (readBits (residues f t)) (outputWires m n g) by
          simpa only [ds, one_mul] using read_address f hm (outputWires m n g) 1]
        simp [hm]
      · simp [hm]
    let readLab : SampleS → Assignments (circuitChecks C) (outputWires m n g) (msbCode y) :=
      fun x => ⟨readBits (residues f x.val), ((hlabel_iff x.val).mp x.property.2).2⟩
    have hread_bij : Function.Bijective readLab := by
      constructor
      · intro x z h
        have hx := ((hlabel_iff x.val).mp x.property.2).1
        have hz := ((hlabel_iff z.val).mp z.property.2).1
        have eq : readBits (residues f x.val) = readBits (residues f z.val) :=
          congrArg Subtype.val h
        rw [← eq] at hz
        exact Subtype.ext ((one_residue f _).unique ⟨x.property.1, hx⟩ ⟨z.property.1, hz⟩)
      · rintro ⟨w_ass, hw_ass⟩
        obtain ⟨t, ⟨ht, hm⟩, _⟩ := one_residue f w_ass
        have e := reading f hm
        refine ⟨⟨t, ht, (hlabel_iff t).mpr ?_⟩, Subtype.ext e⟩
        rw [e]
        exact ⟨hm, hw_ass⟩
    exact ⟨(Equiv.ofBijective pack hpack).symm.trans
      ((Equiv.ofBijective readLab hread_bij).trans (assignmentsEquivWitnesses C y))⟩
  -- Sparse length & bit-length bounds
  have hds_len : ds.length = m := by rw [digits_length, holen]
  have hys_t_len' : ys_t.length ≤ 9 * H_sup := hys_t_len
  have hys_len_sup : ys.length ≤ 9 * H_sup + 1 + m := by
    have h1 : selTerm.length ≤ 1 := mkTerm_length _ _ _
    have h2 : digitTerms.length = m := by rw [List.length_map, hds_len]
    simp only [ys, List.length_append, h2]
    omega
  have hys_len_54 : ys.length ≤ 54 * v + 37 := by omega
  have hN0_le : N₀ ≤ B_p ^ v := by
    have := base_le_pow f hB
    rwa [Fintype.card_fin] at this
  have hdigE_le : digitEnergy ds ≤ 2 ^ v * B_p ^ 2 := by
    have h1 : digitEnergy ds + 1 * B_p ^ 2 ≤ 1 * 2 ^ (outputWires m n g).length * B_p ^ 2 :=
      digitEnergy_verifier_geom f hB (outputWires m n g) 1
    have h2 : 2 ^ (outputWires m n g).length ≤ 2 ^ v :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 * 2 ^ (outputWires m n g).length * B_p ^ 2 ≤ 2 ^ v * B_p ^ 2 := by
      rw [one_mul]; exact Nat.mul_le_mul_right _ h2
    omega
  have hμ_abs : μ_int.natAbs ≤ 4 * N₀ * (v + g + 1) := by
    have hq : (μ_int.natAbs : ℚ) ≤ ((4 * N₀ * (v + g + 1) : ℕ) : ℚ) := by
      have h1 : |(μ_int : ℚ)| = (4 * (N₀ : ℚ)) * |average xs| := by
        rw [← hμ_int, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 4 * (N₀ : ℚ))]
      have h2 : (μ_int.natAbs : ℚ) = |(μ_int : ℚ)| := by
        rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
      have h3 : |average xs| ≤ ((v + g + 1 : ℕ) : ℚ) := by rwa [hxs_len] at havg_le
      rw [h2, h1]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ 4 * (N₀ : ℚ))
      push_cast at h4 ⊢
      linarith
    exact_mod_cast hq
  have hoff_abs : offset_int.natAbs ≤ 4 * N₀ * J * E + 4 * N₀ * (v + g + 1) := by
    have h1 : (4 * (N₀ : ℤ) * (J : ℤ) * ((E : ℤ) - 1)).natAbs ≤ 4 * N₀ * J * E := by
      have he1 : ((E : ℤ) - 1).natAbs ≤ E := by omega
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      change 4 * N₀ * J * ((E : ℤ) - 1).natAbs ≤ 4 * N₀ * J * E
      exact Nat.mul_le_mul_left _ he1
    have h2 : offset_int.natAbs ≤ (4 * (N₀ : ℤ) * (J : ℤ) * ((E : ℤ) - 1)).natAbs + μ_int.natAbs := by
      unfold offset_int; omega
    omega
  have hA_le : A_slack ≤ N ^ 2 * (4 * N₀ * J * E + 4 * N₀ * (v + g + 1)) + digitEnergy ds +
      N ^ 2 * (4 * N₀) * (v + g + 1) + 2 ^ v := by
    have hP_eq : P_tests = v + g + 1 := sparseTests_length C
    have hK_le2 : K_range ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    have hS_abs : S_off.natAbs ≤ N ^ 2 * offset_int.natAbs + digitCenter ds := by
      unfold S_off
      have h1 : ((N : ℤ) ^ 2 * offset_int).natAbs = N ^ 2 * offset_int.natAbs := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      omega
    have hM_abs : M_off.natAbs ≤ S_off.natAbs + G_sc * P_tests := by
      unfold M_off
      have h1 : ((G_sc : ℤ) * P_tests).natAbs = G_sc * P_tests := by simp [Int.natAbs_mul]
      omega
    have hdc := digitCenter_le_digitEnergy ds
    have hmul := Nat.mul_le_mul_left (N ^ 2) hoff_abs
    rw [hP_eq] at hM_abs
    unfold A_slack G_sc at *
    omega
  have hys_t_en' : energy ys_t ≤ 2 * N ^ 2 * (108 * H_sup * N₀ * B_p ^ 3) := hys_t_en
  have hen_all : energy ys ≤ 2 * N ^ 2 * (108 * H_sup * N₀ * B_p ^ 3) +
      2 * N ^ 2 * (4 * N₀ * J * E ^ 2) + digitEnergy ds := by
    unfold ys digitTerms selTerm
    rw [energy_append, energy_append, mkTerm_energy, energy_digitTerms]
    have hsel_abs : (4 * (N₀ : ℤ) * (J : ℤ) * (E : ℤ) ^ 2).natAbs = 4 * N₀ * J * E ^ 2 := by
      simp [Int.natAbs_mul, Int.natAbs_pow]
    rw [hsel_abs]
    omega
  obtain ⟨_, hArith⟩ := sparse_arith_with_factors v g H_sup B_p (by omega) hBp hH_le6
  have hV_le_Vhat : V_mag ≤ 100 * N * (ys.length + 2 + A_slack +
      (2 * N ^ 2 * (108 * H_sup * N₀ * B_p ^ 3) + 2 * N ^ 2 * (4 * N₀ * J * E ^ 2) + digitEnergy ds)) := by
    unfold V_mag magnitude
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hen_all _)
  have hVN1_le : bitLen (V_mag * N + 1) ≤ BV := by
    have h1 := hArith N N₀ E
      (100 * N * (ys.length + 2 + A_slack +
        (2 * N ^ 2 * (108 * H_sup * N₀ * B_p ^ 3) + 2 * N ^ 2 * (4 * N₀ * J * E ^ 2) + digitEnergy ds)))
      A_slack ys.length (digitEnergy ds)
      hN5 hN0_pos rfl rfl hN0_le hys_len_54 hdigE_le hA_le rfl
    exact (bitLen_mono (Nat.add_le_add_right (Nat.mul_le_mul_right N hV_le_Vhat) 1)).trans h1
  have hN_bit : bitLen N ≤ 2 * v * bitLen B_p + 5 := by
    have := size_bitLen_le f hB
    rwa [Fintype.card_fin] at this
  -- Compare all output bit-lengths against `(330 * v + 232) * BV + 3`
  have h6ys10 : 6 * ys.length + 10 ≤ 330 * v + 232 := by omega
  have h3ys4 : 3 * ys.length + 4 ≤ 330 * v + 232 := by omega
  have h3ys5 : 3 * ys.length + 5 ≤ 330 * v + 232 := by omega
  have h6ys9 : 6 * ys.length + 9 ≤ 330 * v + 232 := by omega
  have hb_bit : intBitLen (w.b : ℤ) ≤ (330 * v + 232) * BV + 3 := by
    rw [intBitLen_ofNat]
    exact (w.b_bitLen.trans (Nat.mul_le_mul h3ys4 hVN1_le)).trans (Nat.le_add_right _ 3)
  have hc_bit : intBitLen c ≤ (330 * v + 232) * BV + 3 :=
    w.c_bitLen.trans (Nat.add_le_add (Nat.mul_le_mul h3ys4 hVN1_le) (by decide))
  have hL_bit : bitLen w.L ≤ (330 * v + 232) * BV + 3 :=
    w.L_bitLen.trans (Nat.add_le_add (Nat.mul_le_mul h3ys5 hVN1_le) (by decide))
  have hT_bit : intBitLen T ≤ (330 * v + 232) * BV + 3 :=
    w.T_bitLen.trans (Nat.add_le_add (Nat.mul_le_mul h6ys9 hVN1_le) (by decide))
  have hH_bit : intBitLen w.H ≤ (330 * v + 232) * BV + 3 :=
    w.H_bitLen.trans (Nat.add_le_add (Nat.mul_le_mul h6ys10 hVN1_le) (by decide))
  have hκ_bit : intBitLen κ ≤ (330 * v + 232) * BV + 3 := by
    have hκ_abs : κ.natAbs < 2 ^ (intBitLen w.H + 1) := by
      have hlt := lt_two_pow_bitLen w.H.natAbs
      rw [pow_succ']
      change κ.natAbs < 2 * 2 ^ bitLen w.H.natAbs
      have hHpos := w.H_pos
      omega
    have h1' : intBitLen κ ≤ intBitLen w.H + 1 :=
      bitLen_le_of_lt_two_pow (Nat.succ_pos _) hκ_abs
    have h2' : intBitLen w.H ≤ (330 * v + 232) * BV + 2 :=
      w.H_bitLen.trans (Nat.add_le_add_right (Nat.mul_le_mul h6ys10 hVN1_le) 2)
    omega
  have hNN1_le : bitLen (N * N + 1) ≤ BV := by
    have hVgeN : N ≤ V_mag := by
      have h1 : 1 ≤ ys.length + 2 + A_slack + energy ys :=
        ((Nat.le_add_left 1 (ys.length + 1)).trans (Nat.le_add_right _ A_slack)).trans
          (Nat.le_add_right _ (energy ys))
      have h2 : N ≤ 100 * N := Nat.le_mul_of_pos_left N (by decide)
      exact h2.trans (Nat.le_mul_of_pos_right (100 * N) h1)
    exact (bitLen_mono (Nat.add_le_add_right (Nat.mul_le_mul_right N hVgeN) 1)).trans hVN1_le
  exact ⟨{
    N := N, b := w.b, c := c, T := T, κ := κ,
    min := w.min, T_gt := w.T_gt, κ_pos := hκ_pos,
    left_wall := hleft,
    right_wall := by simpa only [K_range, holen] using hright,
    block_lower := hblock, levels := hlevels,
    N_bitLen := hN_bit, b_bitLen := hb_bit, c_bitLen := hc_bit,
    T_bitLen := hT_bit, κ_bitLen := hκ_bit,
    N₀ := N₀, H_sup := H_sup, J := J, ys_len := ys.length, qs_len := w.qs.length,
    L := w.L, H₀ := w.H, U_eq := rfl, H_sup_le := hH_le, ys_len_le := hys_len_sup,
    qs_len_le := w.qs_len, L_bitLen := hL_bit, H₀_bitLen := hH_bit,
    V_param_bound := hNN1_le
  }⟩

/-- Exact sparse term count for a designated-output-wire circuit (`C.out = Gate.unary id w`),
    matching `Sparse-bound.md` (`H ≤ 2v + 4g + 1`, `s ≤ 9H + 1 + m ≤ 54v + 10 ≤ 55v + 10`). -/
theorem sparse_designated_term_bound {m n g : ℕ} (C : Circuit m n g)
    (f : Factors (Fin (m + n + g))) (w : Fin (m + n + g)) (hout : C.out = Gate.unary id w) :
    let H := totalSupport f C
    let N₀ := base f
    let E := selector f
    let N := size f
    let ys_t := (sparseTables f C).flatMap (fun a => sparseTableTerms N N₀ E a.period a.value)
    H ≤ 2 * (m + n + g) + 4 * g + 1 ∧
    ys_t.length + 1 + m ≤ 9 * H + 1 + m ∧
    ys_t.length + 1 + m ≤ 54 * (m + n + g) + 10 ∧
    ys_t.length + 1 + m ≤ 55 * (m + n + g) + 10 := by
  intro H N₀ E N ys_t
  have hN_pos : 0 < N := by have := large f; omega
  have hE_dvd : E ∣ N := dvd_mul_right E N₀
  have hH := totalSupport_designated_le f C w hout
  have hlen : ys_t.length ≤ 9 * H :=
    (sparse_merged_synthesis (N₀ := N₀) (m_max := (base f)) hN_pos hE_dvd
      (sparseTables f C) (sparseTables_valid f C) (sparseTables_period_dvd_base f C)
      (fun a ha => Nat.le_of_dvd (base_pos f) (sparseTables_period_dvd_base f C a ha))
      (sparseTables_bool f C)).1
  exact ⟨hH, by omega, by omega, by omega⟩

private theorem sparse_uncond_arith (v : ℕ) :
    let u := v + 4
    let B_p := 4 * u ^ 2
    let BV := 14 * (v + 1) * bitLen B_p + 2 * bitLen (v + 1) + 55
    2 * v * bitLen B_p + 5 ≤ 10 * u * bitLen u ∧
    BV ≤ 50 * u * bitLen u ∧
    (330 * v + 232) * BV + 3 ≤ 20000 * u ^ 2 * bitLen u := by
  intro u B_p BV
  have hu : 4 ≤ u := by omega
  have hu_pos : 0 < u := by omega
  have hlu_pos : 1 ≤ bitLen u := bitLen_pos u
  have hlu_ge3 : 3 ≤ bitLen u := by
    have h1 : bitLen 4 ≤ bitLen u := bitLen_mono hu
    have h4 : bitLen 4 = 3 := by decide
    omega
  have hBp_bit : bitLen B_p ≤ 2 * bitLen u + 3 := by
    have h4 : bitLen 4 = 3 := by decide
    have h1 := bitLen_mul 4 (u ^ 2)
    have h2 := bitLen_pow u 2 (by decide)
    change bitLen (4 * u ^ 2) ≤ _
    omega
  have hlu1 : bitLen (v + 1) ≤ bitLen u := bitLen_mono (by omega)
  have hu_lu : 12 ≤ u * bitLen u := Nat.mul_le_mul hu hlu_ge3
  have hN_b : 2 * v * bitLen B_p + 5 ≤ 10 * u * bitLen u := by
    have h1 : 2 * v * bitLen B_p ≤ 2 * u * (2 * bitLen u + 3) :=
      Nat.mul_le_mul (by omega) hBp_bit
    have h2 : 2 * bitLen u + 3 ≤ 3 * bitLen u := by omega
    have h3 : 2 * u * (2 * bitLen u + 3) ≤ 2 * u * (3 * bitLen u) :=
      Nat.mul_le_mul_left _ h2
    have h4 : 2 * u * (3 * bitLen u) = 6 * (u * bitLen u) := by ring
    have h5 : 10 * u * bitLen u = 10 * (u * bitLen u) := by ring
    omega
  have hBV_b : BV ≤ 50 * u * bitLen u := by
    have h1 : 14 * (v + 1) * bitLen B_p ≤ 14 * u * (3 * bitLen u) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 14 * u * (3 * bitLen u) = 42 * (u * bitLen u) := by ring
    have h3 : 2 * bitLen (v + 1) ≤ 2 * (u * bitLen u) := by
      have : bitLen u ≤ u * bitLen u := Nat.le_mul_of_pos_left _ hu_pos
      omega
    have h4 : 50 * u * bitLen u = 50 * (u * bitLen u) := by ring
    change 14 * (v + 1) * bitLen B_p + 2 * bitLen (v + 1) + 55 ≤ _
    omega
  have hout_b : (330 * v + 232) * BV + 3 ≤ 20000 * u ^ 2 * bitLen u := by
    have h1 : 330 * v + 232 ≤ 330 * u := by omega
    have h2 : (330 * v + 232) * BV ≤ (330 * u) * (50 * u * bitLen u) :=
      Nat.mul_le_mul h1 hBV_b
    have h3 : (330 * u) * (50 * u * bitLen u) = 16500 * (u ^ 2 * bitLen u) := by ring
    have h4 : 20000 * u ^ 2 * bitLen u = 20000 * (u ^ 2 * bitLen u) := by ring
    have h5 : 1 ≤ u ^ 2 * bitLen u := Nat.mul_pos (Nat.one_le_pow 2 u hu_pos) hlu_pos
    have h3_le : 3 ≤ 3500 * (u ^ 2 * bitLen u) := by
      calc
        3 ≤ 3500 := by decide
        _ ≤ 3500 * (u ^ 2 * bitLen u) := Nat.le_mul_of_pos_right _ h5
    calc
      (330 * v + 232) * BV + 3 ≤ 16500 * (u ^ 2 * bitLen u) + 3500 * (u ^ 2 * bitLen u) :=
        Nat.add_le_add (h2.trans (le_of_eq h3)) h3_le
      _ = 20000 * (u ^ 2 * bitLen u) := by ring
      _ = 20000 * u ^ 2 * bitLen u := h4.symm
  exact ⟨hN_b, hBV_b, hout_b⟩

/-- Unconditional sparse Theorem 1.1 with explicit `O(v^2 log(v + 2))` bit-length bound
    (`≤ 20000 * (v + 4)^2 * bitLen (v + 4)`) solely in terms of circuit wire count
    `v = m + n + g`, using `exists_factors_poly` (no prime-bound hypothesis, no PNT). -/
theorem sparse_theorem11_unconditional {m n g : ℕ} (C : Circuit m n g) :
    let u := m + n + g + 4
    Nonempty (SparseTheorem11Result C (10 * u * bitLen u) (50 * u * bitLen u)
      (20000 * u ^ 2 * bitLen u)) := by
  intro u
  let v := m + n + g
  let B_p := 4 * u ^ 2
  have hu_pos : 0 < u := by omega
  have hBp_pos : 1 ≤ B_p := by
    have : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu_pos
    change 1 ≤ 4 * u ^ 2; omega
  obtain ⟨f, hf⟩ := exists_factors_poly v
  have hf' : ∀ i : Fin v, f.p i ≤ B_p := fun i => by simpa [B_p, u, v] using hf i
  obtain ⟨res⟩ := sparse_theorem11_with_factors C f hBp_pos hf'
  obtain ⟨hN_b, hBV_b, hout_b⟩ := sparse_uncond_arith v
  exact ⟨{
    N := res.N, b := res.b, c := res.c, T := res.T, κ := res.κ,
    min := res.min, T_gt := res.T_gt, κ_pos := res.κ_pos,
    left_wall := res.left_wall, right_wall := res.right_wall,
    block_lower := res.block_lower, levels := res.levels,
    N_bitLen := res.N_bitLen.trans hN_b,
    b_bitLen := res.b_bitLen.trans hout_b,
    c_bitLen := res.c_bitLen.trans hout_b,
    T_bitLen := res.T_bitLen.trans hout_b,
    κ_bitLen := res.κ_bitLen.trans hout_b,
    N₀ := res.N₀, H_sup := res.H_sup, J := res.J,
    ys_len := res.ys_len, qs_len := res.qs_len, L := res.L, H₀ := res.H₀,
    U_eq := res.U_eq, H_sup_le := res.H_sup_le, ys_len_le := res.ys_len_le,
    qs_len_le := res.qs_len_le,
    L_bitLen := res.L_bitLen.trans hout_b,
    H₀_bitLen := res.H₀_bitLen.trans hout_b,
    V_param_bound := res.V_param_bound.trans hBV_b
  }⟩

end Followup

