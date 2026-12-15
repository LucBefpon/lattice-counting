import Followup.CircuitBounds
import Followup.OddPrimes

/-!
# Theorem 1.1 for fan-in ≤ 2 Boolean circuits with explicit polynomial bit-length bounds

Defines an acyclic fan-in ≤ 2 Boolean circuit `Circuit m n g` on `m` input bits,
`n` witness bits, and `g` internal gates (total wire size `v = m + n + g`),
translates it to `Verifier.Check (Fin v)` with support size ≤ 3, bridges
MSB-first `[y]` to LSB-first `Verifier.code`, and invokes `verifier_bounded`
(both with arbitrary polynomially bounded `Factors` and unconditionally via
`exists_factors_poly`).
-/

namespace Followup
set_option autoImplicit false
open Verifier Threshold Finset

/-! ## Fan-in ≤ 2 Boolean circuit model -/

/-- A Boolean gate of fan-in at most 2 reading wires `< k`. -/
inductive Gate (k : ℕ) where
  | const (val : Bool)
  | unary (op : Bool → Bool) (in1 : Fin k)
  | binary (op : Bool → Bool → Bool) (in1 in2 : Fin k)

def evalGate {k : ℕ} : Gate k → (Fin k → Bool) → Bool
  | .const val, _ => val
  | .unary op i, w => op (w i)
  | .binary op i j, w => op (w i) (w j)

/-- Acyclic fan-in ≤ 2 Boolean circuit with `m` free input bits, `n` witness bits,
    `g` internal gates (wired in topological order), and a fan-in ≤ 2 output gate. -/
structure Circuit (m n g : ℕ) where
  gates : ∀ j : Fin g, Gate (m + n + j.val)
  out : Gate (m + n + g)

/-- Unique wire assignment induced by input `y` and witness `z`. -/
def wireEvalAux {m n g : ℕ} (C : Circuit m n g)
    (y : Fin m → Bool) (z : Fin n → Bool) : ∀ i : ℕ, i < m + n + g → Bool :=
  fun i hi =>
    if h1 : i < m then
      y ⟨i, h1⟩
    else if h2 : i < m + n then
      z ⟨i - m, by omega⟩
    else
      evalGate (C.gates ⟨i - (m + n), by omega⟩)
        (fun k => wireEvalAux C y z k.val (by omega))
termination_by i => i
decreasing_by
  have hk := k.isLt
  dsimp only at hk
  omega

def wireEval {m n g : ℕ} (C : Circuit m n g)
    (y : Fin m → Bool) (z : Fin n → Bool) (i : Fin (m + n + g)) : Bool :=
  wireEvalAux C y z i.val i.isLt

def evalCircuit {m n g : ℕ} (C : Circuit m n g)
    (y : Fin m → Bool) (z : Fin n → Bool) : Bool :=
  evalGate C.out (wireEval C y z)

theorem wireEval_input {m n g : ℕ} (C : Circuit m n g)
    (y : Fin m → Bool) (z : Fin n → Bool) (i : Fin m) :
    wireEval C y z ⟨i.val, by omega⟩ = y i := by
  unfold wireEval
  rw [wireEvalAux]
  simp [i.isLt]

theorem wireEval_witness {m n g : ℕ} (C : Circuit m n g)
    (y : Fin m → Bool) (z : Fin n → Bool) (j : Fin n) :
    wireEval C y z ⟨m + j.val, by omega⟩ = z j := by
  unfold wireEval
  rw [wireEvalAux]
  have h1 : ¬ (m + j.val < m) := by omega
  have h2 : m + j.val < m + n := by omega
  simp [h1, h2]

theorem wireEval_gate {m n g : ℕ} (C : Circuit m n g)
    (y : Fin m → Bool) (z : Fin n → Bool) (j : Fin g) :
    wireEval C y z ⟨m + n + j.val, by omega⟩ =
      evalGate (C.gates j) (fun k => wireEval C y z ⟨k.val, by omega⟩) := by
  unfold wireEval
  rw [wireEvalAux]
  have h1 : ¬ (m + n + j.val < m) := by omega
  have h2 : ¬ (m + n + j.val < m + n) := by omega
  simp only [h1, ↓reduceDIte, h2]
  have hj : ∀ (j' : Fin g), j' = j →
      evalGate (C.gates j') (fun k => wireEvalAux C y z k.val (by omega)) =
      evalGate (C.gates j) (fun k => wireEvalAux C y z k.val (by omega)) := by
    intro j' heq; subst heq; rfl
  exact hj ⟨m + n + j.val - (m + n), by omega⟩ (Fin.ext (Nat.add_sub_cancel_left (m + n) j.val))

/-! ## MSB-first binary encoding `[y]` and bridge to LSB-first `Verifier.code` -/

/-- Most-significant-bit-first binary value `[y]` of `y : Fin m → Bool`, with `[∅] = 0`. -/
def msbCode : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, y => (y 0).toNat * 2 ^ m + msbCode (fun i : Fin m => y i.succ)

theorem msbCode_zero (y : Fin 0 → Bool) : msbCode y = 0 := rfl

theorem msbCode_succ {m : ℕ} (y : Fin (m + 1) → Bool) :
    msbCode y = (y 0).toNat * 2 ^ m + msbCode (fun i : Fin m => y i.succ) := rfl

theorem msbCode_lt {m : ℕ} (y : Fin m → Bool) : msbCode y < 2 ^ m := by
  induction m with
  | zero => simp [msbCode]
  | succ m ih =>
    rw [msbCode_succ, pow_succ']
    have htail := ih (fun i => y i.succ)
    cases y 0 <;> simp <;> omega

theorem msbCode_injective {m : ℕ} {y₁ y₂ : Fin m → Bool}
    (h : msbCode y₁ = msbCode y₂) : y₁ = y₂ := by
  induction m with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    rw [msbCode_succ, msbCode_succ] at h
    have ht1 := msbCode_lt (fun i : Fin m => y₁ i.succ)
    have ht2 := msbCode_lt (fun i : Fin m => y₂ i.succ)
    have h0 : y₁ 0 = y₂ 0 := by
      cases h1 : y₁ 0 <;> cases h2 : y₂ 0 <;> simp [h1, h2] at h ⊢ <;> omega
    have htail_eq : msbCode (fun i : Fin m => y₁ i.succ) =
        msbCode (fun i : Fin m => y₂ i.succ) := by
      rw [h0] at h; omega
    have htail := ih htail_eq
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

theorem code_append {ι : Type} (v : ι → Bool) (xs ys : List ι) :
    Verifier.code v (xs ++ ys) = Verifier.code v xs + 2 ^ xs.length * Verifier.code v ys := by
  induction xs with
  | nil => simp [Verifier.code]
  | cons x xs ih =>
    simp only [List.cons_append, Verifier.code, List.length_cons, pow_succ', ih]
    ring

theorem code_map {α β : Type} (f : α → β) (v : β → Bool) (xs : List α) :
    Verifier.code v (xs.map f) = Verifier.code (fun a => v (f a)) xs := by
  induction xs with
  | nil => simp [Verifier.code]
  | cons x xs ih => simp [Verifier.code, ih]

/-- Input wires ordered from least significant to most significant for `Verifier.code`,
    so `Verifier.code w (outputWires m n g)` equals MSB-first `msbCode` of the input bits. -/
def outputWires (m n g : ℕ) : List (Fin (m + n + g)) :=
  (List.finRange m).reverse.map (fun i => ⟨i.val, by omega⟩)

theorem outputWires_length (m n g : ℕ) : (outputWires m n g).length = m := by
  simp [outputWires]

theorem outputWires_nodup (m n g : ℕ) : (outputWires m n g).Nodup := by
  unfold outputWires
  refine (List.nodup_reverse.mpr (List.nodup_finRange m)).map ?_
  intro a b hab
  exact Fin.ext (by simpa using congrArg Fin.val hab)

theorem code_finRange_reverse {m : ℕ} (y : Fin m → Bool) :
    Verifier.code y (List.finRange m).reverse = msbCode y := by
  induction m with
  | zero => simp [Verifier.code, msbCode]
  | succ m ih =>
    rw [List.finRange_succ, List.reverse_cons, code_append, List.length_reverse,
      List.length_map, List.length_finRange, ← List.map_reverse, code_map, ih, msbCode_succ]
    simp only [Verifier.code, mul_zero, add_zero]
    ring

theorem code_outputWires {m n g : ℕ} (w : Fin (m + n + g) → Bool) :
    Verifier.code w (outputWires m n g) = msbCode (fun i : Fin m => w ⟨i.val, by omega⟩) := by
  unfold outputWires
  rw [code_map]
  exact code_finRange_reverse _

/-! ## Translation from `Circuit m n g` to bounded-support `Verifier.Check`s -/

def gateInputs {k v : ℕ} (hk : k ≤ v) : Gate k → Finset (Fin v)
  | .const _ => ∅
  | .unary _ i => {⟨i.val, by omega⟩}
  | .binary _ i j => {⟨i.val, by omega⟩, ⟨j.val, by omega⟩}

theorem gateInputs_card_le {k v : ℕ} (hk : k ≤ v) (gt : Gate k) :
    (gateInputs hk gt).card ≤ 2 := by
  cases gt with
  | const _ => simp [gateInputs]
  | unary _ _ => simp [gateInputs]
  | binary _ i j =>
    unfold gateInputs
    exact (Finset.card_insert_le _ _).trans (by simp)

theorem evalGate_congr {k v : ℕ} (hk : k ≤ v) (gt : Gate k) (w₁ w₂ : Fin v → Bool)
    (h : ∀ i ∈ gateInputs hk gt, w₁ i = w₂ i) :
    evalGate gt (fun i => w₁ ⟨i.val, by omega⟩) =
      evalGate gt (fun i => w₂ ⟨i.val, by omega⟩) := by
  cases gt with
  | const _ => rfl
  | unary op i =>
    simp only [evalGate]
    rw [h ⟨i.val, by omega⟩ (by simp [gateInputs])]
  | binary op i j =>
    simp only [evalGate]
    rw [h ⟨i.val, by omega⟩ (by simp [gateInputs]),
      h ⟨j.val, by omega⟩ (by simp [gateInputs])]

def gateCheck {m n g : ℕ} (C : Circuit m n g) (j : Fin g) :
    Verifier.Check (Fin (m + n + g)) where
  scope := insert ⟨m + n + j.val, by omega⟩ (gateInputs (by omega) (C.gates j))
  accept w := w ⟨m + n + j.val, by omega⟩ =
    evalGate (C.gates j) (fun k => w ⟨k.val, by omega⟩)
  depends w₁ w₂ h := by
    have hout : w₁ ⟨m + n + j.val, by omega⟩ = w₂ ⟨m + n + j.val, by omega⟩ :=
      h _ (Finset.mem_insert_self _ _)
    have hin : evalGate (C.gates j) (fun k => w₁ ⟨k.val, by omega⟩) =
        evalGate (C.gates j) (fun k => w₂ ⟨k.val, by omega⟩) :=
      evalGate_congr (by omega) (C.gates j) w₁ w₂
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [hout, hin]

def outCheck {m n g : ℕ} (C : Circuit m n g) :
    Verifier.Check (Fin (m + n + g)) where
  scope := gateInputs le_rfl C.out
  accept w := evalGate C.out w = true
  depends w₁ w₂ h := by
    have hin := evalGate_congr le_rfl C.out w₁ w₂ h
    change (evalGate C.out (fun i => w₁ ⟨i.val, i.isLt⟩) = true) ↔
      (evalGate C.out (fun i => w₂ ⟨i.val, i.isLt⟩) = true)
    rw [hin]

def circuitChecks {m n g : ℕ} (C : Circuit m n g) : List (Verifier.Check (Fin (m + n + g))) :=
  outCheck C :: (List.finRange g).map (gateCheck C)

theorem circuitChecks_length {m n g : ℕ} (C : Circuit m n g) :
    (circuitChecks C).length = g + 1 := by
  simp [circuitChecks]

theorem circuitChecks_scope_le {m n g : ℕ} (C : Circuit m n g) :
    ∀ c ∈ circuitChecks C, c.scope.card ≤ 3 := by
  intro c hc
  simp only [circuitChecks, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨j, _, rfl⟩
  · exact (gateInputs_card_le le_rfl C.out).trans (by decide)
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (gateInputs_card_le (by omega) (C.gates j)) 1)

theorem satisfies_circuitChecks_iff {m n g : ℕ} (C : Circuit m n g)
    (w : Fin (m + n + g) → Bool) :
    Verifier.Satisfies (circuitChecks C) w ↔
      w = wireEval C (fun i => w ⟨i.val, by omega⟩) (fun j => w ⟨m + j.val, by omega⟩) ∧
      evalCircuit C (fun i => w ⟨i.val, by omega⟩) (fun j => w ⟨m + j.val, by omega⟩) = true := by
  let y : Fin m → Bool := fun i => w ⟨i.val, by omega⟩
  let z : Fin n → Bool := fun j => w ⟨m + j.val, by omega⟩
  constructor
  · intro hsat
    have hgate : ∀ j : Fin g, w ⟨m + n + j.val, by omega⟩ =
        evalGate (C.gates j) (fun k => w ⟨k.val, by omega⟩) := fun j =>
      hsat (gateCheck C j) (by simp [circuitChecks])
    have hout : evalGate C.out w = true := hsat (outCheck C) (by simp [circuitChecks])
    have heq_idx : ∀ i : ℕ, ∀ hi : i < m + n + g, w ⟨i, hi⟩ = wireEval C y z ⟨i, hi⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        by_cases h1 : i < m
        · exact (wireEval_input C y z ⟨i, h1⟩).symm
        · by_cases h2 : i < m + n
          · have hsub : m + (i - m) = i := by omega
            have h' := wireEval_witness C y z ⟨i - m, by omega⟩
            simpa only [z, hsub] using h'.symm
          · set j : Fin g := ⟨i - (m + n), by omega⟩
            have hadd : m + n + j.val = i := by simp [j]; omega
            have hwg := wireEval_gate C y z j
            have hg := hgate j
            have hargs : (fun k : Fin (m + n + j.val) => w ⟨k.val, by omega⟩) =
                (fun k : Fin (m + n + j.val) => wireEval C y z ⟨k.val, by omega⟩) := by
              funext k
              exact ih k.val (by omega) (by omega)
            rw [hargs] at hg
            simpa only [hadd] using hg.trans hwg.symm
    have hw : w = wireEval C y z := by
      funext i
      exact heq_idx i.val i.isLt
    refine ⟨hw, ?_⟩
    unfold evalCircuit
    rwa [← hw]
  · rintro ⟨hw, heval⟩ c hc
    simp only [circuitChecks, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨j, _, rfl⟩
    · simp only [outCheck]
      rw [hw]
      exact heval
    · simp only [gateCheck]
      rw [hw]
      exact wireEval_gate C y z j

/-- Bijection between accepting witnesses `{z // evalCircuit C y z = true}` and
    `Verifier.Assignments (circuitChecks C) (outputWires m n g) (msbCode y)`. -/
def assignmentsEquivWitnesses {m n g : ℕ} (C : Circuit m n g) (y : Fin m → Bool) :
    Verifier.Assignments (circuitChecks C) (outputWires m n g) (msbCode y) ≃
      {z : Fin n → Bool // evalCircuit C y z = true} where
  toFun a :=
    let y' : Fin m → Bool := fun i => a.val ⟨i.val, by omega⟩
    let z' : Fin n → Bool := fun j => a.val ⟨m + j.val, by omega⟩
    have hy : y' = y := by
      apply msbCode_injective
      have hc := a.property.2
      rw [code_outputWires] at hc
      exact hc
    have hsat := (satisfies_circuitChecks_iff C a.val).mp a.property.1
    ⟨z', by rw [← hy]; exact hsat.2⟩
  invFun z :=
    ⟨wireEval C y z.val, by
      constructor
      · refine (satisfies_circuitChecks_iff C (wireEval C y z.val)).mpr ?_
        have hy : (fun i : Fin m => wireEval C y z.val ⟨i.val, by omega⟩) = y := by
          funext i; exact wireEval_input C y z.val i
        have hz : (fun j : Fin n => wireEval C y z.val ⟨m + j.val, by omega⟩) = z.val := by
          funext j; exact wireEval_witness C y z.val j
        rw [hy, hz]
        exact ⟨rfl, z.property⟩
      · rw [code_outputWires]
        congr 1
        funext i
        exact wireEval_input C y z.val i⟩
  left_inv a := by
    apply Subtype.ext
    have hsat := (satisfies_circuitChecks_iff C a.val).mp a.property.1
    have hy : (fun i : Fin m => a.val ⟨i.val, by omega⟩) = y := by
      apply msbCode_injective
      have hc := a.property.2
      rw [code_outputWires] at hc
      exact hc
    dsimp only
    exact (congrArg (fun f => wireEval C f (fun j => a.val ⟨m + j.val, by omega⟩)) hy.symm).trans
      hsat.1.symm
  right_inv z := by
    apply Subtype.ext
    funext j
    exact wireEval_witness C y z.val j

/-! ## Theorem 1.1 with explicit polynomial bit-length bounds -/

/-- Full conclusion of Theorem 1.1 paired with explicit polynomial bit-length bounds
    for the actual `Verifier.solution` / `Threshold.waves` witnesses. -/
structure Theorem11Result {m n g : ℕ} (C : Circuit m n g) (B_N B_out : ℕ) where
  N : ℕ
  b : ℤ
  c : ℤ
  T : ℤ
  κ : ℤ
  -- Minimal pairwise coprime triple and strict block separation
  min : minimal N b c
  T_gt : (N : ℤ) < T
  κ_pos : 0 < κ
  left_wall : ∀ t : ℤ, t < T → multiplicity N b c t < κ
  right_wall : ∀ t : ℤ, T + N ≤ t → κ + ↑(2 ^ m : ℕ) ≤ multiplicity N b c t
  block_lower : ∀ x : ℕ, x < N → κ ≤ multiplicity N b c (T + x)
  -- Simultaneous level bijections for every input `y ∈ {0,1}^m` (MSB-first `[y]`)
  levels : ∀ y : Fin m → Bool,
    Nonempty (Level N b c (κ + msbCode y) ≃ {z : Fin n → Bool // evalCircuit C y z = true})
  -- Output bit-length bounds
  N_bitLen : bitLen N ≤ B_N
  b_bitLen : intBitLen b ≤ B_out
  c_bitLen : intBitLen c ≤ B_out
  T_bitLen : intBitLen T ≤ B_out
  κ_bitLen : intBitLen κ ≤ B_out

/-- Theorem 1.1 for any supplied `Factors (Fin (m + n + g))` bounded by `B_p`
    (e.g., the first `v = m + n + g` odd primes with `B_p = O(v log v)`). -/
theorem theorem11_with_factors {m n g B_p : ℕ} (C : Circuit m n g)
    (f : Factors (Fin (m + n + g))) (hBp : 1 ≤ B_p) (hB : ∀ i, f.p i ≤ B_p) :
    let v := m + n + g
    let R := v * B_p + (g + 1) * B_p ^ 3
    let BV := 24 * v * bitLen B_p + 2 * (R * (18 * bitLen B_p + 10) + 1) +
      bitLen (29 * B_p ^ 3 * R + 1) + bitLen (v + g + 1) + bitLen (3 * R + v + 4) + 75
    Nonempty (Theorem11Result C (2 * v * bitLen B_p + 5) ((18 * R + 6 * v + 16) * BV + 3)) := by
  intro v R BV
  obtain ⟨vr⟩ := verifier_bounded f (circuitChecks C) (outputWires m n g)
    (outputWires_nodup m n g) B_p 3 hBp hB (circuitChecks_scope_le C)
  have hcard : Fintype.card (Fin (m + n + g)) = v := Fintype.card_fin v
  have hclen : (circuitChecks C).length = g + 1 := circuitChecks_length C
  have holen : (outputWires m n g).length = m := outputWires_length m n g
  have hmax : max 1 3 = 3 := by decide
  have h63 : 6 * (3 : ℕ) = 18 := by decide
  have hvga : v + (g + 1) = v + g + 1 := by omega
  have hN_b : bitLen (size f) ≤ 2 * v * bitLen B_p + 5 := by
    simpa only [hcard] using vr.N_bitLen
  have hb_b : intBitLen vr.b ≤ (9 * R + 3 * v + 7) * BV := by
    have h := vr.b_bitLen
    dsimp only at h
    rw [hcard, hclen, hmax, h63, hvga] at h
    exact h
  have hc_b : intBitLen vr.c ≤ (9 * R + 3 * v + 7) * BV + 1 := by
    have h := vr.c_bitLen
    dsimp only at h
    rw [hcard, hclen, hmax, h63, hvga] at h
    exact h
  have hT_b : intBitLen vr.T ≤ (18 * R + 6 * v + 15) * BV + 2 := by
    have h := vr.T_bitLen
    dsimp only at h
    rw [hcard, hclen, hmax, h63, hvga] at h
    exact h
  have hk_b : intBitLen vr.k ≤ (18 * R + 6 * v + 16) * BV + 3 := by
    have h := vr.k_bitLen
    dsimp only at h
    rw [hcard, hclen, hmax, h63, hvga] at h
    exact h
  have hle1 : (9 * R + 3 * v + 7) * BV ≤ (18 * R + 6 * v + 16) * BV :=
    Nat.mul_le_mul_right BV (by omega)
  have hle2 : (18 * R + 6 * v + 15) * BV ≤ (18 * R + 6 * v + 16) * BV :=
    Nat.mul_le_mul_right BV (by omega)
  exact ⟨{
    N := size f, b := vr.b, c := vr.c, T := vr.T, κ := vr.k,
    min := vr.min, T_gt := vr.T_gt, κ_pos := vr.k_pos,
    left_wall := vr.left_wall,
    right_wall := by simpa only [holen] using vr.right_wall,
    block_lower := vr.block_lower,
    levels := fun y => by
      obtain ⟨e⟩ := vr.levels (msbCode y) (by rw [holen]; exact msbCode_lt y)
      exact ⟨e.trans (assignmentsEquivWitnesses C y)⟩,
    N_bitLen := hN_b,
    b_bitLen := hb_b.trans (hle1.trans (Nat.le_add_right _ 3)),
    c_bitLen := hc_b.trans (Nat.add_le_add hle1 (by decide)),
    T_bitLen := hT_b.trans (Nat.add_le_add hle2 (by decide)),
    κ_bitLen := hk_b
  }⟩

private theorem unconditional_arith_bounds (v g : ℕ) (hg : g ≤ v) :
    let u := v + 4
    let B_p := 4 * u ^ 2
    let R := v * B_p + (g + 1) * B_p ^ 3
    let BV := 24 * v * bitLen B_p + 2 * (R * (18 * bitLen B_p + 10) + 1) +
      bitLen (29 * B_p ^ 3 * R + 1) + bitLen (v + g + 1) + bitLen (3 * R + v + 4) + 75
    2 * v * bitLen B_p + 5 ≤ 10 * u * bitLen u ∧
    (18 * R + 6 * v + 16) * BV + 3 ≤ 10 ^ 8 * u ^ 14 * bitLen u := by
  intro u B_p R BV
  have hu : 4 ≤ u := by omega
  have hu_pos : 0 < u := by omega
  have hBp_pos : 1 ≤ B_p := by
    have h1 : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu_pos
    change 1 ≤ 4 * u ^ 2; omega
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
  have hN_bound : 2 * v * bitLen B_p + 5 ≤ 10 * u * bitLen u := by
    have hv_le : 2 * v ≤ 2 * u := by omega
    have h1 : 2 * v * bitLen B_p ≤ 2 * u * (2 * bitLen u + 3) :=
      Nat.mul_le_mul hv_le hBp_bit
    have h2 : 2 * bitLen u + 3 ≤ 3 * bitLen u := by omega
    have h3 : 2 * u * (2 * bitLen u + 3) ≤ 2 * u * (3 * bitLen u) :=
      Nat.mul_le_mul_left _ h2
    have h4 : 2 * u * (3 * bitLen u) = 6 * (u * bitLen u) := by ring
    have h5 : 10 * u * bitLen u = 10 * (u * bitLen u) := by ring
    have h6 : 12 ≤ u * bitLen u := Nat.mul_le_mul hu hlu_ge3
    omega
  have hBp3 : B_p ^ 3 = 64 * u ^ 6 := by
    change (4 * u ^ 2) ^ 3 = 64 * u ^ 6
    ring
  have hR_le : R ≤ 128 * u ^ 7 := by
    have hv_le : v ≤ u := by omega
    have hg_le : g + 1 ≤ u := by omega
    have hBp_le_cube : B_p ≤ B_p ^ 3 := by
      have : B_p ^ 3 = B_p * B_p ^ 2 := by ring
      rw [this]
      exact Nat.le_mul_of_pos_right B_p (Nat.one_le_pow 2 B_p hBp_pos)
    have h1 : v * B_p ≤ u * (64 * u ^ 6) := by
      rw [← hBp3]; exact Nat.mul_le_mul hv_le hBp_le_cube
    have h2 : (g + 1) * B_p ^ 3 ≤ u * (64 * u ^ 6) := by
      rw [hBp3]; exact Nat.mul_le_mul_right _ hg_le
    have h3 : u * (64 * u ^ 6) + u * (64 * u ^ 6) = 128 * u ^ 7 := by ring
    change v * B_p + (g + 1) * B_p ^ 3 ≤ 128 * u ^ 7
    exact (Nat.add_le_add h1 h2).trans (le_of_eq h3)
  have hu7_ge : u ≤ u ^ 7 := by
    have : u ^ 1 ≤ u ^ 7 := Nat.pow_le_pow_right hu_pos (by decide)
    simpa using this
  have hu7_pos : 1 ≤ u ^ 7 := Nat.one_le_pow 7 u hu_pos
  have hu13_pos : 1 ≤ u ^ 13 := Nat.one_le_pow 13 u hu_pos
  have hbit1 : bitLen (29 * B_p ^ 3 * R + 1) ≤ 13 * bitLen u + 20 := by
    have hmul : B_p ^ 3 * R ≤ (64 * u ^ 6) * (128 * u ^ 7) := by
      rw [hBp3]; exact Nat.mul_le_mul_left _ hR_le
    have h29 : 29 * (B_p ^ 3 * R) ≤ 29 * ((64 * u ^ 6) * (128 * u ^ 7)) :=
      Nat.mul_le_mul_left 29 hmul
    have hrhs : 29 * ((64 * u ^ 6) * (128 * u ^ 7)) = 237568 * u ^ 13 := by ring
    have h29' : 29 * B_p ^ 3 * R ≤ 237568 * u ^ 13 := by
      rw [mul_assoc]; exact h29.trans (le_of_eq hrhs)
    have hle : 29 * B_p ^ 3 * R + 1 ≤ 237569 * u ^ 13 := by
      calc
        29 * B_p ^ 3 * R + 1 ≤ 237568 * u ^ 13 + u ^ 13 := Nat.add_le_add h29' hu13_pos
        _ = 237569 * u ^ 13 := by ring
    have hc : bitLen 237569 ≤ 18 :=
      bitLen_le_of_lt_two_pow (by decide) (by norm_num : 237569 < 2 ^ 18)
    have h1 := (bitLen_mono hle).trans (bitLen_mul 237569 (u ^ 13))
    have h2 := bitLen_pow u 13 (by decide)
    omega
  have hbit2 : bitLen (v + g + 1) ≤ bitLen u + 2 := by
    have hle : v + g + 1 ≤ 2 * u := by omega
    have h2 : bitLen 2 = 2 := by decide
    have h1 := (bitLen_mono hle).trans (bitLen_mul 2 u)
    omega
  have hbit3 : bitLen (3 * R + v + 4) ≤ 7 * bitLen u + 10 := by
    have hle : 3 * R + v + 4 ≤ 385 * u ^ 7 := by
      have h1 : 3 * R ≤ 3 * (128 * u ^ 7) := Nat.mul_le_mul_left 3 hR_le
      have h2 : v + 4 ≤ u ^ 7 := hu7_ge
      have h3 : 3 * (128 * u ^ 7) + u ^ 7 = 385 * u ^ 7 := by ring
      have h4 : 3 * R + v + 4 = 3 * R + (v + 4) := by omega
      rw [h4]
      exact (Nat.add_le_add h1 h2).trans (le_of_eq h3)
    have hc : bitLen 385 ≤ 9 :=
      bitLen_le_of_lt_two_pow (by decide) (by norm_num : 385 < 2 ^ 9)
    have h1 := (bitLen_mono hle).trans (bitLen_mul 385 (u ^ 7))
    have h2 := bitLen_pow u 7 (by decide)
    omega
  have hu7l_pos : 1 ≤ u ^ 7 * bitLen u := Nat.mul_pos hu7_pos hlu_pos
  have hv_le_u7 : v ≤ u ^ 7 := le_trans (by omega : v ≤ u) hu7_ge
  have hBV_le : BV ≤ 30000 * (u ^ 7 * bitLen u) := by
    have hterm1 : 24 * v * bitLen B_p ≤ 120 * (u ^ 7 * bitLen u) := by
      have h1 : 24 * v * bitLen B_p ≤ 24 * u ^ 7 * (2 * bitLen u + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 24 hv_le_u7) hBp_bit
      have h2 : 2 * bitLen u + 3 ≤ 5 * bitLen u := by omega
      calc
        24 * v * bitLen B_p ≤ 24 * u ^ 7 * (2 * bitLen u + 3) := h1
        _ ≤ 24 * u ^ 7 * (5 * bitLen u) := Nat.mul_le_mul_left _ h2
        _ = 120 * (u ^ 7 * bitLen u) := by ring
    have hterm2 : 2 * (R * (18 * bitLen B_p + 10) + 1) ≤ 25600 * (u ^ 7 * bitLen u) + 2 := by
      have h1 : 18 * bitLen B_p + 10 ≤ 100 * bitLen u := by omega
      have h2 : R * (18 * bitLen B_p + 10) ≤ (128 * u ^ 7) * (100 * bitLen u) :=
        Nat.mul_le_mul hR_le h1
      have h3 : (128 * u ^ 7) * (100 * bitLen u) = 12800 * (u ^ 7 * bitLen u) := by ring
      have h4 : R * (18 * bitLen B_p + 10) ≤ 12800 * (u ^ 7 * bitLen u) := h2.trans (le_of_eq h3)
      omega
    have hbit_sum : bitLen (29 * B_p ^ 3 * R + 1) + bitLen (v + g + 1) +
        bitLen (3 * R + v + 4) + 75 ≤ 200 * (u ^ 7 * bitLen u) := by
      have h1 : bitLen u ≤ u ^ 7 * bitLen u := Nat.le_mul_of_pos_left _ hu7_pos
      omega
    change 24 * v * bitLen B_p + 2 * (R * (18 * bitLen B_p + 10) + 1) +
        bitLen (29 * B_p ^ 3 * R + 1) + bitLen (v + g + 1) + bitLen (3 * R + v + 4) + 75 ≤ _
    omega
  have hfactor : 18 * R + 6 * v + 16 ≤ 2400 * u ^ 7 := by
    have h1 : 18 * R ≤ 18 * (128 * u ^ 7) := Nat.mul_le_mul_left 18 hR_le
    have h2 : 6 * v ≤ 6 * u ^ 7 := Nat.mul_le_mul_left 6 hv_le_u7
    have h3 : 16 ≤ 16 * u ^ 7 := Nat.le_mul_of_pos_right 16 hu7_pos
    have h4 : 18 * (128 * u ^ 7) + 6 * u ^ 7 + 16 * u ^ 7 = 2326 * u ^ 7 := by ring
    have h5 : 2326 * u ^ 7 ≤ 2400 * u ^ 7 := Nat.mul_le_mul_right _ (by decide)
    exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans ((le_of_eq h4).trans h5)
  have hout_bound : (18 * R + 6 * v + 16) * BV + 3 ≤ 10 ^ 8 * u ^ 14 * bitLen u := by
    have hmul : (18 * R + 6 * v + 16) * BV ≤ (2400 * u ^ 7) * (30000 * (u ^ 7 * bitLen u)) :=
      Nat.mul_le_mul hfactor hBV_le
    have heq : (2400 * u ^ 7) * (30000 * (u ^ 7 * bitLen u)) = 72000000 * (u ^ 14 * bitLen u) := by
      ring
    have heq2 : 10 ^ 8 * u ^ 14 * bitLen u = 100000000 * (u ^ 14 * bitLen u) := by ring
    have hu14l : 1 ≤ u ^ 14 * bitLen u := Nat.mul_pos (Nat.one_le_pow 14 u hu_pos) hlu_pos
    have h3 : 3 ≤ 28000000 * (u ^ 14 * bitLen u) := by
      calc
        3 ≤ 28000000 := by norm_num
        _ ≤ 28000000 * (u ^ 14 * bitLen u) := Nat.le_mul_of_pos_right _ hu14l
    calc
      (18 * R + 6 * v + 16) * BV + 3
          ≤ 72000000 * (u ^ 14 * bitLen u) + 28000000 * (u ^ 14 * bitLen u) :=
        Nat.add_le_add (hmul.trans (le_of_eq heq)) h3
      _ = 100000000 * (u ^ 14 * bitLen u) := by ring
      _ = 10 ^ 8 * u ^ 14 * bitLen u := heq2.symm
  exact ⟨hN_bound, hout_bound⟩

/-- Unconditional Theorem 1.1 with explicit closed-form polynomial bit-length bounds
    solely in terms of the circuit wire size `v = m + n + g` (no prime-bound hypothesis).
    Using `exists_factors_poly` (`B_p = 4 * (v + 4)^2`), all output bit-lengths are
    explicitly bounded by `10 ^ 8 * (v + 4) ^ 14 * bitLen (v + 4)`. -/
theorem theorem11_unconditional {m n g : ℕ} (C : Circuit m n g) :
    let u := m + n + g + 4
    Nonempty (Theorem11Result C (10 * u * bitLen u) (10 ^ 8 * u ^ 14 * bitLen u)) := by
  intro u
  let v := m + n + g
  let B_p := 4 * u ^ 2
  have hu_pos : 0 < u := by omega
  have hBp_pos : 1 ≤ B_p := by
    have : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu_pos
    change 1 ≤ 4 * u ^ 2; omega
  obtain ⟨f, hf⟩ := exists_factors_poly v
  have hf' : ∀ i : Fin v, f.p i ≤ B_p := fun i => by simpa [B_p, u, v] using hf i
  obtain ⟨res⟩ := theorem11_with_factors C f hBp_pos hf'
  obtain ⟨hN_bound, hout_bound⟩ := unconditional_arith_bounds v g (by omega)
  exact ⟨{
    N := res.N, b := res.b, c := res.c, T := res.T, κ := res.κ,
    min := res.min, T_gt := res.T_gt, κ_pos := res.κ_pos,
    left_wall := res.left_wall, right_wall := res.right_wall,
    block_lower := res.block_lower, levels := res.levels,
    N_bitLen := res.N_bitLen.trans hN_bound,
    b_bitLen := res.b_bitLen.trans hout_bound,
    c_bitLen := res.c_bitLen.trans hout_bound,
    T_bitLen := res.T_bitLen.trans hout_bound,
    κ_bitLen := res.κ_bitLen.trans hout_bound
  }⟩

end Followup
