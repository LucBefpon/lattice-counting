import Verifier.Statement
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial bound for `v` odd primes via Erdős's central binomial argument

Proves completely unconditionally (using only modules already in the pinned
dependency closure of `Verifier.Universal`) that for every `v : ℕ` there exists
`f : Verifier.Factors (Fin v)` with `∀ i, f.p i ≤ 4 * (v + 4) ^ 2`.
-/

namespace Followup
set_option autoImplicit false
open Finset

/-- Exponent of a prime (or any `p ≥ 2`) dividing `m > 0`, by well-founded division. -/
def pVal (p m : ℕ) : ℕ :=
  if h : 2 ≤ p ∧ 0 < m ∧ p ∣ m then pVal p (m / p) + 1 else 0
termination_by m
decreasing_by
  exact Nat.div_lt_self h.2.1 (lt_of_lt_of_le (by decide) h.1)

theorem pVal_eq_zero_of_not_dvd {p m : ℕ} (h : ¬ p ∣ m) : pVal p m = 0 := by
  rw [pVal]
  simp [h]

theorem pVal_one (p : ℕ) : pVal p 1 = 0 := by
  rw [pVal]
  split
  next h =>
    have := Nat.le_of_dvd (by decide) h.2.2
    omega
  next => rfl

theorem pVal_mul_prime {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) :
    pVal p (p * m) = pVal p m + 1 := by
  rw [pVal]
  have hpos : 0 < p * m := Nat.mul_pos (by omega) hm
  have hdvd : p ∣ p * m := dvd_mul_right p m
  rw [dite_eq_left ⟨hp, hpos, hdvd⟩, Nat.mul_div_cancel_left m (by omega)]

theorem pow_pVal_dvd {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) :
    p ^ pVal p m ∣ m := by
  rw [pVal]
  split
  next h =>
    have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm h.2.2) (by omega)
    have ih := pow_pVal_dvd hp hpos
    rw [pow_succ']
    calc
      p * p ^ pVal p (m / p) ∣ p * (m / p) := Nat.mul_dvd_mul_left p ih
      _ = m := Nat.mul_div_cancel' h.2.2
  next =>
    simp
termination_by m
decreasing_by
  exact Nat.div_lt_self hm (lt_of_lt_of_le (by decide) hp)

theorem not_dvd_div_pow_pVal {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) :
    ¬ p ∣ (m / p ^ pVal p m) := by
  rw [pVal]
  split
  next h =>
    have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm h.2.2) (by omega)
    have ih := not_dvd_div_pow_pVal hp hpos
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih
  next h =>
    simp only [pow_zero, Nat.div_one]
    intro hd
    exact h ⟨hp, hm, hd⟩
termination_by m
decreasing_by
  exact Nat.div_lt_self hm (lt_of_lt_of_le (by decide) hp)

theorem pow_dvd_iff_le_pVal {p m k : ℕ} (hp : p.Prime) (hm : 0 < m) :
    p ^ k ∣ m ↔ k ≤ pVal p m := by
  constructor
  · intro hd
    by_contra hk
    push Not at hk
    have hpow : p ^ pVal p m * p ∣ p ^ k := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow p hk
    have hmp : p ^ pVal p m * p ∣ m := hpow.trans hd
    obtain ⟨q, hq⟩ := hmp
    have hq' : m / p ^ pVal p m = p * q := by
      have hppos : 0 < p ^ pVal p m := pow_pos hp.pos _
      calc
        m / p ^ pVal p m = (p ^ pVal p m * (p * q)) / p ^ pVal p m := by
          rw [← mul_assoc, ← hq]
        _ = p * q := Nat.mul_div_cancel_left (p * q) hppos
    exact not_dvd_div_pow_pVal hp.two_le hm ⟨q, hq'⟩
  · intro hk
    exact (Nat.pow_dvd_pow p hk).trans (pow_pVal_dvd hp.two_le hm)

theorem pVal_mul {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    pVal p (a * b) = pVal p a + pVal p b := by
  have hd1 : p ^ pVal p a ∣ a := pow_pVal_dvd hp.two_le ha
  have hd2 : p ^ pVal p b ∣ b := pow_pVal_dvd hp.two_le hb
  set qa := a / p ^ pVal p a
  set qb := b / p ^ pVal p b
  have hqa : p ^ pVal p a * qa = a := Nat.mul_div_cancel' hd1
  have hqb : p ^ pVal p b * qb = b := Nat.mul_div_cancel' hd2
  have hna : ¬ p ∣ qa := not_dvd_div_pow_pVal hp.two_le ha
  have hnb : ¬ p ∣ qb := not_dvd_div_pow_pVal hp.two_le hb
  have hnab : ¬ p ∣ qa * qb := fun h => (hp.dvd_mul.mp h).elim hna hnb
  have hqab_pos : 0 < qa * qb := by
    have h1 : 0 < qa := Nat.div_pos (Nat.le_of_dvd ha hd1) (pow_pos hp.pos _)
    have h2 : 0 < qb := Nat.div_pos (Nat.le_of_dvd hb hd2) (pow_pos hp.pos _)
    exact Nat.mul_pos h1 h2
  have hab : a * b = p ^ (pVal p a + pVal p b) * (qa * qb) := by
    calc
      a * b = (p ^ pVal p a * qa) * (p ^ pVal p b * qb) := by rw [hqa, hqb]
      _ = p ^ (pVal p a + pVal p b) * (qa * qb) := by rw [pow_add]; ring
  rw [hab]
  clear hqa hqb hab hd1 hd2 hna hnb ha hb
  generalize pVal p a + pVal p b = s
  induction s with
  | zero =>
    rw [pow_zero, one_mul]
    exact pVal_eq_zero_of_not_dvd hnab
  | succ s ih =>
    rw [pow_succ', mul_assoc, pVal_mul_prime hp.two_le (Nat.mul_pos (pow_pos hp.pos _) hqab_pos), ih]

theorem div_succ_eq {d m : ℕ} (hd : 0 < d) :
    (m + 1) / d = m / d + if d ∣ m + 1 then 1 else 0 := by
  have h1 := Nat.div_add_mod m d
  have h2 : m % d < d := Nat.mod_lt m hd
  by_cases hdiv : d ∣ m + 1
  · rw [ite_eq_left hdiv]
    obtain ⟨q, hq⟩ := hdiv
    have : m % d = d - 1 := by
      have : d * (m / d) + (m % d + 1) = d * q := by omega
      have hdiv' : d ∣ m % d + 1 := by
        use q - m / d
        have : m / d ≤ q := by
          by_contra hlt
          push Not at hlt
          have : d * q + d ≤ d * (m / d) := by
            have := Nat.mul_le_mul_left d hlt
            omega
          omega
        rw [Nat.mul_sub_left_distrib]
        omega
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv'
      omega
    have hmq : m + 1 = d * (m / d + 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [hmq, Nat.mul_div_cancel_left _ hd]
  · rw [ite_eq_right hdiv, add_zero]
    have hlt : m % d + 1 < d := by
      by_contra hge
      have heq : m % d + 1 = d := by omega
      apply hdiv
      exact ⟨m / d + 1, by rw [Nat.mul_add, mul_one]; omega⟩
    have hm1 : m + 1 = d * (m / d) + (m % d + 1) := by omega
    conv_lhs => rw [hm1]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]

/-- Legendre's formula for `pVal p m!`. -/
theorem pVal_factorial {p m L : ℕ} (hp : p.Prime) (hL : m < p ^ (L + 1)) :
    pVal p m.factorial = ∑ j ∈ range L, m / p ^ (j + 1) := by
  induction m with
  | zero =>
    simp [Nat.factorial, pVal_one]
  | succ m ih =>
    have hm_lt : m < p ^ (L + 1) := lt_of_le_of_lt (Nat.le_succ m) hL
    have ih' := ih hm_lt
    rw [Nat.factorial_succ, pVal_mul hp (Nat.succ_pos m) (Nat.factorial_pos m), ih']
    have hstep : ∑ j ∈ range L, (m + 1) / p ^ (j + 1) =
        (∑ j ∈ range L, m / p ^ (j + 1)) +
        ∑ j ∈ range L, (if p ^ (j + 1) ∣ m + 1 then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      exact div_succ_eq (pow_pos hp.pos _)
    rw [hstep, add_comm]
    congr 1
    have hval_le : pVal p (m + 1) ≤ L := by
      by_contra hgt
      push Not at hgt
      have hd : p ^ (L + 1) ∣ m + 1 := (pow_dvd_iff_le_pVal hp (by omega)).mpr hgt
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    have hfilt : ∑ j ∈ range L, (if p ^ (j + 1) ∣ m + 1 then 1 else 0) =
        ((range L).filter (fun j => j < pVal p (m + 1))).card := by
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hj, hd⟩
        have := (pow_dvd_iff_le_pVal hp (by omega)).mp hd
        exact ⟨hj, by omega⟩
      · rintro ⟨hj, hlt⟩
        exact ⟨hj, (pow_dvd_iff_le_pVal hp (by omega)).mpr (by omega)⟩
    rw [hfilt]
    have hsub : (range L).filter (fun j => j < pVal p (m + 1)) = range (pVal p (m + 1)) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hsub, card_range]

theorem two_mul_div_le (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d ∧ (2 * n) / d ≤ 2 * (n / d) + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 := Nat.div_add_mod n d
    have h2 : n % d < d := Nat.mod_lt n hd
    have h3 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
      have : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
      omega
    rw [h3, Nat.mul_add_div hd]
    have h4 : (2 * (n % d)) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ h4) _⟩

/-- Kummer / Erdős prime-power bound on the central binomial coefficient:
    if `p` is prime and `p^k ∣ C(2n, n)`, then `p^k ≤ 2n`. -/
theorem prime_pow_dvd_central_choose_le {p n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ^ k ∣ (2 * n).choose n) : p ^ k ≤ 2 * n := by
  have h2n_pos : 0 < 2 * n := by omega
  have hchoose_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have hkle : k ≤ pVal p ((2 * n).choose n) := (pow_dvd_iff_le_pVal hp hchoose_pos).mp hd
  have hle_pow : p ^ k ≤ p ^ pVal p ((2 * n).choose n) := Nat.pow_le_pow_right hp.pos hkle
  suffices hmain : p ^ pVal p ((2 * n).choose n) ≤ 2 * n from hle_pow.trans hmain
  -- Pick `L = 2 * n` so `2 * n < p ^ (L + 1)`
  have hlt_pow : ∀ m, m < p ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      have h2 := hp.two_le
      have hpos : 0 < p ^ m := pow_pos hp.pos m
      nlinarith
  have hL : 2 * n < p ^ (2 * n + 1) := (hlt_pow (2 * n)).trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))
  have hLn : n < p ^ (2 * n + 1) := lt_of_lt_of_le (by omega) hL.le
  have hfac := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hfac
  have hv_eq : pVal p ((2 * n).choose n) + (pVal p n.factorial + pVal p n.factorial) =
      pVal p (2 * n).factorial := by
    have h1 := pVal_mul hp (Nat.mul_pos hchoose_pos (Nat.factorial_pos n)) (Nat.factorial_pos n)
    have h2 := pVal_mul hp hchoose_pos (Nat.factorial_pos n)
    rw [hfac] at h1
    omega
  rw [pVal_factorial hp hL, pVal_factorial hp hLn] at hv_eq
  -- Define `r = max exponent with p^r ≤ 2*n`, i.e., `card` of `{j ∈ range (2*n) | p^(j+1) ≤ 2*n}`
  set active := (range (2 * n)).filter (fun j => p ^ (j + 1) ≤ 2 * n)
  have hval_le_card : pVal p ((2 * n).choose n) ≤ active.card := by
    have hsum : ∑ j ∈ range (2 * n), (2 * n) / p ^ (j + 1) ≤
        (∑ j ∈ range (2 * n), (n / p ^ (j + 1) + n / p ^ (j + 1))) + active.card := by
      have hact : active.card = ∑ j ∈ range (2 * n), (if p ^ (j + 1) ≤ 2 * n then 1 else 0) := by
        rw [sum_boole, Nat.cast_id]
      rw [hact, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases hle : p ^ (j + 1) ≤ 2 * n
      · rw [ite_eq_left hle]
        have := (two_mul_div_le n (p ^ (j + 1))).2
        omega
      · rw [ite_eq_right hle, add_zero, Nat.div_eq_of_lt (by omega : 2 * n < p ^ (j + 1))]
        exact Nat.zero_le _
    rw [sum_add_distrib] at hsum
    omega
  -- Now show `p ^ active.card ≤ 2 * n`
  have hpow_card : p ^ active.card ≤ 2 * n := by
    rcases Nat.eq_zero_or_pos active.card with h0 | hpos
    · rw [h0, pow_zero]; omega
    · have hcard_le : active.card ≤ 2 * n := by
        calc
          active.card ≤ (range (2 * n)).card := Finset.card_filter_le _ _
          _ = 2 * n := card_range (2 * n)
      have hmem : active.card - 1 ∈ active := by
        by_contra hnot
        have hsub : active ⊆ range (active.card - 1) := by
          intro j hj
          rw [mem_range]
          by_contra hge
          push Not at hge
          apply hnot
          have hj' := mem_filter.mp hj
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          exact (Nat.pow_le_pow_right hp.pos (by omega : active.card - 1 + 1 ≤ j + 1)).trans hj'.2
        have hcard := Finset.card_le_card hsub
        rw [card_range] at hcard
        omega
      have hle := (mem_filter.mp hmem).2
      rwa [Nat.sub_add_cancel hpos] at hle
  exact (Nat.pow_le_pow_right hp.pos hval_le_card).trans hpow_card

theorem prime_dvd_factorial_le {p m : ℕ} (hp : p.Prime) (hd : p ∣ m.factorial) : p ≤ m := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero] at hd
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  | succ m ih =>
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (ih h2).trans (Nat.le_succ m)

/-- Product bound: if every prime divisor of `M > 0` lies in `P` and every prime power
    dividing `M` is at most `B`, then `M ≤ B ^ P.card`. -/
theorem le_pow_card_of_prime_pow_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ) :
    ∀ M : ℕ, 0 < M →
      (∀ q : ℕ, q.Prime → q ∣ M → q ∈ P) →
      (∀ p ∈ P, ∀ k : ℕ, p ^ k ∣ M → p ^ k ≤ B) →
      M ≤ B ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro M hM hall _
    by_cases h1 : M = 1
    · subst h1; simp
    · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
      exact absurd (hall q hq hqd) (notMem_empty q)
  | @insert p s hps ih =>
    intro M hM hall hpow
    have hp : p.Prime := hP p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    set k := pVal p M
    have hpk : p ^ k ∣ M := pow_pVal_dvd hp.two_le hM
    set M' := M / p ^ k
    have hM_eq : p ^ k * M' = M := Nat.mul_div_cancel' hpk
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM hpk) (pow_pos hp.pos k)
    have hM'_dvd : M' ∣ M := ⟨p ^ k, by rw [mul_comm, hM_eq]⟩
    have hnd : ¬ p ∣ M' := not_dvd_div_pow_pVal hp.two_le hM
    have hpk_le : p ^ k ≤ B := hpow p (mem_insert_self p s) k hpk
    have hM'_le : M' ≤ B ^ s.card := by
      refine ih hs M' hM'_pos ?_ ?_
      · intro q hq hqd
        have hmem := hall q hq (hqd.trans hM'_dvd)
        rcases mem_insert.mp hmem with rfl | hqs
        · exact absurd hqd hnd
        · exact hqs
      · intro q hq j hjd
        exact hpow q (mem_insert_of_mem hq) j (hjd.trans hM'_dvd)
    rw [card_insert_of_notMem hps, pow_succ', ← hM_eq]
    exact Nat.mul_le_mul hpk_le hM'_le

/-- Every entry in row `2n` of Pascal's triangle is at most the central entry `C(2n, n)`. -/
theorem choose_le_central (n k : ℕ) : (2 * n).choose k ≤ (2 * n).choose n := by
  have hmono : ∀ a b, a ≤ b → b ≤ n → (2 * n).choose a ≤ (2 * n).choose b := by
    intro a b hab hbn
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have ih' := ih (by omega) (by omega)
        refine ih'.trans ?_
        have hstep : (2 * n).choose (b + 1) * (b + 1) = (2 * n).choose b * (2 * n - b) :=
          Nat.choose_succ_right_eq (2 * n) b
        have hle : b + 1 ≤ 2 * n - b := by omega
        have hmul : (2 * n).choose b * (b + 1) ≤ (2 * n).choose (b + 1) * (b + 1) := by
          rw [hstep]
          exact Nat.mul_le_mul_left _ hle
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos b)
  by_cases hk : k ≤ n
  · exact hmono k n hk le_rfl
  · by_cases hk2 : k ≤ 2 * n
    · rw [← Nat.choose_symm hk2]
      exact hmono (2 * n - k) n (by omega) le_rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

theorem sum_range_choose_local (n : ℕ) : (∑ k ∈ range (n + 1), n.choose k) = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', Nat.choose_zero_right]
    have hstep : ∑ k ∈ range (n + 1), (n + 1).choose (k + 1) =
        (∑ k ∈ range (n + 1), n.choose k) + ∑ k ∈ range (n + 1), n.choose (k + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => Nat.choose_succ_succ n k
    have hshift : (∑ k ∈ range (n + 1), n.choose (k + 1)) + 1 = ∑ k ∈ range (n + 1), n.choose k := by
      have h1 := sum_range_succ' (fun k => n.choose k) n
      have h2 := sum_range_succ (fun k => n.choose (k + 1)) n
      rw [Nat.choose_zero_right] at h1
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), add_zero] at h2
      omega
    rw [hstep, pow_succ']
    omega

theorem central_choose_lower (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
  have hsum : (∑ k ∈ range (2 * n + 1), (2 * n).choose k) = 2 ^ (2 * n) :=
    sum_range_choose_local (2 * n)
  have h4 : 4 ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4, ← hsum]
  calc
    ∑ k ∈ range (2 * n + 1), (2 * n).choose k
        ≤ ∑ _k ∈ range (2 * n + 1), (2 * n).choose n :=
      sum_le_sum fun k _ => choose_le_central n k
    _ = (2 * n + 1) * (2 * n).choose n := by
      rw [sum_const, card_range, smul_eq_mul]

theorem lt_two_pow_self (t : ℕ) : t < 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ']
    omega

/-- At least `v` odd primes lie in `[3, 4 * (v + 4)^2]`. -/
theorem odd_primes_card_ge (v : ℕ) :
    v ≤ ((Finset.Icc 3 (4 * (v + 4) ^ 2)).filter Nat.Prime).card := by
  set t := v + 4
  set n := 2 * t ^ 2
  have ht : 4 ≤ t := by omega
  have hn : 0 < n := by positivity
  have h2n : 2 * n = 4 * t ^ 2 := by unfold n; ring
  set P := (Finset.Icc 2 (2 * n)).filter Nat.Prime
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hM_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have hM_bound : (2 * n).choose n ≤ (2 * n) ^ P.card := by
    refine le_pow_card_of_prime_pow_bound P hP_prime (2 * n) ((2 * n).choose n) hM_pos ?_ ?_
    · intro q hq hqd
      have hfac := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hqfac : q ∣ (2 * n).factorial := by
        rw [← hfac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqd _) _
      have hqle := prime_dvd_factorial_le hq hqfac
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le, hqle⟩, hq⟩
    · intro p hp k hpk
      exact prime_pow_dvd_central_choose_le (hP_prime p hp) hn hpk
  have h4n : 4 ^ n ≤ (2 * n + 1) ^ (P.card + 1) := by
    calc
      4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := central_choose_lower n
      _ ≤ (2 * n + 1) * (2 * n) ^ P.card := Nat.mul_le_mul_left _ hM_bound
      _ ≤ (2 * n + 1) * (2 * n + 1) ^ P.card :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (2 * n + 1) ^ (P.card + 1) := by rw [pow_succ']
  have hP_ge : v + 1 ≤ P.card := by
    by_contra hlt
    push Not at hlt
    have h1 : 4 ^ n ≤ (2 * n + 1) ^ (v + 1) :=
      h4n.trans (Nat.pow_le_pow_right (by omega) hlt)
    have hbase : 2 * n + 1 ≤ t ^ 4 := by
      have htsq : 16 ≤ t ^ 2 := by nlinarith
      have : 4 * t ^ 2 + 1 ≤ t ^ 2 * t ^ 2 := by nlinarith
      rw [h2n]
      calc
        4 * t ^ 2 + 1 ≤ t ^ 2 * t ^ 2 := this
        _ = t ^ 4 := by ring
    have h2 : (2 * n + 1) ^ (v + 1) ≤ t ^ (4 * (v + 1)) := by
      calc
        (2 * n + 1) ^ (v + 1) ≤ (t ^ 4) ^ (v + 1) := Nat.pow_le_pow_left hbase _
        _ = t ^ (4 * (v + 1)) := by rw [← pow_mul]
    have h3 : t ^ (4 * (v + 1)) ≤ t ^ (4 * t) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : t ^ (4 * t) < (2 ^ t) ^ (4 * t) :=
      Nat.pow_lt_pow_left (lt_two_pow_self t) (by omega)
    have h5 : (2 ^ t) ^ (4 * t) = 4 ^ n := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      congr 1
      unfold n
      ring
    omega
  have h2mem : 2 ∈ P :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have hsub : P.erase 2 = (Finset.Icc 3 (4 * (v + 4) ^ 2)).filter Nat.Prime := by
    ext p
    simp only [mem_erase, P, mem_filter, mem_Icc, h2n]
    constructor
    · rintro ⟨hne, ⟨⟨hlo, hhi⟩, hp⟩⟩
      exact ⟨⟨by omega, hhi⟩, hp⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨by omega, ⟨⟨by omega, hhi⟩, hp⟩⟩
  rw [← hsub, card_erase_of_mem h2mem]
  omega

/-- Unconditional existence of `v` odd pairwise-coprime factors bounded by `4 * (v + 4)^2`. -/
theorem exists_factors_poly (v : ℕ) :
    ∃ f : Verifier.Factors (Fin v), ∀ i : Fin v, f.p i ≤ 4 * (v + 4) ^ 2 := by
  classical
  set S := (Finset.Icc 3 (4 * (v + 4) ^ 2)).filter Nat.Prime
  have hcard : v ≤ S.toList.length := by
    rw [Finset.length_toList]
    exact odd_primes_card_ge v
  have hnd : S.toList.Nodup := Finset.nodup_toList S
  let pFn : Fin v → ℕ := fun i => S.toList.get ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩
  have hmem : ∀ i : Fin v, pFn i ∈ S := fun i =>
    Finset.mem_toList.mp (List.get_mem _ _)
  have hprime : ∀ i : Fin v, (pFn i).Prime := fun i => (mem_filter.mp (hmem i)).2
  have hbounds : ∀ i : Fin v, 3 ≤ pFn i ∧ pFn i ≤ 4 * (v + 4) ^ 2 := fun i =>
    mem_Icc.mp (mem_filter.mp (hmem i)).1
  refine ⟨⟨pFn, ?_, ?_, ?_⟩, fun i => (hbounds i).2⟩
  · intro i; have := (hbounds i).1; omega
  · intro i
    have h3 := (hbounds i).1
    exact ((hprime i).mod_two_eq_one_iff_ne_two).mpr (by omega)
  · intro i j hij
    have hne : pFn i ≠ pFn j := by
      intro heq
      have hinj := (List.nodup_iff_injective_get.mp hnd) heq
      exact hij (Fin.ext (by simpa using congrArg Fin.val hinj))
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr hne

end Followup
