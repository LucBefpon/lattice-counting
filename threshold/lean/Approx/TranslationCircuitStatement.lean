import Threshold.WaveStatement
import Lookup.ChainStatement

/-!
# Consecutive multiplicity levels from periodic tests and output digits

The parameters are arbitrary small-period integer score tables and
digit moduli. No Boolean circuit representation is assumed. The output
digit address may use binary place values or any positive weights.
-/

namespace Approx.Translation
set_option autoImplicit false
open Threshold Lookup

structure LocalTable where
  period : ℕ
  value : ℤ → ℤ

def validTables (N E : ℕ) (xs : List LocalTable) : Prop :=
  ∀ a ∈ xs, a.period ∣ N ∧ 3*a.period ≤ E ∧ periodic a.period a.value

def rows (xs : List LocalTable) : ℕ := (xs.map LocalTable.period).sum

def testScore (xs : List LocalTable) (t : ℕ) : ℤ :=
  (xs.map (fun a => a.value t)).sum

structure InputDigit where
  modulus : ℕ
  weight : ℕ

def validDigits (N : ℕ) (ds : List InputDigit) : Prop :=
  ∀ d ∈ ds, d.modulus%2=1 ∧ d.modulus ∣ N ∧ 0 < d.weight

def address (ds : List InputDigit) (t : ℕ) : ℕ :=
  (ds.map (fun d => d.weight*(t%d.modulus))).sum

def accepted (E : ℕ) (xs : List LocalTable) (P t : ℕ) : Prop :=
  E ∣ t+1 ∧ testScore xs t = (P : ℤ)

def circuitStatement : Prop :=
  ∀ (N E P K : ℕ) (xs : List LocalTable) (ds : List InputDigit),
    5 ≤ N → Nat.Coprime 2 N → 2 ≤ E → E ∣ N → K ≤ N^2 →
    validTables N E xs → validDigits N ds →
    (∀ t : ℕ, t < N → testScore xs t ≤ P) →
    ∃ b c T κ : ℤ, minimal N b c ∧ (N : ℤ) < T ∧ 0 < κ ∧
      (∀ t : ℕ, t < N →
        (accepted E xs P t → multiplicity N b c (T+t)=κ+address ds t) ∧
        (¬ accepted E xs P t → κ+K ≤ multiplicity N b c (T+t))) ∧
      (∀ y : ℤ, y < T → multiplicity N b c y < κ) ∧
      (∀ y : ℤ, T+N ≤ y → κ+K ≤ multiplicity N b c y)

end Approx.Translation
