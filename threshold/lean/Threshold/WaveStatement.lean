import Threshold.LevelStatement
import Lookup.Statement

/-!
# An independently stated construction for consecutive amounts

For a list of (frequency, signed quotient) pairs, the sum of the Bernoulli
differences determines every count in one full block. The other amounts
are all strictly separated. An arbitrary slack input can enlarge the gap.
-/

namespace Threshold
set_option autoImplicit false

abbrev Term := ℕ × ℤ

def energy (xs : List Term) : ℕ := (xs.map (fun p => p.2.natAbs)).sum

def magnitude (N A : ℕ) (xs : List Term) : ℕ :=
  100*N*(xs.length + 2 + A + energy xs)

def wave (N t : ℕ) (xs : List Term) : ℚ :=
  (xs.map (fun p => (p.2 : ℚ) *
    (Lookup.bern (p.1*(((t : ℚ)+1)/N)) - Lookup.bern (p.1*((t : ℚ)/N))))).sum / 2

def allowed (N : ℕ) (xs : List Term) : Prop :=
  ∀ p ∈ xs, p.2 ≠ 0 ∧ N ∣ p.2.natAbs*p.1

def integral (N : ℕ) (xs : List Term) : Prop :=
  ∀ x : ℕ, x < N → ∃ z : ℤ, wave N x xs = (z : ℚ)

def minimal (N b c : ℤ) : Prop :=
  0 < N ∧ N < b ∧ b < c ∧ IsCoprime N b ∧ IsCoprime N c ∧ IsCoprime c b ∧
  ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → b*i+c*j ≠ N ∧ N*i+c*j ≠ b ∧ N*i+b*j ≠ c

def waveStatement : Prop :=
  ∀ (N A : ℕ) (xs : List Term), 5 ≤ N → Nat.Coprime 2 N →
    allowed N xs → integral N xs →
    let V := magnitude N A xs
    ∃ (a b L : ℕ) (H : ℤ),
      let c : ℤ := 2*(b : ℤ)-N*a
      let T : ℤ := bottom N c ((L : ℤ)-1)
      0 < a ∧ Nat.Coprime a b ∧ b % N = N-1 ∧ V*N ≤ b ∧ 2*N*a < b ∧
      N ∣ L ∧ N*b < L ∧ minimal N b c ∧ N < T ∧ (V : ℤ) < H ∧
      (∀ x : ℕ, x < N →
        ((coins N b c (T+x)).card : ℚ) = H-wave N x xs+if x = 0 then 1 else 0) ∧
      (∀ t : ℤ, t < T → 4*multiplicity N b c t < 4*H-V) ∧
      (∀ t : ℤ, T+N ≤ t → 4*H+V < 4*multiplicity N b c t)

end Threshold
