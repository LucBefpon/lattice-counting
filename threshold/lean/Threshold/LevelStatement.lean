import Threshold.Statement

/-!
# Multiplicity levels of an actual three-generator restricted partition function

The first specification turns a band containing one block into strict
bounds for the entire past and future. The second identifies all amounts
attaining the block minimum and counts the cumulative level set. The
hypotheses concern the N individual samples in the distinguished block.
-/

namespace Threshold
set_option autoImplicit false
open Finset

def multiplicity (N b c t : ℤ) : ℤ := (coins N b c t).card

def separatedStatement : Prop :=
  ∀ {N b c T lo hi : ℤ} {D : ℕ},
    0 < N → 0 < b → 0 < c → IsCoprime c b →
    (D : ℤ)*b*c ≤ T → hi ≤ lo + D →
    (∀ x : ℤ, 0 ≤ x → x < N →
      lo ≤ multiplicity N b c (T+x) ∧ multiplicity N b c (T+x) < hi) →
    (∀ t : ℤ, t < T → multiplicity N b c t < lo) ∧
    (∀ t : ℤ, T+N ≤ t → hi ≤ multiplicity N b c t)

def levelStatement : Prop :=
  ∀ {N b c T k : ℤ} {D : ℕ} (wins : Finset ℤ),
    0 < N → 0 < b → 0 < c → IsCoprime c b →
    (D : ℤ)*b*c ≤ T → wins ⊆ Ico 0 N →
    (∀ x : ℤ, 0 ≤ x → x < N →
      k ≤ multiplicity N b c (T+x) ∧ multiplicity N b c (T+x) < k + D ∧
      (multiplicity N b c (T+x) = k ↔ x ∈ wins)) →
    let level := wins.image (fun x => T+x)
    let deficient := Ico 0 T ∪ level
    (∀ t : ℤ, t ∈ level ↔ 0 ≤ t ∧ multiplicity N b c t = k) ∧
    (∀ t : ℤ, t ∈ deficient ↔ 0 ≤ t ∧ multiplicity N b c t < k+1) ∧
    level.card = wins.card ∧ deficient.card = T.toNat + wins.card

end Threshold
