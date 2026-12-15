import Verifier.Statement
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! The selector and bit positions give a unique sample for every Boolean assignment. -/

namespace Verifier
set_option autoImplicit false
open Finset

variable {ι : Type} (f : Factors ι)

theorem prime_pos (i : ι) : 0 < f.p i := lt_of_lt_of_le (by decide) (f.large i)

theorem prod_pos (s : Finset ι) : 0 < ∏ i ∈ s, f.p i :=
  Finset.prod_pos (fun i _ => prime_pos f i)

theorem prod_exists (s : Finset ι) (v : ι → ℕ) :
    ∃ x : ℕ, ∀ i ∈ s, x ≡ v i [MOD f.p i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := ih
    have h : Nat.Coprime (f.p i) (∏ j ∈ s,f.p j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => f.coprime i j (by rintro rfl; contradiction))
    let b := Nat.chineseRemainder h (v i) a
    refine ⟨b.val,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact b.property.1
    · exact (b.property.2.of_dvd (dvd_prod_of_mem f.p hj)).trans (ha j hj)

theorem prod_unique {x y : ℕ} (s : Finset ι)
    (h : ∀ i ∈ s, x ≡ y [MOD f.p i]) : x ≡ y [MOD ∏ i ∈ s, f.p i] := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Nat.modEq_one
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f.p i) (∏ j ∈ s,f.p j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => f.coprime i j (by rintro rfl; contradiction))
    rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h i (mem_insert_self _ _),ih (fun j hj => h j (mem_insert_of_mem hj))⟩

variable [Fintype ι]

theorem base_pos : 0 < base f := prod_pos f univ

theorem selector_pos : 2 ≤ selector f := by
  have := base_pos f
  unfold selector
  omega

theorem large : 5 ≤ size f := by
  have := base_pos f
  have : 5 ≤ selector f := by unfold selector; omega
  exact this.trans (Nat.le_mul_of_pos_right _ (base_pos f))

theorem cop : Nat.Coprime (selector f) (base f) := by
  rw [selector,Nat.coprime_mul_right_add_left]
  exact Nat.coprime_one_left _

theorem odd : Nat.Coprime 2 (size f) := by
  have hb : Nat.Coprime 2 (base f) := by
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro i _
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr (f.odd i)
  have hs : Nat.Coprime 2 (selector f) := by
    rw [Nat.coprime_two_left,Nat.odd_iff,selector]
    omega
  exact hs.mul_right hb

theorem range_bound (output : List ι) (hd : output.Nodup) :
    2^output.length ≤ (size f)^2 := by
  have hlen := hd.length_le_card
  have hm : 2^Fintype.card ι ≤ base f := by
    simpa [base] using (Finset.prod_le_prod (s:=univ)
      (f:=fun _ : ι => (2 : ℕ)) (g:=f.p) (fun i _ => f.large i))
  have hn := large f
  calc
    _ ≤ 2^Fintype.card ι := Nat.pow_le_pow_right (by decide) hlen
    _ ≤ base f := hm
    _ ≤ size f := Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) (selector_pos f))
    _ ≤ (size f)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)

def matchesBits (t : ℕ) (v : ι → Bool) : Prop :=
  selector f ∣ t+1 ∧ ∀ i, t % f.p i = (v i).toNat

theorem one_residue (v : ι → Bool) :
    ∃! t : ℕ, t < size f ∧ matchesBits f t v := by
  obtain ⟨a,ha⟩ := prod_exists f univ (fun i => (v i).toNat)
  let E := selector f
  have hp : 0 < E := lt_of_lt_of_le (by decide) (selector_pos f)
  let y := Nat.chineseRemainder (cop f) (E-1) a
  have he : E ∣ y.val+1 := by
    have h₀ : y.val+1 ≡ E-1+1 [MOD E] := y.property.1.add_right 1
    rw [Nat.sub_add_cancel hp] at h₀
    exact Nat.modEq_zero_iff_dvd.mp (h₀.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl E)))
  have hi (i : ι) : y.val % f.p i = (v i).toNat := by
    have hd : f.p i ∣ base f := dvd_prod_of_mem _ (mem_univ i)
    have h := (y.property.2.of_dvd hd).trans (ha i (mem_univ i))
    have h' : (v i).toNat < f.p i := by
      have := f.large i
      cases v i <;> simp <;> omega
    exact Eq.trans h (Nat.mod_eq_of_lt h')
  have hy : y.val < size f :=
    Nat.chineseRemainder_lt_mul (cop f) (E-1) a hp.ne' (base_pos f).ne'
  refine ⟨y.val,⟨hy,he,hi⟩,?_⟩
  rintro z ⟨hz,he',hi'⟩
  have h₁ : z ≡ y.val [MOD E] := by
    have h₀ := (Nat.modEq_zero_iff_dvd.mpr he').trans (Nat.modEq_zero_iff_dvd.mpr he).symm
    exact Nat.ModEq.add_right_cancel' 1 h₀
  have h₂ : z ≡ y.val [MOD base f] :=
    prod_unique f univ (fun i _ => Eq.trans (hi' i) (hi i).symm)
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (cop f)).mp ⟨h₁,h₂⟩).eq_of_lt_of_lt hz hy

end Verifier
