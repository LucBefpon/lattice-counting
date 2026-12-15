import Verifier.CRT
import Approx.TranslationCircuitStatement

/-! Local Boolean tests become tables with period equal to the product of the
    factors on their support. The validity tables reject non-Boolean residues. -/

namespace Verifier
set_option autoImplicit false
open Approx.Translation Finset

structure Test (ι : Type) where
  scope : Finset ι
  good : (ι → ℤ) → Prop
  depends : ∀ v w, (∀ i ∈ scope, v i = w i) → (good v ↔ good w)

variable {ι : Type}

def readBits (u : ι → ℤ) (i : ι) := decide (u i = 1)

def binary (i : ι) : Test ι where
  scope := {i}
  good u := u i = 0 ∨ u i = 1
  depends v w h := by rw [h i (mem_singleton_self i)]

def liftTest (r : Check ι) : Test ι where
  scope := r.scope
  good u := r.accept (readBits u)
  depends v w h := r.depends _ _ (by
    intro i hi
    simp only [readBits,h i hi])

noncomputable def reward (P : Prop) : ℤ := by
  classical
  exact if P then 1 else 0

theorem reward_bounds (P : Prop) : reward P ≤ 1 ∧ (reward P = 1 ↔ P) := by
  unfold reward
  split <;> simp_all

variable (f : Factors ι)

def residues (t : ℤ) (i : ι) := t % f.p i

noncomputable def table (r : Test ι) : LocalTable where
  period := ∏ i ∈ r.scope, f.p i
  value t := reward (r.good (residues f t))

theorem periodic (r : Test ι) :
    Lookup.periodic (table f r).period (table f r).value := by
  intro t
  simp only [table]
  apply congrArg reward
  apply propext
  apply r.depends
  intro i hi
  have h : (f.p i : ℤ) ∣ (↑(∏ j ∈ r.scope,f.p j) : ℤ) := by
    exact_mod_cast (dvd_prod_of_mem f.p hi)
  unfold residues
  rw [Int.add_emod,Int.emod_eq_zero_of_dvd h,add_zero,Int.emod_emod]

theorem score (rs : List (Test ι)) (t : ℕ) :
    testScore (rs.map (table f)) t ≤ rs.length ∧
    (testScore (rs.map (table f)) t = (rs.length : ℤ) ↔
      ∀ r ∈ rs, r.good (residues f t)) := by
  induction rs with
  | nil => simp [testScore]
  | cons r rs ih =>
    have hr := reward_bounds (r.good (residues f t))
    have he : testScore ((r::rs).map (table f)) t =
        reward (r.good (residues f t)) + testScore (rs.map (table f)) t := rfl
    rw [he,List.length_cons,Nat.cast_succ,List.forall_mem_cons]
    refine ⟨by omega,?_⟩
    constructor
    · intro h
      exact ⟨hr.2.mp (by omega),ih.2.mp (by omega)⟩
    · rintro ⟨h,k⟩
      rw [hr.2.mpr h,ih.2.mpr k,add_comm]

variable [Fintype ι]

noncomputable def tests (cs : List (Check ι)) : List (Test ι) :=
  (univ : Finset ι).toList.map binary ++ cs.map liftTest

noncomputable def tables (cs : List (Check ι)) := (tests cs).map (table f)

theorem period_dvd (s : Finset ι) : (∏ i ∈ s,f.p i) ∣ base f :=
  prod_dvd_prod_of_subset s univ f.p (subset_univ s)

theorem valid (cs : List (Check ι)) : validTables (size f) (selector f) (tables f cs) := by
  intro a h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  have hd : (table f r).period ∣ base f := period_dvd f _
  have hl := Nat.le_of_dvd (base_pos f) hd
  refine ⟨dvd_mul_of_dvd_right hd _,?_,periodic f r⟩
  unfold selector
  omega

theorem full (cs : List (Check ι)) (t : ℕ) :
    testScore (tables f cs) t = ((tests cs).length : ℤ) ↔
      (∀ i, residues f t i = 0 ∨ residues f t i = 1) ∧
      Satisfies cs (readBits (residues f t)) := by
  rw [tables,(score f (tests cs) t).2]
  constructor
  · intro h
    exact ⟨fun i => h (binary i) (by simp [tests]),fun c hc =>
      h (liftTest c) (List.mem_append.mpr (.inr (List.mem_map_of_mem hc)))⟩
  · rintro ⟨hb,hc⟩ r hr
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact hb i
    · obtain ⟨c,hc',rfl⟩ := List.mem_map.mp h
      exact hc c hc'

theorem reading {t : ℕ} {v : ι → Bool} (h : matchesBits f t v) :
    readBits (residues f t) = v := by
  funext i
  simp only [readBits,residues,← Int.natCast_emod,h.2 i]
  cases v i <;> simp

theorem accepts (cs : List (Check ι)) (t : ℕ) :
    accepted (selector f) (tables f cs) (tests cs).length t ↔
      matchesBits f t (readBits (residues f t)) ∧
      Satisfies cs (readBits (residues f t)) := by
  rw [accepted,full]
  constructor
  · rintro ⟨hs,hb,hc⟩
    refine ⟨⟨hs,fun i => ?_⟩,hc⟩
    have hi := hb i
    simp only [readBits,residues,← Int.natCast_emod] at hi ⊢
    rcases hi with h|h
    · simp [show t%f.p i=0 by omega]
    · simp [show t%f.p i=1 by omega]
  · rintro ⟨⟨hs,hb⟩,hc⟩
    refine ⟨hs,fun i => ?_,hc⟩
    have h := hb i
    simp only [residues,← Int.natCast_emod]
    rw [h]
    cases readBits (residues f t) i <;> simp

end Verifier
