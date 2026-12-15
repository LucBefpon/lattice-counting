import Verifier.Labels
import Approx.TranslationCircuit

/-! Complete construction from supported Boolean predicates to actual levels. -/

namespace Verifier
set_option autoImplicit false
open Approx.Translation Threshold

variable {ι : Type} [Fintype ι] (f : Factors ι) (cs : List (Check ι)) (output : List ι)

theorem level_bijection {b c T k : ℤ} (ht : (size f : ℤ) < T)
    (hs : ∀ x : ℕ, x < size f →
      (accepted (selector f) (tables f cs) (tests cs).length x →
        multiplicity (size f) b c (T+x)=k+address (digits f output 1) x) ∧
      (¬ accepted (selector f) (tables f cs) (tests cs).length x →
        k+↑(2^output.length : ℕ) ≤ multiplicity (size f) b c (T+x)))
    (hl : ∀ t : ℤ, t < T → multiplicity (size f) b c t < k)
    (hr : ∀ t : ℤ, T+size f ≤ t →
      k+↑(2^output.length : ℕ) ≤ multiplicity (size f) b c t)
    (y : ℕ) (hy : y < 2^output.length) :
    Nonempty (Level (size f) b c (k+y) ≃ Assignments cs output y) := by
  let pack : Sample f cs output y → Level (size f) b c (k+y) :=
    fun x => ⟨T+x.val, by omega, by
      rw [(hs x.val x.property.1).1 x.property.2.1,x.property.2.2]⟩
  have hpack : Function.Bijective pack := by
    constructor
    · intro x z h
      have eq : T+x.val = T+z.val := congrArg Subtype.val h
      exact Subtype.ext (by omega)
    · rintro ⟨t,_,he⟩
      have h₁ : T ≤ t := by
        by_contra! bad
        have := hl t bad
        omega
      have h₂ : t < T+size f := by
        by_contra! bad
        have := hr t bad
        omega
      let x := (t-T).toNat
      have hx : x < size f := by unfold x; omega
      have htx : T+x = t := by unfold x; omega
      have h := hs x hx
      rw [htx,he] at h
      have ha : accepted (selector f) (tables f cs) (tests cs).length x := by
        by_contra bad
        have := h.2 bad
        omega
      have hv := h.1 ha
      exact ⟨⟨x,hx,ha,by omega⟩,Subtype.ext htx⟩
  exact ⟨(Equiv.ofBijective pack hpack).symm.trans
    (Equiv.ofBijective _ (label_bijective f cs output y))⟩

theorem solution : statement := by
  intro ι inst f cs output hd N
  have hn : 5 ≤ N := large f
  have hE : selector f ∣ N := dvd_mul_right _ _
  obtain ⟨b,c,T,k,hm,ht,hk,hs,hl,hr⟩ :=
    circuit N (selector f) (tests cs).length (2^output.length) (tables f cs)
      (digits f output 1) hn (odd f) (selector_pos f) hE (range_bound f output hd)
      (valid f cs) (valid_digits f output (by decide)) (fun t _ => (score f (tests cs) t).1)
  refine ⟨b,c,T,k,hm,ht,hk,hl,hr,?_,level_bijection f cs output ht hs hl hr⟩
  intro x hx
  by_cases h : accepted (selector f) (tables f cs) (tests cs).length x
  · rw [(hs x hx).1 h]
    omega
  · exact (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans ((hs x hx).2 h)

end Verifier
