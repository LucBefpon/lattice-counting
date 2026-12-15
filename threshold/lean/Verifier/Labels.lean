import Verifier.Tests

/-! Exact evaluation of output digits. The first output wire has weight one. -/

namespace Verifier
set_option autoImplicit false
open Approx.Translation Finset

variable {ι : Type} (f : Factors ι)

def digits : List ι → ℕ → List InputDigit
  | [], _ => []
  | i::is, w => ⟨f.p i,w⟩::digits is (2*w)

theorem read_address [Fintype ι] {t : ℕ} {v : ι → Bool}
    (h : matchesBits f t v) (output : List ι) (w : ℕ) :
    address (digits f output w) t = w*code v output := by
  induction output generalizing w with
  | nil => simp [digits,code,address]
  | cons i is ih =>
    change w*(t%f.p i)+address (digits f is (2*w)) t = _
    rw [ih,code,h.2]
    ring

theorem valid_digits [Fintype ι] (output : List ι) {w : ℕ} (hw : 0 < w) :
    validDigits (size f) (digits f output w) := by
  induction output generalizing w with
  | nil => intro d hd; simp [digits] at hd
  | cons i is ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|h
    · exact ⟨f.odd i,dvd_mul_of_dvd_right (dvd_prod_of_mem f.p (mem_univ i)) _,hw⟩
    · exact ih (by omega) d h

theorem code_lt (v : ι → Bool) (output : List ι) :
    code v output < 2^output.length := by
  induction output with
  | nil => simp [code]
  | cons i is ih =>
    rw [code,List.length_cons,pow_succ]
    cases v i <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

variable [Fintype ι] (cs : List (Check ι)) (output : List ι)

def Sample (y : ℕ) := {x : ℕ // x < size f ∧
  accepted (selector f) (tables f cs) (tests cs).length x ∧
  address (digits f output 1) x = y}

theorem label_iff (t y : ℕ) :
    (accepted (selector f) (tables f cs) (tests cs).length t ∧
       address (digits f output 1) t = y) ↔
    (matchesBits f t (readBits (residues f t)) ∧
     Satisfies cs (readBits (residues f t)) ∧ code (readBits (residues f t)) output = y) := by
  rw [accepts]
  by_cases h : matchesBits f t (readBits (residues f t))
  · rw [read_address f h,one_mul,and_assoc]
  · simp [h]

def readLabel (y : ℕ) (x : Sample f cs output y) : Assignments cs output y :=
  ⟨readBits (residues f x.val),((label_iff f cs output _ _).mp x.property.2).2⟩

theorem label_bijective (y : ℕ) : Function.Bijective (readLabel f cs output y) := by
  constructor
  · intro x z h
    have hx := ((label_iff f cs output _ _).mp x.property.2).1
    have hz := ((label_iff f cs output _ _).mp z.property.2).1
    have eq : readBits (residues f x.val) = readBits (residues f z.val) :=
      congrArg Subtype.val h
    rw [← eq] at hz
    exact Subtype.ext ((one_residue f _).unique ⟨x.property.1,hx⟩ ⟨z.property.1,hz⟩)
  · rintro ⟨v,hv⟩
    obtain ⟨t,⟨ht,hm⟩,_⟩ := one_residue f v
    have e := reading f hm
    refine ⟨⟨t,ht,(label_iff f cs output t y).mpr ?_⟩,Subtype.ext e⟩
    rw [e]
    exact ⟨hm,hv⟩

end Verifier
