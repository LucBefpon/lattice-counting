import Approx.TranslationExactPlan
import Approx.TranslationExactJump

/-!
# Exact evaluation of the sawtooth prefix at the positive mesh offset

The two endpoint contributions come from distinct sources. Combining
them retains precisely one unit at the endpoint determined by the sign.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N V L t a b : ℕ} {qs : List ℕ} {as : List Tone} {p : Bool} {C D : ℚ}

def leftHit (t : ℕ) : ℚ := if t = 0 then 1 else 0
def rightHit (N t : ℕ) : ℚ := if t+1=N then 1 else 0
def correction (N t : ℕ) (p : Bool) : ℚ := if p then leftHit t else rightHit N t

def fits (N a b L : ℕ) : Prop :=
  ∃ u : ℤ, (a : ℚ)*L/b = 1/N+mesh N b+u

def unitD (N t : ℕ) : ℚ := bern (phase N (t+1))-bern (phase N t)

theorem phase_succ (N t : ℕ) : phase N (t+1) = phase N t+1/N := by
  rw [phase,phase,Nat.cast_succ,add_div]

theorem hits (ht : t < N) :
    hit N t = leftHit t ∧ hit N (t+1) = rightHit N t ∧
      tooth (phase N (t+1)) = tooth (phase N t)+1/N-rightHit N t := by
  have hn := pos_cast (Nat.zero_lt_of_lt ht)
  have he : Int.fract (phase N t) = phase N t :=
    Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_lt_one hn).mpr (by exact_mod_cast ht)⟩
  have hh : phase N t = 0 ↔ t = 0 := by
    simp [phase,hn.ne']
  refine ⟨by simp only [hit,he,hh,leftHit],?_⟩
  rcases (Nat.succ_le_of_lt ht).eq_or_lt with h|h
  · change t+1=N at h
    have h₁ : phase N (t+1) = 1 := by rw [phase,h,div_self hn.ne']
    have h₂ := phase_succ N t
    simp only [hit,rightHit,h₁,Int.fract_one,ite_true,tooth,lin,he,ite_eq_left h,true_and]
    linarith only [h₁,h₂]
  · change t+1<N at h
    have hg : 0 < phase N (t+1) :=
      div_pos (pos_cast (Nat.succ_pos t)) hn
    have h₁ : Int.fract (phase N (t+1)) = phase N (t+1) :=
      Int.fract_eq_self.mpr ⟨hg.le,(div_lt_one hn).mpr (by exact_mod_cast h)⟩
    simp only [hit,rightHit,h₁,ite_eq_right hg.ne',ite_eq_right h.ne,tooth,lin,he,sub_zero,true_and]
    rw [phase_succ]
    ring

theorem unitD_formula (ht : t < N) :
    unitD N t = (2*t+1-N)/((N : ℚ)^2) := by
  unfold unitD phase
  rw [Nat.cast_succ,unit_difference ht]

theorem tooth_at_end (ht : t < N) (hbp : 0 < b) (hb : b ≡ N-1 [MOD N])
    (a L : ℕ) :
    2*tooth (b*(phase N (t+1)-a*L/b)) = -(N : ℚ)*unitD N t-1/N := by
  rw [phase_succ,phase,complete_tooth ht hb hbp,unitD_formula ht]
  have hn := (pos_cast (Nat.zero_lt_of_lt ht)).ne'
  field_simp
  ring

theorem precise_left (ht : t < N) (hbp : 0 < b) (hab : Nat.Coprime a b)
    (hb : b ≡ N-1 [MOD N]) (h : fits N a b L) :
    let z := phase N (t+1)-(a : ℚ)*L/b
    ded a b z 0 = ded a b (phase N t) 0 + mesh N b/2-leftHit t/2 ∧
    tooth z = tooth (phase N t)-mesh N b+leftHit t := by
  obtain ⟨u,hu⟩ := h
  have hz : phase N (t+1)-(a : ℚ)*L/b = phase N t-mesh N b+((↑(-u : ℤ)) : ℚ) := by
    rw [phase_succ,hu,Int.cast_neg]
    ring
  dsimp only
  rw [hz]
  constructor
  · have he : ded a b (phase N t-mesh N b+((↑(-u : ℤ)) : ℚ)) 0 =
        ded a b (phase N t-mesh N b) 0 := by
      simp only [ded,tooth,←add_assoc,Int.fract_add_intCast]
    rw [he,ded_mesh ht hbp hab hb,leftHit]
    split <;> norm_num
  · have he : tooth (phase N t-mesh N b+((↑(-u : ℤ)) : ℚ)) = tooth (phase N t-mesh N b) :=
      congrArg lin (Int.fract_add_intCast _ _)
    rw [he]
    simpa [leftHit] using jump_at ht hbp hab hb

theorem exact_difference (h : exactExpansion N V as p qs C D) (ht : t < N) :
    let a := (den qs).a
    let b := (den qs).b
    2*(ded a b (phase N (t+1)) 0-ded a b (phase N t) 0) =
      synth N (t+1) as-synth N t as+((V : ℚ)*N+C)*unitD N t -
      1/N+rightHit N t+signed p*(rightHit N t-leftHit t) := by
  obtain ⟨hl,hr,hσ⟩ := hits ht
  dsimp only
  rw [mul_sub (2 : ℚ),h,h,hl,hr,hσ,unitD]
  ring

theorem end_correction (p : Bool) (N t : ℕ) :
    signed p*(rightHit N t-leftHit t)-leftHit t-rightHit N t =
      -2*correction N t p := by
  cases p <;> norm_num [signed,correction] <;> ring

def paired (N t : ℕ) (as : List Tone) : ℚ :=
  (synth N (t+1) as-synth N t as)/2

def scalar (N V b L : ℕ) (C : ℚ) : ℚ := V*N+C-N*((L : ℚ)/b)

def constantPart (N b L : ℕ) : ℚ := 1/N+mesh N b-((L : ℚ)/b)*(1/N)

theorem exact_prefix (h : exactExpansion N V as p qs C D) (ht : t < N)
    (hb : (den qs).b ≡ N-1 [MOD N]) (hf : fits N (den qs).a (den qs).b L) :
    let a := (den qs).a
    let b := (den qs).b
    toothSum a b L (phase N (t+1)-(a : ℚ)*L/b+(a : ℚ)/b) =
      paired N t as+scalar N V b L C*unitD N t/2+
      constantPart N b L/2-correction N t p := by
  intro a b
  have hg := den_good qs
  let z := phase N (t+1)-(a : ℚ)*L/b
  have hp := prefix_identity hg.2.1 hg.2.2 L z
  rw [show z+(a : ℚ)*L/b=phase N (t+1) by unfold z; ring] at hp
  obtain ⟨hl,hz⟩ := precise_left ht hg.2.1 hg.2.2 hb hf
  have he := tooth_at_end ht hg.2.1 hb a L
  have hw := exact_difference h ht
  have hσ := (hits ht).2.2
  have hc := end_correction p N t
  have hstep := prefix_slide a b L z
  rw [show (a : ℚ)*L/b+z=phase N (t+1) by unfold z; ring] at hstep
  have hm := congrArg (fun x : ℚ => ((L : ℚ)/b)*x) he
  unfold z at hp hstep
  unfold a b at hp hstep hm ⊢
  unfold paired scalar constantPart
  linarith only [hp,hstep,hl,hz,hw,hσ,hc,hm]

end Approx.Translation
