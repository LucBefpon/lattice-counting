import Approx.TranslationExactCore

/-!
# Exact signed programs with arbitrary designated quotients

Only the product of the chosen rate and quotient must vanish modulo N.
The quotient may be smaller than a connector. The final route selects
either sign for the single endpoint indicator independently of every
other sign. A uniform bound controls the scalar left for the final phase.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N d r q k : ℕ} {F : ℕ → ℚ}

def admits (N d k : ℕ) (F : ℕ → ℚ) : Prop :=
  ∃ (qs : List ℕ) (C D : ℚ), qs.length ≤ k ∧ (∀ q ∈ qs, 0 < q) ∧
    total qs d 1 ≡ N-1 [MOD N] ∧ |C| ≤ (N+4 : ℚ)*k ∧
    ∀ t : ℕ, residual N qs d t = F t+C*bern (phase N t)+D

theorem admits.change {G : ℕ → ℚ} {k' : ℕ} (h : admits N d k F) (hk : k ≤ k')
    (he : ∀ t, F t = G t) : admits N d k' G := by
  obtain ⟨qs,C,D,hq,hp,hb,hc,hr⟩ := h
  exact ⟨qs,C,D,hq.trans hk,hp,hb,hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk)
    (add_nonneg (Nat.cast_nonneg _) (by decide))), fun t => by rw [hr,he]⟩

theorem admits.terminal (hN : 3 ≤ N) (d : ℕ) :
    admits N d 1 (fun t => -hit N t) := by
  have hn : 0 < N := by omega
  let a := connect N d (N-2)
  have hb : total [] 1 (N-2) ≡ N-1 [MOD N] := by
    simp only [total,den,one_mul]
    rw [show N-2+1 = N-1 by omega]
  refine ⟨[a],a+scale [a]+3,1/6,by simp,?_,(total_link hn _ d _).trans hb,?_,?_⟩
  · simpa using (show 0 < a from (connect_ok hn d (N-2)).1)
  · have ha : (a : ℚ) ≤ N := Nat.cast_le.mpr (connect_ok hn _ _).2.1
    obtain ⟨hl,hu⟩ := scale_bounds [a]
    rw [Nat.cast_one,mul_one]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℚ) a],by linarith⟩
  · intro t
    unfold a
    rw [link_step hn hb,last_grid hN]
    ring

theorem admits.extra (hN : 0 < N) (d : ℕ) (h : admits N 1 k F) :
    admits N d (k+1) (fun t => -F t) := by
  obtain ⟨qs,C,D,hq,hp,hb,hc,hr⟩ := h
  let a := connect N d 1
  refine ⟨a::qs,a+scale (a::qs)-2-C,-1/6-D,by simpa using hq,?_,
    (total_link hN _ d _).trans hb,?_,?_⟩
  · rw [List.forall_mem_cons]
    exact ⟨(connect_ok hN d 1).1,hp⟩
  · have ha : (a : ℚ) ≤ N := Nat.cast_le.mpr (connect_ok hN _ _).2.1
    obtain ⟨hl,hu⟩ := scale_bounds (a::qs)
    rw [Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).2,hl,
                               Nat.cast_nonneg (α := ℚ) a,Nat.cast_nonneg (α := ℚ) N],
      by linarith only [(abs_le.mp hc).1,hu,ha]⟩
  · intro t
    unfold a
    rw [link_extra hN hb,hr]
    ring

theorem admits.pair (hN : 0 < N) (hq : 0 < q) (hz : N ∣ q*r) (d : ℕ)
    (h : admits N r k F) :
    admits N d (k+2) (fun t => F t-q*bern (r*phase N t)) := by
  obtain ⟨qs,C,D,hl,hp,hb,hc,hr⟩ := h
  let a := connect N d r
  have he : 1+q*r ≡ 1 [MOD N] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hz).add_left 1
  have hb' : total (q::qs) 1 r ≡ N-1 [MOD N] := by
    rw [total_step]
    exact (total_mod _ (Nat.ModEq.refl _) he).trans hb
  refine ⟨a::q::qs,a+scale (a::q::qs)-scale (q::qs)+C,D,by simpa using hl,?_,
    (total_link hN _ d _).trans hb',?_,?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨(connect_ok hN d r).1,hq,hp⟩
  · have ha : (a : ℚ) ≤ N := Nat.cast_le.mpr (connect_ok hN _ _).2.1
    obtain ⟨hl₁,hu₁⟩ := scale_bounds (a::q::qs)
    obtain ⟨hl₂,hu₂⟩ := scale_bounds (q::qs)
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1,hl₁,hu₂,
                               Nat.cast_nonneg (α := ℚ) a,Nat.cast_nonneg (α := ℚ) N],
      by linarith only [(abs_le.mp hc).2,hu₁,hl₂,ha,Nat.cast_nonneg (α := ℚ) N]⟩
  · intro t
    unfold a
    rw [pair_step hN hz hb,hr]
    ring

def admissible (N : ℕ) (as : List Tone) : Prop := ∀ a ∈ as, N ∣ (a.mag+1)*a.rate

theorem sign_alternative (u v : Bool) : signed u*signed v = 1 ∨ signed u*signed v = -1 := by
  cases u <;> cases v <;> norm_num [signed]

theorem admits.list (hN : 3 ≤ N) (as : List Tone) (ha : admissible N as)
    (d : ℕ) (e p : Bool) :
    admits N d (3*as.length+2) (fun t => signed e*synth N t as+signed p*hit N t) := by
  have hn : 0 < N := by omega
  induction as generalizing d e p with
  | nil =>
    cases p
    · exact (admits.terminal hN d).change (by simp) (by simp [signed,synth])
    · exact ((admits.terminal hN 1).extra hn d).change (by simp) (by simp [signed,synth])
  | cons a as ih =>
    have hz := ha a (by simp)
    have hh : admissible N as := fun b hb => ha b (by simp [hb])
    rcases sign_alternative e a.positive with he|he
    · have ht := ((ih hh a.rate (!e) (!p)).pair hn (Nat.succ_pos _) hz 1).extra hn d
      refine ht.change (by simp only [List.length_cons]; omega) ?_
      intro t
      simp only [signed_neg,synth,Nat.cast_succ,phase]
      linarith only [congrArg (fun z : ℚ => z*(a.mag+1)*bern (a.rate*((t : ℚ)/N))) he]
    · have ht := (ih hh a.rate e p).pair hn (Nat.succ_pos _) hz d
      refine ht.change (by simp only [List.length_cons]; omega) ?_
      intro t
      simp only [synth,Nat.cast_succ,phase]
      linarith only [congrArg (fun z : ℚ => z*(a.mag+1)*bern (a.rate*((t : ℚ)/N))) he]

end Approx.Translation
