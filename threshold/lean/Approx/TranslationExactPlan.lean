import Approx.TranslationExactCode

/-!
# The exact grid expansion after the two initial quotients

The coefficient C incorporates all connectors and reciprocal terms. The
constant D will disappear under the first difference.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N V : ℕ} {qs : List ℕ}

def attach (N V : ℕ) (qs : List ℕ) := V*N::1::qs

theorem initial_mod (h : total qs 0 1 ≡ N-1 [MOD N]) (V : ℕ) :
    total (1::qs) 1 0 ≡ N-1 [MOD N] ∧ total (attach N V qs) 0 1 ≡ N-1 [MOD N] := by
  have hh : total (1::qs) 1 0 ≡ N-1 [MOD N] := by
    rw [total_step,mul_zero,add_zero]
    exact h
  refine ⟨hh,?_⟩
  rw [attach,total_step,zero_add,mul_one]
  exact (total_mod _ (Nat.ModEq.refl _) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))).trans hh

theorem initial_value (hN : 0 < N) (h : total qs 0 1 ≡ N-1 [MOD N]) (V t : ℕ) :
    let full := attach N V qs
    let p := den full
    let s := phase N t
    2*ded p.a p.b s 0 = residual N qs 0 t +
      (V*N+scale full-scale (1::qs))*bern s - tooth s +
      ((p.a : ℚ)/p.b-1)*bern 0 := by
  intro full p s
  obtain ⟨h₁,h₂⟩ := initial_mod h V
  have hp : 0+V*N*1 ≡ 0 [MOD N] := by
    rw [zero_add,mul_one]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hr : 1+1*0 ≡ 1 [MOD N] := by rw [mul_zero,add_zero]
  have hh := atGrid_step hN h₂ hp t
  rw [atGrid_step hN h₁ hr] at hh
  have ht : tooth 0 = -1/2 := by norm_num [tooth,lin]
  simp only [atGrid,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,ht,Nat.cast_mul] at hh
  unfold residual atGrid
  simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,ht]
  unfold p full s attach
  unfold core at hh ⊢
  linarith only [hh]

def exactExpansion (N V : ℕ) (as : List Tone) (p : Bool) (qs : List ℕ) (C D : ℚ) : Prop :=
  ∀ t : ℕ, 2*ded (den qs).a (den qs).b (phase N t) 0 =
    synth N t as + ((V : ℚ)*N+C)*bern (phase N t)-tooth (phase N t)+D + signed p*hit N t

def complexity (as : List Tone) := 3*as.length+4

theorem expansion_exists (hN : 3 ≤ N) (hV : 3 < V) (as : List Tone)
    (ha : admissible N as) (p : Bool) :
    ∃ (qs : List ℕ) (C D : ℚ), qs.length ≤ complexity as ∧
      (∀ q ∈ qs, 0 < q) ∧ (den qs).b ≡ N-1 [MOD N] ∧
      V*N ≤ (den qs).b ∧ 2*N*(den qs).a < (den qs).b ∧
      |C| ≤ (N+4 : ℚ)*(complexity as) ∧ exactExpansion N V as p qs C D := by
  obtain ⟨qs,C,D,hl,hp,hb,hc,hr⟩ := admits.list hN as ha 0 true p
  let full := attach N V qs
  let pair := den full
  have hn : 0 < N := by omega
  have hg := den_good (1::qs)
  have hh : V*N ≤ pair.b := (Nat.le_mul_of_pos_right _ hg.2.1).trans (Nat.le_add_left _ _)
  have hq : 2*N ≤ V*N := Nat.mul_le_mul_right N (by omega)
  have hs : 2*N*pair.a < pair.b :=
    (Nat.mul_le_mul_right _ hq).trans_lt (Nat.lt_add_of_pos_left hg.1)
  refine ⟨full,C+scale full-scale (1::qs),D+((pair.a : ℚ)/pair.b-1)*bern 0,
    ?_,?_,?_,hh,hs,?_,?_⟩
  · simp only [full,attach,List.length_cons,complexity]
    omega
  · simp only [full,attach,List.forall_mem_cons]
    exact ⟨Nat.mul_pos (by omega) hn,by decide,hp⟩
  · simpa only [total,mul_one,mul_zero,add_zero] using (initial_mod hb V).2
  · obtain ⟨hl₁,hu₁⟩ := scale_bounds full
    obtain ⟨hl₂,hu₂⟩ := scale_bounds (1::qs)
    simp only [complexity,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc ⊢
    have hh' := Nat.cast_nonneg (α := ℚ) N
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1,hl₁,hu₂,hh'],
      by linarith only [(abs_le.mp hc).2,hu₁,hl₂,hh']⟩
  · intro t
    have he := initial_value hn hb V t
    rw [hr] at he
    simp only [show signed true = 1 by rfl,one_mul] at he
    unfold pair full
    linarith only [he]

end Approx.Translation
