import Approx.TranslationExactLength

/-!
# Programming all three-coin counts in one block exactly

The output is a single choice of the continued fraction and length. The
integer level is independent of the phase. The exact formula has a
single endpoint correction, with its position specified in advance.
-/

namespace Approx.Translation
set_option autoImplicit false
open Threshold

variable {N V : ℕ}

def exactResult (N V : ℕ) (as : List Tone) (p : Bool) (qs : List ℕ) (L : ℕ) (H : ℤ) : Prop :=
  let a := (den qs).a
  let b := (den qs).b
  let c : ℤ := 2*(b : ℤ)-N*a
  qs.length ≤ complexity as ∧ (∀ q ∈ qs, 0 < q) ∧
  0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ b ≡ N-1 [MOD N] ∧
  V*N ≤ b ∧ 2*N*a < b ∧ N ∣ L ∧ |(L : ℚ)/b-V| ≤ 2*complexity as ∧
  (H : ℚ) = level N a b L ∧
  ∀ t : ℕ, t < N →
    ((coins N b c (bottom N c ((L : ℤ)-1)+t)).card : ℚ) =
      H-paired N t as+correction N t p

theorem exact_block (hN : 5 ≤ N) (hodd : Nat.Coprime 2 N) (hV : 3 < V) (hv : N ∣ V)
    (as : List Tone) (ha : admissible N as) (hi : integralData N as)
    (hscale : 2*complexity as ≤ V) (p : Bool) :
    ∃ (qs : List ℕ) (L : ℕ) (H : ℤ), exactResult N V as p qs L H := by
  have hn : 0 < N := by omega
  obtain ⟨qs,C,D,hlen,hpos,hb,hbig,hsl,hC,h⟩ := expansion_exists (by omega) hV as ha p
  let a := (den qs).a
  let b := (den qs).b
  have hg := den_good qs
  have hc : 0 < 2*(b : ℤ)-N*a := by
    have h' : 2*(N : ℤ)*a < b := by exact_mod_cast hsl
    have h'' : 0 ≤ (N : ℤ)*a := by exact_mod_cast Nat.zero_le _
    linarith only [h',h'']
  obtain ⟨M,hM,hm⟩ := first_length hn hb hg.2.1 hg.2.2 hv
  have hj := integral_drift hN hodd h hi hb hc hM hm
  obtain ⟨L,hL,hf,hs,hz⟩ := remove_drift hN hg.2.1 hscale hC hM hm hj
  have he (t : ℕ) (ht : t < N) : (amount N a b L t : ℚ) =
      level N a b L - paired N t as + correction N t p := by
    have hh := affine_amount hn hodd h ht hb hc hL hf
    dsimp only at hh
    rw [hz,zero_mul,sub_zero] at hh
    exact hh
  obtain ⟨v,hv'⟩ := hi 1 (by omega)
  let H : ℤ := (amount N a b L 1 : ℤ)+v
  have hH : (H : ℚ) = level N a b L := by
    unfold H
    rw [Int.cast_add,Int.cast_natCast,he 1 (by omega),
      (correction_middle hN p).1,hv']
    ring
  refine ⟨qs,L,H,hlen,hpos,hg.1,hg.2.1,hg.2.2,hb,hbig,hsl,hL,hs,hH,?_⟩
  intro t ht
  rw [hH]
  exact he t ht

end Approx.Translation
