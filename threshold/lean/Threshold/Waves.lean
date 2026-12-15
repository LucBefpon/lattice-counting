import Threshold.Scale

/-!
# One triple, prescribed counts, and strict separation of the other amounts

The construction starts from a list of signed quotients and terminates in
literal counts of nonnegative integral solutions of a single equation.
-/

namespace Threshold
set_option autoImplicit false
open Approx.Translation

theorem waves : waveStatement := by
  intro N A xs hn hodd ha hi V
  let as := xs.map asTone
  let R := radius N A xs
  have hR : N+energy xs+2+2*complexity as < R := radius_size hn A xs
  have hV : V = 4*R := radius_eq N A xs
  have hv : N ∣ V := dvd_mul_of_dvd_left (dvd_mul_left N 100) _
  have hit : integralData N as := by
    intro t ht
    rw [show as=xs.map asTone by rfl,paired_list ha]
    exact hi t ht
  obtain ⟨qs,L,H,_,_,ha',hb,hab,hmod,hbig,hsl,hL,hs,_,hsample⟩ :=
    exact_block hn hodd (by omega : 3 < V) hv as (admissible_list ha) hit
      (by omega) true
  let a := (den qs).a
  let b := (den qs).b
  let c := 2*(b : ℤ)-N*a
  let T : ℤ := bottom N c ((L : ℤ)-1)
  have hn' : N < b := (show N < V*N by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (show 1 < V by omega) (show 0 < N by omega)).trans_le hbig
  have hm : minimal N b c :=
    generators (by omega) (by exact_mod_cast hn') (by exact_mod_cast ha')
      (by exact_mod_cast hsl) (nat_bezout hab) (b_coprime (by omega) hmod)
      (by simpa using nat_bezout hodd) rfl
  have ⟨hl,hNl⟩ := enough_length hb (show 2*complexity as < R by omega) (by omega : N < R)
    hV hs
  have hc := hm.2.2.1
  have ht := enough_amount hn hn' hc hl
  have hs' (x : ℕ) (hx : x < N) :
      ((coins N b c (T+x)).card : ℚ) = H-wave N x xs+if x=0 then 1 else 0 := by
    simpa only [as,paired_list ha,correction,ite_true,leftHit] using hsample x hx
  have hwin := within (show energy xs + 2 < R by omega) hs'
  obtain ⟨ht',hH,hleft,hright⟩ := walls hm.1 (by omega) (by omega) hm.2.2.2.2.2.1
    (by omega : 0 < R) ht hwin
  have hb' : b % N = N-1 :=
    Eq.trans (show b % N = (N-1)%N from hmod) (Nat.mod_eq_of_lt (by omega))
  refine ⟨a,b,L,H,ha',hab,hb',hbig,hsl,hL,hNl,hm,ht',?_,hs',?_,?_⟩
  · rwa [hV]
  · rwa [hV]
  · rwa [hV]

end Threshold
