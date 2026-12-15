import Lookup.Pair

/-!
# Iterating the two-step formula

At every stage the fractional shift in the extra Bernoulli term is the
terminal shift. The proof uses the integer divisibility of the quotients
at the point where the shift is reduced.
-/

namespace Lookup
set_option autoImplicit false
open Finset

def shift (m z i : ℕ) : ℚ := ((z : ℚ)+i)/m
def endpt (m z j n : ℕ) := shift m z (j+n+1)

variable {m : ℕ} {Q : ℕ → ℕ}

theorem shift_next (m z i : ℕ) :
    shift m z i + 1/(m : ℚ) = shift m z (i+1) := by
  simp only [shift,Nat.cast_succ]
  ring

theorem shift_whole (hm : 0 < m) (hQ : ∀ j, m ∣ Q j) (z j : ℕ) :
    ∃ t : ℤ, (Q j : ℚ)*shift m z j = t := by
  obtain ⟨d,hd⟩ := hQ j
  refine ⟨(d : ℤ)*(z+j),?_⟩
  have hp := (pos_cast hm).ne'
  simp only [hd,shift,Nat.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_natCast]
  field_simp

theorem invariant (hm : 0 < m) (hQ : ∀ j, m ∣ Q j) (z j n : ℕ) :
    let p := chain Q j n
    bern ((p.b : ℚ)*shift m z j + (p.a : ℚ)*(1/(m : ℚ))) = bern (endpt m z j n) := by
  induction n generalizing j with
  | zero =>
    simp only [chain, Nat.cast_one,one_mul,shift_next,endpt,add_zero]
  | succ n ih =>
    let t := chain Q (j+1) n
    obtain ⟨k,hk⟩ := shift_whole hm hQ z j
    have e := ih (j+1)
    have he : endpt m z j (n+1) = endpt m z (j+1) n := by
      unfold endpt
      congr 1
      omega
    rw [he,←e]
    change bern (((t.b+Q j*(t.a+t.b) : ℕ) : ℚ)*shift m z j +
      ((t.a+t.b : ℕ) : ℚ)*(1/(m : ℚ))) =
      bern ((t.b : ℚ)*shift m z (j+1) + (t.a : ℚ)*(1/(m : ℚ)))
    rw [←shift_next]
    have eq : ((t.b+Q j*(t.a+t.b) : ℕ) : ℚ)*shift m z j +
        ((t.a+t.b : ℕ) : ℚ)*(1/(m : ℚ)) =
        ((t.b : ℚ)*(shift m z j + 1/(m : ℚ)) + (t.a : ℚ)*(1/(m : ℚ))) +
        (((t.a+t.b : ℤ)*k : ℤ) : ℚ) := by
      simp only [Nat.cast_add,Nat.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_natCast,←hk]
      ring
    rw [eq,bern,Int.fract_add_intCast]
    rfl

theorem ded_one (x y : ℚ) : ded 1 1 x y = tooth y * tooth (x+y) := by
  simp only [ded,sum_range_one,grid,Nat.cast_zero,zero_add,Nat.cast_one,div_one,one_mul]
  have h : Int.fract y + x = x+y-(⌊y⌋ : ℚ) := by
    unfold Int.fract
    ring
  simp only [tooth,h,Int.fract_sub_intCast]

def signal (m z : ℕ) (Q : ℕ → ℕ) (j n : ℕ) : ℚ :=
  ∑ i ∈ range n, (Q (j+i) : ℚ) * bern (shift m z (j+i))

theorem signal_cons (m z : ℕ) (Q : ℕ → ℕ) (j n : ℕ) :
    signal m z Q j (n+1) = signal m z Q (j+1) n + (Q j : ℚ) * bern (shift m z j) := by
  unfold signal
  rw [sum_range_succ', add_zero]
  refine congrArg (· + _) (sum_congr rfl (fun i _ => ?_))
  rw [show j + (i+1) = j+1+i by omega]

theorem chain_eval (hm : 0 < m) (hQ : ∀ j, m ∣ Q j) (z j n : ℕ) :
    let p := chain Q j n
    let y := 1/(m : ℚ)
    let t := endpt m z j n
    2 * ded p.a p.b (shift m z j) y - (p.a : ℚ)/p.b * bern y =
      2 * tooth y * tooth t - ((n : ℚ)+1)*bern y - p.gamma * bern t +
        signal m z Q j n := by
  induction n generalizing j with
  | zero =>
    simp only [chain, ded_one,shift_next,signal,range_zero,sum_empty,endpt,add_zero,
      Nat.cast_zero,Nat.cast_one,zero_mul,sub_zero,zero_add,one_mul,div_one]
    ring
  | succ n ih =>
    let p := chain Q (j+1) n
    let y := 1/(m : ℚ)
    let t := endpt m z (j+1) n
    have hp : p.good := chain_good Q _ _
    have r := step p.a p.b (Q j) hp.1 hp.2.1 hp.2.2 (shift m z j) y
      (shift_whole hm hQ z j)
    have e : shift m z j + y = shift m z (j+1) := shift_next m z j
    have b : bern ((p.b : ℚ)*shift m z (j+1) + (p.a : ℚ)*y) = bern t :=
      invariant hm hQ z (j+1) n
    dsimp only at r
    rw [e,b] at r
    have he : endpt m z j (n+1) = t := by
      unfold t endpt
      congr 1
      omega
    rw [he,signal_cons]
    have e' := ih (j+1)
    change 2 * ded p.a p.b (shift m z (j+1)) y - (p.a : ℚ)/p.b * bern y =
      2*tooth y*tooth t - ((n : ℚ)+1)*bern y - p.gamma*bern t + signal m z Q (j+1) n at e'
    change 2*ded (p.a+p.b) (p.b+Q j*(p.a+p.b)) (shift m z j) y -
      (↑(p.a+p.b : ℕ) : ℚ)/↑(p.b+Q j*(p.a+p.b) : ℕ)*bern y =
      2*tooth y*tooth t - ((↑(n+1 : ℕ) : ℚ)+1)*bern y -
      (p.gamma + (Q j : ℚ)/(↑(p.b+Q j*(p.a+p.b) : ℕ)*p.b))*bern t +
        (signal m z Q (j+1) n + (Q j : ℚ)*bern (shift m z j))
    rw [r,e',Nat.cast_succ]
    ring

end Lookup
