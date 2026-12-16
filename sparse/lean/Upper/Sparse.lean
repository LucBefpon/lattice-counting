import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Modular normalization of sparse periodic filters

A term stores a frequency numerator and an integer denominator-cleared
weight. The continuant recurrence uses a connector and then a designated
quotient at each term. This file verifies the congruences of the resulting
continuants and corrected length. Given the exact profile identity and
interpolation, it proves the filter congruence. These two input identities
are mathematical hypotheses, as are validity of the chosen frequencies
and positivity of the coin parameters.
-/

namespace Upper.Sparse
set_option autoImplicit false

structure Term where
  freq : ℤ
  weight : ℤ

def rep (W x : ℤ) := 1 + (x-1) % W

theorem rep_mod (W x : ℤ) : rep W x ≡ x [ZMOD W] := by
  unfold rep
  exact ((Int.mod_modEq (x-1) W).add_left 1).trans <| by
    rw [show 1 + (x-1) = x by ring]

theorem rep_bounds {W : ℤ} (pos : 0 < W) (x : ℤ) :
    0 < rep W x ∧ rep W x ≤ W := by
  have h₀ := Int.emod_nonneg (x-1) (ne_of_gt pos)
  have h₁ := Int.emod_lt_of_pos (x-1) pos
  unfold rep
  omega

/-- One positive continued-fraction quotient acts on a pair. -/
def step (p : ℤ × ℤ) (a : ℤ) : ℤ × ℤ := (p.2,p.1 + a*p.2)

/-- The previous frequency r is zero at the first term. -/
def run (N W : ℤ) : List Term → ℤ → ℤ × ℤ → ℤ × ℤ
  | [], r, p =>
      step (step p (1+W*(N-r))) (N*W-3)
  | t::ts, r, p =>
      run N W ts t.freq (step (step p (W*(t.freq-r))) (2*N^2*rep W (-t.weight)))

def finish (N W : ℤ) (ts : List Term) :=
  run N W ts 0 (step (step (0,1) (N*W*N)) 1)

def b (N W : ℤ) (ts : List Term) :=
  (finish N W ts).1 + (finish N W ts).2

def d (N W : ℤ) (ts : List Term) :=
  (-b N W ts - (finish N W ts).1) / (N^2)

def length (N W : ℤ) (ts : List Term) :=
  N*W*b N W ts + N*d N W ts

theorem run_mod (N W : ℤ) (ts : List Term) (r : ℤ) (p : ℤ × ℤ)
    (hr : p.1 ≡ W*r [ZMOD N^2*W]) (ho : p.2 ≡ 1 [ZMOD N^2*W]) :
    (run N W ts r p).1 ≡ 1+N*W [ZMOD N^2*W] ∧
    (run N W ts r p).2 ≡ 1+(N*W-3)*(1+N*W) [ZMOD N^2*W] := by
  induction ts generalizing r p with
  | nil =>
    have hz : p.1 + (1+W*(N-r))*p.2 ≡ 1+N*W [ZMOD N^2*W] := by
      apply (hr.add (ho.mul_left (1+W*(N-r)))).trans
      rw [show W*r + (1+W*(N-r))*1 = 1+N*W by ring]
    exact ⟨hz,ho.add (hz.mul_left (N*W-3))⟩
  | cons t ts ih =>
    have hz : p.1 + W*(t.freq-r)*p.2 ≡ W*t.freq [ZMOD N^2*W] := by
      apply (hr.add (ho.mul_left (W*(t.freq-r)))).trans
      rw [show W*r + W*(t.freq-r)*1 = W*t.freq by ring]
    refine ih t.freq _ hz ?_
    apply (ho.add (hz.mul_left (2*N^2*rep W (-t.weight)))).trans
    exact Int.add_modEq_left_iff.mpr ⟨2*rep W (-t.weight)*t.freq,by ring⟩

/-- Residues of the penultimate continuant and the denominator. -/
theorem terminal (N W : ℤ) (ts : List Term) :
    (finish N W ts).1 ≡ 1+N*W [ZMOD N^2*W] ∧
    b N W ts ≡ -1-N*W [ZMOD N^2*W] := by
  have h₀ : (step (step (0,1) (N*W*N)) 1).1 ≡ W*0 [ZMOD N^2*W] :=
    Int.modEq_iff_dvd.mpr ⟨-1,by simp only [step]; ring⟩
  have h₁ : (step (step (0,1) (N*W*N)) 1).2 ≡ 1 [ZMOD N^2*W] :=
    Int.modEq_iff_dvd.mpr ⟨-1,by simp only [step]; ring⟩
  obtain ⟨hx,hy⟩ := run_mod N W ts 0 _ h₀ h₁
  refine ⟨hx,(hx.add hy).trans ?_⟩
  exact Int.modEq_iff_dvd.mpr ⟨-W,by ring⟩

theorem correction (N W : ℤ) (ts : List Term) (hn : N ≠ 0) :
    N^2*d N W ts = -b N W ts - (finish N W ts).1 ∧
    W ∣ d N W ts ∧ N*W ∣ length N W ts := by
  obtain ⟨hx,hb⟩ := terminal N W ts
  have hd : N^2*W ∣ -b N W ts - (finish N W ts).1 := by
    convert (hb.add hx).dvd using 1
    ring
  have he : N^2*d N W ts = -b N W ts - (finish N W ts).1 :=
    Int.mul_ediv_cancel_of_dvd (dvd_trans (dvd_mul_right _ _) hd)
  rw [← he] at hd
  have hw := (Int.mul_dvd_mul_iff_left (pow_ne_zero 2 hn)).mp hd
  refine ⟨he,hw,?_⟩
  obtain ⟨u,hu⟩ := hw
  exact ⟨b N W ts + u,by unfold length; rw [hu]; ring⟩

/-- The Bernoulli differences enter here as their integer numerators. -/
def target (wave : ℤ → ℤ) : List Term → ℤ
  | [] => 0
  | t::ts => t.weight * wave t.freq + target wave ts

def programmed (W : ℤ) (wave : ℤ → ℤ) : List Term → ℤ
  | [] => 0
  | t::ts => rep W (-t.weight) * wave t.freq + programmed W wave ts

theorem programmed_mod (W : ℤ) (wave : ℤ → ℤ) (ts : List Term) :
    programmed W wave ts ≡ -target wave ts [ZMOD W] := by
  induction ts with
  | nil => simp [target,programmed]
  | cons t ts ih =>
    rw [programmed,target]
    apply (((rep_mod W (-t.weight)).mul_right (wave t.freq)).add ih).trans
    rw [show -t.weight * wave t.freq + -target wave ts =
          -(t.weight * wave t.freq + target wave ts) by ring]

/-- The additive constant is a multiple of the extraction modulus. -/
theorem anchor {N W c H : ℤ} (ts : List Term) (hn : N ≠ 0)
    (hw : 2*N ∣ W-1)
    (eq : 2*N*b N W ts*H =
      (c*length N W ts + (b N W ts+1))*(length N W ts-1)) : W ∣ H := by
  obtain ⟨a,ha⟩ := hw
  have hb : b N W ts ≡ -1 [ZMOD W] := by
    apply ((terminal N W ts).2.of_mul_left (N^2)).trans
    exact Int.modEq_iff_dvd.mpr ⟨N,by ring⟩
  have hl : length N W ts ≡ 0 [ZMOD W] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_left _ _) (correction N W ts hn).2.2)
  have hzero : 2*N*b N W ts*H ≡ 0 [ZMOD W] := by
    rw [eq]
    apply (((hl.mul_left c).add (hb.add_right 1)).mul_right (length N W ts-1)).trans
    simp
  have hfac : 2*N*a ≡ -1 [ZMOD W] := by
    rw [← ha]
    exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  have hprod : 2*N*b N W ts*H*a ≡ H [ZMOD W] := by
    rw [show 2*N*b N W ts*H*a = (2*N*a)*b N W ts*H by ring]
    apply ((hfac.mul hb).mul_right H).trans
    simp
  exact Int.modEq_zero_iff_dvd.mp <| hprod.symm.trans <| by
    simpa using hzero.mul_right a

/-- Exact extraction at any selected index under the two arithmetic identities. -/
theorem filter {N W c H G F count : ℤ} (ts : List Term) (wave : ℤ → ℤ)
    (hn : N ≠ 0) (hw : 2*N ∣ W-1)
    (eq : 2*N*b N W ts*H =
      (c*length N W ts + (b N W ts+1))*(length N W ts-1))
    (profile : count = H + programmed W wave ts)
    (interp : target wave ts = G*F) :
    count ≡ -(G*F) [ZMOD W] := by
  rw [profile,← interp]
  have h₀ := Int.modEq_zero_iff_dvd.mpr (anchor ts hn hw eq)
  simpa only [zero_add] using h₀.add (programmed_mod W wave ts)

end Upper.Sparse
