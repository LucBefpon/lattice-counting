import Approx.TranslationSignal

/-!
# Encoding a signed list by positive continued fraction quotients

The sign is set by the parity of the number of connectors. The two
initial quotients are reserved for a separate frequency which cancels
the extra complete periods in the long-prefix construction.
-/

namespace Approx.Translation
set_option autoImplicit false
open Lookup

variable {N K V : ℕ}

def connect (N d r : ℕ) : ℕ :=
  if d%N < r%N then r%N-d%N else N+r%N-d%N

theorem connect_ok (hN : 0 < N) (d r : ℕ) :
    0 < connect N d r ∧ connect N d r ≤ N ∧ d+connect N d r ≡ r [MOD N] := by
  have hd := Nat.mod_lt d hN
  have hr := Nat.mod_lt r hN
  unfold connect
  split
  · next h =>
    refine ⟨by omega, by omega, ?_⟩
    apply ((Nat.mod_modEq d N).symm.add_right _).trans
    rw [Nat.add_sub_of_le h.le]
    exact Nat.mod_modEq r N
  · refine ⟨by omega, by omega, ?_⟩
    apply ((Nat.mod_modEq d N).symm.add_right _).trans
    rw [Nat.add_sub_of_le (by omega : d%N ≤ N+r%N)]
    have h : N ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa using h.add (Nat.mod_modEq r N)

/-- The numerator determining the original denominator from this state. -/
def total (qs : List ℕ) (p r : ℕ) : ℕ := (den qs).b * r + (den qs).a * p

theorem total_step (q : ℕ) (qs : List ℕ) (p r : ℕ) :
    total (q::qs) p r = total qs r (p+q*r) := by
  simp only [total, den, addQ]
  ring

theorem total_mod (qs : List ℕ) {p r p' r' : ℕ}
    (hp : p ≡ p' [MOD N]) (hr : r ≡ r' [MOD N]) :
    total qs p r ≡ total qs p' r' [MOD N] :=
  (hr.mul_left _).add (hp.mul_left _)

def sample (N : ℕ) (qs : List ℕ) (p r t : ℕ) : ℚ :=
  waves N qs (r*((t : ℚ)/N)) (p*((t : ℚ)/N))

theorem phase_mod (hN : 0 < N) {r r' : ℕ} (h : r ≡ r' [MOD N]) (t : ℕ) :
    ∃ u : ℤ, r'*((t : ℚ)/N) = r*((t : ℚ)/N)+u := by
  obtain ⟨u,hu⟩ := h.dvd
  refine ⟨u*t, ?_⟩
  have hx : (r' : ℚ)-r=N*(u : ℚ) := by exact_mod_cast hu
  rw [Int.cast_mul,Int.cast_natCast, show (r' : ℚ) = r+N*(u : ℚ) by linarith only [hx]]
  have hq := (pos_cast hN).ne'
  field_simp

theorem sample_mod (hN : 0 < N) (qs : List ℕ) {p r p' r' : ℕ}
    (hp : p ≡ p' [MOD N]) (hr : r ≡ r' [MOD N]) (t : ℕ) :
    sample N qs p r t = sample N qs p' r' t := by
  obtain ⟨u,hu⟩ := phase_mod hN hp t
  obtain ⟨v,hv⟩ := phase_mod hN hr t
  unfold sample
  rw [hu, hv, waves_periodic]

theorem sample_step (N q : ℕ) (qs : List ℕ) (p r t : ℕ) :
    sample N (q::qs) p r t =
      keep N q (r*((t : ℚ)/N)) - sample N qs r (p+q*r) t := by
  simp only [sample,waves,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]

theorem sample_link (hN : 0 < N) (qs : List ℕ) (d r t : ℕ) :
    sample N (connect N d r::qs) d 1 t = -sample N qs 1 r t := by
  rw [sample_step,mul_one,sample_mod hN qs (Nat.ModEq.refl 1) (connect_ok hN d r).2.2]
  have h := (connect_ok hN d r).2.1
  rw [keep, ite_eq_right (by omega),zero_sub]

theorem total_link (hN : 0 < N) (qs : List ℕ) (d r : ℕ) :
    total (connect N d r::qs) d 1 ≡ total qs 1 r [MOD N] := by
  rw [total_step,mul_one]
  exact total_mod qs (Nat.ModEq.refl _) (connect_ok hN d r).2.2

structure Tone where
  rate : ℕ
  mag : ℕ
  positive : Bool

def signed (e : Bool) : ℚ := if e then 1 else -1

theorem signed_neg (e : Bool) : signed (!e) = - signed e := by
  cases e <;> norm_num [signed]

def synth (N : ℕ) (t : ℕ) : List Tone → ℚ
  | [] => 0
  | a::as => signed a.positive * (a.mag+1 : ℚ)*bern (a.rate*((t : ℚ)/N)) + synth N t as

def encode (N K : ℕ) : List Tone → ℕ → Bool → List ℕ
  | [], d, _ => [connect N d (N-2)]
  | a::as, d, e =>
    let tail := (K*(a.mag+1)) :: encode N K as a.rate (!a.positive)
    if e = a.positive then connect N d 1 :: connect N 1 a.rate :: tail
    else connect N d a.rate :: tail

theorem encode_short (N K : ℕ) (as : List Tone) (d : ℕ) (e : Bool) :
    (encode N K as d e).length ≤ 3*as.length+1 := by
  induction as generalizing d e with
  | nil => simp [encode]
  | cons a as ih =>
    have h := ih a.rate (!a.positive)
    simp only [encode]
    split <;> simp only [List.length_cons] <;> omega

theorem encode_pos (hN : 0 < N) (hK : 0 < K) (as : List Tone) (d : ℕ) (e : Bool) :
    ∀ q ∈ encode N K as d e, 0 < q := by
  induction as generalizing d e with
  | nil => simpa [encode] using (connect_ok hN d (N-2)).1
  | cons a as ih =>
    have hm := Nat.mul_pos hK (Nat.succ_pos a.mag)
    simp only [encode]
    split <;> simp only [List.forall_mem_cons]
    · exact ⟨(connect_ok hN _ _).1,(connect_ok hN _ _).1,hm,ih _ _⟩
    · exact ⟨(connect_ok hN _ _).1,hm,ih _ _⟩

theorem chosen_mod (hK : N ∣ K) (a : Tone) :
    1 + K*(a.mag+1)*a.rate ≡ 1 [MOD N] := by
  have h : K*(a.mag+1)*a.rate ≡ 0 [MOD N] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hK _) _)
  simpa using h.add_left 1

theorem encode_total (hN : 3 ≤ N) (hK : N ∣ K) (as : List Tone) (d : ℕ) (e : Bool) :
    total (encode N K as d e) d 1 ≡ N-1 [MOD N] := by
  have hn : 0 < N := by omega
  induction as generalizing d e with
  | nil =>
    refine (total_link hn [] d (N-2)).trans ?_
    simp only [total,den,one_mul]
    rw [show N-2+1 = N-1 by omega]
  | cons a as ih =>
    let qs := encode N K as a.rate (!a.positive)
    have hh : total (K*(a.mag+1)::qs) 1 a.rate ≡ N-1 [MOD N] := by
      rw [total_step]
      exact (total_mod qs (Nat.ModEq.refl _) (chosen_mod hK a)).trans (ih _ _)
    simp only [encode]
    split
    · exact (total_link hn _ _ 1).trans ((total_link hn _ _ _).trans hh)
    · exact (total_link hn _ _ _).trans hh

theorem sample_chosen (hN : 0 < N) (hK : N ∣ K) (hk : 3*N < K)
    (a : Tone) (qs : List ℕ) (t : ℕ) :
    sample N (K*(a.mag+1)::qs) 1 a.rate t =
      (K : ℚ)*(a.mag+1)*bern (a.rate*((t : ℚ)/N)) - sample N qs a.rate 1 t := by
  have hq := hk.trans_le (Nat.le_mul_of_pos_right K (Nat.succ_pos a.mag))
  rw [sample_step, sample_mod hN qs (Nat.ModEq.refl a.rate) (chosen_mod hK a),keep,ite_eq_left hq,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem encode_sample (hN : 0 < N) (hK : N ∣ K) (hk : 3*N < K)
    (as : List Tone) (d : ℕ) (e : Bool) (t : ℕ) :
    sample N (encode N K as d e) d 1 t = signed e*K*synth N t as := by
  induction as generalizing d e with
  | nil =>
    rw [encode, sample_link hN,synth,mul_zero]
    simp [sample,waves]
  | cons a as ih =>
    simp only [encode,synth]
    split
    · next he =>
      rw [sample_link hN, sample_link hN, sample_chosen hN hK hk, ih, signed_neg, he]
      cases a.positive <;> norm_num [signed] <;> ring
    · next he =>
      rw [sample_link hN, sample_chosen hN hK hk, ih, signed_neg]
      have he' : e = !a.positive := (show ∀ x y : Bool, ¬x=y → x=(!y) by decide) _ _ he
      rw [he', signed_neg]
      cases a.positive <;> norm_num [signed] <;> ring

def program (N K V : ℕ) (as : List Tone) : List ℕ :=
  (V*N)::1::encode N K as 0 true

theorem program_short (N K V : ℕ) (as : List Tone) :
    (program N K V as).length ≤ 3*as.length+3 := by
  simp only [program,List.length_cons]
  have h := encode_short N K as 0 true
  omega

theorem program_pos (hN : 0 < N) (hK : 0 < K) (hV : 0 < V) (as : List Tone) :
    ∀ q ∈ program N K V as, 0 < q := by
  simp only [program,List.forall_mem_cons]
  exact ⟨Nat.mul_pos hV hN, by decide, encode_pos hN hK _ _ _⟩

theorem program_slope (hV : 3 < V) (N K : ℕ) (as : List Tone) :
    let p := den (program N K V as)
    V*N ≤ p.b ∧ 2*N*p.a < p.b := by
  let qs := 1::encode N K as 0 true
  have h := den_good qs
  have hq : 2*N ≤ V*N := Nat.mul_le_mul_right N (by omega)
  change V*N ≤ (den qs).a+V*N*(den qs).b ∧
    2*N*(den qs).b < (den qs).a+V*N*(den qs).b
  exact ⟨(Nat.le_mul_of_pos_right _ h.2.1).trans (Nat.le_add_left _ _),
    (Nat.mul_le_mul_right _ hq).trans_lt (Nat.lt_add_of_pos_left h.1)⟩

theorem program_total (hN : 3 ≤ N) (hK : N ∣ K) (V : ℕ) (as : List Tone) :
    (den (program N K V as)).b ≡ N-1 [MOD N] := by
  have h : V*N ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  rw [show (den (program N K V as)).b = total (program N K V as) 0 1 by simp [total],
    program,total_step,zero_add,mul_one]
  apply (total_mod _ (Nat.ModEq.refl _) h).trans
  rw [total_step,mul_zero,add_zero]
  exact encode_total hN hK as 0 true

theorem program_sample (hN : 0 < N) (hK : N ∣ K) (hk : 3*N < K) (hV : 3 < V)
    (as : List Tone) (t : ℕ) :
    waves N (program N K V as) ((t : ℚ)/N) 0 =
      (V : ℚ)*N*bern ((t : ℚ)/N)+K*synth N t as := by
  have h : V*N ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hv := Nat.mul_lt_mul_of_pos_right hV hN
  rw [show waves N (program N K V as) ((t : ℚ)/N) 0 =
      sample N (program N K V as) 0 1 t by simp [sample],
      program, sample_step, zero_add, mul_one,
      sample_mod hN _ (Nat.ModEq.refl 1) h, sample_step, mul_zero, add_zero,
      encode_sample hN hK hk, keep, ite_eq_left hv, keep, ite_eq_right (by omega)]
  simp [signed]

theorem program_entry (hN : 0 < N) (hK : N ∣ K) (hk : 3*N < K) (hV : 3 < V)
    (as : List Tone) (t : ℕ) :
    entry N (program N K V as) ((t : ℚ)/N) =
      (V : ℚ)*N*(bern (((t : ℚ)+1)/N) - bern ((t : ℚ)/N)) +
      K*(synth N (t+1) as - synth N t as) := by
  rw [entry, ← add_div, ← Nat.cast_succ, program_sample hN hK hk hV,
    program_sample hN hK hk hV, Nat.cast_succ]
  ring

end Approx.Translation
