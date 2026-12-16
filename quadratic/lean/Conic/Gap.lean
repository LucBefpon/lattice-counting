import Conic.Decode

namespace Conic
set_option autoImplicit false
open Finset

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k} {v : Choice k n}
variable {r : Pos k → ℤ} {t : ℤ}

theorem charge_lo (h : Ready G D) (v : Choice k n) (a : Site k n) :
    3 * D.W * (total D.P v : ℤ)^2 ≤ 4 * amount G D a := by
  have hw := h.scale
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (sizes h v).2 2) (by positivity)).trans (h.lower a)

theorem charge_hi (h : Ready G D) (v : Choice k n) (a : Site k n) :
    2 * amount G D a ≤ 3 * D.W * (total D.P v : ℤ)^2 := by
  have hw := h.scale
  exact (h.higher a).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (sizes h v).1 2) (by positivity))

theorem one_copy (h : Ready G D) (hv : clique G v)
    (a : along D x v r) (b : ratio G D v r 1) : value x ≤ budget D := by
  have hw := h.scale
  have eq := exact_factor h.coprime hv
  have ht := h.g v
  rw [eq] at ht
  have hh (i : Pos k) : (x i).1 * (x i).2 ≤ 2*D.W := by
    have hc := scaled a b i
    rw [eq,one_pow,one_mul] at hc
    have hp : 0 < (total D.P v : ℤ)^2 := pow_pos ht 2
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc,charge_hi h v (site v i),mul_pos hw hp]
  calc
    _ ≤ ∑ _i : Pos k, 2*D.W := sum_le_sum fun i _ => hh i
    _ = _ := by simp [budget,Pos]; ring

theorem multiple (h : Ready G D) (hv : clique G v)
    (a : along D x v r) (b : ratio G D v r t) (ht : 2 ≤ t) : budget D < value x := by
  have hw := h.scale
  have eq := exact_factor h.coprime hv
  have he := h.g v
  rw [eq] at he
  have hq : 4 ≤ t^2 := by nlinarith only [ht]
  have hh (i : Pos k) : 3*D.W ≤ (x i).1 * (x i).2 := by
    have hc := scaled a b i
    rw [eq] at hc
    have hp : 0 < (total D.P v : ℤ)^2 := pow_pos he 2
    have ha : 0 ≤ amount G D (site v i) := by
      linarith only [charge_lo h v (site v i),mul_pos hw hp]
    exact le_of_mul_le_mul_right
      ((charge_lo h v (site v i)).trans ((mul_le_mul_of_nonneg_right hq ha).trans_eq hc.symm)) hp
  calc
    _ < ∑ _i : Pos k, 3*D.W := by
      simp [budget,Pos]
      nlinarith only [hw,Nat.cast_nonneg (α:=ℤ) k]
    _ ≤ _ := sum_le_sum fun i _ => hh i

theorem loss (h : Ready G D) (hv : ¬clique G v) :
    4 * upper D * (shared G D.P v : ℤ)^2 <
       3 * D.W * (total D.P v : ℤ)^2 := by
  have hl : (D.L : ℤ) * (shared G D.P v : ℤ) < (total D.P v : ℤ) := by
    exact_mod_cast missing h.coprime (fun j => (h.bounds j).1) hv
  have hp : ((D.L : ℤ) * (shared G D.P v : ℤ))^2 ≤ (total D.P v : ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) hl.le 2
  have hw := h.scale
  have hr := h.large
  have hg : 0 < (shared G D.P v : ℤ)^2 := pow_pos (h.g v) _
  have hh : 0 < (D.L : ℤ) := by exact_mod_cast h.lo
  have ht : 0 < (D.L : ℤ)^2 := pow_pos hh _
  have hb := mul_lt_mul_of_pos_right h.gap (mul_pos hw hg)
  have hc := mul_le_mul_of_nonneg_left hp hw.le
  have hd := mul_pos ht (mul_pos hw hg)
  unfold upper budget
  linarith only [hb,hc,hd]

theorem successful (h : Ready G D) (hx : feasible D x) (hs : value x ≤ upper D)
    (a : along D x v r) (b : ratio G D v r t) (ht : 0 < t) : clique G v := by
  by_contra hv
  have hc := scaled a b 0
  have hp : 0 < (shared G D.P v : ℤ)^2 := pow_pos (h.g v) _
  have he := mul_le_mul_of_nonneg_right ((each hx 0).trans hs) hp.le
  have hb : 1 ≤ t^2 := pow_pos ht _
  have hw := h.scale
  have hh : 0 ≤ 3 * D.W * (total D.P v : ℤ)^2 := by positivity
  have ha : 0 ≤ amount G D (site v 0) := by linarith only [hh,charge_lo h v (site v 0)]
  linarith only [loss h hv,charge_lo h v (site v 0),le_mul_of_one_le_left ha hb,he,hc]

theorem recovered (h : Ready G D) (hx : feasible D x) (hs : value x ≤ budget D) :
    ∃ v r, clique G v ∧ along D x v r ∧ ratio G D v r 1 := by
  have hu := hs.trans h.cap
  obtain ⟨v,r,a⟩ := select_all h hx hu
  obtain ⟨t,ht,b⟩ := forced h hx hu a
  have hc := successful h hx hu a b ht
  have he : t = 1 := by
    by_contra hn
    exact hs.not_gt (multiple h hc a b (by omega))
  subst t
  exact ⟨v,r,hc,a,b⟩

theorem infeasible (h : Ready G D) (hno : ¬∃ v : Choice k n, clique G v)
    (x : Point k) (hx : feasible D x) : upper D < value x := by
  by_contra! hs
  obtain ⟨v,r,a⟩ := select_all h hx hs
  obtain ⟨t,ht,b⟩ := forced h hx hs a
  exact hno ⟨v,successful h hx hs a b ht⟩

end Conic
