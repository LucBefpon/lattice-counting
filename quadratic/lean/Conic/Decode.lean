import Mathlib.Tactic.Choose
import Conic.Shape
import Conic.Block

namespace Conic
set_option autoImplicit false
open Finset

variable {k n : ℕ} {G : Gr n} {D : Book k n} {x : Point k} {v : Choice k n}
variable {r : Pos k → ℤ}

theorem each (hx : feasible D x) (i : Pos k) : (x i).1 * (x i).2 ≤ value x :=
  single_le_sum (f:=fun j => (x j).1*(x j).2)
    (fun j _ => mul_nonneg (hx.1 j).1.le (hx.1 j).2.1.le) (mem_univ i)

theorem select (h : Ready G D) (hx : feasible D x) (hs : value x ≤ upper D)
    (i : Pos k) : ∃ u : Fin n, ∃ t : ℤ, 0 < t ∧
    (x i).1 = t * first (D.b i) (index u) ∧ (x i).2 = t * D.p i (index u+1) := by
  obtain ⟨hx1,hx2,hg⟩ := hx.1 i
  have hb := (each hx i).trans hs
  have hv := h.chart i
  have ll : 4 * |(x i).1 * (x i).2| < D.b i 0 := by
    rw [abs_of_pos (mul_pos hx1 hx2)]
    linarith only [hb,h.cutoff i]
  obtain ⟨j,hj,t,ht,e₁,e₂⟩ := on_line hv hx1.ne' hx2.ne' hg ll
  have hpos : 0 < t := pos_of_mul_pos_left (e₂ ▸ hx2) (init hv hj.le).2.1.le
  have hei : ∃ u : Fin n, j = index u := by
    by_contra he
    have hn := h.skip i j hj (fun u hu => he ⟨u,hu⟩)
    have h1 : 1 ≤ t^2 := pow_pos hpos 2
    have h2 : price (D.b i) (D.p i) j ≤ t^2 * price (D.b i) (D.p i) j :=
      le_mul_of_one_le_left (priced hv hj).1.le h1
    have he' : |(x i).1 * (x i).2| = t^2 * price (D.b i) (D.p i) j := by
      rw [e₁,e₂,abs_mul,abs_mul,abs_mul,←next,left_abs hv hj.le,abs_of_pos hpos,
        abs_of_pos (init hv hj.le).2.1,price]
      ring
    rw [abs_of_pos (mul_pos hx1 hx2)] at he'
    exact (not_lt.mpr hb) ((hn.trans_le h2).trans_eq he'.symm)
  obtain ⟨u,rfl⟩ := hei
  exact ⟨u,t,hpos,e₁,e₂⟩

theorem select_all (h : Ready G D) (hx : feasible D x) (hs : value x ≤ upper D) :
    ∃ v r, along D x v r := by
  have hh := select h hx hs
  choose v r hr using hh
  exact ⟨v,r,hr⟩

theorem small_scale (h : Ready G D) (hx : feasible D x) (hs : value x ≤ upper D)
    (a : along D x v r) (i : Pos k) : r i < D.C := by
  by_contra! e
  have hh := (each hx i).trans hs
  rw [local_product a i] at hh
  have hl : D.C^2 ≤ r i^2 := by nlinarith only [h.digit,e]
  have hp := (priced (h.chart i) (index_lt (v i))).1
  exact (h.step i (v i)).not_ge ((mul_le_mul_of_nonneg_right hl hp.le).trans hh)

noncomputable def reduced (G : Gr n) (D : Book k n) (v : Choice k n) (r : Pos k → ℤ)
    (i : Pos k) : ℤ := r i * (↑(global D.P / mass G D.P (site v i) : ℕ) : ℤ)

theorem residue (h : Ready G D) (a : along D x v r) (i : Pos k) :
    (x i).2 ≡ reduced G D v r i [ZMOD D.M^k] := by
  rw [(a i).2.2]
  exact (h.residue i (v i)).mul_left _

theorem cleared (G : Gr n) (D : Book k n) (v : Choice k n) (r : Pos k → ℤ)
    (i : Pos k) : reduced G D v r i * (mass G D.P (site v i) : ℤ) =
       r i * (global D.P : ℤ) := by
  rw [reduced,mul_assoc,←Nat.cast_mul,Nat.div_mul_cancel (global_factor G D.P (site v i))]

theorem small_digits (h : Ready G D) (hx : feasible D x) (hs : value x ≤ upper D)
    (a : along D x v r) (i j : Pos k) :
    |reduced G D v r i - reduced G D v r j| < D.M := by
  have hc (u : Pos k) : 0 ≤ reduced G D v r u ∧
      reduced G D v r u ≤ D.C*(global D.P : ℤ) := by
    unfold reduced
    have h1 : (↑(global D.P / mass G D.P (site v u) : ℕ) : ℤ) ≤ (global D.P : ℤ) := by
      exact_mod_cast Nat.div_le_self _ _
    exact ⟨mul_nonneg (a u).1.le (by positivity),
      mul_le_mul (small_scale h hx hs a u).le h1 (by positivity) h.digit.le⟩
  obtain ⟨h1,h2⟩ := hc i
  obtain ⟨h3,h4⟩ := hc j
  exact abs_lt.mpr ⟨by linarith only [h1,h2,h4,h.radix],by linarith only [h2,h3,h4,h.radix]⟩

theorem forced (h : Ready G D) (hx : feasible D x) (hs : value x ≤ upper D)
    (a : along D x v r) : ∃ t : ℤ, 0 < t ∧ ratio G D v r t := by
  have hq : (global D.P : ℤ) ≠ 0 := by exact_mod_cast h.population.ne'
  obtain ⟨t,_,ht⟩ :=
    block_sync (fun i => mass G D.P (site v i)) r (fun i => (x i).2)
      (reduced G D v r) h.modulus hq
      (fun i => ⟨h.mass _,(a i).1.ne',cleared G D v r i⟩) (residue h a)
      (small_digits h hx hs a) hx.2
  have hp := mul_pos (a 0).1 (h.g v)
  have hr : ratio G D v r t := ht
  rw [hr 0] at hp
  exact ⟨t,pos_of_mul_pos_left hp (by positivity),hr⟩

end Conic
