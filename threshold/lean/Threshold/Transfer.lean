import Threshold.Block

/-! A full block of amounts, with an injection at all later amounts. -/

namespace Threshold
set_option autoImplicit false
open Finset

variable {N r a b c M u t m : ℤ}

def put (N r a b u m : ℤ) (p : Site) : Coins :=
  (m-b*p.2-a*p.1, column N r u p, p.1)

theorem put_injective (hn : 0 < N) (r a b u m : ℤ) :
    Function.Injective (put N r a b u m) := by
  rintro ⟨v,y⟩ ⟨v',y'⟩ h
  simp only [put,column,Prod.mk.injEq] at h
  have eq := h.2.2
  rw [eq] at h
  have ey : N*y = N*y' := by omega
  rw [eq,mul_left_cancel₀ hn.ne' ey]

theorem put_mem (hn : 0 < N) (hr : 0 ≤ r) (hb : 0 < b) (hc : 0 < c)
    (he : c = third N r a b) (hu : 0 ≤ u)
    (ht : bottom N c M ≤ t) (hm : t-b*u=N*m)
    (p : Site) (hp : p ∈ sites N r b c M u) :
    put N r a b u m p ∈ coins N b c t := by
  obtain ⟨h₁,h₂,h₃⟩ := (site_mem hn hr hb hc hu p).mp hp
  rw [coin_mem hn hb hc]
  simp only [put]
  have h : N*(m-b*p.2-a*p.1) + b*column N r u p + c*p.1 = t := by
    rw [he,third,column]
    linarith
  refine ⟨?_,h₂,h₁,h⟩
  by_contra! bad
  have h' := mul_le_mul_of_nonneg_left (show m-b*p.2-a*p.1 ≤ -1 by omega) hn.le
  unfold bottom at ht
  linarith

theorem decode (hn : 0 < N) (hr : 0 ≤ r) (hb : 0 < b) (hc : 0 < c)
    (he : c = third N r a b) (hcop : IsCoprime b N)
    (hu : 0 ≤ u) (ht : t ≤ c*M) (hm : t-b*u=N*m)
    (x : Coins) (hx : x ∈ coins N b c t) :
    ∃ p ∈ sites N r b c M u, put N r a b u m p = x := by
  rcases x with ⟨h,w,v⟩
  rw [coin_mem hn hb hc] at hx
  simp only at hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  have eq := h₄
  rw [he,third] at eq
  have hv : N ∣ w+r*v-u := by
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨m-h-a*v,?_⟩
    linarith
  obtain ⟨y,hy⟩ := hv
  have hw : column N r u (v,y) = w := by
    simp only [column]
    omega
  refine ⟨(v,y),?_,?_⟩
  · rw [site_mem hn hr hb hc hu,hw]
    exact ⟨h₃,h₂,by
      change b*w+c*v ≤ c*M
      linarith [mul_nonneg hn.le h₁]⟩
  · simp only [put,hw,Prod.mk.injEq,and_true]
    apply mul_left_cancel₀ hn.ne'
    linarith [congrArg (fun k : ℤ => b*k) hy]

theorem equality (hn : 0 < N) (hr : 0 ≤ r) (hb : 0 < b) (hc : 0 < c)
    (he : c = third N r a b) (hcop : IsCoprime b N) (hu : 0 ≤ u) (M : ℤ) :
    (sites N r b c M u).card = (coins N b c (block N b c M u)).card := by
  obtain ⟨ht,ht',m,hm⟩ := representative hn b c M u
  refine card_bij (fun p _ => put N r a b u m p) (put_mem hn hr hb hc he hu ht hm) ?_ ?_
  · exact fun _ _ _ _ e => put_injective hn r a b u m e
  · intro x hx
    obtain ⟨p,hp,h⟩ := decode hn hr hb hc he hcop hu ht' hm x hx
    exact ⟨p,hp,h⟩

theorem later (hn : 0 < N) (hr : 0 ≤ r) (hb : 0 < b) (hc : 0 < c)
    (he : c = third N r a b) (hcop : IsCoprime b N) (ht : bottom N c M ≤ t) :
    ∃ u : ℤ, 0 ≤ u ∧ u < N ∧
      (sites N r b c M u).card ≤ (coins N b c t).card := by
  obtain ⟨u,hu,hu',m,hm⟩ := residues hn hcop t
  refine ⟨u,hu,hu',card_le_card_of_injOn (put N r a b u m) ?_ ?_⟩
  · exact fun p hp => put_mem hn hr hb hc he hu ht hm p hp
  · exact (put_injective hn r a b u m).injOn

theorem solution : statement := by
  intro N r a b M hn hr hb _ hcop c hc
  have he : c = third N r a b := rfl
  refine ⟨fun u hu _ => equality hn hr hb hc he hcop hu M,?_⟩
  intro k
  constructor
  · rintro ⟨u,hu,_,hs⟩
    rw [equality hn hr hb hc he hcop hu M] at hs
    exact ⟨_,(representative hn b c M u).1,hs⟩
  · rintro ⟨t,ht,hc'⟩
    obtain ⟨u,hu,hu',hle⟩ := later hn hr hb hc he hcop ht
    exact ⟨u,hu,hu',lt_of_le_of_lt hle hc'⟩

end Threshold
