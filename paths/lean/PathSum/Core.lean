import PathSum.Split

namespace PathSum
set_option autoImplicit false

variable {b C l r t : ℕ} {v w : Quad}

theorem recover_product (h : basic b C l r) (ht : oriented b C l r t) :
    ∃ v : Quad, core b C l r v ∧ r*v.V = t := by
  obtain ⟨hp,hs,hd,⟨V,e₁⟩,⟨U,e₂⟩⟩ := ht
  have hu : 0 < U := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at e₂; omega)
  have hv : 0 < V := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at e₁; omega)
  have hc : b ∣ U*V := by
    apply h.2.2.2.2.dvd_of_dvd_mul_left
    rw [show l*r*(U*V)=r*V*(l*U) by ring,←e₁,←e₂]
    exact hd
  obtain ⟨v,a,e,f,g⟩ := split_exists h.1 hu hv hc
  refine ⟨v,⟨a,?_,g⟩,?_⟩
  · rw [e,f,←e₁,←e₂]
    omega
  · rw [f,←e₁]

theorem unique_product (h : basic b C l r) (hv : core b C l r v) (hw : core b C l r w)
    (he : r*v.V = r*w.V) : v = w := by
  have hU : v.U = w.U := by
    apply Nat.eq_of_mul_eq_mul_left h.2.1
    have hc := hv.2.1
    have hc' := hw.2.1
    omega
  have hV : v.V = w.V := Nat.eq_of_mul_eq_mul_left h.2.2.1 he
  obtain ⟨h₁,h₂⟩ := forced_factors h hv
  obtain ⟨h₃,h₄⟩ := forced_factors h hw
  rw [hU] at h₁
  rw [hV] at h₂
  have hx := h₁.symm.trans h₃
  have hy := h₂.symm.trans h₄
  have ha : v.a = w.a := by
    unfold Quad.U at hU
    rw [hx] at hU
    exact Nat.eq_of_mul_eq_mul_right hw.1.2.1 hU
  have hd : v.d = w.d := by
    unfold Quad.V at hV
    rw [hy] at hV
    exact Nat.eq_of_mul_eq_mul_left hw.1.2.2.1 hV
  cases v
  cases w
  simp only [Quad.mk.injEq]
  exact ⟨ha,hx,hy,hd⟩

def readout (h : basic b C l r) (x : {v : Quad // core b C l r v}) :
    {t : ℕ // oriented b C l r t} :=
  ⟨r*x.val.V,core_range x.property h⟩

theorem split : splitLaw := by
  intro b C l r h
  have hb : Function.Bijective (readout h) := by
    constructor
    · intro x y e
      exact Subtype.ext (unique_product h x.property y.property (congrArg Subtype.val e))
    · intro z
      obtain ⟨v,hv,e⟩ := recover_product h z.property
      exact ⟨⟨v,hv⟩,Subtype.ext e⟩
  exact ⟨(Equiv.ofBijective (readout h) hb).symm⟩

end PathSum
