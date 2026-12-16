import Four.Active

/-! Normalized coefficients for two positive generators. -/
namespace Four
set_option autoImplicit false

structure Pair (a b : ℤ) where
  g : ℤ
  A : ℤ
  B : ℤ
  hg : 0 < g
  ha : 0 < A
  hb : 0 < B
  left : a = g * A
  right : b = g * B
  cop : IsCoprime A B

variable {a b p A B t : ℤ}

theorem pairs (ha : 0 < a) (hb : 0 < b) : Nonempty (Pair a b) := by
  let g : ℤ := a.gcd b
  obtain ⟨A,ea⟩ := Int.gcd_dvd_left a b
  obtain ⟨B,eb⟩ := Int.gcd_dvd_right a b
  change a = g * A at ea
  change b = g * B at eb
  have hg : 0 < g := by
    have he : 0 ≤ g := Int.natCast_nonneg _
    rcases he.eq_or_lt with e|h
    · rw [← e,zero_mul] at ea
      exact (ha.ne' ea).elim
    exact h
  have hA : 0 < A := pos_of_mul_pos_right (ea ▸ ha) hg.le
  have hB : 0 < B := pos_of_mul_pos_right (eb ▸ hb) hg.le
  refine ⟨⟨g,A,B,hg,hA,hB,ea,eb,a.gcdA b,a.gcdB b,?_⟩⟩
  apply mul_left_cancel₀ hg.ne'
  calc
    g * (a.gcdA b * A + a.gcdB b * B) = (g*A)*a.gcdA b + (g*B)*a.gcdB b := by ring
    _ = g * 1 := by rw [← ea,← eb,mul_one]; exact (Int.gcd_eq_gcd_ab a b).symm

theorem divide_pair (hb : 0 < b) (cop : IsCoprime a b) (t : ℤ) :
    ∃ u v : ℤ, 0 ≤ u ∧ u < b ∧ t = a*u+b*v := by
  obtain ⟨r,s,e⟩ := cop
  have h := Int.emod_add_mul_ediv (r*t) b
  refine ⟨(r*t)%b,s*t+a*((r*t)/b),Int.emod_nonneg _ hb.ne',?_,?_⟩
  · have := Int.emod_lt (r*t) hb.ne'
    omega
  · calc
      t = (r*a+s*b)*t := by rw [e,one_mul]
      _ = a*(r*t)+b*(s*t) := by ring
      _ = a*((r*t)%b+b*((r*t)/b)) + b*(s*t) := by rw [h]
      _ = _ := by ring

theorem normalize (d : Pair a b) (ht : d.g ∣ t) :
    ∃ u v : ℤ, 0 ≤ u ∧ u < d.B ∧ t = a*u+b*v := by
  obtain ⟨w,hw⟩ := ht
  obtain ⟨u,v,hu,hb,e⟩ := divide_pair d.hb d.cop w
  refine ⟨u,v,hu,hb,?_⟩
  rw [hw,e,mul_add,← mul_assoc,← mul_assoc,← d.left,← d.right]

theorem Pair.cross (d : Pair a b) : a*d.B = b*d.A := by
  calc
    a*d.B = (d.g*d.A)*d.B := congrArg (· * d.B) d.left
    _ = (d.g*d.B)*d.A := by ring
    _ = b*d.A := congrArg (· * d.A) d.right.symm

def Pair.rev (d : Pair a b) : Pair b a :=
  ⟨d.g,d.B,d.A,d.hg,d.hb,d.ha,d.right,d.left,d.cop.symm⟩

theorem Pair.min (d : Pair a b) (hp : 0 < p) (h : b ∣ a*p) : d.B ≤ p := by
  obtain ⟨r,hr⟩ := h
  apply Int.le_of_dvd hp
  apply d.cop.symm.dvd_of_dvd_mul_left
  refine ⟨r,?_⟩
  apply mul_left_cancel₀ d.hg.ne'
  rw [← mul_assoc,← mul_assoc,d.left.symm,d.right.symm]
  exact hr

def Two (a b t : ℤ) := ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ a*x+b*y=t

theorem Pair.mixed (d : Pair a b) (h : d.g ∣ t)
    (hp : ¬ Two a b t) (hn : ¬ Two a b (-t)) :
    ∃ u v : ℤ, 0 < u ∧ u < d.B ∧ 0 < v ∧ v < d.A ∧ t = a*u-b*v := by
  obtain ⟨u,v,hu,hb,e⟩ := normalize d h
  have hv : v < 0 := by
    by_contra! g
    exact hp ⟨u,v,hu,g,e.symm⟩
  have hu' : 0 < u := by
    by_contra! g
    have eu : u=0 := by omega
    exact hn ⟨0,-v,le_refl 0,by omega,by rw [e,eu]; ring⟩
  have ha : -v < d.A := by
    by_contra! g
    exact hn ⟨d.B-u,-v-d.A,by omega,by omega,by linarith [d.cross]⟩
  exact ⟨u,-v,hu',hb,by omega,ha,by rw [e]; ring⟩

theorem Pair.positive (d : Pair a b) (ht : 0 < t) (hn : ¬ Two d.A d.B t) :
    ∃ r s : ℤ, 0 < r ∧ r < d.B ∧ 0 < s ∧ s < d.A ∧ t = d.A*r - d.B*s := by
  let e : Pair d.A d.B := ⟨1,d.A,d.B,by decide,d.ha,d.hb,(one_mul _).symm,(one_mul _).symm,d.cop⟩
  have hm : ¬ Two d.A d.B (-t) := by
    rintro ⟨x,y,hx,hy,he⟩
    have := add_nonneg (mul_nonneg d.ha.le hx) (mul_nonneg d.hb.le hy)
    omega
  exact e.mixed (one_dvd t) hn hm

end Four
