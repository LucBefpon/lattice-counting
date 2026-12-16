import Conic.Equal

namespace Conic
set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {G : Gr n} {D : Book k n} {E : Form k} {w : WithSlack k}

theorem penalty (w : WithSlack k) (E : Form k) : value w.1 ≤ quadratic E w :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem zero_penalty (he : linear E w.1 = E.N * w.2) : quadratic E w = value w.1 := by
  rw [quadratic,he,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem separated_penalty {a r : ℤ} (hr : 0 < r) (ha : a ≠ 0) :
    r < ((r+1)*a)^2 := by
  have hp : 1 ≤ a^2 := sq_pos_of_ne_zero ha
  rw [mul_pow]
  exact lt_of_lt_of_le (show r < (r+1)^2 by nlinarith)
    (le_mul_of_one_le_right (sq_nonneg _) hp)

theorem interior (hb : box E w) : strictly w.1 :=
  fun i => ⟨(hb.1 i).1,(hb.1 i).2.2.1⟩

theorem forced_zero (h : Ready G D) (hb : box (packet D) w)
    (hu : quadratic (packet D) w ≤ upper D) :
    linear (packet D) w.1 = (packet D).N * w.2 := by
  by_contra hn
  have hs := separated_penalty h.upper_pos (sub_ne_zero.mpr hn)
  exact hs.not_ge ((le_add_of_nonneg_left (baseline (interior hb))).trans hu)

theorem in_box (h : Ready G D) (hd : disjoint D) (hb : box (packet D) w)
    (hu : quadratic (packet D) w ≤ upper D) :
    feasible D w.1 := by
  exact (to_system h hd).mpr ⟨interior hb,w.2,forced_zero h hb hu⟩

def extract (h : Ready G D) (hd : disjoint D) (u : Sublevel D) : Small D :=
  ⟨u.val.1,in_box h hd u.property.1 (u.property.2.trans h.cap),
   (penalty _ _).trans u.property.2⟩

theorem box_exact (h : Ready G D) (hd : disjoint D) : Function.Bijective (extract h hd) := by
  constructor
  · intro u v huv
    have he : u.val.1 = v.val.1 := congrArg Subtype.val huv
    apply Subtype.ext
    refine Prod.ext he ?_
    have hz := forced_zero h u.property.1 (u.property.2.trans h.cap)
    rw [he] at hz
    exact mul_left_cancel₀ h.good.1.ne'
      (hz.symm.trans (forced_zero h v.property.1 (v.property.2.trans h.cap)))
  · intro x
    have hb := within h x.property.1 x.property.2
    obtain ⟨hx,z,hz⟩ := (to_system h hd).mp x.property.1
    obtain ⟨hp,hu⟩ := interval h hx hb hz
    have hr := h.room.2.2.2
    refine ⟨⟨(x.val,z),⟨?_,hp,hu.le⟩,?_⟩,rfl⟩
    · exact fun i => ⟨(hx i).1,(hb i).1.trans hr,(hx i).2,(hb i).2.trans hr⟩
    · rw [zero_penalty (w:=(x.val,z)) hz]
      exact x.property.2

theorem box_gap (h : Ready G D) (hd : disjoint D)
    (hn : ¬∃ v : Choice k n, clique G v) (w : WithSlack k) (hb : box (packet D) w) :
    upper D < quadratic (packet D) w := by
  by_contra! hu
  exact (infeasible h hn _ (in_box h hd hb hu)).not_ge ((penalty _ _).trans hu)

theorem equations : equationLaw := by
  intro k n G D h hd
  let e := Equiv.ofBijective (send h) (exact_count h)
  exact ⟨packet D,h.good,always h,box_populated h.good,
    ⟨e.trans (Equiv.ofBijective (forget h hd) (slice_exact h hd)).symm⟩,
    ⟨e.trans (Equiv.ofBijective (extract h hd) (box_exact h hd)).symm⟩,
    fun hn => ⟨slice_gap h hd hn,box_gap h hd hn⟩⟩

end
end Conic
