import PathSum.Divisor

namespace PathSum
set_option autoImplicit false
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} {h : ι → ℤ}
variable {b C l r t : ℕ}

omit [DecidableEq ι] in
theorem away (H : Frame b C q h) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    (q i : ℤ) ∣ ∑ j ∈ s, h j := by
  exact dvd_sum fun j hj => H.support i j (by intro he; exact hi (he.symm ▸ hj))

theorem touched (H : Frame b C q h) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (q i : ℤ) ∣ (C : ℤ) - ∑ j ∈ s, h j := by
  rw [←H.full,←sum_sdiff_eq_sub (subset_univ s)]
  exact away H (fun e => (mem_sdiff.mp e).2 hi)

theorem trace_code (H : Frame b C q h) (s : Finset ι) (i : ι) :
    i ∈ s ↔ ¬ (q i : ℤ) ∣ ∑ j ∈ s, h j := by
  constructor
  · intro hi he
    have ht := Int.dvd_add (touched H hi) he
    rw [sub_add_cancel] at ht
    exact H.miss i (Int.natCast_dvd_natCast.mp ht)
  · exact fun hh => Classical.byContradiction fun hn => hh (away H hn)

theorem owns (H : Frame b C q h) (s : Finset ι) :
    (b : ℤ) ∣ (∑ i ∈ s, h i) * ((C : ℤ) - ∑ i ∈ s, h i) := by
  apply H.collect
  intro i
  by_cases hi : i ∈ s
  · exact dvd_mul_of_dvd_right (touched H hi) _
  · exact dvd_mul_of_dvd_left (away H hi) _

def unpack (q : ι → ℕ) (t : ℕ) : Finset ι := univ.filter fun i => ¬ q i ∣ t

theorem same_residue (H : Frame b C q h) (ht : oriented b C l r t) :
    (b : ℤ) ∣ (∑ i ∈ unpack q t, h i) - (t : ℤ) := by
  apply H.collect
  intro i
  by_cases hi : q i ∣ t
  · have hs : i ∉ unpack q t := fun e => (mem_filter.mp e).2 hi
    exact Int.dvd_sub (away H hs) (Int.natCast_dvd_natCast.mpr hi)
  · have hs : i ∈ unpack q t := mem_filter.mpr ⟨mem_univ _,hi⟩
    have he := Int.natCast_dvd_natCast.mpr ((H.either ht i).resolve_left hi)
    rw [Nat.cast_sub ht.2.1.le] at he
    have hd := Int.dvd_sub he (touched H hs)
    rwa [sub_sub_sub_cancel_left] at hd

theorem retrieve (H : Frame b C q h) (ht : oriented b C l r t) :
    ∑ i ∈ unpack q t, h i = (t : ℤ) := by
  apply exact_mod (same_residue H ht) (H.leaves _)
  have h₁ := H.small
  have h₂ := ht.2.1
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  omega

theorem obtain_right (H : Frame b C q h) {s : Finset ι} (hs : good C l r h s) :
    ∃ t : ℕ, oriented b C l r t ∧ (∑ i ∈ s, h i) = (t : ℤ) := by
  obtain ⟨hp,hl,hr,hd⟩ := hs
  let t := (∑ i ∈ s, h i).toNat
  have he : (∑ i ∈ s, h i) = (t : ℤ) := (Int.toNat_of_nonneg hp.le).symm
  have hq := owns H s
  rw [he] at hp hl hr hd hq
  have he' : t < C := by omega
  rw [←Nat.cast_sub he'.le] at hd hq
  rw [←Nat.cast_mul] at hq
  exact ⟨t,⟨by omega,he',Int.natCast_dvd_natCast.mp hq,Int.natCast_dvd_natCast.mp hr,
    Int.natCast_dvd_natCast.mp hd⟩,he⟩

def recover (H : Frame b C q h) (t : {t : ℕ // oriented b C l r t}) :
    {s : Finset ι // good C l r h s} := by
  refine ⟨unpack q t.val,?_⟩
  obtain ⟨hp,hl,_,hr,hd⟩ := t.property
  rw [good,retrieve H t.property,←Nat.cast_sub hl.le]
  exact ⟨by omega,by omega,Int.natCast_dvd_natCast.mpr hr,Int.natCast_dvd_natCast.mpr hd⟩

theorem recovered_all (H : Frame b C q h) :
    Function.Bijective (recover (l:=l) (r:=r) H) := by
  constructor
  · intro a b hab
    have he : unpack q a.val = unpack q b.val := congrArg Subtype.val hab
    have h₁ := retrieve H a.property
    rw [he,retrieve H b.property] at h₁
    exact Subtype.ext (Int.ofNat_inj.mp h₁.symm)
  · intro s
    obtain ⟨t,ht,e⟩ := obtain_right H s.property
    refine ⟨⟨t,ht⟩,Subtype.ext ?_⟩
    change unpack q t = s.val
    ext i
    rw [trace_code H s.val i,e,Int.natCast_dvd_natCast,unpack,mem_filter]
    simp

theorem residues : residueLaw := by
  intro ι inst dec b C l r q h H
  exact ⟨(Equiv.ofBijective (recover H) (recovered_all H)).symm⟩

end PathSum
