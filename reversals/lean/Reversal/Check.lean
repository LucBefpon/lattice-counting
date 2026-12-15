import Reversal.Descent
import Reversal.Formula

/-!
A direct bounded test for a hypothetical first drop.  All tests use natural
arithmetic.  Successful searches produce either a later hit at the same or
next level, or prove that the next level did not occur at an earlier amount.
-/
namespace Reversal
set_option autoImplicit false

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every p n && p n

def someOf (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => someOf p n || p n

def inverse (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if b*(n+1)%a=1 then n+1 else inverse a b n

def limit (a b c : ℕ) := if a=3 ∧ b=5 ∧ c=8 then 13 else 14

def exclude (K : ℕ) (F : ℕ → ℕ) (t : ℕ) : Bool :=
  let k := F t
  decide (K < k) ||
    someOf (fun i => let z := F (t+(i+1)); z == k || z == k+1) 13 ||
    every (fun j => !(F j == k+1)) t

def check (a b c : ℕ) : Bool :=
  let e := inverse a b a
  let d := inverse b c b
  let F := reps a b c e
  let u := b*c-a
  (b*e%a == 1) &&
    (decide (limit a b c < F u) ||
      ((c*d%b == 1) &&
       every (fun i => decide (limit a b c < F (u+110+i))) a &&
       every (fun i => decide (i < (d*i%b)*c) || exclude (limit a b c) F (u+i)) 110))

def row (c : ℕ) : Bool :=
  every (fun b => every (fun a =>
      if 1 < a ∧ Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 then
        check a b c else true) b) c

theorem everySpec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with he|he
    · exact he.symm ▸ h.2
    · exact ih h.1 _ he

theorem someSpec {p : ℕ → Bool} {n : ℕ} (h : someOf p n = true) :
    ∃ i < n, p i = true := by
  induction n with
  | zero => simp [someOf] at h
  | succ n ih =>
    rw [someOf,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩
    · exact ⟨n,by omega,h⟩

variable {a b c e k n : ℕ} {t u : ℤ}

theorem allLater (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (he : b*e%a=1)
    (hh : ∀ i < a, k < reps a b c e (n+i)) (ht : (n:ℤ) ≤ t) :
    k < f a b c t := by
  have ha' : 0 < (a:ℤ) := by omega
  have lo := Int.emod_nonneg (t-n) ha'.ne'
  have hi := Int.emod_lt_of_pos (t-n) ha'
  let i := ((t-n) % a).toNat
  have hi' : i < a := by unfold i; omega
  have h₁ := hh _ hi'
  rw [← repsCorrect ha hb hc he] at h₁
  have hm := Int.ediv_nonneg (show 0 ≤ t-(n:ℤ) by omega) ha'.le
  have heq := Int.emod_add_mul_ediv (t-n) a
  have h₂ := growMul ha' (show 0 < (b:ℤ) by omega) (show 0 < (c:ℤ) by omega)
    ((n+i:ℕ):ℤ) hm
  rw [show ((n+i:ℕ):ℤ)+a*((t-n)/a)=t by unfold i; omega] at h₂
  exact lt_of_lt_of_le h₁ h₂

theorem excludeSpec {K : ℕ} (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (he : b*e%a=1)
    (hx : exclude K (reps a b c e) n = true)
    (ht : Last a b c k n) (hu : Last a b c (k+1) u) (hut : u<n) : K < k := by
  have h₀ := ht.1
  rw [repsCorrect ha hb hc he] at h₀
  simp only [exclude,Bool.or_eq_true,decide_eq_true_eq] at hx
  rcases hx with (h|h)|h
  · omega
  · obtain ⟨i,_,hi⟩ := someSpec h
    simp only [Bool.or_eq_true,beq_iff_eq] at hi
    rw [h₀,← repsCorrect ha hb hc he] at hi
    exact False.elim (hi.elim (ht.2 _ (by omega)) (hu.2 _ (by omega)))
  · have hu₀ : 0 ≤ u := by
      by_contra! hn
      have hv := hu.1
      rw [zeroBelow _ _ _ hn] at hv
      omega
    have hv := everySpec h u.toNat (by omega)
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at hv
    rw [h₀,← repsCorrect ha hb hc he,Int.toNat_of_nonneg hu₀] at hv
    exact False.elim (hv hu.1)

theorem lowerResidual {d i : ℕ} (hd : c*d%b=1) {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : (i:ℤ)=b*x+c*y) : (d*i%b)*c ≤ i := by
  have hi' : i=b*x.toNat+c*y.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg hx,
        Int.toNat_of_nonneg hy]
    exact hi
  have he : d*i%b=y.toNat%b := by
    rw [hi',mul_add,← mul_assoc d b,mul_comm d b,mul_assoc, Nat.mul_add_mod,
        ← mul_assoc d c,mul_comm d c,Nat.mul_mod,hd,one_mul,Nat.mod_mod]
  rw [he,hi',mul_comm _ c]
  exact le_trans (Nat.mul_le_mul_left c (Nat.mod_le _ _)) (Nat.le_add_left _ _)

theorem checkSpec (ha : 1 < a) (hab : a<b) (hbc : b<c) (h : Pairwise a b c)
    (hc' : check a b c = true) (hd : Drop a b c k) : limit a b c < k := by
  by_cases h₁₄ : limit a b c < k
  · exact h₁₄
  have ha' : 0 < (a:ℤ) := by omega
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hab' : (a:ℤ) ≤ b := by omega
  have hbc' : (b:ℤ) ≤ c := by omega
  have hle : a ≤ b*c := by
    have h₁ := Nat.mul_le_mul_left b hc
    omega
  obtain ⟨t,u,ht,hu,hut⟩ := hd
  obtain ⟨hm,hv⟩ := records ha' hab' hbc' h ht hu hut
  have hbase : ((b*c-a:ℕ):ℤ) = b*(c:ℤ)-a := by rw [Int.natCast_sub hle,Int.natCast_mul]
  rw [← hbase] at hm hv
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc'
  obtain ⟨he,hc'⟩ := hc'
  rw [repsCorrect ha hb hc he] at hv
  rcases hc' with hc'|⟨⟨hd,hl⟩,hs⟩
  · omega
  have ht' : t < ((b*c-a+110:ℕ):ℤ) := by
    by_contra! ht'
    have hh := allLater ha hb hc he (k := limit a b c)
      (fun i hi => of_decide_eq_true (everySpec hl i hi)) ht'
    rw [ht.1] at hh
    omega
  let i := (t-((b*c-a:ℕ):ℤ)).toNat
  have ei : ((b*c-a+i:ℕ):ℤ) = t := by unfold i; omega
  have hh := everySpec hs i (by unfold i; omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with hh|hh
  · obtain ⟨x,y,hx,hy,hxy⟩ := forced ha' (by omega) (by omega) (cop h.2.2).symm ht hu hut
    have h₁ := lowerResidual (i := i) hd hx hy (by rw [hbase] at hm; unfold i; omega)
    omega
  · rw [← ei] at ht hut
    exact excludeSpec ha hb hc he hh ht hu hut

end Reversal
