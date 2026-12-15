import Reversal.Finite

/-! The witness triple and the first drop for three generators. -/
namespace Reversal
set_option autoImplicit false

theorem exampleCount (n : ℕ) : f 8 9 15 n = reps 8 9 15 1 n :=
  repsCorrect (a := 8) (b := 9) (c := 15) (e := 1) (by decide) (by decide)
    (by decide) (by decide) n

theorem exampleTail {t : ℤ} (ht : 173 ≤ t) : 15 < f 8 9 15 t := by
  have hb : every (fun i => decide (15 < reps 8 9 15 1 (173+i))) 8 = true := by
    decide +kernel
  exact allLater (a := 8) (b := 9) (c := 15) (e := 1) (n := 173)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi => of_decide_eq_true (everySpec hb i hi)) ht

theorem witness : Last 8 9 15 14 172 ∧ Last 8 9 15 15 169 := by
  have h₀ : f 8 9 15 169 = 15 := (exampleCount 169).trans (by decide +kernel)
  have h₁ : f 8 9 15 170 = 16 := (exampleCount 170).trans (by decide +kernel)
  have h₂ : f 8 9 15 171 = 17 := (exampleCount 171).trans (by decide +kernel)
  have h₃ : f 8 9 15 172 = 14 := (exampleCount 172).trans (by decide +kernel)
  refine ⟨⟨h₃,?_⟩,⟨h₀,?_⟩⟩
  · intro s hs
    have h := exampleTail (t := s) (by omega)
    omega
  · intro s hs
    by_cases ht : 173 ≤ s
    · exact (exampleTail ht).ne'
    have h : s=170 ∨ s=171 ∨ s=172 := by omega
    rcases h with rfl|rfl|rfl <;> omega

theorem solution : statement := by
  have h₁ : Primitive 8 9 15 := ⟨-1,1,0,by decide⟩
  have h₂ : Irredundant 8 9 15 := by
    intro x y hx hy
    omega
  refine ⟨lower,⟨h₁,h₂,witness⟩,?_,?_⟩
  · intro _ _ _ _ ha hab hbc hp hd hk
    exact classification ha hab hbc hp hd hk
  intro _ _ _ _ ha hab hbc hp hd
  exact bound ha hab hbc hp hd

end Reversal
