import Four.Single

/-! A necessary and sufficient test on the three pair partitions. -/
namespace Four
set_option autoImplicit false

theorem complete : classification := by
  intro a f g ha hgap hf hg hlast
  have formula (d : Gluing a) : f-g = disc d := by
    rw [d.frobenius_eq hgap hf,d.unique_eq hg hlast]
    unfold Gluing.F Gluing.G disc top
    ring
  refine ⟨⟨fun h => ?_,?_⟩,formula⟩
  · have bad : Bad a f := by
      refine ⟨ha,⟨hgap,fun i => hf _ (lt_add_of_pos_right _ (ha i))⟩,?_⟩
      rintro ⟨t,ht,he⟩
      exact hlast _ (h.trans ht) he
    obtain ⟨d⟩ := force_gluing bad hf
    exact ⟨d,by rw [← formula d]; omega⟩
  · rintro ⟨d,hd⟩
    rw [← formula d] at hd
    omega

end Four
