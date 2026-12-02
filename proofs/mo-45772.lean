import OMAStatements.S_mo_45772

namespace OMA_mo_45772

private lemma hom_eq_one_of_not_embed {G H : Type*} [Group G] [Group H]
    [IsSimpleGroup G] (hno : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) (φ : G →* H) :
    φ = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance with hbot | htop
  · exfalso
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    exact hno ⟨φ.range, ⟨MulEquiv.ofBijective φ.rangeRestrict ⟨fun a b h => hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩⟩⟩
  · ext g
    have hg : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
    exact hg

end OMA_mo_45772

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ hGH hHG
  haveI : Unique (G →* H) :=
    { default := 1
      uniq := OMA_mo_45772.hom_eq_one_of_not_embed hGH }
  haveI : Unique (H →* G) :=
    { default := 1
      uniq := OMA_mo_45772.hom_eq_one_of_not_embed hHG }
  simp [Nat.card_unique]
