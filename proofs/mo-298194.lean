import OMAStatements.S_mo_298194

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra hall
  push Not at hall
  have hone : ∀ a ∈ J, μ (Set.Ici a) = 1 := fun a ha =>
    le_antisymm (prob_le_one) (hall a ha)
  have hcompl : ∀ a ∈ J, μ (Set.Ici a)ᶜ = 0 := by
    intro a ha
    rw [prob_compl_eq_zero_iff (hm a ha)]
    exact hone a ha
  have hunion : μ (⋃ a ∈ J, (Set.Ici a)ᶜ) = 0 :=
    measure_biUnion_null_iff (Set.to_countable J) |>.mpr hcompl
  have hinter_eq : (⋂ a ∈ J, Set.Ici a) = ({⊤} : Set L) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hle : sSup J ≤ x := sSup_le hx
      rw [hSup] at hle
      exact top_unique hle
    · rintro rfl a _
      exact le_top
  have hcompl_union : (⋃ a ∈ J, (Set.Ici a)ᶜ) = ({⊤} : Set L)ᶜ := by
    rw [← hinter_eq, Set.compl_iInter₂]
  rw [hcompl_union] at hunion
  have htot : μ Set.univ = 0 := by
    have huniv : (Set.univ : Set L) = ({⊤} : Set L) ∪ ({⊤} : Set L)ᶜ :=
      (Set.union_compl_self _).symm
    rw [huniv]
    exact le_antisymm
      ((measure_union_le _ _).trans (by rw [hTop, hunion, add_zero]))
      (bot_le)
  rw [measure_univ] at htot
  exact one_ne_zero htot
