import OMAStatements.S_mo_371875

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c hba hac
  funext x
  have h1 : a (b (c x)) = b (a (c x)) := by
    have := congrFun hba (c x)
    simpa [Function.comp] using this.symm
  have h2 : a (c x) = c (a x) := congrFun hac x
  simp [Function.comp, h1, h2]
