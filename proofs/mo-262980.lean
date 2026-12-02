import OMAStatements.S_mo_262980

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  let y1 : ℝ := if 0 ≤ a * 1 + b then 1 else 0
  let y2 : ℝ := if 0 ≤ a * (-1) + b then 1 else 0
  refine ⟨(y1 - y2) / 2, (y1 + y2) / 2, fun x hx => ?_⟩
  rcases hx with rfl | rfl
  · dsimp [y1, y2]
    ring
  · dsimp [y1, y2]
    ring
