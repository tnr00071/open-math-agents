import OMAStatements.S_mo_437730

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n => ?_
    exact convexHull_mono (Set.subset_iUnion A n)
  · refine convexHull_min ?_ ?_
    · refine Set.iUnion_subset fun n => ?_
      exact (subset_convexHull ℝ (A n)).trans (Set.subset_iUnion (fun k => convexHull ℝ (A k)) n)
    · intro x hx y hy a b ha hb hab
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      rcases Set.mem_iUnion.mp hy with ⟨m, hym⟩
      let k := max n m
      have hxk : x ∈ convexHull ℝ (A k) := convexHull_mono (hA (le_max_left n m)) hxn
      have hyk : y ∈ convexHull ℝ (A k) := convexHull_mono (hA (le_max_right n m)) hym
      exact Set.mem_iUnion.mpr ⟨k, convex_convexHull ℝ (A k) hxk hyk ha hb hab⟩
