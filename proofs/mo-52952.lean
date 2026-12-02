import OMAStatements.S_mo_52952

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  let F : Set (EuclideanSpace ℝ (Fin d)) := frontier Ω
  have hF_closed : IsClosed F := isClosed_frontier
  have hF_bdd : Bornology.IsBounded F := hΩ.closure.subset frontier_subset_closure
  constructor
  · intro hF0
    have hseq : Tendsto (fun n : ℕ => volume (thickening (1 / ((n : ℝ) + 1)) F)) atTop (𝓝 (volume F)) := by
      have hiInter : (⋂ n : ℕ, thickening (1 / ((n : ℝ) + 1)) F) = F := by
        ext x
        simp only [mem_iInter, mem_thickening_iff]
        constructor
        · intro hx
          rw [← hF_closed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨y, hyF, hxy⟩ := hx n
          exact ⟨y, hyF, lt_trans hxy hn⟩
        · intro hx n
          exact ⟨x, hx, by simp; positivity⟩
      conv_rhs => rw [← hiInter]
      exact tendsto_measure_iInter_atTop
        (s := fun n : ℕ => thickening (1 / ((n : ℝ) + 1)) F)
        (fun n => isOpen_thickening.nullMeasurableSet)
        (fun m n hmn => thickening_mono
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) F)
        ⟨0, hF_bdd.thickening.measure_lt_top.ne⟩
    rw [hF0] at hseq
    rw [ENNReal.tendsto_atTop_zero] at hseq
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with r hr
    exact le_trans (measure_mono (thickening_mono hr.2.le F)) (hN N le_rfl)
  · intro htend
    have hle : ∀ r : ℝ, 0 < r → volume F ≤ volume (thickening r F) := fun r hr =>
      measure_mono (self_subset_thickening hr F)
    have hle0 : volume F ≤ 0 := by
      apply ge_of_tendsto htend
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hle r hr
    exact le_antisymm hle0 bot_le
