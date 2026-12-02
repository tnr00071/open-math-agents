import OMAStatements.S_mo_96544

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  have hle : ∀ n : ℕ,
      |(∑ t ∈ Finset.range (n + 1), x t n) / ((n : ℝ) + 1) -
        (∑ t ∈ Finset.range (n + 1), y t) / ((n : ℝ) + 1)| ≤ e n := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      |∑ t ∈ Finset.range (n + 1), (x t n - y t)|
          ≤ ∑ t ∈ Finset.range (n + 1), |x t n - y t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (n + 1), e n := by
            refine Finset.sum_le_sum fun t ht => hb n t (Finset.mem_range.mp ht)
      _ = e n * ((n : ℝ) + 1) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            ring
  have hneg : Tendsto (fun n => -e n) atTop (nhds 0) := by
    simpa using he.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg he (fun n => ?_) (fun n => ?_)
  · exact (abs_le.mp (hle n)).1
  · exact (abs_le.mp (hle n)).2
