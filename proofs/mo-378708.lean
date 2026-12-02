import OMAStatements.S_mo_378708

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have hneg_mem : ∀ v : ℤ × ℤ, v ∈ s → (-v.1, -v.2) ∈ s := by
    intro v hv
    rw [hs] at hv ⊢
    linarith [show p * (-v.1) ^ 2 + q * (-v.1) * (-v.2) + r * (-v.2) ^ 2 + u =
      p * v.1 ^ 2 + q * v.1 * v.2 + r * v.2 ^ 2 + u by ring]
  have hsum : ∑ v ∈ s, (α * v.1 + β * v.2) = ∑ v ∈ s, -(α * v.1 + β * v.2) := by
    refine Finset.sum_bij (fun v _ => (-v.1, -v.2)) hneg_mem ?_ ?_ ?_
    · intro a _ b _ h
      have h1 : -a.1 = -b.1 := congrArg Prod.fst h
      have h2 : -a.2 = -b.2 := congrArg Prod.snd h
      exact Prod.ext (neg_inj.mp h1) (neg_inj.mp h2)
    · intro b hb
      refine ⟨(-b.1, -b.2), hneg_mem b hb, by simp⟩
    · intro v _
      ring
  rw [Finset.sum_neg_distrib] at hsum
  omega
