import OMAStatements.S_mo_58408

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp
  | cons a s ih =>
    intro h
    have ha : Odd a := (h a (Multiset.mem_cons_self a s)).2
    have hs : ∀ q ∈ s, q.Prime ∧ Odd q :=
      fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have ihs := ih hs
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rcases ha with ⟨k, hk⟩
    omega
