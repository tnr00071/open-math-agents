import OMAStatements.S_mo_122616

theorem OMA.solution : type_of% @OMA.S_mo_122616.main :=
  fun a b => ⟨Nat.gcdA a b, Nat.gcdB a b, Nat.gcd_eq_gcd_ab a b⟩
