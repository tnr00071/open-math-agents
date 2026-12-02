import OMAStatements.S_mo_126366

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp hndvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have h := Nat.ModEq.pow_totient hcop
  rwa [Nat.totient_prime hp] at h
