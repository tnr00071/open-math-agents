import OMAStatements.S_mo_199057

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _hfg hnoeth hff
  let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  have : IsNoetherianRing B := hnoeth
  have : Module.FaithfullyFlat A B := hff
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let g : ℕ →o Submodule B B :=
    ⟨fun n => Ideal.map (algebraMap A B) (f n),
      fun _ _ h => Ideal.map_mono (f.monotone h)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (isNoetherianRing_iff.mp hnoeth) g
  refine ⟨N, fun m hm => ?_⟩
  have hmap : Ideal.map (algebraMap A B) (f N) = Ideal.map (algebraMap A B) (f m) := hN m hm
  have hcomap := congrArg (Ideal.comap (algebraMap A B)) hmap
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat (f N),
    Ideal.comap_map_eq_self_of_faithfullyFlat (f m)] at hcomap
