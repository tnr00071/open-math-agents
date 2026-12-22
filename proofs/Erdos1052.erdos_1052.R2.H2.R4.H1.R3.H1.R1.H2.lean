import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R3.H1.R1.H2
-- Credit: @tnr00071

namespace OMA.P_R2H2R4H1R3H1R1H2

private lemma finset_val_count (S : Finset ℕ) (r : ℕ) :
    S.val.count r = if r ∈ S then 1 else 0 := by
  by_cases hr : r ∈ S
  · rw [if_pos hr, Multiset.count_eq_one_of_mem S.nodup hr]
  · rw [if_neg hr, Multiset.count_eq_zero_of_notMem hr]

private lemma list_prod_eq_mul_toFinset (X : List ℕ) :
    ∃ (E : Multiset ℕ), (∀ r, E.count r + (if r ∈ X.toFinset then 1 else 0) = X.count r) ∧
      X.prod = E.prod * ∏ p ∈ X.toFinset, p ∧
      (X.map (fun p => 1 + p)).prod = (E.map (fun p => 1 + p)).prod * ∏ p ∈ X.toFinset, (1 + p) := by
  classical
  have hsub : X.toFinset.val ≤ (X : Multiset ℕ) := by
    rw [Multiset.le_iff_count]
    intro r
    rw [finset_val_count, Multiset.coe_count]
    split_ifs with hr
    · exact List.count_pos_iff.mpr (List.mem_toFinset.mp hr)
    · exact Nat.zero_le _
  have hadd : ((X : Multiset ℕ) - X.toFinset.val) + X.toFinset.val = (X : Multiset ℕ) :=
    tsub_add_cancel_of_le hsub
  refine ⟨(X : Multiset ℕ) - X.toFinset.val, ?_, ?_, ?_⟩
  · intro r
    rw [Multiset.count_sub, finset_val_count]
    by_cases hr : r ∈ X.toFinset
    · have hpos : 1 ≤ X.count r := List.count_pos_iff.mpr (List.mem_toFinset.mp hr)
      simp only [hr, ↓reduceIte, Multiset.coe_count]
      omega
    · have h0 : X.count r = 0 := List.count_eq_zero.mpr (by simpa [List.mem_toFinset] using hr)
      simp only [hr, ↓reduceIte, Multiset.coe_count, h0]
  · have hprod := congrArg Multiset.prod hadd
    rw [Multiset.prod_add, Multiset.prod_coe] at hprod
    simpa [Finset.prod_eq_multiset_prod] using hprod.symm
  · have hmap := congrArg (fun M => (M.map (fun p => 1 + p)).prod) hadd
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_coe, Multiset.prod_coe] at hmap
    simpa [Finset.prod_eq_multiset_prod] using hmap.symm

private lemma multiset_prod_le_of_le {E C : Multiset ℕ} (h : E ≤ C) (hC : ∀ p ∈ C, 0 < p) :
    0 < E.prod ∧ E.prod ≤ C.prod := by
  obtain ⟨F, rfl⟩ := Multiset.le_iff_exists_add.mp h
  have hE : ∀ p ∈ E, 0 < p := fun p hp => hC p (Multiset.mem_add.mpr (Or.inl hp))
  have hF : ∀ p ∈ F, 0 < p := fun p hp => hC p (Multiset.mem_add.mpr (Or.inr hp))
  have hEpos : 0 < E.prod := Multiset.prod_pos hE
  have hFpos : 0 < F.prod := Multiset.prod_pos hF
  refine ⟨hEpos, ?_⟩
  rw [Multiset.prod_add]
  exact Nat.le_mul_of_pos_right E.prod hFpos

end OMA.P_R2H2R4H1R3H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1.H2 := by
  intro C
  refine ⟨((C.map (fun p => 1 + p)).prod), ?_⟩
  intro X hXpos hcount
  obtain ⟨E, hEcnt, hXp, hXmp⟩ := OMA.P_R2H2R4H1R3H1R1H2.list_prod_eq_mul_toFinset X
  have hEleC : E ≤ (C : Multiset ℕ) := by
    rw [Multiset.le_iff_count]
    intro r
    have h1 := hEcnt r
    have h2 := hcount r
    rw [Multiset.coe_count]
    by_cases hr : r ∈ X.toFinset
    · simp only [hr, ↓reduceIte] at h1; omega
    · have h0 : X.count r = 0 := List.count_eq_zero.mpr (by simpa [List.mem_toFinset] using hr)
      simp only [hr, ↓reduceIte, h0] at h1; omega
  have hEpos : ∀ p ∈ E, 0 < p := by
    intro p hp
    have hcnt : 0 < E.count p := Multiset.count_pos.mpr hp
    have h1 := hEcnt p
    have hXcnt : 0 < X.count p := by omega
    exact hXpos p (List.count_pos_iff.mp hXcnt)
  have hmapLe : E.map (fun p => 1 + p) ≤ (C.map (fun p => 1 + p) : Multiset ℕ) := by
    rw [← Multiset.map_coe]
    exact Multiset.map_le_map hEleC
  have hC1pos : ∀ q ∈ (C.map (fun p => 1 + p) : Multiset ℕ), 0 < q := by
    intro q hq
    rw [Multiset.mem_coe, List.mem_map] at hq
    rcases hq with ⟨p, _, rfl⟩
    omega
  have hv := OMA.P_R2H2R4H1R3H1R1H2.multiset_prod_le_of_le hmapLe hC1pos
  have hu_pos : 0 < E.prod := Multiset.prod_pos hEpos
  have hu_le_v : E.prod ≤ (E.map (fun p => 1 + p)).prod := by
    clear hu_pos hEleC hEcnt hXp hXmp hmapLe hC1pos hv hEpos hcount hXpos C X
    induction E using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.prod_cons, Multiset.map_cons]
      exact Nat.mul_le_mul (by omega) ih
  rw [Multiset.prod_coe] at hv
  exact ⟨E.prod, (E.map (fun p => 1 + p)).prod, hu_pos, hu_le_v.trans hv.2, hv.1, hv.2, hXp, hXmp⟩
