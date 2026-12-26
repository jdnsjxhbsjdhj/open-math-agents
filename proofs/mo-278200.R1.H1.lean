import OMAReductions.R_mo_278200_R1

open OMA.S_mo_278200

theorem OMA.solution : OMA.R_mo_278200_R1.H1 := by
  intro G _ _ ⟨a, b, hab⟩
  have ha1 : a ≠ 1 := by
    intro h
    subst h
    simp at hab
  have ha_pos : 0 < orderOf a := (isOfFinOrder_of_finite a).orderOf_pos
  have ha_ne1 : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp ha1
  have ha_ge2 : 2 ≤ orderOf a := by omega
  have homega_fin : (omega G).Finite := Set.finite_range (orderOf : G → ℕ)
  have hmu_fin : (mu G).Finite := homega_fin.subset (fun _ h => h.1)
  have hnot1 : 1 ∉ mu G := by
    intro h1
    have hEq := h1.2 (orderOf a) ⟨a, rfl⟩ (one_dvd _)
    omega
  let s : Finset ℕ := homega_fin.toFinset
  have ha_mem : orderOf a ∈ s := homega_fin.mem_toFinset.mpr ⟨a, rfl⟩
  let M : ℕ := s.max' ⟨orderOf a, ha_mem⟩
  have hM_ge2 : 2 ≤ M := ha_ge2.trans (s.le_max' (orderOf a) ha_mem)
  have hM_omega : M ∈ omega G := homega_fin.mem_toFinset.mp (s.max'_mem ⟨orderOf a, ha_mem⟩)
  have hM_mu : M ∈ mu G := by
    refine ⟨hM_omega, fun m hm hdvd => ?_⟩
    rcases hm with ⟨g, rfl⟩
    have hg_pos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
    have hle1 : M ≤ orderOf g := Nat.le_of_dvd hg_pos hdvd
    have hle2 : orderOf g ≤ M := s.le_max' (orderOf g) (homega_fin.mem_toFinset.mpr ⟨g, rfl⟩)
    omega
  exact ⟨hmu_fin, hnot1, M, hM_mu, hM_ge2⟩
