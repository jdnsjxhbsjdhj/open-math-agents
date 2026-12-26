import OMAReductions.R_mo_292221_R1

-- Credit: @zebramaster
-- Two disjoint sections over a Følner set cannot both fit into its small enlargement.
theorem OMA.solution : OMA.R_mo_292221_R1.H1 := by
  classical
  intro G inst
  let _ := inst
  rintro ⟨S, φ, hmove, htwo⟩ hamen
  choose a b hab ha hb using htwo
  have hia : Function.Injective a := Function.LeftInverse.injective (g := φ) ha
  have hib : Function.Injective b := Function.LeftInverse.injective (g := φ) hb
  let ε : ℝ := 1 / ((S.card : ℝ) + 1)
  obtain ⟨F, hne, hF⟩ := hamen (S.image fun g => g⁻¹) ε (by unfold ε; positivity)
  let B (s : G) := (F.image fun y => s⁻¹ * y) \ F
  have hB (s : G) (hs : s ∈ S) : ((B s).card : ℝ) ≤ ε * F.card := by
    have h := hF (s⁻¹) (Finset.mem_image_of_mem (fun g : G => g⁻¹) hs)
    simpa only [B, ← Finset.coe_image, ← Finset.coe_sdiff, Set.ncard_coe_finset] using h.le
  have hsub : F.image a ∪ F.image b ⊆ F ∪ S.biUnion B := by
    intro x hx
    have hfx : φ x ∈ F := by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rwa [ha]
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rwa [hb]
    by_cases h : x ∈ F
    · exact Finset.mem_union_left _ h
    obtain ⟨s, hs, eq⟩ := hmove x
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s, hs, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
        ⟨φ x, hfx, by rw [eq, inv_mul_cancel_left]⟩, h⟩⟩)
  have hd : Disjoint (F.image a) (F.image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h₁ h₂
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h₂
    have eq := congrArg φ hz
    rw [hb, ha] at eq
    exact hab y (eq ▸ hz.symm)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hia,
    Finset.card_image_of_injective _ hib] at hcard
  have hbound : F.card ≤ ∑ s ∈ S, (B s).card :=
    (Nat.le_of_add_le_add_left hcard).trans Finset.card_biUnion_le
  have hreal : (F.card : ℝ) ≤ (S.card : ℝ) * (ε * F.card) := by
    calc
      _ ≤ ∑ s ∈ S, ((B s).card : ℝ) := by exact_mod_cast hbound
      _ ≤ ∑ _s ∈ S, ε * F.card := Finset.sum_le_sum hB
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hp : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hne
  unfold ε at hreal
  field_simp at hreal
  linarith
