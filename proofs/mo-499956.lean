import OMAStatements.S_mo_499956

open OMA.S_mo_499956

private lemma zunits_neg_one_sq : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide

private lemma zunits_neg_one_pow_add_cancel (s1 s2 : ℕ) :
    (-1 : ℤˣ) ^ (s1 + s2) * (-1 : ℤˣ) ^ s2 = (-1 : ℤˣ) ^ s1 := by
  rw [pow_add, mul_assoc, ← pow_add, show s2 + s2 = 2 * s2 by ring, pow_mul]
  simp [sq, zunits_neg_one_sq]

private lemma periodVal_mem_critSpan {m : ℕ} (ωP ωM : Fin m → ℂ) (CM : Finset (Fin m))
    (hCM : ∀ i ∈ CM, ωM i ∈ Submodule.span Qbar ({ωP i} : Set ℂ))
    (i : Fin m) (ε : ℤˣ) (s : ℕ) :
    periodVal ωP ωM i ε s ∈ critSpan ωP ωM CM := by
  unfold periodVal
  split_ifs
  · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  · by_cases hi : i ∈ CM
    · have h1 := hCM i hi
      have hsub : Submodule.span Qbar ({ωP i} : Set ℂ) ≤ critSpan ωP ωM CM := by
        apply Submodule.span_mono
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact Or.inl ⟨i, rfl⟩
      exact hsub h1
    · exact Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_499956.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ωP ωM i ε s1 s2 c1 c2 v1 v2 hv1 hv2 hε hv2ne
    have hper : periodVal ωP ωM i 1 s1 = periodVal ωP ωM i ε s2 := by
      simp only [periodVal, one_mul, hε, zunits_neg_one_pow_add_cancel]
    have hc2_ne : (c2 : ℂ) ≠ 0 := by
      intro h0
      apply hv2ne
      rw [hv2, h0, zero_mul]
    have hper_ne : periodVal ωP ωM i ε s2 ≠ 0 := by
      intro h0
      apply hv2ne
      rw [hv2, h0, mul_zero]
    have hc2q_ne : c2 ≠ 0 := by
      intro h0
      apply hc2_ne
      simp [h0]
    refine ⟨c1 / c2, ?_⟩
    rw [hv1, hv2, hper]
    change ((c1 : ℂ) * periodVal ωP ωM i ε s2) / ((c2 : ℂ) * periodVal ωP ωM i ε s2) =
      ((c1 / c2 : Qbar) : ℂ)
    rw [mul_div_mul_right _ _ hper_ne]
    exact (map_div₀ (algebraMap Qbar ℂ) c1 c2).symm
  · intro m ωP ωM CM hCM
    constructor
    · intro i ε s c
      have hp : periodVal ωP ωM i ε s ∈ critSpan ωP ωM CM :=
        periodVal_mem_critSpan ωP ωM CM hCM i ε s
      exact (critSpan ωP ωM CM).smul_mem c hp
    · classical
      let sP : Finset ℂ := Finset.univ.image ωP
      let sM : Finset ℂ := (Finset.univ \ CM).image ωM
      let S : Finset ℂ := sP ∪ sM
      have hset : (Set.range ωP) ∪ (ωM '' {i : Fin m | i ∉ CM}) = (S : Set ℂ) := by
        ext x
        simp [S, sP, sM]
      have hcard_le : S.card ≤ 2 * m - CM.card := by
        have h1 : S.card ≤ sP.card + sM.card := Finset.card_union_le sP sM
        have h2 : sP.card ≤ m := by
          calc sP.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
            _ = m := by simp
        have h3 : sM.card ≤ m - CM.card := by
          calc sM.card ≤ (Finset.univ \ CM).card := Finset.card_image_le
            _ = (Finset.univ : Finset (Fin m)).card - CM.card := by
                rw [Finset.card_sdiff, Finset.inter_univ]
            _ = m - CM.card := by simp
        have hCM_le : CM.card ≤ m := by
          calc CM.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ CM
            _ = m := by simp
        omega
      have hfin : Module.finrank Qbar (critSpan ωP ωM CM) ≤ S.card := by
        rw [critSpan, hset]
        exact finrank_span_finset_le_card S
      exact hfin.trans hcard_le
  · intro ωP ωM
    classical
    let sP : Finset ℂ := Finset.univ.image ωP
    let sM : Finset ℂ := Finset.univ.image ωM
    let S : Finset ℂ := sP ∪ sM
    have hset : (Set.range ωP) ∪ (ωM '' {i : Fin 1 | i ∉ (∅ : Finset (Fin 1))}) = (S : Set ℂ) := by
      ext x
      simp [S, sP, sM, eq_comm]
    have hcard_le : S.card ≤ 2 := by
      have h1 : S.card ≤ sP.card + sM.card := Finset.card_union_le sP sM
      have h2 : sP.card ≤ 1 := by
        calc sP.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_image_le
          _ = 1 := by simp
      have h3 : sM.card ≤ 1 := by
        calc sM.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_image_le
          _ = 1 := by simp
      omega
    have hfin : Module.finrank Qbar (critSpan ωP ωM ∅) ≤ S.card := by
      rw [critSpan, hset]
      exact finrank_span_finset_le_card S
    exact hfin.trans hcard_le
