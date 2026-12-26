import OMAStatements.S_mo_198407

open Matrix OMA.S_mo_198407

variable {n : ℕ} (t : Finset (Fin n))

lemma diag_binary : binary (selectDiag t) := by
  intro i j
  by_cases h : i = j <;> by_cases ht : i ∈ t <;> simp_all [selectDiag]

lemma diag_rank : (selectDiag t).rank = t.card := by
  classical simp [selectDiag, rank_diagonal, Fintype.card_subtype]

lemma complement : (1 : Mat n) - selectDiag t = selectDiag tᶜ := by
  ext i j
  by_cases h : i = j <;> by_cases ht : i ∈ t <;> simp_all [selectDiag]

theorem OMA.solution : type_of% @OMA.S_mo_198407.main := by
  classical
  refine ⟨fun n M Q hM => ⟨fun ⟨hQ, hC, hr⟩ => ⟨hQ, fun i j => by
      rcases hC i j with h | h <;> change M i j - Q i j = _ at h <;> linarith,
      ⟨.ofFinrankEq _ _ hr⟩⟩, fun ⟨hQ, hle, ⟨e⟩⟩ => ⟨hQ, fun i j => by
      have h := hle i j
      rcases hM i j with hm | hm <;> rcases hQ i j with hq | hq <;> simp_all <;> linarith,
      e.finrank_eq⟩⟩,
    (and_iff_left_of_imp ?x).2 fun n Q => ⟨fun hb => ?y, fun hs => ?z⟩⟩
  case x =>
    rintro hId n ⟨k, hk⟩ ⟨Q, hQ⟩
    obtain ⟨t, _, ht⟩ := (hId n Q).1 hQ
    omega
  case y =>
    obtain ⟨hQ, hC, hr⟩ := hb
    let t := Finset.univ.filter fun i => Q i i = 1
    have he : Q = selectDiag t := by
      ext i j
      by_cases hij : i = j
      · subst j
        rcases hQ i i with h | h <;> simp [selectDiag, t, h]
      · rcases hQ i j with h | h
        · simp [selectDiag, hij, h]
        · have hc := hC i j
          norm_num [Matrix.sub_apply, one_apply, hij, h] at hc
    refine ⟨t, he, ?_⟩
    simp [he, complement, diag_rank, Finset.card_compl] at hr
    omega
  case z =>
    obtain ⟨t, rfl, ht⟩ := hs
    exact ⟨diag_binary t, complement t ▸ diag_binary _, by
      simp [complement, diag_rank, Finset.card_compl]; omega⟩
