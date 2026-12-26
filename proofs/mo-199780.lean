import OMAStatements.S_mo_199780

open OMA.S_mo_199780

private lemma abs_le_supNorm {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    |(v i : ℝ)| ≤ supNorm v := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [supNorm, hne, ↓reduceDIte]
  have hnat : (v i).natAbs ≤ Finset.univ.sup' hne (fun j => (v j).natAbs) :=
    Finset.le_sup' (fun j => (v j).natAbs) (Finset.mem_univ i)
  calc
    |(v i : ℝ)| = ((v i).natAbs : ℝ) := by
      simpa using (Int.cast_natAbs (v i)).symm
    _ ≤ ((Finset.univ.sup' hne fun j => (v j).natAbs) : ℝ) := by exact_mod_cast hnat

private lemma supNorm_nonneg {n : ℕ} (v : Fin n → ℤ) : 0 ≤ supNorm v := by
  unfold supNorm
  split_ifs with hne
  · obtain ⟨i, hi⟩ := hne
    exact le_trans (Nat.cast_nonneg _) (Finset.le_sup' (fun j => ((v j).natAbs : ℝ)) hi)
  · exact le_rfl

private lemma supNorm_le_of_forall {n : ℕ} (v : Fin n → ℤ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i : Fin n, |(v i : ℝ)| ≤ c) : supNorm v ≤ c := by
  unfold supNorm
  split_ifs with hne
  · refine (Finset.sup'_le_iff hne _).mpr ?_
    intro i _
    have habs : ((v i).natAbs : ℝ) = |(v i : ℝ)| := by
      simpa using (Int.cast_natAbs (v i))
    exact_mod_cast (show ((v i).natAbs : ℝ) ≤ c by rw [habs]; exact h i)
  · exact hc

private lemma card_Icc_neg_nat (k : ℕ) :
    (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
  rw [Int.card_Icc]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_199780.main := by
  intro n r a b m R ha hab hm hR p hp_lo hp_hi
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1m : 0 < 1 / m := div_pos one_pos hm
  have hRa : 0 ≤ R / a := div_nonneg hR ha.le
  have hRb : 0 ≤ R / b := div_nonneg hR hb.le
  let Ba : ℕ := Nat.floor ((R / a) ^ (1 / m))
  let Bb : ℕ := Nat.floor ((R / b) ^ (1 / m))
  have hBa_ge : Bb ≤ Ba := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow hRb _ h1m.le
    exact div_le_div_of_nonneg_left hR ha hab
  have hmem_bound : ∀ v : Fin n → ℤ, p v ≤ R → ∀ i : Fin n, |(v i : ℝ)| ≤ (Ba : ℝ) := by
    intro v hv i
    have hpow : (supNorm v) ^ m ≤ R / a := by
      have h1 : a * (supNorm v) ^ m ≤ R := (hp_lo v).trans hv
      exact (le_div_iff₀' ha).mpr h1
    have hsup : supNorm v ≤ (R / a) ^ (1 / m) := by
      have hnn := supNorm_nonneg v
      calc
        supNorm v = ((supNorm v) ^ m) ^ (1 / m) := by
          rw [← Real.rpow_mul hnn, mul_one_div_cancel hm.ne', Real.rpow_one]
        _ ≤ (R / a) ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg hnn m) hpow h1m.le
    have hvi : ((v i).natAbs : ℝ) ≤ (R / a) ^ (1 / m) := by
      calc
        ((v i).natAbs : ℝ) = |(v i : ℝ)| := by simpa using (Int.cast_natAbs (v i))
        _ ≤ supNorm v := abs_le_supNorm v i
        _ ≤ (R / a) ^ (1 / m) := hsup
    have hnat : (v i).natAbs ≤ Ba := Nat.le_floor hvi
    calc
      |(v i : ℝ)| = ((v i).natAbs : ℝ) := by simpa using (Int.cast_natAbs (v i)).symm
      _ ≤ (Ba : ℝ) := by exact_mod_cast hnat
  refine ⟨hmem_bound, ?_, ?_⟩
  · apply Nat.mul_le_mul_left
    let boxB : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-(Bb : ℤ)) (Bb : ℤ)
    let boxA : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-(Ba : ℤ)) (Ba : ℤ)
    have hsub : boxB ⊆ boxA.filter (fun v => p v ≤ R) := by
      intro v hv
      rw [Finset.mem_filter]
      rw [Fintype.mem_piFinset] at hv ⊢
      refine ⟨fun i => ?_, ?_⟩
      · have hi := Finset.mem_Icc.mp (hv i)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hsup : supNorm v ≤ (Bb : ℝ) := by
          apply supNorm_le_of_forall v (Bb : ℝ) (Nat.cast_nonneg _)
          intro i
          have hi := Finset.mem_Icc.mp (hv i)
          exact abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
        have hBb_le : (Bb : ℝ) ≤ (R / b) ^ (1 / m) := Nat.floor_le (Real.rpow_nonneg hRb _)
        have hpow : (supNorm v) ^ m ≤ R / b := by
          calc
            (supNorm v) ^ m ≤ ((R / b) ^ (1 / m)) ^ m :=
              Real.rpow_le_rpow (supNorm_nonneg v) (hsup.trans hBb_le) hm.le
            _ = R / b := by
              rw [← Real.rpow_mul hRb, one_div_mul_cancel hm.ne', Real.rpow_one]
        calc
          p v ≤ b * (supNorm v) ^ m := hp_hi v
          _ ≤ b * (R / b) := mul_le_mul_of_nonneg_left hpow hb.le
          _ = R := mul_div_cancel₀ R hb.ne'
    have hcard : boxB.card = (2 * Bb + 1) ^ n := by
      simp only [boxB, Fintype.card_piFinset, card_Icc_neg_nat, Finset.prod_const, Finset.card_fin]
    rw [← hcard]
    exact Finset.card_le_card hsub
  · apply Nat.mul_le_mul_left
    let boxA : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-(Ba : ℤ)) (Ba : ℤ)
    have hcard : boxA.card = (2 * Ba + 1) ^ n := by
      simp only [boxA, Fintype.card_piFinset, card_Icc_neg_nat, Finset.prod_const, Finset.card_fin]
    rw [← hcard]
    exact Finset.card_filter_le boxA (fun v => p v ≤ R)
