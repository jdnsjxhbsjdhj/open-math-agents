import OMAStatements.S_mo_246857

open OMA.S_mo_246857 Polynomial

private theorem power_pair (r : ℕ) (d : ℚ) (n : ℕ) :
    chowPow (lambdaF r d) (n + 1) =
      (X ^ (n + 1), C (((n + 1 : ℕ) : ℚ) * -(d / (r : ℚ))) * X ^ n) := by
  induction n with
  | zero => simp [chowPow, chowMul, lambdaF]
  | succ n ih =>
    rw [chowPow, ih]
    simp only [lambdaF, chowMul, Prod.mk.injEq]
    constructor
    · exact (pow_succ X (n + 1)).symm
    · rw [mul_assoc, ← pow_succ, mul_comm (X ^ (n + 1)) (C _),
        ← add_mul, ← map_add]
      congr 2
      push_cast
      ring

private theorem top_pair (r : ℕ) (d a : ℚ) :
    topDeg r d (X ^ r, C a * X ^ (r - 1)) = d + a := by
  simp [topDeg, coeff_C_mul_X_pow]

private theorem intersections (r s : ℕ) (dF dE : ℚ)
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hsr : s < r) :
    topDeg r dF (chowPow (lambdaF r dF) r) = 0 ∧
    topDeg r dF (chowMul (subClass r s (dF - dE)) (X ^ s, 0)) = dE ∧
    topDeg r dF (chowMul (subClass r s (dF - dE)) (chowPow (lambdaF r dF) s)) =
      (s : ℚ) * (dE / (s : ℚ) - dF / (r : ℚ)) := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hpow (n : ℕ) (hn : 1 ≤ n) :
      chowPow (lambdaF r dF) n = (X ^ n, C ((n : ℚ) * -(dF / (r : ℚ))) * X ^ (n - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact power_pair r dF k
  have h1 : r - s + s = r := by omega
  have h2 : r - s - 1 + s = r - 1 := by omega
  have h3 : r - s + (s - 1) = r - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hpow r (by omega), top_pair]
    field_simp
    <;> ring
  · simp only [subClass, chowMul, mul_zero, zero_add, mul_assoc, ← pow_add, h1, h2]
    rw [top_pair]
    ring
  · rw [hpow s hs]
    simp only [subClass, chowMul, mul_assoc, ← pow_add, h1, h2]
    rw [← mul_assoc (X ^ (r - s)), mul_comm (X ^ (r - s)) (C _),
      mul_assoc, ← pow_add, h3, ← add_mul, ← map_add, top_pair]
    field_simp
    <;> ring

private theorem hilb_eventual (d : ℕ) (muE muF c : ℚ) (LE LF : Polynomial ℚ)
    (hd : 1 ≤ d) (hzero : d = 1 → LE = 0 ∧ LF = 0)
    (hdeg : 2 ≤ d → LE.natDegree ≤ d - 2 ∧ LF.natDegree ≤ d - 2)
    (hlt : muE < muF) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (redHilb d muE c LE).eval (m : ℚ) < (redHilb d muF c LF).eval (m : ℚ) := by
  have hfac : (0 : ℚ) < (Nat.factorial (d - 1) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (d - 1)
  let a := (muF + c) / (Nat.factorial (d - 1) : ℚ) -
    (muE + c) / (Nat.factorial (d - 1) : ℚ)
  have ha : 0 < a := sub_pos.mpr (div_lt_div_of_pos_right (by linarith) hfac)
  have heval (x : ℚ) :
      (redHilb d muF c LF).eval x - (redHilb d muE c LE).eval x =
        a * x ^ (d - 1) + (LF - LE).eval x := by
    simp [redHilb, a]
    ring
  by_cases hd1 : d = 1
  · obtain ⟨hE, hF⟩ := hzero hd1
    refine ⟨0, fun m _ => sub_pos.mp ?_⟩
    change 0 < (redHilb d muF c LF).eval (m : ℚ) - (redHilb d muE c LE).eval (m : ℚ)
    rw [heval]
    simpa [hd1, hE, hF] using ha
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hE, hF⟩ := hdeg hd2
  let p : Polynomial ℚ := C a * X ^ (d - 1) + (LF - LE)
  have ht : (LF - LE).natDegree < d - 1 :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) (by omega))
  have hp : p.natDegree = d - 1 := by
    rw [show p = _ from rfl, natDegree_add_eq_left_of_natDegree_lt]
    · simp [ha.ne']
    · simpa [ha.ne'] using ht
  have hl : 0 < p.leadingCoeff := by
    rw [leadingCoeff, hp]
    simpa [p, coeff_eq_zero_of_natDegree_lt ht, coeff_C_mul_X_pow] using ha
  let q := p.map (Rat.castHom ℝ)
  have hqd : 0 < q.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [show q = p.map (Rat.castHom ℝ) from rfl, natDegree_map, hp]
    omega
  have hql : 0 ≤ q.leadingCoeff := by
    rw [show q = p.map (Rat.castHom ℝ) from rfl, leadingCoeff_map]
    change (0 : ℝ) ≤ (↑p.leadingCoeff : ℝ)
    exact_mod_cast hl.le
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    ((q.tendsto_atTop_of_leadingCoeff_nonneg hqd hql).eventually_gt_atTop 0)
  obtain ⟨N, hN⟩ := exists_nat_gt x
  refine ⟨N, fun m hm => sub_pos.mp ?_⟩
  have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : Rat.castHom ℝ (m : ℚ) = (m : ℝ) := by simp
  have hval := hx (m : ℝ) (hN.le.trans hNm)
  rw [show q = p.map (Rat.castHom ℝ) from rfl, ← hcast, eval_map_apply] at hval
  change (0 : ℝ) < (↑(p.eval (m : ℚ)) : ℝ) at hval
  have hpval : 0 < p.eval (m : ℚ) := by exact_mod_cast hval
  change 0 < (redHilb d muF c LF).eval (m : ℚ) - (redHilb d muE c LE).eval (m : ℚ)
  rw [heval]
  simpa [p] using hpval

theorem OMA.solution : type_of% @OMA.S_mo_246857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r s dF dE hr hs hsr
    dsimp only
    obtain ⟨h0, h1, h2⟩ := intersections r s dF dE hr hs hsr
    have hs' : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
    refine ⟨h0, h1, h2, ?_, ?_⟩
    · rw [h2, ← mul_zero (s : ℚ), mul_lt_mul_iff_right₀ hs', sub_neg]
    · rw [h2, ← mul_zero (s : ℚ), mul_le_mul_iff_right₀ hs', sub_nonpos]
  · intro dF dE
    simp [subClass, chowMul, topDeg, ← pow_two, coeff_C_mul_X, mul_comm X (C _)]
    ring
  · intro d muE muF c LE LF hd hz ht
    refine ⟨hilb_eventual d muE muF c LE LF hd hz ht, ?_⟩
    rintro ⟨N, hN⟩
    by_contra! hlt
    obtain ⟨M, hM⟩ := hilb_eventual d muF muE c LF LE hd
      (fun h => (hz h).symm) (fun h => (ht h).symm) hlt
    exact (not_lt_of_ge (hN (max N M) (le_max_left _ _))) (hM _ (le_max_right _ _))
  · intro mu c chiE chiF h
    refine ⟨0, fun m _ => ?_⟩
    simpa [redHilb] using h
