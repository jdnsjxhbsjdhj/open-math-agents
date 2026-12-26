import OMAStatements.S_mo_206710

-- Part 1 only. First proof in PR #207822, current argument from PR #181856.
-- See Ofer Zeitouni on the Gaussian law, https://mathoverflow.net/questions/206710#comment512503_206710
-- Perplexity Claude Opus 5.6 High drafted the shortening.
-- Perplexity GPT-6.3 Astra High revised and checked it.
-- Codex GPT-6.3 Astra followed Lean's have suggestion and independently verified this file.
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X l h v ε δ e d b
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    have z : {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp [d]
    rw [z]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S (i : Fin n) (ω : Ω) := ∑ j, X i j ω * v j
  let u := δ / Real.sqrt n
  have us : u ^ 2 = δ ^ 2 / n := by dsimp [u]; rw [div_pow, Real.sq_sqrt hn'.le]
  have g (i : Fin n) : HasSubgaussianMGF (S i) ⟨ε ^ 2, sq_nonneg ε⟩ P := by
    have q (j : Fin m) : HasSubgaussianMGF (X i j) 1 P := by
      have a : AEMeasurable (X i j) P :=
        AEMeasurable.of_map_ne_zero (by rw [l i j]; exact IsProbabilityMeasure.ne_zero _)
      refine ⟨fun t => ?_, fun t => ?_⟩
      · have p := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
        rw [← l i j] at p
        exact (integrable_map_measure (by fun_prop) a).mp p
      · rw [mgf_gaussianReal (l i j)]
        simp
    have hi : iIndepFun (fun j : Fin m => X i j) P :=
      h.precomp (g := fun j : Fin m => (i, j)) (fun a b h => by simpa using h)
    let c : Fin m → NNReal := fun j => ⟨v j ^ 2, sq_nonneg _⟩
    have hj : iIndepFun (fun j : Fin m => fun ω => v j * X i j ω) P :=
      hi.comp (fun j x => v j * x) (fun j => by fun_prop)
    have s := HasSubgaussianMGF.sum_of_iIndepFun hj
      (s := Finset.univ) (c := fun j => c j * 1) (fun j _ => (q j).const_mul (v j))
    have hc : ((∑ j, c j * 1 : NNReal) : ℝ) ≤ ε ^ 2 := by
      simp only [NNReal.coe_sum, mul_one]
      exact (Real.sqrt_le_left e.le).mp b
    rw [show S i = fun ω => ∑ j, v j * X i j ω by
      funext ω; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)]
    refine ⟨s.integrable_exp_mul, fun t => (s.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) (by norm_num)
  let T (Y : Ω → ℝ) := {ω | u ≤ Y ω}
  let a := Real.exp (-δ ^ 2 / (2 * n * ε ^ 2))
  have w (Y : Ω → ℝ) (k : HasSubgaussianMGF Y ⟨ε ^ 2, sq_nonneg ε⟩ P) : P.real (T Y) ≤ a := by
    have eq : -u ^ 2 / (2 * ε ^ 2) = -δ ^ 2 / (2 * n * ε ^ 2) := by rw [us]; field_simp
    dsimp [a]
    rw [← eq]
    exact k.measure_ge_le (div_pos d (Real.sqrt_pos.mpr hn')).le
  have k : {ω | δ ≤ Real.sqrt (∑ i, S i ω ^ 2)} ⊆ ⋃ i : Fin n, (T (S i) ∪ T (-S i)) := by
    intro ω hw
    have total : ∑ _i : Fin n, u ^ 2 ≤ ∑ i, S i ω ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, us,
        mul_div_cancel₀ _ hn'.ne']
      exact (Real.le_sqrt' d).mp hw
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change u ≤ S i ω ∨ u ≤ -S i ω
    exact le_abs.mp ((le_abs_self u).trans (sq_le_sq.mp hi))
  have row (i : Fin n) : P.real (T (S i) ∪ T (-S i)) ≤ a + a :=
    (measureReal_union_le _ _).trans (add_le_add (w _ (g i)) (w _ (g i).neg))
  calc
    _ ≤ P.real (⋃ i : Fin n, (T (S i) ∪ T (-S i))) := measureReal_mono k
    _ ≤ ∑ i : Fin n, P.real (T (S i) ∪ T (-S i)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (a + a) := Finset.sum_le_sum fun i _ => row i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [a]
      ring
