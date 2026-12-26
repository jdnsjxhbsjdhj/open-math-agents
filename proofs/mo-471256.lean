import OMAStatements.S_mo_471256

namespace OMA.P_mo_471256

open OMA.S_mo_471256 MvPolynomial MeasureTheory ProbabilityTheory

section algebra
variable {ι : Type} [Fintype ι]


lemma pd_smul (i : ι) (a : ℝ) (p : MvPolynomial ι ℝ) : pderiv i (a • p) = a • pderiv i p := (pderiv i).map_smul a p

lemma pd_comm (i j : ι) (p : MvPolynomial ι ℝ) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q h1 h2 => simp only [map_add, h1, h2]
  | mul_X p k h =>
    have hx : ∀ a b : ι, pderiv a (pderiv b (X k : MvPolynomial ι ℝ)) = 0 := by
      intro a b; rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
    simp only [pderiv_mul, map_add, h, hx, mul_zero, add_zero]; ring

/-- The contraction of the mode i with the propagator. -/
noncomputable def dG (G : Matrix ι ι ℝ) (i : ι) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ j, G i j • (pderiv j).toLinearMap

lemma dG_apply (G : Matrix ι ι ℝ) (i : ι) (p : MvPolynomial ι ℝ) : dG G i p = ∑ j, G i j • pderiv j p := by
  simp [dG, LinearMap.sum_apply]

lemma lap_apply (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    laplace G p = ∑ i, ∑ j, G i j • pderiv i (pderiv j p) := by
  simp [laplace, LinearMap.sum_apply]

lemma pd_lap (G : Matrix ι ι ℝ) (k : ι) (p : MvPolynomial ι ℝ) : pderiv k (laplace G p) = laplace G (pderiv k p) := by
  rw [lap_apply, lap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_smul, pd_comm k i, pd_comm k j]

lemma dG_lap (G G' : Matrix ι ι ℝ) (k : ι) (p : MvPolynomial ι ℝ) : dG G k (laplace G' p) = laplace G' (dG G k p) := by
  rw [dG_apply, dG_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_lap, map_smul]

lemma lap_X {G : Matrix ι ι ℝ} (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    laplace G (X k * p) = X k * laplace G p + (2 : ℝ) • dG G k p := by
  classical
  have h1 : ∀ i j, pderiv i (pderiv j (X k * p)) = X k * pderiv i (pderiv j p) +
      ((if k = i then pderiv j p else 0) + (if k = j then pderiv i p else 0)) := by
    intro i j
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply]
    split_ifs <;> simp <;> ring
  simp only [lap_apply, h1, smul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]
  congr 1
  rw [dG_apply, two_smul]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, hG.apply]
    · intro b _ hb; simp [hb.symm]
    · simp

lemma lapn_X {G : Matrix ι ι ℝ} (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) (n : ℕ) :
    (laplace G ^ (n + 1)) (X k * p) = X k * (laplace G ^ (n + 1)) p +
      (2 * (n + 1 : ℝ)) • dG G k ((laplace G ^ n) p) := by
  induction n with
  | zero => simp [lap_X hG]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), Module.End.mul_apply, ih, map_add, lap_X hG, map_smul, ← dG_lap,
      Module.End.mul_apply, pow_succ' _ n, Module.End.mul_apply, add_assoc, ← add_smul]
    congr 2; push_cast; ring

lemma lap_nil {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p : MvPolynomial ι ℝ) : ∃ N, (laplace G ^ N) p = 0 := by
  have up : ∀ {p : MvPolynomial ι ℝ} {N M : ℕ}, (laplace G ^ N) p = 0 → N ≤ M → (laplace G ^ M) p = 0 := by
    intro p N M h hM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [pow_add, Module.End.mul_apply, h, map_zero]
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨1, by simp [lap_apply]⟩
  | add p q h1 h2 =>
    obtain ⟨N, h1⟩ := h1
    obtain ⟨M, h2⟩ := h2
    exact ⟨max N M, by rw [map_add, up h1 (le_max_left _ _), up h2 (le_max_right _ _), add_zero]⟩
  | mul_X p k h =>
    obtain ⟨N, h⟩ := h
    exact ⟨N + 1, by rw [mul_comm, lapn_X hG, h, up h (Nat.le_succ N)]; simp⟩

lemma heat_eq (s : ℝ) {G : Matrix ι ι ℝ} {p : MvPolynomial ι ℝ} {N M : ℕ} (h : (laplace G ^ N) p = 0) (hM : N ≤ M) :
    heat s G p = ∑ n ∈ Finset.range M, (s ^ n / n.factorial) • (laplace G ^ n) p := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (hM.trans (not_lt.1 hc))
  exact hn (by simp only [pow_add, Module.End.mul_apply, h, map_zero, smul_zero])

lemma heat_add (s : ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p q : MvPolynomial ι ℝ) :
    heat s G (p + q) = heat s G p + heat s G q := by
  obtain ⟨N, h1⟩ := lap_nil hG p
  obtain ⟨M, h2⟩ := lap_nil hG q
  obtain ⟨K, h3⟩ := lap_nil hG (p + q)
  rw [heat_eq s h1 (le_max_left N (max M K)), heat_eq s h2 ((le_max_left M K).trans (le_max_right N _)),
    heat_eq s h3 ((le_max_right M K).trans (le_max_right N _)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [map_add, smul_add]

/-- A linear map that commutes with the Laplace operator commutes with the heat operator. -/
lemma heat_comm (s : ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) (F : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ)
    (hF : ∀ p, F (laplace G p) = laplace G (F p)) (p : MvPolynomial ι ℝ) : F (heat s G p) = heat s G (F p) := by
  have hn : ∀ n, F ((laplace G ^ n) p) = (laplace G ^ n) (F p) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hF, ih, Module.End.mul_apply]
  obtain ⟨N, h⟩ := lap_nil hG p
  rw [heat_eq s h le_rfl, heat_eq s (N := N) (by rw [← hn, h, map_zero]) le_rfl, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul, hn]

noncomputable def heatL (s : ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun := heat s G
  map_add' := heat_add s hG
  map_smul' a p := by
    have := heat_comm s hG (a • LinearMap.id) (fun p => by simp) p
    simpa using this.symm

lemma heatL_apply (s : ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p : MvPolynomial ι ℝ) : heatL s hG p = heat s G p := rfl

lemma heat_C (s : ℝ) (G : Matrix ι ι ℝ) (a : ℝ) : heat s G (C a : MvPolynomial ι ℝ) = C a := by
  rw [heat_eq (N := 1) s (by simp [lap_apply]) le_rfl]; simp

lemma heat_X (s : ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    heat s G (X k * p) = X k * heat s G p + (2 * s) • dG G k (heat s G p) := by
  obtain ⟨N, h⟩ := lap_nil hG p
  have h' : (laplace G ^ (N + 1)) p = 0 := by rw [pow_succ', Module.End.mul_apply, h, map_zero]
  rw [heat_eq s (N := N + 1) (by rw [lapn_X hG, h, h']; simp) le_rfl, Finset.sum_range_succ']
  simp only [lapn_X hG, smul_add, Finset.sum_add_distrib]
  have e1 := heat_eq s h (Nat.le_succ N)
  rw [Finset.sum_range_succ'] at e1
  have e2 := heat_eq s h le_rfl
  nth_rewrite 1 [e1]
  rw [e2, mul_add, Finset.mul_sum, map_sum, Finset.smul_sum]
  have : ∀ n ∈ Finset.range N, (s ^ (n + 1) / ((n + 1).factorial : ℝ)) • (2 * (n + 1 : ℝ)) • dG G k ((laplace G ^ n) p) =
      (2 * s) • dG G k ((s ^ n / (n.factorial : ℝ)) • (laplace G ^ n) p) := by
    intro n _
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    rw [Nat.factorial_succ]; push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl this]
  simp only [mul_smul_comm, pow_zero, Module.End.one_apply]
  abel

lemma heat_dG (s : ℝ) {G G' : Matrix ι ι ℝ} (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    dG G' k (heat s G p) = heat s G (dG G' k p) :=
  heat_comm s hG (dG G' k) (fun p => dG_lap G' G k p) p

lemma unique {F H : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ} (K : ι → MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ) (h1 : ∀ a, F (C a) = H (C a))
    (hF : ∀ k p, F (X k * p) = X k * F p + K k (F p)) (hH : ∀ k p, H (X k * p) = X k * H p + K k (H p))
    (p : MvPolynomial ι ℝ) : F p = H p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact h1 a
  | add p q h1 h2 => rw [map_add, map_add, h1, h2]
  | mul_X p k h => rw [mul_comm, hF, hH, h]

lemma dG_add (G G' : Matrix ι ι ℝ) (k : ι) (p : MvPolynomial ι ℝ) : dG (G + G') k p = dG G k p + dG G' k p := by
  simp only [dG_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma heat_heat_neg (s : ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p : MvPolynomial ι ℝ) : heat (-s) G (heat s G p) = p := by
  refine unique (F := heatL (-s) hG ∘ₗ heatL s hG) (H := LinearMap.id) (fun _ => 0) ?_ ?_ ?_ p
  · intro a; simp only [LinearMap.comp_apply, heatL_apply, heat_C, LinearMap.id_apply]
  · intro k p
    simp only [LinearMap.comp_apply, heatL_apply]
    rw [heat_X s hG, heat_add _ hG, heat_X _ hG, ← heatL_apply (-s) hG ((2 * s) • _), map_smul, heatL_apply,
      ← heat_dG (-s) hG, LinearMap.zero_apply, add_assoc, ← add_smul]
    simp
  · intro k p; simp

lemma heat_sg (s : ℝ) {G G' : Matrix ι ι ℝ} (hG : G.IsSymm) (hG' : G'.IsSymm) (p : MvPolynomial ι ℝ) :
    heat s (G + G') p = heat s G (heat s G' p) := by
  refine unique (F := heatL s (hG.add hG')) (H := heatL s hG ∘ₗ heatL s hG')
    (fun k => (2 * s) • dG (G + G') k) ?_ ?_ ?_ p
  · intro a; simp only [LinearMap.comp_apply, heatL_apply, heat_C]
  · intro k p; simp only [heatL_apply]; rw [heat_X s (hG.add hG')]; rfl
  · intro k p
    simp only [LinearMap.comp_apply, heatL_apply]
    rw [heat_X s hG', heat_add _ hG, heat_X _ hG, ← heatL_apply s hG ((2 * s) • _), map_smul, heatL_apply,
      ← heat_dG s hG, LinearMap.smul_apply, dG_add, smul_add, add_assoc]

lemma bv_eq (G : Matrix ι ι ℝ) (V : ι → MvPolynomial ι ℝ) : bv G V = ∑ i, (X i * V i - dG G i (V i)) := by
  simp only [bv, dG_apply]

lemma wick_koszul {G : Matrix ι ι ℝ} (hG : G.IsSymm) (V : ι → MvPolynomial ι ℝ) :
    wick G (∑ i, X i * V i) = bv G fun i => wick G (V i) := by
  rw [wick, ← heatL_apply _ hG, map_sum, bv_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heatL_apply, heat_X _ hG, wick]
  norm_num [sub_eq_add_neg]

lemma koszul (p : MvPolynomial ι ℝ) : ∃ V : ι → MvPolynomial ι ℝ, p = C (constantCoeff p) + ∑ i, X i * V i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q h1 h2 =>
    obtain ⟨V, hV⟩ := h1
    obtain ⟨W, hW⟩ := h2
    refine ⟨V + W, ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
    nth_rewrite 1 [hV, hW]; ring
  | mul_X p k _ =>
    refine ⟨Pi.single k p, ?_⟩
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp

lemma const_koszul (V : ι → MvPolynomial ι ℝ) : constantCoeff (∑ i, X i * V i) = 0 := by simp [map_sum]

lemma wick_heat {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p : MvPolynomial ι ℝ) : wick G (heat (1 / 2) G p) = p := by
  have := heat_heat_neg (1 / 2) hG p
  rwa [show -(1 / 2 : ℝ) = -1 / 2 by ring] at this
lemma heat_wick {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p : MvPolynomial ι ℝ) : heat (1 / 2) G (wick G p) = p := by
  have := heat_heat_neg (-1 / 2) hG p
  rwa [show -(-1 / 2 : ℝ) = 1 / 2 by ring] at this

lemma homology {G : Matrix ι ι ℝ} (hG : G.IsSymm) (p : MvPolynomial ι ℝ) (c : ℝ) :
    (∃ V, p = C c + bv G V) ↔ c = classOf G p := by
  constructor
  · rintro ⟨V, rfl⟩
    have h : bv G V = wick G (∑ i, X i * heat (1 / 2) G (V i)) := by
      rw [wick_koszul hG]; simp only [wick_heat hG]
    rw [classOf, heat_add _ hG, heat_C, h, heat_wick hG, map_add, const_koszul]; simp
  · rintro rfl
    obtain ⟨V, hV⟩ := koszul (heat (1 / 2) G p)
    refine ⟨fun i => wick G (V i), ?_⟩
    rw [← wick_koszul hG]
    have := congrArg (wick G) hV
    rw [wick_heat hG] at this
    rw [classOf]
    nth_rewrite 1 [this]
    rw [wick, heat_add _ hG, heat_C]; rfl

lemma quartic {G : Matrix ι ι ℝ} (hG : G.IsSymm) (a : ι → ℝ) (q : MvPolynomial ι ℝ) (s : ℝ) (hq : q = ∑ i, a i • X i)
    (hs : s = ∑ i, ∑ j, a i * G i j * a j) :
    wick G (q ^ 4) = q ^ 4 - (6 * s) • q ^ 2 + C (3 * s ^ 2) ∧ wick G (q ^ 2) = q ^ 2 - C s := by
  classical
  let D : MvPolynomial ι ℝ → MvPolynomial ι ℝ := fun p => ∑ i, a i • dG G i p
  have hD : ∀ p r, D (p * r) = p * D r + r * D p := by
    intro p r
    simp only [D, dG_apply, pderiv_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_add, mul_smul_comm]; rw [add_comm, mul_comm (pderiv j p)]
  have hDa : ∀ p r, D (p + r) = D p + D r := by
    intro p r; simp only [D, map_add, smul_add, Finset.sum_add_distrib]
  have hDC : ∀ c, D (C c) = 0 := by intro c; simp [D, dG_apply]
  have hDq : D q = C s := by
    simp only [D, dG_apply, hq, hs, map_sum, pd_smul, pderiv_X, Pi.single_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, smul_smul, smul_smul, smul_eq_C_mul, mul_one]
    · intro b _ hb; rw [if_neg hb]; simp
    · simp
  have step : ∀ p, wick G (q * p) = q * wick G p - D (wick G p) := by
    intro p
    rw [hq, Finset.sum_mul, wick, ← heatL_apply _ hG, map_sum, Finset.sum_mul]
    simp only [D, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, heatL_apply, heat_X _ hG, wick, smul_mul_assoc, ← smul_sub]
    norm_num [sub_eq_add_neg]
  have w0 : wick G (1 : MvPolynomial ι ℝ) = 1 := by have := heat_C (-1 / 2) G 1; rwa [C_1] at this
  have w1 : wick G q = q := by
    have := step 1; rw [w0, mul_one, show D 1 = 0 by rw [← C_1, hDC], sub_zero] at this; exact this
  have w2 : wick G (q * q) = q * q - C s := by rw [step, w1, hDq]
  have e2 : D (q * q - C s) = 2 * q * C s := by
    rw [sub_eq_add_neg, ← C_neg, hDa, hDC, hD, hDq]; ring
  have w3 : wick G (q * (q * q)) = q * (q * q - C s) - 2 * q * C s := by rw [step, w2, e2]
  have e3 : D (q * (q * q - C s) - 2 * q * C s) = 3 * q ^ 2 * C s - 3 * C s ^ 2 := by
    have : q * (q * q - C s) - 2 * q * C s = q * (q * q - C s) + C (-2 * s) * q := by
      rw [C_mul, C_neg]; simp only [map_ofNat]; ring
    rw [this, hDa, hD, hD, e2, hDC, hDq, C_mul, C_neg]; simp only [map_ofNat]; ring
  refine ⟨?_, by rw [pow_two]; exact w2⟩
  rw [show q ^ 4 = q * (q * (q * q)) by ring, step, w3, e3]
  simp only [smul_eq_C_mul, C_mul, C_pow, map_ofNat]; ring

end algebra

/-! ### The Gaussian expectation -/

section gauss

lemma int_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal) (by simp)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).1 ?_
  simpa [norm_pow] using h

lemma stein (n : ℕ) : ∫ x : ℝ, x ^ (n + 1) ∂(gaussianReal 0 1) = n * ∫ x : ℝ, x ^ (n - 1) ∂(gaussianReal 0 1) := by
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  have hint : ∀ m : ℕ, Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ m) := by
    intro m
    have := int_pow m
    rw [gaussianReal_of_var_ne_zero _ h1, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (by simp [gaussianPDF])] at this
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ n)
      (n * (gaussianPDFReal 0 1 x * x ^ (n - 1)) - gaussianPDFReal 0 1 x * x ^ (n + 1)) x := by
    intro x
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (- x * gaussianPDFReal 0 1 x) x := by
      have h3 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
        have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
        refine this.congr_deriv ?_
        simp; ring
      have := h3.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
      rw [gaussianPDFReal_def]
      refine this.congr_deriv ?_
      ring
    refine (h2.mul (hasDerivAt_pow n x)).congr_deriv ?_
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((hint (n - 1)).const_mul (n : ℝ)).sub (hint (n + 1))) (hint n)
  rw [integral_sub ((hint (n - 1)).const_mul _) (hint (n + 1)), integral_const_mul] at h0
  rw [integral_gaussianReal_eq_integral_smul h1, integral_gaussianReal_eq_integral_smul h1]
  simp only [smul_eq_mul]
  linarith

variable {κ : Type} [Fintype κ]


lemma eval_mon (n : κ →₀ ℕ) (a : ℝ) (ξ : κ → ℝ) : eval ξ (monomial n a) = a * ∏ i, ξ i ^ n i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]

lemma int_mon (n : κ →₀ ℕ) (a : ℝ) : Integrable (fun ξ : κ → ℝ => eval ξ (monomial n a)) (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  simp only [eval_mon]
  exact (Integrable.fintype_prod fun i => int_pow (n i)).const_mul a

lemma int_poly (p : MvPolynomial κ ℝ) : Integrable (fun ξ : κ → ℝ => eval ξ p) (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a => exact int_mon n a
  | add p q h1 h2 => simp only [map_add]; exact h1.add h2

lemma val_mon (n : κ →₀ ℕ) (a : ℝ) : ∫ ξ : κ → ℝ, eval ξ (monomial n a) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
    a * ∏ i, ∫ x : ℝ, x ^ n i ∂(gaussianReal 0 1) := by
  simp only [eval_mon]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ n i)]

lemma stein_pi (k : κ) (p : MvPolynomial κ ℝ) :
    ∫ ξ : κ → ℝ, eval ξ (X k * p) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = ∫ ξ : κ → ℝ, eval ξ (pderiv k p) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [pderiv_monomial, X, monomial_mul, one_mul, val_mon, val_mon, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← Finset.mul_prod_erase (a := k) _ _ (Finset.mem_univ k),
      ← mul_assoc]
    congr 1
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
      rw [add_comm, stein]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have : k ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp [Finsupp.single_apply, this]
  | add p q h1 h2 =>
    simp only [mul_add, map_add]
    rw [integral_add (int_poly _) (int_poly _), integral_add (int_poly _) (int_poly _), h1, h2]

variable {ι : Type} [Fintype ι]

/-- Substitution of the noise. -/
noncomputable def sub (A : Matrix ι κ ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial κ ℝ :=
  aeval fun i => ∑ k, A i k • X k

lemma eval_sub (A : Matrix ι κ ℝ) (ξ : κ → ℝ) (p : MvPolynomial ι ℝ) :
    eval ξ (sub A p) = eval (A.mulVec ξ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add p q h1 h2 => simp only [map_add, h1, h2]
  | mul_X p k h =>
    simp only [map_mul, h]
    simp [sub, Matrix.mulVec, dotProduct, smul_eq_C_mul]

lemma chain (A : Matrix ι κ ℝ) (k : κ) (p : MvPolynomial ι ℝ) :
    pderiv k (sub A p) = ∑ j, A j k • sub A (pderiv j p) := by
  classical
  have hX : ∀ i, pderiv k (sub A (X i)) = C (A i k) := by
    intro i
    simp only [sub, aeval_X, map_sum, pd_smul, pderiv_X, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp [smul_eq_C_mul]
    · intro b _ hb; rw [if_neg hb]; simp
    · simp
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add p q h1 h2 => simp only [map_add, h1, h2, smul_add, Finset.sum_add_distrib]
  | mul_X p i h =>
    simp only [map_mul, pderiv_mul, h, hX, map_add, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      smul_mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [smul_eq_C_mul, mul_comm]
    · intro b _ hb; simp [pderiv_X, Pi.single_apply, hb.symm]
    · simp

lemma expect_bv (A : Matrix ι κ ℝ) (V : ι → MvPolynomial ι ℝ) :
    ∫ ξ : κ → ℝ, eval (A.mulVec ξ) (bv (A * A.transpose) V) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = 0 := by
  have hI : ∀ p : MvPolynomial ι ℝ, Integrable (fun ξ : κ → ℝ => eval (A.mulVec ξ) p) (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    intro p; simp only [← eval_sub]; exact int_poly _
  have hX : ∀ i p, ∫ ξ : κ → ℝ, eval (A.mulVec ξ) (X i * p) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∑ j, (A * A.transpose) i j * ∫ ξ : κ → ℝ, eval (A.mulVec ξ) (pderiv j p) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) := by
    intro i p
    have h1 : ∀ ξ : κ → ℝ, eval (A.mulVec ξ) (X i * p) = ∑ k, A i k * eval ξ (X k * sub A p) := by
      intro ξ
      simp only [map_mul, eval_X, eval_sub, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    simp only [h1]
    rw [integral_finset_sum _ fun k _ => (int_poly _).const_mul _]
    have h2 : ∀ k, ∫ ξ : κ → ℝ, A i k * eval ξ (X k * sub A p) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
        ∑ j, A i k * A j k * ∫ ξ : κ → ℝ, eval (A.mulVec ξ) (pderiv j p) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) := by
      intro k
      rw [integral_const_mul, stein_pi, chain]
      simp only [map_sum, smul_eval, eval_sub]
      rw [integral_finset_sum _ fun j _ => (hI _).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; rfl
  simp only [bv, map_sum, map_sub]
  rw [integral_finset_sum _ fun i _ => ?_]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_sub (hI _) (integrable_finset_sum _ fun j _ => ?_), hX, integral_finset_sum _ fun j _ => ?_]
    · rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_eval]; rw [integral_const_mul]
    · simp only [smul_eval]; exact (hI _).const_mul _
    · simp only [smul_eval]; exact (hI _).const_mul _
  · refine (hI _).sub (integrable_finset_sum _ fun j _ => ?_)
    simp only [smul_eval]; exact (hI _).const_mul _

end gauss

theorem solution : type_of% @OMA.S_mo_471256.main := by
  intro ι _ G hG
  refine ⟨⟨LinearEquiv.ofLinear (heatL (-1 / 2) hG) (heatL (1 / 2) hG)
      (LinearMap.ext fun p => wick_heat hG p) (LinearMap.ext fun p => heat_wick hG p),
      fun _ => rfl, fun _ => rfl, wick_koszul hG⟩, homology hG, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro κ _ A hA p
    obtain ⟨V, hV⟩ := (homology hG p _).2 rfl
    have hI : ∀ p : MvPolynomial ι ℝ, Integrable (fun ξ : κ → ℝ => eval (A.mulVec ξ) p)
        (Measure.pi fun _ : κ => gaussianReal 0 1) := by
      intro p; simp only [← eval_sub]; exact int_poly _
    conv_lhs => rw [hV]
    simp only [map_add]
    rw [integral_add (hI _) (hI _), hA, expect_bv]
    simp
  · intro p; rw [classOf, heat_wick hG]
  · intro a q s hq hs
    have hq0 : constantCoeff (q ^ 4) = 0 := by rw [map_pow, hq]; simp [map_sum]
    have hq0' : constantCoeff (q ^ 2) = 0 := by rw [map_pow, hq]; simp [map_sum]
    obtain ⟨h4, h2⟩ := quartic hG a q s hq hs
    refine ⟨h4, by rw [classOf, heat_wick hG, hq0], ?_⟩
    have e4 : q ^ 4 = wick G (q ^ 4) + ((6 * s) • (wick G (q ^ 2) + C s) + C (-(3 * s ^ 2))) := by
      rw [h4, h2, C_neg]; ring
    have e2 : heatL (1 / 2) hG (q ^ 4) = q ^ 4 + ((6 * s) • (q ^ 2 + C s) + C (-(3 * s ^ 2))) := by
      conv_lhs => rw [e4]
      simp only [map_add, map_smul, heatL_apply, heat_wick hG, heat_C]
    rw [classOf, ← heatL_apply _ hG, e2]
    simp only [map_add, constantCoeff_smul, hq0, hq0', constantCoeff_C, smul_eq_mul]
    ring
  · intro G' hG' p; exact heat_sg _ hG hG' p

end OMA.P_mo_471256

theorem OMA.solution : type_of% @OMA.S_mo_471256.main := OMA.P_mo_471256.solution
