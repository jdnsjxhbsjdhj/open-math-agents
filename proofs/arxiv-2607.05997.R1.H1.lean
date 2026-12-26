import OMAReductions.R_arxiv_2607_05997_R1

-- Credit: @dynamicwebpaige

namespace OMAProof.DirichletCyc

open MeasureTheory Filter Topology Set Metric
open OMA.S_arxiv_2607_05997 (RealCoordinates evaluate ContainsPatch dirichletNormSq IsCyclic)
open scoped BigOperators Nat Pointwise

private def toComplex {n : ℕ} (x : RealCoordinates n) : Fin n → ℂ :=
  fun i => ⟨x (Sum.inl i), x (Sum.inr i)⟩

private def ofComplex {n : ℕ} (z : Fin n → ℂ) : RealCoordinates n :=
  WithLp.toLp 2 (Sum.elim (fun i => (z i).re) (fun i => (z i).im))

private lemma toComplex_ofComplex {n : ℕ} (z : Fin n → ℂ) :
    toComplex (ofComplex z) = z := by
  ext i
  rfl

private lemma ofComplex_toComplex {n : ℕ} (x : RealCoordinates n) :
    ofComplex (toComplex x) = x := by
  ext j
  cases j <;> rfl

private lemma toComplex_zero {n : ℕ} :
    toComplex (0 : RealCoordinates n) = 0 := by
  ext i
  rfl

private lemma toComplex_smul {n : ℕ} (r : ℝ) (x : RealCoordinates n) (i : Fin n) :
    toComplex (r • x) i = (r : ℂ) * toComplex x i := by
  apply Complex.ext <;> simp [toComplex]

private lemma norm_sq_eq_sum_norm_sq {n : ℕ} (x : RealCoordinates n) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖toComplex x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  simp [toComplex, sq]

private lemma norm_toComplex_le_norm {n : ℕ} (x : RealCoordinates n) (i : Fin n) :
    ‖toComplex x i‖ ≤ ‖x‖ := by
  have hsq : ‖toComplex x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖toComplex x j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (toComplex x i), norm_nonneg x]

private def csmul {n : ℕ} (w : ℂ) (x : RealCoordinates n) : RealCoordinates n :=
  ofComplex (fun i => w * toComplex x i)

private lemma toComplex_csmul {n : ℕ} (w : ℂ) (x : RealCoordinates n) (i : Fin n) :
    toComplex (csmul w x) i = w * toComplex x i := by
  simp [csmul, toComplex_ofComplex]

private lemma csmul_real {n : ℕ} (r : ℝ) (x : RealCoordinates n) :
    csmul (r : ℂ) x = r • x := by
  apply (ofComplex_toComplex _).symm.trans
  rw [← ofComplex_toComplex (r • x)]
  congr 1
  ext i
  rw [toComplex_csmul, toComplex_smul]

private lemma norm_csmul {n : ℕ} (w : ℂ) (x : RealCoordinates n) :
    ‖csmul w x‖ = ‖w‖ * ‖x‖ := by
  have hsq : ‖csmul w x‖ ^ 2 = (‖w‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq, mul_pow, norm_sq_eq_sum_norm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toComplex_csmul, norm_mul, mul_pow]
  nlinarith [norm_nonneg (csmul w x), mul_nonneg (norm_nonneg w) (norm_nonneg x)]

private lemma evaluate_eq_sum {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) :
    evaluate P x = ∑ k ∈ P.support, MvPolynomial.coeff k P * ∏ i : Fin n, toComplex x i ^ k i := by
  change MvPolynomial.eval (toComplex x) P = _
  rw [MvPolynomial.eval_eq']

private lemma evaluate_mul {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) :
    evaluate (P * Q) x = evaluate P x * evaluate Q x :=
  map_mul _ P Q

private lemma evaluate_sub {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) :
    evaluate (P - Q) x = evaluate P x - evaluate Q x :=
  map_sub _ P Q

private lemma evaluate_one {n : ℕ} (x : RealCoordinates n) :
    evaluate (1 : MvPolynomial (Fin n) ℂ) x = 1 :=
  map_one _

private lemma evaluate_C {n : ℕ} (c : ℂ) (x : RealCoordinates n) :
    evaluate (MvPolynomial.C c) x = c :=
  MvPolynomial.eval_C c

private lemma evaluate_zero_eq_coeff_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    evaluate P 0 = MvPolynomial.coeff 0 P := by
  change MvPolynomial.eval (toComplex 0) P = _
  rw [toComplex_zero, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

private lemma continuous_toComplex_apply {n : ℕ} (i : Fin n) :
    Continuous (fun x : RealCoordinates n => toComplex x i) := by
  have hre : Continuous (fun x : RealCoordinates n => x (Sum.inl i)) :=
    (EuclideanSpace.proj (Sum.inl i)).continuous
  have him : Continuous (fun x : RealCoordinates n => x (Sum.inr i)) :=
    (EuclideanSpace.proj (Sum.inr i)).continuous
  have heq : (fun x : RealCoordinates n => toComplex x i) =
      fun x => ((x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I) := by
    ext x
    apply Complex.ext <;> simp [toComplex]
  rw [heq]
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

private lemma continuous_evaluate {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (evaluate P) := by
  have heq : evaluate P = fun x =>
      ∑ k ∈ P.support, MvPolynomial.coeff k P * ∏ i : Fin n, toComplex x i ^ k i :=
    funext (evaluate_eq_sum P)
  rw [heq]
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_toComplex_apply i).pow (k i))

private noncomputable def dirWeight (n : ℕ) (α : ℝ) (k : Fin n →₀ ℕ) : ℝ :=
  let degree := ∑ i : Fin n, k i
  Real.rpow ((n + degree : ℕ) : ℝ) α *
    (((n - 1)! : ℝ) * (∏ i : Fin n, ((k i)! : ℝ)) / ((n - 1 + degree)! : ℝ))

private lemma dirWeight_pos {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : Fin n →₀ ℕ) :
    0 < dirWeight n α k := by
  unfold dirWeight
  have h1 : (0 : ℝ) < ((n + ∑ i : Fin n, k i : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < Real.rpow ((n + ∑ i : Fin n, k i : ℕ) : ℝ) α :=
    Real.rpow_pos_of_pos h1 α
  have h3 : (0 : ℝ) < ((n - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h4 : (0 : ℝ) < ∏ i : Fin n, ((k i)! : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h5 : (0 : ℝ) < ((n - 1 + ∑ i : Fin n, k i)! : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_pos h2 (div_pos (mul_pos h3 h4) h5)

private lemma dirichletNormSq_eq_sum_dirWeight {n : ℕ} (α : ℝ) (R : MvPolynomial (Fin n) ℂ) :
    dirichletNormSq α R = ∑ k ∈ R.support, dirWeight n α k * ‖MvPolynomial.coeff k R‖ ^ 2 :=
  rfl

private lemma norm_evaluate_sq_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (R : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) :
    ‖evaluate R x‖ ^ 2 ≤ dirichletNormSq α R *
      ∑ k ∈ R.support, (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) / dirWeight n α k := by
  have htri : ‖evaluate R x‖ ≤
      ∑ k ∈ R.support, ‖MvPolynomial.coeff k R‖ * ∏ i : Fin n, ‖toComplex x i‖ ^ k i := by
    rw [evaluate_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_prod]
    exact le_of_eq (by congr 1; exact Finset.prod_congr rfl fun i _ => norm_pow _ _)
  have hrew : (∑ k ∈ R.support, ‖MvPolynomial.coeff k R‖ * ∏ i : Fin n, ‖toComplex x i‖ ^ k i) =
      ∑ k ∈ R.support, (Real.sqrt (dirWeight n α k) * ‖MvPolynomial.coeff k R‖) *
        ((∏ i : Fin n, ‖toComplex x i‖ ^ k i) / Real.sqrt (dirWeight n α k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw : Real.sqrt (dirWeight n α k) ≠ 0 :=
      (Real.sqrt_pos.mpr (dirWeight_pos hn α k)).ne'
    field_simp [hw]
  have hsq : ‖evaluate R x‖ ^ 2 ≤
      (∑ k ∈ R.support, (Real.sqrt (dirWeight n α k) * ‖MvPolynomial.coeff k R‖) *
        ((∏ i : Fin n, ‖toComplex x i‖ ^ k i) / Real.sqrt (dirWeight n α k))) ^ 2 := by
    rw [← hrew]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  refine hsq.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
  rw [dirichletNormSq_eq_sum_dirWeight]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (dirWeight_pos hn α k).le]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, Real.sq_sqrt (dirWeight_pos hn α k).le, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm (k i) 2]

private lemma sum_inv_dirWeight_degree_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (x : RealCoordinates n) (hx : ‖x‖ = 1) (d : ℕ) :
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
      (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) /
        dirWeight n α (Finsupp.equivFunOnFinite.symm k) ≤
      (((n + d : ℕ) : ℝ) ^ (α - ((n - 1 : ℕ) : ℝ)))⁻¹ := by
  have hsum_z : ∑ i : Fin n, ‖toComplex x i‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_norm_sq, hx, one_pow]
  have hnd_pos : (0 : ℝ) < ((n + d : ℕ) : ℝ) := by positivity
  have hrew : ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
        (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) /
          dirWeight n α (Finsupp.equivFunOnFinite.symm k) =
      (((n + d : ℕ) : ℝ) ^ α)⁻¹ * (Nat.choose (n - 1 + d) (n - 1) : ℝ) *
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
          (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin n, (‖toComplex x i‖ ^ 2) ^ k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : ∑ i : Fin n, k i = d := (Finset.mem_piAntidiag.mp hk).1
    have hchoose : ((n - 1 + d).choose (n - 1) : ℝ) * (((n - 1)! : ℝ) * (d ! : ℝ)) =
        ((n - 1 + d)! : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (n - 1) d)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast (by simpa [mul_assoc] using hnat)
    have hmulti : (∏ i : Fin n, ((k i)! : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
        (d ! : ℝ) := by
      have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) k
      rw [hkd] at hnat
      exact_mod_cast hnat
    have hprod_eq : ∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i) =
        ∏ i : Fin n, (‖toComplex x i‖ ^ 2) ^ k i :=
      Finset.prod_congr rfl fun i _ => pow_mul _ 2 (k i)
    have hpow_ne : ((n + d : ℕ) : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hnd_pos α).ne'
    have hf1 : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((n - 1 + d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf4 : ∏ i : Fin n, ((k i)! : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkeval : ∀ i : Fin n, (Finsupp.equivFunOnFinite.symm k) i = k i := fun _ => rfl
    simp only [dirWeight, hkeval, hkd, hprod_eq]
    change (∏ i : Fin n, (‖toComplex x i‖ ^ 2) ^ k i) /
        (((n + d : ℕ) : ℝ) ^ α *
          (((n - 1)! : ℝ) * (∏ i : Fin n, ((k i)! : ℝ)) / ((n - 1 + d)! : ℝ))) = _
    rw [← hchoose, ← hmulti]
    field_simp [hpow_ne, hf1, hf2, hf3, hf4]
  rw [hrew]
  have hmult_sum : ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin n, (‖toComplex x i‖ ^ 2) ^ k i = 1 := by
    rw [← Finset.sum_pow_eq_sum_piAntidiag, hsum_z, one_pow]
  rw [hmult_sum, mul_one]
  have hch_le : (Nat.choose (n - 1 + d) (n - 1) : ℝ) ≤ ((n + d : ℕ) : ℝ) ^ (n - 1) := by
    have h1 : (Nat.choose (n - 1 + d) (n - 1) : ℝ) ≤
        ((n - 1 + d : ℕ) : ℝ) ^ (n - 1) / ((n - 1)! : ℝ) := by
      simpa using Nat.choose_le_pow_div (α := ℝ) (n - 1) (n - 1 + d)
    have h2 : ((n - 1 + d : ℕ) : ℝ) ^ (n - 1) / ((n - 1)! : ℝ) ≤
        ((n - 1 + d : ℕ) : ℝ) ^ (n - 1) :=
      div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (n - 1))
    have h3 : ((n - 1 + d : ℕ) : ℝ) ^ (n - 1) ≤ ((n + d : ℕ) : ℝ) ^ (n - 1) := by
      gcongr
      omega
    exact h1.trans (h2.trans h3)
  have hmul_le : (((n + d : ℕ) : ℝ) ^ α)⁻¹ * (Nat.choose (n - 1 + d) (n - 1) : ℝ) ≤
      (((n + d : ℕ) : ℝ) ^ α)⁻¹ * ((n + d : ℕ) : ℝ) ^ (n - 1) :=
    mul_le_mul_of_nonneg_left hch_le (inv_nonneg.mpr (Real.rpow_pos_of_pos hnd_pos α).le)
  refine hmul_le.trans (le_of_eq ?_)
  rw [← Real.rpow_neg hnd_pos.le, ← Real.rpow_natCast ((n + d : ℕ) : ℝ) (n - 1),
    ← Real.rpow_add hnd_pos, show -α + ((n - 1 : ℕ) : ℝ) = -(α - ((n - 1 : ℕ) : ℝ)) by ring,
    Real.rpow_neg hnd_pos.le]

private lemma not_isCyclic_of_gt_n {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : (n : ℝ) < α)
    {P : MvPolynomial (Fin n) ℂ} (x : RealCoordinates n) (hx_norm : ‖x‖ = 1)
    (hx_zero : evaluate P x = 0) : ¬ IsCyclic α P := by
  set p : ℝ := α - ((n - 1 : ℕ) : ℝ)
  have hp : 1 < p := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  have hsumm : Summable (fun d : ℕ => (((n + d : ℕ) : ℝ) ^ p)⁻¹) := by
    have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h1 := (summable_nat_add_iff n).mpr h0
    refine h1.congr fun d => ?_
    rw [add_comm]
  set C : ℝ := ∑' d : ℕ, (((n + d : ℕ) : ℝ) ^ p)⁻¹
  have hC_pos : 0 < C := by
    have h0_pos : (0 : ℝ) < (((n + 0 : ℕ) : ℝ) ^ p)⁻¹ := by
      have : (0 : ℝ) < ((n + 0 : ℕ) : ℝ) := by positivity
      exact inv_pos.mpr (Real.rpow_pos_of_pos this p)
    exact lt_of_lt_of_le h0_pos (hsumm.le_tsum 0 fun d _ => by
      have : (0 : ℝ) ≤ ((n + d : ℕ) : ℝ) := Nat.cast_nonneg _
      exact inv_nonneg.mpr (Real.rpow_nonneg this p))
  intro hcyc
  obtain ⟨Q, hQ⟩ := hcyc C⁻¹ (inv_pos.mpr hC_pos)
  set R : MvPolynomial (Fin n) ℂ := Q * P - 1
  have hRx : evaluate R x = -1 := by
    simp [R, evaluate_sub, evaluate_mul, evaluate_one, hx_zero]
  have hnorm_Rx : ‖evaluate R x‖ ^ 2 = 1 := by
    rw [hRx, norm_neg, norm_one, one_pow]
  have hsum_le_C :
      ∑ k ∈ R.support, (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) / dirWeight n α k ≤ C := by
    let emb : (Fin n → ℕ) ↪ (Fin n →₀ ℕ) :=
      ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
    let S : Finset (Fin n →₀ ℕ) :=
      (Finset.range (R.totalDegree + 1)).biUnion fun d =>
        (Finset.piAntidiag (Finset.univ : Finset (Fin n)) d).map emb
    have hsub : R.support ⊆ S := by
      intro k hk
      refine Finset.mem_biUnion.mpr ⟨∑ i : Fin n, k i, ?_, ?_⟩
      · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        have hdeg : ∑ i : Fin n, k i = ∑ i ∈ k.support, k i :=
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi).symm
        rw [hdeg]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hk
      · refine Finset.mem_map.mpr ⟨fun i => k i, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩, ?_⟩
        ext i
        rfl
    have h1 : ∑ k ∈ R.support, (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) / dirWeight n α k ≤
        ∑ k ∈ S, (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) / dirWeight n α k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
      exact div_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
        (dirWeight_pos hn α k).le
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (R.totalDegree + 1)))
        (fun d => (Finset.piAntidiag (Finset.univ : Finset (Fin n)) d).map emb) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_map.mp hk₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_map.mp hk₂ with ⟨f₂, hf₂, heq⟩
      have hf : f₁ = f₂ := emb.injective heq.symm
      subst hf
      exact hne ((Finset.mem_piAntidiag.mp hf₁).1.symm.trans (Finset.mem_piAntidiag.mp hf₂).1)
    have h2 : ∑ k ∈ S, (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) / dirWeight n α k =
        ∑ d ∈ Finset.range (R.totalDegree + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
            (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) /
              dirWeight n α (Finsupp.equivFunOnFinite.symm k) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_map]
      rfl
    have h3 : ∑ d ∈ Finset.range (R.totalDegree + 1),
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
            (∏ i : Fin n, ‖toComplex x i‖ ^ (2 * k i)) /
              dirWeight n α (Finsupp.equivFunOnFinite.symm k) ≤
        ∑ d ∈ Finset.range (R.totalDegree + 1), (((n + d : ℕ) : ℝ) ^ p)⁻¹ :=
      Finset.sum_le_sum fun d _ => sum_inv_dirWeight_degree_le hn α x hx_norm d
    have h4 : ∑ d ∈ Finset.range (R.totalDegree + 1), (((n + d : ℕ) : ℝ) ^ p)⁻¹ ≤ C :=
      hsumm.sum_le_tsum _ fun d _ =>
        inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) p)
    exact h1.trans ((le_of_eq h2).trans (h3.trans h4))
  have hnorm_nonneg : 0 ≤ dirichletNormSq α R := by
    rw [dirichletNormSq_eq_sum_dirWeight]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (dirWeight_pos hn α k).le (sq_nonneg _)
  have hle : (1 : ℝ) ≤ dirichletNormSq α R * C := by
    rw [← hnorm_Rx]
    exact (norm_evaluate_sq_le hn α R x).trans (mul_le_mul_of_nonneg_left hsum_le_C hnorm_nonneg)
  have hlt : dirichletNormSq α R * C < 1 := by
    calc dirichletNormSq α R * C < C⁻¹ * C := mul_lt_mul_of_pos_right hQ hC_pos
      _ = 1 := inv_mul_cancel₀ hC_pos.ne'
  linarith

private lemma dirichletNormSq_le_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≤ 0)
    (R : MvPolynomial (Fin n) ℂ) : dirichletNormSq α R ≤ dirichletNormSq 0 R := by
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : (1 : ℝ) ≤ ((n + ∑ i : Fin n, k i : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n + ∑ i : Fin n, k i by omega)
  have hrpow : Real.rpow ((n + ∑ i : Fin n, k i : ℕ) : ℝ) α ≤
      Real.rpow ((n + ∑ i : Fin n, k i : ℕ) : ℝ) 0 := by
    change ((n + ∑ i : Fin n, k i : ℕ) : ℝ) ^ α ≤ ((n + ∑ i : Fin n, k i : ℕ) : ℝ) ^ (0 : ℝ)
    rw [Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 hα
  have hfac : 0 ≤ (((n - 1)! : ℝ) * (∏ i : Fin n, ((k i)! : ℝ)) /
      ((n - 1 + ∑ i : Fin n, k i)! : ℝ)) * ‖MvPolynomial.coeff k R‖ ^ 2 := by
    have hpos : (0 : ℝ) < ((n - 1)! : ℝ) * (∏ i : Fin n, ((k i)! : ℝ)) /
        ((n - 1 + ∑ i : Fin n, k i)! : ℝ) :=
      div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact mul_nonneg hpos.le (sq_nonneg _)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hrpow hfac

private lemma integral_Ioo_exp_I_mul_int (m : ℤ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, integral_const,
      MeasurableSet.univ, univ_inter, measureReal_restrict_apply,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have hdiff : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) -
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) = 0 := by
      have hper : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) *
            Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hdiff, zero_div]

private lemma integral_complex_monomial_gaussian (a b : ℕ) :
    ∫ w : ℂ, w ^ a * star (w ^ b) * ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ) =
      if a = b then ((Real.pi * (a ! : ℝ) : ℝ) : ℂ) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • ((Complex.polarCoord.symm p) ^ a * star ((Complex.polarCoord.symm p) ^ b) *
        ((Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) : ℝ) : ℂ)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (((p.1 ^ (a + b + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (p.2 : ℂ))) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hr : 0 < p.1 := hp.1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.polarCoord_symm_apply]
    have hexp : ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) =
        Complex.exp ((p.2 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp, mul_pow, mul_pow, star_mul', ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hstar_r : star ((p.1 : ℂ) ^ b) = (p.1 : ℂ) ^ b := by
      simp
    have hstar_e : star (Complex.exp ((b : ℂ) * ((p.2 : ℂ) * Complex.I))) =
        Complex.exp (-(b : ℂ) * ((p.2 : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hstar_r, hstar_e, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
      Int.cast_natCast, Int.cast_natCast]
    calc (p.1 : ℂ) * (((p.1 : ℂ) ^ a * Complex.exp ((a : ℂ) * ((p.2 : ℂ) * Complex.I))) *
            ((p.1 : ℂ) ^ b * Complex.exp (-(b : ℂ) * ((p.2 : ℂ) * Complex.I))) *
            (Real.exp (-p.1 ^ 2) : ℂ))
        = ((p.1 : ℂ) ^ (a + b + 1) * (Real.exp (-p.1 ^ 2) : ℂ)) *
            (Complex.exp ((a : ℂ) * ((p.2 : ℂ) * Complex.I)) *
              Complex.exp (-(b : ℂ) * ((p.2 : ℂ) * Complex.I))) := by
          rw [pow_succ, pow_add]
          ring
      _ = ((p.1 : ℂ) ^ (a + b + 1) * (Real.exp (-p.1 ^ 2) : ℂ)) *
            Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * (p.2 : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  rw [hcongr, Measure.volume_eq_prod,
    setIntegral_prod_mul
      (f := fun r : ℝ => ((r ^ (a + b + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ))
      (g := fun θ : ℝ => Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ)))]
  have hang := integral_Ioo_exp_I_mul_int ((a : ℤ) - (b : ℤ))
  have hang' : ∫ θ in Ioo (-Real.pi) Real.pi,
      Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (θ : ℂ)) =
      if a = b then (2 * Real.pi : ℂ) else 0 := by
    have hiff : (a : ℤ) - (b : ℤ) = 0 ↔ a = b := by omega
    simpa [Int.cast_sub, hiff] using hang
  rw [hang']
  split_ifs with hab
  · subst hab
    have hcast : ∫ r in Ioi (0 : ℝ), ((r ^ (a + a + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) =
        ((∫ r in Ioi (0 : ℝ), r ^ (a + a + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) :=
      integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun r : ℝ => r ^ (a + a + 1) * Real.exp (-r ^ 2))
    rw [hcast]
    have hrad : ∫ r in Ioi (0 : ℝ), r ^ (a + a + 1) * Real.exp (-r ^ 2) =
        (1 / 2 : ℝ) * (a ! : ℝ) := by
      have h1 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (a + a + 1 : ℝ))
        (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a])
      have hcongr2 : ∫ r in Ioi (0 : ℝ), r ^ (a + a + 1) * Real.exp (-r ^ 2) =
          ∫ r in Ioi (0 : ℝ), r ^ ((a + a + 1 : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [Real.rpow_natCast, Real.rpow_two]
      rw [hcongr2, Nat.cast_add, Nat.cast_add, Nat.cast_one, h1]
      have harg : ((a : ℝ) + (a : ℝ) + 1 + 1) / 2 = ((a : ℕ) : ℝ) + 1 := by ring
      rw [harg, Real.Gamma_nat_eq_factorial]
    rw [hrad]
    push_cast
    ring
  · rw [mul_zero]

private noncomputable def mon {n : ℕ} (k : Fin n →₀ ℕ) (x : RealCoordinates n) : ℂ :=
  ∏ i : Fin n, toComplex x i ^ k i

private lemma mon_smul {n : ℕ} (k : Fin n →₀ ℕ) (r : ℝ) (x : RealCoordinates n) :
    mon k (r • x) = (r : ℂ) ^ (∑ i : Fin n, k i) * mon k x := by
  simp only [mon, toComplex_smul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private noncomputable def complexToRealMeasurableEquiv (n : ℕ) :
    (Fin n → ℂ) ≃ᵐ RealCoordinates n :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin n => Complex.measurableEquivRealProd)).trans <|
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).trans <|
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm).trans <|
        MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)

private lemma complexToRealMeasurableEquiv_apply (n : ℕ) (z : Fin n → ℂ) :
    complexToRealMeasurableEquiv n z = ofComplex z := by
  ext j
  cases j <;> rfl

private lemma measurePreserving_complexToReal (n : ℕ) :
    MeasurePreserving (complexToRealMeasurableEquiv n) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : Fin n => Complex.measurableEquivRealProd))
      volume volume :=
    volume_preserving_pi (fun _ : Fin n => Complex.volume_preserving_equiv_real_prod)
  have h2 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have h3 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm
      volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => ℝ)
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n ⊕ Fin n)
  exact h4.comp (h3.comp (h2.comp h1))

private lemma integral_monomial_gaussian_cartesian {n : ℕ} (k l : Fin n →₀ ℕ) :
    ∫ x : RealCoordinates n, mon k x * star (mon l x) * ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) =
      if k = l then ((Real.pi ^ n * ∏ i : Fin n, ((k i)! : ℝ) : ℝ) : ℂ) else 0 := by
  rw [← (measurePreserving_complexToReal n).integral_comp'
    (g := fun x => mon k x * star (mon l x) * ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ))]
  have hrew : (fun z : Fin n → ℂ =>
      mon k (complexToRealMeasurableEquiv n z) *
        star (mon l (complexToRealMeasurableEquiv n z)) *
        ((Real.exp (-‖complexToRealMeasurableEquiv n z‖ ^ 2) : ℝ) : ℂ)) =
      fun z : Fin n → ℂ =>
        ∏ i : Fin n, (z i ^ k i * star (z i ^ l i) * ((Real.exp (-‖z i‖ ^ 2) : ℝ) : ℂ)) := by
    ext z
    rw [complexToRealMeasurableEquiv_apply, norm_sq_eq_sum_norm_sq, toComplex_ofComplex,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    simp only [mon, toComplex_ofComplex, Complex.ofReal_prod, star_prod,
      Finset.prod_mul_distrib]
  rw [hrew, volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (i : Fin n) (w : ℂ) => w ^ k i * star (w ^ l i) * ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ))]
  simp_rw [integral_complex_monomial_gaussian]
  by_cases hkl : k = l
  · subst hkl
    simp [Finset.prod_mul_distrib]
  · rw [if_neg hkl]
    have hex : ∃ i : Fin n, k i ≠ l i := by
      by_contra hall
      push Not at hall
      exact hkl (Finsupp.ext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma finrank_realCoordinates (n : ℕ) :
    Module.finrank ℝ (RealCoordinates n) = 2 * n := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]

private lemma toSphere_real_univ_realCoordinates {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (RealCoordinates n)).toSphere.real Set.univ =
      2 * Real.pi ^ n / ((n - 1)! : ℝ) := by
  have : Nontrivial (RealCoordinates n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_realCoordinates]; omega)
  rw [Measure.toSphere_real_apply_univ, finrank_realCoordinates]
  have hball := InnerProductSpace.volume_ball_of_dim_even (E := RealCoordinates n)
    (k := n) (finrank_realCoordinates n) 0 1
  rw [Measure.real, hball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hfac : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    have hnat : n ! = n * (n - 1)! := (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    exact_mod_cast hnat
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  push_cast
  field_simp [hn0, hf0]

private lemma integral_monomial_gaussian_polar {n : ℕ} (hn : 1 ≤ n) (k l : Fin n →₀ ℕ) :
    ∫ x : RealCoordinates n, mon k x * star (mon l x) * ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) =
      (∫ ω : Metric.sphere (0 : RealCoordinates n) 1,
          mon k ω.1 * star (mon l ω.1) ∂(volume : Measure (RealCoordinates n)).toSphere) *
        (((1 / 2 : ℝ) *
          Real.Gamma ((2 * (n : ℝ) + ((∑ i : Fin n, k i : ℕ) : ℝ) +
            ((∑ i : Fin n, l i : ℕ) : ℝ)) / 2) : ℝ) : ℂ) := by
  have : Nontrivial (RealCoordinates n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_realCoordinates]; omega)
  set d := (∑ i : Fin n, k i) + (∑ i : Fin n, l i)
  let f : Metric.sphere (0 : RealCoordinates n) 1 → ℂ := fun ω => mon k ω.1 * star (mon l ω.1)
  let g : Ioi (0 : ℝ) → ℂ := fun r => ((r.1 ^ d * Real.exp (-r.1 ^ 2) : ℝ) : ℂ)
  have hpolar :
      ∫ x : RealCoordinates n, mon k x * star (mon l x) * ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) =
      ∫ p : Metric.sphere (0 : RealCoordinates n) 1 × Ioi (0 : ℝ), f p.1 * g p.2
        ∂((volume : Measure (RealCoordinates n)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (RealCoordinates n) - 1))) := by
    calc ∫ x : RealCoordinates n, mon k x * star (mon l x) * ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ)
        = ∫ x : ({(0 : RealCoordinates n)}ᶜ : Set (RealCoordinates n)),
            mon k x.1 * star (mon l x.1) * ((Real.exp (-‖x.1‖ ^ 2) : ℝ) : ℂ)
            ∂((volume : Measure (RealCoordinates n)).comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl
            fun x : RealCoordinates n =>
              mon k x * star (mon l x) * ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ),
            restrict_compl_singleton]
      _ = ∫ x : ({(0 : RealCoordinates n)}ᶜ : Set (RealCoordinates n)),
            (fun p : Metric.sphere (0 : RealCoordinates n) 1 × Ioi (0 : ℝ) => f p.1 * g p.2)
              (homeomorphUnitSphereProd (RealCoordinates n) x)
            ∂((volume : Measure (RealCoordinates n)).comap Subtype.val) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have hx0 : x.1 ≠ 0 := x.2
          have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr hx0
          simp only [f, g, homeomorphUnitSphereProd_apply_fst_coe,
            homeomorphUnitSphereProd_apply_snd_coe, mon_smul, star_mul']
          have hstar : star (((‖x.1‖⁻¹ : ℝ) : ℂ) ^ (∑ i : Fin n, l i)) =
              ((‖x.1‖⁻¹ : ℝ) : ℂ) ^ (∑ i : Fin n, l i) := by
            simp
          rw [hstar]
          have hinv : ((‖x.1‖⁻¹ : ℝ) : ℂ) * (‖x.1‖ : ℂ) = 1 := by
            norm_cast
            exact inv_mul_cancel₀ hnx.ne'
          have hcancel1 : ((‖x.1‖⁻¹ : ℝ) : ℂ) ^ (∑ i : Fin n, k i) * (‖x.1‖ : ℂ) ^ (∑ i : Fin n, k i) = 1 := by
            rw [← mul_pow, hinv, one_pow]
          have hcancel2 : ((‖x.1‖⁻¹ : ℝ) : ℂ) ^ (∑ i : Fin n, l i) * (‖x.1‖ : ℂ) ^ (∑ i : Fin n, l i) = 1 := by
            rw [← mul_pow, hinv, one_pow]
          have hpow : ((‖x.1‖ ^ d : ℝ) : ℂ) =
              (‖x.1‖ : ℂ) ^ (∑ i : Fin n, k i) * (‖x.1‖ : ℂ) ^ (∑ i : Fin n, l i) := by
            dsimp [d]
            rw [pow_add]
            push_cast
            rfl
          rw [Complex.ofReal_mul, hpow]
          calc mon k x.1 * star (mon l x.1) * (Real.exp (-‖x.1‖ ^ 2) : ℂ)
              = (((‖x.1‖⁻¹ : ℝ) : ℂ) ^ (∑ i : Fin n, k i) * (‖x.1‖ : ℂ) ^ (∑ i : Fin n, k i)) *
                (((‖x.1‖⁻¹ : ℝ) : ℂ) ^ (∑ i : Fin n, l i) * (‖x.1‖ : ℂ) ^ (∑ i : Fin n, l i)) *
                (mon k x.1 * star (mon l x.1) * (Real.exp (-‖x.1‖ ^ 2) : ℂ)) := by
                rw [hcancel1, hcancel2, one_mul, one_mul]
            _ = _ := by ring
      _ = _ := by
          exact (volume : Measure (RealCoordinates n)).measurePreserving_homeomorphUnitSphereProd.integral_comp
            (Homeomorph.measurableEmbedding _) (fun p => f p.1 * g p.2)
  rw [hpolar, MeasureTheory.integral_prod_mul]
  congr 1
  have hvol : ∫ r : Ioi (0 : ℝ), g r ∂Measure.volumeIoiPow (Module.finrank ℝ (RealCoordinates n) - 1) =
      ((∫ r in Ioi (0 : ℝ), r ^ (2 * n - 1 + d) * Real.exp (-r ^ 2) : ℝ) : ℂ) := by
    simp only [Measure.volumeIoiPow, g, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal)]
    have hsmul : (fun r : Ioi (0 : ℝ) =>
        Real.toNNReal (r.1 ^ (Module.finrank ℝ (RealCoordinates n) - 1)) •
          ((r.1 ^ d * Real.exp (-r.1 ^ 2) : ℝ) : ℂ)) =
        fun r : Ioi (0 : ℝ) =>
          ((r.1 ^ (2 * n - 1 + d) * Real.exp (-r.1 ^ 2) : ℝ) : ℂ) := by
      ext ⟨r, hr⟩
      rw [finrank_realCoordinates, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _),
        Complex.real_smul, ← Complex.ofReal_mul, pow_add]
      congr 1
      ring
    rw [hsmul, integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ((r ^ (2 * n - 1 + d) * Real.exp (-r ^ 2) : ℝ) : ℂ))]
    exact integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun r : ℝ => r ^ (2 * n - 1 + d) * Real.exp (-r ^ 2))
  rw [hvol]
  congr 1
  have hcongr2 : ∫ r in Ioi (0 : ℝ), r ^ (2 * n - 1 + d) * Real.exp (-r ^ 2) =
      ∫ r in Ioi (0 : ℝ), r ^ ((2 * n - 1 + d : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [Real.rpow_natCast, Real.rpow_two]
  rw [hcongr2, integral_rpow_mul_exp_neg_rpow (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n - 1 + d)])]
  congr 2
  have hsub : ((2 * n - 1 + d : ℕ) : ℝ) + 1 =
      2 * (n : ℝ) + ((∑ i : Fin n, k i : ℕ) : ℝ) + ((∑ i : Fin n, l i : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 * n := by omega
    simp only [d, Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hsub]

private lemma integral_sphere_mon_mul_star {n : ℕ} (hn : 1 ≤ n) (k l : Fin n →₀ ℕ) :
    ((((volume : Measure (RealCoordinates n)).toSphere.real Set.univ)⁻¹ : ℝ) : ℂ) *
      ∫ ω : Metric.sphere (0 : RealCoordinates n) 1,
        mon k ω.1 * star (mon l ω.1) ∂(volume : Measure (RealCoordinates n)).toSphere =
      if k = l then
        ((((n - 1)! : ℝ) * (∏ i : Fin n, ((k i)! : ℝ)) /
          ((n - 1 + ∑ i : Fin n, k i)! : ℝ) : ℝ) : ℂ)
      else 0 := by
  have heq := (integral_monomial_gaussian_polar hn k l).symm.trans
    (integral_monomial_gaussian_cartesian k l)
  have hgam_pos : 0 < (1 / 2 : ℝ) *
      Real.Gamma ((2 * (n : ℝ) + ((∑ i : Fin n, k i : ℕ) : ℝ) +
        ((∑ i : Fin n, l i : ℕ) : ℝ)) / 2) := by
    refine mul_pos (by norm_num) (Real.Gamma_pos_of_pos ?_)
    positivity
  have hgam_ne : (((1 / 2 : ℝ) *
      Real.Gamma ((2 * (n : ℝ) + ((∑ i : Fin n, k i : ℕ) : ℝ) +
        ((∑ i : Fin n, l i : ℕ) : ℝ)) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hgam_pos.ne'
  split_ifs with hkl
  · subst hkl
    have harg : (2 * (n : ℝ) + ((∑ i : Fin n, k i : ℕ) : ℝ) + ((∑ i : Fin n, k i : ℕ) : ℝ)) / 2 =
        ((n - 1 + ∑ i : Fin n, k i : ℕ) : ℝ) + 1 := by
      have : ((n - 1 + ∑ i : Fin n, k i : ℕ) : ℝ) =
          (n : ℝ) - 1 + ((∑ i : Fin n, k i : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
      linarith
    rw [if_pos rfl, harg, Real.Gamma_nat_eq_factorial] at heq
    have hf_ne : ((n - 1 + ∑ i : Fin n, k i)! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hint : ∫ ω : Metric.sphere (0 : RealCoordinates n) 1,
        mon k ω.1 * star (mon k ω.1) ∂(volume : Measure (RealCoordinates n)).toSphere =
        ((2 * Real.pi ^ n * (∏ i : Fin n, ((k i)! : ℝ)) /
          ((n - 1 + ∑ i : Fin n, k i)! : ℝ) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ (b := (((1 / 2 : ℝ) * ((n - 1 + ∑ i : Fin n, k i)! : ℝ) : ℝ) : ℂ))
      · exact Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num)
          (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
      · rw [heq]
        push_cast
        field_simp [hf_ne]
    rw [hint, toSphere_real_univ_realCoordinates hn]
    have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hnf_ne : ((n - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hpi_ne, hnf_ne, hf_ne]
  · rw [if_neg hkl] at heq
    have hint : ∫ ω : Metric.sphere (0 : RealCoordinates n) 1,
        mon k ω.1 * star (mon l ω.1) ∂(volume : Measure (RealCoordinates n)).toSphere = 0 :=
      (mul_eq_zero.mp heq).resolve_right hgam_ne
    rw [hint, mul_zero]

private lemma dirichletNormSq_zero_eq_sphere_integral {n : ℕ} (hn : 1 ≤ n)
    (R : MvPolynomial (Fin n) ℂ) :
    dirichletNormSq 0 R =
      ((volume : Measure (RealCoordinates n)).toSphere.real Set.univ)⁻¹ *
        ∫ ω : Metric.sphere (0 : RealCoordinates n) 1,
          ‖evaluate R ω.1‖ ^ 2 ∂(volume : Measure (RealCoordinates n)).toSphere := by
  set μS := (volume : Measure (RealCoordinates n)).toSphere
  have : IsFiniteMeasure μS := inferInstance
  apply Complex.ofReal_injective
  have hnorm_eq : (fun ω : Metric.sphere (0 : RealCoordinates n) 1 => ((‖evaluate R ω.1‖ ^ 2 : ℝ) : ℂ)) =
      fun ω => ∑ k ∈ R.support, ∑ l ∈ R.support,
        (MvPolynomial.coeff k R * star (MvPolynomial.coeff l R)) *
          (mon k ω.1 * star (mon l ω.1)) := by
    ext ω
    have hsq : ((‖evaluate R ω.1‖ ^ 2 : ℝ) : ℂ) = evaluate R ω.1 * star (evaluate R ω.1) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsq, evaluate_eq_sum, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [mon, star_mul']
    ring
  have hcont_mon : ∀ k l : Fin n →₀ ℕ,
      Continuous (fun ω : Metric.sphere (0 : RealCoordinates n) 1 => mon k ω.1 * star (mon l ω.1)) := by
    intro k l
    have hm : ∀ m : Fin n →₀ ℕ,
        Continuous (fun ω : Metric.sphere (0 : RealCoordinates n) 1 => mon m ω.1) := fun m =>
      continuous_finsetProd _ fun i _ =>
        ((continuous_toComplex_apply i).comp continuous_subtype_val).pow (m i)
    exact (hm k).mul (continuous_star.comp (hm l))
  have hint_expand :
      ∫ ω : Metric.sphere (0 : RealCoordinates n) 1, ((‖evaluate R ω.1‖ ^ 2 : ℝ) : ℂ) ∂μS =
      ∑ k ∈ R.support, ∑ l ∈ R.support,
        (MvPolynomial.coeff k R * star (MvPolynomial.coeff l R)) *
          ∫ ω : Metric.sphere (0 : RealCoordinates n) 1, mon k ω.1 * star (mon l ω.1) ∂μS := by
    rw [hnorm_eq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul]
      · intro l _
        exact (continuous_const.mul (hcont_mon k l)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro k _
      exact (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (hcont_mon k l)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have hcast_int :
      ((∫ ω : Metric.sphere (0 : RealCoordinates n) 1, ‖evaluate R ω.1‖ ^ 2 ∂μS : ℝ) : ℂ) =
        ∫ ω : Metric.sphere (0 : RealCoordinates n) 1, ((‖evaluate R ω.1‖ ^ 2 : ℝ) : ℂ) ∂μS :=
    (integral_ofReal (μ := μS) (f := fun ω : Metric.sphere (0 : RealCoordinates n) 1 =>
      ‖evaluate R ω.1‖ ^ 2)).symm
  rw [Complex.ofReal_mul, hcast_int, hint_expand, Finset.mul_sum]
  simp only [dirichletNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum]
  have hr0 : Real.rpow ((n + ∑ i : Fin n, k i : ℕ) : ℝ) 0 = 1 := Real.rpow_zero _
  rw [hr0, one_mul]
  have hterm : ∀ l ∈ R.support,
      (((μS.real Set.univ)⁻¹ : ℝ) : ℂ) *
        ((MvPolynomial.coeff k R * star (MvPolynomial.coeff l R)) *
          ∫ ω : Metric.sphere (0 : RealCoordinates n) 1, mon k ω.1 * star (mon l ω.1) ∂μS) =
      if k = l then
        ((((n - 1)! : ℝ) * (∏ i : Fin n, ((k i)! : ℝ)) /
          ((n - 1 + ∑ i : Fin n, k i)! : ℝ) * ‖MvPolynomial.coeff k R‖ ^ 2 : ℝ) : ℂ)
      else 0 := by
    intro l _
    rw [← mul_assoc, mul_comm (((μS.real Set.univ)⁻¹ : ℝ) : ℂ), mul_assoc,
      integral_sphere_mon_mul_star hn k l]
    split_ifs with hkl
    · subst hkl
      have hc : MvPolynomial.coeff k R * star (MvPolynomial.coeff k R) =
          ((‖MvPolynomial.coeff k R‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hc, Complex.ofReal_mul, mul_comm]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq R.support k, if_pos hk]

private lemma csmul_add {n : ℕ} (w : ℂ) (x y : RealCoordinates n) :
    csmul w (x + y) = csmul w x + csmul w y := by
  ext j
  cases j with
  | inl i =>
    change (w * toComplex (x + y) i).re = (w * toComplex x i).re + (w * toComplex y i).re
    have hxy : toComplex (x + y) i = toComplex x i + toComplex y i := by
      apply Complex.ext <;> rfl
    rw [hxy, mul_add, Complex.add_re]
  | inr i =>
    change (w * toComplex (x + y) i).im = (w * toComplex x i).im + (w * toComplex y i).im
    have hxy : toComplex (x + y) i = toComplex x i + toComplex y i := by
      apply Complex.ext <;> rfl
    rw [hxy, mul_add, Complex.add_im]

private lemma csmul_smul {n : ℕ} (w : ℂ) (r : ℝ) (x : RealCoordinates n) :
    csmul w (r • x) = r • csmul w x := by
  ext j
  cases j with
  | inl i =>
    change (w * toComplex (r • x) i).re = r * (w * toComplex x i).re
    rw [toComplex_smul, mul_left_comm, Complex.re_ofReal_mul]
  | inr i =>
    change (w * toComplex (r • x) i).im = r * (w * toComplex x i).im
    rw [toComplex_smul, mul_left_comm, Complex.im_ofReal_mul]

private lemma csmul_csmul {n : ℕ} (w₁ w₂ : ℂ) (x : RealCoordinates n) :
    csmul w₁ (csmul w₂ x) = csmul (w₁ * w₂) x := by
  apply (ofComplex_toComplex _).symm.trans
  rw [← ofComplex_toComplex (csmul (w₁ * w₂) x)]
  congr 1
  ext i
  rw [toComplex_csmul, toComplex_csmul, toComplex_csmul, mul_assoc]

private lemma csmul_one {n : ℕ} (x : RealCoordinates n) : csmul 1 x = x := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, csmul_real, one_smul]

private lemma rot_cancel {n : ℕ} (θ₁ θ₂ : ℝ) (h : θ₁ + θ₂ = 0) (x : RealCoordinates n) :
    csmul (Complex.exp (Complex.I * θ₁)) (csmul (Complex.exp (Complex.I * θ₂)) x) = x := by
  rw [csmul_csmul, ← Complex.exp_add]
  have hexp : Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ) = 0 := by
    rw [← mul_add, ← Complex.ofReal_add, h, Complex.ofReal_zero, mul_zero]
  rw [hexp, Complex.exp_zero, csmul_one]

private noncomputable def rotLinearIsometryEquiv {n : ℕ} (θ : ℝ) :
    RealCoordinates n ≃ₗᵢ[ℝ] RealCoordinates n where
  toFun := csmul (Complex.exp (Complex.I * (θ : ℂ)))
  invFun := csmul (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)))
  left_inv x := rot_cancel (-θ) θ (neg_add_cancel θ) x
  right_inv x := rot_cancel θ (-θ) (add_neg_cancel θ) x
  map_add' := csmul_add _
  map_smul' := csmul_smul _
  norm_map' x := by
    change ‖csmul (Complex.exp (Complex.I * (θ : ℂ))) x‖ = ‖x‖
    rw [norm_csmul]
    have hn1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [hn1, one_mul]

private noncomputable def rotSphere {n : ℕ} (θ : ℝ) (ω : Metric.sphere (0 : RealCoordinates n) 1) :
    Metric.sphere (0 : RealCoordinates n) 1 :=
  ⟨rotLinearIsometryEquiv θ ω.1, by
    simp [(rotLinearIsometryEquiv θ).norm_map ω.1, mem_sphere_zero_iff_norm.mp ω.2]⟩

private noncomputable def rotSphereHomeomorph {n : ℕ} (θ : ℝ) :
    Metric.sphere (0 : RealCoordinates n) 1 ≃ₜ Metric.sphere (0 : RealCoordinates n) 1 where
  toFun := rotSphere θ
  invFun := rotSphere (-θ)
  left_inv ω := by
    ext : 1
    exact rot_cancel (-θ) θ (neg_add_cancel θ) ω.1
  right_inv ω := by
    ext : 1
    exact rot_cancel θ (-θ) (add_neg_cancel θ) ω.1
  continuous_toFun :=
    ((rotLinearIsometryEquiv θ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((rotLinearIsometryEquiv (-θ)).continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurePreserving_rotSphere {n : ℕ} (θ : ℝ) :
    MeasurePreserving (rotSphere (n := n) θ)
      (volume : Measure (RealCoordinates n)).toSphere
      (volume : Measure (RealCoordinates n)).toSphere := by
  have hcont : Continuous (rotSphere (n := n) θ) := (rotSphereHomeomorph θ).continuous
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,
    Measure.toSphere_apply' _ (hcont.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((Subtype.val : _ → RealCoordinates n) '' (rotSphere θ ⁻¹' s)) =
      (rotLinearIsometryEquiv θ) ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : _ → RealCoordinates n) '' s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨r, hr, y, ⟨ω, hω, hmem, rfl⟩, rfl⟩
      refine ⟨r, hr, rotLinearIsometryEquiv θ ω, ⟨rotLinearIsometryEquiv θ ω, ?_, hmem, rfl⟩, ?_⟩
      · simp [(rotLinearIsometryEquiv θ).norm_map ω, mem_sphere_zero_iff_norm.mp hω]
      · exact (map_smul (rotLinearIsometryEquiv θ) r ω).symm
    · rintro ⟨r, hr, y, ⟨ω, hω, hmem, rfl⟩, hrx⟩
      let ω' := (rotLinearIsometryEquiv θ).symm ω
      have hω' : ω' ∈ Metric.sphere (0 : RealCoordinates n) 1 := by
        simp [ω', (rotLinearIsometryEquiv θ).symm.norm_map ω, mem_sphere_zero_iff_norm.mp hω]
      refine ⟨r, hr, ω', ⟨ω', hω', ?_, rfl⟩, ?_⟩
      · have hrot : rotSphere θ ⟨ω', hω'⟩ = ⟨ω, hω⟩ := by
          ext : 1
          exact (rotLinearIsometryEquiv θ).apply_symm_apply ω
        simpa [hrot] using hmem
      · apply (rotLinearIsometryEquiv θ).injective
        rw [map_smul, (rotLinearIsometryEquiv θ).apply_symm_apply, hrx]
  rw [hpre]
  exact ((rotLinearIsometryEquiv θ).measurePreserving).measure_preimage_emb
    (rotLinearIsometryEquiv θ).toHomeomorph.measurableEmbedding _

private noncomputable def slicePoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) :
    _root_.Polynomial ℂ :=
  ∑ j ∈ Finset.range (P.totalDegree + 1),
    _root_.Polynomial.C (evaluate (P.homogeneousComponent j) x) * _root_.Polynomial.X ^ j

private lemma eval_homogeneousComponent_csmul {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (j : ℕ) (w : ℂ) (x : RealCoordinates n) :
    evaluate (P.homogeneousComponent j) (csmul w x) =
      w ^ j * evaluate (P.homogeneousComponent j) x := by
  rw [evaluate_eq_sum, evaluate_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdeg : ∑ i : Fin n, k i = j := by
    have hk' := (MvPolynomial.support_homogeneousComponent j P ▸ hk)
    have h1 : k.degree = j := (Finset.mem_filter.mp hk').2
    rw [← h1, Finsupp.degree]
    exact (Finset.sum_subset (Finset.subset_univ k.support) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi).symm
  have hprod : ∏ i : Fin n, toComplex (csmul w x) i ^ k i =
      w ^ j * ∏ i : Fin n, toComplex x i ^ k i := by
    simp only [toComplex_csmul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma slicePoly_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) (w : ℂ) :
    (slicePoly P x).eval w = evaluate P (csmul w x) := by
  simp only [slicePoly, _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
  have hsum : P = ∑ j ∈ Finset.range (P.totalDegree + 1), P.homogeneousComponent j :=
    (MvPolynomial.sum_homogeneousComponent P).symm
  conv_rhs => rw [hsum]
  change _ = MvPolynomial.eval (toComplex (csmul w x))
    (∑ j ∈ Finset.range (P.totalDegree + 1), P.homogeneousComponent j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = evaluate (P.homogeneousComponent j) (csmul w x)
  rw [eval_homogeneousComponent_csmul, mul_comm]

private lemma slicePoly_natDegree_le {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : RealCoordinates n) :
    (slicePoly P x).natDegree ≤ P.totalDegree := by
  refine (_root_.Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  exact (_root_.Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma slicePoly_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (h0 : evaluate P 0 ≠ 0) (x : RealCoordinates n) : slicePoly P x ≠ 0 := by
  intro hzero
  have hev : (slicePoly P x).eval 0 = 0 := by rw [hzero, _root_.Polynomial.eval_zero]
  rw [slicePoly_eval] at hev
  have hc0 : csmul 0 x = 0 := by
    ext j
    cases j <;> simp [csmul, ofComplex]
  rw [hc0] at hev
  exact h0 hev

private lemma norm_root_ge_one_of_slicePoly {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hnozero : ∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0)
    {ω : RealCoordinates n} (hω : ‖ω‖ = 1) {ζ : ℂ} (hζ : ζ ∈ (slicePoly P ω).roots) :
    1 ≤ ‖ζ‖ := by
  have hroot : (slicePoly P ω).eval ζ = 0 := (_root_.Polynomial.mem_roots
    (slicePoly_ne_zero (hnozero 0 (by simp)) ω)).mp hζ
  rw [slicePoly_eval] at hroot
  by_contra hlt
  push Not at hlt
  have hnorm : ‖csmul ζ ω‖ < 1 := by
    rw [norm_csmul, hω, mul_one]
    exact hlt
  exact hnozero (csmul ζ ω) hnorm hroot

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun z => ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma norm_div_slice_le_two_pow {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hnozero : ∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0)
    {ω : RealCoordinates n} (hω : ‖ω‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖evaluate P ω / evaluate P (r • ω)‖ ≤ (2 : ℝ) ^ P.totalDegree := by
  set g := slicePoly P ω
  have hsplit := (IsAlgClosed.splits g).eq_prod_roots
  have hg1 : g.eval 1 = evaluate P ω := by
    rw [slicePoly_eval]
    have : csmul 1 ω = ω := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, csmul_real, one_smul]
    rw [this]
  have hgr : g.eval (r : ℂ) = evaluate P (r • ω) := by
    rw [slicePoly_eval, csmul_real]
  have hnorm_prod : ∀ z : ℂ, ‖g.eval z‖ =
      ‖g.leadingCoeff‖ * (g.roots.map fun ζ => ‖z - ζ‖).prod := by
    intro z
    conv_lhs => rw [hsplit]
    simp only [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      _root_.Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, norm_mul,
      norm_multiset_prod_complex]
  have hpr_ne : evaluate P (r • ω) ≠ 0 := by
    apply hnozero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hω, mul_one]
    exact hr1
  have hle_prod : (g.roots.map fun ζ => ‖(1 : ℂ) - ζ‖).prod ≤
      (g.roots.map fun ζ => 2 * ‖(r : ℂ) - ζ‖).prod := by
    have hforall : ∀ ζ ∈ g.roots, ‖(1 : ℂ) - ζ‖ ≤ 2 * ‖(r : ℂ) - ζ‖ := by
      intro ζ hζ
      have hζ1 : 1 ≤ ‖ζ‖ := norm_root_ge_one_of_slicePoly hnozero hω hζ
      have hlow : 1 - r ≤ ‖(r : ℂ) - ζ‖ := by
        have h1 : ‖ζ‖ - ‖(r : ℂ)‖ ≤ ‖ζ - (r : ℂ)‖ := norm_sub_norm_le ζ (r : ℂ)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h1
        linarith
      have htri : ‖(1 : ℂ) - ζ‖ ≤ (1 - r) + ‖(r : ℂ) - ζ‖ := by
        have hdecomp : (1 : ℂ) - ζ = ((1 - r : ℝ) : ℂ) + ((r : ℂ) - ζ) := by push_cast; ring
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hmult_le : ∀ s : Multiset ℂ, (∀ ζ ∈ s, ‖(1 : ℂ) - ζ‖ ≤ 2 * ‖(r : ℂ) - ζ‖) →
        (s.map fun ζ => ‖(1 : ℂ) - ζ‖).prod ≤ (s.map fun ζ => 2 * ‖(r : ℂ) - ζ‖).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs_all
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha : ‖(1 : ℂ) - a‖ ≤ 2 * ‖(r : ℂ) - a‖ := hs_all a (Multiset.mem_cons_self a s)
        have hs := ih fun ζ hζ => hs_all ζ (Multiset.mem_cons_of_mem hζ)
        have hnn2 : 0 ≤ (s.map fun ζ => ‖(1 : ℂ) - ζ‖).prod :=
          Multiset.prod_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨ζ, _, rfl⟩
            exact norm_nonneg _
        exact mul_le_mul ha hs hnn2 (by positivity)
    exact hmult_le g.roots hforall
  have hmul_const : (g.roots.map fun ζ => 2 * ‖(r : ℂ) - ζ‖).prod =
      (2 : ℝ) ^ g.roots.card * (g.roots.map fun ζ => ‖(r : ℂ) - ζ‖).prod := by
    induction g.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]
      ring
  rw [norm_div, ← hg1, ← hgr, div_le_iff₀ (norm_pos_iff.mpr (hgr ▸ hpr_ne))]
  rw [hnorm_prod 1, hnorm_prod (r : ℂ)]
  calc ‖g.leadingCoeff‖ * (g.roots.map fun ζ => ‖(1 : ℂ) - ζ‖).prod
      ≤ ‖g.leadingCoeff‖ * ((2 : ℝ) ^ g.roots.card * (g.roots.map fun ζ => ‖(r : ℂ) - ζ‖).prod) := by
        rw [← hmul_const]
        exact mul_le_mul_of_nonneg_left hle_prod (norm_nonneg _)
    _ = (2 : ℝ) ^ g.roots.card * (‖g.leadingCoeff‖ * (g.roots.map fun ζ => ‖(r : ℂ) - ζ‖).prod) := by
        ring
    _ ≤ (2 : ℝ) ^ P.totalDegree * (‖g.leadingCoeff‖ * (g.roots.map fun ζ => ‖(r : ℂ) - ζ‖).prod) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (Multiset.prod_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨ζ, _, rfl⟩
          exact norm_nonneg _))
        have hcard : g.roots.card ≤ P.totalDegree :=
          (_root_.Polynomial.card_roots' g).trans (slicePoly_natDegree_le P ω)
        exact pow_le_pow_right₀ (by norm_num) hcard

private lemma sphere_zero_set_measure_zero {n : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (h0 : evaluate P 0 ≠ 0) :
    (volume : Measure (RealCoordinates n)).toSphere
      {ω : Metric.sphere (0 : RealCoordinates n) 1 | evaluate P ω.1 = 0} = 0 := by
  set μS := (volume : Measure (RealCoordinates n)).toSphere
  set Z : Set (Metric.sphere (0 : RealCoordinates n) 1) := {ω | evaluate P ω.1 = 0}
  have hZ_closed : IsClosed Z :=
    isClosed_eq ((continuous_evaluate P).comp continuous_subtype_val) continuous_const
  have hZ_meas : MeasurableSet Z := hZ_closed.measurableSet
  have hrot_joint : Continuous (fun p : ℝ × Metric.sphere (0 : RealCoordinates n) 1 =>
      rotSphere p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    have hto : Continuous (fun p : ℝ × Metric.sphere (0 : RealCoordinates n) 1 =>
        (fun i : Fin n => Complex.exp (Complex.I * (p.1 : ℂ)) * toComplex p.2.1 i)) := by
      refine continuous_pi fun i => ?_
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst))).mul
        ((continuous_toComplex_apply i).comp (continuous_subtype_val.comp continuous_snd))
    have hof : Continuous (ofComplex (n := n)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      cases j with
      | inl i => exact Complex.continuous_re.comp (continuous_apply i)
      | inr i => exact Complex.continuous_im.comp (continuous_apply i)
    exact hof.comp hto
  let F : ℝ × Metric.sphere (0 : RealCoordinates n) 1 → ℝ :=
    fun p => Z.indicator (1 : Metric.sphere (0 : RealCoordinates n) 1 → ℝ) (rotSphere p.1 p.2)
  have hF_int : Integrable F ((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod μS) := by
    have hmeas : Measurable F :=
      (measurable_const.indicator hZ_meas).comp hrot_joint.measurable
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by simp [Real.volume_Ioo, ENNReal.mul_lt_top]⟩
    have : IsFiniteMeasure μS := inferInstance
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
    dsimp [F]
    by_cases hp : rotSphere p.1 p.2 ∈ Z <;> simp [hp]
  have hleft : ∫ p, F p ∂((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod μS) =
      (2 * Real.pi) * μS.real Z := by
    rw [integral_prod _ hF_int]
    have hinner : ∀ θ : ℝ, ∫ ω, F (θ, ω) ∂μS = μS.real Z := by
      intro θ
      dsimp [F]
      rw [(measurePreserving_rotSphere θ).integral_comp
        (rotSphereHomeomorph θ).measurableEmbedding
        (Z.indicator (1 : Metric.sphere (0 : RealCoordinates n) 1 → ℝ))]
      exact integral_indicator_one (μ := μS) hZ_meas
    simp_rw [hinner]
    rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Ioo_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), sub_zero, smul_eq_mul]
  have hright : ∫ p, F p ∂((volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod μS) = 0 := by
    rw [integral_prod_symm _ hF_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hset : {θ : ℝ | θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ rotSphere θ ω ∈ Z} ⊆
        (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) ⁻¹'
          {ζ : ℂ | (slicePoly P ω.1).eval ζ = 0} ∩ Ioo (0 : ℝ) (2 * Real.pi) := by
      intro θ ⟨hθ, hZ⟩
      refine ⟨?_, hθ⟩
      show (slicePoly P ω.1).eval (Complex.exp (Complex.I * (θ : ℂ))) = 0
      rw [slicePoly_eval]
      exact hZ
    have hfin : ({θ : ℝ | θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ rotSphere θ ω ∈ Z}).Finite := by
      have hroots_fin : {ζ : ℂ | (slicePoly P ω.1).eval ζ = 0}.Finite := by
        have hsub : {ζ : ℂ | (slicePoly P ω.1).eval ζ = 0} ⊆
            ↑((slicePoly P ω.1).roots.toFinset) := by
          intro ζ hζ
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          exact (_root_.Polynomial.mem_roots (slicePoly_ne_zero h0 ω.1)).mpr hζ
        exact (Finset.finite_toSet _).subset hsub
      have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)))
          (Ioo (0 : ℝ) (2 * Real.pi)) := by
        intro θ₁ hθ₁ θ₂ hθ₂ heq
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        rcases heq with ⟨k, hk⟩
        have hdiff : ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I = ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
          push_cast
          linear_combination hk
        have hreal : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
          have := mul_right_cancel₀ Complex.I_ne_zero hdiff
          exact Complex.ofReal_injective (by simpa using this)
        have hlt : |θ₁ - θ₂| < 2 * Real.pi := by
          rw [abs_lt]
          constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          rw [← hreal] at h2
          linarith
        subst hk0
        simp at hreal
        linarith
      have himg : (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) ''
          {θ : ℝ | θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ rotSphere θ ω ∈ Z} ⊆
          {ζ : ℂ | (slicePoly P ω.1).eval ζ = 0} := by
        rintro _ ⟨θ, hθ, rfl⟩
        exact (hset hθ).1
      have hsub_ioo : {θ : ℝ | θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ rotSphere θ ω ∈ Z} ⊆
          Ioo (0 : ℝ) (2 * Real.pi) := fun _ hθ => hθ.1
      exact Set.Finite.of_finite_image (hroots_fin.subset himg) (hinj.mono hsub_ioo)
    have hae : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)), F (θ, ω) = 0 := by
      have hnull : volume ({θ : ℝ | θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ rotSphere θ ω ∈ Z}) = 0 :=
        hfin.measure_zero volume
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hcompl : {θ : ℝ | θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ rotSphere θ ω ∈ Z}ᶜ ∈ ae volume :=
        mem_ae_iff.mpr (by simpa using hnull)
      filter_upwards [hcompl] with θ hθ hmem
      have hnot : rotSphere θ ω ∉ Z := fun hz => hθ ⟨hmem, hz⟩
      simp [F, hnot]
    exact integral_eq_zero_of_ae hae
  have hreal0 : μS.real Z = 0 := by
    have h0' : (2 * Real.pi) * μS.real Z = 0 := hleft.symm.trans hright
    exact (mul_eq_zero.mp h0').resolve_left (by positivity)
  have hne_top : μS Z ≠ ⊤ := measure_ne_top μS Z
  exact (ENNReal.toReal_eq_zero_iff (μS Z)).mp hreal0 |>.resolve_right hne_top

private noncomputable def invSeq (c : ℂ) : List ℂ → ℕ → ℂ
  | [], d => if d = 0 then c⁻¹ else 0
  | a :: L, d => ∑ m ∈ Finset.range (d + 1), a ^ m * invSeq c L (d - m)

private lemma invSeq_cauchy_prod (c : ℂ) (hc : c ≠ 0) (L : List ℂ) :
    ∀ d : ℕ,
      ∑ j ∈ Finset.range (d + 1),
        (_root_.Polynomial.C c * (L.map fun a => 1 - _root_.Polynomial.C a * _root_.Polynomial.X).prod).coeff j *
          invSeq c L (d - j) =
        if d = 0 then 1 else 0 := by
  induction L with
  | nil =>
    intro d
    cases d with
    | zero => simp [invSeq, hc]
    | succ d =>
      simp only [List.map_nil, List.prod_nil, mul_one, _root_.Polynomial.coeff_C,
        Nat.succ_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 0
      · subst hj
        simp [invSeq]
      · simp [hj]
  | cons a L ih =>
    intro d
    set q := _root_.Polynomial.C c * (L.map fun b => 1 - _root_.Polynomial.C b * _root_.Polynomial.X).prod
    have hmul : _root_.Polynomial.C c *
        ((a :: L).map fun b => 1 - _root_.Polynomial.C b * _root_.Polynomial.X).prod =
        (1 - _root_.Polynomial.C a * _root_.Polynomial.X) * q := by
      simp only [q, List.map_cons, List.prod_cons]
      ring
    rw [hmul]
    have hcoeff : ∀ j : ℕ,
        ((1 - _root_.Polynomial.C a * _root_.Polynomial.X) * q).coeff j =
          if j = 0 then q.coeff 0 else q.coeff j - a * q.coeff (j - 1) := by
      intro j
      cases j with
      | zero => simp [sub_mul]
      | succ j =>
        simp [sub_mul, mul_assoc, _root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_mul]
    have hstep : ∀ k : ℕ,
        invSeq c (a :: L) k - (if k = 0 then 0 else a * invSeq c (a :: L) (k - 1)) =
          invSeq c L k := by
      intro k
      cases k with
      | zero => simp [invSeq]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, invSeq]
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ', mul_assoc,
          Nat.succ_sub_succ_eq_sub]
        ring
    have hsum_eq :
        ∑ j ∈ Finset.range (d + 1),
          ((1 - _root_.Polynomial.C a * _root_.Polynomial.X) * q).coeff j * invSeq c (a :: L) (d - j) =
        ∑ j ∈ Finset.range (d + 1), q.coeff j * invSeq c L (d - j) := by
      simp_rw [hcoeff]
      cases d with
      | zero => simp [invSeq]
      | succ d =>
        rw [Finset.sum_range_succ' (fun j => (if j = 0 then q.coeff 0 else q.coeff j - a * q.coeff (j - 1)) * invSeq c (a :: L) (d + 1 - j))]
        simp only [↓reduceIte, Nat.sub_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub]
        have hsplit : ∑ j ∈ Finset.range (d + 1),
            (q.coeff (j + 1) - a * q.coeff j) * invSeq c (a :: L) (d - j) =
            (∑ j ∈ Finset.range (d + 1), q.coeff (j + 1) * invSeq c (a :: L) (d - j)) -
            (∑ j ∈ Finset.range (d + 1), a * q.coeff j * invSeq c (a :: L) (d - j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]
        rw [Finset.sum_range_succ' (fun j => q.coeff j * invSeq c L (d + 1 - j))]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        rw [Finset.sum_range_succ' (fun j => a * q.coeff j * invSeq c (a :: L) (d - j))]
        simp only [Nat.sub_zero]
        have hsum_sub :
            ∑ j ∈ Finset.range d, a * q.coeff (j + 1) * invSeq c (a :: L) (d - (j + 1)) =
            ∑ j ∈ Finset.range d, a * q.coeff (j + 1) * invSeq c (a :: L) (d - 1 - j) :=
          Finset.sum_congr rfl fun j _ => by congr 2; omega
        rw [hsum_sub]
        have hmid :
            (∑ j ∈ Finset.range (d + 1), q.coeff (j + 1) * invSeq c (a :: L) (d - j)) -
            ∑ j ∈ Finset.range d, a * q.coeff (j + 1) * invSeq c (a :: L) (d - 1 - j) =
            ∑ j ∈ Finset.range (d + 1), q.coeff (j + 1) * invSeq c L (d - j) := by
          rw [Finset.sum_range_succ (fun j => q.coeff (j + 1) * invSeq c (a :: L) (d - j)),
            Finset.sum_range_succ (fun j => q.coeff (j + 1) * invSeq c L (d - j))]
          have hlast : q.coeff (d + 1) * invSeq c (a :: L) (d - d) =
              q.coeff (d + 1) * invSeq c L (d - d) := by
            simp [invSeq]
          rw [hlast, add_sub_right_comm, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hdj : 1 ≤ d - j := by
            have := Finset.mem_range.mp hj
            omega
          have hne0 : d - j ≠ 0 := by omega
          have hst := hstep (d - j)
          rw [if_neg hne0, show d - j - 1 = d - 1 - j by omega] at hst
          rw [← hst]
          ring
        have h0 : q.coeff 0 * invSeq c (a :: L) (d + 1) - a * q.coeff 0 * invSeq c (a :: L) d =
            q.coeff 0 * invSeq c L (d + 1) := by
          have hst := hstep (d + 1)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hst
          rw [← hst]
          ring
        linear_combination hmid + h0
    rw [hsum_eq]
    exact ih d

private lemma norm_invSeq_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (L : List ℂ)
    (hL : ∀ a ∈ L, ‖a‖ ≤ r) :
    ∀ d : ℕ, ‖invSeq c L d‖ ≤ ‖c‖⁻¹ * ((d + 1 : ℝ) ^ L.length) * r ^ d := by
  induction L with
  | nil =>
    intro d
    cases d with
    | zero => simp [invSeq]
    | succ d =>
      simp only [invSeq, Nat.succ_ne_zero, ↓reduceIte, norm_zero, List.length_nil, pow_zero,
        mul_one]
      positivity
  | cons a L ih =>
    intro d
    have ha : ‖a‖ ≤ r := hL a List.mem_cons_self
    have hL' : ∀ b ∈ L, ‖b‖ ≤ r := fun b hb => hL b (List.mem_cons_of_mem a hb)
    simp only [invSeq, List.length_cons]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.range (d + 1),
        ‖a ^ m * invSeq c L (d - m)‖ ≤
          ‖c‖⁻¹ * ((d + 1 : ℝ) ^ L.length) * r ^ d := by
      intro m hm
      have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [norm_mul, norm_pow]
      have h1 : ‖a‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg _) ha m
      have h2 : ‖invSeq c L (d - m)‖ ≤ ‖c‖⁻¹ * (((d - m : ℕ) + 1 : ℝ) ^ L.length) * r ^ (d - m) :=
        ih hL' (d - m)
      have h3 : ((d - m : ℕ) + 1 : ℝ) ^ L.length ≤ (d + 1 : ℝ) ^ L.length := by
        gcongr
        exact_mod_cast Nat.sub_le d m
      calc ‖a‖ ^ m * ‖invSeq c L (d - m)‖
          ≤ r ^ m * (‖c‖⁻¹ * (((d - m : ℕ) + 1 : ℝ) ^ L.length) * r ^ (d - m)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hr m)
        _ ≤ r ^ m * (‖c‖⁻¹ * ((d + 1 : ℝ) ^ L.length) * r ^ (d - m)) := by
            gcongr
        _ = ‖c‖⁻¹ * ((d + 1 : ℝ) ^ L.length) * (r ^ m * r ^ (d - m)) := by ring
        _ = ‖c‖⁻¹ * ((d + 1 : ℝ) ^ L.length) * r ^ d := by
            rw [← pow_add, Nat.add_sub_of_le hmd]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    exact le_of_eq (by ring)

private noncomputable def invPoly {n : ℕ} (r : ℝ) (P : MvPolynomial (Fin n) ℂ) :
    ℕ → MvPolynomial (Fin n) ℂ
  | 0 => MvPolynomial.C (evaluate P 0)⁻¹
  | d + 1 =>
    -(MvPolynomial.C (evaluate P 0)⁻¹) *
      ∑ j : Fin (d + 1),
        (MvPolynomial.C ((r : ℂ) ^ (j.1 + 1)) * P.homogeneousComponent (j.1 + 1)) *
          invPoly r P (d - j.1)

private noncomputable def scaledSlicePoly {n : ℕ} (r : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (x : RealCoordinates n) : _root_.Polynomial ℂ :=
  ∑ j ∈ Finset.range (P.totalDegree + 1),
    _root_.Polynomial.C ((r : ℂ) ^ j * evaluate (P.homogeneousComponent j) x) *
      _root_.Polynomial.X ^ j

private lemma scaledSlicePoly_coeff {n : ℕ} (r : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (x : RealCoordinates n) (j : ℕ) :
    (scaledSlicePoly r P x).coeff j = (r : ℂ) ^ j * evaluate (P.homogeneousComponent j) x := by
  simp only [scaledSlicePoly, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
    _root_.Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · rw [Finset.sum_ite_eq _ j, if_pos hj]
  · rw [Finset.sum_ite_eq _ j, if_neg hj]
    have hgt : P.totalDegree < j := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    rw [MvPolynomial.homogeneousComponent_eq_zero j P hgt]
    change 0 = (r : ℂ) ^ j * MvPolynomial.eval _ 0
    simp

private lemma scaledSlicePoly_eval {n : ℕ} (r : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (x : RealCoordinates n) (w : ℂ) :
    (scaledSlicePoly r P x).eval w = (slicePoly P x).eval ((r : ℂ) * w) := by
  simp only [scaledSlicePoly, slicePoly, _root_.Polynomial.eval_finsetSum,
    _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow,
    _root_.Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

private lemma scaledSlicePoly_natDegree_le {n : ℕ} (r : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (x : RealCoordinates n) : (scaledSlicePoly r P x).natDegree ≤ P.totalDegree := by
  refine (_root_.Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  exact (_root_.Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma scaledSlicePoly_cauchy_invPoly {n : ℕ} (r : ℝ) {P : MvPolynomial (Fin n) ℂ}
    (h0 : evaluate P 0 ≠ 0) (x : RealCoordinates n) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1),
      (scaledSlicePoly r P x).coeff j * evaluate (invPoly r P (d - j)) x =
      if d = 0 then 1 else 0 := by
  have hc0 : (scaledSlicePoly r P x).coeff 0 = evaluate P 0 := by
    rw [scaledSlicePoly_coeff, pow_zero, one_mul, MvPolynomial.homogeneousComponent_zero,
      evaluate_C, evaluate_zero_eq_coeff_zero]
  cases d with
  | zero =>
    simp [invPoly, hc0, evaluate_C, mul_inv_cancel₀ h0]
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ', Nat.sub_zero, hc0]
    have hev : evaluate (invPoly r P (d + 1)) x =
        -(evaluate P 0)⁻¹ *
          ∑ j : Fin (d + 1),
            (scaledSlicePoly r P x).coeff (j.1 + 1) * evaluate (invPoly r P (d - j.1)) x := by
      simp only [invPoly]
      change MvPolynomial.eval (toComplex x) _ = _
      rw [map_mul, map_neg, MvPolynomial.eval_C, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, MvPolynomial.eval_C, scaledSlicePoly_coeff]
      rfl
    rw [hev]
    have hfin : ∑ j ∈ Finset.range (d + 1),
        (scaledSlicePoly r P x).coeff (j + 1) * evaluate (invPoly r P (d + 1 - (j + 1))) x =
        ∑ j : Fin (d + 1),
          (scaledSlicePoly r P x).coeff (j.1 + 1) * evaluate (invPoly r P (d - j.1)) x := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hfin]
    have hcancel : evaluate P 0 * (-(evaluate P 0)⁻¹) = -1 := by
      rw [mul_neg, mul_inv_cancel₀ h0]
    linear_combination (∑ j : Fin (d + 1),
      (scaledSlicePoly r P x).coeff (j.1 + 1) * evaluate (invPoly r P (d - j.1)) x) * hcancel

private lemma cauchy_inverse_unique (a b₁ b₂ : ℕ → ℂ) (ha0 : a 0 ≠ 0)
    (h1 : ∀ d, ∑ j ∈ Finset.range (d + 1), a j * b₁ (d - j) = if d = 0 then 1 else 0)
    (h2 : ∀ d, ∑ j ∈ Finset.range (d + 1), a j * b₂ (d - j) = if d = 0 then 1 else 0) :
    ∀ d, b₁ d = b₂ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hdiff : ∑ j ∈ Finset.range (d + 1), a j * (b₁ (d - j) - b₂ (d - j)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1 d, h2 d, sub_self]
    rw [Finset.sum_range_succ', Nat.sub_zero] at hdiff
    have hrest : ∑ j ∈ Finset.range d, a (j + 1) * (b₁ (d - (j + 1)) - b₂ (d - (j + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : d - (j + 1) < d := by
        have := Finset.mem_range.mp hj
        omega
      rw [ih _ hlt, sub_self, mul_zero]
    rw [hrest, zero_add] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha0)

private lemma norm_evaluate_invPoly_le {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hnozero : ∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ω : RealCoordinates n} (hω : ‖ω‖ = 1) (d : ℕ) :
    ‖evaluate (invPoly r P d) ω‖ ≤
      ‖evaluate P 0‖⁻¹ * ((d + 1 : ℝ) ^ P.totalDegree) * r ^ d := by
  set c₀ := evaluate P 0
  have hc0 : c₀ ≠ 0 := hnozero 0 (by simp)
  set gr := scaledSlicePoly r P ω
  have hgr0 : gr.eval 0 = c₀ := by
    rw [scaledSlicePoly_eval, mul_zero, slicePoly_eval]
    have : csmul 0 ω = 0 := by ext j; cases j <;> simp [csmul, ofComplex]
    rw [this]
  have hgr_ne : gr ≠ 0 := by
    intro h
    rw [h, _root_.Polynomial.eval_zero] at hgr0
    exact hc0 hgr0.symm
  have hsplit := (IsAlgClosed.splits gr).eq_prod_roots
  have hroot_bound : ∀ ζ ∈ gr.roots, ζ ≠ 0 ∧ ‖ζ⁻¹‖ ≤ r := by
    intro ζ hζ
    have hev : gr.eval ζ = 0 := (_root_.Polynomial.mem_roots hgr_ne).mp hζ
    rw [scaledSlicePoly_eval, slicePoly_eval] at hev
    have hge1 : 1 ≤ ‖(r : ℂ) * ζ‖ := by
      by_contra hlt
      push Not at hlt
      have hnorm : ‖csmul ((r : ℂ) * ζ) ω‖ < 1 := by
        rw [norm_csmul, hω, mul_one]
        exact hlt
      exact hnozero (csmul ((r : ℂ) * ζ) ω) hnorm hev
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hge1
    have hζ_pos : 0 < ‖ζ‖ := by nlinarith
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
    refine ⟨hζ_ne, ?_⟩
    rw [norm_inv]
    exact (inv_le_iff_one_le_mul₀ hζ_pos).mpr (by linarith)
  let L : List ℂ := gr.roots.toList.map fun ζ => ζ⁻¹
  have hL_len : L.length ≤ P.totalDegree := by
    simp only [L, List.length_map, Multiset.length_toList]
    exact (_root_.Polynomial.card_roots' gr).trans (scaledSlicePoly_natDegree_le r P ω)
  have hL_bound : ∀ a ∈ L, ‖a‖ ≤ r := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨ζ, hζ, rfl⟩
    exact (hroot_bound ζ (Multiset.mem_toList.mp hζ)).2
  have hgr_eq : gr = _root_.Polynomial.C c₀ *
      (L.map fun a => 1 - _root_.Polynomial.C a * _root_.Polynomial.X).prod := by
    have hprod_factor : ∀ s : Multiset ℂ, (∀ ζ ∈ s, ζ ≠ 0) →
        (s.map fun ζ => _root_.Polynomial.X - _root_.Polynomial.C ζ).prod =
          _root_.Polynomial.C (s.map fun ζ => -ζ).prod *
            (s.map fun ζ => 1 - _root_.Polynomial.C ζ⁻¹ * _root_.Polynomial.X).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons ζ s ih =>
        have hζ : ζ ≠ 0 := hs ζ (Multiset.mem_cons_self ζ s)
        have hs' := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hs']
        have hlin : _root_.Polynomial.X - _root_.Polynomial.C ζ =
            _root_.Polynomial.C (-ζ) *
              (1 - _root_.Polynomial.C ζ⁻¹ * _root_.Polynomial.X) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hζ,
            map_neg, map_neg, map_one]
          ring
        rw [hlin]
        ring
    have hpf := hprod_factor gr.roots fun ζ hζ => (hroot_bound ζ hζ).1
    have hlead : gr.leadingCoeff * (gr.roots.map fun ζ => -ζ).prod = c₀ := by
      have h0' := congrArg (_root_.Polynomial.eval 0) hsplit
      rw [hgr0] at h0'
      simpa [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
        _root_.Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using h0'.symm
    have hL_prod : (L.map fun a => 1 - _root_.Polynomial.C a * _root_.Polynomial.X).prod =
        (gr.roots.map fun ζ => 1 - _root_.Polynomial.C ζ⁻¹ * _root_.Polynomial.X).prod := by
      simp only [L, List.map_map, Function.comp_def]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [hL_prod]
    conv_lhs => rw [hsplit, hpf]
    rw [← mul_assoc, ← map_mul, hlead]
  have heq_seq : evaluate (invPoly r P d) ω = invSeq c₀ L d := by
    refine cauchy_inverse_unique (fun j => gr.coeff j)
      (fun k => evaluate (invPoly r P k) ω) (invSeq c₀ L) ?_ ?_ ?_ d
    · rw [scaledSlicePoly_coeff, pow_zero, one_mul, MvPolynomial.homogeneousComponent_zero,
        evaluate_C, ← evaluate_zero_eq_coeff_zero]
      exact hc0
    · exact scaledSlicePoly_cauchy_invPoly r hc0 ω
    · intro k
      rw [hgr_eq]
      exact invSeq_cauchy_prod c₀ hc0 L k
  rw [heq_seq]
  refine (norm_invSeq_le c₀ hr0.le L hL_bound d).trans ?_
  have hpow_le : (d + 1 : ℝ) ^ L.length ≤ (d + 1 : ℝ) ^ P.totalDegree :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1) hL_len
  gcongr

private lemma sum_cauchy_triangle (a b : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), a j * b (k - j) =
      ∑ j ∈ Finset.range N, ∑ d ∈ Finset.range (N - j), a j * b d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => a j * b (N - j)),
      Finset.sum_range_succ (fun j => ∑ d ∈ Finset.range (N + 1 - j), a j * b d)]
    have h1 : N + 1 - N = 1 := by omega
    simp only [Nat.sub_self, h1, Finset.range_one, Finset.sum_singleton]
    have hsplit : ∑ j ∈ Finset.range N, ∑ d ∈ Finset.range (N + 1 - j), a j * b d =
        (∑ j ∈ Finset.range N, ∑ d ∈ Finset.range (N - j), a j * b d) +
        ∑ j ∈ Finset.range N, a j * b (N - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < N := Finset.mem_range.mp hj
      rw [show N + 1 - j = (N - j) + 1 by omega, Finset.sum_range_succ]
    rw [hsplit]
    ring

private lemma uniform_approx_inv_scaled {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hnozero : ∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ω : RealCoordinates n, ‖ω‖ = 1 →
      ‖evaluate Q ω * evaluate P (r • ω) - 1‖ ≤ δ := by
  set D := P.totalDegree
  set c₀ := evaluate P 0
  have hc0_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr (hnozero 0 (by simp))
  set M_P : ℝ := ∑ k ∈ P.support, ‖MvPolynomial.coeff k P‖
  have hMP_nn : 0 ≤ M_P := Finset.sum_nonneg fun k _ => norm_nonneg _
  set K : ℝ := ((D + 1 : ℕ) : ℝ) * (D : ℝ) * M_P * ‖c₀‖⁻¹ * (r ^ D)⁻¹
  have hK_nn : 0 ≤ K := by positivity
  have htend : Tendsto (fun N : ℕ => K * ((N : ℝ) ^ D * r ^ N)) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one D hr0.le hr1).const_mul K
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend δ hδ
  set N := max N₀ (D + 1)
  have hND : D + 1 ≤ N := le_max_right _ _
  have hNN0 : N₀ ≤ N := le_max_left _ _
  have hboundN : K * ((N : ℝ) ^ D * r ^ N) ≤ δ := by
    have h := hN₀ N hNN0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  refine ⟨∑ d ∈ Finset.range N, invPoly r P d, fun ω hω => ?_⟩
  set a : ℕ → ℂ := fun j => (scaledSlicePoly r P ω).coeff j
  set b : ℕ → ℂ := fun d => evaluate (invPoly r P d) ω
  have ha_zero : ∀ j, D < j → a j = 0 := by
    intro j hj
    dsimp [a]
    rw [scaledSlicePoly_coeff, MvPolynomial.homogeneousComponent_eq_zero j P hj]
    change (r : ℂ) ^ j * MvPolynomial.eval _ 0 = 0
    simp
  have hprod_eq : evaluate (∑ d ∈ Finset.range N, invPoly r P d) ω * evaluate P (r • ω) =
      (∑ j ∈ Finset.range (D + 1), a j) * (∑ d ∈ Finset.range N, b d) := by
    have hQ : evaluate (∑ d ∈ Finset.range N, invPoly r P d) ω = ∑ d ∈ Finset.range N, b d := by
      change MvPolynomial.eval (toComplex ω) (∑ d ∈ Finset.range N, invPoly r P d) = _
      rw [map_sum]
      rfl
    have hPr : evaluate P (r • ω) = ∑ j ∈ Finset.range (D + 1), a j := by
      have h1 : (scaledSlicePoly r P ω).eval 1 = evaluate P (r • ω) := by
        rw [scaledSlicePoly_eval, mul_one, slicePoly_eval, csmul_real]
      rw [← h1]
      simp only [scaledSlicePoly, _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
        one_pow, mul_one]
      refine Finset.sum_congr rfl fun j _ => (scaledSlicePoly_coeff r P ω j).symm
    rw [hQ, hPr, mul_comm]
  have h1_eq : (1 : ℂ) = ∑ j ∈ Finset.range (D + 1), ∑ d ∈ Finset.range (N - j), a j * b d := by
    have hsum1 : (1 : ℂ) = ∑ k ∈ Finset.range N, if k = 0 then (1 : ℂ) else 0 := by
      rw [Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega))]
    rw [hsum1]
    have hcauchy : ∑ k ∈ Finset.range N, (if k = 0 then (1 : ℂ) else 0) =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), a j * b (k - j) :=
      Finset.sum_congr rfl fun k _ => (scaledSlicePoly_cauchy_invPoly r (hnozero 0 (by simp)) ω k).symm
    rw [hcauchy, sum_cauchy_triangle]
    exact (Finset.sum_subset (Finset.range_mono hND) fun j _ hj => by
      have hgt : D < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      simp [ha_zero j hgt]).symm
  have herr_eq : evaluate (∑ d ∈ Finset.range N, invPoly r P d) ω * evaluate P (r • ω) - 1 =
      ∑ j ∈ Finset.range (D + 1), ∑ d ∈ Finset.Ico (N - j) N, a j * b d := by
    rw [hprod_eq, h1_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ N := by
      have := Finset.mem_range.mp hj
      omega
    have hsplit : ∑ d ∈ Finset.range N, a j * b d =
        (∑ d ∈ Finset.range (N - j), a j * b d) +
        ∑ d ∈ Finset.Ico (N - j) N, a j * b d := by
      have hdisj : Disjoint (Finset.range (N - j)) (Finset.Ico (N - j) N) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        have := Finset.mem_range.mp hd1
        have := (Finset.mem_Ico.mp hd2).1
        omega
      have hunion : Finset.range (N - j) ∪ Finset.Ico (N - j) N = Finset.range N := by
        ext d
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit, add_sub_cancel_left]
  rw [herr_eq]
  have ha_bound : ∀ j : ℕ, ‖a j‖ ≤ M_P := by
    intro j
    dsimp [a]
    rw [scaledSlicePoly_coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
    have hrj : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hev_le : ‖evaluate (P.homogeneousComponent j) ω‖ ≤ M_P := by
      rw [evaluate_eq_sum]
      refine (norm_sum_le _ _).trans ?_
      have hsub : (P.homogeneousComponent j).support ⊆ P.support := by
        rw [MvPolynomial.support_homogeneousComponent]
        exact Finset.filter_subset _ _
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => norm_nonneg _)
      rw [norm_mul, norm_prod]
      have hcoeff_eq : MvPolynomial.coeff k (P.homogeneousComponent j) = MvPolynomial.coeff k P := by
        rw [MvPolynomial.coeff_homogeneousComponent]
        have hk' := (MvPolynomial.support_homogeneousComponent j P ▸ hk)
        rw [if_pos (Finset.mem_filter.mp hk').2]
      have hprod_le : ∏ i : Fin n, ‖toComplex ω i ^ k i‖ ≤ 1 := by
        refine Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        have hi : ‖toComplex ω i‖ ≤ 1 := (norm_toComplex_le_norm ω i).trans_eq hω
        exact pow_le_one₀ (norm_nonneg _) hi
      rw [hcoeff_eq]
      exact mul_le_of_le_one_right (norm_nonneg _) hprod_le
    exact (mul_le_mul hrj hev_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  refine (norm_sum_le _ _).trans ?_
  have houter : ∀ j ∈ Finset.range (D + 1),
      ‖∑ d ∈ Finset.Ico (N - j) N, a j * b d‖ ≤
        (D : ℝ) * (M_P * (‖c₀‖⁻¹ * (N : ℝ) ^ D * (r ^ D)⁻¹ * r ^ N)) := by
    intro j hj
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ d ∈ Finset.Ico (N - j) N,
        ‖a j * b d‖ ≤ M_P * (‖c₀‖⁻¹ * (N : ℝ) ^ D * (r ^ D)⁻¹ * r ^ N) := by
      intro d hd
      have hd1 : N - j ≤ d := (Finset.mem_Ico.mp hd).1
      have hd2 : d < N := (Finset.mem_Ico.mp hd).2
      rw [norm_mul]
      have hb : ‖b d‖ ≤ ‖c₀‖⁻¹ * ((d + 1 : ℝ) ^ D) * r ^ d :=
        norm_evaluate_invPoly_le hnozero hr0 hr1 hω d
      have hd1_le : (d + 1 : ℝ) ^ D ≤ (N : ℝ) ^ D := by
        gcongr
        exact_mod_cast (show d + 1 ≤ N by omega)
      have hrd_le : r ^ d ≤ (r ^ D)⁻¹ * r ^ N := by
        have hND_le : N - D ≤ d := by omega
        have h1 : r ^ d ≤ r ^ (N - D) := pow_le_pow_of_le_one hr0.le hr1.le hND_le
        have h2 : r ^ (N - D) = (r ^ D)⁻¹ * r ^ N := by
          have hrD : r ^ D ≠ 0 := (pow_pos hr0 D).ne'
          field_simp [hrD]
          rw [← pow_add, Nat.sub_add_cancel (by omega : D ≤ N)]
        exact h1.trans_eq h2
      have hb' : ‖b d‖ ≤ ‖c₀‖⁻¹ * (N : ℝ) ^ D * (r ^ D)⁻¹ * r ^ N := by
        calc ‖b d‖ ≤ ‖c₀‖⁻¹ * ((d + 1 : ℝ) ^ D) * r ^ d := hb
          _ ≤ ‖c₀‖⁻¹ * ((N : ℝ) ^ D) * ((r ^ D)⁻¹ * r ^ N) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hd1_le (by positivity)) hrd_le
                (pow_nonneg hr0.le d) (by positivity)
          _ = ‖c₀‖⁻¹ * (N : ℝ) ^ D * (r ^ D)⁻¹ * r ^ N := by ring
      exact mul_le_mul (ha_bound j) hb' (norm_nonneg _) hMP_nn
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard_le : ((N - (N - j) : ℕ) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (show N - (N - j) ≤ D by omega)
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  refine (Finset.sum_le_sum houter).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrew : ((D + 1 : ℕ) : ℝ) * ((D : ℝ) * (M_P * (‖c₀‖⁻¹ * (N : ℝ) ^ D * (r ^ D)⁻¹ * r ^ N))) =
      K * ((N : ℝ) ^ D * r ^ N) := by
    dsimp [K]
    ring
  rw [hrew]
  exact hboundN

private lemma isCyclic_zero {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) ℂ}
    (hnozero : ∀ x : RealCoordinates n, ‖x‖ < 1 → evaluate P x ≠ 0) :
    IsCyclic 0 P := by
  intro ε hε
  set μS := (volume : Measure (RealCoordinates n)).toSphere
  have : IsFiniteMeasure μS := inferInstance
  have hμS_pos : 0 < μS.real Set.univ := by
    rw [toSphere_real_univ_realCoordinates hn]
    positivity
  let rSeq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hr0 : ∀ k : ℕ, 0 < rSeq k := by
    intro k
    dsimp [rSeq]
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hr1 : ∀ k : ℕ, rSeq k < 1 := by
    intro k
    dsimp [rSeq]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_tend : Tendsto rSeq atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa [rSeq] using tendsto_const_nhds.sub hinv
  let F : ℕ → Metric.sphere (0 : RealCoordinates n) 1 → ℝ :=
    fun k ω => ‖evaluate P ω.1 / evaluate P (rSeq k • ω.1) - 1‖ ^ 2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μS := by
    intro k
    have hcont_num : Continuous (fun ω : Metric.sphere (0 : RealCoordinates n) 1 => evaluate P ω.1) :=
      (continuous_evaluate P).comp continuous_subtype_val
    have hcont_den : Continuous (fun ω : Metric.sphere (0 : RealCoordinates n) 1 =>
        evaluate P (rSeq k • ω.1)) :=
      (continuous_evaluate P).comp
        ((continuous_const : Continuous fun _ : Metric.sphere (0 : RealCoordinates n) 1 => rSeq k).smul
          continuous_subtype_val)
    have hden_ne : ∀ ω : Metric.sphere (0 : RealCoordinates n) 1,
        evaluate P (rSeq k • ω.1) ≠ 0 := by
      intro ω
      apply hnozero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp ω.2, mul_one]
      exact hr1 k
    exact (((hcont_num.div hcont_den hden_ne).sub continuous_const).norm.pow 2).aestronglyMeasurable
  set B : ℝ := ((2 : ℝ) ^ P.totalDegree + 1) ^ 2
  have hF_bound : ∀ k : ℕ, ∀ᵐ ω ∂μS, ‖F k ω‖ ≤ B := by
    intro k
    refine Filter.Eventually.of_forall fun ω => ?_
    have hω : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hdiv : ‖evaluate P ω.1 / evaluate P (rSeq k • ω.1)‖ ≤ (2 : ℝ) ^ P.totalDegree :=
      norm_div_slice_le_two_pow hnozero hω (hr0 k) (hr1 k)
    have hsub : ‖evaluate P ω.1 / evaluate P (rSeq k • ω.1) - 1‖ ≤ (2 : ℝ) ^ P.totalDegree + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hB_int : Integrable (fun _ : Metric.sphere (0 : RealCoordinates n) 1 => B) μS :=
    integrable_const B
  have hF_ae : ∀ᵐ ω ∂μS, Tendsto (fun k => F k ω) atTop (nhds 0) := by
    have hZ0 := sphere_zero_set_measure_zero (hnozero 0 (by simp))
    have hae_ne : ∀ᵐ ω ∂μS, evaluate P ω.1 ≠ 0 := by
      rw [ae_iff]
      simpa using hZ0
    filter_upwards [hae_ne] with ω hω_ne
    have hP_tend : Tendsto (fun k => evaluate P (rSeq k • ω.1)) atTop (nhds (evaluate P ω.1)) := by
      have hsmul : Tendsto (fun k => rSeq k • ω.1) atTop (nhds ((1 : ℝ) • ω.1)) :=
        hr_tend.smul tendsto_const_nhds
      rw [one_smul] at hsmul
      exact ((continuous_evaluate P).tendsto ω.1).comp hsmul
    have hdiv_tend : Tendsto (fun k => evaluate P ω.1 / evaluate P (rSeq k • ω.1)) atTop
        (nhds (evaluate P ω.1 / evaluate P ω.1)) :=
      tendsto_const_nhds.div hP_tend hω_ne
    rw [div_self hω_ne] at hdiv_tend
    have hsub_tend : Tendsto (fun k => evaluate P ω.1 / evaluate P (rSeq k • ω.1) - 1) atTop
        (nhds 0) := by
      simpa [sub_self] using hdiv_tend.sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa [F] using (hsub_tend.norm).pow 2
  have htend_int : Tendsto (fun k => ∫ ω, F k ω ∂μS) atTop (nhds 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ => B) hF_meas hB_int hF_bound hF_ae
  have htend_avg : Tendsto (fun k => (μS.real Set.univ)⁻¹ * ∫ ω, F k ω ∂μS) atTop (nhds 0) := by
    simpa [mul_zero] using htend_int.const_mul (μS.real Set.univ)⁻¹
  rw [Metric.tendsto_atTop] at htend_avg
  obtain ⟨k, hk⟩ := htend_avg (ε / 4) (by linarith)
  have hk0 := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hμS_pos.le)
    (integral_nonneg fun ω => sq_nonneg _))] at hk0
  set r := rSeq k
  set δ : ℝ := Real.sqrt (ε / 4) / ((2 : ℝ) ^ P.totalDegree)
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  obtain ⟨Q, hQ⟩ := uniform_approx_inv_scaled hnozero (hr0 k) (hr1 k) hδ
  refine ⟨Q, ?_⟩
  rw [dirichletNormSq_zero_eq_sphere_integral hn]
  have hpw : ∀ ω : Metric.sphere (0 : RealCoordinates n) 1,
      ‖evaluate (Q * P - 1) ω.1‖ ^ 2 ≤ 2 * (ε / 4) + 2 * F k ω := by
    intro ω
    have hω : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hPr_ne : evaluate P (r • ω.1) ≠ 0 := by
      apply hnozero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hω, mul_one]
      exact hr1 k
    have hident : evaluate (Q * P - 1) ω.1 =
        (evaluate Q ω.1 * evaluate P (r • ω.1) - 1) * (evaluate P ω.1 / evaluate P (r • ω.1)) +
          (evaluate P ω.1 / evaluate P (r • ω.1) - 1) := by
      rw [evaluate_sub, evaluate_mul, evaluate_one]
      field_simp [hPr_ne]
      ring
    have hterm1 : ‖(evaluate Q ω.1 * evaluate P (r • ω.1) - 1) *
        (evaluate P ω.1 / evaluate P (r • ω.1))‖ ≤ Real.sqrt (ε / 4) := by
      rw [norm_mul]
      have h1 : ‖evaluate Q ω.1 * evaluate P (r • ω.1) - 1‖ ≤ δ := hQ ω.1 hω
      have h2 : ‖evaluate P ω.1 / evaluate P (r • ω.1)‖ ≤ (2 : ℝ) ^ P.totalDegree :=
        norm_div_slice_le_two_pow hnozero hω (hr0 k) (hr1 k)
      calc ‖evaluate Q ω.1 * evaluate P (r • ω.1) - 1‖ * ‖evaluate P ω.1 / evaluate P (r • ω.1)‖
          ≤ δ * (2 : ℝ) ^ P.totalDegree := mul_le_mul h1 h2 (norm_nonneg _) hδ.le
        _ = Real.sqrt (ε / 4) := div_mul_cancel₀ _ (by positivity)
    have htri : ‖evaluate (Q * P - 1) ω.1‖ ≤
        Real.sqrt (ε / 4) + ‖evaluate P ω.1 / evaluate P (r • ω.1) - 1‖ := by
      rw [hident]
      exact (norm_add_le _ _).trans (by gcongr)
    have hsq : ‖evaluate (Q * P - 1) ω.1‖ ^ 2 ≤
        (Real.sqrt (ε / 4) + ‖evaluate P ω.1 / evaluate P (r • ω.1) - 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2ab : (Real.sqrt (ε / 4) + ‖evaluate P ω.1 / evaluate P (r • ω.1) - 1‖) ^ 2 ≤
        2 * (Real.sqrt (ε / 4)) ^ 2 + 2 * ‖evaluate P ω.1 / evaluate P (r • ω.1) - 1‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (ε / 4) - ‖evaluate P ω.1 / evaluate P (r • ω.1) - 1‖)]
    rw [Real.sq_sqrt (by linarith)] at h2ab
    exact hsq.trans h2ab
  have hint_lhs : Integrable (fun ω : Metric.sphere (0 : RealCoordinates n) 1 =>
      ‖evaluate (Q * P - 1) ω.1‖ ^ 2) μS :=
    (((continuous_evaluate (Q * P - 1)).comp continuous_subtype_val).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_Fk : Integrable (F k) μS :=
    Integrable.mono' hB_int (hF_meas k) (hF_bound k)
  have hint_rhs : Integrable (fun ω : Metric.sphere (0 : RealCoordinates n) 1 =>
      2 * (ε / 4) + 2 * F k ω) μS :=
    (integrable_const _).add (hint_Fk.const_mul 2)
  have hle_int : ∫ ω, ‖evaluate (Q * P - 1) ω.1‖ ^ 2 ∂μS ≤
      ∫ ω, (2 * (ε / 4) + 2 * F k ω) ∂μS :=
    integral_mono hint_lhs hint_rhs hpw
  rw [integral_add (integrable_const _) (hint_Fk.const_mul 2), integral_const, smul_eq_mul,
    integral_const_mul] at hle_int
  have hmul := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hμS_pos.le)
  calc (μS.real Set.univ)⁻¹ * ∫ ω, ‖evaluate (Q * P - 1) ω.1‖ ^ 2 ∂μS
      ≤ (μS.real Set.univ)⁻¹ * (μS.real Set.univ * (2 * (ε / 4)) + 2 * ∫ ω, F k ω ∂μS) := hmul
    _ = 2 * (ε / 4) + 2 * ((μS.real Set.univ)⁻¹ * ∫ ω, F k ω ∂μS) := by
        field_simp [hμS_pos.ne']
    _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
    _ = ε := by ring

end OMAProof.DirichletCyc

theorem OMA.solution : OMA.R_arxiv_2607_05997_R1.H1 := by
  intro n m α P hreg hm hmn hnozero boundaryZeros hpatch _hmax
  have hn : 1 ≤ n := by omega
  rcases hreg with hα0 | hαn
  · constructor
    · intro _
      have h1 : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have hsub : m - 1 ≤ n - 1 := by omega
        have : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
        rwa [Nat.cast_sub hn, Nat.cast_one] at this
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    · intro _ ε hε
      obtain ⟨Q, hQ⟩ := OMAProof.DirichletCyc.isCyclic_zero hn hnozero ε hε
      exact ⟨Q, (OMAProof.DirichletCyc.dirichletNormSq_le_zero hn hα0 (Q * P - 1)).trans_lt hQ⟩
  · constructor
    · intro hcyc
      rcases hpatch with ⟨U, f, _hUopen, ⟨u, hu⟩, _hdiff, _hinj, hmaps, _hderiv⟩
      have hfu : f u ∈ boundaryZeros := hmaps hu
      exact False.elim (OMAProof.DirichletCyc.not_isCyclic_of_gt_n hn hαn (f u) hfu.1 hfu.2 hcyc)
    · intro hle
      have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ m - 1 by omega)
      linarith
