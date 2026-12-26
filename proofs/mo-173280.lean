import OMAStatements.S_mo_173280
import Mathlib

open OMA.S_mo_173280 Polynomial

private lemma adjoinRoot_finrank_and_charpoly {K : Type*} [Field K]
    (f : Polynomial K) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    letI : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
    Module.finrank K (AdjoinRoot f) = f.natDegree ∧
    (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)).charpoly = f := by
  let : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
  have : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by
    intro hdeg
    rw [degree_eq_natDegree hf.ne_zero] at hdeg
    have : f.natDegree = 0 := by exact_mod_cast hdeg
    omega)
  let pb : PowerBasis K (AdjoinRoot f) := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = f.natDegree := by simp [pb]
  have hfr : Module.finrank K (AdjoinRoot f) = f.natDegree := by
    rw [pb.finrank, hdim]
  refine ⟨hfr, ?_⟩
  let φ : AdjoinRoot f →ₗ[K] AdjoinRoot f := Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)
  have hpow : ∀ n : ℕ, (φ ^ n) (1 : AdjoinRoot f) = AdjoinRoot.root f ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
      rfl
  have haev_eval : ∀ p : Polynomial K,
      (aeval φ p) (1 : AdjoinRoot f) = aeval (AdjoinRoot.root f) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply]
      simp [hpow n]
  have hf_dvd : f ∣ φ.charpoly := by
    have hkill : (aeval φ φ.charpoly) (1 : AdjoinRoot f) = 0 := by
      rw [φ.aeval_self_charpoly]; rfl
    rw [haev_eval, AdjoinRoot.aeval_eq] at hkill
    exact (AdjoinRoot.mk_eq_zero).mp hkill
  have hcp_mon : φ.charpoly.Monic := LinearMap.charpoly_monic φ
  have hcp_deg : φ.charpoly.natDegree = f.natDegree := by
    rw [LinearMap.charpoly_natDegree, hfr]
  obtain ⟨q, hq⟩ := hf_dvd
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hcp_mon.ne_zero hq
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hf.ne_zero hq0, hcp_deg] at this
    omega
  have hqlc : q = C q.leadingCoeff := by
    rw [leadingCoeff, hqdeg]
    exact eq_C_of_natDegree_eq_zero hqdeg
  have hlc : q.leadingCoeff = 1 := by
    have := congrArg leadingCoeff hq
    rw [leadingCoeff_mul, hf.leadingCoeff, one_mul, hcp_mon.leadingCoeff] at this
    exact this.symm
  rw [hq, hqlc, hlc, map_one, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_173280.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ B _ _
    refine ⟨?_, ?_, ?_⟩
    · unfold hcNorm; rw [map_one]; exact LinearMap.det_id
    · intro a b; unfold hcNorm; rw [map_mul]; exact LinearMap.det_comp _ _
    · intro r _ _ _
      unfold hcNorm
      have h : Algebra.lmul R B (algebraMap R B r) = r • LinearMap.id := by
        ext x; simp [Algebra.smul_def]
      rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  · intro K _ n f
    let b := Pi.basisFun K (Fin n)
    have hmat : LinearMap.toMatrix b b (Algebra.lmul K (Fin n → K) f) = Matrix.diagonal f := by
      ext i j
      simp [b, Matrix.diagonal_apply, Pi.single_apply]
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.charpoly_toMatrix (Algebra.lmul K (Fin n → K) f) b, hmat,
        Matrix.charpoly_diagonal]
    · unfold hcNorm
      rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  · intro K _ n hn
    have h := adjoinRoot_finrank_and_charpoly ((X : Polynomial K) ^ n) (monic_X_pow n)
      (by rw [natDegree_X_pow]; exact hn)
    rw [natDegree_X_pow] at h
    exact h
  · intro K _ f hf hd
    exact adjoinRoot_finrank_and_charpoly f hf hd
