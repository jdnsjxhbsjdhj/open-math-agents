import OMAStatements.S_mo_309440

/-!
Source: https://mathoverflow.net/questions/309440
Credit: @Kay0k1
-/

open OMA.S_mo_309440

theorem OMA.key (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (T : W → W)
    (hadd : ∀ x y, T (x + y) = T x + T y)
    (hsm : ∀ (c : ℂ) x, T (c • x) = (starRingEnd ℂ) c • T x)
    (hsq : ∀ v, T (T v) = -v) : Even (Module.finrank ℂ W) := by
  classical
  let b := Module.finBasis ℂ W
  let A : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ := fun i j => b.repr (T (b j)) i
  have h0 : T 0 = 0 := by
    have := hadd 0 0
    simpa using this
  have hsum : ∀ (s : Finset (Fin (Module.finrank ℂ W))) (f : Fin (Module.finrank ℂ W) → W),
      T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  have hA : A * A.map (starRingEnd ℂ) = -1 := by
    ext k j
    have h1 : T (b j) = ∑ i, A i j • b i := (b.sum_repr (T (b j))).symm
    have h2 : T (T (b j)) = ∑ i, (starRingEnd ℂ) (A i j) • T (b i) := by
      conv_lhs => rw [h1]
      rw [hsum]
      simp [hsm]
    have h3 := congrArg (fun w => b.repr w k) h2
    simp only [hsq, map_neg, map_sum, map_smul, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self] at h3
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    simp only [Matrix.map_apply]
    rw [Finsupp.single_apply] at h3
    have h4 : (∑ i, A k i * (starRingEnd ℂ) (A i j)) = ∑ i, (starRingEnd ℂ) (A i j) * (b.repr (T (b i))) k :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [h4, ← h3]
    by_cases hkj : k = j
    · simp [hkj]
    · have : ¬ j = k := fun h => hkj h.symm
      simp [hkj, this]
  have hd := congrArg Matrix.det hA
  have hdet : (A.map (starRingEnd ℂ)).det = (starRingEnd ℂ) A.det := (RingHom.map_det _ _).symm
  rw [Matrix.det_mul, hdet, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one,
    Complex.mul_conj] at hd
  by_contra hodd
  have ho : Odd (Module.finrank ℂ W) := Nat.not_even_iff_odd.mp hodd
  rw [ho.neg_one_pow] at hd
  have hre := congrArg Complex.re hd
  simp at hre
  have := Complex.normSq_nonneg A.det
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_309440.main := by
  intro V _ _ _ D T hsq hc μ
  have hmem : ∀ w : Module.End.eigenspace D (μ : ℂ), T w.1 ∈ Module.End.eigenspace D (μ : ℂ) := by
    intro w
    have hw := Module.End.mem_eigenspace_iff.mp w.2
    rw [Module.End.mem_eigenspace_iff, ← hc, hw, map_smulₛₗ, Complex.conj_ofReal]
  refine OMA.key _ (fun w => ⟨T w.1, hmem w⟩) ?_ ?_ ?_
  · intro x y
    apply Subtype.ext
    simp
  · intro c x
    apply Subtype.ext
    simp
  · intro v
    apply Subtype.ext
    simp [hsq]
