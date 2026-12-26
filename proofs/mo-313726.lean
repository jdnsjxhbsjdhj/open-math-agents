import OMAStatements.S_mo_313726

/-!
# A p-adic analogue of analytic torsion for the determinant line of a two-term complex

Source: https://mathoverflow.net/questions/313726
Credit: @Kay0k1
-/

open OMA.S_mo_313726
open Matrix

namespace TorsionProof

section localpart
variable {p : ℕ} [Fact p.Prime]

lemma span_eq {a : ℤ_[p]} (ha : a ≠ 0) :
    Ideal.span ({a} : Set ℤ_[p]) = RingHom.ker (PadicInt.toZModPow (p := p) a.valuation) := by
  rw [PadicInt.ker_toZModPow, Ideal.span_singleton_eq_span_singleton]
  refine Associated.symm ⟨PadicInt.unitCoeff ha, ?_⟩
  rw [mul_comm]
  exact (PadicInt.unitCoeff_spec ha).symm

noncomputable def quotEquiv {a : ℤ_[p]} (ha : a ≠ 0) :
    (ℤ_[p] ⧸ Ideal.span ({a} : Set ℤ_[p])) ≃ ZMod (p ^ a.valuation) :=
  ((Ideal.quotEquivOfEq (span_eq ha)).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))).toEquiv

lemma card_span {a : ℤ_[p]} (ha : a ≠ 0) :
    (Nat.card (ℤ_[p] ⧸ Ideal.span ({a} : Set ℤ_[p])) : ℝ) = ‖a‖⁻¹ := by
  rw [Nat.card_congr (quotEquiv ha), Nat.card_zmod, PadicInt.norm_eq_zpow_neg_valuation ha,
    _root_.zpow_neg, inv_inv, zpow_natCast]
  push_cast
  rfl

lemma finite_span {a : ℤ_[p]} (ha : a ≠ 0) :
    Finite (ℤ_[p] ⧸ Ideal.span ({a} : Set ℤ_[p])) := by
  have : NeZero (p ^ a.valuation) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ (quotEquiv ha).symm

lemma norm_assoc {a b : ℤ_[p]} (h : Associated a b) : ‖a‖ = ‖b‖ := by
  obtain ⟨u, rfl⟩ := h
  rw [norm_mul, PadicInt.isUnit_iff.1 u.isUnit, mul_one]

variable {n : ℕ}

lemma local_card (A : Matrix (Fin n) (Fin n) ℤ_[p]) (hA : A.det ≠ 0) :
    Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range A.mulVecLin) ∧
      (padicTorsion p A : ℝ) = ‖A.det‖⁻¹ := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Matrix.eq_zero_of_mulVec_eq_zero hA hx
  set N := LinearMap.range A.mulVecLin with hN
  let e : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] N := LinearEquiv.ofInjective A.mulVecLin hinj
  let b := Pi.basisFun ℤ_[p] (Fin n)
  have h : Module.finrank ℤ_[p] N = Module.finrank ℤ_[p] (Fin n → ℤ_[p]) := e.symm.finrank_eq
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  have ha0 : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  let e' : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] N := b'.equiv ab (Equiv.refl _)
  let f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) := N.subtype.comp (e' : _ →ₗ[ℤ_[p]] N)
  have ha : ∀ i, f (b' i) = a i • b' i := by
    intro i
    change ((b'.equiv ab (Equiv.refl _)) (b' i) : Fin n → ℤ_[p]) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdet : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases h : i = j
    · rw [h, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ h, Finsupp.single_eq_of_ne h]
  have hA' : LinearMap.det (N.subtype ∘ₗ (e : _ →ₗ[ℤ_[p]] N)) = A.det := by
    have : N.subtype ∘ₗ (e : _ →ₗ[ℤ_[p]] N) = Matrix.toLin' A := by
      ext x; rfl
    rw [this, LinearMap.det_toLin']
  have hnorm : ‖A.det‖ = ‖∏ i, a i‖ := by
    rw [← hA', ← hdet]
    exact norm_assoc (LinearMap.associated_det_comp_equiv _ _ _)
  let Q := Submodule.quotientEquivPiSpan N b h
  have hfin : ∀ i, Finite (ℤ_[p] ⧸ Ideal.span ({a i} : Set ℤ_[p])) := fun i => finite_span (ha0 i)
  constructor
  · exact Finite.of_equiv (∀ i, ℤ_[p] ⧸ Ideal.span ({a i} : Set ℤ_[p])) Q.symm.toEquiv
  · unfold padicTorsion
    rw [Nat.card_congr Q.toEquiv, Nat.card_pi, hnorm, norm_prod, ← Finset.prod_inv_distrib]
    push_cast
    exact Finset.prod_congr rfl fun i _ => card_span (ha0 i)

lemma contract (A : Matrix (Fin n) (Fin n) ℤ_[p]) (x : Fin n → ℤ_[p]) : ‖A *ᵥ x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖∑ j, A i j * x j‖ ≤ ‖x‖
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  calc ‖A i j‖ * ‖x j‖ ≤ 1 * ‖x j‖ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
    _ ≤ ‖x‖ := by rw [one_mul]; exact norm_le_pi_norm x j

lemma zmod_zero_iff (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma isometry_iff (A : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ‖A.det‖ = 1 ↔ ∀ x : Fin n → ℤ_[p], ‖A *ᵥ x‖ = ‖x‖ := by
  constructor
  · intro h x
    have hu : IsUnit A.det := PadicInt.isUnit_iff.2 h
    refine le_antisymm (contract A x) ?_
    have := contract A⁻¹ (A *ᵥ x)
    rwa [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec] at this
  · intro h
    by_contra hne
    have hlt : ‖A.det‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
    have h0 : (A.map (PadicInt.toZMod (p := p))).det = 0 := by
      have := (PadicInt.toZMod (p := p)).map_det A
      rw [(zmod_zero_iff _).2 hlt] at this
      exact this.symm
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    choose x hx using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (v i)
    have h1 : ‖A *ᵥ x‖ < 1 := by
      rw [pi_norm_lt_iff one_pos]
      intro i
      rw [← zmod_zero_iff]
      have := congrFun hAv i
      simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at this ⊢
      rw [map_sum, ← this]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hx]
    rw [h, pi_norm_lt_iff one_pos] at h1
    apply hv
    funext i
    rw [← hx i, (zmod_zero_iff _).2 (h1 i)]
    rfl

lemma locally_const (A : Matrix (Fin n) (Fin n) ℤ_[p]) (hA : A.det ≠ 0) :
    ∀ᶠ B in nhds A, B.det ≠ 0 ∧ padicTorsion p B = padicTorsion p A := by
  have hc : Continuous fun B : Matrix (Fin n) (Fin n) ℤ_[p] => B.det :=
    Continuous.matrix_det continuous_id
  have h1 : ∀ᶠ B in nhds A, dist B.det A.det < ‖A.det‖ :=
    (hc.tendsto A).eventually (Metric.ball_mem_nhds _ (norm_pos_iff.2 hA))
  filter_upwards [h1] with B hB
  rw [dist_eq_norm] at hB
  have h2 : ‖B.det‖ = ‖A.det‖ := by
    have := PadicInt.norm_add_eq_max_of_ne hB.ne
    rwa [sub_add_cancel, max_eq_right hB.le] at this
  have hB0 : B.det ≠ 0 := by
    rw [← norm_pos_iff, h2]; exact norm_pos_iff.2 hA
  refine ⟨hB0, ?_⟩
  have h3 : (padicTorsion p B : ℝ) = padicTorsion p A := by
    rw [(local_card B hB0).2, (local_card A hA).2, h2]
  exact_mod_cast h3

end localpart

lemma torsionAt_prime {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) {p : ℕ}
    (hp : p.Prime) : (torsionAt p A : ℝ) = (p : ℝ) ^ (A.det.natAbs.factorization p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdet : (A.map (Int.cast : ℤ → ℤ_[p])).det = (A.det : ℤ_[p]) :=
    ((Int.castRingHom ℤ_[p]).map_det A).symm
  have hne : (A.map (Int.cast : ℤ → ℤ_[p])).det ≠ 0 := by
    rw [hdet]; exact_mod_cast hA
  have hq : ((A.det : ℚ)) ≠ 0 := by exact_mod_cast hA
  unfold torsionAt
  rw [dif_pos hp, (local_card _ hne).2, hdet, PadicInt.norm_intCast_eq_padic_norm]
  have h1 : ‖((A.det : ℤ) : ℚ_[p])‖ = ((padicNorm p (A.det : ℚ) : ℚ) : ℝ) := by
    rw [← Padic.eq_padicNorm]; push_cast; rfl
  rw [h1, padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int, Nat.factorization_def _ hp]
  push_cast
  rw [_root_.zpow_neg, inv_inv, zpow_natCast]
  rfl

lemma torsionAt_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    (Function.mulSupport fun p : ℕ => (torsionAt p A : ℝ)) ⊆ A.det.natAbs.primeFactors := by
  intro p hp
  by_contra hnot
  apply hp
  change (torsionAt p A : ℝ) = 1
  by_cases h : p.Prime
  · rw [torsionAt_prime A hA h]
    have : A.det.natAbs.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hnot
    rw [this, pow_zero]
  · unfold torsionAt
    rw [dif_neg h, Nat.cast_one]

end TorsionProof

open TorsionProof in
theorem OMA.solution : type_of% @OMA.S_mo_313726.main := by
  refine ⟨fun p _ n A => ⟨contract A, fun hA => ⟨(local_card A hA).1, (local_card A hA).2, ?_,
    locally_const A hA⟩⟩, fun n A hA => ⟨?_, ?_⟩⟩
  · rw [← isometry_iff]
    have h := (local_card A hA).2
    constructor
    · intro h1
      rw [h1, Nat.cast_one] at h
      exact inv_eq_one.1 h.symm
    · intro h1
      rw [h1, inv_one] at h
      exact_mod_cast h
  · exact (Finset.finite_toSet _).subset (torsionAt_support A hA)
  · rw [finprod_eq_prod_of_mulSupport_subset _ (torsionAt_support A hA)]
    have h1 : ∏ p ∈ A.det.natAbs.primeFactors, (torsionAt p A : ℝ) = (A.det.natAbs : ℝ) := by
      rw [Finset.prod_congr rfl fun p hp => torsionAt_prime A hA (Nat.prime_of_mem_primeFactors hp)]
      have h2 := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 hA)
      have h3 := congrArg (Nat.cast : ℕ → ℝ) h2
      rw [Finsupp.prod, Nat.support_factorization] at h3
      push_cast at h3
      exact h3
    rw [h1]
    unfold realTorsion
    have hdet : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [det_mul, det_transpose, hdet, Real.sqrt_mul_self_eq_abs, Nat.cast_natAbs, Int.cast_abs]
