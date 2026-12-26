import OMAStatements.S_mo_414254

namespace OMA.P_mo_414254
open OMA.S_mo_414254
open TensorProduct Polynomial

section general
variable (R' R A' A : Type) [CommRing R'] [CommRing R] [CommRing A'] [CommRing A]
  [Algebra R' R] [Algebra R' A'] [Algebra R A] [Algebra A' A] [Algebra R' A]
  [IsScalarTower R' R A] [IsScalarTower R' A' A] [Algebra.IsPushout R' R A' A]

theorem surj (hs : Function.Surjective (algebraMap R' R)) :
    Function.Surjective (algebraMap A' A) := by
  have hb := (Algebra.IsPushout.out (R := R') (S := R) (R' := A') (S' := A))
  intro a
  induction a using hb.inductionOn with
  | zero => exact ⟨0, map_zero _⟩
  | tmul m => exact ⟨m, rfl⟩
  | smul s n h =>
    obtain ⟨n, rfl⟩ := h
    obtain ⟨r, rfl⟩ := hs s
    refine ⟨r • n, ?_⟩
    rw [algebraMap_smul, Algebra.algebraMap_eq_smul_one, smul_assoc,
      ← Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

/-- Multiplication I tensor M -> M. -/
noncomputable def mulI (I : Ideal R') (M : Type) [AddCommGroup M] [Module R' M] :
    ↥I ⊗[R'] M →ₗ[R'] M :=
  (TensorProduct.lid R' M).toLinearMap ∘ₗ LinearMap.rTensor M (Submodule.subtype I)

theorem mulI_tmul (I : Ideal R') (M : Type) [AddCommGroup M] [Module R' M] (i : I) (m : M) :
    mulI R' I M (i ⊗ₜ m) = (i : R') • m := by
  simp [mulI]

/-- The differentials map as an R'-linear map. -/
noncomputable def mp : Ω[A'⁄R'] →ₗ[R'] Ω[A⁄R] :=
  (KaehlerDifferential.map R' R A' A).restrictScalars R'

theorem ker_mp (hs : Function.Surjective (algebraMap R' R)) (ω : Ω[A'⁄R']) :
    mp R' R A' A ω = 0 ↔ ∃ t, mulI R' (RingHom.ker (algebraMap R' R)) _ t = ω := by
  constructor
  · intro h
    have hb : IsBaseChange R (mp R' R A' A) := KaehlerDifferential.isBaseChange R' R A' A
    have h1 : (1 : R) ⊗ₜ[R'] ω = 0 := by
      apply hb.equiv.injective
      rw [IsBaseChange.equiv_tmul, h, map_zero, smul_zero]
    have ex : Function.Exact (Submodule.subtype (RingHom.ker (algebraMap R' R)))
        (Algebra.linearMap R' R) := by
      intro x
      simp [RingHom.mem_ker]
    have ex2 := rTensor_exact (Ω[A'⁄R']) ex hs
    have h2 : LinearMap.rTensor (Ω[A'⁄R']) (Algebra.linearMap R' R) ((1 : R') ⊗ₜ ω) = 0 := by
      simpa using h1
    obtain ⟨t, ht⟩ := (ex2 _).1 h2
    refine ⟨t, ?_⟩
    simp [mulI, ht]
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul i m =>
      rw [mulI_tmul, map_smul]
      have hi : algebraMap R' R i = 0 := i.2
      rw [← algebraMap_smul R (i : R'), hi, zero_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem part1 (hs : Function.Surjective (algebraMap R' R))
    (hI : RingHom.ker (algebraMap R' R) ^ 2 = ⊥) :
      Function.Surjective (KaehlerDifferential.map R' R A' A) ∧
      ∃ ψ : ↥(RingHom.ker (algebraMap R' R)) ⊗[R'] Ω[A⁄R] →ₗ[R'] Ω[A'⁄R'],
        (∀ i ω, ψ (i ⊗ₜ KaehlerDifferential.map R' R A' A ω) = (i : R') • ω) ∧
        (∀ ω, KaehlerDifferential.map R' R A' A ω = 0 ↔ ∃ t, ψ t = ω) ∧
        (Module.Flat R' A' → Algebra.FormallySmooth R' A' →
          Function.Injective ψ ∧ Subsingleton (Algebra.H1Cotangent R' A')) := by
  have sj : Function.Surjective (KaehlerDifferential.map R' R A' A) :=
    KaehlerDifferential.map_surjective_of_surjective R' R A' A (surj R' R A' A hs)
  have sj' : Function.Surjective (mp R' R A' A) := sj
  refine ⟨sj, ?_⟩
  set I := RingHom.ker (algebraMap R' R) with hIdef
  have inj : Function.Injective (LinearMap.lTensor I (mp R' R A' A)) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have ex : Function.Exact (mulI R' I (Ω[A'⁄R'])) (mp R' R A' A) := by
      intro ω
      rw [ker_mp R' R A' A hs]
      rfl
    obtain ⟨u, rfl⟩ := (lTensor_exact I ex sj' _).1 ht
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      have key : ∀ z : I ⊗[R'] (I ⊗[R'] Ω[A'⁄R']),
          LinearMap.lTensor I (mp R' R A' A) (LinearMap.lTensor I (mulI R' I _) z) = 0 := by
        intro z
        exact (lTensor_exact I ex sj' _).2 ⟨z, rfl⟩
      rw [map_add, hx (key x), hy (key y), add_zero]
    | tmul i v =>
      clear ht
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [tmul_add, map_add, hx, hy, add_zero]
      | tmul j m =>
        rw [LinearMap.lTensor_tmul, mulI_tmul, ← smul_tmul]
        have hz : (j : R') • i = 0 := by
          apply Subtype.ext
          have : (j : R') * (i : R') ∈ I ^ 2 := by
            rw [pow_two]; exact Ideal.mul_mem_mul j.2 i.2
          rw [hI] at this
          simpa using this
        rw [hz, zero_tmul]
  let e : I ⊗[R'] Ω[A'⁄R'] ≃ₗ[R'] I ⊗[R'] Ω[A⁄R] :=
    LinearEquiv.ofBijective (LinearMap.lTensor I (mp R' R A' A))
      ⟨inj, LinearMap.lTensor_surjective _ sj'⟩
  have he : ∀ t, e t = LinearMap.lTensor I (mp R' R A' A) t := fun t => rfl
  refine ⟨mulI R' I _ ∘ₗ e.symm.toLinearMap, ?_, ?_, ?_⟩
  · intro i ω
    have : i ⊗ₜ[R'] KaehlerDifferential.map R' R A' A ω = e (i ⊗ₜ ω) := by
      rw [he, LinearMap.lTensor_tmul]; rfl
    rw [this]
    simp [mulI_tmul]
  · intro ω
    refine (ker_mp R' R A' A hs ω).trans ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      exact ⟨e t, by simpa using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨e.symm t, by simpa using ht⟩
  · intro hf hsm
    have : Module.Projective A' (Ω[A'⁄R']) := hsm.projective_kaehlerDifferential
    have : Module.Flat A' (Ω[A'⁄R']) := inferInstance
    have : Module.Flat R' (Ω[A'⁄R']) := Module.Flat.trans R' A' _
    refine ⟨?_, hsm.subsingleton_h1Cotangent⟩
    have h1 : Function.Injective (mulI R' I (Ω[A'⁄R'])) :=
      (TensorProduct.lid R' _).injective.comp
        (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
    exact h1.comp e.symm.injective

end general

section example_
variable (k : Type) [Field k]

theorem eps_mul : eps k * eps k = 0 := DualNumber.eps_mul_eps (R := k)

theorem eps_ne : eps k ≠ 0 := by
  intro h
  have : TrivSqZeroExt.snd (DualNumber.eps : DualNumber k) = 0 := congrArg TrivSqZeroExt.snd h
  simp at this

instance : Nontrivial (Dual k) := ⟨⟨eps k, 0, eps_ne k⟩⟩

theorem half (h2 : (2 : k) ≠ 0) : ∃ u : Dual k, u * 2 = 1 := by
  have key : (TrivSqZeroExt.inl (2 : k)⁻¹ : DualNumber k) * 2 = 1 := by
    have : (2 : DualNumber k) = TrivSqZeroExt.inl (2 : k) := by
      rw [← one_add_one_eq_two, ← one_add_one_eq_two, TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_one]
    rw [this, ← TrivSqZeroExt.inl_mul, inv_mul_cancel₀ h2, TrivSqZeroExt.inl_one]
  exact ⟨_, key⟩

theorem monic (c : Dual k) : (X ^ 2 - C c : (Dual k)[X]).Monic :=
  monic_X_pow_sub_C c two_ne_zero

theorem natDeg (c : Dual k) : (X ^ 2 - C c : (Dual k)[X]).natDegree = 2 :=
  natDegree_X_pow_sub_C

theorem eps_smul_zero (h2 : (2 : k) ≠ 0) (ω : Ω[Defo k (eps k)⁄Dual k]) :
    eps k • ω = 0 := by
  set f : (Dual k)[X] := X ^ 2 - C (eps k) with hf
  let D := KaehlerDifferential.D (Dual k) (AdjoinRoot f)
  let x : AdjoinRoot f := AdjoinRoot.root f
  have hx : x ^ 2 = algebraMap (Dual k) (AdjoinRoot f) (eps k) := by
    have := AdjoinRoot.mk_self (f := f)
    rw [hf, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
    exact this
  have h1 : (2 : Dual k) • (x • D x) = 0 := by
    have h : D (x ^ 2) = 0 := by rw [hx]; exact D.map_algebraMap _
    rw [pow_two, D.leibniz] at h
    rw [two_smul]; exact h
  obtain ⟨u, hu⟩ := half k h2
  have h3 : x • D x = 0 := by
    have := congrArg (fun t => u • t) h1
    simpa only [smul_smul, hu, one_smul, smul_zero] using this
  have h4 : eps k • D x = 0 := by
    rw [← algebraMap_smul (AdjoinRoot f) (eps k), ← hx, pow_two, mul_smul,
      h3, smul_zero]
  have h5 : ∀ b, eps k • D b = 0 := by
    intro b
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [← AdjoinRoot.aeval_eq, D.map_aeval, smul_comm, h4, smul_zero]
  have hm : ω ∈ Submodule.span (AdjoinRoot f) (Set.range D) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hm using Submodule.span_induction with
  | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h5 b
  | zero => exact smul_zero _
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul a y _ hy => rw [smul_comm, hy, smul_zero]

/-- The Euler derivation x d/dx of R'[x]/(x^2). -/
noncomputable def eulerLin : Defo k 0 →ₗ[Dual k] Defo k 0 :=
  (AdjoinRoot.mkₐ (X ^ 2 - C 0 : (Dual k)[X])).toLinearMap ∘ₗ
    (LinearMap.mulLeft (Dual k) (X : (Dual k)[X])) ∘ₗ derivative ∘ₗ
    AdjoinRoot.modByMonicHom (monic k 0)

theorem eulerLin_mk (p : (Dual k)[X]) :
    eulerLin k (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (X * derivative p) := by
  have h1 : eulerLin k (AdjoinRoot.mk _ p) =
      AdjoinRoot.mk _ (X * derivative (p %ₘ (X ^ 2 - C 0 : (Dual k)[X]))) := by
    simp [eulerLin]
  rw [h1, AdjoinRoot.mk_eq_mk]
  have h2 := modByMonic_add_div p (X ^ 2 - C 0 : (Dual k)[X])
  set q := p /ₘ (X ^ 2 - C 0 : (Dual k)[X])
  set r := p %ₘ (X ^ 2 - C 0 : (Dual k)[X])
  refine ⟨-(2 * q + X * derivative q), ?_⟩
  rw [← h2]
  simp only [map_zero, sub_zero, derivative_add, derivative_mul, derivative_X_pow]
  norm_num
  rw [show (C (2 : Dual k)) = 2 from map_ofNat C 2]
  ring

noncomputable def euler : Derivation (Dual k) (Defo k 0) (Defo k 0) :=
  Derivation.mk' (eulerLin k) (by
    intro a b
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [← map_mul, eulerLin_mk, eulerLin_mk, eulerLin_mk, smul_eq_mul, smul_eq_mul, ← map_mul,
      ← map_mul, ← map_add]
    congr 1
    rw [derivative_mul]; ring)

theorem eps_smul_ne : ∃ ω : Ω[Defo k 0⁄Dual k], eps k • ω ≠ 0 := by
  refine ⟨KaehlerDifferential.D _ _ (AdjoinRoot.root _), fun h => ?_⟩
  have h1 := congrArg (euler k).liftKaehlerDifferential h
  rw [map_zero (euler k).liftKaehlerDifferential, LinearMap.map_smul_of_tower, Derivation.liftKaehlerDifferential_comp_D] at h1
  have h2 : euler k (AdjoinRoot.root _) = AdjoinRoot.mk _ X := by
    change eulerLin k (AdjoinRoot.mk _ X) = _
    rw [eulerLin_mk, derivative_X, mul_one]
  rw [h2, AdjoinRoot.smul_mk] at h1
  have hne : eps k • (X : (Dual k)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 1) h
    simp only [coeff_smul, coeff_X_one, coeff_zero, smul_eq_mul, mul_one] at this
    exact eps_ne k this
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic k 0) hne ?_ h1
  rw [natDeg]
  exact lt_of_le_of_lt (natDegree_smul_le _ _) (by rw [natDegree_X]; norm_num)

theorem part2 (h2 : (2 : k) ≠ 0) :
      epsIdeal k ^ 2 = ⊥ ∧
      (∀ c : Dual k,
        Module.Free (Dual k) (Defo k c) ∧ Module.Finite (Dual k) (Defo k c)) ∧
      Nonempty (((Dual k ⧸ epsIdeal k) ⊗[Dual k] Defo k 0) ≃ₐ[Dual k ⧸ epsIdeal k]
        ((Dual k ⧸ epsIdeal k) ⊗[Dual k] Defo k (eps k))) ∧
      IsEmpty (Ω[Defo k 0⁄Dual k] ≃ₗ[Dual k]
        Ω[Defo k (eps k)⁄Dual k]) := by
  refine ⟨?_, fun c => ⟨(monic k c).free_adjoinRoot, (monic k c).finite_adjoinRoot⟩, ?_, ⟨?_⟩⟩
  · rw [epsIdeal, Ideal.span_singleton_pow, pow_two, eps_mul, Ideal.span_singleton_eq_bot]
  · have hz : (1 : Dual k ⧸ epsIdeal k) ⊗ₜ[Dual k] eps k = 0 := by
      have h0 : eps k • (1 : Dual k ⧸ epsIdeal k) = 0 := by
        rw [Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      have h1 : eps k = eps k • 1 := by simp
      rw [h1, ← smul_tmul, h0, zero_tmul]
    exact ⟨(AdjoinRoot.tensorAlgEquiv (T := Dual k ⧸ epsIdeal k) (R := Dual k) _
        (X ^ 2) (by simp [Polynomial.map_sub])).trans
      (AdjoinRoot.tensorAlgEquiv (T := Dual k ⧸ epsIdeal k) (R := Dual k) _
        (X ^ 2) (by simp [Polynomial.map_sub, hz])).symm⟩
  · intro e
    obtain ⟨ω, hω⟩ := eps_smul_ne k
    apply hω
    apply e.injective
    rw [map_smul, map_zero e]
    exact eps_smul_zero k h2 _

end example_

end OMA.P_mo_414254

theorem OMA.solution : type_of% @OMA.S_mo_414254.main := by
  refine ⟨?_, ?_⟩
  · intro R' R A' A _ _ _ _ _ _ _ _ _ _ _ _ hs hI
    exact OMA.P_mo_414254.part1 R' R A' A hs hI
  · intro k _ h2
    exact OMA.P_mo_414254.part2 k h2
