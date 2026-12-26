-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2212_09890_R1

/-!
Complete proof of hypothesis `H1` of reduction `R1` for arxiv-2212.09890:
Stanley's Weak Lefschetz Theorem (1980) for all `d ≥ 2` and all linear-power
artinian complete intersections `I = Ideal.span (Set.range (fun i => L i ^ d))`
in four variables over an algebraically closed field `k` of characteristic zero.

Proof outline (completely self-contained):
1. Linear change of variables to the monomial ideal `I0 = ⟨X 0 ^ d, ..., X 3 ^ d⟩`:
   using `det_coeff_matrix_ne_zero` from `R1`, the `4 x 4` coefficient matrix `M`
   of `L` is invertible, yielding a graded `k`-algebra automorphism `Φ` of
   `MvPolynomial (Fin 4) k` mapping `X i ↦ L i` and `I0` onto `I`. Thus
   `HasWLP I0 → HasWLP I` by transporting `ℓ0 = X 0 + X 1 + X 2 + X 3` to `Φ ℓ0`.
2. Concrete graded monomial basis for `R ⧸ I0`:
   each graded piece `piece I0 t` is explicitly isomorphic as a `k`-vector space
   to `Bt d t → k`, where `Bt d t = { a : Fin 4 → Fin d // ∑ i, (a i : ℕ) = t }`,
   intertwining multiplication by `ℓ0` with the explicit map `mulOp k d t`.
3. Positive-definite `sl2` adjoint proof over `ℚ`:
   on `B d → ℚ`, define raising `Xop`, lowering `Yop`, and weight `Hop` operators,
   and the strictly positive diagonal inner product `ip` with weights
   `w a = ∏ i, (a i)! / (d - 1 - a i)!`.
   Verify the exact commutator `Xop (Yop v) - Yop (Xop v) = Hop v` and adjoint
   identity `ip (Xop u) v = ip u (Yop v)`.
   This yields injectivity of `mulOp ℚ d t` for `t < 2 * (d - 1)` (giving a left
   inverse `L_Q` via bijectivity of `Yop_t ∘ mulOp ℚ d t`) and injectivity of
   `Yop_t` for `t ≥ 2 * (d - 1)` (giving a right inverse `R_Q` of `mulOp ℚ d t`
   via bijectivity of `mulOp ℚ d t ∘ Yop_t`).
4. Base change from `ℚ` to `k` (`CharZero k`):
   mapping matrix entries via `Rat.castHom k : ℚ →+* k` is functorial and sends
   `mulOp ℚ d t` to `mulOp k d t`, immediately transferring the left inverse
   (for `t < 2 * (d - 1)`) and right inverse (for `t ≥ 2 * (d - 1)`) to `k`,
   yielding full rank of `mulOp k d t` for every `t : ℕ`.
-/

namespace OMA.Proof_arxiv_2212_09890_R1_H1

open MvPolynomial

/-! ### Part 1: Graded linear change of variables -/

private lemma aeval_mem_homogeneousSubmodule {k : Type} [Field k]
    (f : Fin 4 → MvPolynomial (Fin 4) k)
    (hf : ∀ i, f i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1)
    (t : ℕ) {p : MvPolynomial (Fin 4) k}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t) :
    MvPolynomial.aeval f p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hdeg := (MvPolynomial.mem_homogeneousSubmodule t p).mp hp hne
  have hsum : ∑ i : Fin 4, m i = t := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  rw [MvPolynomial.aeval_monomial, MvPolynomial.mem_homogeneousSubmodule]
  have hprod_eq : (m.prod fun i e => f i ^ e) = ∏ i : Fin 4, f i ^ m i := by
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (f i))]
  rw [hprod_eq]
  have hprod_hom : (∏ i : Fin 4, f i ^ m i).IsHomogeneous (∑ i : Fin 4, m i) := by
    have hgen : ∀ s : Finset (Fin 4),
        (∏ i ∈ s, f i ^ m i).IsHomogeneous (∑ i ∈ s, m i) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [MvPolynomial.isHomogeneous_one]
      · intro a s ha ih
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hfa : (f a ^ m a).IsHomogeneous (m a) := by
          have h1 : (f a).IsHomogeneous 1 :=
            (MvPolynomial.mem_homogeneousSubmodule 1 (f a)).mp (hf a)
          simpa [one_mul] using h1.pow (m a)
        exact hfa.mul ih
    exact hgen Finset.univ
  rw [hsum] at hprod_hom
  have hC : (algebraMap k (MvPolynomial (Fin 4) k) (p.coeff m)).IsHomogeneous 0 := by
    simpa using MvPolynomial.isHomogeneous_C (Fin 4) (p.coeff m)
  simpa [zero_add] using hC.mul hprod_hom

private noncomputable def monoIdeal (k : Type) [Field k] (d : ℕ) : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.X i ^ d)

private lemma hasWLP_of_graded_algEquiv {k : Type} [Field k]
    (I0 I : Ideal (MvPolynomial (Fin 4) k))
    (φ ψ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k)
    (hψφ : ψ.comp φ = AlgHom.id k (MvPolynomial (Fin 4) k))
    (hφψ : φ.comp ψ = AlgHom.id k (MvPolynomial (Fin 4) k))
    (hφ_hom : ∀ t p, p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t →
      φ p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t)
    (hψ_hom : ∀ t p, p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t →
      ψ p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t)
    (hφ_I0 : ∀ p ∈ I0, φ p ∈ I)
    (hψ_I : ∀ p ∈ I, ψ p ∈ I0)
    (hmono : OMA.S_arxiv_2212_09890.HasWLP I0) :
    OMA.S_arxiv_2212_09890.HasWLP I := by
  let fbar : (MvPolynomial (Fin 4) k ⧸ I0) →ₐ[k] (MvPolynomial (Fin 4) k ⧸ I) :=
    Ideal.Quotient.liftₐ I0 ((Ideal.Quotient.mkₐ k I).comp φ) fun p hp => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hφ_I0 p hp)
  let gbar : (MvPolynomial (Fin 4) k ⧸ I) →ₐ[k] (MvPolynomial (Fin 4) k ⧸ I0) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k I0).comp ψ) fun p hp => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hψ_I p hp)
  have hfg : ∀ x, fbar (gbar x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (φ (ψ p)) = Ideal.Quotient.mk I p
    have hp : φ (ψ p) = p := AlgHom.congr_fun hφψ p
    rw [hp]
  have hgf : ∀ x, gbar (fbar x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I0 (ψ (φ p)) = Ideal.Quotient.mk I0 p
    have hp : ψ (φ p) = p := AlgHom.congr_fun hψφ p
    rw [hp]
  let e : (MvPolynomial (Fin 4) k ⧸ I0) ≃ₗ[k] (MvPolynomial (Fin 4) k ⧸ I) :=
    LinearEquiv.ofLinearMap fbar.toLinearMap gbar.toLinearMap
      (LinearMap.ext hfg) (LinearMap.ext hgf)
  have hpiece_map : ∀ t : ℕ,
      (OMA.S_arxiv_2212_09890.piece I0 t).map e.toLinearMap =
        OMA.S_arxiv_2212_09890.piece I t := by
    intro t
    ext y
    constructor
    · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨φ p, hφ_hom t p hp, ?_⟩
      rfl
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Ideal.Quotient.mk I0 (ψ q), ⟨ψ q, hψ_hom t q hq, rfl⟩, ?_⟩
      change Ideal.Quotient.mk I (φ (ψ q)) = Ideal.Quotient.mk I q
      have hqp : φ (ψ q) = q := AlgHom.congr_fun hφψ q
      rw [hqp]
  rcases hmono with ⟨ℓ0, hℓ0, hWLP0⟩
  refine ⟨φ ℓ0, hφ_hom 1 ℓ0 hℓ0, ?_⟩
  intro t
  have hcomm : e.toLinearMap ∘ₗ LinearMap.mulLeft k (Ideal.Quotient.mk I0 ℓ0) =
      LinearMap.mulLeft k (Ideal.Quotient.mk I (φ ℓ0)) ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro x
    change fbar (Ideal.Quotient.mk I0 ℓ0 * x) = Ideal.Quotient.mk I (φ ℓ0) * fbar x
    rw [map_mul]
    rfl
  have hmap_mul :
      ((OMA.S_arxiv_2212_09890.piece I0 t).map
        (LinearMap.mulLeft k (Ideal.Quotient.mk I0 ℓ0))).map e.toLinearMap =
      (OMA.S_arxiv_2212_09890.piece I t).map
        (LinearMap.mulLeft k (Ideal.Quotient.mk I (φ ℓ0))) := by
    rw [← Submodule.map_comp, hcomm, Submodule.map_comp, hpiece_map t]
  have hfr_mul :
      Module.finrank k ((OMA.S_arxiv_2212_09890.piece I t).map
        (LinearMap.mulLeft k (Ideal.Quotient.mk I (φ ℓ0)))) =
      Module.finrank k ((OMA.S_arxiv_2212_09890.piece I0 t).map
        (LinearMap.mulLeft k (Ideal.Quotient.mk I0 ℓ0))) := by
    rw [← hmap_mul]
    exact (e.submoduleMap _).finrank_eq.symm
  have hfr_t :
      Module.finrank k (OMA.S_arxiv_2212_09890.piece I t) =
      Module.finrank k (OMA.S_arxiv_2212_09890.piece I0 t) := by
    rw [← hpiece_map t]
    exact (e.submoduleMap _).finrank_eq.symm
  have hfr_t1 :
      Module.finrank k (OMA.S_arxiv_2212_09890.piece I (t + 1)) =
      Module.finrank k (OMA.S_arxiv_2212_09890.piece I0 (t + 1)) := by
    rw [← hpiece_map (t + 1)]
    exact (e.submoduleMap _).finrank_eq.symm
  rw [hfr_mul, hfr_t, hfr_t1]
  exact hWLP0 t

private lemma hasWLP_of_linear_power_of_mono {k : Type} [Field k] {d : ℕ} (hd : 1 ≤ d)
    (L : Fin 4 → MvPolynomial (Fin 4) k)
    (hL : ∀ i, L i ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1)
    (hfin : FiniteDimensional k
      (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range fun i => L i ^ d)))
    (hmono : OMA.S_arxiv_2212_09890.HasWLP (monoIdeal k d)) :
    OMA.S_arxiv_2212_09890.HasWLP (Ideal.span (Set.range fun i => L i ^ d)) := by
  let I : Ideal (MvPolynomial (Fin 4) k) := Ideal.span (Set.range fun i => L i ^ d)
  let M : Matrix (Fin 4) (Fin 4) k :=
    Matrix.of fun i j => (L i).coeff (Finsupp.single j 1)
  have hdet : M.det ≠ 0 :=
    OMA.R_arxiv_2212_09890_R1.det_coeff_matrix_ne_zero hd L hL hfin
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let N : Matrix (Fin 4) (Fin 4) k := M⁻¹
  have hNM : N * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hunit
  let g : Fin 4 → MvPolynomial (Fin 4) k :=
    fun j => ∑ l : Fin 4, MvPolynomial.C (N j l) * MvPolynomial.X l
  have hg : ∀ j, g j ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1 := by
    intro j
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X k l)
  let φ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k := MvPolynomial.aeval L
  let ψ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k := MvPolynomial.aeval g
  have hψφ : ψ.comp φ = AlgHom.id k (MvPolynomial (Fin 4) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X]
    conv_lhs => rw [OMA.R_arxiv_2212_09890_R1.linear_form_eq_sum (hL i)]
    rw [map_sum]
    have hstep : ∀ j : Fin 4,
        ψ (MvPolynomial.C ((L i).coeff (Finsupp.single j 1)) * MvPolynomial.X j) =
          ∑ l : Fin 4, MvPolynomial.C (M i j * N j l) * MvPolynomial.X l := by
      intro j
      simp only [ψ, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, g,
        Finset.mul_sum, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← map_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hmul : ∀ l : Fin 4,
        ∑ j : Fin 4, MvPolynomial.C (M i j * N j l) * MvPolynomial.X l =
          MvPolynomial.C ((M * N) i l) * MvPolynomial.X l := by
      intro l
      rw [← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hmul, hMN]
    simp [Matrix.one_apply]
  have hφψ : φ.comp ψ = AlgHom.id k (MvPolynomial (Fin 4) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, MvPolynomial.aeval_X, g, map_sum]
    have hstep : ∀ l : Fin 4,
        φ (MvPolynomial.C (N j l) * MvPolynomial.X l) =
          ∑ m : Fin 4, MvPolynomial.C (N j l * M l m) * MvPolynomial.X m := by
      intro l
      simp only [φ, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      conv_lhs => rw [OMA.R_arxiv_2212_09890_R1.linear_form_eq_sum (hL l)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [M, Matrix.of_apply, ← mul_assoc, ← map_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hmul : ∀ m : Fin 4,
        ∑ l : Fin 4, MvPolynomial.C (N j l * M l m) * MvPolynomial.X m =
          MvPolynomial.C ((N * M) j m) * MvPolynomial.X m := by
      intro m
      rw [← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hmul, hNM]
    simp [Matrix.one_apply]
  have hφ_I0 : ∀ p ∈ monoIdeal k d, φ p ∈ I := by
    intro p hp
    have hle : monoIdeal k d ≤ Ideal.comap φ.toRingHom I := by
      rw [monoIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, φ, MvPolynomial.aeval_X]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact hle hp
  have hψ_I : ∀ p ∈ I, ψ p ∈ monoIdeal k d := by
    intro p hp
    have hle : I ≤ Ideal.comap ψ.toRingHom (monoIdeal k d) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow]
      have hψLi : ψ (L i) = MvPolynomial.X i := by
        have := AlgHom.congr_fun hψφ (MvPolynomial.X i)
        simpa [φ] using this
      rw [hψLi]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact hle hp
  exact hasWLP_of_graded_algEquiv (monoIdeal k d) I φ ψ hψφ hφψ
    (fun t _ hp => aeval_mem_homogeneousSubmodule L hL t hp)
    (fun t _ hp => aeval_mem_homogeneousSubmodule g hg t hp)
    hφ_I0 hψ_I hmono

/-! ### Part 2: Monomial basis for `R ⧸ I0` and explicit multiplication operator -/

private abbrev B (d : ℕ) := Fin 4 → Fin d

private def degB {d : ℕ} (a : B d) : ℕ :=
  ∑ i : Fin 4, (a i : ℕ)

private abbrev Bt (d t : ℕ) := { a : B d // degB a = t }

private noncomputable def expOf {d : ℕ} (a : B d) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)

private lemma expOf_apply {d : ℕ} (a : B d) (i : Fin 4) :
    expOf a i = (a i : ℕ) := rfl

private lemma expOf_injective {d : ℕ} : Function.Injective (@expOf d) := by
  intro a b h
  funext i
  exact Fin.ext (by simpa [expOf_apply] using DFunLike.congr_fun h i)

private lemma degree_expOf {d : ℕ} (a : B d) : (expOf a).degree = degB a := by
  rw [Finsupp.degree_apply]
  change (expOf a).sum (fun _ e => e) = degB a
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private def incAt {d : ℕ} (a : B d) (i : Fin 4) (h : (a i : ℕ) + 1 < d) : B d :=
  Function.update a i ⟨(a i : ℕ) + 1, h⟩

private def decAt {d : ℕ} (a : B d) (i : Fin 4) (h : 0 < (a i : ℕ)) : B d :=
  Function.update a i ⟨(a i : ℕ) - 1, by omega⟩

private lemma incAt_apply_same {d : ℕ} (a : B d) (i : Fin 4) (h : (a i : ℕ) + 1 < d) :
    ((incAt a i h) i : ℕ) = (a i : ℕ) + 1 := by
  simp [incAt]

private lemma incAt_apply_ne {d : ℕ} (a : B d) (i j : Fin 4) (h : (a i : ℕ) + 1 < d)
    (hij : j ≠ i) : (incAt a i h) j = a j := by
  simp [incAt, hij]

private lemma decAt_apply_same {d : ℕ} (a : B d) (i : Fin 4) (h : 0 < (a i : ℕ)) :
    ((decAt a i h) i : ℕ) = (a i : ℕ) - 1 := by
  simp [decAt]

private lemma decAt_apply_ne {d : ℕ} (a : B d) (i j : Fin 4) (h : 0 < (a i : ℕ))
    (hij : j ≠ i) : (decAt a i h) j = a j := by
  simp [decAt, hij]

private lemma decAt_incAt {d : ℕ} (a : B d) (i : Fin 4) (h : (a i : ℕ) + 1 < d)
    (h' : 0 < ((incAt a i h) i : ℕ)) : decAt (incAt a i h) i h' = a := by
  funext j
  by_cases hj : j = i
  · subst hj
    apply Fin.ext
    simp [decAt, incAt]
  · simp [decAt, incAt, hj]

private lemma incAt_decAt {d : ℕ} (a : B d) (i : Fin 4) (h : 0 < (a i : ℕ))
    (h' : ((decAt a i h) i : ℕ) + 1 < d) : incAt (decAt a i h) i h' = a := by
  funext j
  by_cases hj : j = i
  · subst hj
    apply Fin.ext
    simp only [incAt, decAt, Function.update_self]
    omega
  · simp [incAt, decAt, hj]

private lemma incAt_decAt_comm {d : ℕ} (a : B d) (i j : Fin 4) (hij : i ≠ j)
    (hi : 0 < (a i : ℕ)) (hj : (a j : ℕ) + 1 < d)
    (hj' : ((decAt a i hi) j : ℕ) + 1 < d) (hi' : 0 < ((incAt a j hj) i : ℕ)) :
    incAt (decAt a i hi) j hj' = decAt (incAt a j hj) i hi' := by
  funext l
  by_cases hli : l = i
  · subst hli
    apply Fin.ext
    simp [incAt, decAt, hij]
  · by_cases hlj : l = j
    · subst hlj
      apply Fin.ext
      simp [incAt, decAt, Ne.symm hij]
    · simp [incAt, decAt, hli, hlj]

private lemma degB_incAt {d : ℕ} (a : B d) (i : Fin 4) (h : (a i : ℕ) + 1 < d) :
    degB (incAt a i h) = degB a + 1 := by
  unfold degB
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have heq : ∑ j ∈ Finset.univ.erase i, ((incAt a i h) j : ℕ) =
      ∑ j ∈ Finset.univ.erase i, (a j : ℕ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [incAt_apply_ne _ _ _ _ (Finset.ne_of_mem_erase hj)]
  rw [heq, incAt_apply_same]
  omega

private lemma degB_decAt {d : ℕ} (a : B d) (i : Fin 4) (h : 0 < (a i : ℕ)) :
    degB (decAt a i h) + 1 = degB a := by
  have h1 : ((decAt a i h) i : ℕ) + 1 < d := by
    rw [decAt_apply_same]
    have := (a i).isLt
    omega
  have h2 := degB_incAt (decAt a i h) i h1
  rw [incAt_decAt] at h2
  exact h2.symm

private lemma expOf_decAt {d : ℕ} (a : B d) (i : Fin 4) (h : 0 < (a i : ℕ)) :
    expOf (decAt a i h) = expOf a - Finsupp.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [expOf_apply, decAt_apply_same]
  · simp [expOf_apply, decAt_apply_ne _ _ _ _ hj, Finsupp.single_eq_of_ne hj]

private lemma coeff_monoIdeal_eq_zero {k : Type} [Field k] {d : ℕ}
    {p : MvPolynomial (Fin 4) k} (hp : p ∈ monoIdeal k d)
    (m : Fin 4 →₀ ℕ) (hm : ∀ i : Fin 4, m i < d) :
    p.coeff m = 0 := by
  let J : Ideal (MvPolynomial (Fin 4) k) :=
    { carrier := { q | ∀ n : Fin 4 →₀ ℕ, (∀ i : Fin 4, n i < d) → q.coeff n = 0 }
      add_mem' := fun ha hb n hn => by rw [MvPolynomial.coeff_add, ha n hn, hb n hn, add_zero]
      zero_mem' := fun n _ => MvPolynomial.coeff_zero n
      smul_mem' := fun r q hq n hn => by
        change (r * q).coeff n = 0
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hadd : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hlt : ∀ i : Fin 4, x.2 i < d := by
          intro i
          have hle : x.2 i ≤ n i := by
            rw [← hadd, Finsupp.add_apply]
            omega
          exact lt_of_le_of_lt hle (hn i)
        rw [hq x.2 hlt, mul_zero] }
  have hle : monoIdeal k d ≤ J := by
    rw [monoIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩ n hn
    change (MvPolynomial.X i ^ d).coeff n = 0
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hni : n i = d := by
        rw [← h, Finsupp.single_eq_same]
      have := hn i
      omega
    · rfl
  exact hle hp m hm

private lemma coeff_X_mul_eq {k : Type} [Field k] (i : Fin 4) (p : MvPolynomial (Fin 4) k)
    (m : Fin 4 →₀ ℕ) :
    (MvPolynomial.X i * p).coeff m =
      if 0 < m i then p.coeff (m - Finsupp.single i 1) else 0 := by
  split_ifs with hm
  · have hsplit : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]
    conv_lhs => rw [hsplit]
    exact MvPolynomial.coeff_X_mul (m - Finsupp.single i 1) i p
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_X]
    split_ifs with h1
    · exfalso
      have hadd : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have := DFunLike.congr_fun hadd i
      rw [Finsupp.add_apply, ← h1, Finsupp.single_eq_same] at this
      omega
    · rw [zero_mul]

private def mulOp (R : Type) [CommSemiring R] (d t : ℕ) :
    (Bt d t → R) →ₗ[R] (Bt d (t + 1) → R) where
  toFun v b :=
    ∑ i : Fin 4,
      if h : 0 < (b.1 i : ℕ) then
        v ⟨decAt b.1 i h, by have := degB_decAt b.1 i h; have := b.2; omega⟩
      else 0
  map_add' u v := by
    funext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_smul' c v := by
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

private noncomputable def pieceToVec (k : Type) [Field k] (d t : ℕ) :
    OMA.S_arxiv_2212_09890.piece (monoIdeal k d) t →ₗ[k] (Bt d t → k) :=
  let toAll : MvPolynomial (Fin 4) k →ₗ[k] (Bt d t → k) :=
    { toFun := fun p a => p.coeff (expOf a.1)
      map_add' := fun p q => by funext a; exact MvPolynomial.coeff_add _ _ _
      map_smul' := fun c p => by funext a; simp [MvPolynomial.coeff_smul] }
  let toAllQ : (MvPolynomial (Fin 4) k ⧸ monoIdeal k d) →ₗ[k] (Bt d t → k) :=
    Submodule.liftQ ((monoIdeal k d).restrictScalars k) toAll fun p hp => by
      rw [LinearMap.mem_ker]
      funext a
      exact coeff_monoIdeal_eq_zero hp (expOf a.1) (fun i => (a.1 i).isLt)
  toAllQ.comp (OMA.S_arxiv_2212_09890.piece (monoIdeal k d) t).subtype

private noncomputable def vecToPiece (k : Type) [Field k] (d t : ℕ) :
    (Bt d t → k) →ₗ[k] OMA.S_arxiv_2212_09890.piece (monoIdeal k d) t where
  toFun c :=
    ⟨Ideal.Quotient.mk (monoIdeal k d)
      (∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (c a)), by
      refine ⟨∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (c a), ?_, rfl⟩
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [MvPolynomial.mem_homogeneousSubmodule]
      apply MvPolynomial.isHomogeneous_monomial
      rw [degree_expOf, a.2]⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r u := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (r * u a)) =
        r • ∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (u a) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul]
    rw [hsum]
    change (Ideal.Quotient.mkₐ k (monoIdeal k d)) _ = _
    rw [map_smul]
    rfl

private noncomputable def pieceEquiv (k : Type) [Field k] (d t : ℕ) :
    OMA.S_arxiv_2212_09890.piece (monoIdeal k d) t ≃ₗ[k] (Bt d t → k) :=
  LinearEquiv.ofLinearMap (pieceToVec k d t) (vecToPiece k d t)
    (by
      apply LinearMap.ext
      intro c
      funext b
      change (∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (c a)).coeff (expOf b.1) = c b
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      have hinj : ∀ a : Bt d t, expOf a.1 = expOf b.1 ↔ a = b := fun a =>
        ⟨fun h => Subtype.ext (expOf_injective h), fun h => by rw [h]⟩
      simp_rw [hinj]
      simp)
    (by
      apply LinearMap.ext
      rintro ⟨q, ⟨p, hp, rfl⟩⟩
      apply Subtype.ext
      change Ideal.Quotient.mk (monoIdeal k d)
        (∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (p.coeff (expOf a.1))) =
        Ideal.Quotient.mk (monoIdeal k d) p
      rw [Ideal.Quotient.eq]
      let r : MvPolynomial (Fin 4) k :=
        (∑ a : Bt d t, MvPolynomial.monomial (expOf a.1) (p.coeff (expOf a.1))) - p
      change r ∈ monoIdeal k d
      have hr_hom : r ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k t := by
        refine Submodule.sub_mem _ ?_ hp
        refine Submodule.sum_mem _ fun a _ => ?_
        rw [MvPolynomial.mem_homogeneousSubmodule]
        apply MvPolynomial.isHomogeneous_monomial
        rw [degree_expOf, a.2]
      rw [r.as_sum]
      refine Submodule.sum_mem (monoIdeal k d) fun m hm => ?_
      have hne : r.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hdeg := (MvPolynomial.mem_homogeneousSubmodule t r).mp hr_hom hne
      have hsum : ∑ i : Fin 4, m i = t := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
      have hbig : ∃ j : Fin 4, d ≤ m j := by
        by_contra hall
        push Not at hall
        let a0 : B d := fun i => ⟨m i, hall i⟩
        have ha0_deg : degB a0 = t := hsum
        have hm_eq : m = expOf a0 := by
          ext i
          rfl
        apply hne
        simp only [r, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, hm_eq]
        simp_rw [MvPolynomial.coeff_monomial]
        have hinj : ∀ a : Bt d t, expOf a.1 = expOf a0 ↔ a = ⟨a0, ha0_deg⟩ := fun a =>
          ⟨fun h => Subtype.ext (expOf_injective h), fun h => by rw [h]⟩
        simp_rw [hinj]
        simp
      rcases hbig with ⟨j, hj⟩
      have hsplit : m = (m - Finsupp.single j d) + Finsupp.single j d := by
        ext i
        by_cases hi : i = j
        · subst hi
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi]
      have hmon : MvPolynomial.monomial m (r.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single j d) (r.coeff m) * MvPolynomial.X j ^ d := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one, ← hsplit]
      rw [hmon]
      exact Ideal.mul_mem_left (monoIdeal k d) _ (Ideal.subset_span ⟨j, rfl⟩))

private noncomputable def ell0 (k : Type) [Field k] : MvPolynomial (Fin 4) k :=
  ∑ i : Fin 4, MvPolynomial.X i

private lemma ell0_mem (k : Type) [Field k] :
    ell0 k ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k 1 := by
  refine Submodule.sum_mem _ fun i _ => ?_
  exact MvPolynomial.isHomogeneous_X k i

private noncomputable def pieceMul (k : Type) [Field k] (d t : ℕ) :
    OMA.S_arxiv_2212_09890.piece (monoIdeal k d) t →ₗ[k]
      OMA.S_arxiv_2212_09890.piece (monoIdeal k d) (t + 1) where
  toFun x :=
    ⟨Ideal.Quotient.mk (monoIdeal k d) (ell0 k) * x.1, by
      rcases x.2 with ⟨p, hp, hx⟩
      refine ⟨ell0 k * p, ?_, ?_⟩
      · have hp' : p.IsHomogeneous t :=
          (MvPolynomial.mem_homogeneousSubmodule t p).mp hp
        have h1 : (ell0 k).IsHomogeneous 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 (ell0 k)).mp (ell0_mem k)
        exact (MvPolynomial.mem_homogeneousSubmodule (t + 1) (ell0 k * p)).mpr
          (by simpa [add_comm] using h1.mul hp')
      · change Ideal.Quotient.mk (monoIdeal k d) (ell0 k * p) = _
        have hx' : Ideal.Quotient.mk (monoIdeal k d) p = x.1 := hx
        rw [map_mul, hx']⟩
  map_add' x y := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' c x := by
    apply Subtype.ext
    simp [mul_smul_comm]

private lemma pieceEquiv_comp_pieceMul (k : Type) [Field k] (d t : ℕ) :
    (pieceEquiv k d (t + 1)).toLinearMap ∘ₗ pieceMul k d t =
      mulOp k d t ∘ₗ (pieceEquiv k d t).toLinearMap := by
  apply LinearMap.ext
  rintro ⟨q, ⟨p, hp, rfl⟩⟩
  funext b
  change (ell0 k * p).coeff (expOf b.1) =
    ∑ i : Fin 4,
      if h : 0 < (b.1 i : ℕ) then
        p.coeff (expOf (decAt b.1 i h))
      else 0
  rw [ell0, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul_eq, expOf_apply]
  split_ifs with h
  · rw [expOf_decAt b.1 i h]
  · rfl

/-! ### Part 3: Positive-definite `sl2` adjoint proof over `ℚ` -/

private def Xop (d : ℕ) : (B d → ℚ) →ₗ[ℚ] (B d → ℚ) where
  toFun v b :=
    ∑ i : Fin 4, if h : 0 < (b i : ℕ) then v (decAt b i h) else 0
  map_add' u v := by
    funext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_smul' c v := by
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

private def Yop (d : ℕ) : (B d → ℚ) →ₗ[ℚ] (B d → ℚ) where
  toFun v b :=
    ∑ i : Fin 4,
      if h : (b i : ℕ) + 1 < d then
        (((b i : ℕ) + 1 : ℚ) * ((d : ℚ) - ((b i : ℕ) + 1 : ℚ))) * v (incAt b i h)
      else 0
  map_add' u v := by
    funext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c v := by
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

private def Hop (d : ℕ) : (B d → ℚ) →ₗ[ℚ] (B d → ℚ) where
  toFun v b := (2 * (degB b : ℚ) - 4 * ((d : ℚ) - 1)) * v b
  map_add' u v := by funext b; simp [mul_add]
  map_smul' c v := by funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma commutator_XY (d : ℕ) (v : B d → ℚ) :
    Xop d (Yop d v) - Yop d (Xop d v) = Hop d v := by
  funext a
  simp only [Pi.sub_apply, Xop, Yop, Hop, LinearMap.coe_mk, AddHom.coe_mk]
  have hXY :
      (∑ i : Fin 4,
        if hi : 0 < (a i : ℕ) then
          ∑ j : Fin 4,
            if hj : ((decAt a i hi) j : ℕ) + 1 < d then
              ((((decAt a i hi) j : ℕ) + 1 : ℚ) *
                ((d : ℚ) - (((decAt a i hi) j : ℕ) + 1 : ℚ))) *
                v (incAt (decAt a i hi) j hj)
            else 0
        else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if hi : 0 < (a i : ℕ) then
          if hj : ((decAt a i hi) j : ℕ) + 1 < d then
            ((((decAt a i hi) j : ℕ) + 1 : ℚ) *
              ((d : ℚ) - (((decAt a i hi) j : ℕ) + 1 : ℚ))) *
              v (incAt (decAt a i hi) j hj)
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hYX :
      (∑ j : Fin 4,
        if hj : (a j : ℕ) + 1 < d then
          (((a j : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a j : ℕ) + 1 : ℚ))) *
            ∑ i : Fin 4,
              if hi : 0 < ((incAt a j hj) i : ℕ) then
                v (decAt (incAt a j hj) i hi)
              else 0
        else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if hj : (a j : ℕ) + 1 < d then
          if hi : 0 < ((incAt a j hj) i : ℕ) then
            (((a j : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a j : ℕ) + 1 : ℚ))) *
              v (decAt (incAt a j hj) i hi)
          else 0
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp
  rw [hXY, hYX, ← Finset.sum_sub_distrib]
  have hrow : ∀ i : Fin 4,
      (∑ j : Fin 4,
        (if hi : 0 < (a i : ℕ) then
          if hj : ((decAt a i hi) j : ℕ) + 1 < d then
            ((((decAt a i hi) j : ℕ) + 1 : ℚ) *
              ((d : ℚ) - (((decAt a i hi) j : ℕ) + 1 : ℚ))) *
              v (incAt (decAt a i hi) j hj)
          else 0
        else 0)) -
      (∑ j : Fin 4,
        (if hj : (a j : ℕ) + 1 < d then
          if hi : 0 < ((incAt a j hj) i : ℕ) then
            (((a j : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a j : ℕ) + 1 : ℚ))) *
              v (decAt (incAt a j hj) i hi)
          else 0
        else 0)) =
      (2 * ((a i : ℕ) : ℚ) - ((d : ℚ) - 1)) * v a := by
    intro i
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · have h1 :
          (if hi : 0 < (a i : ℕ) then
            if hj : ((decAt a i hi) i : ℕ) + 1 < d then
              ((((decAt a i hi) i : ℕ) + 1 : ℚ) *
                ((d : ℚ) - (((decAt a i hi) i : ℕ) + 1 : ℚ))) *
                v (incAt (decAt a i hi) i hj)
            else 0
          else 0) = (((a i : ℕ) : ℚ) * ((d : ℚ) - ((a i : ℕ) : ℚ))) * v a := by
        split_ifs with hi hj
        · have hdec : ((decAt a i hi) i : ℕ) + 1 = (a i : ℕ) := by
            rw [decAt_apply_same]; omega
          rw [incAt_decAt]
          have hcast : (((decAt a i hi) i : ℕ) : ℚ) + 1 = ((a i : ℕ) : ℚ) := by
            exact_mod_cast hdec
          rw [hcast]
        · exfalso
          apply hj
          rw [decAt_apply_same]
          have := (a i).isLt
          omega
        · have hzero : (a i : ℕ) = 0 := by omega
          simp [hzero]
      have h2 :
          (if hj : (a i : ℕ) + 1 < d then
            if hi : 0 < ((incAt a i hj) i : ℕ) then
              (((a i : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a i : ℕ) + 1 : ℚ))) *
                v (decAt (incAt a i hj) i hi)
            else 0
          else 0) =
          ((((a i : ℕ) : ℚ) + 1) * ((d : ℚ) - (((a i : ℕ) : ℚ) + 1))) * v a := by
        split_ifs with hj hi
        · rw [decAt_incAt]
        · exfalso
          apply hi
          rw [incAt_apply_same]
          omega
        · have hmax : (a i : ℕ) + 1 = d := by
            have := (a i).isLt
            omega
          have hcast : ((a i : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast hmax
          rw [hcast, sub_self, mul_zero, zero_mul]
      rw [h1, h2]
      ring
    · intro j _ hji
      have hij : i ≠ j := hji.symm
      by_cases hi : 0 < (a i : ℕ)
      · by_cases hj : (a j : ℕ) + 1 < d
        · have hj' : ((decAt a i hi) j : ℕ) + 1 < d := by
            rw [decAt_apply_ne _ _ _ _ hji]; exact hj
          have hi' : 0 < ((incAt a j hj) i : ℕ) := by
            rw [incAt_apply_ne _ _ _ _ hij]; exact hi
          rw [dif_pos hi, dif_pos hj', dif_pos hj, dif_pos hi']
          have heq1 : ((decAt a i hi) j : ℕ) = (a j : ℕ) := by
            rw [decAt_apply_ne _ _ _ _ hji]
          rw [heq1, incAt_decAt_comm a i j hij hi hj hj' hi', sub_self]
        · have hj' : ¬ (((decAt a i hi) j : ℕ) + 1 < d) := by
            rw [decAt_apply_ne _ _ _ _ hji]; exact hj
          rw [dif_pos hi, dif_neg hj', dif_neg hj, sub_self]
      · by_cases hj : (a j : ℕ) + 1 < d
        · have hi' : ¬ (0 < ((incAt a j hj) i : ℕ)) := by
            rw [incAt_apply_ne _ _ _ _ hij]; exact hi
          rw [dif_neg hi, dif_pos hj, dif_neg hi', sub_self]
        · rw [dif_neg hi, dif_neg hj, sub_self]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  simp_rw [hrow]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, degB, Nat.cast_sum]
  ring

private def weight (d : ℕ) (a : B d) : ℚ :=
  ∏ i : Fin 4, ((Nat.factorial (a i : ℕ) : ℚ) / (Nat.factorial (d - 1 - (a i : ℕ)) : ℚ))

private lemma weight_pos (d : ℕ) (a : B d) : 0 < weight d a := by
  unfold weight
  refine Finset.prod_pos fun i _ => div_pos ?_ ?_
  · exact_mod_cast Nat.factorial_pos (a i : ℕ)
  · exact_mod_cast Nat.factorial_pos (d - 1 - (a i : ℕ))

private lemma weight_incAt (d : ℕ) (a : B d) (i : Fin 4) (h : (a i : ℕ) + 1 < d) :
    weight d (incAt a i h) =
      weight d a * (((a i : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a i : ℕ) + 1 : ℚ))) := by
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest :
      (∏ j ∈ Finset.univ.erase i,
        ((Nat.factorial ((incAt a i h) j : ℕ) : ℚ) /
          (Nat.factorial (d - 1 - ((incAt a i h) j : ℕ)) : ℚ))) =
      ∏ j ∈ Finset.univ.erase i,
        ((Nat.factorial (a j : ℕ) : ℚ) /
          (Nat.factorial (d - 1 - (a j : ℕ)) : ℚ)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [incAt_apply_ne _ _ _ _ (Finset.ne_of_mem_erase hj)]
  rw [hrest, incAt_apply_same]
  have hfac_num :
      (Nat.factorial ((a i : ℕ) + 1) : ℚ) =
        (((a i : ℕ) : ℚ) + 1) * (Nat.factorial (a i : ℕ) : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsub : d - 1 - (a i : ℕ) = (d - 1 - ((a i : ℕ) + 1)) + 1 := by omega
  have hfac_den :
      (Nat.factorial (d - 1 - (a i : ℕ)) : ℚ) =
        ((d : ℚ) - (((a i : ℕ) : ℚ) + 1)) * (Nat.factorial (d - 1 - ((a i : ℕ) + 1)) : ℚ) := by
    rw [hsub, Nat.factorial_succ]
    have hcast : (((d - 1 - ((a i : ℕ) + 1)) + 1 : ℕ) : ℚ) =
        (d : ℚ) - (((a i : ℕ) : ℚ) + 1) := by
      have hle : (a i : ℕ) + 1 ≤ d := by omega
      have h1 : (d - 1 - ((a i : ℕ) + 1)) + 1 = d - ((a i : ℕ) + 1) := by omega
      rw [h1, Nat.cast_sub hle]
      push_cast
      ring
    push_cast
    rw [← hcast]
    push_cast
    ring
  have hd1 : (Nat.factorial (d - 1 - ((a i : ℕ) + 1)) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hd2 : ((d : ℚ) - (((a i : ℕ) : ℚ) + 1)) ≠ 0 := by
    have hlt : (((a i : ℕ) + 1 : ℕ) : ℚ) < (d : ℚ) := by exact_mod_cast h
    push_cast at hlt
    linarith
  rw [hfac_num, hfac_den]
  field_simp [hd1, hd2]

private def ip (d : ℕ) (u v : B d → ℚ) : ℚ :=
  ∑ a : B d, weight d a * u a * v a

private lemma ip_symm (d : ℕ) (u v : B d → ℚ) : ip d u v = ip d v u := by
  unfold ip
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma ip_nonneg (d : ℕ) (u : B d → ℚ) : 0 ≤ ip d u u := by
  unfold ip
  refine Finset.sum_nonneg fun a _ => ?_
  have hw : 0 ≤ weight d a := le_of_lt (weight_pos d a)
  have hsq : 0 ≤ u a * u a := mul_self_nonneg (u a)
  rw [mul_assoc]
  exact mul_nonneg hw hsq

private lemma ip_self_eq_zero_iff (d : ℕ) (u : B d → ℚ) : ip d u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext a
    have hterm : weight d a * (u a * u a) = 0 := by
      have hsum : ∑ b : B d, weight d b * (u b * u b) = 0 := by
        simpa [ip, mul_assoc] using h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (le_of_lt (weight_pos d b)) (mul_self_nonneg (u b))).mp hsum a (Finset.mem_univ a)
    have hu2 : u a * u a = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (weight_pos d a))
    exact mul_self_eq_zero.mp hu2
  · rintro rfl
    simp [ip]

private lemma ip_add_left (d : ℕ) (u₁ u₂ v : B d → ℚ) :
    ip d (u₁ + u₂) v = ip d u₁ v + ip d u₂ v := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by simp; ring

private lemma ip_sub_left (d : ℕ) (u₁ u₂ v : B d → ℚ) :
    ip d (u₁ - u₂) v = ip d u₁ v - ip d u₂ v := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by simp; ring

private lemma ip_smul_left (d : ℕ) (c : ℚ) (u v : B d → ℚ) :
    ip d (c • u) v = c * ip d u v := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by simp; ring

private lemma ip_zero_left (d : ℕ) (v : B d → ℚ) : ip d 0 v = 0 := by
  simp [ip]

private lemma ip_Xop_eq_ip_Yop (d : ℕ) (u v : B d → ℚ) :
    ip d (Xop d u) v = ip d u (Yop d v) := by
  unfold ip
  simp only [Xop, Yop, LinearMap.coe_mk, AddHom.coe_mk]
  have hL :
      (∑ b : B d, weight d b * (∑ i : Fin 4, if h : 0 < (b i : ℕ) then u (decAt b i h) else 0) * v b) =
      ∑ i : Fin 4, ∑ b : B d,
        if h : 0 < (b i : ℕ) then weight d b * u (decAt b i h) * v b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hR :
      (∑ a : B d, weight d a * u a *
        (∑ i : Fin 4,
          if h : (a i : ℕ) + 1 < d then
            (((a i : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a i : ℕ) + 1 : ℚ))) * v (incAt a i h)
          else 0)) =
      ∑ i : Fin 4, ∑ a : B d,
        if h : (a i : ℕ) + 1 < d then
          weight d (incAt a i h) * u a * v (incAt a i h)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [weight_incAt d a i h]
      ring
    · simp
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  let sL : Finset (B d) := Finset.univ.filter fun b => 0 < (b i : ℕ)
  let sR : Finset (B d) := Finset.univ.filter fun a => (a i : ℕ) + 1 < d
  have hsL :
      (∑ b : B d, if h : 0 < (b i : ℕ) then weight d b * u (decAt b i h) * v b else 0) =
      ∑ b ∈ sL, if h : 0 < (b i : ℕ) then weight d b * u (decAt b i h) * v b else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  have hsR :
      (∑ a : B d, if h : (a i : ℕ) + 1 < d then
        weight d (incAt a i h) * u a * v (incAt a i h) else 0) =
      ∑ a ∈ sR, if h : (a i : ℕ) + 1 < d then
        weight d (incAt a i h) * u a * v (incAt a i h) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl
  rw [hsL, hsR]
  refine Finset.sum_bij
    (fun b hb => decAt b i (Finset.mem_filter.mp hb).2)
    (fun b hb => by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hbi := (Finset.mem_filter.mp hb).2
      rw [decAt_apply_same]
      have := (b i).isLt
      omega)
    (fun b₁ hb₁ b₂ hb₂ heq => by
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      have h1' : ((decAt b₁ i h1) i : ℕ) + 1 < d := by
        rw [decAt_apply_same]; have := (b₁ i).isLt; omega
      have h2' : ((decAt b₂ i h2) i : ℕ) + 1 < d := by
        rw [decAt_apply_same]; have := (b₂ i).isLt; omega
      have := congrArg (fun a : B d =>
        if h : (a i : ℕ) + 1 < d then incAt a i h else a) heq
      simpa [dif_pos h1', dif_pos h2', incAt_decAt] using this)
    (fun a ha => by
      have hai := (Finset.mem_filter.mp ha).2
      refine ⟨incAt a i hai, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [incAt_apply_same]; omega⟩
      · exact decAt_incAt a i hai _)
    (fun b hb => by
      have hbi := (Finset.mem_filter.mp hb).2
      have hbi' : ((decAt b i hbi) i : ℕ) + 1 < d := by
        rw [decAt_apply_same]; have := (b i).isLt; omega
      rw [dif_pos hbi, dif_pos hbi', incAt_decAt])

private def extDeg {d t : ℕ} (v : Bt d t → ℚ) : B d → ℚ :=
  fun a => if h : degB a = t then v ⟨a, h⟩ else 0

private lemma extDeg_apply_self {d t : ℕ} (v : Bt d t → ℚ) (a : Bt d t) :
    extDeg v a.1 = v a := by
  simp [extDeg, a.2]

private lemma extDeg_injective {d t : ℕ} : Function.Injective (@extDeg d t) := by
  intro u v h
  funext a
  have := congrFun h a.1
  simpa [extDeg_apply_self] using this

private lemma Hop_extDeg {d t : ℕ} (v : Bt d t → ℚ) :
    Hop d (extDeg v) = (2 * (t : ℚ) - 4 * ((d : ℚ) - 1)) • extDeg v := by
  funext a
  simp only [Hop, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, extDeg]
  split_ifs with h
  · rw [h]
  · ring

private def YopDeg (d t : ℕ) : (Bt d (t + 1) → ℚ) →ₗ[ℚ] (Bt d t → ℚ) where
  toFun v a :=
    ∑ i : Fin 4,
      if h : (a.1 i : ℕ) + 1 < d then
        (((a.1 i : ℕ) + 1 : ℚ) * ((d : ℚ) - ((a.1 i : ℕ) + 1 : ℚ))) *
          v ⟨incAt a.1 i h, by rw [degB_incAt, a.2]⟩
      else 0
  map_add' u v := by
    funext a
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c v := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

private lemma extDeg_zero {d t : ℕ} : extDeg (0 : Bt d t → ℚ) = 0 := by
  funext a
  simp [extDeg]

private lemma Xop_extDeg {d t : ℕ} (v : Bt d t → ℚ) :
    Xop d (extDeg v) = extDeg (mulOp ℚ d t v) := by
  funext b
  simp only [Xop, mulOp, LinearMap.coe_mk, AddHom.coe_mk, extDeg]
  by_cases hb : degB b = t + 1
  · rw [dif_pos hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < (b i : ℕ)
    · have hdeg : degB (decAt b i hi) = t := by
        have := degB_decAt b i hi
        omega
      rw [dif_pos hi, dif_pos hi, dif_pos hdeg]
    · rw [dif_neg hi, dif_neg hi]
  · rw [dif_neg hb]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : 0 < (b i : ℕ)
    · have hne : degB (decAt b i hi) ≠ t := by
        have := degB_decAt b i hi
        omega
      rw [dif_pos hi, dif_neg hne]
    · rw [dif_neg hi]

private lemma Yop_extDeg {d t : ℕ} (v : Bt d (t + 1) → ℚ) :
    Yop d (extDeg v) = extDeg (YopDeg d t v) := by
  funext a
  simp only [Yop, YopDeg, LinearMap.coe_mk, AddHom.coe_mk, extDeg]
  by_cases ha : degB a = t
  · rw [dif_pos ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (a i : ℕ) + 1 < d
    · have hdeg : degB (incAt a i hi) = t + 1 := by
        rw [degB_incAt, ha]
      rw [dif_pos hi, dif_pos hi, dif_pos hdeg]
    · rw [dif_neg hi, dif_neg hi]
  · rw [dif_neg ha]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : (a i : ℕ) + 1 < d
    · have hne : degB (incAt a i hi) ≠ t + 1 := by
        rw [degB_incAt]
        omega
      rw [dif_pos hi, dif_neg hne, mul_zero]
    · rw [dif_neg hi]

private lemma mulOp_rat_injective {d t : ℕ} (hd : 1 ≤ d) (ht : t < 2 * (d - 1)) :
    Function.Injective (mulOp ℚ d t) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hXv : Xop d (extDeg v) = 0 := by
    rw [Xop_extDeg, hv, extDeg_zero]
  have h1 : 0 ≤ ip d (Yop d (extDeg v)) (Yop d (extDeg v)) := ip_nonneg d _
  have h2 : ip d (Yop d (extDeg v)) (Yop d (extDeg v)) =
      (2 * (t : ℚ) - 4 * ((d : ℚ) - 1)) * ip d (extDeg v) (extDeg v) := by
    rw [← ip_Xop_eq_ip_Yop]
    have hcomm : Xop d (Yop d (extDeg v)) = Hop d (extDeg v) := by
      have := commutator_XY d (extDeg v)
      rw [hXv, map_zero, sub_zero] at this
      exact this
    rw [hcomm, Hop_extDeg, ip_smul_left]
  have hneg : 2 * (t : ℚ) - 4 * ((d : ℚ) - 1) < 0 := by
    have hlt : (t : ℚ) < 2 * ((d - 1 : ℕ) : ℚ) := by exact_mod_cast ht
    rw [Nat.cast_sub hd, Nat.cast_one] at hlt
    linarith
  have hip_nn : 0 ≤ ip d (extDeg v) (extDeg v) := ip_nonneg d _
  have hip0 : ip d (extDeg v) (extDeg v) = 0 := by
    by_contra hne
    have hpos : 0 < ip d (extDeg v) (extDeg v) := lt_of_le_of_ne hip_nn (Ne.symm hne)
    have : (2 * (t : ℚ) - 4 * ((d : ℚ) - 1)) * ip d (extDeg v) (extDeg v) < 0 :=
      mul_neg_of_neg_of_pos hneg hpos
    linarith
  have hext0 : extDeg v = 0 := (ip_self_eq_zero_iff d _).mp hip0
  exact extDeg_injective (hext0.trans extDeg_zero.symm)

private lemma YopDeg_injective {d t : ℕ} (hd : 1 ≤ d) (ht : 2 * (d - 1) ≤ t) :
    Function.Injective (YopDeg d t) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hYv : Yop d (extDeg v) = 0 := by
    rw [Yop_extDeg, hv, extDeg_zero]
  have h1 : 0 ≤ ip d (Xop d (extDeg v)) (Xop d (extDeg v)) := ip_nonneg d _
  have h2 : ip d (Xop d (extDeg v)) (Xop d (extDeg v)) =
      -(2 * ((t + 1 : ℕ) : ℚ) - 4 * ((d : ℚ) - 1)) * ip d (extDeg v) (extDeg v) := by
    rw [ip_Xop_eq_ip_Yop, ip_symm]
    have hcomm : Yop d (Xop d (extDeg v)) = -Hop d (extDeg v) := by
      have := commutator_XY d (extDeg v)
      rw [hYv, map_zero, zero_sub] at this
      exact neg_eq_iff_eq_neg.mp this
    rw [hcomm, Hop_extDeg, ← neg_smul, ip_smul_left]
  have hpos_coeff : 0 < 2 * ((t + 1 : ℕ) : ℚ) - 4 * ((d : ℚ) - 1) := by
    have hle : 2 * ((d - 1 : ℕ) : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    rw [Nat.cast_sub hd, Nat.cast_one] at hle
    push_cast
    linarith
  have hip_nn : 0 ≤ ip d (extDeg v) (extDeg v) := ip_nonneg d _
  have hip0 : ip d (extDeg v) (extDeg v) = 0 := by
    by_contra hne
    have hpos : 0 < ip d (extDeg v) (extDeg v) := lt_of_le_of_ne hip_nn (Ne.symm hne)
    have : -(2 * ((t + 1 : ℕ) : ℚ) - 4 * ((d : ℚ) - 1)) * ip d (extDeg v) (extDeg v) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_coeff) hpos
    linarith
  have hext0 : extDeg v = 0 := (ip_self_eq_zero_iff d _).mp hip0
  exact extDeg_injective (hext0.trans extDeg_zero.symm)

private lemma exists_left_inv_mulOp_rat {d t : ℕ} (hd : 1 ≤ d) (ht : t < 2 * (d - 1)) :
    ∃ L : (Bt d (t + 1) → ℚ) →ₗ[ℚ] (Bt d t → ℚ), L ∘ₗ mulOp ℚ d t = LinearMap.id := by
  let S : (Bt d t → ℚ) →ₗ[ℚ] (Bt d t → ℚ) := YopDeg d t ∘ₗ mulOp ℚ d t
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hYu : Yop d (Xop d (extDeg u)) = 0 := by
      rw [Xop_extDeg, Yop_extDeg]
      change extDeg (S u) = 0
      rw [hu, extDeg_zero]
    have hip0 : ip d (Xop d (extDeg u)) (Xop d (extDeg u)) = 0 := by
      rw [ip_Xop_eq_ip_Yop, hYu, ip_symm, ip_zero_left]
    have hXu : Xop d (extDeg u) = 0 := (ip_self_eq_zero_iff d _).mp hip0
    rw [Xop_extDeg] at hXu
    have hmu : mulOp ℚ d t u = 0 := extDeg_injective (hXu.trans extDeg_zero.symm)
    exact mulOp_rat_injective hd ht (by rw [hmu, map_zero])
  have hS_bij : Function.Bijective S :=
    ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩
  let eS : (Bt d t → ℚ) ≃ₗ[ℚ] (Bt d t → ℚ) := LinearEquiv.ofBijective S hS_bij
  refine ⟨eS.symm.toLinearMap ∘ₗ YopDeg d t, ?_⟩
  apply LinearMap.ext
  intro u
  change eS.symm (eS u) = u
  exact eS.symm_apply_apply u

private lemma exists_right_inv_mulOp_rat {d t : ℕ} (hd : 1 ≤ d) (ht : 2 * (d - 1) ≤ t) :
    ∃ R : (Bt d (t + 1) → ℚ) →ₗ[ℚ] (Bt d t → ℚ), mulOp ℚ d t ∘ₗ R = LinearMap.id := by
  let T : (Bt d (t + 1) → ℚ) →ₗ[ℚ] (Bt d (t + 1) → ℚ) := mulOp ℚ d t ∘ₗ YopDeg d t
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hXv : Xop d (Yop d (extDeg v)) = 0 := by
      rw [Yop_extDeg, Xop_extDeg]
      change extDeg (T v) = 0
      rw [hv, extDeg_zero]
    have hip0 : ip d (Yop d (extDeg v)) (Yop d (extDeg v)) = 0 := by
      rw [← ip_Xop_eq_ip_Yop, hXv, ip_zero_left]
    have hYv : Yop d (extDeg v) = 0 := (ip_self_eq_zero_iff d _).mp hip0
    rw [Yop_extDeg] at hYv
    have hmv : YopDeg d t v = 0 := extDeg_injective (hYv.trans extDeg_zero.symm)
    exact YopDeg_injective hd ht (by rw [hmv, map_zero])
  have hT_bij : Function.Bijective T :=
    ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  let eT : (Bt d (t + 1) → ℚ) ≃ₗ[ℚ] (Bt d (t + 1) → ℚ) := LinearEquiv.ofBijective T hT_bij
  refine ⟨YopDeg d t ∘ₗ eT.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro v
  change eT (eT.symm v) = v
  exact eT.apply_symm_apply v

/-! ### Part 4: Functorial base change from `ℚ` to `k` (`CharZero k`) -/

private def castLinMap {α β : Type} [Fintype α] [DecidableEq α] {k : Type} [Field k] [CharZero k]
    (f : (α → ℚ) →ₗ[ℚ] (β → ℚ)) : (α → k) →ₗ[k] (β → k) where
  toFun v b := ∑ a : α, (Rat.castHom k (f (Pi.single a 1) b)) * v a
  map_add' u v := by
    funext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  map_smul' c v := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

private lemma castLinMap_id {α : Type} [Fintype α] [DecidableEq α] {k : Type} [Field k] [CharZero k] :
    castLinMap (k := k) (LinearMap.id : (α → ℚ) →ₗ[ℚ] (α → ℚ)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext a
  simp only [castLinMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro hnot
    exact absurd (Finset.mem_univ a) hnot

private lemma rat_linMap_eq_sum {α β : Type} [Fintype α] [DecidableEq α]
    (f : (α → ℚ) →ₗ[ℚ] (β → ℚ)) (v : α → ℚ) (b : β) :
    f v b = ∑ a : α, f (Pi.single a 1) b * v a := by
  have hv : v = ∑ a : α, v a • Pi.single a (1 : ℚ) := by
    funext a'
    rw [Finset.sum_apply, Finset.sum_eq_single a']
    · simp
    · intro a _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_univ a') hnot
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma castLinMap_comp {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {k : Type} [Field k] [CharZero k]
    (g : (β → ℚ) →ₗ[ℚ] (γ → ℚ)) (f : (α → ℚ) →ₗ[ℚ] (β → ℚ)) :
    castLinMap (k := k) (g ∘ₗ f) = castLinMap (k := k) g ∘ₗ castLinMap (k := k) f := by
  apply LinearMap.ext
  intro v
  funext c
  simp only [castLinMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  have hentry : ∀ a : α,
      Rat.castHom k (g (f (Pi.single a 1)) c) =
        ∑ b : β, Rat.castHom k (g (Pi.single b 1) c) * Rat.castHom k (f (Pi.single a 1) b) := by
    intro a
    rw [rat_linMap_eq_sum g (f (Pi.single a 1)) c, map_sum]
    refine Finset.sum_congr rfl fun b _ => map_mul _ _ _
  simp_rw [hentry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma castLinMap_mulOp {k : Type} [Field k] [CharZero k] (d t : ℕ) :
    castLinMap (k := k) (mulOp ℚ d t) = mulOp k d t := by
  apply LinearMap.ext
  intro v
  funext b
  simp only [castLinMap, mulOp, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ a : Bt d t,
      Rat.castHom k
        (∑ i : Fin 4,
          if h : 0 < (b.1 i : ℕ) then
            (Pi.single a (1 : ℚ) : Bt d t → ℚ) ⟨decAt b.1 i h, by have := degB_decAt b.1 i h; have := b.2; omega⟩
          else 0) * v a =
      ∑ i : Fin 4,
        if h : 0 < (b.1 i : ℕ) then
          (if ⟨decAt b.1 i h, by have := degB_decAt b.1 i h; have := b.2; omega⟩ = a then v a else 0)
        else 0 := by
    intro a
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h h2
    · rw [h2, Pi.single_eq_same, map_one, one_mul]
    · rw [Pi.single_eq_of_ne h2, map_zero, zero_mul]
    · rw [map_zero, zero_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < (b.1 i : ℕ)
  · simp only [dif_pos h]
    rw [Finset.sum_eq_single ⟨decAt b.1 i h, by have := degB_decAt b.1 i h; have := b.2; omega⟩]
    · simp
    · intro a _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp [h]

private lemma hasWLP_monoIdeal {k : Type} [Field k] [CharZero k] {d : ℕ} (hd : 1 ≤ d) :
    OMA.S_arxiv_2212_09890.HasWLP (monoIdeal k d) := by
  refine ⟨ell0 k, ell0_mem k, ?_⟩
  intro t
  let P := OMA.S_arxiv_2212_09890.piece (monoIdeal k d)
  have hmap_eq :
      (P t).map (LinearMap.mulLeft k (Ideal.Quotient.mk (monoIdeal k d) (ell0 k))) =
        (LinearMap.range (pieceMul k d t)).map (P (t + 1)).subtype := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨pieceMul k d t ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
  have hfr_lhs :
      Module.finrank k
        ((P t).map (LinearMap.mulLeft k (Ideal.Quotient.mk (monoIdeal k d) (ell0 k)))) =
      Module.finrank k (LinearMap.range (mulOp k d t)) := by
    rw [hmap_eq]
    have h1 : Module.finrank k ((LinearMap.range (pieceMul k d t)).map (P (t + 1)).subtype) =
        Module.finrank k (LinearMap.range (pieceMul k d t)) :=
      (Submodule.equivMapOfInjective (P (t + 1)).subtype Subtype.val_injective _).finrank_eq.symm
    rw [h1]
    have hrange_eq :
        (LinearMap.range (pieceMul k d t)).map (pieceEquiv k d (t + 1)).toLinearMap =
          LinearMap.range (mulOp k d t) := by
      rw [← LinearMap.range_comp, pieceEquiv_comp_pieceMul, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (pieceEquiv k d t).surjective, Submodule.map_top]
    rw [← hrange_eq]
    exact ((pieceEquiv k d (t + 1)).submoduleMap _).finrank_eq
  have hfr_t : Module.finrank k (P t) = Module.finrank k (Bt d t → k) :=
    (pieceEquiv k d t).finrank_eq
  have hfr_t1 : Module.finrank k (P (t + 1)) = Module.finrank k (Bt d (t + 1) → k) :=
    (pieceEquiv k d (t + 1)).finrank_eq
  rw [hfr_lhs, hfr_t, hfr_t1]
  by_cases ht : t < 2 * (d - 1)
  · obtain ⟨L, hL⟩ := exists_left_inv_mulOp_rat hd ht
    have hLk : castLinMap (k := k) L ∘ₗ mulOp k d t = LinearMap.id := by
      rw [← castLinMap_mulOp (k := k) d t, ← castLinMap_comp, hL, castLinMap_id]
    have hinj : Function.Injective (mulOp k d t) := by
      intro u v huv
      have := LinearMap.congr_fun hLk u
      have := LinearMap.congr_fun hLk v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at *
      rw [← ‹castLinMap L (mulOp k d t u) = u›, ← ‹castLinMap L (mulOp k d t v) = v›, huv]
    have hle : Module.finrank k (Bt d t → k) ≤ Module.finrank k (Bt d (t + 1) → k) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [min_eq_left hle, LinearMap.finrank_range_of_inj hinj]
  · have ht' : 2 * (d - 1) ≤ t := by omega
    obtain ⟨R, hR⟩ := exists_right_inv_mulOp_rat hd ht'
    have hRk : mulOp k d t ∘ₗ castLinMap (k := k) R = LinearMap.id := by
      rw [← castLinMap_mulOp (k := k) d t, ← castLinMap_comp, hR, castLinMap_id]
    have hsurj : Function.Surjective (mulOp k d t) := by
      intro w
      refine ⟨castLinMap (k := k) R w, ?_⟩
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hRk w
    have htop : LinearMap.range (mulOp k d t) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hle : Module.finrank k (Bt d (t + 1) → k) ≤ Module.finrank k (Bt d t → k) := by
      have h1 := LinearMap.finrank_range_le (mulOp k d t)
      rw [htop, finrank_top] at h1
      exact h1
    rw [min_eq_right hle, htop, finrank_top]

theorem main_H1 : OMA.R_arxiv_2212_09890_R1.H1 := by
  intro k _ _ _ d hd F _ hfin hpow
  rcases hpow with ⟨L, hL, hIeq⟩
  rw [hIeq] at hfin ⊢
  exact hasWLP_of_linear_power_of_mono (by omega : 1 ≤ d) L hL hfin
    (hasWLP_monoIdeal (k := k) (by omega : 1 ≤ d))

end OMA.Proof_arxiv_2212_09890_R1_H1

theorem OMA.solution : OMA.R_arxiv_2212_09890_R1.H1 :=
  OMA.Proof_arxiv_2212_09890_R1_H1.main_H1
