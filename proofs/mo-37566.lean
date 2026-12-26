import OMAStatements.S_mo_37566

/-!
# Proof for MO 37566 (Cohomology of Zariski neighborhoods)

We construct a smooth connected complex projective surface `Y ⊂ ℂℙ⁷`, a smooth connected complex
projective curve `X ⊂ Y`, and a Zariski open neighborhood `U = Y \ D` of `X` in `Y` such that
the restriction maps on integral singular cohomology `H¹(-, ℤ)` satisfy
`im(H¹(U, ℤ) → H¹(X, ℤ)) ≠ im(H¹(Y, ℤ) → H¹(X, ℤ))`.

Specifically, let `E = {x₀² + x₁² = x₂², x₀² + 2 x₁² = x₃²} ⊂ ℂℙ³` with fixed-point-free
involution `τ([x₀ : x₁ : x₂ : x₃]) = [-x₀ : -x₁ : x₂ : x₃]`, and form the quotient surface
`Y = (E × ℂℙ¹) / ⟨(τ, [u : v] ↦ [-u : v])⟩` embedded into `ℂℙ⁷` by `ι`-invariant bidegree-`(2, 1)`
monomials. Taking `X` to be the smooth curve `{u² = v²}` (`X ≅ E`) and `D = {u = 0} ∪ {v = 0}`,
every `1`-cocycle on `Y` evaluates to an even integer on the `1`-cycle `γ = σ₁ + σ₂` in `X`,
whereas an explicit `S¹`-valued map on `U = Y \ D` yields a singular `1`-cocycle on `U`
evaluating to `1` on `γ`.
-/

namespace MO37566Proof

open OMA.S_mo_37566 MvPolynomial

private lemma cons_val_2 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 2) → α) :
    Matrix.vecCons a v 2 = v 1 := rfl
private lemma cons_val_3 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 3) → α) :
    Matrix.vecCons a v 3 = v 2 := rfl
private lemma cons_val_4 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 4) → α) :
    Matrix.vecCons a v 4 = v 3 := rfl
private lemma cons_val_5 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 5) → α) :
    Matrix.vecCons a v 5 = v 4 := rfl
private lemma cons_val_6 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 6) → α) :
    Matrix.vecCons a v 6 = v 5 := rfl
private lemma cons_val_7 {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 7) → α) :
    Matrix.vecCons a v 7 = v 6 := rfl

private lemma sq_eq_zero_imp {z : ℂ} (h : z ^ 2 = 0) : z = 0 := by
  simpa [sq] using h

/-- Shorthand for projective quotient constructor. -/
private def cpMk {N : ℕ} (z : Fin (N + 1) → ℂ) (hz : z ≠ 0) : CP N :=
  Quotient.mk (cpSetoid N) ⟨z, hz⟩

private lemma cpMk_eq_iff {N : ℕ} {z w : Fin (N + 1) → ℂ} {hz : z ≠ 0} {hw : w ≠ 0} :
    cpMk z hz = cpMk w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ i, w i = c * z i :=
  Quotient.eq (r := cpSetoid N)

private lemma cpMk_smul {N : ℕ} {z : Fin (N + 1) → ℂ} {hz : z ≠ 0} {c : ℂ} (hc : c ≠ 0) :
    cpMk (fun i => c * z i)
      (fun h => hz (funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left hc)) =
      cpMk z hz :=
  cpMk_eq_iff.mpr ⟨c⁻¹, inv_ne_zero hc, fun i => by field_simp⟩

/-! ### Section 1: Compactness of `CP N` and Zariski-closed sets -/

private lemma eval_homogeneous_smul {N d : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ}
    (hf : f.IsHomogeneous d) (c : ℂ) (z : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (fun i => c * z i) f = c ^ d * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i : Fin (N + 1), s i = d := by
    rw [hf.degree_eq_sum_deg_support hs]
    exact (Finset.sum_subset (Finset.subset_univ _)
      fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm
  have hprod : (∏ i : Fin (N + 1), (c * z i) ^ s i) =
      c ^ d * ∏ i : Fin (N + 1), z i ^ s i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma isCompact_cp (N : ℕ) : IsCompact (Set.univ : Set (CP N)) := by
  have hS : IsCompact (Metric.sphere (0 : Fin (N + 1) → ℂ) 1) := isCompact_sphere 0 1
  have hmem : ∀ z : Metric.sphere (0 : Fin (N + 1) → ℂ) 1, z.1 ≠ 0 := by
    intro z h
    have h1 : ‖z.1‖ = 1 := by simpa [Metric.mem_sphere] using z.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  let f : Metric.sphere (0 : Fin (N + 1) → ℂ) 1 → CP N := fun z => cpMk z.1 (hmem z)
  have hf_cont : Continuous f :=
    continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
  have hf_surj : Set.range f = Set.univ := by
    ext p
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine Quotient.inductionOn p fun z => ?_
    have hnorm : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
    let c : ℂ := ((‖z.1‖ : ℝ) : ℂ)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm)
    let w : Fin (N + 1) → ℂ := fun i => c * z.1 i
    have hw_norm : ‖w‖ = 1 := by
      have hw_eq : w = (‖z.1‖⁻¹ : ℝ) • z.1 := by
        ext i; simp [w, c, Complex.real_smul]
      rw [hw_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hnorm]
    exact ⟨⟨w, by simpa [Metric.mem_sphere] using hw_norm⟩, cpMk_smul hc⟩
  have : CompactSpace (Metric.sphere (0 : Fin (N + 1) → ℂ) 1) := isCompact_iff_compactSpace.mp hS
  rw [← hf_surj]
  exact isCompact_range hf_cont

private def zeroLocusOf {N : ℕ} (I : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (CP N) :=
  { p : CP N | ∀ f ∈ I, ∀ (z : Fin (N + 1) → ℂ) (hz : z ≠ 0),
      Quotient.mk (cpSetoid N) ⟨z, hz⟩ = p → MvPolynomial.eval z f = 0 }

private lemma mem_zeroLocusOf_cpMk {N : ℕ} {I : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hI : ∀ f ∈ I, ∃ d : ℕ, f.IsHomogeneous d) {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    cpMk z hz ∈ zeroLocusOf I ↔ ∀ f ∈ I, MvPolynomial.eval z f = 0 := by
  constructor
  · intro h f hf; exact h f hf z hz rfl
  · intro h f hf w hw hzw
    rcases cpMk_eq_iff.mp hzw with ⟨c, hc, hcw⟩
    rcases hI f hf with ⟨d, hd⟩
    have h1 : MvPolynomial.eval z f = c ^ d * MvPolynomial.eval w f := by
      have : z = fun i => c * w i := funext hcw
      rw [this, eval_homogeneous_smul hd]
    rw [h f hf] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d hc)

private lemma isClosed_of_isZariskiClosed {N : ℕ} {S : Set (CP N)} (hS : IsZariskiClosed S) :
    IsClosed S := by
  rcases hS with ⟨I, hI, rfl⟩
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have hpre :
      (Quotient.mk (cpSetoid N)) ⁻¹' zeroLocusOf I =
      ⋂ f ∈ I, { z : { z : Fin (N + 1) → ℂ // z ≠ 0 } | MvPolynomial.eval z.1 f = 0 } := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_zeroLocusOf_cpMk hI z.2
  change IsClosed ((Quotient.mk (cpSetoid N)) ⁻¹' zeroLocusOf I)
  rw [hpre]
  exact isClosed_biInter fun f _ =>
    isClosed_eq ((MvPolynomial.continuous_eval (p := f)).comp continuous_subtype_val)
      continuous_const

/-! ### Section 2: Explicit projective varieties `Y`, `X`, `D`, `U` in `CP 7` -/

private lemma isHomog_X_mul_X {N : ℕ} (i j : Fin (N + 1)) :
    (X i * X j : MvPolynomial (Fin (N + 1)) ℂ).IsHomogeneous 2 := by
  simpa using (isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)

private lemma isHomog_X_sq {N : ℕ} (i : Fin (N + 1)) :
    (X i ^ 2 : MvPolynomial (Fin (N + 1)) ℂ).IsHomogeneous 2 := by
  simpa [sq] using isHomog_X_mul_X i i

private noncomputable def YEqs : Fin 12 → MvPolynomial (Fin 8) ℂ
  | 0 => X 2 ^ 2 - X 0 * X 1
  | 1 => X 3 ^ 2 - (X 0 + X 1) * (X 0 + 2 * X 1)
  | 2 => X 4 * X 7 - X 5 * X 6
  | 3 => X 5 ^ 2 + X 7 ^ 2 - X 4 ^ 2 - 2 * X 6 ^ 2
  | 4 => X 0 * X 6 - X 2 * X 4
  | 5 => X 0 * X 7 - X 2 * X 5
  | 6 => X 2 * X 6 - X 1 * X 4
  | 7 => X 2 * X 7 - X 1 * X 5
  | 8 => X 3 * X 4 - (X 0 + X 1) * X 5
  | 9 => X 3 * X 6 - (X 0 + X 1) * X 7
  | 10 => X 3 * X 5 - (X 0 + 2 * X 1) * X 4
  | 11 => X 3 * X 7 - (X 0 + 2 * X 1) * X 6

private lemma YEqs_isHomogeneous (i : Fin 12) : (YEqs i).IsHomogeneous 2 := by
  fin_cases i <;> simp only [YEqs]
  · exact (isHomog_X_sq 2).sub (isHomog_X_mul_X 0 1)
  · exact (isHomog_X_sq 3).sub
      (((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)).mul
        ((isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul 2)))
  · exact (isHomog_X_mul_X 4 7).sub (isHomog_X_mul_X 5 6)
  · exact (((isHomog_X_sq 5).add (isHomog_X_sq 7)).sub (isHomog_X_sq 4)).sub
      ((isHomog_X_sq 6).C_mul 2)
  · exact (isHomog_X_mul_X 0 6).sub (isHomog_X_mul_X 2 4)
  · exact (isHomog_X_mul_X 0 7).sub (isHomog_X_mul_X 2 5)
  · exact (isHomog_X_mul_X 2 6).sub (isHomog_X_mul_X 1 4)
  · exact (isHomog_X_mul_X 2 7).sub (isHomog_X_mul_X 1 5)
  · exact (isHomog_X_mul_X 3 4).sub
      (((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 5))
  · exact (isHomog_X_mul_X 3 6).sub
      (((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 7))
  · exact (isHomog_X_mul_X 3 5).sub
      (((isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul 2)).mul (isHomogeneous_X ℂ 4))
  · exact (isHomog_X_mul_X 3 7).sub
      (((isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul 2)).mul (isHomogeneous_X ℂ 6))

private noncomputable def XExtraEqs : Fin 4 → MvPolynomial (Fin 8) ℂ
  | 0 => X 4 ^ 2 - X 0 * (X 0 + X 1)
  | 1 => X 5 ^ 2 - X 0 * (X 0 + 2 * X 1)
  | 2 => X 6 ^ 2 - X 1 * (X 0 + X 1)
  | 3 => X 7 ^ 2 - X 1 * (X 0 + 2 * X 1)

private lemma XExtraEqs_isHomogeneous (i : Fin 4) : (XExtraEqs i).IsHomogeneous 2 := by
  fin_cases i <;> simp only [XExtraEqs]
  · exact (isHomog_X_sq 4).sub
      ((isHomogeneous_X ℂ 0).mul ((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)))
  · exact (isHomog_X_sq 5).sub
      ((isHomogeneous_X ℂ 0).mul ((isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul 2)))
  · exact (isHomog_X_sq 6).sub
      ((isHomogeneous_X ℂ 1).mul ((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)))
  · exact (isHomog_X_sq 7).sub
      ((isHomogeneous_X ℂ 1).mul ((isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul 2)))

private noncomputable def DEqs (i j : Fin 4) : MvPolynomial (Fin 8) ℂ :=
  X ⟨i.1, by omega⟩ * X ⟨j.1 + 4, by omega⟩

private lemma DEqs_isHomogeneous (i j : Fin 4) : (DEqs i j).IsHomogeneous 2 :=
  isHomog_X_mul_X _ _

private def YSet : Set (CP 7) := zeroLocusOf (Set.range YEqs)
private def XSet : Set (CP 7) := zeroLocusOf (Set.range YEqs ∪ Set.range XExtraEqs)
private def DSet : Set (CP 7) := zeroLocusOf { f | ∃ i j : Fin 4, f = DEqs i j }
private def USet : Set (CP 7) := YSet \ DSet

private lemma YSet_zariskiClosed : IsZariskiClosed YSet :=
  ⟨Set.range YEqs, by rintro _ ⟨i, rfl⟩; exact ⟨2, YEqs_isHomogeneous i⟩, rfl⟩

private lemma XSet_zariskiClosed : IsZariskiClosed XSet :=
  ⟨Set.range YEqs ∪ Set.range XExtraEqs, by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨2, YEqs_isHomogeneous i⟩
    · exact ⟨2, XExtraEqs_isHomogeneous i⟩, rfl⟩

private lemma DSet_zariskiClosed : IsZariskiClosed DSet :=
  ⟨{ f | ∃ i j : Fin 4, f = DEqs i j }, by
    rintro _ ⟨i, j, rfl⟩; exact ⟨2, DEqs_isHomogeneous i j⟩, rfl⟩

private lemma USet_zariskiOpen : IsZariskiOpenIn USet YSet :=
  ⟨Set.sdiff_subset, DSet, DSet_zariskiClosed, rfl⟩

private lemma XSet_sub_YSet : XSet ⊆ YSet :=
  fun _ hp f hf z hz hzp => hp f (Or.inl hf) z hz hzp

private lemma YSet_isCompact : IsCompact YSet :=
  (isCompact_cp 7).of_isClosed_subset (isClosed_of_isZariskiClosed YSet_zariskiClosed)
    (Set.subset_univ _)

private lemma XSet_isCompact : IsCompact XSet :=
  (isCompact_cp 7).of_isClosed_subset (isClosed_of_isZariskiClosed XSet_zariskiClosed)
    (Set.subset_univ _)

private def YCond (z : Fin 8 → ℂ) : Prop :=
  z 2 ^ 2 = z 0 * z 1 ∧
  z 3 ^ 2 = (z 0 + z 1) * (z 0 + 2 * z 1) ∧
  z 4 * z 7 = z 5 * z 6 ∧
  z 5 ^ 2 + z 7 ^ 2 = z 4 ^ 2 + 2 * z 6 ^ 2 ∧
  z 0 * z 6 = z 2 * z 4 ∧
  z 0 * z 7 = z 2 * z 5 ∧
  z 2 * z 6 = z 1 * z 4 ∧
  z 2 * z 7 = z 1 * z 5 ∧
  z 3 * z 4 = (z 0 + z 1) * z 5 ∧
  z 3 * z 6 = (z 0 + z 1) * z 7 ∧
  z 3 * z 5 = (z 0 + 2 * z 1) * z 4 ∧
  z 3 * z 7 = (z 0 + 2 * z 1) * z 6

private def XExtraCond (z : Fin 8 → ℂ) : Prop :=
  z 4 ^ 2 = z 0 * (z 0 + z 1) ∧
  z 5 ^ 2 = z 0 * (z 0 + 2 * z 1) ∧
  z 6 ^ 2 = z 1 * (z 0 + z 1) ∧
  z 7 ^ 2 = z 1 * (z 0 + 2 * z 1)

private lemma eval_YEqs_iff (z : Fin 8 → ℂ) :
    (∀ f ∈ Set.range YEqs, MvPolynomial.eval z f = 0) ↔ YCond z := by
  constructor
  · intro h
    have h' : ∀ i : Fin 12, MvPolynomial.eval z (YEqs i) = 0 := fun i => h _ ⟨i, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [YEqs, sub_eq_zero] using h' 0
    · simpa [YEqs, sub_eq_zero] using h' 1
    · simpa [YEqs, sub_eq_zero] using h' 2
    · have := h' 3; simp only [YEqs, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X] at this
      linear_combination this
    · simpa [YEqs, sub_eq_zero] using h' 4
    · simpa [YEqs, sub_eq_zero] using h' 5
    · simpa [YEqs, sub_eq_zero] using h' 6
    · simpa [YEqs, sub_eq_zero] using h' 7
    · simpa [YEqs, sub_eq_zero] using h' 8
    · simpa [YEqs, sub_eq_zero] using h' 9
    · simpa [YEqs, sub_eq_zero] using h' 10
    · simpa [YEqs, sub_eq_zero] using h' 11
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ _ ⟨i, rfl⟩
    fin_cases i <;> simp only [YEqs, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6
    · linear_combination h7
    · linear_combination h8
    · linear_combination h9
    · linear_combination h10
    · linear_combination h11

private lemma eval_XExtraEqs_iff (z : Fin 8 → ℂ) :
    (∀ f ∈ Set.range XExtraEqs, MvPolynomial.eval z f = 0) ↔ XExtraCond z := by
  constructor
  · intro h
    have h' : ∀ i : Fin 4, MvPolynomial.eval z (XExtraEqs i) = 0 := fun i => h _ ⟨i, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [XExtraEqs, sub_eq_zero] using h' 0
    · simpa [XExtraEqs, sub_eq_zero] using h' 1
    · simpa [XExtraEqs, sub_eq_zero] using h' 2
    · simpa [XExtraEqs, sub_eq_zero] using h' 3
  · rintro ⟨h0, h1, h2, h3⟩ _ ⟨i, rfl⟩
    fin_cases i <;> simp only [XExtraEqs, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3

private lemma mem_YSet_iff {z : Fin 8 → ℂ} (hz : z ≠ 0) :
    cpMk z hz ∈ YSet ↔ YCond z := by
  rw [YSet, mem_zeroLocusOf_cpMk (by rintro _ ⟨i, rfl⟩; exact ⟨2, YEqs_isHomogeneous i⟩),
    eval_YEqs_iff]

private lemma mem_XSet_iff {z : Fin 8 → ℂ} (hz : z ≠ 0) :
    cpMk z hz ∈ XSet ↔ YCond z ∧ XExtraCond z := by
  rw [XSet, mem_zeroLocusOf_cpMk (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨2, YEqs_isHomogeneous i⟩
    · exact ⟨2, XExtraEqs_isHomogeneous i⟩)]
  simp only [Set.mem_union, or_imp, forall_and]
  exact and_congr (eval_YEqs_iff z) (eval_XExtraEqs_iff z)

private lemma mem_DSet_iff {z : Fin 8 → ℂ} (hz : z ≠ 0) :
    cpMk z hz ∈ DSet ↔
      (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0) ∨
      (z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0) := by
  rw [DSet, mem_zeroLocusOf_cpMk (by rintro _ ⟨i, j, rfl⟩; exact ⟨2, DEqs_isHomogeneous i j⟩)]
  simp only [Set.mem_ofPred_eq, forall_exists_index]
  constructor
  · intro h
    by_cases hY : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0
    · exact Or.inl hY
    · right
      have hex : ∃ i : Fin 4, z ⟨i.1, by omega⟩ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hY ⟨hall 0, hall 1, hall 2, hall 3⟩
      rcases hex with ⟨i, hi⟩
      have hZ : ∀ j : Fin 4, z ⟨j.1 + 4, by omega⟩ = 0 := fun j =>
        (mul_eq_zero.mp (by simpa [DEqs] using h _ i j rfl)).resolve_left hi
      exact ⟨hZ 0, hZ 1, hZ 2, hZ 3⟩
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h4, h5, h6, h7⟩) _ i j rfl
    · fin_cases i <;> simp [DEqs, h0, h1, h2, h3]
    · fin_cases j <;> simp [DEqs, h4, h5, h6, h7]

private lemma XSet_sub_USet : XSet ⊆ USet := by
  intro p hp
  refine ⟨XSet_sub_YSet hp, ?_⟩
  refine Quotient.inductionOn p (fun z hp hD => ?_) hp
  have ⟨hY, hX⟩ := (mem_XSet_iff z.2).mp hp
  have hD' := (mem_DSet_iff z.2).mp hD
  rcases hD' with ⟨h0, h1, h2, h3⟩ | ⟨h4, h5, h6, h7⟩
  · have h4 : z.1 4 = 0 := sq_eq_zero_imp (by rw [hX.1, h0, h1]; ring)
    have h5 : z.1 5 = 0 := sq_eq_zero_imp (by rw [hX.2.1, h0, h1]; ring)
    have h6 : z.1 6 = 0 := sq_eq_zero_imp (by rw [hX.2.2.1, h0, h1]; ring)
    have h7 : z.1 7 = 0 := sq_eq_zero_imp (by rw [hX.2.2.2, h0, h1]; ring)
    exact z.2 (funext fun i => by fin_cases i <;> assumption)
  · have h0a : z.1 0 * (z.1 0 + z.1 1) = 0 := by rw [← hX.1, h4]; ring
    have h0b : z.1 0 * (z.1 0 + 2 * z.1 1) = 0 := by rw [← hX.2.1, h5]; ring
    have h1a : z.1 1 * (z.1 0 + z.1 1) = 0 := by rw [← hX.2.2.1, h6]; ring
    have h1b : z.1 1 * (z.1 0 + 2 * z.1 1) = 0 := by rw [← hX.2.2.2, h7]; ring
    have h0 : z.1 0 = 0 := sq_eq_zero_imp (by linear_combination 2 * h0a - h0b)
    have h1 : z.1 1 = 0 := sq_eq_zero_imp (by linear_combination h1b - h1a)
    have h2 : z.1 2 = 0 := sq_eq_zero_imp (by rw [hY.1, h0, h1]; ring)
    have h3 : z.1 3 = 0 := sq_eq_zero_imp (by rw [hY.2.1, h0, h1]; ring)
    exact z.2 (funext fun i => by fin_cases i <;> assumption)

private def ECond (x : Fin 4 → ℂ) : Prop :=
  x ≠ 0 ∧ x 0 ^ 2 + x 1 ^ 2 = x 2 ^ 2 ∧ x 0 ^ 2 + 2 * x 1 ^ 2 = x 3 ^ 2

private lemma ECond_x01_ne_zero {x : Fin 4 → ℂ} (hx : ECond x) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h
  push Not at h
  have h2 : x 2 = 0 := sq_eq_zero_imp (by rw [← hx.2.1, h.1, h.2]; ring)
  have h3 : x 3 = 0 := sq_eq_zero_imp (by rw [← hx.2.2, h.1, h.2]; ring)
  exact hx.1 (funext fun i => by fin_cases i <;> simp [h.1, h.2, h2, h3])

private lemma ECond_x23_ne_zero {x : Fin 4 → ℂ} (hx : ECond x) : x 2 ≠ 0 ∨ x 3 ≠ 0 := by
  by_contra h
  push Not at h
  have e1 : x 0 ^ 2 + x 1 ^ 2 = 0 := by rw [hx.2.1, h.1]; ring
  have e2 : x 0 ^ 2 + 2 * x 1 ^ 2 = 0 := by rw [hx.2.2, h.2]; ring
  have h1 : x 1 = 0 := sq_eq_zero_imp (by linear_combination e2 - e1)
  have h0 : x 0 = 0 := sq_eq_zero_imp (by rw [h1] at e1; simpa using e1)
  exact hx.1 (funext fun i => by fin_cases i <;> simp [h0, h1, h.1, h.2])

private def tauE (x : Fin 4 → ℂ) : Fin 4 → ℂ
  | 0 => -x 0
  | 1 => -x 1
  | 2 => x 2
  | 3 => x 3

private lemma ECond_tauE {x : Fin 4 → ℂ} (hx : ECond x) : ECond (tauE x) := by
  refine ⟨fun h => hx.1 (funext fun i => by
    have hi := congrFun h i
    fin_cases i <;> simp [tauE] at hi ⊢ <;> exact hi), ?_, ?_⟩
  · simp [tauE, hx.2.1]
  · simp [tauE, hx.2.2]

private def phiVec (x : Fin 4 → ℂ) (u v : ℂ) : Fin 8 → ℂ
  | 0 => x 0 ^ 2 * v
  | 1 => x 1 ^ 2 * v
  | 2 => x 0 * x 1 * v
  | 3 => x 2 * x 3 * v
  | 4 => x 0 * x 2 * u
  | 5 => x 0 * x 3 * u
  | 6 => x 1 * x 2 * u
  | 7 => x 1 * x 3 * u

private lemma continuous_phiVec {α : Type*} [TopologicalSpace α]
    {x : α → Fin 4 → ℂ} {u v : α → ℂ}
    (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun a => phiVec (x a) (u a) (v a)) := by
  have hx0 : Continuous (fun a => x a 0) := (continuous_apply 0).comp hx
  have hx1 : Continuous (fun a => x a 1) := (continuous_apply 1).comp hx
  have hx2 : Continuous (fun a => x a 2) := (continuous_apply 2).comp hx
  have hx3 : Continuous (fun a => x a 3) := (continuous_apply 3).comp hx
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [phiVec]
  · exact (hx0.pow 2).mul hv
  · exact (hx1.pow 2).mul hv
  · exact (hx0.mul hx1).mul hv
  · exact (hx2.mul hx3).mul hv
  · exact (hx0.mul hx2).mul hu
  · exact (hx0.mul hx3).mul hu
  · exact (hx1.mul hx2).mul hu
  · exact (hx1.mul hx3).mul hu

private lemma continuous_tauE {α : Type*} [TopologicalSpace α] {x : α → Fin 4 → ℂ}
    (hx : Continuous x) : Continuous (fun a => tauE (x a)) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [tauE]
  · exact ((continuous_apply 0).comp hx).neg
  · exact ((continuous_apply 1).comp hx).neg
  · exact (continuous_apply 2).comp hx
  · exact (continuous_apply 3).comp hx

private lemma phiVec_ne_zero {x : Fin 4 → ℂ} (hx : ECond x) {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) :
    phiVec x u v ≠ 0 := by
  intro h
  rcases huv with hu | hv
  · rcases ECond_x01_ne_zero hx with h0 | h1 <;> rcases ECond_x23_ne_zero hx with h2 | h3
    · exact mul_ne_zero (mul_ne_zero h0 h2) hu (congrFun h 4)
    · exact mul_ne_zero (mul_ne_zero h0 h3) hu (congrFun h 5)
    · exact mul_ne_zero (mul_ne_zero h1 h2) hu (congrFun h 6)
    · exact mul_ne_zero (mul_ne_zero h1 h3) hu (congrFun h 7)
  · rcases ECond_x01_ne_zero hx with h0 | h1
    · exact mul_ne_zero (pow_ne_zero 2 h0) hv (congrFun h 0)
    · exact mul_ne_zero (pow_ne_zero 2 h1) hv (congrFun h 1)

private lemma phiVec_YCond {x : Fin 4 → ℂ} (hx : ECond x) (u v : ℂ) : YCond (phiVec x u v) := by
  have h2 := hx.2.1
  have h3 := hx.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [phiVec]
  · ring
  · linear_combination (x 2 ^ 2 * v ^ 2) * (-h3) + ((x 0 ^ 2 + 2 * x 1 ^ 2) * v ^ 2) * (-h2)
  · ring
  · linear_combination (x 3 ^ 2 * u ^ 2) * h2 + (-(x 2 ^ 2 * u ^ 2)) * h3
  · ring
  · ring
  · ring
  · ring
  · linear_combination -(x 0 * x 3 * u * v) * h2
  · linear_combination -(x 1 * x 3 * u * v) * h2
  · linear_combination -(x 0 * x 2 * u * v) * h3
  · linear_combination -(x 1 * x 2 * u * v) * h3

private lemma phiVec_XExtraCond {x : Fin 4 → ℂ} (hx : ECond x) {u v : ℂ} (huv : u ^ 2 = v ^ 2) :
    XExtraCond (phiVec x u v) := by
  have h2 := hx.2.1
  have h3 := hx.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [phiVec]
  · linear_combination (x 0 ^ 2 * u ^ 2) * (-h2) + (x 0 ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) * huv
  · linear_combination (x 0 ^ 2 * u ^ 2) * (-h3) + (x 0 ^ 2 * (x 0 ^ 2 + 2 * x 1 ^ 2)) * huv
  · linear_combination (x 1 ^ 2 * u ^ 2) * (-h2) + (x 1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) * huv
  · linear_combination (x 1 ^ 2 * u ^ 2) * (-h3) + (x 1 ^ 2 * (x 0 ^ 2 + 2 * x 1 ^ 2)) * huv

private lemma phiVec_tau_neg (x : Fin 4 → ℂ) (u v : ℂ) :
    phiVec (tauE x) (-u) v = phiVec x u v := by
  ext i; fin_cases i <;> simp [phiVec, tauE] <;> ring

private def phiCP {x : Fin 4 → ℂ} (hx : ECond x) (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) : CP 7 :=
  cpMk (phiVec x u v) (phiVec_ne_zero hx huv)

private def phiX {x : Fin 4 → ℂ} (hx : ECond x) : CP 7 :=
  phiCP hx 1 1 (Or.inl one_ne_zero)

private lemma phiCP_mem_YSet {x : Fin 4 → ℂ} (hx : ECond x) (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
    phiCP hx u v huv ∈ YSet :=
  (mem_YSet_iff _).mpr (phiVec_YCond hx u v)

private lemma phiX_mem_XSet {x : Fin 4 → ℂ} (hx : ECond x) : phiX hx ∈ XSet :=
  (mem_XSet_iff _).mpr ⟨phiVec_YCond hx 1 1, phiVec_XExtraCond hx rfl⟩

/-- Elementary continuous square roots on closed upper and lower half-planes. -/
private noncomputable def sqrtUpper (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) + Complex.I * (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ)

private noncomputable def sqrtLower (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) - Complex.I * (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ)

private lemma continuous_sqrtUpper : Continuous sqrtUpper := by
  unfold sqrtUpper; fun_prop

private lemma continuous_sqrtLower : Continuous sqrtLower := by
  unfold sqrtLower; fun_prop

private lemma sqrtUpper_sq {z : ℂ} (hz : 0 ≤ z.im) : sqrtUpper z ^ 2 = z := by
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by have := neg_le_of_abs_le hre_le; linarith
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by have := le_of_abs_le hre_le; linarith
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [sqrtUpper, sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, one_mul, zero_add]
    rw [← sq, ← sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  · simp only [sqrtUpper, sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, one_mul, zero_add]
    have hmul : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = z.im / 2 := by
      rw [← Real.sqrt_mul h1]
      have heq : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 := by
        nlinarith [hnorm_sq]
      rw [heq, Real.sqrt_sq (by linarith)]
    linarith

private lemma sqrtLower_sq {z : ℂ} (hz : z.im ≤ 0) : sqrtLower z ^ 2 = z := by
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by have := neg_le_of_abs_le hre_le; linarith
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by have := le_of_abs_le hre_le; linarith
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [sqrtLower, sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, zero_add, one_mul, zero_sub, neg_mul, mul_neg, neg_neg]
    rw [← sq, ← sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  · simp only [sqrtLower, sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, one_mul, zero_sub, neg_mul, mul_neg]
    have hmul : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = (-z.im) / 2 := by
      rw [← Real.sqrt_mul h1]
      have heq : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = ((-z.im) / 2) ^ 2 := by
        nlinarith [hnorm_sq]
      rw [heq, Real.sqrt_sq (by linarith)]
    linarith

private lemma exists_complex_sqrt (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  by_cases h : 0 ≤ w.im
  · exact ⟨sqrtUpper w, sqrtUpper_sq h⟩
  · exact ⟨sqrtLower w, sqrtLower_sq (le_of_not_ge h)⟩

private lemma YSet_surj {p : CP 7} (hp : p ∈ YSet) :
    ∃ (x : Fin 4 → ℂ) (hx : ECond x) (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0),
      phiCP hx u v huv = p := by
  refine Quotient.inductionOn p (fun z hp => ?_) hp
  have hY := (mem_YSet_iff z.2).mp hp
  rcases hY with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  by_cases hY0 : z.1 0 = 0 ∧ z.1 1 = 0 ∧ z.1 2 = 0 ∧ z.1 3 = 0
  · have hZne : z.1 4 ≠ 0 ∨ z.1 5 ≠ 0 ∨ z.1 6 ≠ 0 ∨ z.1 7 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact z.2 (funext fun i => by fin_cases i <;> simp [hY0, hall])
    have hfac : ∃ (x0 x1 w2 w3 : ℂ), (x0 ≠ 0 ∨ x1 ≠ 0) ∧ (w2 ≠ 0 ∨ w3 ≠ 0) ∧
        z.1 4 = x0 * w2 ∧ z.1 5 = x0 * w3 ∧ z.1 6 = x1 * w2 ∧ z.1 7 = x1 * w3 := by
      by_cases hz4 : z.1 4 ≠ 0
      · refine ⟨1, z.1 6 / z.1 4, z.1 4, z.1 5, Or.inl one_ne_zero, Or.inl hz4,
          by ring, by ring, by field_simp, ?_⟩
        field_simp; linear_combination h2
      · push Not at hz4
        have h56 : z.1 5 = 0 ∨ z.1 6 = 0 := by
          have : z.1 5 * z.1 6 = 0 := by rw [← h2, hz4]; ring
          exact mul_eq_zero.mp this
        rcases h56 with hz5 | hz6
        · have hz67 : z.1 6 ≠ 0 ∨ z.1 7 ≠ 0 := by
            rcases hZne with h | h | h | h
            · exact (h hz4).elim
            · exact (h hz5).elim
            · exact Or.inl h
            · exact Or.inr h
          exact ⟨0, 1, z.1 6, z.1 7, Or.inr one_ne_zero, hz67,
            by simp [hz4], by simp [hz5], by ring, by ring⟩
        · have hz57 : z.1 5 ≠ 0 ∨ z.1 7 ≠ 0 := by
            rcases hZne with h | h | h | h
            · exact (h hz4).elim
            · exact Or.inl h
            · exact (h hz6).elim
            · exact Or.inr h
          exact ⟨z.1 5, z.1 7, 0, 1, hz57, Or.inr one_ne_zero,
            by simp [hz4], by ring, by simp [hz6], by ring⟩
    rcases hfac with ⟨x0, x1, w2, w3, hx01, hw23, e4, e5, e6, e7⟩
    have hrel : (x0 ^ 2 + x1 ^ 2) * w3 ^ 2 = (x0 ^ 2 + 2 * x1 ^ 2) * w2 ^ 2 := by
      rw [e4, e5, e6, e7] at h3; linear_combination h3
    have hneA : x0 ^ 2 + x1 ^ 2 ≠ 0 ∨ x0 ^ 2 + 2 * x1 ^ 2 ≠ 0 := by
      by_contra h
      push Not at h
      have h1z : x1 = 0 := sq_eq_zero_imp (by linear_combination h.2 - h.1)
      have h0z : x0 = 0 := sq_eq_zero_imp (by rw [h1z] at h; simpa using h.1)
      exact hx01.elim (· h0z) (· h1z)
    have hmu : ∃ μ : ℂ, μ ≠ 0 ∧ w2 ^ 2 = μ * (x0 ^ 2 + x1 ^ 2) ∧
        w3 ^ 2 = μ * (x0 ^ 2 + 2 * x1 ^ 2) := by
      rcases hneA with hA | hB
      · have hw2 : w2 ≠ 0 := by
          intro hw20
          have hw30 : w3 = 0 := by
            rw [hw20] at hrel
            exact sq_eq_zero_imp ((mul_eq_zero.mp (by simpa using hrel)).resolve_left hA)
          exact hw23.elim (· hw20) (· hw30)
        refine ⟨w2 ^ 2 / (x0 ^ 2 + x1 ^ 2), div_ne_zero (pow_ne_zero 2 hw2) hA,
          by field_simp, by field_simp; linear_combination hrel⟩
      · have hw3 : w3 ≠ 0 := by
          intro hw30
          have hw20 : w2 = 0 := by
            rw [hw30] at hrel
            exact sq_eq_zero_imp ((mul_eq_zero.mp (by simpa using hrel.symm)).resolve_left hB)
          exact hw23.elim (· hw20) (· hw30)
        refine ⟨w3 ^ 2 / (x0 ^ 2 + 2 * x1 ^ 2), div_ne_zero (pow_ne_zero 2 hw3) hB,
          by field_simp; linear_combination -hrel, by field_simp⟩
    rcases hmu with ⟨μ, hμ, hw2sq, hw3sq⟩
    rcases exists_complex_sqrt μ with ⟨s, hs⟩
    have hsne : s ≠ 0 := fun h => hμ (by rw [← hs, h]; ring)
    let x : Fin 4 → ℂ := ![x0, x1, w2 / s, w3 / s]
    have hx : ECond x := by
      refine ⟨fun hx0 => hx01.elim (· (congrFun hx0 0)) (· (congrFun hx0 1)), ?_, ?_⟩
      · simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [div_pow, hs, hw2sq]; field_simp
      · simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [div_pow, hs, hw3sq]; field_simp
    refine ⟨x, hx, s, 0, Or.inl hsne, ?_⟩
    apply cpMk_eq_iff.mpr
    refine ⟨1, one_ne_zero, fun i => ?_⟩
    fin_cases i <;> simp [phiVec, x, hY0, e4, e5, e6, e7, hsne] <;> field_simp
  · have hY01 : z.1 0 ≠ 0 ∨ z.1 1 ≠ 0 := by
      by_contra h
      push Not at h
      have hz2 : z.1 2 = 0 := sq_eq_zero_imp (by rw [h0, h.1, h.2]; ring)
      have hz3 : z.1 3 = 0 := sq_eq_zero_imp (by rw [h1, h.1, h.2]; ring)
      exact hY0 ⟨h.1, h.2, hz2, hz3⟩
    have hx01_ex : ∃ x0 x1 : ℂ, (x0 ≠ 0 ∨ x1 ≠ 0) ∧
        x0 ^ 2 = z.1 0 ∧ x1 ^ 2 = z.1 1 ∧ x0 * x1 = z.1 2 := by
      by_cases hz0 : z.1 0 ≠ 0
      · rcases exists_complex_sqrt (z.1 0) with ⟨x0, hx0⟩
        have hx0ne : x0 ≠ 0 := fun h => hz0 (by rw [← hx0, h]; ring)
        refine ⟨x0, z.1 2 / x0, Or.inl hx0ne, hx0, ?_, by field_simp⟩
        rw [div_pow, hx0, h0]; field_simp
      · push Not at hz0
        have hz1 : z.1 1 ≠ 0 := hY01.resolve_left (not_not.mpr hz0)
        have hz2 : z.1 2 = 0 := sq_eq_zero_imp (by rw [h0, hz0]; ring)
        rcases exists_complex_sqrt (z.1 1) with ⟨x1, hx1⟩
        have hx1ne : x1 ≠ 0 := fun h => hz1 (by rw [← hx1, h]; ring)
        exact ⟨0, x1, Or.inr hx1ne, by simp [hz0], hx1, by simp [hz2]⟩
    rcases hx01_ex with ⟨x0, x1, hx01, e0, e1, e2⟩
    rcases exists_complex_sqrt (x0 ^ 2 + x1 ^ 2) with ⟨x2, hx2⟩
    rcases exists_complex_sqrt (x0 ^ 2 + 2 * x1 ^ 2) with ⟨x3', hx3'⟩
    have hprod_sq : (x2 * x3') ^ 2 = z.1 3 ^ 2 := by rw [mul_pow, hx2, hx3', e0, e1, h1]
    have hx3_ex : ∃ x3 : ℂ, x3 ^ 2 = x0 ^ 2 + 2 * x1 ^ 2 ∧ x2 * x3 = z.1 3 := by
      have : (x2 * x3' - z.1 3) * (x2 * x3' + z.1 3) = 0 := by linear_combination hprod_sq
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨x3', hx3', sub_eq_zero.mp h⟩
      · exact ⟨-x3', by rw [neg_sq, hx3'], by linear_combination -h⟩
    rcases hx3_ex with ⟨x3, hx3, e3⟩
    let x : Fin 4 → ℂ := ![x0, x1, x2, x3]
    have hx : ECond x := ⟨fun hx0 => hx01.elim (· (congrFun hx0 0)) (· (congrFun hx0 1)),
      by simp [x, hx2], by simp [x, hx3]⟩
    have hα : ∃ α : ℂ, z.1 4 = α * x0 ∧ z.1 6 = α * x1 := by
      rcases hx01 with hx0ne | hx1ne
      · refine ⟨z.1 4 / x0, by field_simp, ?_⟩
        rw [← e0, ← e2] at h4
        have : x0 * (x0 * z.1 6 - x1 * z.1 4) = 0 := by linear_combination h4
        have hlin : x0 * z.1 6 = x1 * z.1 4 :=
          sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx0ne)
        field_simp; linear_combination hlin
      · refine ⟨z.1 6 / x1, ?_, by field_simp⟩
        rw [← e1, ← e2] at h6
        have : x1 * (x0 * z.1 6 - x1 * z.1 4) = 0 := by linear_combination h6
        have hlin : x0 * z.1 6 = x1 * z.1 4 :=
          sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx1ne)
        field_simp; linear_combination -hlin
    have hβ : ∃ β : ℂ, z.1 5 = β * x0 ∧ z.1 7 = β * x1 := by
      rcases hx01 with hx0ne | hx1ne
      · refine ⟨z.1 5 / x0, by field_simp, ?_⟩
        rw [← e0, ← e2] at h5
        have : x0 * (x0 * z.1 7 - x1 * z.1 5) = 0 := by linear_combination h5
        have hlin : x0 * z.1 7 = x1 * z.1 5 :=
          sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx0ne)
        field_simp; linear_combination hlin
      · refine ⟨z.1 7 / x1, ?_, by field_simp⟩
        rw [← e1, ← e2] at h7
        have : x1 * (x0 * z.1 7 - x1 * z.1 5) = 0 := by linear_combination h7
        have hlin : x0 * z.1 7 = x1 * z.1 5 :=
          sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx1ne)
        field_simp; linear_combination -hlin
    rcases hα with ⟨α, hα4, hα6⟩
    rcases hβ with ⟨β, hβ5, hβ7⟩
    have hαβ : x3 * α = x2 * β := by
      have h23 := ECond_x23_ne_zero hx
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at h23
      rcases h23 with hx2ne | hx3ne
      · rcases hx01 with hx0ne | hx1ne
        · rw [← e3, ← e0, ← e1, ← hx2, hα4, hβ5] at h8
          have : x0 * x2 * (x3 * α - x2 * β) = 0 := by linear_combination h8
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hx0ne hx2ne))
        · rw [← e3, ← e0, ← e1, ← hx2, hα6, hβ7] at h9
          have : x1 * x2 * (x3 * α - x2 * β) = 0 := by linear_combination h9
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hx1ne hx2ne))
      · rcases hx01 with hx0ne | hx1ne
        · rw [← e3, ← e0, ← e1, ← hx3, hα4, hβ5] at h10
          have : x0 * x3 * (x2 * β - x3 * α) = 0 := by linear_combination h10
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hx0ne hx3ne))).symm
        · rw [← e3, ← e0, ← e1, ← hx3, hα6, hβ7] at h11
          have : x1 * x3 * (x2 * β - x3 * α) = 0 := by linear_combination h11
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hx1ne hx3ne))).symm
    have hu_ex : ∃ u : ℂ, α = x2 * u ∧ β = x3 * u := by
      have h23 := ECond_x23_ne_zero hx
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at h23
      rcases h23 with hx2ne | hx3ne
      · exact ⟨α / x2, by field_simp, by field_simp; linear_combination -hαβ⟩
      · exact ⟨β / x3, by field_simp; linear_combination hαβ, by field_simp⟩
    rcases hu_ex with ⟨u, hαu, hβu⟩
    refine ⟨x, hx, u, 1, Or.inr one_ne_zero, ?_⟩
    apply cpMk_eq_iff.mpr
    refine ⟨1, one_ne_zero, fun i => ?_⟩
    fin_cases i <;>
      simp [phiVec, x, e0, e1, e2, e3, hα4, hα6, hβ5, hβ7, hαu, hβu] <;> ring

private lemma XSet_surj {p : CP 7} (hp : p ∈ XSet) :
    ∃ (x : Fin 4 → ℂ) (hx : ECond x), phiX hx = p := by
  rcases YSet_surj (XSet_sub_YSet hp) with ⟨x, hx, u, v, huv, rfl⟩
  have ⟨_, hX⟩ := (mem_XSet_iff _).mp hp
  have hv : v ≠ 0 := by
    intro hv0
    have hD : phiCP hx u v huv ∈ DSet := (mem_DSet_iff _).mpr (Or.inl (by simp [phiVec, hv0]))
    exact (XSet_sub_USet hp).2 hD
  have huv_sq : u ^ 2 = v ^ 2 := by
    rcases ECond_x01_ne_zero hx with h0 | h1 <;> rcases ECond_x23_ne_zero hx with h2 | h3
    · have hX1 := hX.1; simp only [phiVec] at hX1
      have : x 0 ^ 2 * x 2 ^ 2 * (u ^ 2 - v ^ 2) = 0 := by
        linear_combination hX1 + (x 0 ^ 2 * v ^ 2) * hx.2.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h2)))
    · have hX2 := hX.2.1; simp only [phiVec] at hX2
      have : x 0 ^ 2 * x 3 ^ 2 * (u ^ 2 - v ^ 2) = 0 := by
        linear_combination hX2 + (x 0 ^ 2 * v ^ 2) * hx.2.2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h3)))
    · have hX3 := hX.2.2.1; simp only [phiVec] at hX3
      have : x 1 ^ 2 * x 2 ^ 2 * (u ^ 2 - v ^ 2) = 0 := by
        linear_combination hX3 + (x 1 ^ 2 * v ^ 2) * hx.2.1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)))
    · have hX4 := hX.2.2.2; simp only [phiVec] at hX4
      have : x 1 ^ 2 * x 3 ^ 2 * (u ^ 2 - v ^ 2) = 0 := by
        linear_combination hX4 + (x 1 ^ 2 * v ^ 2) * hx.2.2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h3)))
  have huv_pm : u = v ∨ u = -v := by
    have : (u - v) * (u + v) = 0 := by linear_combination huv_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  rcases huv_pm with rfl | rfl
  · refine ⟨x, hx, ?_⟩
    apply cpMk_eq_iff.mpr
    exact ⟨u, hv, fun i => by fin_cases i <;> simp [phiVec] <;> ring⟩
  · refine ⟨tauE x, ECond_tauE hx, ?_⟩
    apply cpMk_eq_iff.mpr
    exact ⟨v, hv, fun i => by fin_cases i <;> simp [phiVec, tauE] <;> ring⟩

/-! ### Section 3: Connectedness of `XSet` and `YSet` -/

private def xBase : Fin 4 → ℂ := ![1, 0, 1, 1]

private lemma ECond_xBase : ECond xBase :=
  ⟨fun h => one_ne_zero (congrFun h 0), by simp [xBase], by simp [xBase]⟩

private lemma joined_in_XSet_of_curve {γ : ℝ → Fin 4 → ℂ}
    (hγ_cont : Continuous γ) (hγ_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, ECond (γ t))
    {p q : CP 7} (hp : phiX (hγ_E 0 (by norm_num)) = p)
    (hq : phiX (hγ_E 1 (by norm_num)) = q) :
    JoinedIn XSet p q := by
  let f : unitInterval → CP 7 := fun t => phiX (hγ_E t.1 t.2)
  have hf_cont : Continuous f :=
    continuous_quot_mk.comp ((continuous_phiVec (hγ_cont.comp continuous_subtype_val)
      continuous_const continuous_const).subtype_mk _)
  refine ⟨⟨⟨f, hf_cont⟩, hp, hq⟩, fun t => phiX_mem_XSet (hγ_E t.1 t.2)⟩

private lemma joined_signs_to_base (ε₂ ε₃ : ℂ) (h₂ : ε₂ ^ 2 = 1) (h₃ : ε₃ ^ 2 = 1)
    (hx : ECond ![1, 0, ε₂, ε₃]) :
    JoinedIn XSet (phiX hx) (phiX ECond_xBase) := by
  have hpm2 : ε₂ = 1 ∨ ε₂ = -1 := by
    have : (ε₂ - 1) * (ε₂ + 1) = 0 := by linear_combination h₂
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  have hpm3 : ε₃ = 1 ∨ ε₃ = -1 := by
    have : (ε₃ - 1) * (ε₃ + 1) = 0 := by linear_combination h₃
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  have h_mm : ECond ![1, 0, -1, -1] := ⟨fun h => one_ne_zero (congrFun h 0), by simp, by simp⟩
  have h_pm : ECond ![1, 0, 1, -1] := ⟨fun h => one_ne_zero (congrFun h 0), by simp, by simp⟩
  have h_mp : ECond ![1, 0, -1, 1] := ⟨fun h => one_ne_zero (congrFun h 0), by simp, by simp⟩
  have h_pp_mm : JoinedIn XSet (phiX ECond_xBase) (phiX h_mm) := by
    let γ : ℝ → Fin 4 → ℂ := fun t =>
      ![(Real.cos (Real.pi * t) : ℂ), (Real.sin (Real.pi * t) : ℂ), 1,
        (Real.sqrt (1 + Real.sin (Real.pi * t) ^ 2) : ℂ)]
    have hγ_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, ECond (γ t) := fun t _ => by
      refine ⟨fun h => one_ne_zero (congrFun h 2), ?_, ?_⟩
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        norm_cast; rw [Real.cos_sq_add_sin_sq]; norm_num
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        norm_cast; rw [Real.sq_sqrt (by positivity)]
        nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    refine joined_in_XSet_of_curve (by
      refine continuous_pi fun i => ?_
      fin_cases i <;>
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] <;>
        fun_prop) hγ_E ?_ ?_
    · apply cpMk_eq_iff.mpr
      exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, xBase]⟩
    · apply cpMk_eq_iff.mpr
      exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, Real.cos_pi, Real.sin_pi]⟩
  have h_pp_pm : JoinedIn XSet (phiX ECond_xBase) (phiX h_pm) := by
    let γ : ℝ → Fin 4 → ℂ := fun t =>
      ![1, Complex.I * ((Real.sin (Real.pi * t) / Real.sqrt 2 : ℝ) : ℂ),
        (Real.sqrt (1 - Real.sin (Real.pi * t) ^ 2 / 2) : ℂ),
        (Real.cos (Real.pi * t) : ℂ)]
    have hγ_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, ECond (γ t) := fun t _ => by
      have hs2 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hpos : 0 ≤ 1 - Real.sin (Real.pi * t) ^ 2 / 2 := by linarith
      refine ⟨fun h => one_ne_zero (congrFun h 0), ?_, ?_⟩
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [mul_pow, Complex.I_sq, neg_one_mul]
        norm_cast
        rw [Real.sq_sqrt hpos, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [mul_pow, Complex.I_sq, neg_one_mul]
        norm_cast
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    refine joined_in_XSet_of_curve (by
      refine continuous_pi fun i => ?_
      fin_cases i <;>
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] <;>
        fun_prop) hγ_E ?_ ?_
    · apply cpMk_eq_iff.mpr
      exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, xBase]⟩
    · apply cpMk_eq_iff.mpr
      exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, Real.cos_pi, Real.sin_pi]⟩
  have h_pm_mp : JoinedIn XSet (phiX h_pm) (phiX h_mp) := by
    let γ : ℝ → Fin 4 → ℂ := fun t =>
      ![(Real.cos (Real.pi * t) : ℂ), (Real.sin (Real.pi * t) : ℂ), 1,
        -((Real.sqrt (1 + Real.sin (Real.pi * t) ^ 2) : ℝ) : ℂ)]
    have hγ_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, ECond (γ t) := fun t _ => by
      refine ⟨fun h => one_ne_zero (congrFun h 2), ?_, ?_⟩
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        norm_cast; rw [Real.cos_sq_add_sin_sq]; norm_num
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [neg_sq]; norm_cast; rw [Real.sq_sqrt (by positivity)]
        nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    refine joined_in_XSet_of_curve (by
      refine continuous_pi fun i => ?_
      fin_cases i <;>
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] <;>
        fun_prop) hγ_E ?_ ?_
    · apply cpMk_eq_iff.mpr
      exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ]⟩
    · apply cpMk_eq_iff.mpr
      exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, Real.cos_pi, Real.sin_pi]⟩
  rcases hpm2 with rfl | rfl <;> rcases hpm3 with rfl | rfl
  · exact JoinedIn.refl (phiX_mem_XSet ECond_xBase)
  · exact h_pp_pm.symm
  · exact (h_pp_pm.trans h_pm_mp).symm
  · exact h_pp_mm.symm

private lemma XSet_isPathConnected : IsPathConnected XSet := by
  refine ⟨phiX ECond_xBase, phiX_mem_XSet ECond_xBase, fun p hp => ?_⟩
  rcases XSet_surj hp with ⟨x, hx, rfl⟩
  have join_from_one : ∀ (t x2 x3 : ℂ) (h : ECond ![1, t, x2, x3]),
      JoinedIn XSet (phiX h) (phiX ECond_xBase) := by
    intro t x2 x3 h
    have hx2_sq : x2 ^ 2 = 1 + t ^ 2 := by simpa using h.2.1.symm
    have hx3_sq : x3 ^ 2 = 1 + 2 * t ^ 2 := by simpa using h.2.2.symm
    by_cases hsign : 0 ≤ t.re * t.im
    · have hs2 : sqrtUpper (1 + t ^ 2) ^ 2 = 1 + t ^ 2 :=
        sqrtUpper_sq (by simp [sq, Complex.mul_im]; nlinarith)
      have hs3 : sqrtUpper (1 + 2 * t ^ 2) ^ 2 = 1 + 2 * t ^ 2 :=
        sqrtUpper_sq (by simp [sq, Complex.mul_im]; nlinarith)
      have hε2 : ∃ ε₂ : ℂ, ε₂ ^ 2 = 1 ∧ x2 = ε₂ * sqrtUpper (1 + t ^ 2) := by
        have : (x2 - sqrtUpper (1 + t ^ 2)) * (x2 + sqrtUpper (1 + t ^ 2)) = 0 := by
          linear_combination hx2_sq - hs2
        rcases mul_eq_zero.mp this with he | he
        · exact ⟨1, by ring, by linear_combination he⟩
        · exact ⟨-1, by ring, by linear_combination he⟩
      have hε3 : ∃ ε₃ : ℂ, ε₃ ^ 2 = 1 ∧ x3 = ε₃ * sqrtUpper (1 + 2 * t ^ 2) := by
        have : (x3 - sqrtUpper (1 + 2 * t ^ 2)) * (x3 + sqrtUpper (1 + 2 * t ^ 2)) = 0 := by
          linear_combination hx3_sq - hs3
        rcases mul_eq_zero.mp this with he | he
        · exact ⟨1, by ring, by linear_combination he⟩
        · exact ⟨-1, by ring, by linear_combination he⟩
      rcases hε2 with ⟨ε₂, hε2sq, rfl⟩
      rcases hε3 with ⟨ε₃, hε3sq, rfl⟩
      let γ : ℝ → Fin 4 → ℂ := fun s =>
        ![1, ((1 - s : ℝ) : ℂ) * t,
          ε₂ * sqrtUpper (1 + (((1 - s : ℝ) : ℂ) * t) ^ 2),
          ε₃ * sqrtUpper (1 + 2 * (((1 - s : ℝ) : ℂ) * t) ^ 2)]
      have hγ_E : ∀ s ∈ Set.Icc (0 : ℝ) 1, ECond (γ s) := fun s _ => by
        refine ⟨fun hz => one_ne_zero (congrFun hz 0), ?_, ?_⟩
        · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
          rw [mul_pow ε₂, hε2sq, one_mul, sqrtUpper_sq]
          · ring
          · simp [sq, Complex.mul_im, Complex.mul_re]; nlinarith [sq_nonneg (1 - s)]
        · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
          rw [mul_pow ε₃, hε3sq, one_mul, sqrtUpper_sq]
          · ring
          · simp [sq, Complex.mul_im, Complex.mul_re]; nlinarith [sq_nonneg (1 - s)]
      have h_end : ECond ![1, 0, ε₂, ε₃] :=
        ⟨fun hz => one_ne_zero (congrFun hz 0), by simp [hε2sq], by simp [hε3sq]⟩
      have hj1 : JoinedIn XSet (phiX h) (phiX h_end) := by
        refine joined_in_XSet_of_curve (by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_const
          · change Continuous (fun s : ℝ => ((1 - s : ℝ) : ℂ) * t); fun_prop
          · change Continuous (fun s : ℝ =>
              ε₂ * sqrtUpper (1 + (((1 - s : ℝ) : ℂ) * t) ^ 2))
            exact continuous_const.mul (continuous_sqrtUpper.comp (by fun_prop))
          · change Continuous (fun s : ℝ =>
              ε₃ * sqrtUpper (1 + 2 * (((1 - s : ℝ) : ℂ) * t) ^ 2))
            exact continuous_const.mul (continuous_sqrtUpper.comp (by fun_prop))) hγ_E ?_ ?_
        · apply cpMk_eq_iff.mpr
          exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ]⟩
        · apply cpMk_eq_iff.mpr
          have hs1 : sqrtUpper 1 = 1 := by apply Complex.ext <;> simp [sqrtUpper]
          exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, hs1]⟩
      exact hj1.trans (joined_signs_to_base ε₂ ε₃ hε2sq hε3sq h_end)
    · have hsign' : t.re * t.im ≤ 0 := le_of_not_ge hsign
      have hs2 : sqrtLower (1 + t ^ 2) ^ 2 = 1 + t ^ 2 :=
        sqrtLower_sq (by simp [sq, Complex.mul_im]; nlinarith)
      have hs3 : sqrtLower (1 + 2 * t ^ 2) ^ 2 = 1 + 2 * t ^ 2 :=
        sqrtLower_sq (by simp [sq, Complex.mul_im]; nlinarith)
      have hε2 : ∃ ε₂ : ℂ, ε₂ ^ 2 = 1 ∧ x2 = ε₂ * sqrtLower (1 + t ^ 2) := by
        have : (x2 - sqrtLower (1 + t ^ 2)) * (x2 + sqrtLower (1 + t ^ 2)) = 0 := by
          linear_combination hx2_sq - hs2
        rcases mul_eq_zero.mp this with he | he
        · exact ⟨1, by ring, by linear_combination he⟩
        · exact ⟨-1, by ring, by linear_combination he⟩
      have hε3 : ∃ ε₃ : ℂ, ε₃ ^ 2 = 1 ∧ x3 = ε₃ * sqrtLower (1 + 2 * t ^ 2) := by
        have : (x3 - sqrtLower (1 + 2 * t ^ 2)) * (x3 + sqrtLower (1 + 2 * t ^ 2)) = 0 := by
          linear_combination hx3_sq - hs3
        rcases mul_eq_zero.mp this with he | he
        · exact ⟨1, by ring, by linear_combination he⟩
        · exact ⟨-1, by ring, by linear_combination he⟩
      rcases hε2 with ⟨ε₂, hε2sq, rfl⟩
      rcases hε3 with ⟨ε₃, hε3sq, rfl⟩
      let γ : ℝ → Fin 4 → ℂ := fun s =>
        ![1, ((1 - s : ℝ) : ℂ) * t,
          ε₂ * sqrtLower (1 + (((1 - s : ℝ) : ℂ) * t) ^ 2),
          ε₃ * sqrtLower (1 + 2 * (((1 - s : ℝ) : ℂ) * t) ^ 2)]
      have hγ_E : ∀ s ∈ Set.Icc (0 : ℝ) 1, ECond (γ s) := fun s _ => by
        refine ⟨fun hz => one_ne_zero (congrFun hz 0), ?_, ?_⟩
        · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
          rw [mul_pow ε₂, hε2sq, one_mul, sqrtLower_sq]
          · ring
          · simp [sq, Complex.mul_im, Complex.mul_re]; nlinarith [sq_nonneg (1 - s)]
        · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
          rw [mul_pow ε₃, hε3sq, one_mul, sqrtLower_sq]
          · ring
          · simp [sq, Complex.mul_im, Complex.mul_re]; nlinarith [sq_nonneg (1 - s)]
      have h_end : ECond ![1, 0, ε₂, ε₃] :=
        ⟨fun hz => one_ne_zero (congrFun hz 0), by simp [hε2sq], by simp [hε3sq]⟩
      have hj1 : JoinedIn XSet (phiX h) (phiX h_end) := by
        refine joined_in_XSet_of_curve (by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_const
          · change Continuous (fun s : ℝ => ((1 - s : ℝ) : ℂ) * t); fun_prop
          · change Continuous (fun s : ℝ =>
              ε₂ * sqrtLower (1 + (((1 - s : ℝ) : ℂ) * t) ^ 2))
            exact continuous_const.mul (continuous_sqrtLower.comp (by fun_prop))
          · change Continuous (fun s : ℝ =>
              ε₃ * sqrtLower (1 + 2 * (((1 - s : ℝ) : ℂ) * t) ^ 2))
            exact continuous_const.mul (continuous_sqrtLower.comp (by fun_prop))) hγ_E ?_ ?_
        · apply cpMk_eq_iff.mpr
          exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ]⟩
        · apply cpMk_eq_iff.mpr
          have hs1 : sqrtLower 1 = 1 := by apply Complex.ext <;> simp [sqrtLower]
          exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [phiVec, γ, hs1]⟩
      exact hj1.trans (joined_signs_to_base ε₂ ε₃ hε2sq hε3sq h_end)
  by_cases hx0 : x 0 ≠ 0
  · let t := x 1 / x 0
    let x2 := x 2 / x 0
    let x3 := x 3 / x 0
    have h1 : ECond ![1, t, x2, x3] := by
      refine ⟨fun hz => one_ne_zero (congrFun hz 0), ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, t, x2]
        rw [div_pow, div_pow, ← hx.2.1]; field_simp
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, t, x3]
        rw [div_pow, div_pow, ← hx.2.2]; field_simp
    have heq : phiX h1 = phiX hx := by
      apply cpMk_eq_iff.mpr
      exact ⟨x 0 ^ 2, pow_ne_zero 2 hx0, fun i => by
        fin_cases i <;> simp [phiVec, t, x2, x3] <;> field_simp⟩
    rw [← heq]
    exact (join_from_one t x2 x3 h1).symm
  · push Not at hx0
    have hx1 : x 1 ≠ 0 := (ECond_x01_ne_zero hx).resolve_left (not_not.mpr hx0)
    let x2 := x 2 / x 1
    let x3 := x 3 / x 1
    have hx2_sq : x2 ^ 2 = 1 := by
      have h1 := hx.2.1; rw [hx0] at h1
      simp only [x2, div_pow]; rw [← h1]; field_simp; ring
    have hx3_sq : x3 ^ 2 = 2 := by
      have h1 := hx.2.2; rw [hx0] at h1
      simp only [x3, div_pow]; rw [← h1]; field_simp; ring
    have hε3 : ∃ ε₃ : ℂ, ε₃ ^ 2 = 1 ∧ x3 = ε₃ * (Real.sqrt 2 : ℂ) := by
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have : (x3 - (Real.sqrt 2 : ℂ)) * (x3 + (Real.sqrt 2 : ℂ)) = 0 := by
        linear_combination hx3_sq - hs2
      rcases mul_eq_zero.mp this with he | he
      · exact ⟨1, by ring, by linear_combination he⟩
      · exact ⟨-1, by ring, by linear_combination he⟩
    rcases hε3 with ⟨ε₃, hε3sq, hx3eq⟩
    let γ : ℝ → Fin 4 → ℂ := fun s =>
      ![(s : ℂ), 1, x2 * (Real.sqrt (1 + s ^ 2) : ℂ), ε₃ * (Real.sqrt (2 + s ^ 2) : ℂ)]
    have hγ_E : ∀ s ∈ Set.Icc (0 : ℝ) 1, ECond (γ s) := fun s _ => by
      refine ⟨fun hz => one_ne_zero (congrFun hz 1), ?_, ?_⟩
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [mul_pow, hx2_sq, one_mul]
        norm_cast; rw [Real.sq_sqrt (by positivity)]; ring
      · simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        rw [mul_pow, hε3sq, one_mul]
        norm_cast; rw [Real.sq_sqrt (by positivity)]; ring
    have h_end : ECond ![1, 1, x2 * (Real.sqrt 2 : ℂ), ε₃ * (Real.sqrt 3 : ℂ)] := by
      have := hγ_E 1 (by norm_num)
      simpa [γ, Complex.ofReal_one, show (1 : ℝ) + 1 = 2 by norm_num,
        show (2 : ℝ) + 1 = 3 by norm_num] using this
    have hj1 : JoinedIn XSet (phiX hx) (phiX h_end) := by
      refine joined_in_XSet_of_curve (by
        refine continuous_pi fun i => ?_
        fin_cases i <;>
          simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
            cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] <;>
          fun_prop) hγ_E ?_ ?_
      · apply cpMk_eq_iff.mpr
        refine ⟨x 1 ^ 2, pow_ne_zero 2 hx1, fun i => ?_⟩
        fin_cases i <;> simp only [phiVec, γ, hx0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        · simp
        · simp
        · simp
        · have h10 : (1 : ℝ) + 0 ^ 2 = 1 := by norm_num
          have h20 : (2 : ℝ) + 0 ^ 2 = 2 := by norm_num
          rw [h10, h20, Real.sqrt_one, Complex.ofReal_one, mul_one, mul_one, ← hx3eq]
          simp only [x2, x3]; field_simp
        · simp
        · simp
        · rw [show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, Real.sqrt_one, Complex.ofReal_one,
            mul_one, one_mul, mul_one]
          simp only [x2]; field_simp
        · rw [show (2 : ℝ) + 0 ^ 2 = 2 by norm_num, one_mul, mul_one, ← hx3eq]
          simp only [x3]; field_simp
      · apply cpMk_eq_iff.mpr
        refine ⟨1, one_ne_zero, fun i => ?_⟩
        fin_cases i <;> simp [phiVec, γ, show (1 : ℝ) + 1 = 2 by norm_num,
          show (2 : ℝ) + 1 = 3 by norm_num]
    exact (hj1.trans (join_from_one 1 _ _ h_end)).symm

private lemma XSet_isConnected : IsConnected XSet :=
  XSet_isPathConnected.isConnected

private lemma YSet_isPathConnected : IsPathConnected YSet := by
  refine ⟨phiX ECond_xBase, XSet_sub_YSet (phiX_mem_XSet ECond_xBase), fun p hp => ?_⟩
  rcases YSet_surj hp with ⟨x, hx, u, v, huv, rfl⟩
  have join_uv : ∀ (u₁ v₁ u₂ v₂ : ℂ) (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0),
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t : ℝ) : ℂ) * u₁ + (t : ℂ) * u₂ ≠ 0 ∨
        ((1 - t : ℝ) : ℂ) * v₁ + (t : ℂ) * v₂ ≠ 0) →
      JoinedIn YSet (phiCP hx u₁ v₁ h₁) (phiCP hx u₂ v₂ h₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hseg
    let f : unitInterval → CP 7 := fun t =>
      phiCP hx (((1 - t.1 : ℝ) : ℂ) * u₁ + (t.1 : ℂ) * u₂)
        (((1 - t.1 : ℝ) : ℂ) * v₁ + (t.1 : ℂ) * v₂) (hseg t.1 t.2)
    have hf_cont : Continuous f :=
      continuous_quot_mk.comp ((continuous_phiVec continuous_const (by fun_prop) (by
        fun_prop)).subtype_mk _)
    refine ⟨⟨⟨f, hf_cont⟩, ?_, ?_⟩, fun t => phiCP_mem_YSet hx _ _ (hseg t.1 t.2)⟩
    · apply cpMk_eq_iff.mpr; exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [f, phiVec]⟩
    · apply cpMk_eq_iff.mpr; exact ⟨1, one_ne_zero, fun i => by fin_cases i <;> simp [f, phiVec]⟩
  have hj_to_X : JoinedIn YSet (phiCP hx u v huv) (phiX hx) := by
    rcases huv with hu | hv
    · have h1 := join_uv u v u 1 (Or.inl hu) (Or.inl hu) fun t _ => Or.inl (by
        have : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * u = u := by push_cast; ring
        rw [this]; exact hu)
      have h2 := join_uv u 1 1 1 (Or.inl hu) (Or.inl one_ne_zero) fun t _ => Or.inr (by
        have : ((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * 1 = 1 := by push_cast; ring
        rw [this]; exact one_ne_zero)
      exact h1.trans h2
    · have h1 := join_uv u v 1 v (Or.inr hv) (Or.inr hv) fun t _ => Or.inr (by
        have : ((1 - t : ℝ) : ℂ) * v + (t : ℂ) * v = v := by push_cast; ring
        rw [this]; exact hv)
      have h2 := join_uv 1 v 1 1 (Or.inr hv) (Or.inl one_ne_zero) fun t _ => Or.inl (by
        have : ((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * 1 = 1 := by push_cast; ring
        rw [this]; exact one_ne_zero)
      exact h1.trans h2
  have hj_in_X : JoinedIn XSet (phiX ECond_xBase) (phiX hx) :=
    XSet_isPathConnected.joinedIn _ (phiX_mem_XSet ECond_xBase) _ (phiX_mem_XSet hx)
  exact (hj_in_X.mono XSet_sub_YSet).trans hj_to_X.symm

private lemma YSet_isConnected : IsConnected YSet :=
  YSet_isPathConnected.isConnected

/-! ### Section 4: Smoothness of `YSet` (dim 2) and `XSet` (dim 1) -/

private lemma matrix_rank_eq_of_submatrix_det_ne_zero {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (cols : Fin m → Fin N) (hdet : (A.submatrix id cols).det ≠ 0) :
    A.rank = m := by
  let B : Matrix (Fin m) (Fin m) ℂ := A.submatrix id cols
  let P : Matrix (Fin N) (Fin m) ℂ := Matrix.of fun j k => if j = cols k then 1 else 0
  have hAP : A * P = B := by
    ext i k
    simp [Matrix.mul_apply, P, B]
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  rcases hunit with ⟨u, hu⟩
  have hrange : LinearMap.range A.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨P.mulVec (((u⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ).mulVec v),
      ?_⟩
    change A.mulVec (P.mulVec
      (((u⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ).mulVec v)) = v
    rw [Matrix.mulVec_mulVec, hAP, ← hu, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_fin_fun]

private lemma det_fin_last_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : ∀ i : Fin n, M i.castSucc (Fin.last n) = 0) :
    M.det = M (Fin.last n) (Fin.last n) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_castSucc]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last,
    show (-1 : ℂ) ^ (n + n) = 1 by rw [← two_mul, pow_mul, neg_one_sq, one_pow],
    one_mul, Fin.succAbove_last]

/-- Fast block-triangular `5 × 5` determinant formula. -/
private lemma det_fin5_block (B : Matrix (Fin 5) (Fin 5) ℂ)
    (h02 : B 0 2 = 0) (h03 : B 0 3 = 0) (h04 : B 0 4 = 0)
    (h12 : B 1 2 = 0) (h13 : B 1 3 = 0) (h14 : B 1 4 = 0)
    (h23 : B 2 3 = 0) (h24 : B 2 4 = 0)
    (h34 : B 3 4 = 0) :
    B.det = (B 0 0 * B 1 1 - B 0 1 * B 1 0) * B 2 2 * B 3 3 * B 4 4 := by
  rw [det_fin_last_zero B (fun i => by fin_cases i; exact h04; exact h14; exact h24; exact h34)]
  rw [det_fin_last_zero (B.submatrix Fin.castSucc Fin.castSucc)
    (fun i => by fin_cases i; exact h03; exact h13; exact h23)]
  rw [det_fin_last_zero ((B.submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc
    Fin.castSucc)
    (fun i => by fin_cases i; exact h02; exact h12)]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  change B 4 4 * (B 3 3 * (B 2 2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0))) = _
  ring

/-- Fast block-triangular `6 × 6` determinant formula. -/
private lemma det_fin6_block (B : Matrix (Fin 6) (Fin 6) ℂ)
    (h02 : B 0 2 = 0) (h03 : B 0 3 = 0) (h04 : B 0 4 = 0) (h05 : B 0 5 = 0)
    (h12 : B 1 2 = 0) (h13 : B 1 3 = 0) (h14 : B 1 4 = 0) (h15 : B 1 5 = 0)
    (h23 : B 2 3 = 0) (h24 : B 2 4 = 0) (h25 : B 2 5 = 0)
    (h34 : B 3 4 = 0) (h35 : B 3 5 = 0)
    (h45 : B 4 5 = 0) :
    B.det = (B 0 0 * B 1 1 - B 0 1 * B 1 0) * B 2 2 * B 3 3 * B 4 4 * B 5 5 := by
  rw [det_fin_last_zero B
    (fun i => by fin_cases i; exact h05; exact h15; exact h25; exact h35; exact h45)]
  rw [det_fin5_block (B.submatrix Fin.castSucc Fin.castSucc) h02 h03 h04 h12 h13 h14 h23 h24 h34]
  simp only [Matrix.submatrix_apply]
  change B 5 5 * ((B 0 0 * B 1 1 - B 0 1 * B 1 0) * B 2 2 * B 3 3 * B 4 4) = _
  ring

private lemma affineChart_eq_cpMk {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0)
    (k : Fin (N + 1)) (hk : z k ≠ 0) :
    affineChart k (fun j : Fin N => z (k.succAbove j) / z k) = cpMk z hz := by
  apply cpMk_eq_iff.mpr
  refine ⟨z k, hk, fun i => ?_⟩
  by_cases hik : i = k
  · subst hik
    simp [Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    rw [Fin.insertNth_apply_succAbove]
    field_simp

private lemma insertNth0 (w : Fin 7 → ℂ) :
    Fin.insertNth (α := fun _ => ℂ) (0 : Fin 8) 1 w = ![1, w 0, w 1, w 2, w 3, w 4, w 5, w 6] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth1 (w : Fin 7 → ℂ) :
    Fin.insertNth (α := fun _ => ℂ) (1 : Fin 8) 1 w = ![w 0, 1, w 1, w 2, w 3, w 4, w 5, w 6] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth4 (w : Fin 7 → ℂ) :
    Fin.insertNth (α := fun _ => ℂ) (4 : Fin 8) 1 w = ![w 0, w 1, w 2, w 3, 1, w 4, w 5, w 6] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth5 (w : Fin 7 → ℂ) :
    Fin.insertNth (α := fun _ => ℂ) (5 : Fin 8) 1 w = ![w 0, w 1, w 2, w 3, w 4, 1, w 5, w 6] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth6 (w : Fin 7 → ℂ) :
    Fin.insertNth (α := fun _ => ℂ) (6 : Fin 8) 1 w = ![w 0, w 1, w 2, w 3, w 4, w 5, 1, w 6] := by
  ext i; fin_cases i <;> rfl

private lemma insertNth7 (w : Fin 7 → ℂ) :
    Fin.insertNth (α := fun _ => ℂ) (7 : Fin 8) 1 w = ![w 0, w 1, w 2, w 3, w 4, w 5, w 6, 1] := by
  ext i; fin_cases i <;> rfl

private lemma eval_pderiv_X_fin7 (a : Fin 7 → ℂ) (i j : Fin 7) :
    MvPolynomial.eval a (MvPolynomial.pderiv j (X i : MvPolynomial (Fin 7) ℂ)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [pderiv_X_self]
  · simp [pderiv_X_of_ne h, h]

private lemma pderiv_two_fin7 (j : Fin 7) :
    MvPolynomial.pderiv j (2 : MvPolynomial (Fin 7) ℂ) = 0 := by
  rw [show (2 : MvPolynomial (Fin 7) ℂ) = C 2 from (map_ofNat C 2).symm, pderiv_C]

private lemma pderiv_ofNat_fin7 (j : Fin 7) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv j (OfNat.ofNat n : MvPolynomial (Fin 7) ℂ) = 0 := by
  rw [show (OfNat.ofNat n : MvPolynomial (Fin 7) ℂ) = C (OfNat.ofNat n) from (map_ofNat C n).symm,
    pderiv_C]

private lemma YSet_smooth_chart0 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ YSet) (hz0 : z.1 0 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((0 : Fin 8).succAbove j) / z.1 0
  have hap : affineChart 0 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 0 hz0
  have haY : YCond (Fin.insertNth (α := fun _ => ℂ) 0 1 a) := by
    have : affineChart 0 a ∈ YSet := (by rw [hap]; exact hp)
    exact (mem_YSet_iff _).mp this
  rw [insertNth0] at haY
  by_cases h1a : 1 + a 0 ≠ 0
  · -- Chart 0a: Y0 = 1, 1 + y1 ≠ 0
    let h : MvPolynomial (Fin 7) ℂ := 1 + X 0
    let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (1 + X 0) * (1 + 2 * X 0),
        X 2 * X 3 - (1 + X 0) * X 4,
        X 5 - X 1 * X 3,
        X 6 - X 1 * X 4]
    refine ⟨0, a, h, g, hap, by simpa [h] using h1a, ?_, ?_⟩
    · intro w hw
      have hw' : 1 + w 0 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 0 1 w) from
        mem_YSet_iff _, insertNth0]
      constructor
      · intro hYw i
        rcases hYw with ⟨e0, e1, _, _, e4, e5, _, _, e8, _, _, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination e8
        · linear_combination e4
        · linear_combination e5
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (1 + w 0) * (1 + 2 * w 0) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 2 * w 3 = (1 + w 0) * w 4 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 5 = w 1 * w 3 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 6 = w 1 * w 4 := by simpa [g, sub_eq_zero] using hg 4
        have e10 : w 2 * w 4 = (1 + 2 * w 0) * w 3 := by
          have : (1 + w 0) * (w 2 * w 4 - (1 + 2 * w 0) * w 3) = 0 := by
            linear_combination w 2 * (-g2) + w 3 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          have : (1 + w 0) * (w 4 ^ 2 + w 6 ^ 2 - (w 3 ^ 2 + 2 * w 5 ^ 2)) = 0 := by
            linear_combination (1 + w 0) * ((w 6 + w 1 * w 4) * g4 - 2 * (w 5 + w 1 * w 3) * g3) +
              (1 + w 0) * (w 4 ^ 2 - 2 * w 3 ^ 2) * g0 +
              ((1 + w 0) * w 4 + w 2 * w 3) * (-g2) + w 3 ^ 2 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        refine ⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          by simpa using g3, by simpa using g4, ?_, ?_, by simpa using g2, ?_,
          by simpa using e10, ?_⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 3 * g4 - w 4 * g3
        · linear_combination w 1 * g3 + w 3 * g0
        · linear_combination w 1 * g4 + w 4 * g0
        · linear_combination w 2 * g3 - (1 + w 0) * g4 + w 1 * g2
        · linear_combination w 2 * g4 - (1 + 2 * w 0) * g3 + w 1 * e10
    · by_cases ha2 : a 2 ≠ 0
      · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![0, 2, 4, 5, 6]
        rw [det_fin5_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
          intro h0; exact mul_ne_zero (mul_ne_zero two_ne_zero ha2) h1a (by linear_combination h0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
      · push Not at ha2
        have ha0 : 1 + 2 * a 0 = 0 := by
          have e1 := haY.2.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha2] at e1
          exact (mul_eq_zero.mp (by simpa using e1.symm)).resolve_left h1a
        have ha1 : a 1 ≠ 0 := by
          intro h10
          have e0 := haY.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
          have : a 0 = 0 := by linear_combination -e0
          rw [this] at ha0; norm_num at ha0
        apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 4, 5, 6]
        rw [det_fin5_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
          intro h0
          exact mul_ne_zero (mul_ne_zero two_ne_zero ha1) h1a
            (by linear_combination h0 - 4 * a 1 * (1 + a 0) * ha0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
  · -- Chart 0b: Y0 = 1, 1 + 2*y1 ≠ 0 (since 1 + a 0 = 0 => 1 + 2*a 0 = -1 ≠ 0)
    push Not at h1a
    have h1b : 1 + 2 * a 0 ≠ 0 := by
      intro h0; have : (1 : ℂ) = 0 := by linear_combination 2 * h1a - h0
      exact one_ne_zero this
    let h : MvPolynomial (Fin 7) ℂ := 1 + 2 * X 0
    let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (1 + X 0) * (1 + 2 * X 0),
        X 2 * X 4 - (1 + 2 * X 0) * X 3,
        X 6 - X 1 * X 4,
        X 5 - X 1 * X 3]
    refine ⟨0, a, h, g, hap, by simpa [h] using h1b, ?_, ?_⟩
    · intro w hw
      have hw' : 1 + 2 * w 0 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 0 1 w) from
        mem_YSet_iff _, insertNth0]
      constructor
      · intro hYw i
        rcases hYw with ⟨e0, e1, _, _, e4, e5, _, _, _, _, e10, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination e10
        · linear_combination e5
        · linear_combination e4
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (1 + w 0) * (1 + 2 * w 0) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 2 * w 4 = (1 + 2 * w 0) * w 3 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 6 = w 1 * w 4 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 5 = w 1 * w 3 := by simpa [g, sub_eq_zero] using hg 4
        have e8 : w 2 * w 3 = (1 + w 0) * w 4 := by
          have : (1 + 2 * w 0) * (w 2 * w 3 - (1 + w 0) * w 4) = 0 := by
            linear_combination -w 2 * g2 + w 4 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          have : (1 + 2 * w 0) * (w 4 ^ 2 + w 6 ^ 2 - (w 3 ^ 2 + 2 * w 5 ^ 2)) = 0 := by
            linear_combination (1 + 2 * w 0) * ((w 6 + w 1 * w 4) * g3 - 2 * (w 5 + w 1 * w 3) * g4
              +
              (w 4 ^ 2 - 2 * w 3 ^ 2) * g0) +
              ((1 + 2 * w 0) * w 3 + w 2 * w 4) * g2 - w 4 ^ 2 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        refine ⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          by simpa using g4, by simpa using g3, ?_, ?_, by simpa using e8, ?_,
          by simpa using g2, ?_⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 3 * g3 - w 4 * g4
        · linear_combination w 1 * g4 + w 3 * g0
        · linear_combination w 1 * g3 + w 4 * g0
        · linear_combination w 2 * g4 - (1 + w 0) * g3 + w 1 * e8
        · linear_combination w 2 * g3 - (1 + 2 * w 0) * g4 + w 1 * g2
    · have ha1 : a 1 ≠ 0 := by
        intro h10
        have e0 := haY.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
        have : a 0 = 0 := by linear_combination -e0
        rw [this] at h1a; norm_num at h1a
      apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 3, 6, 5]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
        intro h0
        exact mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha1) h1b
          (by linear_combination h0 - 8 * a 1 * (1 + 2 * a 0) * h1a)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]

private lemma YSet_smooth_chart1 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ YSet) (hz1 : z.1 1 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((1 : Fin 8).succAbove j) / z.1 1
  have hap : affineChart 1 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 1 hz1
  have haY : YCond (Fin.insertNth (α := fun _ => ℂ) 1 1 a) := by
    have : affineChart 1 a ∈ YSet := by rw [hap]; exact hp
    exact (mem_YSet_iff _).mp this
  rw [insertNth1] at haY
  by_cases h1a : a 0 + 1 ≠ 0
  · -- Chart 1a: Y1 = 1, y0 + 1 ≠ 0
    let h : MvPolynomial (Fin 7) ℂ := X 0 + 1
    let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (X 0 + 1) * (X 0 + 2),
        X 2 * X 5 - (X 0 + 1) * X 6,
        X 3 - X 1 * X 5,
        X 4 - X 1 * X 6]
    refine ⟨1, a, h, g, hap, by simpa [h] using h1a, ?_, ?_⟩
    · intro w hw
      have hw' : w 0 + 1 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 1 1 w) from
        mem_YSet_iff _, insertNth1]
      constructor
      · intro hYw i
        rcases hYw with ⟨e0, e1, _, _, _, _, e6, e7, _, e9, _, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination e9
        · linear_combination -e6
        · linear_combination -e7
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (w 0 + 1) * (w 0 + 2) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 2 * w 5 = (w 0 + 1) * w 6 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 3 = w 1 * w 5 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 4 = w 1 * w 6 := by simpa [g, sub_eq_zero] using hg 4
        have e11 : w 2 * w 6 = (w 0 + 2) * w 5 := by
          have : (w 0 + 1) * (w 2 * w 6 - (w 0 + 2) * w 5) = 0 := by
            linear_combination w 2 * (-g2) + w 5 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          have : (w 0 + 1) * (w 4 ^ 2 + w 6 ^ 2 - (w 3 ^ 2 + 2 * w 5 ^ 2)) = 0 := by
            linear_combination (w 0 + 1) * ((w 4 + w 1 * w 6) * g4 - (w 3 + w 1 * w 5) * g3 +
              (w 6 ^ 2 - w 5 ^ 2) * g0) +
              ((w 0 + 1) * w 6 + w 2 * w 5) * (-g2) + w 5 ^ 2 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        refine ⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          ?_, ?_, by simpa using g3.symm, by simpa using g4.symm, ?_,
          by simpa using g2, ?_, by simpa using e11⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 6 * g3 - w 5 * g4
        · linear_combination -w 1 * g3 - w 5 * g0
        · linear_combination -w 1 * g4 - w 6 * g0
        · linear_combination w 2 * g3 - (w 0 + 1) * g4 + w 1 * g2
        · linear_combination w 2 * g4 - (w 0 + 2) * g3 + w 1 * e11
    · by_cases ha2 : a 2 ≠ 0
      · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![0, 2, 6, 3, 4]
        rw [det_fin5_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
          pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
          intro h0; exact mul_ne_zero (mul_ne_zero two_ne_zero ha2) h1a (by linear_combination h0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
      · push Not at ha2
        have ha0 : a 0 + 2 = 0 := by
          have e1 := haY.2.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha2] at e1
          exact (mul_eq_zero.mp (by simpa using e1.symm)).resolve_left h1a
        have ha1 : a 1 ≠ 0 := by
          intro h10
          have e0 := haY.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
          have : a 0 = 0 := by linear_combination -e0
          rw [this] at ha0; norm_num at ha0
        apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 6, 3, 4]
        rw [det_fin5_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
          pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
          intro h0
          exact mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha1) h1a
            (by linear_combination h0 - 4 * a 1 * (a 0 + 1) * ha0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
  · -- Chart 1b: Y1 = 1, y0 + 2 ≠ 0
    push Not at h1a
    have h1b : a 0 + 2 ≠ 0 := by
      intro h0; have : (1 : ℂ) = 0 := by linear_combination h0 - h1a
      exact one_ne_zero this
    let h : MvPolynomial (Fin 7) ℂ := X 0 + 2
    let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (X 0 + 1) * (X 0 + 2),
        X 2 * X 6 - (X 0 + 2) * X 5,
        X 4 - X 1 * X 6,
        X 3 - X 1 * X 5]
    refine ⟨1, a, h, g, hap, by simpa [h] using h1b, ?_, ?_⟩
    · intro w hw
      have hw' : w 0 + 2 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 1 1 w) from
        mem_YSet_iff _, insertNth1]
      constructor
      · intro hYw i
        rcases hYw with ⟨e0, e1, _, _, _, _, e6, e7, _, _, _, e11⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination e11
        · linear_combination -e7
        · linear_combination -e6
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (w 0 + 1) * (w 0 + 2) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 2 * w 6 = (w 0 + 2) * w 5 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 4 = w 1 * w 6 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 3 = w 1 * w 5 := by simpa [g, sub_eq_zero] using hg 4
        have e9 : w 2 * w 5 = (w 0 + 1) * w 6 := by
          have : (w 0 + 2) * (w 2 * w 5 - (w 0 + 1) * w 6) = 0 := by
            linear_combination -w 2 * g2 + w 6 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          have : (w 0 + 2) * (w 4 ^ 2 + w 6 ^ 2 - (w 3 ^ 2 + 2 * w 5 ^ 2)) = 0 := by
            linear_combination (w 0 + 2) * ((w 4 + w 1 * w 6) * g3 - (w 3 + w 1 * w 5) * g4 +
              (w 6 ^ 2 - w 5 ^ 2) * g0) +
              ((w 0 + 2) * w 5 + w 2 * w 6) * g2 - w 6 ^ 2 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        refine ⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          ?_, ?_, by simpa using g4.symm, by simpa using g3.symm, ?_,
          by simpa using e9, ?_, by simpa using g2⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 6 * g4 - w 5 * g3
        · linear_combination -w 1 * g4 - w 5 * g0
        · linear_combination -w 1 * g3 - w 6 * g0
        · linear_combination w 2 * g4 - (w 0 + 1) * g3 + w 1 * e9
        · linear_combination w 2 * g3 - (w 0 + 2) * g4 + w 1 * g2
    · have ha1 : a 1 ≠ 0 := by
        intro h10
        have e0 := haY.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
        have : a 0 = 0 := by linear_combination -e0
        rw [this] at h1a; norm_num at h1a
      apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 5, 4, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
          pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
        intro h0
        exact mul_ne_zero (mul_ne_zero two_ne_zero ha1) h1b
          (by linear_combination h0 - 4 * a 1 * (a 0 + 2) * h1a)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]

private lemma YSet_smooth_chart4 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ YSet) (hz4 : z.1 4 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((4 : Fin 8).succAbove j) / z.1 4
  have hap : affineChart 4 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 4 hz4
  have haY : YCond (Fin.insertNth (α := fun _ => ℂ) 4 1 a) := by
    have : affineChart 4 a ∈ YSet := by rw [hap]; exact hp
    exact (mem_YSet_iff _).mp this
  rw [insertNth4] at haY
  let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
    ![X 6 - X 4 * X 5,
      X 4 ^ 2 + X 6 ^ 2 - 1 - 2 * X 5 ^ 2,
      X 2 - X 0 * X 5,
      X 1 - X 2 * X 5,
      X 3 - (X 0 + X 1) * X 4]
  refine ⟨4, a, 1, g, hap, by simp, ?_, ?_⟩
  · intro w _
    rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 4 1 w) from
      mem_YSet_iff _, insertNth4]
    constructor
    · intro hYw i
      rcases hYw with ⟨_, _, e2, e3, e4, _, e6, _, e8, _, _, _⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
        cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
      fin_cases i <;> simp [g, -sub_eq_zero]
      · linear_combination e2
      · linear_combination e3
      · linear_combination -e4
      · linear_combination -e6
      · linear_combination e8
    · intro hg
      have g0 : w 6 = w 4 * w 5 := by simpa [g, sub_eq_zero] using hg 0
      have g1 : w 4 ^ 2 + w 6 ^ 2 = 1 + 2 * w 5 ^ 2 := by
        have := hg 1; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
          eval_X] at this; linear_combination this
      have g2 : w 2 = w 0 * w 5 := by simpa [g, sub_eq_zero] using hg 2
      have g3 : w 1 = w 2 * w 5 := by simpa [g, sub_eq_zero] using hg 3
      have g4 : w 3 = (w 0 + w 1) * w 4 := by simpa [g, sub_eq_zero] using hg 4
      refine ⟨?_, ?_, by simpa using g0, by simpa using g1, by simpa using g2.symm, ?_,
        by simpa using g3.symm, ?_, by simpa using g4, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
      · rw [g3, g2]; ring
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination w 0 ^ 2 * (1 + w 5 ^ 2) * g1
      · rw [g2, g0]; ring
      · rw [g3, g2, g0]; ring
      · rw [g4, g3, g2, g0]; ring
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination w 0 * g1
      · rw [g4, g3, g2, g0]; rw [g0] at g1; linear_combination w 0 * w 5 * g1
  · have h15 : 1 + a 5 ^ 2 ≠ 0 := by
      intro h0
      have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2 e3
      have : (1 : ℂ) = 0 := by
        linear_combination e3 - (a 6 + a 4 * a 5) * e2 + (2 - a 4 ^ 2) * h0
      exact one_ne_zero this
    by_cases ha4 : a 4 ≠ 0
    · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![6, 4, 2, 1, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
        have e2 := haY.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2
        intro h0
        exact mul_ne_zero (mul_ne_zero two_ne_zero ha4) h15
          (by linear_combination h0 - 2 * a 5 * e2)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
    · push Not at ha4
      have ha5 : a 5 ≠ 0 := by
        intro h50
        have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha4, h50] at e2 e3
        have : (1 : ℂ) = 0 := by linear_combination -e3 + a 6 * e2
        exact one_ne_zero this
      apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![6, 5, 2, 1, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7, ha4]
        intro h0; exact mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) ha5 (by linear_combination h0)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]

private lemma YSet_smooth_chart5 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ YSet) (hz5 : z.1 5 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((5 : Fin 8).succAbove j) / z.1 5
  have hap : affineChart 5 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 5 hz5
  have haY : YCond (Fin.insertNth (α := fun _ => ℂ) 5 1 a) := by
    have : affineChart 5 a ∈ YSet := by rw [hap]; exact hp
    exact (mem_YSet_iff _).mp this
  rw [insertNth5] at haY
  let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
    ![X 5 - X 4 * X 6,
      1 + X 6 ^ 2 - X 4 ^ 2 - 2 * X 5 ^ 2,
      X 2 - X 0 * X 6,
      X 1 - X 2 * X 6,
      X 3 - (X 0 + 2 * X 1) * X 4]
  refine ⟨5, a, 1, g, hap, by simp, ?_, ?_⟩
  · intro w _
    rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 5 1 w) from
      mem_YSet_iff _, insertNth5]
    constructor
    · intro hYw i
      rcases hYw with ⟨_, _, e2, e3, _, e5, _, e7, _, _, e10, _⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
        cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
      fin_cases i <;> simp [g, -sub_eq_zero]
      · linear_combination -e2
      · linear_combination e3
      · linear_combination -e5
      · linear_combination -e7
      · linear_combination e10
    · intro hg
      have g0 : w 5 = w 4 * w 6 := by simpa [g, sub_eq_zero] using hg 0
      have g1 : 1 + w 6 ^ 2 = w 4 ^ 2 + 2 * w 5 ^ 2 := by
        have := hg 1; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
          eval_X] at this; linear_combination this
      have g2 : w 2 = w 0 * w 6 := by simpa [g, sub_eq_zero] using hg 2
      have g3 : w 1 = w 2 * w 6 := by simpa [g, sub_eq_zero] using hg 3
      have g4 : w 3 = (w 0 + 2 * w 1) * w 4 := by simpa [g, sub_eq_zero] using hg 4
      refine ⟨?_, ?_, by simpa using g0.symm, by simpa using g1, ?_, by simpa using g2.symm,
        ?_, by simpa using g3.symm, ?_, ?_, by simpa using g4, ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
      · rw [g3, g2]; ring
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination -(w 0 ^ 2 * (1 + 2 * w 6 ^ 2)) * g1
      · rw [g2, g0]; ring
      · rw [g3, g2, g0]; ring
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination -w 0 * g1
      · rw [g4, g3, g2, g0]; rw [g0] at g1; linear_combination -(w 0 * w 6) * g1
      · rw [g4, g3, g2, g0]; ring
  · have h16 : 1 + 2 * a 6 ^ 2 ≠ 0 := by
      intro h0
      have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2 e3
      have : (1 : ℂ) = 0 := by
        linear_combination 2 * e3 - 4 * (a 5 + a 4 * a 6) * e2 + (2 * a 4 ^ 2 - 1) * h0
      exact one_ne_zero this
    by_cases ha4 : a 4 ≠ 0
    · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![5, 4, 2, 1, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
        have e2 := haY.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2
        intro h0
        exact mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha4) h16
          (by linear_combination h0 - 4 * a 6 * e2)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
    · push Not at ha4
      have ha6 : a 6 ≠ 0 := by
        intro h60
        have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha4, h60] at e2 e3
        have : (1 : ℂ) = 0 := by linear_combination e3 - 2 * a 5 * e2
        exact one_ne_zero this
      apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![5, 6, 2, 1, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7, ha4]
        intro h0; exact mul_ne_zero two_ne_zero ha6 (by linear_combination h0)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]

private lemma YSet_smooth_chart6 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ YSet) (hz6 : z.1 6 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((6 : Fin 8).succAbove j) / z.1 6
  have hap : affineChart 6 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 6 hz6
  have haY : YCond (Fin.insertNth (α := fun _ => ℂ) 6 1 a) := by
    have : affineChart 6 a ∈ YSet := by rw [hap]; exact hp
    exact (mem_YSet_iff _).mp this
  rw [insertNth6] at haY
  let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
    ![X 5 - X 4 * X 6,
      X 5 ^ 2 + X 6 ^ 2 - X 4 ^ 2 - 2,
      X 2 - X 1 * X 4,
      X 0 - X 2 * X 4,
      X 3 - (X 0 + X 1) * X 6]
  refine ⟨6, a, 1, g, hap, by simp, ?_, ?_⟩
  · intro w _
    rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 6 1 w) from
      mem_YSet_iff _, insertNth6]
    constructor
    · intro hYw i
      rcases hYw with ⟨_, _, e2, e3, e4, _, e6, _, _, e9, _, _⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
        cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
      fin_cases i <;> simp [g, -sub_eq_zero]
      · linear_combination -e2
      · linear_combination e3
      · linear_combination e6
      · linear_combination e4
      · linear_combination e9
    · intro hg
      have g0 : w 5 = w 4 * w 6 := by simpa [g, sub_eq_zero] using hg 0
      have g1 : w 5 ^ 2 + w 6 ^ 2 = w 4 ^ 2 + 2 := by
        have := hg 1; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
          eval_X] at this; linear_combination this
      have g2 : w 2 = w 1 * w 4 := by simpa [g, sub_eq_zero] using hg 2
      have g3 : w 0 = w 2 * w 4 := by simpa [g, sub_eq_zero] using hg 3
      have g4 : w 3 = (w 0 + w 1) * w 6 := by simpa [g, sub_eq_zero] using hg 4
      refine ⟨?_, ?_, by simpa using g0.symm, by simpa using g1, by simpa using g3, ?_,
        by simpa using g2, ?_, ?_, by simpa using g4, ?_, ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
      · rw [g3, g2]; ring
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination w 1 ^ 2 * (1 + w 4 ^ 2) * g1
      · rw [g3, g2, g0]; ring
      · rw [g2, g0]; ring
      · rw [g4, g3, g2, g0]; ring
      · rw [g4, g3, g2, g0]; rw [g0] at g1; linear_combination w 1 * w 4 * g1
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination w 1 * g1
  · have h14 : 1 + a 4 ^ 2 ≠ 0 := by
      intro h0
      have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2 e3
      have : (1 : ℂ) = 0 := by
        linear_combination -e3 + (a 5 + a 4 * a 6) * (-e2) + (a 6 ^ 2 - 1) * h0
      exact one_ne_zero this
    by_cases ha6 : a 6 ≠ 0
    · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![5, 6, 2, 0, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
        have e2 := haY.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2
        intro h0
        exact mul_ne_zero (mul_ne_zero two_ne_zero ha6) h14
          (by linear_combination h0 + 2 * a 4 * e2)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
    · push Not at ha6
      have ha4 : a 4 ≠ 0 := by
        intro h40
        have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha6, h40] at e2 e3
        have : (2 : ℂ) = 0 := by linear_combination -e3 + a 5 * (-e2)
        exact two_ne_zero this
      apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![5, 4, 2, 0, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7, ha6]
        intro h0; exact mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha4 (by linear_combination h0)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]

private lemma YSet_smooth_chart7 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ YSet) (hz7 : z.1 7 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((7 : Fin 8).succAbove j) / z.1 7
  have hap : affineChart 7 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 7 hz7
  have haY : YCond (Fin.insertNth (α := fun _ => ℂ) 7 1 a) := by
    have : affineChart 7 a ∈ YSet := by rw [hap]; exact hp
    exact (mem_YSet_iff _).mp this
  rw [insertNth7] at haY
  let g : Fin 5 → MvPolynomial (Fin 7) ℂ :=
    ![X 4 - X 5 * X 6,
      X 5 ^ 2 + 1 - X 4 ^ 2 - 2 * X 6 ^ 2,
      X 2 - X 1 * X 5,
      X 0 - X 2 * X 5,
      X 3 - (X 0 + 2 * X 1) * X 6]
  refine ⟨7, a, 1, g, hap, by simp, ?_, ?_⟩
  · intro w _
    rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ YSet ↔ YCond (Fin.insertNth 7 1 w) from
      mem_YSet_iff _, insertNth7]
    constructor
    · intro hYw i
      rcases hYw with ⟨_, _, e2, e3, _, e5, _, e7, _, _, _, e11⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
        cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
      fin_cases i <;> simp [g, -sub_eq_zero]
      · linear_combination e2
      · linear_combination e3
      · linear_combination e7
      · linear_combination e5
      · linear_combination e11
    · intro hg
      have g0 : w 4 = w 5 * w 6 := by simpa [g, sub_eq_zero] using hg 0
      have g1 : w 5 ^ 2 + 1 = w 4 ^ 2 + 2 * w 6 ^ 2 := by
        have := hg 1; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
          eval_X] at this; linear_combination this
      have g2 : w 2 = w 1 * w 5 := by simpa [g, sub_eq_zero] using hg 2
      have g3 : w 0 = w 2 * w 5 := by simpa [g, sub_eq_zero] using hg 3
      have g4 : w 3 = (w 0 + 2 * w 1) * w 6 := by simpa [g, sub_eq_zero] using hg 4
      refine ⟨?_, ?_, by simpa using g0, by simpa using g1, ?_, by simpa using g3,
        ?_, by simpa using g2, ?_, ?_, ?_, by simpa using g4⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
      · rw [g3, g2]; ring
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination -(w 1 ^ 2 * (2 + w 5 ^ 2)) * g1
      · rw [g3, g2, g0]; ring
      · rw [g2, g0]; ring
      · rw [g4, g3, g2, g0]; rw [g0] at g1; linear_combination -(w 1 * w 5) * g1
      · rw [g4, g3, g2]; rw [g0] at g1; linear_combination -w 1 * g1
      · rw [g4, g3, g2, g0]; ring
  · have h25 : 2 + a 5 ^ 2 ≠ 0 := by
      intro h0
      have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2 e3
      have : (1 : ℂ) = 0 := by
        linear_combination -e3 - (a 4 + a 5 * a 6) * e2 + (1 - a 6 ^ 2) * h0
      exact one_ne_zero this
    by_cases ha6 : a 6 ≠ 0
    · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![4, 6, 2, 0, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
        have e2 := haY.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at e2
        intro h0
        exact mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) ha6) h25
          (by linear_combination h0 + 2 * a 5 * e2)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]
    · push Not at ha6
      have ha5 : a 5 ≠ 0 := by
        intro h50
        have e2 := haY.2.2.1; have e3 := haY.2.2.2.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
          cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha6, h50] at e2 e3
        have : (1 : ℂ) = 0 := by linear_combination e3 + a 4 * e2
        exact one_ne_zero this
      apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![4, 5, 2, 0, 3]
      rw [det_fin5_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
        pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7, ha6]
        intro h0; exact mul_ne_zero two_ne_zero ha5 (by linear_combination h0)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]


/-- Smoothness of `YSet` (dimension 2, codimension 5 in `ℂℙ⁷`). -/
private lemma YSet_smooth_at :
    ∀ p ∈ YSet, ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
        (g : Fin 5 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = p ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ YSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 5 := by
  intro p hp
  refine Quotient.inductionOn p (fun z hp => ?_) hp
  have hY := (mem_YSet_iff z.2).mp hp
  by_cases hz0 : z.1 0 ≠ 0
  · exact YSet_smooth_chart0 z hp hz0
  · by_cases hz1 : z.1 1 ≠ 0
    · exact YSet_smooth_chart1 z hp hz1
    · push Not at hz0 hz1
      have hz2 : z.1 2 = 0 := sq_eq_zero_imp (by rw [hY.1, hz0, hz1]; ring)
      have hz3 : z.1 3 = 0 := sq_eq_zero_imp (by rw [hY.2.1, hz0, hz1]; ring)
      have hZne : z.1 4 ≠ 0 ∨ z.1 5 ≠ 0 ∨ z.1 6 ≠ 0 ∨ z.1 7 ≠ 0 := by
        by_contra hall; push Not at hall
        exact z.2 (funext fun i => by fin_cases i <;> simp [hz0, hz1, hz2, hz3, hall])
      rcases hZne with hz4 | hz5 | hz6 | hz7
      · exact YSet_smooth_chart4 z hp hz4
      · exact YSet_smooth_chart5 z hp hz5
      · exact YSet_smooth_chart6 z hp hz6
      · exact YSet_smooth_chart7 z hp hz7

private lemma XSet_smooth_chart0 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ XSet) (hz0 : z.1 0 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 6 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ XSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 6 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((0 : Fin 8).succAbove j) / z.1 0
  have hap : affineChart 0 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 0 hz0
  have hmemX : affineChart 0 a ∈ XSet := by rw [hap]; exact hp
  have ⟨haY, haX⟩ := (mem_XSet_iff _).mp hmemX
  rw [insertNth0] at haY haX
  by_cases h1a : 1 + a 0 ≠ 0
  · let h : MvPolynomial (Fin 7) ℂ := 1 + X 0
    let g : Fin 6 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (1 + X 0) * (1 + 2 * X 0),
        X 3 ^ 2 - (1 + X 0),
        X 2 * X 3 - (1 + X 0) * X 4,
        X 5 - X 1 * X 3,
        X 6 - X 1 * X 4]
    have ha3 : a 3 ≠ 0 := by
      intro h30
      have eX := haX.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h30] at eX
      exact h1a (by linear_combination -eX)
    refine ⟨0, a, h, g, hap, by simpa [h] using h1a, ?_, ?_⟩
    · intro w hw
      have hw' : 1 + w 0 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ XSet ↔
          YCond (Fin.insertNth 0 1 w) ∧ XExtraCond (Fin.insertNth 0 1 w) from
        mem_XSet_iff _, insertNth0]
      constructor
      · rintro ⟨hYw, hXw⟩ i
        rcases hYw with ⟨e0, e1, _, _, e4, e5, _, _, e8, _, _, _⟩
        rcases hXw with ⟨x0, _, _, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination x0
        · linear_combination e8
        · linear_combination e4
        · linear_combination e5
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (1 + w 0) * (1 + 2 * w 0) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 3 ^ 2 = 1 + w 0 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 2 * w 3 = (1 + w 0) * w 4 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 5 = w 1 * w 3 := by simpa [g, sub_eq_zero] using hg 4
        have g5 : w 6 = w 1 * w 4 := by simpa [g, sub_eq_zero] using hg 5
        have e10 : w 2 * w 4 = (1 + 2 * w 0) * w 3 := by
          have : (1 + w 0) * (w 2 * w 4 - (1 + 2 * w 0) * w 3) = 0 := by
            linear_combination w 2 * (-g3) + w 3 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have x1 : w 4 ^ 2 = 1 + 2 * w 0 := by
          have : (1 + w 0) ^ 2 * (w 4 ^ 2 - (1 + 2 * w 0)) = 0 := by
            linear_combination ((1 + w 0) * w 4 + w 2 * w 3) * (-g3) +
              w 3 ^ 2 * g1 + (1 + w 0) * (1 + 2 * w 0) * g2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hw'))
        have x2 : w 5 ^ 2 = w 0 * (1 + w 0) := by
          linear_combination (w 5 + w 1 * w 3) * g4 + w 3 ^ 2 * g0 + w 0 * g2
        have x3 : w 6 ^ 2 = w 0 * (1 + 2 * w 0) := by
          linear_combination (w 6 + w 1 * w 4) * g5 + w 4 ^ 2 * g0 + w 0 * x1
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          linear_combination x1 + x3 - g2 - 2 * x2
        refine ⟨⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          by simpa using g4, by simpa using g5, ?_, ?_, by simpa using g3, ?_,
          by simpa using e10, ?_⟩,
          ⟨by simpa using g2, by simpa using x1, by simpa using x2, by simpa using x3⟩⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 3 * g5 - w 4 * g4
        · linear_combination w 1 * g4 + w 3 * g0
        · linear_combination w 1 * g5 + w 4 * g0
        · linear_combination w 2 * g4 - (1 + w 0) * g5 + w 1 * g3
        · linear_combination w 2 * g5 - (1 + 2 * w 0) * g4 + w 1 * e10
    · by_cases ha2 : a 2 ≠ 0
      · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![0, 2, 3, 4, 5, 6]
        rw [det_fin6_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
          intro h0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha2) ha3) h1a (by
            linear_combination h0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
      · push Not at ha2
        have ha0 : 1 + 2 * a 0 = 0 := by
          have e1 := haY.2.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha2] at e1
          exact (mul_eq_zero.mp (by simpa using e1.symm)).resolve_left h1a
        have ha1 : a 1 ≠ 0 := by
          intro h10
          have e0 := haY.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
          have : a 0 = 0 := by linear_combination -e0
          rw [this] at ha0; norm_num at ha0
        apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 3, 4, 5, 6]
        rw [det_fin6_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
          intro h0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha1) ha3) h1a
            (by linear_combination h0 - 8 * a 1 * a 3 * (1 + a 0) * ha0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
  · push Not at h1a
    have h1b : 1 + 2 * a 0 ≠ 0 := by
      intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by linear_combination 2 * h1a - h0)
    let h : MvPolynomial (Fin 7) ℂ := 1 + 2 * X 0
    let g : Fin 6 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (1 + X 0) * (1 + 2 * X 0),
        X 4 ^ 2 - (1 + 2 * X 0),
        X 2 * X 4 - (1 + 2 * X 0) * X 3,
        X 6 - X 1 * X 4,
        X 5 - X 1 * X 3]
    have ha4 : a 4 ≠ 0 := by
      intro h40
      have eX := haX.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h40] at eX
      exact h1b (by linear_combination -eX)
    have ha1 : a 1 ≠ 0 := by
      intro h10
      have e0 := haY.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
      have : a 0 = 0 := by linear_combination -e0
      rw [this] at h1a; norm_num at h1a
    refine ⟨0, a, h, g, hap, by simpa [h] using h1b, ?_, ?_⟩
    · intro w hw
      have hw' : 1 + 2 * w 0 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ XSet ↔
          YCond (Fin.insertNth 0 1 w) ∧ XExtraCond (Fin.insertNth 0 1 w) from
        mem_XSet_iff _, insertNth0]
      constructor
      · rintro ⟨hYw, hXw⟩ i
        rcases hYw with ⟨e0, e1, _, _, e4, e5, _, _, _, _, e10, _⟩
        rcases hXw with ⟨_, x1, _, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination x1
        · linear_combination e10
        · linear_combination e5
        · linear_combination e4
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (1 + w 0) * (1 + 2 * w 0) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 4 ^ 2 = 1 + 2 * w 0 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 2 * w 4 = (1 + 2 * w 0) * w 3 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 6 = w 1 * w 4 := by simpa [g, sub_eq_zero] using hg 4
        have g5 : w 5 = w 1 * w 3 := by simpa [g, sub_eq_zero] using hg 5
        have e8 : w 2 * w 3 = (1 + w 0) * w 4 := by
          have : (1 + 2 * w 0) * (w 2 * w 3 - (1 + w 0) * w 4) = 0 := by
            linear_combination -w 2 * g3 + w 4 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have x0 : w 3 ^ 2 = 1 + w 0 := by
          have : (1 + 2 * w 0) ^ 2 * (w 3 ^ 2 - (1 + w 0)) = 0 := by
            linear_combination ((1 + 2 * w 0) * w 3 + w 2 * w 4) * (-g3) +
              w 4 ^ 2 * g1 + (1 + w 0) * (1 + 2 * w 0) * g2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hw'))
        have x2 : w 5 ^ 2 = w 0 * (1 + w 0) := by
          linear_combination (w 5 + w 1 * w 3) * g5 + w 3 ^ 2 * g0 + w 0 * x0
        have x3 : w 6 ^ 2 = w 0 * (1 + 2 * w 0) := by
          linear_combination (w 6 + w 1 * w 4) * g4 + w 4 ^ 2 * g0 + w 0 * g2
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          linear_combination g2 + x3 - x0 - 2 * x2
        refine ⟨⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          by simpa using g5, by simpa using g4, ?_, ?_, by simpa using e8, ?_,
          by simpa using g3, ?_⟩,
          ⟨by simpa using x0, by simpa using g2, by simpa using x2, by simpa using x3⟩⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 3 * g4 - w 4 * g5
        · linear_combination w 1 * g5 + w 3 * g0
        · linear_combination w 1 * g4 + w 4 * g0
        · linear_combination w 2 * g5 - (1 + w 0) * g4 + w 1 * e8
        · linear_combination w 2 * g4 - (1 + 2 * w 0) * g5 + w 1 * g3
    · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 4, 3, 6, 5]
      rw [det_fin6_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
        intro h0
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) ha1) ha4) h1b
          (by linear_combination h0 - 16 * a 1 * a 4 * (1 + 2 * a 0) * h1a)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]

private lemma XSet_smooth_chart1 (z : { z : Fin 8 → ℂ // z ≠ 0 })
    (hp : cpMk z.1 z.2 ∈ XSet) (hz1 : z.1 1 ≠ 0) :
    ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
      (g : Fin 6 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = cpMk z.1 z.2 ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ XSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 6 := by
  let a : Fin 7 → ℂ := fun j => z.1 ((1 : Fin 8).succAbove j) / z.1 1
  have hap : affineChart 1 a = cpMk z.1 z.2 := affineChart_eq_cpMk z.2 1 hz1
  have hmemX : affineChart 1 a ∈ XSet := by rw [hap]; exact hp
  have ⟨haY, haX⟩ := (mem_XSet_iff _).mp hmemX
  rw [insertNth1] at haY haX
  by_cases h1a : a 0 + 1 ≠ 0
  · let h : MvPolynomial (Fin 7) ℂ := X 0 + 1
    let g : Fin 6 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (X 0 + 1) * (X 0 + 2),
        X 5 ^ 2 - (X 0 + 1),
        X 2 * X 5 - (X 0 + 1) * X 6,
        X 3 - X 1 * X 5,
        X 4 - X 1 * X 6]
    have ha5 : a 5 ≠ 0 := by
      intro h50
      have eX := haX.2.2.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h50] at eX
      exact h1a (by linear_combination -eX)
    refine ⟨1, a, h, g, hap, by simpa [h] using h1a, ?_, ?_⟩
    · intro w hw
      have hw' : w 0 + 1 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ XSet ↔
          YCond (Fin.insertNth 1 1 w) ∧ XExtraCond (Fin.insertNth 1 1 w) from
        mem_XSet_iff _, insertNth1]
      constructor
      · rintro ⟨hYw, hXw⟩ i
        rcases hYw with ⟨e0, e1, _, _, _, _, e6, e7, _, e9, _, _⟩
        rcases hXw with ⟨_, _, x2, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination x2
        · linear_combination e9
        · linear_combination -e6
        · linear_combination -e7
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (w 0 + 1) * (w 0 + 2) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 5 ^ 2 = w 0 + 1 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 2 * w 5 = (w 0 + 1) * w 6 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 3 = w 1 * w 5 := by simpa [g, sub_eq_zero] using hg 4
        have g5 : w 4 = w 1 * w 6 := by simpa [g, sub_eq_zero] using hg 5
        have e11 : w 2 * w 6 = (w 0 + 2) * w 5 := by
          have : (w 0 + 1) * (w 2 * w 6 - (w 0 + 2) * w 5) = 0 := by
            linear_combination w 2 * (-g3) + w 5 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have x3 : w 6 ^ 2 = w 0 + 2 := by
          have : (w 0 + 1) ^ 2 * (w 6 ^ 2 - (w 0 + 2)) = 0 := by
            linear_combination ((w 0 + 1) * w 6 + w 2 * w 5) * (-g3) +
              w 5 ^ 2 * g1 + (w 0 + 1) * (w 0 + 2) * g2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hw'))
        have x0 : w 3 ^ 2 = w 0 * (w 0 + 1) := by
          linear_combination (w 3 + w 1 * w 5) * g4 + w 5 ^ 2 * g0 + w 0 * g2
        have x1 : w 4 ^ 2 = w 0 * (w 0 + 2) := by
          linear_combination (w 4 + w 1 * w 6) * g5 + w 6 ^ 2 * g0 + w 0 * x3
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          linear_combination x1 + x3 - x0 - 2 * g2
        refine ⟨⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          ?_, ?_, by simpa using g4.symm, by simpa using g5.symm, ?_,
          by simpa using g3, ?_, by simpa using e11⟩,
          ⟨by simpa using x0, by simpa using x1, by simpa using g2, by simpa using x3⟩⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 6 * g4 - w 5 * g5
        · linear_combination -w 1 * g4 - w 5 * g0
        · linear_combination -w 1 * g5 - w 6 * g0
        · linear_combination w 2 * g4 - (w 0 + 1) * g5 + w 1 * g3
        · linear_combination w 2 * g5 - (w 0 + 2) * g4 + w 1 * e11
    · by_cases ha2 : a 2 ≠ 0
      · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![0, 2, 5, 6, 3, 4]
        rw [det_fin6_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
          intro h0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha2) ha5) h1a (by
            linear_combination h0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
      · push Not at ha2
        have ha0 : a 0 + 2 = 0 := by
          have e1 := haY.2.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, ha2] at e1
          exact (mul_eq_zero.mp (by simpa using e1.symm)).resolve_left h1a
        have ha1 : a 1 ≠ 0 := by
          intro h10
          have e0 := haY.1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
          have : a 0 = 0 := by linear_combination -e0
          rw [this] at ha0; norm_num at ha0
        apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 5, 6, 3, 4]
        rw [det_fin6_block]
        · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
          intro h0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) ha1) ha5) h1a
            (by linear_combination h0 - 8 * a 1 * a 5 * (a 0 + 1) * ha0)
        all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
          cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
          pderiv_pow, pderiv_mul, pderiv_C,
          eval_pderiv_X_fin7]
  · push Not at h1a
    have h1b : a 0 + 2 ≠ 0 := by
      intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by linear_combination h0 - h1a)
    let h : MvPolynomial (Fin 7) ℂ := X 0 + 2
    let g : Fin 6 → MvPolynomial (Fin 7) ℂ :=
      ![X 1 ^ 2 - X 0,
        X 2 ^ 2 - (X 0 + 1) * (X 0 + 2),
        X 6 ^ 2 - (X 0 + 2),
        X 2 * X 6 - (X 0 + 2) * X 5,
        X 4 - X 1 * X 6,
        X 3 - X 1 * X 5]
    have ha6 : a 6 ≠ 0 := by
      intro h60
      have eX := haX.2.2.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h60] at eX
      exact h1b (by linear_combination -eX)
    have ha1 : a 1 ≠ 0 := by
      intro h10
      have e0 := haY.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
        cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val, h10] at e0
      have : a 0 = 0 := by linear_combination -e0
      rw [this] at h1a; norm_num at h1a
    refine ⟨1, a, h, g, hap, by simpa [h] using h1b, ?_, ?_⟩
    · intro w hw
      have hw' : w 0 + 2 ≠ 0 := by simpa [h] using hw
      rw [affineChart, show Quotient.mk (cpSetoid 7) _ ∈ XSet ↔
          YCond (Fin.insertNth 1 1 w) ∧ XExtraCond (Fin.insertNth 1 1 w) from
        mem_XSet_iff _, insertNth1]
      constructor
      · rintro ⟨hYw, hXw⟩ i
        rcases hYw with ⟨e0, e1, _, _, _, _, e6, e7, _, _, _, e11⟩
        rcases hXw with ⟨_, _, _, x3⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
          cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] at *
        fin_cases i <;> simp [g, -sub_eq_zero]
        · linear_combination e0
        · linear_combination e1
        · linear_combination x3
        · linear_combination e11
        · linear_combination -e7
        · linear_combination -e6
      · intro hg
        have g0 : w 1 ^ 2 = w 0 := by simpa [g, sub_eq_zero] using hg 0
        have g1 : w 2 ^ 2 = (w 0 + 1) * (w 0 + 2) := by simpa [g, sub_eq_zero] using hg 1
        have g2 : w 6 ^ 2 = w 0 + 2 := by simpa [g, sub_eq_zero] using hg 2
        have g3 : w 2 * w 6 = (w 0 + 2) * w 5 := by simpa [g, sub_eq_zero] using hg 3
        have g4 : w 4 = w 1 * w 6 := by simpa [g, sub_eq_zero] using hg 4
        have g5 : w 3 = w 1 * w 5 := by simpa [g, sub_eq_zero] using hg 5
        have e9 : w 2 * w 5 = (w 0 + 1) * w 6 := by
          have : (w 0 + 2) * (w 2 * w 5 - (w 0 + 1) * w 6) = 0 := by
            linear_combination -w 2 * g3 + w 6 * g1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw')
        have x2 : w 5 ^ 2 = w 0 + 1 := by
          have : (w 0 + 2) ^ 2 * (w 5 ^ 2 - (w 0 + 1)) = 0 := by
            linear_combination ((w 0 + 2) * w 5 + w 2 * w 6) * (-g3) +
              w 6 ^ 2 * g1 + (w 0 + 1) * (w 0 + 2) * g2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hw'))
        have x0 : w 3 ^ 2 = w 0 * (w 0 + 1) := by
          linear_combination (w 3 + w 1 * w 5) * g5 + w 5 ^ 2 * g0 + w 0 * x2
        have x1 : w 4 ^ 2 = w 0 * (w 0 + 2) := by
          linear_combination (w 4 + w 1 * w 6) * g4 + w 6 ^ 2 * g0 + w 0 * g2
        have e3 : w 4 ^ 2 + w 6 ^ 2 = w 3 ^ 2 + 2 * w 5 ^ 2 := by
          linear_combination x1 + g2 - x0 - 2 * x2
        refine ⟨⟨by simpa using g0, by simpa using g1, ?_, by simpa using e3,
          ?_, ?_, by simpa using g5.symm, by simpa using g4.symm, ?_,
          by simpa using e9, ?_, by simpa using g3⟩,
          ⟨by simpa using x0, by simpa using x1, by simpa using x2, by simpa using g2⟩⟩ <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3, cons_val_4,
            cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
        · linear_combination w 6 * g5 - w 5 * g4
        · linear_combination -w 1 * g5 - w 5 * g0
        · linear_combination -w 1 * g4 - w 6 * g0
        · linear_combination w 2 * g5 - (w 0 + 1) * g4 + w 1 * e9
        · linear_combination w 2 * g4 - (w 0 + 2) * g5 + w 1 * g3
    · apply matrix_rank_eq_of_submatrix_det_ne_zero _ ![1, 0, 6, 5, 4, 3]
      rw [det_fin6_block]
      · simp [-mul_eq_zero, -neg_eq_zero, jacobianMatrix, Matrix.submatrix_apply, g,
            pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7, pderiv_pow, pderiv_mul, pderiv_C,
            eval_pderiv_X_fin7]
        intro h0
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha1) ha6) h1b
          (by linear_combination h0 - 8 * a 1 * a 6 * (a 0 + 2) * h1a)
      all_goals simp [jacobianMatrix, g, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2,
        cons_val_3, cons_val_4, cons_val_5, pderiv_one, pderiv_two_fin7, pderiv_ofNat_fin7,
        pderiv_pow, pderiv_mul, pderiv_C,
        eval_pderiv_X_fin7]


/-- Smoothness of `XSet` (dimension 1, codimension 6 in `ℂℙ⁷`). Only charts `k = 0, 1` needed! -/
private lemma XSet_smooth_at :
    ∀ p ∈ XSet, ∃ (k : Fin 8) (a : Fin 7 → ℂ) (h : MvPolynomial (Fin 7) ℂ)
        (g : Fin 6 → MvPolynomial (Fin 7) ℂ),
      affineChart k a = p ∧
      MvPolynomial.eval a h ≠ 0 ∧
      (∀ w : Fin 7 → ℂ, MvPolynomial.eval w h ≠ 0 →
        (affineChart k w ∈ XSet ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
      (jacobianMatrix g a).rank = 6 := by
  intro p hp
  refine Quotient.inductionOn p (fun z hp => ?_) hp
  have ⟨hY, _⟩ := (mem_XSet_iff z.2).mp hp
  have hY01 : z.1 0 ≠ 0 ∨ z.1 1 ≠ 0 := by
    by_contra h; push Not at h
    have hz2 : z.1 2 = 0 := sq_eq_zero_imp (by rw [hY.1, h.1, h.2]; ring)
    have hz3 : z.1 3 = 0 := sq_eq_zero_imp (by rw [hY.2.1, h.1, h.2]; ring)
    have hD : cpMk z.1 z.2 ∈ DSet := (mem_DSet_iff z.2).mpr (Or.inl ⟨h.1, h.2, hz2, hz3⟩)
    exact (XSet_sub_USet hp).2 hD
  rcases hY01 with hz0 | hz1
  · exact XSet_smooth_chart0 z hp hz0
  · exact XSet_smooth_chart1 z hp hz1

/-! ### Section 5: Cohomological Separation in `H¹(-, ℤ)` -/

private noncomputable def alphaE (t : ℝ) : Fin 4 → ℂ :=
  ![(Real.cos (Real.pi * t) : ℂ), (Real.sin (Real.pi * t) : ℂ), 1,
    (Real.sqrt (1 + Real.sin (Real.pi * t) ^ 2) : ℂ)]

private lemma ECond_alphaE (t : ℝ) : ECond (alphaE t) := by
  refine ⟨fun h => one_ne_zero (congrFun h 2), ?_, ?_⟩
  · simp only [alphaE, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
    cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
    norm_cast; rw [Real.cos_sq_add_sin_sq]; norm_num
  · simp only [alphaE, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
    cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val]
    norm_cast; rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]

private lemma alphaE_zero : alphaE 0 = xBase := by
  ext i; fin_cases i <;> simp [alphaE, xBase]

private lemma alphaE_one : alphaE 1 = tauE xBase := by
  ext i; fin_cases i <;> simp [alphaE, tauE, xBase, Real.cos_pi, Real.sin_pi]

private lemma continuous_alphaE : Continuous alphaE := by
  refine continuous_pi fun i => ?_
  fin_cases i <;>
    simp only [alphaE, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
      cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val] <;>
    fun_prop

private noncomputable def sigma1X : SingularSimplex XSet 1 :=
  ⟨fun s => ⟨phiX (ECond_alphaE (s.1 1)), phiX_mem_XSet (ECond_alphaE (s.1 1))⟩, by
    have hcoord : Continuous (fun s : stdSimplex ℝ (Fin 2) => s.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    exact (continuous_quot_mk.comp ((continuous_phiVec (continuous_alphaE.comp hcoord)
      continuous_const continuous_const).subtype_mk _)).subtype_mk _⟩

private noncomputable def sigma2X : SingularSimplex XSet 1 :=
  ⟨fun s => ⟨phiX (ECond_tauE (ECond_alphaE (s.1 1))),
    phiX_mem_XSet (ECond_tauE (ECond_alphaE (s.1 1)))⟩, by
    have hcoord : Continuous (fun s : stdSimplex ℝ (Fin 2) => s.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    exact (continuous_quot_mk.comp ((continuous_phiVec
      (continuous_tauE (continuous_alphaE.comp hcoord))
      continuous_const continuous_const).subtype_mk _)).subtype_mk _⟩

private lemma coboundary_zero_cycle (b : SingularCochain XSet 0) :
    coboundary 0 b sigma1X + coboundary 0 b sigma2X = 0 := by
  simp only [coboundary]
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) * b (sigma1X.comp (faceMap 0 i))) +
      (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) * b (sigma2X.comp (faceMap 0 i))) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul]
  have h10 : sigma1X.comp (faceMap 0 0) = sigma2X.comp (faceMap 0 1) := by
    ext s
    have hs : s = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subsingleton.elim _ _
    subst hs
    show (sigma1X (faceMap 0 0 (stdSimplex.vertex 0))).1 =
      (sigma2X (faceMap 0 1 (stdSimplex.vertex 0))).1
    have hf0 : faceMap 0 0 (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
      simp [faceMap, Fin.succAbove]
    have hf1 : faceMap 0 1 (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
      simp [faceMap, Fin.succAbove]
    rw [hf0, hf1]
    change phiX (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1)) =
      phiX (ECond_tauE (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1)))
    simp only [phiX, phiCP, cpMk, stdSimplex.vertex_coe, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), alphaE_one, alphaE_zero]
  have h11 : sigma1X.comp (faceMap 0 1) = sigma2X.comp (faceMap 0 0) := by
    ext s
    have hs : s = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subsingleton.elim _ _
    subst hs
    show (sigma1X (faceMap 0 1 (stdSimplex.vertex 0))).1 =
      (sigma2X (faceMap 0 0 (stdSimplex.vertex 0))).1
    have hf0 : faceMap 0 0 (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
      simp [faceMap, Fin.succAbove]
    have hf1 : faceMap 0 1 (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
      simp [faceMap, Fin.succAbove]
    rw [hf0, hf1]
    have htau2 : tauE (tauE xBase) = xBase := by ext i; fin_cases i <;> simp [tauE]
    change phiX (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1)) =
      phiX (ECond_tauE (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1)))
    simp only [phiX, phiCP, cpMk, stdSimplex.vertex_coe, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), alphaE_one, alphaE_zero, htau2]
  rw [h10, h11]
  ring

private noncomputable def etaY : SingularSimplex YSet 1 :=
  ⟨fun s => ⟨phiCP (ECond_alphaE (s.1 1)) ((1 - 2 * s.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero),
    phiCP_mem_YSet _ _ _ _⟩, by
    have hcoord : Continuous (fun s : stdSimplex ℝ (Fin 2) => s.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hu : Continuous (fun s : stdSimplex ℝ (Fin 2) => ((1 - 2 * s.1 1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hcoord))
    exact (continuous_quot_mk.comp ((continuous_phiVec (continuous_alphaE.comp hcoord)
      hu continuous_const).subtype_mk _)).subtype_mk _⟩

private noncomputable def rY : SingularSimplex YSet 1 :=
  ⟨fun s => ⟨phiCP (ECond_tauE ECond_xBase) ((1 - 2 * s.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero),
    phiCP_mem_YSet _ _ _ _⟩, by
    have hcoord : Continuous (fun s : stdSimplex ℝ (Fin 2) => s.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hu : Continuous (fun s : stdSimplex ℝ (Fin 2) => ((1 - 2 * s.1 1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hcoord))
    exact (continuous_quot_mk.comp ((continuous_phiVec continuous_const
      hu continuous_const).subtype_mk _)).subtype_mk _⟩

private noncomputable def T1Y : SingularSimplex YSet 2 :=
  ⟨fun t => ⟨phiCP (ECond_alphaE (t.1 1 + t.1 2)) ((1 - 2 * t.1 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero),
    phiCP_mem_YSet _ _ _ _⟩, by
    have hc1 : Continuous (fun t : stdSimplex ℝ (Fin 3) => t.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hc2 : Continuous (fun t : stdSimplex ℝ (Fin 3) => t.1 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    have hu : Continuous (fun t : stdSimplex ℝ (Fin 3) => ((1 - 2 * t.1 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hc2))
    exact (continuous_quot_mk.comp ((continuous_phiVec (continuous_alphaE.comp (hc1.add hc2))
      hu continuous_const).subtype_mk _)).subtype_mk _⟩

private noncomputable def T2Y : SingularSimplex YSet 2 :=
  ⟨fun t => ⟨phiCP (ECond_tauE (ECond_alphaE (t.1 2)))
      ((1 - 2 * t.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero),
    phiCP_mem_YSet _ _ _ _⟩, by
    have hc1 : Continuous (fun t : stdSimplex ℝ (Fin 3) => t.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hc2 : Continuous (fun t : stdSimplex ℝ (Fin 3) => t.1 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    have hu : Continuous (fun t : stdSimplex ℝ (Fin 3) => ((1 - 2 * t.1 1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hc1))
    exact (continuous_quot_mk.comp ((continuous_phiVec
      (continuous_tauE (continuous_alphaE.comp hc2))
      hu continuous_const).subtype_mk _)).subtype_mk _⟩

private lemma faceMap1_0_1 (s : stdSimplex ℝ (Fin 2)) : (faceMap 1 0 s).1 1 = s.1 0 := by
  change FunOnFinite.linearMap ℝ ℝ (0 : Fin 3).succAbove s.1 1 = s.1 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove]
private lemma faceMap1_0_2 (s : stdSimplex ℝ (Fin 2)) : (faceMap 1 0 s).1 2 = s.1 1 := by
  change FunOnFinite.linearMap ℝ ℝ (0 : Fin 3).succAbove s.1 2 = s.1 1
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove]
private lemma faceMap1_1_1 (s : stdSimplex ℝ (Fin 2)) : (faceMap 1 1 s).1 1 = 0 := by
  change FunOnFinite.linearMap ℝ ℝ (1 : Fin 3).succAbove s.1 1 = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove]
private lemma faceMap1_1_2 (s : stdSimplex ℝ (Fin 2)) : (faceMap 1 1 s).1 2 = s.1 1 := by
  change FunOnFinite.linearMap ℝ ℝ (1 : Fin 3).succAbove s.1 2 = s.1 1
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove]
private lemma faceMap1_2_1 (s : stdSimplex ℝ (Fin 2)) : (faceMap 1 2 s).1 1 = s.1 1 := by
  change FunOnFinite.linearMap ℝ ℝ (2 : Fin 3).succAbove s.1 1 = s.1 1
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  simp [Fin.succAbove]
private lemma faceMap1_2_2 (s : stdSimplex ℝ (Fin 2)) : (faceMap 1 2 s).1 2 = 0 := by
  change FunOnFinite.linearMap ℝ ℝ (2 : Fin 3).succAbove s.1 2 = 0
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  simp [Fin.succAbove]

private lemma even_of_Y_cocycle (c : SingularCochain YSet 1) (hc : IsCocycle 1 c) :
    c ((subspaceInclusion XSet_sub_YSet).comp sigma1X) +
      c ((subspaceInclusion XSet_sub_YSet).comp sigma2X) = 2 * c etaY := by
  have hT1 : coboundary 1 c T1Y = 0 := congrFun hc T1Y
  have hT2 : coboundary 1 c T2Y = 0 := congrFun hc T2Y
  simp only [coboundary] at hT1 hT2
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) * c (T1Y.comp (faceMap 1 i)) = 0 at hT1
  change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) * c (T2Y.comp (faceMap 1 i)) = 0 at hT2
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by decide] at hT1 hT2
  have h1_0 : T1Y.comp (faceMap 1 0) = rY := by
    ext s
    have hsum : s.1 0 + s.1 1 = 1 := by have := s.2.2; simpa [Fin.sum_univ_two] using this
    change phiCP (ECond_alphaE ((faceMap 1 0 s).1 1 + (faceMap 1 0 s).1 2))
        ((1 - 2 * (faceMap 1 0 s).1 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) =
      phiCP (ECond_tauE ECond_xBase) ((1 - 2 * s.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)
    simp only [phiCP, cpMk, faceMap1_0_1, faceMap1_0_2, hsum, alphaE_one]
  have h1_1 : T1Y.comp (faceMap 1 1) = etaY := by
    ext s
    change phiCP (ECond_alphaE ((faceMap 1 1 s).1 1 + (faceMap 1 1 s).1 2))
        ((1 - 2 * (faceMap 1 1 s).1 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) =
      phiCP (ECond_alphaE (s.1 1)) ((1 - 2 * s.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)
    simp only [phiCP, cpMk, faceMap1_1_1, faceMap1_1_2, zero_add]
  have h1_2 : T1Y.comp (faceMap 1 2) = (subspaceInclusion XSet_sub_YSet).comp sigma1X := by
    ext s
    change phiCP (ECond_alphaE ((faceMap 1 2 s).1 1 + (faceMap 1 2 s).1 2))
        ((1 - 2 * (faceMap 1 2 s).1 2 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) =
      phiX (ECond_alphaE (s.1 1))
    simp only [phiX, phiCP, cpMk, faceMap1_2_1, faceMap1_2_2, add_zero, mul_zero, sub_zero,
      Complex.ofReal_one]
  have h2_0 : T2Y.comp (faceMap 1 0) = etaY := by
    ext s
    have hsum : s.1 0 + s.1 1 = 1 := by have := s.2.2; simpa [Fin.sum_univ_two] using this
    change phiCP (ECond_tauE (ECond_alphaE ((faceMap 1 0 s).1 2)))
        ((1 - 2 * (faceMap 1 0 s).1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) =
      phiCP (ECond_alphaE (s.1 1)) ((1 - 2 * s.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)
    simp only [phiCP, cpMk, faceMap1_0_1, faceMap1_0_2]
    have h12 : ((1 - 2 * s.1 0 : ℝ) : ℂ) = -((1 - 2 * s.1 1 : ℝ) : ℂ) := by
      norm_cast; linarith
    simp only [h12]
    congr 1
    exact Subtype.ext (phiVec_tau_neg _ _ _)
  have h2_1 : T2Y.comp (faceMap 1 1) = (subspaceInclusion XSet_sub_YSet).comp sigma2X := by
    ext s
    change phiCP (ECond_tauE (ECond_alphaE ((faceMap 1 1 s).1 2)))
        ((1 - 2 * (faceMap 1 1 s).1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) =
      phiX (ECond_tauE (ECond_alphaE (s.1 1)))
    simp only [phiX, phiCP, cpMk, faceMap1_1_1, faceMap1_1_2, mul_zero, sub_zero,
      Complex.ofReal_one]
  have h2_2 : T2Y.comp (faceMap 1 2) = rY := by
    ext s
    change phiCP (ECond_tauE (ECond_alphaE ((faceMap 1 2 s).1 2)))
        ((1 - 2 * (faceMap 1 2 s).1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero) =
      phiCP (ECond_tauE ECond_xBase) ((1 - 2 * s.1 1 : ℝ) : ℂ) 1 (Or.inr one_ne_zero)
    simp only [phiCP, cpMk, faceMap1_2_1, faceMap1_2_2, alphaE_zero]
  rw [h1_0, h1_1, h1_2] at hT1
  rw [h2_0, h2_1, h2_2] at hT2
  linarith

private def GFunc (z : Fin 8 → ℂ) : ℂ :=
  (star (z 4) * z 0 + star (z 6) * z 2) +
    Complex.I * (star (z 5) * z 2 + star (z 7) * z 1)

private lemma GFunc_smul (c : ℂ) (z : Fin 8 → ℂ) :
    GFunc (fun i => c * z i) = ((‖c‖ ^ 2 : ℝ) : ℂ) * GFunc z := by
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [GFunc, star_mul]
  linear_combination
    (star (z 4) * z 0 + star (z 6) * z 2 + Complex.I * (star (z 5) * z 2 + star (z 7) * z 1)) * hcc

private lemma GFunc_phiVec (x : Fin 4 → ℂ) (u v : ℂ) :
    GFunc (phiVec x u v) =
      ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) *
        (x 0 * star (x 2) + Complex.I * x 1 * star (x 3)) * (star u * v) := by
  have h0 : x 0 * star (x 0) = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : x 1 * star (x 1) = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [GFunc, phiVec, star_mul, Complex.ofReal_add]
  linear_combination
    ((x 0 * star (x 2) + Complex.I * x 1 * star (x 3)) * (star u * v)) * h0 +
    ((x 0 * star (x 2) + Complex.I * x 1 * star (x 3)) * (star u * v)) * h1

private lemma F_ne_zero_on_E {x : Fin 4 → ℂ} (hx : ECond x) :
    x 0 * star (x 2) + Complex.I * x 1 * star (x 3) ≠ 0 := by
  intro hF
  have hconj : star (x 0) * x 2 = Complex.I * star (x 1) * x 3 := by
    have := congrArg (starRingEnd ℂ) hF
    simp only [map_add, map_mul, Complex.star_def, Complex.conj_conj, Complex.conj_I,
      map_zero] at this
    rw [Complex.star_def]
    linear_combination this
  have hsq : star (x 0) ^ 2 * x 2 ^ 2 + star (x 1) ^ 2 * x 3 ^ 2 = 0 := by
    have := congrArg (· ^ 2) hconj
    rw [mul_pow, mul_pow, mul_pow, Complex.I_sq] at this
    linear_combination this
  rw [← hx.2.1, ← hx.2.2] at hsq
  have hre : (star (x 0) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
      star (x 1) ^ 2 * (x 0 ^ 2 + 2 * x 1 ^ 2)).re = 0 := by
    rw [hsq, Complex.zero_re]
  have hid : (star (x 0) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
      star (x 1) ^ 2 * (x 0 ^ 2 + 2 * x 1 ^ 2)).re =
      ((x 0).re ^ 2 + (x 0).im ^ 2 - ((x 1).re ^ 2 + (x 1).im ^ 2)) ^ 2 +
      ((x 1).re ^ 2 + (x 1).im ^ 2) ^ 2 +
      (2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im)) ^ 2 := by
    simp [sq, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hid] at hre
  have h1sq : (x 1).re ^ 2 + (x 1).im ^ 2 = 0 := by
    have ha := sq_nonneg ((x 0).re ^ 2 + (x 0).im ^ 2 - ((x 1).re ^ 2 + (x 1).im ^ 2))
    have hc := sq_nonneg (2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im))
    have hb : ((x 1).re ^ 2 + (x 1).im ^ 2) ^ 2 = 0 := by nlinarith
    exact eq_zero_of_pow_eq_zero hb
  have h0sq : (x 0).re ^ 2 + (x 0).im ^ 2 = 0 := by
    have hc := sq_nonneg (2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im))
    have ha : ((x 0).re ^ 2 + (x 0).im ^ 2 - ((x 1).re ^ 2 + (x 1).im ^ 2)) ^ 2 = 0 := by nlinarith
    have := eq_zero_of_pow_eq_zero ha
    linarith
  have h0 : x 0 = 0 := Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  have h1 : x 1 = 0 := Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  exact (ECond_x01_ne_zero hx).elim (· h0) (· h1)

private lemma GFunc_ne_zero_on_USet {z : Fin 8 → ℂ} (hz : z ≠ 0) (hU : cpMk z hz ∈ USet) :
    GFunc z ≠ 0 := by
  rcases YSet_surj hU.1 with ⟨x, hx, u, v, huv, heq⟩
  have hu : u ≠ 0 := by
    intro hu0; apply hU.2; rw [← heq]
    exact (mem_DSet_iff _).mpr (Or.inr (by simp [phiVec, hu0]))
  have hv : v ≠ 0 := by
    intro hv0; apply hU.2; rw [← heq]
    exact (mem_DSet_iff _).mpr (Or.inl (by simp [phiVec, hv0]))
  rcases cpMk_eq_iff.mp heq with ⟨c, hc, hcz⟩
  have hz_eq : z = fun i => c * phiVec x u v i := funext hcz
  rw [hz_eq, GFunc_smul, GFunc_phiVec]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))) ?_
  refine mul_ne_zero (mul_ne_zero ?_ (F_ne_zero_on_E hx))
    (mul_ne_zero (star_ne_zero.mpr hu) hv)
  refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
  rcases ECond_x01_ne_zero hx with h0 | h1
  · have : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0); positivity
  · have : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1); positivity

private noncomputable def gRaw (z : { z : Fin 8 → ℂ // z ≠ 0 }) : ℂ :=
  GFunc z.1 / ((‖GFunc z.1‖ : ℝ) : ℂ)

private lemma gRaw_resp (z w : { z : Fin 8 → ℂ // z ≠ 0 }) (h : (cpSetoid 7).r z w) :
    gRaw z = gRaw w := by
  rcases h with ⟨c, hc, hcw⟩
  have hw : w.1 = fun i => c * z.1 i := funext hcw
  simp only [gRaw, hw, GFunc_smul]
  have hc2 : (0 : ℝ) < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2.le, Complex.ofReal_mul]
  exact (mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc2.ne')).symm

private noncomputable def gCP : CP 7 → ℂ := Quotient.lift gRaw gRaw_resp

private lemma continuous_gCP_USet : Continuous (fun u : USet => gCP u.1) := by
  let W : Set (CP 7) := { p : CP 7 | ∀ (z : Fin 8 → ℂ) (hz : z ≠ 0), cpMk z hz = p → GFunc z ≠ 0 }
  have hopen : IsOpen W := by
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    have hpre : (Quotient.mk (cpSetoid 7)) ⁻¹' W =
        { z : { z : Fin 8 → ℂ // z ≠ 0 } | GFunc z.1 ≠ 0 } := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, W]
      constructor
      · intro h; exact h z.1 z.2 rfl
      · intro h w hw hzw
        rcases cpMk_eq_iff.mp hzw with ⟨c, _, hcw⟩
        have hz_eq : z.1 = fun i => c * w i := funext hcw
        rw [hz_eq, GFunc_smul] at h
        exact right_ne_zero_of_mul h
    change IsOpen ((Quotient.mk (cpSetoid 7)) ⁻¹' W)
    rw [hpre]
    have hG_cont : Continuous (fun z : { z : Fin 8 → ℂ // z ≠ 0 } => GFunc z.1) := by
      have hc : ∀ i : Fin 8, Continuous (fun z : { z : Fin 8 → ℂ // z ≠ 0 } => z.1 i) :=
        fun i => (continuous_apply i).comp continuous_subtype_val
      unfold GFunc
      exact ((continuous_star.comp (hc 4)).mul (hc 0) |>.add
        ((continuous_star.comp (hc 6)).mul (hc 2))).add
        (continuous_const.mul ((continuous_star.comp (hc 5)).mul (hc 2) |>.add
          ((continuous_star.comp (hc 7)).mul (hc 1))))
    exact isOpen_ne.preimage hG_cont
  have hUW : USet ⊆ W := fun p hp z hz hzp => by subst hzp; exact GFunc_ne_zero_on_USet hz hp
  have hqW : Topology.IsQuotientMap
      (Set.MapsTo.restrict (Quotient.mk (cpSetoid 7))
        ((Quotient.mk (cpSetoid 7)) ⁻¹' W) W (Set.mapsTo_preimage _ W)) :=
    isQuotientMap_quotient_mk'.restrictPreimage_isOpen hopen
  have hcontW : Continuous (fun p : W => gCP p.1) := by
    rw [hqW.continuous_iff]
    have hG_cont : Continuous (fun z : (Quotient.mk (cpSetoid 7)) ⁻¹' W => GFunc z.1.1) := by
      have hc : ∀ i : Fin 8,
          Continuous (fun z : (Quotient.mk (cpSetoid 7)) ⁻¹' W => z.1.1 i) :=
        fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
      unfold GFunc
      exact ((continuous_star.comp (hc 4)).mul (hc 0) |>.add
        ((continuous_star.comp (hc 6)).mul (hc 2))).add
        (continuous_const.mul ((continuous_star.comp (hc 5)).mul (hc 2) |>.add
          ((continuous_star.comp (hc 7)).mul (hc 1))))
    have hG_ne : ∀ z : (Quotient.mk (cpSetoid 7)) ⁻¹' W, ((‖GFunc z.1.1‖ : ℝ) : ℂ) ≠ 0 :=
      fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (z.2 z.1.1 z.1.2 rfl))
    exact hG_cont.div (Complex.continuous_ofReal.comp hG_cont.norm) hG_ne
  exact hcontW.comp (continuous_inclusion hUW)

private noncomputable def gMapU : C(USet, ℂ) :=
  ⟨fun u => gCP u.1, continuous_gCP_USet⟩

private lemma gMapU_norm (u : USet) : ‖gMapU u‖ = 1 := by
  rcases u with ⟨p, hp⟩
  refine Quotient.inductionOn p (fun z hp => ?_) hp
  have hne : GFunc z.1 ≠ 0 := GFunc_ne_zero_on_USet z.2 hp
  show ‖GFunc z.1 / ((‖GFunc z.1‖ : ℝ) : ℂ)‖ = 1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hne)]

private noncomputable def simplexSeg {k : ℕ} (x : stdSimplex ℝ (Fin (k + 1))) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : stdSimplex ℝ (Fin (k + 1)) :=
  ⟨fun i => (1 - t) * (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i + t * x.1 i, by
    refine ⟨fun i => ?_, ?_⟩
    · have h0 := (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2.1 i
      have hx := x.2.1 i
      nlinarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2.2, x.2.2]
      ring⟩

private lemma dist_simplexSeg_le {k : ℕ} (x : stdSimplex ℝ (Fin (k + 1)))
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (simplexSeg x t ht0 ht1) (simplexSeg x s hs0 hs1) ≤ |t - s| := by
  rw [Subtype.dist_eq, dist_pi_le_iff (abs_nonneg _)]
  intro i
  simp only [simplexSeg, Real.dist_eq]
  have h0 : 0 ≤ (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i :=
    (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2.1 i
  have h1 : (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2.1 j)
      (Finset.mem_univ i)
    rwa [(stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2.2] at this
  have hx0 : 0 ≤ x.1 i := x.2.1 i
  have hx1 : x.1 i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)
    rwa [x.2.2] at this
  have hdiff : |(1 - t) * (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i + t * x.1 i -
      ((1 - s) * (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i + s * x.1 i)| =
      |t - s| * |x.1 i - (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i| := by
    rw [← abs_mul]; congr 1; ring
  rw [hdiff]
  have hle1 : |x.1 i - (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).1 i| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (t - s)]

private lemma exp_two_pi_I_mul_arg_div {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp (2 * Real.pi * Complex.I * ((w.arg / (2 * Real.pi) : ℝ) : ℂ)) = w := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have heq : (2 * Real.pi * Complex.I * ((w.arg / (2 * Real.pi) : ℝ) : ℂ)) =
      (w.arg : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [heq]
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at this
  exact this

private lemma exists_lift_simplex {k : ℕ} (h : C(stdSimplex ℝ (Fin (k + 1)), ℂ))
    (hh : ∀ x, ‖h x‖ = 1) :
    ∃ H : stdSimplex ℝ (Fin (k + 1)) → ℝ,
      Continuous H ∧
      ∀ x, Complex.exp (2 * Real.pi * Complex.I * (H x : ℂ)) = h x := by
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
  rcases Metric.uniformContinuous_iff.mp huc 1 zero_lt_one with ⟨δ, hδ, hδ_prop⟩
  rcases exists_nat_one_div_lt hδ with ⟨m, hm⟩
  let N : ℕ := m + 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hNδ : 1 / (N : ℝ) < δ := by simpa [N] using hm
  let v0 : stdSimplex ℝ (Fin (k + 1)) := stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))
  let pt : stdSimplex ℝ (Fin (k + 1)) → ℕ → stdSimplex ℝ (Fin (k + 1)) := fun x j =>
    simplexSeg x (min ((j : ℝ) / N) 1) (by positivity) (min_le_right _ _)
  have hpt_cont : ∀ j : ℕ, Continuous (fun x => pt x j) := fun j => by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    simp only [pt, simplexSeg]
    exact continuous_const.add (continuous_const.mul ((continuous_apply i).comp
      continuous_subtype_val))
  let H : stdSimplex ℝ (Fin (k + 1)) → ℝ := fun x =>
    (h v0).arg / (2 * Real.pi) +
      ∑ j ∈ Finset.range N, (h (pt x (j + 1)) / h (pt x j)).arg / (2 * Real.pi)
  refine ⟨H, ?_, ?_⟩
  · refine continuous_const.add (continuous_finset_sum _ fun j hj => ?_)
    have hjN : j < N := Finset.mem_range.mp hj
    refine Continuous.div_const ?_ _
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hq_cont : Continuous (fun y => h (pt y (j + 1)) / h (pt y j)) :=
      (h.continuous.comp (hpt_cont (j + 1))).div (h.continuous.comp (hpt_cont j))
        fun y => norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)
    have hslit : h (pt x (j + 1)) / h (pt x j) ∈ Complex.slitPlane := by
      have hd : dist (pt x (j + 1)) (pt x j) < δ := by
        have hle1 : ((j : ℝ) / N) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hjN.le)
        have hle2 : (((j + 1 : ℕ) : ℝ) / N) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hjN)
        have hdist := dist_simplexSeg_le x
          (s := min ((j : ℝ) / N) 1) (t := min (((j + 1 : ℕ) : ℝ) / N) 1)
          (by positivity) (min_le_right _ _) (by positivity) (min_le_right _ _)
        have hsub : |min (((j + 1 : ℕ) : ℝ) / N) 1 - min ((j : ℝ) / N) 1| = 1 / (N : ℝ) := by
          rw [min_eq_left hle2, min_eq_left hle1]
          push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_pos (div_pos zero_lt_one hNpos)]
        exact lt_of_le_of_lt (hdist.trans_eq hsub) hNδ
      have hlt : ‖h (pt x (j + 1)) / h (pt x j) - 1‖ < 1 := by
        have hne : h (pt x j) ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)
        rw [div_sub_one hne, norm_div, hh, div_one]
        simpa [dist_eq_norm] using hδ_prop hd
      have hre : 0 < (h (pt x (j + 1)) / h (pt x j)).re := by
        have h1 := Complex.re_le_norm (1 - h (pt x (j + 1)) / h (pt x j))
        rw [norm_sub_rev] at h1
        simp only [Complex.sub_re, Complex.one_re] at h1
        linarith
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit)
      hq_cont.continuousAt
  · intro x
    have htele : ∀ r : ℕ, r ≤ N →
        Complex.exp (2 * Real.pi * Complex.I *
          (((h v0).arg / (2 * Real.pi) +
            ∑ j ∈ Finset.range r, (h (pt x (j + 1)) / h (pt x j)).arg / (2 * Real.pi) : ℝ) : ℂ)) =
          h (pt x r) := by
      intro r hr
      induction r with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        rw [exp_two_pi_I_mul_arg_div (hh v0)]
        congr 1; ext i; simp [pt, simplexSeg, v0]
      | succ r ih =>
        rw [Finset.sum_range_succ, ← add_assoc, Complex.ofReal_add, mul_add, Complex.exp_add,
          ih (Nat.le_of_succ_le hr)]
        have hnorm_q : ‖h (pt x (r + 1)) / h (pt x r)‖ = 1 := by
          rw [norm_div, hh, hh, div_one]
        rw [exp_two_pi_I_mul_arg_div hnorm_q]
        have hne : h (pt x r) ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)
        exact mul_div_cancel₀ _ hne
    have hN := htele N le_rfl
    have hptN : pt x N = x := by
      ext i; simp [pt, simplexSeg, div_self hNpos.ne']
    rwa [hptN] at hN

private lemma lift_diff_const_int {k : ℕ} {H₁ H₂ : stdSimplex ℝ (Fin (k + 1)) → ℝ}
    (h1 : Continuous H₁) (h2 : Continuous H₂)
    (heq : ∀ x, Complex.exp (2 * Real.pi * Complex.I * (H₁ x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (H₂ x : ℂ))) :
    ∃ m : ℤ, ∀ x, H₁ x - H₂ x = (m : ℝ) := by
  have hint : ∀ x, ∃ m : ℤ, H₁ x - H₂ x = (m : ℝ) := by
    intro x
    have h0 := heq x
    rw [Complex.exp_eq_exp_iff_exists_int] at h0
    rcases h0 with ⟨m, hm⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
    have hm' : (2 * Real.pi * Complex.I) * ((H₁ x - H₂ x : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I) * (m : ℂ) := by
      push_cast; linear_combination hm
    exact ⟨m, Complex.ofReal_injective (by simpa using mul_left_cancel₀ hpi hm')⟩
  choose f hf using hint
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hcont : Continuous (fun y => H₁ y - H₂ y) := h1.sub h2
    have hmem : (fun y => H₁ y - H₂ y) x ∈ Set.Ioo ((f x : ℝ) - 1 / 2) ((f x : ℝ) + 1 / 2) := by
      dsimp only; rw [hf x]; constructor <;> linarith
    have hopen : IsOpen ((fun y => H₁ y - H₂ y) ⁻¹'
        Set.Ioo ((f x : ℝ) - 1 / 2) ((f x : ℝ) + 1 / 2)) :=
      isOpen_Ioo.preimage hcont
    filter_upwards [hopen.mem_nhds hmem] with y hy
    change H₁ y - H₂ y ∈ Set.Ioo ((f x : ℝ) - 1 / 2) ((f x : ℝ) + 1 / 2) at hy
    rw [hf y, Set.mem_Ioo] at hy
    have hlt1 : f x - 1 < f y := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hy.1])
    have hlt2 : f y < f x + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [hy.2])
    omega
  let v0 : stdSimplex ℝ (Fin (k + 1)) := stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))
  have : ConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    isConnected_iff_connectedSpace.mp
      ((convex_stdSimplex ℝ (Fin (k + 1))).isPathConnected
        ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩).isConnected
  refine ⟨f v0, fun x => ?_⟩
  rw [hf x, hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ v0)]

private noncomputable def theta0 (u : USet) : ℝ :=
  (gMapU u).arg / (2 * Real.pi)

private lemma lift_endpoint_is_int (σ : SingularSimplex USet 1) {H : stdSimplex ℝ (Fin 2) → ℝ}
    (hH : ∀ s, Complex.exp (2 * Real.pi * Complex.I * (H s : ℂ)) = gMapU (σ s)) :
    ∃ m : ℤ, (m : ℝ) =
      (H (stdSimplex.vertex 1) - H (stdSimplex.vertex 0)) -
      (theta0 (σ (stdSimplex.vertex 1)) - theta0 (σ (stdSimplex.vertex 0))) := by
  have heq : ∀ j : Fin 2, ∃ m : ℤ,
      H (stdSimplex.vertex j) - theta0 (σ (stdSimplex.vertex j)) = (m : ℝ) := by
    intro j
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (H (stdSimplex.vertex j) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (theta0 (σ (stdSimplex.vertex j)) : ℂ)) := by
      rw [hH, theta0, exp_two_pi_I_mul_arg_div (gMapU_norm _)]
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    rcases h1 with ⟨m, hm⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
    have hm' : (2 * Real.pi * Complex.I) *
        ((H (stdSimplex.vertex j) - theta0 (σ (stdSimplex.vertex j)) : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I) * (m : ℂ) := by
      push_cast; linear_combination hm
    exact ⟨m, Complex.ofReal_injective (by simpa using mul_left_cancel₀ hpi hm')⟩
  rcases heq 0 with ⟨m0, hm0⟩
  rcases heq 1 with ⟨m1, hm1⟩
  refine ⟨m1 - m0, ?_⟩
  push_cast; linarith

private noncomputable def cU : SingularCochain USet 1 := fun σ =>
  let hlift := exists_lift_simplex (gMapU.comp σ) (fun s => gMapU_norm (σ s))
  (lift_endpoint_is_int σ hlift.choose_spec.2).choose

private lemma cU_spec (σ : SingularSimplex USet 1) {H : stdSimplex ℝ (Fin 2) → ℝ}
    (hH_cont : Continuous H)
    (hH : ∀ s, Complex.exp (2 * Real.pi * Complex.I * (H s : ℂ)) = gMapU (σ s)) :
    ((cU σ : ℤ) : ℝ) =
      (H (stdSimplex.vertex 1) - H (stdSimplex.vertex 0)) -
      (theta0 (σ (stdSimplex.vertex 1)) - theta0 (σ (stdSimplex.vertex 0))) := by
  dsimp only [cU]
  set hlift := exists_lift_simplex (gMapU.comp σ) (fun s => gMapU_norm (σ s))
  rw [(lift_endpoint_is_int σ hlift.choose_spec.2).choose_spec]
  rcases lift_diff_const_int hlift.choose_spec.1 hH_cont
    (fun s => (hlift.choose_spec.2 s).trans (hH s).symm) with ⟨m, hm⟩
  have hm0 := hm (stdSimplex.vertex 0)
  have hm1 := hm (stdSimplex.vertex 1)
  linarith

private lemma cU_isCocycle : IsCocycle 1 cU := by
  funext τ
  rcases exists_lift_simplex (gMapU.comp τ) (fun t => gMapU_norm (τ t)) with ⟨H, hH_cont, hH⟩
  have hcast : ((coboundary 1 cU τ : ℤ) : ℝ) = 0 := by
    simp only [coboundary]
    change (((∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) * cU (τ.comp (faceMap 1 i))) : ℤ) : ℝ) = 0
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
      Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by decide]
    push_cast
    have h0 := cU_spec (τ.comp (faceMap 1 0)) (hH_cont.comp (faceMap 1 0).continuous)
      (fun s => hH (faceMap 1 0 s))
    have h1 := cU_spec (τ.comp (faceMap 1 1)) (hH_cont.comp (faceMap 1 1).continuous)
      (fun s => hH (faceMap 1 1 s))
    have h2 := cU_spec (τ.comp (faceMap 1 2)) (hH_cont.comp (faceMap 1 2).continuous)
      (fun s => hH (faceMap 1 2 s))
    have f00 : faceMap 1 0 (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
      simp [faceMap, Fin.succAbove]
    have f01 : faceMap 1 0 (stdSimplex.vertex 1) = stdSimplex.vertex 2 := by
      simp [faceMap, Fin.succAbove]
    have f10 : faceMap 1 1 (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
      simp [faceMap, Fin.succAbove]
    have f11 : faceMap 1 1 (stdSimplex.vertex 1) = stdSimplex.vertex 2 := by
      simp [faceMap, Fin.succAbove]
    have f20 : faceMap 1 2 (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
      simp [faceMap, Fin.succAbove]
    have f21 : faceMap 1 2 (stdSimplex.vertex 1) = stdSimplex.vertex 1 := by
      simp [faceMap, Fin.succAbove]
    simp only [ContinuousMap.comp_apply, Function.comp_apply, f00, f01, f10, f11, f20,
      f21] at h0 h1 h2
    linarith
  exact_mod_cast hcast

private lemma cU_cycle_eq_one :
    cU ((subspaceInclusion XSet_sub_USet).comp sigma1X) +
      cU ((subspaceInclusion XSet_sub_USet).comp sigma2X) = 1 := by
  let Fα : ℝ → ℂ := fun t =>
    ((Real.cos (Real.pi * t) : ℝ) : ℂ) +
      Complex.I * ((Real.sin (Real.pi * t) * Real.sqrt (1 + Real.sin (Real.pi * t) ^ 2) : ℝ) : ℂ)
  have hG1 : ∀ t : ℝ, GFunc (phiVec (alphaE t) 1 1) = Fα t := by
    intro t
    rw [GFunc_phiVec]
    have hnorm : ‖alphaE t 0‖ ^ 2 + ‖alphaE t 1‖ ^ 2 = 1 := by
      simp only [alphaE, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    rw [hnorm]
    simp only [alphaE, Fα, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
      cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val,
      star_one, mul_one, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one, one_mul]
    push_cast; ring
  have hG2 : ∀ t : ℝ, GFunc (phiVec (tauE (alphaE t)) 1 1) = -Fα t := by
    intro t
    have : phiVec (tauE (alphaE t)) 1 1 = phiVec (alphaE t) (-1) 1 := by
      simpa using phiVec_tau_neg (alphaE t) (-1) 1
    rw [this, GFunc_phiVec]
    have hnorm : ‖alphaE t 0‖ ^ 2 + ‖alphaE t 1‖ ^ 2 = 1 := by
      simp only [alphaE, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    rw [hnorm]
    simp only [alphaE, Fα, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_2, cons_val_3,
      cons_val_4, cons_val_5, cons_val_6, cons_val_7, Matrix.cons_val,
      star_neg, star_one, mul_one, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one,
      one_mul]
    push_cast; ring
  have hFα_slit : ∀ t ∈ Set.Icc (0 : ℝ) 1, -Complex.I * Fα t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    have hre : (-Complex.I * Fα t).re =
        Real.sin (Real.pi * t) * Real.sqrt (1 + Real.sin (Real.pi * t) ^ 2) := by
      simp only [Fα, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (-Complex.I * Fα t).im = -Real.cos (Real.pi * t) := by
      simp only [Fα, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    by_cases hsin : Real.sin (Real.pi * t) = 0
    · right
      rw [him]
      have hcs : Real.cos (Real.pi * t) ^ 2 = 1 := by
        nlinarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
      intro h0
      have : Real.cos (Real.pi * t) = 0 := by linarith
      rw [this] at hcs; norm_num at hcs
    · left
      rw [hre]
      have hsin_pos : 0 < Real.sin (Real.pi * t) :=
        lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
          (by nlinarith [Real.pi_pos, ht.2])) (Ne.symm hsin)
      exact mul_pos hsin_pos (Real.sqrt_pos.mpr (by positivity))
  let H1 : stdSimplex ℝ (Fin 2) → ℝ := fun s =>
    1 / 4 + (-Complex.I * Fα (s.1 1)).arg / (2 * Real.pi)
  let H2 : stdSimplex ℝ (Fin 2) → ℝ := fun s => 1 / 2 + H1 s
  have hs1_mem : ∀ s : stdSimplex ℝ (Fin 2), s.1 1 ∈ Set.Icc (0 : ℝ) 1 := fun s => by
    refine ⟨s.2.1 1, ?_⟩
    have := Finset.single_le_sum (fun j _ => s.2.1 j) (Finset.mem_univ (1 : Fin 2))
    rwa [s.2.2] at this
  have hH1_cont : Continuous H1 := by
    refine continuous_const.add (Continuous.div_const ?_ _)
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have hc : Continuous (fun u : stdSimplex ℝ (Fin 2) => u.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hF_cont : Continuous (fun u : stdSimplex ℝ (Fin 2) => -Complex.I * Fα (u.1 1)) := by
      refine continuous_const.mul ?_
      have hcos : Continuous (fun u : stdSimplex ℝ (Fin 2) =>
          ((Real.cos (Real.pi * u.1 1) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul hc))
      have hsin : Continuous (fun u : stdSimplex ℝ (Fin 2) => Real.sin (Real.pi * u.1 1)) :=
        Real.continuous_sin.comp (continuous_const.mul hc)
      have hsq : Continuous (fun u : stdSimplex ℝ (Fin 2) =>
          Real.sqrt (1 + Real.sin (Real.pi * u.1 1) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add (hsin.pow 2))
      exact hcos.add (continuous_const.mul (Complex.continuous_ofReal.comp (hsin.mul hsq)))
    exact ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (hFα_slit (s.1 1) (hs1_mem s))) hF_cont.continuousAt
  have hH1_lift : ∀ s : stdSimplex ℝ (Fin 2),
      Complex.exp (2 * Real.pi * Complex.I * (H1 s : ℂ)) =
        gMapU ((subspaceInclusion XSet_sub_USet).comp sigma1X s) := by
    intro s
    show Complex.exp (2 * Real.pi * Complex.I * (H1 s : ℂ)) =
      GFunc (phiVec (alphaE (s.1 1)) 1 1) / ((‖GFunc (phiVec (alphaE (s.1 1)) 1 1)‖ : ℝ) : ℂ)
    rw [hG1]
    have hne : Fα (s.1 1) ≠ 0 := by
      intro h0; have := hFα_slit (s.1 1) (hs1_mem s)
      rw [h0, mul_zero, Complex.mem_slitPlane_iff] at this; simp at this
    have hnorm : ‖(-Complex.I * Fα (s.1 1)) / ((‖Fα (s.1 1)‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hne)]
    have harg : ((-Complex.I * Fα (s.1 1)) / ((‖Fα (s.1 1)‖ : ℝ) : ℂ)).arg =
        (-Complex.I * Fα (s.1 1)).arg := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hne))]
    dsimp only [H1]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have hq1 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = Complex.I := by
      have : (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_div_two_mul_I]
    rw [hq1, ← harg, exp_two_pi_I_mul_arg_div hnorm]
    have : Complex.I * (-Complex.I * Fα (s.1 1)) = Fα (s.1 1) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [mul_div_assoc', this]
  have hH2_lift : ∀ s : stdSimplex ℝ (Fin 2),
      Complex.exp (2 * Real.pi * Complex.I * (H2 s : ℂ)) =
        gMapU ((subspaceInclusion XSet_sub_USet).comp sigma2X s) := by
    intro s
    show Complex.exp (2 * Real.pi * Complex.I * (H2 s : ℂ)) =
      GFunc (phiVec (tauE (alphaE (s.1 1))) 1 1) /
        ((‖GFunc (phiVec (tauE (alphaE (s.1 1))) 1 1)‖ : ℝ) : ℂ)
    rw [hG2, norm_neg, neg_div]
    dsimp only [H2]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hH1_lift s]
    have hhalf : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      have : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hhalf, neg_one_mul]
    show -(GFunc (phiVec (alphaE (s.1 1)) 1 1) /
        ((‖GFunc (phiVec (alphaE (s.1 1)) 1 1)‖ : ℝ) : ℂ)) = _
    rw [hG1]
  have hspec1 := cU_spec ((subspaceInclusion XSet_sub_USet).comp sigma1X) hH1_cont hH1_lift
  have hH2_cont : Continuous H2 := continuous_const.add hH1_cont
  have hspec2 := cU_spec ((subspaceInclusion XSet_sub_USet).comp sigma2X) hH2_cont hH2_lift
  have hH1_0 : H1 (stdSimplex.vertex 0) = 0 := by
    simp only [H1, stdSimplex.vertex_coe, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Fα, mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, Complex.ofReal_one,
      Complex.ofReal_zero, add_zero, mul_one, Complex.arg_neg_I]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hH1_1 : H1 (stdSimplex.vertex 1) = 1 / 2 := by
    have hval : -Complex.I * Fα 1 = Complex.I := by
      simp [Fα, Real.cos_pi, Real.sin_pi]
    dsimp only [H1]
    rw [Pi.single_eq_same, hval, Complex.arg_I]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hH2_0 : H2 (stdSimplex.vertex 0) = 1 / 2 := by simp [H2, hH1_0]
  have hH2_1 : H2 (stdSimplex.vertex 1) = 1 := by simp [H2, hH1_1]; norm_num
  have hv10 : (subspaceInclusion XSet_sub_USet).comp sigma1X (stdSimplex.vertex 1) =
      (subspaceInclusion XSet_sub_USet).comp sigma2X (stdSimplex.vertex 0) := by
    apply Subtype.ext
    change phiX (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1)) =
      phiX (ECond_tauE (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1)))
    simp only [phiX, phiCP, cpMk, stdSimplex.vertex_coe, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), alphaE_one, alphaE_zero]
  have hv01 : (subspaceInclusion XSet_sub_USet).comp sigma1X (stdSimplex.vertex 0) =
      (subspaceInclusion XSet_sub_USet).comp sigma2X (stdSimplex.vertex 1) := by
    have htau2 : tauE (tauE xBase) = xBase := by ext i; fin_cases i <;> simp [tauE]
    apply Subtype.ext
    change phiX (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (0 : Fin 2)).1 1)) =
      phiX (ECond_tauE (ECond_alphaE ((stdSimplex.vertex (S := ℝ) (1 : Fin 2)).1 1)))
    simp only [phiX, phiCP, cpMk, stdSimplex.vertex_coe, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), alphaE_one, alphaE_zero, htau2]
  have hsum : ((cU ((subspaceInclusion XSet_sub_USet).comp sigma1X) +
      cU ((subspaceInclusion XSet_sub_USet).comp sigma2X) : ℤ) : ℝ) = 1 := by
    push_cast
    rw [hspec1, hspec2, hH1_0, hH1_1, hH2_0, hH2_1, hv10, hv01]
    ring
  exact_mod_cast hsum

private lemma range_pullback_ne :
    Set.range (cohomologyPullback (subspaceInclusion XSet_sub_USet) 1) ≠
      Set.range (cohomologyPullback (subspaceInclusion XSet_sub_YSet) 1) := by
  intro heq
  let clsU : SingularCohomology XSet 1 :=
    cohomologyPullback (subspaceInclusion XSet_sub_USet) 1
      (Quotient.mk (cohomSetoid USet 1) ⟨cU, cU_isCocycle⟩)
  have hmem : clsU ∈ Set.range (cohomologyPullback (subspaceInclusion XSet_sub_YSet) 1) := by
    rw [← heq]
    exact ⟨Quotient.mk (cohomSetoid USet 1) ⟨cU, cU_isCocycle⟩, rfl⟩
  rcases hmem with ⟨qY, hqY⟩
  refine Quotient.inductionOn qY (fun cY hqY => ?_) hqY
  have hrel : (cohomSetoid XSet 1).r
      ⟨cochainPullback (subspaceInclusion XSet_sub_YSet) 1 cY.1, _⟩
      ⟨cochainPullback (subspaceInclusion XSet_sub_USet) 1 cU, _⟩ :=
    Quotient.exact hqY
  rcases hrel with ⟨b, hb⟩
  have h1 := congrFun hb sigma1X
  have h2 := congrFun hb sigma2X
  have hsum_b := coboundary_zero_cycle b
  have hsum_Y := even_of_Y_cocycle cY.1 cY.2
  have hsum_U := cU_cycle_eq_one
  simp only [Pi.sub_apply, cochainPullback] at h1 h2
  omega

theorem main_proof :
    ∃ (N dX dY : ℕ) (X Y U : Set (CP N)) (hXY : X ⊆ Y) (hXU : X ⊆ U),
      IsSmoothProjectiveVariety X dX ∧
      IsSmoothProjectiveVariety Y dY ∧
      IsZariskiOpenIn U Y ∧
      ∃ n : ℕ,
        Set.range (cohomologyPullback (subspaceInclusion hXU) n) ≠
        Set.range (cohomologyPullback (subspaceInclusion hXY) n) :=
  ⟨7, 1, 2, XSet, YSet, USet, XSet_sub_YSet, XSet_sub_USet,
   ⟨by decide, XSet_zariskiClosed, XSet_isCompact, XSet_isConnected, XSet_smooth_at⟩,
   ⟨by decide, YSet_zariskiClosed, YSet_isCompact, YSet_isConnected, YSet_smooth_at⟩,
   USet_zariskiOpen,
   1, range_pullback_ne⟩

end MO37566Proof

theorem OMA.solution : type_of% @OMA.S_mo_37566.main :=
  MO37566Proof.main_proof
