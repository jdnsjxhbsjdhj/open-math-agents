import OMAStatements.S_mo_371263

/-!
# Proof of mo-371263 (Formal smoothness and the cotangent complex)

Source: https://mathoverflow.net/questions/371263

We prove that for any field `k` and any formally smooth `k`-algebra `A` expressible as a
filtered colimit of finite-type `k`-algebras with smooth transition maps, the simplicial
cotangent complex `L_{A/k}` is quasi-isomorphic to `Ω[A⁄k]` in degree zero. The proof proceeds
in four self-contained parts:
1. Basic simplicial and double-complex homological algebra (`BasicSimplicial`, `DoubleComplex`,
   `SimplicialTransfer`), including the free-algebra cotangent resolution and simplicial
   algebra transfer theorems.
2. Flat bar-resolution cotangent transfer (`BarHelpers`, `BarResolution`) proving
   `CotangentComplexQuasiIsoToKaehler` for quotients by a flat regular sequence.
3. Smooth cotangent complex vanishing (`SmoothCotangent`): localizations of polynomial
   algebras, standard smooth algebras, reverse localization transfer, and arbitrary smooth
   `k`-algebras.
4. Filtered-colimit descent (`FilteredColimitDescent`): flatness and projectivity descent for
   `Ω[B.obj i ⁄ k]`, `H¹`-cotangent descent producing a smooth stage `j₀`, and lifting/killing
   higher cotangent cycles to smooth stages.
-/

open CategoryTheory Limits KaehlerDifferential
open scoped TensorProduct

namespace OMA_371263

open OMA.S_mo_371263

/-! ### Part A: Basic algebraic and simplicial properties of `L_{A/k}` -/

section BasicSimplicial

variable {k : Type} [CommRing k]

lemma derivation_aeval_eq_sum {σ B M : Type*} [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]
    (D : Derivation k B M) (φ : σ → B) (p : MvPolynomial σ k) :
    D (MvPolynomial.aeval φ p) =
      ∑ s ∈ p.vars, MvPolynomial.aeval φ (MvPolynomial.pderiv s p) • D (φ s) := by
  classical
  suffices h : ∀ (S : Finset σ), p.vars ⊆ S →
      D (MvPolynomial.aeval φ p) =
        ∑ s ∈ S, MvPolynomial.aeval φ (MvPolynomial.pderiv s p) • D (φ s) from
    h p.vars Finset.Subset.rfl
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro S _
    simp
  | add p q hp hq =>
    intro S hS
    let T := S ∪ p.vars ∪ q.vars
    have hSp : p.vars ⊆ T := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have hSq : q.vars ⊆ T := fun x hx =>
      Finset.mem_union_right _ hx
    have h1 := hp T hSp
    have h2 := hq T hSq
    rw [map_add, map_add, h1, h2, ← Finset.sum_add_distrib]
    have hsub : S ⊆ T := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    have hT :
        ∑ x ∈ T,
          (MvPolynomial.aeval φ (MvPolynomial.pderiv x p) • D (φ x) +
            MvPolynomial.aeval φ (MvPolynomial.pderiv x q) • D (φ x)) =
        ∑ x ∈ T, MvPolynomial.aeval φ (MvPolynomial.pderiv x (p + q)) • D (φ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_add, map_add, add_smul]
    rw [hT]
    symm
    refine Finset.sum_subset hsub fun s _ hs => ?_
    have hns : s ∉ (p + q).vars := fun h => hs (hS h)
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hns, map_zero, zero_smul]
  | mul_X p t hp =>
    intro S hS
    let T := insert t (S ∪ p.vars)
    have hTp : p.vars ⊆ T := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
    have h1 := hp T hTp
    rw [map_mul, MvPolynomial.aeval_X, D.leibniz, h1]
    have hcalc : ∀ s ∈ T,
        MvPolynomial.aeval φ (MvPolynomial.pderiv s (p * MvPolynomial.X t)) • D (φ s) =
        MvPolynomial.aeval φ (MvPolynomial.pderiv s p) • (φ t • D (φ s)) +
        (if s = t then MvPolynomial.aeval φ p • D (φ t) else 0) := by
      intro s _
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        map_mul, MvPolynomial.aeval_X]
      by_cases hst : s = t
      · subst hst
        simp only [↓reduceIte, map_one, mul_one, add_smul, mul_smul]
      · simp only [Ne.symm hst, ↓reduceIte, map_zero, mul_zero, add_zero, hst, mul_smul]
    have hsumT :
        ∑ s ∈ T, MvPolynomial.aeval φ (MvPolynomial.pderiv s (p * MvPolynomial.X t)) • D (φ s) =
        φ t • (∑ s ∈ T, MvPolynomial.aeval φ (MvPolynomial.pderiv s p) • D (φ s)) +
        MvPolynomial.aeval φ p • D (φ t) := by
      rw [Finset.sum_congr rfl hcalc, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => (smul_comm _ _ _).symm
      · simp [T]
    rw [add_comm, ← hsumT]
    have hsub : S ⊆ T := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    symm
    refine Finset.sum_subset hsub fun s _ hs => ?_
    have hns : s ∉ (p * MvPolynomial.X t).vars := fun h => hs (hS h)
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hns, map_zero, zero_smul]

lemma pderiv_aeval_eq_sum {σ τ : Type*} (φ : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) (t : τ) :
    MvPolynomial.pderiv t (MvPolynomial.aeval φ p) =
      ∑ s ∈ p.vars, MvPolynomial.aeval φ (MvPolynomial.pderiv s p) *
        MvPolynomial.pderiv t (φ s) := by
  simpa [smul_eq_mul] using
    derivation_aeval_eq_sum (k := k) (MvPolynomial.pderiv t) φ p

@[simp]
lemma iterFreeAug_zero {A : Type} [CommRing A] [Algebra k A] (a : A) :
    iterFreeAug k A 0 a = a := rfl

lemma iterFreeEval_X {A : Type} [CommRing A] [Algebra k A] (n : ℕ) (x : iterFree k A n) :
    iterFreeEval k A n (MvPolynomial.X x) = x := by
  change MvPolynomial.aeval id (MvPolynomial.X x) = x
  rw [MvPolynomial.aeval_X, id_eq]

lemma iterFreeAug_succ_X {A : Type} [CommRing A] [Algebra k A] (n : ℕ) (x : iterFree k A n) :
    iterFreeAug k A (n + 1) (MvPolynomial.X x) = iterFreeAug k A n x := by
  change iterFreeAug k A n (iterFreeEval k A n (MvPolynomial.X x)) = iterFreeAug k A n x
  rw [iterFreeEval_X]

@[simp]
lemma resFace_zero_eq {A : Type} [CommRing A] [Algebra k A] (i : Fin 1) :
    resFace k A 0 i = iterFreeEval k A 0 := rfl

@[simp]
lemma resFace_succ_zero {A : Type} [CommRing A] [Algebra k A] (n : ℕ) :
    resFace k A (n + 1) 0 = iterFreeEval k A (n + 1) := rfl

@[simp]
lemma resFace_succ_succ {A : Type} [CommRing A] [Algebra k A] (n : ℕ) (j : Fin (n + 1)) :
    resFace k A (n + 1) j.succ = MvPolynomial.rename (resFace k A n j) := rfl

lemma iterFreeAug_comp_resFace {A : Type} [CommRing A] [Algebra k A] :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      (iterFreeAug k A n).comp (resFace k A n i) = iterFreeAug k A (n + 1)
  | 0, i => by
    fin_cases i
    rfl
  | n + 1, i => by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      apply MvPolynomial.algHom_ext
      intro p
      simp only [resFace_succ_succ, AlgHom.comp_apply, MvPolynomial.rename_X]
      rw [iterFreeAug_succ_X, iterFreeAug_succ_X]
      exact AlgHom.congr_fun (iterFreeAug_comp_resFace n j) p

lemma resFace_comp_resFace {A : Type} [CommRing A] [Algebra k A] :
    ∀ (n : ℕ) (i j : Fin (n + 1)), i ≤ j →
      (resFace k A n i).comp (resFace k A (n + 1) j.succ) =
      (resFace k A n j).comp (resFace k A (n + 1) i.castSucc)
  | 0, i, j, _ => by
    fin_cases i; fin_cases j
    apply MvPolynomial.algHom_ext
    intro p
    change iterFreeEval k A 0 (resFace k A 1 (Fin.succ 0) (MvPolynomial.X p)) =
      iterFreeEval k A 0 (resFace k A 1 0 (MvPolynomial.X p))
    rw [resFace_succ_succ, resFace_succ_zero, MvPolynomial.rename_X, iterFreeEval_X,
      iterFreeEval_X, resFace_zero_eq]
  | n + 1, i, j, hij => by
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro _
        apply MvPolynomial.algHom_ext
        intro p
        change iterFreeEval k A (n + 1) (resFace k A (n + 2) (Fin.succ 0) (MvPolynomial.X p)) =
          iterFreeEval k A (n + 1) (resFace k A (n + 2) 0 (MvPolynomial.X p))
        rw [resFace_succ_succ, resFace_succ_zero, MvPolynomial.rename_X, resFace_succ_zero,
          iterFreeEval_X, iterFreeEval_X]
      · intro j' _
        apply MvPolynomial.algHom_ext
        intro p
        change iterFreeEval k A (n + 1)
            (resFace k A (n + 2) j'.succ.succ (MvPolynomial.X p)) =
          resFace k A (n + 1) j'.succ (resFace k A (n + 2) 0 (MvPolynomial.X p))
        rw [resFace_succ_succ, resFace_succ_zero, resFace_succ_succ, MvPolynomial.rename_X,
          iterFreeEval_X, iterFreeEval_X]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h
        exact absurd h (Fin.not_le.mpr (Fin.succ_pos i'))
      · intro j' h
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp h
        apply MvPolynomial.algHom_ext
        intro p
        simp only [Fin.castSucc_succ, resFace_succ_succ, AlgHom.comp_apply, MvPolynomial.rename_X]
        exact congrArg MvPolynomial.X
          (AlgHom.congr_fun (resFace_comp_resFace n i' j' hij') p)

@[simp]
lemma cotangentFace_zero_single {A : Type} [CommRing A] [Algebra k A] (m : ℕ)
    (p : MvPolynomial (iterFree k A m) k) (a : A) :
    cotangentFace k A m 0 (Finsupp.single p a) =
      a • ∑ t ∈ p.vars,
        iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single t 1 := by
  classical
  change (Finsupp.lsum A fun p : MvPolynomial (iterFree k A m) k =>
      LinearMap.toSpanSingleton A (iterFree k A m →₀ A)
        (∑ t ∈ MvPolynomial.vars p,
          iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single t 1))
      (Finsupp.single p a) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

@[simp]
lemma cotangentFace_succ_single {A : Type} [CommRing A] [Algebra k A] (m : ℕ)
    (j : Fin (m + 1)) (p : iterFree k A (m + 1)) (a : A) :
    cotangentFace k A m j.succ (Finsupp.single p a) =
      Finsupp.single (resFace k A m j p) a := by
  classical
  simp [cotangentFace]

lemma cotangentFace_zero_eq_sum {A : Type} [CommRing A] [Algebra k A] (m : ℕ)
    (p : MvPolynomial (iterFree k A m) k)
    (S : Finset (iterFree k A m)) (hS : p.vars ⊆ S) :
    cotangentFace k A m 0 (Finsupp.single p 1) =
      ∑ t ∈ S, iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single t (1 : A) := by
  classical
  rw [cotangentFace_zero_single, one_smul]
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars ht, map_zero, zero_smul]

lemma cotangentFace_comp {A : Type} [CommRing A] [Algebra k A] (m : ℕ)
    (i j : Fin (m + 2)) (hij : i ≤ j) :
    (cotangentFace k A m i).comp (cotangentFace k A (m + 1) j.succ) =
    (cotangentFace k A m j).comp (cotangentFace k A (m + 1) i.castSucc) := by
  classical
  refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
  change cotangentFace k A m i (cotangentFace k A (m + 1) j.succ (Finsupp.single q 1)) =
    cotangentFace k A m j (cotangentFace k A (m + 1) i.castSucc (Finsupp.single q 1))
  revert hij
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · intro _
      rw [Fin.castSucc_zero, cotangentFace_succ_single, resFace_succ_zero,
        cotangentFace_zero_single (m + 1) q 1, one_smul, map_sum]
      let T : Finset (iterFree k A m) :=
        (MvPolynomial.aeval id q : MvPolynomial (iterFree k A m) k).vars ∪
          q.vars.biUnion MvPolynomial.vars
      change cotangentFace k A m 0 (Finsupp.single (MvPolynomial.aeval id q) 1) = _
      rw [cotangentFace_zero_eq_sum m (MvPolynomial.aeval id q) T Finset.subset_union_left]
      have hrhs :
          ∑ p ∈ q.vars, cotangentFace k A m 0
            (iterFreeAug k A (m + 2) (MvPolynomial.pderiv p q) • Finsupp.single p (1 : A)) =
          ∑ p ∈ q.vars, ∑ t ∈ T,
            (iterFreeAug k A (m + 2) (MvPolynomial.pderiv p q) *
              iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p)) • Finsupp.single t (1 : A) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [LinearMap.map_smul, cotangentFace_zero_eq_sum m p T
          (Finset.Subset.trans (Finset.subset_biUnion_of_mem MvPolynomial.vars hp)
            Finset.subset_union_right), Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => by rw [smul_smul]
      rw [hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pderiv_aeval_eq_sum id q t, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul]
      rfl
    · intro j' _
      rw [Fin.castSucc_zero, cotangentFace_succ_single, resFace_succ_succ,
        cotangentFace_zero_single (m + 1) q 1, one_smul, map_sum]
      have hvars : (MvPolynomial.rename (resFace k A m j') q).vars ⊆
          q.vars.image (resFace k A m j') := MvPolynomial.vars_rename _ _
      rw [cotangentFace_zero_eq_sum m _ (q.vars.image (resFace k A m j')) hvars]
      have hlhs :
          ∑ t ∈ q.vars.image (resFace k A m j'),
            iterFreeAug k A (m + 1)
              (MvPolynomial.pderiv t (MvPolynomial.rename (resFace k A m j') q)) •
              Finsupp.single t (1 : A) =
          ∑ t ∈ q.vars.image (resFace k A m j'),
            ∑ p ∈ q.vars with resFace k A m j' p = t,
              iterFreeAug k A (m + 2) (MvPolynomial.pderiv p q) • Finsupp.single t (1 : A) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hp : MvPolynomial.pderiv t (MvPolynomial.rename (resFace k A m j') q) =
            ∑ p ∈ q.vars, MvPolynomial.rename (resFace k A m j') (MvPolynomial.pderiv p q) *
              MvPolynomial.pderiv t (MvPolynomial.X (resFace k A m j' p)) := by
          simpa [MvPolynomial.rename_eq_aeval] using
            pderiv_aeval_eq_sum (k := k) (MvPolynomial.X ∘ resFace k A m j') q t
        rw [hp, map_sum, Finset.sum_smul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [MvPolynomial.pderiv_X, Pi.single_apply, map_mul]
        by_cases hpt : resFace k A m j' p = t
        · simp only [hpt, ↓reduceIte, map_one, mul_one]
          have haug : iterFreeAug k A (m + 1)
              (MvPolynomial.rename (resFace k A m j') (MvPolynomial.pderiv p q)) =
              iterFreeAug k A (m + 2) (MvPolynomial.pderiv p q) :=
            AlgHom.congr_fun (iterFreeAug_comp_resFace (m + 1) j'.succ) _
          rw [haug]
        · simp [hpt]
      rw [hlhs]
      have hrhs :
          ∑ p ∈ q.vars, cotangentFace k A m j'.succ
            (iterFreeAug k A (m + 2) (MvPolynomial.pderiv p q) • Finsupp.single p (1 : A)) =
          ∑ p ∈ q.vars,
            iterFreeAug k A (m + 2) (MvPolynomial.pderiv p q) •
              Finsupp.single (resFace k A m j' p) (1 : A) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [LinearMap.map_smul, cotangentFace_succ_single]
      rw [hrhs, ← Finset.sum_fiberwise_of_maps_to (g := resFace k A m j')
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
  · intro i'
    refine Fin.cases ?_ ?_ j
    · intro h
      exact absurd h (Fin.not_le.mpr (Fin.succ_pos i'))
    · intro j' h
      have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp h
      rw [Fin.castSucc_succ, cotangentFace_succ_single, cotangentFace_succ_single,
        cotangentFace_succ_single, cotangentFace_succ_single]
      exact congrArg (fun x => Finsupp.single x (1 : A))
        (AlgHom.congr_fun (resFace_comp_resFace m i' j' hij') q)

lemma alternating_sum_comp_eq_zero {M₀ M₁ M₂ A : Type*} [CommRing A]
    [AddCommGroup M₀] [Module A M₀] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (n : ℕ)
    (d₀ : Fin (n + 1) → (M₁ →ₗ[A] M₀)) (d₁ : Fin (n + 2) → (M₂ →ₗ[A] M₁))
    (h : ∀ i j : Fin (n + 1), i ≤ j → (d₀ i).comp (d₁ j.succ) = (d₀ j).comp (d₁ i.castSucc)) :
    (∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • d₀ i).comp
      (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • d₁ j) = 0 := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, LinearMap.zero_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hpart : ∀ x : Fin (n + 1) × Fin (n + 2),
      ((-1 : ℤ) ^ (x.2 : ℕ) * (-1 : ℤ) ^ (x.1 : ℕ)) • d₀ x.1 (d₁ x.2 v) =
      (if (x.1 : ℕ) < (x.2 : ℕ) then
        ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • d₀ x.1 (d₁ x.2 v) else 0) +
      (if (x.2 : ℕ) ≤ (x.1 : ℕ) then
        ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • d₀ x.1 (d₁ x.2 v) else 0) := by
    intro x
    rw [mul_comm, ← pow_add]
    by_cases hlt : (x.1 : ℕ) < (x.2 : ℕ)
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, le_of_not_gt hlt]
  simp_rw [hpart, Finset.sum_add_distrib]
  have h1 :
      ∑ x : Fin (n + 1) × Fin (n + 2),
        (if (x.1 : ℕ) < (x.2 : ℕ) then
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • d₀ x.1 (d₁ x.2 v) else 0) =
      - ∑ x : Fin (n + 1) × Fin (n + 2),
        (if (x.2 : ℕ) ≤ (x.1 : ℕ) then
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • d₀ x.1 (d₁ x.2 v) else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun x hx => (⟨(x.2 : ℕ) - 1, by
        have hlt := (Finset.mem_filter.mp hx).2
        omega⟩, ⟨(x.1 : ℕ), by omega⟩))
      (fun x hx => by
        have hlt := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hp1 := congrArg (fun p : Fin (n + 1) × Fin (n + 2) => (p.1 : ℕ)) heq
        have hp2 := congrArg (fun p : Fin (n + 1) × Fin (n + 2) => (p.2 : ℕ)) heq
        ext <;> dsimp at hp1 hp2 ⊢ <;> omega)
      (fun y hy => by
        have hle := (Finset.mem_filter.mp hy).2
        refine ⟨(⟨(y.2 : ℕ), by omega⟩, ⟨(y.1 : ℕ) + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp)
      (fun x hx => by
        have hlt := (Finset.mem_filter.mp hx).2
        let j : Fin (n + 1) := ⟨(x.2 : ℕ) - 1, by omega⟩
        have hjsucc : j.succ = x.2 := by ext; simp [j]; omega
        have hij : x.1 ≤ j := by simp [Fin.le_def, j]; omega
        have hcomp := LinearMap.congr_fun (h x.1 j hij) v
        simp only [LinearMap.comp_apply] at hcomp
        rw [hjsucc] at hcomp
        have hcast : (⟨(x.1 : ℕ), by omega⟩ : Fin (n + 2)) = x.1.castSucc := rfl
        dsimp only
        rw [hcast, ← hcomp, ← neg_smul]
        congr 1
        have hpow : (x.1 : ℕ) + (x.2 : ℕ) = ((x.2 : ℕ) - 1 + (x.1 : ℕ)) + 1 := by omega
        rw [hpow, pow_succ]
        ring)
  rw [h1, neg_add_cancel]

lemma cotangentDiff_comp_cotangentDiff {A : Type} [CommRing A] [Algebra k A] (m : ℕ) :
    (cotangentDiff k A m).comp (cotangentDiff k A (m + 1)) = 0 :=
  alternating_sum_comp_eq_zero (m + 1) (cotangentFace k A m) (cotangentFace k A (m + 1))
    (cotangentFace_comp m)

lemma cotangentDiff_zero_single {A : Type} [CommRing A] [Algebra k A]
    (p : MvPolynomial A k) (a : A) :
    cotangentDiff k A 0 (Finsupp.single p a) =
      a • (∑ t ∈ p.vars, MvPolynomial.aeval id (MvPolynomial.pderiv t p) •
        Finsupp.single t (1 : A)) - Finsupp.single (MvPolynomial.aeval id p) a := by
  classical
  have h0 : cotangentDiff k A 0 (Finsupp.single p a) =
      cotangentFace k A 0 0 (Finsupp.single p a) - cotangentFace k A 0 1 (Finsupp.single p a) := by
    simp [cotangentDiff, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h0, cotangentFace_zero_single]
  have h1 : cotangentFace k A 0 1 (Finsupp.single p a) =
      Finsupp.single (MvPolynomial.aeval id p) a := cotangentFace_succ_single 0 0 p a
  rw [h1]
  rfl

lemma cotangentAug_comp_cotangentDiff {A : Type} [CommRing A] [Algebra k A] :
    (cotangentAug k A).comp (cotangentDiff k A 0) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  change cotangentAug k A (cotangentDiff k A 0 (Finsupp.single p 1)) = 0
  rw [cotangentDiff_zero_single, one_smul]
  have haug_single : ∀ a : A, cotangentAug k A (Finsupp.single a 1) = D k A a := fun a => by
    simp [cotangentAug]
  rw [map_sub, map_sum, haug_single]
  have hsum :
      ∑ t ∈ p.vars, cotangentAug k A
        (MvPolynomial.aeval id (MvPolynomial.pderiv t p) • Finsupp.single t 1) =
      ∑ t ∈ p.vars, MvPolynomial.aeval id (MvPolynomial.pderiv t p) • D k A t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.map_smul, haug_single]
  have hder := derivation_aeval_eq_sum (D k A) id p
  dsimp only [id_eq] at hder
  rw [hsum, ← hder, sub_self]

lemma cotangentAug_surjective (A : Type) [CommRing A] [Algebra k A] :
    Function.Surjective (cotangentAug k A) := by
  have hrange : LinearMap.range (cotangentAug k A) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨Finsupp.single a 1, by simp [cotangentAug]⟩
  exact LinearMap.range_eq_top.mp hrange

lemma exact_cotangentDiff_zero_cotangentAug (A : Type) [CommRing A] [Algebra k A] :
    Function.Exact (cotangentDiff k A 0) (cotangentAug k A) := by
  classical
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · let Q := (A →₀ A) ⧸ LinearMap.range (cotangentDiff k A 0)
    let mk : (A →₀ A) →ₗ[A] Q := (LinearMap.range (cotangentDiff k A 0)).mkQ
    have hdiff : ∀ p : MvPolynomial A k,
        mk (∑ t ∈ p.vars, MvPolynomial.aeval id (MvPolynomial.pderiv t p) •
          Finsupp.single t (1 : A)) = mk (Finsupp.single (MvPolynomial.aeval id p) 1) := by
      intro p
      have hmem : cotangentDiff k A 0 (Finsupp.single p 1) ∈
          LinearMap.range (cotangentDiff k A 0) := ⟨Finsupp.single p 1, rfl⟩
      have hzero : mk (cotangentDiff k A 0 (Finsupp.single p 1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [cotangentDiff_zero_single, one_smul, map_sub] at hzero
      exact eq_of_sub_eq_zero hzero
    have hadd : ∀ a b : A,
        mk (Finsupp.single (a + b) 1) = mk (Finsupp.single a 1) + mk (Finsupp.single b 1) := by
      intro a b
      have h := hdiff (MvPolynomial.X a + MvPolynomial.X b)
      have h1 : (MvPolynomial.aeval id (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial A k)) =
          a + b := by simp
      rw [h1] at h
      rw [← h]
      have hvarsX : ∀ (a x : A), x ∈ (MvPolynomial.X a : MvPolynomial A k).vars → x = a := by
        intro a x hx
        rcases subsingleton_or_nontrivial k with hk | hk
        · have h0 : (MvPolynomial.X a : MvPolynomial A k) = 0 := Subsingleton.elim _ _
          rw [h0, MvPolynomial.vars_0] at hx
          exact False.elim (Finset.notMem_empty x hx)
        · simpa [MvPolynomial.vars_X] using hx
      have hsub : (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial A k).vars ⊆ {a, b} := by
        intro x hx
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hx) with hxa | hxb
        · simp [hvarsX a x hxa]
        · simp [hvarsX b x hxb]
      have hsum :
          ∑ t ∈ (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial A k).vars,
            MvPolynomial.aeval id
              (MvPolynomial.pderiv t
                (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial A k)) •
              Finsupp.single t (1 : A) =
          Finsupp.single a (1 : A) + Finsupp.single b (1 : A) := by
        rw [Finset.sum_subset hsub (fun t _ ht => by
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars ht, map_zero, zero_smul])]
        by_cases hab : a = b
        · subst hab
          simp [MvPolynomial.pderiv_X, Pi.single_apply]
        · rw [Finset.sum_pair hab]
          simp [MvPolynomial.pderiv_X, hab, Ne.symm hab]
      rw [hsum, map_add]
    have hmul : ∀ a b : A,
        mk (Finsupp.single (a * b) 1) =
          a • mk (Finsupp.single b 1) + b • mk (Finsupp.single a 1) := by
      intro a b
      have h := hdiff (MvPolynomial.X a * MvPolynomial.X b)
      have h1 : (MvPolynomial.aeval id (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial A k)) =
          a * b := by simp
      rw [h1] at h
      rw [← h]
      have hvarsX : ∀ (a x : A), x ∈ (MvPolynomial.X a : MvPolynomial A k).vars → x = a := by
        intro a x hx
        rcases subsingleton_or_nontrivial k with hk | hk
        · have h0 : (MvPolynomial.X a : MvPolynomial A k) = 0 := Subsingleton.elim _ _
          rw [h0, MvPolynomial.vars_0] at hx
          exact False.elim (Finset.notMem_empty x hx)
        · simpa [MvPolynomial.vars_X] using hx
      have hsub : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial A k).vars ⊆ {a, b} := by
        intro x hx
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with hxa | hxb
        · simp [hvarsX a x hxa]
        · simp [hvarsX b x hxb]
      have hsum :
          ∑ t ∈ (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial A k).vars,
            MvPolynomial.aeval id
              (MvPolynomial.pderiv t
                (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial A k)) •
              Finsupp.single t (1 : A) =
          a • Finsupp.single b (1 : A) + b • Finsupp.single a (1 : A) := by
        rw [Finset.sum_subset hsub (fun t _ ht => by
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars ht, map_zero, zero_smul])]
        by_cases hab : a = b
        · subst hab
          simp [MvPolynomial.pderiv_X, Pi.single_apply, add_smul]
        · rw [Finset.sum_pair hab]
          simp [MvPolynomial.pderiv_X, hab, Ne.symm hab, add_comm]
      rw [hsum, map_add, map_smul, map_smul]
    have hC : ∀ c : k, mk (Finsupp.single (algebraMap k A c) 1) = 0 := by
      intro c
      have h := hdiff (MvPolynomial.C c)
      simpa [MvPolynomial.vars_C] using h.symm
    let D' : Derivation k A Q :=
      { toFun := fun a => mk (Finsupp.single a 1)
        map_add' := hadd
        map_smul' := fun c a => by
          change mk (Finsupp.single (c • a) 1) = c • mk (Finsupp.single a 1)
          rw [Algebra.smul_def, hmul, hC, smul_zero, add_zero, algebraMap_smul]
        map_one_eq_zero' := by simpa using hC 1
        leibniz' := hmul }
    have hcomp : D'.liftKaehlerDifferential.comp (cotangentAug k A) = mk := by
      refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
      change D'.liftKaehlerDifferential (cotangentAug k A (Finsupp.single a 1)) =
        mk (Finsupp.single a 1)
      simp [cotangentAug, Derivation.liftKaehlerDifferential_comp_D, D']
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : mk x = 0 := by
      rw [← hcomp, LinearMap.comp_apply, hx, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  · rw [LinearMap.range_le_ker_iff]
    exact cotangentAug_comp_cotangentDiff

/-! ### Functoriality and polynomial-ring contraction -/

noncomputable def iterFreeMap {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ∀ n : ℕ, iterFree k A n →ₐ[k] iterFree k B n
  | 0 => φ
  | n + 1 => MvPolynomial.rename (iterFreeMap φ n)

lemma iterFreeMap_id {A : Type} [CommRing A] [Algebra k A] :
    ∀ n : ℕ, iterFreeMap (AlgHom.id k A) n = AlgHom.id k (iterFree k A n)
  | 0 => rfl
  | n + 1 => by
    apply MvPolynomial.algHom_ext
    intro p
    simp [iterFreeMap, iterFreeMap_id n]

lemma iterFreeMap_comp {A B C : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) :
    ∀ n : ℕ, iterFreeMap (ψ.comp φ) n = (iterFreeMap ψ n).comp (iterFreeMap φ n)
  | 0 => rfl
  | n + 1 => by
    apply MvPolynomial.algHom_ext
    intro p
    simp [iterFreeMap, iterFreeMap_comp ψ φ n]

lemma iterFreeEval_comp_iterFreeMap {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (n : ℕ) :
    (iterFreeEval k B n).comp (iterFreeMap φ (n + 1)) =
      (iterFreeMap φ n).comp (iterFreeEval k A n) := by
  apply MvPolynomial.algHom_ext
  intro p
  simp [iterFreeMap, iterFreeEval]

lemma iterFreeAug_comp_iterFreeMap {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ∀ n : ℕ, (iterFreeAug k B n).comp (iterFreeMap φ n) = φ.comp (iterFreeAug k A n)
  | 0 => rfl
  | n + 1 => by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [iterFreeMap, AlgHom.comp_apply, MvPolynomial.rename_X]
    rw [iterFreeAug_succ_X, iterFreeAug_succ_X]
    exact AlgHom.congr_fun (iterFreeAug_comp_iterFreeMap φ n) p

lemma resFace_comp_iterFreeMap {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      (resFace k B n i).comp (iterFreeMap φ (n + 1)) =
        (iterFreeMap φ n).comp (resFace k A n i)
  | 0, i => by
    fin_cases i
    exact iterFreeEval_comp_iterFreeMap φ 0
  | n + 1, i => by
    refine Fin.cases ?_ ?_ i
    · exact iterFreeEval_comp_iterFreeMap φ (n + 1)
    · intro j
      apply MvPolynomial.algHom_ext
      intro p
      simp only [resFace_succ_succ, iterFreeMap, AlgHom.comp_apply, MvPolynomial.rename_X]
      exact congrArg MvPolynomial.X (AlgHom.congr_fun (resFace_comp_iterFreeMap φ n j) p)

noncomputable def cotangentMap {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (m : ℕ) :
    (iterFree k A m →₀ A) →+ (iterFree k B m →₀ B) :=
  (Finsupp.mapRange.addMonoidHom φ.toRingHom.toAddMonoidHom).comp
    (Finsupp.mapDomain.addMonoidHom (iterFreeMap φ m))

@[simp]
lemma cotangentMap_single {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (m : ℕ)
    (t : iterFree k A m) (a : A) :
    cotangentMap φ m (Finsupp.single t a) = Finsupp.single (iterFreeMap φ m t) (φ a) := by
  simp [cotangentMap]

lemma cotangentMap_smul {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (m : ℕ)
    (a : A) (x : iterFree k A m →₀ A) :
    cotangentMap φ m (a • x) = φ a • cotangentMap φ m x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | single t r =>
    rw [Finsupp.smul_single, cotangentMap_single, cotangentMap_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, map_mul]

lemma cotangentMap_comp_cotangentFace {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (m : ℕ) (i : Fin (m + 2))
    (x : iterFree k A (m + 1) →₀ A) :
    cotangentMap φ m (cotangentFace k A m i x) =
      cotangentFace k B m i (cotangentMap φ (m + 1) x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single p a =>
    rw [cotangentMap_single]
    refine Fin.cases ?_ ?_ i
    · change cotangentMap φ m (cotangentFace k A m 0 (Finsupp.single p a)) =
        cotangentFace k B m 0 (Finsupp.single (MvPolynomial.rename (iterFreeMap φ m) p) (φ a))
      rw [cotangentFace_zero_single, cotangentFace_zero_single, cotangentMap_smul, map_sum]
      congr 1
      have hvars : (MvPolynomial.rename (iterFreeMap φ m) p).vars ⊆
          p.vars.image (iterFreeMap φ m) := MvPolynomial.vars_rename _ _
      have hrhs :
          ∑ t ∈ (MvPolynomial.rename (iterFreeMap φ m) p).vars,
            iterFreeAug k B (m + 1)
              (MvPolynomial.pderiv t (MvPolynomial.rename (iterFreeMap φ m) p)) •
              Finsupp.single t (1 : B) =
          ∑ t ∈ p.vars.image (iterFreeMap φ m),
            iterFreeAug k B (m + 1)
              (MvPolynomial.pderiv t (MvPolynomial.rename (iterFreeMap φ m) p)) •
              Finsupp.single t (1 : B) := by
        refine Finset.sum_subset hvars fun t _ ht => ?_
        rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars ht, map_zero, zero_smul]
      rw [hrhs]
      have hlhs :
          ∑ t ∈ p.vars, cotangentMap φ m
            (iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single t (1 : A)) =
          ∑ t ∈ p.vars,
            φ (iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p)) •
              Finsupp.single (iterFreeMap φ m t) (1 : B) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [cotangentMap_smul, cotangentMap_single, map_one]
      rw [hlhs, ← Finset.sum_fiberwise_of_maps_to (g := iterFreeMap φ m)
        (fun t ht => Finset.mem_image_of_mem _ ht)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hp : MvPolynomial.pderiv u (MvPolynomial.rename (iterFreeMap φ m) p) =
          ∑ t ∈ p.vars, MvPolynomial.rename (iterFreeMap φ m) (MvPolynomial.pderiv t p) *
            MvPolynomial.pderiv u (MvPolynomial.X (iterFreeMap φ m t)) := by
        simpa [MvPolynomial.rename_eq_aeval] using
          pderiv_aeval_eq_sum (k := k) (MvPolynomial.X ∘ iterFreeMap φ m) p u
      rw [hp, map_sum, Finset.sum_smul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [MvPolynomial.pderiv_X, Pi.single_apply, map_mul]
      by_cases htu : iterFreeMap φ m t = u
      · simp only [htu, ↓reduceIte, map_one, mul_one]
        have haug : iterFreeAug k B (m + 1)
            (MvPolynomial.rename (iterFreeMap φ m) (MvPolynomial.pderiv t p)) =
            φ (iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p)) :=
          AlgHom.congr_fun (iterFreeAug_comp_iterFreeMap φ (m + 1)) _
        rw [haug]
      · simp [htu]
    · intro j
      rw [cotangentFace_succ_single, cotangentFace_succ_single, cotangentMap_single]
      exact congrArg (fun u => Finsupp.single u (φ a))
        (AlgHom.congr_fun (resFace_comp_iterFreeMap φ m j) p).symm

lemma cotangentMap_comp_cotangentDiff {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (m : ℕ)
    (x : iterFree k A (m + 1) →₀ A) :
    cotangentMap φ m (cotangentDiff k A m x) =
      cotangentDiff k B m (cotangentMap φ (m + 1) x) := by
  simp only [cotangentDiff, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cotangentMap_comp_cotangentFace]

lemma cotangentMap_id {A : Type} [CommRing A] [Algebra k A] (m : ℕ)
    (x : iterFree k A m →₀ A) :
    cotangentMap (AlgHom.id k A) m x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single t a => simp [iterFreeMap_id]

lemma cotangentMap_comp {A B C : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (m : ℕ)
    (x : iterFree k A m →₀ A) :
    cotangentMap (ψ.comp φ) m x = cotangentMap ψ m (cotangentMap φ m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single t a => simp [iterFreeMap_comp]

lemma cotangentQuasiIso_of_algEquiv {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (e : A ≃ₐ[k] B)
    (hA : CotangentComplexQuasiIsoToKaehler k A) :
    CotangentComplexQuasiIsoToKaehler k B := by
  refine ⟨cotangentAug_surjective B, exact_cotangentDiff_zero_cotangentAug B, fun n => ?_⟩
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    let zA := cotangentMap e.symm.toAlgHom (n + 1) z
    have hzA : cotangentDiff k A n zA = 0 := by
      rw [← cotangentMap_comp_cotangentDiff, hz, map_zero]
    have hmem : zA ∈ LinearMap.range (cotangentDiff k A (n + 1)) := by
      have hex := LinearMap.exact_iff.mp (hA.2.2 n)
      rw [← hex]
      exact hzA
    rcases hmem with ⟨wA, hwA⟩
    refine ⟨cotangentMap e.toAlgHom (n + 2) wA, ?_⟩
    rw [← cotangentMap_comp_cotangentDiff, hwA, ← cotangentMap_comp]
    have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k B := by
      ext b; simp
    rw [hcomp, cotangentMap_id]
  · rw [LinearMap.range_le_ker_iff]
    exact cotangentDiff_comp_cotangentDiff n

noncomputable def sectionLift {A : Type} [CommRing A] [Algebra k A]
    (σ : A →ₐ[k] MvPolynomial A k) :
    ∀ m : ℕ, iterFree k A m →ₐ[k] iterFree k A (m + 1)
  | 0 => σ
  | m + 1 => MvPolynomial.rename (sectionLift σ m)

lemma cotangentQuasiIso_of_section {A : Type} [CommRing A] [Algebra k A]
    (σ : A →ₐ[k] MvPolynomial A k)
    (hσ : (iterFreeEval k A 0).comp σ = AlgHom.id k A) :
    CotangentComplexQuasiIsoToKaehler k A := by
  classical
  refine ⟨cotangentAug_surjective A, exact_cotangentDiff_zero_cotangentAug A, fun n => ?_⟩
  let s := sectionLift σ
  have haug_s : ∀ m : ℕ, (iterFreeAug k A (m + 1)).comp (s m) = iterFreeAug k A m := by
    intro m
    induction m with
    | zero => exact hσ
    | succ m ih =>
      apply MvPolynomial.algHom_ext
      intro p
      simp only [s, sectionLift, AlgHom.comp_apply, MvPolynomial.rename_X]
      rw [iterFreeAug_succ_X, iterFreeAug_succ_X]
      exact AlgHom.congr_fun ih p
  have hface_last : ∀ m : ℕ, (resFace k A m (Fin.last m)).comp (s m) =
      AlgHom.id k (iterFree k A m) := by
    intro m
    induction m with
    | zero => exact hσ
    | succ m ih =>
      apply MvPolynomial.algHom_ext
      intro p
      rw [← Fin.succ_last]
      simp only [resFace_succ_succ, s, sectionLift, AlgHom.comp_apply, MvPolynomial.rename_X,
        AlgHom.id_apply]
      exact congrArg MvPolynomial.X (AlgHom.congr_fun ih p)
  have hface_init : ∀ (m : ℕ) (j : Fin (m + 1)),
      (resFace k A (m + 1) j.castSucc).comp (s (m + 1)) =
        (s m).comp (resFace k A m j) := by
    intro m
    induction m with
    | zero =>
      intro j
      fin_cases j
      apply MvPolynomial.algHom_ext
      intro p
      change iterFreeEval k A 1 (MvPolynomial.rename σ (MvPolynomial.X p)) =
        σ (iterFreeEval k A 0 (MvPolynomial.X p))
      rw [MvPolynomial.rename_X, iterFreeEval_X, iterFreeEval_X]
    | succ m ih =>
      intro j
      refine Fin.cases ?_ ?_ j
      · apply MvPolynomial.algHom_ext
        intro p
        change iterFreeEval k A (m + 2) (MvPolynomial.rename (s (m + 1)) (MvPolynomial.X p)) =
          s (m + 1) (iterFreeEval k A (m + 1) (MvPolynomial.X p))
        rw [MvPolynomial.rename_X, iterFreeEval_X, iterFreeEval_X]
      · intro j'
        apply MvPolynomial.algHom_ext
        intro p
        simp only [Fin.castSucc_succ, resFace_succ_succ, s, sectionLift, AlgHom.comp_apply,
          MvPolynomial.rename_X]
        exact congrArg MvPolynomial.X (AlgHom.congr_fun (ih j') p)
  let h : ∀ m : ℕ, (iterFree k A m →₀ A) →ₗ[A] (iterFree k A (m + 1) →₀ A) :=
    fun m => Finsupp.lmapDomain A A (s m)
  have h_face_zero : ∀ m : ℕ,
      (cotangentFace k A (m + 1) 0).comp (h (m + 1)) =
        (h m).comp (cotangentFace k A m 0) := by
    intro m
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, h, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    change cotangentFace k A (m + 1) 0 (Finsupp.single (MvPolynomial.rename (s m) p) 1) =
      Finsupp.mapDomain (s m) (cotangentFace k A m 0 (Finsupp.single p 1))
    have hvars : (MvPolynomial.rename (s m) p).vars ⊆ p.vars.image (s m) :=
      MvPolynomial.vars_rename _ _
    rw [cotangentFace_zero_eq_sum (m + 1) _ (p.vars.image (s m)) hvars,
      cotangentFace_zero_single, one_smul]
    have hrhs :
        Finsupp.mapDomain (s m)
          (∑ t ∈ p.vars,
            iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single t (1 : A)) =
        ∑ t ∈ p.vars,
          iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single (s m t) (1 : A) := by
      rw [Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    rw [hrhs, ← Finset.sum_fiberwise_of_maps_to (g := s m)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hp : MvPolynomial.pderiv u (MvPolynomial.rename (s m) p) =
        ∑ t ∈ p.vars, MvPolynomial.rename (s m) (MvPolynomial.pderiv t p) *
          MvPolynomial.pderiv u (MvPolynomial.X (s m t)) := by
      simpa [MvPolynomial.rename_eq_aeval] using
        pderiv_aeval_eq_sum (k := k) (MvPolynomial.X ∘ s m) p u
    rw [hp, map_sum, Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.pderiv_X, Pi.single_apply, map_mul]
    by_cases htu : s m t = u
    · simp only [htu, ↓reduceIte, map_one, mul_one]
      have haug : iterFreeAug k A (m + 2) (MvPolynomial.rename (s m) (MvPolynomial.pderiv t p)) =
          iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) :=
        AlgHom.congr_fun (haug_s (m + 1)) _
      rw [haug]
    · simp [htu]
  have h_face_succ_cast : ∀ (m : ℕ) (j : Fin (m + 1)),
      (cotangentFace k A (m + 1) j.castSucc.succ).comp (h (m + 1)) =
        (h m).comp (cotangentFace k A m j.succ) := by
    intro m j
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, h, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [cotangentFace_succ_single, cotangentFace_succ_single, Finsupp.mapDomain_single]
    exact congrArg (fun u => Finsupp.single u (1 : A))
      (AlgHom.congr_fun (hface_init m j) p)
  have h_face_last : ∀ m : ℕ,
      (cotangentFace k A m (Fin.last (m + 1))).comp (h m) = LinearMap.id := by
    intro m
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    rw [← Fin.succ_last]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, h, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, LinearMap.id_apply]
    rw [cotangentFace_succ_single]
    exact congrArg (fun u => Finsupp.single u (1 : A))
      (AlgHom.congr_fun (hface_last m) p)
  have hhom :
      (cotangentDiff k A (n + 1)).comp (h (n + 1)) =
        (h n).comp (cotangentDiff k A n) + ((-1 : ℤ) ^ (n + 2)) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [cotangentDiff, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, map_sum, map_zsmul]
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine Fin.cases ?_ ?_ i
      · rw [Fin.castSucc_zero]
        exact congrArg (fun x => ((-1 : ℤ) ^ (0 : ℕ)) • x)
          (LinearMap.congr_fun (h_face_zero n) v)
      · intro j
        exact congrArg (fun x => ((-1 : ℤ) ^ (j.succ : ℕ)) • x)
          (LinearMap.congr_fun (h_face_succ_cast n j) v)
    · have hfl := LinearMap.congr_fun (h_face_last (n + 1)) v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hfl
      rw [hfl, Fin.val_last]
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    refine ⟨((-1 : ℤ) ^ (n + 2)) • h (n + 1) z, ?_⟩
    rw [map_zsmul]
    have hstep := LinearMap.congr_fun hhom z
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hz, map_zero, zero_add] at hstep
    rw [hstep, smul_smul, ← pow_add]
    have heven : Even ((n + 2) + (n + 2)) := ⟨n + 2, rfl⟩
    rw [heven.neg_one_pow, one_smul]
  · rw [LinearMap.range_le_ker_iff]
    exact cotangentDiff_comp_cotangentDiff n

lemma cotangentQuasiIso_mvPolynomial (σ : Type) :
    CotangentComplexQuasiIsoToKaehler k (MvPolynomial σ k) := by
  let sec : MvPolynomial σ k →ₐ[k] MvPolynomial (MvPolynomial σ k) k :=
    MvPolynomial.aeval (fun s => MvPolynomial.X (MvPolynomial.X s))
  refine cotangentQuasiIso_of_section sec ?_
  apply MvPolynomial.algHom_ext
  intro s
  change iterFreeEval k (MvPolynomial σ k) 0 (sec (MvPolynomial.X s)) = MvPolynomial.X s
  rw [MvPolynomial.aeval_X, iterFreeEval_X]

lemma cotangentQuasiIso_of_subsingleton {A : Type} [CommRing A] [Algebra k A]
    [Subsingleton A] : CotangentComplexQuasiIsoToKaehler k A := by
  refine ⟨cotangentAug_surjective A, exact_cotangentDiff_zero_cotangentAug A, fun n => ?_⟩
  rw [LinearMap.exact_iff]
  ext x
  simp [Subsingleton.elim x 0]

end BasicSimplicial

/-! ### Part B1: First-quadrant double-complex staircase lemma -/

section DoubleComplex

/-- First-quadrant double-complex exactness transfer: if all rows are exact onto `(R, dR)`
and all columns are exact onto `(K, dK)`, and `K` is exact in positive degrees, then `R`
is exact in positive degrees. -/
lemma doubleComplex_exact_right {B : Type*} [CommRing B]
    {C : ℕ → ℕ → Type*} [∀ p q, AddCommGroup (C p q)] [∀ p q, Module B (C p q)]
    {R K : ℕ → Type*} [∀ q, AddCommGroup (R q)] [∀ q, Module B (R q)]
    [∀ p, AddCommGroup (K p)] [∀ p, Module B (K p)]
    (dH : ∀ p q, C (p + 1) q →ₗ[B] C p q)
    (dV : ∀ p q, C p (q + 1) →ₗ[B] C p q)
    (dR : ∀ q, R (q + 1) →ₗ[B] R q)
    (dK : ∀ p, K (p + 1) →ₗ[B] K p)
    (εH : ∀ q, C 0 q →ₗ[B] R q)
    (εV : ∀ p, C p 0 →ₗ[B] K p)
    (hcomm : ∀ p q x, dH p q (dV (p + 1) q x) = dV p q (dH p (q + 1) x))
    (hεH : ∀ q x, εH q (dV 0 q x) = dR q (εH (q + 1) x))
    (hεV : ∀ p x, εV p (dH p 0 x) = dK p (εV (p + 1) x))
    (hrow_surj : ∀ q, Function.Surjective (εH q))
    (hrow_0 : ∀ q, Function.Exact (dH 0 q) (εH q))
    (hrow : ∀ p q, Function.Exact (dH (p + 1) q) (dH p q))
    (hcol_surj : ∀ p, Function.Surjective (εV p))
    (hcol_0 : ∀ p, Function.Exact (dV p 0) (εV p))
    (hcol : ∀ p q, Function.Exact (dV p (q + 1)) (dV p q))
    (hK : ∀ p, Function.Exact (dK (p + 1)) (dK p)) :
    ∀ q, Function.Exact (dR (q + 1)) (dR q) := by
  have hddH : ∀ p q x, dH p q (dH (p + 1) q x) = 0 := fun p q x =>
    (hrow p q (dH (p + 1) q x)).mpr ⟨x, rfl⟩
  have hddV : ∀ p q x, dV p q (dV p (q + 1) x) = 0 := fun p q x =>
    (hcol p q (dV p (q + 1) x)).mpr ⟨x, rfl⟩
  have hεVdV : ∀ p x, εV p (dV p 0 x) = 0 := fun p x =>
    (hcol_0 p (dV p 0 x)).mpr ⟨x, rfl⟩
  have hεHdH : ∀ q x, εH q (dH 0 q x) = 0 := fun q x =>
    (hrow_0 q (dH 0 q x)).mpr ⟨x, rfl⟩
  have hstair : ∀ (m p : ℕ) (x : C p (m + 1)) (y : C (p + 1) m),
      dH p m y = dV p m x →
      ∃ (u : C p (m + 2)) (v : C (p + 1) (m + 1)),
        x = dV p (m + 1) u + dH p (m + 1) v := by
    intro m
    induction m with
    | zero =>
      intro p x y hxy
      have hky : dK p (εV (p + 1) y) = 0 := by
        rw [← hεV, hxy, hεVdV]
      obtain ⟨k₀, hk₀⟩ := (hK p _).mp hky
      obtain ⟨w, hw⟩ := hcol_surj (p + 2) k₀
      have hε0 : εV (p + 1) (y - dH (p + 1) 0 w) = 0 := by
        rw [map_sub, hεV, hw, hk₀, sub_self]
      obtain ⟨v, hv⟩ := (hcol_0 (p + 1) _).mp hε0
      have hdv : dV p 0 (x - dH p 1 v) = 0 := by
        rw [map_sub, ← hcomm, hv, map_sub, hxy, hddH, sub_zero, sub_self]
      obtain ⟨u, hu⟩ := (hcol p 0 _).mp hdv
      refine ⟨u, v, ?_⟩
      rw [hu, sub_add_cancel]
    | succ m ih =>
      intro p x y hxy
      have hdhy : dH p m (dV (p + 1) m y) = 0 := by
        rw [hcomm, hxy, hddV]
      obtain ⟨y', hy'⟩ := (hrow p m _).mp hdhy
      obtain ⟨v, w, hvw⟩ := ih (p + 1) y y' hy'
      have hdv : dV p (m + 1) (x - dH p (m + 2) v) = 0 := by
        rw [map_sub, ← hcomm, ← hxy, hvw, map_add, hddH, add_zero, sub_self]
      obtain ⟨u, hu⟩ := (hcol p (m + 1) _).mp hdv
      refine ⟨u, v, ?_⟩
      rw [hu, sub_add_cancel]
  intro q z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := hrow_surj (q + 1) z
    have hε0 : εH q (dV 0 q x) = 0 := by rw [hεH, hz]
    obtain ⟨y, hy⟩ := (hrow_0 q _).mp hε0
    obtain ⟨u, v, huv⟩ := hstair q 0 x y hy
    refine ⟨εH (q + 2) u, ?_⟩
    rw [← hεH, huv, map_add, hεHdH, add_zero]
  · rintro ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ := hrow_surj (q + 2) w
    rw [← hεH, ← hεH, hddV, map_zero]

end DoubleComplex

/-! ### Part B2: Base-changed cotangent complex and simplicial transfer -/

section SimplicialTransfer

variable {k : Type} [CommRing k]

/-- Base-changed `i`-th cotangent face map `(F^{m+1}(Q) →₀ B) →ₗ[B] (F^m(Q) →₀ B)` along a
`k`-algebra homomorphism `ψ : Q →ₐ[k] B`. -/
noncomputable def cotangentFaceBase {Q B : Type} [CommRing Q] [Algebra k Q]
    [CommRing B] [Algebra k B] (ψ : Q →ₐ[k] B) (m : ℕ) (i : Fin (m + 2)) :
    (iterFree k Q (m + 1) →₀ B) →ₗ[B] (iterFree k Q m →₀ B) :=
  letI := Classical.decEq (iterFree k Q m)
  Fin.cases
    (Finsupp.lsum B fun p : MvPolynomial (iterFree k Q m) k =>
      LinearMap.toSpanSingleton B (iterFree k Q m →₀ B)
        (∑ t ∈ MvPolynomial.vars p,
          ψ (iterFreeAug k Q (m + 1) (MvPolynomial.pderiv t p)) • Finsupp.single t 1))
    (fun j => Finsupp.lmapDomain B B (resFace k Q m j))
    i

noncomputable def cotangentDiffBase {Q B : Type} [CommRing Q] [Algebra k Q]
    [CommRing B] [Algebra k B] (ψ : Q →ₐ[k] B) (m : ℕ) :
    (iterFree k Q (m + 1) →₀ B) →ₗ[B] (iterFree k Q m →₀ B) :=
  ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • cotangentFaceBase ψ m i

noncomputable def cotangentAugBase {Q B : Type} [CommRing Q] [Algebra k Q]
    [CommRing B] [Algebra k B] (ψ : Q →ₐ[k] B) :
    letI : Algebra Q B := ψ.toAlgebra
    (Q →₀ B) →ₗ[B] (B ⊗[Q] Ω[Q⁄k]) :=
  letI : Algebra Q B := ψ.toAlgebra
  Finsupp.lsum B fun q : Q =>
    LinearMap.toSpanSingleton B (B ⊗[Q] Ω[Q⁄k]) ((1 : B) ⊗ₜ[Q] KaehlerDifferential.D k Q q)

@[simp]
lemma cotangentFaceBase_zero_single {Q B : Type} [CommRing Q] [Algebra k Q]
    [CommRing B] [Algebra k B] (ψ : Q →ₐ[k] B) (m : ℕ)
    (p : MvPolynomial (iterFree k Q m) k) (b : B) :
    cotangentFaceBase ψ m 0 (Finsupp.single p b) =
      b • ∑ t ∈ p.vars,
        ψ (iterFreeAug k Q (m + 1) (MvPolynomial.pderiv t p)) • Finsupp.single t (1 : B) := by
  classical
  change (Finsupp.lsum B fun p : MvPolynomial (iterFree k Q m) k =>
      LinearMap.toSpanSingleton B (iterFree k Q m →₀ B)
        (∑ t ∈ MvPolynomial.vars p,
          ψ (iterFreeAug k Q (m + 1) (MvPolynomial.pderiv t p)) • Finsupp.single t 1))
      (Finsupp.single p b) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

@[simp]
lemma cotangentFaceBase_succ_single {Q B : Type} [CommRing Q] [Algebra k Q]
    [CommRing B] [Algebra k B] (ψ : Q →ₐ[k] B) (m : ℕ) (j : Fin (m + 1))
    (p : iterFree k Q (m + 1)) (b : B) :
    cotangentFaceBase ψ m j.succ (Finsupp.single p b) =
      Finsupp.single (resFace k Q m j p) b := by
  classical
  simp [cotangentFaceBase]

/-- `Finsupp.lmapDomain B B (iterFreeMap φ m)` commutes with `cotangentFaceBase` for any
compatible triangle `ψ₁ ∘ φ = ψ₀`. -/
lemma lmapDomain_iterFreeMap_comp_cotangentFaceBase {Q₀ Q₁ B : Type}
    [CommRing Q₀] [Algebra k Q₀] [CommRing Q₁] [Algebra k Q₁] [CommRing B] [Algebra k B]
    (φ : Q₀ →ₐ[k] Q₁) (ψ₀ : Q₀ →ₐ[k] B) (ψ₁ : Q₁ →ₐ[k] B) (hψ : ψ₁.comp φ = ψ₀)
    (m : ℕ) (i : Fin (m + 2)) :
    (Finsupp.lmapDomain B B (iterFreeMap φ m)).comp (cotangentFaceBase ψ₀ m i) =
    (cotangentFaceBase ψ₁ m i).comp (Finsupp.lmapDomain B B (iterFreeMap φ (m + 1))) := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  refine Fin.cases ?_ ?_ i
  · change Finsupp.mapDomain (iterFreeMap φ m) (cotangentFaceBase ψ₀ m 0 (Finsupp.single p 1)) =
      cotangentFaceBase ψ₁ m 0 (Finsupp.single (MvPolynomial.rename (iterFreeMap φ m) p) 1)
    rw [cotangentFaceBase_zero_single, cotangentFaceBase_zero_single, one_smul, one_smul]
    have hvars : (MvPolynomial.rename (iterFreeMap φ m) p).vars ⊆
        p.vars.image (iterFreeMap φ m) := MvPolynomial.vars_rename _ _
    have hrhs :
        ∑ t ∈ (MvPolynomial.rename (iterFreeMap φ m) p).vars,
          ψ₁ (iterFreeAug k Q₁ (m + 1)
            (MvPolynomial.pderiv t (MvPolynomial.rename (iterFreeMap φ m) p))) •
            Finsupp.single t (1 : B) =
        ∑ t ∈ p.vars.image (iterFreeMap φ m),
          ψ₁ (iterFreeAug k Q₁ (m + 1)
            (MvPolynomial.pderiv t (MvPolynomial.rename (iterFreeMap φ m) p))) •
            Finsupp.single t (1 : B) := by
      refine Finset.sum_subset hvars fun t _ ht => ?_
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars ht, map_zero, map_zero, zero_smul]
    rw [hrhs, Finsupp.mapDomain_finsetSum]
    have hlhs :
        ∑ t ∈ p.vars, Finsupp.mapDomain (iterFreeMap φ m)
          (ψ₀ (iterFreeAug k Q₀ (m + 1) (MvPolynomial.pderiv t p)) • Finsupp.single t (1 : B)) =
        ∑ t ∈ p.vars,
          ψ₀ (iterFreeAug k Q₀ (m + 1) (MvPolynomial.pderiv t p)) •
            Finsupp.single (iterFreeMap φ m t) (1 : B) := by
      refine Finset.sum_congr rfl fun t _ => by
        rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    rw [hlhs, ← Finset.sum_fiberwise_of_maps_to (g := iterFreeMap φ m)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hp : MvPolynomial.pderiv u (MvPolynomial.rename (iterFreeMap φ m) p) =
        ∑ t ∈ p.vars, MvPolynomial.rename (iterFreeMap φ m) (MvPolynomial.pderiv t p) *
          MvPolynomial.pderiv u (MvPolynomial.X (iterFreeMap φ m t)) := by
      simpa [MvPolynomial.rename_eq_aeval] using
        pderiv_aeval_eq_sum (k := k) (MvPolynomial.X ∘ iterFreeMap φ m) p u
    rw [hp, map_sum, map_sum, Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.pderiv_X, Pi.single_apply, map_mul, map_mul]
    by_cases htu : iterFreeMap φ m t = u
    · simp only [htu, ↓reduceIte, map_one, mul_one]
      have haug : iterFreeAug k Q₁ (m + 1)
          (MvPolynomial.rename (iterFreeMap φ m) (MvPolynomial.pderiv t p)) =
          φ (iterFreeAug k Q₀ (m + 1) (MvPolynomial.pderiv t p)) :=
        AlgHom.congr_fun (iterFreeAug_comp_iterFreeMap φ (m + 1)) _
      rw [haug, ← AlgHom.comp_apply ψ₁ φ, hψ]
    · simp [htu]
  · intro j
    rw [cotangentFaceBase_succ_single, cotangentFaceBase_succ_single, Finsupp.mapDomain_single]
    exact congrArg (fun u => Finsupp.single u (1 : B))
      (AlgHom.congr_fun (resFace_comp_iterFreeMap φ m j) p).symm

lemma lmapDomain_iterFreeMap_comp_cotangentDiffBase {Q₀ Q₁ B : Type}
    [CommRing Q₀] [Algebra k Q₀] [CommRing Q₁] [Algebra k Q₁] [CommRing B] [Algebra k B]
    (φ : Q₀ →ₐ[k] Q₁) (ψ₀ : Q₀ →ₐ[k] B) (ψ₁ : Q₁ →ₐ[k] B) (hψ : ψ₁.comp φ = ψ₀) (m : ℕ) :
    (Finsupp.lmapDomain B B (iterFreeMap φ m)).comp (cotangentDiffBase ψ₀ m) =
    (cotangentDiffBase ψ₁ m).comp (Finsupp.lmapDomain B B (iterFreeMap φ (m + 1))) := by
  refine LinearMap.ext fun v => ?_
  simp only [cotangentDiffBase, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact LinearMap.congr_fun (lmapDomain_iterFreeMap_comp_cotangentFaceBase φ ψ₀ ψ₁ hψ m i) v

lemma cotangentDiffBase_id {B : Type} [CommRing B] [Algebra k B] (m : ℕ) :
    cotangentDiffBase (AlgHom.id k B) m = cotangentDiff k B m := by
  have hface : ∀ i : Fin (m + 2),
      cotangentFaceBase (AlgHom.id k B) m i = cotangentFace k B m i := by
    intro i
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    refine Fin.cases ?_ ?_ i
    · rw [cotangentFaceBase_zero_single, cotangentFace_zero_single]
      rfl
    · intro j
      rw [cotangentFaceBase_succ_single, cotangentFace_succ_single]
  simp only [cotangentDiffBase, cotangentDiff, hface]

/-- Tensoring a split-exact chain complex `⋯ → L_2 → L_1 → L_0 → Ω → 0` of free `Q`-modules
(with `Ω` projective over `Q`) along any `k`-algebra map `ψ : Q →ₐ[k] B` stays exact. -/
lemma cotangentBase_exact_of_projective {Q B : Type} [CommRing Q] [Algebra k Q]
    [CommRing B] [Algebra k B] (ψ : Q →ₐ[k] B)
    (hQ : CotangentComplexQuasiIsoToKaehler k Q)
    (hproj : Module.Projective Q Ω[Q⁄k]) :
    letI : Algebra Q B := ψ.toAlgebra
    Function.Surjective (cotangentAugBase ψ) ∧
    Function.Exact (cotangentDiffBase ψ 0) (cotangentAugBase ψ) ∧
    ∀ m : ℕ, Function.Exact (cotangentDiffBase ψ (m + 1)) (cotangentDiffBase ψ m) := by
  let : Algebra Q B := ψ.toAlgebra
  -- Step 1: Identify `B ⊗[Q] (iterFree k Q m →₀ Q) ≃ₗ[B] (iterFree k Q m →₀ B)`.
  have hstep1 : ∃ e : ∀ m : ℕ, (B ⊗[Q] (iterFree k Q m →₀ Q)) ≃ₗ[B] (iterFree k Q m →₀ B),
      (∀ (m : ℕ) (z : B ⊗[Q] (iterFree k Q (m + 1) →₀ Q)),
        cotangentDiffBase ψ m (e (m + 1) z) = e m ((cotangentDiff k Q m).baseChange B z)) ∧
      (∀ z : B ⊗[Q] (iterFree k Q 0 →₀ Q),
        cotangentAugBase ψ (e 0 z) = (cotangentAug k Q).baseChange B z) := by
    let e : ∀ m : ℕ, (B ⊗[Q] (iterFree k Q m →₀ Q)) ≃ₗ[B] (iterFree k Q m →₀ B) := fun m =>
      LinearEquiv.ofLinearMap
        (TensorProduct.AlgebraTensorModule.lift
          { toFun := fun b =>
              { toFun := fun x => b • x.mapRange (⇑ψ) (map_zero ψ)
                map_add' := fun x y => by
                  ext u
                  simp [Finsupp.mapRange_apply, mul_add]
                map_smul' := fun q x => by
                  ext u
                  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, RingHom.id_apply,
                    smul_eq_mul, map_mul]
                  change b * (ψ q * ψ (x u)) = (ψ q) * (b * ψ (x u))
                  ring }
            map_add' := fun b₁ b₂ => by
              ext x u
              simp [add_smul]
            map_smul' := fun c b => by
              ext x u
              simp [mul_smul] })
        (Finsupp.lsum B fun t =>
          LinearMap.toSpanSingleton B (B ⊗[Q] (iterFree k Q m →₀ Q))
            ((1 : B) ⊗ₜ[Q] Finsupp.single t (1 : Q)))
        (by
          refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
          ext u
          simp)
        (by
          refine LinearMap.ext fun z => z.induction_on (by simp) (fun b x => ?_)
            (fun u v hu hv => by simp [map_add, hu, hv])
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
          | single t q =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply,
              TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
            dsimp only [LinearMap.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk]
            have hmap : b • (Finsupp.single t q).mapRange (⇑ψ) (map_zero ψ) =
                Finsupp.single t (b * ψ q) := by
              ext u
              simp [smul_eq_mul]
            rw [hmap, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
              TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have hsq : Finsupp.single t q = q • Finsupp.single t (1 : Q) := by
              simp [Finsupp.smul_single]
            rw [hsq, ← TensorProduct.smul_tmul]
            change (b * ψ q) ⊗ₜ[Q] Finsupp.single t (1 : Q) =
              (ψ q * b) ⊗ₜ[Q] Finsupp.single t (1 : Q)
            rw [mul_comm])
    have he_tmul : ∀ (m : ℕ) (b : B) (t : iterFree k Q m) (q : Q),
        e m (b ⊗ₜ[Q] Finsupp.single t q) = Finsupp.single t (b * ψ q) := by
      intro m b t q
      ext u
      simp [e, smul_eq_mul]
    refine ⟨e, ?_, ?_⟩
    · intro m z
      refine z.induction_on (by simp) (fun b x => ?_)
        (fun u v hu hv => by simp [map_add, hu, hv])
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
      | single p q =>
        simp only [LinearMap.baseChange_tmul, he_tmul]
        simp only [cotangentDiffBase, cotangentDiff, LinearMap.sum_apply, LinearMap.smul_apply,
          TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_zsmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Fin.cases ?_ ?_ i
        · rw [cotangentFaceBase_zero_single, cotangentFace_zero_single, Finset.smul_sum,
            Finset.smul_sum, TensorProduct.tmul_sum, map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hsmul :
              b ⊗ₜ[Q] (q • (iterFreeAug k Q (m + 1) (MvPolynomial.pderiv t p) •
                Finsupp.single t (1 : Q))) =
              b ⊗ₜ[Q] Finsupp.single t (q * iterFreeAug k Q (m + 1) (MvPolynomial.pderiv t p)) := by
            simp [Finsupp.smul_single]
          rw [hsmul, he_tmul, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
            smul_eq_mul, mul_one, map_mul, mul_assoc]
        · intro j
          rw [cotangentFaceBase_succ_single, cotangentFace_succ_single, he_tmul]
    · intro z
      refine z.induction_on (by simp) (fun b x => ?_)
        (fun u v hu hv => by simp [map_add, hu, hv])
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
      | single a q =>
        simp only [LinearMap.baseChange_tmul, he_tmul]
        change cotangentAugBase ψ (Finsupp.single a (b * ψ q)) =
          b ⊗ₜ[Q] cotangentAug k Q (Finsupp.single a q)
        simp only [cotangentAugBase, cotangentAug, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        rw [smul_eq_mul, mul_one]
        change (b * ψ q) ⊗ₜ[Q] D k Q a = (q • b) ⊗ₜ[Q] D k Q a
        rw [Algebra.smul_def, mul_comm]
        rfl
  obtain ⟨e, hdiff_compat, haug_compat⟩ := hstep1
  -- Step 2: Build explicit `Q`-linear chain contraction on `⋯ → L_2 → L_1 → L_0 → Ω → 0`.
  have hstep2 : ∃ (s₀ : Ω[Q⁄k] →ₗ[Q] (Q →₀ Q))
      (h : ∀ m : ℕ, (iterFree k Q m →₀ Q) →ₗ[Q] (iterFree k Q (m + 1) →₀ Q)),
      (cotangentAug k Q).comp s₀ = LinearMap.id ∧
      (cotangentDiff k Q 0).comp (h 0) + s₀.comp (cotangentAug k Q) = LinearMap.id ∧
      ∀ m : ℕ, (cotangentDiff k Q (m + 1)).comp (h (m + 1)) +
        (h m).comp (cotangentDiff k Q m) = LinearMap.id := by
    have hsplit_ker : ∀ {M N : Type} [AddCommGroup M] [Module Q M]
        [AddCommGroup N] [Module Q N] [Module.Projective Q M] [Module.Projective Q N]
        (g : M →ₗ[Q] N), Function.Surjective g →
        ∃ s : N →ₗ[Q] M, g.comp s = LinearMap.id ∧ Module.Projective Q (LinearMap.ker g) := by
      intro M N _ _ _ _ _ _ g hg
      obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
      refine ⟨s, hs, ?_⟩
      let r : M →ₗ[Q] LinearMap.ker g :=
        { toFun := fun x => ⟨x - s (g x), by
            rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply,
              sub_self]⟩
          map_add' := fun x y => by ext; simp [map_add]; abel
          map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
      have hr : r.comp (LinearMap.ker g).subtype = LinearMap.id := by
        ext x
        simp [r]
      exact Module.Projective.of_split (LinearMap.ker g).subtype r hr
    obtain ⟨s₀, hs₀, hprojK0⟩ := hsplit_ker (cotangentAug k Q) hQ.1
    let Z : ∀ m : ℕ, Submodule Q (iterFree k Q m →₀ Q)
      | 0 => LinearMap.ker (cotangentAug k Q)
      | m + 1 => LinearMap.ker (cotangentDiff k Q m)
    have hprojZ : ∀ m : ℕ, Module.Projective Q (Z m) := by
      intro m
      induction m with
      | zero => exact hprojK0
      | succ m ih =>
        let g : (iterFree k Q (m + 1) →₀ Q) →ₗ[Q] Z m :=
          (cotangentDiff k Q m).codRestrict (Z m) (fun x => by
            cases m with
            | zero => exact (hQ.2.1 _).mpr ⟨x, rfl⟩
            | succ j => exact (hQ.2.2 j _).mpr ⟨x, rfl⟩)
        have hsurj : Function.Surjective g := by
          rintro ⟨y, hy⟩
          cases m with
          | zero =>
            obtain ⟨x, hx⟩ := (hQ.2.1 y).mp hy
            exact ⟨x, Subtype.ext hx⟩
          | succ j =>
            obtain ⟨x, hx⟩ := (hQ.2.2 j y).mp hy
            exact ⟨x, Subtype.ext hx⟩
        have : Module.Projective Q (Z m) := ih
        obtain ⟨sg, hsg⟩ := Module.projective_lifting_property g LinearMap.id hsurj
        let rg : (iterFree k Q (m + 1) →₀ Q) →ₗ[Q] LinearMap.ker g :=
          { toFun := fun x => ⟨x - sg (g x), by
              rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hsg, LinearMap.id_apply,
                sub_self]⟩
            map_add' := fun x y => by ext; simp [map_add]; abel
            map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
        have hrg : rg.comp (LinearMap.ker g).subtype = LinearMap.id := by
          ext x
          simp [rg]
        have hpk : Module.Projective Q (LinearMap.ker g) :=
          Module.Projective.of_split (LinearMap.ker g).subtype rg hrg
        have hker_eq : LinearMap.ker g = Z (m + 1) := by
          ext x; simp [g, Z, LinearMap.mem_ker]
        exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hker_eq)
    have hexists_σ : ∀ m : ℕ, ∃ σ : Z m →ₗ[Q] (iterFree k Q (m + 1) →₀ Q),
        ∀ z : Z m, cotangentDiff k Q m (σ z) = z.1 := by
      intro m
      have : Module.Projective Q (Z m) := hprojZ m
      let g := (cotangentDiff k Q m).codRestrict (Z m) (fun x => by
        cases m with
        | zero => exact (hQ.2.1 _).mpr ⟨x, rfl⟩
        | succ j => exact (hQ.2.2 j _).mpr ⟨x, rfl⟩)
      have hsurj : Function.Surjective g := by
        rintro ⟨y, hy⟩
        cases m with
        | zero =>
          obtain ⟨x, hx⟩ := (hQ.2.1 y).mp hy
          exact ⟨x, Subtype.ext hx⟩
        | succ j =>
          obtain ⟨x, hx⟩ := (hQ.2.2 j y).mp hy
          exact ⟨x, Subtype.ext hx⟩
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g LinearMap.id hsurj
      exact ⟨σ, fun z => congrArg Subtype.val (LinearMap.congr_fun hσ z)⟩
    choose σ hσ using hexists_σ
    let HType : ℕ → Type := fun m =>
      { f : (iterFree k Q m →₀ Q) →ₗ[Q] (iterFree k Q (m + 1) →₀ Q) //
        ∀ z : Z m, cotangentDiff k Q m (f z.1) = z.1 }
    let H : ∀ m : ℕ, HType m :=
      Nat.rec
        ⟨(σ 0).comp
          ({ toFun := fun x => ⟨x - s₀ (cotangentAug k Q x), by
              rw [show Z 0 = LinearMap.ker (cotangentAug k Q) from rfl, LinearMap.mem_ker,
                map_sub, ← LinearMap.comp_apply, hs₀, LinearMap.id_apply, sub_self]⟩
             map_add' := fun x y => by ext; simp [map_add]; abel
             map_smul' := fun c x => by ext; simp [map_smul, smul_sub] } :
            (iterFree k Q 0 →₀ Q) →ₗ[Q] Z 0),
          fun z => by
            rw [LinearMap.comp_apply, hσ 0]
            change z.1 - s₀ (cotangentAug k Q z.1) = z.1
            have hz : cotangentAug k Q z.1 = 0 := z.2
            rw [hz, map_zero, sub_zero]⟩
        (fun m Hm =>
          ⟨(σ (m + 1)).comp
            ({ toFun := fun x => ⟨x - Hm.1 (cotangentDiff k Q m x), by
                change cotangentDiff k Q m (x - Hm.1 (cotangentDiff k Q m x)) = 0
                have hmem : cotangentDiff k Q m x ∈ Z m := by
                  cases m with
                  | zero => exact LinearMap.congr_fun cotangentAug_comp_cotangentDiff x
                  | succ j => exact LinearMap.congr_fun (cotangentDiff_comp_cotangentDiff j) x
                rw [map_sub, Hm.2 ⟨cotangentDiff k Q m x, hmem⟩, sub_self]⟩
               map_add' := fun x y => by ext; simp [map_add]; abel
               map_smul' := fun c x => by ext; simp [map_smul, smul_sub] } :
              (iterFree k Q (m + 1) →₀ Q) →ₗ[Q] Z (m + 1)),
            fun z => by
              rw [LinearMap.comp_apply, hσ (m + 1)]
              change z.1 - Hm.1 (cotangentDiff k Q m z.1) = z.1
              have hz : cotangentDiff k Q m z.1 = 0 := z.2
              rw [hz, map_zero, sub_zero]⟩)
    refine ⟨s₀, fun m => (H m).1, hs₀, ?_, ?_⟩
    · refine LinearMap.ext fun x => ?_
      change cotangentDiff k Q 0 ((σ 0) ⟨x - s₀ (cotangentAug k Q x), _⟩) +
        s₀ (cotangentAug k Q x) = x
      rw [hσ 0]
      exact sub_add_cancel x (s₀ (cotangentAug k Q x))
    · intro m
      refine LinearMap.ext fun x => ?_
      change cotangentDiff k Q (m + 1) ((σ (m + 1)) ⟨x - (H m).1 (cotangentDiff k Q m x), _⟩) +
        (H m).1 (cotangentDiff k Q m x) = x
      rw [hσ (m + 1)]
      exact sub_add_cancel x ((H m).1 (cotangentDiff k Q m x))
  obtain ⟨s₀, h, hs₀, hh0, hhm⟩ := hstep2
  -- Step 3: Base-change the contraction along `ψ` via `e`.
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨e 0 (s₀.baseChange B y), ?_⟩
    rw [haug_compat, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs₀,
      LinearMap.baseChange_id, LinearMap.id_apply]
  · intro x
    constructor
    · intro hx
      let x' := (e 0).symm x
      have hx' : (cotangentAug k Q).baseChange B x' = 0 := by
        rw [← haug_compat, LinearEquiv.apply_symm_apply, hx]
      refine ⟨e 1 ((h 0).baseChange B x'), ?_⟩
      rw [hdiff_compat 0]
      have hbc : ((cotangentDiff k Q 0).baseChange B) (((h 0).baseChange B) x') +
          (s₀.baseChange B) (((cotangentAug k Q).baseChange B) x') = x' := by
        have h1 := LinearMap.congr_fun (congrArg (LinearMap.baseChange B) hh0) x'
        simpa [LinearMap.baseChange_add, LinearMap.baseChange_comp,
          LinearMap.baseChange_id] using h1
      rw [hx', map_zero, add_zero] at hbc
      rw [hbc, LinearEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      rw [← (e 1).apply_symm_apply y, hdiff_compat 0, haug_compat, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, cotangentAug_comp_cotangentDiff, LinearMap.baseChange_zero,
        LinearMap.zero_apply]
  · intro m x
    constructor
    · intro hx
      let x' := (e (m + 1)).symm x
      have hx' : (cotangentDiff k Q m).baseChange B x' = 0 := by
        apply (e m).injective
        rw [map_zero, ← hdiff_compat m, LinearEquiv.apply_symm_apply, hx]
      refine ⟨e (m + 2) ((h (m + 1)).baseChange B x'), ?_⟩
      rw [hdiff_compat (m + 1)]
      have hbc : ((cotangentDiff k Q (m + 1)).baseChange B) (((h (m + 1)).baseChange B) x') +
          ((h m).baseChange B) (((cotangentDiff k Q m).baseChange B) x') = x' := by
        have h1 := LinearMap.congr_fun (congrArg (LinearMap.baseChange B) (hhm m)) x'
        simpa [LinearMap.baseChange_add, LinearMap.baseChange_comp,
          LinearMap.baseChange_id] using h1
      rw [hx', map_zero, add_zero] at hbc
      rw [hbc, LinearEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      rw [← (e (m + 2)).apply_symm_apply y, hdiff_compat (m + 1), hdiff_compat m,
        ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, cotangentDiff_comp_cotangentDiff m,
        LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]

/-- Functorial action of a function `f : X → Y` on `iterFree k (-) n`. -/
noncomputable def iterFreeFun {X Y : Type} (f : X → Y) :
    ∀ n : ℕ, iterFree k X n → iterFree k Y n
  | 0 => f
  | n + 1 => MvPolynomial.rename (iterFreeFun f n)

lemma iterFreeFun_id {X : Type} : ∀ n : ℕ, iterFreeFun (k := k) (id : X → X) n = id
  | 0 => rfl
  | n + 1 => by
    funext p
    simp [iterFreeFun, iterFreeFun_id n]

lemma iterFreeFun_comp {X Y Z : Type} (g : Y → Z) (f : X → Y) :
    ∀ n : ℕ, iterFreeFun (k := k) (g ∘ f) n = iterFreeFun g n ∘ iterFreeFun f n
  | 0 => rfl
  | n + 1 => by
    funext p
    simp [iterFreeFun, iterFreeFun_comp g f n, MvPolynomial.rename_rename]

lemma iterFreeMap_coe {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : ∀ n : ℕ, ⇑(iterFreeMap φ n) = iterFreeFun (k := k) (⇑φ) n
  | 0 => rfl
  | n + 1 => by
    funext p
    simp [iterFreeMap, iterFreeFun, iterFreeMap_coe φ n]

/-- An augmented simplicial set `X_• → X_{-1}` with an extra degeneracy `h_p : X_p → X_{p+1}`
gives an exact alternating-sum chain complex on `p ↦ (iterFree k (X p) q →₀ B)` for every `q`. -/
lemma extraDegeneracy_iterFree_exact {B : Type} [CommRing B]
    {X : ℕ → Type} {X₀ : Type}
    (d : ∀ p : ℕ, Fin (p + 2) → (X (p + 1) → X p))
    (ε : X 0 → X₀)
    (h_neg : X₀ → X 0)
    (h : ∀ p : ℕ, X p → X (p + 1))
    (hεd : ∀ x, ε (d 0 0 x) = ε (d 0 1 x))
    (hdd : ∀ (p : ℕ) (i j : Fin (p + 2)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    (hε : ∀ y, ε (h_neg y) = y)
    (hd0 : ∀ p x, d p 0 (h p x) = x)
    (hd1_0 : ∀ x, d 0 1 (h 0 x) = h_neg (ε x))
    (hd_succ : ∀ (p : ℕ) (i : Fin (p + 2)) (x : X (p + 1)),
      d (p + 1) i.succ (h (p + 1) x) = h p (d p i x))
    (q : ℕ) :
    let dB : ∀ p : ℕ, (iterFree k (X (p + 1)) q →₀ B) →ₗ[B] (iterFree k (X p) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (d p i) q)
    let εB : (iterFree k (X 0) q →₀ B) →ₗ[B] (iterFree k X₀ q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeFun (k := k) ε q)
    Function.Surjective εB ∧
    Function.Exact (dB 0) εB ∧
    (∀ p : ℕ, Function.Exact (dB (p + 1)) (dB p)) := by
  intro dB εB
  have hcomp_lmap : ∀ {U V W : Type} (g : V → W) (f : U → V),
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) g q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) f q)) =
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (g ∘ f) q) := by
    intro U V W g f
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp [iterFreeFun_comp]
  have hid_lmap : ∀ {U : Type},
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (id : U → U) q) = LinearMap.id := by
    intro U
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp [iterFreeFun_id]
  let s_neg : (iterFree k X₀ q →₀ B) →ₗ[B] (iterFree k (X 0) q →₀ B) :=
    Finsupp.lmapDomain B B (iterFreeFun (k := k) h_neg q)
  let s : ∀ p : ℕ, (iterFree k (X p) q →₀ B) →ₗ[B] (iterFree k (X (p + 1)) q →₀ B) :=
    fun p => Finsupp.lmapDomain B B (iterFreeFun (k := k) (h p) q)
  have hs_neg : εB.comp s_neg = LinearMap.id := by
    rw [hcomp_lmap, show ε ∘ h_neg = id from funext hε, hid_lmap]
  have hs0 : (dB 0).comp (s 0) + s_neg.comp εB = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [dB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    have h0 : Finsupp.lmapDomain B B (iterFreeFun (k := k) (d 0 0) q) (s 0 v) = v := by
      have := LinearMap.congr_fun (hcomp_lmap (d 0 0) (h 0)) v
      rw [show d 0 0 ∘ h 0 = id from funext (hd0 0), hid_lmap] at this
      exact this
    have h1 : Finsupp.lmapDomain B B (iterFreeFun (k := k) (d 0 1) q) (s 0 v) = s_neg (εB v) := by
      have := LinearMap.congr_fun (hcomp_lmap (d 0 1) (h 0)) v
      exact this.trans (by
        rw [show d 0 1 ∘ h 0 = h_neg ∘ ε from funext hd1_0, ← hcomp_lmap]
        rfl)
    rw [h0, h1]
    abel
  have hsp : ∀ p : ℕ, (dB (p + 1)).comp (s (p + 1)) + (s p).comp (dB p) = LinearMap.id := by
    intro p
    refine LinearMap.ext fun v => ?_
    simp only [dB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    have h0 : Finsupp.lmapDomain B B (iterFreeFun (k := k) (d (p + 1) 0) q) (s (p + 1) v) = v := by
      have := LinearMap.congr_fun (hcomp_lmap (d (p + 1) 0) (h (p + 1))) v
      rw [show d (p + 1) 0 ∘ h (p + 1) = id from funext (hd0 (p + 1)), hid_lmap] at this
      exact this
    simp only [Fin.val_zero, pow_zero, one_smul, h0]
    have hsum :
        ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i.succ : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeFun (k := k) (d (p + 1) i.succ) q) (s (p + 1) v) =
        - ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          s p (Finsupp.lmapDomain B B (iterFreeFun (k := k) (d p i) q) v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : Finsupp.lmapDomain B B (iterFreeFun (k := k) (d (p + 1) i.succ) q) (s (p + 1) v) =
          s p (Finsupp.lmapDomain B B (iterFreeFun (k := k) (d p i) q) v) := by
        have := LinearMap.congr_fun (hcomp_lmap (d (p + 1) i.succ) (h (p + 1))) v
        exact this.trans (by
          rw [show d (p + 1) i.succ ∘ h (p + 1) = h p ∘ d p i from funext (hd_succ p i),
            ← hcomp_lmap]
          rfl)
      rw [hi, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [hsum, add_assoc, neg_add_cancel, add_zero]
  have hεB_dB0 : εB.comp (dB 0) = 0 := by
    refine LinearMap.ext fun v => ?_
    simp only [dB, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, map_sum, map_zsmul]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    have heq : εB (Finsupp.lmapDomain B B (iterFreeFun (k := k) (d 0 0) q) v) =
        εB (Finsupp.lmapDomain B B (iterFreeFun (k := k) (d 0 1) q) v) := by
      have h0 := LinearMap.congr_fun (hcomp_lmap ε (d 0 0)) v
      have h1 := LinearMap.congr_fun (hcomp_lmap ε (d 0 1)) v
      rw [show ε ∘ d 0 0 = ε ∘ d 0 1 from funext hεd] at h0
      exact h0.trans h1.symm
    rw [heq, add_neg_cancel]
  have hdB_dB : ∀ p : ℕ, (dB p).comp (dB (p + 1)) = 0 := by
    intro p
    refine alternating_sum_comp_eq_zero (p + 1) _ _ fun i j hij => ?_
    rw [hcomp_lmap, hcomp_lmap, show d p i ∘ d (p + 1) j.succ = d p j ∘ d (p + 1) i.castSucc from
      funext (hdd p i j hij)]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact ⟨s_neg y, LinearMap.congr_fun hs_neg y⟩
  · intro x
    constructor
    · intro hx
      refine ⟨s 0 x, ?_⟩
      have h1 := LinearMap.congr_fun hs0 x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero,
        add_zero] at h1
      exact h1
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun hεB_dB0 y
  · intro p x
    constructor
    · intro hx
      refine ⟨s (p + 1) x, ?_⟩
      have h1 := LinearMap.congr_fun (hsp p) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero,
        add_zero] at h1
      exact h1
    · rintro ⟨y, rfl⟩
      exact LinearMap.congr_fun (hdB_dB p) y

/-- Forward simplicial-algebra cotangent transfer: given a simplicial `k`-algebra `Q_• → B`
whose columns are projective-`Ω` cotangent-quasi-isomorphic, whose rows `F^q(Q_•) → F^q(B)` are
exact, and whose bottom row `K_•` is exact in positive degrees, `B` is cotangent-quasi-isomorphic
to `Ω[B⁄k]`. -/
lemma simplicialAlg_cotangent_transfer {B : Type} [CommRing B] [Algebra k B]
    {Q : ℕ → Type} [∀ p, CommRing (Q p)] [∀ p, Algebra k (Q p)]
    (d : ∀ p : ℕ, Fin (p + 2) → (Q (p + 1) →ₐ[k] Q p))
    (ε : Q 0 →ₐ[k] B)
    (ψ : ∀ p : ℕ, Q p →ₐ[k] B)
    (hψ0 : ψ 0 = ε)
    (hψd : ∀ p i, (ψ p).comp (d p i) = ψ (p + 1))
    (hQ : ∀ p, CotangentComplexQuasiIsoToKaehler k (Q p))
    (hproj : ∀ p, Module.Projective (Q p) Ω[Q p ⁄ k])
    {K : ℕ → Type} [∀ p, AddCommGroup (K p)] [∀ p, Module B (K p)]
    (dK : ∀ p, K (p + 1) →ₗ[B] K p)
    (eK : ∀ p, (letI : Algebra (Q p) B := (ψ p).toAlgebra; B ⊗[Q p] Ω[Q p ⁄ k]) ≃ₗ[B] K p)
    (hrow : ∀ q : ℕ,
      let dH : ∀ p, (iterFree k (Q (p + 1)) q →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
        fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeMap (d p i) q)
      let εH : (iterFree k (Q 0) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
        Finsupp.lmapDomain B B (iterFreeMap ε q)
      Function.Surjective εH ∧ Function.Exact (dH 0) εH ∧
        ∀ p, Function.Exact (dH (p + 1)) (dH p))
    (hεV : ∀ (p : ℕ) (x : Q (p + 1) →₀ B),
      (eK p).toLinearMap (cotangentAugBase (ψ p)
        ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeMap (d p i) 0)) x)) =
      dK p ((eK (p + 1)).toLinearMap (cotangentAugBase (ψ (p + 1)) x)))
    (hK : ∀ p : ℕ, Function.Exact (dK (p + 1)) (dK p)) :
    CotangentComplexQuasiIsoToKaehler k B := by
  refine ⟨cotangentAug_surjective B, exact_cotangentDiff_zero_cotangentAug B, ?_⟩
  let dH : ∀ p q, (iterFree k (Q (p + 1)) q →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
    fun p q => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeMap (d p i) q)
  let dV : ∀ p q, (iterFree k (Q p) (q + 1) →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
    fun p q => cotangentDiffBase (ψ p) q
  let εH : ∀ q, (iterFree k (Q 0) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
    fun q => Finsupp.lmapDomain B B (iterFreeMap ε q)
  let εV : ∀ p, (Q p →₀ B) →ₗ[B] K p :=
    fun p => (eK p).toLinearMap.comp (cotangentAugBase (ψ p))
  have hcol_all : ∀ p, Function.Surjective (εV p) ∧
      Function.Exact (dV p 0) (εV p) ∧ ∀ q, Function.Exact (dV p (q + 1)) (dV p q) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := cotangentBase_exact_of_projective (ψ p) (hQ p) (hproj p)
    refine ⟨(eK p).surjective.comp h1, fun x => ?_, h3⟩
    change (eK p) (cotangentAugBase (ψ p) x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact h2 x
  refine doubleComplex_exact_right (C := fun p q => iterFree k (Q p) q →₀ B)
    dH dV (cotangentDiff k B) dK εH εV ?_ ?_ ?_
    (fun q => (hrow q).1) (fun q => (hrow q).2.1) (fun p q => (hrow q).2.2 p)
    (fun p => (hcol_all p).1) (fun p => (hcol_all p).2.1) (fun p q => (hcol_all p).2.2 q) hK
  · intro p q x
    simp only [dH, dV, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact LinearMap.congr_fun
      (lmapDomain_iterFreeMap_comp_cotangentDiffBase (d p i) (ψ (p + 1)) (ψ p) (hψd p i) q) x
  · intro q x
    have h1 := LinearMap.congr_fun
      (lmapDomain_iterFreeMap_comp_cotangentDiffBase ε (ψ 0) (AlgHom.id k B)
        (by rw [hψ0]; rfl) q) x
    rw [cotangentDiffBase_id] at h1
    exact h1
  · intro p x
    exact hεV p x

/-- Reverse simplicial-algebra cotangent transfer (transpose of `doubleComplex_exact_right`):
if `B` is cotangent-quasi-isomorphic to `Ω[B⁄k]`, then under the same row and column exactness
hypotheses, the bottom row `K_•` is exact in positive degrees. -/
lemma simplicialAlg_cotangent_transfer_rev {B : Type} [CommRing B] [Algebra k B]
    {Q : ℕ → Type} [∀ p, CommRing (Q p)] [∀ p, Algebra k (Q p)]
    (d : ∀ p : ℕ, Fin (p + 2) → (Q (p + 1) →ₐ[k] Q p))
    (ε : Q 0 →ₐ[k] B)
    (ψ : ∀ p : ℕ, Q p →ₐ[k] B)
    (hψ0 : ψ 0 = ε)
    (hψd : ∀ p i, (ψ p).comp (d p i) = ψ (p + 1))
    (hQ : ∀ p, CotangentComplexQuasiIsoToKaehler k (Q p))
    (hproj : ∀ p, Module.Projective (Q p) Ω[Q p ⁄ k])
    {K : ℕ → Type} [∀ p, AddCommGroup (K p)] [∀ p, Module B (K p)]
    (dK : ∀ p, K (p + 1) →ₗ[B] K p)
    (eK : ∀ p, (letI : Algebra (Q p) B := (ψ p).toAlgebra; B ⊗[Q p] Ω[Q p ⁄ k]) ≃ₗ[B] K p)
    (hrow : ∀ q : ℕ,
      let dH : ∀ p, (iterFree k (Q (p + 1)) q →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
        fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeMap (d p i) q)
      let εH : (iterFree k (Q 0) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
        Finsupp.lmapDomain B B (iterFreeMap ε q)
      Function.Surjective εH ∧ Function.Exact (dH 0) εH ∧
        ∀ p, Function.Exact (dH (p + 1)) (dH p))
    (hεV : ∀ (p : ℕ) (x : Q (p + 1) →₀ B),
      (eK p).toLinearMap (cotangentAugBase (ψ p)
        ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeMap (d p i) 0)) x)) =
      dK p ((eK (p + 1)).toLinearMap (cotangentAugBase (ψ (p + 1)) x)))
    (hB : CotangentComplexQuasiIsoToKaehler k B) :
    ∀ p : ℕ, Function.Exact (dK (p + 1)) (dK p) := by
  let dH : ∀ p q, (iterFree k (Q (p + 1)) q →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
    fun p q => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeMap (d p i) q)
  let dV : ∀ p q, (iterFree k (Q p) (q + 1) →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
    fun p q => cotangentDiffBase (ψ p) q
  let εH : ∀ q, (iterFree k (Q 0) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
    fun q => Finsupp.lmapDomain B B (iterFreeMap ε q)
  let εV : ∀ p, (Q p →₀ B) →ₗ[B] K p :=
    fun p => (eK p).toLinearMap.comp (cotangentAugBase (ψ p))
  have hcol_all : ∀ p, Function.Surjective (εV p) ∧
      Function.Exact (dV p 0) (εV p) ∧ ∀ q, Function.Exact (dV p (q + 1)) (dV p q) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := cotangentBase_exact_of_projective (ψ p) (hQ p) (hproj p)
    refine ⟨(eK p).surjective.comp h1, fun x => ?_, h3⟩
    change (eK p) (cotangentAugBase (ψ p) x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact h2 x
  refine doubleComplex_exact_right (C := fun q p => iterFree k (Q p) q →₀ B)
    (fun q p => dV p q) (fun q p => dH p q) dK (cotangentDiff k B) εV εH ?_ ?_ ?_
    (fun p => (hcol_all p).1) (fun p => (hcol_all p).2.1) (fun q p => (hcol_all p).2.2 q)
    (fun q => (hrow q).1) (fun q => (hrow q).2.1) (fun q p => (hrow q).2.2 p) hB.2.2
  · intro q p x
    symm
    simp only [dH, dV, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact LinearMap.congr_fun
      (lmapDomain_iterFreeMap_comp_cotangentDiffBase (d p i) (ψ (p + 1)) (ψ p) (hψd p i) q) x
  · intro p x
    exact hεV p x
  · intro q x
    have h1 := LinearMap.congr_fun
      (lmapDomain_iterFreeMap_comp_cotangentDiffBase ε (ψ 0) (AlgHom.id k B)
        (by rw [hψ0]; rfl) q) x
    rw [cotangentDiffBase_id] at h1
    exact h1

end SimplicialTransfer

/-! ### Part B3: Finite-support lifting, reverse extra degeneracy, and bar bottom-row exactness -/

section BarHelpers

variable {k : Type} [CommRing k]

/-- Finite subset of `X` of elements appearing in `t : iterFree k X q`. -/
noncomputable def iterFreeSupport {X : Type} : ∀ q : ℕ, iterFree k X q → Finset X
  | 0, x => {x}
  | q + 1, p => by
      classical
      exact p.vars.biUnion (iterFreeSupport q)

lemma iterFreeFun_congr_on {X Y : Type} {f g : X → Y} :
    ∀ (q : ℕ) (t : iterFree k X q),
      (∀ x ∈ iterFreeSupport (k := k) q t, f x = g x) →
      iterFreeFun (k := k) f q t = iterFreeFun (k := k) g q t
  | 0, x, h => h x (Finset.mem_singleton_self x)
  | q + 1, p, h => by
      classical
      change MvPolynomial.rename (iterFreeFun f q) p = MvPolynomial.rename (iterFreeFun g q) p
      rw [p.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial]
      refine congrArg (fun d => MvPolynomial.monomial d (p.coeff m)) ?_
      refine Finsupp.mapDomain_congr fun u hu => ?_
      refine iterFreeFun_congr_on q u fun x hx => h x ?_
      exact Finset.mem_biUnion.mpr
        ⟨u, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, hu⟩, hx⟩

lemma iterFreeFun_lift_of_surj_on {X Y : Type} [Nonempty Y] (f : Y → X)
    (q : ℕ) (t : iterFree k X q)
    (h : ∀ x ∈ iterFreeSupport (k := k) q t, ∃ y : Y, f y = x) :
    ∃ t' : iterFree k Y q, iterFreeFun (k := k) f q t' = t := by
  classical
  let g : X → Y := fun x => if hx : ∃ y : Y, f y = x then hx.choose else Classical.arbitrary Y
  refine ⟨iterFreeFun (k := k) g q t, ?_⟩
  rw [← Function.comp_apply (f := iterFreeFun f q), ← iterFreeFun_comp]
  have hcongr : iterFreeFun (k := k) (f ∘ g) q t = iterFreeFun (k := k) id q t := by
    refine iterFreeFun_congr_on q t fun x hx => ?_
    have hxy := h x hx
    simp only [Function.comp_apply, g, dif_pos hxy, id_eq]
    exact hxy.choose_spec
  rw [hcongr, iterFreeFun_id, id_eq]

open Classical in
lemma lmapDomain_iterFreeFun_eq_zero_of_fiber {B X Y Z : Type} [CommRing B] [Nonempty Z]
    (f : X → Y) (a : X → Z) (q : ℕ) (w : iterFree k X q →₀ B)
    (hw : Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) w = 0)
    (hfib : ∀ x₁ ∈ w.support.biUnion (iterFreeSupport (k := k) q),
      ∀ x₂ ∈ w.support.biUnion (iterFreeSupport (k := k) q),
        f x₁ = f x₂ → a x₁ = a x₂) :
    Finsupp.lmapDomain B B (iterFreeFun (k := k) a q) w = 0 := by
  classical
  let S : Finset X := w.support.biUnion (iterFreeSupport (k := k) q)
  let ψ : Y → Z := fun y =>
    if hy : ∃ x ∈ S, f x = y then a hy.choose else Classical.arbitrary Z
  have hψ : ∀ x ∈ S, ψ (f x) = a x := by
    intro x hx
    have hy : ∃ x' ∈ S, f x' = f x := ⟨x, hx, rfl⟩
    simp only [ψ, dif_pos hy]
    exact hfib hy.choose hy.choose_spec.1 x hx hy.choose_spec.2
  have hw_congr :
      Finsupp.mapDomain (iterFreeFun (k := k) a q) w =
      Finsupp.mapDomain (iterFreeFun (k := k) ψ q ∘ iterFreeFun (k := k) f q) w := by
    refine Finsupp.mapDomain_congr fun t ht => ?_
    rw [← iterFreeFun_comp]
    refine iterFreeFun_congr_on q t fun x hx => (hψ x ?_).symm
    exact Finset.mem_biUnion.mpr ⟨t, ht, hx⟩
  change Finsupp.mapDomain (iterFreeFun (k := k) a q) w = 0
  rw [hw_congr, Finsupp.mapDomain_comp]
  change Finsupp.mapDomain (iterFreeFun (k := k) ψ q)
    (Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) w) = 0
  rw [hw, Finsupp.mapDomain_zero]

/-- Reverse-indexed extra degeneracy (contraction on the rightmost face `Fin.last (p + 1)`). -/
lemma extraDegeneracy_rev_iterFree_exact {B : Type} [CommRing B]
    {X : ℕ → Type} {X₀ : Type}
    (d : ∀ p : ℕ, Fin (p + 2) → (X (p + 1) → X p))
    (ε : X 0 → X₀)
    (h_neg : X₀ → X 0)
    (h : ∀ p : ℕ, X p → X (p + 1))
    (hεd : ∀ x, ε (d 0 0 x) = ε (d 0 1 x))
    (hdd : ∀ (p : ℕ) (i j : Fin (p + 2)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    (hε : ∀ y, ε (h_neg y) = y)
    (hd_last : ∀ p x, d p (Fin.last (p + 1)) (h p x) = x)
    (hd0_0 : ∀ x, d 0 0 (h 0 x) = h_neg (ε x))
    (hd_castSucc : ∀ (p : ℕ) (i : Fin (p + 2)) (x : X (p + 1)),
      d (p + 1) i.castSucc (h (p + 1) x) = h p (d p i x))
    (q : ℕ) :
    let dB : ∀ p : ℕ, (iterFree k (X (p + 1)) q →₀ B) →ₗ[B] (iterFree k (X p) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (d p i) q)
    let εB : (iterFree k (X 0) q →₀ B) →ₗ[B] (iterFree k X₀ q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeFun (k := k) ε q)
    Function.Surjective εB ∧
    Function.Exact (dB 0) εB ∧
    (∀ p : ℕ, Function.Exact (dB (p + 1)) (dB p)) := by
  intro dB εB
  let d' : ∀ p : ℕ, Fin (p + 2) → (X (p + 1) → X p) := fun p i => d p i.rev
  let dB' : ∀ p : ℕ, (iterFree k (X (p + 1)) q →₀ B) →ₗ[B] (iterFree k (X p) q →₀ B) :=
    fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (d' p i) q)
  have hex : Function.Surjective εB ∧ Function.Exact (dB' 0) εB ∧
      (∀ p : ℕ, Function.Exact (dB' (p + 1)) (dB' p)) := by
    refine extraDegeneracy_iterFree_exact (k := k) (B := B) d' ε h_neg h ?_ ?_ hε ?_ ?_ ?_ q
    · intro x; exact (hεd x).symm
    · intro p i j hij x
      have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
      have h1 := hdd p j.rev i.rev hrev x
      simp only [d', Fin.rev_succ, Fin.rev_castSucc]
      exact h1.symm
    · intro p x
      simp only [d', Fin.rev_zero]
      exact hd_last p x
    · intro x
      change d 0 (Fin.rev (1 : Fin 2)) (h 0 x) = h_neg (ε x)
      have : Fin.rev (1 : Fin 2) = 0 := by decide
      rw [this, hd0_0]
    · intro p i x
      simp only [d', Fin.rev_succ]
      exact hd_castSucc p i.rev x
  have hdB_eq : ∀ p : ℕ, dB p = ((-1 : ℤ) ^ (p + 1)) • dB' p := by
    intro p
    simp only [dB, dB', d', Finset.smul_sum, smul_smul]
    refine Equiv.sum_comp Fin.revPerm (fun i : Fin (p + 2) =>
      ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lmapDomain B B (iterFreeFun (k :=
        k) (d p i) q)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hsum : (p + 1) + (i : ℕ) = (i.rev : ℕ) + 2 * (i : ℕ) := by
      have hrv := Fin.val_rev i
      omega
    rw [← pow_add, hsum, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rfl
  have hzsmul_eq_zero : ∀ {M : Type} [AddCommGroup M] (n : ℕ) (x : M),
      ((-1 : ℤ) ^ n) • x = 0 ↔ x = 0 := by
    intro M _ n x
    constructor
    · intro hx
      have := congrArg (fun y => ((-1 : ℤ) ^ n) • y) hx
      simp only [smul_smul, ← pow_add, smul_zero] at this
      have hev : Even (n + n) := ⟨n, rfl⟩
      rw [hev.neg_one_pow, one_smul] at this
      exact this
    · rintro rfl; exact smul_zero _
  refine ⟨hex.1, fun x => ?_, fun p x => ?_⟩
  · rw [hex.2.1 x]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨((-1 : ℤ) ^ 1) • y, ?_⟩
      rw [hdB_eq 0, LinearMap.smul_apply, map_zsmul, smul_smul, ← pow_add]
      have : ((-1 : ℤ) ^ (1 + 1)) = 1 := by norm_num
      rw [this, one_smul]
    · rintro ⟨y, rfl⟩
      refine ⟨((-1 : ℤ) ^ 1) • y, ?_⟩
      rw [hdB_eq 0, LinearMap.smul_apply, map_zsmul]
  · rw [hdB_eq p, LinearMap.smul_apply, hzsmul_eq_zero, hex.2.2 p x]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨((-1 : ℤ) ^ (p + 2)) • y, ?_⟩
      rw [hdB_eq (p + 1), LinearMap.smul_apply, map_zsmul, smul_smul, ← pow_add]
      have hev : Even ((p + 2) + (p + 2)) := ⟨p + 2, rfl⟩
      rw [hev.neg_one_pow, one_smul]
    · rintro ⟨y, rfl⟩
      refine ⟨((-1 : ℤ) ^ (p + 2)) • y, ?_⟩
      rw [hdB_eq (p + 1), LinearMap.smul_apply, map_zsmul]

/-- Merging index `u` and `u + 1` in `Fin (p + 1)` down to `Fin p`. -/
def barMergeFin (p : ℕ) (u : Fin p) (l : Fin (p + 1)) : Fin p :=
  if h : (l : ℕ) ≤ (u : ℕ) then ⟨l, by omega⟩ else ⟨(l : ℕ) - 1, by omega⟩

/-- The `i`-th face map on the bottom row `V × ((Fin p × σ) →₀ B)` of the bar resolution. -/
noncomputable def barBottomFace (B : Type) {V σ : Type} [CommRing B] [AddCommGroup V] [Module B V]
    (v : σ → V) (p : ℕ) (i : Fin (p + 2)) :
    (V × ((Fin (p + 1) × σ) →₀ B)) →ₗ[B] (V × ((Fin p × σ) →₀ B)) :=
  let onV : V →ₗ[B] (V × ((Fin p × σ) →₀ B)) := LinearMap.inl B V ((Fin p × σ) →₀ B)
  let onE : ((Fin (p + 1) × σ) →₀ B) →ₗ[B] (V × ((Fin p × σ) →₀ B)) :=
    Fin.cases
      (Finsupp.lsum B fun ls : Fin (p + 1) × σ =>
        LinearMap.toSpanSingleton B _
          (Fin.cases (0 : V × ((Fin p × σ) →₀ B))
            (fun l' => (0, Finsupp.single (l', ls.2) 1)) ls.1))
      (fun j =>
        Fin.lastCases
          (Finsupp.lsum B fun ls : Fin (p + 1) × σ =>
            LinearMap.toSpanSingleton B _
              (Fin.lastCases (v ls.2, 0)
                (fun l' => (0, Finsupp.single (l', ls.2) 1)) ls.1))
          (fun u : Fin p =>
            (LinearMap.inr B V ((Fin p × σ) →₀ B)).comp
              (Finsupp.lmapDomain B B (Prod.map (barMergeFin p u) id)))
          j)
      i
  onV.coprod onE

noncomputable def barBottomDiff (B : Type) {V σ : Type} [CommRing B] [AddCommGroup V] [Module B V]
    (v : σ → V) (p : ℕ) :
    (V × ((Fin (p + 1) × σ) →₀ B)) →ₗ[B] (V × ((Fin p × σ) →₀ B)) :=
  ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • barBottomFace B v p i

/-- Exactness of the bar bottom row `V × ((Fin p × σ) →₀ B)` in all positive degrees whenever
`v : σ → V` is `B`-linearly independent. -/
lemma barBottomDiff_exact {B V σ : Type} [CommRing B] [AddCommGroup V] [Module B V]
    (v : σ → V) (hv : ∀ c : σ →₀ B, c.sum (fun s b => b • v s) = 0 → c = 0) :
    ∀ p : ℕ, Function.Exact (barBottomDiff B v (p + 1)) (barBottomDiff B v p) := by
  classical
  -- Step 1: Closed-form formula for `barBottomDiff v p (ω, c)`.
  have hsum_alt : ∀ a b : ℕ, a ≤ b →
      (∑ i ∈ Finset.Icc a b, (-1 : ℤ) ^ i) =
        if Even (b - a) then (-1 : ℤ) ^ a else 0 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      by_cases hd : Even d
      · have hnd : ¬ Even (d + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hd
        simp only [hd, ↓reduceIte, hnd]
        rw [pow_succ, pow_add, hd.neg_one_pow, mul_one, mul_neg_one, add_neg_cancel]
      · have hsd : Even (d + 1) := by
          rw [Nat.even_add_one]; exact hd
        simp only [hd, ↓reduceIte, hsd, zero_add]
        have hodd : Odd d := Nat.not_even_iff_odd.mp hd
        rw [pow_succ, pow_add, hodd.neg_one_pow]
        ring
  have hsum_fin : ∀ n : ℕ,
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ)) = if Even n then 1 else 0 := by
    intro n
    have h1 : (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ)) =
        ∑ i ∈ Finset.Icc 0 n, (-1 : ℤ) ^ i := by
      refine Finset.sum_bij (fun i _ => (i : ℕ))
        (fun i _ => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp i.2⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1, hsum_alt 0 n (Nat.zero_le n), Nat.sub_zero, pow_zero]
  have hface_fst : ∀ (p : ℕ) (i : Fin (p + 2)) (ω : V) (c : (Fin (p + 1) × σ) →₀ B),
      (barBottomFace B v p i (ω, c)).1 =
        ω + if i = Fin.last (p + 1) then
          c.sum (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) else 0 := by
    intro p i ω c
    have hsplit_pair : (barBottomFace B v p i (ω, c)).1 = ω + (barBottomFace B v p i (0, c)).1 := by
      rw [show (ω, c) = (ω, 0) + (0, c) by ext <;> simp, map_add, Prod.fst_add]
      simp [barBottomFace]
    rw [hsplit_pair]
    clear hsplit_pair
    congr 1
    induction c using Finsupp.induction_linear with
    | zero =>
      change (barBottomFace B v p i 0).1 = _
      rw [map_zero]
      simp
    | add c₁ c₂ h₁ h₂ =>
      have hsum_add : (c₁ + c₂).sum (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) =
          c₁.sum (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) +
          c₂.sum (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) :=
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp [add_smul])
      simp only [show ((0 : V), c₁ + c₂) = (0, c₁) + (0, c₂) by ext <;> simp, map_add, Prod.fst_add,
        h₁, h₂, hsum_add]
      split_ifs <;> simp
    | single ls b =>
      rw [Finsupp.sum_single_index (by simp)]
      refine Fin.cases ?_ ?_ i
      · have h0ne : (0 : Fin (p + 2)) ≠ Fin.last (p + 1) := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [barBottomFace, LinearMap.coprod_apply, map_zero, zero_add, Fin.cases_zero,
          Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, h0ne, ↓reduceIte]
        refine Fin.cases (by simp) (fun l' => by simp) ls.1
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [barBottomFace, LinearMap.coprod_apply, map_zero, zero_add, Fin.cases_succ,
            Fin.lastCases_last, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
          rw [Fin.succ_last, if_pos rfl]
          refine Fin.lastCases ?_ ?_ ls.1
          · simp
          · intro l'; simp [Fin.castSucc_ne_last]
        · intro u
          have hne : u.castSucc.succ ≠ Fin.last (p + 1) := by
            intro h
            have := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this
            omega
          simp [hne, barBottomFace]
  have hface_snd : ∀ (p : ℕ) (i : Fin (p + 2)) (ω : V) (c : (Fin (p + 1) × σ) →₀ B)
      (l : Fin p) (s : σ),
      (barBottomFace B v p i (ω, c)).2 (l, s) =
        if (i : ℕ) ≤ (l : ℕ) then c (l.succ, s)
        else if (i : ℕ) = (l : ℕ) + 1 then c (l.castSucc, s) + c (l.succ, s)
        else c (l.castSucc, s) := by
    intro p i ω c l s
    have h0 : (barBottomFace B v p i (ω, c)).2 (l, s) = (barBottomFace B v p i (0, c)).2 (l,
        s) := by
      simp [barBottomFace]
    rw [h0]
    clear h0
    induction c using Finsupp.induction_linear with
    | zero =>
      have h00 : ((0 : V), (0 : (Fin (p + 1) × σ) →₀ B)) = 0 := rfl
      rw [h00, map_zero]
      simp
    | add c₁ c₂ h₁ h₂ =>
      simp only [show ((0 : V), c₁ + c₂) = (0, c₁) + (0, c₂) by ext <;> simp, map_add, Prod.snd_add,
        Finsupp.add_apply, h₁, h₂]
      split_ifs <;> abel
    | single ls b =>
      rcases ls with ⟨l₀, s₀⟩
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, barBottomFace, LinearMap.coprod_apply,
          map_zero, zero_add, Fin.cases_zero, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply]
        refine Fin.cases ?_ ?_ l₀
        · simp [Finsupp.single_apply, Fin.succ_ne_zero]
        · intro l'
          simp [Finsupp.single_apply, Prod.mk.injEq, Fin.succ_inj]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · have h1 : ¬ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) ≤ (l : ℕ) := by simp
          have h2 : ¬ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) = (l : ℕ) + 1 := by
            simp; omega
          simp only [barBottomFace, LinearMap.coprod_apply, map_zero, zero_add, Fin.cases_succ,
            Fin.lastCases_last, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
          rw [Fin.succ_last, if_neg h1, if_neg h2]
          refine Fin.lastCases ?_ ?_ l₀
          · simp [Finsupp.single_apply, Fin.castSucc_ne_last]
          · intro l'
            simp [Finsupp.single_apply, Prod.mk.injEq, Fin.castSucc_inj]
        · intro u
          simp only [barBottomFace, LinearMap.coprod_apply, map_zero, zero_add, Fin.cases_succ,
            Fin.lastCases_castSucc, LinearMap.comp_apply, LinearMap.inr_apply,
            Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply,
            Prod.map_apply, id_eq, Prod.mk.injEq]
          by_cases hs : s₀ = s
          · subst hs
            simp only [and_true]
            by_cases hle : (u.castSucc.succ : ℕ) ≤ (l : ℕ)
            · simp only [hle, ↓reduceIte]
              have hiff : barMergeFin p u l₀ = l ↔ l₀ = l.succ := by
                simp only [barMergeFin, Fin.ext_iff, Fin.val_succ]
                simp only [Fin.val_succ, Fin.val_castSucc] at hle
                split_ifs <;> simp only [Fin.val_mk] <;> omega
              simp [hiff, eq_comm]
            · by_cases heq : (u.castSucc.succ : ℕ) = (l : ℕ) + 1
              · simp only [hle, ↓reduceIte, heq]
                have hul : u = l := Fin.ext (by
                  simp only [Fin.val_succ, Fin.val_castSucc] at heq; omega)
                subst hul
                by_cases h1 : l₀ = u.castSucc
                · have hne : u.castSucc ≠ u.succ := by
                    intro h; have := congrArg Fin.val h; simp at this
                  simp [h1, barMergeFin, hne]
                · by_cases h2 : l₀ = u.succ
                  · have hne : u.succ ≠ u.castSucc := by
                      intro h; have := congrArg Fin.val h; simp at this
                    have hnot : ¬ ((u.succ : ℕ) ≤ (u : ℕ)) := by simp
                    simp [h2, barMergeFin, hnot, hne]
                  · have hne : barMergeFin p u l₀ ≠ u := by
                      intro h
                      have h' := congrArg Fin.val h
                      have h1' : (l₀ : ℕ) ≠ (u : ℕ) := fun h0 => h1 (Fin.ext h0)
                      have h2' : (l₀ : ℕ) ≠ (u : ℕ) + 1 := fun h0 => h2 (Fin.ext h0)
                      simp only [barMergeFin] at h'
                      split_ifs at h' <;> simp only [Fin.val_mk] at h' <;> omega
                    simp [h1, h2, hne, Ne.symm h1, Ne.symm h2]
              · simp only [hle, ↓reduceIte, heq]
                have hiff : barMergeFin p u l₀ = l ↔ l₀ = l.castSucc := by
                  simp only [barMergeFin, Fin.ext_iff, Fin.val_castSucc]
                  simp only [Fin.val_succ, Fin.val_castSucc] at hle heq
                  split_ifs <;> simp only [Fin.val_mk] <;> omega
                simp [hiff, eq_comm]
          · simp [hs]
  -- Step 2: Closed-form formula for `barBottomDiff v p (ω, c)`.
  have hdiff_fst : ∀ (p : ℕ) (ω : V) (c : (Fin (p + 1) × σ) →₀ B),
      (barBottomDiff B v p (ω, c)).1 =
        (if Even (p + 1) then ω else 0) +
          ((-1 : ℤ) ^ (p + 1)) • c.sum (fun ls b => if ls.1 =
            Fin.last p then b • v ls.2 else 0) := by
    intro p ω c
    simp only [barBottomDiff, LinearMap.sum_apply, LinearMap.smul_apply, Prod.fst_sum,
      Prod.smul_fst, hface_fst, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hsum_fin (p + 1)]
    congr 1
    · split_ifs <;> simp
    · rw [Finset.sum_eq_single (Fin.last (p + 1))]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdiff_snd : ∀ (p : ℕ) (ω : V) (c : (Fin (p + 1) × σ) →₀ B) (l : Fin p) (s : σ),
      (barBottomDiff B v p (ω, c)).2 (l, s) =
        (if Even ((l : ℕ) + 1) then c (l.succ, s) else 0) +
        (if Even (p - (l : ℕ)) then ((-1 : ℤ) ^ ((l : ℕ) + 1)) • c (l.castSucc, s) else 0) := by
    intro p ω c l s
    simp only [barBottomDiff, LinearMap.sum_apply, LinearMap.smul_apply, Prod.snd_sum,
      Prod.smul_snd, Finsupp.finsetSum_apply, Finsupp.smul_apply, hface_snd]
    have hsplit : ∀ i : Fin (p + 2),
        ((-1 : ℤ) ^ (i : ℕ)) •
          (if (i : ℕ) ≤ (l : ℕ) then c (l.succ, s)
           else if (i : ℕ) = (l : ℕ) + 1 then c (l.castSucc, s) + c (l.succ, s)
           else c (l.castSucc, s)) =
        (if (i : ℕ) ≤ (l : ℕ) + 1 then ((-1 : ℤ) ^ (i : ℕ)) • c (l.succ, s) else 0) +
        (if (l : ℕ) + 1 ≤ (i : ℕ) then ((-1 : ℤ) ^ (i : ℕ)) • c (l.castSucc, s) else 0) := by
      intro i
      by_cases h1 : (i : ℕ) ≤ (l : ℕ)
      · have h2 : (i : ℕ) ≤ (l : ℕ) + 1 := by omega
        have h3 : ¬ (l : ℕ) + 1 ≤ (i : ℕ) := by omega
        simp [h1, h2, h3]
      · by_cases h2 : (i : ℕ) = (l : ℕ) + 1
        · simp [h2, smul_add, add_comm]
        · have h3 : ¬ (i : ℕ) ≤ (l : ℕ) + 1 := by omega
          have h4 : (l : ℕ) + 1 ≤ (i : ℕ) := by omega
          simp [h1, h2, h3, h4]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · have hA : ∑ i : Fin (p + 2),
          (if (i : ℕ) ≤ (l : ℕ) + 1 then ((-1 : ℤ) ^ (i : ℕ)) • c (l.succ, s) else 0) =
          (∑ j ∈ Finset.Icc 0 ((l : ℕ) + 1), (-1 : ℤ) ^ j) • c (l.succ, s) := by
        rw [Finset.sum_smul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => (i : ℕ))
          (fun i hi => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := (Finset.mem_Icc.mp hm).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hm).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hA, hsum_alt 0 ((l : ℕ) + 1) (Nat.zero_le _), Nat.sub_zero, pow_zero]
      split_ifs <;> simp
    · have hB : ∑ i : Fin (p + 2),
          (if (l : ℕ) + 1 ≤ (i : ℕ) then ((-1 : ℤ) ^ (i : ℕ)) • c (l.castSucc, s) else 0) =
          (∑ j ∈ Finset.Icc ((l : ℕ) + 1) (p + 1), (-1 : ℤ) ^ j) • c (l.castSucc, s) := by
        rw [Finset.sum_smul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => (i : ℕ))
          (fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, by omega⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := (Finset.mem_Icc.mp hm).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hm).1⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hB, hsum_alt ((l : ℕ) + 1) (p + 1) (by omega), Nat.add_sub_add_right]
      split_ifs <;> simp
  have hsum_slice : ∀ {m : ℕ} (j : Fin m) (f : (Fin m × σ) →₀ B),
      f.sum (fun ls b => if ls.1 = j then b • v ls.2 else 0) =
      (f.comapDomain (fun s => (j, s))
        (Function.Injective.injOn fun _ _ h => (Prod.mk.inj h).2)).sum
        (fun s b => b • v s) := by
    intro m j f
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun ls _ => ls.2)
      (fun ls hls => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hls
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply, ← h2]
        exact Finsupp.mem_support_iff.mp h1)
      (fun a ha b hb hab => Prod.ext
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
      (fun s hs => by
        refine ⟨(j, s), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
        simpa [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] using hs)
      (fun ls hls => by
        rw [Finsupp.comapDomain_apply, ← (Finset.mem_filter.mp hls).2])
  -- Step 3: Exactness for every `p`.
  intro p x
  rcases x with ⟨ω, c⟩
  constructor
  · intro hx
    have hfst : (barBottomDiff B v p (ω, c)).1 = 0 := congrArg Prod.fst hx
    have hsnd : ∀ (l : Fin p) (s : σ), (barBottomDiff B v p (ω, c)).2 (l, s) = 0 :=
      fun l s => congrArg (fun z => z.2 (l, s)) hx
    rw [hdiff_fst] at hfst
    by_cases hp : Even p
    · have hnp1 : ¬ Even (p + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hp
      have hp2 : Even (p + 2) := by
        rw [show p + 2 = (p + 1) + 1 from rfl, Nat.even_add_one]; exact hnp1
      simp only [hnp1, ↓reduceIte, zero_add] at hfst
      have hlast : ∀ s : σ, c (Fin.last p, s) = 0 := by
        let cl : σ →₀ B := c.comapDomain (fun s => (Fin.last p, s))
          (Function.Injective.injOn fun _ _ h => (Prod.mk.inj h).2)
        have hsum_cl : cl.sum (fun s b => b • v s) = 0 := by
          rw [← hsum_slice (Fin.last p) c]
          have hpow : ((-1 : ℤ) ^ (p + 1)) = -1 := by
            rw [pow_succ, hp.neg_one_pow, one_mul]
          rw [hpow, neg_one_smul, neg_eq_zero] at hfst
          exact hfst
        have hcl0 : cl = 0 := hv cl hsum_cl
        intro s
        exact congrArg (fun f : σ →₀ B => f s) hcl0
      have heven : ∀ (j : Fin (p + 1)) (s : σ), Even (j : ℕ) → c (j, s) = 0 := by
        intro j s
        refine Fin.lastCases (fun _ => hlast s) (fun l hj => ?_) j
        have hl : Even (l : ℕ) := by simpa using hj
        have hnl1 : ¬ Even ((l : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hl
        have hpl : Even (p - (l : ℕ)) := by
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b, hb⟩ := hl
          refine ⟨a - b, by omega⟩
        have h := hsnd l s
        rw [hdiff_snd] at h
        simp only [hnl1, ↓reduceIte, zero_add, hpl] at h
        have hpow : ((-1 : ℤ) ^ ((l : ℕ) + 1)) = -1 := by
          rw [pow_succ, hl.neg_one_pow, one_mul]
        rw [hpow, neg_one_smul, neg_eq_zero] at h
        exact h
      let c' : (Fin (p + 2) × σ) →₀ B := c.mapDomain (Prod.map Fin.castSucc id)
      have hc'_cast : ∀ (j : Fin (p + 1)) (s : σ), c' (j.castSucc, s) = c (j, s) := by
        intro j s
        exact Finsupp.mapDomain_apply
          (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
            Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2) c (j, s)
      have hc'_last : ∀ s : σ, c' (Fin.last (p + 1), s) = 0 := by
        intro s
        refine Finsupp.mapDomain_of_notMem_range c (Fin.last (p + 1), s) ?_
        rintro ⟨⟨j, s'⟩, h⟩
        exact Fin.castSucc_ne_last j (Prod.mk.inj h).1
      refine ⟨(ω, c'), Prod.ext ?_ ?_⟩
      · rw [hdiff_fst]
        simp only [hp2, ↓reduceIte]
        have hsum0 :
            c'.sum (fun ls b => if ls.1 = Fin.last (p + 1) then b • v ls.2 else 0) = 0 := by
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun ls hls => ?_
          rcases ls with ⟨l₀, s₀⟩
          dsimp only
          split_ifs with h1
          · exfalso
            rw [Finsupp.mem_support_iff, h1] at hls
            exact hls (hc'_last s₀)
          · rfl
        rw [hsum0, smul_zero, add_zero]
      · ext ⟨j, s⟩
        rw [hdiff_snd]
        by_cases hj : Even (j : ℕ)
        · have hnj1 : ¬ Even ((j : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hj
          have hnpj : ¬ Even ((p + 1) - (j : ℕ)) := by
            obtain ⟨a, ha⟩ := hp
            obtain ⟨b, hb⟩ := hj
            intro ⟨m, hm⟩; omega
          simp only [hnj1, ↓reduceIte, hnpj, add_zero]
          exact (heven j s hj).symm
        · have hj1 : Even ((j : ℕ) + 1) := by rw [Nat.even_add_one]; exact hj
          have hpj : Even ((p + 1) - (j : ℕ)) := by
            obtain ⟨a, ha⟩ := hp
            have hodd : Odd (j : ℕ) := Nat.not_even_iff_odd.mp hj
            obtain ⟨b, hb⟩ := hodd
            refine ⟨a - b, by omega⟩
          have hc'_succ : c' (j.succ, s) = 0 := by
            by_cases hjl : j.succ = Fin.last (p + 1)
            · rw [hjl]; exact hc'_last s
            · have hlt : (j.succ : ℕ) < p + 1 := by
                have := j.succ.2
                have hne : (j.succ : ℕ) ≠ p + 1 := fun h => hjl (Fin.ext h)
                omega
              let j' : Fin (p + 1) := ⟨(j.succ : ℕ), hlt⟩
              have hj'_cast : j'.castSucc = j.succ := Fin.ext rfl
              rw [← hj'_cast, hc'_cast]
              exact heven j' s (by simpa [j'] using hj1)
          simp only [hj1, ↓reduceIte, hc'_succ, zero_add, hpj, hj1.neg_one_pow, one_smul, hc'_cast]
    · have hp1 : Even (p + 1) := by rw [Nat.even_add_one]; exact hp
      have hnp2 : ¬ Even (p + 2) := by
        rw [show p + 2 = (p + 1) + 1 from rfl, Nat.even_add_one]; exact not_not.mpr hp1
      have hω : ω = - c.sum (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) := by
        simp only [hp1, ↓reduceIte, hp1.neg_one_pow, one_smul] at hfst
        exact eq_neg_of_add_eq_zero_left hfst
      have hodd_rel : ∀ (l : Fin p) (s : σ), Odd (l : ℕ) → c (l.succ, s) = - c (l.castSucc, s) := by
        intro l s hl
        have hl1 : Even ((l : ℕ) + 1) := by
          rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr hl
        have hpl : Even (p - (l : ℕ)) := by
          have hop : Odd p := Nat.not_even_iff_odd.mp hp
          obtain ⟨a, ha⟩ := hop
          obtain ⟨b, hb⟩ := hl
          refine ⟨a - b, by omega⟩
        have h := hsnd l s
        rw [hdiff_snd] at h
        simp only [hl1, ↓reduceIte, hpl, hl1.neg_one_pow, one_smul] at h
        exact eq_neg_of_add_eq_zero_left h
      let c' : (Fin (p + 2) × σ) →₀ B :=
        c.sum fun ls b =>
          if ls.1 = 0 then Finsupp.single (0, ls.2) (-b)
          else if Odd (ls.1 : ℕ) then Finsupp.single (ls.1.succ, ls.2) b
          else 0
      have hc'_apply : ∀ (m : Fin (p + 2)) (s : σ),
          c' (m, s) =
            if m = 0 then - c (0, s)
            else if h : m ≠ 0 ∧ Even (m : ℕ) then c (⟨(m : ℕ) - 1, by
              have hm0 : (m : ℕ) ≠ 0 := fun h0 => h.1 (Fin.ext h0)
              omega⟩, s)
            else 0 := by
        intro m s
        simp only [c', Finsupp.sum, Finsupp.finsetSum_apply]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single ((0 : Fin (p + 1)), s)]
          · simp
          · rintro ⟨l, s'⟩ _ hne
            split_ifs with h1 h2
            · subst h1
              have hs' : s' ≠ s := fun hs => hne (Prod.ext rfl hs)
              simp [hs']
            · simp [Fin.succ_ne_zero]
            · simp
          · intro hmem
            have hc0 : c (0, s) = 0 := Finsupp.notMem_support_iff.mp hmem
            simp [hc0]
        · have hm0' : (m : ℕ) ≠ 0 := fun h0 => hm0 (Fin.ext h0)
          simp only [hm0, ↓reduceIte]
          by_cases hmev : Even (m : ℕ)
          · rw [dif_pos ⟨hm0, hmev⟩]
            let j : Fin (p + 1) := ⟨(m : ℕ) - 1, by omega⟩
            have hj_succ : j.succ = m := Fin.ext (by simp [j]; omega)
            have hj_odd : Odd (j : ℕ) := by
              obtain ⟨a, ha⟩ := hmev
              refine ⟨a - 1, by simp [j]; omega⟩
            have hj_ne0 : j ≠ 0 := by
              intro h0
              rw [h0] at hj_odd
              exact Nat.not_odd_zero hj_odd
            rw [Finset.sum_eq_single (j, s)]
            · simp [hj_ne0, hj_odd, hj_succ, j]
            · rintro ⟨l, s'⟩ _ hne
              split_ifs with h1 h2
              · simp [Ne.symm hm0]
              · have : (l.succ, s') ≠ (m, s) := by
                  intro h
                  have h1' := (Prod.mk.inj h).1
                  have h2' := (Prod.mk.inj h).2
                  rw [← hj_succ] at h1'
                  exact hne (Prod.ext (Fin.succ_injective _ h1') h2')
                simp [this]
              · simp
            · intro hmem
              have hcj : c (j, s) = 0 := Finsupp.notMem_support_iff.mp hmem
              simp [j, hcj]
          · rw [dif_neg (fun h => hmev h.2)]
            refine Finset.sum_eq_zero fun ⟨l, s'⟩ _ => ?_
            split_ifs with h1 h2
            · simp [Ne.symm hm0]
            · have : l.succ ≠ m := by
                intro h
                rw [← h] at hmev
                have : Even ((l : ℕ) + 1) := by
                  rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr h2
                exact hmev (by simpa using this)
              simp [this]
            · simp
      refine ⟨(0, c'), Prod.ext ?_ ?_⟩
      · rw [hdiff_fst]
        simp only [hnp2, ↓reduceIte, zero_add]
        have hpow : ((-1 : ℤ) ^ (p + 2)) = -1 := by
          rw [show p + 2 = (p + 1) + 1 from rfl, pow_succ, hp1.neg_one_pow, one_mul]
        rw [hpow, neg_one_smul, hω]
        congr 1
        have hfl_ne0 : (Fin.last (p + 1) : Fin (p + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hfl_ev : Even ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) := by simpa using hp1
        have hsum_eq :
            c'.sum (fun ls b => if ls.1 = Fin.last (p + 1) then b • v ls.2 else 0) =
            c.sum (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) := by
          rw [hsum_slice (Fin.last (p + 1)) c', hsum_slice (Fin.last p) c]
          congr 1
          ext s
          rw [Finsupp.comapDomain_apply, Finsupp.comapDomain_apply, hc'_apply (Fin.last (p + 1)) s,
            if_neg hfl_ne0, dif_pos ⟨hfl_ne0, hfl_ev⟩]
          have hfin : (⟨((Fin.last (p + 1) : Fin (p + 2)) : ℕ) - 1, by simp⟩ : Fin (p + 1)) =
              Fin.last p := Fin.ext (by simp)
          rw [hfin]
        exact hsum_eq
      · ext ⟨j, s⟩
        rw [hdiff_snd]
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : ¬ Even ((0 : ℕ) + 1) := by decide
          have h2 : Even ((p + 1) - 0) := by simpa using hp1
          simp only [Fin.val_zero, h1, ↓reduceIte, zero_add, h2, pow_one, neg_one_smul,
            Fin.castSucc_zero, hc'_apply 0 s, neg_neg]
        · by_cases hjev : Even (j : ℕ)
          · have hnj1 : ¬ Even ((j : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hjev
            have hp1j : Even ((p + 1) - (j : ℕ)) := by
              obtain ⟨a, ha⟩ := hp1
              obtain ⟨b, hb⟩ := hjev
              refine ⟨a - b, by omega⟩
            have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h0 => hj0 (Fin.ext h0))
            let l : Fin p := ⟨(j : ℕ) - 1, by omega⟩
            have hl_succ : l.succ = j := Fin.ext (by simp [l]; omega)
            have hl_odd : Odd (l : ℕ) := by
              obtain ⟨b, hb⟩ := hjev
              refine ⟨b - 1, by simp [l]; omega⟩
            have hcast_ne0 : j.castSucc ≠ 0 := by
              intro h; exact hj0 (Fin.castSucc_injective _ (by simpa using h))
            have hcast_ev : Even (j.castSucc : ℕ) := by simpa using hjev
            simp only [hnj1, ↓reduceIte, zero_add, hp1j]
            have hpow : ((-1 : ℤ) ^ ((j : ℕ) + 1)) = -1 := by
              rw [pow_succ, hjev.neg_one_pow, one_mul]
            rw [hpow, neg_one_smul, hc'_apply j.castSucc s, if_neg hcast_ne0,
              dif_pos ⟨hcast_ne0, hcast_ev⟩]
            have hfin_eq : (⟨(j.castSucc : ℕ) - 1, by omega⟩ : Fin (p + 1)) = l.castSucc :=
              Fin.ext (by simp [l])
            rw [hfin_eq, ← hl_succ, hodd_rel l s hl_odd]
          · have hj1 : Even ((j : ℕ) + 1) := by rw [Nat.even_add_one]; exact hjev
            have hnp1j : ¬ Even ((p + 1) - (j : ℕ)) := by
              obtain ⟨a, ha⟩ := hp1
              have hodd : Odd (j : ℕ) := Nat.not_even_iff_odd.mp hjev
              obtain ⟨b, hb⟩ := hodd
              intro ⟨m, hm⟩; omega
            rw [if_pos hj1, if_neg hnp1j, add_zero, hc'_apply j.succ s,
              if_neg (Fin.succ_ne_zero j), dif_pos ⟨Fin.succ_ne_zero j, by simpa using hj1⟩]
            have hfin_eq : (⟨(j.succ : ℕ) - 1, by have := j.2; simp; omega⟩ : Fin (p + 1)) = j :=
              Fin.ext (by simp)
            rw [hfin_eq]
  · rintro ⟨⟨ω', c'⟩, h⟩
    rw [← h]
    refine Prod.ext ?_ ?_
    · rw [hdiff_fst, hdiff_fst]
      by_cases hp : Even p
      · have hnp1 : ¬ Even (p + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hp
        simp only [hnp1, ↓reduceIte, zero_add]
        have hc0 : ∀ s : σ, (barBottomDiff B v (p + 1) (ω', c')).2 (Fin.last p, s) = 0 := by
          intro s
          rw [hdiff_snd]
          have h1 : ¬ Even (((Fin.last p : Fin (p + 1)) : ℕ) + 1) := by simpa using hnp1
          have h2 : ¬ Even ((p + 1) - ((Fin.last p : Fin (p + 1)) : ℕ)) := by
            rw [Fin.val_last, Nat.add_sub_cancel_left]; decide
          rw [if_neg h1, if_neg h2, add_zero]
        have hsum0 : (barBottomDiff B v (p + 1) (ω', c')).2.sum
            (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) = 0 := by
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun ls hls => ?_
          rcases ls with ⟨l₀, s₀⟩
          dsimp only
          split_ifs with h1
          · exfalso; rw [Finsupp.mem_support_iff, h1] at hls; exact hls (hc0 s₀)
          · rfl
        rw [hsum0, smul_zero]; rfl
      · have hp1 : Even (p + 1) := by rw [Nat.even_add_one]; exact hp
        have hnp2 : ¬ Even (p + 2) := by
          rw [show p + 2 = (p + 1) + 1 from rfl, Nat.even_add_one]; exact not_not.mpr hp1
        simp only [hp1, ↓reduceIte, hnp2, zero_add, hp1.neg_one_pow, one_smul]
        have hpow : ((-1 : ℤ) ^ (p + 2)) = -1 := by
          rw [show p + 2 = (p + 1) + 1 from rfl, pow_succ, hp1.neg_one_pow, one_mul]
        rw [hpow, neg_one_smul]
        have hc_last : ∀ s : σ,
            (barBottomDiff B v (p + 1) (ω', c')).2 (Fin.last p, s) = c' (Fin.last (p + 1), s) := by
          intro s
          rw [hdiff_snd]
          have h1 : Even (((Fin.last p : Fin (p + 1)) : ℕ) + 1) := by simpa using hp1
          have h2 : ¬ Even ((p + 1) - ((Fin.last p : Fin (p + 1)) : ℕ)) := by
            simp only [Fin.val_last, Nat.add_sub_cancel_left]; decide
          simp only [h1, ↓reduceIte, h2, add_zero, Fin.succ_last]
        have hsum_eq :
            (barBottomDiff B v (p + 1) (ω', c')).2.sum
              (fun ls b => if ls.1 = Fin.last p then b • v ls.2 else 0) =
            c'.sum (fun ls b => if ls.1 = Fin.last (p + 1) then b • v ls.2 else 0) := by
          rw [hsum_slice (Fin.last p), hsum_slice (Fin.last (p + 1))]
          congr 1
          ext s
          simp only [Finsupp.comapDomain_apply, hc_last s]
        rw [hsum_eq, neg_add_cancel]; rfl
    · ext ⟨l, s⟩
      rw [hdiff_snd, hdiff_snd, hdiff_snd]
      change _ = (0 : B)
      by_cases hl : Even (l : ℕ)
      · have hnl1 : ¬ Even ((l : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hl
        simp only [hnl1, ↓reduceIte, zero_add]
        by_cases hpl : Even (p - (l : ℕ))
        · have hnp1l : ¬ Even ((p + 1) - (l : ℕ)) := by
            have : (p + 1) - (l : ℕ) = (p - (l : ℕ)) + 1 := by omega
            rw [this, Nat.even_add_one]; exact not_not.mpr hpl
          simp [hpl, hnl1, hnp1l]
        · simp [hpl]
      · have hl1 : Even ((l : ℕ) + 1) := by rw [Nat.even_add_one]; exact hl
        have hnl2 : ¬ Even ((l : ℕ) + 2) := by
          rw [show (l : ℕ) + 2 = ((l : ℕ) + 1) + 1 from rfl, Nat.even_add_one]
          exact not_not.mpr hl1
        simp only [hl1, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, hnl2, zero_add,
          Nat.add_sub_add_right]
        by_cases hpl : Even (p - (l : ℕ))
        · have hnp1l : ¬ Even ((p + 1) - (l : ℕ)) := by
            have : (p + 1) - (l : ℕ) = (p - (l : ℕ)) + 1 := by omega
            rw [this, Nat.even_add_one]; exact not_not.mpr hpl
          have hpow1 : ((-1 : ℤ) ^ ((l : ℕ) + 1)) = 1 := hl1.neg_one_pow
          have hpow2 : ((-1 : ℤ) ^ ((l : ℕ) + 2)) = -1 := by
            rw [show (l : ℕ) + 2 = ((l : ℕ) + 1) + 1 from rfl, pow_succ, hl1.neg_one_pow, one_mul]
          have hfin : l.succ.castSucc = l.castSucc.succ := Fin.ext (by simp)
          simp only [hpl, ↓reduceIte, hnp1l, add_zero, hpow1, one_smul, hpow2, neg_one_smul, hfin,
            neg_add_cancel]
        · simp [hpl]

end BarHelpers

/-! ### Part B4: Bar resolution of a flat `MvPolynomial σ k`-algebra and cotangent transfer -/

section BarResolution

variable {k : Type} [CommRing k]

/-- Underlying type of the `p`-th bar resolution term `B_p(M) = (Fin p × σ →₀ ℕ) →₀ M`. -/
abbrev barMod (σ M : Type) [AddCommGroup M] (p : ℕ) : Type := (Fin p × σ →₀ ℕ) →₀ M

noncomputable def barShiftDown {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) : Fin p × σ →₀ ℕ :=
  ν.comapDomain (Prod.map Fin.succ id)
    (Function.Injective.injOn fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)

noncomputable def barMerge {σ : Type} (p : ℕ) (u : Fin p) (ν : Fin (p + 1) × σ →₀ ℕ) :
    Fin p × σ →₀ ℕ :=
  ν.mapDomain (Prod.map (barMergeFin p u) id)

noncomputable def barDropLast {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) : Fin p × σ →₀ ℕ :=
  ν.comapDomain (Prod.map Fin.castSucc id)
    (Function.Injective.injOn fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)

noncomputable def barLastSlice {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) : σ →₀ ℕ :=
  ν.comapDomain (fun s => (Fin.last p, s))
    (Function.Injective.injOn fun _ _ h => (Prod.mk.inj h).2)

noncomputable def barAppendLast {σ : Type} (p : ℕ) (ν : Fin p × σ →₀ ℕ) (μ : σ →₀ ℕ) :
    Fin (p + 1) × σ →₀ ℕ :=
  ν.mapDomain (Prod.map Fin.castSucc id) + μ.mapDomain (fun s => (Fin.last p, s))

lemma barShiftDown_apply {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) (l : Fin p) (s : σ) :
    barShiftDown p ν (l, s) = ν (l.succ, s) := rfl

lemma barDropLast_apply {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) (l : Fin p) (s : σ) :
    barDropLast p ν (l, s) = ν (l.castSucc, s) := rfl

lemma barLastSlice_apply {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) (s : σ) :
    barLastSlice p ν s = ν (Fin.last p, s) := rfl

lemma barMerge_apply {σ : Type} (p : ℕ) (u : Fin p) (ν : Fin (p + 1) × σ →₀ ℕ) (l : Fin p)
    (s : σ) :
    barMerge p u ν (l, s) =
      if (l : ℕ) < (u : ℕ) then ν (l.castSucc, s)
      else if l = u then ν (u.castSucc, s) + ν (u.succ, s)
      else ν (l.succ, s) := by
  classical
  induction ν using Finsupp.induction_linear with
  | zero => simp [barMerge]
  | add ν₁ ν₂ h₁ h₂ =>
    simp only [barMerge, Finsupp.mapDomain_add, Finsupp.add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
    split_ifs <;> omega
  | single ls n =>
    rcases ls with ⟨l₀, s₀⟩
    simp only [barMerge, Finsupp.mapDomain_single, Finsupp.single_apply, Prod.map_apply, id_eq,
      Prod.mk.injEq]
    by_cases hs : s₀ = s
    · subst hs
      simp only [and_true]
      by_cases hlt : (l : ℕ) < (u : ℕ)
      · simp only [hlt, ↓reduceIte]
        have hiff : barMergeFin p u l₀ = l ↔ l₀ = l.castSucc := by
          simp only [barMergeFin, Fin.ext_iff, Fin.val_castSucc]
          split_ifs <;> simp only [Fin.val_mk] <;> omega
        simp [hiff]
      · by_cases hlu : l = u
        · subst hlu
          simp only [hlt, ↓reduceIte]
          by_cases h1 : l₀ = l.castSucc
          · have hne : l.castSucc ≠ l.succ := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [h1, barMergeFin, hne]
          · by_cases h2 : l₀ = l.succ
            · have hne : l.succ ≠ l.castSucc := by
                intro h; have := congrArg Fin.val h; simp at this
              have hnot : ¬ ((l.succ : ℕ) ≤ (l : ℕ)) := by simp
              simp [h2, barMergeFin, hnot, hne]
            · have hne : barMergeFin p l l₀ ≠ l := by
                intro h
                have h' := congrArg Fin.val h
                have h1' : (l₀ : ℕ) ≠ (l : ℕ) := fun h0 => h1 (Fin.ext h0)
                have h2' : (l₀ : ℕ) ≠ (l : ℕ) + 1 := fun h0 => h2 (Fin.ext h0)
                simp only [barMergeFin] at h'
                split_ifs at h' <;> simp only [Fin.val_mk] at h' <;> omega
              simp [h1, h2, hne]
        · simp only [hlt, ↓reduceIte, hlu]
          have hiff : barMergeFin p u l₀ = l ↔ l₀ = l.succ := by
            simp only [barMergeFin, Fin.ext_iff, Fin.val_succ]
            have hne : (l : ℕ) ≠ (u : ℕ) := fun h => hlu (Fin.ext h)
            split_ifs <;> simp only [Fin.val_mk] <;> omega
          simp [hiff]
    · simp [hs]

lemma barAppendLast_castSucc {σ : Type} (p : ℕ) (ν : Fin p × σ →₀ ℕ) (μ : σ →₀ ℕ)
    (l : Fin p) (s : σ) :
    barAppendLast p ν μ (l.castSucc, s) = ν (l, s) := by
  simp only [barAppendLast, Finsupp.add_apply]
  have h1 : ν.mapDomain (Prod.map Fin.castSucc id) (l.castSucc, s) = ν (l, s) :=
    Finsupp.mapDomain_apply (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2) ν (l, s)
  have h2 : μ.mapDomain (fun s' => (Fin.last p, s')) (l.castSucc, s) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range μ _ ?_
    rintro ⟨s', h⟩
    exact Fin.castSucc_ne_last l (Prod.mk.inj h).1.symm
  rw [h1, h2, add_zero]

lemma barAppendLast_last {σ : Type} (p : ℕ) (ν : Fin p × σ →₀ ℕ) (μ : σ →₀ ℕ) (s : σ) :
    barAppendLast p ν μ (Fin.last p, s) = μ s := by
  simp only [barAppendLast, Finsupp.add_apply]
  have h1 : ν.mapDomain (Prod.map Fin.castSucc id) (Fin.last p, s) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range ν _ ?_
    rintro ⟨⟨l, s'⟩, h⟩
    exact Fin.castSucc_ne_last l (Prod.mk.inj h).1
  have h2 : μ.mapDomain (fun s' => (Fin.last p, s')) (Fin.last p, s) = μ s :=
    Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2) μ s
  rw [h1, h2, zero_add]

lemma barDropLast_appendLast {σ : Type} (p : ℕ) (ν : Fin p × σ →₀ ℕ) (μ : σ →₀ ℕ) :
    barDropLast p (barAppendLast p ν μ) = ν := by
  ext ⟨l, s⟩; exact barAppendLast_castSucc p ν μ l s

lemma barLastSlice_appendLast {σ : Type} (p : ℕ) (ν : Fin p × σ →₀ ℕ) (μ : σ →₀ ℕ) :
    barLastSlice p (barAppendLast p ν μ) = μ := by
  ext s; exact barAppendLast_last p ν μ s

lemma barShiftDown_appendLast {σ : Type} (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) (μ : σ →₀ ℕ) :
    barShiftDown (p + 1) (barAppendLast (p + 1) ν μ) = barAppendLast p (barShiftDown p ν) μ := by
  ext ⟨l, s⟩
  rw [barShiftDown_apply]
  refine Fin.lastCases ?_ ?_ l
  · rw [Fin.succ_last, barAppendLast_last, barAppendLast_last]
  · intro l'
    rw [← Fin.castSucc_succ, barAppendLast_castSucc, barAppendLast_castSucc, barShiftDown_apply]

lemma barMerge_appendLast_castSucc {σ : Type} (p : ℕ) (u : Fin p)
    (ν : Fin (p + 1) × σ →₀ ℕ) (μ : σ →₀ ℕ) :
    barMerge (p + 1) u.castSucc (barAppendLast (p + 1) ν μ) =
      barAppendLast p (barMerge p u ν) μ := by
  ext ⟨l, s⟩
  rw [barMerge_apply]
  refine Fin.lastCases ?_ ?_ l
  · have h1 : ¬ ((Fin.last p : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by simp
    have h2 : (Fin.last p : Fin (p + 1)) ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
    simp only [h1, ↓reduceIte, h2, Fin.succ_last, barAppendLast_last]
  · intro l'
    conv_rhs => rw [barAppendLast_castSucc, barMerge_apply]
    have hlt_iff : ((l'.castSucc : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) ↔ (l' : ℕ) < (u : ℕ) := by
      simp
    have heq_iff : l'.castSucc = u.castSucc ↔ l' = u := Fin.castSucc_inj
    simp only [hlt_iff, heq_iff]
    by_cases hlt : (l' : ℕ) < (u : ℕ)
    · rw [if_pos hlt, if_pos hlt, barAppendLast_castSucc]
    · by_cases hlu : l' = u
      · subst hlu
        rw [if_neg hlt, if_neg hlt, if_pos rfl, if_pos rfl, barAppendLast_castSucc,
          ← Fin.castSucc_succ, barAppendLast_castSucc]
      · rw [if_neg hlt, if_neg hlt, if_neg hlu, if_neg hlu, ← Fin.castSucc_succ,
          barAppendLast_castSucc]

lemma barMerge_appendLast_last {σ : Type} (p : ℕ)
    (ν : Fin (p + 1) × σ →₀ ℕ) (μ : σ →₀ ℕ) :
    barMerge (p + 1) (Fin.last p) (barAppendLast (p + 1) ν μ) =
      barAppendLast p (barDropLast p ν) (barLastSlice p ν + μ) := by
  ext ⟨l, s⟩
  rw [barMerge_apply]
  refine Fin.lastCases ?_ ?_ l
  · simp only [lt_irrefl, ↓reduceIte, Fin.succ_last, barAppendLast_castSucc, barAppendLast_last,
      Finsupp.add_apply, barLastSlice_apply]
  · intro l'
    have hlt : ((l'.castSucc : Fin (p + 1)) : ℕ) < ((Fin.last p : Fin (p + 1)) : ℕ) := by simp
    simp only [hlt, ↓reduceIte, barAppendLast_castSucc, barDropLast_apply]

open Classical in
/-- The `i`-th bar face map `barMod σ M (p + 1) →ₗ[MvPolynomial σ k] barMod σ M p`. -/
noncomputable def barFace (σ M : Type) [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (p : ℕ) (i : Fin (p + 2)) : barMod σ M (p + 1) →ₗ[MvPolynomial σ k] barMod σ M p :=
  Fin.cases
    (Finsupp.lsum (MvPolynomial σ k) fun ν : Fin (p + 1) × σ →₀ ℕ =>
      if ∀ s : σ, ν (0, s) = 0 then Finsupp.lsingle (barShiftDown p ν) else 0)
    (fun j =>
      Fin.lastCases
        (Finsupp.lsum (MvPolynomial σ k) fun ν : Fin (p + 1) × σ →₀ ℕ =>
          (Finsupp.lsingle (barDropLast p ν)).comp
            (LinearMap.lsmul (MvPolynomial σ k) M (MvPolynomial.monomial (barLastSlice p ν)
              (1 : k))))
        (fun u : Fin p => Finsupp.lmapDomain M (MvPolynomial σ k) (barMerge p u))
        j)
    i

open Classical in
@[simp]
lemma barFace_zero_single {σ M : Type} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) (m : M) :
    barFace (k := k) σ M p 0 (Finsupp.single ν m) =
      if ∀ s : σ, ν (0, s) = 0 then Finsupp.single (barShiftDown p ν) m else 0 := by
  simp only [barFace, Fin.cases_zero, Finsupp.lsum_single]
  split_ifs <;> simp

@[simp]
lemma barFace_last_single {σ M : Type} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (p : ℕ) (ν : Fin (p + 1) × σ →₀ ℕ) (m : M) :
    barFace (k := k) σ M p (Fin.last (p + 1)) (Finsupp.single ν m) =
      Finsupp.single (barDropLast p ν) (MvPolynomial.monomial (barLastSlice p ν) (1 : k) • m) := by
  rw [← Fin.succ_last, barFace, Fin.cases_succ, Fin.lastCases_last]
  simp

@[simp]
lemma barFace_mid_single {σ M : Type} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (p : ℕ) (u : Fin p) (ν : Fin (p + 1) × σ →₀ ℕ) (m : M) :
    barFace (k := k) σ M p u.castSucc.succ (Finsupp.single ν m) =
      Finsupp.single (barMerge p u ν) m := by
  simp [barFace]

/-- Functoriality of `barMod σ (-) p` on `MvPolynomial σ k`-linear maps. -/
noncomputable def barMap {σ M₁ M₂ : Type} [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    (p : ℕ) (φ : M₁ →ₗ[MvPolynomial σ k] M₂) :
    barMod σ M₁ p →ₗ[MvPolynomial σ k] barMod σ M₂ p :=
  Finsupp.mapRange.linearMap φ

lemma barMap_single {σ M₁ M₂ : Type} [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    (p : ℕ) (φ : M₁ →ₗ[MvPolynomial σ k] M₂) (ν : Fin p × σ →₀ ℕ) (m : M₁) :
    barMap p φ (Finsupp.single ν m) = Finsupp.single ν (φ m) :=
  Finsupp.mapRange_single (hf := map_zero φ)

lemma barMap_comp {σ M₁ M₂ M₃ : Type}
    [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    [AddCommGroup M₃] [Module (MvPolynomial σ k) M₃]
    (p : ℕ) (ψ : M₂ →ₗ[MvPolynomial σ k] M₃) (φ : M₁ →ₗ[MvPolynomial σ k] M₂) :
    barMap (k := k) p (ψ.comp φ) = (barMap p ψ).comp (barMap p φ) := by
  ext ν m; simp [barMap]

lemma barMap_comp_barFace {σ M₁ M₂ : Type} [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    (φ : M₁ →ₗ[MvPolynomial σ k] M₂) (p : ℕ) (i : Fin (p + 2)) :
    (barMap p φ).comp (barFace (k := k) σ M₁ p i) =
    (barFace (k := k) σ M₂ p i).comp (barMap (p + 1) φ) := by
  classical
  refine Finsupp.lhom_ext' fun ν => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, barMap_single]
  refine Fin.cases ?_ ?_ i
  · simp only [barFace_zero_single]
    split_ifs
    · exact barMap_single p φ _ m
    · exact map_zero _
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, barFace_last_single, barFace_last_single, barMap_single, map_smul]
    · intro u
      rw [barFace_mid_single, barFace_mid_single, barMap_single]

/-- Simplicial face identities for `barFace`. -/
lemma barFace_comp_barFace {σ M : Type} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (p : ℕ) (i j : Fin (p + 2)) (hij : i ≤ j) (x : barMod σ M (p + 2)) :
    barFace (k := k) σ M p i (barFace (k := k) σ M (p + 1) j.succ x) =
    barFace (k := k) σ M p j (barFace (k := k) σ M (p + 1) i.castSucc x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single ν m =>
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro _
        rw [Fin.castSucc_zero, show (0 : Fin (p + 2)).succ = (0 : Fin (p + 1)).castSucc.succ by rfl,
          barFace_mid_single, barFace_zero_single, barFace_zero_single]
        have hcond : (∀ s : σ, barMerge (p + 1) 0 ν (0, s) = 0) ↔
            ((∀ s : σ, ν (0, s) = 0) ∧ ∀ s : σ, barShiftDown (p + 1) ν (0, s) = 0) := by
          simp only [barMerge_apply, lt_irrefl, ↓reduceIte, barShiftDown_apply, Nat.add_eq_zero_iff,
            Fin.castSucc_zero, Fin.succ_zero_eq_one]
          exact ⟨fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩,
            fun ⟨h1, h2⟩ s => ⟨h1 s, h2 s⟩⟩
        by_cases h0 : ∀ s : σ, ν (0, s) = 0
        · rw [if_pos h0, barFace_zero_single]
          by_cases h1 : ∀ s : σ, barShiftDown (p + 1) ν (0, s) = 0
          · have hm : ∀ s : σ, barMerge (p + 1) 0 ν (0, s) = 0 := hcond.mpr ⟨h0, h1⟩
            rw [if_pos hm, if_pos h1]
            congr 1
            ext ⟨l, s⟩
            rw [barShiftDown_apply, barShiftDown_apply, barShiftDown_apply, barMerge_apply]
            have hlt : ¬ ((l.succ : Fin (p + 1)) : ℕ) < ((0 : Fin (p + 1)) : ℕ) := by simp
            simp [hlt, Fin.succ_ne_zero]
          · have hnm : ¬ ∀ s : σ, barMerge (p + 1) 0 ν (0, s) = 0 := fun hm => h1 (hcond.mp hm).2
            rw [if_neg hnm, if_neg h1]
        · have hnm : ¬ ∀ s : σ, barMerge (p + 1) 0 ν (0, s) = 0 := fun hm => h0 (hcond.mp hm).1
          rw [if_neg hnm, if_neg h0, map_zero]
      · intro j' _
        rw [Fin.castSucc_zero, barFace_zero_single]
        refine Fin.lastCases ?_ ?_ j'
        · rw [Fin.succ_last, Fin.succ_last, barFace_last_single, barFace_zero_single]
          have hcond : (∀ s : σ, barDropLast (p + 1) ν (0, s) = 0) ↔ ∀ s : σ, ν (0, s) = 0 := by
            simp [barDropLast_apply]
          by_cases h0 : ∀ s : σ, ν (0, s) = 0
          · rw [if_pos (hcond.mpr h0), if_pos h0, barFace_last_single]
            have hdrop : barShiftDown p (barDropLast (p + 1) ν) =
                barDropLast p (barShiftDown (p + 1) ν) := by
              ext ⟨l, s⟩; rfl
            have hlast : barLastSlice (p + 1) ν = barLastSlice p (barShiftDown (p + 1) ν) := by
              ext s; rfl
            rw [hdrop, hlast]
          · rw [if_neg (mt hcond.mp h0), if_neg h0, map_zero]
        · intro u
          rw [show u.castSucc.succ.succ = u.succ.castSucc.succ by rfl,
            barFace_mid_single, barFace_zero_single]
          have hcond : (∀ s : σ, barMerge (p + 1) u.succ ν (0, s) = 0) ↔
              ∀ s : σ, ν (0, s) = 0 := by
            simp [barMerge_apply]
          by_cases h0 : ∀ s : σ, ν (0, s) = 0
          · rw [if_pos (hcond.mpr h0), if_pos h0, barFace_mid_single]
            congr 1
            ext ⟨l, s⟩
            rw [barShiftDown_apply, barMerge_apply, barMerge_apply, barShiftDown_apply]
            have hlt_iff : ((l.succ : Fin (p + 1)) : ℕ) < (u.succ : ℕ) ↔ (l : ℕ) < (u : ℕ) := by
              simp
            have heq_iff : l.succ = u.succ ↔ l = u := Fin.succ_inj
            simp only [hlt_iff, heq_iff, barShiftDown_apply, ← Fin.castSucc_succ]
          · rw [if_neg (mt hcond.mp h0), if_neg h0, map_zero]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h; exact absurd h (Fin.not_le.mpr (Fin.succ_pos i'))
      · intro j' hij'
        have hij'' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij'
        revert hij''
        refine Fin.lastCases ?_ ?_ j'
        · refine Fin.lastCases ?_ ?_ i'
          · intro _
            have hcas : (Fin.last p : Fin (p + 1)).succ.castSucc =
                (Fin.last p : Fin (p + 1)).castSucc.succ := rfl
            rw [hcas, Fin.succ_last, Fin.succ_last, barFace_last_single, barFace_last_single,
              barFace_mid_single, barFace_last_single]
            have hdrop : barDropLast p (barDropLast (p + 1) ν) =
                barDropLast p (barMerge (p + 1) (Fin.last p) ν) := by
              ext ⟨l, s⟩
              rw [barDropLast_apply, barDropLast_apply, barDropLast_apply, barMerge_apply]
              have hlt : ((l.castSucc : Fin (p + 1)) : ℕ) < (Fin.last p : ℕ) := by simp
              simp [hlt]
            have hlast : barLastSlice p (barMerge (p + 1) (Fin.last p) ν) =
                barLastSlice p (barDropLast (p + 1) ν) + barLastSlice (p + 1) ν := by
              ext s
              rw [barLastSlice_apply, barMerge_apply, Finsupp.add_apply, barLastSlice_apply,
                barDropLast_apply, barLastSlice_apply]
              simp [Fin.succ_last]
            rw [hdrop, hlast, smul_smul, MvPolynomial.monomial_mul, one_mul]
          · intro u _
            rw [Fin.succ_last, Fin.succ_last,
              show u.castSucc.succ.castSucc = u.castSucc.castSucc.succ by rfl,
              barFace_last_single, barFace_mid_single, barFace_mid_single, barFace_last_single]
            have hdrop : barMerge p u (barDropLast (p + 1) ν) =
                barDropLast p (barMerge (p + 1) u.castSucc ν) := by
              ext ⟨l, s⟩
              rw [barDropLast_apply, barMerge_apply, barMerge_apply]
              have hlt_iff : ((l.castSucc : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) ↔
                  (l : ℕ) < (u : ℕ) := by simp
              have heq_iff : l.castSucc = u.castSucc ↔ l = u := Fin.castSucc_inj
              simp only [hlt_iff, heq_iff, barDropLast_apply, ← Fin.castSucc_succ]
            have hlast : barLastSlice (p + 1) ν =
                barLastSlice p (barMerge (p + 1) u.castSucc ν) := by
              ext s
              rw [barLastSlice_apply, barLastSlice_apply, barMerge_apply]
              have h1 : ¬ ((Fin.last p : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by simp
              have h2 : (Fin.last p : Fin (p + 1)) ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
              simp [h1, h2, Fin.succ_last]
            rw [hdrop, hlast]
        · intro v
          refine Fin.lastCases ?_ ?_ i'
          · intro h
            exfalso
            have hle := Fin.le_iff_val_le_val.mp h
            simp only [Fin.val_last, Fin.val_castSucc] at hle
            omega
          · intro u huv
            have huv' : (u : ℕ) ≤ (v : ℕ) := by
              have := Fin.le_iff_val_le_val.mp huv
              simpa using this
            rw [show v.castSucc.succ.succ = v.succ.castSucc.succ by rfl,
              show u.castSucc.succ.castSucc = u.castSucc.castSucc.succ by rfl,
              barFace_mid_single, barFace_mid_single, barFace_mid_single, barFace_mid_single]
            congr 1
            ext ⟨l, s⟩
            simp only [barMerge_apply]
            have hlt : ∀ {n : ℕ} (a b : Fin n), (a : ℕ) < (b : ℕ) ↔ a < b := fun _ _ => Iff.rfl
            by_cases hlu : (l : ℕ) < (u : ℕ)
            · have hlv : (l : ℕ) < (v : ℕ) := lt_of_lt_of_le hlu huv'
              have h1 : ((l.castSucc : Fin (p + 1)) : ℕ) < (v.succ : ℕ) := by simp; omega
              have h2 : ((l.castSucc : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by simp; omega
              rw [if_pos hlu, if_pos h1, if_pos hlv, if_pos h2]
            · by_cases hequ : l = u
              · subst hequ
                by_cases heqv : l = v
                · subst heqv
                  have h1 : ((l.castSucc : Fin (p + 1)) : ℕ) < (l.succ : ℕ) := by simp
                  have h2 : ¬ ((l.succ : Fin (p + 1)) : ℕ) < (l.succ : ℕ) := lt_irrefl _
                  have h3 : ¬ ((l.castSucc : Fin (p + 1)) : ℕ) < (l.castSucc : ℕ) := lt_irrefl _
                  have h4 : ¬ ((l.succ : Fin (p + 1)) : ℕ) < (l.castSucc : ℕ) := by simp
                  have h5 : (l.succ : Fin (p + 1)) ≠ l.castSucc := by
                    intro h; have := congrArg Fin.val h; simp at this
                  rw [if_neg hlu, if_pos rfl, if_pos h1, if_neg h2, if_pos rfl,
                    if_neg hlu, if_pos rfl, if_neg h3, if_pos rfl, if_neg h4, if_neg h5,
                    ← Fin.castSucc_succ]
                  omega
                · have hlv : (l : ℕ) < (v : ℕ) :=
                    lt_of_le_of_ne huv' (fun h => heqv (Fin.ext h))
                  have h1 : ((l.castSucc : Fin (p + 1)) : ℕ) < (v.succ : ℕ) := by simp; omega
                  have h2 : ((l.succ : Fin (p + 1)) : ℕ) < (v.succ : ℕ) := by simp; omega
                  have h3 : ¬ ((l.castSucc : Fin (p + 1)) : ℕ) < (l.castSucc : ℕ) := lt_irrefl _
                  rw [if_neg hlu, if_pos rfl, if_pos h1, if_pos h2, if_pos hlv, if_neg h3,
                    if_pos rfl, ← Fin.castSucc_succ]
              · have hul : (u : ℕ) < (l : ℕ) :=
                  lt_of_le_of_ne (Nat.le_of_not_lt hlu) (fun h => hequ (Fin.ext h.symm))
                by_cases hlv : (l : ℕ) < (v : ℕ)
                · have h1 : ((l.succ : Fin (p + 1)) : ℕ) < (v.succ : ℕ) := by simp; omega
                  have h2 : ¬ ((l.castSucc : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by simp; omega
                  have h3 : (l.castSucc : Fin (p + 1)) ≠ u.castSucc := fun h =>
                    hequ (Fin.castSucc_injective _ h)
                  rw [if_neg hlu, if_neg hequ, if_pos h1, if_pos hlv, if_neg h2, if_neg h3,
                    ← Fin.castSucc_succ]
                · by_cases heqv : l = v
                  · subst heqv
                    have h1 : ¬ ((l.succ : Fin (p + 1)) : ℕ) < (l.succ : ℕ) := lt_irrefl _
                    have h2 : ¬ ((l.castSucc : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by
                      simp; omega
                    have h3 : (l.castSucc : Fin (p + 1)) ≠ u.castSucc := fun h =>
                      hequ (Fin.castSucc_injective _ h)
                    have h4 : ¬ ((l.succ : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by simp; omega
                    have h5 : (l.succ : Fin (p + 1)) ≠ u.castSucc := by
                      intro h; have := congrArg Fin.val h; simp at this; omega
                    rw [if_neg hlu, if_neg hequ, if_neg h1, if_pos rfl, if_neg hlv, if_pos rfl,
                      if_neg h2, if_neg h3, if_neg h4, if_neg h5, ← Fin.castSucc_succ]
                  · have hvl : (v : ℕ) < (l : ℕ) :=
                      lt_of_le_of_ne (Nat.le_of_not_lt hlv) (fun h => heqv (Fin.ext h.symm))
                    have h1 : ¬ ((l.succ : Fin (p + 1)) : ℕ) < (v.succ : ℕ) := by simp; omega
                    have h2 : (l.succ : Fin (p + 1)) ≠ v.succ := fun h =>
                      heqv (Fin.succ_injective _ h)
                    have h3 : ¬ ((l.succ : Fin (p + 1)) : ℕ) < (u.castSucc : ℕ) := by simp; omega
                    have h4 : (l.succ : Fin (p + 1)) ≠ u.castSucc := by
                      intro h; have := congrArg Fin.val h; simp at this; omega
                    rw [if_neg hlu, if_neg hequ, if_neg h1, if_neg h2, if_neg hlv, if_neg heqv,
                      if_neg h3, if_neg h4]

/-- Augmentation ideal `ker(constantCoeff) ⊆ MvPolynomial σ k`. -/
noncomputable def barAugIdeal (σ : Type) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := σ))

/-- Augmented `0`-th quotient `M / (barAugIdeal σ • ⊤)` of an `MvPolynomial σ k`-module `M`. -/
abbrev barAugMod (σ M : Type) [AddCommGroup M] [Module (MvPolynomial σ k) M] : Type :=
  M ⧸ (barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M))

noncomputable def barAug (σ M : Type) [AddCommGroup M] [Module (MvPolynomial σ k) M] :
    barMod σ M 0 →ₗ[MvPolynomial σ k] barAugMod (k := k) σ M :=
  (Submodule.mkQ _).comp (Finsupp.lapply (0 : Fin 0 × σ →₀ ℕ))

noncomputable def barAugMap {σ M₁ M₂ : Type} [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    (φ : M₁ →ₗ[MvPolynomial σ k] M₂) :
    barAugMod (k := k) σ M₁ →ₗ[MvPolynomial σ k] barAugMod (k := k) σ M₂ :=
  Submodule.mapQ _ _ φ (by
    intro m hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr x _
      change φ (r • x) ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M₂)
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      change φ (x + y) ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M₂)
      rw [map_add]
      exact Submodule.add_mem _ hx hy)

lemma barAugMap_comp_barAug {σ M₁ M₂ : Type} [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    (φ : M₁ →ₗ[MvPolynomial σ k] M₂) (x : barMod σ M₁ 0) :
    barAugMap (k := k) φ (barAug (k := k) σ M₁ x) = barAug (k := k) σ M₂ (barMap 0 φ x) := by
  rfl

lemma barAugMap_comp {σ M₁ M₂ M₃ : Type}
    [AddCommGroup M₁] [Module (MvPolynomial σ k) M₁]
    [AddCommGroup M₂] [Module (MvPolynomial σ k) M₂]
    [AddCommGroup M₃] [Module (MvPolynomial σ k) M₃]
    (ψ : M₂ →ₗ[MvPolynomial σ k] M₃) (φ : M₁ →ₗ[MvPolynomial σ k] M₂) :
    barAugMap (k := k) (ψ.comp φ) = (barAugMap ψ).comp (barAugMap φ) := by
  ext m; rfl

lemma barAug_comp_barFace_zero {σ M : Type} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (x : barMod σ M 1) :
    barAug (k := k) σ M (barFace (k := k) σ M 0 0 x) =
    barAug (k := k) σ M (barFace (k := k) σ M 0 1 x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single ν m =>
    have h1_last : (1 : Fin 2) = Fin.last 1 := rfl
    rw [barFace_zero_single, h1_last, barFace_last_single]
    have hdrop0 : barDropLast 0 ν = 0 := Subsingleton.elim _ _
    have hshift0 : barShiftDown 0 ν = 0 := Subsingleton.elim _ _
    rw [hdrop0, hshift0]
    by_cases h0 : ∀ s : σ, ν (0, s) = 0
    · rw [if_pos h0]
      have hlast0 : barLastSlice 0 ν = 0 := by
        ext s; exact h0 s
      rw [hlast0, MvPolynomial.monomial_zero', map_one, one_smul]
    · rw [if_neg h0, map_zero]
      symm
      change Submodule.Quotient.mk
        (Finsupp.single (0 : Fin 0 × σ →₀ ℕ)
          (MvPolynomial.monomial (barLastSlice 0 ν) (1 : k) • m) 0) = 0
      rw [Finsupp.single_eq_same, Submodule.Quotient.mk_eq_zero]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [barAugIdeal, RingHom.mem_ker, MvPolynomial.constantCoeff_monomial]
      have hne : barLastSlice 0 ν ≠ 0 := by
        intro hz
        apply h0
        intro s
        exact congrArg (fun f : σ →₀ ℕ => f s) hz
      simp [hne]

/-- Exactness of `iterFree` on the bar resolution of a finite free `MvPolynomial σ k`-module. -/
lemma barMod_iterFree_exact_free {B : Type} [CommRing B] (σ : Type) (d q : ℕ) :
    let F := Fin d →₀ MvPolynomial σ k
    let dB : ∀ p : ℕ,
        (iterFree k (barMod σ F (p + 1)) q →₀ B) →ₗ[B] (iterFree k (barMod σ F p) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ F p i)) q)
    let εB : (iterFree k (barMod σ F 0) q →₀ B) →ₗ[B] (iterFree k (barAugMod (k :=
        k) σ F) q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ F)) q)
    Function.Surjective εB ∧ Function.Exact (dB 0) εB ∧
      (∀ p : ℕ, Function.Exact (dB (p + 1)) (dB p)) := by
  classical
  intro F dB εB
  -- Identify `barAugMod σ F ≃ (Fin d →₀ k)` to construct the section `h_neg`.
  let constLin : MvPolynomial σ k →ₗ[k] k :=
    (MvPolynomial.aeval (R := k) (fun _ : σ => (0 : k))).toLinearMap
  have hconstLin : ∀ r : MvPolynomial σ k, constLin r = MvPolynomial.constantCoeff r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [constLin]
    | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X r s hr => simp [constLin]
  let πF : F →ₗ[k] (Fin d →₀ k) := Finsupp.mapRange.linearMap constLin
  have hπF_apply : ∀ (f : F) (idx : Fin d), πF f idx = MvPolynomial.constantCoeff (f idx) := by
    intro f idx
    change constLin (f idx) = _
    exact hconstLin (f idx)
  have hπF_ker : ∀ f : F, f ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) F) →
      πF f = 0 := by
    intro f hf
    refine Submodule.smul_induction_on hf ?_ ?_
    · intro r hr x _
      ext idx
      rw [hπF_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, RingHom.mem_ker.mp hr, zero_mul,
        Finsupp.zero_apply]
    · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  let πQ : barAugMod (k := k) σ F → (Fin d →₀ k) :=
    Quotient.lift πF (fun a b hab => by
      have hsub : a - b ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) F) :=
        (Submodule.quotientRel_def _).mp hab
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hπF_ker (a - b) hsub))
  let h_neg : barAugMod (k := k) σ F → barMod σ F 0 := fun y =>
    Finsupp.single 0 ((πQ y).mapRange (MvPolynomial.C (R := k) (σ := σ)) (map_zero _))
  let h : ∀ p : ℕ, barMod σ F p → barMod σ F (p + 1) := fun p x =>
    x.sum fun ν f => f.sum fun idx r => (AddMonoidAlgebra.coeff r).sum fun μ c =>
      Finsupp.single (barAppendLast p ν μ) (Finsupp.single idx (MvPolynomial.C c))
  have hh_zero : ∀ p : ℕ, h p 0 = 0 := fun p => by simp [h]
  have hh_add : ∀ (p : ℕ) (x y : barMod σ F p), h p (x + y) = h p x + h p y := by
    intro p x y
    simp only [h]
    refine Finsupp.sum_add_index' (fun _ => by simp) fun ν f₁ f₂ => ?_
    refine Finsupp.sum_add_index' (fun _ => by simp) fun idx r₁ r₂ => ?_
    have hcoeff_add : AddMonoidAlgebra.coeff (r₁ + r₂) =
        AddMonoidAlgebra.coeff r₁ + AddMonoidAlgebra.coeff r₂ := rfl
    rw [hcoeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp) fun μ c₁ c₂ => by
      rw [map_add, Finsupp.single_add, Finsupp.single_add]
  have hh_single : ∀ (p : ℕ) (ν : Fin p × σ →₀ ℕ) (idx : Fin d) (μ : σ →₀ ℕ) (c : k),
      h p (Finsupp.single ν (Finsupp.single idx (MvPolynomial.monomial μ c))) =
      Finsupp.single (barAppendLast p ν μ) (Finsupp.single idx (MvPolynomial.C c)) := by
    intro p ν idx μ c
    simp only [h]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hcoeff_mon : AddMonoidAlgebra.coeff (MvPolynomial.monomial μ c : MvPolynomial σ k) =
        Finsupp.single μ c := rfl
    rw [hcoeff_mon, Finsupp.sum_single_index (by simp)]
  -- Helper induction on `barMod σ F p` down to `single ν (single idx (monomial μ c))`.
  have hind : ∀ (p : ℕ) (P : barMod σ F p → Prop),
      P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ ν idx μ c, P (Finsupp.single ν (Finsupp.single idx (MvPolynomial.monomial μ c)))) →
      ∀ x, P x := by
    intro p P h0 hadd hbas x
    induction x using Finsupp.induction_linear with
    | zero => exact h0
    | add x y hx hy => exact hadd x y hx hy
    | single ν f =>
      induction f using Finsupp.induction_linear with
      | zero => simpa using h0
      | add f₁ f₂ hf₁ hf₂ => rw [Finsupp.single_add]; exact hadd _ _ hf₁ hf₂
      | single idx r =>
        induction r using MvPolynomial.induction_on' with
        | monomial μ c => exact hbas ν idx μ c
        | add r₁ r₂ hr₁ hr₂ =>
          rw [Finsupp.single_add, Finsupp.single_add]
          exact hadd _ _ hr₁ hr₂
  refine extraDegeneracy_rev_iterFree_exact (k := k) (B := B)
    (fun p i => ⇑(barFace (k := k) σ F p i)) (⇑(barAug (k := k) σ F)) h_neg h
    (barAug_comp_barFace_zero (k := k)) (barFace_comp_barFace (k := k)) ?_ ?_ ?_ ?_ q
  · -- `ε (h_neg y) = y`
    intro y
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk (Finsupp.single (0 : Fin 0 × σ →₀ ℕ)
      ((πF f).mapRange MvPolynomial.C (map_zero _)) 0) = Submodule.Quotient.mk f
    rw [Finsupp.single_eq_same, Submodule.Quotient.eq]
    have hmem : ∀ idx : Fin d,
        MvPolynomial.C (MvPolynomial.constantCoeff (f idx)) - f idx ∈ barAugIdeal (k := k) σ := by
      intro idx
      rw [barAugIdeal, RingHom.mem_ker, map_sub, MvPolynomial.constantCoeff_C, sub_self]
    have heq : (πF f).mapRange MvPolynomial.C (map_zero _) - f =
        ∑ idx ∈ f.support,
          (MvPolynomial.C (MvPolynomial.constantCoeff (f idx)) - f idx) •
            Finsupp.single idx (1 : MvPolynomial σ k) := by
      refine Finsupp.ext fun idx => ?_
      change (πF f).mapRange MvPolynomial.C (map_zero _) idx - f idx =
        (∑ j ∈ f.support,
          (MvPolynomial.C (MvPolynomial.constantCoeff (f j)) - f j) •
            Finsupp.single j (1 : MvPolynomial σ k)) idx
      simp only [Finsupp.mapRange_apply, hπF_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]
      by_cases hidx : idx ∈ f.support
      · rw [Finset.sum_eq_single idx]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd hidx h
      · have hf0 : f idx = 0 := Finsupp.notMem_support_iff.mp hidx
        rw [Finset.sum_eq_zero (fun j hj => by
          have hne : j ≠ idx := fun h => hidx (h ▸ hj)
          simp [hne])]
        simp [hf0]
    rw [heq]
    refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem_smul (hmem idx) Submodule.mem_top
  · -- `d_last (h p x) = x`
    intro p x
    refine hind p (fun x => barFace (k := k) σ F p (Fin.last (p + 1)) (h p x) = x)
      (by rw [hh_zero, map_zero])
      (fun x y hx hy => by rw [hh_add, map_add, hx, hy])
      (fun ν idx μ c => ?_) x
    rw [hh_single, barFace_last_single, barDropLast_appendLast, barLastSlice_appendLast,
      Finsupp.smul_single, smul_eq_mul, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
      add_zero, one_mul]
  · -- `d 0 0 (h 0 x) = h_neg (ε x)`
    intro x
    refine hind 0 (fun x => barFace (k := k) σ F 0 0 (h 0 x) = h_neg (barAug (k := k) σ F x))
      (by
        rw [hh_zero, map_zero, map_zero]
        change (0 : barMod σ F 0) = Finsupp.single 0
          ((πF 0).mapRange MvPolynomial.C (map_zero _))
        simp)
      (fun x y hx hy => by
        rw [hh_add, map_add, hx, hy, map_add]
        have hhneg_add : ∀ a b, h_neg (a + b) = h_neg a + h_neg b := by
          intro a b
          obtain ⟨fa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨fb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          change Finsupp.single 0 ((πF (fa + fb)).mapRange MvPolynomial.C (map_zero _)) =
            Finsupp.single 0 ((πF fa).mapRange MvPolynomial.C (map_zero _)) +
            Finsupp.single 0 ((πF fb).mapRange MvPolynomial.C (map_zero _))
          rw [map_add, Finsupp.mapRange_add (fun _ _ => map_add _ _ _), Finsupp.single_add]
        exact (hhneg_add _ _).symm)
      (fun ν idx μ c => ?_) x
    have hν0 : ν = 0 := Subsingleton.elim _ _
    subst hν0
    rw [hh_single, barFace_zero_single]
    have hcond : (∀ s : σ, barAppendLast 0 0 μ (0, s) = 0) ↔ μ = 0 := by
      have h0l : (0 : Fin 1) = Fin.last 0 := rfl
      constructor
      · intro h0; ext s; have hs := h0 s; rw [h0l, barAppendLast_last] at hs; exact hs
      · rintro rfl s; rw [h0l, barAppendLast_last]; rfl
    have hshift0 : barShiftDown 0 (barAppendLast 0 0 μ) = 0 := Subsingleton.elim _ _
    rw [hshift0]
    change (if ∀ s : σ, barAppendLast 0 0 μ (0, s) = 0 then
        Finsupp.single 0 (Finsupp.single idx (MvPolynomial.C c)) else 0) =
      Finsupp.single 0 ((πF (Finsupp.single (0 : Fin 0 × σ →₀ ℕ)
        (Finsupp.single idx (MvPolynomial.monomial μ c)) 0)).mapRange MvPolynomial.C (map_zero _))
    rw [Finsupp.single_eq_same]
    by_cases hμ : μ = 0
    · subst hμ
      rw [if_pos (hcond.mpr rfl)]
      congr 1
      refine Finsupp.ext fun j => ?_
      by_cases hj : idx = j
      · subst hj
        rw [Finsupp.mapRange_apply, hπF_apply]
        change Finsupp.single idx (MvPolynomial.C c) idx =
          MvPolynomial.C (MvPolynomial.constantCoeff (Finsupp.single idx (MvPolynomial.C c) idx))
        rw [Finsupp.single_eq_same, MvPolynomial.constantCoeff_C]
      · rw [Finsupp.mapRange_apply, hπF_apply]
        change Finsupp.single idx (MvPolynomial.C c) j =
          MvPolynomial.C (MvPolynomial.constantCoeff (Finsupp.single idx (MvPolynomial.C c) j))
        rw [Finsupp.single_eq_of_ne (Ne.symm hj), map_zero, map_zero]
    · rw [if_neg (mt hcond.mp hμ)]
      symm
      rw [Finsupp.single_eq_zero]
      refine Finsupp.ext fun j => ?_
      by_cases hj : idx = j
      · subst hj
        rw [Finsupp.mapRange_apply, hπF_apply]
        change MvPolynomial.C (MvPolynomial.constantCoeff
          (Finsupp.single idx (MvPolynomial.monomial μ c) idx)) = 0
        rw [Finsupp.single_eq_same, MvPolynomial.constantCoeff_monomial, if_neg hμ, map_zero]
      · rw [Finsupp.mapRange_apply, hπF_apply]
        change MvPolynomial.C (MvPolynomial.constantCoeff
          (Finsupp.single idx (MvPolynomial.monomial μ c) j)) = 0
        rw [Finsupp.single_eq_of_ne (Ne.symm hj), map_zero, map_zero]
  · -- `d (p + 1) i.castSucc (h (p + 1) x) = h p (d p i x)`
    intro p i x
    refine hind (p + 1) (fun x => barFace (k := k) σ F (p + 1) i.castSucc (h (p + 1) x) =
        h p (barFace (k := k) σ F p i x))
      (by rw [hh_zero, map_zero, map_zero, hh_zero])
      (fun x y hx hy => by rw [hh_add, map_add, hx, hy, map_add, hh_add])
      (fun ν idx μ c => ?_) x
    rw [hh_single]
    refine Fin.cases ?_ ?_ i
    · rw [Fin.castSucc_zero, barFace_zero_single, barFace_zero_single]
      have hcond : (∀ s : σ, barAppendLast (p + 1) ν μ (0, s) = 0) ↔ ∀ s : σ, ν (0, s) = 0 := by
        have h0c : (0 : Fin (p + 2)) = (0 : Fin (p + 1)).castSucc := rfl
        constructor <;> intro h0 s
        · have := h0 s; rwa [h0c, barAppendLast_castSucc] at this
        · rw [h0c, barAppendLast_castSucc]; exact h0 s
      by_cases h0 : ∀ s : σ, ν (0, s) = 0
      · rw [if_pos (hcond.mpr h0), if_pos h0, barShiftDown_appendLast, hh_single]
      · rw [if_neg (mt hcond.mp h0), if_neg h0, hh_zero]
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.succ_last, show (Fin.last (p + 1)).castSucc = (Fin.last p).castSucc.succ by rfl,
          barFace_mid_single, barFace_last_single, barMerge_appendLast_last, Finsupp.smul_single,
          smul_eq_mul, MvPolynomial.monomial_mul, one_mul, hh_single]
      · intro u
        rw [show u.castSucc.succ.castSucc = u.castSucc.castSucc.succ by rfl,
          barFace_mid_single, barFace_mid_single, barMerge_appendLast_castSucc, hh_single]

lemma mem_smul_top_exists_fin {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) {m : M} (hm : m ∈ I • (⊤ : Submodule R M)) :
    ∃ (N : ℕ) (r : Fin N → R) (v : Fin N → M), (∀ j, r j ∈ I) ∧ m = ∑ j : Fin N, r j • v j := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro r hr x _
    exact ⟨1, fun _ => r, fun _ => x, fun _ => hr, by simp⟩
  · rintro x y ⟨N₁, r₁, v₁, hr₁, rfl⟩ ⟨N₂, r₂, v₂, hr₂, rfl⟩
    refine ⟨N₁ + N₂, Fin.append r₁ r₂, Fin.append v₁ v₂, fun j => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [Fin.append_left, hr₁ i]
      · simp [Fin.append_right, hr₂ i]
    · rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]

/-- Exactness of `iterFree` on the bar resolution of ANY flat `MvPolynomial σ k`-module `M`. -/
lemma barMod_iterFree_exact_of_flat {B : Type} [CommRing B] (σ M : Type)
    [AddCommGroup M] [Module (MvPolynomial σ k) M] [Module.Flat (MvPolynomial σ k) M] (q : ℕ) :
    let dB : ∀ p : ℕ,
        (iterFree k (barMod σ M (p + 1)) q →₀ B) →ₗ[B] (iterFree k (barMod σ M p) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M p i)) q)
    let εB : (iterFree k (barMod σ M 0) q →₀ B) →ₗ[B] (iterFree k (barAugMod (k :=
        k) σ M) q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M)) q)
    Function.Surjective εB ∧ Function.Exact (dB 0) εB ∧
      (∀ p : ℕ, Function.Exact (dB (p + 1)) (dB p)) := by
  classical
  intro dB εB
  let R := MvPolynomial σ k
  have hcomp_lmap : ∀ {U V W : Type} (g : V → W) (f : U → V),
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) g q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) f q)) =
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (g ∘ f) q) := by
    intro U V W g f
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp [iterFreeFun_comp]
  have hlift_z : ∀ (p : ℕ) (z : iterFree k (barMod σ M p) q →₀ B),
      ∃ (n : ℕ) (u : (Fin n →₀ R) →ₗ[R] M)
        (z₀ : iterFree k (barMod σ (Fin n →₀ R) p) q →₀ B),
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (k := k) p u)) q) z₀ = z := by
    intro p z
    let Sx : Finset (barMod σ M p) := z.support.biUnion (iterFreeSupport (k := k) q)
    let Sm : Finset M := Sx.biUnion (fun x => x.support.image x)
    let eSm : Sm ≃ Fin Sm.card := Sm.equivFin
    let u : (Fin Sm.card →₀ R) →ₗ[R] M :=
      Finsupp.lsum R fun i => LinearMap.toSpanSingleton R M (eSm.symm i).1
    have hu_surj : ∀ m ∈ Sm, ∃ r : Fin Sm.card →₀ R, u r = m := by
      intro m hm
      refine ⟨Finsupp.single (eSm ⟨m, hm⟩) 1, ?_⟩
      simp [u]
    have hbar_surj : ∀ x ∈ Sx, ∃ x₀ : barMod σ (Fin Sm.card →₀ R) p, barMap p u x₀ = x := by
      intro x hx
      let lift_m : M → (Fin Sm.card →₀ R) := fun m =>
        if hm : ∃ r : Fin Sm.card →₀ R, u r = m then hm.choose else 0
      refine ⟨x.sum fun ν m => Finsupp.single ν (lift_m m), ?_⟩
      rw [map_finsuppSum]
      have h1 : x.sum (fun ν m => barMap p u (Finsupp.single ν (lift_m m))) =
          x.sum (fun ν m => Finsupp.single ν m) := by
        refine Finsupp.sum_congr fun ν hν => ?_
        rw [barMap_single]
        congr 1
        have hm : x ν ∈ Sm := Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x hν⟩
        have hex := hu_surj (x ν) hm
        simp only [lift_m, dif_pos hex]
        exact hex.choose_spec
      rw [h1, Finsupp.sum_single]
    have ht_surj : ∀ t ∈ z.support, ∃ t₀ : iterFree k (barMod σ (Fin Sm.card →₀ R) p) q,
        iterFreeFun (k := k) (⇑(barMap p u)) q t₀ = t := by
      intro t ht
      refine iterFreeFun_lift_of_surj_on (⇑(barMap p u)) q t fun x hx => ?_
      exact hbar_surj x (Finset.mem_biUnion.mpr ⟨t, ht, hx⟩)
    let lift_t : iterFree k (barMod σ M p) q → iterFree k (barMod σ (Fin Sm.card →₀ R) p) q :=
      fun t => if ht : ∃ t₀, iterFreeFun (k := k) (⇑(barMap p u)) q t₀ = t then ht.choose else
        iterFreeFun (k := k) (fun _ : barMod σ M p => (0 : barMod σ (Fin Sm.card →₀ R) p)) q t
    refine ⟨Sm.card, u, z.sum fun t b => Finsupp.single (lift_t t) b, ?_⟩
    rw [map_finsuppSum]
    have h2 : z.sum (fun t b => Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap p u)) q)
        (Finsupp.single (lift_t t) b)) = z.sum (fun t b => Finsupp.single t b) := by
      refine Finsupp.sum_congr fun t ht => ?_
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1
      have hex := ht_surj t ht
      simp only [lift_t, dif_pos hex]
      exact hex.choose_spec
    rw [h2, Finsupp.sum_single]
  have hd_nat : ∀ {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
      [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂) (p : ℕ)
      (x : iterFree k (barMod σ M₁ (p + 1)) q →₀ B),
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap p φ)) q)
        ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M₁ p i)) q)) x) =
      (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M₂ p i)) q))
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (p + 1) φ)) q) x) := by
    intro M₁ M₂ _ _ _ _ φ p x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hL := LinearMap.congr_fun
      (hcomp_lmap (⇑(barMap p φ)) (⇑(barFace (k := k) σ M₁ p i))) x
    have hR := LinearMap.congr_fun
      (hcomp_lmap (⇑(barFace (k := k) σ M₂ p i)) (⇑(barMap (p + 1) φ))) x
    have hfun : (⇑(barMap p φ) : barMod σ M₁ p → barMod σ M₂ p) ∘
        ⇑(barFace (k := k) σ M₁ p i) =
        ⇑(barFace (k := k) σ M₂ p i) ∘ ⇑(barMap (p + 1) φ) :=
      funext (LinearMap.congr_fun (barMap_comp_barFace (k := k) φ p i))
    change (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap p φ)) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M₁ p i)) q)) x =
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M₂ p i)) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (p + 1) φ)) q)) x
    rw [hcomp_lmap, hcomp_lmap, hfun]
  have hε_nat : ∀ {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
      [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂)
      (x : iterFree k (barMod σ M₁ 0) q →₀ B),
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAugMap (k := k) φ)) q)
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M₁)) q) x) =
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M₂)) q)
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap 0 φ)) q) x) := by
    intro M₁ M₂ _ _ _ _ φ x
    change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAugMap (k := k) φ)) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M₁)) q))) x =
      ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M₂)) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap 0 φ)) q))) x
    rw [hcomp_lmap, hcomp_lmap]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Surjectivity of `εB`
    intro y
    have hsurj_aug : Function.Surjective (⇑(barAug (k := k) σ M)) := by
      intro c
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact ⟨Finsupp.single 0 m, by simp [barAug]⟩
    have hsurj_if : Function.Surjective (iterFreeFun (k := k) (⇑(barAug (k := k) σ M)) q) := by
      intro t
      exact iterFreeFun_lift_of_surj_on (⇑(barAug (k := k) σ M)) q t (fun c _ => hsurj_aug c)
    let lift_t := fun t => (hsurj_if t).choose
    refine ⟨y.sum fun t b => Finsupp.single (lift_t t) b, ?_⟩
    rw [map_finsuppSum]
    have h1 : y.sum (fun t b => εB (Finsupp.single (lift_t t) b)) =
        y.sum (fun t b => Finsupp.single t b) := by
      refine Finsupp.sum_congr fun t _ => ?_
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, (hsurj_if t).choose_spec]
    rw [h1, Finsupp.sum_single]
  · -- Exactness at `p = 0`: `Exact (dB 0) εB`
    intro z
    constructor
    · intro hz
      obtain ⟨n, u, z₀, rfl⟩ := hlift_z 0 z
      let F₀ := Fin n →₀ R
      let w₀ : iterFree k (barAugMod (k := k) σ F₀) q →₀ B :=
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ F₀)) q) z₀
      have hw₀ : Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAugMap (k :=
          k) u)) q) w₀ = 0 := by
        rw [hε_nat u z₀, hz]
      let Sw : Finset (barAugMod (k := k) σ F₀) := w₀.support.biUnion (iterFreeSupport (k := k) q)
      let rep : barAugMod (k := k) σ F₀ → F₀ := fun c =>
        (Submodule.Quotient.mk_surjective _ c).choose
      have hrep : ∀ c, Submodule.Quotient.mk (rep c) = c := fun c =>
        (Submodule.Quotient.mk_surjective _ c).choose_spec
      -- Collect witness vectors in `M` for every colliding pair `(c₁, c₂) ∈ Sw ×ˢ Sw`.
      have hpair_wit : ∀ pr : barAugMod (k := k) σ F₀ × barAugMod (k := k) σ F₀,
          barAugMap (k := k) u pr.1 = barAugMap (k := k) u pr.2 →
          ∃ (N : ℕ) (r : Fin N → R) (v : Fin N → M),
            (∀ j, r j ∈ barAugIdeal (k := k) σ) ∧ u (rep pr.1 - rep pr.2) = ∑ j, r j • v j := by
        intro pr hpr
        have hmem : u (rep pr.1 - rep pr.2) ∈ barAugIdeal (k := k) σ • (⊤ : Submodule R M) := by
          rw [← Submodule.Quotient.mk_eq_zero, map_sub]
          change barAugMap (k := k) u (Submodule.Quotient.mk (rep pr.1)) -
            barAugMap (k := k) u (Submodule.Quotient.mk (rep pr.2)) = 0
          rw [hrep, hrep, hpr, sub_self]
        exact mem_smul_top_exists_fin (barAugIdeal (k := k) σ) hmem
      let Sextra : Finset M :=
        (Sw ×ˢ Sw).biUnion fun pr =>
          if hpr : barAugMap (k := k) u pr.1 = barAugMap (k := k) u pr.2 then
            Finset.univ.image (hpair_wit pr hpr).choose_spec.choose_spec.choose
          else ∅
      let eEx : Sextra ≃ Fin Sextra.card := Sextra.equivFin
      let n' := n + Sextra.card
      let ι : F₀ →ₗ[R] (Fin n' →₀ R) := Finsupp.lmapDomain R R (Fin.castAdd Sextra.card)
      let u' : (Fin n' →₀ R) →ₗ[R] M :=
        Finsupp.lsum R fun idx : Fin n' =>
          LinearMap.toSpanSingleton R M
            (Fin.addCases (fun i => u (Finsupp.single i 1))
              (fun j => (eEx.symm j).1) idx)
      have hu'ι : u'.comp ι = u := by
        refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
        simp [u', ι, Fin.addCases_left]
      have hu'_ex : ∀ m ∈ Sextra, ∃ j : Fin n', u' (Finsupp.single j 1) = m := by
        intro m hm
        refine ⟨Fin.natAdd n (eEx ⟨m, hm⟩), ?_⟩
        simp [u', Fin.addCases_right]
      -- For each colliding pair, build a kernel element of `u'` in `Fin n' →₀ R`.
      have hker_el : ∀ pr ∈ Sw ×ˢ Sw,
          barAugMap (k := k) u pr.1 = barAugMap (k := k) u pr.2 →
          ∃ e : Fin n' →₀ R, e ∈ barAugIdeal (k := k) σ • (⊤ : Submodule R (Fin n' →₀ R)) ∧
            u' (ι (rep pr.1 - rep pr.2) - e) = 0 := by
        intro pr hpr_mem hpr
        let N := (hpair_wit pr hpr).choose
        let r := (hpair_wit pr hpr).choose_spec.choose
        let v := (hpair_wit pr hpr).choose_spec.choose_spec.choose
        have hv_spec := (hpair_wit pr hpr).choose_spec.choose_spec.choose_spec
        have hv_mem : ∀ j : Fin N, v j ∈ Sextra := fun j =>
          Finset.mem_biUnion.mpr ⟨pr, hpr_mem, by
            simp only [dif_pos hpr]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        let lift_v : Fin N → (Fin n' →₀ R) := fun j =>
          Finsupp.single (hu'_ex (v j) (hv_mem j)).choose 1
        refine ⟨∑ j : Fin N, r j • lift_v j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hv_spec.1 j) Submodule.mem_top,
          ?_⟩
        rw [map_sub, ← LinearMap.comp_apply, hu'ι, hv_spec.2, map_sum]
        have hsum : ∑ j : Fin N, u' (r j • lift_v j) = ∑ j : Fin N, r j • v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, (hu'_ex (v j) (hv_mem j)).choose_spec]
        rw [hsum, sub_self]
      let Kset : Finset (Fin n' →₀ R) :=
        (Sw ×ˢ Sw).attach.image fun ⟨pr, hpr_mem⟩ =>
          if hpr : barAugMap (k := k) u pr.1 = barAugMap (k := k) u pr.2 then
            ι (rep pr.1 - rep pr.2) - (hker_el pr hpr_mem hpr).choose
          else 0
      let K : Submodule R (Fin n' →₀ R) := Submodule.span R (Kset : Set (Fin n' →₀ R))
      have : Module.Finite R K := Module.Finite.of_fg (Submodule.fg_span Kset.finite_toSet)
      have hu'K : u'.comp K.subtype = 0 := by
        refine LinearMap.ext fun ⟨x, hx⟩ => ?_
        change u' x = 0
        have hle : K ≤ LinearMap.ker u' := by
          rw [Submodule.span_le]
          rintro x hx
          obtain ⟨⟨pr, hpr_mem⟩, _, rfl⟩ := Finset.mem_image.mp hx
          dsimp only
          by_cases hpr : barAugMap (k := k) u pr.1 = barAugMap (k := k) u pr.2
          · rw [dif_pos hpr]
            exact (hker_el pr hpr_mem hpr).choose_spec.2
          · rw [dif_neg hpr]
            exact map_zero u'
        exact LinearMap.mem_ker.mp (hle hx)
      have : Module.Free R (Fin n' →₀ R) := inferInstance
      have : Module.Finite R (Fin n' →₀ R) := inferInstance
      obtain ⟨d, a, y, hay, haK⟩ :=
        Module.Flat.exists_factorization_of_comp_eq_zero_of_free
          (R := R) (M := M) (K := ↥K) (N := Fin n' →₀ R) (f := K.subtype) (x := u') hu'K
      let a₀ : F₀ →ₗ[R] (Fin d →₀ R) := a.comp ι
      have hy_a₀ : y.comp a₀ = u := by
        rw [show y.comp a₀ = (y.comp a).comp ι from rfl, ← hay, hu'ι]
      have hw_a₀ : Finsupp.lmapDomain B B
          (iterFreeFun (k := k) (⇑(barAugMap (k := k) a₀)) q) w₀ = 0 := by
        refine lmapDomain_iterFreeFun_eq_zero_of_fiber
          (⇑(barAugMap (k := k) u)) (⇑(barAugMap (k := k) a₀)) q w₀ hw₀ ?_
        intro c₁ hc₁ c₂ hc₂ hcol
        have hmem_pair : (c₁, c₂) ∈ Sw ×ˢ Sw := Finset.mem_product.mpr ⟨hc₁, hc₂⟩
        let e := (hker_el (c₁, c₂) hmem_pair hcol).choose
        have he_spec := (hker_el (c₁, c₂) hmem_pair hcol).choose_spec
        have hmemK : ι (rep c₁ - rep c₂) - e ∈ K := by
          refine Submodule.subset_span ?_
          refine Finset.mem_image.mpr ⟨⟨(c₁, c₂), hmem_pair⟩, Finset.mem_attach _ _, ?_⟩
          simp only [dif_pos hcol]
          rfl
        have ha0 : a (ι (rep c₁ - rep c₂) - e) = 0 :=
          LinearMap.congr_fun haK ⟨_, hmemK⟩
        have ha_eq : a₀ (rep c₁ - rep c₂) = a e :=
          sub_eq_zero.mp (by change a (ι (rep c₁ - rep c₂)) - a e = 0; rw [← map_sub]; exact ha0)
        have hae : a e ∈ barAugIdeal (k := k) σ • (⊤ : Submodule R (Fin d →₀ R)) := by
          refine Submodule.smul_induction_on
            (p := fun x => a x ∈ barAugIdeal (k := k) σ • (⊤ : Submodule R (Fin d →₀ R)))
            he_spec.1 ?_ ?_
          · intro r hr x _; rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
          · intro x₁ x₂ hx₁ hx₂; rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
        rw [← sub_eq_zero, ← hrep c₁, ← hrep c₂]
        have hsub : Submodule.Quotient.mk (a₀ (rep c₁)) - Submodule.Quotient.mk (a₀ (rep c₂)) =
            (Submodule.Quotient.mk (a₀ (rep c₁ - rep c₂)) : barAugMod (k := k) σ (Fin d →₀ R)) := by
          rw [map_sub, Submodule.Quotient.mk_sub]
        change Submodule.Quotient.mk (a₀ (rep c₁)) - Submodule.Quotient.mk (a₀ (rep c₂)) = 0
        rw [hsub, ha_eq, Submodule.Quotient.mk_eq_zero]
        exact hae
      have hε_Fd : Finsupp.lmapDomain B B
          (iterFreeFun (k := k) (⇑(barAug (k := k) σ (Fin d →₀ R))) q)
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap 0 a₀)) q) z₀) = 0 := by
        rw [← hε_nat a₀ z₀]
        exact hw_a₀
      obtain ⟨v₁, hv₁⟩ := ((barMod_iterFree_exact_free (k := k) (B := B) σ d q).2.1 _).mp hε_Fd
      refine ⟨Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap 1 y)) q) v₁, ?_⟩
      rw [← hd_nat y 0 v₁, hv₁]
      change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap 0 y)) q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap 0 a₀)) q))) z₀ = _
      rw [hcomp_lmap]
      have hcomp_bar : (⇑(barMap (k := k) 0 y) ∘ ⇑(barMap (k := k) 0 a₀)) =
          ⇑(barMap (k := k) 0 u) := by
        have h := (barMap_comp (k := k) 0 y a₀).symm.trans (congrArg (barMap (k := k) 0) hy_a₀)
        exact congrArg (⇑) h
      rw [hcomp_bar]
    · rintro ⟨v, rfl⟩
      simp only [dB, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      have h0 : εB (Finsupp.lmapDomain B B
          (iterFreeFun (k := k) (⇑(barFace (k := k) σ M 0 0)) q) v) =
          εB (Finsupp.lmapDomain B B
          (iterFreeFun (k := k) (⇑(barFace (k := k) σ M 0 1)) q) v) := by
        change (εB.comp (Finsupp.lmapDomain B B
          (iterFreeFun (k := k) (⇑(barFace (k := k) σ M 0 0)) q))) v =
          (εB.comp (Finsupp.lmapDomain B B
          (iterFreeFun (k := k) (⇑(barFace (k := k) σ M 0 1)) q))) v
        rw [hcomp_lmap, hcomp_lmap,
          show ⇑(barAug (k := k) σ M) ∘ ⇑(barFace (k := k) σ M 0 0) =
            ⇑(barAug (k := k) σ M) ∘ ⇑(barFace (k := k) σ M 0 1) from
            funext (barAug_comp_barFace_zero (k := k))]
      rw [h0, add_neg_cancel]
  · -- Exactness at `p + 1`: `Exact (dB (p + 1)) (dB p)`
    intro p z
    constructor
    · intro hz
      obtain ⟨n, u, z₀, rfl⟩ := hlift_z (p + 1) z
      let F₀ := Fin n →₀ R
      let w₀ : iterFree k (barMod σ F₀ p) q →₀ B :=
        (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ F₀ p i)) q)) z₀
      have hw₀ : Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap p u)) q) w₀ = 0 := by
        rw [hd_nat u p z₀, hz]
      let Sw : Finset (barMod σ F₀ p) := w₀.support.biUnion (iterFreeSupport (k := k) q)
      let Kset : Finset F₀ :=
        (Sw ×ˢ Sw).biUnion fun pr =>
          (pr.1.support ∪ pr.2.support).image fun ν =>
            if u (pr.1 ν - pr.2 ν) = 0 then pr.1 ν - pr.2 ν else 0
      let K : Submodule R F₀ := Submodule.span R (Kset : Set F₀)
      have : Module.Finite R K := Module.Finite.of_fg (Submodule.fg_span Kset.finite_toSet)
      have huK : u.comp K.subtype = 0 := by
        refine LinearMap.ext fun ⟨x, hx⟩ => ?_
        change u x = 0
        have hle : K ≤ LinearMap.ker u := by
          rw [Submodule.span_le]
          rintro x hx
          obtain ⟨pr, _, hx'⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hx'
          split_ifs with h0
          · exact h0
          · exact map_zero u
        exact LinearMap.mem_ker.mp (hle hx)
      have : Module.Free R F₀ := inferInstance
      have : Module.Finite R F₀ := inferInstance
      obtain ⟨d, a, y, hay, haK⟩ :=
        Module.Flat.exists_factorization_of_comp_eq_zero_of_free
          (R := R) (M := M) (K := ↥K) (N := F₀) (f := K.subtype) (x := u) huK
      have hw_a : Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap p a)) q) w₀ = 0 := by
        refine lmapDomain_iterFreeFun_eq_zero_of_fiber
          (⇑(barMap p u)) (⇑(barMap p a)) q w₀ hw₀ ?_
        intro x₁ hx₁ x₂ hx₂ hcol
        refine Finsupp.ext fun ν => ?_
        change a (x₁ ν) = a (x₂ ν)
        by_cases hν : ν ∈ x₁.support ∪ x₂.support
        · have hu0 : u (x₁ ν - x₂ ν) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact congrArg (fun f : barMod σ M p => f ν) hcol
          have hmemK : x₁ ν - x₂ ν ∈ K := by
            refine Submodule.subset_span ?_
            refine Finset.mem_biUnion.mpr ⟨(x₁, x₂),
              Finset.mem_product.mpr ⟨by simpa [Sw] using hx₁, by simpa [Sw] using hx₂⟩, ?_⟩
            refine Finset.mem_image.mpr ⟨ν, hν, ?_⟩
            rw [if_pos hu0]
          have ha0 : a (x₁ ν - x₂ ν) = 0 := LinearMap.congr_fun haK ⟨_, hmemK⟩
          exact sub_eq_zero.mp (by rw [← map_sub]; exact ha0)
        · have h1 : x₁ ν = 0 :=
            Finsupp.notMem_support_iff.mp (fun h => hν (Finset.mem_union_left _ h))
          have h2 : x₂ ν = 0 :=
              Finsupp.notMem_support_iff.mp (fun h => hν (Finset.mem_union_right _ h))
          rw [h1, h2]
      have hd_Fd : (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B
            (iterFreeFun (k := k) (⇑(barFace (k := k) σ (Fin d →₀ R) p i)) q))
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (p + 1) a)) q) z₀) = 0 := by
        rw [← hd_nat a p z₀]
        exact hw_a
      obtain ⟨v₁, hv₁⟩ := ((barMod_iterFree_exact_free (k := k) (B := B) σ d q).2.2 p _).mp hd_Fd
      refine ⟨Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (p + 2) y)) q) v₁, ?_⟩
      rw [← hd_nat y (p + 1) v₁, hv₁]
      change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (p + 1) y)) q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barMap (p + 1) a)) q))) z₀ = _
      rw [hcomp_lmap]
      have hcomp_bar : (⇑(barMap (k := k) (p + 1) y) ∘ ⇑(barMap (k := k) (p + 1) a)) =
          ⇑(barMap (k := k) (p + 1) u) := by
        have h := (barMap_comp (k := k) (p + 1) y a).symm.trans
          (congrArg (barMap (k := k) (p + 1)) hay.symm)
        exact congrArg (⇑) h
      rw [hcomp_bar]
    · rintro ⟨v, rfl⟩
      have hcomp0 : (dB p).comp (dB (p + 1)) = 0 := by
        refine alternating_sum_comp_eq_zero (p + 1) _ _ fun i j hij => ?_
        rw [hcomp_lmap, hcomp_lmap,
          show ⇑(barFace (k := k) σ M p i) ∘ ⇑(barFace (k := k) σ M (p + 1) j.succ) =
            ⇑(barFace (k := k) σ M p j) ∘ ⇑(barFace (k := k) σ M (p + 1) i.castSucc) from
            funext (barFace_comp_barFace (k := k) p i j hij)]
      exact LinearMap.congr_fun hcomp0 v

/-- Algebra-homomorphism face maps on `MvPolynomial (Fin p × σ) M` agreeing with `barFace`. -/
noncomputable def barAlgFace (σ M : Type) [CommRing M] [Algebra k M]
    [Algebra (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
    (p : ℕ) (i : Fin (p + 2)) :
    MvPolynomial (Fin (p + 1) × σ) M →ₐ[k] MvPolynomial (Fin p × σ) M :=
  (MvPolynomial.aeval (R := M)
    (Fin.cases
      (fun ls : Fin (p + 1) × σ =>
        Fin.cases (0 : MvPolynomial (Fin p × σ) M) (fun l' => MvPolynomial.X (l', ls.2)) ls.1)
      (fun j =>
        Fin.lastCases
          (fun ls : Fin (p + 1) × σ =>
            Fin.lastCases
              (MvPolynomial.C (algebraMap (MvPolynomial σ k) M (MvPolynomial.X ls.2)))
              (fun l' => MvPolynomial.X (l', ls.2)) ls.1)
          (fun u : Fin p => fun ls : Fin (p + 1) × σ => MvPolynomial.X (barMergeFin p u ls.1, ls.2))
          j)
      i)).restrictScalars k

lemma barAlgFace_coeff_eq_barFace (σ M : Type) [CommRing M] [Algebra k M]
    [Algebra (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
    (p : ℕ) (i : Fin (p + 2)) (P : MvPolynomial (Fin (p + 1) × σ) M) :
    AddMonoidAlgebra.coeff (barAlgFace (k := k) σ M p i P) =
      barFace (k := k) σ M p i (AddMonoidAlgebra.coeff P) := by
  classical
  have hmulX : ∀ (Q : MvPolynomial (Fin (p + 1) × σ) M) (ls : Fin (p + 1) × σ),
      barFace (k := k) σ M p i (AddMonoidAlgebra.coeff (Q * MvPolynomial.X ls)) =
      AddMonoidAlgebra.coeff (AddMonoidAlgebra.ofCoeff
          (barFace (k := k) σ M p i (AddMonoidAlgebra.coeff Q)) *
        barAlgFace (k := k) σ M p i (MvPolynomial.X ls)) := by
    intro Q ls
    induction Q using MvPolynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      have hadd : ∀ {n : ℕ} (a b : MvPolynomial (Fin n × σ) M),
          AddMonoidAlgebra.coeff (a + b) = AddMonoidAlgebra.coeff a + AddMonoidAlgebra.coeff b :=
        fun _ _ => rfl
      have hof : ∀ a b : barMod σ M p,
          (AddMonoidAlgebra.ofCoeff (a + b) : MvPolynomial (Fin p × σ) M) =
            AddMonoidAlgebra.ofCoeff a + AddMonoidAlgebra.ofCoeff b := fun _ _ => rfl
      rw [add_mul, hadd, map_add, hadd, map_add, hof, add_mul, hadd]
      exact congrArg₂ (· + ·) h₁ h₂
    | monomial ν m =>
      have hmul : MvPolynomial.monomial ν m * MvPolynomial.X ls =
          MvPolynomial.monomial (ν + Finsupp.single ls 1) m := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      rw [hmul]
      have hmc : ∀ {n : ℕ} (d : Fin n × σ →₀ ℕ) (a : M),
          AddMonoidAlgebra.coeff (MvPolynomial.monomial d a : MvPolynomial (Fin n × σ) M) =
            Finsupp.single d a :=
        fun _ _ => rfl
      have hof_single : ∀ (d : Fin p × σ →₀ ℕ) (a : M),
          (AddMonoidAlgebra.ofCoeff (Finsupp.single d a) : MvPolynomial (Fin p × σ) M) =
            MvPolynomial.monomial d a := fun _ _ => rfl
      rw [hmc, hmc]
      rcases ls with ⟨l₀, s₀⟩
      refine Fin.cases ?_ ?_ i
      · simp only [barFace_zero_single, barAlgFace, AlgHom.coe_restrictScalars',
          MvPolynomial.aeval_X, Fin.cases_zero]
        refine Fin.cases ?_ ?_ l₀
        · have hne : ¬ ∀ s : σ,
              (ν + Finsupp.single ((0 : Fin (p + 1)), s₀) (1 : ℕ)) (0, s) = 0 := by
            intro h
            have hs := h s₀
            simp [Finsupp.add_apply] at hs
          rw [if_neg hne, Fin.cases_zero, mul_zero]; rfl
        · intro l'
          have hcond : (∀ s : σ, (ν + Finsupp.single (l'.succ, s₀) (1 : ℕ)) (0, s) = 0) ↔
              ∀ s : σ, ν (0, s) = 0 := by
            simp [Finsupp.add_apply, Finsupp.single_apply, Fin.succ_ne_zero]
          by_cases h0 : ∀ s : σ, ν (0, s) = 0
          · rw [if_pos (hcond.mpr h0), if_pos h0, hof_single, Fin.cases_succ, MvPolynomial.X,
              MvPolynomial.monomial_mul, mul_one, hmc]
            congr 1
            ext ⟨l, s⟩
            simp [barShiftDown_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.succ_inj]
          · rw [if_neg (mt hcond.mp h0), if_neg h0]
            change (0 : barMod σ M p) =
              AddMonoidAlgebra.coeff ((0 : MvPolynomial (Fin p × σ) M) * _)
            rw [zero_mul]; rfl
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [barAlgFace, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X, Fin.cases_succ,
            Fin.lastCases_last]
          rw [Fin.succ_last, barFace_last_single, barFace_last_single]
          refine Fin.lastCases ?_ ?_ l₀
          · rw [Fin.lastCases_last, hof_single, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
              add_zero, hmc]
            have hdrop : barDropLast p (ν + Finsupp.single (Fin.last p,
                s₀) 1) = barDropLast p ν := by
              ext ⟨l, s⟩
              simp [barDropLast_apply, Finsupp.add_apply, Finsupp.single_apply,
                (Fin.castSucc_ne_last l).symm]
            have hlast : barLastSlice p (ν + Finsupp.single (Fin.last p, s₀) 1) =
                barLastSlice p ν + Finsupp.single s₀ 1 := by
              ext s
              simp [barLastSlice_apply, Finsupp.add_apply, Finsupp.single_apply]
            rw [hdrop, hlast]
            congr 1
            rw [show MvPolynomial.monomial (barLastSlice p ν + Finsupp.single s₀ 1) (1 : k) =
                MvPolynomial.monomial (barLastSlice p ν) 1 * MvPolynomial.X s₀ by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]]
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc,
              mul_comm (algebraMap _ M (MvPolynomial.X s₀)) m, ← mul_assoc]
          · intro l'
            rw [Fin.lastCases_castSucc, hof_single, MvPolynomial.X, MvPolynomial.monomial_mul,
              mul_one, hmc]
            have hdrop : barDropLast p (ν + Finsupp.single (l'.castSucc, s₀) 1) =
                barDropLast p ν + Finsupp.single (l', s₀) 1 := by
              ext ⟨l, s⟩
              simp [barDropLast_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj]
            have hlast : barLastSlice p (ν + Finsupp.single (l'.castSucc, s₀) 1) =
                barLastSlice p ν := by
              ext s
              simp [barLastSlice_apply, Finsupp.add_apply, Finsupp.single_apply,
                Fin.castSucc_ne_last l']
            rw [hdrop, hlast]
        · intro u
          rw [barFace_mid_single, barFace_mid_single]
          simp only [barAlgFace, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X, Fin.cases_succ,
            Fin.lastCases_castSucc, hof_single]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hmc]
          congr 1
          simp [barMerge, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  induction P using MvPolynomial.induction_on with
  | add P₁ P₂ h₁ h₂ =>
    have hadd : ∀ {n : ℕ} (a b : MvPolynomial (Fin n × σ) M),
        AddMonoidAlgebra.coeff (a + b) = AddMonoidAlgebra.coeff a + AddMonoidAlgebra.coeff b :=
      fun _ _ => rfl
    rw [map_add, hadd, hadd, map_add]
    exact congrArg₂ (· + ·) h₁ h₂
  | mul_X P ls hP =>
    rw [map_mul, hmulX, ← hP]
  | C m =>
    have hC : barAlgFace (k := k) σ M p i (MvPolynomial.C m) = MvPolynomial.C m := by
      simp [barAlgFace]
    rw [hC, MvPolynomial.C_apply, MvPolynomial.C_apply]
    have hmc : ∀ {n : ℕ} (a : M),
        AddMonoidAlgebra.coeff (MvPolynomial.monomial (0 : Fin n × σ →₀ ℕ) a :
          MvPolynomial (Fin n × σ) M) = Finsupp.single 0 a := fun _ => rfl
    rw [hmc, hmc]
    refine Fin.cases ?_ ?_ i
    · rw [barFace_zero_single]
      have h0 : ∀ s : σ, (0 : Fin (p + 1) × σ →₀ ℕ) (0, s) = 0 := fun _ => rfl
      rw [if_pos h0]
      have hs : barShiftDown p (0 : Fin (p + 1) × σ →₀ ℕ) = 0 := by ext ⟨l, s⟩; rfl
      rw [hs]
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.succ_last, barFace_last_single]
        have hd : barDropLast p (0 : Fin (p + 1) × σ →₀ ℕ) = 0 := by ext ⟨l, s⟩; rfl
        have hl : barLastSlice p (0 : Fin (p + 1) × σ →₀ ℕ) = 0 := by ext s; rfl
        rw [hd, hl, MvPolynomial.monomial_zero', map_one, one_smul]
      · intro u
        rw [barFace_mid_single]
        have hm : barMerge p u (0 : Fin (p + 1) × σ →₀ ℕ) = 0 := by simp [barMerge]
        rw [hm]

/-- Evaluation `MvPolynomial (Fin p × σ) M →ₐ[k] B` extending `ε : M →ₐ[k] B` by sending all
variables to `0`. -/
noncomputable def barEvalZero {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) :
    MvPolynomial (Fin p × σ) M →ₐ[k] B :=
  { MvPolynomial.eval₂Hom ε.toRingHom (fun _ : Fin p × σ => (0 : B)) with
    commutes' := fun c => by
      change MvPolynomial.eval₂ ε.toRingHom (fun _ => 0) (MvPolynomial.C (algebraMap k M c)) =
        algebraMap k B c
      rw [MvPolynomial.eval₂_C]
      exact ε.commutes c }

@[simp]
lemma barEvalZero_C {B M σ : Type} [CommRing B] [Algebra k B] [CommRing M] [Algebra k M]
    (ε : M →ₐ[k] B) (p : ℕ) (m : M) :
    barEvalZero (k := k) (σ := σ) ε p (MvPolynomial.C m) = ε m :=
  MvPolynomial.eval₂_C _ _ _

@[simp]
lemma barEvalZero_X {B M σ : Type} [CommRing B] [Algebra k B] [CommRing M] [Algebra k M]
    (ε : M →ₐ[k] B) (p : ℕ) (ls : Fin p × σ) :
    barEvalZero (k := k) (σ := σ) ε p (MvPolynomial.X ls) = 0 :=
  MvPolynomial.eval₂_X _ _ _

/-- The universal `k`-derivation `Q_p → (B ⊗[M] Ω[M⁄k]) × ((Fin p × σ) →₀ B)` underlying
`barBottomEquiv`. -/
noncomputable def barBottomDeriv {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) :
    letI : Algebra M B := ε.toAlgebra
    letI : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
    Derivation k (MvPolynomial (Fin p × σ) M)
      ((B ⊗[M] Ω[M ⁄ k]) × ((Fin p × σ) →₀ B)) := by
  classical
  let : Algebra M B := ε.toAlgebra
  let ψ : MvPolynomial (Fin p × σ) M →ₐ[k] B := barEvalZero (σ := σ) ε p
  let : Algebra (MvPolynomial (Fin p × σ) M) B := ψ.toAlgebra
  have hψ_eq : ∀ P : MvPolynomial (Fin p × σ) M, ψ P = ε (MvPolynomial.constantCoeff P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C m => simp [ψ, barEvalZero_C]
    | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X P ls _ => simp [ψ, barEvalZero_X]
  have hsum_pderiv : ∀ (R : MvPolynomial (Fin p × σ) M) (ls : Fin p × σ),
      ∑ x ∈ R.vars, (if x = ls then ψ (MvPolynomial.pderiv x R) else 0) =
      ψ (MvPolynomial.pderiv ls R) := by
    intro R ls
    by_cases hls : ls ∈ R.vars
    · rw [Finset.sum_eq_single ls]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd hls h
    · rw [Finset.sum_eq_zero (fun x hx => by
        have hne : x ≠ ls := fun h => hls (h ▸ hx)
        simp [hne]), MvPolynomial.pderiv_eq_zero_of_notMem_vars hls, map_zero]
  exact
    { toFun := fun P =>
        ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff P),
         ∑ ls ∈ P.vars, ψ (MvPolynomial.pderiv ls P) • Finsupp.single ls (1 : B))
      map_add' := fun P Q => by
        refine Prod.ext ?_ ?_
        · change (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff (P + Q)) =
            (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff P) +
            (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff Q)
          simp [map_add, TensorProduct.tmul_add]
        · ext ls
          change (∑ x ∈ (P + Q).vars,
            ψ (MvPolynomial.pderiv x (P + Q)) • Finsupp.single x (1 : B)) ls =
            (∑ x ∈ P.vars, ψ (MvPolynomial.pderiv x P) • Finsupp.single x (1 : B)) ls +
            (∑ x ∈ Q.vars, ψ (MvPolynomial.pderiv x Q) • Finsupp.single x (1 : B)) ls
          simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [hsum_pderiv, hsum_pderiv, hsum_pderiv, map_add, map_add]
      map_smul' := fun c P => by
        have hsmulP : c • P = MvPolynomial.C (algebraMap k M c) * P := by
          rw [Algebra.smul_def]; rfl
        refine Prod.ext ?_ ?_
        · change (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff (c • P)) =
            c • ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff P))
          rw [hsmulP, map_mul, MvPolynomial.constantCoeff_C, ← Algebra.smul_def,
            Derivation.map_smul, TensorProduct.tmul_smul]
        · ext ls
          change (∑ x ∈ (c • P).vars,
            ψ (MvPolynomial.pderiv x (c • P)) • Finsupp.single x (1 : B)) ls =
            c • (∑ x ∈ P.vars, ψ (MvPolynomial.pderiv x P) • Finsupp.single x (1 : B)) ls
          simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [hsum_pderiv, hsum_pderiv, hsmulP, Derivation.leibniz, MvPolynomial.pderiv_C,
            smul_zero, add_zero, smul_eq_mul, map_mul, barEvalZero_C, ε.commutes, Algebra.smul_def]
      map_one_eq_zero' := by
        refine Prod.ext (by simp) (by simp [MvPolynomial.vars_one])
      leibniz' := fun P Q => by
        refine Prod.ext ?_ ?_
        · change (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff (P * Q)) =
            ψ P • ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff Q)) +
            ψ Q • ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (MvPolynomial.constantCoeff P))
          simp only [map_mul, Derivation.leibniz, TensorProduct.tmul_add]
          congr 1 <;>
          · rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
            change (ε _ * 1) ⊗ₜ[M] _ = (ψ _ * 1) ⊗ₜ[M] _
            rw [hψ_eq]
        · ext ls
          change (∑ x ∈ (P * Q).vars,
            ψ (MvPolynomial.pderiv x (P * Q)) • Finsupp.single x (1 : B)) ls =
            ψ P • (∑ x ∈ Q.vars, ψ (MvPolynomial.pderiv x Q) • Finsupp.single x (1 : B)) ls +
            ψ Q • (∑ x ∈ P.vars, ψ (MvPolynomial.pderiv x P) • Finsupp.single x (1 : B)) ls
          simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [hsum_pderiv, hsum_pderiv, hsum_pderiv, Derivation.leibniz, map_add, smul_eq_mul,
            smul_eq_mul, map_mul, map_mul] }

private lemma barBottomDeriv_C {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) (m : M) :
    letI : Algebra M B := ε.toAlgebra
    letI : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
    barBottomDeriv (k := k) (σ := σ) ε p (MvPolynomial.C m) =
      ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M m, 0) := by
  classical
  let : Algebra M B := ε.toAlgebra
  let : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
  refine Prod.ext ?_ ?_
  · change (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M
        (MvPolynomial.constantCoeff (MvPolynomial.C m)) = _
    simp
  · change ∑ ls ∈ (MvPolynomial.C m : MvPolynomial (Fin p × σ) M).vars, _ = 0
    simp [MvPolynomial.vars_C]

private lemma barBottomDeriv_X {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) (ls : Fin p × σ) :
    letI : Algebra M B := ε.toAlgebra
    letI : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
    barBottomDeriv (k := k) (σ := σ) ε p (MvPolynomial.X ls) =
      (0, Finsupp.single ls (1 : B)) := by
  classical
  let : Algebra M B := ε.toAlgebra
  let ψ := barEvalZero (k := k) (σ := σ) ε p
  let : Algebra (MvPolynomial (Fin p × σ) M) B := ψ.toAlgebra
  refine Prod.ext ?_ ?_
  · change (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M
        (MvPolynomial.constantCoeff (MvPolynomial.X ls)) = 0
    simp
  · refine Finsupp.ext fun u' => ?_
    change (∑ x ∈ (MvPolynomial.X ls : MvPolynomial (Fin p × σ) M).vars,
        ψ (MvPolynomial.pderiv x (MvPolynomial.X ls)) • Finsupp.single x (1 : B)) u' =
      Finsupp.single ls (1 : B) u'
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hu : u' ∈ (MvPolynomial.X ls : MvPolynomial (Fin p × σ) M).vars
    · rw [Finset.sum_eq_single u']
      · simp [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd hu h
    · rw [Finset.sum_eq_zero (fun x hx => by
        have hne : x ≠ u' := fun h => hu (h ▸ hx)
        simp [hne])]
      by_cases heq : ls = u'
      · subst heq
        have hp0 : MvPolynomial.pderiv ls (MvPolynomial.X ls : MvPolynomial (Fin p × σ) M) = 0 :=
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hu
        have h10 : (1 : MvPolynomial (Fin p × σ) M) = 0 := by
          simpa [MvPolynomial.pderiv_X] using hp0
        have hb0 : (1 : B) = 0 := by simpa using congrArg (⇑ψ) h10
        simp [hb0]
      · simp [heq]

/-- Bottom-row equivalence `B ⊗[Q_p] Ω[Q_p⁄k] ≃ₗ[B] (B ⊗[M] Ω[M⁄k]) × ((Fin p × σ) →₀ B)`
for `Q_p = MvPolynomial (Fin p × σ) M` and `ψ_p = barEvalZero ε p`. -/
noncomputable def barBottomEquiv {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) :
    letI : Algebra M B := ε.toAlgebra
    letI : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
    (B ⊗[MvPolynomial (Fin p × σ) M] Ω[MvPolynomial (Fin p × σ) M ⁄ k]) ≃ₗ[B]
      (B ⊗[M] Ω[M ⁄ k]) × ((Fin p × σ) →₀ B) := by
  let : Algebra M B := ε.toAlgebra
  let ψ : MvPolynomial (Fin p × σ) M →ₐ[k] B := barEvalZero (σ := σ) ε p
  let : Algebra (MvPolynomial (Fin p × σ) M) B := ψ.toAlgebra
  let W := (B ⊗[M] Ω[M ⁄ k]) × ((Fin p × σ) →₀ B)
  let δ := barBottomDeriv (k := k) (σ := σ) ε p
  let toF : (B ⊗[MvPolynomial (Fin p × σ) M] Ω[MvPolynomial (Fin p × σ) M ⁄ k]) →ₗ[B] W :=
    (δ.liftKaehlerDifferential).liftBaseChange B
  let invV : (B ⊗[M] Ω[M ⁄ k]) →ₗ[B]
      (B ⊗[MvPolynomial (Fin p × σ) M] Ω[MvPolynomial (Fin p × σ) M ⁄ k]) :=
    let g : Ω[M ⁄ k] →ₗ[M] (B ⊗[MvPolynomial (Fin p × σ) M] Ω[MvPolynomial (Fin p × σ) M ⁄ k]) :=
      { toFun := fun ω => (1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
          KaehlerDifferential.map k k M (MvPolynomial (Fin p × σ) M) ω
        map_add' := fun ω₁ ω₂ => by rw [map_add, TensorProduct.tmul_add]
        map_smul' := fun m ω => by
          simp only [RingHom.id_apply, map_smul]
          have hsm : m • KaehlerDifferential.map k k M (MvPolynomial (Fin p × σ) M) ω =
              MvPolynomial.C m • KaehlerDifferential.map k k M (MvPolynomial (Fin p × σ) M) ω :=
            (algebraMap_smul (MvPolynomial (Fin p × σ) M) m _).symm
          rw [hsm, ← TensorProduct.smul_tmul]
          change (ψ (MvPolynomial.C m) * 1) ⊗ₜ[_] _ = (ε m * 1) ⊗ₜ[_] _
          simp [ψ, barEvalZero_C] }
    g.liftBaseChange B
  let invE : ((Fin p × σ) →₀ B) →ₗ[B]
      (B ⊗[MvPolynomial (Fin p × σ) M] Ω[MvPolynomial (Fin p × σ) M ⁄ k]) :=
    Finsupp.lsum B fun ls =>
      LinearMap.toSpanSingleton B _
        ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
          KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.X ls))
  let invF : W →ₗ[B] (B ⊗[MvPolynomial (Fin p × σ) M] Ω[MvPolynomial (Fin p × σ) M ⁄ k]) :=
    invV.coprod invE
  have hto_tmul : ∀ (b : B) (P : MvPolynomial (Fin p × σ) M),
      toF (b ⊗ₜ[MvPolynomial (Fin p × σ) M]
        KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) P) = b • δ P := fun b P => by
    simp [toF, LinearMap.liftBaseChange_tmul]
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · refine LinearMap.ext fun ⟨v, c⟩ => ?_
    rw [show (v, c) = (v, 0) + (0, c) by ext <;> simp, map_add, LinearMap.id_apply]
    congr 1
    · refine v.induction_on (by change toF (invF 0) = 0; rw [map_zero, map_zero])
        (fun b ω => ?_)
        (fun u₁ u₂ h₁ h₂ => by
          rw [show (u₁ + u₂, (0 : (Fin p × σ) →₀ B)) = (u₁, 0) + (u₂, 0) by ext <;> simp,
            map_add, h₁, h₂])
      obtain ⟨ω, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective k M ω
      refine ω.induction_on (by
          rw [map_zero, TensorProduct.tmul_zero]
          change toF (invF 0) = 0
          rw [map_zero, map_zero])
        (fun m₁ m₂ => ?_)
        (fun u₁ u₂ h₁ h₂ => by
          rw [map_add, TensorProduct.tmul_add,
            show (b ⊗ₜ[M] (D k M).tensorProductTo u₁ + b ⊗ₜ[M] (D k M).tensorProductTo u₂,
                (0 : (Fin p × σ) →₀ B)) =
              (b ⊗ₜ[M] (D k M).tensorProductTo u₁, 0) + (b ⊗ₜ[M] (D k M).tensorProductTo u₂, 0) by
              ext <;> simp, map_add, h₁, h₂])
      simp only [LinearMap.comp_apply, invF, LinearMap.coprod_apply, map_zero, add_zero, invV,
        LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        Derivation.tensorProductTo_tmul, map_smul, KaehlerDifferential.map_D]
      have htmul :
          m₁ • ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
            KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M)
              (algebraMap M (MvPolynomial (Fin p × σ) M) m₂)) =
          ε m₁ • ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
            KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.C m₂)) := by
        rw [TensorProduct.smul_tmul']; rfl
      rw [htmul, map_smul, hto_tmul, smul_smul, one_smul]
      change (b * ε m₁) • δ (MvPolynomial.C m₂) = (b ⊗ₜ[M] (m₁ • KaehlerDifferential.D k M m₂), 0)
      rw [show δ (MvPolynomial.C m₂) = ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M m₂, 0) from
        barBottomDeriv_C ε p m₂]
      refine Prod.ext ?_ (by simp)
      change (b * ε m₁) • ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M m₂) =
        b ⊗ₜ[M] (m₁ • KaehlerDifferential.D k M m₂)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul]
      change (b * ε m₁) ⊗ₜ[M] _ = (ε m₁ * b) ⊗ₜ[M] _
      rw [mul_comm]
    · induction c using Finsupp.induction_linear with
      | zero => change toF (invF 0) = 0; rw [map_zero, map_zero]
      | add c₁ c₂ h₁ h₂ =>
        rw [show ((0 : B ⊗[M] Ω[M ⁄ k]), c₁ + c₂) = (0, c₁) + (0, c₂) by ext <;> simp, map_add,
          h₁, h₂]
      | single ls b =>
        simp only [LinearMap.comp_apply, invF, LinearMap.coprod_apply, map_zero, zero_add, invE,
          Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, hto_tmul]
        rw [show δ (MvPolynomial.X ls) = (0, Finsupp.single ls (1 : B)) from
          barBottomDeriv_X ε p ls]
        refine Prod.ext (by simp) ?_
        change b • Finsupp.single ls (1 : B) = Finsupp.single ls b
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · refine LinearMap.ext fun z => z.induction_on (by simp) (fun b ω => ?_)
      (fun u₁ u₂ h₁ h₂ => by simp [map_add, h₁, h₂])
    obtain ⟨ω, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective k _ ω
    refine ω.induction_on (by simp) (fun P₁ P₂ => ?_) (fun u₁ u₂ h₁ h₂ => by
      simp [TensorProduct.tmul_add, map_add, h₁, h₂])
    rw [Derivation.tensorProductTo_tmul, ← TensorProduct.smul_tmul]
    change invF (toF ((ψ P₁ * b) ⊗ₜ[_] KaehlerDifferential.D k _ P₂)) =
      (ψ P₁ * b) ⊗ₜ[_] KaehlerDifferential.D k _ P₂
    generalize ψ P₁ * b = b'
    rw [hto_tmul, map_smul,
      show b' ⊗ₜ[MvPolynomial (Fin p × σ) M] KaehlerDifferential.D k _ P₂ =
        b' • ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M] KaehlerDifferential.D k _ P₂) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    congr 1
    clear b' b P₁
    induction P₂ using MvPolynomial.induction_on with
    | C m =>
      rw [show δ (MvPolynomial.C m) = ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M m, 0) from
        barBottomDeriv_C ε p m]
      change invV ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M m) + invE 0 = _
      rw [map_zero, add_zero]
      simp only [invV, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
        KaehlerDifferential.map_D]
      rfl
    | add P Q hP hQ =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, hP, hQ]
    | mul_X P ls _ =>
      rw [Derivation.leibniz, map_add]
      change invF (ψ P • δ (MvPolynomial.X ls)) + invF (ψ (MvPolynomial.X ls) • δ P) = _
      have hX0 : ψ (MvPolynomial.X ls) = 0 := barEvalZero_X ε p ls
      rw [hX0, zero_smul, map_zero, add_zero, map_smul,
        show δ (MvPolynomial.X ls) = (0, Finsupp.single ls (1 : B)) from
          barBottomDeriv_X ε p ls]
      have hinvX : invF (0, Finsupp.single ls (1 : B)) =
          (1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
            KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.X ls) := by
        change invV 0 + invE (Finsupp.single ls (1 : B)) = _
        rw [map_zero, zero_add]
        simp [invE]
      rw [hinvX, Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
        ← TensorProduct.smul_tmul]
      change ψ P • ((1 : B) ⊗ₜ[_] _) =
        (ψ P * 1) ⊗ₜ[_] _ + (ψ (MvPolynomial.X ls) * 1) ⊗ₜ[_] _
      rw [hX0, zero_mul, TensorProduct.zero_tmul, add_zero, TensorProduct.smul_tmul', smul_eq_mul]

lemma barBottomEquiv_tmul_D_C {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) (m : M) :
    letI : Algebra M B := ε.toAlgebra
    letI : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
    barBottomEquiv (k := k) (σ := σ) ε p
      ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
        KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.C m)) =
      ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M m, 0) := by
  let : Algebra M B := ε.toAlgebra
  let : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
  change ((barBottomDeriv (k := k) (σ := σ) ε p).liftKaehlerDifferential.liftBaseChange B)
      ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
        KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.C m)) = _
  rw [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul]
  exact barBottomDeriv_C ε p m

lemma barBottomEquiv_tmul_D_X {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] (ε : M →ₐ[k] B) (p : ℕ) (ls : Fin p × σ) :
    letI : Algebra M B := ε.toAlgebra
    letI : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
    barBottomEquiv (k := k) (σ := σ) ε p
      ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
        KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.X ls)) =
      (0, Finsupp.single ls (1 : B)) := by
  let : Algebra M B := ε.toAlgebra
  let : Algebra (MvPolynomial (Fin p × σ) M) B := (barEvalZero (σ := σ) ε p).toAlgebra
  change ((barBottomDeriv (k := k) (σ := σ) ε p).liftKaehlerDifferential.liftBaseChange B)
      ((1 : B) ⊗ₜ[MvPolynomial (Fin p × σ) M]
        KaehlerDifferential.D k (MvPolynomial (Fin p × σ) M) (MvPolynomial.X ls)) = _
  rw [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul]
  exact barBottomDeriv_X ε p ls

private lemma barEvalZero_comp_barAlgFace {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] [Algebra (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M]
    (ε : M →ₐ[k] B)
    (hεX : ∀ s : σ, ε (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s)) = 0)
    (p : ℕ) (i : Fin (p + 2)) :
    (barEvalZero (σ := σ) ε p).comp (barAlgFace (k := k) σ M p i) =
      barEvalZero (σ := σ) ε (p + 1) := by
  apply MvPolynomial.algHom_ext'
  · ext m
    change barEvalZero (σ := σ) ε p (barAlgFace (k := k) σ M p i (MvPolynomial.C m)) =
      barEvalZero (σ := σ) ε (p + 1) (MvPolynomial.C m)
    have hC : barAlgFace (k := k) σ M p i (MvPolynomial.C m) = MvPolynomial.C m := by
      simp [barAlgFace]
    rw [hC, barEvalZero_C, barEvalZero_C]
  · intro ⟨l, s⟩
    simp only [AlgHom.comp_apply, barAlgFace, AlgHom.coe_restrictScalars',
      MvPolynomial.aeval_X, barEvalZero_X]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero]
      refine Fin.cases (by rw [Fin.cases_zero, map_zero])
        (fun l' => by rw [Fin.cases_succ, barEvalZero_X]) l
    · intro j
      simp only [Fin.cases_succ]
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.lastCases_last]
        refine Fin.lastCases (by rw [Fin.lastCases_last, barEvalZero_C, hεX])
          (fun l' => by rw [Fin.lastCases_castSucc, barEvalZero_X]) l
      · intro u
        rw [Fin.lastCases_castSucc, barEvalZero_X]

private lemma barAlg_row_exact {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] [Algebra (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M] [Module.Flat (MvPolynomial σ k) M]
    (ε : M →ₐ[k] B) (hε_surj : Function.Surjective ε)
    (hε_ker : ∀ m : M, ε m = 0 ↔
      m ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M))
    (q : ℕ) :
    let dRow : ∀ p : ℕ,
        (iterFree k (MvPolynomial (Fin (p + 1) × σ) M) q →₀ B) →ₗ[B]
          (iterFree k (MvPolynomial (Fin p × σ) M) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeMap (barAlgFace (k := k) σ M p i) q)
    let εRow : (iterFree k (MvPolynomial (Fin 0 × σ) M) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeMap (barEvalZero (σ := σ) ε 0) q)
    Function.Surjective εRow ∧ Function.Exact (dRow 0) εRow ∧
      (∀ p : ℕ, Function.Exact (dRow (p + 1)) (dRow p)) := by
  classical
  let Q : ℕ → Type := fun p => MvPolynomial (Fin p × σ) M
  let eAug : barAugMod (k := k) σ M ≃ B :=
    Equiv.ofBijective
      (Quotient.lift (⇑ε) (fun a b hab => by
        have hsub : a - b ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M) :=
          (Submodule.quotientRel_def _).mp hab
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (hε_ker _).mpr hsub)))
      ⟨fun c₁ c₂ h => by
          obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
          obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
          rw [Submodule.Quotient.eq]
          exact (hε_ker _).mp (by rw [map_sub, sub_eq_zero]; exact h),
       fun b => by
          obtain ⟨m, rfl⟩ := hε_surj b
          exact ⟨Submodule.Quotient.mk m, rfl⟩⟩
  let eCoeff : ∀ p : ℕ, Q p ≃ barMod σ M p := fun _ =>
    ⟨AddMonoidAlgebra.coeff, AddMonoidAlgebra.ofCoeff, fun _ => rfl, fun _ => rfl⟩
  have hε0 : ∀ x : Q 0, eAug (barAug (k := k) σ M (eCoeff 0 x)) = barEvalZero (σ := σ) ε 0 x := by
    intro x
    let m₀ : M := AddMonoidAlgebra.coeff x 0
    have hx : x = MvPolynomial.C m₀ := by
      have hxc : AddMonoidAlgebra.coeff x = Finsupp.single 0 m₀ := by
        refine Finsupp.ext fun ν => ?_
        have hν : ν = 0 := Finsupp.ext fun ⟨l, _⟩ => l.elim0
        subst hν; simp [m₀]
      change AddMonoidAlgebra.ofCoeff (AddMonoidAlgebra.coeff x) =
        AddMonoidAlgebra.ofCoeff (Finsupp.single 0 m₀)
      exact congrArg AddMonoidAlgebra.ofCoeff hxc
    conv_rhs => rw [hx]
    change ε m₀ = barEvalZero (σ := σ) ε 0 (MvPolynomial.C m₀)
    rw [barEvalZero_C]
  obtain ⟨h1, h2, h3⟩ := barMod_iterFree_exact_of_flat (k := k) (B := B) σ M q
  have hlmap_bij : ∀ {U V : Type} (e : U ≃ V),
      Function.Bijective (Finsupp.lmapDomain B B (iterFreeFun (k := k) e q)) := by
    intro U V e
    have hL : (Finsupp.lmapDomain B B (iterFreeFun (k := k) e.symm q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) e q)) = LinearMap.id := by
      refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, LinearMap.id_apply]
      rw [← Function.comp_apply (f := iterFreeFun e.symm q), ← iterFreeFun_comp]
      have : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
      rw [this, iterFreeFun_id, id_eq]
    have hR : (Finsupp.lmapDomain B B (iterFreeFun (k := k) e q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) e.symm q)) = LinearMap.id := by
      refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, LinearMap.id_apply]
      rw [← Function.comp_apply (f := iterFreeFun e q), ← iterFreeFun_comp]
      have : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
      rw [this, iterFreeFun_id, id_eq]
    exact ⟨Function.LeftInverse.injective
        (g := Finsupp.lmapDomain B B (iterFreeFun (k := k) e.symm q))
        (fun t => by simpa using LinearMap.congr_fun hL t),
      Function.RightInverse.surjective
        (g := Finsupp.lmapDomain B B (iterFreeFun (k := k) e.symm q))
        (fun t => by simpa using LinearMap.congr_fun hR t)⟩
  have hcomp_lmap : ∀ {U V W : Type} (g : V → W) (f : U → V),
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) g q)).comp
        (Finsupp.lmapDomain B B (iterFreeFun (k := k) f q)) =
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (g ∘ f) q) := by
    intro U V W g f
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp [iterFreeFun_comp]
  let eC : ∀ p : ℕ, (iterFree k (Q p) q →₀ B) →ₗ[B] (iterFree k (barMod σ M p) q →₀ B) :=
    fun p => Finsupp.lmapDomain B B (iterFreeFun (k := k) (eCoeff p) q)
  let eA : (iterFree k (barAugMod (k := k) σ M) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
    Finsupp.lmapDomain B B (iterFreeFun (k := k) eAug q)
  have hface_compat : ∀ (p : ℕ) (i : Fin (p + 2)),
      (eC p).comp (Finsupp.lmapDomain B B (iterFreeMap (barAlgFace (k := k) σ M p i) q)) =
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M p i)) q)).comp
        (eC (p + 1)) := by
    intro p i
    simp only [eC, iterFreeMap_coe]
    rw [hcomp_lmap, hcomp_lmap]
    congr 1
    exact congrArg (fun f => iterFreeFun (k := k) f q)
      (funext fun P => barAlgFace_coeff_eq_barFace (k := k) σ M p i P)
  have hd_compat : ∀ (p : ℕ) (x : iterFree k (Q (p + 1)) q →₀ B),
      eC p ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeMap (barAlgFace (k := k) σ M p i) q)) x) =
      (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barFace (k := k) σ M p i)) q))
        (eC (p + 1) x) := by
    intro p x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact LinearMap.congr_fun (hface_compat p i) x
  have hε_compat : ∀ x : iterFree k (Q 0) q →₀ B,
      Finsupp.lmapDomain B B (iterFreeMap (barEvalZero (σ := σ) ε 0) q) x =
      eA (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M)) q) (eC 0 x)) := by
    intro x
    change Finsupp.lmapDomain B B (iterFreeMap (barEvalZero (σ := σ) ε 0) q) x =
      (eA.comp ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(barAug (k := k) σ M)) q)).comp
        (eC 0))) x
    simp only [eA, eC, iterFreeMap_coe]
    rw [hcomp_lmap, hcomp_lmap]
    congr 2
    exact congrArg (fun f => iterFreeFun (k := k) f q) (funext hε0).symm
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨y₁, rfl⟩ := (hlmap_bij eAug).2 y
    obtain ⟨x₁, rfl⟩ := h1 y₁
    obtain ⟨x, rfl⟩ := (hlmap_bij (eCoeff 0)).2 x₁
    exact ⟨x, hε_compat x⟩
  · intro x
    rw [hε_compat x]
    have hinjA := (hlmap_bij eAug).1
    rw [show eA _ = 0 ↔ _ from
      ⟨fun h => hinjA (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩,
      h2 (eC 0 x)]
    constructor
    · rintro ⟨v₁, hv₁⟩
      obtain ⟨v, rfl⟩ := (hlmap_bij (eCoeff 1)).2 v₁
      refine ⟨v, (hlmap_bij (eCoeff 0)).1 ?_⟩
      rw [hd_compat 0 v, hv₁]
    · rintro ⟨v, rfl⟩
      exact ⟨eC 1 v, (hd_compat 0 v).symm⟩
  · intro p x
    dsimp only
    have hinj := (hlmap_bij (eCoeff p)).1
    let dx := (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeMap (barAlgFace (k := k) σ M p i) q)) x
    change dx = 0 ↔ _
    rw [show dx = 0 ↔ eC p dx = 0 from
      ⟨fun h => by rw [h, map_zero], fun h => hinj (h.trans (map_zero _).symm)⟩,
      hd_compat p x, h3 p (eC (p + 1) x)]
    constructor
    · rintro ⟨v₁, hv₁⟩
      obtain ⟨v, rfl⟩ := (hlmap_bij (eCoeff (p + 2))).2 v₁
      refine ⟨v, (hlmap_bij (eCoeff (p + 1))).1 ?_⟩
      rw [hd_compat (p + 1) v, hv₁]
    · rintro ⟨v, rfl⟩
      exact ⟨eC (p + 2) v, (hd_compat (p + 1) v).symm⟩

private lemma barBottomEquiv_compat_barAlgFace {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] [Algebra (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M]
    (ε : M →ₐ[k] B)
    (hεX : ∀ s : σ, ε (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s)) = 0)
    (p : ℕ) (x : iterFree k (MvPolynomial (Fin (p + 1) × σ) M) 0 →₀ B) :
    letI : Algebra M B := ε.toAlgebra
    let v : σ → (B ⊗[M] Ω[M ⁄ k]) := fun s =>
      (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s))
    (barBottomEquiv (k := k) (σ := σ) ε p)
      (cotangentAugBase (barEvalZero (σ := σ) ε p)
        ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeMap (barAlgFace (k := k) σ M p i) 0)) x)) =
    barBottomDiff B v p
      ((barBottomEquiv (k := k) (σ := σ) ε (p + 1))
        (cotangentAugBase (barEvalZero (σ := σ) ε (p + 1)) x)) := by
  let : Algebra M B := ε.toAlgebra
  let Q : ℕ → Type := fun n => MvPolynomial (Fin n × σ) M
  let ψ : ∀ n : ℕ, Q n →ₐ[k] B := fun n => barEvalZero (σ := σ) ε n
  let v : σ → (B ⊗[M] Ω[M ⁄ k]) := fun s =>
    (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s))
  have hψd := barEvalZero_comp_barAlgFace (k := k) ε hεX
  let : Algebra (Q p) B := (ψ p).toAlgebra
  let : Algebra (Q (p + 1)) B := (ψ (p + 1)).toAlgebra
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    dsimp only
    rw [map_add, map_add, map_add, map_add, map_add, map_add, h₁, h₂]
  | single P b =>
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, barBottomDiff]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, iterFreeMap,
      cotangentAugBase, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsmul : ∀ (n : ℕ) (R : Q n),
        letI : Algebra (Q n) B := (ψ n).toAlgebra
        barBottomEquiv (k := k) (σ := σ) ε n (b ⊗ₜ[Q n] KaehlerDifferential.D k (Q n) R) =
        b • barBottomEquiv (k := k) (σ := σ) ε n
          ((1 : B) ⊗ₜ[Q n] KaehlerDifferential.D k (Q n) R) := by
      intro n R
      let : Algebra (Q n) B := (ψ n).toAlgebra
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul p, hsmul (p + 1), map_smul]
    congr 1
    clear b hsmul
    induction P using MvPolynomial.induction_on with
    | C m =>
      have hC : barAlgFace (k := k) σ M p i (MvPolynomial.C m) = MvPolynomial.C m := by
        simp [barAlgFace]
      rw [hC, barBottomEquiv_tmul_D_C, barBottomEquiv_tmul_D_C]
      simp [barBottomFace]
    | add P₁ P₂ h₁ h₂ =>
      let : Algebra (Q p) B := (ψ p).toAlgebra
      let : Algebra (Q (p + 1)) B := (ψ (p + 1)).toAlgebra
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        map_add, map_add, map_add, h₁, h₂]
    | mul_X P ls _ =>
      let : Algebra (Q p) B := (ψ p).toAlgebra
      let : Algebra (Q (p + 1)) B := (ψ (p + 1)).toAlgebra
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, TensorProduct.tmul_add,
        TensorProduct.tmul_add, map_add, map_add, map_add]
      have hX0 : ψ (p + 1) (MvPolynomial.X ls) = 0 := barEvalZero_X ε (p + 1) ls
      have hdX0 : ψ p (barAlgFace (k := k) σ M p i (MvPolynomial.X ls)) = 0 := by
        rw [← AlgHom.comp_apply, hψd, hX0]
      have hsmul_t : ∀ (n : ℕ) (R₁ R₂ : Q n),
          letI : Algebra (Q n) B := (ψ n).toAlgebra
          (1 : B) ⊗ₜ[Q n] (R₁ • KaehlerDifferential.D k (Q n) R₂) =
          ψ n R₁ • ((1 : B) ⊗ₜ[Q n] KaehlerDifferential.D k (Q n) R₂) := by
        intro n R₁ R₂
        let : Algebra (Q n) B := (ψ n).toAlgebra
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        rfl
      rw [hsmul_t p, hsmul_t p, hsmul_t (p + 1), hsmul_t (p + 1), hX0, hdX0,
        zero_smul, zero_smul, map_zero, map_zero, map_zero, add_zero, add_zero,
        map_smul, map_smul, map_smul, show ψ p (barAlgFace (k := k) σ M p i P) = ψ (p + 1) P by
          rw [← AlgHom.comp_apply, hψd]]
      congr 1
      rw [barBottomEquiv_tmul_D_X]
      rcases ls with ⟨l₀, s₀⟩
      refine Fin.cases ?_ ?_ i
      · simp only [barAlgFace, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X, Fin.cases_zero,
          barBottomFace, LinearMap.coprod_apply, map_zero, zero_add, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, one_smul]
        refine Fin.cases ?_ ?_ l₀
        · simp
        · intro l'; exact barBottomEquiv_tmul_D_X ε p (l', s₀)
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [barAlgFace, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X, Fin.cases_succ,
            Fin.lastCases_last, barBottomFace, LinearMap.coprod_apply, map_zero, zero_add,
            Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
          refine Fin.lastCases ?_ ?_ l₀
          · rw [Fin.lastCases_last, Fin.lastCases_last]
            exact barBottomEquiv_tmul_D_C ε p _
          · intro l'
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
            exact barBottomEquiv_tmul_D_X ε p (l', s₀)
        · intro u
          simp only [barAlgFace, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X, Fin.cases_succ,
            Fin.lastCases_castSucc, barBottomFace, LinearMap.coprod_apply, map_zero, zero_add,
            LinearMap.comp_apply, LinearMap.inr_apply, Finsupp.lmapDomain_apply,
            Finsupp.mapDomain_single, Prod.map_apply, id_eq]
          exact barBottomEquiv_tmul_D_X ε p (barMergeFin p u l₀, s₀)

/-- Master flat-bar cotangent transfer theorem: if `M` is a flat `MvPolynomial σ k`-algebra,
`ε : M →ₐ[k] B` is surjective with kernel `barAugIdeal σ • ⊤`, every bar term
`Q_p = MvPolynomial (Fin p × σ) M` satisfies `CotangentComplexQuasiIsoToKaehler k Q_p` and has
projective `Ω[Q_p⁄k]`, and the images `v_s = 1 ⊗ₜ D(algebraMap (X s))` in `B ⊗[M] Ω[M⁄k]` are
`B`-linearly independent, then `CotangentComplexQuasiIsoToKaehler k B`. -/
lemma cotangentQuasiIso_of_bar_flat {B M σ : Type} [CommRing B] [Algebra k B]
    [CommRing M] [Algebra k M] [Algebra (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M] [Module.Flat (MvPolynomial σ k) M]
    (ε : M →ₐ[k] B) (hε_surj : Function.Surjective ε)
    (hε_ker : ∀ m : M, ε m = 0 ↔
      m ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M))
    (hQ : ∀ p : ℕ, CotangentComplexQuasiIsoToKaehler k (MvPolynomial (Fin p × σ) M))
    (hproj : ∀ p : ℕ, Module.Projective (MvPolynomial (Fin p × σ) M)
      Ω[MvPolynomial (Fin p × σ) M ⁄ k])
    (hv : letI : Algebra M B := ε.toAlgebra
      ∀ c : σ →₀ B,
        c.sum (fun s b => b • ((1 : B) ⊗ₜ[M]
          KaehlerDifferential.D k M (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s)))) = 0 →
        c = 0) :
    CotangentComplexQuasiIsoToKaehler k B := by
  let : Algebra M B := ε.toAlgebra
  let v : σ → (B ⊗[M] Ω[M ⁄ k]) := fun s =>
    (1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s))
  have hεX : ∀ s : σ, ε (algebraMap (MvPolynomial σ k) M (MvPolynomial.X s)) = 0 := by
    intro s
    rw [hε_ker]
    have hXmem : MvPolynomial.X s ∈ barAugIdeal (k := k) σ := by
      rw [barAugIdeal, RingHom.mem_ker, MvPolynomial.constantCoeff_X]
    simpa [Algebra.smul_def] using
      Submodule.smul_mem_smul hXmem (Submodule.mem_top : (1 : M) ∈ ⊤)
  exact simplicialAlg_cotangent_transfer (k := k)
    (Q := fun p => MvPolynomial (Fin p × σ) M)
    (barAlgFace (k := k) σ M) (barEvalZero (σ := σ) ε 0) (barEvalZero (σ := σ) ε) rfl
    (barEvalZero_comp_barAlgFace (k := k) ε hεX) hQ hproj
    (K := fun p => (B ⊗[M] Ω[M ⁄ k]) × ((Fin p × σ) →₀ B))
    (barBottomDiff B v) (barBottomEquiv (k := k) (σ := σ) ε)
    (barAlg_row_exact (k := k) ε hε_surj hε_ker)
    (barBottomEquiv_compat_barAlgFace (k := k) ε hεX)
    (barBottomDiff_exact v hv)

end BarResolution

/-! ### Part C: Smooth algebras over a field satisfy `CotangentComplexQuasiIsoToKaehler` -/

section SmoothCotangent

private lemma barAugIdeal_eq_span_X {k σ : Type} [CommRing k] :
    barAugIdeal (k := k) σ = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k)) := by
  apply le_antisymm
  · intro p hp
    have hsub : ∀ q : MvPolynomial σ k,
        q - MvPolynomial.C (MvPolynomial.constantCoeff q) ∈
          Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, map_add]
        have : q₁ + q₂ - (MvPolynomial.C (MvPolynomial.constantCoeff q₁) +
            MvPolynomial.C (MvPolynomial.constantCoeff q₂)) =
            (q₁ - MvPolynomial.C (MvPolynomial.constantCoeff q₁)) +
            (q₂ - MvPolynomial.C (MvPolynomial.constantCoeff q₂)) := by ring
        rw [this]
        exact Ideal.add_mem _ h₁ h₂
      | mul_X q s _ =>
        rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ q (Ideal.subset_span ⟨s, rfl⟩)
    have h0 : MvPolynomial.constantCoeff p = 0 := RingHom.mem_ker.mp hp
    simpa [h0] using hsub p
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    change MvPolynomial.constantCoeff (MvPolynomial.X s : MvPolynomial σ k) = 0
    exact MvPolynomial.constantCoeff_X (R := k) s

private lemma barAugIdeal_smul_top_eq_span {k σ M : Type} [CommRing k] [CommRing M] [Algebra k M]
    [Algebra (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M] :
    ((barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M) :
        Submodule (MvPolynomial σ k) M) : Set M) =
      (Ideal.span (Set.range fun s : σ =>
        algebraMap (MvPolynomial σ k) M (MvPolynomial.X s)) : Set M) := by
  ext m
  change m ∈ barAugIdeal (k := k) σ • (⊤ : Submodule (MvPolynomial σ k) M) ↔
    m ∈ Ideal.span (Set.range fun s : σ => algebraMap (MvPolynomial σ k) M (MvPolynomial.X s))
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr x _
      rw [barAugIdeal_eq_span_X] at hr
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_right x _ ?_
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
          rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun c a _ ha => by
          rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hr
      rintro _ ⟨s, rfl⟩
      exact Ideal.subset_span ⟨s, rfl⟩
    · intro x₁ x₂ h₁ h₂; exact Ideal.add_mem _ h₁ h₂
  · intro hm
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb) ?_ hm
    · rintro _ ⟨s, rfl⟩
      have hX : (MvPolynomial.X s : MvPolynomial σ k) ∈ barAugIdeal (k := k) σ := by
        rw [barAugIdeal, RingHom.mem_ker, MvPolynomial.constantCoeff_X]
      simpa [Algebra.smul_def] using
        Submodule.smul_mem_smul hX (Submodule.mem_top : (1 : M) ∈ ⊤)
    · intro c a _ ha
      refine Submodule.smul_induction_on ha ?_ ?_
      · intro r hr x _
        have : c • (r • x) = r • (c * x) := by
          rw [smul_eq_mul, Algebra.smul_def, Algebra.smul_def, mul_left_comm]
        rw [this]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro x₁ x₂ h₁ h₂
        rw [smul_add]
        exact Submodule.add_mem _ h₁ h₂

/-- For `M = Localization.Away g` of a `k`-algebra `A`, `mapBaseChange k A M : M ⊗[A] Ω[A⁄k] →
Ω[M⁄k]`
is an isomorphism of `M`-modules. -/
private noncomputable def kaehlerLocalizationAwayEquiv {k A : Type} [CommRing k] [CommRing A]
    [Algebra k A] (g : A) :
    (Localization.Away g ⊗[A] Ω[A ⁄ k]) ≃ₗ[Localization.Away g] Ω[Localization.Away g ⁄ k] := by
  let M := Localization.Away g
  have hdim0 : Algebra.IsStandardSmoothOfRelativeDimension 0 A M :=
    (Algebra.SubmersivePresentation.localizationAway (S := M) g).isStandardSmoothOfRelativeDimension
      (Algebra.Presentation.localizationAway_dimension_zero (S := M) g)
  have hssH1 : Subsingleton (Algebra.H1Cotangent A M) := by
    haveI : Algebra.IsStandardSmooth A M := hdim0.isStandardSmooth
    exact inferInstance
  have hssOm : Subsingleton Ω[M ⁄ A] := inferInstance
  refine LinearEquiv.ofBijective (KaehlerDifferential.mapBaseChange k A M) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A M x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  · intro y
    have hy0 : KaehlerDifferential.map k A M M y = 0 := Subsingleton.elim _ _
    exact (KaehlerDifferential.exact_mapBaseChange_map k A M y).mp hy0

/-- Base-changing `kaehlerLocalizationAwayEquiv` along `ε : Localization.Away g →ₐ[k] B`. -/
private noncomputable def tensorKaehlerLocalizationAwayEquiv {k A B : Type} [CommRing k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (g : A)
    (ε : Localization.Away g →ₐ[k] B) :
    letI : Algebra (Localization.Away g) B := ε.toAlgebra
    letI : Algebra A B := (ε.comp (IsScalarTower.toAlgHom k A (Localization.Away g))).toAlgebra
    (B ⊗[Localization.Away g] Ω[Localization.Away g ⁄ k]) ≃ₗ[B] (B ⊗[A] Ω[A ⁄ k]) := by
  let : Algebra (Localization.Away g) B := ε.toAlgebra
  let : Algebra A B := (ε.comp (IsScalarTower.toAlgHom k A (Localization.Away g))).toAlgebra
  haveI : IsScalarTower A (Localization.Away g) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (kaehlerLocalizationAwayEquiv (k := k) g).symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.Away g) B B Ω[A ⁄ k])

private lemma tensorKaehlerLocalizationAwayEquiv_tmul_D_algebraMap {k A B : Type} [CommRing k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (g : A)
    (ε : Localization.Away g →ₐ[k] B) (b : B) (a : A) :
    letI : Algebra (Localization.Away g) B := ε.toAlgebra
    letI : Algebra A B := (ε.comp (IsScalarTower.toAlgHom k A (Localization.Away g))).toAlgebra
    tensorKaehlerLocalizationAwayEquiv (k := k) g ε
      (b ⊗ₜ[Localization.Away g]
        KaehlerDifferential.D k (Localization.Away g) (algebraMap A (Localization.Away g) a)) =
      b ⊗ₜ[A] KaehlerDifferential.D k A a := by
  let : Algebra (Localization.Away g) B := ε.toAlgebra
  let : Algebra A B := (ε.comp (IsScalarTower.toAlgHom k A (Localization.Away g))).toAlgebra
  haveI : IsScalarTower A (Localization.Away g) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsymm : (kaehlerLocalizationAwayEquiv (k := k) g).symm
      (KaehlerDifferential.D k (Localization.Away g) (algebraMap A (Localization.Away g) a)) =
      (1 : Localization.Away g) ⊗ₜ[A] KaehlerDifferential.D k A a := by
    apply (kaehlerLocalizationAwayEquiv (k := k) g).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    change KaehlerDifferential.mapBaseChange k A (Localization.Away g)
      ((1 : Localization.Away g) ⊗ₜ[A] KaehlerDifferential.D k A a) = _
    simp [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  simp only [tensorKaehlerLocalizationAwayEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, hsymm,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
  rw [one_smul]

/-- Base-change equivalence `B ⊗[MvPolynomial τ k] Ω[MvPolynomial τ k ⁄ k] ≃ₗ[B] (τ →₀ B)`. -/
private noncomputable def tensorKaehlerMvPolynomialEquiv {k τ B : Type} [CommRing k]
    [CommRing B] [Algebra k B] (φ : MvPolynomial τ k →ₐ[k] B) :
    letI : Algebra (MvPolynomial τ k) B := φ.toAlgebra
    (B ⊗[MvPolynomial τ k] Ω[MvPolynomial τ k ⁄ k]) ≃ₗ[B] (τ →₀ B) := by
  classical
  let : Algebra (MvPolynomial τ k) B := φ.toAlgebra
  let e1 : (B ⊗[MvPolynomial τ k] Ω[MvPolynomial τ k ⁄ k]) ≃ₗ[B]
      (B ⊗[MvPolynomial τ k] (τ →₀ MvPolynomial τ k)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (KaehlerDifferential.mvPolynomialEquiv k τ)
  let toF : (B ⊗[MvPolynomial τ k] (τ →₀ MvPolynomial τ k)) →ₗ[B] (τ →₀ B) :=
    (Finsupp.mapRange.linearMap (Algebra.linearMap (MvPolynomial τ k) B)).liftBaseChange B
  let invF : (τ →₀ B) →ₗ[B] (B ⊗[MvPolynomial τ k] (τ →₀ MvPolynomial τ k)) :=
    Finsupp.lsum B fun t => LinearMap.toSpanSingleton B _
      ((1 : B) ⊗ₜ[MvPolynomial τ k] Finsupp.single t (1 : MvPolynomial τ k))
  let e2 : (B ⊗[MvPolynomial τ k] (τ →₀ MvPolynomial τ k)) ≃ₗ[B] (τ →₀ B) :=
    LinearEquiv.ofLinearMap toF invF
      (by
        refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
        simp [toF, invF, LinearMap.liftBaseChange_tmul])
      (by
        refine LinearMap.ext fun z => z.induction_on (by simp) (fun b f => ?_)
          (fun u v hu hv => by simp [map_add, hu, hv])
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
        | single t p =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF,
            LinearMap.liftBaseChange_tmul, Finsupp.mapRange.linearMap_apply,
            Finsupp.mapRange_single, Algebra.linearMap_apply, Finsupp.smul_single,
            Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul, mul_comm,
            ← Algebra.smul_def, TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one])
  exact e1.trans e2

private lemma tensorKaehlerMvPolynomialEquiv_tmul_D_apply {k τ B : Type} [CommRing k]
    [CommRing B] [Algebra k B] (φ : MvPolynomial τ k →ₐ[k] B) (b : B)
    (P : MvPolynomial τ k) (t : τ) :
    letI : Algebra (MvPolynomial τ k) B := φ.toAlgebra
    tensorKaehlerMvPolynomialEquiv (k := k) φ
      (b ⊗ₜ[MvPolynomial τ k] KaehlerDifferential.D k (MvPolynomial τ k) P) t =
      b * φ (MvPolynomial.pderiv t P) := by
  classical
  let : Algebra (MvPolynomial τ k) B := φ.toAlgebra
  have hrepr : KaehlerDifferential.mvPolynomialEquiv k τ
      (KaehlerDifferential.D k (MvPolynomial τ k) P) t = MvPolynomial.pderiv t P :=
    KaehlerDifferential.mvPolynomialBasis_repr_apply k τ P t
  simp only [tensorKaehlerMvPolynomialEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  change (b • (KaehlerDifferential.mvPolynomialEquiv k τ
      (KaehlerDifferential.D k (MvPolynomial τ k) P)).mapRange (⇑φ) (map_zero _)) t = _
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, hrepr, smul_eq_mul]

private lemma tensorKaehlerMvPolynomialEquiv_tmul_D_X {k τ B : Type} [CommRing k]
    [CommRing B] [Algebra k B] (φ : MvPolynomial τ k →ₐ[k] B) (b : B) (t : τ) :
    letI : Algebra (MvPolynomial τ k) B := φ.toAlgebra
    tensorKaehlerMvPolynomialEquiv (k := k) φ
      (b ⊗ₜ[MvPolynomial τ k] KaehlerDifferential.D k (MvPolynomial τ k) (MvPolynomial.X t)) =
      Finsupp.single t b := by
  classical
  let : Algebra (MvPolynomial τ k) B := φ.toAlgebra
  refine Finsupp.ext fun u => ?_
  rw [tensorKaehlerMvPolynomialEquiv_tmul_D_apply, MvPolynomial.pderiv_X, Pi.single_apply,
    Finsupp.single_apply]
  by_cases h : t = u
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Flatness of an integral domain over `MvPolynomial Unit k` from injectivity of `algebraMap`. -/
private lemma flat_mvPolynomial_unit_of_injective {k M : Type} [Field k] [CommRing M] [IsDomain M]
    [Algebra k M] [Algebra (MvPolynomial Unit k) M] [IsScalarTower k (MvPolynomial Unit k) M]
    (hinj : Function.Injective (algebraMap (MvPolynomial Unit k) M)) :
    Module.Flat (MvPolynomial Unit k) M := by
  let eU : Polynomial k ≃ₐ[k] MvPolynomial Unit k := (MvPolynomial.uniqueAlgEquiv k Unit).symm
  haveI : IsPrincipalIdealRing (MvPolynomial Unit k) :=
    IsPrincipalIdealRing.of_surjective eU.toRingHom eU.surjective
  haveI : Module.IsTorsionFree (MvPolynomial Unit k) M :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun r m hrm => by
      rw [Algebra.smul_def] at hrm
      rcases mul_eq_zero.mp hrm with h1 | h2
      · left; exact hinj (h1.trans (map_zero _).symm)
      · right; exact h2
  exact inferInstance

/-- **App 1**: Every basic localization `Localization.Away g` of a polynomial algebra over a field
`k`
satisfies `CotangentComplexQuasiIsoToKaehler k (Localization.Away g)`. -/
lemma cotangentQuasiIso_localization_mvPolynomial {k τ : Type} [Field k]
    (g : MvPolynomial τ k) :
    CotangentComplexQuasiIsoToKaehler k (Localization.Away g) := by
  classical
  by_cases hg : g = 0
  · subst hg
    have hss : Subsingleton (Localization.Away (0 : MvPolynomial τ k)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : MvPolynomial τ k)) ⟨1, pow_one 0⟩
    exact cotangentQuasiIso_of_subsingleton (k := k) (A := Localization.Away (0 : MvPolynomial τ k))
  let B := Localization.Away g
  let M := MvPolynomial (Option τ) k
  let R := MvPolynomial Unit k
  let f : M := MvPolynomial.rename some g * MvPolynomial.X none - 1
  let φ : R →ₐ[k] M := MvPolynomial.aeval (fun _ : Unit => f)
  let : Algebra R M := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k R M := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k M c = φ (MvPolynomial.C c)
    exact (MvPolynomial.aeval_C _ c).symm
  -- Flatness of `M` over `R ≃ₐ[k] Polynomial k` via `flat_mvPolynomial_unit_of_injective`.
  have hφ_inj : Function.Injective φ := by
    let K := FractionRing (MvPolynomial τ k)
    have hgK : algebraMap (MvPolynomial τ k) K g ≠ 0 := fun h =>
      hg (IsFractionRing.injective (MvPolynomial τ k) K (h.trans (map_zero _).symm))
    let ψ : M →ₐ[k] Polynomial K :=
      MvPolynomial.aeval (Option.elim'
        (Polynomial.C (algebraMap (MvPolynomial τ k) K g)⁻¹ * (Polynomial.X + 1))
        (fun t => Polynomial.C (algebraMap (MvPolynomial τ k) K (MvPolynomial.X t))))
    have hψ_rename : ∀ p : MvPolynomial τ k,
        ψ (MvPolynomial.rename some p) = Polynomial.C (algebraMap (MvPolynomial τ k) K p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C, show ψ (MvPolynomial.C c) = algebraMap k (Polynomial K) c from
          MvPolynomial.aeval_C _ c]
        change Polynomial.C (algebraMap k K c) =
          Polynomial.C (algebraMap (MvPolynomial τ k) K (MvPolynomial.C c))
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p t hp =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, hp, show ψ (MvPolynomial.X (some t)) =
          Polynomial.C (algebraMap (MvPolynomial τ k) K (MvPolynomial.X t)) from
            MvPolynomial.aeval_X _ (some t), ← Polynomial.C_mul, ← map_mul]
    have hψf : ψ f = Polynomial.X := by
      rw [show f = MvPolynomial.rename some g * MvPolynomial.X none - 1 from rfl, map_sub,
        map_mul, map_one, hψ_rename, show ψ (MvPolynomial.X none) =
          Polynomial.C (algebraMap (MvPolynomial τ k) K g)⁻¹ * (Polynomial.X + 1) from
            MvPolynomial.aeval_X _ none,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ hgK, map_one, one_mul, add_sub_cancel_right]
    let eU : Polynomial k ≃ₐ[k] R := (MvPolynomial.uniqueAlgEquiv k Unit).symm
    have heU_X : eU Polynomial.X = MvPolynomial.X () := by
      apply (MvPolynomial.uniqueAlgEquiv k Unit).injective
      simp [eU]
    have hcomp : ψ.comp (φ.comp eU.toAlgHom) = Polynomial.mapAlgHom (Algebra.ofId k K) := by
      apply Polynomial.algHom_ext
      change ψ (φ (eU Polynomial.X)) = Polynomial.map (Algebra.ofId k K).toRingHom Polynomial.X
      rw [heU_X, show φ (MvPolynomial.X ()) = f from MvPolynomial.aeval_X _ (), hψf,
        Polynomial.map_X]
    have hmap_inj : Function.Injective (Polynomial.mapAlgHom (Algebra.ofId k K)) :=
      Polynomial.map_injective _ (RingHom.injective (Algebra.ofId k K).toRingHom)
    have hφe_inj : Function.Injective (φ.comp eU.toAlgHom) :=
      Function.Injective.of_comp (f := ψ) (by rw [← AlgHom.coe_comp, hcomp]; exact hmap_inj)
    intro r₁ r₂ hr
    have := hφe_inj (show (φ.comp eU.toAlgHom) (eU.symm r₁) = (φ.comp eU.toAlgHom) (eU.symm r₂) by
      simpa using hr)
    exact eU.symm.injective this
  haveI hflat : Module.Flat R M := flat_mvPolynomial_unit_of_injective hφ_inj
  -- Surjective `ε : M →ₐ[k] B` via `optionEquivLeft` + `AdjoinRoot.mk` + `awayEquivAdjoin.symm`.
  let eOpt : M ≃ₐ[k] Polynomial (MvPolynomial τ k) := MvPolynomial.optionEquivLeft k τ
  have heOpt_rename : ∀ p : MvPolynomial τ k,
      eOpt (MvPolynomial.rename some p) = Polynomial.C p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C]
      exact MvPolynomial.optionEquivLeft_C k τ c
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p t hp =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, hp, MvPolynomial.optionEquivLeft_X_some,
        ← Polynomial.C_mul]
  have heOpt_f : eOpt f = Polynomial.C g * Polynomial.X - 1 := by
    rw [show f = MvPolynomial.rename some g * MvPolynomial.X none - 1 from rfl, map_sub, map_mul,
      map_one, heOpt_rename]
    exact congrArg (fun u => Polynomial.C g * u - 1) (MvPolynomial.optionEquivLeft_X_none k τ)
  let ε : M →ₐ[k] B :=
    (((Localization.awayEquivAdjoin g).symm.restrictScalars k).toAlgHom.comp
      ((AdjoinRoot.mkₐ (Polynomial.C g * Polynomial.X - 1)).restrictScalars k)).comp
        eOpt.toAlgHom
  have hε_surj : Function.Surjective ε :=
    ((Localization.awayEquivAdjoin g).symm.surjective.comp AdjoinRoot.mk_surjective).comp
      eOpt.surjective
  have hε_ker : ∀ m : M, ε m = 0 ↔
      m ∈ barAugIdeal (k := k) Unit • (⊤ : Submodule R M) := by
    intro m
    have h1 : ε m = 0 ↔ AdjoinRoot.mk (Polynomial.C g * Polynomial.X - 1) (eOpt m) = 0 := by
      change (Localization.awayEquivAdjoin g).symm
          (AdjoinRoot.mk (Polynomial.C g * Polynomial.X - 1) (eOpt m)) = 0 ↔ _
      exact ⟨fun h => (Localization.awayEquivAdjoin g).symm.injective (h.trans (map_zero _).symm),
        fun h => by rw [h, map_zero]⟩
    rw [h1, AdjoinRoot.mk_eq_zero, ← heOpt_f]
    have hdiv : eOpt f ∣ eOpt m ↔ m ∈ Ideal.span {f} := by
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨eOpt.symm q, eOpt.injective ?_⟩
        rw [map_mul, AlgEquiv.apply_symm_apply, hq]
      · rintro ⟨q, rfl⟩
        exact ⟨eOpt q, map_mul eOpt f q⟩
    rw [hdiv]
    have hspan : ((barAugIdeal (k := k) Unit • (⊤ : Submodule R M) : Submodule R M) : Set M) =
        (Ideal.span {f} : Set M) := by
      rw [barAugIdeal_smul_top_eq_span]
      congr 1; congr 1
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, rfl⟩; exact MvPolynomial.aeval_X _ s
      · rintro rfl; exact ⟨(), MvPolynomial.aeval_X _ ()⟩
    exact Set.ext_iff.mp hspan.symm m
  -- Columns `Q_p = MvPolynomial (Fin p × Unit) M ≃ₐ[k] MvPolynomial ((Fin p × Unit) ⊕ Option τ) k`.
  have hQ : ∀ p : ℕ, CotangentComplexQuasiIsoToKaehler k (MvPolynomial (Fin p × Unit) M) := fun p =>
    cotangentQuasiIso_of_algEquiv (MvPolynomial.sumAlgEquiv k (Fin p × Unit) (Option τ))
      (cotangentQuasiIso_mvPolynomial (k := k) ((Fin p × Unit) ⊕ Option τ))
  have hproj : ∀ p : ℕ, Module.Projective (MvPolynomial (Fin p × Unit) M)
      Ω[MvPolynomial (Fin p × Unit) M ⁄ k] := fun p => by
    haveI : Algebra.FormallySmooth k (MvPolynomial (Fin p × Unit) M) :=
      Algebra.FormallySmooth.of_equiv (MvPolynomial.sumAlgEquiv k (Fin p × Unit) (Option τ))
    exact inferInstance
  -- Linear independence `hv`: apply `tensorKaehlerMvPolynomialEquiv` and project to `none`.
  refine cotangentQuasiIso_of_bar_flat ε hε_surj hε_ker hQ hproj ?_
  intro c hc
  have hnone := congrArg (fun z => (tensorKaehlerMvPolynomialEquiv (k := k) ε z) none) hc
  rw [map_zero, Finsupp.zero_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at hnone
  have hnone' : ∑ s ∈ c.support, c s * algebraMap (MvPolynomial τ k) B g = 0 := by
    rw [← hnone]
    refine Finset.sum_congr rfl fun s _ => ?_
    symm
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
      tensorKaehlerMvPolynomialEquiv_tmul_D_apply, one_mul]
    congr 1
    have hX : algebraMap R M (MvPolynomial.X s) = f := MvPolynomial.aeval_X _ s
    rw [hX]
    have hpd : MvPolynomial.pderiv none f = MvPolynomial.rename some g := by
      simp only [f, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
        MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
      have h0 : MvPolynomial.pderiv none (MvPolynomial.rename some g) = 0 :=
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun h => by
          have := MvPolynomial.vars_rename some g h; simp at this)
      rw [h0, mul_zero, add_zero]
    rw [hpd]
    change (Localization.awayEquivAdjoin g).symm
        (AdjoinRoot.mk (Polynomial.C g * Polynomial.X - 1) (eOpt (MvPolynomial.rename some g))) = _
    rw [heOpt_rename]
    change (Localization.awayEquivAdjoin g).symm (algebraMap (MvPolynomial τ k) _ g) = _
    exact AlgEquiv.commutes (Localization.awayEquivAdjoin g).symm g
  have hsum : ∑ s ∈ c.support, c s * algebraMap (MvPolynomial τ k) B g =
      c () * algebraMap (MvPolynomial τ k) B g := by
    by_cases hmem : () ∈ c.support
    · rw [Finset.sum_eq_single ()]
      · intro x _ hx; exact absurd (Subsingleton.elim x ()) hx
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero (fun x hx => by
        have : x = () := Subsingleton.elim _ _; subst this; exact absurd hx hmem),
        Finsupp.notMem_support_iff.mp hmem, zero_mul]
  rw [hsum] at hnone'
  have hunit : IsUnit (algebraMap (MvPolynomial τ k) B g) :=
    IsLocalization.Away.algebraMap_isUnit g
  have hc0 : c () = 0 := by
    obtain ⟨u, hu⟩ := hunit
    calc c () = c () * (algebraMap (MvPolynomial τ k) B g * (u⁻¹ : Bˣ)) := by
          rw [← hu, Units.mul_inv, mul_one]
      _ = (c () * algebraMap (MvPolynomial τ k) B g) * (u⁻¹ : Bˣ) := by ring
      _ = 0 := by rw [hnone', zero_mul]
  refine Finsupp.ext fun s => ?_
  cases s
  exact hc0

/-- **App 2**: Every standard-smooth algebra over a field `k` satisfies
`CotangentComplexQuasiIsoToKaehler k B`. -/
lemma cotangentQuasiIso_of_isStandardSmooth {k B : Type} [Field k]
    [CommRing B] [Algebra k B] [Algebra.IsStandardSmooth k B] :
    CotangentComplexQuasiIsoToKaehler k B := by
  classical
  obtain ⟨ι, σ, hfinσ, hfinι, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth k B›
  letI : Finite σ := hfinσ
  letI : Finite ι := hfinι
  letI : Fintype σ := Fintype.ofFinite σ
  let A := P.Ring
  let g_poly : A := LinearMap.det P.differential
  let M := Localization.Away g_poly
  let R := MvPolynomial σ k
  let φA : R →ₐ[k] A := MvPolynomial.aeval P.relation
  let : Algebra R A := φA.toRingHom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k A c = φA (MvPolynomial.C c)
    exact (MvPolynomial.aeval_C _ c).symm
  -- Step 1: Prove `Module.Flat R M` by building a `SubmersivePresentation R M (Unit ⊕ ι) (Unit ⊕
  -- σ)`.
  haveI hflat : Module.Flat R M := by
    let relR : σ → MvPolynomial ι R := fun s =>
      MvPolynomial.map (algebraMap k R) (P.relation s) - MvPolynomial.C (MvPolynomial.X s)
    have haeval_map : ∀ p : A,
        MvPolynomial.aeval (R := R) (MvPolynomial.X : ι → A)
          (MvPolynomial.map (algebraMap k R) p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
        rfl
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p i hp => simp [map_mul, hp]
    let PR : Algebra.PreSubmersivePresentation R A ι σ :=
      { val := MvPolynomial.X
        σ' := MvPolynomial.map (algebraMap k R)
        aeval_val_σ' := haeval_map
        relation := relR
        span_range_relation_eq_ker := by
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro _ ⟨s, rfl⟩
            change MvPolynomial.aeval (R := R) (MvPolynomial.X : ι → A) (relR s) = 0
            simp only [relR, map_sub, haeval_map, MvPolynomial.aeval_C]
            change P.relation s - φA (MvPolynomial.X s) = 0
            rw [show φA (MvPolynomial.X s) = P.relation s from MvPolynomial.aeval_X _ s, sub_self]
          · intro q hq
            have hmem : ∀ q' : MvPolynomial ι R,
                q' - MvPolynomial.map (algebraMap k R)
                  (MvPolynomial.aeval (R := R) (MvPolynomial.X : ι → A) q') ∈
                    Ideal.span (Set.range relR) := by
              intro q'
              induction q' using MvPolynomial.induction_on with
              | C r =>
                rw [MvPolynomial.aeval_C]
                induction r using MvPolynomial.induction_on with
                | C c =>
                  have : (algebraMap R A (MvPolynomial.C c)) = MvPolynomial.C c := by
                    change MvPolynomial.aeval P.relation (MvPolynomial.C c) = MvPolynomial.C c
                    rw [MvPolynomial.aeval_C]; rfl
                  rw [this, MvPolynomial.map_C]
                  change MvPolynomial.C (algebraMap k R c) - MvPolynomial.C (algebraMap k R c) ∈ _
                  rw [sub_self]; exact Ideal.zero_mem _
                | add r₁ r₂ h₁ h₂ =>
                  rw [map_add, map_add, map_add]
                  have : MvPolynomial.C r₁ + MvPolynomial.C r₂ -
                      (MvPolynomial.map (algebraMap k R) (algebraMap R A r₁) +
                       MvPolynomial.map (algebraMap k R) (algebraMap R A r₂)) =
                      (MvPolynomial.C r₁ - MvPolynomial.map (algebraMap k R) (algebraMap R A r₁)) +
                      (MvPolynomial.C r₂ - MvPolynomial.map (algebraMap k R)
                        (algebraMap R A r₂)) := by
                    ring
                  rw [this]; exact Ideal.add_mem _ h₁ h₂
                | mul_X r s hr =>
                  rw [map_mul, map_mul, map_mul]
                  have hXs : algebraMap R A (MvPolynomial.X s) = P.relation s := by
                    change φA (MvPolynomial.X s) = P.relation s
                    exact MvPolynomial.aeval_X _ s
                  rw [hXs]
                  have : MvPolynomial.C r * MvPolynomial.C (MvPolynomial.X s) -
                      MvPolynomial.map (algebraMap k R) (algebraMap R A r) *
                        MvPolynomial.map (algebraMap k R) (P.relation s) =
                      (MvPolynomial.C r - MvPolynomial.map (algebraMap k R) (algebraMap R A r)) *
                        MvPolynomial.C (MvPolynomial.X s) +
                      MvPolynomial.map (algebraMap k R) (algebraMap R A r) * (- relR s) := by
                    simp only [relR]; ring
                  rw [this]
                  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr)
                    (Ideal.mul_mem_left _ _ (neg_mem (Ideal.subset_span ⟨s, rfl⟩)))
              | add q₁ q₂ h₁ h₂ =>
                rw [map_add, map_add]
                let e₁ := MvPolynomial.aeval (R := R) (MvPolynomial.X : ι → A) q₁
                let e₂ := MvPolynomial.aeval (R := R) (MvPolynomial.X : ι → A) q₂
                have : q₁ + q₂ - (MvPolynomial.map (algebraMap k R) e₁ +
                    MvPolynomial.map (algebraMap k R) e₂) =
                    (q₁ - MvPolynomial.map (algebraMap k R) e₁) +
                    (q₂ - MvPolynomial.map (algebraMap k R) e₂) := by ring
                rw [this]; exact Ideal.add_mem _ h₁ h₂
              | mul_X q₁ i h₁ =>
                rw [map_mul, MvPolynomial.aeval_X, map_mul, MvPolynomial.map_X, ← sub_mul]
                exact Ideal.mul_mem_right _ _ h₁
            have hq0 : MvPolynomial.aeval (R := R) (MvPolynomial.X : ι → A) q = 0 := hq
            simpa [hq0] using hmem q
        map := P.map
        map_inj := P.map_inj }
    have hPR_jac : PR.jacobian = g_poly := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
        show g_poly = P.jacobiMatrix.det by simp [g_poly,
          Algebra.PreSubmersivePresentation.jacobiMatrix],
        RingHom.map_det]
      congr 1
      ext i j : 1
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, PR, relR, map_sub,
        MvPolynomial.pderiv_C, sub_zero, Algebra.Generators.algebraMap_apply]
      have hpd_map : ∀ p : A,
          MvPolynomial.pderiv (P.map i) (MvPolynomial.map (algebraMap k R) p) =
            MvPolynomial.map (algebraMap k R) (MvPolynomial.pderiv (P.map i) p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p l hp =>
          simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases h : l = P.map i <;> simp [h]
      rw [hpd_map, haeval_map]
    let Qloc := Algebra.PreSubmersivePresentation.localizationAway (R := A) M g_poly
    let Pcomp : Algebra.SubmersivePresentation R M (Unit ⊕ ι) (Unit ⊕ σ) :=
      { toPreSubmersivePresentation := Qloc.comp PR
        jacobian_isUnit := by
          rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
            Algebra.PreSubmersivePresentation.localizationAway_jacobian, hPR_jac,
            Algebra.smul_def]
          exact (IsLocalization.Away.algebraMap_isUnit g_poly).mul
            (IsLocalization.Away.algebraMap_isUnit g_poly) }
    haveI : Algebra.IsStandardSmooth R M := Pcomp.isStandardSmooth
    exact Algebra.Smooth.flat R M
  -- Step 2: Surjective `ε : M →ₐ[k] B` lifting `aeval P.val : A →ₐ[k] B`.
  have hg_unit : IsUnit (algebraMap A B g_poly) := P.jacobian_isUnit
  let εRing : M →+* B := IsLocalization.Away.lift (S := M) g_poly hg_unit
  let ε : M →ₐ[k] B :=
    { εRing with
      commutes' := fun c => by
        change εRing (algebraMap A M (algebraMap k A c)) = algebraMap k B c
        dsimp only [εRing]
        rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply] }
  have hε_alg : ∀ a : A, ε (algebraMap A M a) = algebraMap A B a := fun a =>
    IsLocalization.Away.lift_eq g_poly hg_unit a
  have hε_surj : Function.Surjective ε := fun b =>
    ⟨algebraMap A M (P.σ b), by rw [hε_alg, P.algebraMap_apply, P.aeval_val_σ]⟩
  have hε_ker : ∀ m : M, ε m = 0 ↔
      m ∈ barAugIdeal (k := k) σ • (⊤ : Submodule R M) := by
    intro m
    have hspan : ((barAugIdeal (k := k) σ • (⊤ : Submodule R M) : Submodule R M) : Set M) =
        (Ideal.span (Set.range fun s : σ => algebraMap A M (P.relation s)) : Set M) := by
      rw [barAugIdeal_smul_top_eq_span]
      congr 1; congr 1; congr 1
      funext s
      rw [IsScalarTower.algebraMap_apply R A M]
      exact congrArg (algebraMap A M) (MvPolynomial.aeval_X P.relation s)
    have hmem : m ∈ barAugIdeal (k := k) σ • (⊤ : Submodule R M) ↔
        m ∈ Ideal.span (Set.range fun s : σ => algebraMap A M (P.relation s)) :=
      Set.ext_iff.mp hspan m
    rw [hmem]
    constructor
    · intro hm
      obtain ⟨⟨a, s_pow⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g_poly) m
      dsimp only at hm ⊢
      have ha0 : algebraMap A B a = 0 := by
        have hmul : ε (algebraMap A M s_pow.1 * IsLocalization.mk' M a s_pow) = 0 := by
          rw [map_mul, hm, mul_zero]
        rw [IsLocalization.mk'_spec', hε_alg] at hmul
        exact hmul
      have haker : a ∈ P.ker := ha0
      rw [← P.span_range_relation_eq_ker] at haker
      have hmap_mem : algebraMap A M a ∈
          Ideal.span (Set.range fun s : σ => algebraMap A M (P.relation s)) := by
        refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
            rw [map_add]; exact Ideal.add_mem _ hx hy)
          (fun c x _ hx => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx) haker
        rintro _ ⟨s, rfl⟩
        exact Ideal.subset_span ⟨s, rfl⟩
      have hmk : IsLocalization.mk' M a s_pow =
          IsLocalization.mk' M 1 s_pow * algebraMap A M a := by
        rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
      rw [hmk]
      exact Ideal.mul_mem_left _ _ hmap_mem
    · intro hm
      refine Submodule.span_induction ?_ (map_zero ε) (fun x y _ _ hx hy => by
          rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hm
      rintro _ ⟨s, rfl⟩
      rw [hε_alg, P.algebraMap_apply, P.aeval_val_relation]
  -- Step 3: Columns `Q_p = MvPolynomial (Fin p × σ) (Localization.Away g_poly)`.
  have hQ_equiv : ∀ p : ℕ,
      Nonempty (MvPolynomial (Fin p × σ) M ≃ₐ[k]
        Localization.Away (MvPolynomial.rename Sum.inr g_poly : MvPolynomial
          ((Fin p × σ) ⊕ ι) k)) := by
    intro p
    let eSum : MvPolynomial ((Fin p × σ) ⊕ ι) k ≃ₐ[k] MvPolynomial (Fin p × σ) A :=
      MvPolynomial.sumAlgEquiv k (Fin p × σ) ι
    have hren : eSum (MvPolynomial.rename Sum.inr g_poly) = MvPolynomial.C g_poly := by
      induction g_poly using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C]
        exact MvPolynomial.sumAlgEquiv_C_inl k (Fin p × σ) ι c
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p₁ i h₁ =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, h₁, MvPolynomial.sumAlgEquiv_X_inr,
          ← MvPolynomial.C_mul]
    let : Algebra (MvPolynomial (Fin p × σ) A) (MvPolynomial (Fin p × σ) M) :=
      MvPolynomial.algebraMvPolynomial
    haveI hloc1 : IsLocalization ((Submonoid.powers g_poly).map
        (MvPolynomial.C : A →+* MvPolynomial (Fin p × σ) A))
        (MvPolynomial (Fin p × σ) M) := inferInstance
    have hsub : (Submonoid.powers g_poly).map (MvPolynomial.C : A →+* MvPolynomial (Fin p × σ) A) =
        Submonoid.powers (MvPolynomial.C g_poly) := by
      ext x
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_pow _ _ _).symm⟩
      · rintro ⟨n, rfl⟩; exact ⟨g_poly ^ n, ⟨n, rfl⟩, map_pow _ _ _⟩
    haveI hlocC : IsLocalization.Away (MvPolynomial.C g_poly : MvPolynomial (Fin p × σ) A)
        (MvPolynomial (Fin p × σ) M) := by
      rw [IsLocalization.Away, ← hsub]; exact hloc1
    let eLoc1 : MvPolynomial (Fin p × σ) M ≃ₐ[MvPolynomial (Fin p × σ) A]
        Localization.Away (MvPolynomial.C g_poly : MvPolynomial (Fin p × σ) A) :=
      (IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.C g_poly)) _ _).symm
    let eLoc2 : Localization.Away (MvPolynomial.C g_poly : MvPolynomial (Fin p × σ) A) ≃ₐ[k]
        Localization.Away (MvPolynomial.rename Sum.inr g_poly : MvPolynomial
          ((Fin p × σ) ⊕ ι) k) := by
      let g' : MvPolynomial ((Fin p × σ) ⊕ ι) k := MvPolynomial.rename Sum.inr g_poly
      let gC : MvPolynomial (Fin p × σ) A := MvPolynomial.C g_poly
      have hg1 : IsUnit (((algebraMap _ (Localization.Away g')).comp eSum.symm.toRingHom) gC) := by
        change IsUnit (algebraMap _ (Localization.Away g') (eSum.symm gC))
        rw [show gC = MvPolynomial.C g_poly from rfl, ← hren, AlgEquiv.symm_apply_apply]
        exact IsLocalization.Away.algebraMap_isUnit g'
      have hg2 : IsUnit (((algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC)).comp
          eSum.toRingHom) g') := by
        change IsUnit (algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC) (eSum g'))
        rw [show g' = MvPolynomial.rename Sum.inr g_poly from rfl, hren]
        exact IsLocalization.Away.algebraMap_isUnit gC
      let toH : Localization.Away gC →ₐ[k] Localization.Away g' :=
        { IsLocalization.Away.lift gC
            (g := (algebraMap _ (Localization.Away g')).comp eSum.symm.toRingHom) hg1 with
          commutes' := fun c => by
            change IsLocalization.Away.lift gC hg1
              (algebraMap (MvPolynomial (Fin p × σ) A) _
                (algebraMap k (MvPolynomial (Fin p × σ) A) c)) = _
            rw [IsLocalization.Away.lift_eq]
            change algebraMap (MvPolynomial ((Fin p × σ) ⊕ ι) k) (Localization.Away g')
              (eSum.symm (algebraMap k (MvPolynomial (Fin p × σ) A) c)) = _
            rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply] }
      let invH : Localization.Away g' →ₐ[k] Localization.Away gC :=
        { IsLocalization.Away.lift g'
            (g := (algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC)).comp
              eSum.toRingHom) hg2 with
          commutes' := fun c => by
            change IsLocalization.Away.lift g' hg2
              (algebraMap (MvPolynomial ((Fin p × σ) ⊕ ι) k) _
                (algebraMap k (MvPolynomial ((Fin p × σ) ⊕ ι) k) c)) = _
            rw [IsLocalization.Away.lift_eq, RingHom.comp_apply]
            change algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC)
              (eSum (algebraMap k (MvPolynomial ((Fin p × σ) ⊕ ι) k) c)) = _
            rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply] }
      have htoH : ∀ x, toH (algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC) x) =
          algebraMap _ (Localization.Away g') (eSum.symm x) := fun x =>
        IsLocalization.Away.lift_eq gC hg1 x
      have hinvH : ∀ x, invH (algebraMap _ (Localization.Away g') x) =
          algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC) (eSum x) := fun x =>
        IsLocalization.Away.lift_eq g' hg2 x
      refine AlgEquiv.ofAlgHom toH invH ?_ ?_
      · apply AlgHom.coe_ringHom_injective
        refine IsLocalization.ringHom_ext (Submonoid.powers g') ?_
        refine RingHom.ext fun q => ?_
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg toH (hinvH q)).trans ((htoH (eSum q)).trans
          (congrArg (algebraMap (MvPolynomial ((Fin p × σ) ⊕ ι) k) (Localization.Away g'))
            (eSum.symm_apply_apply q)))
      · apply AlgHom.coe_ringHom_injective
        refine IsLocalization.ringHom_ext (Submonoid.powers gC) ?_
        refine RingHom.ext fun q => ?_
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg invH (htoH q)).trans ((hinvH (eSum.symm q)).trans
          (congrArg (algebraMap (MvPolynomial (Fin p × σ) A) (Localization.Away gC))
            (eSum.apply_symm_apply q)))
    haveI : IsScalarTower k (MvPolynomial (Fin p × σ) A) (MvPolynomial (Fin p × σ) M) :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change MvPolynomial.C (algebraMap k M c) =
          MvPolynomial.map (algebraMap A M) (MvPolynomial.C (algebraMap k A c))
        rw [MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply]
    haveI : IsScalarTower k (MvPolynomial (Fin p × σ) A)
        (Localization.Away (MvPolynomial.C g_poly : MvPolynomial (Fin p × σ) A)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact ⟨(eLoc1.restrictScalars k).trans eLoc2⟩
  have hQ : ∀ p : ℕ, CotangentComplexQuasiIsoToKaehler k (MvPolynomial (Fin p × σ) M) := fun p => by
    obtain ⟨e⟩ := hQ_equiv p
    exact cotangentQuasiIso_of_algEquiv e.symm
      (cotangentQuasiIso_localization_mvPolynomial (MvPolynomial.rename Sum.inr g_poly))
  have hproj : ∀ p : ℕ, Module.Projective (MvPolynomial (Fin p × σ) M)
      Ω[MvPolynomial (Fin p × σ) M ⁄ k] := fun p => by
    obtain ⟨e⟩ := hQ_equiv p
    haveI : Algebra.FormallySmooth k (MvPolynomial (Fin p × σ) M) :=
      Algebra.FormallySmooth.of_equiv e.symm
    exact inferInstance
  -- Step 4: Linear independence `hv` via `tensorKaehlerLocalizationAwayEquiv` +
  -- `P.linearIndependent_aeval_val_pderiv_relation`.
  have hv : letI : Algebra M B := ε.toAlgebra
      ∀ c : σ →₀ B,
        c.sum (fun s b => b • ((1 : B) ⊗ₜ[M]
          KaehlerDifferential.D k M (algebraMap R M (MvPolynomial.X s)))) = 0 →
        c = 0 := by
    let : Algebra M B := ε.toAlgebra
    let φB : A →ₐ[k] B := ε.comp (IsScalarTower.toAlgHom k A M)
    have hφB : φB = MvPolynomial.aeval P.val := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      change ε (algebraMap A M (MvPolynomial.X i)) = P.val i
      rw [hε_alg, P.algebraMap_apply, MvPolynomial.aeval_X]
    let : Algebra A B := φB.toAlgebra
    let eLoc := tensorKaehlerLocalizationAwayEquiv (k := k) g_poly ε
    let eMv := tensorKaehlerMvPolynomialEquiv (k := k) φB
    intro c hc
    have hlin := P.linearIndependent_aeval_val_pderiv_relation
    refine (linearIndependent_iff.mp hlin) c ?_
    ext j
    have h0 := congrArg (fun z => eMv (eLoc z) (P.map j)) hc
    rw [map_zero, map_zero, Finsupp.zero_apply] at h0
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
    rw [← h0, Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    have hXs : algebraMap R M (MvPolynomial.X s) = algebraMap A M (P.relation s) := by
      rw [IsScalarTower.algebraMap_apply R A M]
      exact congrArg (algebraMap A M) (MvPolynomial.aeval_X P.relation s)
    rw [hXs]
    have h1 := tensorKaehlerLocalizationAwayEquiv_tmul_D_algebraMap (k :=
        k) g_poly ε 1 (P.relation s)
    symm
    change eMv (eLoc ((1 : B) ⊗ₜ[M] KaehlerDifferential.D k M (algebraMap A M (P.relation s))))
      (P.map j) = _
    rw [h1, tensorKaehlerMvPolynomialEquiv_tmul_D_apply, one_mul, hφB]
  exact cotangentQuasiIso_of_bar_flat ε hε_surj hε_ker hQ hproj hv

/-- Helper lifting a `k`-algebra homomorphism `f : A₁ →ₐ[k] A₂` with `f a₁ = a₂` to localizations
away from `a₁` and `a₂`. -/
private noncomputable def liftLocAway {k A₁ A₂ : Type} [CommRing k] [CommRing A₁] [Algebra k A₁]
    [CommRing A₂] [Algebra k A₂] (a₁ : A₁) (a₂ : A₂) (f : A₁ →ₐ[k] A₂) (hf : f a₁ = a₂) :
    Localization.Away a₁ →ₐ[k] Localization.Away a₂ :=
  { IsLocalization.Away.lift a₁ (g := (algebraMap A₂ (Localization.Away a₂)).comp f.toRingHom)
      (by
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, hf]
        exact IsLocalization.Away.algebraMap_isUnit a₂) with
    commutes' := fun c => by
      change IsLocalization.Away.lift a₁ _ (algebraMap A₁ _ (algebraMap k A₁ c)) = _
      rw [IsLocalization.Away.lift_eq]
      simp [← IsScalarTower.algebraMap_apply] }

private lemma liftLocAway_algebraMap {k A₁ A₂ : Type} [CommRing k] [CommRing A₁] [Algebra k A₁]
    [CommRing A₂] [Algebra k A₂] (a₁ : A₁) (a₂ : A₂) (f : A₁ →ₐ[k] A₂) (hf : f a₁ = a₂) (x : A₁) :
    liftLocAway a₁ a₂ f hf (algebraMap A₁ (Localization.Away a₁) x) =
      algebraMap A₂ (Localization.Away a₂) (f x) :=
  IsLocalization.Away.lift_eq a₁
    (g := (algebraMap A₂ (Localization.Away a₂)).comp f.toRingHom)
    (by
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hf]
      exact IsLocalization.Away.algebraMap_isUnit a₂) x

/-- Canonical lifted elements `s̃ p : iterFree k S p` fixed by all `resFace` maps. -/
private noncomputable def locAwayRev_sTilde {k S : Type} [CommRing k] (s : S) :
    ∀ p : ℕ, iterFree k S p
  | 0 => s
  | p + 1 => MvPolynomial.X (locAwayRev_sTilde s p)

private lemma locAwayRev_sTilde_face {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) : ∀ (p : ℕ) (i : Fin (p + 1)),
      resFace k S p i (locAwayRev_sTilde (k := k) s (p + 1)) = locAwayRev_sTilde (k := k) s p
  | 0, i => by rw [resFace_zero_eq]; exact iterFreeEval_X 0 s
  | p + 1, i => by
    refine Fin.cases ?_ ?_ i
    · rw [resFace_succ_zero]; exact iterFreeEval_X (p + 1) (locAwayRev_sTilde s (p + 1))
    · intro j
      rw [resFace_succ_succ]
      change MvPolynomial.rename (resFace k S p j) (MvPolynomial.X (locAwayRev_sTilde s (p + 1))) =
        MvPolynomial.X (locAwayRev_sTilde s p)
      rw [MvPolynomial.rename_X, locAwayRev_sTilde_face s p j]

private lemma locAwayRev_sTilde_aug {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) : ∀ p : ℕ, iterFreeAug k S p (locAwayRev_sTilde (k := k) s p) = s
  | 0 => rfl
  | p + 1 => by
    change iterFreeAug k S (p + 1) (MvPolynomial.X (locAwayRev_sTilde s p)) = s
    rw [iterFreeAug_succ_X, locAwayRev_sTilde_aug s p]

private noncomputable def locAwayRev_d {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ) (i : Fin (p + 2)) :
    Localization.Away (locAwayRev_sTilde (k := k) s (p + 2)) →ₐ[k]
      Localization.Away (locAwayRev_sTilde (k := k) s (p + 1)) :=
  liftLocAway (locAwayRev_sTilde s (p + 2)) (locAwayRev_sTilde s (p + 1))
    (resFace k S (p + 1) i) (locAwayRev_sTilde_face s (p + 1) i)

private noncomputable def locAwayRev_ψ {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ) :
    Localization.Away (locAwayRev_sTilde (k := k) s (p + 1)) →ₐ[k] Localization.Away s :=
  liftLocAway (locAwayRev_sTilde s (p + 1)) s
    (iterFreeAug k S (p + 1)) (locAwayRev_sTilde_aug s (p + 1))

private lemma locAwayRev_ψ_comp_d {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ) (i : Fin (p + 2)) :
    (locAwayRev_ψ (k := k) s p).comp (locAwayRev_d (k := k) s p i) =
      locAwayRev_ψ (k := k) s (p + 1) := by
  apply AlgHom.coe_ringHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (locAwayRev_sTilde (k := k) s (p + 2))) ?_
  refine RingHom.ext fun x => ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    AlgHom.comp_apply, locAwayRev_d, locAwayRev_ψ, liftLocAway_algebraMap]
  exact congrArg (algebraMap S (Localization.Away s))
    (AlgHom.congr_fun (iterFreeAug_comp_resFace (p + 1) i) x)

private noncomputable def locAwayRev_eK {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ) :
    (letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
      k) s (p + 1))) (Localization.Away s) :=
        (locAwayRev_ψ (k := k) s p).toAlgebra
     Localization.Away s ⊗[Localization.Away (locAwayRev_sTilde (k := k) s (p + 1))]
       Ω[Localization.Away (locAwayRev_sTilde (k := k) s (p + 1)) ⁄ k]) ≃ₗ[Localization.Away s]
      (iterFree k S p →₀ Localization.Away s) :=
  (tensorKaehlerLocalizationAwayEquiv (k := k) (locAwayRev_sTilde s (p + 1))
    (locAwayRev_ψ s p)).trans
    (tensorKaehlerMvPolynomialEquiv (k := k)
      ((locAwayRev_ψ s p).comp
        (IsScalarTower.toAlgHom k (iterFree k S (p + 1))
          (Localization.Away (locAwayRev_sTilde s (p + 1))))))

private lemma locAwayRev_eK_tmul_add {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (n : ℕ) (ω₁ ω₂ : Ω[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1)) ⁄ k]) :
    letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
        k) s (n + 1))) (Localization.Away s) :=
      (locAwayRev_ψ (k := k) s n).toAlgebra
    locAwayRev_eK (k := k) s n
      ((1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))]
        (ω₁ + ω₂)) =
    locAwayRev_eK (k := k) s n
      ((1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))] ω₁) +
    locAwayRev_eK (k := k) s n
      ((1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k :=
        k) s (n + 1))] ω₂) := by
  let : Algebra (Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))) (Localization.Away s) :=
    (locAwayRev_ψ (k := k) s n).toAlgebra
  rw [TensorProduct.tmul_add, map_add]

private lemma locAwayRev_eK_smul_tmul_D {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (n : ℕ) (a₁ a₂ : Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))) :
    letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
        k) s (n + 1))) (Localization.Away s) :=
      (locAwayRev_ψ (k := k) s n).toAlgebra
    locAwayRev_eK (k := k) s n
      ((1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))]
        (a₁ • KaehlerDifferential.D k _ a₂)) =
    locAwayRev_ψ (k := k) s n a₁ •
      locAwayRev_eK (k := k) s n
        ((1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))]
          KaehlerDifferential.D k _ a₂) := by
  let : Algebra (Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))) (Localization.Away s) :=
    (locAwayRev_ψ (k := k) s n).toAlgebra
  have h : (1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))]
      (a₁ • KaehlerDifferential.D k _ a₂) =
      locAwayRev_ψ (k := k) s n a₁ •
        ((1 : Localization.Away s) ⊗ₜ[Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))]
          KaehlerDifferential.D k _ a₂) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']; rfl
  rw [h, map_smul]

private lemma locAwayRev_hface_P {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ) (i : Fin (p + 2)) (P : iterFree k S (p + 2)) :
    (letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
      k) s (p + 1))) (Localization.Away s) :=
        (locAwayRev_ψ (k := k) s p).toAlgebra
     locAwayRev_eK (k := k) s p ((1 : Localization.Away s) ⊗ₜ[_]
       KaehlerDifferential.D k _ (locAwayRev_d (k := k) s p i
         (algebraMap (iterFree k S (p + 2))
           (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) P)))) =
    cotangentFaceBase (IsScalarTower.toAlgHom k S (Localization.Away s)) p i
      (letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
        k) s (p + 2))) (Localization.Away s) :=
          (locAwayRev_ψ (k := k) s (p + 1)).toAlgebra
       locAwayRev_eK (k := k) s (p + 1) ((1 : Localization.Away s) ⊗ₜ[_]
         KaehlerDifferential.D k _
           (algebraMap (iterFree k S (p + 2))
             (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) P))) := by
  classical
  have hφP_eq : ∀ (n : ℕ) (P' : iterFree k S (n + 1)),
      ((locAwayRev_ψ (k := k) s n).comp (IsScalarTower.toAlgHom k (iterFree k S (n + 1))
        (Localization.Away (locAwayRev_sTilde (k := k) s (n + 1))))) P' =
        algebraMap S (Localization.Away s) (iterFreeAug k S (n + 1) P') := fun n P' =>
    liftLocAway_algebraMap (locAwayRev_sTilde s (n + 1)) s (iterFreeAug k S (n + 1))
      (locAwayRev_sTilde_aug s (n + 1)) P'
  have hd_eq : ∀ q : Localization.Away (locAwayRev_sTilde (k := k) s (p + 2)),
      locAwayRev_ψ (k := k) s p (locAwayRev_d (k := k) s p i q) =
      locAwayRev_ψ (k := k) s (p + 1) q := fun q =>
    AlgHom.congr_fun (locAwayRev_ψ_comp_d s p i) q
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc1 : algebraMap (iterFree k S (p + 2))
        (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) (MvPolynomial.C c) =
        algebraMap k (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) c := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [hc1, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, locAwayRev_eK_tmul_add, locAwayRev_eK_tmul_add,
      LinearMap.map_add, h₁, h₂]
  | mul_X P t hP =>
    rw [map_mul, map_mul, Derivation.leibniz, Derivation.leibniz,
      locAwayRev_eK_tmul_add, locAwayRev_eK_tmul_add, LinearMap.map_add,
      locAwayRev_eK_smul_tmul_D, locAwayRev_eK_smul_tmul_D,
      locAwayRev_eK_smul_tmul_D, locAwayRev_eK_smul_tmul_D,
      hd_eq, hd_eq, LinearMap.map_smul, LinearMap.map_smul, hP]
    congr 2
    rw [locAwayRev_d, liftLocAway_algebraMap]
    have hRHS :
        (letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
          k) s (p + 2))) (Localization.Away s) :=
            (locAwayRev_ψ (k := k) s (p + 1)).toAlgebra
         locAwayRev_eK (k := k) s (p + 1) ((1 : Localization.Away s) ⊗ₜ[_]
           KaehlerDifferential.D k _
             (algebraMap (iterFree k S (p + 2))
               (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) (MvPolynomial.X t)))) =
          Finsupp.single t (1 : Localization.Away s) := by
      rw [locAwayRev_eK, LinearEquiv.trans_apply,
        tensorKaehlerLocalizationAwayEquiv_tmul_D_algebraMap,
        tensorKaehlerMvPolynomialEquiv_tmul_D_X]
    rw [hRHS]
    refine Fin.cases ?_ ?_ i
    · rw [resFace_succ_zero, iterFreeEval_X, cotangentFaceBase_zero_single, one_smul]
      refine Finsupp.ext fun u => ?_
      simp only [locAwayRev_eK, LinearEquiv.trans_apply,
        tensorKaehlerLocalizationAwayEquiv_tmul_D_algebraMap,
        tensorKaehlerMvPolynomialEquiv_tmul_D_apply, one_mul, hφP_eq,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hu : u ∈ t.vars
      · rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte]
          rfl
        · intro y _ hy; simp [hy]
        · intro h; exact absurd hu h
      · rw [Finset.sum_eq_zero (fun y hy => by
          have hne : y ≠ u := fun h => hu (h ▸ hy)
          simp [hne]), MvPolynomial.pderiv_eq_zero_of_notMem_vars hu]
        simp
    · intro j
      rw [resFace_succ_succ, MvPolynomial.rename_X, cotangentFaceBase_succ_single]
      simp only [locAwayRev_eK, LinearEquiv.trans_apply,
        tensorKaehlerLocalizationAwayEquiv_tmul_D_algebraMap,
        tensorKaehlerMvPolynomialEquiv_tmul_D_X]

private lemma locAwayRev_hface_Q {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ) (i : Fin (p + 2))
    (q : Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) :
    (letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
      k) s (p + 1))) (Localization.Away s) :=
        (locAwayRev_ψ (k := k) s p).toAlgebra
     locAwayRev_eK (k := k) s p ((1 : Localization.Away s) ⊗ₜ[_]
       KaehlerDifferential.D k _ (locAwayRev_d (k := k) s p i q))) =
    cotangentFaceBase (IsScalarTower.toAlgHom k S (Localization.Away s)) p i
      (letI : Algebra (Localization.Away (locAwayRev_sTilde (k :=
        k) s (p + 2))) (Localization.Away s) :=
          (locAwayRev_ψ (k := k) s (p + 1)).toAlgebra
       locAwayRev_eK (k := k) s (p + 1) ((1 : Localization.Away s) ⊗ₜ[_]
         KaehlerDifferential.D k _ q)) := by
  classical
  have hd_eq : ∀ r : Localization.Away (locAwayRev_sTilde (k := k) s (p + 2)),
      locAwayRev_ψ (k := k) s p (locAwayRev_d (k := k) s p i r) =
      locAwayRev_ψ (k := k) s (p + 1) r := fun r =>
    AlgHom.congr_fun (locAwayRev_ψ_comp_d s p i) r
  obtain ⟨⟨P, ⟨_, N, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (locAwayRev_sTilde (k := k) s (p + 2))) q
  let u := locAwayRev_sTilde (k := k) s (p + 2) ^ N
  let uMem : Submonoid.powers (locAwayRev_sTilde (k := k) s (p + 2)) := ⟨u, ⟨N, rfl⟩⟩
  let xq := IsLocalization.mk' (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) P uMem
  have hspec : algebraMap _ (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) u * xq =
      algebraMap _ (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) P :=
    IsLocalization.mk'_spec' _ P uMem
  have hU : IsUnit (locAwayRev_ψ (k := k) s (p + 1)
      (algebraMap _ (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) u)) := by
    rw [locAwayRev_ψ, liftLocAway_algebraMap, map_pow, locAwayRev_sTilde_aug, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit s).pow N
  have hP_eq := locAwayRev_hface_P (k := k) s p i P
  have hu_eq := locAwayRev_hface_P (k := k) s p i u
  dsimp only at hP_eq hu_eq ⊢
  rw [← hspec, map_mul, Derivation.leibniz, Derivation.leibniz,
    locAwayRev_eK_tmul_add, locAwayRev_eK_tmul_add, LinearMap.map_add,
    locAwayRev_eK_smul_tmul_D, locAwayRev_eK_smul_tmul_D,
    locAwayRev_eK_smul_tmul_D, locAwayRev_eK_smul_tmul_D,
    hd_eq, hd_eq, LinearMap.map_smul, LinearMap.map_smul, hu_eq] at hP_eq
  have hcancel := add_right_cancel hP_eq
  obtain ⟨v, hv⟩ := hU
  have hsm := congrArg (fun z => (v⁻¹ : (Localization.Away s)ˣ) • z) hcancel
  rw [← hv, Units.smul_def, Units.smul_def, smul_smul, smul_smul, Units.inv_mul, one_smul,
    one_smul] at hsm
  exact hsm

private lemma locAwayRev_hεV {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (p : ℕ)
    (x : Localization.Away (locAwayRev_sTilde (k := k) s (p + 2)) →₀ Localization.Away s) :
    (locAwayRev_eK (k := k) s p).toLinearMap (cotangentAugBase (locAwayRev_ψ s p)
      ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain (Localization.Away s) (Localization.Away s)
          (iterFreeMap (locAwayRev_d s p i) 0)) x)) =
    cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)) p
      ((locAwayRev_eK (k := k) s (p + 1)).toLinearMap
        (cotangentAugBase (locAwayRev_ψ s (p + 1)) x)) := by
  have hlin : ((locAwayRev_eK (k := k) s p).toLinearMap.comp
      ((cotangentAugBase (locAwayRev_ψ s p)).comp
        (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain (Localization.Away s) (Localization.Away s)
            (iterFreeMap (locAwayRev_d s p i) 0)))) =
      (cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)) p).comp
        ((locAwayRev_eK (k := k) s (p + 1)).toLinearMap.comp
          (cotangentAugBase (locAwayRev_ψ s (p + 1)))) := by
    refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_zsmul, cotangentDiffBase, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, iterFreeMap, cotangentAugBase, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, LinearEquiv.coe_toLinearMap]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact locAwayRev_hface_Q (k := k) s p i q
  exact LinearMap.congr_fun hlin x

private lemma locAwayRev_lmap_comp {k B U V W : Type} [CommRing k] [CommRing B]
    (q : ℕ) (g : V → W) (f : U → V) :
    (Finsupp.lmapDomain B B (iterFreeFun (k := k) g q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) f q)) =
    Finsupp.lmapDomain B B (iterFreeFun (k := k) (g ∘ f) q) := by
  refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
  simp [iterFreeFun_comp]

private noncomputable def locAwayRev_ιN {k S : Type} [CommRing k] [CommRing S] (s : S)
    (N p : ℕ) (x : iterFree k S (p + 1)) :
    Localization.Away (locAwayRev_sTilde (k := k) s (p + 1)) :=
  IsLocalization.mk' (Localization.Away (locAwayRev_sTilde (k := k) s (p + 1))) x
    (⟨locAwayRev_sTilde (k := k) s (p + 1) ^ N, ⟨N, rfl⟩⟩ :
      Submonoid.powers (locAwayRev_sTilde (k := k) s (p + 1)))

private noncomputable def locAwayRev_ιBN {S : Type} [CommRing S] (s : S) (N : ℕ) (x : S) :
    Localization.Away s :=
  IsLocalization.mk' (Localization.Away s) x (⟨s ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers s)

private lemma locAwayRev_hι_d {k S : Type} [CommRing k] [CommRing S] [Algebra k S] (s : S)
    (N p : ℕ) (i : Fin (p + 2)) (x : iterFree k S (p + 2)) :
    locAwayRev_d (k := k) s p i (locAwayRev_ιN (k := k) s N (p + 1) x) =
      locAwayRev_ιN (k := k) s N p (resFace k S (p + 1) i x) := by
  apply (IsLocalization.eq_mk'_iff_mul_eq
    (S := Localization.Away (locAwayRev_sTilde (k := k) s (p + 1)))).mpr
  have hspec := congrArg (⇑(locAwayRev_d (k := k) s p i))
    (IsLocalization.mk'_spec'
      (Localization.Away (locAwayRev_sTilde (k := k) s (p + 2))) x
      (⟨locAwayRev_sTilde (k := k) s (p + 2) ^ N, ⟨N, rfl⟩⟩ :
        Submonoid.powers (locAwayRev_sTilde (k := k) s (p + 2))))
  rw [map_mul, locAwayRev_d, liftLocAway_algebraMap, liftLocAway_algebraMap, map_pow,
    locAwayRev_sTilde_face s (p + 1) i] at hspec
  rw [mul_comm]
  exact hspec

private lemma locAwayRev_hι_ε {k S : Type} [CommRing k] [CommRing S] [Algebra k S] (s : S)
    (N : ℕ) (x : iterFree k S 1) :
    locAwayRev_ψ (k := k) s 0 (locAwayRev_ιN (k := k) s N 0 x) =
      locAwayRev_ιBN s N (resFace k S 0 0 x) := by
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := Localization.Away s)).mpr
  have hspec := congrArg (⇑(locAwayRev_ψ (k := k) s 0))
    (IsLocalization.mk'_spec'
      (Localization.Away (locAwayRev_sTilde (k := k) s 1)) x
      (⟨locAwayRev_sTilde (k := k) s 1 ^ N, ⟨N, rfl⟩⟩ :
        Submonoid.powers (locAwayRev_sTilde (k := k) s 1)))
  rw [map_mul, locAwayRev_ψ, liftLocAway_algebraMap, liftLocAway_algebraMap, map_pow,
    locAwayRev_sTilde_aug s 1] at hspec
  rw [mul_comm]
  exact hspec

private lemma locAwayRev_hι_mul {k S : Type} [CommRing k] [CommRing S] (s : S)
    (N M p : ℕ) (x : iterFree k S (p + 1)) :
    locAwayRev_ιN (k := k) s (N + M) p (locAwayRev_sTilde (k := k) s (p + 1) ^ M * x) =
      locAwayRev_ιN (k := k) s N p x := by
  let sT := locAwayRev_sTilde (k := k) s (p + 1)
  let Qp := Localization.Away sT
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := Qp)).mpr
  have h2 : algebraMap _ Qp (sT ^ (N + M)) =
      algebraMap _ Qp (sT ^ N) * algebraMap _ Qp (sT ^ M) := by
    rw [pow_add, map_mul]
  have hspec := IsLocalization.mk'_spec' Qp (sT ^ M * x)
    (⟨sT ^ (N + M), ⟨N + M, rfl⟩⟩ : Submonoid.powers sT)
  have hu : IsUnit (algebraMap _ Qp (sT ^ M)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit _).pow M
  exact hu.mul_left_cancel (by
    calc algebraMap _ Qp (sT ^ M) *
          (locAwayRev_ιN (k := k) s (N + M) p (sT ^ M * x) * algebraMap _ Qp (sT ^ N))
        = (algebraMap _ Qp (sT ^ N) * algebraMap _ Qp (sT ^ M)) *
            locAwayRev_ιN (k := k) s (N + M) p (sT ^ M * x) := by ring
      _ = algebraMap _ Qp (sT ^ (N + M)) *
            locAwayRev_ιN (k := k) s (N + M) p (sT ^ M * x) := by rw [← h2]
      _ = algebraMap _ Qp (sT ^ M * x) := hspec
      _ = algebraMap _ Qp (sT ^ M) * algebraMap _ Qp x := map_mul _ _ _)

private lemma locAwayRev_fin_lift {A₀ : Type} [CommRing A₀] (a : A₀)
    (T : Finset (Localization.Away a)) :
    ∃ N : ℕ, ∀ y ∈ T, ∃ x : A₀,
      IsLocalization.mk' (Localization.Away a) x
        (⟨a ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers a) = y := by
  classical
  have hex : ∀ y : Localization.Away a, ∃ (n : ℕ) (x : A₀),
      IsLocalization.mk' (Localization.Away a) x
        (⟨a ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a) = y := fun y => by
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hxy⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) y
    exact ⟨n, x, hxy⟩
  let N : ℕ := T.sup fun y => (hex y).choose
  refine ⟨N, fun y hy => ?_⟩
  let n := (hex y).choose
  let x := (hex y).choose_spec.choose
  have hxy := (hex y).choose_spec.choose_spec
  have hnN : n ≤ N := Finset.le_sup (f := fun z => (hex z).choose) hy
  refine ⟨a ^ (N - n) * x, ?_⟩
  have hN : n + (N - n) = N := Nat.add_sub_of_le hnN
  rw [← hxy]
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := Localization.Away a)).mpr
  have hspec := IsLocalization.mk'_spec' (Localization.Away a) (a ^ (N - n) * x)
    (⟨a ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers a)
  have h2 : algebraMap A₀ (Localization.Away a) (a ^ N) =
      algebraMap A₀ (Localization.Away a) (a ^ n) *
      algebraMap A₀ (Localization.Away a) (a ^ (N - n)) := by
    conv_lhs => rw [← hN]
    rw [pow_add, map_mul]
  have hu : IsUnit (algebraMap A₀ (Localization.Away a) (a ^ (N - n))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit a).pow (N - n)
  exact hu.mul_left_cancel (by
    calc algebraMap A₀ _ (a ^ (N - n)) *
          (IsLocalization.mk' (Localization.Away a) (a ^ (N - n) * x)
            (⟨a ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers a) * algebraMap A₀ _ (a ^ n))
        = (algebraMap A₀ _ (a ^ n) * algebraMap A₀ _ (a ^ (N - n))) *
            IsLocalization.mk' (Localization.Away a) (a ^ (N - n) * x)
              (⟨a ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers a) := by ring
      _ = algebraMap A₀ _ (a ^ N) *
            IsLocalization.mk' (Localization.Away a) (a ^ (N - n) * x)
              (⟨a ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers a) := by rw [← h2]
      _ = algebraMap A₀ _ (a ^ (N - n) * x) := hspec
      _ = algebraMap A₀ _ (a ^ (N - n)) * algebraMap A₀ _ x := map_mul _ _ _)

private lemma locAwayRev_hexact_S {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (q : ℕ) :
    let B := Localization.Away s
    let dS : ∀ p, (iterFree k (iterFree k S (p + 2)) q →₀ B) →ₗ[B]
        (iterFree k (iterFree k S (p + 1)) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q)
    let εS : (iterFree k (iterFree k S 1) q →₀ B) →ₗ[B] (iterFree k S q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q)
    Function.Surjective εS ∧ Function.Exact (dS 0) εS ∧
      ∀ p, Function.Exact (dS (p + 1)) (dS p) :=
  extraDegeneracy_iterFree_exact (k := k) (B := Localization.Away s)
    (X := fun p => iterFree k S (p + 1)) (X₀ := S)
    (fun p i => ⇑(resFace k S (p + 1) i)) (⇑(resFace k S 0 0))
    (MvPolynomial.X : S → iterFree k S 1)
    (fun p => (MvPolynomial.X : iterFree k S (p + 1) → iterFree k S (p + 2)))
    (fun x => by
      change resFace k S 0 0 (resFace k S 1 0 x) = resFace k S 0 0 (resFace k S 1 1 x)
      exact (AlgHom.congr_fun (resFace_comp_resFace 0 0 0 le_rfl) x).symm)
    (fun p i j hij x => AlgHom.congr_fun (resFace_comp_resFace (p + 1) i j hij) x)
    (fun y => iterFreeEval_X 0 y)
    (fun p x => iterFreeEval_X (p + 1) x)
    (fun x => by rw [show (1 : Fin 2) = Fin.succ 0 from rfl,
      resFace_succ_succ]; exact MvPolynomial.rename_X _ x)
    (fun p i x => by rw [resFace_succ_succ]; exact MvPolynomial.rename_X _ x) q

private lemma locAwayRev_hε_nat {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (q N : ℕ) (z₀ : iterFree k (iterFree k S 1) q →₀ Localization.Away s) :
    let B := Localization.Away s
    Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N 0) q) z₀) =
    Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιBN s N) q)
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q) z₀) := by
  let B := Localization.Away s
  change ((Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N 0) q))) z₀ =
    ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιBN s N) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q))) z₀
  simp only [iterFreeMap_coe]
  rw [locAwayRev_lmap_comp, locAwayRev_lmap_comp]
  exact congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) z₀)
    (funext (locAwayRev_hι_ε s N))

private lemma locAwayRev_hd_nat {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (q N p : ℕ) (z₀ : iterFree k (iterFree k S (p + 2)) q →₀ Localization.Away s) :
    let B := Localization.Away s
    (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s p i) q))
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N (p + 1)) q) z₀) =
    Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N p) q)
      ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q)) z₀) := by
  let B := Localization.Away s
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change ((Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s p i) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N (p + 1)) q))) z₀ =
    ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N p) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q))) z₀
  simp only [iterFreeMap_coe]
  rw [locAwayRev_lmap_comp, locAwayRev_lmap_comp]
  exact congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) z₀)
    (funext (locAwayRev_hι_d s N p i))

private lemma locAwayRev_hlift_z {k S : Type} [CommRing k] [CommRing S]
    (s : S) (q p : ℕ)
    (z : iterFree k (Localization.Away (locAwayRev_sTilde (k := k) s (p + 1))) q →₀
      Localization.Away s) :
    ∃ (N : ℕ) (z₀ : iterFree k (iterFree k S (p + 1)) q →₀ Localization.Away s),
      Finsupp.lmapDomain (Localization.Away s) (Localization.Away s)
        (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N p) q) z₀ = z := by
  classical
  let B := Localization.Away s
  let T : Finset (Localization.Away (locAwayRev_sTilde (k := k) s (p + 1))) :=
    z.support.biUnion (iterFreeSupport (k := k) q)
  obtain ⟨N, hN⟩ := locAwayRev_fin_lift (locAwayRev_sTilde (k := k) s (p + 1)) T
  have hlift : ∀ t ∈ z.support, ∃ u : iterFree k (iterFree k S (p + 1)) q,
      iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N p) q u = t := fun t ht =>
    iterFreeFun_lift_of_surj_on (locAwayRev_ιN (k := k) s N p) q t fun y hy =>
      hN y (Finset.mem_biUnion.mpr ⟨t, ht, hy⟩)
  let z₀ : iterFree k (iterFree k S (p + 1)) q →₀ B :=
    z.sum fun t b => if ht : t ∈ z.support then Finsupp.single (hlift t ht).choose b else 0
  refine ⟨N, z₀, ?_⟩
  simp only [z₀, Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [dif_pos ht, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, (hlift t ht).choose_spec]

private lemma locAwayRev_hrow_surj {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (q : ℕ) :
    let B := Localization.Away s
    Function.Surjective
      (Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)) := by
  classical
  dsimp only
  let B := Localization.Away s
  intro y
  let T : Finset B := y.support.biUnion (iterFreeSupport (k := k) q)
  obtain ⟨N, hN⟩ := locAwayRev_fin_lift s T
  have hlift : ∀ t ∈ y.support, ∃ u : iterFree k S q,
      iterFreeFun (k := k) (locAwayRev_ιBN s N) q u = t := fun t ht =>
    iterFreeFun_lift_of_surj_on (locAwayRev_ιBN s N) q t fun b hb =>
      hN b (Finset.mem_biUnion.mpr ⟨t, ht, hb⟩)
  let y₀ : iterFree k S q →₀ B :=
    y.sum fun t b => if ht : t ∈ y.support then Finsupp.single (hlift t ht).choose b else 0
  have hy₀ : Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιBN s N) q) y₀ = y := by
    simp only [y₀, Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single y, Finsupp.sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [dif_pos ht, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, (hlift t ht).choose_spec]
  obtain ⟨x₀, hx₀⟩ := (locAwayRev_hexact_S (k := k) s q).1 y₀
  refine ⟨Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN (k := k) s N 0) q) x₀, ?_⟩
  rw [locAwayRev_hε_nat s q N x₀, hx₀, hy₀]

private lemma locAwayRev_hrow_exact0 {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (q : ℕ) :
    let B := Localization.Away s
    let dH0 := ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s 0 i) q)
    let εH := Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)
    Function.Exact dH0 εH := by
  classical
  dsimp only
  let B := Localization.Away s
  let sTilde := locAwayRev_sTilde (k := k) s
  intro z
  constructor
  · intro hz
    obtain ⟨N, z₀, rfl⟩ := locAwayRev_hlift_z s q 0 z
    let w₀ := Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q) z₀
    have hw₀ : Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιBN s N) q) w₀ = 0 := by
      rw [← locAwayRev_hε_nat s q N z₀, hz]
    let Sw : Finset S := w₀.support.biUnion (iterFreeSupport (k := k) q)
    have hcol_M : ∀ pr : S × S, locAwayRev_ιBN s N pr.1 = locAwayRev_ιBN s N pr.2 →
        ∃ m : ℕ, s ^ m * pr.1 = s ^ m * pr.2 := fun pr hpr => by
      have hsub : algebraMap S B (pr.1 - pr.2) = 0 := by
        let dN : Submonoid.powers s := ⟨s ^ N, ⟨N, rfl⟩⟩
        have h1 : algebraMap S B pr.1 = algebraMap S B pr.2 := by
          rw [← IsLocalization.mk'_spec' B pr.1 dN, ← IsLocalization.mk'_spec' B pr.2 dN]
          exact congrArg (algebraMap S B dN.1 * ·) hpr
        rw [map_sub, h1, sub_self]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers s) B _).mp hsub
      refine ⟨m, sub_eq_zero.mp (by rw [← mul_sub]; exact hm)⟩
    let M : ℕ := (Sw ×ˢ Sw).sup fun pr =>
      if hpr : locAwayRev_ιBN s N pr.1 = locAwayRev_ιBN s N pr.2 then
        (hcol_M pr hpr).choose
      else 0
    have hw_M : Finsupp.lmapDomain B B
        (iterFreeFun (k := k) (fun x : S => s ^ M * x) q) w₀ = 0 := by
      refine lmapDomain_iterFreeFun_eq_zero_of_fiber
        (locAwayRev_ιBN s N) (fun x => s ^ M * x) q w₀ hw₀ ?_
      intro x₁ hx₁ x₂ hx₂ hcol
      have hmle : (hcol_M (x₁, x₂) hcol).choose ≤ M := by
        have hmem : (x₁, x₂) ∈ Sw ×ˢ Sw :=
          Finset.mem_product.mpr ⟨by simpa [Sw] using hx₁, by simpa [Sw] using hx₂⟩
        have hle := Finset.le_sup (f := fun pr : S × S =>
          if hpr : locAwayRev_ιBN s N pr.1 = locAwayRev_ιBN s N pr.2 then
            (hcol_M pr hpr).choose
          else 0) hmem
        rw [dif_pos hcol] at hle
        exact hle
      have hspec := (hcol_M (x₁, x₂) hcol).choose_spec
      have hpow : s ^ M = s ^ (M - (hcol_M (x₁, x₂) hcol).choose) *
          s ^ (hcol_M (x₁, x₂) hcol).choose := by
        rw [← pow_add, Nat.sub_add_cancel hmle]
      rw [hpow, mul_assoc, hspec, ← mul_assoc]
    have hmul_nat_ε :
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q)
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde 1 ^ M * x) q) z₀) =
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => s ^ M * x) q)
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q) z₀) := by
      change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q)).comp
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde 1 ^ M * x) q))) z₀ =
        ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => s ^ M * x) q)).comp
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q))) z₀
      rw [locAwayRev_lmap_comp, locAwayRev_lmap_comp]
      refine congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) z₀)
        (funext fun x => ?_)
      change resFace k S 0 0 (locAwayRev_sTilde s 1 ^ M * x) = s ^ M * resFace k S 0 0 x
      rw [map_mul, map_pow, locAwayRev_sTilde_face s 0 0]; rfl
    let z₁ := Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde 1 ^ M * x) q) z₀
    have hz₁ : Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S 0 0)) q) z₁ = 0 := by
      rw [hmul_nat_ε]; exact hw_M
    obtain ⟨v₁, hv₁⟩ := (locAwayRev_hexact_S (k := k) s q).2.1 z₁ |>.mp hz₁
    refine ⟨Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN s (N + M) 1) q) v₁, ?_⟩
    rw [locAwayRev_hd_nat s q (N + M) 0 v₁, hv₁]
    change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN s (N + M) 0) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde 1 ^ M * x) q))) z₀ = _
    rw [locAwayRev_lmap_comp]
    exact congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) z₀)
      (funext (locAwayRev_hι_mul s N M 0))
  · rintro ⟨v, rfl⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    have h0 : (locAwayRev_ψ (k := k) s 0).comp (locAwayRev_d (k := k) s 0 0) =
        (locAwayRev_ψ (k := k) s 0).comp (locAwayRev_d (k := k) s 0 1) := by
      rw [locAwayRev_ψ_comp_d s 0 0, locAwayRev_ψ_comp_d s 0 1]
    have heq :
        Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)
          (Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s 0 0) q) v) =
        Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)
          (Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s 0 1) q) v) := by
      change ((Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)).comp
          (Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s 0 0) q))) v =
        ((Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)).comp
          (Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s 0 1) q))) v
      simp only [iterFreeMap_coe]
      rw [locAwayRev_lmap_comp, locAwayRev_lmap_comp]
      exact congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) v)
        (congrArg (⇑) h0)
    rw [heq, add_neg_cancel]

private lemma locAwayRev_hrow_exact_succ {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (s : S) (q p : ℕ) :
    let B := Localization.Away s
    let dH : ∀ r,
        (iterFree k (Localization.Away (locAwayRev_sTilde (k := k) s (r + 2))) q →₀ B) →ₗ[B]
        (iterFree k (Localization.Away (locAwayRev_sTilde (k := k) s (r + 1))) q →₀ B) :=
      fun r => ∑ i : Fin (r + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s r i) q)
    Function.Exact (dH (p + 1)) (dH p) := by
  classical
  dsimp only
  let B := Localization.Away s
  let sTilde := locAwayRev_sTilde (k := k) s
  let Q : ℕ → Type := fun r => Localization.Away (sTilde (r + 1))
  let d := locAwayRev_d (k := k) s
  let dH : ∀ r, (iterFree k (Q (r + 1)) q →₀ B) →ₗ[B] (iterFree k (Q r) q →₀ B) :=
    fun r => ∑ i : Fin (r + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeMap (d r i) q)
  intro z
  constructor
  · intro hz
    obtain ⟨N, z₀, rfl⟩ := locAwayRev_hlift_z s q (p + 1) z
    let w₀ := (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q)) z₀
    have hw₀ : Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN s N p) q) w₀ = 0 := by
      rw [← locAwayRev_hd_nat s q N p z₀, hz]
    let Sw : Finset (iterFree k S (p + 1)) := w₀.support.biUnion (iterFreeSupport (k := k) q)
    have hcol_M : ∀ pr : iterFree k S (p + 1) × iterFree k S (p + 1),
        locAwayRev_ιN (k := k) s N p pr.1 = locAwayRev_ιN (k := k) s N p pr.2 →
        ∃ m : ℕ, sTilde (p + 1) ^ m * pr.1 = sTilde (p + 1) ^ m * pr.2 := fun pr hpr => by
      have hsub : algebraMap (iterFree k S (p + 1)) (Q p) (pr.1 - pr.2) = 0 := by
        let dN : Submonoid.powers (sTilde (p + 1)) := ⟨sTilde (p + 1) ^ N, ⟨N, rfl⟩⟩
        have h1 : algebraMap (iterFree k S (p + 1)) (Q p) pr.1 =
            algebraMap (iterFree k S (p + 1)) (Q p) pr.2 := by
          rw [← IsLocalization.mk'_spec' (Q p) pr.1 dN,
            ← IsLocalization.mk'_spec' (Q p) pr.2 dN]
          exact congrArg (algebraMap (iterFree k S (p + 1)) (Q p) dN.1 * ·) hpr
        rw [map_sub, h1, sub_self]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (sTilde (p + 1))) (Q p) _).mp hsub
      refine ⟨m, sub_eq_zero.mp (by rw [← mul_sub]; exact hm)⟩
    let M : ℕ := (Sw ×ˢ Sw).sup fun pr =>
      if hpr : locAwayRev_ιN (k := k) s N p pr.1 = locAwayRev_ιN (k := k) s N p pr.2 then
        (hcol_M pr hpr).choose
      else 0
    have hw_M : Finsupp.lmapDomain B B
        (iterFreeFun (k := k) (fun x => sTilde (p + 1) ^ M * x) q) w₀ = 0 := by
      refine lmapDomain_iterFreeFun_eq_zero_of_fiber
        (locAwayRev_ιN s N p) (fun x => sTilde (p + 1) ^ M * x) q w₀ hw₀ ?_
      intro x₁ hx₁ x₂ hx₂ hcol
      have hmle : (hcol_M (x₁, x₂) hcol).choose ≤ M := by
        have hmem : (x₁, x₂) ∈ Sw ×ˢ Sw :=
          Finset.mem_product.mpr ⟨by simpa [Sw] using hx₁, by simpa [Sw] using hx₂⟩
        have hle := Finset.le_sup (f := fun pr : iterFree k S (p + 1) × iterFree k S (p + 1) =>
          if hpr : locAwayRev_ιN (k := k) s N p pr.1 = locAwayRev_ιN (k := k) s N p pr.2 then
            (hcol_M pr hpr).choose
          else 0) hmem
        rw [dif_pos hcol] at hle
        exact hle
      have hspec := (hcol_M (x₁, x₂) hcol).choose_spec
      have hpow : sTilde (p + 1) ^ M =
          sTilde (p + 1) ^ (M - (hcol_M (x₁, x₂) hcol).choose) *
          sTilde (p + 1) ^ (hcol_M (x₁, x₂) hcol).choose := by
        rw [← pow_add, Nat.sub_add_cancel hmle]
      rw [hpow, mul_assoc, hspec, ← mul_assoc]
    have hmul_nat_d :
        (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q))
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde (p + 2) ^ M * x) q) z₀) =
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde (p + 1) ^ M * x) q)
          ((∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q)) z₀) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q)).comp
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde (p + 2) ^ M * x) q))) z₀ =
        ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde (p + 1) ^ M * x) q)).comp
          (Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q))) z₀
      rw [locAwayRev_lmap_comp, locAwayRev_lmap_comp]
      refine congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) z₀)
        (funext fun x => ?_)
      change resFace k S (p + 1) i (locAwayRev_sTilde s (p + 2) ^ M * x) =
        locAwayRev_sTilde s (p + 1) ^ M * resFace k S (p + 1) i x
      rw [map_mul, map_pow, locAwayRev_sTilde_face s (p + 1) i]
    let z₁ := Finsupp.lmapDomain B B
      (iterFreeFun (k := k) (fun x => sTilde (p + 2) ^ M * x) q) z₀
    have hz₁ : (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeFun (k := k) (⇑(resFace k S (p + 1) i)) q)) z₁ = 0 := by
      rw [hmul_nat_d]; exact hw_M
    obtain ⟨v₁, hv₁⟩ := (locAwayRev_hexact_S (k := k) s q).2.2 p z₁ |>.mp hz₁
    refine ⟨Finsupp.lmapDomain B B
      (iterFreeFun (k := k) (locAwayRev_ιN s (N + M) (p + 2)) q) v₁, ?_⟩
    rw [locAwayRev_hd_nat s q (N + M) (p + 1) v₁, hv₁]
    change ((Finsupp.lmapDomain B B (iterFreeFun (k := k) (locAwayRev_ιN s (N + M) (p + 1)) q)).comp
      (Finsupp.lmapDomain B B (iterFreeFun (k := k) (fun x => sTilde (p + 2) ^ M * x) q))) z₀ = _
    rw [locAwayRev_lmap_comp]
    exact congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q) z₀)
      (funext (locAwayRev_hι_mul s N M (p + 1)))
  · rintro ⟨v, rfl⟩
    have hcomp0 : (dH p).comp (dH (p + 1)) = 0 := by
      refine alternating_sum_comp_eq_zero (p + 1) _ _ fun i j hij => ?_
      simp only [iterFreeMap_coe]
      rw [locAwayRev_lmap_comp, locAwayRev_lmap_comp]
      have hdd : (d p i).comp (d (p + 1) j.succ) = (d p j).comp (d (p + 1) i.castSucc) := by
        apply AlgHom.coe_ringHom_injective
        refine IsLocalization.ringHom_ext (Submonoid.powers (sTilde (p + 3))) ?_
        refine RingHom.ext fun x => ?_
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
          Function.comp_apply, AlgHom.comp_apply, d, locAwayRev_d, liftLocAway_algebraMap]
        exact congrArg (algebraMap _ (Q p))
          (AlgHom.congr_fun (resFace_comp_resFace (p + 1) i j hij) x)
      exact congrArg (fun f => Finsupp.lmapDomain B B (iterFreeFun (k := k) f q))
        (congrArg (⇑) hdd)
    exact LinearMap.congr_fun hcomp0 v

/-- Row exactness helper for `cotangentQuasiIso_localization_away_rev`. -/
private lemma locAwayRev_hrow {k S : Type} [Field k] [CommRing S] [Algebra k S] (s : S) (q : ℕ) :
    let B := Localization.Away s
    let Q : ℕ → Type := fun p => Localization.Away (locAwayRev_sTilde (k := k) s (p + 1))
    let dH : ∀ p, (iterFree k (Q (p + 1)) q →₀ B) →ₗ[B] (iterFree k (Q p) q →₀ B) :=
      fun p => ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_d (k := k) s p i) q)
    let εH : (iterFree k (Q 0) q →₀ B) →ₗ[B] (iterFree k B q →₀ B) :=
      Finsupp.lmapDomain B B (iterFreeMap (locAwayRev_ψ (k := k) s 0) q)
    Function.Surjective εH ∧ Function.Exact (dH 0) εH ∧
      ∀ p, Function.Exact (dH (p + 1)) (dH p) :=
  ⟨locAwayRev_hrow_surj s q, locAwayRev_hrow_exact0 s q, fun p => locAwayRev_hrow_exact_succ s q p⟩

/-- `Ω[Localization.Away g ⁄ k]` is projective (indeed free) over `Localization.Away g` for any
polynomial `g : MvPolynomial τ k`. -/
private lemma projective_kaehler_localization_mvPolynomial {k τ : Type} [CommRing k]
    (g : MvPolynomial τ k) :
    Module.Projective (Localization.Away g) Ω[Localization.Away g ⁄ k] := by
  classical
  let A := MvPolynomial τ k
  let M := Localization.Away g
  let toF : (M ⊗[A] (τ →₀ A)) →ₗ[M] (τ →₀ M) :=
    (Finsupp.mapRange.linearMap (Algebra.linearMap A M)).liftBaseChange M
  let invF : (τ →₀ M) →ₗ[M] (M ⊗[A] (τ →₀ A)) :=
    Finsupp.lsum M fun idx => LinearMap.toSpanSingleton M _ ((1 : M) ⊗ₜ[A] Finsupp.single idx 1)
  let eF : (M ⊗[A] (τ →₀ A)) ≃ₗ[M] (τ →₀ M) :=
    LinearEquiv.ofLinearMap toF invF
      (Finsupp.lhom_ext' fun idx =>
        LinearMap.ext_ring (by simp [toF, invF, LinearMap.liftBaseChange_tmul]))
      (LinearMap.ext fun z => z.induction_on (by simp) (fun b f => by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
          | single idx r =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF,
              LinearMap.liftBaseChange_tmul, Finsupp.mapRange.linearMap_apply,
              Finsupp.mapRange_single, Algebra.linearMap_apply, Finsupp.smul_single,
              Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul, mul_comm,
              ← Algebra.smul_def, TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul,
              mul_one])
        (fun u v hu hv => by simp [map_add, hu, hv]))
  let e1 : (M ⊗[A] (τ →₀ A)) ≃ₗ[M] (M ⊗[A] Ω[A ⁄ k]) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl M M)
      (KaehlerDifferential.mvPolynomialEquiv k τ).symm
  exact Module.Projective.of_equiv (eF.symm.trans (e1.trans (kaehlerLocalizationAwayEquiv (k :=
    k) g)))

/-- Base-changed exactness of `cotangentDiffBase` along `S → Localization.Away s`. -/
private lemma locAwayRev_base_exact {k S : Type} [Field k] [CommRing S] [Algebra k S] (s : S)
    (hB : CotangentComplexQuasiIsoToKaehler k (Localization.Away s)) :
    ∀ p : ℕ,
      Function.Exact
        (cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)) (p + 1))
        (cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)) p) :=
  simplicialAlg_cotangent_transfer_rev
    (Q := fun p => Localization.Away (locAwayRev_sTilde (k := k) s (p + 1)))
    (locAwayRev_d (k := k) s)
    (locAwayRev_ψ (k := k) s 0)
    (locAwayRev_ψ (k := k) s)
    rfl
    (locAwayRev_ψ_comp_d s)
    (fun p => cotangentQuasiIso_localization_mvPolynomial (locAwayRev_sTilde (k := k) s (p + 1)))
    (fun p => projective_kaehler_localization_mvPolynomial (locAwayRev_sTilde (k := k) s (p + 1)))
    (cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)))
    (locAwayRev_eK s)
    (locAwayRev_hrow s)
    (locAwayRev_hεV s)
    hB

/-- Denominator clearing for `cotangentDiff` from exactness of `cotangentDiffBase` into
`Localization.Away s`. -/
private lemma range_cotangentDiff_smul_pow_of_exact_base {k S : Type} [CommRing k]
    [CommRing S] [Algebra k S] (s : S)
    (hbase_exact : ∀ p : ℕ,
      Function.Exact
        (cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)) (p + 1))
        (cotangentDiffBase (IsScalarTower.toAlgHom k S (Localization.Away s)) p)) :
    ∀ (n : ℕ) (z : iterFree k S (n + 1) →₀ S),
      cotangentDiff k S n z = 0 →
      ∃ N : ℕ, s ^ N • z ∈ LinearMap.range (cotangentDiff k S (n + 1)) := by
  classical
  let B := Localization.Away s
  intro n z hz
  let pushS : ∀ m : ℕ, (iterFree k S m →₀ S) →ₗ[S] (iterFree k S m →₀ B) := fun _ =>
    Finsupp.mapRange.linearMap (Algebra.linearMap S B)
  have hpush_diff : ∀ (m : ℕ) (x : iterFree k S (m + 1) →₀ S),
      cotangentDiffBase (IsScalarTower.toAlgHom k S B) m (pushS (m + 1) x) =
      pushS m (cotangentDiff k S m x) := by
    intro m x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single P a =>
      simp only [cotangentDiffBase, cotangentDiff, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [pushS, Finsupp.mapRange.linearMap_apply, Algebra.linearMap_apply,
        Finsupp.mapRange_single]
      refine Fin.cases ?_ ?_ i
      · rw [cotangentFaceBase_zero_single, cotangentFace_zero_single]
        ext t
        simp [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, apply_ite (algebraMap S B), Algebra.smul_def, map_mul, map_zero,
          map_sum]
      · intro j
        rw [cotangentFaceBase_succ_single, cotangentFace_succ_single, Finsupp.mapRange_single]
        rfl
  have hzB : cotangentDiffBase (IsScalarTower.toAlgHom k S B) n (pushS (n + 1) z) = 0 := by
    rw [hpush_diff, hz, map_zero]
  obtain ⟨wB, hwB⟩ := (hbase_exact n (pushS (n + 1) z)).mp hzB
  have hex_w : ∀ t : iterFree k S (n + 2), ∃ (m : ℕ) (a : S),
      IsLocalization.mk' B a (⟨s ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers s) = wB t := fun t => by
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, h⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) (wB t)
    exact ⟨m, a, h⟩
  let N₁ : ℕ := wB.support.sup fun t => (hex_w t).choose
  let w : iterFree k S (n + 2) →₀ S :=
    wB.support.sum fun t =>
      Finsupp.single t (s ^ (N₁ - (hex_w t).choose) * (hex_w t).choose_spec.choose)
  have hw_eq : pushS (n + 2) w = algebraMap S B (s ^ N₁) • wB := by
    ext t
    rw [Finsupp.smul_apply, smul_eq_mul]
    change algebraMap S B (w t) = algebraMap S B (s ^ N₁) * wB t
    simp only [w, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases ht : t ∈ wB.support
    · rw [Finset.sum_eq_single t]
      · simp only [↓reduceIte, map_mul]
        have hle : (hex_w t).choose ≤ N₁ := Finset.le_sup (f := fun u => (hex_w u).choose) ht
        have hspec := (hex_w t).choose_spec.choose_spec
        have hmul := IsLocalization.mk'_spec' B (hex_w t).choose_spec.choose
          (⟨s ^ (hex_w t).choose, ⟨(hex_w t).choose, rfl⟩⟩ : Submonoid.powers s)
        rw [hspec] at hmul
        have hpow : s ^ N₁ = s ^ (N₁ - (hex_w t).choose) * s ^ (hex_w t).choose := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, map_mul, mul_assoc, hmul]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd ht h
    · rw [Finset.sum_eq_zero (fun u hu => by
        have hne : u ≠ t := fun h => ht (h ▸ hu)
        simp [hne]), map_zero, Finsupp.notMem_support_iff.mp ht, mul_zero]
  let err : iterFree k S (n + 1) →₀ S := cotangentDiff k S (n + 1) w - s ^ N₁ • z
  have herrB : pushS (n + 1) err = 0 := by
    rw [show err = cotangentDiff k S (n + 1) w - s ^ N₁ • z from rfl, map_sub, ← hpush_diff,
      hw_eq, map_smul, hwB, map_smul, algebraMap_smul, sub_self]
  have herr_ann : ∀ t : iterFree k S (n + 1), ∃ m : ℕ, s ^ m * err t = 0 := fun t => by
    have h0 : algebraMap S B (err t) = 0 := congrArg (fun f => f t) herrB
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) B _).mp h0
    exact ⟨m, hm⟩
  let N₂ : ℕ := err.support.sup fun t => (herr_ann t).choose
  have hN₂ : s ^ N₂ • err = 0 := by
    ext t
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
    by_cases ht : t ∈ err.support
    · have hle : (herr_ann t).choose ≤ N₂ := Finset.le_sup (f := fun u => (herr_ann u).choose) ht
      have hpow : s ^ N₂ = s ^ (N₂ - (herr_ann t).choose) * s ^ (herr_ann t).choose := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, mul_assoc, (herr_ann t).choose_spec, mul_zero]
    · rw [Finsupp.notMem_support_iff.mp ht, mul_zero]
  refine ⟨N₂ + N₁, s ^ N₂ • w, ?_⟩
  rw [map_smul]
  have hsub0 : s ^ N₂ • cotangentDiff k S (n + 1) w - s ^ N₂ • (s ^ N₁ • z) = 0 := by
    rw [← smul_sub]; exact hN₂
  rw [sub_eq_zero.mp hsub0, smul_smul, ← pow_add]

/-- **App 3a**: Reverse localization transfer for `L_{S/k}` along `s : S`: if `Localization.Away s`
satisfies `CotangentComplexQuasiIsoToKaehler k`, then every cycle `z` of `cotangentDiff k S n`
becomes a boundary after multiplying by a power of `s`. -/
private lemma cotangentQuasiIso_localization_away_rev {k S : Type} [Field k]
    [CommRing S] [Algebra k S] (s : S)
    (hB : CotangentComplexQuasiIsoToKaehler k (Localization.Away s)) :
    ∀ (n : ℕ) (z : iterFree k S (n + 1) →₀ S),
      cotangentDiff k S n z = 0 →
      ∃ N : ℕ, s ^ N • z ∈ LinearMap.range (cotangentDiff k S (n + 1)) :=
  range_cotangentDiff_smul_pow_of_exact_base s (locAwayRev_base_exact s hB)

/-- **App 3b (Main smooth cotangent theorem)**: Every smooth algebra over a field `k` satisfies
`CotangentComplexQuasiIsoToKaehler k S`. -/
lemma cotangentQuasiIso_of_smooth {k S : Type} [Field k]
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] :
    CotangentComplexQuasiIsoToKaehler k S := by
  refine ⟨cotangentAug_surjective (k := k) (A := S),
    exact_cotangentDiff_zero_cotangentAug (k := k) (A := S), ?_⟩
  obtain ⟨U, hU_top, hU_std⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k S
  intro n z
  constructor
  · intro hz
    let I : Ideal S :=
      { carrier := { r : S | r • z ∈ LinearMap.range (cotangentDiff k S (n + 1)) }
        add_mem' := fun {a b} ha hb => by
          show (a + b) • z ∈ LinearMap.range (cotangentDiff k S (n + 1))
          rw [add_smul]
          exact Submodule.add_mem _ ha hb
        zero_mem' := by
          show (0 : S) • z ∈ LinearMap.range (cotangentDiff k S (n + 1))
          rw [zero_smul]
          exact Submodule.zero_mem _
        smul_mem' := fun c {a} ha => by
          show (c * a) • z ∈ LinearMap.range (cotangentDiff k S (n + 1))
          rw [mul_smul]
          exact Submodule.smul_mem _ c ha }
    have hU_rad : U ⊆ (I.radical : Set S) := fun s hs => by
      haveI : Algebra.IsStandardSmooth k (Localization.Away s) := hU_std s hs
      exact cotangentQuasiIso_localization_away_rev s
        (cotangentQuasiIso_of_isStandardSmooth (k := k) (B := Localization.Away s)) n z hz
    have htop : (⊤ : Ideal S) ≤ I.radical := by
      rw [← hU_top, Ideal.span_le]; exact hU_rad
    obtain ⟨m, hm⟩ := htop (Submodule.mem_top : (1 : S) ∈ ⊤)
    rw [one_pow] at hm
    simpa [I] using hm
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (cotangentDiff_comp_cotangentDiff (k := k) (A := S) n) w

end SmoothCotangent

/-! ### Part D: Filtered-colimit descent of smoothness and proof of `main` -/

section FilteredColimitDescent

/-- If `0 → M₁ → M₂ → M₃ → 0` is a short exact sequence of `A`-modules with `M₂` and `M₃` flat,
then `M₁` is flat. -/
private lemma flat_of_shortExact {A M₁ M₂ M₃ : Type} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    [Module.Flat A M₂] [Module.Flat A M₃] :
    Module.Flat A M₁ := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {a} {x} hax => ?_
  have hfx : ∑ i : Fin l, a i • f (x i) = 0 := by
    have := congrArg f hax
    simpa [map_sum, map_smul] using this
  obtain ⟨m, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hfx
  let u : (Fin m →₀ A) →ₗ[A] M₃ := Finsupp.linearCombination A (fun j => g (y j))
  let v : Fin l → (Fin m →₀ A) := fun i => ∑ j : Fin m, c i j • Finsupp.single j (1 : A)
  let K : Submodule A (Fin m →₀ A) := Submodule.span A (Set.range v)
  haveI : Module.Finite A K := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range v))
  have huK : u.comp K.subtype = 0 := by
    refine LinearMap.ext fun ⟨r, hr⟩ => ?_
    change u r = 0
    have hle : K ≤ LinearMap.ker u := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [v, u, map_sum, map_smul, Finsupp.linearCombination_single, one_smul]
      simp_rw [← map_smul]
      rw [← map_sum, ← hy i, (hfg _).mpr ⟨x i, rfl⟩]
    exact LinearMap.mem_ker.mp (hle hr)
  obtain ⟨d, p, q, hpq, hpK⟩ :=
    Module.Flat.exists_factorization_of_comp_eq_zero_of_free
      (R := A) (M := M₃) (K := ↥K) (N := Fin m →₀ A) (f := K.subtype) (x := u) huK
  let z : Fin d → M₂ := fun r => (hg (q (Finsupp.single r 1))).choose
  have hz : ∀ r : Fin d, g (z r) = q (Finsupp.single r 1) := fun r =>
    (hg (q (Finsupp.single r 1))).choose_spec
  let yTilde : Fin m → M₂ := fun j => y j - ∑ r : Fin d, (p (Finsupp.single j 1) r) • z r
  have hgy : ∀ j : Fin m, g (yTilde j) = 0 := fun j => by
    simp only [yTilde, map_sub, map_sum, map_smul, hz]
    have hq : ∑ r : Fin d, (p (Finsupp.single j 1) r) • q (Finsupp.single r 1) =
        q (p (Finsupp.single j 1)) := by
      conv_rhs => rw [← Finsupp.sum_single (p (Finsupp.single j 1))]
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, ← LinearMap.comp_apply, ← hpq]
    simp [u, sub_self]
  let w : Fin m → M₁ := fun j => ((hfg (yTilde j)).mp (hgy j)).choose
  have hw : ∀ j : Fin m, f (w j) = yTilde j := fun j => ((hfg (yTilde j)).mp (hgy j)).choose_spec
  refine ⟨m, c, w, fun i => hf ?_, hc⟩
  rw [map_sum]
  simp_rw [map_smul, hw, yTilde, smul_sub, Finset.sum_sub_distrib, ← hy i]
  have hzero : ∑ j : Fin m, c i j • ∑ r : Fin d, (p (Finsupp.single j 1) r) • z r = 0 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_smul]
    have hpv : p (v i) = 0 :=
      LinearMap.congr_fun hpK ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hcoef : ∑ j : Fin m, c i j * p (Finsupp.single j 1) r = p (v i) r := by
      simp only [v, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hcoef, hpv, Finsupp.zero_apply, zero_smul]
  rw [hzero, sub_zero]

/-- If `0 → M₁ → M₂ → M₃ → 0` is a short exact sequence of `A`-modules with `M₁` and `M₃`
projective, then `M₂` is projective. -/
private lemma projective_of_shortExact {A M₁ M₂ M₃ : Type} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    [Module.Projective A M₁] [Module.Projective A M₃] :
    Module.Projective A M₂ := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hker : ∀ x : M₂, g (x - s (g x)) = 0 := fun x => by
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  let rFun : M₂ → M₁ := fun x => ((hfg (x - s (g x))).mp (hker x)).choose
  have hr : ∀ x : M₂, f (rFun x) = x - s (g x) := fun x =>
    ((hfg (x - s (g x))).mp (hker x)).choose_spec
  let e : M₂ ≃ₗ[A] M₁ × M₃ :=
    { toFun := fun x => (rFun x, g x)
      map_add' := fun x y => Prod.ext (hf (by
        rw [Prod.fst_add]; dsimp only
        rw [map_add, hr, hr, hr, map_add, map_add]; abel)) (map_add g x y)
      map_smul' := fun c x => Prod.ext (hf (by
        rw [Prod.smul_fst, RingHom.id_apply]; dsimp only
        rw [map_smul, hr, hr, map_smul, map_smul, smul_sub]))
        (map_smul g c x)
      invFun := fun p => f p.1 + s p.2
      left_inv := fun x => by dsimp only; rw [hr, sub_add_cancel]
      right_inv := fun ⟨x₁, x₃⟩ => Prod.ext (hf (by
        dsimp only
        have hgf : g (f x₁) = 0 := (hfg _).mpr ⟨x₁, rfl⟩
        have hgs : g (s x₃) = x₃ := LinearMap.congr_fun hs x₃
        rw [hr, map_add, hgf, zero_add, hgs, add_sub_cancel_right])) (by
        dsimp only
        have hgf : g (f x₁) = 0 := (hfg _).mpr ⟨x₁, rfl⟩
        have hgs : g (s x₃) = x₃ := LinearMap.congr_fun hs x₃
        rw [map_add, hgf, zero_add, hgs]) }
  exact Module.Projective.of_equiv e.symm

/-- Base change of a projective `R`-module to an `R`-algebra `C` is projective over `C`. -/
private lemma projective_baseChange {R C M : Type} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup M] [Module R M] [Module.Projective R M] :
    Module.Projective C (C ⊗[R] M) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) LinearMap.id
    (fun m => ⟨Finsupp.single m 1, by simp⟩)
  let eFree : (C ⊗[R] (M →₀ R)) ≃ₗ[C] (M →₀ C) :=
    let toF : (C ⊗[R] (M →₀ R)) →ₗ[C] (M →₀ C) :=
      (Finsupp.mapRange.linearMap (Algebra.linearMap R C)).liftBaseChange C
    let invF : (M →₀ C) →ₗ[C] (C ⊗[R] (M →₀ R)) :=
      Finsupp.lsum C fun m => LinearMap.toSpanSingleton C _ ((1 : C) ⊗ₜ[R] Finsupp.single m 1)
    LinearEquiv.ofLinearMap toF invF
      (Finsupp.lhom_ext' fun m => LinearMap.ext_ring (by simp [toF, invF,
        LinearMap.liftBaseChange_tmul]))
      (LinearMap.ext fun z => z.induction_on (by simp) (fun c f => by
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
          | single m r =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF,
              LinearMap.liftBaseChange_tmul, Finsupp.mapRange.linearMap_apply,
              Finsupp.mapRange_single, Algebra.linearMap_apply, Finsupp.smul_single,
              Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul, mul_comm,
              ← Algebra.smul_def, TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul,
                mul_one])
        (fun u v hu hv => by simp [map_add, hu, hv]))
  let sC : (C ⊗[R] M) →ₗ[C] (M →₀ C) := eFree.toLinearMap.comp (s.baseChange C)
  let pC : (M →₀ C) →ₗ[C] (C ⊗[R] M) :=
    ((Finsupp.linearCombination R (id : M → M)).baseChange C).comp eFree.symm.toLinearMap
  have hpCsC : pC.comp sC = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    change ((Finsupp.linearCombination R (id : M → M)).baseChange C)
      (eFree.symm (eFree ((s.baseChange C) z))) = z
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs,
      LinearMap.baseChange_id, LinearMap.id_apply]
  exact Module.Projective.of_split sC pC hpCsC

open Classical in
/-- If `f : α → β` is injective on `p₁.vars ∪ p₂.vars` and `rename f p₁ = rename f p₂`, then
`p₁ = p₂`. -/
private lemma mvPolynomial_rename_eq_of_injOn {k α β : Type} [CommRing k] (f : α → β)
    (p₁ p₂ : MvPolynomial α k)
    (hinj : ∀ a₁ ∈ p₁.vars ∪ p₂.vars, ∀ a₂ ∈ p₁.vars ∪ p₂.vars, f a₁ = f a₂ → a₁ = a₂)
    (h : MvPolynomial.rename f p₁ = MvPolynomial.rename f p₂) : p₁ = p₂ := by
  classical
  let S := p₁.vars ∪ p₂.vars
  by_cases hS : S.Nonempty
  · obtain ⟨a₀, _⟩ := hS
    let g : β → α := fun b => if hb : ∃ a ∈ S, f a = b then hb.choose else a₀
    have hgf : ∀ a ∈ S, g (f a) = a := fun a ha => by
      have hex : ∃ a' ∈ S, f a' = f a := ⟨a, ha, rfl⟩
      simp only [g, dif_pos hex]
      exact hinj _ hex.choose_spec.1 a ha hex.choose_spec.2
    have hleft : ∀ p : MvPolynomial α k, p.vars ⊆ S →
        MvPolynomial.rename g (MvPolynomial.rename f p) = p := fun p hp => by
      rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
      have h1 : iterFreeFun (k := k) (g ∘ f) 1 p = iterFreeFun (k := k) id 1 p :=
        iterFreeFun_congr_on (k := k) 1 p fun a ha => by
          obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
          rw [Finset.mem_singleton.mp hau]
          exact hgf u (hp hu)
      simpa [iterFreeFun] using h1
    rw [← hleft p₁ Finset.subset_union_left, ← hleft p₂ Finset.subset_union_right, h]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hv1 : p₁.vars = ∅ := Finset.subset_empty.mp (hS ▸ Finset.subset_union_left)
    have hv2 : p₂.vars = ∅ := Finset.subset_empty.mp (hS ▸ Finset.subset_union_right)
    have hC : ∀ p : MvPolynomial α k, p.vars = ∅ →
        p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      intro p hp
      refine MvPolynomial.ext _ _ fun d => ?_
      by_cases hd : d = 0
      · subst hd
        rw [MvPolynomial.coeff_C, if_pos rfl]
        rfl
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
        by_contra hne
        obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hd
        have hav : a ∈ p.vars :=
          (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hne,
            ha⟩
        rw [hp] at hav
        exact Finset.notMem_empty a hav
    rw [hC p₁ hv1, hC p₂ hv2]
    congr 1
    have h1 := congrArg (⇑(MvPolynomial.constantCoeff : MvPolynomial β k →+* k)) h
    simpa [MvPolynomial.constantCoeff_rename] using h1

/-- Filtered-colimit lifting and equality lemmas for `CommAlgCat.{0} k`. -/
private lemma filtered_colimit_surj_and_eq {k : Type} [CommRing k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k) (c : Cocone B) (hc : IsColimit c) :
    (∀ a : c.pt, ∃ (i : I) (x : B.obj i), (c.ι.app i).hom x = a) ∧
    (∀ {i : I} (x y : B.obj i), (c.ι.app i).hom x = (c.ι.app i).hom y →
      ∃ (j : I) (u : i ⟶ j), (B.map u).hom x = (B.map u).hom y) := by
  have hcU := isColimitOfPreserves (commAlgCatEquivUnder (CommRingCat.of k)).functor hc
  have hcR := isColimitOfPreserves (Under.forget (CommRingCat.of k)) hcU
  have hcT := isColimitOfPreserves (forget CommRingCat) hcR
  constructor
  · intro a
    obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hcT a
    exact ⟨i, x, hx⟩
  · intro i x y hxy
    obtain ⟨j, u₁, u₂, heq⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ hcT (i := i) (j := i) (xi := x) (xj := y)).mp hxy
    let m : I := IsFiltered.coeq u₁ u₂
    let w : j ⟶ m := IsFiltered.coeqHom u₁ u₂
    have hw : u₁ ≫ w = u₂ ≫ w := IsFiltered.coeq_condition u₁ u₂
    refine ⟨m, u₁ ≫ w, ?_⟩
    have h1 : (B.map (u₁ ≫ w)).hom x = (B.map w).hom ((B.map u₁).hom x) := by
      rw [Functor.map_comp]; rfl
    have h2 : (B.map (u₂ ≫ w)).hom y = (B.map w).hom ((B.map u₂).hom y) := by
      rw [Functor.map_comp]; rfl
    rw [h1, show (B.map u₁).hom x = (B.map u₂).hom y from heq, ← h2, ← hw]

/-- Lift a `Finset` of elements of `c.pt` to a single stage `j` above `i₀`. -/
private lemma filtered_colimit_lift_finset_above {k : Type} [CommRing k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k) (c : Cocone B) (hc : IsColimit c)
    (i₀ : I) (S : Finset c.pt) :
    ∃ (j : I) (_ : i₀ ⟶ j) (lift : c.pt → B.obj j),
      ∀ a ∈ S, (c.ι.app j).hom (lift a) = a := by
  classical
  obtain ⟨hFC1, _⟩ := filtered_colimit_surj_and_eq B c hc
  induction S using Finset.induction_on with
  | empty => exact ⟨i₀, 𝟙 i₀, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a₀ S _ ih =>
    obtain ⟨j₁, u₁, lift₁, hlift₁⟩ := ih
    obtain ⟨j₂, x₀, hx₀⟩ := hFC1 a₀
    let j := IsFiltered.max j₁ j₂
    let v₁ : j₁ ⟶ j := IsFiltered.leftToMax j₁ j₂
    let v₂ : j₂ ⟶ j := IsFiltered.rightToMax j₁ j₂
    refine ⟨j, u₁ ≫ v₁, fun a => if a = a₀ then (B.map v₂).hom x₀ else (B.map v₁).hom (lift₁ a), ?_⟩
    intro a ha
    dsimp only
    rcases Finset.mem_insert.mp ha with rfl | haS
    · rw [if_pos rfl]
      have hw := congrArg (fun f : B.obj j₂ ⟶ c.pt => f.hom x₀) (c.w v₂)
      exact hw.trans hx₀
    · by_cases heq : a = a₀
      · subst heq
        rw [if_pos rfl]
        have hw := congrArg (fun f : B.obj j₂ ⟶ c.pt => f.hom x₀) (c.w v₂)
        exact hw.trans hx₀
      · rw [if_neg heq]
        have hw := congrArg (fun f : B.obj j₁ ⟶ c.pt => f.hom (lift₁ a)) (c.w v₁)
        exact hw.trans (hlift₁ a haS)

/-- Kill a `Finset` of elements of `B.obj i` that map to `0` in `c.pt` at a single stage `i ⟶ j`. -/
private lemma filtered_colimit_kill_finset {k : Type} [CommRing k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k) (c : Cocone B) (hc : IsColimit c)
    {i : I} (T : Finset (B.obj i)) (hT : ∀ x ∈ T, (c.ι.app i).hom x = 0) :
    ∃ (j : I) (u : i ⟶ j), ∀ x ∈ T, (B.map u).hom x = 0 := by
  classical
  obtain ⟨_, hFC2⟩ := filtered_colimit_surj_and_eq B c hc
  induction T using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert x₀ T _ ih =>
    obtain ⟨j₁, u₁, hu₁⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    have hx₀ : (c.ι.app j₁).hom ((B.map u₁).hom x₀) = (c.ι.app j₁).hom 0 := by
      have hw := congrArg (fun f : B.obj i ⟶ c.pt => f.hom x₀) (c.w u₁)
      rw [map_zero]
      exact hw.trans (hT x₀ (Finset.mem_insert_self _ _))
    obtain ⟨j₂, u₂, hu₂⟩ := hFC2 ((B.map u₁).hom x₀) 0 hx₀
    refine ⟨j₂, u₁ ≫ u₂, fun x hx => ?_⟩
    have hcomp : (B.map (u₁ ≫ u₂)).hom x = (B.map u₂).hom ((B.map u₁).hom x) := by
      rw [Functor.map_comp]; rfl
    rw [hcomp]
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact hu₂.trans (map_zero _)
    · rw [hu₁ x hxT, map_zero]

/-- Equalize two elements of `iterFree k (B.obj i) n` that have the same image in `iterFree k c.pt
n`. -/
private lemma filtered_colimit_iterFree_eq {k : Type} [CommRing k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k) (c : Cocone B) (hc : IsColimit c) :
    ∀ (n : ℕ) {i : I} (t₁ t₂ : iterFree k (B.obj i) n),
      iterFreeMap (c.ι.app i).hom n t₁ = iterFreeMap (c.ι.app i).hom n t₂ →
      ∃ (j : I) (u : i ⟶ j), iterFreeMap (B.map u).hom n t₁ = iterFreeMap (B.map u).hom n t₂
  | 0, i, t₁, t₂, h => (filtered_colimit_surj_and_eq B c hc).2 t₁ t₂ h
  | n + 1, i, p₁, p₂, h => by
    classical
    let S : Finset (iterFree k (B.obj i) n) := p₁.vars ∪ p₂.vars
    -- Equalize every colliding pair in `S ×ˢ S` by induction on a finset of pairs.
    have heq_pairs : ∀ P : Finset (iterFree k (B.obj i) n × iterFree k (B.obj i) n),
        ∃ (j : I) (u : i ⟶ j), ∀ pr ∈ P,
          iterFreeMap (c.ι.app i).hom n pr.1 = iterFreeMap (c.ι.app i).hom n pr.2 →
          iterFreeMap (B.map u).hom n pr.1 = iterFreeMap (B.map u).hom n pr.2 := by
      intro P
      induction P using Finset.induction_on with
      | empty => exact ⟨i, 𝟙 i, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | @insert pr₀ P _ ih =>
        obtain ⟨j₁, u₁, hu₁⟩ := ih
        by_cases hcol : iterFreeMap (c.ι.app i).hom n pr₀.1 = iterFreeMap (c.ι.app i).hom n pr₀.2
        · have hcol1 : iterFreeMap (c.ι.app j₁).hom n (iterFreeMap (B.map u₁).hom n pr₀.1) =
              iterFreeMap (c.ι.app j₁).hom n (iterFreeMap (B.map u₁).hom n pr₀.2) := by
            have hw : ((c.ι.app j₁).hom).comp (B.map u₁).hom = (c.ι.app i).hom := by
              have := congrArg CommAlgCat.Hom.hom (c.w u₁)
              exact this
            rw [← AlgHom.comp_apply, ← iterFreeMap_comp, ← AlgHom.comp_apply, ← iterFreeMap_comp,
              hw]
            exact hcol
          obtain ⟨j₂, u₂, hu₂⟩ := filtered_colimit_iterFree_eq B c hc n _ _ hcol1
          refine ⟨j₂, u₁ ≫ u₂, fun pr hpr hpr_col => ?_⟩
          have hcomp : (B.map (u₁ ≫ u₂)).hom = (B.map u₂).hom.comp (B.map u₁).hom := by
            rw [Functor.map_comp]; rfl
          rw [hcomp, iterFreeMap_comp, AlgHom.comp_apply, AlgHom.comp_apply]
          rcases Finset.mem_insert.mp hpr with rfl | hprP
          · exact hu₂
          · rw [hu₁ pr hprP hpr_col]
        · refine ⟨j₁, u₁, fun pr hpr hpr_col => ?_⟩
          rcases Finset.mem_insert.mp hpr with rfl | hprP
          · exact absurd hpr_col hcol
          · exact hu₁ pr hprP hpr_col
    obtain ⟨j, u, hu⟩ := heq_pairs (S ×ˢ S)
    refine ⟨j, u, ?_⟩
    let q₁ := iterFreeMap (B.map u).hom (n + 1) p₁
    let q₂ := iterFreeMap (B.map u).hom (n + 1) p₂
    have hw : ((c.ι.app j).hom).comp (B.map u).hom = (c.ι.app i).hom :=
      congrArg CommAlgCat.Hom.hom (c.w u)
    have hq : MvPolynomial.rename (iterFreeMap (c.ι.app j).hom n) q₁ =
        MvPolynomial.rename (iterFreeMap (c.ι.app j).hom n) q₂ := by
      change iterFreeMap (c.ι.app j).hom (n + 1) (iterFreeMap (B.map u).hom (n + 1) p₁) =
        iterFreeMap (c.ι.app j).hom (n + 1) (iterFreeMap (B.map u).hom (n + 1) p₂)
      rw [← AlgHom.comp_apply, ← iterFreeMap_comp, ← AlgHom.comp_apply, ← iterFreeMap_comp, hw]
      exact h
    refine mvPolynomial_rename_eq_of_injOn (iterFreeMap (c.ι.app j).hom n) q₁ q₂ ?_ hq
    intro a₁ ha₁ a₂ ha₂ ha_eq
    have hmem : ∀ a ∈ q₁.vars ∪ q₂.vars, ∃ b ∈ S,
        iterFreeMap (B.map u).hom n b = a := fun a ha => by
      rcases Finset.mem_union.mp ha with h1 | h2
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h1)
        exact ⟨b, Finset.mem_union_left _ hb, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2)
        exact ⟨b, Finset.mem_union_right _ hb, rfl⟩
    obtain ⟨b₁, hb₁, rfl⟩ := hmem a₁ ha₁
    obtain ⟨b₂, hb₂, rfl⟩ := hmem a₂ ha₂
    refine hu (b₁, b₂) (Finset.mem_product.mpr ⟨hb₁, hb₂⟩) ?_
    rw [← hw, iterFreeMap_comp, AlgHom.comp_apply, AlgHom.comp_apply]
    exact ha_eq

/-- If `cotangentMap (c.ι.app j₁).hom n x = 0`, then there exists `v : j₁ ⟶ j₃` such that
`cotangentMap (B.map v).hom n x = 0`. -/
private lemma filtered_colimit_kill_cotangentMap {k : Type} [CommRing k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k) (c : Cocone B) (hc : IsColimit c)
    (n : ℕ) {j₁ : I} (x : iterFree k (B.obj j₁) n →₀ B.obj j₁)
    (hx : cotangentMap ((c.ι.app j₁).hom : B.obj j₁ →ₐ[k] c.pt) n x = 0) :
    ∃ (j₃ : I) (v : j₁ ⟶ j₃), cotangentMap (B.map v).hom n x = 0 := by
  classical
  let ιApp : ∀ i : I, B.obj i →ₐ[k] c.pt := fun i => (c.ι.app i).hom
  have hcw : ∀ {i j : I} (u : i ⟶ j), (ιApp j).comp (B.map u).hom = ιApp i :=
    fun u => congrArg CommAlgCat.Hom.hom (c.w u)
  have hpair : ∀ P : Finset (iterFree k (B.obj j₁) n × iterFree k (B.obj j₁) n),
      ∃ (j₂ : I) (v₁ : j₁ ⟶ j₂), ∀ pr ∈ P,
        iterFreeMap (ιApp j₁) n pr.1 = iterFreeMap (ιApp j₁) n pr.2 →
        iterFreeMap (B.map v₁).hom n pr.1 = iterFreeMap (B.map v₁).hom n pr.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact ⟨j₁, 𝟙 j₁, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert pr₀ P _ ih =>
      obtain ⟨j', v', hv'⟩ := ih
      by_cases hcol : iterFreeMap (ιApp j₁) n pr₀.1 = iterFreeMap (ιApp j₁) n pr₀.2
      · have hcol' : iterFreeMap (ιApp j') n (iterFreeMap (B.map v').hom n pr₀.1) =
            iterFreeMap (ιApp j') n (iterFreeMap (B.map v').hom n pr₀.2) := by
          rw [← AlgHom.comp_apply, ← iterFreeMap_comp, ← AlgHom.comp_apply, ← iterFreeMap_comp,
            hcw v']
          exact hcol
        obtain ⟨j'', v'', hv''⟩ := filtered_colimit_iterFree_eq B c hc n _ _ hcol'
        refine ⟨j'', v' ≫ v'', fun pr hpr hpc => ?_⟩
        have hcomp : (B.map (v' ≫ v'')).hom = (B.map v'').hom.comp (B.map v').hom := by
          rw [Functor.map_comp]; rfl
        rw [hcomp, iterFreeMap_comp, AlgHom.comp_apply, AlgHom.comp_apply]
        rcases Finset.mem_insert.mp hpr with rfl | hprP
        · exact hv''
        · rw [hv' pr hprP hpc]
      · refine ⟨j', v', fun pr hpr hpc => ?_⟩
        rcases Finset.mem_insert.mp hpr with rfl | hprP
        · exact absurd hpc hcol
        · exact hv' pr hprP hpc
  obtain ⟨j₂, v₁, hv₁⟩ := hpair (x.support ×ˢ x.support)
  let x₂ : iterFree k (B.obj j₂) n →₀ B.obj j₂ := cotangentMap (B.map v₁).hom n x
  have hx₂_val : ∀ u ∈ x₂.support, ιApp j₂ (x₂ u) = 0 := by
    intro u hu
    have h0 : cotangentMap (ιApp j₂) n x₂ = 0 := by
      rw [← cotangentMap_comp, hcw v₁, hx]
    have hsupp : x₂.support ⊆ x.support.image (⇑(iterFreeMap (B.map v₁).hom n)) := fun r hr =>
      Finsupp.mapDomain_support (Finsupp.support_mapRange (hf := map_zero _) hr)
    have hinj_supp : ∀ u₁ ∈ x₂.support, ∀ u₂ ∈ x₂.support,
        iterFreeMap (ιApp j₂) n u₁ = iterFreeMap (ιApp j₂) n u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ hueq
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp (hsupp hu₁)
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp (hsupp hu₂)
      refine hv₁ (t₁, t₂) (Finset.mem_product.mpr ⟨ht₁, ht₂⟩) ?_
      rw [← hcw v₁, iterFreeMap_comp, AlgHom.comp_apply, AlgHom.comp_apply]
      exact hueq
    have hval := congrArg (fun f : iterFree k c.pt n →₀ c.pt =>
      f (iterFreeMap (ιApp j₂) n u)) h0
    rw [Finsupp.zero_apply] at hval
    have heval : cotangentMap (ιApp j₂) n x₂ (iterFreeMap (ιApp j₂) n u) = ιApp j₂ (x₂ u) := by
      change ιApp j₂ ((Finsupp.mapDomain (iterFreeMap (ιApp j₂) n) x₂)
        (iterFreeMap (ιApp j₂) n u)) = ιApp j₂ (x₂ u)
      congr 1
      rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single u]
      · simp
      · intro u' hu' hne
        have hne' : iterFreeMap (ιApp j₂) n u' ≠ iterFreeMap (ιApp j₂) n u :=
          fun h => hne (hinj_supp u' hu' u hu h)
        simp [Finsupp.single_apply, hne']
      · intro h; exact absurd hu h
    rw [← heval]; exact hval
  obtain ⟨j₃, v₂, hv₂⟩ := filtered_colimit_kill_finset B c hc (x₂.support.image x₂) (by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact hx₂_val u hu)
  refine ⟨j₃, v₁ ≫ v₂, ?_⟩
  have hcomp : (B.map (v₁ ≫ v₂)).hom = (B.map v₂).hom.comp (B.map v₁).hom := by
    rw [Functor.map_comp]; rfl
  rw [hcomp, cotangentMap_comp]
  change cotangentMap (B.map v₂).hom n x₂ = 0
  ext t
  rw [Finsupp.zero_apply]
  change (B.map v₂).hom ((Finsupp.mapDomain (iterFreeMap (B.map v₂).hom n) x₂) t) = 0
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hv₂ (x₂ u) (Finset.mem_image_of_mem _ hu)
  · exact map_zero _

private lemma cotangentAug_push_kaehler {k S₁ S₂ : Type} [CommRing k] [CommRing S₁] [Algebra k S₁]
    [CommRing S₂] [Algebra k S₂] (f : S₁ →ₐ[k] S₂) (y : S₁ →₀ S₁) :
    letI : Algebra S₁ S₂ := f.toAlgebra
    haveI : IsScalarTower k S₁ S₂ := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    KaehlerDifferential.map k k S₁ S₂ (cotangentAug k S₁ y) =
      cotangentAug k S₂ (cotangentMap f 0 y) := by
  let : Algebra S₁ S₂ := f.toAlgebra
  haveI : IsScalarTower k S₁ S₂ := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single a b =>
    rw [cotangentMap_single]
    simp only [cotangentAug, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, iterFreeMap]
    rw [map_smul, KaehlerDifferential.map_D]
    rfl

/-- **Step D1 (Substep 1a)**: `KaehlerDifferential.mapBaseChange k (B.obj i₀) c.pt` is injective. -/
private lemma mapBaseChange_kaehler_injective_of_filtered_colimit {k : Type} [Field k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k)
    (hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
    (c : Cocone B) (hc : IsColimit c) (i₀ : I) :
    letI : Algebra (B.obj i₀) c.pt := (c.ι.app i₀).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (B.obj i₀) c.pt :=
      IsScalarTower.of_algebraMap_eq fun x => ((c.ι.app i₀).hom.commutes x).symm
    Function.Injective (KaehlerDifferential.mapBaseChange k (B.obj i₀) c.pt) := by
  classical
  let R : Type := B.obj i₀
  let A : Type := c.pt
  let ιApp : ∀ i : I, B.obj i →ₐ[k] A := fun i => (c.ι.app i).hom
  have hcw : ∀ {i j : I} (u : i ⟶ j), (ιApp j).comp (B.map u).hom = ιApp i :=
    fun u => congrArg CommAlgCat.Hom.hom (c.w u)
  let : Algebra R A := (ιApp i₀).toRingHom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x =>
    ((ιApp i₀).commutes x).symm
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx_rep : ∃ (d : ℕ) (a : Fin d → A) (r : Fin d → (R →₀ R)),
      x = ∑ t : Fin d, a t ⊗ₜ[R] cotangentAug k R (r t) := by
    refine x.induction_on ⟨0, Fin.elim0, Fin.elim0, by simp⟩ (fun a ω => ?_) ?_
    · obtain ⟨r, rfl⟩ := cotangentAug_surjective (k := k) (A := R) ω
      exact ⟨1, fun _ => a, fun _ => r, by simp; rfl⟩
    · rintro u v ⟨d₁, a₁, r₁, rfl⟩ ⟨d₂, a₂, r₂, rfl⟩
      refine ⟨d₁ + d₂, Fin.addCases a₁ a₂, Fin.addCases r₁ r₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]
  obtain ⟨d, a, r, rfl⟩ := hx_rep
  let y : A →₀ A := ∑ t : Fin d, a t • cotangentMap (ιApp i₀) 0 (r t)
  have hy_aug : cotangentAug k A y = 0 := by
    have h1 : cotangentAug k A y = KaehlerDifferential.mapBaseChange k R A
        (∑ t : Fin d, a t ⊗ₜ[R] cotangentAug k R (r t)) := by
      simp only [y, map_sum, map_smul, KaehlerDifferential.mapBaseChange_tmul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      exact (cotangentAug_push_kaehler (ιApp i₀) (r t)).symm
    rw [h1]; exact hx
  obtain ⟨z, hz⟩ := (exact_cotangentDiff_zero_cotangentAug (k := k) (A := A) y).mp hy_aug
  let S_lift : Finset A :=
    Finset.univ.image a ∪ z.support.biUnion (iterFreeSupport (k := k) 1) ∪ z.support.image z
  obtain ⟨j₁, u₁, liftA, hliftA⟩ := filtered_colimit_lift_finset_above B c hc i₀ S_lift
  have ha_lift : ∀ t : Fin d, ιApp j₁ (liftA (a t)) = a t := fun t =>
    hliftA (a t) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))))
  have hz_lift_var : ∀ P ∈ z.support, ∃ P₁ : iterFree k (B.obj j₁) 1,
      iterFreeMap (ιApp j₁) 1 P₁ = P := fun P hP => by
    obtain ⟨P₁, hP₁⟩ := iterFreeFun_lift_of_surj_on (⇑(ιApp j₁)) 1 P fun b hb =>
      ⟨liftA b, hliftA b (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨P, hP, hb⟩)))⟩
    exact ⟨P₁, by rwa [← iterFreeMap_coe] at hP₁⟩
  let z₁ : iterFree k (B.obj j₁) 1 →₀ B.obj j₁ :=
    z.sum fun P b =>
      if hP : P ∈ z.support then Finsupp.single (hz_lift_var P hP).choose (liftA b) else 0
  have hz₁ : cotangentMap (ιApp j₁) 1 z₁ = z := by
    simp only [z₁, Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [dif_pos hP, cotangentMap_single, (hz_lift_var P hP).choose_spec,
      hliftA (z P) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP))]
  let y₁ : B.obj j₁ →₀ B.obj j₁ :=
    ∑ t : Fin d, liftA (a t) • cotangentMap (B.map u₁).hom 0 (r t)
  have hy₁ : cotangentMap (ιApp j₁) 0 y₁ = y := by
    simp only [y₁, y, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cotangentMap_smul, ha_lift, ← cotangentMap_comp, hcw u₁]
  let diff₁ : B.obj j₁ →₀ B.obj j₁ := cotangentDiff k (B.obj j₁) 0 z₁ - y₁
  have hdiff₁ : cotangentMap (ιApp j₁) 0 diff₁ = 0 := by
    rw [map_sub, cotangentMap_comp_cotangentDiff, hz₁, hy₁, hz, sub_self]
  obtain ⟨j₃, v, hdiff₃⟩ := filtered_colimit_kill_cotangentMap B c hc 0 diff₁ hdiff₁
  let u₃ : i₀ ⟶ j₃ := u₁ ≫ v
  let : Algebra R (B.obj j₃) := (B.map u₃).hom.toRingHom.toAlgebra
  haveI : IsScalarTower k R (B.obj j₃) := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k (B.obj j₃) c = (B.map u₃).hom (algebraMap k R c)
    exact ((B.map u₃).hom.commutes c).symm
  haveI : Algebra.Smooth R (B.obj j₃) := (hsmooth u₃).toAlgebra
  haveI : Subsingleton (Algebra.H1Cotangent R (B.obj j₃)) := inferInstance
  let x₃ : B.obj j₃ ⊗[R] Ω[R ⁄ k] :=
    ∑ t : Fin d, ((B.map v).hom (liftA (a t))) ⊗ₜ[R] cotangentAug k R (r t)
  have hx₃_zero : KaehlerDifferential.mapBaseChange k R (B.obj j₃) x₃ = 0 := by
    have hy₃ : cotangentMap (B.map v).hom 0 y₁ =
        ∑ t : Fin d, (B.map v).hom (liftA (a t)) •
          cotangentMap (B.map u₃).hom 0 (r t) := by
      have hcomp : (B.map u₃).hom = (B.map v).hom.comp (B.map u₁).hom := by
        simp only [u₃, Functor.map_comp]; rfl
      simp only [y₁, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [cotangentMap_smul, ← cotangentMap_comp, hcomp]
    have h1 : KaehlerDifferential.mapBaseChange k R (B.obj j₃) x₃ =
        cotangentAug k (B.obj j₃) (cotangentMap (B.map v).hom 0 y₁) := by
      rw [hy₃]
      simp only [x₃, map_sum, map_smul, KaehlerDifferential.mapBaseChange_tmul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      exact cotangentAug_push_kaehler (B.map u₃).hom (r t)
    have h2 : cotangentMap (B.map v).hom 0 y₁ =
        cotangentDiff k (B.obj j₃) 0 (cotangentMap (B.map v).hom 1 z₁) := by
      have hsub0 : cotangentMap (B.map v).hom 0 (cotangentDiff k (B.obj j₁) 0 z₁) -
          cotangentMap (B.map v).hom 0 y₁ = 0 := by
        rw [← map_sub]; exact hdiff₃
      rw [cotangentMap_comp_cotangentDiff] at hsub0
      exact (sub_eq_zero.mp hsub0).symm
    rw [h1, h2]
    exact LinearMap.congr_fun (cotangentAug_comp_cotangentDiff (k := k) (A := B.obj j₃)) _
  have hx₃ : x₃ = 0 := by
    obtain ⟨w, hw⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k R (B.obj j₃) x₃).mp hx₃_zero
    rw [← hw, Subsingleton.elim w 0, map_zero]
  let g₃ : B.obj j₃ →ₗ[R] A :=
    { toFun := ιApp j₃
      map_add' := map_add (ιApp j₃)
      map_smul' := fun r₀ b => by
        change ιApp j₃ ((B.map u₃).hom r₀ * b) = ιApp i₀ r₀ * ιApp j₃ b
        rw [map_mul, ← AlgHom.comp_apply, hcw u₃] }
  let pushT : (B.obj j₃ ⊗[R] Ω[R ⁄ k]) →ₗ[R] (A ⊗[R] Ω[R ⁄ k]) :=
    LinearMap.rTensor Ω[R ⁄ k] g₃
  have hx_eq : pushT x₃ = ∑ t : Fin d, a t ⊗ₜ[R] cotangentAug k R (r t) := by
    simp only [x₃, map_sum, pushT, LinearMap.rTensor_tmul, g₃, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun t _ => ?_
    change ιApp j₃ ((B.map v).hom (liftA (a t))) ⊗ₜ[R] _ = _
    rw [← AlgHom.comp_apply, hcw v, ha_lift]
  rw [← hx_eq, hx₃, map_zero]

/-- **Step D1 (Substep 1b)**: `Ω[c.pt ⁄ B.obj i₀]` is a flat `c.pt`-module. -/
private lemma flat_kaehler_rel_of_filtered_colimit {k : Type} [Field k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k)
    (hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
    (c : Cocone B) (hc : IsColimit c) (i₀ : I) :
    letI : Algebra (B.obj i₀) c.pt := (c.ι.app i₀).hom.toRingHom.toAlgebra
    Module.Flat c.pt Ω[c.pt ⁄ B.obj i₀] := by
  classical
  let R : Type := B.obj i₀
  let A : Type := c.pt
  let ιApp : ∀ i : I, B.obj i →ₐ[k] A := fun i => (c.ι.app i).hom
  have hcw : ∀ {i j : I} (u : i ⟶ j), (ιApp j).comp (B.map u).hom = ιApp i :=
    fun u => congrArg CommAlgCat.Hom.hom (c.w u)
  let : Algebra R A := (ιApp i₀).toRingHom.toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {a} {ω} hrel => ?_
  let rLift : Fin l → (A →₀ A) := fun t =>
    (cotangentAug_surjective (k := R) (A := A) (ω t)).choose
  have hrLift : ∀ t : Fin l, cotangentAug R A (rLift t) = ω t := fun t =>
    (cotangentAug_surjective (k := R) (A := A) (ω t)).choose_spec
  let y : A →₀ A := ∑ t : Fin l, a t • rLift t
  have hy0 : cotangentAug R A y = 0 := by
    simp only [y, map_sum, map_smul, hrLift]; exact hrel
  obtain ⟨z, hz⟩ := (exact_cotangentDiff_zero_cotangentAug (k := R) (A := A) y).mp hy0
  let S_lift : Finset A :=
    Finset.univ.image a ∪
    Finset.univ.biUnion (fun t => (rLift t).support ∪ (rLift t).support.image (rLift t)) ∪
    z.support.biUnion (iterFreeSupport (k := R) 1) ∪
    z.support.image z
  obtain ⟨j₁, u₁, liftA, hliftA⟩ := filtered_colimit_lift_finset_above B c hc i₀ S_lift
  let : Algebra R (B.obj j₁) := (B.map u₁).hom.toRingHom.toAlgebra
  let : Algebra (B.obj j₁) A := (ιApp j₁).toRingHom.toAlgebra
  haveI : IsScalarTower R (B.obj j₁) A := IsScalarTower.of_algebraMap_eq fun r₀ =>
    (AlgHom.congr_fun (hcw u₁) r₀).symm
  let f₁ : B.obj j₁ →ₐ[R] A := IsScalarTower.toAlgHom R (B.obj j₁) A
  have hf₁_coe : ∀ x : B.obj j₁, f₁ x = ιApp j₁ x := fun _ => rfl
  have ha_lift : ∀ t : Fin l, f₁ (liftA (a t)) = a t := fun t =>
    hliftA (a t) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  let r₁ : Fin l → (B.obj j₁ →₀ B.obj j₁) := fun t =>
    (rLift t).sum fun u v => Finsupp.single (liftA u) (liftA v)
  have hr₁ : ∀ t : Fin l, cotangentMap f₁ 0 (r₁ t) = rLift t := fun t => by
    simp only [r₁, Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single (rLift t), Finsupp.sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [cotangentMap_single]
    have hu1 : u ∈ S_lift := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_union_left _ hu⟩)))
    have hu2 : rLift t u ∈ S_lift := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩)))
    change Finsupp.single ((c.ι.app j₁).hom (liftA u)) ((c.ι.app j₁).hom (liftA (rLift t u))) = _
    rw [hliftA u hu1, hliftA _ hu2]
  have hz_lift_var : ∀ P ∈ z.support, ∃ P₁ : iterFree R (B.obj j₁) 1,
      iterFreeMap f₁ 1 P₁ = P := fun P hP => by
    obtain ⟨P₁, hP₁⟩ := iterFreeFun_lift_of_surj_on (⇑f₁) 1 P fun b hb =>
      ⟨liftA b, hliftA b (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨P, hP, hb⟩)))⟩
    exact ⟨P₁, by rwa [← iterFreeMap_coe] at hP₁⟩
  let z₁ : iterFree R (B.obj j₁) 1 →₀ B.obj j₁ :=
    z.sum fun P b =>
      if hP : P ∈ z.support then Finsupp.single (hz_lift_var P hP).choose (liftA b) else 0
  have hz₁ : cotangentMap f₁ 1 z₁ = z := by
    simp only [z₁, Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [dif_pos hP, cotangentMap_single, (hz_lift_var P hP).choose_spec, hf₁_coe, hliftA (z P)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP))]
  let y₁ : B.obj j₁ →₀ B.obj j₁ := ∑ t : Fin l, liftA (a t) • r₁ t
  let diff₁ : B.obj j₁ →₀ B.obj j₁ := cotangentDiff R (B.obj j₁) 0 z₁ - y₁
  have hdiff₁ : cotangentMap f₁ 0 diff₁ = 0 := by
    rw [map_sub, cotangentMap_comp_cotangentDiff f₁ 0 z₁, hz₁, hz]
    have hy₁ : cotangentMap f₁ 0 y₁ = y := by
      simp only [y₁, y, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [cotangentMap_smul, ha_lift, hr₁]
    rw [hy₁, sub_self]
  obtain ⟨j₃, v, hv⟩ := filtered_colimit_kill_cotangentMap B c hc 0 diff₁ hdiff₁
  let u₃ : i₀ ⟶ j₃ := u₁ ≫ v
  let : Algebra R (B.obj j₃) := (B.map u₃).hom.toRingHom.toAlgebra
  let : Algebra (B.obj j₁) (B.obj j₃) := (B.map v).hom.toRingHom.toAlgebra
  haveI : IsScalarTower R (B.obj j₁) (B.obj j₃) := IsScalarTower.of_algebraMap_eq fun r₀ => by
    change (B.map (u₁ ≫ v)).hom r₀ = (B.map v).hom ((B.map u₁).hom r₀)
    rw [Functor.map_comp]; rfl
  let g₁₃ : B.obj j₁ →ₐ[R] B.obj j₃ := IsScalarTower.toAlgHom R (B.obj j₁) (B.obj j₃)
  have hdiff₃ : cotangentMap g₁₃ 0 diff₁ = 0 := hv
  haveI : Algebra.Smooth R (B.obj j₃) := (hsmooth u₃).toAlgebra
  haveI : Module.Projective (B.obj j₃) Ω[B.obj j₃ ⁄ R] := inferInstance
  haveI : Module.Flat (B.obj j₃) Ω[B.obj j₃ ⁄ R] := inferInstance
  let a₃ : Fin l → B.obj j₃ := fun t => g₁₃ (liftA (a t))
  let ω₃ : Fin l → Ω[B.obj j₃ ⁄ R] :=
      fun t => cotangentAug R (B.obj j₃) (cotangentMap g₁₃ 0 (r₁ t))
  have hrel₃ : ∑ t : Fin l, a₃ t • ω₃ t = 0 := by
    have hy₃ : cotangentMap g₁₃ 0 y₁ = ∑ t : Fin l, a₃ t • cotangentMap g₁₃ 0 (r₁ t) := by
      simp only [y₁, a₃, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [cotangentMap_smul]
    have h1 : ∑ t : Fin l, a₃ t • ω₃ t = cotangentAug R (B.obj j₃) (cotangentMap g₁₃ 0 y₁) := by
      rw [hy₃, map_sum]; simp [ω₃, map_smul]
    have h2 : cotangentMap g₁₃ 0 y₁ = cotangentDiff R (B.obj j₃) 0 (cotangentMap g₁₃ 1 z₁) := by
      have hsub0 : cotangentMap g₁₃ 0 (cotangentDiff R (B.obj j₁) 0 z₁) -
          cotangentMap g₁₃ 0 y₁ = 0 := by
        rw [← map_sub]; exact hdiff₃
      rw [cotangentMap_comp_cotangentDiff] at hsub0
      exact (sub_eq_zero.mp hsub0).symm
    rw [h1, h2]
    exact LinearMap.congr_fun (cotangentAug_comp_cotangentDiff (k := R) (A := B.obj j₃)) _
  obtain ⟨m, c₃, y₃, hy₃, hc₃⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel₃
  let : Algebra (B.obj j₃) A := (ιApp j₃).toRingHom.toAlgebra
  haveI : IsScalarTower R (B.obj j₃) A := IsScalarTower.of_algebraMap_eq fun r₀ =>
    (AlgHom.congr_fun (hcw u₃) r₀).symm
  let f₃ : B.obj j₃ →ₐ[R] A := IsScalarTower.toAlgHom R (B.obj j₃) A
  have hω₃_push : ∀ t : Fin l,
      KaehlerDifferential.map R R (B.obj j₃) A (ω₃ t) = ω t := fun t => by
    have hcomp : f₃.comp g₁₃ = f₁ := AlgHom.ext fun x => AlgHom.congr_fun (hcw v) x
    have haug : KaehlerDifferential.map R R (B.obj j₃) A (ω₃ t) =
        cotangentAug R A (cotangentMap f₃ 0 (cotangentMap g₁₃ 0 (r₁ t))) := by
      change KaehlerDifferential.map R R (B.obj j₃) A
          (cotangentAug R (B.obj j₃) (cotangentMap g₁₃ 0 (r₁ t))) = _
      generalize cotangentMap g₁₃ 0 (r₁ t) = u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁' u₂' h₁ h₂ => simp [map_add, h₁, h₂]
      | single p q =>
        rw [cotangentMap_single]
        simp only [cotangentAug, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
          iterFreeMap]
        rw [map_smul, KaehlerDifferential.map_D]; rfl
    rw [haug, ← cotangentMap_comp, hcomp, hr₁, hrLift]
  have ha₃_push : ∀ t : Fin l, f₃ (a₃ t) = a t := fun t =>
    (AlgHom.congr_fun (hcw v) (liftA (a t))).trans (ha_lift t)
  refine ⟨m, fun t s => f₃ (c₃ t s), fun s => KaehlerDifferential.map R R (B.obj j₃) A (y₃ s),
    fun t => ?_, fun s => ?_⟩
  · rw [← hω₃_push t, hy₃ t, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]; rfl
  · have h := congrArg (⇑f₃) (hc₃ s)
    simpa [map_sum, map_mul, ha₃_push] using h

/-- **Step D1 (Substeps 1a–1c)**: For any stage `i₀ : I`, `c.pt ⊗[B.obj i₀] Ω[B.obj i₀ ⁄ k]` is a
flat `c.pt`-module. -/
private lemma flat_baseChange_kaehler_of_filtered_colimit {k : Type} [Field k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k)
    (hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
    (c : Cocone B) (hc : IsColimit c) (hA : Algebra.FormallySmooth k c.pt) (i₀ : I) :
    letI : Algebra (B.obj i₀) c.pt := (c.ι.app i₀).hom.toRingHom.toAlgebra
    Module.Flat c.pt (c.pt ⊗[B.obj i₀] Ω[B.obj i₀ ⁄ k]) := by
  let R : Type := B.obj i₀
  let A : Type := c.pt
  let : Algebra R A := (c.ι.app i₀).hom.toRingHom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x =>
    ((c.ι.app i₀).hom.commutes x).symm
  have hinj_base : Function.Injective (KaehlerDifferential.mapBaseChange k R A) :=
    mapBaseChange_kaehler_injective_of_filtered_colimit B hsmooth c hc i₀
  haveI hflat_rel : Module.Flat A Ω[A ⁄ R] :=
    flat_kaehler_rel_of_filtered_colimit B hsmooth c hc i₀
  haveI : Module.Projective A Ω[A ⁄ k] := inferInstance
  haveI : Module.Flat A Ω[A ⁄ k] := inferInstance
  exact flat_of_shortExact (KaehlerDifferential.mapBaseChange k R A)
    (KaehlerDifferential.map k R A A) hinj_base (KaehlerDifferential.map_surjective k R A)
    (KaehlerDifferential.exact_mapBaseChange_map k R A)

/-- Base-change equivalence `C ⊗[R] (Fin d →₀ R) ≃ₗ[C] (Fin d →₀ C)`. -/
private noncomputable def baseChangeFinFinsuppEquiv (R C : Type) [CommRing R] [CommRing C]
    [Algebra R C] (d : ℕ) : (C ⊗[R] (Fin d →₀ R)) ≃ₗ[C] (Fin d →₀ C) :=
  let toF : (C ⊗[R] (Fin d →₀ R)) →ₗ[C] (Fin d →₀ C) :=
    (Finsupp.mapRange.linearMap (Algebra.linearMap R C)).liftBaseChange C
  let invF : (Fin d →₀ C) →ₗ[C] (C ⊗[R] (Fin d →₀ R)) :=
    Finsupp.lsum C fun idx => LinearMap.toSpanSingleton C _ ((1 : C) ⊗ₜ[R] Finsupp.single idx 1)
  LinearEquiv.ofLinearMap toF invF
    (Finsupp.lhom_ext' fun idx =>
      LinearMap.ext_ring (by simp [toF, invF, LinearMap.liftBaseChange_tmul]))
    (LinearMap.ext fun z => z.induction_on (by simp) (fun b f => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
        | single idx r =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF,
            LinearMap.liftBaseChange_tmul, Finsupp.mapRange.linearMap_apply,
            Finsupp.mapRange_single, Algebra.linearMap_apply, Finsupp.smul_single,
            Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul, mul_comm,
            ← Algebra.smul_def, TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one])
      (fun u v hu hv => by simp [map_add, hu, hv]))

private lemma baseChangeFinFinsuppEquiv_symm_single (R C : Type) [CommRing R] [CommRing C]
    [Algebra R C] (d : ℕ) (idx : Fin d) :
    (baseChangeFinFinsuppEquiv R C d).symm (Finsupp.single idx 1) =
      (1 : C) ⊗ₜ[R] Finsupp.single idx 1 := by
  simp [baseChangeFinFinsuppEquiv]

private lemma baseChangeFinFinsuppEquiv_tmul (R C : Type) [CommRing R] [CommRing C]
    [Algebra R C] (d : ℕ) (c : C) (f : Fin d →₀ R) :
    baseChangeFinFinsuppEquiv R C d (c ⊗ₜ[R] f) =
      c • f.mapRange (algebraMap R C) (map_zero _) := by
  simp [baseChangeFinFinsuppEquiv, LinearMap.liftBaseChange_tmul]
  rfl

private lemma baseChange_presentation_exact {R C M : Type} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup M] [Module R M] {n m : ℕ} (vRel : Fin m → Fin n →₀ R)
    (π : (Fin n →₀ R) →ₗ[R] M) (hπ_surj : Function.Surjective π)
    (hMπ_exact : Function.Exact (Finsupp.linearCombination R vRel) π) :
    let πC : (Fin n →₀ C) →ₗ[C] (C ⊗[R] M) :=
      (π.baseChange C).comp (baseChangeFinFinsuppEquiv R C n).symm.toLinearMap
    let MC : (Fin m →₀ C) →ₗ[C] (Fin n →₀ C) :=
      (baseChangeFinFinsuppEquiv R C n).toLinearMap.comp
        (((Finsupp.linearCombination R vRel).baseChange C).comp
          (baseChangeFinFinsuppEquiv R C m).symm.toLinearMap)
    Function.Surjective πC ∧ Function.Exact MC πC ∧
      ∀ (t : Fin m) (s : Fin n), MC (Finsupp.single t 1) s = algebraMap R C (vRel t s) := by
  classical
  dsimp only
  set πC : (Fin n →₀ C) →ₗ[C] (C ⊗[R] M) :=
    (π.baseChange C).comp (baseChangeFinFinsuppEquiv R C n).symm.toLinearMap
  set MC : (Fin m →₀ C) →ₗ[C] (Fin n →₀ C) :=
    (baseChangeFinFinsuppEquiv R C n).toLinearMap.comp
      (((Finsupp.linearCombination R vRel).baseChange C).comp
        (baseChangeFinFinsuppEquiv R C m).symm.toLinearMap)
  have hsurj : Function.Surjective πC :=
    (LinearMap.lTensor_surjective C hπ_surj).comp (baseChangeFinFinsuppEquiv R C n).symm.surjective
  have hMC_single : ∀ (t : Fin m),
      MC (Finsupp.single t 1) = (vRel t).mapRange (algebraMap R C) (map_zero _) := by
    intro t
    simp only [MC, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      baseChangeFinFinsuppEquiv_symm_single, LinearMap.baseChange_tmul,
      Finsupp.linearCombination_single, one_smul, baseChangeFinFinsuppEquiv_tmul]
  have hMC_apply : ∀ (t : Fin m) (s : Fin n),
      MC (Finsupp.single t 1) s = algebraMap R C (vRel t s) := fun t s => by
    rw [hMC_single, Finsupp.mapRange_apply]
  have hMC_mapRange : ∀ u : Fin m →₀ R,
      ((Finsupp.linearCombination R vRel u).mapRange (algebraMap R C) (map_zero _)) =
        MC (u.mapRange (algebraMap R C) (map_zero _)) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ =>
      have hL : (Finsupp.linearCombination R vRel (u₁ + u₂)).mapRange (algebraMap R C)
          (map_zero _) =
          (Finsupp.linearCombination R vRel u₁).mapRange (algebraMap R C) (map_zero _) +
          (Finsupp.linearCombination R vRel u₂).mapRange (algebraMap R C) (map_zero _) := by
        ext s; simp [map_add]
      have hR : (u₁ + u₂).mapRange (algebraMap R C) (map_zero _) =
          u₁.mapRange (algebraMap R C) (map_zero _) +
          u₂.mapRange (algebraMap R C) (map_zero _) := by
        ext s; simp [map_add]
      rw [hL, hR, map_add, h₁, h₂]
    | single t r =>
      rw [Finsupp.linearCombination_single, Finsupp.mapRange_single]
      have h1 : (r • vRel t).mapRange (algebraMap R C) (map_zero _) =
          algebraMap R C r • (vRel t).mapRange (algebraMap R C) (map_zero _) := by
        ext s
        simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
      have h2 : Finsupp.single t (algebraMap R C r) =
          algebraMap R C r • Finsupp.single t (1 : C) := by
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, h2, map_smul, hMC_single]
  have hπC_mapRange : ∀ v : Fin n →₀ R,
      πC (v.mapRange (algebraMap R C) (map_zero _)) = (1 : C) ⊗ₜ[R] π v := by
    intro v
    have hinv : (baseChangeFinFinsuppEquiv R C n).symm (v.mapRange (algebraMap R C) (map_zero _)) =
        (1 : C) ⊗ₜ[R] v := by
      apply (baseChangeFinFinsuppEquiv R C n).injective
      rw [LinearEquiv.apply_symm_apply, baseChangeFinFinsuppEquiv_tmul, one_smul]
    simp only [πC, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv,
      LinearMap.baseChange_tmul]
  let mapR : (Fin n →₀ R) →ₗ[R] ((Fin n →₀ C) ⧸ LinearMap.range MC) :=
    ((LinearMap.range MC).mkQ.restrictScalars R).comp
      (Finsupp.mapRange.linearMap (Algebra.linearMap R C))
  have hmapR_ker : LinearMap.ker π ≤ LinearMap.ker mapR := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    obtain ⟨u, rfl⟩ := (hMπ_exact v).mp hv
    change (LinearMap.range MC).mkQ
      ((Finsupp.linearCombination R vRel u).mapRange (algebraMap R C) (map_zero _)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hMC_mapRange]
    exact ⟨u.mapRange (algebraMap R C) (map_zero _), rfl⟩
  let ψ₀ : M →ₗ[R] ((Fin n →₀ C) ⧸ LinearMap.range MC) :=
    (Submodule.liftQ (LinearMap.ker π) mapR hmapR_ker).comp
      (π.quotKerEquivOfSurjective hπ_surj).symm.toLinearMap
  have hψ₀_apply : ∀ v : Fin n →₀ R,
      ψ₀ (π v) = (LinearMap.range MC).mkQ (v.mapRange (algebraMap R C) (map_zero _)) := fun v => by
    simp only [ψ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hq : (π.quotKerEquivOfSurjective hπ_surj).symm (π v) = Submodule.Quotient.mk v := by
      apply (π.quotKerEquivOfSurjective hπ_surj).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq, Submodule.liftQ_apply]
    rfl
  let ψ : (C ⊗[R] M) →ₗ[C] ((Fin n →₀ C) ⧸ LinearMap.range MC) := ψ₀.liftBaseChange C
  have hψ_comp : ψ.comp πC = (LinearMap.range MC).mkQ := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    have hs : Finsupp.single i (1 : C) =
        (Finsupp.single i (1 : R)).mapRange (algebraMap R C) (map_zero _) := by
      simp [Finsupp.mapRange_single]
    rw [hs, hπC_mapRange]
    change ψ₀.liftBaseChange C ((1 : C) ⊗ₜ[R] π (Finsupp.single i 1)) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul, hψ₀_apply]
  refine ⟨hsurj, fun x => ?_, hMC_apply⟩
  constructor
  · intro hx
    have h0 : (LinearMap.range MC).mkQ x = 0 := by
      rw [← hψ_comp, LinearMap.comp_apply, hx, map_zero]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · rintro ⟨w, rfl⟩
    have hcomp0 : πC.comp MC = 0 := by
      refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
        hMC_single, hπC_mapRange]
      have hv0 : π (vRel t) = 0 := (hMπ_exact (vRel t)).mpr
        ⟨Finsupp.single t 1, by simp [Finsupp.linearCombination_single]⟩
      rw [hv0, TensorProduct.tmul_zero]
    exact LinearMap.congr_fun hcomp0 w

private lemma exists_matrix_splitting_of_flat_baseChange {R A M : Type}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module.Flat A (A ⊗[R] M)] {n m : ℕ} (vRel : Fin m → Fin n →₀ R)
    (π : (Fin n →₀ R) →ₗ[R] M) (hπ_surj : Function.Surjective π)
    (hMπ_exact : Function.Exact (Finsupp.linearCombination R vRel) π) :
    ∃ (pEntry : Fin n → Fin n → A) (qEntry : Fin n → Fin m → A),
      (∀ (t : Fin m) (s : Fin n),
        ∑ i : Fin n, algebraMap R A (vRel t i) * pEntry i s = 0) ∧
      (∀ (i s : Fin n),
        ∑ t : Fin m, qEntry i t * algebraMap R A (vRel t s) =
          (if i = s then (1 : A) else 0) - pEntry i s) := by
  classical
  obtain ⟨hsurj, hex, hMC_apply⟩ :=
    baseChange_presentation_exact (C := A) vRel π hπ_surj hMπ_exact
  set πA : (Fin n →₀ A) →ₗ[A] (A ⊗[R] M) :=
    (π.baseChange A).comp (baseChangeFinFinsuppEquiv R A n).symm.toLinearMap
  set MA : (Fin m →₀ A) →ₗ[A] (Fin n →₀ A) :=
    (baseChangeFinFinsuppEquiv R A n).toLinearMap.comp
      (((Finsupp.linearCombination R vRel).baseChange A).comp
        (baseChangeFinFinsuppEquiv R A m).symm.toLinearMap)
  haveI hfp_base : Module.FinitePresentation A (A ⊗[R] M) := by
    refine Module.finitePresentation_of_surjective πA hsurj ?_
    rw [hex.linearMap_ker_eq, ← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  haveI hproj_base : Module.Projective A (A ⊗[R] M) :=
    Module.Flat.projective_of_finitePresentation
  obtain ⟨sA, hsA⟩ := Module.projective_lifting_property πA LinearMap.id hsurj
  let PA : (Fin n →₀ A) →ₗ[A] (Fin n →₀ A) := sA.comp πA
  have hPA_M : PA.comp MA = 0 := by
    refine LinearMap.ext fun w => ?_
    simp only [PA, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [(hex _).mpr ⟨w, rfl⟩, map_zero]
  have hex_Q : ∀ i : Fin n, ∃ q : Fin m →₀ A,
      MA q = Finsupp.single i 1 - PA (Finsupp.single i 1) := fun i => by
    refine (hex _).mp ?_
    rw [map_sub, show PA (Finsupp.single i 1) = sA (πA (Finsupp.single i 1)) from rfl,
      ← LinearMap.comp_apply, hsA, LinearMap.id_apply, sub_self]
  let pEntry : Fin n → Fin n → A := fun i s => PA (Finsupp.single i 1) s
  let qEntry : Fin n → Fin m → A := fun i t => (hex_Q i).choose t
  refine ⟨pEntry, qEntry, fun t s => ?_, fun i s => ?_⟩
  · have h0 := congrArg (fun f : Fin n →₀ A => f s) (LinearMap.congr_fun hPA_M (Finsupp.single t 1))
    rw [LinearMap.zero_apply, Finsupp.zero_apply, LinearMap.comp_apply] at h0
    have hMC_sum : MA (Finsupp.single t 1) =
        ∑ i : Fin n, algebraMap R A (vRel t i) • Finsupp.single i (1 : A) := by
      ext i
      rw [hMC_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hMC_sum, map_sum, Finsupp.finsetSum_apply] at h0
    simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    exact h0
  · have h0 := congrArg (fun f : Fin n →₀ A => f s) (hex_Q i).choose_spec
    have hq_sum : (hex_Q i).choose = ∑ t : Fin m, qEntry i t • Finsupp.single t (1 : A) := by
      ext t; simp [qEntry]
    rw [hq_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.sub_apply, Finsupp.single_apply] at h0
    simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hMC_apply] at h0
    exact h0

private lemma projective_baseChange_of_matrix_splitting {R C M : Type}
    [CommRing R] [CommRing C] [Algebra R C] [AddCommGroup M] [Module R M]
    {n m : ℕ} (vRel : Fin m → Fin n →₀ R) (π : (Fin n →₀ R) →ₗ[R] M)
    (hπ_surj : Function.Surjective π)
    (hMπ_exact : Function.Exact (Finsupp.linearCombination R vRel) π)
    (pC : Fin n → Fin n → C) (qC : Fin n → Fin m → C)
    (hPM : ∀ (t : Fin m) (s : Fin n),
      ∑ i : Fin n, algebraMap R C (vRel t i) * pC i s = 0)
    (hMQ : ∀ (i s : Fin n),
      ∑ t : Fin m, qC i t * algebraMap R C (vRel t s) =
        (if i = s then (1 : C) else 0) - pC i s) :
    Module.Projective C (C ⊗[R] M) := by
  classical
  obtain ⟨hsurj, hex, hMC_apply⟩ :=
    baseChange_presentation_exact (C := C) vRel π hπ_surj hMπ_exact
  set πC : (Fin n →₀ C) →ₗ[C] (C ⊗[R] M) :=
    (π.baseChange C).comp (baseChangeFinFinsuppEquiv R C n).symm.toLinearMap
  set MC : (Fin m →₀ C) →ₗ[C] (Fin n →₀ C) :=
    (baseChangeFinFinsuppEquiv R C n).toLinearMap.comp
      (((Finsupp.linearCombination R vRel).baseChange C).comp
        (baseChangeFinFinsuppEquiv R C m).symm.toLinearMap)
  let P₂ : (Fin n →₀ C) →ₗ[C] (Fin n →₀ C) :=
    Finsupp.lsum C fun i => LinearMap.toSpanSingleton C _
      (∑ s : Fin n, pC i s • Finsupp.single s (1 : C))
  let Q₂ : (Fin n →₀ C) →ₗ[C] (Fin m →₀ C) :=
    Finsupp.lsum C fun i => LinearMap.toSpanSingleton C _
      (∑ t : Fin m, qC i t • Finsupp.single t (1 : C))
  have hP₂M : P₂.comp MC = 0 := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    ext s
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      Finsupp.zero_apply]
    have hMC_sum : MC (Finsupp.single t 1) =
        ∑ i : Fin n, algebraMap R C (vRel t i) • Finsupp.single i (1 : C) := by
      ext i
      rw [hMC_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hMC_sum, map_sum]
    simp only [P₂, map_smul, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hPM t s
  have hMQ₂ : MC.comp Q₂ = LinearMap.id - P₂ := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    ext s
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.sub_apply, Finsupp.single_apply, Q₂, P₂, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, hMC_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hMQ i s
  let s₂ : (C ⊗[R] M) →ₗ[C] (Fin n →₀ C) :=
    { toFun := fun z => P₂ (hsurj z).choose
      map_add' := fun z₁ z₂ => by
        have hker :
            πC ((hsurj (z₁ + z₂)).choose - ((hsurj z₁).choose + (hsurj z₂).choose)) = 0 := by
          rw [map_sub, map_add, (hsurj (z₁ + z₂)).choose_spec, (hsurj z₁).choose_spec,
            (hsurj z₂).choose_spec, sub_self]
        obtain ⟨w, hw⟩ := (hex _).mp hker
        have hP0 : P₂ ((hsurj (z₁ + z₂)).choose - ((hsurj z₁).choose + (hsurj z₂).choose)) = 0 := by
          rw [← hw, ← LinearMap.comp_apply, hP₂M, LinearMap.zero_apply]
        rw [map_sub, map_add, sub_eq_zero] at hP0
        exact hP0
      map_smul' := fun b z => by
        have hker : πC ((hsurj (b • z)).choose - b • (hsurj z).choose) = 0 := by
          rw [map_sub, map_smul, (hsurj (b • z)).choose_spec, (hsurj z).choose_spec, sub_self]
        obtain ⟨w, hw⟩ := (hex _).mp hker
        have hP0 : P₂ ((hsurj (b • z)).choose - b • (hsurj z).choose) = 0 := by
          rw [← hw, ← LinearMap.comp_apply, hP₂M, LinearMap.zero_apply]
        rw [map_sub, map_smul, sub_eq_zero] at hP0
        exact hP0 }
  have hs₂ : πC.comp s₂ = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    have hsub : (hsurj z).choose - P₂ (hsurj z).choose = MC (Q₂ (hsurj z).choose) :=
      (LinearMap.congr_fun hMQ₂ (hsurj z).choose).symm
    have h0 : πC ((hsurj z).choose - P₂ (hsurj z).choose) = 0 := by
      rw [hsub]; exact (hex _).mpr ⟨Q₂ (hsurj z).choose, rfl⟩
    rw [map_sub, (hsurj z).choose_spec, sub_eq_zero] at h0
    exact h0.symm
  exact Module.Projective.of_split s₂ πC hs₂

/-- Descent of projectivity of a finitely presented `B.obj i₀`-module along a filtered colimit
of commutative `k`-algebras: if `c.pt ⊗[B.obj i₀] M` is flat over `c.pt`,
  then `B.obj j₂ ⊗[B.obj i₀] M`
is projective over `B.obj j₂` for some `u₂ : i₀ ⟶ j₂`. -/
private lemma projective_baseChange_descent_of_filtered_colimit {k : Type} [CommRing k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k) (c : Cocone B) (hc : IsColimit c)
    (i₀ : I) (M : Type) [AddCommGroup M] [Module (B.obj i₀) M]
    [Module.FinitePresentation (B.obj i₀) M]
    (hflat_base :
      letI : Algebra (B.obj i₀) c.pt := (c.ι.app i₀).hom.toRingHom.toAlgebra
      Module.Flat c.pt (c.pt ⊗[B.obj i₀] M)) :
    ∃ (j₂ : I) (u₂ : i₀ ⟶ j₂),
      letI : Algebra (B.obj i₀) (B.obj j₂) := (B.map u₂).hom.toRingHom.toAlgebra
      Module.Projective (B.obj j₂) (B.obj j₂ ⊗[B.obj i₀] M) := by
  classical
  let R : Type := B.obj i₀
  let A : Type := c.pt
  let : Algebra R A := (c.ι.app i₀).hom.toRingHom.toAlgebra
  haveI : Module.Flat A (A ⊗[R] M) := hflat_base
  obtain ⟨n, K, ϕ, hK⟩ := Module.FinitePresentation.exists_fin R M
  let eF : (Fin n →₀ R) ≃ₗ[R] (Fin n → R) := Finsupp.linearEquivFunOnFinite R R (Fin n)
  let π : (Fin n →₀ R) →ₗ[R] M := ϕ.symm.toLinearMap.comp (K.mkQ.comp eF.toLinearMap)
  have hπ_surj : Function.Surjective π :=
    ϕ.symm.surjective.comp ((Submodule.mkQ_surjective K).comp eF.surjective)
  have hkerπ : LinearMap.ker π = K.map eF.symm.toLinearMap := by
    ext v
    simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_map]
    constructor
    · intro hv
      exact ⟨eF v, hv, eF.symm_apply_apply v⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [eF.apply_symm_apply]
  obtain ⟨m, vRel, hvRel⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (hK.map eF.symm.toLinearMap)
  have hMπ_exact : Function.Exact (Finsupp.linearCombination R vRel) π := by
    rw [LinearMap.exact_iff, hkerπ, ← hvRel, Finsupp.range_linearCombination]
  obtain ⟨pEntry, qEntry, hPM_eq, hMQ_eq⟩ :=
    exists_matrix_splitting_of_flat_baseChange (A := A) vRel π hπ_surj hMπ_exact
  let S_mat : Finset A :=
    (Finset.univ ×ˢ Finset.univ).image (fun pr : Fin n × Fin n => pEntry pr.1 pr.2) ∪
    (Finset.univ ×ˢ Finset.univ).image (fun pr : Fin n × Fin m => qEntry pr.1 pr.2)
  obtain ⟨j₁, u₁, liftA, hliftA⟩ := filtered_colimit_lift_finset_above B c hc i₀ S_mat
  have hp_lift : ∀ i s, (c.ι.app j₁).hom (liftA (pEntry i s)) = pEntry i s := fun i s =>
    hliftA _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, s))))
  have hq_lift : ∀ i t, (c.ι.app j₁).hom (liftA (qEntry i t)) = qEntry i t := fun i t =>
    hliftA _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, t))))
  let res1 : Fin m × Fin n → B.obj j₁ := fun pr =>
    ∑ i : Fin n, (B.map u₁).hom (vRel pr.1 i) * liftA (pEntry i pr.2)
  let res2 : Fin n × Fin n → B.obj j₁ := fun pr =>
    (∑ t : Fin m, liftA (qEntry pr.1 t) * (B.map u₁).hom (vRel t pr.2)) -
      ((if pr.1 = pr.2 then (1 : B.obj j₁) else 0) - liftA (pEntry pr.1 pr.2))
  let T_res : Finset (B.obj j₁) := Finset.univ.image res1 ∪ Finset.univ.image res2
  have hT_res : ∀ x ∈ T_res, (c.ι.app j₁).hom x = 0 := by
    intro x hx
    have hw : ∀ r₀ : R, (c.ι.app j₁).hom ((B.map u₁).hom r₀) = algebraMap R A r₀ := fun r₀ =>
      congrArg (fun f : B.obj i₀ ⟶ c.pt => f.hom r₀) (c.w u₁)
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨⟨t, s⟩, _, rfl⟩ := Finset.mem_image.mp h1
      simp only [res1, map_sum, map_mul, hw, hp_lift, hPM_eq]
    · obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [res2, map_sub, map_sum, map_mul, apply_ite (⇑(c.ι.app j₁).hom), map_one, map_zero,
        hw, hq_lift, hp_lift, hMQ_eq, sub_self]
  obtain ⟨j₂, v, hv⟩ := filtered_colimit_kill_finset B c hc T_res hT_res
  let u₂ : i₀ ⟶ j₂ := u₁ ≫ v
  refine ⟨j₂, u₂, ?_⟩
  letI : Algebra (B.obj i₀) (B.obj j₂) := (B.map u₂).hom.toRingHom.toAlgebra
  have hcomp_v : ∀ r₀ : B.obj i₀,
      (B.map v).hom ((B.map u₁).hom r₀) = algebraMap (B.obj i₀) (B.obj j₂) r₀ := fun r₀ => by
    change (B.map v).hom ((B.map u₁).hom r₀) = (B.map (u₁ ≫ v)).hom r₀
    rw [Functor.map_comp]; rfl
  refine projective_baseChange_of_matrix_splitting (C := B.obj j₂) vRel π hπ_surj hMπ_exact
    (fun i s => (B.map v).hom (liftA (pEntry i s)))
    (fun i t => (B.map v).hom (liftA (qEntry i t)))
    (fun t s => ?_) (fun i s => ?_)
  · have hres := hv (res1 (t, s))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simpa [res1, map_sum, map_mul, hcomp_v] using hres
  · have hres := hv (res2 (i, s))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [show res2 (i, s) = _ from rfl, map_sub, map_sum, map_sub, apply_ite (⇑(B.map v).hom),
      map_one, map_zero, sub_eq_zero] at hres
    simpa [map_mul, hcomp_v] using hres

/-- **Step D1**: Under the hypotheses of `main`, there exists an index `j₂ : I` such that
`Ω[B.obj j₂ ⁄ k]` is a projective `B.obj j₂`-module. -/
private lemma exists_projective_kaehler_of_filtered_colimit {k : Type} [Field k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k)
    (hft : ∀ i : I, Algebra.FiniteType k (B.obj i))
    (hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
    (c : Cocone B) (hc : IsColimit c) (hA : Algebra.FormallySmooth k c.pt) :
    ∃ j₂ : I, Module.Projective (B.obj j₂) Ω[B.obj j₂ ⁄ k] := by
  classical
  let i₀ : I := IsFiltered.nonempty.some
  let R : Type := B.obj i₀
  haveI : Algebra.FiniteType k R := hft i₀
  haveI : Algebra.FinitePresentation k R :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Module.FinitePresentation R Ω[R ⁄ k] := inferInstance
  obtain ⟨j₂, u₂, hproj_base2⟩ :=
    projective_baseChange_descent_of_filtered_colimit B c hc i₀ Ω[R ⁄ k]
      (flat_baseChange_kaehler_of_filtered_colimit B hsmooth c hc hA i₀)
  let : Algebra R (B.obj j₂) := (B.map u₂).hom.toRingHom.toAlgebra
  haveI : IsScalarTower k R (B.obj j₂) := IsScalarTower.of_algebraMap_eq fun x =>
    ((B.map u₂).hom.commutes x).symm
  haveI : Module.Projective (B.obj j₂) (B.obj j₂ ⊗[R] Ω[R ⁄ k]) := hproj_base2
  haveI : Algebra.Smooth R (B.obj j₂) := (hsmooth u₂).toAlgebra
  haveI : Subsingleton (Algebra.H1Cotangent R (B.obj j₂)) := inferInstance
  haveI : Module.Projective (B.obj j₂) Ω[B.obj j₂ ⁄ R] := inferInstance
  have hinj2 : Function.Injective (KaehlerDifferential.mapBaseChange k R (B.obj j₂)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k R (B.obj j₂) z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  refine ⟨j₂, projective_of_shortExact (KaehlerDifferential.mapBaseChange k R (B.obj j₂))
    (KaehlerDifferential.map k R (B.obj j₂) (B.obj j₂)) hinj2
    (KaehlerDifferential.map_surjective k R (B.obj j₂))
    (KaehlerDifferential.exact_mapBaseChange_map k R (B.obj j₂))⟩

/-- **Step D2**: Under the hypotheses of `main`, there exists an index `j₀ : I` such that
`B.obj j₀` is smooth over `k`. -/
private lemma exists_smooth_of_filtered_colimit_formallySmooth {k : Type} [Field k]
    {I : Type} [SmallCategory I] [IsFiltered I]
    (B : I ⥤ CommAlgCat.{0} k)
    (hft : ∀ i : I, Algebra.FiniteType k (B.obj i))
    (hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
    (c : Cocone B) (hc : IsColimit c) (hA : Algebra.FormallySmooth k c.pt) :
    ∃ j₀ : I, Algebra.Smooth k (B.obj j₀) := by
  classical
  obtain ⟨j₂, hproj₂⟩ := exists_projective_kaehler_of_filtered_colimit B hft hsmooth c hc hA
  let R' := B.obj j₂
  let A := c.pt
  haveI : Algebra.FiniteType k R' := hft j₂
  haveI : Algebra.FinitePresentation k R' :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Module.Projective R' Ω[R' ⁄ k] := hproj₂
  haveI : Module.Finite R' (Algebra.H1Cotangent k R') := inferInstance
  obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := R') (M := Algebra.H1Cotangent k R')
  let : Algebra R' A := (c.ι.app j₂).hom.toRingHom.toAlgebra
  haveI : IsScalarTower k R' A := IsScalarTower.of_algebraMap_eq fun x =>
    ((c.ι.app j₂).hom.commutes x).symm
  haveI : Subsingleton (Algebra.H1Cotangent k A) := inferInstance
  -- For any `R'`-algebra `C` over `k`, characterize `H1Cotangent.map k k R' C g = 0` via `ker^2`.
  let kerSelf : ∀ (C : Type) [CommRing C] [Algebra k C], Ideal (MvPolynomial C k) :=
    fun C _ _ => RingHom.ker (MvPolynomial.aeval (R := k) (id : C → C)).toRingHom
  have hmap_self_algHom : ∀ {C : Type} [CommRing C] [Algebra k C] [Algebra R' C]
      [IsScalarTower k R' C],
      (Algebra.Generators.defaultHom (Algebra.Generators.self k R')
        (Algebra.Generators.self k C)).toExtensionHom.toAlgHom =
        MvPolynomial.rename (algebraMap R' C) := by
    intro C _ _ _ _
    apply MvPolynomial.algHom_ext
    intro r
    change (Algebra.Generators.defaultHom (Algebra.Generators.self k R')
      (Algebra.Generators.self k C)).toAlgHom (MvPolynomial.X r) =
      MvPolynomial.rename (algebraMap R' C) (MvPolynomial.X r)
    rw [Algebra.Generators.Hom.toAlgHom_X, MvPolynomial.rename_X]
    rfl
  -- Pick polynomial representatives `p_g ∈ kerSelf R'` for every `g ∈ S_gen`.
  have hrep_g : ∀ g : Algebra.H1Cotangent k R',
      ∃ p : MvPolynomial R' k, ∃ hp : p ∈ kerSelf R',
        Algebra.Extension.Cotangent.mk (P := (Algebra.Generators.self k R').toExtension) ⟨p,
          hp⟩ = g.1 := by
    intro g
    obtain ⟨⟨p, hp⟩, hmk⟩ := Algebra.Extension.Cotangent.mk_surjective g.1
    exact ⟨p, hp, hmk⟩
  -- For each `g ∈ S_gen`, since `H1Cotangent k A` is subsingleton, `rename (c.ι.app j₂) p_g ∈
  -- (kerSelf A)^2`.
  have hsq_mem : ∀ {S : Type} [CommRing S] (J : Ideal S) {x : S}, x ∈ J ^ 2 →
      ∃ (N : ℕ) (u v : Fin N → S), (∀ t, u t ∈ J) ∧ (∀ t, v t ∈ J) ∧ x = ∑ t, u t * v t := by
    intro S _ J x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      exact ⟨1, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simp⟩
    · rintro x₁ x₂ ⟨N₁, u₁, v₁, hu₁, hv₁, rfl⟩ ⟨N₂, u₂, v₂, hu₂, hv₂, rfl⟩
      refine ⟨N₁ + N₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, ?_, ?_, ?_⟩
      · intro t; refine Fin.addCases (fun i => by simp [hu₁]) (fun i => by simp [hu₂]) t
      · intro t; refine Fin.addCases (fun i => by simp [hv₁]) (fun i => by simp [hv₂]) t
      · rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]
  have hsq_A : ∀ g : Algebra.H1Cotangent k R',
      MvPolynomial.rename (c.ι.app j₂).hom (hrep_g g).choose ∈ (kerSelf A) ^ 2 := by
    intro g
    let p : MvPolynomial R' k := (hrep_g g).choose
    have hp : p ∈ kerSelf R' := (hrep_g g).choose_spec.choose
    have hpg : Algebra.Extension.Cotangent.mk (P := (Algebra.Generators.self k R').toExtension)
        ⟨p, hp⟩ = g.1 := (hrep_g g).choose_spec.choose_spec
    have h0 : Algebra.H1Cotangent.map k k R' A g = 0 := Subsingleton.elim _ _
    have hval := congrArg (fun z : Algebra.H1Cotangent k A => z.1.val) h0
    have hmk : (Algebra.H1Cotangent.map k k R' A g).1 =
        Algebra.Extension.Cotangent.mk
          ⟨MvPolynomial.rename (c.ι.app j₂).hom p, by
            change MvPolynomial.aeval id (MvPolynomial.rename (c.ι.app j₂).hom p) = 0
            rw [MvPolynomial.aeval_rename]
            have hcomp : ((c.ι.app j₂).hom).comp (MvPolynomial.aeval id) =
                MvPolynomial.aeval (id ∘ ⇑(c.ι.app j₂).hom) := by
              ext r; simp
            rw [← hcomp, AlgHom.comp_apply, show MvPolynomial.aeval id p = 0 from hp,
              map_zero]⟩ := by
      change Algebra.Extension.Cotangent.map _ g.1 = _
      conv_lhs => rw [← hpg]
      rw [Algebra.Extension.Cotangent.map_mk]
      congr 1; ext1
      exact congrArg (fun f : MvPolynomial R' k →ₐ[k] MvPolynomial A k => f p)
        (hmap_self_algHom (C := A))
    rw [hmk, Algebra.Extension.Cotangent.val_mk] at hval
    have hzero : ((0 : Algebra.H1Cotangent k A).1 : Algebra.Extension.Cotangent _).val = 0 := rfl
    rw [hzero, Ideal.toCotangent_eq_zero] at hval
    exact hval
  have hwit_A : ∀ g : Algebra.H1Cotangent k R',
      ∃ (N : ℕ) (u v : Fin N → MvPolynomial A k),
        (∀ t, MvPolynomial.aeval id (u t) = 0) ∧
        (∀ t, MvPolynomial.aeval id (v t) = 0) ∧
        MvPolynomial.rename (c.ι.app j₂).hom (hrep_g g).choose = ∑ t, u t * v t := fun g =>
    hsq_mem (kerSelf A) (hsq_A g)
  -- Lift all variables of all `u_{g,t}` and `v_{g,t}` for `g ∈ S_gen` to some `w₁ : j₂ ⟶ j₃`.
  let S_vars : Finset A :=
    S_gen.biUnion fun g =>
      Finset.univ.biUnion fun t : Fin (hwit_A g).choose =>
        ((hwit_A g).choose_spec.choose t).vars ∪
        ((hwit_A g).choose_spec.choose_spec.choose t).vars
  obtain ⟨j₃, w₁, liftA, hliftA⟩ := filtered_colimit_lift_finset_above B c hc j₂ S_vars
  have huLift_ex : ∀ (g : Algebra.H1Cotangent k R') (_hg : g ∈ S_gen) (t : Fin (hwit_A g).choose),
      ∃ q : MvPolynomial (B.obj j₃) k,
        MvPolynomial.rename (c.ι.app j₃).hom q = (hwit_A g).choose_spec.choose t :=
    fun g hg t => iterFreeFun_lift_of_surj_on (k := k) (⇑(c.ι.app j₃).hom) 1
      ((hwit_A g).choose_spec.choose t) fun b hb => by
        obtain ⟨u, hu, hbu⟩ := Finset.mem_biUnion.mp hb
        rw [Finset.mem_singleton.mp hbu]
        exact ⟨liftA u, hliftA u (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ _, Finset.mem_union_left _ hu⟩⟩)⟩
  have hvLift_ex : ∀ (g : Algebra.H1Cotangent k R') (_hg : g ∈ S_gen) (t : Fin (hwit_A g).choose),
      ∃ q : MvPolynomial (B.obj j₃) k,
        MvPolynomial.rename (c.ι.app j₃).hom q = (hwit_A g).choose_spec.choose_spec.choose t :=
    fun g hg t => iterFreeFun_lift_of_surj_on (k := k) (⇑(c.ι.app j₃).hom) 1
      ((hwit_A g).choose_spec.choose_spec.choose t) fun b hb => by
        obtain ⟨u, hu, hbu⟩ := Finset.mem_biUnion.mp hb
        rw [Finset.mem_singleton.mp hbu]
        exact ⟨liftA u, hliftA u (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr
          ⟨t, Finset.mem_univ _, Finset.mem_union_right _ hu⟩⟩)⟩
  let uLift : ∀ (g : Algebra.H1Cotangent k R'), g ∈ S_gen →
      Fin (hwit_A g).choose → MvPolynomial (B.obj j₃) k := fun g hg t => (huLift_ex g hg t).choose
  let vLift : ∀ (g : Algebra.H1Cotangent k R'), g ∈ S_gen →
      Fin (hwit_A g).choose → MvPolynomial (B.obj j₃) k := fun g hg t => (hvLift_ex g hg t).choose
  have huLift_spec : ∀ (g : Algebra.H1Cotangent k R') (hg : g ∈ S_gen) (t : Fin (hwit_A g).choose),
      MvPolynomial.rename (c.ι.app j₃).hom (uLift g hg t) = (hwit_A g).choose_spec.choose t :=
    fun g hg t => (huLift_ex g hg t).choose_spec
  have hvLift_spec : ∀ (g : Algebra.H1Cotangent k R') (hg : g ∈ S_gen) (t : Fin (hwit_A g).choose),
      MvPolynomial.rename (c.ι.app j₃).hom (vLift g hg t) =
        (hwit_A g).choose_spec.choose_spec.choose t :=
    fun g hg t => (hvLift_ex g hg t).choose_spec
  -- Kill all `aeval id (uLift g hg t)` and `aeval id (vLift g hg t)` at some `w₂ : j₃ ⟶ j₄`.
  let T_eval : Finset (B.obj j₃) :=
    S_gen.attach.biUnion fun ⟨g, hg⟩ =>
      Finset.univ.image (fun t => MvPolynomial.aeval id (uLift g hg t)) ∪
      Finset.univ.image (fun t => MvPolynomial.aeval id (vLift g hg t))
  have hT_eval : ∀ x ∈ T_eval, (c.ι.app j₃).hom x = 0 := by
    intro x hx
    obtain ⟨⟨g, hg⟩, _, hx'⟩ := Finset.mem_biUnion.mp hx
    have hcomp_eval : ∀ q : MvPolynomial (B.obj j₃) k,
        (c.ι.app j₃).hom (MvPolynomial.aeval id q) =
          MvPolynomial.aeval id (MvPolynomial.rename (c.ι.app j₃).hom q) := fun q => by
      rw [MvPolynomial.aeval_rename]
      have h1 : ((c.ι.app j₃).hom).comp (MvPolynomial.aeval id) =
          MvPolynomial.aeval (id ∘ ⇑(c.ι.app j₃).hom) := by ext r; simp
      exact AlgHom.congr_fun h1 q
    rcases Finset.mem_union.mp hx' with h1 | h2
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
      rw [hcomp_eval, huLift_spec g hg t]
      exact (hwit_A g).choose_spec.choose_spec.choose_spec.1 t
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
      rw [hcomp_eval, hvLift_spec g hg t]
      exact (hwit_A g).choose_spec.choose_spec.choose_spec.2.1 t
  obtain ⟨j₄, w₂, hw₂⟩ := filtered_colimit_kill_finset B c hc T_eval hT_eval
  -- Equalize all finitely many polynomial identities `rename (w₁ ≫ w₂) p_g = ∑ u * v` at `w₃ : j₄ ⟶
  -- j₀`!
  have heq_polys : ∀ (S' : Finset (Algebra.H1Cotangent k R')) (hS' : S' ⊆ S_gen),
      ∃ (j₀ : I) (w₃ : j₄ ⟶ j₀), ∀ (g : Algebra.H1Cotangent k R') (hg : g ∈ S'),
        MvPolynomial.rename (B.map (w₁ ≫ w₂ ≫ w₃)).hom (hrep_g g).choose =
        ∑ t : Fin (hwit_A g).choose,
          MvPolynomial.rename (B.map (w₂ ≫ w₃)).hom (uLift g (hS' hg) t) *
          MvPolynomial.rename (B.map (w₂ ≫ w₃)).hom (vLift g (hS' hg) t) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => intro _; exact ⟨j₄, 𝟙 j₄, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert g₀ S' _ ih =>
      intro hsub
      obtain ⟨j', w', hw'⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      have hg₀ : g₀ ∈ S_gen := hsub (Finset.mem_insert_self _ _)
      let pLHS : iterFree k (B.obj j') 1 :=
        MvPolynomial.rename (B.map (w₁ ≫ w₂ ≫ w')).hom (hrep_g g₀).choose
      let pRHS : iterFree k (B.obj j') 1 :=
        ∑ t : Fin (hwit_A g₀).choose,
          MvPolynomial.rename (B.map (w₂ ≫ w')).hom (uLift g₀ hg₀ t) *
          MvPolynomial.rename (B.map (w₂ ≫ w')).hom (vLift g₀ hg₀ t)
      have hp_eq : iterFreeMap (c.ι.app j').hom 1 pLHS = iterFreeMap (c.ι.app j').hom 1 pRHS := by
        have hw_j2 : ((c.ι.app j').hom).comp (B.map (w₁ ≫ w₂ ≫ w')).hom = (c.ι.app j₂).hom :=
          congrArg CommAlgCat.Hom.hom (c.w (w₁ ≫ w₂ ≫ w'))
        have hw_j3 : ((c.ι.app j').hom).comp (B.map (w₂ ≫ w')).hom = (c.ι.app j₃).hom :=
          congrArg CommAlgCat.Hom.hom (c.w (w₂ ≫ w'))
        change MvPolynomial.rename (c.ι.app j').hom pLHS = MvPolynomial.rename (c.ι.app j').hom pRHS
        simp only [pLHS, pRHS, map_sum, map_mul, ← AlgHom.comp_apply,
          MvPolynomial.rename_comp_rename]
        rw [show (⇑(c.ι.app j').hom ∘ ⇑(B.map (w₁ ≫ w₂ ≫ w')).hom) = ⇑(c.ι.app j₂).hom from
            congrArg (⇑) hw_j2,
          show (⇑(c.ι.app j').hom ∘ ⇑(B.map (w₂ ≫ w')).hom) = ⇑(c.ι.app j₃).hom from
            congrArg (⇑) hw_j3]
        simp_rw [huLift_spec g₀ hg₀, hvLift_spec g₀ hg₀]
        exact (hwit_A g₀).choose_spec.choose_spec.choose_spec.2.2
      obtain ⟨j'', w'', hw''⟩ := filtered_colimit_iterFree_eq B c hc 1 pLHS pRHS hp_eq
      refine ⟨j'', w' ≫ w'', fun g hg => ?_⟩
      have hcomp1 : (B.map (w₁ ≫ w₂ ≫ (w' ≫ w''))).hom =
          (B.map w'').hom.comp (B.map (w₁ ≫ w₂ ≫ w')).hom := by
        simp only [← Category.assoc, Functor.map_comp]; rfl
      have hcomp2 : (B.map (w₂ ≫ (w' ≫ w''))).hom =
          (B.map w'').hom.comp (B.map (w₂ ≫ w')).hom := by
        simp only [← Category.assoc, Functor.map_comp]; rfl
      have hren : ∀ (q : MvPolynomial (B.obj j') k),
          MvPolynomial.rename (B.map w'').hom q = iterFreeMap (B.map w'').hom 1 q := fun _ => rfl
      rcases Finset.mem_insert.mp hg with rfl | hgS'
      · have h1 : MvPolynomial.rename (B.map (w₁ ≫ w₂ ≫ (w' ≫ w''))).hom (hrep_g g).choose =
            iterFreeMap (B.map w'').hom 1 pLHS := by
          rw [hcomp1, ← hren, ← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]; rfl
        have h2 : (∑ t : Fin (hwit_A g).choose,
            MvPolynomial.rename (B.map (w₂ ≫ (w' ≫ w''))).hom (uLift g hg₀ t) *
            MvPolynomial.rename (B.map (w₂ ≫ (w' ≫ w''))).hom (vLift g hg₀ t)) =
            iterFreeMap (B.map w'').hom 1 pRHS := by
          rw [← hren, map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [map_mul, hcomp2, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
            MvPolynomial.rename_comp_rename]; rfl
        rw [h1, h2, hw'']
      · have hprev := congrArg (MvPolynomial.rename (B.map w'').hom) (hw' g hgS')
        rw [map_sum] at hprev
        have h1 : MvPolynomial.rename (B.map (w₁ ≫ w₂ ≫ (w' ≫ w''))).hom (hrep_g g).choose =
            MvPolynomial.rename (B.map w'').hom
              (MvPolynomial.rename (B.map (w₁ ≫ w₂ ≫ w')).hom (hrep_g g).choose) := by
          rw [hcomp1, ← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]; rfl
        rw [h1, hprev]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, hcomp2, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
          MvPolynomial.rename_comp_rename]; rfl
  obtain ⟨j₀, w₃, hw₃⟩ := heq_polys S_gen (Finset.Subset.refl _)
  let w : j₂ ⟶ j₀ := w₁ ≫ w₂ ≫ w₃
  let : Algebra R' (B.obj j₀) := (B.map w).hom.toRingHom.toAlgebra
  haveI : IsScalarTower k R' (B.obj j₀) := IsScalarTower.of_algebraMap_eq fun x =>
    ((B.map w).hom.commutes x).symm
  haveI : Algebra.Smooth R' (B.obj j₀) := (hsmooth w).toAlgebra
  haveI : Module.Flat R' (B.obj j₀) := Algebra.Smooth.flat R' (B.obj j₀)
  haveI : Subsingleton (Algebra.H1Cotangent R' (B.obj j₀)) := inferInstance
  -- Show `H1Cotangent.map k k R' (B.obj j₀) = 0` on all generators `g ∈ S_gen`.
  have hmap_zero : Algebra.H1Cotangent.map k k R' (B.obj j₀) = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← hS_gen, Submodule.span_le]
    intro g hg
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply Subtype.ext
    apply Algebra.Extension.Cotangent.ext
    let p : MvPolynomial R' k := (hrep_g g).choose
    have hp : p ∈ kerSelf R' := (hrep_g g).choose_spec.choose
    have hpg : Algebra.Extension.Cotangent.mk (P := (Algebra.Generators.self k R').toExtension)
        ⟨p, hp⟩ = g.1 := (hrep_g g).choose_spec.choose_spec
    have hmk : (Algebra.H1Cotangent.map k k R' (B.obj j₀) g).1 =
        Algebra.Extension.Cotangent.mk
          ⟨MvPolynomial.rename (B.map w).hom p, by
            change MvPolynomial.aeval id (MvPolynomial.rename (B.map w).hom p) = 0
            rw [MvPolynomial.aeval_rename]
            have hcomp : ((B.map w).hom).comp (MvPolynomial.aeval id) =
                MvPolynomial.aeval (id ∘ ⇑(B.map w).hom) := by ext r; simp
            rw [← hcomp, AlgHom.comp_apply, show MvPolynomial.aeval id p = 0 from hp,
              map_zero]⟩ := by
      change Algebra.Extension.Cotangent.map _ g.1 = _
      conv_lhs => rw [← hpg]
      rw [Algebra.Extension.Cotangent.map_mk]
      congr 1; ext1
      exact congrArg (fun f : MvPolynomial R' k →ₐ[k] MvPolynomial (B.obj j₀) k => f p)
        (hmap_self_algHom (C := B.obj j₀))
    rw [hmk, Algebra.Extension.Cotangent.val_mk]
    have hzero : ((0 : Algebra.H1Cotangent k (B.obj j₀)).1 : Algebra.Extension.Cotangent _).val =
        0 := rfl
    rw [hzero, Ideal.toCotangent_eq_zero]
    have hpow : MvPolynomial.rename (B.map w).hom p ∈ (kerSelf (B.obj j₀)) ^ 2 := by
      rw [hw₃ g hg, pow_two]
      refine Ideal.sum_mem _ fun t _ => Ideal.mul_mem_mul ?_ ?_
      · change MvPolynomial.aeval id (MvPolynomial.rename (B.map (w₂ ≫ w₃)).hom (uLift g hg t)) = 0
        rw [MvPolynomial.aeval_rename]
        have hcomp : ((B.map (w₂ ≫ w₃)).hom).comp (MvPolynomial.aeval id) =
            MvPolynomial.aeval (id ∘ ⇑(B.map (w₂ ≫ w₃)).hom) := by ext r; simp
        rw [← hcomp, AlgHom.comp_apply, show (B.map (w₂ ≫ w₃)).hom =
            (B.map w₃).hom.comp (B.map w₂).hom from by rw [Functor.map_comp]; rfl,
              AlgHom.comp_apply,
          hw₂ _ (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩), map_zero]
      · change MvPolynomial.aeval id (MvPolynomial.rename (B.map (w₂ ≫ w₃)).hom (vLift g hg t)) = 0
        rw [MvPolynomial.aeval_rename]
        have hcomp : ((B.map (w₂ ≫ w₃)).hom).comp (MvPolynomial.aeval id) =
            MvPolynomial.aeval (id ∘ ⇑(B.map (w₂ ≫ w₃)).hom) := by ext r; simp
        rw [← hcomp, AlgHom.comp_apply, show (B.map (w₂ ≫ w₃)).hom =
            (B.map w₃).hom.comp (B.map w₂).hom from by rw [Functor.map_comp]; rfl,
              AlgHom.comp_apply,
          hw₂ _ (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩), map_zero]
    exact hpow
  have hss_H1 : Subsingleton (Algebra.H1Cotangent k (B.obj j₀)) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
    have hz : Algebra.H1Cotangent.map k R' (B.obj j₀) (B.obj j₀) z = 0 := Subsingleton.elim _ _
    obtain ⟨u, rfl⟩ :=
      (Algebra.H1Cotangent.exact_liftBaseChange_map_of_flat k R' (B.obj j₀) z).mp hz
    rw [hmap_zero]
    exact u.induction_on (by simp)
      (fun b x => by simp [LinearMap.liftBaseChange_tmul])
      (fun u₁ u₂ h₁ h₂ => by simp [map_add, h₁, h₂])
  haveI : Module.Projective (B.obj j₀) (B.obj j₀ ⊗[R'] Ω[R' ⁄ k]) :=
    projective_baseChange (R := R') (C := B.obj j₀) (M := Ω[R' ⁄ k])
  haveI : Module.Projective (B.obj j₀) Ω[B.obj j₀ ⁄ R'] := inferInstance
  have hinj0 : Function.Injective (KaehlerDifferential.mapBaseChange k R' (B.obj j₀)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨u, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k R' (B.obj j₀) z).mp hz
    rw [Subsingleton.elim u 0, map_zero]
  haveI hproj0 : Module.Projective (B.obj j₀) Ω[B.obj j₀ ⁄ k] :=
    projective_of_shortExact (KaehlerDifferential.mapBaseChange k R' (B.obj j₀))
      (KaehlerDifferential.map k R' (B.obj j₀) (B.obj j₀)) hinj0
      (KaehlerDifferential.map_surjective k R' (B.obj j₀))
      (KaehlerDifferential.exact_mapBaseChange_map k R' (B.obj j₀))
  haveI : Algebra.FiniteType k (B.obj j₀) := hft j₀
  haveI : Algebra.FinitePresentation k (B.obj j₀) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.FormallySmooth k (B.obj j₀) := ⟨hproj0, hss_H1⟩
  exact ⟨j₀, ⟨inferInstance, inferInstance⟩⟩

/-- **Step D3 (Main theorem)**: Proof of `OMA.S_mo_371263.main`. -/
lemma main_proof :
    ∀ (k : Type) [Field k]
      (I : Type) [SmallCategory I] [IsFiltered I]
      (B : I ⥤ CommAlgCat.{0} k)
      (hft : ∀ i : I, Algebra.FiniteType k (B.obj i))
      (hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
      (c : Cocone B)
      (hc : IsColimit c)
      (hA : Algebra.FormallySmooth k c.pt),
      CotangentComplexQuasiIsoToKaehler k c.pt := by
  classical
  intro k _ I _ _ B hft hsmooth c hc hA
  let ιApp : ∀ i : I, B.obj i →ₐ[k] c.pt := fun i => (c.ι.app i).hom
  obtain ⟨j₀, hsm₀⟩ := exists_smooth_of_filtered_colimit_formallySmooth B hft hsmooth c hc hA
  refine ⟨cotangentAug_surjective (k := k) (A := c.pt),
    exact_cotangentDiff_zero_cotangentAug (k := k) (A := c.pt), ?_⟩
  intro n z
  constructor
  · intro hz
    -- Lift `z : iterFree k c.pt (n + 1) →₀ c.pt` to some `u₁ : j₀ ⟶ j₁`.
    let S_lift : Finset c.pt :=
      z.support.biUnion (iterFreeSupport (k := k) (n + 1)) ∪ z.support.image z
    obtain ⟨j₁, u₁, liftA, hliftA⟩ := filtered_colimit_lift_finset_above B c hc j₀ S_lift
    have hz_lift_var : ∀ t ∈ z.support, ∃ t₁ : iterFree k (B.obj j₁) (n + 1),
        iterFreeMap (ιApp j₁) (n + 1) t₁ = t := fun t ht => by
      obtain ⟨t₁, ht₁⟩ := iterFreeFun_lift_of_surj_on (⇑(ιApp j₁)) (n + 1) t fun a ha =>
        ⟨liftA a, hliftA a (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, ht, ha⟩))⟩
      exact ⟨t₁, by rwa [← iterFreeMap_coe] at ht₁⟩
    let z₁ : iterFree k (B.obj j₁) (n + 1) →₀ B.obj j₁ :=
      z.sum fun t b =>
        if ht : t ∈ z.support then Finsupp.single (hz_lift_var t ht).choose (liftA b) else 0
    have hz₁ : cotangentMap (ιApp j₁) (n + 1) z₁ = z := by
      simp only [z₁, Finsupp.sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single z, Finsupp.sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [dif_pos ht, cotangentMap_single, (hz_lift_var t ht).choose_spec, hliftA (z t)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))]
    let d₁ : iterFree k (B.obj j₁) n →₀ B.obj j₁ := cotangentDiff k (B.obj j₁) n z₁
    have hd₁ : cotangentMap (ιApp j₁) n d₁ = 0 := by
      rw [cotangentMap_comp_cotangentDiff, hz₁, hz]
    obtain ⟨j₃, v, hv⟩ := filtered_colimit_kill_cotangentMap B c hc n d₁ hd₁
    let u₃ : j₀ ⟶ j₃ := u₁ ≫ v
    let z₃ : iterFree k (B.obj j₃) (n + 1) →₀ B.obj j₃ :=
      cotangentMap (B.map v).hom (n + 1) z₁
    have hz₃ : cotangentDiff k (B.obj j₃) n z₃ = 0 := by
      rw [← cotangentMap_comp_cotangentDiff]
      exact hv
    -- `B.obj j₃` is smooth over `k` by composition `k → B.obj j₀ → B.obj j₃`!
    let : Algebra (B.obj j₀) (B.obj j₃) := (B.map u₃).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (B.obj j₀) (B.obj j₃) := IsScalarTower.of_algebraMap_eq fun x =>
      ((B.map u₃).hom.commutes x).symm
    haveI : Algebra.Smooth k (B.obj j₀) := hsm₀
    haveI : Algebra.Smooth (B.obj j₀) (B.obj j₃) := (hsmooth u₃).toAlgebra
    haveI : Algebra.Smooth k (B.obj j₃) := Algebra.Smooth.comp k (B.obj j₀) (B.obj j₃)
    obtain ⟨w₃, hw₃⟩ := ((cotangentQuasiIso_of_smooth (k := k) (S := B.obj j₃)).2.2 n z₃).mp hz₃
    refine ⟨cotangentMap (ιApp j₃) (n + 2) w₃, ?_⟩
    rw [← cotangentMap_comp_cotangentDiff, hw₃]
    have hw : (ιApp j₃).comp (B.map v).hom = ιApp j₁ :=
      congrArg CommAlgCat.Hom.hom (c.w v)
    rw [← cotangentMap_comp, hw, hz₁]
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (cotangentDiff_comp_cotangentDiff (k := k) (A := c.pt) n) w

end FilteredColimitDescent

end OMA_371263

theorem OMA.solution : type_of% @OMA.S_mo_371263.main :=
  OMA_371263.main_proof
