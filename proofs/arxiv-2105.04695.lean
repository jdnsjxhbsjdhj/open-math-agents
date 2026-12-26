import OMAStatements.S_arxiv_2105_04695

open OMA.S_arxiv_2105_04695
open scoped Pointwise BigOperators
open Module

namespace OMA.P_arxiv_2105_04695

@[simp] theorem complexify_ι (n : ℕ) (v : H1Q n) :
    complexify n (ExteriorAlgebra.ι ℚ v) = ExteriorAlgebra.ι ℂ (castH1 n v) := by
  exact ExteriorAlgebra.lift_ι_apply ℚ _ _ v

instance (n : ℕ) : LinearOrder (Fin n ⊕ Fin n) := Sum.Lex.linearOrder

noncomputable abbrev rationalBasis (n : ℕ) :=
  (Pi.basisFun ℚ (Fin n ⊕ Fin n)).ExteriorAlgebra

noncomputable abbrev complexBasis (n : ℕ) :=
  (Pi.basisFun ℂ (Fin n ⊕ Fin n)).ExteriorAlgebra

theorem cast_basis (n : ℕ) (i : Finset (Fin n ⊕ Fin n)) :
    complexify n (rationalBasis n i) = complexBasis n i := by
  simp only [rationalBasis, complexBasis, ExteriorAlgebra.basis_apply,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    map_list_prod, ← List.ofFn_comp', complexify_ι]
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext j
  congr 1
  ext l
  simp [Pi.basisFun_apply, castH1, Pi.single_apply, apply_ite]

theorem span_descent (n : ℕ) (s : Set (CohomQ n)) (x : CohomQ n) :
    complexify n x ∈ Submodule.span ℂ (complexify n '' s) ↔ x ∈ Submodule.span ℚ s := by
  classical
  let f := Algebra.linearMap ℚ ℂ
  have hf : Function.Injective f := (algebraMap ℚ ℂ).injective
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hr_apply (a : ℚ) : r (f a) = a := DFunLike.congr_fun hr a
  have hre (y : CohomQ n) (i : Finset (Fin n ⊕ Fin n)) :
      (complexBasis n).coord i (complexify n y) = f ((rationalBasis n).coord i y) := by
    have he : (((complexBasis n).coord i).restrictScalars ℚ).comp
        (complexify n).toLinearMap = f.comp ((rationalBasis n).coord i) := by
      apply (rationalBasis n).ext
      intro j
      by_cases h : j = i <;> simp [f, cast_basis, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, h]
    exact DFunLike.congr_fun he y
  let p := Submodule.span ℚ s
  constructor
  · intro h
    have aux : ∀ c : ℂ, (∑ i, r (c * (complexBasis n).coord i (complexify n x)) •
        rationalBasis n i) ∈ p := by
      refine Submodule.span_induction (p := fun y _ => ∀ c : ℂ,
        (∑ i, r (c * (complexBasis n).coord i y) • rationalBasis n i) ∈ p)
        ?_ ?_ ?_ ?_ h
      · rintro _ ⟨y, hy, rfl⟩ c
        simp only [hre]
        have hmul (a : ℚ) : c * f a = a • c := by
          change c * algebraMap ℚ ℂ a = a • c
          rw [Algebra.smul_def, mul_comm]
        simp only [hmul, map_smul, smul_eq_mul, mul_comm _ (r c), mul_smul]
        rw [← Finset.smul_sum]
        simpa only [Basis.coord_apply, Basis.sum_repr] using p.smul_mem (r c) (Submodule.subset_span hy)
      · intro c
        simpa using p.zero_mem
      · intro y z _ _ hy hz c
        simpa only [map_add, mul_add, add_smul, Finset.sum_add_distrib] using p.add_mem (hy c) (hz c)
      · intro a y _ hy c
        simpa only [map_smul, smul_eq_mul, mul_assoc] using hy (c * a)
    simpa only [one_mul, hre, hr_apply, Basis.coord_apply, Basis.sum_repr] using aux 1
  · intro h
    have hle : p ≤ ((Submodule.span ℂ (complexify n '' s)).restrictScalars ℚ).comap
        (complexify n).toLinearMap := Submodule.span_le.mpr fun y hy =>
      Submodule.subset_span ⟨y, hy, rfl⟩
    exact hle h

theorem words {A : Type*} [Monoid A] (s : Set A) (k : ℕ) :
    s ^ k = {x | ∃ f : Fin k → A, (∀ i, f i ∈ s) ∧ x = (List.ofFn f).prod} := by
  ext x
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih b).mp hb
      exact ⟨Fin.cons a f, Fin.cases ha hf, by simp [List.ofFn_succ]⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f 0, hf 0, (List.ofFn (fun j => f j.succ)).prod, (ih _).mpr ⟨_, fun j => hf j.succ, rfl⟩, ?_⟩
      simp [List.ofFn_succ]

theorem product_span (n k : ℕ) (s : Set (CohomQ n)) :
    kFoldProductSpan n k s = Submodule.span ℚ s ^ k := by
  rw [Submodule.span_pow, words]
  rfl

theorem dz_range (n : ℕ) (j : Fin n) :
    dzC n j ∈ Set.range (ExteriorAlgebra.ι ℂ : H1C n →ₗ[ℂ] CohomC n) := by
  refine ⟨castH1 n (Pi.single (Sum.inl j) 1) +
    Complex.I • castH1 n (Pi.single (Sum.inr j) 1), ?_⟩
  simp [dzC, dxQ, dyQ]

theorem dbar_range (n : ℕ) (j : Fin n) :
    dbarzC n j ∈ Set.range (ExteriorAlgebra.ι ℂ : H1C n →ₗ[ℂ] CohomC n) := by
  refine ⟨castH1 n (Pi.single (Sum.inl j) 1) -
    Complex.I • castH1 n (Pi.single (Sum.inr j) 1), ?_⟩
  simp [dbarzC, dxQ, dyQ]

theorem swap_forms {n : ℕ} {x y : CohomC n}
    (hx : x ∈ Set.range (ExteriorAlgebra.ι ℂ : H1C n →ₗ[ℂ] CohomC n))
    (hy : y ∈ Set.range (ExteriorAlgebra.ι ℂ : H1C n →ₗ[ℂ] CohomC n)) :
    x * y = -(y * x) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

theorem move_bar {n k : ℕ} (a : Fin k → Fin n) (b : Fin n) :
    let u := (List.ofFn fun i => dzC n (a i)).prod
    dbarzC n b * u = u * dbarzC n b ∨ dbarzC n b * u = -(u * dbarzC n b) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← mul_assoc, swap_forms (dbar_range n b) (dz_range n (a 0)), neg_mul, mul_assoc]
    rcases ih (fun i => a i.succ) with h | h
    · right
      simp only [h, mul_assoc]
    · left
      simp only [h, mul_neg, neg_neg, mul_assoc]

noncomputable abbrev paired (n : ℕ) (a b : Fin n) := dzC n a * dbarzC n b

theorem regroup {n k : ℕ} (a b : Fin k → Fin n) :
    let u := (List.ofFn fun i => dzC n (a i)).prod * (List.ofFn fun i => dbarzC n (b i)).prod
    let v := (List.ofFn fun i => paired n (a i) (b i)).prod
    v = u ∨ v = -u := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rcases ih (fun i => a i.succ) (fun i => b i.succ) with h | h <;>
      rw [h] <;> unfold paired <;>
      simp only [mul_neg, mul_assoc]
    all_goals
      rcases move_bar (fun i : Fin k => a i.succ) (b 0) with hs | hs
      all_goals
        simp only [← mul_assoc (dbarzC n (b 0)), hs, neg_mul, mul_neg, neg_neg, mul_assoc, true_or, or_true]

theorem hodge_paired (n k : ℕ) :
    hodgeSubspace n k k = Submodule.span ℂ (Set.range (fun ab : Fin n × Fin n =>
      paired n ab.1 ab.2)) ^ k := by
  rw [Submodule.span_pow, words]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a, b, rfl⟩
    have h := Submodule.subset_span (R := ℂ) (s := {x | ∃ f : Fin k → CohomC n,
      (∀ i, f i ∈ Set.range (fun ab : Fin n × Fin n => paired n ab.1 ab.2)) ∧
      x = (List.ofFn f).prod}) ⟨fun i => paired n (a i) (b i), fun i => ⟨(a i, b i), rfl⟩, rfl⟩
    rcases regroup a b with e | e
    · rwa [e] at h
    · rw [e] at h
      exact neg_mem_iff.mp h
  · rintro _ ⟨f, hf, rfl⟩
    choose g hg using hf
    have e : f = fun i => paired n (g i).1 (g i).2 := funext fun i => (hg i).symm
    rw [e]
    have h : (List.ofFn fun i => dzC n (g i).1).prod *
        (List.ofFn fun i => dbarzC n (g i).2).prod ∈ hodgeSubspace n k k :=
      Submodule.subset_span ⟨fun i => (g i).1, fun i => (g i).2, rfl⟩
    rcases regroup (fun i => (g i).1) (fun i => (g i).2) with e' | e' <;> rw [e']
    · exact h
    · exact Submodule.neg_mem _ h

theorem pair_expansion (n : ℕ) (a b : Fin n) :
    paired n a b = complexify n (alphaClass n a b) + Complex.I • complexify n (betaClass n a b) ∧
    dbarzC n a * dzC n b =
      complexify n (alphaClass n a b) - Complex.I • complexify n (betaClass n a b) := by
  constructor <;>
    simp only [paired, dzC, dbarzC, alphaClass, betaClass, map_add, map_sub, map_mul,
      add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
      smul_smul, Complex.I_mul_I, neg_one_smul] <;> abel

theorem span_pairs (n : ℕ) :
    Submodule.span ℂ (Set.range (fun ab : Fin n × Fin n => paired n ab.1 ab.2)) =
    Submodule.span ℂ (complexify n '' divisorCycleClasses n) := by
  let P := Submodule.span ℂ (Set.range (fun ab : Fin n × Fin n => paired n ab.1 ab.2))
  have hp (a b : Fin n) : paired n a b ∈ P := Submodule.subset_span ⟨(a, b), rfl⟩
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    change paired n a b ∈ Submodule.span ℂ (complexify n '' divisorCycleClasses n)
    rw [(pair_expansion n a b).1]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, ⟨a, b, Or.inl rfl⟩, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, b, Or.inr rfl⟩, rfl⟩))
  · rintro _ ⟨_, ⟨a, b, rfl | rfl⟩, rfl⟩
    all_goals
      have h₁ := hp a b
      have h₂ : dbarzC n a * dzC n b ∈ P := by
        rw [swap_forms (dbar_range n a) (dz_range n b)]
        exact P.neg_mem (hp b a)
      rw [(pair_expansion n a b).1] at h₁
      rw [(pair_expansion n a b).2] at h₂
    · apply (P.smul_mem_iff (two_ne_zero : (2 : ℂ) ≠ 0)).mp
      convert P.add_mem h₁ h₂ using 1
      rw [two_smul]
      abel
    · apply (P.smul_mem_iff Complex.I_ne_zero).mp
      apply (P.smul_mem_iff (two_ne_zero : (2 : ℂ) ≠ 0)).mp
      convert P.sub_mem h₁ h₂ using 1
      rw [two_smul]
      abel

theorem first_eq (n k : ℕ) :
    hodgeClasses n k = kFoldProductSpan n k (divisorCycleClasses n) := by
  ext x
  change complexify n x ∈ hodgeSubspace n k k ↔ _
  rw [hodge_paired, span_pairs, Submodule.span_pow, ← Set.image_pow,
    span_descent, product_span, Submodule.span_pow]

end OMA.P_arxiv_2105_04695

open OMA.P_arxiv_2105_04695

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04695.main := by
  intro n k
  refine ⟨first_eq n k, ?_⟩
  rw [first_eq n k, product_span, product_span, Submodule.span_eq, first_eq n 1, product_span, pow_one]
