import OMAStatements.S_mo_262202

open scoped BigOperators
open Module Polynomial

private theorem diagonal_charpoly {K V ι : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (μ : ι → K) (F : V →ₗ[K] V)
    (h : ∀ i, F (b i) = μ i • b i) :
    F.charpoly = ∏ i, (X - C (μ i)) := by
  rw [← LinearMap.charpoly_toMatrix F b]
  have hm : LinearMap.toMatrix b b F = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply, Basis.repr_self_apply]
    by_cases e : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply, e, Ne.symm e]
  rw [hm, Matrix.charpoly_diagonal]

private theorem multiplicity_product {K ι : Type} [Field K] [DecidableEq K]
    (s : Finset ι) (μ : ι → K) (c : K) :
    (∏ i ∈ s, (X - C (μ i))).rootMultiplicity c =
      (s.filter fun i => μ i = c).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.rootMultiplicity_mul, ih]
    · by_cases e : μ i = c
      · subst c
        simp [Finset.filter_insert, hi, Nat.add_comm, rootMultiplicity_X_sub_C_self]
      · have hz : (X - C (μ i)).rootMultiplicity c = 0 := by
          simp [rootMultiplicity_X_sub_C, Ne.symm e]
        simp [Finset.filter_insert, e, hz]
    · exact mul_ne_zero (X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)

private theorem geometric_le_algebraic {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (F : V →ₗ[K] V) (c : K) :
    Module.finrank K (LinearMap.ker (F - c • LinearMap.id)) ≤
      F.charpoly.rootMultiplicity c := by
  classical
  let W := LinearMap.ker (F - c • LinearMap.id)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let a := Module.finBasis K W
  let d := Module.finBasis K U
  let b := (a.prod d).map (W.prodEquivOfIsCompl U hU)
  have hb (j : Fin (Module.finrank K W)) : b (Sum.inl j) = (a j : V) := by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  have he (j : Fin (Module.finrank K W)) : F (b (Sum.inl j)) = c • b (Sum.inl j) := by
    rw [hb]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (a j).property)
  let M := LinearMap.toMatrix b b F
  have h₁ : M.toBlocks₁₁ = Matrix.diagonal (fun _ => c) := by
    ext i j
    change LinearMap.toMatrix b b F (Sum.inl i) (Sum.inl j) = _
    rw [LinearMap.toMatrix_apply, he, map_smul, Finsupp.smul_apply, Basis.repr_self_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply, hij, Ne.symm hij]
  have h₂ : M.toBlocks₂₁ = 0 := by
    ext i j
    change LinearMap.toMatrix b b F (Sum.inr i) (Sum.inl j) = _
    rw [LinearMap.toMatrix_apply, he, map_smul, Finsupp.smul_apply, Basis.repr_self_apply]
    simp
  have hd : (X - C c) ^ Module.finrank K W ∣ F.charpoly := by
    rw [← LinearMap.charpoly_toMatrix F b]
    change _ ∣ M.charpoly
    calc
      _ ∣ M.toBlocks₁₁.charpoly := by
        rw [h₁, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ∣ M.charpoly := by
        conv_rhs => rw [← Matrix.fromBlocks_toBlocks M, h₂, Matrix.charpoly_fromBlocks_zero₂₁]
        exact dvd_mul_right _ _
  simpa only [rootMultiplicity_X_sub_C_pow] using
    rootMultiplicity_le_rootMultiplicity_of_dvd F.charpoly_monic.ne_zero hd c

private theorem diagonal_ker_finrank {K V : Type} [Field K] [DecidableEq K] [AddCommGroup V]
    [Module K V] {n : ℕ} (b : Basis (Fin n) K V) (μ : Fin n → K)
    (F : V →ₗ[K] V) (c : K) (h : ∀ i, F (b i) = μ i • b i) :
    Module.finrank K (LinearMap.ker (F - c • LinearMap.id)) =
      (Finset.univ.filter fun i => μ i = c).card := by
    classical
    let W := LinearMap.ker (F - c • LinearMap.id)
    let s := Finset.univ.filter fun i => μ i = c
    change Module.finrank K W = s.card
    have coord (x : V) (i : Fin n) :
        b.equivFun (F x) i = μ i * b.equivFun x i := by
      let B : V →ₗ[K] K := (LinearMap.proj i).comp b.equivFun.toLinearMap
      have he : B.comp F = μ i • B := by
        apply b.ext
        intro j
        change b.equivFun (F (b j)) i = μ i * b.equivFun (b j) i
        rw [h, map_smul]
        change μ j * b.equivFun (b j) i = μ i * b.equivFun (b j) i
        by_cases e : j = i
        · subst j
          rfl
        · simp [e]
      exact DFunLike.congr_fun he x
    let L : W →ₗ[K] (s → K) :=
      { toFun := fun x i => b.equivFun x i
        map_add' := by intro x y; ext i; simp
        map_smul' := by intro a x; ext i; simp }
    have hL : Function.Bijective L := by
      constructor
      · apply (LinearMap.ker_eq_bot).mp
        apply bot_unique
        intro x hx
        rw [Submodule.mem_bot]
        apply Subtype.ext
        apply b.equivFun.injective
        ext i
        rw [Submodule.coe_zero, map_zero, Pi.zero_apply]
        by_cases hi : μ i = c
        · exact congrFun (LinearMap.mem_ker.mp hx) ⟨i, by simp [s, hi]⟩
        · have hw : F x = c • (x : V) :=
            sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)
          have hc := coord x i
          rw [hw, map_smul] at hc
          change c * b.equivFun x i = μ i * b.equivFun x i at hc
          exact (mul_eq_zero.mp (by rw [sub_mul, hc, sub_self] :
            (c - μ i) * b.equivFun x i = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hi))
      · intro r
        let v : Fin n → K := fun i => if hi : i ∈ s then r ⟨i, hi⟩ else 0
        let x := b.equivFun.symm v
        have hx : b.equivFun x = v := b.equivFun.apply_symm_apply v
        have hw : x ∈ W := by
          apply LinearMap.mem_ker.mpr
          apply sub_eq_zero.mpr
          change F x = c • x
          apply b.equivFun.injective
          ext i
          rw [coord, map_smul, hx]
          change μ i * v i = c * v i
          by_cases hi : i ∈ s
          · rw [(Finset.mem_filter.mp hi).2]
          · simp [v, hi]
        refine ⟨⟨x, hw⟩, ?_⟩
        ext i
        change b.equivFun x i = r i
        rw [hx]
        exact dif_pos i.property
    simpa [Module.finrank_pi] using (LinearEquiv.ofBijective L hL).finrank_eq

theorem OMA.solution : type_of% @OMA.S_mo_262202.main := by
  classical
  constructor
  · intro K V _ _ _ _ F c
    exact geometric_le_algebraic F c
  · intro K V _ _ _ _ n b μ F c h
    have hp := diagonal_charpoly b μ F h
    refine ⟨hp, ?_⟩
    rw [hp, multiplicity_product]
    exact diagonal_ker_finrank b μ F c h
