import OMAStatements.S_mo_300233

open OMA.S_mo_300233 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300233.main) := by
  intro h
  let P := Equiv.Perm (Fin 2)
  let w : P := Equiv.swap 0 1
  have hw : w ≠ 1 := by decide +kernel
  have hww : w * w = 1 := Equiv.swap_mul_self _ _
  have hc : Fintype.card P = 2 := by
    simp [P, Fintype.card_perm]
  classical
  have hall (g : P) : g = 1 ∨ g = w := by
    have hu : ({1, w} : Finset P) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [hc, hw, Ne.symm hw]
    have hg : g ∈ ({1, w} : Finset P) := hu ▸ Finset.mem_univ g
    simpa using hg
  let x : MonoidAlgebra ℂ P := MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single w (3 / 2)
  have hx : x ^ 2 = MonoidAlgebra.single 1 ((2 : ℕ) : ℂ) + x := by
    simp only [x, pow_two, add_mul, mul_add, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, hww]
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    rcases hall g with rfl | rfl <;>
      norm_num [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, hw, Ne.symm hw]
  letI : CommMonoid P :=
    { (inferInstance : Monoid P) with
      mul_comm := fun a b => by
        rcases hall a with ha | ha <;> rcases hall b with hb | hb <;> simp [ha, hb] }
  let A := MonoidAlgebra ℂ P
  let f : ℂ[X] := X ^ 2 - C (((2 : ℕ) : ℂ) - 1) * X - C ((2 : ℕ) : ℂ)
  have hcast : ((2 : ℕ) : ℂ) - 1 = 1 := by norm_num
  have he : f.eval₂ (Algebra.ofId ℂ A) x = 0 := by
    rw [show f = X ^ 2 - C (1 : ℂ) * X - C ((2 : ℕ) : ℂ) by simp only [f, hcast]]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_mul_X, eval₂_C, eval₂_X,
      Algebra.ofId_apply, map_one, one_mul]
    change x ^ 2 - x - MonoidAlgebra.single 1 ((2 : ℕ) : ℂ) = 0
    rw [sub_eq_zero, sub_eq_iff_eq_add]
    exact hx
  let F : AdjoinRoot f →ₐ[ℂ] A := AdjoinRoot.liftAlgHom f (Algebra.ofId ℂ A) x he
  have hF : F (AdjoinRoot.root f) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hs : Function.Surjective F := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      rcases hall g with rfl | rfl
      · refine ⟨1, ?_⟩
        change F 1 = 1
        exact map_one F
      · refine ⟨(2 / 3 : ℂ) • (AdjoinRoot.root f - algebraMap ℂ (AdjoinRoot f) (1 / 2)), ?_⟩
        rw [map_smul, map_sub, hF, AlgHom.commutes]
        change (2 / 3 : ℂ) • (x - MonoidAlgebra.single 1 (1 / 2)) =
          MonoidAlgebra.single w 1
        rw [show x - MonoidAlgebra.single 1 (1 / 2) = MonoidAlgebra.single w (3 / 2) by
          dsimp [x]
          abel, MonoidAlgebra.smul_single']
        congr 1
        norm_num
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add F a b⟩
    | smul r y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨r • a, map_smul F r a⟩
  have hd : f.natDegree = 2 := by
    dsimp [f]
    rw [natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_C_mul_X _ (by norm_num)]
    decide
  have hf : f ≠ 0 := by
    intro hz
    simp [hz] at hd
  letI : FiniteDimensional ℂ (AdjoinRoot f) :=
    (AdjoinRoot.powerBasisAux hf).finiteDimensional_of_finite
  letI : FiniteDimensional ℂ A :=
    (MonoidAlgebra.basis P ℂ).finiteDimensional_of_finite
  have hdim : Module.finrank ℂ (AdjoinRoot f) = Module.finrank ℂ A := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hf),
      Module.finrank_eq_card_basis (MonoidAlgebra.basis P ℂ), Fintype.card_fin, hd, hc]
  have hi : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := F.toLinearMap)).mpr hs
  exact (h 2 Nat.prime_two).false (AlgEquiv.ofBijective F ⟨hi, hs⟩)
