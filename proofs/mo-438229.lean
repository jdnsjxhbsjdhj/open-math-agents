import OMAStatements.S_mo_438229

theorem mo438229_flag : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : Module.End ℂ V),
    Module.finrank ℂ V = n → ∃ b : Module.Basis (Fin n) ℂ V, ∀ i j, j < i → b.repr (f (b j)) i = 0 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ f h
    exact ⟨Module.finBasisOfFinrankEq ℂ V h, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ f h
    have : Nontrivial (Module.Dual ℂ V) := by
      apply Module.nontrivial_of_finrank_pos (R := ℂ)
      rw [Subspace.dual_finrank_eq, h]; omega
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Module.Dual.transpose (R := ℂ) f)
    obtain ⟨φ, hφ⟩ := hc.exists_hasEigenvector
    have hφf : ∀ v, φ (f v) = c * φ v := fun v => by
      have := LinearMap.congr_fun hφ.apply_eq_smul v
      simpa [Module.Dual.transpose_apply] using this
    let W := LinearMap.ker φ
    have inv : ∀ w ∈ W, f w ∈ W := fun w hw => by
      have hw' : φ w = 0 := hw
      change φ (f w) = 0
      rw [hφf, hw', mul_zero]
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hφ.2 (LinearMap.ext hcon)
    have hW : Module.finrank ℂ W = n := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := φ) hφ.2
      change Module.finrank ℂ (LinearMap.ker φ) = n
      omega
    obtain ⟨b, hb⟩ := ih W (f.restrict inv) hW
    have li : ∀ (a : ℂ), ∀ x ∈ W, a • y + x = 0 → a = 0 := by
      intro a x hx e
      have := congrArg φ e
      have hx' : φ x = 0 := hx
      simp [hx', hy] at this
      exact this
    have sp : ∀ z : V, ∃ a : ℂ, z + a • y ∈ W := by
      intro z
      refine ⟨-(φ z / φ y), ?_⟩
      change φ (z + -(φ z / φ y) • y) = 0
      simp [hy]
    let B := Module.Basis.mkFinSnoc b y li sp
    have hB : (B : Fin (n+1) → V) = Fin.snoc (fun i => (b i : V)) y := Module.Basis.coe_mkFinSnoc _ _ _ _
    refine ⟨B, fun i j hij => ?_⟩
    have hj : j.val < n := by have : j.val < i.val := hij; omega
    obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j.val, hj⟩, rfl⟩
    have e : f (B j'.castSucc) = ∑ k : Fin n, b.repr (f.restrict inv (b j')) k • B k.castSucc := by
      have := congrArg (fun w : W => (w : V)) (b.sum_repr (f.restrict inv (b j')))
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      simp only [hB, Fin.snoc_castSucc, Function.comp_apply]
      exact this.symm
    rw [e, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, B.repr_self, Finsupp.smul_apply]
    by_cases hk : k.castSucc = i
    · subst hk
      have : j' < k := by simpa using hij
      rw [hb k j' this, zero_smul]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk), smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_438229.main := by
  intro n M _ _ f hf hinv A B hAB
  have upper : ∀ T : Matrix (Fin n) (Fin n) ℂ, T.BlockTriangular id → f T = f (Matrix.diagonal T.diag) := by
    intro T hT
    let D : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t => Matrix.of fun i j => T i j * t ^ (j.val - i.val)
    have hD : Continuous fun t => f (D t) := by
      refine hf.comp (continuous_matrix fun i j => ?_)
      exact continuous_const.mul (continuous_pow _)
    have h0 : D 0 = Matrix.diagonal T.diag := by
      ext i j
      rcases lt_trichotomy i j with h | h | h
      · have : j.val - i.val ≠ 0 := by
          have : i.val < j.val := h
          omega
        simp [D, Matrix.diagonal_apply_ne _ h.ne, zero_pow this]
      · subst h
        simp [D]
      · simp [D, Matrix.diagonal_apply_ne _ h.ne', show T i j = 0 from hT h]
    have hconj : ∀ t : ℂ, t ≠ 0 → f (D t) = f T := by
      intro t ht
      let g : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
        ⟨Matrix.diagonal fun i => (t ^ i.val)⁻¹, Matrix.diagonal fun i => t ^ i.val,
          by simp [Matrix.diagonal_mul_diagonal, ht], by simp [Matrix.diagonal_mul_diagonal, ht]⟩
      have : D t = g.val * T * g⁻¹.val := by
        ext i j
        change T i j * t ^ (j.val - i.val) =
          (Matrix.diagonal (fun i : Fin n => (t ^ i.val)⁻¹) * T * Matrix.diagonal (fun i : Fin n => t ^ i.val)) i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        rcases le_or_gt i j with h | h
        · rw [pow_sub₀ t ht (show i.val ≤ j.val from h)]; ring
        · rw [show T i j = 0 from hT h]; ring
      rw [this, hinv]
    have : (fun t => f (D t)) = fun _ => f T :=
      Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hD continuous_const fun t ht => hconj t ht
    rw [← h0]
    exact (congrFun this 0).symm
  have tri : ∀ C : Matrix (Fin n) (Fin n) ℂ, ∃ d : Fin n → ℂ, f C = f (Matrix.diagonal d) ∧
      C.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
    intro C
    obtain ⟨b, hb⟩ := mo438229_flag n (Fin n → ℂ) (Matrix.toLin' C) (by simp)
    let e := Pi.basisFun ℂ (Fin n)
    let T : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b (Matrix.toLin' C)
    have hT : T.BlockTriangular id := fun i j h => by
      simpa only [T, LinearMap.toMatrix_apply] using hb i j h
    let g : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      ⟨e.toMatrix b, b.toMatrix e, Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    have hC' : C = g.val * T * g⁻¹.val := by
      change C = e.toMatrix b * LinearMap.toMatrix b b (Matrix.toLin' C) * b.toMatrix e
      rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
      simp [e, LinearMap.toMatrix_eq_toMatrix']
    refine ⟨T.diag, ?_, ?_⟩
    · rw [← upper T hT, ← hinv g T, ← hC']
    · conv_lhs => rw [hC']
      rw [show g⁻¹.val = (g.val)⁻¹ from Matrix.coe_units_inv g, Matrix.charpoly_units_conj,
        Matrix.charpoly_of_upperTriangular _ hT]
      rfl
  obtain ⟨a, fa, ca⟩ := tri A
  obtain ⟨b, fb, cb⟩ := tri B
  have hm : (Finset.univ.val.map a) = (Finset.univ.val.map b) := by
    have r : ∀ d : Fin n → ℂ, (∏ i, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
      intro d
      rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d), Multiset.map_map]
      rfl
    rw [← r a, ← r b, ← ca, ← cb, hAB]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ := by
    have p : (List.ofFn a).Perm (List.ofFn b) := by
      rw [← Multiset.coe_eq_coe]
      simpa [Fin.univ_val_map] using hm
    have count : ∀ z, Fintype.card {i // b i = z} = Fintype.card {i // a i = z} := by
      intro z
      have c : ∀ d : Fin n → ℂ, Fintype.card {i // d i = z} = (Finset.univ.val.map d).count z := by
        intro d
        rw [Fintype.card_subtype, Multiset.count_map]
        simp only [eq_comm]
        rfl
      rw [c a, c b, hm]
    refine ⟨Equiv.ofFiberEquiv (f := b) (g := a) fun z => Fintype.equivOfCardEq (count z), ?_⟩
    funext i
    exact (Equiv.ofFiberEquiv_map _ i).symm
  have perm : f (Matrix.diagonal b) = f (Matrix.diagonal a) := by
    let g : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      ⟨σ.permMatrix ℂ, σ⁻¹.permMatrix ℂ, by rw [← Matrix.permMatrix_mul]; simp, by rw [← Matrix.permMatrix_mul]; simp⟩
    have : Matrix.diagonal b = g.val * Matrix.diagonal a * g⁻¹.val := by
      change Matrix.diagonal b = σ.permMatrix ℂ * Matrix.diagonal a * σ⁻¹.permMatrix ℂ
      ext i j
      rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, hσ]
      simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]
    rw [this, hinv]
  rw [fa, fb, perm]
