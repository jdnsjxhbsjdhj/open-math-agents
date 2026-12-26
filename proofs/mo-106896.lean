import OMAStatements.S_mo_106896

open OMA.S_mo_106896
open scoped TensorProduct

namespace OMA_mo_106896_helpers

lemma evalAtOne_bijective {G M Y : Type*} [Group G] [MulAction G Y] :
    Function.Bijective (evalAtOne (G := G) (M := M) (Y := Y)) := by
  constructor
  · intro E₁ E₂ hEq
    cases E₁ with
    | mk f₁ hf₁ =>
      cases E₂ with
      | mk f₂ hf₂ =>
        congr 1
        funext ⟨m, g⟩
        have h1 : f₁ (m, g) = g • f₁ (m, 1) := by
          simpa using hf₁ g 1 m
        have h2 : f₂ (m, g) = g • f₂ (m, 1) := by
          simpa using hf₂ g 1 m
        have hm : f₁ (m, 1) = f₂ (m, 1) := congrFun hEq m
        rw [h1, h2, hm]
  · intro ψ
    refine ⟨⟨fun p => p.2 • ψ p.1, ?_⟩, ?_⟩
    · intro g h m
      exact mul_smul g h (ψ m)
    · funext m
      change (1 : G) • ψ m = ψ m
      exact one_smul G (ψ m)

lemma evalAtOne_pullback {G M X Y : Type*} [Group G] [MulAction G Y]
    (f : M → X) (α : M → G) (E : EquivBundleMap G X Y) (m : M) :
    evalAtOne (pullbackEquivMap f α E) m = α m • evalAtOne E (f m) := by
  change E.toFun (f m, 1 * α m) = α m • E.toFun (f m, 1)
  rw [one_mul]
  simpa using E.map_smul' (α m) 1 (f m)

lemma holS1_gauge_inv {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (ρ : V →ₗ[k] V) :
    holS1 k W (e.toLinearMap.comp (ρ.comp e.symm.toLinearMap)) = holS1 k V ρ := by
  unfold holS1
  simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using LinearMap.trace_conj' ρ e

lemma holS1_dual {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : V →ₗ[k] V) :
    holS1 k (Module.Dual k V) ρ.dualMap = holS1 k V ρ := by
  unfold holS1
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace k b.dualBasis,
      LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hdual_repr : ∀ (φ : Module.Dual k V), b.dualBasis.repr φ i = φ (b i) := by
    intro φ
    simp
  rw [hdual_repr]
  change (b.dualBasis i) (ρ (b i)) = (b.repr (ρ (b i))) i
  rw [Module.Basis.dualBasis_apply]

lemma holS1_orthogonal_inv {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (B : V →ₗ[k] Module.Dual k V) (hB : Function.Bijective B)
    (ρ : V ≃ₗ[k] V) (hpres : ∀ u v : V, B (ρ u) (ρ v) = B u v) :
    holS1 k V ρ.symm.toLinearMap = holS1 k V ρ.toLinearMap := by
  let Φ : V ≃ₗ[k] Module.Dual k V := LinearEquiv.ofBijective B hB
  have hintertwine : ρ.symm.toLinearMap.dualMap =
      Φ.toLinearMap.comp (ρ.toLinearMap.comp Φ.symm.toLinearMap) := by
    ext φ v
    change φ (ρ.symm v) = B (ρ (Φ.symm φ)) v
    have h1 : B (ρ (Φ.symm φ)) (ρ (ρ.symm v)) = B (Φ.symm φ) (ρ.symm v) :=
      hpres (Φ.symm φ) (ρ.symm v)
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : B (Φ.symm φ) = φ := Φ.apply_symm_apply φ
    rw [h2] at h1
    exact h1.symm
  calc holS1 k V ρ.symm.toLinearMap
      = holS1 k (Module.Dual k V) ρ.symm.toLinearMap.dualMap := (holS1_dual ρ.symm.toLinearMap).symm
    _ = holS1 k (Module.Dual k V) (Φ.toLinearMap.comp (ρ.toLinearMap.comp Φ.symm.toLinearMap)) := by
        rw [hintertwine]
    _ = holS1 k V ρ.toLinearMap := holS1_gauge_inv Φ ρ.toLinearMap

lemma holS1_monoidal {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] [FiniteDimensional k W]
    (ρV : V →ₗ[k] V) (ρW : W →ₗ[k] W) :
    holS1 k (V ⊗[k] W) (TensorProduct.map ρV ρW) = holS1 k V ρV * holS1 k W ρW ∧
    holS1 k (V × W) (ρV.prodMap ρW) = holS1 k V ρV + holS1 k W ρW ∧
    holS1 k V LinearMap.id = (Module.finrank k V : k) := by
  let bV := Module.finBasis k V
  let bW := Module.finBasis k W
  refine ⟨?_, ?_, ?_⟩
  · unfold holS1
    rw [LinearMap.trace_eq_matrix_trace k (bV.tensorProduct bW),
        LinearMap.trace_eq_matrix_trace k bV,
        LinearMap.trace_eq_matrix_trace k bW]
    simp only [Matrix.trace, Matrix.diag]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  · unfold holS1
    rw [LinearMap.trace_eq_matrix_trace k (bV.prod bW),
        LinearMap.trace_eq_matrix_trace k bV,
        LinearMap.trace_eq_matrix_trace k bW]
    simp only [Matrix.trace, Matrix.diag]
    rw [Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hvec : (ρV.prodMap ρW) ((bV.prod bW) (Sum.inl i)) =
          ∑ m, (bV.repr (ρV (bV i)) m) • (bV.prod bW) (Sum.inl m) := by
        apply Prod.ext
        · simp [Module.Basis.prod_apply, Prod.fst_sum, bV.sum_repr]
        · simp [Module.Basis.prod_apply, Prod.snd_sum]
      rw [hvec, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i]
      · simp [Module.Basis.repr_self]
      · intro m _ hmi
        simp [Module.Basis.repr_self, hmi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · apply Finset.sum_congr rfl
      intro j _
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hvec : (ρV.prodMap ρW) ((bV.prod bW) (Sum.inr j)) =
          ∑ m, (bW.repr (ρW (bW j)) m) • (bV.prod bW) (Sum.inr m) := by
        apply Prod.ext
        · simp [Module.Basis.prod_apply, Prod.fst_sum]
        · simp [Module.Basis.prod_apply, Prod.snd_sum, bW.sum_repr]
      rw [hvec, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single j]
      · simp [Module.Basis.repr_self]
      · intro m _ hmj
        simp [Module.Basis.repr_self, hmj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  · unfold holS1
    rw [LinearMap.trace_eq_matrix_trace k bV]
    simp [Matrix.trace, Matrix.diag]

end OMA_mo_106896_helpers

theorem OMA.solution : type_of% @OMA.S_mo_106896.main :=
  ⟨fun {_G _M _Y} _ _ => OMA_mo_106896_helpers.evalAtOne_bijective,
   fun f α E m => OMA_mo_106896_helpers.evalAtOne_pullback f α E m,
   fun e ρ => OMA_mo_106896_helpers.holS1_gauge_inv e ρ,
   fun ρ => OMA_mo_106896_helpers.holS1_dual ρ,
   fun B hB ρ hpres => OMA_mo_106896_helpers.holS1_orthogonal_inv B hB ρ hpres,
   fun ρV ρW => OMA_mo_106896_helpers.holS1_monoidal ρV ρW⟩
