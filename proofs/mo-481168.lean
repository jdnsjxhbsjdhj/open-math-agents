import OMAStatements.S_mo_481168

/-!
Source: https://mathoverflow.net/questions/481168
Credit: @Kay0k1

Constructs the canonical R-linear isomorphism M tensor_R (R / I) ~= M / (I * M)
and its functorial transfer along an equivalence M1 ~= M2.
-/

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_481168.main := by
  intro R M₁ M₂ C _ _ _ _ _ _ _ I
  let N : Submodule R M₁ := I • (⊤ : Submodule R M₁)
  let qI : R →ₗ[R] (R ⧸ I) := Submodule.mkQ I
  let qN : M₁ →ₗ[R] (M₁ ⧸ N) := Submodule.mkQ N
  -- Forward map M₁ ⊗[R] (R ⧸ I) →ₗ[R] M₁ ⧸ N
  let liftR (m : M₁) : (R ⧸ I) →ₗ[R] (M₁ ⧸ N) :=
    Submodule.liftQ I
      { toFun := fun r => qN (r • m)
        map_add' := fun r₁ r₂ => by simp [add_smul, map_add]
        map_smul' := fun a r => by simp [mul_smul, map_smul] }
      (fun r hr => by
        rw [LinearMap.mem_ker]
        change qN (r • m) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul hr Submodule.mem_top)
  let fwd_bilin : M₁ →ₗ[R] (R ⧸ I) →ₗ[R] (M₁ ⧸ N) :=
    { toFun := liftR
      map_add' := fun m₁ m₂ => by
        apply LinearMap.ext
        intro x
        obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I x
        change qN (r • (m₁ + m₂)) = qN (r • m₁) + qN (r • m₂)
        rw [smul_add, map_add]
      map_smul' := fun a m => by
        apply LinearMap.ext
        intro x
        obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I x
        change qN (r • (a • m)) = a • qN (r • m)
        rw [smul_comm, map_smul] }
  let fwd : (M₁ ⊗[R] (R ⧸ I)) →ₗ[R] (M₁ ⧸ N) := TensorProduct.lift fwd_bilin
  -- Inverse map M₁ ⧸ N →ₗ[R] M₁ ⊗[R] (R ⧸ I)
  let inv_raw : M₁ →ₗ[R] (M₁ ⊗[R] (R ⧸ I)) :=
    { toFun := fun m => m ⊗ₜ[R] qI 1
      map_add' := fun m₁ m₂ => by simp [add_tmul]
      map_smul' := fun r m => by simp [smul_tmul'] }
  have inv_kill : N ≤ LinearMap.ker inv_raw := by
    rw [show N = I • (⊤ : Submodule R M₁) from rfl, Submodule.smul_le]
    intro r hr m _
    rw [LinearMap.mem_ker]
    change (r • m) ⊗ₜ[R] qI 1 = 0
    rw [smul_tmul, ← map_smul]
    have hzero : qI (r • (1 : R)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      simpa using hr
    rw [hzero, tmul_zero]
  let inv : (M₁ ⧸ N) →ₗ[R] (M₁ ⊗[R] (R ⧸ I)) := Submodule.liftQ N inv_raw inv_kill
  constructor
  · refine ⟨LinearEquiv.ofLinearMap fwd inv ?_ ?_⟩
    · apply Submodule.linearMap_qext N
      ext m
      change fwd (m ⊗ₜ[R] qI 1) = qN m
      change qN ((1 : R) • m) = qN m
      simp
    · apply TensorProduct.ext'
      intro m x
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I x
      change inv (fwd (m ⊗ₜ[R] qI r)) = m ⊗ₜ[R] qI r
      change (r • m) ⊗ₜ[R] qI 1 = m ⊗ₜ[R] qI r
      rw [smul_tmul, ← map_smul]
      simp
  · rintro ⟨e₁⟩ ⟨e₂⟩
    exact ⟨(TensorProduct.congr e₁ (LinearEquiv.refl R (R ⧸ I))).trans e₂⟩
