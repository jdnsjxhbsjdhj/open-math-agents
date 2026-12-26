import OMAStatements.S_mo_323231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323231.main := by
  intro K A B C _ _ _ _ _ _ _ _ _ _ i p FA FB FC hi hp hexact hFi hFp
  classical
  have hdim_rng : Module.finrank K (LinearMap.range i) = Module.finrank K A :=
    LinearMap.finrank_range_of_inj hi
  have hdim_B : Module.finrank K B = Module.finrank K A + Module.finrank K C := by
    have hrk := LinearMap.finrank_range_add_finrank_ker p
    rw [LinearMap.range_eq_top.mpr hp, finrank_top, ← hexact, hdim_rng, add_comm] at hrk
    exact hrk.symm
  -- Choose a K-linear section s : C →ₗ[K] B of p
  let bC := Module.finBasis K C
  let s : C →ₗ[K] B := bC.constr K fun k ↦ (hp (bC k)).choose
  have hps : ∀ c : C, p (s c) = c := by
    have heq : p.comp s = LinearMap.id := bC.ext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
      exact (hp (bC k)).choose_spec
    exact fun c ↦ congrArg (fun f : C →ₗ[K] C ↦ f c) heq
  -- Build equivalence e : A × C ≃ₗ[K] B
  have hsub : ∀ b : B, b - s (p b) ∈ LinearMap.range i := fun b ↦ by
    rw [hexact]; change p (b - s (p b)) = 0; rw [map_sub, hps, sub_self]
  let eA : A ≃ₗ[K] LinearMap.range i := LinearEquiv.ofInjective i hi
  let invB : B →ₗ[K] A × C :=
    { toFun := fun b ↦ (eA.symm ⟨b - s (p b), hsub b⟩, p b)
      map_add' := fun x y ↦ by
        apply Prod.ext
        · change eA.symm ⟨x + y - s (p (x + y)), _⟩ = eA.symm ⟨x - s (p x), _⟩ + eA.symm ⟨y - s (p y), _⟩
          rw [← map_add]; congr 1; apply Subtype.ext
          simp only [map_add, Submodule.coe_add]; abel
        · exact map_add p x y
      map_smul' := fun r x ↦ by
        apply Prod.ext
        · change eA.symm ⟨r • x - s (p (r • x)), _⟩ = r • eA.symm ⟨x - s (p x), _⟩
          rw [← map_smul]; congr 1; apply Subtype.ext
          simp only [map_smul, SetLike.val_smul, smul_sub]
        · exact map_smul p r x }
  let toB : A × C →ₗ[K] B :=
    { toFun := fun ac ↦ i ac.1 + s ac.2
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun r x ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply] }
  have hleft : ∀ ac : A × C, invB (toB ac) = ac := fun ⟨a, c⟩ ↦ by
    apply Prod.ext
    · apply hi
      have h1 : i (eA.symm ⟨toB (a, c) - s (p (toB (a, c))), hsub _⟩) =
          toB (a, c) - s (p (toB (a, c))) := congrArg Subtype.val (eA.apply_symm_apply _)
      have hp_to : p (toB (a, c)) = c := by
        change p (i a + s c) = c
        have hpi : p (i a) = 0 := by
          have : i a ∈ LinearMap.ker p := by rw [← hexact]; exact ⟨a, rfl⟩
          exact this
        rw [map_add, hpi, hps, zero_add]
      change i (eA.symm ⟨toB (a, c) - s (p (toB (a, c))), hsub _⟩) = i a
      rw [h1, hp_to]; change (i a + s c) - s c = i a; abel
    · change p (i a + s c) = c
      have hpi : p (i a) = 0 := by
        have : i a ∈ LinearMap.ker p := by rw [← hexact]; exact ⟨a, rfl⟩
        exact this
      rw [map_add, hpi, hps, zero_add]
  have hright : ∀ b : B, toB (invB b) = b := fun b ↦ by
    change i (eA.symm ⟨b - s (p b), hsub b⟩) + s (p b) = b
    have h1 : i (eA.symm ⟨b - s (p b), hsub b⟩) = b - s (p b) :=
      congrArg Subtype.val (eA.apply_symm_apply _)
    rw [h1, sub_add_cancel]
  let e : (A × C) ≃ₗ[K] B := LinearEquiv.ofLinearMap toB invB (LinearMap.ext hright) (LinearMap.ext hleft)
  -- Express e.symm ∘ FB ∘ e as a block upper-triangular matrix
  let bA := Module.finBasis K A
  let σ := Fin (Module.finrank K A) ⊕ Fin (Module.finrank K C)
  let bAC : Module.Basis σ K (A × C) := bA.prod bC
  let M : Matrix σ σ K := LinearMap.toMatrix bAC bAC (e.symm.conj FB)
  let MA : Matrix (Fin (Module.finrank K A)) (Fin (Module.finrank K A)) K := LinearMap.toMatrix bA bA FA
  let MC : Matrix (Fin (Module.finrank K C)) (Fin (Module.finrank K C)) K := LinearMap.toMatrix bC bC FC
  let MB : Matrix (Fin (Module.finrank K A)) (Fin (Module.finrank K C)) K :=
    fun r k ↦ bA.repr (invB (FB (s (bC k)))).1 r
  have hM_eq : M = Matrix.fromBlocks MA MB 0 MC := by
    have hFi_a : ∀ a : A, FB (i a) = i (FA a) := fun a ↦
      congrArg (fun f : A →ₗ[K] B ↦ f a) hFi
    have hFp_b : ∀ b : B, FC (p b) = p (FB b) := fun b ↦
      congrArg (fun f : B →ₗ[K] C ↦ f b) hFp
    have hto_inl : ∀ k1, e (bAC (Sum.inl k1)) = i (bA k1) := fun k1 ↦ by
      change toB (bAC (Sum.inl k1)) = i (bA k1)
      have hb : bAC (Sum.inl k1) = (bA k1, (0 : C)) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst bA bC k1) (Module.Basis.prod_apply_inl_snd bA bC k1)
      rw [hb]; change i (bA k1) + s 0 = i (bA k1); simp
    have hto_inr : ∀ k2, e (bAC (Sum.inr k2)) = s (bC k2) := fun k2 ↦ by
      change toB (bAC (Sum.inr k2)) = s (bC k2)
      have hb : bAC (Sum.inr k2) = ((0 : A), bC k2) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst bA bC k2) (Module.Basis.prod_apply_inr_snd bA bC k2)
      rw [hb]; change i 0 + s (bC k2) = s (bC k2); simp
    have hconj_eq : ∀ x, (e.symm.conj FB) x = invB (FB (e x)) := fun _ ↦ rfl
    ext r k
    cases r with
    | inl r1 =>
      cases k with
      | inl k1 =>
        simp only [M, MA, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, hconj_eq, hto_inl, hFi_a]
        have hinv_i : invB (i (FA (bA k1))) = (FA (bA k1), 0) := by
          have h := hleft (FA (bA k1), 0)
          rwa [show toB (FA (bA k1), 0) = i (FA (bA k1)) by change i _ + s 0 = i _; simp] at h
        rw [hinv_i]; exact Module.Basis.prod_repr_inl bA bC (FA (bA k1), 0) r1
      | inr k2 =>
        simp only [M, MB, LinearMap.toMatrix_apply, hconj_eq, hto_inr]
        exact Module.Basis.prod_repr_inl bA bC (invB (FB (s (bC k2)))) r1
    | inr r2 =>
      cases k with
      | inl k1 =>
        simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply, hconj_eq, hto_inl, hFi_a]
        have hinv_i : invB (i (FA (bA k1))) = (FA (bA k1), 0) := by
          have h := hleft (FA (bA k1), 0)
          rwa [show toB (FA (bA k1), 0) = i (FA (bA k1)) by change i _ + s 0 = i _; simp] at h
        rw [hinv_i]
        rw [show bAC.repr (FA (bA k1), (0 : C)) (Sum.inr r2) = bC.repr (0 : C) r2 from
          Module.Basis.prod_repr_inr bA bC (FA (bA k1), 0) r2]
        simp
      | inr k2 =>
        simp only [M, MC, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, hconj_eq, hto_inr]
        have hps2 : (invB (FB (s (bC k2)))).2 = FC (bC k2) := by
          change p (FB (s (bC k2))) = FC (bC k2)
          rw [← hFp_b, hps]
        rw [show bAC.repr (invB (FB (s (bC k2)))) (Sum.inr r2) =
          bC.repr (invB (FB (s (bC k2)))).2 r2 from
          Module.Basis.prod_repr_inr bA bC (invB (FB (s (bC k2)))) r2, hps2]
  have htr : LinearMap.trace K B FB = LinearMap.trace K A FA + LinearMap.trace K C FC := by
    rw [← LinearMap.trace_conj' FB e.symm, LinearMap.trace_eq_matrix_trace K bAC,
      LinearMap.trace_eq_matrix_trace K bA, LinearMap.trace_eq_matrix_trace K bC]
    change M.trace = MA.trace + MC.trace
    rw [hM_eq]
    simp only [Matrix.trace, Matrix.diag]
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  have hdet : LinearMap.det FB = LinearMap.det FA * LinearMap.det FC := by
    rw [← LinearMap.det_conj FB e.symm, ← LinearMap.det_toMatrix bAC,
      ← LinearMap.det_toMatrix bA, ← LinearMap.det_toMatrix bC]
    change M.det = MA.det * MC.det
    rw [hM_eq, Matrix.det_fromBlocks_zero₂₁]
  exact ⟨hdim_B, htr, hdet⟩
