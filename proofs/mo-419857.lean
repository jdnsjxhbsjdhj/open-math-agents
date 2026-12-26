import OMAStatements.S_mo_419857

namespace OMA.P_mo_419857

open OMA.S_mo_419857 TensorProduct Module

section Frob

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma dual_nondeg (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e') : Nondeg ε := by
  intro a ha
  have h1 : ∀ j, e.repr a j = 0 := by
    intro j
    have h2 := ha (e' j)
    rw [← e.sum_repr a, Finset.sum_mul, map_sum] at h2
    simpa [h _ j] using h2
  rw [← e.sum_repr a]
  exact Finset.sum_eq_zero fun i _ => by rw [h1, zero_smul]

lemma nondeg_dual [FiniteDimensional k A] (ε : A →ₗ[k] k) (h : Nondeg ε) :
    ∃ (n : ℕ) (e : Basis (Fin n) k A) (e' : Fin n → A), IsDual ε e e' := by
  let L : A →ₗ[k] Dual k A := (LinearMap.mul k A).compr₂ ε
  have hL : ∀ a b, L a b = ε (a * b) := fun a b => rfl
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun a ha => h a fun b => ?_
    rw [← hL, ha]
    rfl
  let E := LinearEquiv.ofInjectiveOfFinrankEq L hi (Subspace.dual_finrank_eq (K := k) (V := A)).symm
  have hE : ∀ a, E a = L a := fun a => rfl
  let e := finBasis k A
  refine ⟨_, e, fun j => E.symm (e.coord j), fun i j => ?_⟩
  rw [mul_comm, ← hL, ← hE, E.apply_symm_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

lemma repr_eq (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e') (a : A) (j : Fin n) :
    e.repr a j = ε (a * e' j) := by
  conv_rhs => rw [← e.sum_repr a, Finset.sum_mul, map_sum]
  simp [h _ j]

lemma trace_eq (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e') (a : A) :
    ε (a * handle e e') = Algebra.trace k A a := by
  rw [Algebra.trace_eq_matrix_trace e, Matrix.trace, handle, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, repr_eq ε e e' h, mul_assoc]

lemma mul_comul {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (a : A) :
    LinearMap.mul' k A (comul e e' a) = a * handle e e' := by
  rw [comul, map_sum, handle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.mul'_apply, mul_assoc]

lemma special_iff {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) : Special e e' ↔ handle e e' = 1 := by
  constructor
  · intro h
    have := h 1
    rwa [mul_comul, one_mul] at this
  · intro h a
    rw [mul_comul, h, mul_one]

lemma trace_pi {n : ℕ} (x : Fin n → k) : Algebra.trace k (Fin n → k) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun k (Fin n)), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp

lemma trace_iso {n : ℕ} (φ : A ≃ₐ[k] (Fin n → k)) (a : A) : Algebra.trace k A a = ∑ i, φ a i := by
  rw [← trace_pi, Algebra.trace_eq_of_algEquiv φ]

lemma split [IsAlgClosed k] [FiniteDimensional k A] [IsReduced A] {n : ℕ} (hn : finrank k A = n) :
    Nonempty (A ≃ₐ[k] (Fin n → k)) := by
  haveI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  haveI : Finite (MaximalSpectrum A) := inferInstance
  let e1 : A ≃ₐ[k] (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) := (IsArtinianRing.equivPi A).restrictScalars k
  have e2 : ∀ I : MaximalSpectrum A, Nonempty ((A ⧸ I.asIdeal) ≃ₐ[k] k) := by
    intro I
    haveI := I.isMaximal
    haveI : IsDomain (A ⧸ I.asIdeal) := inferInstance
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ I.asIdeal)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm⟩
  let e3 : A ≃ₐ[k] (MaximalSpectrum A → k) := e1.trans (AlgEquiv.piCongrRight fun I => (e2 I).some)
  haveI := Fintype.ofFinite (MaximalSpectrum A)
  have h1 : Fintype.card (MaximalSpectrum A) = n := by
    rw [← hn, e3.toLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card]
  let e4 : MaximalSpectrum A ≃ Fin n := Fintype.equivFinOfCardEq h1
  exact ⟨e3.trans (AlgEquiv.piCongrLeft' k (fun _ => k) e4)⟩

lemma special_reduced (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e')
    (hs : Special e e') : IsReduced A := by
  haveI : FiniteDimensional k A := e.finiteDimensional_of_finite
  refine ⟨fun x hx => dual_nondeg ε e e' h x fun b => ?_⟩
  have h1 := trace_eq ε e e' h (x * b)
  rw [(special_iff e e').1 hs, mul_one] at h1
  rw [h1]
  exact (Algebra.isNilpotent_trace_of_isNilpotent ((Commute.all x b).isNilpotent_mul_right hx)).eq_zero

lemma special_split [IsAlgClosed k] (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e') :
    Special e e' ↔ ∃ φ : A ≃ₐ[k] (Fin n → k), ∀ a, ε a = ∑ i, φ a i := by
  haveI : FiniteDimensional k A := e.finiteDimensional_of_finite
  constructor
  · intro hs
    haveI := special_reduced ε e e' h hs
    obtain ⟨φ⟩ := split (k := k) (A := A) (n := n) (by rw [finrank_eq_card_basis e, Fintype.card_fin])
    refine ⟨φ, fun a => ?_⟩
    rw [← trace_iso, ← trace_eq ε e e' h, (special_iff e e').1 hs, mul_one]
  · rintro ⟨φ, hφ⟩
    rw [special_iff]
    refine sub_eq_zero.1 (dual_nondeg ε e e' h _ fun b => ?_)
    rw [sub_mul, map_sub, one_mul, mul_comm, trace_eq ε e e' h, trace_iso φ, hφ, sub_self]

lemma torus (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e') :
    ε (handle e e') = n := by
  have h1 := trace_eq ε e e' h 1
  rw [one_mul] at h1
  rw [h1, ← map_one (algebraMap k A), Algebra.trace_algebraMap_of_basis e]
  simp

lemma special_Z (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (h : IsDual ε e e')
    (hs : Special e e') (g : ℕ) : Z ε e e' g = n := by
  have h1 := (special_iff e e').1 hs
  rw [Z, h1, one_pow, ← h1]
  exact torus ε e e' h

lemma reduced_Z [IsAlgClosed k] [IsReduced A] (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A)
    (h : IsDual ε e e') : ∃ (φ : A ≃ₐ[k] (Fin n → k)) (θ : Fin n → k), (∀ i, θ i ≠ 0) ∧ (∀ a, ε a = ∑ i, θ i * φ a i) ∧
          ∀ g, Z ε e e' g = ∑ i, θ i * (θ i)⁻¹ ^ g := by
  haveI : FiniteDimensional k A := e.finiteDimensional_of_finite
  obtain ⟨φ⟩ := split (k := k) (A := A) (n := n) (by rw [finrank_eq_card_basis e, Fintype.card_fin])
  let θ : Fin n → k := fun i => ε (φ.symm (Pi.single i 1))
  have hε : ∀ a, ε a = ∑ i, θ i * φ a i := by
    intro a
    have h1 : a = ∑ i, φ a i • φ.symm (Pi.single i 1) := by
      apply φ.injective
      rw [map_sum]
      simp only [map_smul, AlgEquiv.apply_symm_apply]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hh : ∀ i, θ i * φ (handle e e') i = 1 := by
    intro i
    have h1 := trace_eq ε e e' h (φ.symm (Pi.single i 1))
    rw [trace_iso φ, hε, AlgEquiv.apply_symm_apply] at h1
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_apply] at h1
    simpa using h1
  have hθ : ∀ i, θ i ≠ 0 := fun i h0 => by
    have := hh i
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  refine ⟨φ, θ, hθ, hε, fun g => ?_⟩
  rw [Z, hε]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, Pi.pow_apply, eq_inv_of_mul_eq_one_right (hh i)]

lemma dual_numbers : (∃ ε : DualNumber k →ₗ[k] k, Nondeg ε) ∧ ¬ IsReduced (DualNumber k) := by
  constructor
  · refine ⟨TrivSqZeroExt.sndHom k k, fun a ha => ?_⟩
    have h1 := ha 1
    have h2 := ha DualNumber.eps
    rw [mul_one] at h1
    have h3 : a.snd = 0 := h1
    have h4 : (a * DualNumber.eps).snd = 0 := h2
    rw [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps] at h4
    refine TrivSqZeroExt.ext ?_ h3
    simpa using h4
  · intro h
    have h1 : (DualNumber.eps : DualNumber k) = 0 :=
      h.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
    have h2 := congrArg TrivSqZeroExt.snd h1
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
    exact one_ne_zero h2

end Frob

section Selfdual

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

lemma zz_sum (β : V →ₗ[k] V →ₗ[k] k) (S : Finset (V × V)) :
    Zigzag β (∑ i ∈ S, i.1 ⊗ₜ[k] i.2) ↔ ∀ v, ∑ i ∈ S, β v i.1 • i.2 = v := by
  refine forall_congr' fun v => ?_
  rw [map_sum, map_sum]
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

lemma nd (β : V →ₗ[k] V →ₗ[k] k) (S : Finset (V × V)) (z : ∀ v, ∑ i ∈ S, β v i.1 • i.2 = v) (v : V)
    (h : ∀ w, β v w = 0) : v = 0 := by
  rw [← z v]
  exact Finset.sum_eq_zero fun i _ => by rw [h, zero_smul]

lemma zz_flip (β : V →ₗ[k] V →ₗ[k] k) (hβ : ∀ v w, β v w = β w v) (S : Finset (V × V))
    (z : ∀ v, ∑ i ∈ S, β v i.1 • i.2 = v) (v : V) : ∑ i ∈ S, β v i.2 • i.1 = v := by
  refine sub_eq_zero.1 (nd β S z _ fun w => ?_)
  have h1 : β v w = ∑ i ∈ S, β w i.1 * β v i.2 := by
    conv_lhs => rw [← z w, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [map_sub, LinearMap.sub_apply, h1, map_sum, LinearMap.sum_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ i.1 w, mul_comm]

lemma uniq (β : V →ₗ[k] V →ₗ[k] k) (hβ : ∀ v w, β v w = β w v) (S T : Finset (V × V))
    (zS : ∀ v, ∑ i ∈ S, β v i.1 • i.2 = v) (zT : ∀ v, ∑ i ∈ T, β v i.1 • i.2 = v) :
    ∑ i ∈ S, i.1 ⊗ₜ[k] i.2 = ∑ i ∈ T, i.1 ⊗ₜ[k] i.2 := by
  calc ∑ i ∈ S, i.1 ⊗ₜ[k] i.2 = ∑ i ∈ S, ∑ j ∈ T, (β j.1 i.2 • i.1) ⊗ₜ[k] j.2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← zT i.2, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hβ]
    _ = ∑ j ∈ T, ∑ i ∈ S, (β j.1 i.2 • i.1) ⊗ₜ[k] j.2 := Finset.sum_comm
    _ = ∑ j ∈ T, j.1 ⊗ₜ[k] j.2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorProduct.sum_tmul, zz_flip β hβ S zS]

lemma uniq' (β : V →ₗ[k] V →ₗ[k] k) (hβ : ∀ v w, β v w = β w v) (c c' : V ⊗[k] V) (h : Zigzag β c)
    (h' : Zigzag β c') : c' = c := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset c
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset c'
  exact uniq β hβ T S ((zz_sum β T).1 h') ((zz_sum β S).1 h)

theorem selfdual (β : V →ₗ[k] V →ₗ[k] k) (c : V ⊗[k] V) (hβ : ∀ v w, β v w = β w v) (h : Zigzag β c) :
    FiniteDimensional k V ∧ TensorProduct.comm k V V c = c ∧ TensorProduct.lift β c = (finrank k V : k) ∧
          ∀ c', Zigzag β c' → c' = c := by
  classical
  have hu : ∀ c', Zigzag β c' → c' = c := fun c' h' => uniq' β hβ c c' h h'
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset c
  have z := (zz_sum β S).1 h
  have hfin : FiniteDimensional k V := by
    refine ⟨⟨S.image Prod.snd, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← z v]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
  refine ⟨hfin, hu _ fun v => ?_, ?_, hu⟩
  · rw [map_sum, map_sum, map_sum]
    simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    exact zz_flip β hβ S z v
  · have h1 : dualTensorHom k V V (∑ i ∈ S, (β i.1) ⊗ₜ[k] i.2) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      rw [map_sum, LinearMap.sum_apply]
      simp only [dualTensorHom_apply, LinearMap.id_apply]
      conv_rhs => rw [← z v]
      exact Finset.sum_congr rfl fun i _ => by rw [hβ]
    have h2 := LinearMap.trace_eq_contract_apply (R := k) (M := V) (∑ i ∈ S, (β i.1) ⊗ₜ[k] i.2)
    rw [h1, LinearMap.trace_id, map_sum] at h2
    rw [h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.lift.tmul, contractLeft_apply]

end Selfdual

end OMA.P_mo_419857

open OMA.P_mo_419857 OMA.S_mo_419857 in
theorem OMA.solution : type_of% @OMA.S_mo_419857.main := by
  intro k _ _
  refine ⟨fun A _ _ ε => ⟨fun _ => ⟨nondeg_dual ε, fun ⟨n, e, e', h⟩ => dual_nondeg ε e e' h⟩, fun n e e' h => ?_⟩,
    dual_numbers, fun V _ _ β c hβ h => selfdual β c hβ h⟩
  refine ⟨trace_eq ε e e' h, ?_, special_iff e e', special_split ε e e' h, special_Z ε e e' h,
    fun hr => reduced_Z ε e e' h, special_reduced ε e e' h⟩
  rw [Z, pow_one]
  exact torus ε e e' h
