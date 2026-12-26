import OMAStatements.S_mo_408462

open OMA.S_mo_408462
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

section general
variable {K : Type} [Field K]

/-- The factorisation lemma: a tensor decomposition of `N` with central left factor. -/
lemma splitting {A R N : Type} [Ring A] [Nontrivial A] [Algebra K A] [Ring R] [Nontrivial R]
    [Algebra K R] [Ring N] [Algebra K N] (hA : Subalgebra.center K A = ⊥)
    (g : A ⊗[K] R ≃ₐ[K] N) (S : Subalgebra K N)
    (hS : S = (g.toAlgHom.comp (includeLeft : A →ₐ[K] A ⊗[K] R)).range) :
    Nonempty (S ≃ₐ[K] A) ∧ Nonempty (Subalgebra.centralizer K (S : Set N) ≃ₐ[K] R) ∧
      Function.Bijective (Submodule.mulMap (Subalgebra.toSubmodule S)
        (Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N)))) := by
  let iL : A →ₐ[K] N := g.toAlgHom.comp (includeLeft : A →ₐ[K] A ⊗[K] R)
  let iR : R →ₐ[K] N := g.toAlgHom.comp (includeRight : R →ₐ[K] A ⊗[K] R)
  have hL : Function.Injective iL := g.injective.comp
    (Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K R).injective)
  have hR : Function.Injective iR := g.injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap K A).injective)
  have hC : Subalgebra.centralizer K (S : Set N) = iR.range := by
    ext w
    constructor
    · intro hw
      rw [Subalgebra.mem_centralizer_iff] at hw
      have h1 : g.symm w ∈ Subalgebra.centralizer K
          ((includeLeft : A →ₐ[K] A ⊗[K] R).range : Set (A ⊗[K] R)) := by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ ⟨a, rfl⟩
        have h2 := hw (iL a) (by rw [hS]; exact ⟨a, rfl⟩)
        apply g.injective
        rw [map_mul, map_mul, g.apply_symm_apply]
        exact h2
      rw [Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct] at h1
      obtain ⟨t, ht⟩ := h1
      have h3 : ∀ t : Subalgebra.center K A ⊗[K] R, ∃ r : R,
          Algebra.TensorProduct.map (Subalgebra.center K A).val (AlgHom.id K R) t = 1 ⊗ₜ[K] r := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul c r =>
          have hc : (c : A) ∈ (⊥ : Subalgebra K A) := hA ▸ c.2
          obtain ⟨l, hl⟩ := Algebra.mem_bot.1 hc
          refine ⟨l • r, ?_⟩
          simp only [Algebra.TensorProduct.map_tmul, Subalgebra.coe_val, AlgHom.id_apply]
          rw [← hl, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        | add a b ha hb =>
          obtain ⟨r, hr⟩ := ha
          obtain ⟨r', hr'⟩ := hb
          exact ⟨r + r', by rw [map_add, hr, hr', TensorProduct.tmul_add]⟩
      obtain ⟨r, hr⟩ := h3 t
      refine ⟨r, ?_⟩
      show g (1 ⊗ₜ[K] r) = w
      rw [← hr]
      have h4 : Algebra.TensorProduct.map (Subalgebra.center K A).val (AlgHom.id K R) t
        = g.symm w := ht
      rw [h4, g.apply_symm_apply]
    · rintro ⟨r, rfl⟩
      rw [Subalgebra.mem_centralizer_iff, hS]
      rintro _ ⟨a, rfl⟩
      show g (a ⊗ₜ[K] 1) * g (1 ⊗ₜ[K] r) = g (1 ⊗ₜ[K] r) * g (a ⊗ₜ[K] 1)
      rw [← map_mul, ← map_mul]
      simp
  let eL : A ≃ₐ[K] S := (AlgEquiv.ofInjective iL hL).trans (Subalgebra.equivOfEq _ _ hS.symm)
  let eR : R ≃ₐ[K] Subalgebra.centralizer K (S : Set N) :=
    (AlgEquiv.ofInjective iR hR).trans (Subalgebra.equivOfEq _ _ hC.symm)
  refine ⟨⟨eL.symm⟩, ⟨eR.symm⟩, ?_⟩
  let c : A ⊗[K] R ≃ₗ[K] (Subalgebra.toSubmodule S) ⊗[K]
      (Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N))) :=
    TensorProduct.congr eL.toLinearEquiv eR.toLinearEquiv
  have hc : (Submodule.mulMap (Subalgebra.toSubmodule S)
      (Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N)))) ∘ₗ c.toLinearMap
        = g.toLinearMap := by
    apply TensorProduct.ext'
    intro a r
    show g (a ⊗ₜ[K] 1) * g (1 ⊗ₜ[K] r) = g (a ⊗ₜ[K] r)
    rw [← map_mul]
    simp
  have h5 : Function.Bijective (Submodule.mulMap (Subalgebra.toSubmodule S)
      (Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N))) ∘ c) := by
    have : (Submodule.mulMap (Subalgebra.toSubmodule S)
      (Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N))) ∘ c) = g :=
      funext fun t => LinearMap.congr_fun hc t
    rw [this]
    exact g.bijective
  exact (Function.Bijective.of_comp_iff _ c.bijective).1 h5

variable {R : Type} [Ring R] [Algebra K R] (φ : M K ⊗[K] R ≃ₐ[K] R)

lemma finitePower_mono : Monotone (finitePower φ) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rintro _ ⟨t, rfl⟩
    refine ⟨Algebra.TensorProduct.map (AlgHom.id K (M K)) (Subalgebra.inclusion ih) t, ?_⟩
    show φ _ = φ _
    congr 1
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m c => rfl
    | add a b ha hb => simp only [map_add, ha, hb]

lemma stepInj (S : Subalgebra K R) : Function.Injective (φ.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (M K)) S.val)) := by
  refine φ.injective.comp ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective

/-- The next finite tensor power is `M_2 ⊗` the previous one. -/
noncomputable def stepEquiv (k : ℕ) : M K ⊗[K] finitePower φ k ≃ₐ[K] finitePower φ (k + 1) :=
  AlgEquiv.ofInjective _ (stepInj φ (finitePower φ k))

lemma stepEquiv_coe (k : ℕ) (m : M K) (c : finitePower φ k) :
    ((stepEquiv φ k (m ⊗ₜ[K] c) : finitePower φ (k + 1)) : R) = φ (m ⊗ₜ[K] (c : R)) := rfl

/-- `R` splits as the `k`-th finite tensor power times a copy of `R`. -/
lemma split_exists [Nontrivial R] (k : ℕ) : ∃ ψ : finitePower φ k ⊗[K] R ≃ₐ[K] R,
    ∀ c : finitePower φ k, ψ (c ⊗ₜ[K] 1) = c := by
  induction k with
  | zero =>
    refine ⟨(Algebra.TensorProduct.congr (Algebra.botEquiv K R) AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid K R), fun c => ?_⟩
    obtain ⟨l, hl⟩ := (Algebra.botEquiv K R).symm.surjective c
    rw [← hl]
    show (Algebra.botEquiv K R ((Algebra.botEquiv K R).symm l)) • (1 : R) = _
    rw [AlgEquiv.apply_symm_apply, ← Algebra.algebraMap_eq_smul_one]
    simp
  | succ k ih =>
    obtain ⟨ψ, hψ⟩ := ih
    let χ : finitePower φ (k + 1) ⊗[K] R ≃ₐ[K] R :=
      (Algebra.TensorProduct.congr (stepEquiv φ k).symm AlgEquiv.refl).trans
        ((Algebra.TensorProduct.assoc K K K (M K) (finitePower φ k) R).trans
          ((Algebra.TensorProduct.congr AlgEquiv.refl ψ).trans φ))
    refine ⟨χ, fun c => ?_⟩
    obtain ⟨t, rfl⟩ := (stepEquiv φ k).surjective c
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m c =>
      rw [stepEquiv_coe]
      show φ (Algebra.TensorProduct.congr AlgEquiv.refl ψ
        (Algebra.TensorProduct.assoc K K K (M K) (finitePower φ k) R
          ((stepEquiv φ k).symm (stepEquiv φ k (m ⊗ₜ[K] c)) ⊗ₜ[K] 1))) = _
      rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      congr 2
      exact hψ c
    | add a b ha hb =>
      rw [map_add, TensorProduct.add_tmul, map_add, ha, hb]; rfl

/-- `N` absorbs the finite tensor powers. -/
lemma absorb [Nontrivial R] {N : Type} [Ring N] [Algebra K N] (e : N ≃ₐ[K] N ⊗[K] R) (k : ℕ) :
    Nonempty (N ⊗[K] finitePower φ k ≃ₐ[K] N) := by
  induction k with
  | zero =>
    exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.botEquiv K R)).trans
      (Algebra.TensorProduct.rid K K N)⟩
  | succ k ih =>
    obtain ⟨i⟩ := ih
    exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl (stepEquiv φ k).symm).trans
      ((Algebra.TensorProduct.leftComm K N (M K) (finitePower φ k)).trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl (i.trans e)).trans
          ((Algebra.TensorProduct.leftComm K (M K) N R).trans
            ((Algebra.TensorProduct.congr AlgEquiv.refl φ).trans e.symm))))⟩

lemma center_bot {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B] (i : A ≃ₐ[K] B)
    (h : Subalgebra.center K B = ⊥) : Subalgebra.center K A = ⊥ := by
  have h1 : Algebra.IsCentral K B := ⟨h.le⟩
  have h2 : Algebra.IsCentral K A := Algebra.IsCentral.of_algEquiv K B A i.symm
  exact Algebra.IsCentral.center_eq_bot K A

theorem nk_sequence (hφ : IsInfinitePower φ) (N : Type) [Ring N] [Nontrivial N] [Algebra K N]
    (hN : Subalgebra.center K N = ⊥) (e : N ≃ₐ[K] N ⊗[K] R) :
    ∃ S : ℕ → Subalgebra K N, Monotone S ∧ (∀ x : N, ∃ k, x ∈ S k) ∧
      ∀ k, Nonempty (S k ≃ₐ[K] N) ∧
        Nonempty (Subalgebra.centralizer K (S k : Set N) ≃ₐ[K] R) ∧
        Function.Bijective (Submodule.mulMap (Subalgebra.toSubmodule (S k))
          (Subalgebra.toSubmodule (Subalgebra.centralizer K (S k : Set N)))) := by
  have hRn : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : (1 : N ⊗[K] R) = 0 := by
      rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : R) 0, TensorProduct.tmul_zero]
    have h2 : (1 : N) = 0 := e.injective (by rw [map_one, map_zero, h1])
    exact one_ne_zero h2
  let j : ∀ k, N ⊗[K] finitePower φ k →ₐ[K] N := fun k =>
    e.symm.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K N) (finitePower φ k).val)
  have hmono : Monotone fun k => (j k).range := by
    intro k l hkl
    rintro _ ⟨t, rfl⟩
    refine ⟨Algebra.TensorProduct.map (AlgHom.id K N)
      (Subalgebra.inclusion (finitePower_mono φ hkl)) t, ?_⟩
    show e.symm _ = e.symm _
    congr 1
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m c => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨fun k => (j k).range, hmono, ?_, ?_⟩
  · intro x
    have h1 : ∀ t : N ⊗[K] R, ∃ k, e.symm t ∈ (j k).range := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero]; exact Subalgebra.zero_mem _⟩
      | tmul n r =>
        obtain ⟨k, hk⟩ := hφ r
        exact ⟨k, n ⊗ₜ[K] ⟨r, hk⟩, rfl⟩
      | add a b ha hb =>
        obtain ⟨k, hk⟩ := ha
        obtain ⟨l, hl⟩ := hb
        refine ⟨max k l, ?_⟩
        rw [map_add]
        exact Subalgebra.add_mem _ (hmono (le_max_left k l) hk) (hmono (le_max_right k l) hl)
    simpa using h1 (e x)
  · intro k
    obtain ⟨ψ, hψ⟩ := split_exists φ k
    obtain ⟨i⟩ := absorb φ e k
    have : Nontrivial (N ⊗[K] finitePower φ k) := i.toEquiv.nontrivial
    let g : (N ⊗[K] finitePower φ k) ⊗[K] R ≃ₐ[K] N :=
      (Algebra.TensorProduct.assoc K K K N (finitePower φ k) R).trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl ψ).trans e.symm)
    have hg : j k = g.toAlgHom.comp includeLeft := by
      apply AlgHom.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul n c =>
        show e.symm (n ⊗ₜ[K] (c : R)) = e.symm (Algebra.TensorProduct.congr AlgEquiv.refl ψ
          (Algebra.TensorProduct.assoc K K K N (finitePower φ k) R ((n ⊗ₜ[K] c) ⊗ₜ[K] 1)))
        rw [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul]
        congr 2
        exact (hψ c).symm
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    obtain ⟨⟨a⟩, b, c⟩ := splitting (center_bot i hN) g (j k).range (by rw [hg])
    exact ⟨⟨a.trans i⟩, b, c⟩
end general

section existence
variable (K : Type) [Field K]

/-- The ambient algebra. -/
abbrev End0 := Module.End K (ℕ → K)

/-- Two copies of the space of sequences form one copy. -/
noncomputable def pairing : (Fin 2 → ℕ → K) ≃ₗ[K] (ℕ → K) :=
  (LinearEquiv.curry K K (Fin 2) ℕ).symm.trans
    (LinearEquiv.funCongrLeft K K (Classical.choice (inferInstance :
      Nonempty (ℕ ≃ Fin 2 × ℕ))))

/-- The ambient algebra absorbs `M_2`. -/
noncomputable def ambient : M K ⊗[K] End0 K ≃ₐ[K] End0 K :=
  (Algebra.TensorProduct.comm K (M K) (End0 K)).trans
    ((matrixEquivTensor (Fin 2) K (End0 K)).symm.trans
      ((endVecAlgEquivMatrixEnd (Fin 2) K K (ℕ → K)).symm.trans ((pairing K).conjAlgEquiv K)))

/-- The union of the finite tensor powers in the ambient algebra. -/
noncomputable def R0 : Subalgebra K (End0 K) := ⨆ k, finitePower (ambient K) k

lemma mem_R0 (x : End0 K) : x ∈ R0 K ↔ ∃ k, x ∈ finitePower (ambient K) k := by
  rw [R0, ← SetLike.mem_coe,
    Subalgebra.coe_iSup_of_directed (finitePower_mono (ambient K)).directed_le, Set.mem_iUnion]
  rfl

section restrict
variable {K}
variable {A R : Type} [Ring A] [Algebra K A] [Ring R] [Algebra K R] (φ : M K ⊗[K] A ≃ₐ[K] A)
  (ι : R →ₐ[K] A) (hι : Function.Injective ι)
  (hr : ∀ x : A, x ∈ ι.range ↔ ∃ k, x ∈ finitePower φ k)

include hι hr in
lemma restrict_exists : ∃ ψ : M K ⊗[K] R ≃ₐ[K] R, IsInfinitePower ψ := by
  let f : M K ⊗[K] R →ₐ[K] A :=
    φ.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K (M K)) ι)
  have hf : ∀ (m : M K) (r : R), f (m ⊗ₜ[K] r) = φ (m ⊗ₜ[K] ι r) := fun m r => rfl
  have hfi : Function.Injective f :=
    φ.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap hι)
  have hmem : ∀ t, f t ∈ ι.range := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | tmul m r =>
      obtain ⟨k, hk⟩ := (hr (ι r)).1 ⟨r, rfl⟩
      exact (hr _).2 ⟨k + 1, m ⊗ₜ[K] ⟨ι r, hk⟩, rfl⟩
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  have hsurj : ∀ x ∈ ι.range, ∃ t, f t = x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hr x).1 hx
    obtain ⟨t, ht⟩ := finitePower_mono φ (Nat.le_succ k) hk
    have h1 : ∀ t : M K ⊗[K] finitePower φ k, ∃ t', f t' = φ (Algebra.TensorProduct.map
        (AlgHom.id K (M K)) (finitePower φ k).val t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul m c =>
        obtain ⟨r, hrc⟩ := (hr (c : A)).2 ⟨k, c.2⟩
        have hrc' : ι r = c := hrc
        exact ⟨m ⊗ₜ[K] r, by rw [hf, hrc']; rfl⟩
      | add a b ha hb =>
        obtain ⟨a', ha'⟩ := ha
        obtain ⟨b', hb'⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, map_add, ha', hb']⟩
    obtain ⟨t', ht'⟩ := h1 t
    exact ⟨t', ht'.trans ht⟩
  let j : R ≃ₐ[K] ι.range := AlgEquiv.ofInjective ι hι
  let ψ0 : M K ⊗[K] R →ₐ[K] R := j.symm.toAlgHom.comp (f.codRestrict ι.range hmem)
  have hψ : ∀ t, ι (ψ0 t) = f t := by
    intro t
    exact congrArg Subtype.val (j.apply_symm_apply (f.codRestrict ι.range hmem t))
  have hbij : Function.Bijective ψ0 := by
    constructor
    · intro a b h
      apply hfi
      rw [← hψ, ← hψ, h]
    · intro r
      obtain ⟨t, ht⟩ := hsurj (ι r) ⟨r, rfl⟩
      exact ⟨t, hι (by rw [hψ, ht])⟩
  refine ⟨AlgEquiv.ofBijective ψ0 hbij, ?_⟩
  have hle : ∀ k, finitePower φ k ≤ (finitePower (AlgEquiv.ofBijective ψ0 hbij) k).map ι := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Subalgebra.zero_mem _
      | tmul m c =>
        obtain ⟨c', hc', hcc⟩ := ih c.2
        have hcc' : ι c' = c := hcc
        refine ⟨ψ0 (m ⊗ₜ[K] c'), ⟨m ⊗ₜ[K] ⟨c', hc'⟩, rfl⟩, ?_⟩
        show ι (ψ0 (m ⊗ₜ[K] c')) = φ (m ⊗ₜ[K] (c : A))
        rw [hψ, hf, hcc']
      | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  intro r
  obtain ⟨k, hk⟩ := (hr (ι r)).1 ⟨r, rfl⟩
  obtain ⟨y, hy, hyr⟩ := hle k hk
  exact ⟨k, hι hyr ▸ hy⟩
end restrict

lemma exists_sub : ∃ (R : Type) (_ : Ring R) (_ : Algebra K R) (ι : R →ₐ[K] End0 K),
    Function.Injective ι ∧ ∀ x : End0 K, x ∈ ι.range ↔ ∃ k, x ∈ finitePower (ambient K) k :=
  ⟨R0 K, inferInstance, inferInstance, (R0 K).val, fun _ _ h => Subtype.ext h, fun x => by
    rw [Subalgebra.range_val]
    exact mem_R0 K x⟩

lemma exists_R : ∃ (R : Type) (_ : Ring R) (_ : Algebra K R) (φ : M K ⊗[K] R ≃ₐ[K] R),
    Nontrivial R ∧ IsInfinitePower φ := by
  obtain ⟨R, iR, iA, ι, h1, h2⟩ := exists_sub K
  obtain ⟨ψ, hψ⟩ := restrict_exists (ambient K) ι h1 h2
  exact ⟨R, iR, iA, ψ, ι.toRingHom.domain_nontrivial, hψ⟩
end existence

theorem OMA.solution : type_of% @OMA.S_mo_408462.main := by
  intro K _
  exact ⟨exists_R K, fun R _ _ φ hφ N _ _ _ hN e => nk_sequence φ hφ N hN e⟩
