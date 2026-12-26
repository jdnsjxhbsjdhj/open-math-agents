import OMAStatements.S_mo_322303

/-!
Source: https://mathoverflow.net/questions/322303
Credit: @Kay0k1

On the torus of complex dimension m at least 2 with its standard complex structure J, the space of almost complex structures modulo diffeomorphisms is infinite dimensional at the linear level. The tangent space at J is the cokernel of the map sending a vector field X to the Lie derivative L_X J = J DX - DX J, with values in the endomorphism fields anticommuting with J. In the Fourier model (finitely many modes, complex coefficients) this cokernel is not finite dimensional, since for every frequency the symbol goes from a space of dimension 2m into one of dimension at least 2m^2. So there is no locally finite dimensional chart, in contrast with the moduli of integrable complex structures. Scope: linearization at the standard structure on trigonometric polynomial fields; no smooth completion and no statement about the nonlinear quotient topology.
-/

open Matrix OMA.S_mo_322303

theorem OMA.solution : type_of% @OMA.S_mo_322303.main := by
  intro m hm
  have hJJ : Jc m * Jc m = -1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [mul_apply, Jc, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.neg_apply, one_apply,
      Prod.mk.injEq]
    by_cases h : i = j
    · subst h
      fin_cases a <;> fin_cases b <;> simp [Finset.sum_add_distrib]
    · have : ∀ x, ¬ (i = x ∧ x = j) := fun x hx => h (hx.1.trans hx.2)
      fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]
  have hmem : ∀ k X, lie m k X ∈ Def m := by
    intro k X
    change lie m k X * Jc m + Jc m * lie m k X = 0
    unfold lie
    generalize vecMulVec X (fun i => (k i : ℂ)) = M
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    have : (Jc m * M - M * Jc m) * Jc m + Jc m * (Jc m * M - M * Jc m) = 0 := by
      rw [sub_mul, mul_sub, Matrix.mul_assoc M, hJJ, ← Matrix.mul_assoc (Jc m) (Jc m), hJJ,
        ← Matrix.mul_assoc (Jc m) M]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [this, smul_zero]
  let Lk : (Idx m → ℤ) → (Idx m → ℂ) →ₗ[ℂ] Def m := fun k =>
    { toFun := fun X => ⟨lie m k X, hmem k X⟩
      map_add' := by
        intro X Y
        apply Subtype.ext
        simp only [lie, add_vecMulVec, Matrix.mul_add, Matrix.add_mul, Submodule.coe_add]
        module
      map_smul' := by
        intro c X
        apply Subtype.ext
        simp only [lie, smul_vecMulVec, Matrix.mul_smul, Matrix.smul_mul, Submodule.coe_smul,
          RingHom.id_apply]
        module }
  let L : ((Idx m → ℤ) →₀ (Idx m → ℂ)) →ₗ[ℂ] ((Idx m → ℤ) →₀ Def m) :=
    Finsupp.mapRange.linearMap (LinearMap.id) ∘ₗ
      Finsupp.lsum ℂ (fun k => Finsupp.lsingle k ∘ₗ Lk k)
  have hL : ∀ X k, L X k = Lk k (X k) := by
    intro X k
    have : Finsupp.lsum ℂ (fun k => Finsupp.lsingle k ∘ₗ Lk k) X k = Lk k (X k) := by
      rw [Finsupp.lsum_apply, Finsupp.sum_apply, Finsupp.sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · intro hk
        rw [Finsupp.notMem_support_iff.mp hk]; simp
    simpa [L] using this
  refine ⟨L, fun X k => by rw [hL]; rfl, ?_⟩
  -- the space of deformations is larger than the space of vector field coefficients
  let E : (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ) →ₗ[ℂ] Matrix (Idx m) (Idx m) ℂ :=
    { toFun := fun P => Matrix.of fun p q =>
        if p.2 = 0 then (if q.2 = 0 then P.1 p.1 q.1 else P.2 p.1 q.1)
        else (if q.2 = 0 then P.2 p.1 q.1 else -P.1 p.1 q.1)
      map_add' := by
        intro P Q; ext ⟨i, a⟩ ⟨j, b⟩
        fin_cases a <;> fin_cases b <;> simp [add_comm]
      map_smul' := by
        intro c P; ext ⟨i, a⟩ ⟨j, b⟩
        fin_cases a <;> fin_cases b <;> simp }
  have hE : ∀ P, E P ∈ Def m := by
    intro P
    change E P * Jc m + Jc m * E P = 0
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.add_apply, mul_apply, Jc, E, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.zero_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases a <;> fin_cases b <;> simp [Finset.sum_add_distrib]
  let E' : (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ) →ₗ[ℂ] Def m :=
    E.codRestrict (Def m) hE
  have hinj : Function.Injective E' := by
    intro P Q h
    have h' : E P = E Q := congrArg Subtype.val h
    refine Prod.ext ?_ ?_
    · ext i j
      simpa [E] using congrFun (congrFun h' (i, 0)) (j, 0)
    · ext i j
      simpa [E] using congrFun (congrFun h' (i, 0)) (j, 1)
  have hdim : Module.finrank ℂ (Idx m → ℂ) < Module.finrank ℂ (Def m) := by
    refine lt_of_lt_of_le ?_ (LinearMap.finrank_le_finrank_of_injective hinj)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one]
    nlinarith
  have hv : ∀ k, ∃ v : Def m, v ∉ LinearMap.range (Lk k) := by
    intro k
    by_contra h
    push Not at h
    have htop : LinearMap.range (Lk k) = ⊤ := Submodule.eq_top_iff'.mpr h
    have := LinearMap.finrank_range_le (Lk k)
    rw [htop, finrank_top] at this
    omega
  choose v hv using hv
  rintro ⟨s, hs⟩
  haveI : Nonempty (Idx m) := ⟨(⟨0, by omega⟩, 0)⟩
  haveI : Infinite (Idx m → ℤ) := Pi.infinite_of_right
  classical
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (s.biUnion fun f => f.support)
  have hvan : ∀ f ∈ Submodule.span ℂ (s : Set ((Idx m → ℤ) →₀ Def m)), f k = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      exact Finsupp.notMem_support_iff.mp fun h => hk (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have htop : Finsupp.single k (v k) ∈
      Submodule.span ℂ (s : Set ((Idx m → ℤ) →₀ Def m)) ⊔ LinearMap.range L := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨a, ha, b, ⟨X, hX⟩, hab⟩ := Submodule.mem_sup.mp htop
  have := congrArg (fun f => f k) hab
  simp only [Finsupp.add_apply, hvan a ha, zero_add, ← hX, hL, Finsupp.single_eq_same] at this
  exact hv k ⟨X k, this⟩
