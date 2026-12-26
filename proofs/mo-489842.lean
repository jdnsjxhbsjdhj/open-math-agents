import OMAStatements.S_mo_489842

/-!
# Proof of `mo-489842`: Weil's classification of maximal tori in `SO(V, q)`

We prove both `Soundness` and `Completeness` in `OMA.S_mo_489842.main`.

* For `Soundness`, we use the `τ`-invariance of `Algebra.trace K E` to identify the polar
  bilinear form of `weilQuadForm K E τ lam` with `2 * Tr_{E/K}(lam * x * τ y)`, deduce
  non-degeneracy from `IsEtaleTrace`, prove `L_t` preserves the form when `t * τ t = 1`,
  prove `det (L_t) = 1` via the `F`-decomposition `E ≃ F × F` (`e (a, b) = a + b * u`) and the
  commuting block-matrix determinant identity `det (fromBlocks A B C D) = det (A * D - B * C)`,
  and show `normOneTorus τ` is commutative and equals the centralizer of `L(E)` in `O(E, q)`.

* For `Completeness`, we endow the commutative subalgebra `S ⊂ End_K(W)` with its `CommRing`
  structure, prove `τ` is a `K`-algebra involution on `S`, show `S` is reduced and Artinian so
  `IsArtinianRing.equivPi` decomposes `S` as a finite product of fields, deduce `W` is a free
  `S`-module of rank `1` via an explicit isomorphism `φ : S ≃ₗ[K] W`, construct the unique
  `τ`-invariant unit `lam ∈ S` representing `(2 : K)⁻¹ * B v₀ (· v₀)` via non-degeneracy of the
  trace form, verify the isometry and `SO(W, q|_W)` correspondence, and handle the odd-dimensional
  line `V₀`.
-/

namespace OMA.S_mo_489842.Proof

section Helpers

/-- Trace of left multiplication is invariant under any `K`-algebra automorphism. -/
private lemma trace_comp_algEquiv {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (τ : E ≃ₐ[K] E) (x : E) :
    Algebra.trace K E (τ x) = Algebra.trace K E x := by
  change LinearMap.trace K E (LinearMap.mulLeft K (τ x)) =
    LinearMap.trace K E (LinearMap.mulLeft K x)
  have hconj : τ.toLinearEquiv.conj (LinearMap.mulLeft K x) = LinearMap.mulLeft K (τ x) := by
    ext y
    simp [LinearEquiv.conj_apply, map_mul]
  rw [← hconj, LinearMap.trace_conj']

/-- Polar bilinear form of `weilQuadForm K E τ lam` when `τ lam = lam` and `τ` is involutive. -/
private lemma weilQuadForm_polarBilin_apply {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (τ : E ≃ₐ[K] E) (hτ : ∀ x : E, τ (τ x) = x)
    (lam : E) (hlam : τ lam = lam) (x y : E) :
    (weilQuadForm K E τ lam).polarBilin x y = 2 * Algebra.trace K E (lam * (x * τ y)) := by
  change (weilQuadForm K E τ lam) (x + y) - (weilQuadForm K E τ lam) x -
    (weilQuadForm K E τ lam) y = 2 * Algebra.trace K E (lam * (x * τ y))
  have h1 : (weilQuadForm K E τ lam) (x + y) - (weilQuadForm K E τ lam) x -
      (weilQuadForm K E τ lam) y =
      Algebra.trace K E (lam * (x * τ y)) + Algebra.trace K E (lam * (τ x * y)) := by
    change Algebra.trace K E (lam * ((x + y) * τ (x + y))) -
      Algebra.trace K E (lam * (x * τ x)) -
      Algebra.trace K E (lam * (y * τ y)) = _
    rw [← map_sub, ← map_sub, ← map_add]
    congr 1
    rw [map_add τ]
    ring
  rw [h1]
  have h2 : Algebra.trace K E (lam * (τ x * y)) = Algebra.trace K E (lam * (x * τ y)) := by
    have hτeq : τ (lam * (x * τ y)) = lam * (τ x * y) := by
      rw [map_mul, map_mul, hlam, hτ]
    rw [← hτeq, trace_comp_algEquiv]
  rw [h2]
  ring

/-- Commuting block determinant identity over a field `K`:
if `C` and `D` commute, then `det (fromBlocks A B C D) = det (A * D - B * C)`. -/
private lemma det_fromBlocks_of_commute {K m : Type} [Field K] [Fintype m] [DecidableEq m]
    (A B C D : Matrix m m K) (hCD : C * D = D * C) :
    (Matrix.fromBlocks A B C D).det = (A * D - B * C).det := by
  open Polynomial in
  let A' : Matrix m m K[X] := A.map Polynomial.C
  let B' : Matrix m m K[X] := B.map Polynomial.C
  let C' : Matrix m m K[X] := C.map Polynomial.C
  let D' : Matrix m m K[X] := Matrix.scalar m (Polynomial.X : K[X]) + D.map Polynomial.C
  have hC'D' : C' * D' = D' * C' := by
    dsimp [C', D']
    rw [mul_add, add_mul]
    have h1 : C.map Polynomial.C * Matrix.scalar m (X : K[X]) =
        Matrix.scalar m (X : K[X]) * C.map Polynomial.C := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have h2 : (C.map Polynomial.C) * (D.map Polynomial.C) =
        (D.map Polynomial.C) * (C.map Polynomial.C) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hCD]
    exact congrArg₂ (· + ·) h1 h2
  have hprod :
      Matrix.fromBlocks A' B' C' D' *
        Matrix.fromBlocks D' (0 : Matrix m m K[X]) (-C') (1 : Matrix m m K[X]) =
      Matrix.fromBlocks (A' * D' - B' * C') B' (0 : Matrix m m K[X]) D' := by
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, hC'D']
  have hdet_eq : (Matrix.fromBlocks A' B' C' D').det * D'.det =
      (A' * D' - B' * C').det * D'.det := by
    have := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      Matrix.det_fromBlocks_zero₂₁] at this
    exact this
  have hD'_ne : D'.det ≠ 0 := by
    have hchar : D'.det = (-D).charpoly := by
      dsimp [D', Matrix.charpoly, Matrix.charmatrix]
      congr 1
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, sub_eq_add_neg]
    rw [hchar]
    exact (Matrix.charpoly_monic (-D)).ne_zero
  have hpoly : (Matrix.fromBlocks A' B' C' D').det = (A' * D' - B' * C').det :=
    mul_right_cancel₀ hD'_ne hdet_eq
  have heval := congrArg (Polynomial.eval (0 : K)) hpoly
  have map_ev : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K[X]),
      (Polynomial.evalRingHom (0 : K)) M.det = (M.map (Polynomial.evalRingHom (0 : K))).det := by
    intro n _ _ M
    exact RingHom.map_det (Polynomial.evalRingHom (0 : K)) M
  change (Polynomial.evalRingHom (0 : K)) (Matrix.fromBlocks A' B' C' D').det =
    (Polynomial.evalRingHom (0 : K)) (A' * D' - B' * C').det at heval
  rw [map_ev, map_ev] at heval
  have hL : (Matrix.fromBlocks A' B' C' D').map (Polynomial.evalRingHom (0 : K)) =
      Matrix.fromBlocks A B C D := by
    refine Matrix.ext fun i j => ?_
    cases i <;> cases j <;>
      simp [A', B', C', D', Matrix.scalar_apply, Matrix.diagonal_apply] <;>
      split_ifs <;> simp
  have hR : (A' * D' - B' * C').map (Polynomial.evalRingHom (0 : K)) = A * D - B * C := by
    have hmap_sub : ∀ (M N : Matrix m m K[X]),
        (M - N).map (Polynomial.evalRingHom (0 : K)) =
          M.map (Polynomial.evalRingHom (0 : K)) - N.map (Polynomial.evalRingHom (0 : K)) := by
      intro M N; refine Matrix.ext fun i j => by simp [map_sub]
    rw [hmap_sub, Matrix.map_mul, Matrix.map_mul]
    have hD0 : D'.map (Polynomial.evalRingHom (0 : K)) = D := by
      refine Matrix.ext fun i j => ?_
      simp [D', Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have hA0 : A'.map (Polynomial.evalRingHom (0 : K)) = A := by ext i j; simp [A']
    have hB0 : B'.map (Polynomial.evalRingHom (0 : K)) = B := by ext i j; simp [B']
    have hC0 : C'.map (Polynomial.evalRingHom (0 : K)) = C := by ext i j; simp [C']
    rw [hA0, hB0, hC0, hD0]
  rwa [hL, hR] at heval

/-- For a finite-dimensional commutative `K`-algebra `E` (`char K ≠ 2`) with an involution `τ`
and an anti-invariant unit `u`, every element `t : E` with `t * τ t = 1` acts on `E` by left
multiplication with determinant `1`. -/
private lemma det_mulLeft_eq_one_of_norm_eq_one {K E : Type} [Field K] [NeZero (2 : K)]
    [CommRing E] [Algebra K E] [Module.Finite K E]
    (τ : E ≃ₐ[K] E) (hτ : ∀ x : E, τ (τ x) = x)
    (u : Eˣ) (hu : τ (u : E) = -(u : E))
    (t : E) (ht : t * τ t = 1) :
    LinearMap.det (LinearMap.mulLeft K t) = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  let F : Subalgebra K E := {
    carrier := { x : E | τ x = x }
    mul_mem' := fun {x y} hx hy => by
      change τ (x * y) = x * y; rw [map_mul, hx, hy]
    one_mem' := map_one τ
    add_mem' := fun {x y} hx hy => by
      change τ (x + y) = x + y; rw [map_add, hx, hy]
    zero_mem' := map_zero τ
    algebraMap_mem' := fun c => τ.commutes c
  }
  have hτ_uinv : τ ((u⁻¹ : Eˣ) : E) = -((u⁻¹ : Eˣ) : E) := by
    have hmul : (u : E) * ((u⁻¹ : Eˣ) : E) = 1 := u.mul_inv
    have := congrArg τ hmul
    rw [map_mul, hu, map_one] at this
    have hmul' : (u : E) * τ ((u⁻¹ : Eˣ) : E) = -1 := by linear_combination -this
    calc τ ((u⁻¹ : Eˣ) : E)
        = ((u⁻¹ : Eˣ) : E) * ((u : E) * τ ((u⁻¹ : Eˣ) : E)) := by
            rw [← mul_assoc, u.inv_mul, one_mul]
      _ = ((u⁻¹ : Eˣ) : E) * (-1) := by rw [hmul']
      _ = -((u⁻¹ : Eˣ) : E) := by ring
  let splitF : F × F →ₗ[K] E := {
    toFun := fun p => (p.1 : E) + (p.2 : E) * (u : E)
    map_add' := fun p q => by
      simp only [Prod.fst_add, Prod.snd_add, Subalgebra.coe_add]
      ring
    map_smul' := fun c p => by
      simp only [Prod.smul_fst, Prod.smul_snd, Subalgebra.coe_smul, RingHom.id_apply, smul_add,
        smul_mul_assoc]
  }
  have hsplit_bij : Function.Bijective splitF := by
    constructor
    · intro p q hpq
      have h1 : ((p.1 : E) - (q.1 : E)) + ((p.2 : E) - (q.2 : E)) * (u : E) = 0 := by
        dsimp [splitF] at hpq; linear_combination hpq
      have h2eq : ((p.1 : E) - (q.1 : E)) - ((p.2 : E) - (q.2 : E)) * (u : E) = 0 := by
        have := congrArg τ h1
        rw [map_add, map_sub, map_mul, map_sub, p.1.2, q.1.2, p.2.2, q.2.2, hu, map_zero] at this
        linear_combination this
      have ha : (2 : K) • ((p.1 : E) - (q.1 : E)) = 0 := by
        rw [two_smul]; linear_combination h1 + h2eq
      have hb_u : (2 : K) • (((p.2 : E) - (q.2 : E)) * (u : E)) = 0 := by
        rw [two_smul]; linear_combination h1 - h2eq
      have ha' : (p.1 : E) = (q.1 : E) := by
        have := (smul_eq_zero.mp ha).resolve_left h2
        exact sub_eq_zero.mp this
      have hb' : (p.2 : E) = (q.2 : E) := by
        have hbu0 : ((p.2 : E) - (q.2 : E)) * (u : E) = 0 := (smul_eq_zero.mp hb_u).resolve_left h2
        have hb0 : (p.2 : E) - (q.2 : E) = 0 := by
          calc (p.2 : E) - (q.2 : E)
              = (((p.2 : E) - (q.2 : E)) * (u : E)) * ((u⁻¹ : Eˣ) : E) := by
                  rw [mul_assoc, u.mul_inv, mul_one]
            _ = 0 := by rw [hbu0, zero_mul]
        exact sub_eq_zero.mp hb0
      exact Prod.ext (Subtype.ext ha') (Subtype.ext hb')
    · intro x
      let a : E := (2 : K)⁻¹ • (x + τ x)
      let b : E := (2 : K)⁻¹ • ((x - τ x) * ((u⁻¹ : Eˣ) : E))
      have ha : τ a = a := by
        dsimp [a]; rw [map_smul, map_add, hτ, add_comm]
      have hb : τ b = b := by
        dsimp [b]; rw [map_smul, map_mul, map_sub, hτ, hτ_uinv]; congr 1; ring
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      change a + b * (u : E) = x
      dsimp [a, b]
      rw [smul_mul_assoc, ← smul_add, mul_assoc, u.inv_mul, mul_one]
      have hsum : (x + τ x) + (x - τ x) = (2 : K) • x := by rw [two_smul]; ring
      rw [hsum, smul_smul, inv_mul_cancel₀ h2, one_smul]
  let e : (F × F) ≃ₗ[K] E := LinearEquiv.ofBijective splitF hsplit_bij
  obtain ⟨⟨a, b⟩, hab⟩ := hsplit_bij.2 t
  have ht_eq : t = (a : E) + (b : E) * (u : E) := hab.symm
  let d : F := ⟨(u : E) * (u : E), by
    change τ ((u : E) * (u : E)) = (u : E) * (u : E)
    rw [map_mul, hu]; ring⟩
  have hnorm_F : a * a - b * b * d = 1 := by
    apply Subtype.ext
    change (a : E) * (a : E) - (b : E) * (b : E) * ((u : E) * (u : E)) = 1
    have hτt : τ t = (a : E) - (b : E) * (u : E) := by
      rw [ht_eq, map_add, map_mul, a.2, b.2, hu]; ring
    rw [hτt, ht_eq] at ht
    linear_combination ht
  let M : (F × F) →ₗ[K] (F × F) :=
    { toFun := fun p => (a * p.1 + (b * d) * p.2, b * p.1 + a * p.2)
      map_add' := fun p q => Prod.ext
        (by dsimp only [Prod.fst_add, Prod.snd_add]; ring)
        (by dsimp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' := fun c p => Prod.ext (by simp [mul_add, mul_smul_comm])
        (by simp [mul_add, mul_smul_comm]) }
  have hconj : e.symm.conj (LinearMap.mulLeft K t) = M := by
    refine LinearMap.ext fun p => e.injective ?_
    change e (e.symm (t * e p)) = e (M p)
    rw [LinearEquiv.apply_symm_apply]
    change t * ((p.1 : E) + (p.2 : E) * (u : E)) =
      ((a : E) * (p.1 : E) + ((b : E) * ((u : E) * (u : E))) * (p.2 : E)) +
        ((b : E) * (p.1 : E) + (a : E) * (p.2 : E)) * (u : E)
    rw [ht_eq]; ring
  rw [← LinearMap.det_conj (LinearMap.mulLeft K t) e.symm]
  change LinearMap.det (e.symm.conj (LinearMap.mulLeft K t)) = 1
  rw [hconj]
  let bF := Module.finBasis K F
  let bFF := bF.prod bF
  rw [← LinearMap.det_toMatrix bFF]
  let A : Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K F)) K :=
    LinearMap.toMatrix bF bF (LinearMap.mulLeft K a)
  let B : Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K F)) K :=
    LinearMap.toMatrix bF bF (LinearMap.mulLeft K (b * d))
  let C : Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K F)) K :=
    LinearMap.toMatrix bF bF (LinearMap.mulLeft K b)
  let D : Matrix (Fin (Module.finrank K F)) (Fin (Module.finrank K F)) K := A
  have hmat : LinearMap.toMatrix bFF bFF M = Matrix.fromBlocks A B C D := by
    refine Matrix.ext fun i j => ?_
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [LinearMap.toMatrix_apply, bFF, A, M, Matrix.fromBlocks_apply₁₁,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Algebra.leftMulMatrix_apply]
      | inr j =>
        simp [LinearMap.toMatrix_apply, bFF, B, M, Matrix.fromBlocks_apply₁₂,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Algebra.leftMulMatrix_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp [LinearMap.toMatrix_apply, bFF, C, M, Matrix.fromBlocks_apply₂₁,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inr, Algebra.leftMulMatrix_apply]
      | inr j =>
        simp [LinearMap.toMatrix_apply, bFF, D, A, M, Matrix.fromBlocks_apply₂₂,
          Module.Basis.prod_apply, Module.Basis.prod_repr_inr, Algebra.leftMulMatrix_apply]
  rw [hmat]
  have hCD : C * D = D * C := by
    dsimp [C, D, A]
    rw [← map_mul, ← map_mul, mul_comm]
  rw [det_fromBlocks_of_commute A B C D hCD]
  have hADBC : A * D - B * C = 1 := by
    dsimp [A, B, C, D]
    rw [← map_mul, ← map_mul, ← map_sub]
    have hmul : a * a - b * d * b = 1 := by linear_combination hnorm_F
    rw [hmul, map_one]
  rw [hADBC, Matrix.det_one]

/-- A finite-dimensional commutative `K`-algebra with non-degenerate trace form is reduced. -/
private lemma isReduced_of_isEtaleTrace {K E : Type} [Field K] [CommRing E] [Algebra K E]
    [Module.Finite K E] (hetale : IsEtaleTrace K E) : IsReduced E := by
  refine ⟨fun x hx => hetale x fun y => ?_⟩
  obtain ⟨k, hk⟩ := hx
  have hnil : IsNilpotent (LinearMap.mulLeft K (x * y)) := by
    refine ⟨k, ?_⟩
    ext z
    simp only [Module.End.pow_apply, LinearMap.zero_apply]
    have hpow : ∀ n : ℕ, (⇑(LinearMap.mulLeft K (x * y)))^[n] z = (x * y) ^ n * z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, LinearMap.mulLeft_apply, ← mul_assoc, pow_succ']
    exact (hpow k).trans (by rw [mul_pow, hk, zero_mul, zero_mul])
  have htr : IsNilpotent (Algebra.trace K E (x * y)) :=
    LinearMap.isNilpotent_trace_of_isNilpotent hnil
  exact isNilpotent_iff_eq_zero.mp htr

/-- A finite-dimensional commutative `K`-algebra with non-degenerate trace form acting faithfully
on a `K`-vector space `W` of the same dimension admits a cyclic generator `v₀ : W`. -/
private lemma exists_cyclic_generator {K E W : Type} [Field K] [CommRing E] [Algebra K E]
    [Module.Finite K E] [AddCommGroup W] [Module K W] [Module.Finite K W]
    [Module E W] [IsScalarTower K E W]
    (hfaith : ∀ e : E, (∀ w : W, e • w = 0) → e = 0)
    (hetale : IsEtaleTrace K E)
    (hdim : Module.finrank K W = Module.finrank K E) :
    ∃ v₀ : W, Function.Bijective (fun e : E => e • v₀) := by
  classical
  haveI : IsReduced E := isReduced_of_isEtaleTrace hetale
  haveI : IsArtinianRing E := IsArtinianRing.of_finite K E
  let ι := MaximalSpectrum E
  haveI : Fintype ι := Fintype.ofFinite ι
  let equiv := IsArtinianRing.equivPi E
  let eIdem (I : ι) : E := equiv.symm (Pi.single I (1 : E ⧸ I.asIdeal))
  have he_mul_self : ∀ I : ι, eIdem I * eIdem I = eIdem I := by
    intro I; apply equiv.injective; ext J
    simp only [eIdem, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
    by_cases hJI : J = I
    · subst hJI; simp
    · simp [hJI]
  have he_mul_ne : ∀ I J : ι, I ≠ J → eIdem I * eIdem J = 0 := by
    intro I J hIJ; apply equiv.injective; ext L
    simp only [eIdem, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_apply, map_zero,
      Pi.zero_apply]
    by_cases h1 : L = I
    · subst h1; simp [hIJ]
    · simp [h1]
  have hpick : ∀ I : ι, ∃ v : W, eIdem I • v = v ∧ v ≠ 0 := by
    intro I
    have he_ne : eIdem I ≠ 0 := by
      intro h0
      have := congrArg (fun x => equiv x I) h0
      simp [eIdem] at this
    by_contra hall
    push_neg at hall
    exact he_ne (hfaith (eIdem I) fun w => hall (eIdem I • w) (by rw [← mul_smul, he_mul_self]))
  choose v hv_fix hv_ne using hpick
  let v₀ : W := ∑ I : ι, v I
  have hφ_inj : Function.Injective (fun e : E => e • v₀) := by
    intro x y hxy
    have hsub : (x - y) • v₀ = 0 := by rwa [sub_smul, sub_eq_zero]
    have hzero : ∀ I : ι, equiv (x - y) I = 0 := by
      intro I
      letI : Field (E ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
      by_contra hI_ne
      let inv_elt : E := equiv.symm (Pi.single I (equiv (x - y) I)⁻¹)
      have hmul_inv : inv_elt * (x - y) = eIdem I := by
        apply equiv.injective; ext J
        by_cases hJI : J = I
        · have h1 : equiv inv_elt I = (equiv (x - y) I)⁻¹ := by simp [inv_elt]
          have h2 : equiv (eIdem I) I = 1 := by simp [eIdem]
          have hcancel : (equiv (x - y) I)⁻¹ * equiv (x - y) I = 1 :=
            (mul_comm _ _).trans (Field.mul_inv_cancel (equiv (x - y) I) hI_ne)
          rw [hJI, map_mul, Pi.mul_apply, h1, h2]
          exact hcancel
        · simp [inv_elt, eIdem, map_mul, hJI]
      have he_v0 : eIdem I • v₀ = v I := by
        dsimp [v₀]; rw [Finset.smul_sum]
        rw [Finset.sum_eq_single I]
        · exact hv_fix I
        · intro J _ hJI
          calc eIdem I • v J = eIdem I • (eIdem J • v J) := by rw [hv_fix J]
            _ = (eIdem I * eIdem J) • v J := by rw [← mul_smul]
            _ = 0 := by rw [he_mul_ne I J hJI.symm, zero_smul]
        · intro h; exact absurd (Finset.mem_univ I) h
      have hv0 : v I = 0 := by
        calc v I = eIdem I • v₀ := he_v0.symm
          _ = (inv_elt * (x - y)) • v₀ := by rw [hmul_inv]
          _ = inv_elt • ((x - y) • v₀) := mul_smul _ _ _
          _ = 0 := by rw [hsub, smul_zero]
      exact hv_ne I hv0
    have : x - y = 0 := equiv.injective (by ext I; simpa using hzero I)
    exact sub_eq_zero.mp this
  let φ : E →ₗ[K] W :=
    { toFun := fun e => e • v₀
      map_add' := fun x y => add_smul x y v₀
      map_smul' := fun c x => smul_assoc c x v₀ }
  have hφ_bij : Function.Bijective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hφ_inj
      |> fun hsurj => ⟨hφ_inj, hsurj⟩
  exact ⟨v₀, hφ_bij⟩

/-- Diagonal form `diagForm a` has non-degenerate polar bilinear form when all `a i ≠ 0`
and `char K ≠ 2`. -/
private lemma diagForm_polarBilin_nondeg {K : Type} [Field K] [NeZero (2 : K)] {n : ℕ}
    (a : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    BilinNondeg (diagForm a).polarBilin := by
  intro x hx
  ext i
  let eᵢ : Fin n → K := Pi.single i (1 : K)
  have hi := hx eᵢ
  have hval : (diagForm a).polarBilin x eᵢ = 2 * a i * x i := by
    change (diagForm a) (x + eᵢ) - (diagForm a) x - (diagForm a) eᵢ = 2 * a i * x i
    simp only [diagForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    have hsum : ∑ j : Fin n, a j * ((x + eᵢ) j * (x + eᵢ) j) -
        ∑ j : Fin n, a j * (x j * x j) -
        ∑ j : Fin n, a j * (eᵢ j * eᵢ j) =
        ∑ j : Fin n, (2 * a j * x j * eᵢ j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; ring
    rw [hsum, Finset.sum_eq_single i]
    · simp [eᵢ]
    · intro j _ hji; simp [eᵢ, Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hval] at hi
  have h2a : 2 * a i ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) (ha i)
  exact (mul_eq_zero.mp hi).resolve_left h2a

end Helpers

/-- Soundness part of Weil's classification. -/
private lemma soundness_proof (K : Type) [Field K] [NeZero (2 : K)] (m : ℕ) :
    Soundness K m := by
  intro E _ _ _ _ hetale τ hτ hu lam hlam
  obtain ⟨u, hτu⟩ := hu
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  set q := weilQuadForm K E τ (lam : E)
  set T := normOneTorus (K := K) τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Non-degeneracy of `q.polarBilin`
    intro x hx
    have htr0 : ∀ z : E, Algebra.trace K E (((lam : E) * x) * z) = 0 := by
      intro z
      have hy := hx (τ z)
      rw [weilQuadForm_polarBilin_apply τ hτ (lam : E) hlam x (τ z), hτ z] at hy
      have := (mul_eq_zero.mp hy).resolve_left h2
      rwa [← mul_assoc] at this
    have hlamx : (lam : E) * x = 0 := hetale ((lam : E) * x) htr0
    calc x = ((lam⁻¹ : Eˣ) : E) * ((lam : E) * x) := by rw [← mul_assoc, lam.inv_mul, one_mul]
      _ = 0 := by rw [hlamx, mul_zero]
  · -- Every element of `T` preserves `q` and has determinant `1`
    rintro f ⟨t, ht, rfl⟩
    refine ⟨fun x => ?_, det_mulLeft_eq_one_of_norm_eq_one τ hτ u hτu t ht⟩
    change Algebra.trace K E ((lam : E) * ((t * x) * τ (t * x))) =
      Algebra.trace K E ((lam : E) * (x * τ x))
    congr 1
    rw [map_mul]
    calc (lam : E) * ((t * x) * (τ t * τ x))
        = (lam : E) * ((t * τ t) * (x * τ x)) := by ring
      _ = (lam : E) * (x * τ x) := by rw [ht, one_mul]
  · -- Commutativity of `T`
    rintro f ⟨t, _, rfl⟩ g ⟨s, _, rfl⟩
    ext x
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    ring
  · -- Centralizer of `L(E)` in `O(E, q)` is contained in `T`
    intro g hg_q hg_comm
    let t : E := g 1
    have hg_eq : g = LinearMap.mulLeft K t := by
      ext a
      have ha := congrArg (fun f : E →ₗ[K] E => f 1) (hg_comm a)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at ha
      change g a = t * a
      rw [ha, mul_comm]
    refine ⟨t, ?_, hg_eq⟩
    have hg_pol : ∀ x y : E, q.polarBilin (g x) (g y) = q.polarBilin x y := by
      intro x y
      change q (g x + g y) - q (g x) - q (g y) = q (x + y) - q x - q y
      rw [← map_add g, hg_q, hg_q, hg_q]
    have htr0 : ∀ z : E, Algebra.trace K E (((lam : E) * (t * τ t - 1)) * z) = 0 := by
      intro z
      have hy := hg_pol 1 (τ z)
      rw [hg_eq] at hy
      simp only [LinearMap.mulLeft_apply, mul_one] at hy
      rw [weilQuadForm_polarBilin_apply τ hτ (lam : E) hlam t (t * τ z),
        weilQuadForm_polarBilin_apply τ hτ (lam : E) hlam 1 (τ z), map_mul τ, hτ z] at hy
      have hy' : Algebra.trace K E ((lam : E) * (t * (τ t * z))) =
          Algebra.trace K E ((lam : E) * (1 * z)) :=
        mul_left_cancel₀ h2 hy
      have hsub := sub_eq_zero.mpr hy'
      rw [← map_sub] at hsub
      convert hsub using 2
      ring
    have hlam0 : (lam : E) * (t * τ t - 1) = 0 := hetale _ htr0
    have hdiff0 : t * τ t - 1 = 0 := by
      calc t * τ t - 1
          = ((lam⁻¹ : Eˣ) : E) * ((lam : E) * (t * τ t - 1)) := by
              rw [← mul_assoc, lam.inv_mul, one_mul]
        _ = 0 := by rw [hlam0, mul_zero]
    exact sub_eq_zero.mp hdiff0

/-- In the odd case `n % 2 = 1`, the orthogonal 1-dimensional complement `V₀` is isometric to
`(K, c * z^2)` for some nonzero `c ∈ K`. -/
private lemma odd_line_isometry {K : Type} [Field K] [NeZero (2 : K)] {n : ℕ}
    (a : Fin n → K) (ha : ∀ i, a i ≠ 0)
    (V₀ W : Submodule K (Fin n → K))
    (hcompl : IsCompl V₀ W)
    (horth : ∀ v ∈ V₀, ∀ w ∈ W, (diagForm a).polarBilin v w = 0)
    (hdimV₀ : Module.finrank K V₀ = n % 2) :
    n % 2 = 1 →
      ∃ (c : K) (ψ : K ≃ₗ[K] V₀), c ≠ 0 ∧ ∀ z : K, (diagForm a) (ψ z) = c * z ^ 2 := by
  intro hr
  set q := diagForm a
  set B := q.polarBilin
  have hdimV₀_eq : Module.finrank K V₀ = 1 := hdimV₀.trans hr
  let b0 := Module.finBasisOfFinrankEq K V₀ hdimV₀_eq
  let w₀ : V₀ := b0 0
  have hw₀_ne : (w₀ : Fin n → K) ≠ 0 := fun h0 => b0.ne_zero 0 (Subtype.ext h0)
  let c : K := q (w₀ : Fin n → K)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hw₀_ne
    apply diagForm_polarBilin_nondeg a ha
    intro v
    have hdecomp : v ∈ V₀ ⊔ W := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨v0, hv0, w, hw, rfl⟩ := Submodule.mem_sup.mp hdecomp
    rw [map_add, horth (w₀ : Fin n → K) w₀.2 w hw, add_zero]
    have hv0_eq : (⟨v0, hv0⟩ : V₀) = (b0.repr ⟨v0, hv0⟩ 0) • w₀ := by
      have := b0.sum_repr ⟨v0, hv0⟩
      simpa [Fin.sum_univ_one] using this.symm
    have hv0_val : v0 = (b0.repr ⟨v0, hv0⟩ 0) • (w₀ : Fin n → K) :=
      congrArg Subtype.val hv0_eq
    rw [hv0_val, map_smul, smul_eq_mul]
    have hBww : B (w₀ : Fin n → K) (w₀ : Fin n → K) = 0 := by
      change q ((w₀ : Fin n → K) + (w₀ : Fin n → K)) - q (w₀ : Fin n → K) -
        q (w₀ : Fin n → K) = 0
      have h2w : (w₀ : Fin n → K) + (w₀ : Fin n → K) = (2 : K) • (w₀ : Fin n → K) :=
        (two_smul K _).symm
      rw [h2w, QuadraticMap.map_smul, smul_eq_mul]
      change 2 * 2 * c - c - c = 0
      rw [hc0]; ring
    rw [hBww, mul_zero]
  let ψ : K ≃ₗ[K] V₀ := LinearEquiv.ofBijective
    { toFun := fun z => z • w₀
      map_add' := fun x y => add_smul x y w₀
      map_smul' := fun x y => by simp [smul_smul] }
    (by
      constructor
      · intro x y hxy
        have : (x - y) • (w₀ : Fin n → K) = 0 := by
          have := congrArg Subtype.val hxy
          change x • (w₀ : Fin n → K) = y • (w₀ : Fin n → K) at this
          rwa [sub_smul, sub_eq_zero]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw₀_ne)
      · intro v
        refine ⟨b0.repr v 0, ?_⟩
        have := b0.sum_repr v
        simpa [Fin.sum_univ_one, w₀] using this)
  refine ⟨c, ψ, hc_ne, fun z => ?_⟩
  change q (z • (w₀ : Fin n → K)) = c * z ^ 2
  rw [QuadraticMap.map_smul, smul_eq_mul]
  ring

/-- Standalone `Module E W` induced by `eES : E ≃ₐ[K] S` for `S ⊂ End_K(W)`. -/
private def moduleOfAlgEquiv {K E W : Type} [Field K] [CommRing E] [Algebra K E]
    [AddCommGroup W] [Module K W] (S : Subalgebra K (W →ₗ[K] W)) (eES : E ≃ₐ[K] S) :
    Module E W :=
  { smul := fun e w => (eES e).1 w
    one_smul := fun w => by change (eES 1).1 w = w; rw [map_one]; rfl
    mul_smul := fun e₁ e₂ w => by change (eES (e₁ * e₂)).1 w = _; rw [map_mul]; rfl
    smul_zero := fun e => map_zero _
    smul_add := fun e x y => map_add _ x y
    add_smul := fun e₁ e₂ w => by change (eES (e₁ + e₂)).1 w = _; rw [map_add]; rfl
    zero_smul := fun w => by change (eES 0).1 w = 0; rw [map_zero]; rfl }

/-- Trace of left multiplication is preserved by a `K`-algebra equivalence. -/
private lemma trace_mulLeft_algEquiv {K E S : Type} [Field K] [CommRing E] [Algebra K E]
    [Module.Finite K E] [Semiring S] [Algebra K S] (eES : E ≃ₐ[K] S) (x : E) :
    LinearMap.trace K S (LinearMap.mulLeft K (eES x)) = Algebra.trace K E x := by
  change LinearMap.trace K S (LinearMap.mulLeft K (eES x)) =
    LinearMap.trace K E (LinearMap.mulLeft K x)
  let bE := Module.finBasis K E
  let bS := bE.map eES.toLinearEquiv
  rw [LinearMap.trace_eq_matrix_trace K bS, LinearMap.trace_eq_matrix_trace K bE]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp [LinearMap.toMatrix_apply, bS, Module.Basis.map_apply, Module.Basis.map_repr, ← map_mul]

/-- If `φE : E ≃ₗ[K] W` intertwines left multiplication by `e` with `s` and realizes
`q (φE t) = Tr(lamE * t * τE t)`, then `s ∈ SO(W, q|_W) ↔ e * τE e = 1`. -/
private lemma so_iff_norm_eq_one_of_isom {K E W : Type} [Field K] [NeZero (2 : K)]
    [CommRing E] [Algebra K E] [Module.Finite K E]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (q : QuadraticForm K W)
    (hetaleE : IsEtaleTrace K E)
    (τE : E ≃ₐ[K] E) (hτE_invol : ∀ x : E, τE (τE x) = x)
    (uE : Eˣ) (hτuE : τE (uE : E) = -(uE : E))
    (lamE : E) (hτE_lamE : τE lamE = lamE) (lamEU : Eˣ) (hlamEU : (lamEU : E) = lamE)
    (φE : E ≃ₗ[K] W)
    (hisomE : ∀ t : E, q (φE t) = Algebra.trace K E (lamE * (t * τE t)))
    (s : W →ₗ[K] W) (e : E)
    (hinter : ∀ t : E, s (φE t) = φE (e * t)) :
    ((∀ w : W, q (s w) = q w) ∧ LinearMap.det s = 1) ↔ e * τE e = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hdet_eq : LinearMap.det s = LinearMap.det (LinearMap.mulLeft K e) := by
    have hconj : φE.symm.conj s = LinearMap.mulLeft K e := by
      refine LinearMap.ext fun t => φE.injective ?_
      change φE (φE.symm (s (φE t))) = φE (e * t)
      rw [LinearEquiv.apply_symm_apply, hinter]
    rw [← hconj]
    exact (LinearMap.det_conj s φE.symm).symm
  constructor
  · rintro ⟨hpres, _⟩
    have hq_pres : ∀ t : E,
        weilQuadForm K E τE lamE (e * t) = weilQuadForm K E τE lamE t := by
      intro t
      change Algebra.trace K E (lamE * ((e * t) * τE (e * t))) =
        Algebra.trace K E (lamE * (t * τE t))
      rw [← hisomE (e * t), ← hisomE t, ← hinter t]
      exact hpres (φE t)
    have htr0 : ∀ z : E, Algebra.trace K E ((lamE * (e * τE e - 1)) * z) = 0 := by
      intro z
      have hpol : (weilQuadForm K E τE lamE).polarBilin (e * 1) (e * τE z) =
          (weilQuadForm K E τE lamE).polarBilin 1 (τE z) := by
        change (weilQuadForm K E τE lamE) (e * 1 + e * τE z) -
            (weilQuadForm K E τE lamE) (e * 1) -
            (weilQuadForm K E τE lamE) (e * τE z) =
          (weilQuadForm K E τE lamE) (1 + τE z) -
            (weilQuadForm K E τE lamE) 1 -
            (weilQuadForm K E τE lamE) (τE z)
        rw [← mul_add, hq_pres, hq_pres, hq_pres]
      rw [weilQuadForm_polarBilin_apply τE hτE_invol lamE hτE_lamE,
        weilQuadForm_polarBilin_apply τE hτE_invol lamE hτE_lamE,
        mul_one, map_mul τE, hτE_invol z] at hpol
      have hpol' := mul_left_cancel₀ h2 hpol
      have hsub := sub_eq_zero.mpr hpol'
      rw [← map_sub] at hsub
      convert hsub using 2
      ring
    have hlam0 : lamE * (e * τE e - 1) = 0 := hetaleE _ htr0
    have hdiff0 : e * τE e - 1 = 0 := by
      calc e * τE e - 1
          = ((lamEU⁻¹ : Eˣ) : E) * ((lamEU : E) * (e * τE e - 1)) := by
              rw [← mul_assoc, lamEU.inv_mul, one_mul]
        _ = ((lamEU⁻¹ : Eˣ) : E) * (lamE * (e * τE e - 1)) := by rw [hlamEU]
        _ = 0 := by rw [hlam0, mul_zero]
    exact sub_eq_zero.mp hdiff0
  · intro hnorm
    refine ⟨fun w => ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := φE.surjective w
      rw [hinter t, hisomE (e * t), hisomE t]
      congr 1
      rw [map_mul τE]
      calc lamE * ((e * t) * (τE e * τE t))
          = lamE * ((e * τE e) * (t * τE t)) := by ring
        _ = lamE * (t * τE t) := by rw [hnorm, one_mul]
    · rw [hdet_eq]
      exact det_mulLeft_eq_one_of_norm_eq_one τE hτE_invol uE hτuE e hnorm

/-- Given a cyclic generator `v₀` for `E` acting on `W` with non-degenerate symmetric bilinear
form `B`, there exists a unique `τE`-invariant unit `lamE ∈ E` representing `2⁻¹ * B v₀ (· • v₀)`
via `Algebra.trace K E`. -/
private lemma exists_weil_multiplier {K E W : Type} [Field K] [NeZero (2 : K)]
    [CommRing E] [Algebra K E] [Module.Finite K E]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [Module E W] [IsScalarTower K E W]
    (B : LinearMap.BilinForm K W)
    (hB_symm : ∀ x y : W, B x y = B y x)
    (hB_nd : ∀ w : W, (∀ w' : W, B w w' = 0) → w = 0)
    (hetaleE : IsEtaleTrace K E)
    (τE : E ≃ₐ[K] E) (hτE_invol : ∀ x : E, τE (τE x) = x)
    (hτE_adj : ∀ e : E, ∀ x y : W, B (e • x) y = B x (τE e • y))
    (v₀ : W) (φE : E ≃ₗ[K] W) (hφE : ∀ e : E, φE e = e • v₀) :
    ∃ (lamE muE : E),
      lamE * muE = 1 ∧
      τE lamE = lamE ∧
      ∀ e : E, Algebra.trace K E (lamE * e) = (2 : K)⁻¹ * B v₀ (e • v₀) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  let ℓ : E →ₗ[K] K := {
    toFun := fun e => (2 : K)⁻¹ * B v₀ (e • v₀)
    map_add' := fun x y => by rw [add_smul, map_add, mul_add]
    map_smul' := fun c x => by
      simp only [RingHom.id_apply, smul_eq_mul, smul_assoc, map_smul]; ring
  }
  let traceMap : E →ₗ[K] Module.Dual K E := {
    toFun := fun x => {
      toFun := fun y => Algebra.trace K E (x * y)
      map_add' := fun y z => by rw [mul_add, map_add]
      map_smul' := fun c y => by rw [mul_smul_comm, map_smul, RingHom.id_apply]
    }
    map_add' := fun x y => by ext z; simp [add_mul, map_add]
    map_smul' := fun c x => by ext z; simp [map_smul]
  }
  have htraceMap_inj : Function.Injective traceMap := by
    intro x y hxy
    have hsub : ∀ z : E, Algebra.trace K E ((x - y) * z) = 0 := by
      intro z
      have := congrArg (fun f : Module.Dual K E => f z) hxy
      change Algebra.trace K E (x * z) = Algebra.trace K E (y * z) at this
      rw [sub_mul, map_sub, this, sub_self]
    exact sub_eq_zero.mp (hetaleE (x - y) hsub)
  have htraceMap_surj : Function.Surjective traceMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp htraceMap_inj
  obtain ⟨lamE, hlamE_spec⟩ := htraceMap_surj ℓ
  have hlamE_eq : ∀ e : E, Algebra.trace K E (lamE * e) = (2 : K)⁻¹ * B v₀ (e • v₀) :=
    fun e => congrArg (fun f : Module.Dual K E => f e) hlamE_spec
  have hτE_lamE : τE lamE = lamE := by
    apply sub_eq_zero.mp
    apply hetaleE (τE lamE - lamE)
    intro e
    rw [sub_mul, map_sub]
    have h1 : Algebra.trace K E (τE lamE * e) = Algebra.trace K E (lamE * τE e) := by
      have : τE (lamE * τE e) = τE lamE * e := by rw [map_mul, hτE_invol]
      rw [← this, trace_comp_algEquiv]
    rw [h1, hlamE_eq (τE e), hlamE_eq e]
    have hB : B v₀ (τE e • v₀) = B v₀ (e • v₀) := by rw [← hτE_adj e v₀ v₀, hB_symm]
    rw [hB, sub_self]
  have hlamE_unit : ∃ muE : E, lamE * muE = 1 := by
    have hmul_inj : Function.Injective (LinearMap.mulLeft K lamE) := by
      intro x y hxy
      have hx0 : lamE * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact hxy
      apply sub_eq_zero.mp
      apply φE.injective
      rw [map_zero]
      apply hB_nd (φE (x - y))
      intro w
      obtain ⟨e, he⟩ := φE.surjective w
      rw [← he, hφE e, hφE (x - y), hτE_adj (x - y) v₀ (e • v₀), ← mul_smul]
      have h2' := hlamE_eq (τE (x - y) * e)
      have htr : Algebra.trace K E (lamE * (τE (x - y) * e)) = 0 := by
        have hτ0 : τE (lamE * (x - y)) = 0 := by rw [hx0, map_zero]
        rw [map_mul, hτE_lamE] at hτ0
        rw [← mul_assoc, hτ0, zero_mul, map_zero]
      rw [htr] at h2'
      exact (mul_eq_zero.mp h2'.symm).resolve_left (inv_ne_zero h2)
    exact (LinearMap.injective_iff_surjective.mp hmul_inj) 1
  obtain ⟨muE, hmuE⟩ := hlamE_unit
  exact ⟨lamE, muE, hmuE, hτE_lamE, hlamE_eq⟩

/-- The adjoint map `τ : S →ₗ[K] S` of a non-degenerate symmetric bilinear form `B` on `W`
is an involutive `K`-algebra automorphism of a commutative subalgebra `S ⊂ End_K(W)`. -/
private def adjAlgEquiv {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hB_symm : ∀ x y : V, B x y = B y x)
    (W : Submodule K V) (hB_W_nd : ∀ w ∈ W, (∀ w' ∈ W, B w w' = 0) → w = 0)
    (S : Subalgebra K (W →ₗ[K] W))
    (hScomm : ∀ s t : S, s * t = t * s)
    (τ : S →ₗ[K] S)
    (hτ_adj : ∀ s : S, ∀ x y : W, B ((s : W →ₗ[K] W) x) y = B x ((τ s : W →ₗ[K] W) y)) :
    { τAlg : S ≃ₐ[K] S // (∀ s : S, τAlg s = τ s) ∧ (∀ s : S, τAlg (τAlg s) = s) } := by
  have hS_eq : ∀ s₁ s₂ : S, (∀ w : W, s₁.1 w = s₂.1 w) → s₁ = s₂ :=
    fun _ _ h => Subtype.ext (LinearMap.ext h)
  have hτ_invol : ∀ s : S, τ (τ s) = s := by
    intro s; apply hS_eq; intro x; apply Subtype.ext; apply sub_eq_zero.mp
    apply hB_W_nd (((τ (τ s)).1 x - s.1 x : W) : V) ((τ (τ s)).1 x - s.1 x : W).2
    intro y hy
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply]
    have h1 := hτ_adj (τ s) ⟨y, hy⟩ x
    have h2' := hτ_adj s x ⟨y, hy⟩
    rw [hB_symm ((τ (τ s)).1 x) y, ← h1, hB_symm ((τ s).1 ⟨y, hy⟩) x, h2',
      hB_symm x ((τ s).1 ⟨y, hy⟩), sub_self]
  have hτ_one : τ 1 = 1 := by
    apply hS_eq; intro x; apply Subtype.ext; apply sub_eq_zero.mp
    apply hB_W_nd (((τ 1).1 x - x : W) : V) ((τ 1).1 x - x : W).2
    intro y hy
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, hB_symm ((τ 1).1 x) y,
      ← hτ_adj 1 ⟨y, hy⟩ x]
    change B y x - B x y = 0
    rw [hB_symm y x, sub_self]
  have hτ_mul : ∀ s t : S, τ (s * t) = τ s * τ t := by
    intro s t; apply hS_eq; intro x; apply Subtype.ext; apply sub_eq_zero.mp
    apply hB_W_nd (((τ (s * t)).1 x - (τ s * τ t).1 x : W) : V)
      ((τ (s * t)).1 x - (τ s * τ t).1 x : W).2
    intro y hy
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, hB_symm ((τ (s * t)).1 x) y,
      ← hτ_adj (s * t) ⟨y, hy⟩ x]
    have hst : B ((s * t).1 ⟨y, hy⟩) x = B ((τ s * τ t).1 x) y := by
      calc B ((s * t).1 ⟨y, hy⟩) x
          = B ((t.1 ⟨y, hy⟩ : W) : V) ((τ s).1 x) := hτ_adj s (t.1 ⟨y, hy⟩) x
        _ = B y (((τ t).1 ((τ s).1 x) : W) : V) := hτ_adj t ⟨y, hy⟩ ((τ s).1 x)
        _ = B ((τ t * τ s).1 x) y := hB_symm _ _
        _ = B ((τ s * τ t).1 x) y := by rw [hScomm (τ t) (τ s)]
    rw [hst, sub_self]
  exact ⟨{
    toFun := τ
    invFun := τ
    left_inv := hτ_invol
    right_inv := hτ_invol
    map_mul' := hτ_mul
    map_add' := map_add τ
    commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, map_smul, hτ_one]
  }, fun _ => rfl, hτ_invol⟩

/-- Wrapper around `so_iff_norm_eq_one_of_isom` tailored to `eES : E ≃ₐ[K] S` acting on `W`. -/
private lemma so_iff_of_algEquiv {K E : Type} [Field K] [NeZero (2 : K)]
    [CommRing E] [Algebra K E] [Module.Finite K E] {n : ℕ}
    (q : QuadraticForm K (Fin n → K))
    (W : Submodule K (Fin n → K))
    [Module E W]
    (S : Subalgebra K (W →ₗ[K] W))
    (eES : E ≃ₐ[K] S)
    (hsmul : ∀ (e : E) (w : W), e • w = (eES e).1 w)
    (hetaleE : IsEtaleTrace K E)
    (τAlg : S ≃ₐ[K] S) (τE : E ≃ₐ[K] E)
    (hτE_invol : ∀ x : E, τE (τE x) = x)
    (hτE_to_S : ∀ s : S, eES (τE (eES.symm s)) = τAlg s)
    (uE : Eˣ) (hτuE : τE (uE : E) = -(uE : E))
    (lamE : E) (hτE_lamE : τE lamE = lamE) (lamEU : Eˣ) (hlamEU : (lamEU : E) = lamE)
    (v₀ : W) (φE : E ≃ₗ[K] W) (hφE : ∀ e : E, φE e = e • v₀)
    (hisomE : ∀ e : E, q (φE e) = Algebra.trace K E (lamE * (e * τE e))) :
    ∀ s : S,
      ((∀ w : W, q ((s : W →ₗ[K] W) w) = q w) ∧ LinearMap.det (s : W →ₗ[K] W) = 1) ↔
        s * τAlg s = 1 := by
  intro s
  let e : E := eES.symm s
  have hnorm_iff : s * τAlg s = 1 ↔ e * τE e = 1 := by
    have hmul : eES (e * τE e) = s * τAlg s :=
      (eES.map_mul e (τE e)).trans (congrArg₂ (· * ·) (eES.apply_symm_apply s) (hτE_to_S s))
    constructor
    · intro h; apply eES.injective; exact hmul.trans (h.trans eES.map_one.symm)
    · intro h; exact hmul.symm.trans ((congrArg eES h).trans eES.map_one)
  rw [hnorm_iff]
  let qW : QuadraticForm K W := q.comp W.subtype
  exact so_iff_norm_eq_one_of_isom qW hetaleE τE hτE_invol uE hτuE lamE hτE_lamE lamEU hlamEU
    φE hisomE (s : W →ₗ[K] W) e (fun t => by
      rw [hφE t, hφE (e * t), hsmul (e * t) v₀, hsmul t v₀, map_mul eES e t,
        show eES e = s from eES.apply_symm_apply s]
      rfl)

/-- Completeness helper with a diamond-free commutative algebra `E` isomorphic to `S` and an
explicit `Module E W` parameter so the kernel never unfolds a `letI` instance. -/
private lemma completeness_of_commRing_mod {K E : Type} [Field K] [NeZero (2 : K)]
    [CommRing E] [Algebra K E] [Module.Finite K E] {n : ℕ}
    (a : Fin n → K) (ha : ∀ i, a i ≠ 0)
    (V₀ W : Submodule K (Fin n → K))
    [Module E W] [IsScalarTower K E W]
    (hcompl : IsCompl V₀ W)
    (horth : ∀ v ∈ V₀, ∀ w ∈ W, (diagForm a).polarBilin v w = 0)
    (hdimV₀ : Module.finrank K V₀ = n % 2)
    (hdimW : Module.finrank K W = 2 * (n / 2))
    (hB_W_nd : ∀ w ∈ W, (∀ w' ∈ W, (diagForm a).polarBilin w w' = 0) → w = 0)
    (S : Subalgebra K (W →ₗ[K] W))
    (eES : E ≃ₐ[K] S)
    (hsmul : ∀ (e : E) (w : W), e • w = (eES e).1 w)
    (hdimE : Module.finrank K E = 2 * (n / 2))
    (hetaleE : IsEtaleTrace K E)
    (τ : S →ₗ[K] S)
    (hτ_adj : ∀ s : S, ∀ x y : W,
      (diagForm a).polarBilin ((s : W →ₗ[K] W) x) y =
      (diagForm a).polarBilin x ((τ s : W →ₗ[K] W) y))
    (huS : ∃ u : S, (∃ v : S, u * v = 1) ∧ τ u + u = 0) :
    ∃ (τAlg : S ≃ₐ[K] S) (lam : S) (φ : S ≃ₗ[K] W),
      (∀ s : S, τAlg s = τ s) ∧
      (∀ s : S, τAlg (τAlg s) = s) ∧
      (∃ mu : S, lam * mu = 1) ∧
      τAlg lam = lam ∧
      (∀ s : S, (diagForm a) (φ s) = LinearMap.trace K S (LinearMap.mulLeft K (lam * (s * τAlg s)))) ∧
      (∀ s t : S, φ (s * t) = (s : W →ₗ[K] W) (φ t)) ∧
      (∀ s : S,
        ((∀ w : W, (diagForm a) ((s : W →ₗ[K] W) w) = (diagForm a) w) ∧
          LinearMap.det (s : W →ₗ[K] W) = 1) ↔
          s * τAlg s = 1) ∧
      (n % 2 = 1 → ∃ (c : K) (ψ : K ≃ₗ[K] V₀), c ≠ 0 ∧ ∀ z : K, (diagForm a) (ψ z) = c * z ^ 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  set q := diagForm a
  set B := q.polarBilin
  have hB_symm : ∀ x y : Fin n → K, B x y = B y x := fun x y => by
    change q (x + y) - q x - q y = q (y + x) - q y - q x
    rw [add_comm x y]; ring
  have hq_eq_half_B : ∀ x : Fin n → K, q x = (2 : K)⁻¹ * B x x := by
    intro x
    have hxx : B x x = (2 : K) * q x := by
      change q (x + x) - q x - q x = 2 * q x
      have h2x : x + x = (2 : K) • x := (two_smul K x).symm
      rw [h2x, QuadraticMap.map_smul, smul_eq_mul]
      ring
    rw [hxx, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  have hS_eq : ∀ s₁ s₂ : S, (∀ w : W, (s₁ : W →ₗ[K] W) w = (s₂ : W →ₗ[K] W) w) → s₁ = s₂ :=
    fun _ _ h => Subtype.ext (LinearMap.ext h)
  have hE_faith : ∀ e : E, (∀ w : W, e • w = 0) → e = 0 := by
    intro e he
    apply eES.injective
    rw [map_zero]
    exact hS_eq (eES e) 0 fun w => (hsmul e w).symm.trans (he w)
  -- `τ` is an involutive `K`-algebra automorphism of `S`.
  have hScomm_pair : ∀ s t : S, s * t = t * s := fun s t => by
    apply eES.symm.injective; rw [map_mul, map_mul, mul_comm]
  obtain ⟨τAlg, hτAlg_eq, hτ_invol⟩ := adjAlgEquiv B hB_symm W hB_W_nd S hScomm_pair τ hτ_adj
  let τE : E ≃ₐ[K] E := (eES.trans τAlg).trans eES.symm
  have hτE_invol : ∀ x : E, τE (τE x) = x := fun x => by
    change eES.symm (τAlg (eES (eES.symm (τAlg (eES x))))) = x
    rw [eES.apply_symm_apply, hτ_invol, eES.symm_apply_apply]
  have hτE_adj : ∀ e : E, ∀ x y : W, B ((e • x : W) : Fin n → K) y = B x ((τE e • y : W) : Fin n → K) :=
    fun e x y => by
      rw [hsmul e x, hsmul (τE e) y]
      have hτEe : eES (τE e) = τ (eES e) := by
        change eES (eES.symm (τAlg (eES e))) = τ (eES e)
        rw [eES.apply_symm_apply, hτAlg_eq]
      rw [hτEe]
      exact hτ_adj (eES e) x y
  -- Obtain a cyclic generator `v₀ : W` for `E`.
  obtain ⟨v₀, hv₀_bij⟩ := exists_cyclic_generator hE_faith hetaleE (hdimW.trans hdimE.symm)
  let φE : E ≃ₗ[K] W := LinearEquiv.ofBijective
    { toFun := fun e => e • v₀
      map_add' := fun x y => add_smul x y v₀
      map_smul' := fun c x => smul_assoc c x v₀ } hv₀_bij
  let φ : S ≃ₗ[K] W := eES.symm.toLinearEquiv.trans φE
  -- Represent `ℓ e = 2⁻¹ * B v₀ (e • v₀)` by a unique `τE`-invariant unit `lamE ∈ E`.
  let BW : LinearMap.BilinForm K W := B.compl₁₂ W.subtype W.subtype
  obtain ⟨lamE, muE, hmuE, hτE_lamE, hlamE_eq⟩ := exists_weil_multiplier BW
    (fun x y => hB_symm x y)
    (fun w hw => Subtype.ext (hB_W_nd w w.2 fun w' hw' => hw ⟨w', hw'⟩))
    hetaleE τE hτE_invol hτE_adj v₀ φE (fun _ => rfl)
  let lamEU : Eˣ := ⟨lamE, muE, hmuE, by rw [mul_comm]; exact hmuE⟩
  obtain ⟨u0, ⟨v0, huv0⟩, hτu0⟩ := huS
  have huE_mul : eES.symm u0 * eES.symm v0 = 1 :=
    ((eES.symm.map_mul u0 v0).symm).trans ((congrArg eES.symm huv0).trans eES.symm.map_one)
  let uE : Eˣ := ⟨eES.symm u0, eES.symm v0, huE_mul, by rw [mul_comm]; exact huE_mul⟩
  have hτuE : τE (uE : E) = -(uE : E) := eq_neg_of_add_eq_zero_left (by
    change eES.symm (τAlg (eES (eES.symm u0))) + eES.symm u0 = 0
    rw [eES.apply_symm_apply, hτAlg_eq, ← map_add eES.symm, hτu0, map_zero])
  let lam : S := eES lamE
  have hτ_lam : τAlg lam = lam := by
    have h1 := congrArg eES hτE_lamE
    change eES (eES.symm (τAlg (eES lamE))) = eES lamE at h1
    rwa [eES.apply_symm_apply] at h1
  have hlam_unit : ∃ mu : S, lam * mu = 1 :=
    ⟨eES muE, (eES.map_mul lamE muE).symm.trans ((congrArg eES hmuE).trans eES.map_one)⟩
  have hisomE : ∀ e : E, q (φE e) = Algebra.trace K E (lamE * (e * τE e)) := by
    intro e
    change q ((e • v₀ : W) : Fin n → K) = Algebra.trace K E (lamE * (e * τE e))
    rw [hq_eq_half_B, hτE_adj e v₀ (e • v₀)]
    have hmul : (τE e • (e • v₀) : W) = (e * τE e) • v₀ := by
      rw [← mul_smul, mul_comm]
    rw [hmul]
    exact (hlamE_eq (e * τE e)).symm
  have hτE_to_S : ∀ s : S, eES (τE (eES.symm s)) = τAlg s := fun s => by
    change eES (eES.symm (τAlg (eES (eES.symm s)))) = τAlg s
    rw [eES.apply_symm_apply, eES.apply_symm_apply]
  have hisom : ∀ s : S,
      q (φ s) = LinearMap.trace K S (LinearMap.mulLeft K (lam * (s * τAlg s))) := by
    intro s
    have hs : lam * (s * τAlg s) = eES (lamE * (eES.symm s * τE (eES.symm s))) :=
      ((eES.map_mul lamE _).trans (congrArg (lam * ·)
        ((eES.map_mul (eES.symm s) _).trans
          (congrArg₂ (· * ·) (eES.apply_symm_apply s) (hτE_to_S s))))).symm
    have htr := trace_mulLeft_algEquiv eES (lamE * (eES.symm s * τE (eES.symm s)))
    rw [hs]
    exact (hisomE (eES.symm s)).trans htr.symm
  have hintertwine : ∀ s t : S, φ (s * t) = (s : W →ₗ[K] W) (φ t) := by
    intro s t
    change eES.symm (s * t) • v₀ = (s : W →ₗ[K] W) (eES.symm t • v₀)
    rw [hsmul (eES.symm (s * t)) v₀, hsmul (eES.symm t) v₀, eES.apply_symm_apply,
      eES.apply_symm_apply]
    rfl
  have hSO_iff := so_iff_of_algEquiv q W S eES hsmul hetaleE τAlg τE hτE_invol hτE_to_S
    uE hτuE lamE hτE_lamE lamEU rfl v₀ φE (fun _ => rfl) hisomE
  exact ⟨τAlg, lam, φ, hτAlg_eq, hτ_invol, hlam_unit, hτ_lam, hisom, hintertwine, hSO_iff,
    odd_line_isometry a ha V₀ W hcompl horth hdimV₀⟩

/-- A lightweight type wrapper so we can attach a `CommRing` instance to a commutative
`Subalgebra` without creating a typeclass diamond with its inherited `Ring` instance. -/
private structure CommCopy (α : Type) where
  val : α

/-- Standalone `CommRing` structure on `CommCopy S` to keep `completeness_proof` fast. -/
private def commCopyCommRing {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
    (S : Subalgebra K (W →ₗ[K] W)) (hScomm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) :
    CommRing (CommCopy S) :=
  { add := fun x y => ⟨x.val + y.val⟩
    zero := ⟨0⟩
    neg := fun x => ⟨⟨-x.val.1, S.neg_mem x.val.2⟩⟩
    sub := fun x y => ⟨⟨x.val.1 - y.val.1, S.sub_mem x.val.2 y.val.2⟩⟩
    nsmul := fun k x => ⟨k • x.val⟩
    zsmul := fun k x => ⟨⟨k • x.val.1, S.zsmul_mem x.val.2 k⟩⟩
    mul := fun x y => ⟨x.val * y.val⟩
    one := ⟨1⟩
    npow := fun k x => ⟨x.val ^ k⟩
    natCast := fun k => ⟨k⟩
    intCast := fun k => ⟨⟨(k : W →ₗ[K] W), S.intCast_mem k⟩⟩
    add_assoc := fun x y z => congrArg CommCopy.mk (add_assoc x.val y.val z.val)
    zero_add := fun x => congrArg CommCopy.mk (zero_add x.val)
    add_zero := fun x => congrArg CommCopy.mk (add_zero x.val)
    nsmul_zero := fun x => congrArg CommCopy.mk (zero_smul ℕ x.val)
    nsmul_succ := fun k x => congrArg CommCopy.mk (succ_nsmul x.val k)
    zsmul_zero' := fun x => congrArg CommCopy.mk (Subtype.ext (zero_smul ℤ x.val.1))
    zsmul_succ' := fun k x => congrArg CommCopy.mk (Subtype.ext (SubNegMonoid.zsmul_succ' k x.val.1))
    zsmul_neg' := fun k x => congrArg CommCopy.mk (Subtype.ext (SubNegMonoid.zsmul_neg' k x.val.1))
    neg_add_cancel := fun x => congrArg CommCopy.mk (Subtype.ext (neg_add_cancel x.val.1))
    add_comm := fun x y => congrArg CommCopy.mk (add_comm x.val y.val)
    sub_eq_add_neg := fun x y => congrArg CommCopy.mk (Subtype.ext (sub_eq_add_neg x.val.1 y.val.1))
    left_distrib := fun x y z => congrArg CommCopy.mk (mul_add x.val y.val z.val)
    right_distrib := fun x y z => congrArg CommCopy.mk (add_mul x.val y.val z.val)
    zero_mul := fun x => congrArg CommCopy.mk (zero_mul x.val)
    mul_zero := fun x => congrArg CommCopy.mk (mul_zero x.val)
    mul_assoc := fun x y z => congrArg CommCopy.mk (mul_assoc x.val y.val z.val)
    one_mul := fun x => congrArg CommCopy.mk (one_mul x.val)
    mul_one := fun x => congrArg CommCopy.mk (mul_one x.val)
    npow_zero := fun x => congrArg CommCopy.mk (pow_zero x.val)
    npow_succ := fun k x => congrArg CommCopy.mk (pow_succ x.val k)
    natCast_zero := congrArg CommCopy.mk Nat.cast_zero
    natCast_succ := fun k => congrArg CommCopy.mk (Nat.cast_succ k)
    intCast_ofNat := fun k => congrArg CommCopy.mk (Subtype.ext (Int.cast_natCast k))
    intCast_negSucc := fun k => congrArg CommCopy.mk (Subtype.ext (Int.cast_negSucc k))
    mul_comm := fun x y => congrArg CommCopy.mk (Subtype.ext (hScomm x.val.1 x.val.2 y.val.1 y.val.2)) }

/-- Standalone `Algebra` structure on `CommCopy S`. -/
private def commCopyAlgebra {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
    (S : Subalgebra K (W →ₗ[K] W)) (hScomm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) :
    @Algebra K (CommCopy S) _ (commCopyCommRing S hScomm).toSemiring :=
  letI : CommRing (CommCopy S) := commCopyCommRing S hScomm
  { algebraMap := {
      toFun := fun c => ⟨algebraMap K S c⟩
      map_one' := congrArg CommCopy.mk (map_one _)
      map_mul' := fun c d => congrArg CommCopy.mk (map_mul _ c d)
      map_zero' := congrArg CommCopy.mk (map_zero _)
      map_add' := fun c d => congrArg CommCopy.mk (map_add _ c d)
    }
    smul := fun c x => ⟨c • x.val⟩
    commutes' := fun c x => congrArg CommCopy.mk (Algebra.commutes c x.val)
    smul_def' := fun c x => congrArg CommCopy.mk (Algebra.smul_def c x.val) }

/-- Completeness part of Weil's classification. -/
private lemma completeness_proof (K : Type) [Field K] [NeZero (2 : K)] {n : ℕ}
    (a : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    Completeness K a := by
  intro V₀ W hcompl horth hdimV₀ hdimW hB_W_nd S hScomm hdimS hetaleS τ hτ_adj huS
  letI : CommRing (CommCopy S) := commCopyCommRing S hScomm
  letI : Algebra K (CommCopy S) := commCopyAlgebra S hScomm
  let eES : CommCopy S ≃ₐ[K] S := {
    toFun := CommCopy.val
    invFun := CommCopy.mk
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun c => by dsimp [algebraMap, Algebra.algebraMap, commCopyAlgebra]; rfl
  }
  haveI : Module.Finite K S :=
    Module.Finite.of_injective S.val.toLinearMap Subtype.val_injective
  haveI : Module.Finite K (CommCopy S) :=
    Module.Finite.equiv eES.symm.toLinearEquiv
  have hdimE : Module.finrank K (CommCopy S) = 2 * (n / 2) := by
    rw [eES.toLinearEquiv.finrank_eq, hdimS]
  have hetaleE : IsEtaleTrace K (CommCopy S) := by
    intro x hx
    apply eES.injective; rw [map_zero]
    apply hetaleS x.val
    intro t
    have htr := hx ⟨t⟩
    exact (trace_mulLeft_algEquiv eES (x * ⟨t⟩)).trans htr
  letI : Module (CommCopy S) W := moduleOfAlgEquiv S eES
  haveI : IsScalarTower K (CommCopy S) W := ⟨fun c e w => by
    change (eES (c • e)).1 w = c • (eES e).1 w
    rw [map_smul eES]; rfl⟩
  exact completeness_of_commRing_mod a ha V₀ W hcompl horth hdimV₀ hdimW hB_W_nd S eES
    (fun _ _ => rfl) hdimE hetaleE τ hτ_adj huS

end OMA.S_mo_489842.Proof

theorem OMA.solution : type_of% @OMA.S_mo_489842.main := by
  intro K _ _ n _ a ha
  exact ⟨OMA.S_mo_489842.Proof.soundness_proof K (n / 2),
    OMA.S_mo_489842.Proof.completeness_proof K a ha⟩
