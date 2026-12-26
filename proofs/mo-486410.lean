import OMAStatements.S_mo_486410

open OMA.S_mo_486410

section Helpers

/-! ### Part 1: Vertex-independence of `π₀` augmentation -/

private def simplexEdge (m : ℕ) (i j : Fin (m + 1)) (h : i ≤ j) : Fin 2 →o Fin (m + 1) where
  toFun := fun t => if t = 0 then i else j
  monotone' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

private lemma pi0Aug_vertex_eq {k : Type} [CommRing k] (A : SimplicialCommAlgebra k)
    (m : ℕ) (i : Fin (m + 1)) (x : A.obj m) :
    Ideal.Quotient.mk (pi0Ideal A) (A.map (simplexVertex m i) x) = pi0Aug A m x := by
  have h0i : (0 : Fin (m + 1)) ≤ i := Fin.zero_le i
  let e : Fin 2 →o Fin (m + 1) := simplexEdge m 0 i h0i
  have h1 : e.comp face1 = simplexVertex m 0 := by
    ext t; fin_cases t; rfl
  have h0 : e.comp face0 = simplexVertex m i := by
    ext t; fin_cases t; rfl
  change Ideal.Quotient.mk (pi0Ideal A) (A.map (simplexVertex m i) x) =
    Ideal.Quotient.mk (pi0Ideal A) (A.map (simplexVertex m 0) x)
  rw [Ideal.Quotient.eq]
  refine ⟨A.map e x, ?_⟩
  rw [← A.map_comp, ← A.map_comp, h0, h1]

private lemma pi0Aug_map {k : Type} [CommRing k] (A : SimplicialCommAlgebra k)
    (m n : ℕ) (θ : Fin (n + 1) →o Fin (m + 1)) (x : A.obj m) :
    pi0Aug A n (A.map θ x) = pi0Aug A m x := by
  have hcomp : θ.comp (simplexVertex n 0) = simplexVertex m (θ 0) := by
    ext t; fin_cases t; rfl
  change Ideal.Quotient.mk (pi0Ideal A) (A.map (simplexVertex n 0) (A.map θ x)) = pi0Aug A m x
  rw [← A.map_comp, hcomp]
  exact pi0Aug_vertex_eq A m (θ 0) x

/-! ### Part 2: Derived principal opens `D(f)^{der}(A)` -/

private lemma derivedOpen_map {k : Type} [CommRing k] {n : ℕ} (f : MvPolynomial (Fin n) k)
    (A : SimplicialCommAlgebra k) {m l : ℕ} (θ : Fin (l + 1) →o Fin (m + 1))
    (x : Fin n → A.obj m) (hx : x ∈ derivedOpen f A m) :
    (fun i => A.map θ (x i)) ∈ derivedOpen f A l := by
  show (fun i => pi0Aug A l (A.map θ (x i))) ∈ classicalOpen f (Pi0 A)
  have heq : (fun i => pi0Aug A l (A.map θ (x i))) = (fun i => pi0Aug A m (x i)) := by
    ext i
    exact pi0Aug_map A m l θ (x i)
  rw [heq]
  exact hx

private lemma derivedOpen_union_components {k : Type} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (A : SimplicialCommAlgebra k) (h : Fin n → A.obj 1)
    (h1 : (fun i => A.map face1 (h i)) ∈ derivedOpen f A 0) :
    h ∈ derivedOpen f A 1 := by
  show (fun i => pi0Aug A 1 (h i)) ∈ classicalOpen f (Pi0 A)
  have heq : (fun i => pi0Aug A 1 (h i)) = (fun i => pi0Aug A 0 (A.map face1 (h i))) := by
    ext i
    exact (pi0Aug_map A 1 0 face1 (h i)).symm
  rw [heq]
  exact h1

private lemma derivedOpen_simplicialRel_iff {k : Type} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (A : SimplicialCommAlgebra k)
    (x y : derivedOpen f A 0) :
    simplicialRel A (derivedOpen f A) x y ↔
      (fun i => pi0Aug A 0 (x.1 i)) = (fun i => pi0Aug A 0 (y.1 i)) := by
  constructor
  · rintro ⟨h, _, hx, hy⟩
    ext i
    have hxi : A.map face1 (h i) = x.1 i := congrFun hx i
    have hyi : A.map face0 (h i) = y.1 i := congrFun hy i
    rw [← hxi, ← hyi, pi0Aug_map, pi0Aug_map]
  · intro heq
    have hsub : ∀ i : Fin n, ∃ u : A.obj 1, A.map face0 u - A.map face1 u = y.1 i - x.1 i := by
      intro i
      have hi : pi0Aug A 0 (x.1 i) = pi0Aug A 0 (y.1 i) := congrFun heq i
      have h0id : simplexVertex 0 0 = OrderHom.id := by ext t; fin_cases t; rfl
      have hq : Ideal.Quotient.mk (pi0Ideal A) (y.1 i) = Ideal.Quotient.mk (pi0Ideal A) (x.1 i) := by
        simpa [pi0Aug, h0id, A.map_id] using hi.symm
      exact Ideal.Quotient.eq.mp hq
    choose u hu using hsub
    let h : Fin n → A.obj 1 := fun i => u i + A.map degen0 (x.1 i - A.map face1 (u i))
    have hd0_s0 : degen0.comp face0 = OrderHom.id := by ext t; fin_cases t; rfl
    have hd1_s0 : degen0.comp face1 = OrderHom.id := by ext t; fin_cases t; rfl
    have hface1 : (fun i => A.map face1 (h i)) = x.1 := by
      ext i
      dsimp only [h]
      rw [map_add, ← A.map_comp, hd1_s0, A.map_id]
      ring
    have hface0 : (fun i => A.map face0 (h i)) = y.1 := by
      ext i
      dsimp only [h]
      rw [map_add, ← A.map_comp, hd0_s0, A.map_id]
      linear_combination hu i
    refine ⟨h, ?_, hface1, hface0⟩
    apply derivedOpen_union_components f A h
    rw [hface1]
    exact x.2

private lemma classicalOpen_equiv_localization_algHom {k : Type} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (R : Type) [CommRing R] [Algebra k R] :
    Nonempty (classicalOpen f R ≃ (Localization.Away f →ₐ[k] R)) := by
  refine ⟨{
    toFun := fun x =>
      IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := MvPolynomial.aeval x.1)
        (by
          rintro ⟨_, m, rfl⟩
          simp only [map_pow]
          exact x.2.pow m)
    invFun := fun φ =>
      ⟨fun i => φ (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f) (MvPolynomial.X i)), by
        change IsUnit (MvPolynomial.aeval
          (fun i => φ (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f) (MvPolynomial.X i))) f)
        have hcomp : MvPolynomial.aeval
            (fun i => φ (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f) (MvPolynomial.X i))) =
            φ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (Localization.Away f)) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp
        rw [hcomp]
        change IsUnit (φ (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f) f))
        exact (IsLocalization.Away.algebraMap_isUnit f).map φ⟩
    left_inv := fun x => by
      ext i
      simp
    right_inv := fun φ => by
      apply IsLocalization.algHom_ext (Submonoid.powers f)
      apply MvPolynomial.algHom_ext
      intro i
      change IsLocalization.lift _
        (algebraMap (MvPolynomial (Fin n) k) (Localization.Away f) (MvPolynomial.X i)) = _
      rw [IsLocalization.lift_eq]
      simp
      rfl
  }⟩

private lemma derivedOpen_const {k : Type} [CommRing k] {n : ℕ} (f : MvPolynomial (Fin n) k)
    (R : Type) [CommRing R] [Algebra k R] (m : ℕ) (x : Fin n → R) :
    x ∈ derivedOpen f (constSimplicialAlgebra k R) m ↔ x ∈ classicalOpen f R := by
  let A := constSimplicialAlgebra k R
  have hI_bot : pi0Ideal A = ⊥ := by
    ext r
    simp only [pi0Ideal, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Submodule.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      exact sub_self _
    · rintro rfl
      exact ⟨0, sub_self _⟩
  have hmk_inj : Function.Injective (Ideal.Quotient.mk (pi0Ideal A)) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, hI_bot]
  have hmk_surj : Function.Surjective (Ideal.Quotient.mk (pi0Ideal A)) :=
    Ideal.Quotient.mk_surjective
  let e : R ≃ₐ[k] Pi0 A := AlgEquiv.ofBijective (Ideal.Quotient.mkₐ k (pi0Ideal A)) ⟨hmk_inj, hmk_surj⟩
  have haug : ∀ r : R, pi0Aug A m r = e r := fun _ => rfl
  have haeval : MvPolynomial.aeval (fun i => pi0Aug A m (x i)) f = e (MvPolynomial.aeval x f) := by
    have hcomp : MvPolynomial.aeval (fun i => e (x i)) = e.toAlgHom.comp (MvPolynomial.aeval x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    simpa [haug] using congrFun (congrArg DFunLike.coe hcomp) f
  show IsUnit (MvPolynomial.aeval (fun i => pi0Aug A m (x i)) f) ↔ IsUnit (MvPolynomial.aeval x f)
  rw [haeval]
  exact ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩

/-! ### Part 3: Derived `G_m = GL₁(A)` and equivariance on unimodular rows -/

private lemma derivedGL1_props {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) :
    (∀ m, (1 : A.obj m) ∈ derivedGL1 A m) ∧
    (∀ m (x y : A.obj m), x ∈ derivedGL1 A m → y ∈ derivedGL1 A m → x * y ∈ derivedGL1 A m) ∧
    (∀ m (x : A.obj m), IsUnit x → x ∈ derivedGL1 A m) ∧
    (∀ {m l : ℕ} (θ : Fin (l + 1) →o Fin (m + 1)) (x : A.obj m),
      x ∈ derivedGL1 A m → A.map θ x ∈ derivedGL1 A l) ∧
    (∀ m (u : A.obj m) (n : ℕ) (a : Fin (n + 1) → A.obj m),
      u ∈ derivedGL1 A m →
      ((fun i => pi0Aug A m (u * a i)) ∈ unimodular n ↔
        (fun i => pi0Aug A m (a i)) ∈ unimodular n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    show IsUnit (pi0Aug A m 1)
    rw [map_one]
    exact isUnit_one
  · intro m x y hx hy
    show IsUnit (pi0Aug A m (x * y))
    rw [map_mul]
    exact hx.mul hy
  · intro m x hx
    exact hx.map (pi0Aug A m)
  · intro m l θ x hx
    show IsUnit (pi0Aug A l (A.map θ x))
    rw [pi0Aug_map]
    exact hx
  · intro m u n a hu
    rcases hu with ⟨u', hu'⟩
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨fun i => (u' : Pi0 A) * b i, ?_⟩
      simpa only [map_mul, ← hu', mul_assoc, mul_left_comm, mul_comm] using hb
    · rintro ⟨b, hb⟩
      refine ⟨fun i => (u'⁻¹ : (Pi0 A)ˣ) * b i, ?_⟩
      have h1 : ∀ i, pi0Aug A m (u * a i) * ((u'⁻¹ : (Pi0 A)ˣ) * b i) = pi0Aug A m (a i) * b i := by
        intro i
        rw [map_mul, ← hu']
        calc (u' : Pi0 A) * pi0Aug A m (a i) * ((u'⁻¹ : (Pi0 A)ˣ) * b i)
            = ((u' : Pi0 A) * (u'⁻¹ : (Pi0 A)ˣ)) * (pi0Aug A m (a i) * b i) := by ring
          _ = 1 * (pi0Aug A m (a i) * b i) := by rw [Units.mul_inv]
          _ = pi0Aug A m (a i) * b i := one_mul _
      simpa only [h1] using hb

/-! ### Part 4: Nilpotent thickenings `A → A / I` -/

private lemma isUnit_iff_mk_of_nilpotent {A : Type} [CommRing A] (I : Ideal A)
    (hnil : ∀ z ∈ I, IsNilpotent z) (x : A) :
    IsUnit x ↔ IsUnit (Ideal.Quotient.mk I x) := by
  constructor
  · intro hx
    exact hx.map (Ideal.Quotient.mk I)
  · rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (A ⧸ I)ˣ) : A ⧸ I)
    have h1 : Ideal.Quotient.mk I (x * y) = 1 := by
      rw [map_mul, ← hu, hy, Units.mul_inv]
    have hmem : 1 - x * y ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
    have hz : IsNilpotent (1 - x * y) := hnil _ hmem
    have hunit : IsUnit (1 - (1 - x * y)) := by
      have hneg : IsNilpotent (-(1 - x * y)) := hz.neg
      simpa [sub_eq_add_neg] using hneg.isUnit_one_add
    have hxy : IsUnit (x * y) := by simpa [sub_sub_cancel] using hunit
    exact isUnit_of_mul_isUnit_left hxy

private lemma nilpotent_thickening_pullbacks {k : Type} [CommRing k]
    (A : Type) [CommRing A] [Algebra k A] (I : Ideal A)
    (hnil : ∀ z ∈ I, IsNilpotent z) :
    (∀ x : A, IsUnit x ↔ IsUnit (Ideal.Quotient.mk I x)) ∧
    (∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) A),
      IsUnit M ↔ IsUnit (M.map (Ideal.Quotient.mk I))) ∧
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) k) (x : Fin n → A),
      x ∈ classicalOpen f A ↔
        (fun i => Ideal.Quotient.mk I (x i)) ∈ classicalOpen f (A ⧸ I)) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) → A),
      a ∈ unimodular n ↔ (fun i => Ideal.Quotient.mk I (a i)) ∈ unimodular n) := by
  refine ⟨isUnit_iff_mk_of_nilpotent I hnil, ?_, ?_, ?_⟩
  · intro r M
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_mk_of_nilpotent I hnil M.det, RingHom.map_det, RingHom.mapMatrix_apply]
  · intro n f x
    show IsUnit (MvPolynomial.aeval x f) ↔
      IsUnit (MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (x i)) f)
    have haeval : MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (x i)) f =
        Ideal.Quotient.mk I (MvPolynomial.aeval x f) := by
      have hcomp : MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (x i)) =
          (Ideal.Quotient.mkₐ k I).comp (MvPolynomial.aeval x) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      exact congrFun (congrArg DFunLike.coe hcomp) f
    rw [haeval]
    exact isUnit_iff_mk_of_nilpotent I hnil (MvPolynomial.aeval x f)
  · intro n a
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨fun i => Ideal.Quotient.mk I (b i), ?_⟩
      have hmap := congrArg (Ideal.Quotient.mk I) hb
      simpa only [map_sum, map_mul, map_one] using hmap
    · rintro ⟨b', hb'⟩
      have hchoose : ∀ i : Fin (n + 1), ∃ b : A, Ideal.Quotient.mk I b = b' i :=
        fun i => Ideal.Quotient.mk_surjective (b' i)
      choose b hb using hchoose
      have hsum_mk : Ideal.Quotient.mk I (∑ i : Fin (n + 1), a i * b i) = 1 := by
        simpa only [map_sum, map_mul, hb] using hb'
      have hunit : IsUnit (∑ i : Fin (n + 1), a i * b i) := by
        rw [isUnit_iff_mk_of_nilpotent I hnil, hsum_mk]
        exact isUnit_one
      rcases hunit with ⟨u, hu⟩
      refine ⟨fun i => b i * (u⁻¹ : Aˣ), ?_⟩
      calc ∑ i : Fin (n + 1), a i * (b i * (u⁻¹ : Aˣ))
          = (∑ i : Fin (n + 1), a i * b i) * (u⁻¹ : Aˣ) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _; ring
        _ = (u : A) * (u⁻¹ : Aˣ) := by rw [hu]
        _ = 1 := Units.mul_inv u

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_486410.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A m n θ x
    exact pi0Aug_map A m n θ x
  · intro k _ n f A
    exact ⟨derivedOpen_map f A,
           derivedOpen_union_components f A,
           derivedOpen_simplicialRel_iff f A,
           classicalOpen_equiv_localization_algHom f (Pi0 A)⟩
  · intro k _ n f R _ _ m x
    exact derivedOpen_const f R m x
  · intro k _ A
    exact derivedGL1_props A
  · intro k _ A _ _ I hnil
    exact nilpotent_thickening_pullbacks A I hnil
