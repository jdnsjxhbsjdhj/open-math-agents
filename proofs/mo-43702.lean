import OMAStatements.S_mo_43702

/-!
# Proof of MO 43702: Integral Shafarevich-Tate set of `GL_n(O_{\bar{K}})`

Proves that for every number field `K` and every `n ≥ 1` (in particular `n = 2`),
the integral Shafarevich-Tate set `III^{int}(GL_n)` is in canonical bijection with
the ideal class group `Cl(K)`, compatibly with the determinant map `GL_n → GL_1`
and the abelian group law on `III^{int}(GL_1)`.
-/

namespace Mo43702Proof

open OMA.S_mo_43702 NumberField IsDedekindDomain

noncomputable section

/-! ### Module 1: Galois actions, equivalence relation, and fixed-field lemmas -/

lemma withZero_pos_of_ne_zero {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) : 0 < a :=
  bot_lt_iff_ne_bot.mpr ha

lemma withZero_div_le_one_iff {a b : WithZero (Multiplicative ℤ)} (hb : b ≠ 0) :
    a / b ≤ 1 ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_left h b
    rw [div_mul_cancel₀ a hb, one_mul] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_left h b⁻¹
    rw [mul_inv_cancel₀ hb, ← div_eq_mul_inv] at h1
    exact h1

lemma withZero_div_le_iff {a b c : WithZero (Multiplicative ℤ)} (hb : b ≠ 0) :
    a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_left h b
    rw [div_mul_cancel₀ a hb] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_left h b⁻¹
    rw [mul_inv_cancel_right₀ hb, ← div_eq_mul_inv] at h1
    exact h1

lemma valuedAdicCompletion_algebraMap {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k

lemma normalizedFactors_prime_pow {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ n) =
      Multiset.replicate n v.asIdeal := by
  rw [UniqueFactorizationMonoid.normalizedFactors_pow]
  have hirr : Irreducible v.asIdeal := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr]
  have hnorm : normalize v.asIdeal = v.asIdeal := by
    rcases normalize_associated v.asIdeal with ⟨u, hu⟩
    have hu1 : (u : Ideal (𝓞 K)) = 1 :=
      (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
    rw [hu1, mul_one] at hu
    exact hu
  rw [hnorm, Multiset.nsmul_singleton]

lemma associates_count_span_eq_normalizedFactors_count {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) (hr0 : r ≠ 0) :
    (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span ({r} : Set (𝓞 K)))).factors =
      Multiset.count v.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set (𝓞 K)))) := by
  have hI0 : Ideal.span ({r} : Set (𝓞 K)) ≠ ⊥ := by simp [hr0]
  have hiff : ∀ n : ℕ, n ≤ (Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span ({r} : Set (𝓞 K)))).factors ↔
      n ≤ Multiset.count v.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set (𝓞 K)))) := by
    intro n
    have h1 : n ≤ (Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span ({r} : Set (𝓞 K)))).factors ↔ r ∈ v.asIdeal ^ n := by
      rw [← v.intValuation_le_pow_iff_mem r n]
      simp only [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuationDef,
        if_neg hr0]
      rw [WithZero.exp_le_exp]
      omega
    have h2 : r ∈ v.asIdeal ^ n ↔ n ≤ Multiset.count v.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r} : Set (𝓞 K)))) := by
      rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
        UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero n v.ne_bot) hI0,
        normalizedFactors_prime_pow, Multiset.le_iff_count]
      constructor
      · intro h
        have := h v.asIdeal
        rwa [Multiset.count_replicate_self] at this
      · intro h q
        by_cases hq : q = v.asIdeal
        · subst hq; rwa [Multiset.count_replicate_self]
        · simp [Multiset.count_replicate, Ne.symm hq]
    exact h1.trans h2
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

lemma galActGL_one {A F : Type} [CommRing A] [Field F] [Algebra A F] (n : ℕ)
    (U : GL (Fin n) (integralClosure A (AlgebraicClosure F))) :
    galActGL (A := A) (F := F) n 1 U = U := by
  ext i j
  simp [galActGL, restrictGal]

lemma galActGL_mul {A F : Type} [CommRing A] [Field F] [Algebra A F] (n : ℕ)
    (σ τ : Gal(AlgebraicClosure F/F))
    (U : GL (Fin n) (integralClosure A (AlgebraicClosure F))) :
    galActGL (A := A) (F := F) n (σ * τ) U =
      galActGL (A := A) (F := F) n σ (galActGL (A := A) (F := F) n τ U) := by
  ext i j
  simp [galActGL, restrictGal]

lemma cohomologous_equiv (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Equivalence (Cohomologous K n) where
  refl c := ⟨1, fun σ => by simp [map_one]⟩
  symm := by
    rintro c₁ c₂ ⟨U, hU⟩
    refine ⟨U⁻¹, fun σ => ?_⟩
    have h := hU σ
    rw [h]
    simp only [inv_inv, map_inv, mul_assoc]
    group
  trans := by
    rintro c₁ c₂ c₃ ⟨U, hU⟩ ⟨V, hV⟩
    refine ⟨U * V, fun σ => ?_⟩
    rw [hV σ, hU σ, mul_inv_rev, map_mul]
    group

lemma quot_mk_eq_iff (K : Type) [Field K] [NumberField K] (n : ℕ)
    (c₁ c₂ : ContinuousCocycle K n) :
    Quot.mk (Cohomologous K n) c₁ = Quot.mk (Cohomologous K n) c₂ ↔
      Cohomologous K n c₁ c₂ := by
  constructor
  · intro h
    have hgen : Relation.EqvGen (Cohomologous K n) c₁ c₂ := Quot.eq.mp h
    clear h
    induction hgen with
    | rel _ _ hr => exact hr
    | refl _ => exact (cohomologous_equiv K n).refl _
    | symm _ _ _ ih => exact (cohomologous_equiv K n).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (cohomologous_equiv K n).trans ih₁ ih₂
  · exact Quot.sound

lemma cocycle_one {K : Type} [Field K] [NumberField K] {n : ℕ}
    (c : ContinuousCocycle K n) : c.toFun 1 = 1 := by
  have h := c.cocycle' 1 1
  rw [one_mul, galActGL_one] at h
  exact mul_left_cancel (by rw [← h, mul_one])

lemma fixed_all_gal_mem_range {F : Type} [Field F] [CharZero F]
    (x : AlgebraicClosure F)
    (hx : ∀ σ : Gal(AlgebraicClosure F/F), σ x = x) :
    x ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {x}
  let N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F E (AlgebraicClosure F)
  have hfdE : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hfdN : FiniteDimensional F N := inferInstance
  have hxN : x ∈ N :=
    IntermediateField.le_normalClosure E (IntermediateField.subset_adjoin F {x} rfl)
  have hfixN : ∀ τ : Gal(N/F), τ ⟨x, hxN⟩ = ⟨x, hxN⟩ := by
    intro τ
    let σ : Gal(AlgebraicClosure F/F) := τ.liftNormal (AlgebraicClosure F)
    have hcomp : σ x = (τ ⟨x, hxN⟩ : AlgebraicClosure F) :=
      AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) ⟨x, hxN⟩
    exact Subtype.ext (hcomp.symm.trans (hx σ))
  have hmem : (⟨x, hxN⟩ : N) ∈ (⊥ : IntermediateField F N) :=
    (IsGalois.mem_bot_iff_fixed (⟨x, hxN⟩ : N)).mpr hfixN
  rcases IntermediateField.mem_bot.mp hmem with ⟨a, ha⟩
  exact ⟨a, congrArg Subtype.val ha⟩

lemma fixed_fixingSubgroup_mem {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (x : AlgebraicClosure F)
    (hx : ∀ σ ∈ E.fixingSubgroup, σ x = x) :
    x ∈ E := by
  let E' : IntermediateField F (AlgebraicClosure F) :=
    E ⊔ IntermediateField.adjoin F {x}
  let N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F E' (AlgebraicClosure F)
  have hfd_adj : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hfdE' : FiniteDimensional F E' := IntermediateField.finiteDimensional_sup E _
  have hfdN : FiniteDimensional F N := inferInstance
  have hEN : E ≤ N := le_trans le_sup_left (IntermediateField.le_normalClosure E')
  have hxE' : x ∈ E' :=
    (le_sup_right : IntermediateField.adjoin F {x} ≤ E')
      (IntermediateField.subset_adjoin F {x} rfl)
  have hxN : x ∈ N := IntermediateField.le_normalClosure E' hxE'
  let E_in_N : IntermediateField F N :=
    { carrier := {y : N | (y : AlgebraicClosure F) ∈ E}
      mul_mem' := fun ha hb => E.mul_mem ha hb
      one_mem' := E.one_mem
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      algebraMap_mem' := fun r => E.algebraMap_mem r
      inv_mem' := fun {_} ha => E.inv_mem ha }
  have hfix : (⟨x, hxN⟩ : N) ∈ IntermediateField.fixedField E_in_N.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    let σ : Gal(AlgebraicClosure F/F) := τ.liftNormal (AlgebraicClosure F)
    have hσE : σ ∈ E.fixingSubgroup := by
      intro y
      have hyN : (y : AlgebraicClosure F) ∈ N := hEN y.2
      have h1 : σ (y : AlgebraicClosure F) = (τ ⟨y.1, hyN⟩ : AlgebraicClosure F) :=
        AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) ⟨y.1, hyN⟩
      have h2 : τ ⟨y.1, hyN⟩ = ⟨y.1, hyN⟩ := hτ ⟨⟨y.1, hyN⟩, y.2⟩
      exact h1.trans (congrArg Subtype.val h2)
    have hcomp : σ x = (τ ⟨x, hxN⟩ : AlgebraicClosure F) :=
      AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) ⟨x, hxN⟩
    exact Subtype.ext (hcomp.symm.trans (hx σ hσE))
  rw [IsGalois.fixedField_fixingSubgroup] at hfix
  exact hfix

lemma continuousCocycle_exists_normal {K : Type} [Field K] [NumberField K] {n : ℕ}
    (c : ContinuousCocycle K n) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)),
      FiniteDimensional K L ∧ Normal K L ∧
      (∀ σ ∈ L.fixingSubgroup, c.toFun σ = 1) ∧
      (∀ (σ : Gal(AlgebraicClosure K/K)) (i j : Fin n),
        ((c.toFun σ).1 i j : AlgebraicClosure K) ∈ L) := by
  let : TopologicalSpace (GL (Fin n) (GlobalIntegers K)) := ⊥
  have hopen : @IsOpen _ (krullTopology K (AlgebraicClosure K)) (c.toFun ⁻¹' {1}) :=
    c.continuous'.isOpen_preimage {1} trivial
  have hnhds : c.toFun ⁻¹' {1} ∈ @nhds _ (krullTopology K (AlgebraicClosure K)) 1 :=
    hopen.mem_nhds (cocycle_one c)
  rw [krullTopology_mem_nhds_one_iff] at hnhds
  rcases hnhds with ⟨E, hfdE, hEsub⟩
  let L : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K E (AlgebraicClosure K)
  have hfdL : FiniteDimensional K L := inferInstance
  have hnormL : Normal K L := inferInstance
  have hLfix : ∀ σ ∈ L.fixingSubgroup, c.toFun σ = 1 := by
    intro σ hσ
    have hσE : σ ∈ E.fixingSubgroup := fun y =>
      hσ ⟨y.1, IntermediateField.le_normalClosure E y.2⟩
    exact hEsub hσE
  refine ⟨L, hfdL, hnormL, hLfix, fun σ i j => ?_⟩
  apply fixed_fixingSubgroup_mem L
  intro τ hτ
  have hconj : σ⁻¹ * τ * σ ∈ L.fixingSubgroup := by
    intro y
    have hσy : σ y.1 ∈ L := by
      have hcomm : (σ.restrictNormal L y : AlgebraicClosure K) = σ y.1 :=
        AlgEquiv.restrictNormal_commutes σ L y
      rw [← hcomm]
      exact (σ.restrictNormal L y).2
    have h1 : τ (σ y.1) = σ y.1 := hτ ⟨σ y.1, hσy⟩
    change σ.symm (τ (σ y.1)) = y.1
    rw [h1, σ.symm_apply_apply]
  have hL1 : c.toFun (τ * σ) = galActGL (A := ℤ) (F := K) n τ (c.toFun σ) := by
    rw [c.cocycle' τ σ, hLfix τ hτ, one_mul]
  have hL2 : c.toFun (τ * σ) = c.toFun σ := by
    have heq : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
    rw [heq, c.cocycle', hLfix _ hconj, map_one, mul_one]
  have hmat : galActGL (A := ℤ) (F := K) n τ (c.toFun σ) = c.toFun σ := hL1.symm.trans hL2
  exact congrArg (fun M : GL (Fin n) (GlobalIntegers K) => (M.1 i j : AlgebraicClosure K)) hmat

/-! ### Module 2: Non-Abelian Hilbert's Theorem 90 for `GL_n` -/

lemma hilbert90_GL {K : Type} [Field K] [NumberField K] {n : ℕ}
    (c : ContinuousCocycle K n) :
    ∃ M : GL (Fin n) (AlgebraicClosure K),
      ∀ σ : Gal(AlgebraicClosure K/K),
        Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) =
          M⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom M := by
  rcases continuousCocycle_exists_normal c with ⟨L, hfdL, hnormL, hLfix, hLmem⟩
  have : FiniteDimensional K L := hfdL
  have : Normal K L := hnormL
  let liftG (g : Gal(L/K)) : Gal(AlgebraicClosure K/K) := g.liftNormal (AlgebraicClosure K)
  have hlift_eq : ∀ (g : Gal(L/K)) (x : L),
      liftG g (x : AlgebraicClosure K) = (g x : AlgebraicClosure K) :=
    fun g x => AlgEquiv.liftNormal_commutes g (AlgebraicClosure K) x
  have hc_indep : ∀ (σ₁ σ₂ : Gal(AlgebraicClosure K/K)),
      (∀ x : L, σ₁ x.1 = σ₂ x.1) → c.toFun σ₁ = c.toFun σ₂ := by
    intro σ₁ σ₂ h
    have hmem : σ₁⁻¹ * σ₂ ∈ L.fixingSubgroup := by
      intro x
      change σ₁.symm (σ₂ x.1) = x.1
      rw [← h x, σ₁.symm_apply_apply]
    have heq : σ₂ = σ₁ * (σ₁⁻¹ * σ₂) := by group
    rw [heq, c.cocycle', hLfix _ hmem, map_one, mul_one]
  let matL (g : Gal(L/K)) : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i j => ⟨((c.toFun (liftG g)).1 i j : AlgebraicClosure K), hLmem (liftG g) i j⟩
  let matInvL (g : Gal(L/K)) : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun i j =>
      ⟨(((c.toFun (liftG g))⁻¹.1 i j : GlobalIntegers K) : AlgebraicClosure K), by
      have hinv : (c.toFun (liftG g))⁻¹ =
          galActGL (A := ℤ) (F := K) n (liftG g) (c.toFun (liftG g)⁻¹) := by
        have h1 := c.cocycle' (liftG g) (liftG g)⁻¹
        rw [mul_inv_cancel, cocycle_one] at h1
        exact (eq_inv_of_mul_eq_one_right h1.symm).symm
      rw [hinv]
      change liftG g ((c.toFun (liftG g)⁻¹).1 i j : AlgebraicClosure K) ∈ L
      have hm := hLmem (liftG g)⁻¹ i j
      rw [hlift_eq g ⟨_, hm⟩]
      exact (g ⟨_, hm⟩).2⟩
  have hmat_mul_inv : ∀ g, matL g * matInvL g = 1 := by
    intro g; ext i j
    simp only [Matrix.mul_apply, matL, matInvL, Matrix.of_apply, Matrix.one_apply,
      AddSubmonoidClass.coe_finsetSum]
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (GlobalIntegers K) =>
      (M i j : AlgebraicClosure K)) (c.toFun (liftG g)).val_inv
    simp only [Matrix.mul_apply, Matrix.one_apply, AddSubmonoidClass.coe_finsetSum] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  have hmat_inv_mul : ∀ g, matInvL g * matL g = 1 := by
    intro g; ext i j
    simp only [Matrix.mul_apply, matL, matInvL, Matrix.of_apply, Matrix.one_apply,
      AddSubmonoidClass.coe_finsetSum]
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (GlobalIntegers K) =>
      (M i j : AlgebraicClosure K)) (c.toFun (liftG g)).inv_val
    simp only [Matrix.mul_apply, Matrix.one_apply, AddSubmonoidClass.coe_finsetSum] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  have hmat_one : matL 1 = 1 := by
    ext i j
    have h1 : c.toFun (liftG 1) = 1 := by
      rw [hc_indep (liftG 1) 1 (fun x => by rw [hlift_eq 1 x]; rfl), cocycle_one]
    simp only [matL, Matrix.of_apply, Matrix.one_apply, h1, Units.val_one]
    split_ifs <;> simp
  have hmat_cocycle : ∀ g h : Gal(L/K), matL (g * h) = matL g * (matL h).map g.toRingHom := by
    intro g h; ext i j
    have h1 : c.toFun (liftG (g * h)) = c.toFun (liftG g * liftG h) :=
      hc_indep _ _ (fun x => by
        rw [hlift_eq (g * h) x]
        change (g (h x) : AlgebraicClosure K) = liftG g (liftG h x.1)
        rw [hlift_eq h x, hlift_eq g (h x)])
    rw [c.cocycle'] at h1
    have hij := congrArg (fun M : GL (Fin n) (GlobalIntegers K) =>
      (M.1 i j : AlgebraicClosure K)) h1
    simp only [matL, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine hij.trans ?_
    simp only [Units.val_mul, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (((c.toFun (liftG g)).1 i k : AlgebraicClosure K) *
        liftG g ((c.toFun (liftG h)).1 k j : AlgebraicClosure K)) =
      (((c.toFun (liftG g)).1 i k : AlgebraicClosure K) *
        (g ⟨((c.toFun (liftG h)).1 k j : AlgebraicClosure K), hLmem (liftG h) k j⟩ :
          AlgebraicClosure K))
    rw [hlift_eq g ⟨_, hLmem (liftG h) k j⟩]
  have hmatInv_cocycle : ∀ g h : Gal(L/K),
      (matInvL h).map g.toRingHom = matInvL (g * h) * matL g := by
    intro g h
    have h1 : (matL h * matInvL h).map g.toRingHom = (1 : Matrix (Fin n) (Fin n) L) := by
      rw [hmat_mul_inv h, Matrix.map_one g.toRingHom g.map_zero g.map_one]
    rw [Matrix.map_mul] at h1
    calc (matInvL h).map g.toRingHom
        = 1 * (matInvL h).map g.toRingHom := (Matrix.one_mul _).symm
      _ = (matInvL (g * h) * matL (g * h)) * (matInvL h).map g.toRingHom := by
          rw [hmat_inv_mul]
      _ = matInvL (g * h) * (matL g * (matL h).map g.toRingHom) *
            (matInvL h).map g.toRingHom := by
          rw [hmat_cocycle]
      _ = matInvL (g * h) * matL g *
            ((matL h).map g.toRingHom * (matInvL h).map g.toRingHom) := by
          simp only [Matrix.mul_assoc]
      _ = matInvL (g * h) * matL g := by rw [h1, Matrix.mul_one]
  let R (w : Fin n → L) : Fin n → L :=
    fun j => ∑ τ : Gal(L/K), ∑ k : Fin n, τ (w k) * matInvL τ k j
  have hR_span : Submodule.span L (Set.range R) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span L (Set.range R) < ⊤ := lt_top_iff_ne_top.mpr hne
    rcases Submodule.exists_le_ker_of_lt_top _ hlt with ⟨φ, hφne, hφker⟩
    let u : Fin n → L := fun j => φ (Pi.single j 1)
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hu0' : ∀ j, φ (Pi.single j 1) = 0 := congrFun hu0
      apply hφne
      apply LinearMap.ext
      intro v
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : L) := by
        apply funext; intro k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [map_smul, hu0']
    have hφ_apply : ∀ v : Fin n → L, φ v = ∑ j : Fin n, v j * u j := by
      intro v
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : L) := by
        apply funext; intro k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      simp [map_smul, u]
    have hcoeff : ∀ (k : Fin n) (x : L),
        ∑ τ : Gal(L/K), (∑ j : Fin n, matInvL τ k j * u j) * τ x = 0 := by
      intro k x
      have hmem : R (Pi.single k x) ∈ Submodule.span L (Set.range R) :=
        Submodule.subset_span ⟨Pi.single k x, rfl⟩
      have h0 : φ (R (Pi.single k x)) = 0 := hφker hmem
      rw [hφ_apply] at h0
      rw [← h0]
      simp only [R, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same]; ring
      · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hlin := linearIndependent_algHom_toLinearMap K L L
    have hzero : ∀ k : Fin n, ∑ j : Fin n, matInvL 1 k j * u j = 0 := by
      intro k
      let f : Gal(L/K) → L := fun τ => ∑ j : Fin n, matInvL τ k j * u j
      have hsum : (∑ τ : Gal(L/K), f τ • τ.toAlgHom.toLinearMap) = 0 := by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          LinearMap.zero_apply, smul_eq_mul, f]
        exact hcoeff k x
      have hlinG : LinearIndependent L (fun τ : Gal(L/K) => τ.toAlgHom.toLinearMap) :=
        hlin.comp (fun τ : Gal(L/K) => τ.toAlgHom)
          (fun _ _ h => AlgEquiv.coe_toAlgHom_injective h)
      exact Fintype.linearIndependent_iff.mp hlinG f hsum 1
    apply hu_ne
    apply funext; intro k
    have hinv1 : matInvL 1 = 1 := by
      have := hmat_mul_inv 1
      rw [hmat_one, Matrix.one_mul] at this
      exact this
    have hk := hzero k
    rw [hinv1] at hk
    simpa [Matrix.one_apply] using hk
  have hbasis_ex : ∃ w : Fin n → (Fin n → L),
      LinearIndependent L (fun i => R (w i)) := by
    rcases exists_linearIndependent L (Set.range R) with ⟨B, hBsub, hBspan, hBli⟩
    have hBtop : Submodule.span L B = ⊤ := by
      rw [hBspan, hR_span]
    have : Finite B := hBli.finite
    let : Fintype B := Fintype.ofFinite B
    have hBcard : Fintype.card B = Fintype.card (Fin n) := by
      let b : Module.Basis B L (Fin n → L) :=
        Module.Basis.mk hBli (by rw [Subtype.range_coe]; exact hBtop.ge)
      have hfr := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at hfr
      rw [Fintype.card_fin]
      exact hfr.symm
    let e : Fin n ≃ B := (Fintype.equivOfCardEq hBcard).symm
    refine ⟨fun i => (hBsub (e i).2).choose, ?_⟩
    have hEq : (fun i => R (hBsub (e i).2).choose) = fun i => ((e i : B) : Fin n → L) := by
      funext i; exact (hBsub (e i).2).choose_spec
    rw [hEq]
    exact hBli.comp e e.injective
  rcases hbasis_ex with ⟨w, hwli⟩
  let A : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => w i j
  let ML : Matrix (Fin n) (Fin n) L :=
    ∑ τ : Gal(L/K), A.map τ.toRingHom * matInvL τ
  have hML_row : ∀ i, ML i = R (w i) := by
    intro i; apply funext; intro j
    simp [ML, R, A, Matrix.sum_apply, Matrix.mul_apply]
  have hML_det_ne : ML.det ≠ 0 := by
    intro h0
    have hdetT : ML.transpose.det = 0 := by rw [Matrix.det_transpose]; exact h0
    rcases (Matrix.exists_mulVec_eq_zero_iff (M := ML.transpose)).mpr hdetT with ⟨v, hvne, hv0⟩
    apply hvne
    have hcomb : ∑ i : Fin n, v i • R (w i) = 0 := by
      apply funext; intro j
      have hj := congrFun hv0 j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hML_row] at hj ⊢
      simpa [mul_comm] using hj
    exact funext (Fintype.linearIndependent_iff.mp hwli v hcomb)
  have hML_cocycle : ∀ g : Gal(L/K), ML.map g.toRingHom = ML * matL g := by
    intro g
    have hmap_sum : ML.map g.toRingHom =
        ∑ τ : Gal(L/K), A.map (g * τ).toRingHom * (matInvL τ).map g.toRingHom := by
      ext i j
      simp only [ML, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.mul_apply, map_mul]
      rfl
    rw [hmap_sum]
    calc ∑ τ : Gal(L/K), A.map (g * τ).toRingHom * (matInvL τ).map g.toRingHom
        = ∑ τ : Gal(L/K), A.map (g * τ).toRingHom * (matInvL (g * τ) * matL g) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hmatInv_cocycle g τ]
      _ = (∑ τ : Gal(L/K), A.map (g * τ).toRingHom * matInvL (g * τ)) * matL g := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => (Matrix.mul_assoc _ _ _).symm
      _ = (∑ τ : Gal(L/K), A.map τ.toRingHom * matInvL τ) * matL g := by
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  let M_unit_L : GL (Fin n) L := Matrix.GeneralLinearGroup.mkOfDetNeZero ML hML_det_ne
  let M : GL (Fin n) (AlgebraicClosure K) :=
    Matrix.GeneralLinearGroup.map L.val.toRingHom M_unit_L
  refine ⟨M, fun σ => ?_⟩
  let g : Gal(L/K) := σ.restrictNormal L
  have hσ_eq : c.toFun σ = c.toFun (liftG g) :=
    hc_indep σ (liftG g) (fun x => by
      rw [hlift_eq g x]
      exact (AlgEquiv.restrictNormal_commutes σ L x).symm)
  have hMσ : Matrix.GeneralLinearGroup.map σ.toRingHom M =
      M * Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) := by
    apply Units.ext
    ext i j
    have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) L =>
      (X i j : AlgebraicClosure K)) (hML_cocycle g)
    have hσ_L : σ (ML i j : AlgebraicClosure K) = (g (ML i j) : AlgebraicClosure K) :=
      (AlgEquiv.restrictNormal_commutes σ L (ML i j)).symm
    change σ (ML i j : AlgebraicClosure K) =
      (M.1 * (c.toFun σ).1.map (GlobalIntegers K).subtype) i j
    rw [hσ_L]
    have h1' : (g (ML i j) : AlgebraicClosure K) = ((ML * matL g) i j : AlgebraicClosure K) := h1
    rw [h1', hσ_eq]
    simp only [M, M_unit_L, matL, Matrix.mul_apply, Matrix.of_apply,
      AddSubmonoidClass.coe_finsetSum, Matrix.map_apply]
    rfl
  rw [hMσ, inv_mul_cancel_left]

/-! ### Module 3: Local-global integrality test -/

lemma globalIntegers_iff_isIntegral_OK {K : Type} [Field K] [NumberField K]
    (x : AlgebraicClosure K) :
    x ∈ GlobalIntegers K ↔ IsIntegral (𝓞 K) x := by
  constructor
  · intro hx
    exact IsIntegral.tower_top (R := ℤ) (A := 𝓞 K) hx
  · intro hx
    exact isIntegral_trans (R := ℤ) (A := 𝓞 K) (B := AlgebraicClosure K) x hx

lemma mem_OK_iff_forall_valuation_le_one {K : Type} [Field K] [NumberField K] (x : K) :
    (∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1) ↔
      x ∈ Set.range (algebraMap (𝓞 K) K) := by
  constructor
  · intro hv
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 K)) x with ⟨⟨r, s⟩, hxs⟩
    dsimp only at hxs
    rw [← hxs] at hv ⊢
    by_cases hr : r = 0
    · exact ⟨0, by simp [hr]⟩
    · have hs0 : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero s.2
      have hI0 : Ideal.span ({r} : Set (𝓞 K)) ≠ ⊥ := by simp [hr]
      have hJ0 : Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := by simp [hs0]
      have hdvd : Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)) ∣ Ideal.span ({r} : Set (𝓞 K)) := by
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hI0]
        rw [Multiset.le_iff_count]
        intro p
        by_cases hp :
            p ∈ UniqueFactorizationMonoid.normalizedFactors
              (Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)))
        · have hp_prime : p.IsPrime := (Ideal.mem_normalizedFactors_iff hJ0).mp hp |>.1
          have hp_ne : p ≠ ⊥ :=
            (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).ne_zero
          let v : HeightOneSpectrum (𝓞 K) := ⟨p, hp_prime, hp_ne⟩
          have hv1 := hv v
          rw [HeightOneSpectrum.valuation_of_mk' v] at hv1
          have hvs_ne : v.intValuation (s : 𝓞 K) ≠ 0 :=
            HeightOneSpectrum.intValuation_ne_zero v (s : 𝓞 K) hs0
          have hle : v.intValuation r ≤ v.intValuation (s : 𝓞 K) :=
            (withZero_div_le_one_iff hvs_ne).mp hv1
          simp only [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuationDef,
            if_neg hr, if_neg hs0] at hle
          rw [WithZero.exp_le_exp] at hle
          have hcnt :
              (Associates.mk v.asIdeal).count
                (Associates.mk (Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)))).factors ≤
              (Associates.mk v.asIdeal).count
                (Associates.mk (Ideal.span ({r} : Set (𝓞 K)))).factors := by
            omega
          rw [associates_count_span_eq_normalizedFactors_count v (s : 𝓞 K) hs0,
            associates_count_span_eq_normalizedFactors_count v r hr] at hcnt
          exact hcnt
        · rw [Multiset.count_eq_zero.mpr hp]; exact Nat.zero_le _
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton] at hdvd
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      rw [← map_mul, mul_comm, ← hq]
  · rintro ⟨r, rfl⟩ v
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one r

lemma exists_algHom_send_root {K : Type} [Field K]
    (x z : AlgebraicClosure K) (hz : Polynomial.aeval z (minpoly K x) = 0) :
    ∃ σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K, σ x = z := by
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hz_int : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hmin_eq : minpoly K z = minpoly K x := by
    have hdvd : minpoly K z ∣ minpoly K x := minpoly.dvd K z hz
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hz_int) (minpoly.monic hx_int)
      ((minpoly.irreducible hz_int).associated_of_dvd (minpoly.irreducible hx_int) hdvd)
  let pb_x : PowerBasis K (IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))) :=
    IntermediateField.adjoin.powerBasis hx_int
  let f : IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K)) →ₐ[K] AlgebraicClosure K :=
    pb_x.lift z (by
      have hgen : minpoly K pb_x.gen = minpoly K x := by
        rw [IntermediateField.adjoin.powerBasis_gen]
        exact (minpoly.algHom_eq
          (IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))).val
          (IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K))).val.injective _).symm
      rw [hgen, ← hmin_eq]
      exact minpoly.aeval K z)
  let σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K := f.liftNormal (AlgebraicClosure K)
  refine ⟨σ, ?_⟩
  have hx_mem : x ∈ IntermediateField.adjoin K ({x} : Set (AlgebraicClosure K)) :=
    IntermediateField.subset_adjoin K {x} rfl
  have hcomm : σ x = f ⟨x, hx_mem⟩ :=
    AlgHom.liftNormal_commutes f (AlgebraicClosure K) ⟨x, hx_mem⟩
  rw [hcomm]
  exact pb_x.lift_gen z _

lemma exists_poly_in_subalgebra_of_roots {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A : Subalgebra R S) (m : Multiset S) (hm : ∀ z ∈ m, z ∈ A) :
    ∃ q : Polynomial A, q.map A.val.toRingHom =
      (m.map fun z => Polynomial.X - Polynomial.C z).prod := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    rcases ih (fun z hz => hm z (Multiset.mem_cons_of_mem hz)) with ⟨q, hq⟩
    have ha : a ∈ A := hm a (Multiset.mem_cons_self a s)
    refine ⟨(Polynomial.X - Polynomial.C (⟨a, ha⟩ : A)) * q, ?_⟩
    rw [Polynomial.map_mul, hq, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl

lemma isIntegral_of_forall_embed_local {K : Type} [Field K] [NumberField K]
    (x : AlgebraicClosure K)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 K))
      (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)),
      ι x ∈ LocalIntegers K v) :
    x ∈ GlobalIntegers K := by
  rw [globalIntegers_iff_isIntegral_OK]
  let p : Polynomial K := minpoly K x
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hp_coeff_OK : ∀ j : ℕ, p.coeff j ∈ Set.range (algebraMap (𝓞 K) K) := by
    intro j
    rw [← mem_OK_iff_forall_valuation_le_one]
    intro v
    let ι₀ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) :=
      IsAlgClosed.lift (R := K) (S := AlgebraicClosure K)
        (M := AlgebraicClosure (v.adicCompletion K))
    let p_bar : Polynomial (AlgebraicClosure K) :=
      p.map (algebraMap K (AlgebraicClosure K))
    have hp_bar_monic : p_bar.Monic := hp_monic.map _
    have hp_bar_splits : p_bar.Splits := IsAlgClosed.splits p_bar
    have hp_bar_eq :
        p_bar = (p_bar.roots.map fun z => Polynomial.X - Polynomial.C z).prod := by
      have h := Polynomial.Splits.eq_prod_roots hp_bar_splits
      rw [hp_bar_monic.leadingCoeff, map_one, one_mul] at h
      exact h
    have hroot_mem : ∀ z ∈ p_bar.roots, ι₀ z ∈ LocalIntegers K v := by
      intro z hz
      have hz0 : Polynomial.aeval z p = 0 := by
        have := (Polynomial.mem_roots hp_bar_monic.ne_zero).mp hz
        rwa [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map] at this
      rcases exists_algHom_send_root x z hz0 with ⟨σ, hσ⟩
      have := hx v (ι₀.comp σ)
      simpa [hσ] using this
    let q : Polynomial (AlgebraicClosure (v.adicCompletion K)) :=
      p_bar.map ι₀.toRingHom
    have hq_prod : q = ((p_bar.roots.map ι₀).map fun y => Polynomial.X - Polynomial.C y).prod := by
      have hmap_prod : ∀ m : Multiset (AlgebraicClosure K),
          ((m.map fun z => Polynomial.X - Polynomial.C z).prod).map ι₀.toRingHom =
            ((m.map ι₀).map fun y => Polynomial.X - Polynomial.C y).prod := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, ih,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
          rfl
      conv_lhs => rw [show q = p_bar.map ι₀.toRingHom from rfl, hp_bar_eq]
      exact hmap_prod p_bar.roots
    rcases exists_poly_in_subalgebra_of_roots (LocalIntegers K v) (p_bar.roots.map ι₀)
      (by rintro y hy; rcases Multiset.mem_map.mp hy with ⟨z, hz, rfl⟩; exact hroot_mem z hz) with
      ⟨q_int, hq_int⟩
    have hq_eq : q = q_int.map (LocalIntegers K v).val.toRingHom := hq_prod.trans hq_int.symm
    have hcoeff_mem :
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (algebraMap K (v.adicCompletion K) (p.coeff j)) ∈ LocalIntegers K v := by
      have hq_coeff : q.coeff j =
          algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
            (algebraMap K (v.adicCompletion K) (p.coeff j)) := by
        simp only [q, p_bar, Polynomial.map_map, Polynomial.coeff_map]
        have hcomp : ι₀.toRingHom.comp (algebraMap K (AlgebraicClosure K)) =
            (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))).comp
              (algebraMap K (v.adicCompletion K)) := by
          ext r
          simp [IsScalarTower.algebraMap_apply K (v.adicCompletion K)
            (AlgebraicClosure (v.adicCompletion K))]
        exact congrArg (fun f : K →+* AlgebraicClosure (v.adicCompletion K) => f (p.coeff j)) hcomp
      rw [← hq_coeff, hq_eq, Polynomial.coeff_map]
      exact (q_int.coeff j).2
    have hint_kv : IsIntegral (v.adicCompletionIntegers K)
        (algebraMap K (v.adicCompletion K) (p.coeff j)) := by
      rcases hcoeff_mem with ⟨f, hf_monic, hf_eval⟩
      refine ⟨f, hf_monic, ?_⟩
      apply (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))).injective
      rw [map_zero]
      have hcomp :
          (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))).comp
            (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) =
          algebraMap (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K)) := by
        ext r; rfl
      rw [Polynomial.hom_eval₂, hcomp]
      exact hf_eval
    have hmem_int : algebraMap K (v.adicCompletion K) (p.coeff j) ∈
        v.adicCompletionIntegers K :=
      (IsIntegrallyClosed.isIntegral_iff.mp hint_kv).elim fun y hy => by rw [← hy]; exact y.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, valuedAdicCompletion_algebraMap] at hmem_int
    exact hmem_int
  let liftC (j : ℕ) : 𝓞 K := (hp_coeff_OK j).choose
  have hliftC : ∀ j, algebraMap (𝓞 K) K (liftC j) = p.coeff j :=
    fun j => (hp_coeff_OK j).choose_spec
  let pO : Polynomial (𝓞 K) :=
    ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (liftC j)
  have hpO_map : pO.map (algebraMap (𝓞 K) K) = p := by
    ext j
    simp only [pO, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hj : j ≤ p.natDegree
    · rw [Finset.sum_eq_single j]
      · simp [hliftC]
      · intro b _ hbj; simp [hbj]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj)).symm
      · intro b hb
        have hlt : b < j :=
          lt_of_lt_of_le (Finset.mem_range.mp hb) (Nat.succ_le_of_lt (not_le.mp hj))
        simp [ne_of_lt hlt]
  have hpO_monic : pO.Monic := by
    rw [Polynomial.Monic]
    have hdeg : pO.natDegree = p.natDegree := by
      rw [← hpO_map]
      exact (Polynomial.natDegree_map_eq_of_injective
        (IsFractionRing.injective (𝓞 K) K) pO).symm
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_one, Polynomial.leadingCoeff, hdeg, ← Polynomial.coeff_map, hpO_map]
    exact hp_monic.leadingCoeff
  refine ⟨pO, hpO_monic, ?_⟩
  have heval : Polynomial.eval₂ (algebraMap (𝓞 K) (AlgebraicClosure K)) x pO =
      Polynomial.aeval x p := by
    rw [← hpO_map, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rw [heval]
  exact minpoly.aeval K x

/-! ### Module 4: Local factorization `ι(M) = B · U`, lattice `L₀(M)`, and CRT approximation -/

lemma algHom_range_eq_of_algClosure {K E : Type} [Field K] [Field E] [Algebra K E]
    (ι₁ ι₂ : AlgebraicClosure K →ₐ[K] E) :
    ∃ σ : Gal(AlgebraicClosure K/K), ∀ x, ι₂ x = ι₁ (σ x) := by
  have hmem : ∀ (f g : AlgebraicClosure K →ₐ[K] E) (x : AlgebraicClosure K),
      ∃ z : AlgebraicClosure K, f z = g x := by
    intro f g x
    let p : Polynomial K := minpoly K x
    have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    let p_bar : Polynomial (AlgebraicClosure K) := p.map (algebraMap K (AlgebraicClosure K))
    have hp_bar_splits : p_bar.Splits := IsAlgClosed.splits p_bar
    have hp_bar_eq : p_bar = (p_bar.roots.map fun z => Polynomial.X - Polynomial.C z).prod := by
      have h := Polynomial.Splits.eq_prod_roots hp_bar_splits
      rw [(hp_monic.map _).leadingCoeff, map_one, one_mul] at h
      exact h
    have hcomp_f : f.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = algebraMap K E := by
      ext r; exact f.commutes r
    have hev : Polynomial.eval (g x) (p_bar.map f.toRingHom) = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]
      have : Polynomial.eval₂ f.toRingHom (g x) p_bar = Polynomial.aeval (g x) p := by
        simp only [p_bar, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_f]
      rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [hp_bar_eq, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at hev
    rcases Multiset.mem_map.mp hev with ⟨q, hq, hqz⟩
    rcases Multiset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    rcases Multiset.mem_map.mp hq₀ with ⟨z, _, rfl⟩
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hqz
    exact ⟨z, hqz.symm⟩
  let φ : AlgebraicClosure K → AlgebraicClosure K := fun x => (hmem ι₁ ι₂ x).choose
  let ψ : AlgebraicClosure K → AlgebraicClosure K := fun x => (hmem ι₂ ι₁ x).choose
  have hφ : ∀ x, ι₁ (φ x) = ι₂ x := fun x => (hmem ι₁ ι₂ x).choose_spec
  have hψ : ∀ x, ι₂ (ψ x) = ι₁ x := fun x => (hmem ι₂ ι₁ x).choose_spec
  have hinj1 : Function.Injective ι₁ := ι₁.toRingHom.injective
  have hinj2 : Function.Injective ι₂ := ι₂.toRingHom.injective
  refine ⟨{
    toFun := φ
    invFun := ψ
    left_inv := fun x => hinj2 (by rw [hψ, hφ])
    right_inv := fun x => hinj1 (by rw [hφ, hψ])
    map_mul' := fun x y => hinj1 (by rw [hφ, map_mul, map_mul, hφ, hφ])
    map_add' := fun x y => hinj1 (by rw [hφ, map_add, map_add, hφ, hφ])
    commutes' := fun r => hinj1 (by rw [hφ, ι₁.commutes, ι₂.commutes])
  }, fun x => (hφ x).symm⟩

lemma exists_gal_compatible {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K))
    (τ : Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)) :
    ∃ σ : Gal(AlgebraicClosure K/K), ∀ x, ι (σ x) = τ (ι x) := by
  let τK : AlgebraicClosure (v.adicCompletion K) →ₐ[K] AlgebraicClosure (v.adicCompletion K) :=
    τ.toAlgHom.restrictScalars K
  rcases algHom_range_eq_of_algClosure ι (τK.comp ι) with ⟨σ, hσ⟩
  exact ⟨σ, fun x => (hσ x).symm⟩

lemma local_factorization {K : Type} [Field K] [NumberField K] {n : ℕ}
    (c : ContinuousCocycle K n)
    (M : GL (Fin n) (AlgebraicClosure K))
    (hM : ∀ σ : Gal(AlgebraicClosure K/K),
      Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) =
        M⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom M)
    (v : HeightOneSpectrum (𝓞 K))
    (hloc : LocallyTrivialAt K v n c)
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) :
    ∃ (B : GL (Fin n) (v.adicCompletion K)) (U : GL (Fin n) (LocalIntegers K v)),
      Matrix.GeneralLinearGroup.map ι.toRingHom M =
        Matrix.GeneralLinearGroup.map
          (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B *
        Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U := by
  rcases hloc ι with ⟨U, hU⟩
  let ιM : GL (Fin n) (AlgebraicClosure (v.adicCompletion K)) :=
    Matrix.GeneralLinearGroup.map ι.toRingHom M
  let U_bar : GL (Fin n) (AlgebraicClosure (v.adicCompletion K)) :=
    Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U
  let Bbar : GL (Fin n) (AlgebraicClosure (v.adicCompletion K)) := ιM * U_bar⁻¹
  have hBbar_fix : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K),
      Matrix.GeneralLinearGroup.map τ.toRingHom Bbar = Bbar := by
    intro τ
    rcases exists_gal_compatible v ι τ with ⟨σ, hστ⟩
    have h1 : Matrix.GeneralLinearGroup.map τ.toRingHom ιM =
        ιM * Matrix.GeneralLinearGroup.map ((LocalIntegers K v).subtype.comp (embedIntegers K v ι))
          (c.toFun σ) := by
      have hMσ := hM σ
      have h2 : Matrix.GeneralLinearGroup.map σ.toRingHom M =
          M * Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) := by
        rw [hMσ, mul_inv_cancel_left]
      have h3 := congrArg (Matrix.GeneralLinearGroup.map ι.toRingHom) h2
      rw [map_mul] at h3
      have hlhs : Matrix.GeneralLinearGroup.map ι.toRingHom
          (Matrix.GeneralLinearGroup.map σ.toRingHom M) =
          Matrix.GeneralLinearGroup.map τ.toRingHom ιM := by
        apply Units.ext; apply Matrix.ext; intro i j
        change ι (σ (M.1 i j)) = τ (ι (M.1 i j))
        exact hστ (M.1 i j)
      have hrhs : Matrix.GeneralLinearGroup.map ι.toRingHom
          (Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ)) =
          Matrix.GeneralLinearGroup.map
            ((LocalIntegers K v).subtype.comp (embedIntegers K v ι)) (c.toFun σ) := by
        apply Units.ext; apply Matrix.ext; intro i j; rfl
      rw [← hlhs, h3, hrhs]
    have h2 : Matrix.GeneralLinearGroup.map ((LocalIntegers K v).subtype.comp (embedIntegers K v ι))
        (c.toFun σ) = U_bar⁻¹ * Matrix.GeneralLinearGroup.map τ.toRingHom U_bar := by
      have hU' := congrArg (Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype) (hU τ σ hστ)
      rw [map_mul, map_inv] at hU'
      have hlhs : Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype
          (Matrix.GeneralLinearGroup.map (embedIntegers K v ι) (c.toFun σ)) =
          Matrix.GeneralLinearGroup.map
            ((LocalIntegers K v).subtype.comp (embedIntegers K v ι)) (c.toFun σ) := by
        apply Units.ext; apply Matrix.ext; intro i j; rfl
      have hrhs : Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype
          (galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ U) =
          Matrix.GeneralLinearGroup.map τ.toRingHom U_bar := by
        apply Units.ext; apply Matrix.ext; intro i j; rfl
      rw [← hlhs, hU', hrhs]
    rw [map_mul, map_inv, h1, h2]
    change ιM * (U_bar⁻¹ * Matrix.GeneralLinearGroup.map τ.toRingHom U_bar) *
      (Matrix.GeneralLinearGroup.map τ.toRingHom U_bar)⁻¹ = ιM * U_bar⁻¹
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have hBbar_val : ∀ i j, Bbar.1 i j ∈
      Set.range (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) := by
    intro i j
    apply fixed_all_gal_mem_range
    intro τ
    exact congrArg (fun X : GL (Fin n) (AlgebraicClosure (v.adicCompletion K)) => X.1 i j)
      (hBbar_fix τ)
  have hBbar_inv : ∀ i j, Bbar⁻¹.1 i j ∈
      Set.range (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) := by
    intro i j
    apply fixed_all_gal_mem_range
    intro τ
    have hinv_fix : Matrix.GeneralLinearGroup.map τ.toRingHom Bbar⁻¹ = Bbar⁻¹ := by
      rw [map_inv, hBbar_fix τ]
    exact congrArg (fun X : GL (Fin n) (AlgebraicClosure (v.adicCompletion K)) => X.1 i j) hinv_fix
  let Bmat : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
    Matrix.of fun i j => (hBbar_val i j).choose
  let Binv : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
    Matrix.of fun i j => (hBbar_inv i j).choose
  have hinj := (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))).injective
  have hBmul : Bmat * Binv = 1 := by
    apply Matrix.ext; intro i j; apply hinj
    simp only [Bmat, Binv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, map_sum, map_mul]
    have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) _ => X i j) Bbar.val_inv
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsum : (∑ k : Fin n,
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (hBbar_val i k).choose *
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (hBbar_inv k j).choose) = ∑ k : Fin n, Bbar.1 i k * Bbar.inv k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1k := (hBbar_val i k).choose_spec
      have h2k := (hBbar_inv k j).choose_spec
      rw [h1k, h2k]; rfl
    rw [hsum, h1]
    split_ifs <;> simp
  have hBmul' : Binv * Bmat = 1 := by
    apply Matrix.ext; intro i j; apply hinj
    simp only [Bmat, Binv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, map_sum, map_mul]
    have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) _ => X i j) Bbar.inv_val
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsum : (∑ k : Fin n,
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (hBbar_inv i k).choose *
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (hBbar_val k j).choose) = ∑ k : Fin n, Bbar.inv i k * Bbar.1 k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1k := (hBbar_inv i k).choose_spec
      have h2k := (hBbar_val k j).choose_spec
      rw [h1k, h2k]; rfl
    rw [hsum, h1]
    split_ifs <;> simp
  let B : GL (Fin n) (v.adicCompletion K) := ⟨Bmat, Binv, hBmul, hBmul'⟩
  refine ⟨B, U, ?_⟩
  have hB_eq : Matrix.GeneralLinearGroup.map
      (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B = Bbar := by
    apply Units.ext; apply Matrix.ext; intro i j
    exact (hBbar_val i j).choose_spec
  rw [hB_eq]
  change ιM = ιM * U_bar⁻¹ * U_bar
  group

lemma exists_nonzero_mul_mem_globalIntegers {K : Type} [Field K] [NumberField K]
    (z : AlgebraicClosure K) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ algebraMap (𝓞 K) (AlgebraicClosure K) a * z ∈ GlobalIntegers K := by
  let p : Polynomial K := minpoly K z
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  have hclear : ∀ j : ℕ, ∃ (r : 𝓞 K) (s : 𝓞 K), s ≠ 0 ∧
      algebraMap (𝓞 K) K s * p.coeff j = algebraMap (𝓞 K) K r := by
    intro j
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 K)) (p.coeff j) with ⟨⟨r, s⟩, hs⟩
    dsimp only at hs
    refine ⟨r, s.1, nonZeroDivisors.ne_zero s.2, ?_⟩
    rw [← hs, IsLocalization.mk'_spec']
  let a : 𝓞 K := ∏ j ∈ Finset.range (p.natDegree + 1), (hclear j).choose_spec.choose
  have ha_ne : a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (hclear j).choose_spec.choose_spec.1
  have ha_coeff : ∀ j : ℕ, ∃ r : 𝓞 K,
      algebraMap (𝓞 K) K r = algebraMap (𝓞 K) K a * p.coeff j := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · have hj_mem : j ∈ Finset.range (p.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      let sj : 𝓞 K := (hclear j).choose_spec.choose
      let rj : 𝓞 K := (hclear j).choose
      have hsj : algebraMap (𝓞 K) K sj * p.coeff j = algebraMap (𝓞 K) K rj :=
        (hclear j).choose_spec.choose_spec.2
      let rest : 𝓞 K := ∏ k ∈ (Finset.range (p.natDegree + 1)).erase j,
        (hclear k).choose_spec.choose
      have ha_eq : a = rest * sj := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase (Finset.range (p.natDegree + 1)) _ hj_mem).symm
      refine ⟨rest * rj, ?_⟩
      rw [map_mul, ha_eq, map_mul, mul_assoc, hsj]
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj), mul_zero, map_zero]
  let d : ℕ := p.natDegree
  let Q : Polynomial (𝓞 K) :=
    Polynomial.X ^ d +
      ∑ j ∈ Finset.range d, Polynomial.monomial j (a ^ (d - 1 - j) * (ha_coeff j).choose)
  have hQ_monic : Q.Monic := by
    have hcoeff_gt : ∀ k : ℕ, d < k → Q.coeff k = 0 := by
      intro k hk
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, if_neg (ne_of_gt hk), zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      exact if_neg (ne_of_lt (lt_trans (Finset.mem_range.mp hj) hk))
    have hcoeff_d : Q.coeff d = 1 := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero (fun j hj => if_neg (ne_of_lt (Finset.mem_range.mp hj))), add_zero]
      simp
    have hdeg : Q.natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]
  have hQ_eval : Polynomial.eval₂ (algebraMap (𝓞 K) (AlgebraicClosure K))
      (algebraMap (𝓞 K) (AlgebraicClosure K) a * z) Q = 0 := by
    let α : AlgebraicClosure K := algebraMap (𝓞 K) (AlgebraicClosure K) a
    have hmap : ∀ r : 𝓞 K, algebraMap (𝓞 K) (AlgebraicClosure K) r =
        algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K r) := fun _ => rfl
    have hev : Polynomial.eval₂ (algebraMap (𝓞 K) (AlgebraicClosure K)) (α * z) Q =
        α ^ d * Polynomial.aeval z p := by
      simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_monomial, mul_pow]
      have hp_sum : Polynomial.aeval z p =
          z ^ d + ∑ j ∈ Finset.range d, algebraMap K (AlgebraicClosure K) (p.coeff j) * z ^ j := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
        congr 1
        have hlc : p.coeff d = 1 := hp_monic.leadingCoeff
        rw [hlc, map_one, one_mul]
      rw [hp_sum, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [map_mul, map_pow, hmap (ha_coeff j).choose, (ha_coeff j).choose_spec, map_mul, ← hmap a]
      have hexp : d - 1 - j + 1 + j = d := by omega
      calc α ^ (d - 1 - j) * (α * algebraMap K (AlgebraicClosure K) (p.coeff j)) * (α ^ j * z ^ j)
          = α ^ (d - 1 - j + 1 + j) * (algebraMap K (AlgebraicClosure K) (p.coeff j) * z ^ j) := by
            simp only [pow_add, pow_one]; ring
        _ = α ^ d * (algebraMap K (AlgebraicClosure K) (p.coeff j) * z ^ j) := by rw [hexp]
    rw [hev, minpoly.aeval K z, mul_zero]
  refine ⟨a, ha_ne, ?_⟩
  rw [globalIntegers_iff_isIntegral_OK]
  exact ⟨Q, hQ_monic, hQ_eval⟩

lemma exists_denom_clear_GL {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : GL (Fin n) (AlgebraicClosure K)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧
      (∀ i j, algebraMap (𝓞 K) (AlgebraicClosure K) d * M.1 i j ∈ GlobalIntegers K) ∧
      (∀ i j, algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i j ∈ GlobalIntegers K) := by
  have h1 : ∀ p : Fin n × Fin n, ∃ a : 𝓞 K, a ≠ 0 ∧
      algebraMap (𝓞 K) (AlgebraicClosure K) a * M.1 p.1 p.2 ∈ GlobalIntegers K :=
    fun p => exists_nonzero_mul_mem_globalIntegers (M.1 p.1 p.2)
  have h2 : ∀ p : Fin n × Fin n, ∃ a : 𝓞 K, a ≠ 0 ∧
      algebraMap (𝓞 K) (AlgebraicClosure K) a * M⁻¹.1 p.1 p.2 ∈ GlobalIntegers K :=
    fun p => exists_nonzero_mul_mem_globalIntegers (M⁻¹.1 p.1 p.2)
  let d1 : 𝓞 K := ∏ p : Fin n × Fin n, (h1 p).choose
  let d2 : 𝓞 K := ∏ p : Fin n × Fin n, (h2 p).choose
  have hd1 : d1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => (h1 p).choose_spec.1
  have hd2 : d2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => (h2 p).choose_spec.1
  refine ⟨d1 * d2, mul_ne_zero hd1 hd2, fun i j => ?_, fun i j => ?_⟩
  · let p : Fin n × Fin n := (i, j)
    let rest : 𝓞 K := ∏ q ∈ Finset.univ.erase p, (h1 q).choose
    have hd1_eq : d1 = rest * (h1 p).choose := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)).symm
    rw [hd1_eq, mul_right_comm, map_mul, mul_assoc]
    have hr : algebraMap (𝓞 K) (AlgebraicClosure K) (rest * d2) ∈ GlobalIntegers K := by
      rw [globalIntegers_iff_isIntegral_OK]; exact isIntegral_algebraMap
    exact (GlobalIntegers K).mul_mem hr (h1 p).choose_spec.2
  · let p : Fin n × Fin n := (i, j)
    let rest : 𝓞 K := ∏ q ∈ Finset.univ.erase p, (h2 q).choose
    have hd2_eq : d2 = rest * (h2 p).choose := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)).symm
    rw [hd2_eq, ← mul_assoc, map_mul, mul_assoc]
    have hr : algebraMap (𝓞 K) (AlgebraicClosure K) (d1 * rest) ∈ GlobalIntegers K := by
      rw [globalIntegers_iff_isIntegral_OK]; exact isIntegral_algebraMap
    exact (GlobalIntegers K).mul_mem hr (h2 p).choose_spec.2

def latticeOfGL {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : GL (Fin n) (AlgebraicClosure K)) : Submodule (𝓞 K) (Fin n → K) where
  carrier := {w : Fin n → K |
    ∀ i : Fin n, (M⁻¹.1.mulVec (fun j => algebraMap K (AlgebraicClosure K) (w j))) i ∈
      GlobalIntegers K}
  zero_mem' := fun i => by
    have h0 : (fun j : Fin n => algebraMap K (AlgebraicClosure K) ((0 : Fin n → K) j)) = 0 := by
      ext j; simp
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
    exact (GlobalIntegers K).zero_mem
  add_mem' := fun {a b} ha hb i => by
    have hfun : (fun j => algebraMap K (AlgebraicClosure K) ((a + b) j)) =
        (fun j => algebraMap K (AlgebraicClosure K) (a j)) +
        (fun j => algebraMap K (AlgebraicClosure K) (b j)) := by
      ext j; simp [Pi.add_apply, map_add]
    rw [hfun, Matrix.mulVec_add, Pi.add_apply]
    exact (GlobalIntegers K).add_mem (ha i) (hb i)
  smul_mem' := fun r {w} hw i => by
    have hfun : (fun j => algebraMap K (AlgebraicClosure K) ((r • w) j)) =
        algebraMap (𝓞 K) (AlgebraicClosure K) r •
          (fun j => algebraMap K (AlgebraicClosure K) (w j)) := by
      ext j
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul]
      rfl
    rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hr : algebraMap (𝓞 K) (AlgebraicClosure K) r ∈ GlobalIntegers K := by
      rw [globalIntegers_iff_isIntegral_OK]; exact isIntegral_algebraMap
    exact (GlobalIntegers K).mul_mem hr (hw i)

lemma dense_algebraMap_adicCompletion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    (γ : (WithZero (Multiplicative ℤ))ˣ) :
    ∃ k : K, Valued.v (algebraMap K (v.adicCompletion K) k - x) < γ := by
  rcases HeightOneSpectrum.valuedAdicCompletion_surjective K v (γ : WithZero (Multiplicative ℤ))
    with ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, map_zero] at hz; exact γ.ne_zero hz.symm
  have hz_ne : Valued.v.restrict z ≠ 0 := by
    intro h0; exact hz0 ((Valuation.zero_iff Valued.v.restrict).mp h0)
  let γ' := Units.mk0 (Valued.v.restrict z) hz_ne
  have hnhds : {y : v.adicCompletion K | Valued.v (y - x) < γ} ∈ nhds x := by
    rw [Valued.mem_nhds]
    refine ⟨γ', fun y hy => ?_⟩
    change Valued.v.restrict (y - x) < Valued.v.restrict z at hy
    have hy' : Valued.v (y - x) < Valued.v z := by
      simpa [Valuation.restrict_lt_iff_lt_embedding] using hy
    rwa [hz] at hy'
  have hopen : IsOpen (interior {y : v.adicCompletion K | Valued.v (y - x) < γ}) := isOpen_interior
  have hx_mem : x ∈ interior {y : v.adicCompletion K | Valued.v (y - x) < γ} :=
    mem_interior_iff_mem_nhds.mpr hnhds
  let e : UniformSpace.Completion (WithVal (v.valuation K)) ≃ₜ v.adicCompletion K :=
    { toFun := fun c => ⟨c⟩
      invFun := fun y => y.toCompletion
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_id
      continuous_invFun := continuous_induced_dom }
  let S : Set (UniformSpace.Completion (WithVal (v.valuation K))) :=
    e ⁻¹' interior {y : v.adicCompletion K | Valued.v (y - x) < γ}
  have hS_open : IsOpen S := hopen.preimage e.continuous
  have hS_ne : S.Nonempty := ⟨x.toCompletion, hx_mem⟩
  rcases UniformSpace.Completion.denseRange_coe.exists_mem_open hS_open hS_ne with ⟨w, hw⟩
  let k : K := WithVal.equiv (v.valuation K) w
  have hk_eq : e (w : UniformSpace.Completion (WithVal (v.valuation K))) =
      algebraMap K (v.adicCompletion K) k := by
    simp [e, k]
    rfl
  refine ⟨k, ?_⟩
  have hk_int : algebraMap K (v.adicCompletion K) k ∈
      interior {y : v.adicCompletion K | Valued.v (y - x) < γ} := by
    rw [← hk_eq]; exact hw
  have hk_mem : algebraMap K (v.adicCompletion K) k ∈
      {y : v.adicCompletion K | Valued.v (y - x) < γ} := interior_subset hk_int
  exact hk_mem

lemma valued_sum_le_one {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (s : Finset (Fin n)) (g : Fin n → v.adicCompletion K)
    (hg : ∀ m ∈ s, Valued.v (g m) ≤ 1) :
    Valued.v (∑ m ∈ s, g m) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valued.v.map_add _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun m hm => hg m (Finset.mem_insert_of_mem hm)))

lemma local_approx_same_prime {K : Type} [Field K] [NumberField K] {n : ℕ}
    (c : ContinuousCocycle K n)
    (M : GL (Fin n) (AlgebraicClosure K))
    (hM : ∀ σ : Gal(AlgebraicClosure K/K),
      Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) =
        M⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom M)
    (v : HeightOneSpectrum (𝓞 K))
    (ι ι' : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K))
    (B : GL (Fin n) (v.adicCompletion K)) (U : GL (Fin n) (LocalIntegers K v))
    (hBU : Matrix.GeneralLinearGroup.map ι.toRingHom M =
      Matrix.GeneralLinearGroup.map
        (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B *
      Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U)
    (w : Fin n → K)
    (hBw : ∀ k : Fin n,
      (B⁻¹.1.mulVec (fun m => algebraMap K (v.adicCompletion K) (w m))) k ∈
        v.adicCompletionIntegers K)
    (i : Fin n) :
    ι' ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) i) ∈
      LocalIntegers K v := by
  rcases algHom_range_eq_of_algClosure ι ι' with ⟨σ, hστ⟩
  have hMσ : M⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom M =
      Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) := (hM σ).symm
  have hσMinv : Matrix.GeneralLinearGroup.map σ.toRingHom M⁻¹ =
      Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ)⁻¹ * M⁻¹ := by
    rw [map_inv]
    have h2 : Matrix.GeneralLinearGroup.map σ.toRingHom M =
        M * Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) := by
      rw [← hMσ, mul_inv_cancel_left]
    rw [h2, mul_inv_rev, map_inv]
  have hBUinv : Matrix.GeneralLinearGroup.map ι.toRingHom M⁻¹ =
      Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U⁻¹ *
      Matrix.GeneralLinearGroup.map
        (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B⁻¹ := by
    rw [map_inv, hBU, mul_inv_rev, map_inv, map_inv]
  have hιMinv : ∀ k : Fin n,
      ι ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) k) ∈
        LocalIntegers K v := by
    intro k
    have hrow : ∀ m, ι (M⁻¹.1 k m) =
        ∑ l : Fin n, ((U⁻¹.1 k l : LocalIntegers K v) : AlgebraicClosure (v.adicCompletion K)) *
          algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) (B⁻¹.1 l m) :=
      fun m => congrArg (fun X : GL (Fin n) _ => X.1 k m) hBUinv
    have hvec : ι ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) k) =
        ∑ l : Fin n, ((U⁻¹.1 k l : LocalIntegers K v) : AlgebraicClosure (v.adicCompletion K)) *
          algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
            ((B⁻¹.1.mulVec (fun m => algebraMap K (v.adicCompletion K) (w m))) l) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      calc ∑ m : Fin n, ι (M⁻¹.1 k m) * ι (algebraMap K (AlgebraicClosure K) (w m))
          = ∑ m : Fin n, (∑ l : Fin n,
              ((U⁻¹.1 k l : LocalIntegers K v) : AlgebraicClosure (v.adicCompletion K)) *
                algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                  (B⁻¹.1 l m)) *
              ι (algebraMap K (AlgebraicClosure K) (w m)) := by
            refine Finset.sum_congr rfl fun m _ => ?_; rw [hrow m]
        _ = ∑ l : Fin n, ∑ m : Fin n,
              ((U⁻¹.1 k l : LocalIntegers K v) : AlgebraicClosure (v.adicCompletion K)) *
              (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) (B⁻¹.1 l m) *
                ι (algebraMap K (AlgebraicClosure K) (w m))) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ l : Fin n,
              ((U⁻¹.1 k l : LocalIntegers K v) : AlgebraicClosure (v.adicCompletion K)) *
              ∑ m : Fin n,
                algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                  (B⁻¹.1 l m) *
                algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                  (algebraMap K (v.adicCompletion K) (w m)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            congr 1
            rw [ι.commutes, IsScalarTower.algebraMap_apply K (v.adicCompletion K)
              (AlgebraicClosure (v.adicCompletion K))]
    rw [hvec]
    refine (LocalIntegers K v).sum_mem fun l _ => (LocalIntegers K v).mul_mem (U⁻¹.1 k l).2 ?_
    exact algebraMap_mem (LocalIntegers K v) ⟨_, hBw l⟩
  have hrowσ : ∀ m, σ (M⁻¹.1 i m) =
      ∑ k : Fin n, (((c.toFun σ)⁻¹.1 i k : GlobalIntegers K) : AlgebraicClosure K) *
        M⁻¹.1 k m :=
    fun m => congrArg (fun X : GL (Fin n) _ => X.1 i m) hσMinv
  have hvec' : ι' ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) i) =
      ∑ k : Fin n, ((embedIntegers K v ι ((c.toFun σ)⁻¹.1 i k) : LocalIntegers K v) :
        AlgebraicClosure (v.adicCompletion K)) *
        ι ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) k) := by
    rw [hστ]
    have hinner : σ ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) i) =
        ∑ k : Fin n, (((c.toFun σ)⁻¹.1 i k : GlobalIntegers K) : AlgebraicClosure K) *
          (M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) k := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      calc ∑ m : Fin n, σ (M⁻¹.1 i m) * σ (algebraMap K (AlgebraicClosure K) (w m))
          = ∑ m : Fin n, (∑ k : Fin n,
              (((c.toFun σ)⁻¹.1 i k : GlobalIntegers K) : AlgebraicClosure K) * M⁻¹.1 k m) *
              algebraMap K (AlgebraicClosure K) (w m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hrowσ m, σ.commutes (w m)]
        _ = ∑ k : Fin n, ∑ m : Fin n,
              (((c.toFun σ)⁻¹.1 i k : GlobalIntegers K) : AlgebraicClosure K) *
              (M⁻¹.1 k m * algebraMap K (AlgebraicClosure K) (w m)) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ k : Fin n,
              (((c.toFun σ)⁻¹.1 i k : GlobalIntegers K) : AlgebraicClosure K) *
              ∑ m : Fin n, M⁻¹.1 k m * algebraMap K (AlgebraicClosure K) (w m) := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hinner, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]; rfl
  rw [hvec']
  exact (LocalIntegers K v).sum_mem fun k _ =>
    (LocalIntegers K v).mul_mem (embedIntegers K v ι ((c.toFun σ)⁻¹.1 i k)).2 (hιMinv k)

lemma local_approx_diff_prime {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : GL (Fin n) (AlgebraicClosure K))
    (d : 𝓞 K) (hd0 : d ≠ 0)
    (hdInv : ∀ i j, algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i j ∈ GlobalIntegers K)
    (v' : HeightOneSpectrum (𝓞 K))
    (ι' : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v'.adicCompletion K))
    (w : Fin n → K)
    (hw_v' : ∀ m : Fin n,
      algebraMap K (v'.adicCompletion K) (w m / algebraMap (𝓞 K) K d) ∈
        v'.adicCompletionIntegers K)
    (i : Fin n) :
    ι' ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) i) ∈
      LocalIntegers K v' := by
  have hvec : ι' ((M⁻¹.1.mulVec (fun m => algebraMap K (AlgebraicClosure K) (w m))) i) =
      ∑ m : Fin n,
        ((embedIntegers K v' ι' ⟨algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i m,
            hdInv i m⟩ : LocalIntegers K v') : AlgebraicClosure (v'.adicCompletion K)) *
        algebraMap (v'.adicCompletion K) (AlgebraicClosure (v'.adicCompletion K))
          (algebraMap K (v'.adicCompletion K) (w m / algebraMap (𝓞 K) K d)) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
    have hdm : ι' (algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K d)) ≠ 0 :=
      (map_ne_zero_iff _ ι'.toRingHom.injective).mpr
        ((map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr hdK)
    have hLHS_alg : ι' (algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i m) =
        ι' (algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K d)) * ι' (M⁻¹.1 i m) := by
      rw [map_mul]; rfl
    have hRHS_alg : algebraMap (v'.adicCompletion K) (AlgebraicClosure (v'.adicCompletion K))
        (algebraMap K (v'.adicCompletion K) (w m / algebraMap (𝓞 K) K d)) =
        ι' (algebraMap K (AlgebraicClosure K) (w m)) /
          ι' (algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K d)) := by
      rw [← IsScalarTower.algebraMap_apply K (v'.adicCompletion K)
        (AlgebraicClosure (v'.adicCompletion K)), ← ι'.commutes, map_div₀, map_div₀]
    change ι' (M⁻¹.1 i m) * ι' (algebraMap K (AlgebraicClosure K) (w m)) =
      ι' (algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i m) *
      algebraMap (v'.adicCompletion K) (AlgebraicClosure (v'.adicCompletion K))
        (algebraMap K (v'.adicCompletion K) (w m / algebraMap (𝓞 K) K d))
    rw [hLHS_alg, hRHS_alg]
    field_simp [hdm]
  rw [hvec]
  exact (LocalIntegers K v').sum_mem fun m _ =>
    (LocalIntegers K v').mul_mem (embedIntegers K v' ι' _).2
      (algebraMap_mem (LocalIntegers K v') ⟨_, hw_v' m⟩)

lemma intValuation_le_of_mem_filter_prod {K : Type} [Field K] [NumberField K]
    (v v' : HeightOneSpectrum (𝓞 K)) (hv' : v ≠ v')
    (x e : 𝓞 K) (hx0 : x ≠ 0)
    (he : e ∈ ((UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span ({x} : Set (𝓞 K)))).filter (· ≠ v.asIdeal)).prod) :
    v'.intValuation e ≤ v'.intValuation x := by
  by_cases he0 : e = 0
  · simp [he0]
  · let Ix : Ideal (𝓞 K) := Ideal.span ({x} : Set (𝓞 K))
    have hIx0 : Ix ≠ ⊥ := by simp [Ix, hx0]
    let facs := UniqueFactorizationMonoid.normalizedFactors Ix
    let J : Ideal (𝓞 K) := (facs.filter (· ≠ v.asIdeal)).prod
    have hJ_dvd : J ∣ Ideal.span ({e} : Set (𝓞 K)) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact he
    have hJ0 : J ≠ ⊥ := by
      intro h0
      have := Multiset.prod_eq_zero_iff.mp h0
      rcases Multiset.mem_filter.mp this with ⟨hp, _⟩
      exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor ⊥ hp).ne_zero rfl
    have heI0 : Ideal.span ({e} : Set (𝓞 K)) ≠ ⊥ := by simp [he0]
    have hcnt_le : Multiset.count v'.asIdeal facs ≤
        Multiset.count v'.asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({e} : Set (𝓞 K)))) := by
      have hle :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hJ0 heI0).mp hJ_dvd
      have h1 := Multiset.le_iff_count.mp hle v'.asIdeal
      have hJ_fac : UniqueFactorizationMonoid.normalizedFactors J =
          facs.filter (· ≠ v.asIdeal) := by
        have hsub : ∀ p ∈ facs.filter (· ≠ v.asIdeal), Prime p ∧ normalize p = p := by
          intro p hp
          have hp1 := (Multiset.mem_filter.mp hp).1
          exact ⟨UniqueFactorizationMonoid.prime_of_normalized_factor p hp1,
            UniqueFactorizationMonoid.normalize_normalized_factor p hp1⟩
        exact UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
          (fun p hp => (hsub p hp).1)
      rw [hJ_fac, Multiset.count_filter_of_pos (fun h => hv' (HeightOneSpectrum.ext h).symm)] at h1
      exact h1
    simp only [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuationDef,
      if_neg he0, if_neg hx0]
    rw [WithZero.exp_le_exp]
    have h1 := associates_count_span_eq_normalizedFactors_count v' e he0
    have h2 := associates_count_span_eq_normalizedFactors_count v' x hx0
    dsimp only [facs, Ix] at hcnt_le
    omega

lemma exists_common_denom_vec {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v₀ : Fin n → K) :
    ∃ t : 𝓞 K, t ≠ 0 ∧
      ∀ i : Fin n, ∃ a : 𝓞 K, algebraMap (𝓞 K) K t * v₀ i = algebraMap (𝓞 K) K a := by
  have ht_ex : ∀ i : Fin n, ∃ t : 𝓞 K, t ≠ 0 ∧
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K t * v₀ i = algebraMap (𝓞 K) K a := by
    intro i
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 K)) (v₀ i) with ⟨⟨a, s⟩, hs⟩
    dsimp only at hs
    exact ⟨s.1, nonZeroDivisors.ne_zero s.2, a, by rw [← hs, IsLocalization.mk'_spec']⟩
  let t : 𝓞 K := ∏ i : Fin n, (ht_ex i).choose
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (ht_ex i).choose_spec.1
  refine ⟨t, ht0, fun i => ?_⟩
  let rest : 𝓞 K := ∏ k ∈ Finset.univ.erase i, (ht_ex k).choose
  have ht_eq : t = rest * (ht_ex i).choose := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rcases (ht_ex i).choose_spec.2 with ⟨ai, hai⟩
  refine ⟨rest * ai, ?_⟩
  rw [ht_eq, map_mul, mul_assoc, hai, map_mul]

lemma exists_crt_approx_elem {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) (hx0 : x ≠ 0)
    (vmax : WithZero (Multiplicative ℤ)) (hvmax_pos : (0 : WithZero (Multiplicative ℤ)) < vmax)
    (γ₀ : (WithZero (Multiplicative ℤ))ˣ) :
    ∃ f e : 𝓞 K, f + e = 1 ∧ v.intValuation f * vmax < γ₀ ∧
      ∀ v' : HeightOneSpectrum (𝓞 K), v ≠ v' → v'.intValuation e ≤ v'.intValuation x := by
  let Ix : Ideal (𝓞 K) := Ideal.span ({x} : Set (𝓞 K))
  have hIx0 : Ix ≠ ⊥ := by simp [Ix, hx0]
  let facs := UniqueFactorizationMonoid.normalizedFactors Ix
  let J : Ideal (𝓞 K) := (facs.filter (· ≠ v.asIdeal)).prod
  have hJ_coprime : ∀ N : ℕ, v.asIdeal ^ N ⊔ J = ⊤ := by
    intro N
    have hcop1 : v.asIdeal ⊔ J = ⊤ := by
      by_cases htop : v.asIdeal ⊔ J = ⊤
      · exact htop
      · exfalso
        have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
        have h1 : v.asIdeal = v.asIdeal ⊔ J := hmax.eq_of_le htop le_sup_left
        have hJle : J ≤ v.asIdeal := le_sup_right.trans h1.symm.le
        rcases v.isPrime.multiset_prod_le.mp hJle with ⟨p, hp_mem, hp_le⟩
        have hp_fac : p ∈ facs := (Multiset.mem_filter.mp hp_mem).1
        have hp_ne_v : p ≠ v.asIdeal := (Multiset.mem_filter.mp hp_mem).2
        have hp_prime : p.IsPrime := (Ideal.mem_normalizedFactors_iff hIx0).mp hp_fac |>.1
        have hp_bot : p ≠ ⊥ :=
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_fac).ne_zero
        have hp_max : p.IsMaximal := hp_prime.isMaximal hp_bot
        exact hp_ne_v (hp_max.eq_of_le v.isPrime.ne_top hp_le)
    exact (Ideal.isCoprime_iff_sup_eq.mpr hcop1).pow_left.sup_eq
  have hvmax_ne : vmax ≠ 0 := ne_of_gt hvmax_pos
  have hpos : (0 : WithZero (Multiplicative ℤ)) < (γ₀ : WithZero (Multiplicative ℤ)) / vmax :=
    div_pos (withZero_pos_of_ne_zero γ₀.ne_zero) hvmax_pos
  rcases WithZero.ne_zero_iff_exists.mp (ne_of_gt hpos) with ⟨m, hm⟩
  let k : ℤ := Multiplicative.toAdd m
  let N : ℕ := (1 - k).toNat
  have hN : WithZero.exp (-(N : ℤ)) * vmax < γ₀ := by
    have hlt : WithZero.exp (-(N : ℤ)) < (γ₀ : WithZero (Multiplicative ℤ)) / vmax := by
      rw [← hm]
      change WithZero.exp (-(N : ℤ)) < WithZero.exp k
      rw [WithZero.exp_lt_exp]
      omega
    have hmul := mul_lt_mul_of_pos_right hlt hvmax_pos
    rwa [div_mul_cancel₀ _ hvmax_ne] at hmul
  have hsup : (1 : 𝓞 K) ∈ v.asIdeal ^ N ⊔ J := by rw [hJ_coprime N]; trivial
  rcases Submodule.mem_sup.mp hsup with ⟨f, hf, e, he, hfe⟩
  have hf_val : v.intValuation f ≤ WithZero.exp (-(N : ℤ)) :=
    (v.intValuation_le_pow_iff_mem f N).mpr hf
  refine ⟨f, e, hfe, (mul_le_mul_left hf_val vmax).trans_lt hN, fun v' hv' => ?_⟩
  exact intValuation_le_of_mem_filter_prod v v' hv' x e hx0 he

lemma local_approx_close_bound {K : Type} [Field K] [NumberField K] {n : ℕ}
    (d : 𝓞 K) (hd0 : d ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (B : GL (Fin n) (v.adicCompletion K)) (j₀ : Fin n)
    (γ₀ : (WithZero (Multiplicative ℤ))ˣ) :
    ∃ w : Fin n → K,
      (∀ i : Fin n,
        Valued.v (algebraMap K (v.adicCompletion K) (w i) - B.1 i j₀) < γ₀) ∧
      (∀ (v' : HeightOneSpectrum (𝓞 K)), v ≠ v' → ∀ m : Fin n,
        algebraMap K (v'.adicCompletion K) (w m / algebraMap (𝓞 K) K d) ∈
          v'.adicCompletionIntegers K) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n → K,
      ∀ i : Fin n, Valued.v (algebraMap K (v.adicCompletion K) (v₀ i) - B.1 i j₀) < γ₀ :=
    ⟨fun i => (dense_algebraMap_adicCompletion v (B.1 i j₀) γ₀).choose,
      fun i => (dense_algebraMap_adicCompletion v (B.1 i j₀) γ₀).choose_spec⟩
  rcases exists_common_denom_vec v₀ with ⟨t, ht0, htv₀⟩
  obtain ⟨vmax, hvmax_ge, hvmax_pos⟩ : ∃ vmax : WithZero (Multiplicative ℤ),
      (∀ i : Fin n, v.valuation K (v₀ i) ≤ vmax) ∧ (0 : WithZero (Multiplicative ℤ)) < vmax :=
    ⟨(Finset.univ : Finset (Fin n)).sup (fun i => v.valuation K (v₀ i)) ⊔ 1,
      fun i => le_trans
        (Finset.le_sup (f := fun j : Fin n => v.valuation K (v₀ j)) (Finset.mem_univ i))
        le_sup_left,
      lt_of_lt_of_le (WithZero.zero_lt_coe 1) le_sup_right⟩
  rcases exists_crt_approx_elem v (d * t) (mul_ne_zero hd0 ht0) vmax hvmax_pos γ₀ with
    ⟨f, e, hfe, hf_lt, he_val⟩
  refine ⟨fun i => algebraMap (𝓞 K) K e * v₀ i, fun i => ?_, fun v' hv' m => ?_⟩
  · have he1 : algebraMap (𝓞 K) K e - 1 = -(algebraMap (𝓞 K) K f) := by
      have := congrArg (algebraMap (𝓞 K) K) hfe
      rw [map_add, map_one] at this
      linear_combination this
    have hw1 : algebraMap (𝓞 K) K e * v₀ i - v₀ i = -(algebraMap (𝓞 K) K f * v₀ i) := by
      calc algebraMap (𝓞 K) K e * v₀ i - v₀ i
          = (algebraMap (𝓞 K) K e - 1) * v₀ i := by ring
        _ = -(algebraMap (𝓞 K) K f * v₀ i) := by rw [he1]; ring
    have hsplit : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K e * v₀ i) - B.1 i j₀ =
        -(algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K f * v₀ i)) +
          (algebraMap K (v.adicCompletion K) (v₀ i) - B.1 i j₀) := by
      rw [← map_neg, ← hw1, map_sub]; ring
    rw [hsplit]
    refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ (hv₀ i))
    rw [Valuation.map_neg, valuedAdicCompletion_algebraMap,
      Valuation.map_mul, HeightOneSpectrum.valuation_of_algebraMap]
    exact (mul_le_mul_right (hvmax_ge i) _).trans_lt hf_lt
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, valuedAdicCompletion_algebraMap,
      Valuation.map_div, HeightOneSpectrum.valuation_of_algebraMap]
    have hd_ne' : v'.intValuation d ≠ 0 := HeightOneSpectrum.intValuation_ne_zero v' d hd0
    rw [withZero_div_le_one_iff hd_ne']
    rcases htv₀ m with ⟨am, ham⟩
    have ht_ne' : v'.intValuation t ≠ 0 := HeightOneSpectrum.intValuation_ne_zero v' t ht0
    have hw_eq : algebraMap (𝓞 K) K e * v₀ m =
        algebraMap (𝓞 K) K (e * am) / algebraMap (𝓞 K) K t := by
      have htK : algebraMap (𝓞 K) K t ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ht0
      rw [eq_div_iff htK, map_mul]
      calc algebraMap (𝓞 K) K e * v₀ m * algebraMap (𝓞 K) K t
          = algebraMap (𝓞 K) K e * (algebraMap (𝓞 K) K t * v₀ m) := by ring
        _ = algebraMap (𝓞 K) K e * algebraMap (𝓞 K) K am := by rw [ham]
    dsimp only
    rw [hw_eq, Valuation.map_div, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_mul,
      withZero_div_le_iff ht_ne']
    calc v'.intValuation e * v'.intValuation am
        ≤ v'.intValuation e * 1 := mul_le_mul_right (v'.intValuation_le_one am) _
      _ = v'.intValuation e := mul_one _
      _ ≤ v'.intValuation (d * t) := he_val v' hv'
      _ = v'.intValuation d * v'.intValuation t := map_mul _ d t

lemma local_approx_Binv_int {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) (v.adicCompletion K)) (j₀ : Fin n)
    (Bmax : WithZero (Multiplicative ℤ)) (hBmax_ge : ∀ k m : Fin n, Valued.v (B⁻¹.1 k m) ≤ Bmax)
    (hBmax_pos : (0 : WithZero (Multiplicative ℤ)) < Bmax) (w : Fin n → K)
    (hw_close : ∀ m : Fin n,
      Valued.v (algebraMap K (v.adicCompletion K) (w m) - B.1 m j₀) ≤ Bmax⁻¹)
    (k : Fin n) :
    (B⁻¹.1.mulVec (fun m => algebraMap K (v.adicCompletion K) (w m))) k ∈
      v.adicCompletionIntegers K := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have hBB : ∑ m : Fin n, B⁻¹.1 k m * B.1 m j₀ = if k = j₀ then 1 else 0 := by
    have h1 : (B⁻¹.1 * B.1) k j₀ = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) k j₀ := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have heq : (B⁻¹.1.mulVec (fun m => algebraMap K (v.adicCompletion K) (w m))) k =
      (B⁻¹.1.mulVec (fun m => algebraMap K (v.adicCompletion K) (w m) - B.1 m j₀)) k +
      (if k = j₀ then 1 else 0) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, hBB]; ring
  rw [heq]
  refine (Valued.v.map_add _ _).trans (max_le ?_ (by split_ifs <;> simp))
  refine valued_sum_le_one v Finset.univ _ fun m _ => ?_
  rw [Valuation.map_mul]
  exact (mul_le_mul' (hBmax_ge k m) (hw_close m)).trans
    (by rw [mul_inv_cancel₀ (ne_of_gt hBmax_pos)])

lemma exists_upper_bound_withZero {α : Type} (s : Finset α)
    (f : α → WithZero (Multiplicative ℤ)) :
    ∃ M : WithZero (Multiplicative ℤ),
      (0 : WithZero (Multiplicative ℤ)) < M ∧ ∀ x ∈ s, f x ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, WithZero.zero_lt_coe 1, by simp⟩
  | @insert a s _ ih =>
    rcases ih with ⟨M, hM, hs⟩
    refine ⟨max (f a) M, lt_of_lt_of_le hM (le_max_right _ _), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact le_trans (hs x hxs) (le_max_right _ _)

lemma local_approx_close_vec {K : Type} [Field K] [NumberField K] {n : ℕ}
    (d : 𝓞 K) (hd0 : d ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (B : GL (Fin n) (v.adicCompletion K)) (j₀ : Fin n) :
    ∃ w : Fin n → K,
      (∀ i : Fin n,
        Valued.v (algebraMap K (v.adicCompletion K) (w i) - B.1 i j₀) ≤ v.intValuation d) ∧
      (∀ k : Fin n,
        (B⁻¹.1.mulVec (fun m => algebraMap K (v.adicCompletion K) (w m))) k ∈
          v.adicCompletionIntegers K) ∧
      (∀ (v' : HeightOneSpectrum (𝓞 K)), v ≠ v' → ∀ m : Fin n,
        algebraMap K (v'.adicCompletion K) (w m / algebraMap (𝓞 K) K d) ∈
          v'.adicCompletionIntegers K) := by
  have hvd_ne : v.intValuation d ≠ 0 := HeightOneSpectrum.intValuation_ne_zero v d hd0
  rcases exists_upper_bound_withZero (Finset.univ : Finset (Fin n × Fin n))
      (fun p => Valued.v (B⁻¹.1 p.1 p.2)) with ⟨Bmax, hBmax_pos, hBmax_all⟩
  have hBmax_ge : ∀ k m : Fin n, Valued.v (B⁻¹.1 k m) ≤ Bmax := fun k m =>
    hBmax_all (k, m) (Finset.mem_univ (k, m))
  have hBmax_inv_ne : Bmax⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hBmax_pos)
  have hγ_ne : min (v.intValuation d) Bmax⁻¹ ≠ 0 := by
    rw [min_def]; split_ifs
    · exact hvd_ne
    · exact hBmax_inv_ne
  let γ₀ : (WithZero (Multiplicative ℤ))ˣ := Units.mk0 (min (v.intValuation d) Bmax⁻¹) hγ_ne
  have hγ_d : (γ₀ : WithZero (Multiplicative ℤ)) ≤ v.intValuation d := by
    change (Units.mk0 _ hγ_ne : WithZero (Multiplicative ℤ)) ≤ _
    rw [Units.val_mk0]; exact min_le_left _ _
  have hγ_B : (γ₀ : WithZero (Multiplicative ℤ)) ≤ Bmax⁻¹ := by
    change (Units.mk0 _ hγ_ne : WithZero (Multiplicative ℤ)) ≤ _
    rw [Units.val_mk0]; exact min_le_right _ _
  rcases local_approx_close_bound d hd0 v B j₀ γ₀ with ⟨w, hw_close, hw_v'⟩
  exact ⟨w, fun i => le_trans (le_of_lt (hw_close i)) hγ_d,
    fun k => local_approx_Binv_int v B j₀ Bmax hBmax_ge hBmax_pos w
      (fun m => le_trans (le_of_lt (hw_close m)) hγ_B) k, hw_v'⟩

lemma local_lattice_approx {K : Type} [Field K] [NumberField K] {n : ℕ}
    (c : ContinuousCocycle K n)
    (M : GL (Fin n) (AlgebraicClosure K))
    (hM : ∀ σ : Gal(AlgebraicClosure K/K),
      Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype (c.toFun σ) =
        M⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom M)
    (d : 𝓞 K) (hd0 : d ≠ 0)
    (hdInv : ∀ i j, algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i j ∈ GlobalIntegers K)
    (v : HeightOneSpectrum (𝓞 K))
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K))
    (B : GL (Fin n) (v.adicCompletion K)) (U : GL (Fin n) (LocalIntegers K v))
    (hBU : Matrix.GeneralLinearGroup.map ι.toRingHom M =
      Matrix.GeneralLinearGroup.map
        (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B *
      Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U)
    (j₀ : Fin n) :
    ∃ (w : Fin n → K) (r : Fin n → v.adicCompletionIntegers K),
      w ∈ latticeOfGL M ∧
      ∀ i : Fin n,
        B.1 i j₀ = algebraMap K (v.adicCompletion K) (w i) +
          algebraMap (𝓞 K) (v.adicCompletion K) d * (r i : v.adicCompletion K) := by
  rcases local_approx_close_vec d hd0 v B j₀ with ⟨w, hw_d, hBw_int, hw_v'⟩
  have hvd_ne : v.intValuation d ≠ 0 := HeightOneSpectrum.intValuation_ne_zero v d hd0
  have hw_mem : w ∈ latticeOfGL M := by
    intro i
    apply isIntegral_of_forall_embed_local
    intro v' ι'
    by_cases hv' : v = v'
    · rcases hv' with rfl
      exact local_approx_same_prime c M hM v ι ι' B U hBU w hBw_int i
    · exact local_approx_diff_prime M d hd0 hdInv v' ι' w (hw_v' v' hv') i
  have hr_mem : ∀ i : Fin n,
      (B.1 i j₀ - algebraMap K (v.adicCompletion K) (w i)) /
        algebraMap (𝓞 K) (v.adicCompletion K) d ∈ v.adicCompletionIntegers K := by
    intro i
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_div]
    have hd_val : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) d) = v.intValuation d := by
      change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K d)) = _
      rw [valuedAdicCompletion_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    rw [hd_val, withZero_div_le_one_iff hvd_ne, ← Valuation.map_neg, neg_sub]
    exact hw_d i
  refine ⟨w, fun i => ⟨_, hr_mem i⟩, hw_mem, fun i => ?_⟩
  have hd_kv : algebraMap (𝓞 K) (v.adicCompletion K) d ≠ 0 := by
    have h1 : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
    change algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K d) ≠ 0
    exact (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr h1
  change B.1 i j₀ = algebraMap K (v.adicCompletion K) (w i) +
    algebraMap (𝓞 K) (v.adicCompletion K) d *
      ((B.1 i j₀ - algebraMap K (v.adicCompletion K) (w i)) /
        algebraMap (𝓞 K) (v.adicCompletion K) d)
  rw [mul_div_cancel₀ _ hd_kv]
  ring

/-! ### Module 5: Moving lemma and Steinitz structure theorem for `O_K`-lattices in `K^n` -/

lemma ideal_mul_ne_of_prime {K : Type} [Field K] [NumberField K]
    (p J : Ideal (𝓞 K)) (hp : p.IsPrime) (hp0 : p ≠ ⊥) (hJ0 : J ≠ ⊥) :
    p * J < J := by
  refine lt_of_le_of_ne Ideal.mul_le_right ?_
  intro heq
  have h1 := congrArg (fun I : Ideal (𝓞 K) =>
    Multiset.count p (UniqueFactorizationMonoid.normalizedFactors I)) heq
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hp0 hJ0] at h1
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp).irreducible
  have hnorm : normalize p = p := by
    rcases normalize_associated p with ⟨u, hu⟩
    have hu1 : (u : Ideal (𝓞 K)) = 1 := (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
    rw [hu1, mul_one] at hu
    exact hu
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, hnorm,
    Multiset.count_add, Multiset.count_singleton_self] at h1
  omega

lemma mem_mul_span_singleton {R : Type} [CommRing R] (I : Ideal R) (a r : R) :
    r ∈ I * Ideal.span ({a} : Set R) ↔ ∃ c ∈ I, c * a = r := by
  constructor
  · intro hr
    exact Submodule.mul_induction_on hr
      (fun x hx y hy => by
        rcases Ideal.mem_span_singleton.mp hy with ⟨q, rfl⟩
        exact ⟨x * q, I.mul_mem_right q hx, by ring⟩)
      (fun {x y} ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ =>
        ⟨c₁ + c₂, I.add_mem hc₁ hc₂, by rw [add_mul, h1, h2]⟩)
  · rintro ⟨c, hc, rfl⟩
    exact Ideal.mul_mem_mul hc (Ideal.subset_span (Set.mem_singleton a))

lemma exists_coprime_ideal_mul {K : Type} [Field K] [NumberField K]
    (I₁ I₂ : Ideal (𝓞 K)) (hI₁ : I₁ ≠ ⊥) (hI₂ : I₂ ≠ ⊥) :
    ∃ (x : K) (I₂' : Ideal (𝓞 K)),
      x ≠ 0 ∧ I₂' ≠ ⊥ ∧ I₁ ⊔ I₂' = ⊤ ∧
      (∀ c ∈ I₂, ∃ r ∈ I₂', x * algebraMap (𝓞 K) K c = algebraMap (𝓞 K) K r) ∧
      (∀ r ∈ I₂', ∃ c ∈ I₂, x * algebraMap (𝓞 K) K c = algebraMap (𝓞 K) K r) := by
  classical
  let S : Finset (Ideal (𝓞 K)) := (UniqueFactorizationMonoid.normalizedFactors I₁).toFinset
  by_cases hS : S = ∅
  · have hI₁_top : I₁ = ⊤ := by
      by_contra hne
      rcases Ideal.exists_le_maximal I₁ hne with ⟨m, hm_max, hI₁m⟩
      have hm_fac : m ∈ UniqueFactorizationMonoid.normalizedFactors I₁ :=
        (Ideal.mem_normalizedFactors_iff hI₁).mpr ⟨hm_max.isPrime, hI₁m⟩
      have : m ∈ S := Multiset.mem_toFinset.mpr hm_fac
      rw [hS] at this
      exact Finset.notMem_empty m this
    refine ⟨1, I₂, one_ne_zero, hI₂, by rw [hI₁_top, top_sup_eq],
      fun c hc => ⟨c, hc, one_mul _⟩, fun r hr => ⟨r, hr, one_mul _⟩⟩
  · rcases Submodule.exists_mem_ne_zero_of_ne_bot hI₂ with ⟨b, hbI₂, hb0⟩
    have hb_dvd : I₂ ∣ Ideal.span ({b} : Set (𝓞 K)) :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I₂).mpr hbI₂)
    rcases hb_dvd with ⟨J, hJeq⟩
    have hJ0 : J ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mul_bot] at hJeq
      have hbmem : b ∈ (⊥ : Ideal (𝓞 K)) := hJeq ▸ Ideal.subset_span (Set.mem_singleton b)
      exact hb0 hbmem
    have hS_prime : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥ := by
      intro p hp
      have hp_fac := Multiset.mem_toFinset.mp hp
      exact ⟨(Ideal.mem_normalizedFactors_iff hI₁).mp hp_fac |>.1,
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_fac).ne_zero⟩
    have hu_ex : ∀ p : S, ∃ u : 𝓞 K, u ∈ J ∧ u ∉ p.1 * J := by
      intro p
      have hlt := ideal_mul_ne_of_prime p.1 J (hS_prime p.1 p.2).1 (hS_prime p.1 p.2).2 hJ0
      exact SetLike.exists_of_lt hlt
    have he_ex : ∀ p : S, ∃ e : 𝓞 K, e ∈ (∏ q ∈ S.erase p.1, q) ∧ 1 - e ∈ p.1 := by
      intro p
      have hp_max : p.1.IsMaximal := (hS_prime p.1 p.2).1.isMaximal (hS_prime p.1 p.2).2
      have hcop : p.1 ⊔ (∏ q ∈ S.erase p.1, q) = ⊤ := by
        by_contra htop
        have h1 : p.1 = p.1 ⊔ (∏ q ∈ S.erase p.1, q) := hp_max.eq_of_le htop le_sup_left
        have hle : (∏ q ∈ S.erase p.1, q) ≤ p.1 := le_sup_right.trans h1.symm.le
        rcases (hS_prime p.1 p.2).1.prod_le.mp hle with ⟨q, hq_mem, hq_le⟩
        have hq_in : q ∈ S := Finset.mem_of_mem_erase hq_mem
        have hq_ne : q ≠ p.1 := Finset.ne_of_mem_erase hq_mem
        have hq_max : q.IsMaximal := (hS_prime q hq_in).1.isMaximal (hS_prime q hq_in).2
        exact hq_ne (hq_max.eq_of_le (hS_prime p.1 p.2).1.ne_top hq_le)
      have h1mem : (1 : 𝓞 K) ∈ p.1 ⊔ (∏ q ∈ S.erase p.1, q) := by rw [hcop]; trivial
      rcases Submodule.mem_sup.mp h1mem with ⟨y, hy, e, he, hye⟩
      refine ⟨e, he, ?_⟩
      have : 1 - e = y := by linear_combination -hye
      rw [this]; exact hy
    let a : 𝓞 K := ∑ p : S, (he_ex p).choose * (hu_ex p).choose
    have haJ : a ∈ J :=
      Submodule.sum_mem J fun p _ => J.mul_mem_left _ (hu_ex p).choose_spec.1
    have ha_not_mem : ∀ p : S, a ∉ p.1 * J := by
      intro p hap
      have hdiff : a - (hu_ex p).choose ∈ p.1 * J := by
        have hsplit : a - (hu_ex p).choose =
            ((he_ex p).choose - 1) * (hu_ex p).choose +
              ∑ q ∈ Finset.univ.erase p, (he_ex q).choose * (hu_ex q).choose := by
          have hsum := Finset.add_sum_erase Finset.univ
            (fun q : S => (he_ex q).choose * (hu_ex q).choose) (Finset.mem_univ p)
          dsimp only [a]
          rw [← hsum]
          ring
        rw [hsplit]
        refine Ideal.add_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
        · have hneg : (he_ex p).choose - 1 ∈ p.1 := by
            have := p.1.neg_mem (he_ex p).choose_spec.2
            simpa using this
          exact Ideal.mul_mem_mul hneg (hu_ex p).choose_spec.1
        · have hqp : q ≠ p := Finset.ne_of_mem_erase hq
          have hp_er : p.1 ∈ S.erase q.1 :=
            Finset.mem_erase.mpr ⟨fun h => hqp (Subtype.ext h.symm), p.2⟩
          have hle : (∏ r ∈ S.erase q.1, r) ≤ p.1 := Ideal.prod_le_inf.trans (Finset.inf_le hp_er)
          exact Ideal.mul_mem_mul (hle (he_ex q).choose_spec.1) (hu_ex q).choose_spec.1
      have hu_mem : (hu_ex p).choose ∈ p.1 * J := by
        have := (p.1 * J).sub_mem hap hdiff
        simpa using this
      exact (hu_ex p).choose_spec.2 hu_mem
    have ha0 : a ≠ 0 := by
      rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨p₀, hp₀⟩
      intro h0
      apply ha_not_mem ⟨p₀, hp₀⟩
      rw [h0]; exact (p₀ * J).zero_mem
    have ha_dvd : J ∣ Ideal.span ({a} : Set (𝓞 K)) :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr haJ)
    rcases ha_dvd with ⟨I₂', hI₂'eq⟩
    have hI₂'0 : I₂' ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mul_bot] at hI₂'eq
      have hamem : a ∈ (⊥ : Ideal (𝓞 K)) := hI₂'eq ▸ Ideal.subset_span (Set.mem_singleton a)
      exact ha0 hamem
    have hcop : I₁ ⊔ I₂' = ⊤ := by
      by_contra hne
      rcases Ideal.exists_le_maximal (I₁ ⊔ I₂') hne with ⟨m, hm_max, hle⟩
      have hI₁m : I₁ ≤ m := le_sup_left.trans hle
      have hI₂'m : I₂' ≤ m := le_sup_right.trans hle
      have hmS : m ∈ S :=
        Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hI₁).mpr ⟨hm_max.isPrime, hI₁m⟩)
      have ham : a ∈ m * J := by
        have h1 : Ideal.span ({a} : Set (𝓞 K)) ≤ m * J := by
          rw [hI₂'eq, mul_comm]
          exact Ideal.mul_mono_left hI₂'m
        exact h1 (Ideal.subset_span (Set.mem_singleton a))
      exact ha_not_mem ⟨m, hmS⟩ ham
    let x : K := algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b
    have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hb0
    have haK : algebraMap (𝓞 K) K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0
    have hx0 : x ≠ 0 := div_ne_zero haK hbK
    have hmul_eq : I₂' * Ideal.span ({b} : Set (𝓞 K)) = I₂ * Ideal.span ({a} : Set (𝓞 K)) := by
      rw [hJeq, hI₂'eq]; ring
    refine ⟨x, I₂', hx0, hI₂'0, hcop, fun c hc => ?_, fun r hr => ?_⟩
    · have hca : c * a ∈ I₂' * Ideal.span ({b} : Set (𝓞 K)) := by
        rw [hmul_eq]
        exact Ideal.mul_mem_mul hc (Ideal.subset_span (Set.mem_singleton a))
      rcases (mem_mul_span_singleton I₂' b (c * a)).mp hca with ⟨r, hr, hrb⟩
      refine ⟨r, hr, ?_⟩
      dsimp only [x]
      rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, mul_comm a c, ← hrb]
    · have hrb : r * b ∈ I₂ * Ideal.span ({a} : Set (𝓞 K)) := by
        rw [← hmul_eq]
        exact Ideal.mul_mem_mul hr (Ideal.subset_span (Set.mem_singleton b))
      rcases (mem_mul_span_singleton I₂ a (r * b)).mp hrb with ⟨c, hc, hca⟩
      refine ⟨c, hc, ?_⟩
      dsimp only [x]
      rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, mul_comm a c, hca]

lemma steinitz_two_ideals {K : Type} [Field K] [NumberField K]
    (I₁ I₂ : Ideal (𝓞 K)) (hI₁ : I₁ ≠ ⊥) (hI₂ : I₂ ≠ ⊥) :
    ∃ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥) (P : GL (Fin 2) K),
      ∀ w : Fin 2 → K,
        (w 0 ∈ (algebraMap (𝓞 K) K) '' (I₁ : Set (𝓞 K)) ∧
          w 1 ∈ (algebraMap (𝓞 K) K) '' (I₂ : Set (𝓞 K))) ↔
        ((P.1.mulVec w) 0 ∈ (algebraMap (𝓞 K) K) '' (I : Set (𝓞 K)) ∧
          (P.1.mulVec w) 1 ∈ Set.range (algebraMap (𝓞 K) K)) := by
  rcases exists_coprime_ideal_mul I₁ I₂ hI₁ hI₂ with ⟨x, I₂', hx0, hI₂'0, hcop, hx_fwd, hx_bwd⟩
  have h1mem : (1 : 𝓞 K) ∈ I₁ ⊔ I₂' := by rw [hcop]; trivial
  rcases Submodule.mem_sup.mp h1mem with ⟨e₁, he₁, e₂, he₂, he12⟩
  let e1K : K := algebraMap (𝓞 K) K e₁
  let e2K : K := algebraMap (𝓞 K) K e₂
  have he12K : e1K + e2K = 1 := by
    dsimp only [e1K, e2K]
    rw [← map_add, he12, map_one]
  let Pmat : Matrix (Fin 2) (Fin 2) K := !![-e2K, e1K * x; 1, x]
  let Pinv : Matrix (Fin 2) (Fin 2) K := !![-1, e1K; x⁻¹, e2K * x⁻¹]
  have hPP' : Pmat * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hx0]; rw [← he12K]; ring
    · field_simp [hx0]; ring
    · field_simp [hx0]; ring
    · field_simp [hx0]; rw [← he12K]
  have hP'P : Pinv * Pmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← he12K]; ring
    · field_simp [hx0]; ring
    · field_simp [hx0]; rw [← he12K]
  let P : GL (Fin 2) K := ⟨Pmat, Pinv, hPP', hP'P⟩
  refine ⟨I₁ * I₂', mul_ne_zero hI₁ hI₂'0, P, fun w => ?_⟩
  have hmul0 : (P.1.mulVec w) 0 = -e2K * w 0 + e1K * x * w 1 := by
    simp [P, Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmul1 : (P.1.mulVec w) 1 = w 0 + x * w 1 := by
    simp [P, Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩
    rcases hx_fwd b hb with ⟨b', hb', hxb'⟩
    rw [hmul0, hmul1, ← ha_eq, ← hb_eq, mul_assoc, hxb']
    constructor
    · refine ⟨-e₂ * a + e₁ * b', ?_, by simp [e1K, e2K]⟩
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_mul he₁ hb')
      have : -e₂ * a = a * (-e₂) := mul_comm _ _
      rw [this]
      exact Ideal.mul_mem_mul ha (I₂'.neg_mem he₂)
    · exact ⟨a + b', by simp⟩
  · rintro ⟨⟨c, hc, hc_eq⟩, ⟨r, hr_eq⟩⟩
    have hw_eq : w = Pinv.mulVec (P.1.mulVec w) := by
      rw [Matrix.mulVec_mulVec, show Pinv * P.1 = 1 from hP'P, Matrix.one_mulVec]
    have hw0 : w 0 = -(P.1.mulVec w 0) + e1K * (P.1.mulVec w 1) := by
      have := congrFun hw_eq 0
      simpa [Pinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hw1 : w 1 = x⁻¹ * (P.1.mulVec w 0) + e2K * x⁻¹ * (P.1.mulVec w 1) := by
      have := congrFun hw_eq 1
      simpa [Pinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    constructor
    · rw [hw0, ← hc_eq, ← hr_eq]
      have hcI₁ : c ∈ I₁ := Ideal.mul_le_left hc
      exact ⟨-c + e₁ * r, I₁.add_mem (I₁.neg_mem hcI₁) (I₁.mul_mem_right r he₁), by simp [e1K]⟩
    · have hcI₂' : c ∈ I₂' := Ideal.mul_le_right hc
      have hmemI₂' : c + e₂ * r ∈ I₂' := I₂'.add_mem hcI₂' (I₂'.mul_mem_right r he₂)
      rcases hx_bwd (c + e₂ * r) hmemI₂' with ⟨b, hb, hbx⟩
      refine ⟨b, hb, ?_⟩
      rw [hw1, ← hc_eq, ← hr_eq]
      have hbx' : algebraMap (𝓞 K) K b =
          x⁻¹ * (algebraMap (𝓞 K) K c + e2K * algebraMap (𝓞 K) K r) := by
        rw [map_add, map_mul] at hbx
        dsimp only [e2K]
        rw [← hbx]; field_simp [hx0]
      rw [hbx']; ring

def shearMat {K : Type} [Field K] (m : ℕ) (dK : K) (s₀ : Fin (m + 1) → K) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun i j =>
    Fin.lastCases (if j = Fin.last (m + 1) then dK⁻¹ else 0)
      (fun k => if j = k.castSucc then 1
        else if j = Fin.last (m + 1) then s₀ k * dK⁻¹ else 0) i

def shearInv {K : Type} [Field K] (m : ℕ) (dK : K) (s₀ : Fin (m + 1) → K) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun i j =>
    Fin.lastCases (if j = Fin.last (m + 1) then dK else 0)
      (fun k => if j = k.castSucc then 1
        else if j = Fin.last (m + 1) then -s₀ k else 0) i

def glShear {K : Type} [Field K] (m : ℕ) (dK : K) (hdK : dK ≠ 0) (s₀ : Fin (m + 1) → K) :
    GL (Fin (m + 2)) K where
  val := shearMat m dK s₀
  inv := shearInv m dK s₀
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, shearMat, shearInv, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Fin.lastCases_last, Fin.sum_univ_castSucc, Fin.castSucc_ne_last, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add]
      by_cases h : j = Fin.last (m + 1)
      · subst h; simp [inv_mul_cancel₀ hdK]
      · simp [h, Ne.symm h]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last k).symm, ↓reduceIte]
      have hsum : (∑ l : Fin (m + 1),
          (if l.castSucc = k.castSucc then (1 : K) else 0) *
            (if j = l.castSucc then 1 else if j = Fin.last (m + 1) then -s₀ l else 0)) =
          (if j = k.castSucc then 1 else if j = Fin.last (m + 1) then -s₀ k else 0) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [Fin.castSucc_inj, hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum]
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Fin.castSucc_ne_last, (Fin.castSucc_ne_last k).symm, ↓reduceIte]
        rw [mul_assoc, inv_mul_cancel₀ hdK, mul_one, neg_add_cancel]
      · simp only [Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero, eq_comm]
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, shearMat, shearInv, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.castSucc_ne_last, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, zero_add]
      by_cases h : j = Fin.last (m + 1)
      · subst h; simp [mul_inv_cancel₀ hdK]
      · simp [h, Ne.symm h]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last k).symm, ↓reduceIte]
      have hsum : (∑ l : Fin (m + 1),
          (if l.castSucc = k.castSucc then (1 : K) else 0) *
            (if j = l.castSucc then 1 else if j = Fin.last (m + 1) then s₀ l * dK⁻¹ else 0)) =
          (if j = k.castSucc then 1 else if j = Fin.last (m + 1) then s₀ k * dK⁻¹ else 0) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [Fin.castSucc_inj, hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum]
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Fin.castSucc_ne_last, (Fin.castSucc_ne_last k).symm, ↓reduceIte]
        ring
      · simp only [Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero, eq_comm]

lemma glShear_inv_mulVec {K : Type} [Field K] (m : ℕ) (dK : K) (hdK : dK ≠ 0)
    (s₀ : Fin (m + 1) → K) (w : Fin (m + 2) → K) :
    ((glShear m dK hdK s₀)⁻¹.1.mulVec w (Fin.last (m + 1)) = dK * w (Fin.last (m + 1))) ∧
    ∀ k : Fin (m + 1),
      (glShear m dK hdK s₀)⁻¹.1.mulVec w k.castSucc =
        w k.castSucc - w (Fin.last (m + 1)) * s₀ k := by
  constructor
  · change (shearInv m dK s₀).mulVec w (Fin.last (m + 1)) = dK * w (Fin.last (m + 1))
    simp [shearInv, Matrix.mulVec, dotProduct]
  · intro k
    change (shearInv m dK s₀).mulVec w k.castSucc = w k.castSucc - w (Fin.last (m + 1)) * s₀ k
    simp only [shearInv, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.castSucc_ne_last, (Fin.castSucc_ne_last k).symm,
      ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro l _ hlk; simp [Fin.castSucc_inj, hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk

def blockMat {K : Type} [Field K] (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun i j =>
    Fin.lastCases (if j = Fin.last (m + 1) then 1 else 0)
      (fun k => Fin.lastCases 0 (fun l => A k l) j) i

lemma blockMat_mul {K : Type} [Field K] (m : ℕ)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    blockMat m A * blockMat m B = blockMat m (A * B) := by
  ext i j
  simp only [blockMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp

lemma blockMat_one {K : Type} [Field K] (m : ℕ) :
    blockMat m (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = 1 := by
  ext i j
  simp only [blockMat, Matrix.of_apply, Matrix.one_apply]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [eq_comm]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [Fin.castSucc_ne_last]
    · simp [Fin.castSucc_inj]

def glBlockDiag {K : Type} [Field K] (m : ℕ) (P' : GL (Fin (m + 1)) K) : GL (Fin (m + 2)) K where
  val := blockMat m P'.1
  inv := blockMat m P'⁻¹.1
  val_inv := by rw [blockMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockMat_one]
  inv_val := by rw [blockMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockMat_one]

lemma glBlockDiag_inv_mulVec {K : Type} [Field K] (m : ℕ) (P' : GL (Fin (m + 1)) K)
    (v : Fin (m + 2) → K) :
    ((glBlockDiag m P')⁻¹.1.mulVec v (Fin.last (m + 1)) = v (Fin.last (m + 1))) ∧
    ∀ k : Fin (m + 1),
      (glBlockDiag m P')⁻¹.1.mulVec v k.castSucc = P'⁻¹.1.mulVec (fun l => v l.castSucc) k := by
  constructor
  · change (blockMat m P'⁻¹.1).mulVec v (Fin.last (m + 1)) = v (Fin.last (m + 1))
    simp [blockMat, Matrix.mulVec, dotProduct]
  · intro k
    change (blockMat m P'⁻¹.1).mulVec v k.castSucc = P'⁻¹.1.mulVec (fun l => v l.castSucc) k
    simp [blockMat, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

def embedTwoMat {K : Type} [Field K] (m : ℕ) (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then A 0 0 else if j = Fin.last (m + 1) then A 0 1 else 0)
    else if i = Fin.last (m + 1) then
      (if j = 0 then A 1 0 else if j = Fin.last (m + 1) then A 1 1 else 0)
    else (if i = j then 1 else 0)

lemma zero_ne_last_add_one (m : ℕ) : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma sum_fin_two_support {K : Type} [Field K] (m : ℕ) (f : Fin (m + 2) → K)
    (hf : ∀ l : Fin (m + 2), l ≠ 0 → l ≠ Fin.last (m + 1) → f l = 0) :
    (∑ l : Fin (m + 2), f l) = f 0 + f (Fin.last (m + 1)) := by
  have h0last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := zero_ne_last_add_one m
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (m + 2)))]
  have hmem : Fin.last (m + 1) ∈ Finset.univ.erase (0 : Fin (m + 2)) :=
    Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f hmem]
  have hrest : (∑ l ∈ (Finset.univ.erase (0 : Fin (m + 2))).erase (Fin.last (m + 1)), f l) = 0 :=
    Finset.sum_eq_zero fun l hl =>
      hf l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  rw [hrest, add_zero]

lemma embedTwoMat_mul {K : Type} [Field K] (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) K) :
    embedTwoMat m A * embedTwoMat m B = embedTwoMat m (A * B) := by
  have h0last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := zero_ne_last_add_one m
  ext i j
  simp only [Matrix.mul_apply, embedTwoMat, Matrix.of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    rw [sum_fin_two_support m _ (fun l hl0 hll => by simp [hl0, hll])]
    simp only [↓reduceIte, h0last.symm]
    by_cases hj0 : j = 0
    · subst hj0; simp [Fin.sum_univ_two]
    · by_cases hjl : j = Fin.last (m + 1)
      · subst hjl; simp [h0last.symm, Fin.sum_univ_two]
      · simp [hj0, hjl]
  · by_cases hil : i = Fin.last (m + 1)
    · subst hil
      simp only [h0last.symm, ↓reduceIte]
      rw [sum_fin_two_support m _ (fun l hl0 hll => by simp [hl0, hll])]
      simp only [↓reduceIte, h0last.symm]
      by_cases hj0 : j = 0
      · subst hj0; simp [Fin.sum_univ_two]
      · by_cases hjl : j = Fin.last (m + 1)
        · subst hjl; simp [h0last.symm, Fin.sum_univ_two]
        · simp [hj0, hjl]
    · simp only [hi0, hil, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]

lemma embedTwoMat_one {K : Type} [Field K] (m : ℕ) :
    embedTwoMat m (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  have h0last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := zero_ne_last_add_one m
  ext i j
  simp only [embedTwoMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi0 : i = 0
  · subst hi0; by_cases hj0 : j = 0 <;> simp [hj0, eq_comm]
  · by_cases hil : i = Fin.last (m + 1)
    · subst hil
      by_cases hj0 : j = 0
      · subst hj0; simp [h0last.symm]
      · by_cases hjl : j = Fin.last (m + 1) <;> simp [h0last.symm, hj0, hjl, eq_comm]
    · simp [hi0, hil]

def glEmbedTwo {K : Type} [Field K] (m : ℕ) (R2 : GL (Fin 2) K) : GL (Fin (m + 2)) K where
  val := embedTwoMat m R2⁻¹.1
  inv := embedTwoMat m R2.1
  val_inv := by
    rw [embedTwoMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, embedTwoMat_one]
  inv_val := by
    rw [embedTwoMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, embedTwoMat_one]

lemma glEmbedTwo_inv_mulVec {K : Type} [Field K] (m : ℕ) (R2 : GL (Fin 2) K)
    (v : Fin (m + 2) → K) :
    ((glEmbedTwo m R2)⁻¹.1.mulVec v 0 =
      R2.1.mulVec ![v 0, v (Fin.last (m + 1))] 0) ∧
    ((glEmbedTwo m R2)⁻¹.1.mulVec v (Fin.last (m + 1)) =
      R2.1.mulVec ![v 0, v (Fin.last (m + 1))] 1) ∧
    (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
      (glEmbedTwo m R2)⁻¹.1.mulVec v i = v i) := by
  have h0last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := zero_ne_last_add_one m
  refine ⟨?_, ?_, fun i hi0 hil => ?_⟩
  · change (embedTwoMat m R2.1).mulVec v 0 = _
    simp only [embedTwoMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [sum_fin_two_support m _ (fun l hl0 hll => by simp [hl0, hll])]
    simp [h0last.symm]
  · change (embedTwoMat m R2.1).mulVec v (Fin.last (m + 1)) = _
    simp only [embedTwoMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
      h0last.symm, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [sum_fin_two_support m _ (fun l hl0 hll => by simp [hl0, hll])]
    simp [h0last.symm]
  · change (embedTwoMat m R2.1).mulVec v i = v i
    simp [embedTwoMat, Matrix.mulVec, dotProduct, hi0, hil]

lemma lattice_steinitz {K : Type} [Field K] [NumberField K] :
    ∀ (m : ℕ) (L : Submodule (𝓞 K) (Fin (m + 1) → K)),
      (∃ d : 𝓞 K, d ≠ 0 ∧
        (∀ w : Fin (m + 1) → 𝓞 K, (fun i => algebraMap (𝓞 K) K (d * w i)) ∈ L) ∧
        (∀ w ∈ L, ∀ i, algebraMap (𝓞 K) K d * w i ∈ Set.range (algebraMap (𝓞 K) K))) →
      ∃ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥) (P : GL (Fin (m + 1)) K),
        ∀ w : Fin (m + 1) → K, w ∈ L ↔
          ∀ i : Fin (m + 1), (P⁻¹.1.mulVec w) i ∈
            (if i = 0 then (algebraMap (𝓞 K) K) '' (I : Set (𝓞 K))
              else Set.range (algebraMap (𝓞 K) K)) := by
  intro m
  induction m with
  | zero =>
    rintro L ⟨d, hd0, hd_in, hd_out⟩
    have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
    let I : Ideal (𝓞 K) :=
      { carrier := {r : 𝓞 K | (fun _ : Fin 1 => algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K d) ∈ L}
        zero_mem' := by
          change (fun _ : Fin 1 => algebraMap (𝓞 K) K 0 / algebraMap (𝓞 K) K d) ∈ L
          have h0 : (fun _ : Fin 1 => algebraMap (𝓞 K) K 0 / algebraMap (𝓞 K) K d) = 0 := by
            ext _; simp
          rw [h0]; exact L.zero_mem
        add_mem' := fun {a b} ha hb => by
          change (fun _ : Fin 1 => algebraMap (𝓞 K) K (a + b) / algebraMap (𝓞 K) K d) ∈ L
          have h := L.add_mem ha hb
          convert h using 1
          ext _; simp [map_add, add_div]
        smul_mem' := fun s {a} ha => by
          change (fun _ : Fin 1 => algebraMap (𝓞 K) K (s • a) / algebraMap (𝓞 K) K d) ∈ L
          have h := L.smul_mem s ha
          convert h using 1
          ext _; simp [Algebra.smul_def, map_mul, mul_div_assoc] }
    have hI0 : I ≠ ⊥ := by
      intro h0
      have hd2 : d * d ∈ I := by
        change (fun _ : Fin 1 => algebraMap (𝓞 K) K (d * d) / algebraMap (𝓞 K) K d) ∈ L
        have h := hd_in (fun _ => 1)
        convert h using 1
        ext _; simp [map_mul, mul_div_cancel_right₀ _ hdK]
      rw [h0] at hd2
      exact mul_ne_zero hd0 hd0 hd2
    let Pmat : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => (algebraMap (𝓞 K) K d)⁻¹
    let Pinv : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => algebraMap (𝓞 K) K d
    have hPP' : Pmat * Pinv = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Pmat, Pinv, Matrix.mul_apply, inv_mul_cancel₀ hdK]
    have hP'P : Pinv * Pmat = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Pmat, Pinv, Matrix.mul_apply, mul_inv_cancel₀ hdK]
    let P : GL (Fin 1) K := ⟨Pmat, Pinv, hPP', hP'P⟩
    refine ⟨I, hI0, P, fun w => ?_⟩
    constructor
    · intro hw i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rw [if_pos rfl]
      rcases hd_out w hw 0 with ⟨r, hr⟩
      refine ⟨r, ?_, by simpa [P, Pinv, Matrix.mulVec, dotProduct] using hr⟩
      change (fun _ : Fin 1 => algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K d) ∈ L
      convert hw using 1
      ext j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      rw [hr, mul_div_cancel_left₀ _ hdK]
    · intro h
      have h0 := h 0
      rw [if_pos rfl] at h0
      rcases h0 with ⟨r, hrI, hr_eq⟩
      have hr_eq' : algebraMap (𝓞 K) K r = algebraMap (𝓞 K) K d * w 0 := by
        simpa [P, Pinv, Matrix.mulVec, dotProduct] using hr_eq
      have hrI' : (fun _ : Fin 1 => algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K d) ∈ L := hrI
      convert hrI' using 1
      ext j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      rw [hr_eq', mul_div_cancel_left₀ _ hdK]
  | succ m ih =>
    rintro L ⟨d, hd0, hd_in, hd_out⟩
    have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
    let J : Ideal (𝓞 K) :=
      { carrier := {r : 𝓞 K | ∃ w ∈ L, algebraMap (𝓞 K) K d * w (Fin.last (m + 1)) =
          algebraMap (𝓞 K) K r}
        zero_mem' := ⟨0, L.zero_mem, by simp⟩
        add_mem' := fun {a b} ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ =>
          ⟨w₁ + w₂, L.add_mem hw₁ hw₂, by simp [mul_add, h1, h2]⟩
        smul_mem' := fun s {a} ⟨w, hw, h1⟩ =>
          ⟨s • w, L.smul_mem s hw, by
            change algebraMap (𝓞 K) K d * (algebraMap (𝓞 K) K s * w (Fin.last (m + 1))) =
              algebraMap (𝓞 K) K (s * a)
            rw [← mul_assoc, mul_comm (algebraMap (𝓞 K) K d), mul_assoc, h1, map_mul]⟩ }
    have hJ0 : J ≠ ⊥ := by
      intro h0
      have hd2 : d * d ∈ J := ⟨fun _ => algebraMap (𝓞 K) K (d * 1), hd_in (fun _ => 1), by
        simp [map_mul]⟩
      rw [h0] at hd2
      exact mul_ne_zero hd0 hd0 hd2
    let snoc0 (u : Fin (m + 1) → K) : Fin (m + 2) → K :=
      Fin.snoc (α := fun _ => K) u 0
    let L' : Submodule (𝓞 K) (Fin (m + 1) → K) :=
      { carrier := {u : Fin (m + 1) → K | snoc0 u ∈ L}
        zero_mem' := by
          change snoc0 0 ∈ L
          have h0 : snoc0 0 = 0 := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc0]
          rw [h0]; exact L.zero_mem
        add_mem' := fun {u₁ u₂} h1 h2 => by
          change snoc0 (u₁ + u₂) ∈ L
          have hadd : snoc0 (u₁ + u₂) = snoc0 u₁ + snoc0 u₂ := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc0]
          rw [hadd]; exact L.add_mem h1 h2
        smul_mem' := fun s {u} hu => by
          change snoc0 (s • u) ∈ L
          have hsmul : snoc0 (s • u) = s • snoc0 u := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc0]
          rw [hsmul]; exact L.smul_mem s hu }
    have hL'_bdd : ∃ d' : 𝓞 K, d' ≠ 0 ∧
        (∀ w : Fin (m + 1) → 𝓞 K, (fun i => algebraMap (𝓞 K) K (d' * w i)) ∈ L') ∧
        (∀ w ∈ L', ∀ i, algebraMap (𝓞 K) K d' * w i ∈ Set.range (algebraMap (𝓞 K) K)) := by
      refine ⟨d, hd0, fun w => ?_, fun w hw i => ?_⟩
      · change snoc0 (fun i => algebraMap (𝓞 K) K (d * w i)) ∈ L
        have h := hd_in (Fin.snoc (α := fun _ => 𝓞 K) w 0)
        convert h using 1
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snoc0]
      · have h := hd_out (snoc0 w) hw i.castSucc
        simpa [snoc0] using h
    rcases ih L' hL'_bdd with ⟨I', hI'0, P', hP'⟩
    let Jf : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := J
    have hJf0 : Jf ≠ 0 := by
      intro h0
      apply hJ0
      rw [eq_bot_iff]
      intro r hr
      have hmem : algebraMap (𝓞 K) K r ∈ Jf := ⟨r, hr, rfl⟩
      rw [h0] at hmem
      have hr0 : algebraMap (𝓞 K) K r = 0 := by simpa using hmem
      exact IsFractionRing.injective (𝓞 K) K (by simpa using hr0)
    have h1_mul : (1 : K) ∈ (Jf : Submodule (𝓞 K) K) *
        ((Jf⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) := by
      rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ hJf0]
      exact ⟨1, Submodule.mem_top, by rw [Algebra.linearMap_apply, map_one]⟩
    have hsplit_list : ∃ (l : List (K × K)),
        (∀ p ∈ l, p.1 ∈ (Jf : Set K) ∧
          p.2 ∈ ((Jf⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Set K)) ∧
        (l.map fun p => p.1 * p.2).sum = 1 :=
      Submodule.mul_induction_on h1_mul
        (fun a ha b hb => ⟨[(a, b)], by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨ha, hb⟩, by simp⟩)
        (fun {x y} ⟨l₁, hl₁, h1⟩ ⟨l₂, hl₂, h2⟩ =>
          ⟨l₁ ++ l₂, fun p hp => (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), by
            rw [List.map_append, List.sum_append, h1, h2]⟩)
    rcases hsplit_list with ⟨l, hl_mem, hl_sum⟩
    have hw_ex : ∀ p : K × K, p ∈ l →
        ∃ w : Fin (m + 2) → K, w ∈ L ∧ algebraMap (𝓞 K) K d * w (Fin.last (m + 1)) = p.1 := by
      intro p hp
      rcases (hl_mem p hp).1 with ⟨r, hrJ, hr_eq⟩
      rcases hrJ with ⟨w, hwL, hw_eq⟩
      exact ⟨w, hwL, hw_eq.trans hr_eq⟩
    classical
    let wOf (p : K × K) : Fin (m + 2) → K :=
      if hp : p ∈ l then (hw_ex p hp).choose else 0
    have hwOf_mem : ∀ p ∈ l, wOf p ∈ L := fun p hp => by
      simp only [wOf, dif_pos hp]; exact (hw_ex p hp).choose_spec.1
    have hwOf_last : ∀ p ∈ l, algebraMap (𝓞 K) K d * wOf p (Fin.last (m + 1)) = p.1 :=
      fun p hp => by
      simp only [wOf, dif_pos hp]; exact (hw_ex p hp).choose_spec.2
    let sVec : Fin (m + 2) → K := fun i =>
      (l.map fun p => (algebraMap (𝓞 K) K d * p.2) * wOf p i).sum
    have hsVec_last : sVec (Fin.last (m + 1)) = 1 := by
      have hcongr : (l.map fun p => (algebraMap (𝓞 K) K d * p.2) * wOf p (Fin.last (m + 1))) =
          l.map (fun p => p.1 * p.2) := by
        refine List.map_congr_left fun p hp => ?_
        calc (algebraMap (𝓞 K) K d * p.2) * wOf p (Fin.last (m + 1))
            = (algebraMap (𝓞 K) K d * wOf p (Fin.last (m + 1))) * p.2 := by ring
          _ = p.1 * p.2 := by rw [hwOf_last p hp]
      dsimp only [sVec]
      rw [hcongr, hl_sum]
    have hsVec_mem : ∀ r ∈ J,
        (fun i => (algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K d) * sVec i) ∈ L := by
      intro r hrJ
      have hcoeff : ∀ p ∈ l, ∃ c : 𝓞 K, algebraMap (𝓞 K) K c = algebraMap (𝓞 K) K r * p.2 := by
        intro p hp
        have hmul : algebraMap (𝓞 K) K r * p.2 ∈
            ((Jf * Jf⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) := by
          rw [FractionalIdeal.coe_mul]
          exact Submodule.mul_mem_mul (⟨r, hrJ, rfl⟩ : algebraMap (𝓞 K) K r ∈ Jf) (hl_mem p hp).2
        rw [mul_inv_cancel₀ hJf0] at hmul
        rcases hmul with ⟨c, _, hc⟩
        exact ⟨c, hc⟩
      have hlist_mem : ∀ l' : List (K × K), (∀ p ∈ l', p ∈ l) →
          (fun i => (l'.map fun p => (algebraMap (𝓞 K) K r * p.2) * wOf p i).sum) ∈ L := by
        intro l' hl'
        induction l' with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          exact L.zero_mem
        | cons p t iht =>
          have hp : p ∈ l := hl' p (List.mem_cons_self ..)
          rcases hcoeff p hp with ⟨c, hc⟩
          have h1 : c • wOf p ∈ L := L.smul_mem c (hwOf_mem p hp)
          have h2 := iht (fun q hq => hl' q (List.mem_cons_of_mem p hq))
          have hsum := L.add_mem h1 h2
          convert hsum using 1
          ext i
          simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
            Algebra.smul_def, hc]
      have hmain := hlist_mem l (fun _ h => h)
      convert hmain using 1
      ext i
      dsimp only [sVec]
      have hmul_sum : ∀ l' : List (K × K),
          (algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K d) *
            (l'.map fun p => (algebraMap (𝓞 K) K d * p.2) * wOf p i).sum =
          (l'.map fun p => (algebraMap (𝓞 K) K r * p.2) * wOf p i).sum := by
        intro l'
        induction l' with
        | nil => simp
        | cons p t iht =>
          simp only [List.map_cons, List.sum_cons, mul_add, iht]
          congr 1
          field_simp [hdK]
      exact hmul_sum l
    let s₀ : Fin (m + 1) → K := fun j => sVec j.castSucc
    let S : GL (Fin (m + 2)) K := glShear m (algebraMap (𝓞 K) K d) hdK s₀
    let B : GL (Fin (m + 2)) K := glBlockDiag m P'
    rcases steinitz_two_ideals I' J hI'0 hJ0 with ⟨I, hI0, R2, hR2⟩
    let E : GL (Fin (m + 2)) K := glEmbedTwo m R2
    let P : GL (Fin (m + 2)) K := S * B * E
    refine ⟨I, hI0, P, fun w => ?_⟩
    have hPinv : P⁻¹.1.mulVec w = E⁻¹.1.mulVec (B⁻¹.1.mulVec (S⁻¹.1.mulVec w)) := by
      have h1 : P⁻¹ = E⁻¹ * B⁻¹ * S⁻¹ := by simp [P, mul_assoc]
      rw [h1, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    let u : Fin (m + 1) → K := fun k => w k.castSucc - w (Fin.last (m + 1)) * s₀ k
    let z : K := algebraMap (𝓞 K) K d * w (Fin.last (m + 1))
    have hSw := glShear_inv_mulVec m (algebraMap (𝓞 K) K d) hdK s₀ w
    have hBSw := glBlockDiag_inv_mulVec m P' (S⁻¹.1.mulVec w)
    let v : Fin (m + 2) → K := B⁻¹.1.mulVec (S⁻¹.1.mulVec w)
    have hv_last : v (Fin.last (m + 1)) = z := hBSw.1.trans hSw.1
    have hv_cast : ∀ k : Fin (m + 1), v k.castSucc = P'⁻¹.1.mulVec u k := fun k => by
      dsimp only [v]
      rw [hBSw.2 k]
      congr 1
      ext l
      exact hSw.2 l
    have hE := glEmbedTwo_inv_mulVec m R2 v
    have hw_split : w ∈ L ↔ u ∈ L' ∧ z ∈ (algebraMap (𝓞 K) K) '' (J : Set (𝓞 K)) := by
      have hdecomp : w = snoc0 u +
          (fun i => (z / algebraMap (𝓞 K) K d) * sVec i) := by
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp only [snoc0, Pi.add_apply, Fin.snoc_last, zero_add, hsVec_last, mul_one, z]
          rw [mul_div_cancel_left₀ _ hdK]
        · simp only [snoc0, Pi.add_apply, Fin.snoc_castSucc, u, z, s₀]
          rw [mul_div_cancel_left₀ _ hdK]; ring
      constructor
      · intro hwL
        rcases hd_out w hwL (Fin.last (m + 1)) with ⟨r, hr⟩
        have hrJ : r ∈ J := ⟨w, hwL, hr.symm⟩
        have hz_mem : z ∈ (algebraMap (𝓞 K) K) '' (J : Set (𝓞 K)) := ⟨r, hrJ, hr⟩
        have hs_mem : (fun i => (z / algebraMap (𝓞 K) K d) * sVec i) ∈ L := by
          dsimp only [z]; rw [← hr]; exact hsVec_mem r hrJ
        have hu_mem : u ∈ L' := by
          change snoc0 u ∈ L
          have hsub := L.sub_mem hwL hs_mem
          convert hsub using 1
          rw [hdecomp]; simp
        exact ⟨hu_mem, hz_mem⟩
      · rintro ⟨huL', ⟨r, hrJ, hrz⟩⟩
        rw [hdecomp]
        refine L.add_mem huL' ?_
        rw [← hrz]
        exact hsVec_mem r hrJ
    have h0_eq : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [hw_split, hP' u, hPinv]
    change (∀ k : Fin (m + 1), P'⁻¹.1.mulVec u k ∈
          if k = 0 then (algebraMap (𝓞 K) K) '' (I' : Set (𝓞 K))
          else Set.range (algebraMap (𝓞 K) K)) ∧
        z ∈ (algebraMap (𝓞 K) K) '' (J : Set (𝓞 K)) ↔
      ∀ i : Fin (m + 2), E⁻¹.1.mulVec v i ∈
        if i = 0 then (algebraMap (𝓞 K) K) '' (I : Set (𝓞 K))
        else Set.range (algebraMap (𝓞 K) K)
    have htwo := hR2 ![v 0, v (Fin.last (m + 1))]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htwo
    have hv0 : v 0 = P'⁻¹.1.mulVec u 0 := hv_cast 0
    constructor
    · rintro ⟨hu_all, hzJ⟩ i
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_pos rfl, hE.1]
        have hpair : v 0 ∈ (algebraMap (𝓞 K) K) '' (I' : Set (𝓞 K)) ∧
            v (Fin.last (m + 1)) ∈ (algebraMap (𝓞 K) K) '' (J : Set (𝓞 K)) :=
          ⟨by rw [hv0]; simpa using hu_all 0, by rw [hv_last]; exact hzJ⟩
        exact (htwo.mp hpair).1
      · by_cases hil : i = Fin.last (m + 1)
        · subst hil
          rw [if_neg (zero_ne_last_add_one m).symm, hE.2.1]
          have hpair : v 0 ∈ (algebraMap (𝓞 K) K) '' (I' : Set (𝓞 K)) ∧
              v (Fin.last (m + 1)) ∈ (algebraMap (𝓞 K) K) '' (J : Set (𝓞 K)) :=
            ⟨by rw [hv0]; simpa using hu_all 0, by rw [hv_last]; exact hzJ⟩
          exact (htwo.mp hpair).2
        · rw [if_neg hi0, hE.2.2 i hi0 hil]
          refine Fin.lastCases (fun _ h => absurd rfl h) (fun k hk0' _ => ?_) i hi0 hil
          have hk0 : k ≠ 0 := fun h => hk0' (by rw [h]; rfl)
          rw [hv_cast k]
          simpa [hk0] using hu_all k
    · intro hall
      have h0 := hall 0
      rw [if_pos rfl, hE.1] at h0
      have hlast := hall (Fin.last (m + 1))
      rw [if_neg (zero_ne_last_add_one m).symm, hE.2.1] at hlast
      have hpair := htwo.mpr ⟨h0, hlast⟩
      refine ⟨fun k => ?_, by rw [← hv_last]; exact hpair.2⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [if_pos rfl, ← hv0]; exact hpair.1
      · rw [if_neg hk0, ← hv_cast k]
        have hkc0 : k.castSucc ≠ 0 := fun h => hk0 (Fin.castSucc_inj.mp h)
        have hkcl : k.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last k
        have hk := hall k.castSucc
        rwa [if_neg hkc0, hE.2.2 k.castSucc hkc0 hkcl] at hk

/-! ### Module 6: Ideal roots, diagonal cocycles, and surjectivity of `Cl(K) → III^{int}` -/

lemma exists_root_generating_ideal {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ (h : ℕ) (a : 𝓞 K) (α : AlgebraicClosure K),
      0 < h ∧ a ≠ 0 ∧ α ≠ 0 ∧
      I ^ h = Ideal.span ({a} : Set (𝓞 K)) ∧
      α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a ∧
      (∀ r ∈ I, algebraMap (𝓞 K) (AlgebraicClosure K) r / α ∈ GlobalIntegers K) ∧
      (∃ (s : List (𝓞 K × GlobalIntegers K)),
        (∀ p ∈ s, p.1 ∈ I) ∧
        (s.map fun p => algebraMap (𝓞 K) (AlgebraicClosure K) p.1 * (p.2 : AlgebraicClosure K)).sum
          = α) := by
  let g : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  let h : ℕ := orderOf g
  have hh : 0 < h := orderOf_pos g
  have hgh : g ^ h = 1 := pow_orderOf_eq_one g
  have hpow_mk0 : ClassGroup.mk0
      ⟨I ^ h, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h hI)⟩ = 1 := by
    have : (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ h =
        ⟨I ^ h, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h hI)⟩ := by
      ext; simp
    rw [← this, map_pow]; exact hgh
  have hprin : (I ^ h).IsPrincipal := (ClassGroup.mk0_eq_one_iff _).mp hpow_mk0
  rcases hprin with ⟨⟨a, ha_eq⟩⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have : I ^ h = ⊥ := by rw [ha_eq, h0, Submodule.span_zero_singleton]
    exact pow_ne_zero h hI this
  rcases IsAlgClosed.exists_pow_nat_eq (algebraMap (𝓞 K) (AlgebraicClosure K) a) hh with ⟨α, hα⟩
  have ha_bar0 : algebraMap (𝓞 K) (AlgebraicClosure K) a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0)
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0, zero_pow (ne_of_gt hh)] at hα; exact ha_bar0 hα.symm
  have hdiv_mem : ∀ r ∈ I, algebraMap (𝓞 K) (AlgebraicClosure K) r / α ∈ GlobalIntegers K := by
    intro r hr
    rw [globalIntegers_iff_isIntegral_OK]
    have hrh : r ^ h ∈ I ^ h := Ideal.pow_mem_pow hr h
    rw [ha_eq, Ideal.mem_span_singleton] at hrh
    rcases hrh with ⟨q, hq⟩
    refine ⟨Polynomial.X ^ h - Polynomial.C q, Polynomial.monic_X_pow_sub_C q (ne_of_gt hh), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, div_pow, hα]
    rw [← map_pow, hq, map_mul, mul_div_cancel_left₀ _ ha_bar0, sub_self]
  let S_gen : Set (GlobalIntegers K) :=
    {z : GlobalIntegers K | ∃ r ∈ I, (z : AlgebraicClosure K) =
      algebraMap (𝓞 K) (AlgebraicClosure K) r / α}
  let J : Ideal (GlobalIntegers K) := Ideal.span S_gen
  have hJh : (1 : GlobalIntegers K) ∈ J ^ h := by
    have ha_in : a ∈ I ^ h := by rw [ha_eq]; exact Ideal.subset_span (Set.mem_singleton a)
    have hpow_mem : ∀ (k : ℕ) (x : 𝓞 K), x ∈ I ^ k →
        ∃ z : GlobalIntegers K, z ∈ J ^ k ∧
          (z : AlgebraicClosure K) = algebraMap (𝓞 K) (AlgebraicClosure K) x / α ^ k := by
      intro k
      induction k with
      | zero =>
        intro x _
        have hx : algebraMap (𝓞 K) (AlgebraicClosure K) x ∈ GlobalIntegers K := by
          rw [globalIntegers_iff_isIntegral_OK]; exact isIntegral_algebraMap
        refine ⟨⟨_, hx⟩, by rw [pow_zero, Ideal.one_eq_top]; trivial, by simp⟩
      | succ k ih =>
        intro x hx
        rw [pow_succ'] at hx
        exact Submodule.mul_induction_on hx
          (fun r hr y hy => by
            rcases ih y hy with ⟨z, hz, hz_eq⟩
            let w : GlobalIntegers K := ⟨algebraMap (𝓞 K) (AlgebraicClosure K) r / α, hdiv_mem r hr⟩
            have hw : w ∈ J := Ideal.subset_span ⟨r, hr, rfl⟩
            refine ⟨w * z, by rw [pow_succ']; exact Ideal.mul_mem_mul hw hz, ?_⟩
            change (algebraMap (𝓞 K) (AlgebraicClosure K) r / α) * (z : AlgebraicClosure K) = _
            rw [hz_eq, map_mul, pow_succ']
            field_simp [hα0])
          (fun {x₁ x₂} ⟨z₁, hz₁, h1⟩ ⟨z₂, hz₂, h2⟩ =>
            ⟨z₁ + z₂, (J ^ (k + 1)).add_mem hz₁ hz₂, by
              change (z₁ : AlgebraicClosure K) + (z₂ : AlgebraicClosure K) = _
              rw [h1, h2, map_add, add_div]⟩)
    rcases hpow_mem h a ha_in with ⟨z, hz, hz_eq⟩
    have hz1 : z = 1 := by
      apply Subtype.ext
      rw [hz_eq, hα, div_self ha_bar0]
      rfl
    rwa [← hz1]
  have h1J : (1 : GlobalIntegers K) ∈ J := Ideal.pow_le_self (ne_of_gt hh) hJh
  have hlist : ∃ (s : List (𝓞 K × GlobalIntegers K)),
      (∀ p ∈ s, p.1 ∈ I) ∧
      (s.map fun p => algebraMap (𝓞 K) (AlgebraicClosure K) p.1 * (p.2 : AlgebraicClosure K)).sum
        = α := by
    have hspan := Submodule.span_induction (s := S_gen) (p := fun y _ =>
      ∃ s : List (𝓞 K × GlobalIntegers K), (∀ p ∈ s, p.1 ∈ I) ∧
        (s.map fun p => algebraMap (𝓞 K) (AlgebraicClosure K) p.1 * (p.2 : AlgebraicClosure K)).sum
          = (y : AlgebraicClosure K) * α)
      (fun y hy => by
        rcases hy with ⟨r, hr, hry⟩
        refine ⟨[(r, 1)], by simp [hr], ?_⟩
        simp [hry, div_mul_cancel₀ _ hα0])
      ⟨[], by simp, by simp⟩
      (fun x y _ _ ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩ =>
        ⟨s₁ ++ s₂, fun p hp => (List.mem_append.mp hp).elim (hs₁ p) (hs₂ p), by
          rw [List.map_append, List.sum_append, h1, h2]
          change _ = ((x : AlgebraicClosure K) + y) * α; ring⟩)
      (fun c x _ ⟨s, hs, h1⟩ =>
        ⟨s.map (fun p => (p.1, c * p.2)),
          fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hs q hq,
          by
            have hsum_mul : ∀ l : List (𝓞 K × GlobalIntegers K),
                ((l.map fun p => (p.1, c * p.2)).map fun p =>
                  algebraMap (𝓞 K) (AlgebraicClosure K) p.1 * (p.2 : AlgebraicClosure K)).sum =
                (c : AlgebraicClosure K) *
                  (l.map fun p => algebraMap (𝓞 K) (AlgebraicClosure K) p.1 *
                    (p.2 : AlgebraicClosure K)).sum := by
              intro l
              induction l with
              | nil => simp
              | cons q l ihl =>
                simp only [List.map_cons, List.sum_cons, ihl]
                change algebraMap (𝓞 K) (AlgebraicClosure K) q.1 *
                    ((c : AlgebraicClosure K) * q.2) + _ = _
                ring
            rw [hsum_mul, h1]
            change (c : AlgebraicClosure K) * ((x : AlgebraicClosure K) * α) =
              ((c : AlgebraicClosure K) * x) * α
            ring⟩)
      h1J
    rcases hspan with ⟨s, hs, hsum⟩
    refine ⟨s, hs, by simpa using hsum⟩
  exact ⟨h, a, α, hh, ha0, hα0, ha_eq, hα, hdiv_mem, hlist⟩

def diagUnitGL {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal fun i : Fin n => if i = ⟨0, hn⟩ then (u : R) else 1
  inv := Matrix.diagonal fun i : Fin n => if i = ⟨0, hn⟩ then ((u⁻¹ : Rˣ) : R) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> simp

lemma diagUnitGL_mul {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u v : Rˣ) :
    diagUnitGL n hn (u * v) = diagUnitGL n hn u * diagUnitGL n hn v := by
  ext i j
  change Matrix.diagonal (fun k : Fin n => if k = (⟨0, hn⟩ : Fin n) then (u : R) * v else 1) i j =
    (Matrix.diagonal (fun k : Fin n => if k = (⟨0, hn⟩ : Fin n) then (u : R) else 1) *
      Matrix.diagonal (fun k : Fin n => if k = (⟨0, hn⟩ : Fin n) then (v : R) else 1)) i j
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> simp

lemma diagUnitGL_one {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    diagUnitGL (R := R) n hn 1 = 1 := by
  ext i j
  simp [diagUnitGL, Matrix.diagonal, Matrix.one_apply]

lemma diagUnitGL_inv {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : Rˣ) :
    (diagUnitGL n hn u)⁻¹ = diagUnitGL n hn u⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← diagUnitGL_mul, mul_inv_cancel, diagUnitGL_one]

lemma diagUnitGL_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (hn : 1 ≤ n) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagUnitGL n hn u) =
      diagUnitGL n hn (Units.map f.toMonoidHom u) := by
  ext i j
  change f (if i = j then if i = (⟨0, hn⟩ : Fin n) then (u : R) else 1 else 0) =
    if i = j then if i = (⟨0, hn⟩ : Fin n) then f (u : R) else 1 else 0
  split_ifs <;> simp

lemma det_diagUnitGL {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagUnitGL n hn u) = u := by
  apply Units.ext
  change (Matrix.diagonal fun i : Fin n => if i = ⟨0, hn⟩ then (u : R) else 1).det = (u : R)
  rw [Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

lemma det_galActGL {K : Type} [Field K] [NumberField K] (n : ℕ)
    (σ : Gal(AlgebraicClosure K/K)) (U : GL (Fin n) (GlobalIntegers K)) :
    Matrix.GeneralLinearGroup.det (galActGL (A := ℤ) (F := K) n σ U) =
      Units.map (restrictGal (A := ℤ) (F := K) σ).toMonoidHom
        (Matrix.GeneralLinearGroup.det U) := by
  apply Units.ext
  change ((restrictGal (A := ℤ) (F := K) σ).mapMatrix U.1).det =
    (restrictGal (A := ℤ) (F := K) σ) U.1.det
  exact (RingHom.map_det (restrictGal (A := ℤ) (F := K) σ) U.1).symm

lemma gl1_eq_diagUnitGL {R : Type} [CommRing R] (U : GL (Fin 1) R) :
    U = diagUnitGL 1 le_rfl (Matrix.GeneralLinearGroup.det U) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  change U.1 0 0 = U.1.det
  rw [Matrix.det_fin_one]

lemma root_gal_quot_mem {K : Type} [Field K] [NumberField K]
    (h : ℕ) (hh : 0 < h) (a : 𝓞 K) (ha0 : a ≠ 0) (α : AlgebraicClosure K)
    (hα : α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a)
    (σ : Gal(AlgebraicClosure K/K)) :
    σ α / α ∈ GlobalIntegers K ∧ α / σ α ∈ GlobalIntegers K := by
  have ha_bar0 : algebraMap (𝓞 K) (AlgebraicClosure K) a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0)
  have hσa : σ (algebraMap (𝓞 K) (AlgebraicClosure K) a) =
      algebraMap (𝓞 K) (AlgebraicClosure K) a := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), σ.commutes]
  have hpow1 : (σ α / α) ^ h = 1 := by
    rw [div_pow, ← map_pow, hα, hσa, div_self ha_bar0]
  have hpow2 : (α / σ α) ^ h = 1 := by
    rw [div_pow, ← map_pow, hα, hσa, div_self ha_bar0]
  constructor
  · exact ⟨Polynomial.X ^ h - 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) (ne_of_gt hh), by
      simp [hpow1]⟩
  · exact ⟨Polynomial.X ^ h - 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) (ne_of_gt hh), by
      simp [hpow2]⟩

def diagCocycleUnit {K : Type} [Field K] [NumberField K]
    (h : ℕ) (hh : 0 < h) (a : 𝓞 K) (ha0 : a ≠ 0) (α : AlgebraicClosure K) (hα0 : α ≠ 0)
    (hα : α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a)
    (σ : Gal(AlgebraicClosure K/K)) : (GlobalIntegers K)ˣ where
  val := ⟨σ α / α, (root_gal_quot_mem h hh a ha0 α hα σ).1⟩
  inv := ⟨α / σ α, (root_gal_quot_mem h hh a ha0 α hα σ).2⟩
  val_inv := by
    apply Subtype.ext
    have hσα0 : σ α ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hα0
    change (σ α / α) * (α / σ α) = 1
    field_simp [hα0, hσα0]
  inv_val := by
    apply Subtype.ext
    have hσα0 : σ α ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hα0
    change (α / σ α) * (σ α / α) = 1
    field_simp [hα0, hσα0]

def diagCocycle {K : Type} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (h : ℕ) (hh : 0 < h) (a : 𝓞 K) (ha0 : a ≠ 0) (α : AlgebraicClosure K) (hα0 : α ≠ 0)
    (hα : α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a) : ContinuousCocycle K n where
  toFun σ := diagUnitGL n hn (diagCocycleUnit h hh a ha0 α hα0 hα σ)
  cocycle' σ τ := by
    rw [galActGL, diagUnitGL_map, ← diagUnitGL_mul]
    congr 1
    apply Units.ext
    apply Subtype.ext
    have hτα0 : τ α ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr hα0
    have hσα0 : σ α ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hα0
    change σ (τ α) / α = (σ α / α) * σ (τ α / α)
    rw [map_div₀]
    field_simp [hα0, hσα0]
  continuous' := by
    let : TopologicalSpace (Gal(AlgebraicClosure K/K)) := krullTopology K (AlgebraicClosure K)
    let : TopologicalSpace (GL (Fin n) (GlobalIntegers K)) := ⊥
    let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {α}
    have hfdE : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
    have hE_nhds : (E.fixingSubgroup : Set Gal(AlgebraicClosure K/K)) ∈
        @nhds _ (krullTopology K (AlgebraicClosure K)) 1 := by
      rw [krullTopology_mem_nhds_one_iff]
      exact ⟨E, hfdE, Set.Subset.rfl⟩
    rw [continuous_iff_continuousAt]
    intro σ
    have hnhds : @nhds (GL (Fin n) (GlobalIntegers K)) ⊥
        (diagUnitGL n hn (diagCocycleUnit h hh a ha0 α hα0 hα σ)) =
        pure (diagUnitGL n hn (diagCocycleUnit h hh a ha0 α hα0 hα σ)) :=
      congrFun (@nhds_discrete (GL (Fin n) (GlobalIntegers K)) ⊥ ⟨rfl⟩) _
    rw [ContinuousAt, hnhds, Filter.tendsto_pure]
    have hcont : Continuous (fun τ : Gal(AlgebraicClosure K/K) => σ⁻¹ * τ) :=
      continuous_const.mul continuous_id
    have hpre : (fun τ : Gal(AlgebraicClosure K/K) => σ⁻¹ * τ) ⁻¹'
        (E.fixingSubgroup : Set Gal(AlgebraicClosure K/K)) ∈
        @nhds _ (krullTopology K (AlgebraicClosure K)) σ :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hE_nhds)
    refine Filter.mem_of_superset hpre fun τ hτ => ?_
    change diagUnitGL n hn (diagCocycleUnit h hh a ha0 α hα0 hα τ) =
      diagUnitGL n hn (diagCocycleUnit h hh a ha0 α hα0 hα σ)
    congr 1
    apply Units.ext
    apply Subtype.ext
    change τ α / α = σ α / α
    have hαE : α ∈ E := IntermediateField.subset_adjoin K {α} rfl
    have hfix : (σ⁻¹ * τ) α = α := hτ ⟨α, hαE⟩
    have hτα : τ α = σ α := by
      calc τ α = σ ((σ⁻¹ * τ) α) := by change τ α = σ (σ.symm (τ α)); simp
        _ = σ α := by rw [hfix]
    rw [hτα]

lemma locallyTrivialAt_of_cohomologous {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) (c₁ c₂ : ContinuousCocycle K n)
    (hcoh : Cohomologous K n c₁ c₂) (h1 : LocallyTrivialAt K v n c₁) :
    LocallyTrivialAt K v n c₂ := by
  rcases hcoh with ⟨V, hV⟩
  intro ι
  rcases h1 ι with ⟨U, hU⟩
  let V_loc : GL (Fin n) (LocalIntegers K v) :=
    Matrix.GeneralLinearGroup.map (embedIntegers K v ι) V
  refine ⟨U * V_loc, fun τ σ hστ => ?_⟩
  rw [hV σ, map_mul, map_mul, hU τ σ hστ]
  have hgalV : Matrix.GeneralLinearGroup.map (embedIntegers K v ι)
        (galActGL (A := ℤ) (F := K) n σ V) =
      galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ V_loc := by
    ext i j
    exact hστ (V.1 i j).1
  rw [hgalV, map_inv, mul_inv_rev, map_mul]
  change V_loc⁻¹ *
      (U⁻¹ * galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ U) *
      galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ V_loc =
    V_loc⁻¹ * U⁻¹ *
      (galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ U *
        galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ V_loc)
  group

lemma diagCocycle_locallyTrivialAt {K : Type} [Field K] [NumberField K]
    (n : ℕ) (hn : 1 ≤ n) (I : Ideal (𝓞 K))
    (h : ℕ) (hh : 0 < h) (a : 𝓞 K) (ha0 : a ≠ 0) (α : AlgebraicClosure K) (hα0 : α ≠ 0)
    (ha_eq : I ^ h = Ideal.span ({a} : Set (𝓞 K)))
    (hα : α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a)
    (v : HeightOneSpectrum (𝓞 K)) :
    LocallyTrivialAt K v n (diagCocycle n hn h hh a ha0 α hα0 hα) := by
  intro ι
  let ev : ℕ := Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)
  rcases HeightOneSpectrum.intValuation_exists_uniformizer v with ⟨π, hπ⟩
  have hπ0 : π ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hcnt_a : Multiset.count v.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({a} : Set (𝓞 K)))) = h * ev := by
    rw [← ha_eq, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
  have hva : v.intValuation a = WithZero.exp (-(h * ev : ℤ)) := by
    simp only [HeightOneSpectrum.intValuation_apply, HeightOneSpectrum.intValuationDef, if_neg ha0]
    rw [associates_count_span_eq_normalizedFactors_count v a ha0, hcnt_a]
    push_cast; rfl
  have hvπ : v.intValuation (π ^ (h * ev)) = WithZero.exp (-(h * ev : ℤ)) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp [mul_comm]
  have hπK : algebraMap (𝓞 K) K (π ^ (h * ev)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (pow_ne_zero _ hπ0)
  have haK : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0
  let q : K := algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K (π ^ (h * ev))
  have hvq : v.valuation K q = 1 := by
    dsimp only [q]
    rw [Valuation.map_div, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, hva, hvπ, div_self (by simp)]
  have hqv_mem : algebraMap K (v.adicCompletion K) q ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, valuedAdicCompletion_algebraMap, hvq]
  have hqv_inv_mem : algebraMap K (v.adicCompletion K) q⁻¹ ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, valuedAdicCompletion_algebraMap,
      Valuation.map_inv, hvq, inv_one]
  let β : AlgebraicClosure (v.adicCompletion K) :=
    algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
      (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (π ^ ev)))
  have hβ0 : β ≠ 0 := by
    have h1 : algebraMap (𝓞 K) K (π ^ ev) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (pow_ne_zero _ hπ0)
    have h2 : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (π ^ ev)) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr h1
    exact (map_ne_zero_iff _
      (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))).injective).mpr h2
  have hια0 : ι α ≠ 0 := (map_ne_zero_iff _ ι.toRingHom.injective).mpr hα0
  have hu_pow : (ι α / β) ^ h =
      algebraMap (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K))
        ⟨algebraMap K (v.adicCompletion K) q, hqv_mem⟩ := by
    rw [div_pow, ← map_pow, hα]
    have hβh : β ^ h =
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (π ^ (h * ev)))) := by
      dsimp only [β]
      rw [← map_pow, ← map_pow, ← map_pow, ← pow_mul, mul_comm ev h]
    have hιa : ι (algebraMap (𝓞 K) (AlgebraicClosure K) a) =
        algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
          (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), ι.commutes,
        IsScalarTower.algebraMap_apply K (v.adicCompletion K)]
    rw [hβh, hιa, ← map_div₀, ← map_div₀]
    rfl
  have hu_inv_pow : (β / ι α) ^ h =
      algebraMap (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K))
        ⟨algebraMap K (v.adicCompletion K) q⁻¹, hqv_inv_mem⟩ := by
    have : β / ι α = (ι α / β)⁻¹ := by field_simp [hβ0, hια0]
    rw [this, inv_pow, hu_pow]
    change (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
      (algebraMap K (v.adicCompletion K) q))⁻¹ =
      algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
        (algebraMap K (v.adicCompletion K) q⁻¹)
    rw [map_inv₀, map_inv₀]
  have hu_mem : ι α / β ∈ LocalIntegers K v :=
    ⟨Polynomial.X ^ h - Polynomial.C ⟨algebraMap K (v.adicCompletion K) q, hqv_mem⟩,
      Polynomial.monic_X_pow_sub_C _ (ne_of_gt hh), by simp [hu_pow]⟩
  have hu_inv_mem : β / ι α ∈ LocalIntegers K v :=
    ⟨Polynomial.X ^ h - Polynomial.C ⟨algebraMap K (v.adicCompletion K) q⁻¹, hqv_inv_mem⟩,
      Polynomial.monic_X_pow_sub_C _ (ne_of_gt hh), by simp [hu_inv_pow]⟩
  let u_loc : (LocalIntegers K v)ˣ :=
    ⟨⟨ι α / β, hu_mem⟩, ⟨β / ι α, hu_inv_mem⟩,
      Subtype.ext (by change (ι α / β) * (β / ι α) = 1; field_simp [hβ0, hια0]),
      Subtype.ext (by change (β / ι α) * (ι α / β) = 1; field_simp [hβ0, hια0])⟩
  refine ⟨diagUnitGL n hn u_loc, fun τ σ hστ => ?_⟩
  dsimp only [diagCocycle]
  rw [diagUnitGL_map, galActGL, diagUnitGL_map, diagUnitGL_inv, ← diagUnitGL_mul]
  congr 1
  apply Units.ext
  apply Subtype.ext
  have hτβ : τ β = β := τ.commutes _
  change ι (σ α / α) = (β / ι α) * τ (ι α / β)
  rw [map_div₀, map_div₀, hτβ, ← hστ α]
  field_simp [hβ0, hια0]

lemma sha_cohomologous_diagCocycle {K : Type} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (c : ContinuousCocycle K n)
    (hc : ∀ v : HeightOneSpectrum (𝓞 K), LocallyTrivialAt K v n c) :
    ∃ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥) (h : ℕ) (hh : 0 < h)
      (a : 𝓞 K) (ha0 : a ≠ 0) (α : AlgebraicClosure K) (hα0 : α ≠ 0),
      I ^ h = Ideal.span ({a} : Set (𝓞 K)) ∧
      ∃ (hα : α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a),
        Cohomologous K n c (diagCocycle n hn h hh a ha0 α hα0 hα) := by
  cases n with
  | zero => omega
  | succ m =>
    rcases hilbert90_GL c with ⟨M, hM⟩
    rcases exists_denom_clear_GL M with ⟨d, hd0, hdM, hdInv⟩
    have hL_bdd : ∃ d' : 𝓞 K, d' ≠ 0 ∧
        (∀ w : Fin (m + 1) → 𝓞 K, (fun i => algebraMap (𝓞 K) K (d' * w i)) ∈ latticeOfGL M) ∧
        (∀ w ∈ latticeOfGL M, ∀ i,
          algebraMap (𝓞 K) K d' * w i ∈ Set.range (algebraMap (𝓞 K) K)) := by
      refine ⟨d, hd0, fun w i => ?_, fun w hw i => ?_⟩
      · have hvec : (M⁻¹.1.mulVec (fun j =>
            algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K (d * w j)))) i =
            ∑ j : Fin (m + 1),
              (algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 i j) *
                algebraMap (𝓞 K) (AlgebraicClosure K) (w j) := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), map_mul]
          ring
        rw [hvec]
        exact (GlobalIntegers K).sum_mem fun j _ =>
          (GlobalIntegers K).mul_mem (hdInv i j)
            ((globalIntegers_iff_isIntegral_OK _).mpr isIntegral_algebraMap)
      · have hvec : algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K d * w i) =
            ∑ j : Fin (m + 1),
              (algebraMap (𝓞 K) (AlgebraicClosure K) d * M.1 i j) *
                (M⁻¹.1.mulVec (fun k => algebraMap K (AlgebraicClosure K) (w k)) j) := by
          have hMM : (M.1.mulVec (M⁻¹.1.mulVec (fun k =>
              algebraMap K (AlgebraicClosure K) (w k)))) i =
              algebraMap K (AlgebraicClosure K) (w i) := by
            rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.one_mulVec]
          rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), ← hMM]
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hint_bar : IsIntegral ℤ (algebraMap K (AlgebraicClosure K)
            (algebraMap (𝓞 K) K d * w i)) := by
          rw [hvec]
          exact (GlobalIntegers K).sum_mem fun j _ => (GlobalIntegers K).mul_mem (hdM i j) (hw j)
        have hint : IsIntegral ℤ (algebraMap (𝓞 K) K d * w i) :=
          (isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective).mp hint_bar
        exact ⟨⟨algebraMap (𝓞 K) K d * w i, hint⟩, rfl⟩
    rcases lattice_steinitz m (latticeOfGL M) hL_bdd with ⟨I, hI0, P, hP⟩
    rcases exists_root_generating_ideal I hI0 with
      ⟨h, a, α, hh, ha0, hα0, ha_eq, hα, hdiv_mem, ⟨s_list, hs_I, hs_sum⟩⟩
    let Dmat : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure K) :=
      Matrix.diagonal fun i : Fin (m + 1) => if i = 0 then α else 1
    let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure K) :=
      Matrix.diagonal fun i : Fin (m + 1) => if i = 0 then α⁻¹ else 1
    have hDD : Dmat * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; split_ifs <;> simp [hα0]
    have hDD' : Dinv * Dmat = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; split_ifs <;> simp [hα0]
    let D : GL (Fin (m + 1)) (AlgebraicClosure K) := ⟨Dmat, Dinv, hDD, hDD'⟩
    let PK : GL (Fin (m + 1)) (AlgebraicClosure K) :=
      Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) P
    let Q : GL (Fin (m + 1)) (AlgebraicClosure K) := PK * D
    let Wmat : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure K) := M⁻¹.1 * Q.1
    let Winv : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure K) := Q⁻¹.1 * M.1
    have hWmat_int : ∀ i j : Fin (m + 1), Wmat i j ∈ GlobalIntegers K := by
      intro i j
      by_cases hj0 : j = 0
      · subst hj0
        have hcol : ∀ r ∈ I, (fun k : Fin (m + 1) => algebraMap (𝓞 K) K r * P.1 k 0) ∈
            latticeOfGL M := by
          intro r hr
          rw [hP]
          intro l
          have hPl : P⁻¹.1.mulVec (fun k => algebraMap (𝓞 K) K r * P.1 k 0) l =
              if l = 0 then algebraMap (𝓞 K) K r else 0 := by
            have hPP : ∑ k : Fin (m + 1), P⁻¹.1 l k * P.1 k 0 = if l = 0 then 1 else 0 := by
              have h1 : (P⁻¹.1 * P.1) l 0 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) l 0 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              simpa [Matrix.mul_apply, Matrix.one_apply] using h1
            simp only [Matrix.mulVec, dotProduct]
            calc ∑ k : Fin (m + 1), P⁻¹.1 l k * (algebraMap (𝓞 K) K r * P.1 k 0)
                = algebraMap (𝓞 K) K r * ∑ k : Fin (m + 1), P⁻¹.1 l k * P.1 k 0 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
              _ = algebraMap (𝓞 K) K r * (if l = 0 then 1 else 0) := by rw [hPP]
              _ = if l = 0 then algebraMap (𝓞 K) K r else 0 := by split_ifs <;> simp
          rw [hPl]
          split_ifs
          · exact ⟨r, hr, rfl⟩
          · exact ⟨0, map_zero _⟩
        have hW0 : Wmat i 0 =
            (s_list.map fun p => (p.2 : AlgebraicClosure K) *
              (M⁻¹.1.mulVec (fun k => algebraMap K (AlgebraicClosure K)
                (algebraMap (𝓞 K) K p.1 * P.1 k 0)) i)).sum := by
          have h1 : Wmat i 0 = α * ∑ k : Fin (m + 1), M⁻¹.1 i k *
              algebraMap K (AlgebraicClosure K) (P.1 k 0) := by
            simp only [Wmat, Q, PK, D, Dmat, Units.val_mul, Matrix.mul_apply,
              Matrix.GeneralLinearGroup.map, Matrix.diagonal]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Finset.sum_ite_eq']
            ring
          rw [h1, ← hs_sum]
          have hlist : ∀ l : List (𝓞 K × GlobalIntegers K),
              (l.map fun p => algebraMap (𝓞 K) (AlgebraicClosure K) p.1 *
                (p.2 : AlgebraicClosure K)).sum *
                (∑ k : Fin (m + 1), M⁻¹.1 i k * algebraMap K (AlgebraicClosure K) (P.1 k 0)) =
              (l.map fun p => (p.2 : AlgebraicClosure K) *
                (M⁻¹.1.mulVec (fun k => algebraMap K (AlgebraicClosure K)
                  (algebraMap (𝓞 K) K p.1 * P.1 k 0)) i)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons p t iht =>
              simp only [List.map_cons, List.sum_cons, add_mul, iht]
              congr 1
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
              ring
          exact hlist s_list
        rw [hW0]
        have hsum_mem : ∀ l : List (𝓞 K × GlobalIntegers K), (∀ p ∈ l, p.1 ∈ I) →
            (l.map fun p => (p.2 : AlgebraicClosure K) *
              (M⁻¹.1.mulVec (fun k => algebraMap K (AlgebraicClosure K)
                (algebraMap (𝓞 K) K p.1 * P.1 k 0)) i)).sum ∈ GlobalIntegers K := by
          intro l hl
          induction l with
          | nil => exact (GlobalIntegers K).zero_mem
          | cons p t iht =>
            simp only [List.map_cons, List.sum_cons]
            exact (GlobalIntegers K).add_mem
              ((GlobalIntegers K).mul_mem p.2.2 (hcol p.1 (hl p (List.mem_cons_self ..)) i))
              (iht fun q hq => hl q (List.mem_cons_of_mem p hq))
        exact hsum_mem s_list hs_I
      · have hcol : (fun k : Fin (m + 1) => P.1 k j) ∈ latticeOfGL M := by
          rw [hP]
          intro l
          have hPl : P⁻¹.1.mulVec (fun k => P.1 k j) l = if l = j then 1 else 0 := by
            have := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) K => X l j) P.inv_val
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using this
          rw [hPl]
          by_cases hl0 : l = 0
          · subst hl0; rw [if_pos rfl, if_neg (Ne.symm hj0)]; exact ⟨0, I.zero_mem, map_zero _⟩
          · rw [if_neg hl0]; split_ifs
            · exact ⟨1, map_one _⟩
            · exact ⟨0, map_zero _⟩
        have hWj : Wmat i j =
            M⁻¹.1.mulVec (fun k => algebraMap K (AlgebraicClosure K) (P.1 k j)) i := by
          simp only [Wmat, Q, PK, D, Dmat, Units.val_mul, Matrix.mul_apply, Matrix.mulVec,
            dotProduct, Matrix.GeneralLinearGroup.map, Matrix.diagonal]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Finset.sum_ite_eq', hj0]
        rw [hWj]
        exact hcol i
    have hWinv_int : ∀ i j : Fin (m + 1), Winv i j ∈ GlobalIntegers K := by
      intro i j
      apply isIntegral_of_forall_embed_local
      intro v ι
      rcases local_factorization c M hM v (hc v) ι with ⟨B, U, hBU⟩
      have hιQinvM : (Matrix.GeneralLinearGroup.map ι.toRingHom (Q⁻¹ * M)).1 =
          ((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1 *
            (Matrix.GeneralLinearGroup.map
              (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B).1) *
          (Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U).1 := by
        rw [map_mul, hBU, Units.val_mul, Units.val_mul, Matrix.mul_assoc]
      have hWinv_eq : ι (Winv i j) =
          (((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1 *
            (Matrix.GeneralLinearGroup.map
              (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))) B).1) *
          (Matrix.GeneralLinearGroup.map (LocalIntegers K v).subtype U).1) i j :=
        congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) _ => X i j) hιQinvM
      rw [hWinv_eq, Matrix.mul_apply]
      refine (LocalIntegers K v).sum_mem fun j₀ _ => (LocalIntegers K v).mul_mem ?_ (U.1 j₀ j).2
      have hlat_to_loc : ∀ w ∈ latticeOfGL M, ∀ l : Fin (m + 1),
          ((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1.mulVec
            (fun k => algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (w k)))) l ∈ LocalIntegers K v := by
        intro w hw l
        have hQinv_entry : ∀ k : Fin (m + 1), Q⁻¹.1 l k =
            (if l = 0 then α⁻¹ else 1) * algebraMap K (AlgebraicClosure K) (P⁻¹.1 l k) :=
          fun k => by
          have h1 : Q⁻¹ = D⁻¹ * PK⁻¹ := mul_inv_rev PK D
          have h2 : PK⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) P⁻¹ :=
            (map_inv _ P).symm
          rw [h1, Units.val_mul, Matrix.mul_apply]
          change ∑ r : Fin (m + 1), Dinv l r * PK⁻¹.1 r k = _
          rw [Finset.sum_eq_single l]
          · simp only [Dinv, Matrix.diagonal_apply_eq]; rw [h2]; rfl
          · intro r _ hrl; simp [Dinv, Matrix.diagonal_apply_ne _ (Ne.symm hrl)]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        have hvec : ((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1.mulVec
              (fun k => algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                (algebraMap K (v.adicCompletion K) (w k)))) l =
            (if l = 0 then ι α⁻¹ else 1) *
              ι (algebraMap K (AlgebraicClosure K) (P⁻¹.1.mulVec w l)) := by
          have hιvec : ∀ k, algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (w k)) =
              ι (algebraMap K (AlgebraicClosure K) (w k)) := fun k => by
            rw [← IsScalarTower.algebraMap_apply K (v.adicCompletion K), ← ι.commutes]
          change ∑ k : Fin (m + 1), ι (Q⁻¹.1 l k) *
            algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (w k)) = _
          simp_rw [hιvec, hQinv_entry, map_mul]
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [mul_assoc]
        rw [hvec]
        have hPw := (hP w).mp hw l
        by_cases hl0 : l = 0
        · subst hl0
          rw [if_pos rfl] at hPw ⊢
          rcases hPw with ⟨x, hxI, hx_eq⟩
          rw [← hx_eq]
          have heq : ι α⁻¹ * ι (algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K x)) =
              (embedIntegers K v ι ⟨algebraMap (𝓞 K) (AlgebraicClosure K) x / α, hdiv_mem x hxI⟩ :
                AlgebraicClosure (v.adicCompletion K)) := by
            change _ = ι (algebraMap (𝓞 K) (AlgebraicClosure K) x / α)
            rw [map_div₀, map_inv₀, ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K),
              div_eq_mul_inv, mul_comm]
          rw [heq]
          exact (embedIntegers K v ι _).2
        · rw [if_neg hl0] at hPw ⊢
          rcases hPw with ⟨x, hx_eq⟩
          rw [one_mul, ← hx_eq]
          have hx_int : algebraMap (𝓞 K) (AlgebraicClosure K) x ∈ GlobalIntegers K :=
            (globalIntegers_iff_isIntegral_OK _).mpr isIntegral_algebraMap
          have heq : ι (algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K x)) =
              (embedIntegers K v ι ⟨_, hx_int⟩ : AlgebraicClosure (v.adicCompletion K)) := by
            change _ = ι (algebraMap (𝓞 K) (AlgebraicClosure K) x)
            rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
          rw [heq]
          exact (embedIntegers K v ι _).2
      rcases local_lattice_approx c M hM d hd0 hdInv v ι B U hBU j₀ with ⟨w, r, hwL, hBcol⟩
      have hmat_entry : (((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1 *
            (Matrix.GeneralLinearGroup.map
              (algebraMap (v.adicCompletion K)
                (AlgebraicClosure (v.adicCompletion K))) B).1) i j₀) =
          ((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1.mulVec
            (fun k => algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (w k)))) i +
          ∑ k : Fin (m + 1),
            algebraMap (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K)) (r k) *
              ((Matrix.GeneralLinearGroup.map ι.toRingHom Q⁻¹).1.mulVec
                (fun l => algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                  (algebraMap K (v.adicCompletion K)
                    (algebraMap (𝓞 K) K (d * if l = k then 1 else 0))))) i := by
        change ∑ k : Fin (m + 1), ι (Q⁻¹.1 i k) *
            algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) (B.1 k j₀) =
          (∑ k : Fin (m + 1), ι (Q⁻¹.1 i k) *
            algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (w k))) +
          ∑ k : Fin (m + 1),
            algebraMap (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K)) (r k) *
              ∑ l : Fin (m + 1), ι (Q⁻¹.1 i l) *
                algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                  (algebraMap K (v.adicCompletion K)
                    (algebraMap (𝓞 K) K (d * if l = k then 1 else 0)))
        have hB_rw : ∀ k, algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (B.1 k j₀) =
            algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (w k)) +
            algebraMap (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K)) (r k) *
              algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
                (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K d)) := fun k => by
          rw [hBcol k, map_add, map_mul, mul_comm]
          rfl
        simp_rw [hB_rw, mul_add, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsingle : (∑ l : Fin (m + 1), ι (Q⁻¹.1 i l) *
            algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K)
                (algebraMap (𝓞 K) K (d * if l = k then 1 else 0)))) =
            ι (Q⁻¹.1 i k) * algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
              (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K d)) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hsingle]; ring
      rw [hmat_entry]
      refine (LocalIntegers K v).add_mem (hlat_to_loc w hwL i)
        ((LocalIntegers K v).sum_mem fun k _ => (LocalIntegers K v).mul_mem
          (algebraMap_mem (LocalIntegers K v) (r k)) ?_)
      have hdk_mem' : (fun l : Fin (m + 1) =>
          algebraMap (𝓞 K) K (d * if l = k then 1 else 0)) ∈ latticeOfGL M := by
        intro r₀
        have hvec : (M⁻¹.1.mulVec (fun l => algebraMap K (AlgebraicClosure K)
              (algebraMap (𝓞 K) K (d * if l = k then 1 else 0)))) r₀ =
            algebraMap (𝓞 K) (AlgebraicClosure K) d * M⁻¹.1 r₀ k := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single k]
          · simp [← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), mul_comm]
          · intro l _ hlk; simp [hlk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hvec]
        exact hdInv r₀ k
      exact hlat_to_loc _ hdk_mem' i
    let W_val : Matrix (Fin (m + 1)) (Fin (m + 1)) (GlobalIntegers K) :=
      Matrix.of fun i j => ⟨Wmat i j, hWmat_int i j⟩
    let W_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) (GlobalIntegers K) :=
      Matrix.of fun i j => ⟨Winv i j, hWinv_int i j⟩
    have hWW : W_val * W_inv = 1 := by
      ext i j
      have h1 : Wmat * Winv = 1 := by
        dsimp only [Wmat, Winv]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) _ => X i j) h1
      by_cases hij : i = j <;>
        simpa [W_val, W_inv, Matrix.mul_apply, Matrix.one_apply, hij] using h2
    have hWW' : W_inv * W_val = 1 := by
      ext i j
      have h1 : Winv * Wmat = 1 := by
        dsimp only [Wmat, Winv]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.1, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h2 := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) _ => X i j) h1
      by_cases hij : i = j <;>
        simpa [W_val, W_inv, Matrix.mul_apply, Matrix.one_apply, hij] using h2
    let W : GL (Fin (m + 1)) (GlobalIntegers K) := ⟨W_val, W_inv, hWW, hWW'⟩
    have hW_sub : Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype W = M⁻¹ * Q := by
      ext i j; rfl
    refine ⟨I, hI0, h, hh, a, ha0, α, hα0, ha_eq, hα, W, fun σ => ?_⟩
    apply Units.ext
    ext i j
    have hmap : Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype
          (W⁻¹ * c.toFun σ * galActGL (A := ℤ) (F := K) (m + 1) σ W) =
        Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype
          ((diagCocycle (m + 1) hn h hh a ha0 α hα0 hα).toFun σ) := by
      rw [map_mul, map_mul, map_inv, hW_sub, hM σ]
      have hgalW : Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype
            (galActGL (A := ℤ) (F := K) (m + 1) σ W) =
          Matrix.GeneralLinearGroup.map σ.toRingHom (M⁻¹ * Q) := by
        ext r s; rfl
      rw [hgalW, map_mul, map_inv, mul_inv_rev, inv_inv]
      have hsimp : Q⁻¹ * M * (M⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom M) *
          ((Matrix.GeneralLinearGroup.map σ.toRingHom M)⁻¹ *
            Matrix.GeneralLinearGroup.map σ.toRingHom Q) =
          Q⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom Q := by group
      rw [hsimp]
      have hσPK : Matrix.GeneralLinearGroup.map σ.toRingHom PK = PK := by
        ext r s
        exact σ.commutes (P.1 r s)
      have hQeq : Q⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom Q =
          D⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom D := by
        dsimp only [Q]
        rw [mul_inv_rev, map_mul, hσPK]
        group
      rw [hQeq]
      ext r s
      have hLHS : (D⁻¹ * Matrix.GeneralLinearGroup.map σ.toRingHom D).1 r s =
          if r = s then if r = 0 then σ α / α else 1 else 0 := by
        rw [Units.val_mul, Matrix.mul_apply]
        change ∑ k : Fin (m + 1), Dinv r k * σ (Dmat k s) = _
        rw [Finset.sum_eq_single r]
        · simp only [Dinv, Dmat, Matrix.diagonal_apply_eq]
          by_cases hrs : r = s
          · subst hrs
            rw [Matrix.diagonal_apply_eq]
            by_cases hr0 : r = 0 <;> simp [hr0, div_eq_inv_mul]
          · rw [Matrix.diagonal_apply_ne _ hrs, map_zero, mul_zero, if_neg hrs]
        · intro k _ hkr; simp [Dinv, Matrix.diagonal_apply_ne _ (Ne.symm hkr)]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hRHS : (Matrix.GeneralLinearGroup.map (GlobalIntegers K).subtype
          ((diagCocycle (m + 1) hn h hh a ha0 α hα0 hα).toFun σ)).1 r s =
          if r = s then if r = 0 then σ α / α else 1 else 0 := by
        change ((Matrix.diagonal fun i : Fin (m + 1) =>
          if i = (⟨0, hn⟩ : Fin (m + 1)) then
            ((diagCocycleUnit h hh a ha0 α hα0 hα σ : (GlobalIntegers K)ˣ) : GlobalIntegers K)
          else 1) r s).1 = _
        by_cases hrs : r = s
        · subst hrs
          rw [Matrix.diagonal_apply_eq, if_pos rfl]
          by_cases hr0 : r = 0
          · subst hr0; rfl
          · have hr0' : r ≠ (⟨0, hn⟩ : Fin (m + 1)) := hr0
            rw [if_neg hr0', if_neg hr0]; rfl
        · rw [Matrix.diagonal_apply_ne _ hrs, if_neg hrs]; rfl
      exact hLHS.trans hRHS.symm
    have := congrArg (fun X : GL (Fin (m + 1)) (AlgebraicClosure K) => X.1 i j) hmap
    exact this.symm

/-! ### Module 7: Injectivity on `Cl(K)`, determinant compatibility, and proof of `main` -/

lemma ideal_eq_of_pow_eq {K : Type} [Field K] [NumberField K]
    (A B : Ideal (𝓞 K)) (hA : A ≠ ⊥) (hB : B ≠ ⊥) (N : ℕ) (hN : 0 < N)
    (hpow : A ^ N = B ^ N) : A = B := by
  have hfac : UniqueFactorizationMonoid.normalizedFactors A =
      UniqueFactorizationMonoid.normalizedFactors B := by
    have h1 := congrArg UniqueFactorizationMonoid.normalizedFactors hpow
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow] at h1
    ext p
    have hc := congrArg (Multiset.count p) h1
    simp only [Multiset.count_nsmul] at hc
    exact Nat.eq_of_mul_eq_mul_left hN hc
  have hA_ass := UniqueFactorizationMonoid.prod_normalizedFactors hA
  have hB_ass := UniqueFactorizationMonoid.prod_normalizedFactors hB
  rw [hfac] at hA_ass
  rcases hA_ass.symm.trans hB_ass with ⟨u, hu⟩
  have hu1 : (u : Ideal (𝓞 K)) = 1 :=
    (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
  rw [hu1, mul_one] at hu
  exact hu

lemma ideal_span_mul_eq_span {R : Type} [CommRing R] (a b : R) :
    Ideal.span ({a} : Set R) * Ideal.span ({b} : Set R) = Ideal.span ({a * b} : Set R) :=
  Ideal.span_singleton_mul_span_singleton a b

lemma ideal_span_pow_eq_span {R : Type} [CommRing R] (a : R) (n : ℕ) :
    (Ideal.span ({a} : Set R)) ^ n = Ideal.span ({a ^ n} : Set R) := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, ih, ideal_span_mul_eq_span, pow_succ]

lemma diagCocycle_cohomologous_iff {K : Type} [Field K] [NumberField K]
    (n : ℕ) (hn : 1 ≤ n)
    (I₁ I₂ : Ideal (𝓞 K)) (hI₁ : I₁ ≠ ⊥) (hI₂ : I₂ ≠ ⊥)
    (h₁ : ℕ) (hh₁ : 0 < h₁) (a₁ : 𝓞 K) (ha₁ : a₁ ≠ 0)
    (α₁ : AlgebraicClosure K) (hα₁ : α₁ ≠ 0)
    (hI₁_pow : I₁ ^ h₁ = Ideal.span ({a₁} : Set (𝓞 K)))
    (hα₁_pow : α₁ ^ h₁ = algebraMap (𝓞 K) (AlgebraicClosure K) a₁)
    (h₂ : ℕ) (hh₂ : 0 < h₂) (a₂ : 𝓞 K) (ha₂ : a₂ ≠ 0)
    (α₂ : AlgebraicClosure K) (hα₂ : α₂ ≠ 0)
    (hI₂_pow : I₂ ^ h₂ = Ideal.span ({a₂} : Set (𝓞 K)))
    (hα₂_pow : α₂ ^ h₂ = algebraMap (𝓞 K) (AlgebraicClosure K) a₂) :
    Cohomologous K n
      (diagCocycle n hn h₁ hh₁ a₁ ha₁ α₁ hα₁ hα₁_pow)
      (diagCocycle n hn h₂ hh₂ a₂ ha₂ α₂ hα₂ hα₂_pow) ↔
    ClassGroup.mk0 ⟨I₁, mem_nonZeroDivisors_of_ne_zero hI₁⟩ =
      ClassGroup.mk0 ⟨I₂, mem_nonZeroDivisors_of_ne_zero hI₂⟩ := by
  have ha₁_bar : algebraMap (𝓞 K) (AlgebraicClosure K) a₁ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha₁)
  have ha₂_bar : algebraMap (𝓞 K) (AlgebraicClosure K) a₂ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha₂)
  let N : ℕ := h₁ * h₂
  have hN : 0 < N := Nat.mul_pos hh₁ hh₂
  constructor
  · rintro ⟨U, hU⟩
    let u : (GlobalIntegers K)ˣ := Matrix.GeneralLinearGroup.det U
    let u_val : AlgebraicClosure K := (u : GlobalIntegers K).1
    have hu0 : u_val ≠ 0 := by
      intro h0
      have h1 : (u : GlobalIntegers K) * (u⁻¹ : (GlobalIntegers K)ˣ) = 1 := u.val_inv
      have h2 := congrArg Subtype.val h1
      change u_val * ((u⁻¹ : (GlobalIntegers K)ˣ) : GlobalIntegers K).1 = 1 at h2
      rw [h0, zero_mul] at h2
      exact zero_ne_one h2
    have hfix : ∀ σ : Gal(AlgebraicClosure K/K),
        σ (α₂ / (α₁ * u_val)) = α₂ / (α₁ * u_val) := by
      intro σ
      have hdet := congrArg Matrix.GeneralLinearGroup.det (hU σ)
      simp only [diagCocycle, map_mul, map_inv, det_diagUnitGL, det_galActGL] at hdet
      have hval := congrArg (fun x : (GlobalIntegers K)ˣ => (x : GlobalIntegers K).1) hdet
      have hinv_u : ((u⁻¹ : (GlobalIntegers K)ˣ) : GlobalIntegers K).1 = u_val⁻¹ := by
        have h1 : u_val * ((u⁻¹ : (GlobalIntegers K)ˣ) : GlobalIntegers K).1 = 1 :=
          congrArg Subtype.val u.val_inv
        exact eq_inv_of_mul_eq_one_right h1
      change σ α₂ / α₂ =
        ((u⁻¹ : (GlobalIntegers K)ˣ) : GlobalIntegers K).1 * (σ α₁ / α₁) * σ u_val at hval
      rw [hinv_u] at hval
      have hσα₁ : σ α₁ ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hα₁
      have hσu : σ u_val ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hu0
      rw [map_div₀, map_mul]
      field_simp [hα₁, hu0, hσα₁, hσu] at hval ⊢
      linear_combination hval
    rcases fixed_all_gal_mem_range (α₂ / (α₁ * u_val)) hfix with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hq
      exact div_ne_zero hα₂ (mul_ne_zero hα₁ hu0) hq.symm
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (𝓞 K)) q with ⟨⟨r, s⟩, hrs⟩
    dsimp only at hrs
    have hs0 : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, IsLocalization.mk'_zero] at hrs
      exact hq0 hrs.symm
    have hrs_eq : algebraMap (𝓞 K) K r = algebraMap (𝓞 K) K s * q := by
      rw [← hrs, IsLocalization.mk'_spec']
    have hq_bar : algebraMap (𝓞 K) (AlgebraicClosure K) r * (α₁ * u_val) =
        algebraMap (𝓞 K) (AlgebraicClosure K) s * α₂ := by
      have h1 := congrArg (algebraMap K (AlgebraicClosure K)) hrs_eq
      rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K),
        ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), hq] at h1
      rw [h1]
      have hα₁u : α₁ * u_val ≠ 0 := mul_ne_zero hα₁ hu0
      field_simp [hα₁u]
    have hpow_eq : algebraMap (𝓞 K) (AlgebraicClosure K) (r ^ N * a₁ ^ h₂) * u_val ^ N =
        algebraMap (𝓞 K) (AlgebraicClosure K) (s ^ N * a₂ ^ h₁) := by
      have h1 := congrArg (· ^ N) hq_bar
      simp only [mul_pow, ← map_pow] at h1
      have hα₁N : α₁ ^ N = algebraMap (𝓞 K) (AlgebraicClosure K) (a₁ ^ h₂) := by
        dsimp only [N]; rw [pow_mul, hα₁_pow, map_pow]
      have hα₂N : α₂ ^ N = algebraMap (𝓞 K) (AlgebraicClosure K) (a₂ ^ h₁) := by
        dsimp only [N]; rw [mul_comm, pow_mul, hα₂_pow, map_pow]
      rw [hα₁N, hα₂N] at h1
      rw [map_mul, map_mul]
      linear_combination h1
    have hrat_uN : ∃ k : K, algebraMap K (AlgebraicClosure K) k = u_val ^ N := by
      let k : K := algebraMap (𝓞 K) K (s ^ N * a₂ ^ h₁) / algebraMap (𝓞 K) K (r ^ N * a₁ ^ h₂)
      refine ⟨k, ?_⟩
      dsimp only [k]
      have hden0 : algebraMap (𝓞 K) (AlgebraicClosure K) (r ^ N * a₁ ^ h₂) ≠ 0 := by
        rw [map_mul, map_pow, map_pow]
        have hr_bar : algebraMap (𝓞 K) (AlgebraicClosure K) r ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
          exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
            ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hr0)
        exact mul_ne_zero (pow_ne_zero _ hr_bar) (pow_ne_zero _ ha₁_bar)
      rw [map_div₀, ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K),
        ← IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), ← hpow_eq,
        mul_div_cancel_left₀ _ hden0]
    rcases hrat_uN with ⟨k, hk⟩
    have hk_int : IsIntegral ℤ k :=
      (isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective).mp
        (hk ▸ ((GlobalIntegers K).pow_mem (u : GlobalIntegers K).2 N))
    have hkinv_int : IsIntegral ℤ k⁻¹ := by
      apply (isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective).mp
      rw [map_inv₀, hk]
      have hinv_u : u_val⁻¹ = ((u⁻¹ : (GlobalIntegers K)ˣ) : GlobalIntegers K).1 :=
        (eq_inv_of_mul_eq_one_right (congrArg Subtype.val u.val_inv)).symm
      rw [← inv_pow, hinv_u]
      exact (GlobalIntegers K).pow_mem ((u⁻¹ : (GlobalIntegers K)ˣ) : GlobalIntegers K).2 N
    let ε : (𝓞 K)ˣ :=
      ⟨⟨k, hk_int⟩, ⟨k⁻¹, hkinv_int⟩,
        Subtype.ext (mul_inv_cancel₀ (by
          intro h0; change k = 0 at h0; rw [h0, map_zero] at hk; exact pow_ne_zero N hu0 hk.symm)),
        Subtype.ext (inv_mul_cancel₀ (by
          intro h0; change k = 0 at h0; rw [h0, map_zero] at hk; exact pow_ne_zero N hu0 hk.symm))⟩
    have hOK_eq : r ^ N * a₁ ^ h₂ * (ε : 𝓞 K) = (s : 𝓞 K) ^ N * a₂ ^ h₁ := by
      have hinj : Function.Injective (algebraMap (𝓞 K) (AlgebraicClosure K)) := by
        intro x y hxy
        rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K),
          IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)] at hxy
        exact IsFractionRing.injective (𝓞 K) K
          ((algebraMap K (AlgebraicClosure K)).injective hxy)
      apply hinj
      rw [map_mul]
      have hε_bar : algebraMap (𝓞 K) (AlgebraicClosure K) (ε : 𝓞 K) = u_val ^ N := by
        rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
        exact hk
      rw [hε_bar]
      exact hpow_eq
    have hspan_eq : (Ideal.span ({r} : Set (𝓞 K)) * I₁) ^ N =
        (Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)) * I₂) ^ N := by
      rw [mul_pow, mul_pow, ideal_span_pow_eq_span, ideal_span_pow_eq_span]
      have hI₁N : I₁ ^ N = Ideal.span ({a₁ ^ h₂} : Set (𝓞 K)) := by
        dsimp only [N]; rw [pow_mul, hI₁_pow, ideal_span_pow_eq_span]
      have hI₂N : I₂ ^ N = Ideal.span ({a₂ ^ h₁} : Set (𝓞 K)) := by
        dsimp only [N]; rw [mul_comm, pow_mul, hI₂_pow, ideal_span_pow_eq_span]
      rw [hI₁N, hI₂N, ideal_span_mul_eq_span, ideal_span_mul_eq_span, ← hOK_eq,
        ← ideal_span_mul_eq_span (r ^ N * a₁ ^ h₂) (ε : 𝓞 K),
        Ideal.span_singleton_eq_top.mpr ε.isUnit, ← Ideal.one_eq_top, mul_one]
    have hmul_ideal : Ideal.span ({r} : Set (𝓞 K)) * I₁ =
        Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)) * I₂ :=
      ideal_eq_of_pow_eq _ _
        (mul_ne_zero (by simp [hr0]) hI₁) (mul_ne_zero (by simp [hs0]) hI₂) N hN hspan_eq
    have hmk_eq : ClassGroup.mk0 ⟨Ideal.span ({r} : Set (𝓞 K)) * I₁,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by simp [hr0]) hI₁)⟩ =
        ClassGroup.mk0 ⟨Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)) * I₂,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by simp [hs0]) hI₂)⟩ := by
      congr 1; exact Subtype.ext hmul_ideal
    have hsplit_r : (⟨Ideal.span ({r} : Set (𝓞 K)) * I₁,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by simp [hr0]) hI₁)⟩ :
            nonZeroDivisors (Ideal (𝓞 K))) =
        ⟨Ideal.span ({r} : Set (𝓞 K)), mem_nonZeroDivisors_of_ne_zero (by simp [hr0])⟩ *
        ⟨I₁, mem_nonZeroDivisors_of_ne_zero hI₁⟩ := Subtype.ext rfl
    have hsplit_s : (⟨Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)) * I₂,
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by simp [hs0]) hI₂)⟩ :
            nonZeroDivisors (Ideal (𝓞 K))) =
        ⟨Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)), mem_nonZeroDivisors_of_ne_zero (by simp [hs0])⟩ *
        ⟨I₂, mem_nonZeroDivisors_of_ne_zero hI₂⟩ := Subtype.ext rfl
    rw [hsplit_r, hsplit_s, map_mul, map_mul] at hmk_eq
    have hr1 : ClassGroup.mk0 ⟨Ideal.span ({r} : Set (𝓞 K)),
        mem_nonZeroDivisors_of_ne_zero (by simp [hr0])⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨r, rfl⟩⟩
    have hs1 : ClassGroup.mk0 ⟨Ideal.span ({(s : 𝓞 K)} : Set (𝓞 K)),
        mem_nonZeroDivisors_of_ne_zero (by simp [hs0])⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨(s : 𝓞 K), rfl⟩⟩
    rw [hr1, hs1, one_mul, one_mul] at hmk_eq
    exact hmk_eq
  · intro hmk
    let J : Ideal (𝓞 K) := I₁ * I₂ ^ (h₂ - 1)
    have hJ0 : J ≠ ⊥ := mul_ne_zero hI₁ (pow_ne_zero _ hI₂)
    have hJ_mk : ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩ = 1 := by
      have hJ_eq : (⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
          ⟨I₁, mem_nonZeroDivisors_of_ne_zero hI₁⟩ *
            (⟨I₂, mem_nonZeroDivisors_of_ne_zero hI₂⟩ :
              nonZeroDivisors (Ideal (𝓞 K))) ^ (h₂ - 1) := by
        ext; simp [J]
      rw [hJ_eq, map_mul, map_pow, hmk, ← pow_succ', Nat.sub_add_cancel hh₂, ← map_pow]
      have hpow_eq : ((⟨I₂, mem_nonZeroDivisors_of_ne_zero hI₂⟩ :
            nonZeroDivisors (Ideal (𝓞 K))) ^ h₂) =
          ⟨Ideal.span ({a₂} : Set (𝓞 K)), mem_nonZeroDivisors_of_ne_zero (by simp [ha₂])⟩ := by
        ext; simp [hI₂_pow]
      rw [hpow_eq]
      exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨a₂, rfl⟩⟩
    rcases (ClassGroup.mk0_eq_one_iff _).mp hJ_mk with ⟨⟨r, hr_eq⟩⟩
    have hr0 : r ≠ 0 := by
      intro h0
      have : J = ⊥ := by rw [hr_eq, h0, Submodule.span_zero_singleton]
      exact hJ0 this
    have hmul_ideal : Ideal.span ({a₂} : Set (𝓞 K)) * I₁ = Ideal.span ({r} : Set (𝓞 K)) * I₂ := by
      have hr_eq' : J = Ideal.span ({r} : Set (𝓞 K)) := hr_eq
      rw [← hI₂_pow, mul_comm, ← hr_eq']
      dsimp only [J]
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hh₂]
    have hspan_pow : Ideal.span ({a₂ ^ N * a₁ ^ h₂} : Set (𝓞 K)) =
        Ideal.span ({r ^ N * a₂ ^ h₁} : Set (𝓞 K)) := by
      have h1 := congrArg (· ^ N) hmul_ideal
      rw [mul_pow, mul_pow, ideal_span_pow_eq_span, ideal_span_pow_eq_span] at h1
      have hI₁N : I₁ ^ N = Ideal.span ({a₁ ^ h₂} : Set (𝓞 K)) := by
        dsimp only [N]; rw [pow_mul, hI₁_pow, ideal_span_pow_eq_span]
      have hI₂N : I₂ ^ N = Ideal.span ({a₂ ^ h₁} : Set (𝓞 K)) := by
        dsimp only [N]; rw [mul_comm, pow_mul, hI₂_pow, ideal_span_pow_eq_span]
      rw [hI₁N, hI₂N, ideal_span_mul_eq_span, ideal_span_mul_eq_span] at h1
      exact h1
    rcases Ideal.span_singleton_eq_span_singleton.mp hspan_pow with ⟨ε, hε⟩
    let u_val : AlgebraicClosure K :=
      (algebraMap (𝓞 K) (AlgebraicClosure K) r * α₂) /
        (algebraMap (𝓞 K) (AlgebraicClosure K) a₂ * α₁)
    have hr_bar : algebraMap (𝓞 K) (AlgebraicClosure K) r ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K)]
      exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hr0)
    have hu_pow : u_val ^ N = algebraMap (𝓞 K) (AlgebraicClosure K) (ε : 𝓞 K) := by
      dsimp only [u_val]
      rw [div_pow, mul_pow, mul_pow, ← map_pow, ← map_pow]
      have hα₁N : α₁ ^ N = algebraMap (𝓞 K) (AlgebraicClosure K) (a₁ ^ h₂) := by
        dsimp only [N]; rw [pow_mul, hα₁_pow, map_pow]
      have hα₂N : α₂ ^ N = algebraMap (𝓞 K) (AlgebraicClosure K) (a₂ ^ h₁) := by
        dsimp only [N]; rw [mul_comm, pow_mul, hα₂_pow, map_pow]
      rw [hα₁N, hα₂N, ← map_mul, ← map_mul, ← hε, map_mul]
      have hden0 : algebraMap (𝓞 K) (AlgebraicClosure K) (a₂ ^ N * a₁ ^ h₂) ≠ 0 := by
        rw [map_mul, map_pow, map_pow]
        exact mul_ne_zero (pow_ne_zero _ ha₂_bar) (pow_ne_zero _ ha₁_bar)
      rw [mul_div_cancel_left₀ _ hden0]
    have hu_mem : u_val ∈ GlobalIntegers K := by
      rw [globalIntegers_iff_isIntegral_OK]
      exact ⟨Polynomial.X ^ N - Polynomial.C (ε : 𝓞 K),
        Polynomial.monic_X_pow_sub_C _ (ne_of_gt hN), by simp [hu_pow]⟩
    have hu_inv_mem : u_val⁻¹ ∈ GlobalIntegers K := by
      rw [globalIntegers_iff_isIntegral_OK]
      have h1 : algebraMap (𝓞 K) (AlgebraicClosure K) (ε : 𝓞 K) *
          algebraMap (𝓞 K) (AlgebraicClosure K) ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
        rw [← map_mul]; simp
      have hinv_pow : (u_val⁻¹) ^ N =
          algebraMap (𝓞 K) (AlgebraicClosure K) ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
        rw [inv_pow, hu_pow]
        exact (eq_inv_of_mul_eq_one_right h1).symm
      exact ⟨Polynomial.X ^ N - Polynomial.C ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K),
        Polynomial.monic_X_pow_sub_C _ (ne_of_gt hN), by simp [hinv_pow]⟩
    have hu0 : u_val ≠ 0 :=
      div_ne_zero (mul_ne_zero hr_bar hα₂) (mul_ne_zero ha₂_bar hα₁)
    let u : (GlobalIntegers K)ˣ :=
      ⟨⟨u_val, hu_mem⟩, ⟨u_val⁻¹, hu_inv_mem⟩,
        Subtype.ext (mul_inv_cancel₀ hu0), Subtype.ext (inv_mul_cancel₀ hu0)⟩
    refine ⟨diagUnitGL n hn u, fun σ => ?_⟩
    rw [diagUnitGL_inv, galActGL, diagUnitGL_map]
    dsimp only [diagCocycle]
    rw [← diagUnitGL_mul, ← diagUnitGL_mul]
    congr 1
    apply Units.ext
    apply Subtype.ext
    have hσr : σ (algebraMap (𝓞 K) (AlgebraicClosure K) r) =
        algebraMap (𝓞 K) (AlgebraicClosure K) r := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), σ.commutes]
    have hσa₂ : σ (algebraMap (𝓞 K) (AlgebraicClosure K) a₂) =
        algebraMap (𝓞 K) (AlgebraicClosure K) a₂ := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure K), σ.commutes]
    have hσα₁ : σ α₁ ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hα₁
    change σ α₂ / α₂ = u_val⁻¹ * (σ α₁ / α₁) * σ u_val
    dsimp only [u_val]
    rw [map_div₀, map_mul, map_mul, hσr, hσa₂]
    field_simp [hr_bar, ha₂_bar, hα₁, hα₂, hσα₁]

lemma gl1_mul_cohomologous_step {K : Type} [Field K] [NumberField K]
    (σ : Gal(AlgebraicClosure K/K))
    (U₁ U₂ U₃ B₁ B₂ : GL (Fin 1) (GlobalIntegers K)) :
    (U₁⁻¹ * B₁ * galActGL (A := ℤ) (F := K) 1 σ U₁) *
      (U₂⁻¹ * B₂ * galActGL (A := ℤ) (F := K) 1 σ U₂) =
    (U₃⁻¹ * (U₁ * U₂))⁻¹ *
      (U₃⁻¹ * (B₁ * B₂) * galActGL (A := ℤ) (F := K) 1 σ U₃) *
      galActGL (A := ℤ) (F := K) 1 σ (U₃⁻¹ * (U₁ * U₂)) := by
  have hcomm : ∀ A B : GL (Fin 1) (GlobalIntegers K), A * B = B * A := by
    intro A B
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Subalgebra.coe_mul, mul_comm]
  let d₁ := galActGL (A := ℤ) (F := K) 1 σ U₁
  let d₂ := galActGL (A := ℤ) (F := K) 1 σ U₂
  let d₃ := galActGL (A := ℤ) (F := K) 1 σ U₃
  have hgal_mul : galActGL (A := ℤ) (F := K) 1 σ (U₃⁻¹ * (U₁ * U₂)) = d₃⁻¹ * (d₁ * d₂) := by
    simp only [d₁, d₂, d₃, map_mul, map_inv]
  rw [hgal_mul, mul_inv_rev, mul_inv_rev, inv_inv]
  have hmid : B₁ * (d₁ * (U₂⁻¹ * (B₂ * d₂))) = U₂⁻¹ * (B₁ * (B₂ * (d₁ * d₂))) := by
    rw [hcomm d₁ (U₂⁻¹ * (B₂ * d₂)), mul_assoc U₂⁻¹ (B₂ * d₂) d₁, ← mul_assoc B₁ U₂⁻¹,
      hcomm B₁ U₂⁻¹, mul_assoc U₂⁻¹ B₁, mul_assoc B₂ d₂ d₁, hcomm d₂ d₁]
  calc U₁⁻¹ * B₁ * d₁ * (U₂⁻¹ * B₂ * d₂)
      = U₁⁻¹ * (B₁ * (d₁ * (U₂⁻¹ * (B₂ * d₂)))) := by simp only [mul_assoc]
    _ = U₁⁻¹ * (U₂⁻¹ * (B₁ * (B₂ * (d₁ * d₂)))) := by rw [hmid]
    _ = U₂⁻¹ * (U₁⁻¹ * (B₁ * (B₂ * (d₁ * d₂)))) := by
        rw [← mul_assoc, hcomm U₁⁻¹ U₂⁻¹, mul_assoc]
    _ = U₂⁻¹ * U₁⁻¹ * U₃ * (U₃⁻¹ * (B₁ * B₂) * d₃) * (d₃⁻¹ * (d₁ * d₂)) := by
        simp only [mul_assoc, mul_inv_cancel_left]

def classRepIdeal {K : Type} [Field K] [NumberField K] (g : ClassGroup (𝓞 K)) :
    nonZeroDivisors (Ideal (𝓞 K)) :=
  (ClassGroup.mk0_surjective g).choose

lemma classRepIdeal_mk0 {K : Type} [Field K] [NumberField K] (g : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (classRepIdeal g) = g :=
  (ClassGroup.mk0_surjective g).choose_spec

lemma classRepIdeal_ne_bot {K : Type} [Field K] [NumberField K] (g : ClassGroup (𝓞 K)) :
    (classRepIdeal g : Ideal (𝓞 K)) ≠ ⊥ :=
  nonZeroDivisors.ne_zero (classRepIdeal g).2

def classRepCocycle {K : Type} [Field K] [NumberField K]
    (m : ℕ) (hm : 1 ≤ m) (g : ClassGroup (𝓞 K)) : ContinuousCocycle K m :=
  let rd := exists_root_generating_ideal (classRepIdeal g : Ideal (𝓞 K)) (classRepIdeal_ne_bot g)
  diagCocycle m hm rd.choose rd.choose_spec.choose_spec.choose_spec.1
    rd.choose_spec.choose rd.choose_spec.choose_spec.choose_spec.2.1
    rd.choose_spec.choose_spec.choose rd.choose_spec.choose_spec.choose_spec.2.2.1
    rd.choose_spec.choose_spec.choose_spec.2.2.2.2.1

lemma classRepCocycle_locallyTrivialAt {K : Type} [Field K] [NumberField K]
    (m : ℕ) (hm : 1 ≤ m) (g : ClassGroup (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) :
    LocallyTrivialAt K v m (classRepCocycle m hm g) := by
  let rd := exists_root_generating_ideal (classRepIdeal g : Ideal (𝓞 K)) (classRepIdeal_ne_bot g)
  exact diagCocycle_locallyTrivialAt m hm _ rd.choose rd.choose_spec.choose_spec.choose_spec.1
    rd.choose_spec.choose rd.choose_spec.choose_spec.choose_spec.2.1
    rd.choose_spec.choose_spec.choose rd.choose_spec.choose_spec.choose_spec.2.2.1
    rd.choose_spec.choose_spec.choose_spec.2.2.2.1
    rd.choose_spec.choose_spec.choose_spec.2.2.2.2.1 v

lemma classRepCocycle_cohomologous_iff {K : Type} [Field K] [NumberField K]
    (m : ℕ) (hm : 1 ≤ m) (g₁ g₂ : ClassGroup (𝓞 K)) :
    Cohomologous K m (classRepCocycle m hm g₁) (classRepCocycle m hm g₂) ↔ g₁ = g₂ := by
  let rd₁ := exists_root_generating_ideal (classRepIdeal g₁ : Ideal (𝓞 K)) (classRepIdeal_ne_bot g₁)
  let rd₂ := exists_root_generating_ideal (classRepIdeal g₂ : Ideal (𝓞 K)) (classRepIdeal_ne_bot g₂)
  have hiff := diagCocycle_cohomologous_iff m hm
    (classRepIdeal g₁ : Ideal (𝓞 K)) (classRepIdeal g₂ : Ideal (𝓞 K))
    (classRepIdeal_ne_bot g₁) (classRepIdeal_ne_bot g₂)
    rd₁.choose rd₁.choose_spec.choose_spec.choose_spec.1
    rd₁.choose_spec.choose rd₁.choose_spec.choose_spec.choose_spec.2.1
    rd₁.choose_spec.choose_spec.choose rd₁.choose_spec.choose_spec.choose_spec.2.2.1
    rd₁.choose_spec.choose_spec.choose_spec.2.2.2.1
    rd₁.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    rd₂.choose rd₂.choose_spec.choose_spec.choose_spec.1
    rd₂.choose_spec.choose rd₂.choose_spec.choose_spec.choose_spec.2.1
    rd₂.choose_spec.choose_spec.choose rd₂.choose_spec.choose_spec.choose_spec.2.2.1
    rd₂.choose_spec.choose_spec.choose_spec.2.2.2.1
    rd₂.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  change Cohomologous K m _ _ ↔ _ at hiff
  rw [classRepIdeal_mk0 g₁, classRepIdeal_mk0 g₂] at hiff
  exact hiff

lemma classRepCocycle_cohomologous_diag {K : Type} [Field K] [NumberField K]
    (m : ℕ) (hm : 1 ≤ m) (g : ClassGroup (𝓞 K))
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (h : ℕ) (hh : 0 < h)
    (a : 𝓞 K) (ha0 : a ≠ 0) (α : AlgebraicClosure K) (hα0 : α ≠ 0)
    (hI_pow : I ^ h = Ideal.span ({a} : Set (𝓞 K)))
    (hα_pow : α ^ h = algebraMap (𝓞 K) (AlgebraicClosure K) a) :
    Cohomologous K m (classRepCocycle m hm g)
      (diagCocycle m hm h hh a ha0 α hα0 hα_pow) ↔
    g = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ := by
  let rd := exists_root_generating_ideal (classRepIdeal g : Ideal (𝓞 K)) (classRepIdeal_ne_bot g)
  have hiff := diagCocycle_cohomologous_iff m hm
    (classRepIdeal g : Ideal (𝓞 K)) I (classRepIdeal_ne_bot g) hI
    rd.choose rd.choose_spec.choose_spec.choose_spec.1
    rd.choose_spec.choose rd.choose_spec.choose_spec.choose_spec.2.1
    rd.choose_spec.choose_spec.choose rd.choose_spec.choose_spec.choose_spec.2.2.1
    rd.choose_spec.choose_spec.choose_spec.2.2.2.1
    rd.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    h hh a ha0 α hα0 hI_pow hα_pow
  rw [classRepIdeal_mk0 g] at hiff
  exact hiff

def shaPhi {K : Type} [Field K] [NumberField K]
    (m : ℕ) (hm : 1 ≤ m) (g : ClassGroup (𝓞 K)) : IntegralSha K m :=
  ⟨Quot.mk (Cohomologous K m) (classRepCocycle m hm g), fun v c' hc' => by
    have hcoh : Cohomologous K m (classRepCocycle m hm g) c' :=
      (cohomologous_equiv K m).symm ((quot_mk_eq_iff K m c' (classRepCocycle m hm g)).mp hc')
    exact locallyTrivialAt_of_cohomologous v m _ _ hcoh
      (classRepCocycle_locallyTrivialAt m hm g v)⟩

lemma shaPhi_bijective {K : Type} [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) :
    Function.Bijective (shaPhi (K := K) m hm) := by
  constructor
  · intro g₁ g₂ h12
    have hq : Quot.mk (Cohomologous K m) (classRepCocycle m hm g₁) =
        Quot.mk (Cohomologous K m) (classRepCocycle m hm g₂) := congrArg Subtype.val h12
    exact (classRepCocycle_cohomologous_iff m hm g₁ g₂).mp ((quot_mk_eq_iff K m _ _).mp hq)
  · intro x
    rcases Quot.exists_rep x.1 with ⟨c, hc_rep⟩
    have hloc : ∀ v, LocallyTrivialAt K v m c := fun v => x.2 v c hc_rep
    rcases sha_cohomologous_diagCocycle hm c hloc with
      ⟨I, hI, h, hh, a, ha0, α, hα0, ha_eq, hα, hcoh1⟩
    let g : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    have hcoh2 : Cohomologous K m (diagCocycle m hm h hh a ha0 α hα0 hα)
        (classRepCocycle m hm g) :=
      (cohomologous_equiv K m).symm
        ((classRepCocycle_cohomologous_diag m hm g I hI h hh a ha0 α hα0 ha_eq hα).mpr rfl)
    refine ⟨g, Subtype.ext ?_⟩
    rw [← hc_rep]
    exact (Quot.sound ((cohomologous_equiv K m).trans hcoh1 hcoh2)).symm

lemma mo43702_main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
      ∃ (e : IntegralSha K n ≃ ClassGroup (𝓞 K))
        (e₁ : IntegralSha K 1 ≃ ClassGroup (𝓞 K)),
        (∀ x : IntegralSha K n,
          x.1 = Quot.mk (Cohomologous K n) (trivialCocycle K n) → e x = 1) ∧
        (∀ (x : IntegralSha K n) (y : IntegralSha K 1)
          (c : ContinuousCocycle K n) (c₁ : ContinuousCocycle K 1),
          Quot.mk (Cohomologous K n) c = x.1 →
          Quot.mk (Cohomologous K 1) c₁ = y.1 →
          (∀ σ, Matrix.GeneralLinearGroup.det (c₁.toFun σ) =
            Matrix.GeneralLinearGroup.det (c.toFun σ)) →
          e x = e₁ y) ∧
        (∀ (x y z : IntegralSha K 1) (c₁ c₂ c₃ : ContinuousCocycle K 1),
          Quot.mk (Cohomologous K 1) c₁ = x.1 →
          Quot.mk (Cohomologous K 1) c₂ = y.1 →
          Quot.mk (Cohomologous K 1) c₃ = z.1 →
          (∀ σ, c₃.toFun σ = c₁.toFun σ * c₂.toFun σ) →
          e₁ z = e₁ x * e₁ y) := by
  intro K _ _ n hn
  let e : IntegralSha K n ≃ ClassGroup (𝓞 K) :=
    (Equiv.ofBijective (shaPhi (K := K) n hn) (shaPhi_bijective n hn)).symm
  let e₁ : IntegralSha K 1 ≃ ClassGroup (𝓞 K) :=
    (Equiv.ofBijective (shaPhi (K := K) 1 le_rfl) (shaPhi_bijective 1 le_rfl)).symm
  have he_iff : ∀ (x : IntegralSha K n) (g : ClassGroup (𝓞 K)),
      e x = g ↔ shaPhi n hn g = x :=
    fun x g => (Equiv.symm_apply_eq _).trans eq_comm
  have he₁_iff : ∀ (x : IntegralSha K 1) (g : ClassGroup (𝓞 K)),
      e₁ x = g ↔ shaPhi 1 le_rfl g = x :=
    fun x g => (Equiv.symm_apply_eq _).trans eq_comm
  refine ⟨e, e₁, ?_, ?_, ?_⟩
  · intro x hx
    rw [he_iff]
    apply Subtype.ext
    change Quot.mk (Cohomologous K n) (classRepCocycle n hn 1) = x.1
    rw [hx]
    have hcoh : Cohomologous K n (classRepCocycle n hn 1) (trivialCocycle K n) := by
      have htop_ne : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
      have htop_pow : (⊤ : Ideal (𝓞 K)) ^ 1 = Ideal.span ({(1 : 𝓞 K)} : Set (𝓞 K)) := by
        rw [pow_one, Ideal.span_singleton_one]
      have hmk_top : ClassGroup.mk0 ⟨⊤, mem_nonZeroDivisors_of_ne_zero htop_ne⟩ = 1 :=
        (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
      rcases (classRepCocycle_cohomologous_diag n hn 1 ⊤ htop_ne
          1 one_pos 1 one_ne_zero 1 one_ne_zero htop_pow (by simp)).mpr hmk_top.symm with ⟨U, hU⟩
      refine ⟨U, fun σ => ?_⟩
      have hσ := hU σ
      have htriv_toFun : (diagCocycle n hn 1 one_pos (1 : 𝓞 K) one_ne_zero
          (1 : AlgebraicClosure K) one_ne_zero (by simp)).toFun σ =
          (trivialCocycle K n).toFun σ := by
        change diagUnitGL n hn _ = 1
        have hu1 : diagCocycleUnit 1 one_pos (1 : 𝓞 K) one_ne_zero
            (1 : AlgebraicClosure K) one_ne_zero (by simp) σ = 1 := by
          apply Units.ext; apply Subtype.ext; change σ 1 / 1 = 1; simp
        rw [hu1, diagUnitGL_one]
      rwa [htriv_toFun] at hσ
    exact Quot.sound hcoh
  · intro x y c c₁ hc hc₁ hdet
    let gx := e x
    let gy := e₁ y
    have hΦx : shaPhi n hn gx = x := (he_iff x gx).mp rfl
    have hΦy : shaPhi 1 le_rfl gy = y := (he₁_iff y gy).mp rfl
    rcases (quot_mk_eq_iff K n _ _).mp (hc.trans (congrArg Subtype.val hΦx).symm) with ⟨U, hU⟩
    rcases (quot_mk_eq_iff K 1 _ _).mp (hc₁.trans (congrArg Subtype.val hΦy).symm) with ⟨U₁, hU₁⟩
    have hcoh1 : Cohomologous K 1 (classRepCocycle 1 le_rfl gx) (classRepCocycle 1 le_rfl gy) := by
      let u := (Matrix.GeneralLinearGroup.det U)⁻¹ * Matrix.GeneralLinearGroup.det U₁
      refine ⟨diagUnitGL 1 le_rfl u, fun σ => ?_⟩
      have h1 := congrArg Matrix.GeneralLinearGroup.det (hU σ)
      have h2 := congrArg Matrix.GeneralLinearGroup.det (hU₁ σ)
      simp only [classRepCocycle, diagCocycle, map_mul, map_inv,
        det_diagUnitGL, det_galActGL] at h1 h2
      rw [hdet σ] at h2
      rw [diagUnitGL_inv, galActGL, diagUnitGL_map]
      dsimp only [classRepCocycle, diagCocycle]
      rw [← diagUnitGL_mul, ← diagUnitGL_mul]
      congr 1
      rw [h2, h1]
      dsimp only [u]
      simp only [mul_inv_rev, inv_inv, map_mul, map_inv]
      group
    exact (classRepCocycle_cohomologous_iff 1 le_rfl gx gy).mp hcoh1
  · intro x y z c₁ c₂ c₃ hc₁ hc₂ hc₃ hmul
    let gx := e₁ x
    let gy := e₁ y
    let gz := e₁ z
    have hΦx : shaPhi 1 le_rfl gx = x := (he₁_iff x gx).mp rfl
    have hΦy : shaPhi 1 le_rfl gy = y := (he₁_iff y gy).mp rfl
    have hΦz : shaPhi 1 le_rfl gz = z := (he₁_iff z gz).mp rfl
    rcases (quot_mk_eq_iff K 1 _ _).mp (hc₁.trans (congrArg Subtype.val hΦx).symm) with ⟨U₁, hU₁⟩
    rcases (quot_mk_eq_iff K 1 _ _).mp (hc₂.trans (congrArg Subtype.val hΦy).symm) with ⟨U₂, hU₂⟩
    rcases (quot_mk_eq_iff K 1 _ _).mp (hc₃.trans (congrArg Subtype.val hΦz).symm) with ⟨U₃, hU₃⟩
    let rdx := exists_root_generating_ideal
      (classRepIdeal gx : Ideal (𝓞 K)) (classRepIdeal_ne_bot gx)
    let rdy := exists_root_generating_ideal
      (classRepIdeal gy : Ideal (𝓞 K)) (classRepIdeal_ne_bot gy)
    let Iprod : Ideal (𝓞 K) := (classRepIdeal gx : Ideal (𝓞 K)) * (classRepIdeal gy : Ideal (𝓞 K))
    have hIprod0 : Iprod ≠ ⊥ := mul_ne_zero (classRepIdeal_ne_bot gx) (classRepIdeal_ne_bot gy)
    let hprod : ℕ := rdx.choose * rdy.choose
    have hhprod : 0 < hprod :=
      Nat.mul_pos rdx.choose_spec.choose_spec.choose_spec.1
        rdy.choose_spec.choose_spec.choose_spec.1
    let aprod : 𝓞 K := rdx.choose_spec.choose ^ rdy.choose * rdy.choose_spec.choose ^ rdx.choose
    have haprod0 : aprod ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ rdx.choose_spec.choose_spec.choose_spec.2.1)
        (pow_ne_zero _ rdy.choose_spec.choose_spec.choose_spec.2.1)
    let αprod : AlgebraicClosure K :=
      rdx.choose_spec.choose_spec.choose * rdy.choose_spec.choose_spec.choose
    have hαprod0 : αprod ≠ 0 :=
      mul_ne_zero rdx.choose_spec.choose_spec.choose_spec.2.2.1
        rdy.choose_spec.choose_spec.choose_spec.2.2.1
    have hIprod_pow : Iprod ^ hprod = Ideal.span ({aprod} : Set (𝓞 K)) := by
      calc Iprod ^ hprod
          = ((classRepIdeal gx : Ideal (𝓞 K)) ^ rdx.choose) ^ rdy.choose *
              ((classRepIdeal gy : Ideal (𝓞 K)) ^ rdy.choose) ^ rdx.choose := by
            dsimp only [Iprod, hprod]; rw [mul_pow, pow_mul, mul_comm rdx.choose, pow_mul]
        _ = (Ideal.span ({rdx.choose_spec.choose} : Set (𝓞 K))) ^ rdy.choose *
              (Ideal.span ({rdy.choose_spec.choose} : Set (𝓞 K))) ^ rdx.choose :=
            congrArg₂ (· * ·)
              (congrArg (· ^ rdy.choose) rdx.choose_spec.choose_spec.choose_spec.2.2.2.1)
              (congrArg (· ^ rdx.choose) rdy.choose_spec.choose_spec.choose_spec.2.2.2.1)
        _ = Ideal.span ({aprod} : Set (𝓞 K)) := by
            dsimp only [aprod]
            rw [ideal_span_pow_eq_span, ideal_span_pow_eq_span, ideal_span_mul_eq_span]
    have hαprod_pow : αprod ^ hprod = algebraMap (𝓞 K) (AlgebraicClosure K) aprod := by
      calc αprod ^ hprod
          = (rdx.choose_spec.choose_spec.choose ^ rdx.choose) ^ rdy.choose *
              (rdy.choose_spec.choose_spec.choose ^ rdy.choose) ^ rdx.choose := by
            dsimp only [αprod, hprod]; rw [mul_pow, pow_mul, mul_comm rdx.choose, pow_mul]
        _ = (algebraMap (𝓞 K) (AlgebraicClosure K) rdx.choose_spec.choose) ^ rdy.choose *
              (algebraMap (𝓞 K) (AlgebraicClosure K) rdy.choose_spec.choose) ^ rdx.choose :=
            congrArg₂ (· * ·)
              (congrArg (· ^ rdy.choose) rdx.choose_spec.choose_spec.choose_spec.2.2.2.2.1)
              (congrArg (· ^ rdx.choose) rdy.choose_spec.choose_spec.choose_spec.2.2.2.2.1)
        _ = algebraMap (𝓞 K) (AlgebraicClosure K) aprod := by
            dsimp only [aprod]; rw [map_mul, map_pow, map_pow]
    have hcoh_prod : Cohomologous K 1 (classRepCocycle 1 le_rfl gz)
        (diagCocycle 1 le_rfl hprod hhprod aprod haprod0 αprod hαprod0 hαprod_pow) := by
      refine ⟨U₃⁻¹ * (U₁ * U₂), fun σ => ?_⟩
      have hprod_toFun :
          (diagCocycle 1 le_rfl hprod hhprod aprod haprod0 αprod hαprod0 hαprod_pow).toFun σ =
          (classRepCocycle 1 le_rfl gx).toFun σ * (classRepCocycle 1 le_rfl gy).toFun σ := by
        dsimp only [classRepCocycle, diagCocycle]
        rw [← diagUnitGL_mul]
        congr 1; apply Units.ext; apply Subtype.ext
        change σ (rdx.choose_spec.choose_spec.choose * rdy.choose_spec.choose_spec.choose) /
            (rdx.choose_spec.choose_spec.choose * rdy.choose_spec.choose_spec.choose) =
          (σ rdx.choose_spec.choose_spec.choose / rdx.choose_spec.choose_spec.choose) *
          (σ rdy.choose_spec.choose_spec.choose / rdy.choose_spec.choose_spec.choose)
        rw [map_mul]; ring
      rw [hprod_toFun, hU₁ σ, hU₂ σ, hU₃ σ, hmul σ]
      exact gl1_mul_cohomologous_step σ U₁ U₂ U₃ (c₁.toFun σ) (c₂.toFun σ)
    have hmk := (classRepCocycle_cohomologous_diag 1 le_rfl gz Iprod hIprod0
      hprod hhprod aprod haprod0 αprod hαprod0 hIprod_pow hαprod_pow).mp hcoh_prod
    have hsplit : (⟨Iprod, mem_nonZeroDivisors_of_ne_zero hIprod0⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) =
        classRepIdeal gx * classRepIdeal gy := Subtype.ext rfl
    rw [hsplit, map_mul, classRepIdeal_mk0 gx, classRepIdeal_mk0 gy] at hmk
    exact hmk

end
end Mo43702Proof

theorem OMA.solution : type_of% @OMA.S_mo_43702.main :=
  Mo43702Proof.mo43702_main
