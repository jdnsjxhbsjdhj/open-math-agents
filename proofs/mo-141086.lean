import OMAStatements.S_mo_141086

section Proof

open OMA.S_mo_141086

/-! ### Part 1: Basic equivalences and characterizations -/

private lemma cotangentSpaceCoordFun_tmul (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A))
    (b : MvPolynomial (Fin n) A ⧸ J)
    (ω : KaehlerDifferential A (MvPolynomial (Fin n) A)) :
    cotangentSpaceCoordFun A n J (b ⊗ₜ[MvPolynomial (Fin n) A] ω) =
      fun i => b * Ideal.Quotient.mk J
        ((KaehlerDifferential.mvPolynomialBasis A (Fin n)).repr ω i) := by
  ext i
  simp [cotangentSpaceCoordFun, mvPolyCoordFB, LinearMap.liftBaseChange_tmul,
    LinearMap.compLeft, Algebra.linearMap]

private noncomputable def cotangentSpaceInvB (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    (Fin n → MvPolynomial (Fin n) A ⧸ J) →ₗ[MvPolynomial (Fin n) A ⧸ J]
      (quotExtension A n J).CotangentSpace where
  toFun v := ∑ i : Fin n,
    (v i ⊗ₜ[MvPolynomial (Fin n) A]
      KaehlerDifferential.mvPolynomialBasis A (Fin n) i :
      (quotExtension A n J).CotangentSpace)
  map_add' v w := by
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
    rfl

private noncomputable def cotangentSpaceEquiv (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    (quotExtension A n J).CotangentSpace ≃ₗ[MvPolynomial (Fin n) A ⧸ J]
      (Fin n → MvPolynomial (Fin n) A ⧸ J) :=
  LinearEquiv.ofLinearMap (cotangentSpaceCoordFun A n J) (cotangentSpaceInvB A n J)
    (by
      apply LinearMap.ext
      intro v
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, cotangentSpaceInvB,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n,
          cotangentSpaceCoordFun A n J
            (v i ⊗ₜ[MvPolynomial (Fin n) A]
              KaehlerDifferential.mvPolynomialBasis A (Fin n) i) j =
            if i = j then v i else 0 := by
        intro i
        rw [cotangentSpaceCoordFun_tmul]
        simp [Finsupp.single_apply]
      simp_rw [hterm]
      simp)
    (by
      apply LinearMap.ext
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
        rw [hx, hy]
      | tmul b ω =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply,
          cotangentSpaceInvB, LinearMap.coe_mk, AddHom.coe_mk]
        have hω : ω = ∑ i : Fin n,
            ((KaehlerDifferential.mvPolynomialBasis A (Fin n)).repr ω i) •
              KaehlerDifferential.mvPolynomialBasis A (Fin n) i := by
          simpa using ((KaehlerDifferential.mvPolynomialBasis A (Fin n)).sum_repr ω).symm
        conv_rhs => rw [hω, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [cotangentSpaceCoordFun_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        dsimp only
        rw [mul_comm]
        rfl)

private lemma mvPolyBasis_repr_D (A : Type) [CommRing A] (n : ℕ)
    (f : MvPolynomial (Fin n) A) (i : Fin n) :
    (KaehlerDifferential.mvPolynomialBasis A (Fin n)).repr
      (KaehlerDifferential.D A (MvPolynomial (Fin n) A) f) i =
      MvPolynomial.pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hp]
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
    have hX : KaehlerDifferential.D A (MvPolynomial (Fin n) A) (MvPolynomial.X j) =
        KaehlerDifferential.mvPolynomialBasis A (Fin n) j := by
      simp [KaehlerDifferential.mvPolynomialBasis_apply]
    rw [hX, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private lemma cotangentSpaceCoord_cotangentComplex_mk (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A))
    (x : (quotExtension A n J).ker) (i : Fin n) :
    cotangentSpaceCoordFun A n J
      ((quotExtension A n J).cotangentComplex
        (Algebra.Extension.Cotangent.mk x)) i =
      Ideal.Quotient.mk J (MvPolynomial.pderiv i (x : MvPolynomial (Fin n) A)) := by
  rw [Algebra.Extension.cotangentComplex_mk, cotangentSpaceCoordFun_tmul]
  dsimp only
  rw [one_mul, mvPolyBasis_repr_D]

private lemma mem_gabberRameroIdealB_iff (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A))
    (b : MvPolynomial (Fin n) A ⧸ J) :
    b ∈ gabberRameroIdealB A n J ↔
      ∃ s : (quotExtension A n J).CotangentSpace →ₗ[MvPolynomial (Fin n) A ⧸ J]
        (quotExtension A n J).Cotangent,
        s.comp (quotExtension A n J).cotangentComplex = b • LinearMap.id := by
  let B := MvPolynomial (Fin n) A ⧸ J
  let P := quotExtension A n J
  rw [gabberRameroIdealB, Module.mem_annihilator]
  constructor
  · intro hb
    have h1 := hb (Submodule.Quotient.mk (LinearMap.id : P.Cotangent →ₗ[B] P.Cotangent))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
    rcases h1 with ⟨s, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩ x
    induction x using Submodule.Quotient.induction_on with
    | H φ =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨φ.comp s, ?_⟩
      change (φ.comp s).comp P.cotangentComplex = b • φ
      rw [LinearMap.comp_assoc, hs, LinearMap.comp_smul, LinearMap.comp_id]

private lemma mem_omegaAnnIdeal_iff (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A))
    (b : MvPolynomial (Fin n) A ⧸ J) :
    b ∈ omegaAnnIdeal A n J ↔
      ∃ t : (quotExtension A n J).CotangentSpace →ₗ[MvPolynomial (Fin n) A ⧸ J]
        (quotExtension A n J).Cotangent,
        (quotExtension A n J).cotangentComplex.comp t = b • LinearMap.id := by
  let B := MvPolynomial (Fin n) A ⧸ J
  let P := quotExtension A n J
  let E := cotangentSpaceEquiv A n J
  rw [omegaAnnIdeal, Module.mem_annihilator]
  constructor
  · intro hb
    have hmem : ∀ i : Fin n,
        b • E.symm (Pi.single i 1) ∈ LinearMap.range P.cotangentComplex := by
      intro i
      have h0 : P.toKaehler (b • E.symm (Pi.single i 1)) = 0 := by
        rw [map_smul, hb]
      exact (P.exact_cotangentComplex_toKaehler _).mp h0
    choose v hv using hmem
    let t0 : (Fin n → B) →ₗ[B] P.Cotangent :=
      { toFun := fun u => ∑ i : Fin n, u i • v i
        map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [Finset.smul_sum, mul_smul] }
    refine ⟨t0.comp E.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro w
    have hw : w = ∑ i : Fin n, (E w i) • E.symm (Pi.single i 1) := by
      apply E.injective
      ext j
      simp [map_sum, map_smul, Pi.single_apply]
    conv_rhs => rw [LinearMap.smul_apply, LinearMap.id_apply, hw, Finset.smul_sum]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, t0, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i, smul_comm]
  · rintro ⟨t, ht⟩ ω
    rcases P.toKaehler_surjective ω with ⟨w, rfl⟩
    rw [← map_smul]
    have hcomp : P.cotangentComplex (t w) = b • w := by
      simpa using LinearMap.congr_fun ht w
    rw [← hcomp]
    exact (P.exact_cotangentComplex_toKaehler _).mpr ⟨t w, rfl⟩

/-! ### Part 2: Abstract local-to-global matrix comparison for locally free rank-n maps -/

section AbstractLocalFree

variable {B : Type} [CommRing B] {n : ℕ} {M : Type} [AddCommGroup M] [Module B M]

private def powMem (g : B) (k : ℕ) : Submonoid.powers g :=
  ⟨g ^ k, ⟨k, rfl⟩⟩

private def absFitt (dMap : M →ₗ[B] (Fin n → B)) : Ideal B :=
  Ideal.span {d : B | ∃ v : Fin n → M, d = (Matrix.of fun i j => dMap (v j) i).det}

private def absLeftAnn (dMap : M →ₗ[B] (Fin n → B)) : Ideal B where
  carrier := {b : B | ∃ s : (Fin n → B) →ₗ[B] M, s.comp dMap = b • LinearMap.id}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨sa, hsa⟩ ⟨sb, hsb⟩
    exact ⟨sa + sb, by simp [LinearMap.add_comp, hsa, hsb, add_smul]⟩
  smul_mem' := by
    rintro c a ⟨s, hs⟩
    exact ⟨c • s, by simp [LinearMap.smul_comp, hs, mul_smul]⟩

private def absRightAnn (dMap : M →ₗ[B] (Fin n → B)) : Ideal B where
  carrier := {b : B | ∃ t : (Fin n → B) →ₗ[B] M, dMap.comp t = b • LinearMap.id}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨ta, hta⟩ ⟨tb, htb⟩
    exact ⟨ta + tb, by simp [LinearMap.comp_add, hta, htb, add_smul]⟩
  smul_mem' := by
    rintro c a ⟨t, ht⟩
    exact ⟨c • t, by simp [LinearMap.comp_smul, ht, mul_smul]⟩

private lemma absFitt_le_absRightAnn (dMap : M →ₗ[B] (Fin n → B)) :
    absFitt dMap ≤ absRightAnn dMap := by
  rw [absFitt, Ideal.span_le]
  rintro d ⟨v, rfl⟩
  let A : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => dMap (v j) i
  let t : (Fin n → B) →ₗ[B] M :=
    { toFun := fun u => ∑ j : Fin n, (∑ k : Fin n, A.adjugate j k * u k) • v j
      map_add' := fun u₁ u₂ => by
        simp [mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_assoc, smul_eq_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring }
  refine ⟨t, ?_⟩
  apply LinearMap.ext
  intro u
  ext i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, t, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    map_smul, Finset.sum_apply]
  have hmul : A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) B) :=
    Matrix.mul_adjugate A
  calc
    ∑ j : Fin n, (∑ k : Fin n, A.adjugate j k * u k) * dMap (v j) i
      = ∑ k : Fin n, (∑ j : Fin n, A i j * A.adjugate j k) * u k := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        change (A.adjugate j k * u k) * A i j = A i j * A.adjugate j k * u k
        ring
    _ = ∑ k : Fin n, (A * A.adjugate) i k * u k := by
        simp [Matrix.mul_apply]
    _ = ∑ k : Fin n, (A.det • (1 : Matrix (Fin n) (Fin n) B)) i k * u k := by
        rw [hmul]
    _ = A.det * u i := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma ideal_pow_le_of_prod {I : Ideal B} {m : ℕ} :
    ∀ {K : Ideal B},
      (∀ f : Fin m → B, (∀ i, f i ∈ I) → (∏ i : Fin m, f i) ∈ K) → I ^ m ≤ K := by
  induction m with
  | zero =>
    intro K h
    rw [pow_zero, Ideal.one_eq_top, top_le_iff]
    exact Ideal.eq_top_of_isUnit_mem K (h Fin.elim0 fun i => i.elim0) isUnit_one
  | succ m ih =>
    intro K h
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    let Ky : Ideal B :=
      { carrier := {z : B | z * y ∈ K}
        zero_mem' := by simp
        add_mem' := fun ha hb => by
          change (_ + _) * y ∈ K
          rw [add_mul]
          exact K.add_mem ha hb
        smul_mem' := fun c z hz => by
          change (c * z) * y ∈ K
          rw [mul_assoc]
          exact K.mul_mem_left c hz }
    have hI : I ^ m ≤ Ky := by
      apply ih
      intro f hf
      let g : Fin (m + 1) → B := Fin.snoc f y
      have hg : ∀ i : Fin (m + 1), g i ∈ I := fun i =>
        Fin.lastCases (by simpa [g] using hy) (fun j => by simpa [g] using hf j) i
      simpa [Ky, g, Fin.prod_univ_castSucc] using h g hg
    exact hI hx

private lemma absRightAnn_pow_le_absFitt (dMap : M →ₗ[B] (Fin n → B)) :
    (absRightAnn dMap) ^ n ≤ absFitt dMap := by
  apply ideal_pow_le_of_prod
  intro b hb
  choose t ht using hb
  let v : Fin n → M := fun j => t j (Pi.single j 1)
  have hM : (Matrix.of fun i j => dMap (v j) i) = Matrix.diagonal b := by
    ext i j
    have htj := LinearMap.congr_fun (ht j) (Pi.single j 1)
    have hval : dMap (v j) i = b j * (Pi.single j (1 : B) : Fin n → B) i := by
      simpa [v] using congr_fun htj i
    rw [Matrix.of_apply, hval, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [absFitt]
  apply Ideal.subset_span
  refine ⟨v, ?_⟩
  rw [hM, Matrix.det_diagonal]

/-! #### Localization helpers on `D(g)` -/

private lemma locMap_comp {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module B N₁]
    [AddCommGroup N₂] [Module B N₂] [AddCommGroup N₃] [Module B N₃]
    (g : B) (f : N₂ →ₗ[B] N₃) (h : N₁ →ₗ[B] N₂) :
    LocalizedModule.map (Submonoid.powers g) (f.comp h) =
      (LocalizedModule.map (Submonoid.powers g) f).comp
        (LocalizedModule.map (Submonoid.powers g) h) := by
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | h m s => simp [LocalizedModule.map_mk]

private lemma locMap_smul_id {N : Type} [AddCommGroup N] [Module B N] (g : B) (b : B) :
    LocalizedModule.map (Submonoid.powers g) (b • (LinearMap.id : N →ₗ[B] N)) =
      (algebraMap B (Localization.Away g) b) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.map_mk, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ← Localization.mk_one_eq_algebraMap,
      LocalizedModule.mk_smul_mk, one_mul]

private lemma loc_algMap_mul_mk (g : B) (r : B) (s : Submonoid.powers g) :
    algebraMap B (Localization.Away g) (s : B) * Localization.mk r s =
      algebraMap B (Localization.Away g) r := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

private noncomputable def locPiBase (g : B) :
    (Fin n → B) →ₗ[B] (Fin n → Localization.Away g) where
  toFun v i := algebraMap B (Localization.Away g) (v i)
  map_add' v w := by ext i; simp
  map_smul' c v := by
    ext i
    change algebraMap B (Localization.Away g) (c * v i) =
      c • algebraMap B (Localization.Away g) (v i)
    rw [map_mul, Algebra.smul_def]

private lemma locPiBase_units (g : B) (s : Submonoid.powers g) :
    IsUnit ((algebraMap B (Module.End B (Fin n → Localization.Away g))) (s : B)) := by
  have hu : IsUnit (algebraMap B (Localization.Away g) (s : B)) :=
    IsLocalization.map_units (Localization.Away g) s
  rcases hu with ⟨u, hu⟩
  refine ⟨{ val := (u : Localization.Away g) • LinearMap.id
            inv := (↑u⁻¹ : Localization.Away g) • LinearMap.id
            val_inv := by
              apply LinearMap.ext; intro v; ext i
              change (u : Localization.Away g) * ((↑u⁻¹ : Localization.Away g) * v i) = v i
              rw [← mul_assoc, Units.mul_inv, one_mul]
            inv_val := by
              apply LinearMap.ext; intro v; ext i
              change (↑u⁻¹ : Localization.Away g) * ((u : Localization.Away g) * v i) = v i
              rw [← mul_assoc, Units.inv_mul, one_mul] }, ?_⟩
  apply LinearMap.ext; intro v; ext i
  change (u : Localization.Away g) * v i = (s : B) • v i
  rw [hu, Algebra.smul_def]

private lemma locPiLift_mul (g : B) (w : Fin n → B) (u : Submonoid.powers g) (i : Fin n) :
    algebraMap B (Localization.Away g) (u : B) *
      (LocalizedModule.lift (Submonoid.powers g) (locPiBase g) (locPiBase_units g)
        (LocalizedModule.mk w u)) i =
      algebraMap B (Localization.Away g) (w i) := by
  have hmk := LocalizedModule.lift_mk (Submonoid.powers g) (locPiBase g) (locPiBase_units g) w u
  have hmul :
      ((locPiBase_units g u).unit.val : Module.End B (Fin n → Localization.Away g))
        (LocalizedModule.lift (Submonoid.powers g) (locPiBase g) (locPiBase_units g)
          (LocalizedModule.mk w u)) = locPiBase g w := by
    rw [hmk]
    change (((locPiBase_units g u).unit * (locPiBase_units g u).unit⁻¹ :
      (Module.End B (Fin n → Localization.Away g))ˣ).val : Module.End B _) (locPiBase g w) = _
    rw [mul_inv_cancel]
    rfl
  have hspec : ((locPiBase_units g u).unit.val : Module.End B (Fin n → Localization.Away g)) =
      algebraMap B (Module.End B (Fin n → Localization.Away g)) (u : B) :=
    (locPiBase_units g u).unit_spec
  rw [hspec] at hmul
  have hi := congr_fun hmul i
  change (u : B) • _ = algebraMap B (Localization.Away g) (w i) at hi
  rwa [Algebra.smul_def] at hi

private noncomputable def locPiFwd (g : B) :
    LocalizedModule (Submonoid.powers g) (Fin n → B) →ₗ[Localization.Away g]
      (Fin n → Localization.Away g) where
  toFun := LocalizedModule.lift (Submonoid.powers g) (locPiBase g) (locPiBase_units g)
  map_add' := map_add _
  map_smul' c x := by
    induction c using Localization.induction_on with
    | H cs =>
      rcases cs with ⟨r, s⟩
      induction x using LocalizedModule.induction_on with
      | h v t =>
        rw [LocalizedModule.mk_smul_mk]
        ext i
        have hu : IsUnit (algebraMap B (Localization.Away g) ((s * t : Submonoid.powers g) : B)) :=
          IsLocalization.map_units (Localization.Away g) (s * t)
        apply (hu.mul_left_inj).mp
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have hL := locPiLift_mul g (r • v) (s * t) i
        have hR := locPiLift_mul g v t i
        have hst : algebraMap B (Localization.Away g) ((s * t : Submonoid.powers g) : B) =
            algebraMap B (Localization.Away g) (s : B) *
              algebraMap B (Localization.Away g) (t : B) := map_mul _ _ _
        have hmk_mul := loc_algMap_mul_mk g r s
        rw [mul_comm _ (algebraMap B (Localization.Away g) ((s * t : Submonoid.powers g) : B)),
          hL, Pi.smul_apply, smul_eq_mul, map_mul, hst]
        calc
          algebraMap B (Localization.Away g) r * algebraMap B (Localization.Away g) (v i)
            = (algebraMap B (Localization.Away g) (s : B) * Localization.mk r s) *
              (algebraMap B (Localization.Away g) (t : B) *
                (LocalizedModule.lift (Submonoid.powers g) (locPiBase g) (locPiBase_units g)
                  (LocalizedModule.mk v t)) i) := by rw [hmk_mul, hR]
          _ = Localization.mk r s *
              (LocalizedModule.lift (Submonoid.powers g) (locPiBase g) (locPiBase_units g)
                (LocalizedModule.mk v t)) i *
              (algebraMap B (Localization.Away g) (s : B) *
                algebraMap B (Localization.Away g) (t : B)) := by ring

private lemma locPiFwd_mk (g : B) (v : Fin n → B) (s : Submonoid.powers g) (i : Fin n) :
    locPiFwd g (LocalizedModule.mk v s) i = Localization.mk (v i) s := by
  have hu : IsUnit (algebraMap B (Localization.Away g) (s : B)) :=
    IsLocalization.map_units (Localization.Away g) s
  apply (hu.mul_left_inj).mp
  have hL : algebraMap B (Localization.Away g) (s : B) *
      locPiFwd g (LocalizedModule.mk v s) i = algebraMap B (Localization.Away g) (v i) :=
    locPiLift_mul g v s i
  rw [mul_comm (locPiFwd g _ i), hL, mul_comm (Localization.mk (v i) s), loc_algMap_mul_mk]

private noncomputable def locPiInv (g : B) :
    (Fin n → Localization.Away g) →ₗ[Localization.Away g]
      LocalizedModule (Submonoid.powers g) (Fin n → B) where
  toFun w := ∑ i : Fin n, w i • LocalizedModule.mk (Pi.single i (1 : B)) 1
  map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, mul_smul]

private lemma locMk_sum {N : Type} [AddCommGroup N] [Module B N] (g : B)
    (s : Submonoid.powers g) (t : Finset (Fin n)) (u : Fin n → N) :
    ∑ i ∈ t, LocalizedModule.mk (u i) s = LocalizedModule.mk (∑ i ∈ t, u i) s := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LocalizedModule.zero_mk s).symm
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, LocalizedModule.mk_add_mk,
      LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, smul_add, mul_smul]

private noncomputable def locPiEquiv (g : B) :
    LocalizedModule (Submonoid.powers g) (Fin n → B) ≃ₗ[Localization.Away g]
      (Fin n → Localization.Away g) :=
  LinearEquiv.ofLinearMap (locPiFwd g) (locPiInv g)
    (by
      apply LinearMap.ext
      intro w
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, locPiInv,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, locPiFwd_mk]
      have hsingle : ∀ i : Fin n,
          Localization.mk ((Pi.single i (1 : B) : Fin n → B) j) (1 : Submonoid.powers g) =
            if j = i then 1 else 0 := by
        intro i
        by_cases hji : j = i
        · subst hji
          simp [Pi.single_eq_same, Localization.mk_one_eq_algebraMap]
        · rw [Pi.single_eq_of_ne hji, if_neg hji]
          exact Localization.mk_zero 1
      simp [hsingle])
    (by
      apply LinearMap.ext
      intro x
      induction x using LocalizedModule.induction_on with
      | h v s =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, locPiInv,
          LinearMap.coe_mk, AddHom.coe_mk, locPiFwd_mk]
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : B) := by
          ext j; simp [Pi.single_apply]
        have hterm : ∀ i : Fin n,
            Localization.mk (v i) s • LocalizedModule.mk (Pi.single i (1 : B)) 1 =
              LocalizedModule.mk (v i • Pi.single i (1 : B)) s := by
          intro i
          rw [LocalizedModule.mk_smul_mk, mul_one]
        simp_rw [hterm]
        rw [locMk_sum, ← hv])

private lemma locPiEquiv_mk (g : B) (v : Fin n → B) (s : Submonoid.powers g) (i : Fin n) :
    locPiEquiv g (LocalizedModule.mk v s) i = Localization.mk (v i) s :=
  locPiFwd_mk g v s i

private lemma exists_common_pow_rep (g : B)
    (u : Fin n → LocalizedModule (Submonoid.powers g) M) :
    ∃ (k : ℕ) (w : Fin n → M),
      ∀ i : Fin n, u i = LocalizedModule.mk (w i) (powMem g k) := by
  have hex : ∀ i : Fin n, ∃ (m : M) (r : ℕ), u i = LocalizedModule.mk m (powMem g r) := by
    intro i
    induction u i using LocalizedModule.induction_on with
    | h m s =>
      rcases s with ⟨_, r, rfl⟩
      exact ⟨m, r, rfl⟩
  choose m r hmr using hex
  let k : ℕ := Finset.univ.sup r
  refine ⟨k, fun i => g ^ (k - r i) • m i, fun i => ?_⟩
  rw [hmr i, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  have hle : r i ≤ k := Finset.le_sup (f := r) (Finset.mem_univ i)
  simp only [one_smul, Submonoid.smul_def, powMem]
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hle]

private lemma locallyFree_fg (hLF : IsLocallyFreeRank B n M) :
    ∃ fin : Finset M, Submodule.span B (fin : Set M) = ⊤ := by
  rcases hLF with ⟨s, hs, hfree⟩
  have hgens : ∀ g : s, ∃ (k : ℕ) (w : Fin n → M),
      ∀ x : M, ∃ (r : ℕ) (c : Fin n → B),
        g.1 ^ r • x = ∑ i : Fin n, c i • w i := by
    intro ⟨g, hg⟩
    rcases hfree g hg with ⟨e⟩
    obtain ⟨k, w, hw⟩ := exists_common_pow_rep (M := M) g (fun i => e.symm (Pi.single i 1))
    refine ⟨k, w, fun x => ?_⟩
    have hexp : LocalizedModule.mk x (1 : Submonoid.powers g) =
        ∑ i : Fin n, (e (LocalizedModule.mk x 1) i) • e.symm (Pi.single i 1) := by
      apply e.injective
      ext j
      simp [map_sum, map_smul, Pi.single_apply]
    have hcoeff : ∀ i : Fin n, ∃ (a : B) (r : ℕ),
        e (LocalizedModule.mk x 1) i = Localization.mk a (powMem g r) := by
      intro i
      induction e (LocalizedModule.mk x 1) i using Localization.induction_on with
      | H p =>
        rcases p with ⟨a, ⟨_, r, rfl⟩⟩
        exact ⟨a, r, rfl⟩
    choose a r har using hcoeff
    let R : ℕ := Finset.univ.sup r
    have hsum_eq : LocalizedModule.mk x (1 : Submonoid.powers g) =
        LocalizedModule.mk (∑ i : Fin n, (g ^ (R - r i) * a i) • w i) (powMem g (R + k)) := by
      rw [hexp]
      have hterm : ∀ i : Fin n,
          e (LocalizedModule.mk x 1) i • e.symm (Pi.single i 1) =
            LocalizedModule.mk ((g ^ (R - r i) * a i) • w i) (powMem g (R + k)) := by
        intro i
        rw [har i, hw i, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        have hle : r i ≤ R := Finset.le_sup (f := r) (Finset.mem_univ i)
        simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, powMem]
        rw [← mul_smul, ← mul_smul]
        congr 1
        have hexp_eq : g ^ (R + k) = g ^ (r i) * g ^ k * g ^ (R - r i) := by
          rw [mul_assoc, mul_comm (g ^ k), ← mul_assoc, ← pow_add,
            Nat.add_sub_of_le hle, ← pow_add]
        rw [hexp_eq]; ring
      simp_rw [hterm]
      exact locMk_sum g (powMem g (R + k)) Finset.univ _
    rw [LocalizedModule.mk_eq] at hsum_eq
    rcases hsum_eq with ⟨⟨_, t, rfl⟩, ht⟩
    simp only [Submonoid.smul_def, powMem, one_smul] at ht
    refine ⟨t + (R + k), fun i => g ^ t * (g ^ (R - r i) * a i), ?_⟩
    rw [pow_add, mul_smul, ht, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [← mul_smul]
  choose k w hw using hgens
  classical
  let fin : Finset M := s.attach.biUnion fun g => Finset.univ.image (w g)
  refine ⟨fin, eq_top_iff.mpr fun x _ => ?_⟩
  have hmem : ∀ g : s, ∃ r : ℕ, g.1 ^ r • x ∈ Submodule.span B (fin : Set M) := by
    intro g
    obtain ⟨r, c, hrc⟩ := hw g x
    refine ⟨r, ?_⟩
    rw [hrc]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    apply Submodule.subset_span
    simp only [fin, Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_iUnion, Set.mem_range]
    exact ⟨g, Finset.mem_attach _ _, i, rfl⟩
  choose r hr using hmem
  let N : ℕ := s.attach.sup r
  have hpow : ∀ g ∈ s, g ^ N • x ∈ Submodule.span B (fin : Set M) := by
    intro g hg
    have hle : r ⟨g, hg⟩ ≤ N := Finset.le_sup (f := r) (Finset.mem_attach s ⟨g, hg⟩)
    have h1 : g ^ N = g ^ (N - r ⟨g, hg⟩) * g ^ r ⟨g, hg⟩ := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [h1, mul_smul]
    exact Submodule.smul_mem _ _ (hr ⟨g, hg⟩)
  have htop : Ideal.span ((fun g : B => g ^ N) '' (s : Set B)) = ⊤ :=
    Ideal.span_pow_eq_top (s : Set B) hs N
  have h1 : (1 : B) ∈ Ideal.span ((fun g : B => g ^ N) '' (s : Set B)) := by
    rw [htop]; trivial
  have hact : ∀ y ∈ Ideal.span ((fun g : B => g ^ N) '' (s : Set B)),
      y • x ∈ Submodule.span B (fin : Set M) := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [add_smul]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ _ ha) hy
    rintro _ ⟨g, hg, rfl⟩
    exact hpow g hg
  simpa using hact 1 h1

private lemma exists_pow_smul_eq_zero_of_loc_eq_zero (hLF : IsLocallyFreeRank B n M)
    (g : B) (φ : M →ₗ[B] M)
    (hloc : LocalizedModule.map (Submonoid.powers g) φ = 0) :
    ∃ r : ℕ, g ^ r • φ = 0 := by
  obtain ⟨fin, hfin⟩ := locallyFree_fg hLF
  have hpt : ∀ m : M, ∃ r : ℕ, g ^ r • φ m = 0 := by
    intro m
    have h0 : LocalizedModule.mk (φ m) (1 : Submonoid.powers g) =
        LocalizedModule.mk (0 : M) (1 : Submonoid.powers g) := by
      have := LinearMap.congr_fun hloc (LocalizedModule.mk m 1)
      simpa [LocalizedModule.map_mk, LocalizedModule.zero_mk] using this
    rw [LocalizedModule.mk_eq] at h0
    rcases h0 with ⟨⟨_, r, rfl⟩, hr⟩
    exact ⟨r, by simpa [Submonoid.smul_def] using hr⟩
  choose r hr using hpt
  let R : ℕ := fin.sup r
  refine ⟨R, ?_⟩
  apply LinearMap.ext
  intro m
  have hm : m ∈ Submodule.span B (fin : Set M) := by rw [hfin]; trivial
  change g ^ R • φ m = 0
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, smul_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, smul_comm, hx, smul_zero]) hm
  intro x hx
  have hle : r x ≤ R := Finset.le_sup (f := r) hx
  have h1 : g ^ R = g ^ (R - r x) * g ^ r x := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [h1, mul_smul, hr x, smul_zero]

private lemma exists_pow_smul_map_eq_zero_of_loc (g : B)
    (ψ : (Fin n → B) →ₗ[B] (Fin n → B))
    (hloc : LocalizedModule.map (Submonoid.powers g) ψ = 0) :
    ∃ r : ℕ, g ^ r • ψ = 0 := by
  have hpt : ∀ i : Fin n, ∃ r : ℕ, g ^ r • ψ (Pi.single i 1) = 0 := by
    intro i
    have h0 : LocalizedModule.mk (ψ (Pi.single i 1)) (1 : Submonoid.powers g) =
        LocalizedModule.mk (0 : Fin n → B) (1 : Submonoid.powers g) := by
      have := LinearMap.congr_fun hloc (LocalizedModule.mk (Pi.single i 1) 1)
      simpa [LocalizedModule.map_mk, LocalizedModule.zero_mk] using this
    rw [LocalizedModule.mk_eq] at h0
    rcases h0 with ⟨⟨_, r, rfl⟩, hr⟩
    exact ⟨r, by simpa [Submonoid.smul_def] using hr⟩
  choose r hr using hpt
  let R : ℕ := Finset.univ.sup r
  refine ⟨R, ?_⟩
  apply LinearMap.ext
  intro u
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : B) := by ext j; simp [Pi.single_apply]
  rw [hu, LinearMap.smul_apply, map_sum, Finset.smul_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_comm]
  have hle : r i ≤ R := Finset.le_sup (f := r) (Finset.mem_univ i)
  have h1 : g ^ R = g ^ (R - r i) * g ^ r i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [h1, mul_smul, hr i, smul_zero, smul_zero]

private lemma exists_lift_loc_hom (g : B)
    (sLoc : (Fin n → Localization.Away g) →ₗ[Localization.Away g]
      LocalizedModule (Submonoid.powers g) M) :
    ∃ (k : ℕ) (s : (Fin n → B) →ₗ[B] M),
      LocalizedModule.map (Submonoid.powers g) s =
        (algebraMap B (Localization.Away g) (g ^ k)) • (sLoc.comp (locPiEquiv g).toLinearMap) := by
  obtain ⟨k, w, hw⟩ := exists_common_pow_rep (M := M) g (fun i => sLoc (Pi.single i 1))
  let s : (Fin n → B) →ₗ[B] M :=
    { toFun := fun u => ∑ i : Fin n, u i • w i
      map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum, mul_smul] }
  refine ⟨k, s, ?_⟩
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | h u t =>
    have hu : LocalizedModule.mk u t =
        ∑ i : Fin n, Localization.mk (u i) t • LocalizedModule.mk (Pi.single i (1 : B)) 1 := by
      apply (locPiEquiv g).injective
      ext j
      simp only [locPiEquiv_mk, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsingle : ∀ i : Fin n,
          Localization.mk ((Pi.single i (1 : B) : Fin n → B) j) (1 : Submonoid.powers g) =
            if j = i then 1 else 0 := by
        intro i
        by_cases hji : j = i
        · subst hji; simp [Pi.single_eq_same, Localization.mk_one_eq_algebraMap]
        · rw [Pi.single_eq_of_ne hji, if_neg hji]
          exact Localization.mk_zero 1
      simp [hsingle]
    rw [hu, map_sum, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, smul_comm]
    congr 1
    have hl : (locPiEquiv g).toLinearMap (LocalizedModule.mk (Pi.single i (1 : B)) 1) =
        Pi.single i 1 := by
      ext j
      change locPiEquiv g (LocalizedModule.mk (Pi.single i (1 : B)) 1) j = _
      rw [locPiEquiv_mk]
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same, Localization.mk_one_eq_algebraMap]
      · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji]
        exact Localization.mk_zero 1
    rw [hl, hw i, LocalizedModule.map_mk]
    have hsi : s (Pi.single i 1) = w i := by simp [s, Pi.single_apply]
    rw [hsi, ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul,
      LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, powMem]⟩

private noncomputable def locMat (g : B) (dMap : M →ₗ[B] (Fin n → B))
    (e : LocalizedModule (Submonoid.powers g) M ≃ₗ[Localization.Away g]
      (Fin n → Localization.Away g)) :
    Matrix (Fin n) (Fin n) (Localization.Away g) :=
  Matrix.of fun i j =>
    locPiEquiv g (LocalizedModule.map (Submonoid.powers g) dMap (e.symm (Pi.single j 1))) i

private lemma locMat_mulVec (g : B) (dMap : M →ₗ[B] (Fin n → B))
    (e : LocalizedModule (Submonoid.powers g) M ≃ₗ[Localization.Away g]
      (Fin n → Localization.Away g))
    (x : Fin n → Localization.Away g) :
    (locMat g dMap e).mulVec x =
      locPiEquiv g (LocalizedModule.map (Submonoid.powers g) dMap (e.symm x)) := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by ext i; simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum, map_sum, map_sum]
  ext i
  simp [Matrix.mulVec, dotProduct, locMat, map_smul, Finset.sum_apply, mul_comm]

private lemma locMat_det_mem_absFitt (g : B) (dMap : M →ₗ[B] (Fin n → B))
    (e : LocalizedModule (Submonoid.powers g) M ≃ₗ[Localization.Away g]
      (Fin n → Localization.Away g)) :
    ∃ (k : ℕ) (d : B), d ∈ absFitt dMap ∧
      algebraMap B (Localization.Away g) d =
        algebraMap B (Localization.Away g) (g ^ (n * k)) * (locMat g dMap e).det := by
  obtain ⟨k, w, hw⟩ := exists_common_pow_rep (M := M) g (fun j => e.symm (Pi.single j 1))
  let d : B := (Matrix.of fun i j => dMap (w j) i).det
  refine ⟨k, d, Ideal.subset_span ⟨w, rfl⟩, ?_⟩
  have hM : (Matrix.of fun i j => algebraMap B (Localization.Away g) (dMap (w j) i)) =
      (algebraMap B (Localization.Away g) (g ^ k)) • locMat g dMap e := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, locMat, hw j,
      LocalizedModule.map_mk, locPiEquiv_mk]
    exact (loc_algMap_mul_mk g (dMap (w j) i) (powMem g k)).symm
  have hdet : algebraMap B (Localization.Away g) d =
      (Matrix.of fun i j => algebraMap B (Localization.Away g) (dMap (w j) i)).det := by
    change algebraMap B (Localization.Away g) (Matrix.of fun i j => dMap (w j) i).det = _
    rw [RingHom.map_det]
    rfl
  rw [hdet, hM, Matrix.det_smul, Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm k n]

private lemma absFitt_le_locMat_det (g : B) (dMap : M →ₗ[B] (Fin n → B))
    (e : LocalizedModule (Submonoid.powers g) M ≃ₗ[Localization.Away g]
      (Fin n → Localization.Away g))
    {d : B} (hd : d ∈ absFitt dMap) :
    ∃ c : Localization.Away g,
      algebraMap B (Localization.Away g) d = c * (locMat g dMap e).det := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hd
  · rintro _ ⟨v, rfl⟩
    let C : Matrix (Fin n) (Fin n) (Localization.Away g) :=
      Matrix.of fun k j => e (LocalizedModule.mk (v j) 1) k
    have hprod : (Matrix.of fun i j => algebraMap B (Localization.Away g) (dMap (v j) i)) =
        locMat g dMap e * C := by
      ext i j
      have hv : e.symm (e (LocalizedModule.mk (v j) 1)) = LocalizedModule.mk (v j) 1 :=
        e.symm_apply_apply _
      have hmv := congr_fun (locMat_mulVec g dMap e (e (LocalizedModule.mk (v j) 1))) i
      rw [hv, LocalizedModule.map_mk] at hmv
      have hfwd : locPiEquiv g (LocalizedModule.mk (dMap (v j)) 1) i =
          algebraMap B (Localization.Away g) (dMap (v j) i) := by
        rw [locPiEquiv_mk, Localization.mk_one_eq_algebraMap]
      rw [hfwd] at hmv
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, C] using hmv.symm
    have hdet : algebraMap B (Localization.Away g) (Matrix.of fun i j => dMap (v j) i).det =
        (Matrix.of fun i j => algebraMap B (Localization.Away g) (dMap (v j) i)).det := by
      rw [RingHom.map_det]
      rfl
    refine ⟨C.det, ?_⟩
    rw [hdet, hprod, Matrix.det_mul, mul_comm]
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    exact ⟨cx + cy, by rw [map_add, hcx, hcy, add_mul]⟩
  · rintro a x _ ⟨cx, hcx⟩
    exact ⟨algebraMap B (Localization.Away g) a * cx, by rw [smul_eq_mul, map_mul, hcx, mul_assoc]⟩

private lemma mem_ideal_of_cover_pow {I : Ideal B} {s : Finset B}
    (hs : Ideal.span (s : Set B) = ⊤) {x : B}
    (h : ∀ g ∈ s, ∃ r : ℕ, g ^ r * x ∈ I) : x ∈ I := by
  have h' : ∀ g : s, ∃ r : ℕ, g.1 ^ r * x ∈ I := fun g => h g.1 g.2
  choose r hr using h'
  let N : ℕ := s.attach.sup r
  have hpow : ∀ g ∈ s, g ^ N * x ∈ I := by
    intro g hg
    have hle : r ⟨g, hg⟩ ≤ N := Finset.le_sup (f := r) (Finset.mem_attach s ⟨g, hg⟩)
    have h1 : g ^ N = g ^ (N - r ⟨g, hg⟩) * g ^ r ⟨g, hg⟩ := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [h1, mul_assoc]
    exact I.mul_mem_left _ (hr ⟨g, hg⟩)
  have htop : Ideal.span ((fun g : B => g ^ N) '' (s : Set B)) = ⊤ :=
    Ideal.span_pow_eq_top (s : Set B) hs N
  have h1 : (1 : B) ∈ Ideal.span ((fun g : B => g ^ N) '' (s : Set B)) := by
    rw [htop]; trivial
  have hact : ∀ y ∈ Ideal.span ((fun g : B => g ^ N) '' (s : Set B)), y * x ∈ I := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [add_mul]; exact I.add_mem ha hb)
      (fun c a _ ha => by rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left c ha) hy
    rintro _ ⟨g, hg, rfl⟩
    exact hpow g hg
  simpa using hact 1 h1

private lemma absFitt_le_absLeftAnn (dMap : M →ₗ[B] (Fin n → B))
    (hLF : IsLocallyFreeRank B n M) :
    absFitt dMap ≤ absLeftAnn dMap := by
  intro d hd
  have ⟨s, hs, hfree⟩ := hLF
  refine mem_ideal_of_cover_pow hs fun g hg => ?_
  rcases hfree g hg with ⟨e⟩
  obtain ⟨c, hc⟩ := absFitt_le_locMat_det g dMap e hd
  let L : (Fin n → Localization.Away g) →ₗ[Localization.Away g]
      LocalizedModule (Submonoid.powers g) M :=
    e.symm.toLinearMap.comp (Matrix.mulVecLin (c • (locMat g dMap e).adjugate))
  obtain ⟨k, sB, hsB⟩ := exists_lift_loc_hom (M := M) g L
  have hloc : LocalizedModule.map (Submonoid.powers g)
      (sB.comp dMap - (g ^ k * d) • LinearMap.id) = 0 := by
    rw [map_sub, locMap_comp, hsB, locMap_smul_id]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply, L, LinearEquiv.coe_coe]
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    have hmv := locMat_mulVec g dMap e (e x)
    rw [← hx] at hmv
    rw [← hmv, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← hc,
      map_smul, ← hx, smul_smul, ← map_mul, sub_self]
  obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_of_loc_eq_zero hLF g _ hloc
  refine ⟨r + k, g ^ r • sB, ?_⟩
  have hr0 := sub_eq_zero.mp (by simpa [smul_sub, LinearMap.smul_comp] using hr)
  rw [LinearMap.smul_comp, hr0, smul_smul, ← mul_assoc, ← pow_add]

private lemma absLeftAnn_pow_le_absFitt (dMap : M →ₗ[B] (Fin n → B))
    (hLF : IsLocallyFreeRank B n M) :
    (absLeftAnn dMap) ^ n ≤ absFitt dMap := by
  apply ideal_pow_le_of_prod
  intro b hb
  choose σ hσ using hb
  obtain ⟨s, hs, hfree⟩ := hLF
  refine mem_ideal_of_cover_pow hs fun g hg => ?_
  rcases hfree g hg with ⟨e⟩
  let S : Matrix (Fin n) (Fin n) (Localization.Away g) :=
    Matrix.of fun i j =>
      e (LocalizedModule.map (Submonoid.powers g) (σ i)
        ((locPiEquiv g).symm (Pi.single j 1))) i
  have hprod : S * locMat g dMap e =
      Matrix.diagonal (fun i => algebraMap B (Localization.Away g) (b i)) := by
    ext i j
    have hrow : ∀ w : Fin n → Localization.Away g,
        ∑ k : Fin n, S i k * w k =
          e (LocalizedModule.map (Submonoid.powers g) (σ i) ((locPiEquiv g).symm w)) i := by
      intro w
      have hw : w = ∑ k : Fin n, w k • Pi.single k 1 := by ext l; simp [Pi.single_apply]
      conv_rhs => rw [hw, map_sum, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [S, map_smul, mul_comm]
    rw [Matrix.mul_apply, hrow (fun k => locMat g dMap e k j)]
    have hcol : (fun k => locMat g dMap e k j) =
        locPiEquiv g (LocalizedModule.map (Submonoid.powers g) dMap (e.symm (Pi.single j 1))) :=
      rfl
    rw [hcol, LinearEquiv.symm_apply_apply]
    have hcomp : (LocalizedModule.map (Submonoid.powers g) (σ i)).comp
        (LocalizedModule.map (Submonoid.powers g) dMap) =
        (algebraMap B (Localization.Away g) (b i)) • LinearMap.id := by
      rw [← locMap_comp, hσ i, locMap_smul_id]
    have hval := LinearMap.congr_fun hcomp (e.symm (Pi.single j 1))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hval
    rw [hval, map_smul, e.apply_symm_apply, Pi.smul_apply, Matrix.diagonal_apply,
      Pi.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  obtain ⟨k, d, hd, hdg⟩ := locMat_det_mem_absFitt g dMap e
  have hdet : algebraMap B (Localization.Away g) (∏ i : Fin n, b i) =
      S.det * (locMat g dMap e).det := by
    rw [map_prod, ← Matrix.det_diagonal, ← hprod, Matrix.det_mul]
  generalize hSd : S.det = sd at hdet
  induction sd using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, ⟨_, m, rfl⟩⟩
    have hdet' : algebraMap B (Localization.Away g) (∏ i : Fin n, b i) =
        Localization.mk a (powMem g m) * (locMat g dMap e).det := hdet
    have hmk : algebraMap B (Localization.Away g) (g ^ m) *
        Localization.mk a (powMem g m) = algebraMap B (Localization.Away g) a :=
      loc_algMap_mul_mk g a (powMem g m)
    have heq : algebraMap B (Localization.Away g) (g ^ (m + n * k) * ∏ i : Fin n, b i) =
        algebraMap B (Localization.Away g) (a * d) := by
      calc
        algebraMap B (Localization.Away g) (g ^ (m + n * k) * ∏ i : Fin n, b i)
          = (algebraMap B (Localization.Away g) (g ^ m) *
              algebraMap B (Localization.Away g) (g ^ (n * k))) *
            (Localization.mk a (powMem g m) * (locMat g dMap e).det) := by
            rw [map_mul, pow_add, map_mul, hdet']
        _ = (algebraMap B (Localization.Away g) (g ^ m) * Localization.mk a (powMem g m)) *
            (algebraMap B (Localization.Away g) (g ^ (n * k)) * (locMat g dMap e).det) := by ring
        _ = algebraMap B (Localization.Away g) a * algebraMap B (Localization.Away g) d := by
            rw [hmk, hdg]
        _ = algebraMap B (Localization.Away g) (a * d) := (map_mul _ _ _).symm
    rw [IsLocalization.eq_iff_exists (Submonoid.powers g)] at heq
    rcases heq with ⟨⟨_, t, rfl⟩, ht⟩
    refine ⟨t + (m + n * k), ?_⟩
    rw [pow_add, mul_assoc, ht]
    exact (absFitt dMap).mul_mem_left _ ((absFitt dMap).mul_mem_left _ hd)

private lemma absFitt_fg_of_locallyFree (dMap : M →ₗ[B] (Fin n → B))
    (hLF : IsLocallyFreeRank B n M) :
    ∃ fin : Finset B, (∀ d ∈ fin, d ∈ absFitt dMap) ∧ Ideal.span (fin : Set B) = absFitt dMap := by
  obtain ⟨s, hs, hfree⟩ := hLF
  have hchart : ∀ g : s, ∃ d : B, d ∈ absFitt dMap ∧
      ∀ x ∈ absFitt dMap, ∃ r : ℕ, g.1 ^ r * x ∈ Ideal.span ({d} : Set B) := by
    intro ⟨g, hg⟩
    rcases hfree g hg with ⟨e⟩
    obtain ⟨k, d, hd, hdg⟩ := locMat_det_mem_absFitt g dMap e
    refine ⟨d, hd, fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := absFitt_le_locMat_det g dMap e hx
    generalize hcd : c = c0 at hc
    induction c0 using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, ⟨_, m, rfl⟩⟩
      have hc' : algebraMap B (Localization.Away g) x =
          Localization.mk a (powMem g m) * (locMat g dMap e).det := hc
      have hmk : algebraMap B (Localization.Away g) (g ^ m) *
          Localization.mk a (powMem g m) = algebraMap B (Localization.Away g) a :=
        loc_algMap_mul_mk g a (powMem g m)
      have heq : algebraMap B (Localization.Away g) (g ^ (m + n * k) * x) =
          algebraMap B (Localization.Away g) (a * d) := by
        calc
          algebraMap B (Localization.Away g) (g ^ (m + n * k) * x)
            = (algebraMap B (Localization.Away g) (g ^ m) *
                algebraMap B (Localization.Away g) (g ^ (n * k))) *
              (Localization.mk a (powMem g m) * (locMat g dMap e).det) := by
              rw [map_mul, pow_add, map_mul, hc']
          _ = (algebraMap B (Localization.Away g) (g ^ m) * Localization.mk a (powMem g m)) *
              (algebraMap B (Localization.Away g) (g ^ (n * k)) * (locMat g dMap e).det) := by ring
          _ = algebraMap B (Localization.Away g) a * algebraMap B (Localization.Away g) d := by
              rw [hmk, hdg]
          _ = algebraMap B (Localization.Away g) (a * d) := (map_mul _ _ _).symm
      rw [IsLocalization.eq_iff_exists (Submonoid.powers g)] at heq
      rcases heq with ⟨⟨_, t, rfl⟩, ht⟩
      refine ⟨t + (m + n * k), ?_⟩
      rw [pow_add, mul_assoc, ht, Ideal.mem_span_singleton]
      exact ⟨g ^ t * a, by ring⟩
  choose d hd hdx using hchart
  classical
  let fin : Finset B := s.attach.image d
  refine ⟨fin, ?_, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨g, _, rfl⟩
    exact hd g
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨g, _, rfl⟩
    exact hd g
  · intro x hx
    refine mem_ideal_of_cover_pow hs fun g hg => ?_
    obtain ⟨r, hr⟩ := hdx ⟨g, hg⟩ x hx
    refine ⟨r, Ideal.span_mono ?_ hr⟩
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩)

private lemma locMat_det_nzd (dMap : M →ₗ[B] (Fin n → B))
    (hLF : IsLocallyFreeRank B n M)
    (hreg : ∀ x : B, (∀ d ∈ absFitt dMap, d * x = 0) → x = 0)
    (g : B) (e : LocalizedModule (Submonoid.powers g) M ≃ₗ[Localization.Away g]
      (Fin n → Localization.Away g))
    (y : Localization.Away g) (hy : (locMat g dMap e).det * y = 0) : y = 0 := by
  obtain ⟨fin, hfin_mem, hfin_span⟩ := absFitt_fg_of_locallyFree dMap hLF
  induction y using Localization.induction_on with
  | H p =>
    rcases p with ⟨x, ⟨_, k, rfl⟩⟩
    have hy' : (locMat g dMap e).det * Localization.mk x (powMem g k) = 0 := hy
    have hkill : ∀ d ∈ fin, ∃ m : ℕ, g ^ m * (d * x) = 0 := by
      intro d hd
      obtain ⟨c, hc⟩ := absFitt_le_locMat_det g dMap e (hfin_mem d hd)
      have h0 : algebraMap B (Localization.Away g) (d * x) = 0 := by
        have h1 : algebraMap B (Localization.Away g) d * Localization.mk x (powMem g k) = 0 := by
          rw [hc, mul_assoc, hy', mul_zero]
        have hu : algebraMap B (Localization.Away g) (g ^ k) *
            Localization.mk x (powMem g k) = algebraMap B (Localization.Away g) x :=
          loc_algMap_mul_mk g x (powMem g k)
        rw [map_mul, ← hu]
        calc
          algebraMap B (Localization.Away g) d *
              (algebraMap B (Localization.Away g) (g ^ k) * Localization.mk x (powMem g k))
            = algebraMap B (Localization.Away g) (g ^ k) *
              (algebraMap B (Localization.Away g) d * Localization.mk x (powMem g k)) := by ring
          _ = 0 := by rw [h1, mul_zero]
      rw [← map_zero (algebraMap B (Localization.Away g)),
        IsLocalization.eq_iff_exists (Submonoid.powers g)] at h0
      rcases h0 with ⟨⟨_, m, rfl⟩, hm⟩
      exact ⟨m, by simpa using hm⟩
    choose m hm using hkill
    let N : ℕ := fin.attach.sup fun d => m d.1 d.2
    have hgx : ∀ d ∈ absFitt dMap, d * (g ^ N * x) = 0 := by
      intro d hd
      rw [← hfin_span] at hd
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [add_mul, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_eq_mul, mul_assoc, ha, mul_zero]) hd
      intro a ha
      have hle : m a ha ≤ N :=
        Finset.le_sup (f := fun d : fin => m d.1 d.2) (Finset.mem_attach fin ⟨a, ha⟩)
      have h1 : g ^ N = g ^ (N - m a ha) * g ^ m a ha := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      calc
        a * (g ^ N * x) = g ^ (N - m a ha) * (g ^ m a ha * (a * x)) := by rw [h1]; ring
        _ = 0 := by rw [hm a ha, mul_zero]
    have hx0 : g ^ N * x = 0 := hreg (g ^ N * x) hgx
    change Localization.mk x (powMem g k) = 0
    rw [← Localization.mk_zero (1 : Submonoid.powers g), Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨powMem g N, by simp [powMem, hx0]⟩

private lemma absLeftAnn_eq_absRightAnn_of_nzd (dMap : M →ₗ[B] (Fin n → B))
    (hLF : IsLocallyFreeRank B n M)
    (hreg : ∀ x : B, (∀ d ∈ absFitt dMap, d * x = 0) → x = 0) :
    absLeftAnn dMap = absRightAnn dMap := by
  apply le_antisymm
  · rintro b ⟨σ, hσ⟩
    have ⟨s, hs, hfree⟩ := hLF
    refine mem_ideal_of_cover_pow hs fun g hg => ?_
    rcases hfree g hg with ⟨e⟩
    let S : Matrix (Fin n) (Fin n) (Localization.Away g) :=
      Matrix.of fun i j =>
        e (LocalizedModule.map (Submonoid.powers g) σ ((locPiEquiv g).symm (Pi.single j 1))) i
    have hSM : S * locMat g dMap e = algebraMap B (Localization.Away g) b • 1 := by
      ext i j
      have hrow : ∀ w : Fin n → Localization.Away g,
          ∑ k : Fin n, S i k * w k =
            e (LocalizedModule.map (Submonoid.powers g) σ ((locPiEquiv g).symm w)) i := by
        intro w
        have hw : w = ∑ k : Fin n, w k • Pi.single k 1 := by ext l; simp [Pi.single_apply]
        conv_rhs => rw [hw, map_sum, map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [S, map_smul, mul_comm]
      rw [Matrix.mul_apply, hrow (fun k => locMat g dMap e k j)]
      have hcol : (fun k => locMat g dMap e k j) =
          locPiEquiv g (LocalizedModule.map (Submonoid.powers g) dMap (e.symm (Pi.single j 1))) :=
        rfl
      rw [hcol, LinearEquiv.symm_apply_apply]
      have hcomp : (LocalizedModule.map (Submonoid.powers g) σ).comp
          (LocalizedModule.map (Submonoid.powers g) dMap) =
          (algebraMap B (Localization.Away g) b) • LinearMap.id := by
        rw [← locMap_comp, hσ, locMap_smul_id]
      have hval := LinearMap.congr_fun hcomp (e.symm (Pi.single j 1))
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hval
      rw [hval, map_smul, e.apply_symm_apply, Matrix.smul_apply, Matrix.one_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have hMS : locMat g dMap e * S = algebraMap B (Localization.Away g) b • 1 := by
      have hmul : (locMat g dMap e).det •
          (locMat g dMap e * S - algebraMap B (Localization.Away g) b • 1) = 0 := by
        have h1 : (locMat g dMap e).det • (locMat g dMap e * S) =
            (locMat g dMap e).det • (algebraMap B (Localization.Away g) b • 1) := by
          calc
            (locMat g dMap e).det • (locMat g dMap e * S)
              = (locMat g dMap e * S) * ((locMat g dMap e).det • 1) := by
                rw [Matrix.mul_smul, Matrix.mul_one]
            _ = (locMat g dMap e * S) * (locMat g dMap e * (locMat g dMap e).adjugate) := by
                rw [Matrix.mul_adjugate]
            _ = locMat g dMap e * (S * locMat g dMap e) * (locMat g dMap e).adjugate := by
                simp only [Matrix.mul_assoc]
            _ = locMat g dMap e * (algebraMap B (Localization.Away g) b • 1) *
                  (locMat g dMap e).adjugate := by rw [hSM]
            _ = algebraMap B (Localization.Away g) b •
                  (locMat g dMap e * (locMat g dMap e).adjugate) := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
            _ = algebraMap B (Localization.Away g) b • ((locMat g dMap e).det • 1) := by
                rw [Matrix.mul_adjugate]
            _ = (locMat g dMap e).det • (algebraMap B (Localization.Away g) b • 1) := by
                rw [smul_comm]
        rw [smul_sub, h1, sub_self]
      ext i j
      have hij : (locMat g dMap e).det *
          (locMat g dMap e * S - algebraMap B (Localization.Away g) b • 1) i j = 0 := by
        simpa [Matrix.smul_apply, smul_eq_mul] using
          congr_fun (congr_fun hmul i) j
      exact sub_eq_zero.mp (locMat_det_nzd dMap hLF hreg g e _ hij)
    have hloc : LocalizedModule.map (Submonoid.powers g) (dMap.comp σ - b • LinearMap.id) = 0 := by
      rw [map_sub, locMap_comp, locMap_smul_id]
      apply LinearMap.ext
      intro w
      apply (locPiEquiv g).injective
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.zero_apply, map_sub, map_smul, map_zero]
      have hSvec : e (LocalizedModule.map (Submonoid.powers g) σ w) =
          S.mulVec (locPiEquiv g w) := by
        have hw : locPiEquiv g w = ∑ j : Fin n, locPiEquiv g w j • Pi.single j 1 := by
          ext i; simp [Pi.single_apply]
        have hw' : w = ∑ j : Fin n, locPiEquiv g w j • (locPiEquiv g).symm (Pi.single j 1) := by
          apply (locPiEquiv g).injective
          simp [map_sum, map_smul, ← hw]
        conv_lhs => rw [hw', map_sum, map_sum]
        ext i
        simp [Matrix.mulVec, dotProduct, S, map_smul, Finset.sum_apply, mul_comm]
      have h1 : locPiEquiv g (LocalizedModule.map (Submonoid.powers g) dMap
          (LocalizedModule.map (Submonoid.powers g) σ w)) =
          (locMat g dMap e).mulVec (e (LocalizedModule.map (Submonoid.powers g) σ w)) := by
        rw [locMat_mulVec, e.symm_apply_apply]
      rw [h1, hSvec, Matrix.mulVec_mulVec, hMS, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    obtain ⟨r, hr⟩ := exists_pow_smul_map_eq_zero_of_loc g _ hloc
    refine ⟨r, g ^ r • σ, ?_⟩
    have hr0 := sub_eq_zero.mp (by simpa [smul_sub, LinearMap.comp_smul] using hr)
    rw [LinearMap.comp_smul, hr0, mul_smul]
  · rintro b ⟨τ, hτ⟩
    have ⟨s, hs, hfree⟩ := hLF
    refine mem_ideal_of_cover_pow hs fun g hg => ?_
    rcases hfree g hg with ⟨e⟩
    let T : Matrix (Fin n) (Fin n) (Localization.Away g) :=
      Matrix.of fun i j =>
        e (LocalizedModule.map (Submonoid.powers g) τ ((locPiEquiv g).symm (Pi.single j 1))) i
    have hMT : locMat g dMap e * T = algebraMap B (Localization.Away g) b • 1 := by
      have hTvec : ∀ w : Fin n → Localization.Away g,
          e (LocalizedModule.map (Submonoid.powers g) τ ((locPiEquiv g).symm w)) = T.mulVec w := by
        intro w
        have hw : w = ∑ j : Fin n, w j • Pi.single j 1 := by ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw, map_sum, map_sum, map_sum]
        ext i
        simp [Matrix.mulVec, dotProduct, T, map_smul, Finset.sum_apply, mul_comm]
      ext i j
      have h1 : (locMat g dMap e * T).mulVec (Pi.single j 1) i =
          (locMat g dMap e * T) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← h1, ← Matrix.mulVec_mulVec, ← hTvec, locMat_mulVec, e.symm_apply_apply]
      have hcomp : (LocalizedModule.map (Submonoid.powers g) dMap).comp
          (LocalizedModule.map (Submonoid.powers g) τ) =
          (algebraMap B (Localization.Away g) b) • LinearMap.id := by
        rw [← locMap_comp, hτ, locMap_smul_id]
      have hval := LinearMap.congr_fun hcomp ((locPiEquiv g).symm (Pi.single j 1))
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hval
      rw [hval, map_smul, (locPiEquiv g).apply_symm_apply, Matrix.smul_apply, Matrix.one_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have hTM : T * locMat g dMap e = algebraMap B (Localization.Away g) b • 1 := by
      have hmul : (locMat g dMap e).det •
          (T * locMat g dMap e - algebraMap B (Localization.Away g) b • 1) = 0 := by
        have h1 : (locMat g dMap e).det • (T * locMat g dMap e) =
            (locMat g dMap e).det • (algebraMap B (Localization.Away g) b • 1) := by
          calc
            (locMat g dMap e).det • (T * locMat g dMap e)
              = ((locMat g dMap e).det • 1) * (T * locMat g dMap e) := by
                rw [Matrix.smul_mul, Matrix.one_mul]
            _ = ((locMat g dMap e).adjugate * locMat g dMap e) * (T * locMat g dMap e) := by
                rw [Matrix.adjugate_mul]
            _ = (locMat g dMap e).adjugate * (locMat g dMap e * T) * locMat g dMap e := by
                simp only [Matrix.mul_assoc]
            _ = (locMat g dMap e).adjugate * (algebraMap B (Localization.Away g) b • 1) *
                  locMat g dMap e := by rw [hMT]
            _ = algebraMap B (Localization.Away g) b •
                  ((locMat g dMap e).adjugate * locMat g dMap e) := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
            _ = algebraMap B (Localization.Away g) b • ((locMat g dMap e).det • 1) := by
                rw [Matrix.adjugate_mul]
            _ = (locMat g dMap e).det • (algebraMap B (Localization.Away g) b • 1) := by
                rw [smul_comm]
        rw [smul_sub, h1, sub_self]
      ext i j
      have hij : (locMat g dMap e).det *
          (T * locMat g dMap e - algebraMap B (Localization.Away g) b • 1) i j = 0 := by
        simpa [Matrix.smul_apply, smul_eq_mul] using
          congr_fun (congr_fun hmul i) j
      exact sub_eq_zero.mp (locMat_det_nzd dMap hLF hreg g e _ hij)
    have hloc : LocalizedModule.map (Submonoid.powers g) (τ.comp dMap - b • LinearMap.id) = 0 := by
      rw [map_sub, locMap_comp, locMap_smul_id]
      apply LinearMap.ext
      intro x
      apply e.injective
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.zero_apply, map_sub, map_smul, map_zero]
      have hTvec : ∀ w, e (LocalizedModule.map (Submonoid.powers g) τ w) =
          T.mulVec (locPiEquiv g w) := by
        intro w
        have hw : locPiEquiv g w = ∑ j : Fin n, locPiEquiv g w j • Pi.single j 1 := by
          ext i; simp [Pi.single_apply]
        have hw' : w = ∑ j : Fin n, locPiEquiv g w j • (locPiEquiv g).symm (Pi.single j 1) := by
          apply (locPiEquiv g).injective
          simp [map_sum, map_smul, ← hw]
        conv_lhs => rw [hw', map_sum, map_sum]
        ext i
        simp [Matrix.mulVec, dotProduct, T, map_smul, Finset.sum_apply, mul_comm]
      have hdx : locPiEquiv g (LocalizedModule.map (Submonoid.powers g) dMap x) =
          (locMat g dMap e).mulVec (e x) := by
        rw [locMat_mulVec, e.symm_apply_apply]
      rw [hTvec, hdx, Matrix.mulVec_mulVec, hTM,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_of_loc_eq_zero hLF g _ hloc
    refine ⟨r, g ^ r • τ, ?_⟩
    have hr0 := sub_eq_zero.mp (by simpa [smul_sub, LinearMap.smul_comp] using hr)
    rw [LinearMap.smul_comp, hr0, mul_smul]

end AbstractLocalFree

/-! ### Part 3: Transfer abstract theorems to the cotangent-complex ideals -/

private noncomputable def coordPartial (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    (quotExtension A n J).Cotangent →ₗ[MvPolynomial (Fin n) A ⧸ J]
      (Fin n → MvPolynomial (Fin n) A ⧸ J) :=
  (cotangentSpaceEquiv A n J).toLinearMap.comp (quotExtension A n J).cotangentComplex

private lemma kaehlerDifferent_eq_absFitt (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    kaehlerDifferent A n J = absFitt (coordPartial A n J) := rfl

private lemma gabberRameroIdealB_eq_absLeftAnn (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    gabberRameroIdealB A n J = absLeftAnn (coordPartial A n J) := by
  ext b
  rw [mem_gabberRameroIdealB_iff]
  let E := cotangentSpaceEquiv A n J
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.comp E.symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    simpa [coordPartial, E] using LinearMap.congr_fun hs x
  · rintro ⟨s, hs⟩
    refine ⟨s.comp E.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro x
    simpa [coordPartial, E] using LinearMap.congr_fun hs x

private lemma omegaAnnIdeal_eq_absRightAnn (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A)) :
    omegaAnnIdeal A n J = absRightAnn (coordPartial A n J) := by
  ext b
  rw [mem_omegaAnnIdeal_iff]
  let E := cotangentSpaceEquiv A n J
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.comp E.symm.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro u
    have h1 := LinearMap.congr_fun ht (E.symm u)
    have h2 := congr_arg E h1
    simpa [coordPartial, E] using h2
  · rintro ⟨t, ht⟩
    refine ⟨t.comp E.toLinearMap, ?_⟩
    apply LinearMap.ext
    intro w
    have h1 := LinearMap.congr_fun ht (E w)
    have h2 := congr_arg E.symm h1
    simpa [coordPartial, E] using h2

private lemma radical_eq_of_sandwich {B : Type} [CommRing B] {I K : Ideal B} {n : ℕ}
    (h1 : I ≤ K) (h2 : K ^ n ≤ I) : K.radical = I.radical := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_radical_iff] at hx ⊢
    rcases hx with ⟨m, hm⟩
    exact ⟨m * n, by rw [pow_mul]; exact h2 (Ideal.pow_mem_pow hm n)⟩
  · exact Ideal.radical_mono h1

private lemma universal_comparison (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A))
    (hLF : IsLocallyFreeRank (MvPolynomial (Fin n) A ⧸ J) n (quotExtension A n J).Cotangent) :
    (J ≤ gabberRameroIdealF A n J ∧
      Ideal.map (Ideal.Quotient.mk J) (gabberRameroIdealF A n J) = gabberRameroIdealB A n J) ∧
    kaehlerDifferent A n J ≤ gabberRameroIdealB A n J ∧
    (gabberRameroIdealB A n J) ^ n ≤ kaehlerDifferent A n J ∧
    kaehlerDifferent A n J ≤ omegaAnnIdeal A n J ∧
    (omegaAnnIdeal A n J) ^ n ≤ kaehlerDifferent A n J ∧
    (gabberRameroIdealB A n J).radical = (omegaAnnIdeal A n J).radical ∧
    (gabberRameroIdealB A n J).radical = (kaehlerDifferent A n J).radical ∧
    (n = 1 → gabberRameroIdealB A n J = omegaAnnIdeal A n J ∧
      omegaAnnIdeal A n J = kaehlerDifferent A n J) := by
  have hL := gabberRameroIdealB_eq_absLeftAnn A n J
  have hR := omegaAnnIdeal_eq_absRightAnn A n J
  have hF := kaehlerDifferent_eq_absFitt A n J
  have hFL : kaehlerDifferent A n J ≤ gabberRameroIdealB A n J := by
    rw [hF, hL]; exact absFitt_le_absLeftAnn _ hLF
  have hLFpow : (gabberRameroIdealB A n J) ^ n ≤ kaehlerDifferent A n J := by
    rw [hF, hL]; exact absLeftAnn_pow_le_absFitt _ hLF
  have hFR : kaehlerDifferent A n J ≤ omegaAnnIdeal A n J := by
    rw [hF, hR]; exact absFitt_le_absRightAnn _
  have hRFpow : (omegaAnnIdeal A n J) ^ n ≤ kaehlerDifferent A n J := by
    rw [hF, hR]; exact absRightAnn_pow_le_absFitt _
  have hradL : (gabberRameroIdealB A n J).radical = (kaehlerDifferent A n J).radical :=
    radical_eq_of_sandwich hFL hLFpow
  have hradR : (omegaAnnIdeal A n J).radical = (kaehlerDifferent A n J).radical :=
    radical_eq_of_sandwich hFR hRFpow
  refine ⟨⟨?_, ?_⟩, hFL, hLFpow, hFR, hRFpow, hradL.trans hradR.symm, hradL, ?_⟩
  · intro x hx
    change Ideal.Quotient.mk J x ∈ gabberRameroIdealB A n J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (gabberRameroIdealB A n J).zero_mem
  · exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective _
  · intro hn
    subst hn
    have hpow1 : ∀ I : Ideal (MvPolynomial (Fin 1) A ⧸ J), I ^ 1 = I := fun I => by
      rw [pow_succ, pow_zero, Ideal.one_eq_top, Ideal.top_mul]
    rw [hpow1] at hLFpow hRFpow
    exact ⟨(le_antisymm hLFpow hFL).trans (le_antisymm hRFpow hFR).symm,
      le_antisymm hRFpow hFR⟩

private lemma universal_nzd_eq (A : Type) [CommRing A] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) A))
    (hLF : IsLocallyFreeRank (MvPolynomial (Fin n) A ⧸ J) n (quotExtension A n J).Cotangent)
    (hreg : ∀ x : MvPolynomial (Fin n) A ⧸ J,
      (∀ d ∈ kaehlerDifferent A n J, d * x = 0) → x = 0) :
    gabberRameroIdealB A n J = omegaAnnIdeal A n J := by
  rw [gabberRameroIdealB_eq_absLeftAnn, omegaAnnIdeal_eq_absRightAnn]
  exact absLeftAnn_eq_absRightAnn_of_nzd _ hLF hreg

/-! ### Part 4: Unified 2-variable monic quadratic GCI family for all 3 counterexamples -/

section QuadGCI

variable {A : Type} [CommRing A]

private structure QuadAlg (a₀ c₀ a₁ b₁ c₁ : A) where
  k0 : A
  k1 : A
  k2 : A
  k3 : A

omit [CommRing A] in
private lemma QuadAlg.ext_iff {a₀ c₀ a₁ b₁ c₁ : A} {x y : QuadAlg a₀ c₀ a₁ b₁ c₁} :
    x = y ↔ x.k0 = y.k0 ∧ x.k1 = y.k1 ∧ x.k2 = y.k2 ∧ x.k3 = y.k3 := by
  cases x; cases y; simp

private def QuadAlg.zeroDef {a₀ c₀ a₁ b₁ c₁ : A} : QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨0, 0, 0, 0⟩
private def QuadAlg.oneDef {a₀ c₀ a₁ b₁ c₁ : A} : QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨1, 0, 0, 0⟩
private def QuadAlg.addDef {a₀ c₀ a₁ b₁ c₁ : A} (x y : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨x.k0 + y.k0, x.k1 + y.k1, x.k2 + y.k2, x.k3 + y.k3⟩
private def QuadAlg.negDef {a₀ c₀ a₁ b₁ c₁ : A} (x : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨-x.k0, -x.k1, -x.k2, -x.k3⟩
private def QuadAlg.subDef {a₀ c₀ a₁ b₁ c₁ : A} (x y : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨x.k0 - y.k0, x.k1 - y.k1, x.k2 - y.k2, x.k3 - y.k3⟩
private def QuadAlg.mulDef {a₀ c₀ a₁ b₁ c₁ : A} (x y : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    QuadAlg a₀ c₀ a₁ b₁ c₁ where
  k0 := x.k0 * y.k0 - c₀ * (x.k1 * y.k1) - c₁ * (x.k2 * y.k2) +
    c₀ * b₁ * (x.k2 * y.k3 + x.k3 * y.k2) + c₀ * (c₁ - a₀ * b₁) * (x.k3 * y.k3)
  k1 := x.k0 * y.k1 + x.k1 * y.k0 - a₀ * (x.k1 * y.k1) - b₁ * (x.k2 * y.k2) +
    (a₀ * b₁ - c₁) * (x.k2 * y.k3 + x.k3 * y.k2) +
    (a₀ * c₁ - a₀ ^ 2 * b₁ + c₀ * b₁) * (x.k3 * y.k3)
  k2 := x.k0 * y.k2 + x.k2 * y.k0 - a₁ * (x.k2 * y.k2) - c₀ * (x.k1 * y.k3 + x.k3 * y.k1) +
    c₀ * a₁ * (x.k3 * y.k3)
  k3 := x.k0 * y.k3 + x.k3 * y.k0 + x.k1 * y.k2 + x.k2 * y.k1 -
    a₀ * (x.k1 * y.k3 + x.k3 * y.k1) - a₁ * (x.k2 * y.k3 + x.k3 * y.k2) +
    a₀ * a₁ * (x.k3 * y.k3)

private instance (a₀ c₀ a₁ b₁ c₁ : A) : CommRing (QuadAlg a₀ c₀ a₁ b₁ c₁) where
  zero := QuadAlg.zeroDef
  one := QuadAlg.oneDef
  add := QuadAlg.addDef
  neg := QuadAlg.negDef
  sub := QuadAlg.subDef
  mul := QuadAlg.mulDef
  nsmul n x := ⟨n • x.k0, n • x.k1, n • x.k2, n • x.k3⟩
  zsmul n x := ⟨n • x.k0, n • x.k1, n • x.k2, n • x.k3⟩
  natCast n := ⟨n, 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0⟩
  add_assoc x y z := by
    change QuadAlg.addDef (QuadAlg.addDef x y) z = QuadAlg.addDef x (QuadAlg.addDef y z)
    rw [QuadAlg.ext_iff]
    exact ⟨add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add x := by
    change QuadAlg.addDef QuadAlg.zeroDef x = x
    rw [QuadAlg.ext_iff]
    exact ⟨zero_add _, zero_add _, zero_add _, zero_add _⟩
  add_zero x := by
    change QuadAlg.addDef x QuadAlg.zeroDef = x
    rw [QuadAlg.ext_iff]
    exact ⟨add_zero _, add_zero _, add_zero _, add_zero _⟩
  add_comm x y := by
    change QuadAlg.addDef x y = QuadAlg.addDef y x
    rw [QuadAlg.ext_iff]
    exact ⟨add_comm _ _, add_comm _ _, add_comm _ _, add_comm _ _⟩
  neg_add_cancel x := by
    change QuadAlg.addDef (QuadAlg.negDef x) x = QuadAlg.zeroDef
    rw [QuadAlg.ext_iff]
    exact ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg x y := by
    change QuadAlg.subDef x y = QuadAlg.addDef x (QuadAlg.negDef y)
    rw [QuadAlg.ext_iff]
    exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _, sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  nsmul_zero x := by
    rw [QuadAlg.ext_iff]
    exact ⟨zero_nsmul _, zero_nsmul _, zero_nsmul _, zero_nsmul _⟩
  nsmul_succ n x := by
    rw [QuadAlg.ext_iff]
    exact ⟨succ_nsmul _ _, succ_nsmul _ _, succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_zero' x := by
    rw [QuadAlg.ext_iff]
    exact ⟨zero_zsmul _, zero_zsmul _, zero_zsmul _, zero_zsmul _⟩
  zsmul_succ' n x := by
    rw [QuadAlg.ext_iff]
    have h : ∀ u : A, (↑(n.succ) : ℤ) • u = (↑n : ℤ) • u + u := fun u => by
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
    exact ⟨h _, h _, h _, h _⟩
  zsmul_neg' n x := by
    rw [QuadAlg.ext_iff]
    have h : ∀ u : A, (Int.negSucc n) • u = -((↑(n + 1) : ℤ) • u) := fun u => by
      rw [Int.negSucc_eq, neg_zsmul, ← Nat.cast_succ]
    exact ⟨h _, h _, h _, h _⟩
  mul_assoc x y z := by
    change QuadAlg.mulDef (QuadAlg.mulDef x y) z = QuadAlg.mulDef x (QuadAlg.mulDef y z)
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef] <;> ring
  one_mul x := by
    change QuadAlg.mulDef QuadAlg.oneDef x = x
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef, QuadAlg.oneDef] <;> ring
  mul_one x := by
    change QuadAlg.mulDef x QuadAlg.oneDef = x
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef, QuadAlg.oneDef] <;> ring
  zero_mul x := by
    change QuadAlg.mulDef QuadAlg.zeroDef x = QuadAlg.zeroDef
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef, QuadAlg.zeroDef] <;> ring
  mul_zero x := by
    change QuadAlg.mulDef x QuadAlg.zeroDef = QuadAlg.zeroDef
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef, QuadAlg.zeroDef] <;> ring
  left_distrib x y z := by
    change QuadAlg.mulDef x (QuadAlg.addDef y z) =
      QuadAlg.addDef (QuadAlg.mulDef x y) (QuadAlg.mulDef x z)
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef, QuadAlg.addDef] <;> ring
  right_distrib x y z := by
    change QuadAlg.mulDef (QuadAlg.addDef x y) z =
      QuadAlg.addDef (QuadAlg.mulDef x z) (QuadAlg.mulDef y z)
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef, QuadAlg.addDef] <;> ring
  mul_comm x y := by
    change QuadAlg.mulDef x y = QuadAlg.mulDef y x
    rw [QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef] <;> ring
  natCast_zero := by rw [QuadAlg.ext_iff]; exact ⟨Nat.cast_zero, rfl, rfl, rfl⟩
  natCast_succ n := by
    rw [QuadAlg.ext_iff]
    exact ⟨Nat.cast_succ n, (add_zero 0).symm, (add_zero 0).symm, (add_zero 0).symm⟩
  intCast_ofNat n := by rw [QuadAlg.ext_iff]; exact ⟨Int.cast_natCast n, rfl, rfl, rfl⟩
  intCast_negSucc n := by
    rw [QuadAlg.ext_iff]
    exact ⟨Int.cast_negSucc n, neg_zero.symm, neg_zero.symm, neg_zero.symm⟩

private lemma QuadAlg.zero_eq (a₀ c₀ a₁ b₁ c₁ : A) :
    (0 : QuadAlg a₀ c₀ a₁ b₁ c₁) = ⟨0, 0, 0, 0⟩ := rfl
private lemma QuadAlg.one_eq (a₀ c₀ a₁ b₁ c₁ : A) :
    (1 : QuadAlg a₀ c₀ a₁ b₁ c₁) = ⟨1, 0, 0, 0⟩ := rfl
private lemma QuadAlg.add_eq {a₀ c₀ a₁ b₁ c₁ : A} (x y : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    x + y = QuadAlg.addDef x y := rfl
private lemma QuadAlg.mul_eq {a₀ c₀ a₁ b₁ c₁ : A} (x y : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    x * y = QuadAlg.mulDef x y := rfl

private def quadAlgHom (a₀ c₀ a₁ b₁ c₁ : A) : A →+* QuadAlg a₀ c₀ a₁ b₁ c₁ where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    rw [QuadAlg.mul_eq, QuadAlg.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef] <;> ring
  map_zero' := rfl
  map_add' a b := by
    rw [QuadAlg.add_eq, QuadAlg.ext_iff]
    exact ⟨rfl, (add_zero 0).symm, (add_zero 0).symm, (add_zero 0).symm⟩

private instance (a₀ c₀ a₁ b₁ c₁ : A) : Algebra A (QuadAlg a₀ c₀ a₁ b₁ c₁) :=
  (quadAlgHom a₀ c₀ a₁ b₁ c₁).toAlgebra

private lemma quadAlg_algMap_eq {a₀ c₀ a₁ b₁ c₁ : A} (a : A) :
    algebraMap A (QuadAlg a₀ c₀ a₁ b₁ c₁) a = ⟨a, 0, 0, 0⟩ := rfl

private lemma quadAlg_algMap_mul {a₀ c₀ a₁ b₁ c₁ : A} (a : A) (x : QuadAlg a₀ c₀ a₁ b₁ c₁) :
    algebraMap A (QuadAlg a₀ c₀ a₁ b₁ c₁) a * x = ⟨a * x.k0, a * x.k1, a * x.k2, a * x.k3⟩ := by
  rw [quadAlg_algMap_eq, QuadAlg.mul_eq, QuadAlg.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef] <;> ring

private def quadX0 (a₀ c₀ a₁ b₁ c₁ : A) : QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨0, 1, 0, 0⟩
private def quadX1 (a₀ c₀ a₁ b₁ c₁ : A) : QuadAlg a₀ c₀ a₁ b₁ c₁ := ⟨0, 0, 1, 0⟩

private noncomputable def quadF0 (a₀ c₀ : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C c₀

private noncomputable def quadF1 (a₁ b₁ c₁ : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.C a₁ * MvPolynomial.X 1 +
    MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C c₁

private noncomputable def quadIdeal (a₀ c₀ a₁ b₁ c₁ : A) : Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span {quadF0 a₀ c₀, quadF1 a₁ b₁ c₁}

private noncomputable def quadEval (a₀ c₀ a₁ b₁ c₁ : A) :
    MvPolynomial (Fin 2) A →ₐ[A] QuadAlg a₀ c₀ a₁ b₁ c₁ :=
  MvPolynomial.aeval ![quadX0 a₀ c₀ a₁ b₁ c₁, quadX1 a₀ c₀ a₁ b₁ c₁]

private lemma quadEval_f0 (a₀ c₀ a₁ b₁ c₁ : A) :
    quadEval a₀ c₀ a₁ b₁ c₁ (quadF0 a₀ c₀) = 0 := by
  simp only [quadEval, quadF0, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Matrix.cons_val_zero]
  rw [sq, quadAlg_algMap_eq, quadAlg_algMap_eq, QuadAlg.zero_eq]
  simp only [QuadAlg.add_eq, QuadAlg.mul_eq, QuadAlg.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [quadX0, QuadAlg.addDef, QuadAlg.mulDef] <;> ring

private lemma quadEval_f1 (a₀ c₀ a₁ b₁ c₁ : A) :
    quadEval a₀ c₀ a₁ b₁ c₁ (quadF1 a₁ b₁ c₁) = 0 := by
  simp only [quadEval, quadF1, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sq, quadAlg_algMap_eq, quadAlg_algMap_eq, quadAlg_algMap_eq, QuadAlg.zero_eq]
  simp only [QuadAlg.add_eq, QuadAlg.mul_eq, QuadAlg.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [quadX0, quadX1, QuadAlg.addDef, QuadAlg.mulDef] <;> ring

private lemma quad_reduce_monomial (a₀ c₀ a₁ b₁ c₁ : A) (e0 e1 : ℕ) :
    ∃ r0 r1 r2 r3 : A,
      MvPolynomial.X 0 ^ e0 * MvPolynomial.X 1 ^ e1 -
        (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
          MvPolynomial.C r2 * MvPolynomial.X 1 +
          MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1)) ∈
        quadIdeal a₀ c₀ a₁ b₁ c₁ := by
  have hX0 : ∀ m : ℕ, ∃ p q : A,
      MvPolynomial.X 0 ^ m - (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0) ∈
        quadIdeal a₀ c₀ a₁ b₁ c₁ := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨p, q, hpq⟩
      refine ⟨-q * c₀, p - q * a₀, ?_⟩
      have h1 : MvPolynomial.X 0 ^ (m + 1) -
          (MvPolynomial.C (-q * c₀) + MvPolynomial.C (p - q * a₀) * MvPolynomial.X 0) =
          MvPolynomial.X 0 *
            (MvPolynomial.X 0 ^ m - (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0)) +
          MvPolynomial.C q * quadF0 a₀ c₀ := by
        simp only [quadF0, map_mul, map_neg, map_sub]
        ring
      rw [h1]
      exact (quadIdeal a₀ c₀ a₁ b₁ c₁).add_mem
        ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _ hpq)
        ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _
          (Ideal.subset_span (by simp)))
  have hX1 : ∀ m : ℕ, ∃ r0 r1 r2 r3 : A,
      MvPolynomial.X 1 ^ m -
        (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
          MvPolynomial.C r2 * MvPolynomial.X 1 +
          MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1)) ∈
        quadIdeal a₀ c₀ a₁ b₁ c₁ := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, 0, 0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨r0, r1, r2, r3, hr⟩
      refine ⟨-r2 * c₁ + r3 * c₀ * b₁,
              -r2 * b₁ + r3 * (a₀ * b₁ - c₁),
              r0 - r2 * a₁,
              r1 - r3 * a₁, ?_⟩
      have h1 : MvPolynomial.X 1 ^ (m + 1) -
          (MvPolynomial.C (-r2 * c₁ + r3 * c₀ * b₁) +
            MvPolynomial.C (-r2 * b₁ + r3 * (a₀ * b₁ - c₁)) * MvPolynomial.X 0 +
            MvPolynomial.C (r0 - r2 * a₁) * MvPolynomial.X 1 +
            MvPolynomial.C (r1 - r3 * a₁) * (MvPolynomial.X 0 * MvPolynomial.X 1)) =
          MvPolynomial.X 1 * (MvPolynomial.X 1 ^ m -
            (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
              MvPolynomial.C r2 * MvPolynomial.X 1 +
              MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1))) +
          (MvPolynomial.C r2 + MvPolynomial.C r3 * MvPolynomial.X 0) * quadF1 a₁ b₁ c₁ -
          MvPolynomial.C (r3 * b₁) * quadF0 a₀ c₀ := by
        simp only [quadF0, quadF1, map_add, map_sub, map_mul, map_neg]
        ring
      rw [h1]
      exact (quadIdeal a₀ c₀ a₁ b₁ c₁).sub_mem
        ((quadIdeal a₀ c₀ a₁ b₁ c₁).add_mem
          ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _ hr)
          ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _
            (Ideal.subset_span (by simp))))
        ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _
          (Ideal.subset_span (by simp)))
  rcases hX0 e0 with ⟨p, q, hpq⟩
  rcases hX1 e1 with ⟨r0, r1, r2, r3, hr⟩
  refine ⟨p * r0 - q * r1 * c₀, p * r1 + q * r0 - q * r1 * a₀,
          p * r2 - q * r3 * c₀, p * r3 + q * r2 - q * r3 * a₀, ?_⟩
  have h1 : MvPolynomial.X 0 ^ e0 * MvPolynomial.X 1 ^ e1 -
      (MvPolynomial.C (p * r0 - q * r1 * c₀) +
        MvPolynomial.C (p * r1 + q * r0 - q * r1 * a₀) * MvPolynomial.X 0 +
        MvPolynomial.C (p * r2 - q * r3 * c₀) * MvPolynomial.X 1 +
        MvPolynomial.C (p * r3 + q * r2 - q * r3 * a₀) * (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      (MvPolynomial.X 0 ^ e0 - (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0)) *
        MvPolynomial.X 1 ^ e1 +
      (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0) *
        (MvPolynomial.X 1 ^ e1 -
          (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
            MvPolynomial.C r2 * MvPolynomial.X 1 +
            MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1))) +
      (MvPolynomial.C (q * r1) + MvPolynomial.C (q * r3) * MvPolynomial.X 1) * quadF0 a₀ c₀ := by
    simp only [quadF0, map_add, map_sub, map_mul]
    ring
  rw [h1]
  exact (quadIdeal a₀ c₀ a₁ b₁ c₁).add_mem
    ((quadIdeal a₀ c₀ a₁ b₁ c₁).add_mem
      ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_right _ hpq)
      ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _ hr))
    ((quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left _
      (Ideal.subset_span (by simp)))

private lemma quad_reduce_poly (a₀ c₀ a₁ b₁ c₁ : A) (f : MvPolynomial (Fin 2) A) :
    ∃ r0 r1 r2 r3 : A,
      f - (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
            MvPolynomial.C r2 * MvPolynomial.X 1 +
            MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1)) ∈
        quadIdeal a₀ c₀ a₁ b₁ c₁ := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨p0, p1, p2, p3, hp⟩
    rcases hq with ⟨q0, q1, q2, q3, hq⟩
    refine ⟨p0 + q0, p1 + q1, p2 + q2, p3 + q3, ?_⟩
    have : p + q - (MvPolynomial.C (p0 + q0) + MvPolynomial.C (p1 + q1) * MvPolynomial.X 0 +
        MvPolynomial.C (p2 + q2) * MvPolynomial.X 1 +
        MvPolynomial.C (p3 + q3) * (MvPolynomial.X 0 * MvPolynomial.X 1)) =
        (p - (MvPolynomial.C p0 + MvPolynomial.C p1 * MvPolynomial.X 0 +
          MvPolynomial.C p2 * MvPolynomial.X 1 +
          MvPolynomial.C p3 * (MvPolynomial.X 0 * MvPolynomial.X 1))) +
        (q - (MvPolynomial.C q0 + MvPolynomial.C q1 * MvPolynomial.X 0 +
          MvPolynomial.C q2 * MvPolynomial.X 1 +
          MvPolynomial.C q3 * (MvPolynomial.X 0 * MvPolynomial.X 1))) := by
      simp only [map_add]; ring
    rw [this]
    exact (quadIdeal a₀ c₀ a₁ b₁ c₁).add_mem hp hq
  | monomial d a =>
    obtain ⟨r0, r1, r2, r3, hr⟩ := quad_reduce_monomial a₀ c₀ a₁ b₁ c₁ (d 0) (d 1)
    refine ⟨a * r0, a * r1, a * r2, a * r3, ?_⟩
    have hmon : MvPolynomial.monomial d a =
        MvPolynomial.C a * (MvPolynomial.X 0 ^ (d 0) * MvPolynomial.X 1 ^ (d 1)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
    rw [hmon]
    convert (quadIdeal a₀ c₀ a₁ b₁ c₁).mul_mem_left (MvPolynomial.C a) hr using 1
    simp only [map_mul]
    ring

private lemma quadEval_basis_eq (a₀ c₀ a₁ b₁ c₁ r0 r1 r2 r3 : A) :
    quadEval a₀ c₀ a₁ b₁ c₁
      (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
        MvPolynomial.C r2 * MvPolynomial.X 1 +
        MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      ⟨r0, r1, r2, r3⟩ := by
  simp only [quadEval, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, quadAlg_algMap_eq,
    QuadAlg.add_eq, QuadAlg.mul_eq, QuadAlg.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [quadX0, quadX1, QuadAlg.addDef, QuadAlg.mulDef] <;> ring

private lemma ker_quadEval (a₀ c₀ a₁ b₁ c₁ : A) :
    RingHom.ker (quadEval a₀ c₀ a₁ b₁ c₁).toRingHom = quadIdeal a₀ c₀ a₁ b₁ c₁ := by
  apply le_antisymm
  · intro f hf
    obtain ⟨r0, r1, r2, r3, hr⟩ := quad_reduce_poly a₀ c₀ a₁ b₁ c₁ f
    have hJ : ∀ g ∈ quadIdeal a₀ c₀ a₁ b₁ c₁, quadEval a₀ c₀ a₁ b₁ c₁ g = 0 := by
      intro g hg
      refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [hx]) hg
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact quadEval_f0 a₀ c₀ a₁ b₁ c₁
      · exact quadEval_f1 a₀ c₀ a₁ b₁ c₁
    have h0 : quadEval a₀ c₀ a₁ b₁ c₁
        (MvPolynomial.C r0 + MvPolynomial.C r1 * MvPolynomial.X 0 +
          MvPolynomial.C r2 * MvPolynomial.X 1 +
          MvPolynomial.C r3 * (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := by
      have := hJ _ hr
      rw [map_sub, show quadEval a₀ c₀ a₁ b₁ c₁ f = 0 from hf, zero_sub, neg_eq_zero] at this
      exact this
    rw [quadEval_basis_eq, QuadAlg.zero_eq, QuadAlg.ext_iff] at h0
    rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    simpa using hr
  · rw [quadIdeal, Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact quadEval_f0 a₀ c₀ a₁ b₁ c₁
    · exact quadEval_f1 a₀ c₀ a₁ b₁ c₁

private noncomputable def quadQuotEquiv (a₀ c₀ a₁ b₁ c₁ : A) :
    (MvPolynomial (Fin 2) A ⧸ quadIdeal a₀ c₀ a₁ b₁ c₁) ≃ₐ[A] QuadAlg a₀ c₀ a₁ b₁ c₁ :=
  (Ideal.quotientEquivAlgOfEq A (ker_quadEval a₀ c₀ a₁ b₁ c₁).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective fun x =>
      ⟨MvPolynomial.C x.k0 + MvPolynomial.C x.k1 * MvPolynomial.X 0 +
        MvPolynomial.C x.k2 * MvPolynomial.X 1 +
        MvPolynomial.C x.k3 * (MvPolynomial.X 0 * MvPolynomial.X 1),
       quadEval_basis_eq a₀ c₀ a₁ b₁ c₁ x.k0 x.k1 x.k2 x.k3⟩)

private lemma quadQuotEquiv_mk (a₀ c₀ a₁ b₁ c₁ : A) (f : MvPolynomial (Fin 2) A) :
    quadQuotEquiv a₀ c₀ a₁ b₁ c₁ (Ideal.Quotient.mk (quadIdeal a₀ c₀ a₁ b₁ c₁) f) =
      quadEval a₀ c₀ a₁ b₁ c₁ f := rfl

private def quadAlgLinearEquiv (a₀ c₀ a₁ b₁ c₁ : A) :
    QuadAlg a₀ c₀ a₁ b₁ c₁ ≃ₗ[A] (Fin 4 → A) where
  toFun x := ![x.k0, x.k1, x.k2, x.k3]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv x := by rw [QuadAlg.ext_iff]; simp
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by rw [QuadAlg.add_eq]; ext i; fin_cases i <;> rfl
  map_smul' a x := by
    ext i
    have hsm : a • x = ⟨a * x.k0, a * x.k1, a * x.k2, a * x.k3⟩ := by
      change algebraMap A (QuadAlg a₀ c₀ a₁ b₁ c₁) a * x = _
      exact quadAlg_algMap_mul a x
    rw [hsm]
    fin_cases i <;> rfl

private lemma coeff_mul_monomial_eq (p : MvPolynomial (Fin 2) A) (d e : Fin 2 →₀ ℕ) (a : A) :
    MvPolynomial.coeff (d + e) (p * MvPolynomial.monomial e a) = MvPolynomial.coeff d p * a :=
  MvPolynomial.coeff_mul_monomial d e a p

private lemma coeff_mul_monomial_zero (p : MvPolynomial (Fin 2) A) (t e : Fin 2 →₀ ℕ) (a : A)
    (h : ∀ u ∈ p.support, u + e ≠ t) :
    MvPolynomial.coeff t (p * MvPolynomial.monomial e a) = 0 := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h2 : x.2 = e
  · have hsum : x.1 + e = t := by
      simpa [h2] using (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    have hnot : x.1 ∉ p.support := fun hu => h x.1 hu hsum
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm h2), mul_zero]

private lemma quadF0_eq_monomials (a₀ c₀ : A) :
    quadF0 a₀ c₀ =
      MvPolynomial.monomial (Finsupp.single 0 2) (1 : A) +
      MvPolynomial.monomial (Finsupp.single 0 1) a₀ +
      MvPolynomial.monomial 0 c₀ := by
  unfold quadF0
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) (1 : A) := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
  have h2 : MvPolynomial.C a₀ * (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) =
      MvPolynomial.monomial (Finsupp.single 0 1) a₀ := by
    rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul, zero_add, mul_one]
  rw [h1, h2, MvPolynomial.C_apply]

private lemma quadF1_eq_monomials (a₁ b₁ c₁ : A) :
    quadF1 a₁ b₁ c₁ =
      MvPolynomial.monomial (Finsupp.single 1 2) (1 : A) +
      MvPolynomial.monomial (Finsupp.single 1 1) a₁ +
      MvPolynomial.monomial (Finsupp.single 0 1) b₁ +
      MvPolynomial.monomial 0 c₁ := by
  unfold quadF1
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) A) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 1 2) (1 : A) := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
  have h2 : MvPolynomial.C a₁ * (MvPolynomial.X 1 : MvPolynomial (Fin 2) A) =
      MvPolynomial.monomial (Finsupp.single 1 1) a₁ := by
    rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul, zero_add, mul_one]
  have h3 : MvPolynomial.C b₁ * (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) =
      MvPolynomial.monomial (Finsupp.single 0 1) b₁ := by
    rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul, zero_add, mul_one]
  rw [h1, h2, h3, MvPolynomial.C_apply]

private lemma quadF0_nzd (a₀ c₀ : A) (x : MvPolynomial (Fin 2) A)
    (hx : x * quadF0 a₀ c₀ = 0) : x = 0 := by
  by_contra hne
  have hsup : x.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image x.support (fun d => d 0) hsup
  have h0 : MvPolynomial.coeff (d₀ + Finsupp.single 0 2) (x * quadF0 a₀ c₀) = 0 := by
    rw [hx, MvPolynomial.coeff_zero]
  rw [quadF0_eq_monomials, mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at h0
  rw [coeff_mul_monomial_eq, mul_one] at h0
  rw [coeff_mul_monomial_zero x _ _ _ (fun u hu hsum => by
    have hle := hmax u hu
    have hcoord := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hcoord
    omega)] at h0
  rw [coeff_mul_monomial_zero x _ _ _ (fun u hu hsum => by
    have hle := hmax u hu
    have hcoord := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hcoord
    omega)] at h0
  simp only [add_zero] at h0
  exact MvPolynomial.mem_support_iff.mp hd₀ h0

private lemma quad_reduce_x0 (a₀ c₀ : A) (x : MvPolynomial (Fin 2) A) :
    ∃ y : MvPolynomial (Fin 2) A,
      x - y ∈ Ideal.span {quadF0 a₀ c₀} ∧ ∀ d ∈ y.support, d 0 ≤ 1 := by
  have hX0 : ∀ m : ℕ, ∃ p q : A,
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ m -
        (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0) ∈
        Ideal.span {quadF0 a₀ c₀} := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨p, q, hpq⟩
      refine ⟨-q * c₀, p - q * a₀, ?_⟩
      have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ (m + 1) -
          (MvPolynomial.C (-q * c₀) + MvPolynomial.C (p - q * a₀) * MvPolynomial.X 0) =
          MvPolynomial.X 0 *
            (MvPolynomial.X 0 ^ m - (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0)) +
          MvPolynomial.C q * quadF0 a₀ c₀ := by
        simp only [quadF0, map_mul, map_neg, map_sub]
        ring
      rw [h1]
      exact (Ideal.span {quadF0 a₀ c₀}).add_mem
        ((Ideal.span {quadF0 a₀ c₀}).mul_mem_left _ hpq)
        ((Ideal.span {quadF0 a₀ c₀}).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _)))
  induction x using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨yp, hpmem, hpdeg⟩
    rcases hq with ⟨yq, hqmem, hqdeg⟩
    refine ⟨yp + yq, ?_, fun d hd => ?_⟩
    · have : p + q - (yp + yq) = (p - yp) + (q - yq) := by ring
      rw [this]
      exact (Ideal.span {quadF0 a₀ c₀}).add_mem hpmem hqmem
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
      · exact hpdeg d h1
      · exact hqdeg d h2
  | monomial d a =>
    rcases hX0 (d 0) with ⟨p, q, hpq⟩
    let y : MvPolynomial (Fin 2) A :=
      MvPolynomial.C (a * p) * MvPolynomial.X 1 ^ d 1 +
      MvPolynomial.C (a * q) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ d 1
    refine ⟨y, ?_, fun d' hd' => ?_⟩
    · have hmon : MvPolynomial.monomial d a =
          MvPolynomial.C a * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
      have hdiff : MvPolynomial.monomial d a - y =
          MvPolynomial.C a * MvPolynomial.X 1 ^ d 1 *
            (MvPolynomial.X 0 ^ d 0 -
              (MvPolynomial.C p + MvPolynomial.C q * MvPolynomial.X 0)) := by
        rw [hmon]; dsimp only [y]; simp only [map_mul]; ring
      rw [hdiff]
      exact (Ideal.span {quadF0 a₀ c₀}).mul_mem_left _ hpq
    · have hm1 : MvPolynomial.C (a * p) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) A) ^ d 1 =
          MvPolynomial.monomial (Finsupp.single 1 (d 1)) (a * p) :=
        MvPolynomial.C_mul_X_pow_eq_monomial
      have hm2 : MvPolynomial.C (a * q) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) *
            MvPolynomial.X 1 ^ d 1 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 (d 1)) (a * q) := by
        rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, zero_add, mul_one, mul_one]
      have hy_mon : y = MvPolynomial.monomial (Finsupp.single 1 (d 1)) (a * p) +
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 (d 1)) (a * q) := by
        dsimp only [y]; rw [hm1, hm2]
      rw [hy_mon] at hd'
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd') with h1 | h2
      · have hEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
        subst hEq; simp
      · have hEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
        subst hEq; simp

private lemma quadF1_nzd_mod_f0 (a₀ c₀ a₁ b₁ c₁ : A) (x : MvPolynomial (Fin 2) A)
    (hx : x * quadF1 a₁ b₁ c₁ ∈ Ideal.span {quadF0 a₀ c₀}) :
    x ∈ Ideal.span {quadF0 a₀ c₀} := by
  obtain ⟨y, hxy, hydeg⟩ := quad_reduce_x0 a₀ c₀ x
  have hy_mem : y * quadF1 a₁ b₁ c₁ ∈ Ideal.span {quadF0 a₀ c₀} := by
    have : y * quadF1 a₁ b₁ c₁ = x * quadF1 a₁ b₁ c₁ - (x - y) * quadF1 a₁ b₁ c₁ := by ring
    rw [this]
    exact (Ideal.span {quadF0 a₀ c₀}).sub_mem hx
      ((Ideal.span {quadF0 a₀ c₀}).mul_mem_right _ hxy)
  rcases Ideal.mem_span_singleton.mp hy_mem with ⟨q, hq⟩
  have hmul : y * quadF1 a₁ b₁ c₁ = q * quadF0 a₀ c₀ := by rw [hq, mul_comm]
  have hy0 : y = 0 := by
    by_contra hyne
    have hysup : y.support.Nonempty := MvPolynomial.support_nonempty.mpr hyne
    obtain ⟨d₀, hd₀, hymax⟩ := Finset.exists_max_image y.support (fun d => d 1) hysup
    have hq_le : ∀ e ∈ q.support, e 1 ≤ d₀ 1 := by
      by_contra hnot
      push Not at hnot
      let S := q.support.filter (fun e => d₀ 1 < e 1)
      have hSne : S.Nonempty := by
        rcases hnot with ⟨e, he, hlt⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨he, hlt⟩⟩
      obtain ⟨e₀, he₀S, he₀max⟩ := Finset.exists_max_image S (fun e => e 0) hSne
      have he₀q : e₀ ∈ q.support := (Finset.mem_filter.mp he₀S).1
      have he₀gt : d₀ 1 < e₀ 1 := (Finset.mem_filter.mp he₀S).2
      have hc := congr_arg (MvPolynomial.coeff (e₀ + Finsupp.single 0 2)) hmul
      have hrhs : MvPolynomial.coeff (e₀ + Finsupp.single 0 2) (q * quadF0 a₀ c₀) =
          MvPolynomial.coeff e₀ q := by
        rw [quadF0_eq_monomials, mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
        rw [coeff_mul_monomial_eq, mul_one]
        rw [coeff_mul_monomial_zero q _ _ _ (fun u hu hsum => by
          have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
          have hc0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hc0 hc1
          have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, by omega⟩
          have hle := he₀max u huS
          omega)]
        rw [coeff_mul_monomial_zero q _ _ _ (fun u hu hsum => by
          have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
          have hc0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hc0 hc1
          have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, by omega⟩
          have hle := he₀max u huS
          omega)]
        simp only [add_zero]
      have hlhs : MvPolynomial.coeff (e₀ + Finsupp.single 0 2) (y * quadF1 a₁ b₁ c₁) = 0 := by
        rw [quadF1_eq_monomials, mul_add, mul_add, mul_add,
          MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
        rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
          have hc0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hc0
          have hle := hydeg u hu
          omega)]
        rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
          have hc0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hc0
          have hle := hydeg u hu
          omega)]
        rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
          have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
          simp only [Finsupp.add_apply,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hc1
          have hle := hymax u hu
          omega)]
        rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
          have hc0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hc0
          have hle := hydeg u hu
          omega)]
        simp only [add_zero]
      rw [hlhs, hrhs] at hc
      exact MvPolynomial.mem_support_iff.mp he₀q hc.symm
    have hc := congr_arg (MvPolynomial.coeff (d₀ + Finsupp.single 1 2)) hmul
    have hlhs : MvPolynomial.coeff (d₀ + Finsupp.single 1 2) (y * quadF1 a₁ b₁ c₁) =
        MvPolynomial.coeff d₀ y := by
      rw [quadF1_eq_monomials, mul_add, mul_add, mul_add,
        MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
      rw [coeff_mul_monomial_eq, mul_one]
      rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
        have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hc1
        have hle := hymax u hu
        omega)]
      rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
        have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hc1
        have hle := hymax u hu
        omega)]
      rw [coeff_mul_monomial_zero y _ _ _ (fun u hu hsum => by
        have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
        simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hc1
        have hle := hymax u hu
        omega)]
      simp only [add_zero]
    have hrhs : MvPolynomial.coeff (d₀ + Finsupp.single 1 2) (q * quadF0 a₀ c₀) = 0 := by
      rw [quadF0_eq_monomials, mul_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
      rw [coeff_mul_monomial_zero q _ _ _ (fun u hu hsum => by
        have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hc1
        have hle := hq_le u hu
        omega)]
      rw [coeff_mul_monomial_zero q _ _ _ (fun u hu hsum => by
        have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hc1
        have hle := hq_le u hu
        omega)]
      rw [coeff_mul_monomial_zero q _ _ _ (fun u hu hsum => by
        have hc1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hsum
        simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same] at hc1
        have hle := hq_le u hu
        omega)]
      simp only [add_zero]
    rw [hlhs, hrhs] at hc
    exact MvPolynomial.mem_support_iff.mp hd₀ hc
  simpa [hy0] using hxy

private lemma quad_isGlobalCI (a₀ c₀ a₁ b₁ c₁ : A) :
    IsGlobalCompleteIntersection A 2 (quadIdeal a₀ c₀ a₁ b₁ c₁) := by
  refine ⟨![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁], ?_, ?_⟩
  · simp only [quadIdeal]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  · intro i x hx
    fin_cases i
    · have hbot : Ideal.span {![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁] j | j < (0 : Fin 2)} = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro z ⟨j, hj, _⟩
        exact absurd hj (Fin.not_lt_zero j)
      change x * quadF0 a₀ c₀ ∈
        Ideal.span {![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁] j | j < (0 : Fin 2)} at hx
      change x ∈ Ideal.span {![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁] j | j < (0 : Fin 2)}
      rw [hbot] at hx ⊢
      exact Ideal.mem_bot.mpr (quadF0_nzd a₀ c₀ x (Ideal.mem_bot.mp hx))
    · have hspan : Ideal.span {![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁] j | j < (1 : Fin 2)} =
          Ideal.span {quadF0 a₀ c₀} := by
        congr 1
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
          · rfl
          · exact absurd h1 (lt_irrefl _)
        · rintro rfl
          exact Or.inl ⟨by decide, rfl⟩
      change x * quadF1 a₁ b₁ c₁ ∈
        Ideal.span {![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁] j | j < (1 : Fin 2)} at hx
      change x ∈ Ideal.span {![quadF0 a₀ c₀, quadF1 a₁ b₁ c₁] j | j < (1 : Fin 2)}
      rw [hspan] at hx ⊢
      exact quadF1_nzd_mod_f0 a₀ c₀ a₁ b₁ c₁ x hx

private lemma quotExt_cotangent_smul_mk {n : ℕ} {J : Ideal (MvPolynomial (Fin n) A)}
    (p : MvPolynomial (Fin n) A) {x : MvPolynomial (Fin n) A}
    (hx : x ∈ (quotExtension A n J).ker) :
    Ideal.Quotient.mk J p •
        Algebra.Extension.Cotangent.mk (P := quotExtension A n J) ⟨x, hx⟩ =
      Algebra.Extension.Cotangent.mk ⟨p * x, (quotExtension A n J).ker.mul_mem_left p hx⟩ := by
  change (algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ J) p) • _ = _
  rw [algebraMap_smul, ← map_smul]
  rfl

private lemma quotExt_cotangent_mk_add {n : ℕ} {J : Ideal (MvPolynomial (Fin n) A)}
    {x y : MvPolynomial (Fin n) A}
    (hx : x ∈ (quotExtension A n J).ker) (hy : y ∈ (quotExtension A n J).ker) :
    Algebra.Extension.Cotangent.mk (P := quotExtension A n J) ⟨x, hx⟩ +
        Algebra.Extension.Cotangent.mk (P := quotExtension A n J) ⟨y, hy⟩ =
      Algebra.Extension.Cotangent.mk ⟨x + y, (quotExtension A n J).ker.add_mem hx hy⟩ :=
  (map_add (Algebra.Extension.Cotangent.mk (P := quotExtension A n J)) ⟨x, hx⟩ ⟨y, hy⟩).symm

private lemma quad_cotangent_free (a₀ c₀ a₁ b₁ c₁ : A) :
    Nonempty ((quotExtension A 2 (quadIdeal a₀ c₀ a₁ b₁ c₁)).Cotangent ≃ₗ[
      MvPolynomial (Fin 2) A ⧸ quadIdeal a₀ c₀ a₁ b₁ c₁]
      (Fin 2 → MvPolynomial (Fin 2) A ⧸ quadIdeal a₀ c₀ a₁ b₁ c₁)) := by
  let J := quadIdeal a₀ c₀ a₁ b₁ c₁
  let B := MvPolynomial (Fin 2) A ⧸ J
  let P := quotExtension A 2 J
  have hker_eq : P.ker = J := by
    ext x
    change Ideal.Quotient.mk J x = 0 ↔ x ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf0_mem : quadF0 a₀ c₀ ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hf1_mem : quadF1 a₁ b₁ c₁ ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let g0 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF0 a₀ c₀, hf0_mem⟩
  let g1 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF1 a₁ b₁ c₁, hf1_mem⟩
  let φ : (Fin 2 → B) →ₗ[B] P.Cotangent :=
    { toFun := fun v => v 0 • g0 + v 1 • g1
      map_add' := fun u v => by simp [add_smul]; abel
      map_smul' := fun c u => by simp [smul_add, mul_smul] }
  have hsurj : Function.Surjective φ := by
    intro y
    rcases Algebra.Extension.Cotangent.mk_surjective y with ⟨⟨z, hz⟩, rfl⟩
    have hzJ : (z : MvPolynomial (Fin 2) A) ∈ Ideal.span {quadF0 a₀ c₀, quadF1 a₁ b₁ c₁} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [Ideal.mem_span_pair] at hzJ
    rcases hzJ with ⟨h0, h1, hsum⟩
    refine ⟨![Ideal.Quotient.mk J h0, Ideal.Quotient.mk J h1], ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      g0, g1]
    rw [quotExt_cotangent_smul_mk, quotExt_cotangent_smul_mk, quotExt_cotangent_mk_add]
    congr 1
    exact Subtype.ext hsum
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases Ideal.Quotient.mk_surjective (v 0) with ⟨h0, hh0⟩
    rcases Ideal.Quotient.mk_surjective (v 1) with ⟨h1, hh1⟩
    have hval : Algebra.Extension.Cotangent.mk
        (⟨h0 * quadF0 a₀ c₀ + h1 * quadF1 a₁ b₁ c₁,
          P.ker.add_mem (P.ker.mul_mem_left _ hf0_mem) (P.ker.mul_mem_left _ hf1_mem)⟩ : P.ker) =
        0 := by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hv
      rw [← hh0, ← hh1] at hv
      have hsm0 : Ideal.Quotient.mk J h0 • g0 =
          Algebra.Extension.Cotangent.mk ⟨h0 * quadF0 a₀ c₀, P.ker.mul_mem_left h0 hf0_mem⟩ := by
        change (algebraMap (MvPolynomial (Fin 2) A) B h0) • _ = _
        rw [algebraMap_smul, ← map_smul]; rfl
      have hsm1 : Ideal.Quotient.mk J h1 • g1 =
          Algebra.Extension.Cotangent.mk ⟨h1 * quadF1 a₁ b₁ c₁, P.ker.mul_mem_left h1 hf1_mem⟩ := by
        change (algebraMap (MvPolynomial (Fin 2) A) B h1) • _ = _
        rw [algebraMap_smul, ← map_smul]; rfl
      simpa [hsm0, hsm1, ← map_add] using hv
    have hsq : h0 * quadF0 a₀ c₀ + h1 * quadF1 a₁ b₁ c₁ ∈ J ^ 2 := by
      have := (Ideal.toCotangent_eq_zero P.ker _).mp
        (congr_arg Algebra.Extension.Cotangent.val hval)
      simpa [hker_eq] using this
    have hJ2 : J ^ 2 = Ideal.span {quadF0 a₀ c₀ ^ 2, quadF0 a₀ c₀ * quadF1 a₁ b₁ c₁,
        quadF1 a₁ b₁ c₁ ^ 2} := by
      rw [sq, show J = Ideal.span {quadF0 a₀ c₀, quadF1 a₁ b₁ c₁} from rfl,
        Ideal.span_mul_span]
      congr 1
      ext z
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩
        · exact Or.inl (sq _).symm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (mul_comm _ _))
        · exact Or.inr (Or.inr (sq _).symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, Or.inl rfl, _, Or.inl rfl, (sq _).symm⟩
        · exact ⟨_, Or.inl rfl, _, Or.inr rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, _, Or.inr rfl, (sq _).symm⟩
    rw [hJ2, Ideal.mem_span_insert] at hsq
    rcases hsq with ⟨p, w, hw, hpw⟩
    rw [Ideal.mem_span_pair] at hw
    rcases hw with ⟨q, r, rfl⟩
    have heq : (h0 - p * quadF0 a₀ c₀ - q * quadF1 a₁ b₁ c₁) * quadF0 a₀ c₀ =
        (r * quadF1 a₁ b₁ c₁ - h1) * quadF1 a₁ b₁ c₁ := by
      linear_combination hpw
    have hr1 : (r * quadF1 a₁ b₁ c₁ - h1) * quadF1 a₁ b₁ c₁ ∈ Ideal.span {quadF0 a₀ c₀} := by
      rw [← heq, Ideal.mem_span_singleton]
      exact ⟨_, mul_comm _ _⟩
    have hr2 := quadF1_nzd_mod_f0 a₀ c₀ a₁ b₁ c₁ _ hr1
    rcases Ideal.mem_span_singleton.mp hr2 with ⟨k, hk⟩
    have hh1J : h1 ∈ J := by
      have : h1 = r * quadF1 a₁ b₁ c₁ - quadF0 a₀ c₀ * k := by linear_combination -hk
      rw [this]
      exact J.sub_mem
        (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (J.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _)))
    have hcancel : (h0 - p * quadF0 a₀ c₀ - q * quadF1 a₁ b₁ c₁ - k * quadF1 a₁ b₁ c₁) *
        quadF0 a₀ c₀ = 0 := by
      linear_combination heq + hk * quadF1 a₁ b₁ c₁
    have hcancel0 := quadF0_nzd a₀ c₀ _ hcancel
    have hh0J : h0 ∈ J := by
      have : h0 = p * quadF0 a₀ c₀ + (q + k) * quadF1 a₁ b₁ c₁ := by linear_combination hcancel0
      rw [this]
      exact J.add_mem (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert _ _)))
        (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    ext i
    fin_cases i
    · change v 0 = 0
      rw [← hh0, Ideal.Quotient.eq_zero_iff_mem.mpr hh0J]
    · change v 1 = 0
      rw [← hh1, Ideal.Quotient.eq_zero_iff_mem.mpr hh1J]
  exact ⟨(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

private lemma quad_isFiniteFlatGlobalLCI (a₀ c₀ a₁ b₁ c₁ : A) :
    IsFiniteFlatGlobalLCI A 2 (quadIdeal a₀ c₀ a₁ b₁ c₁) := by
  set J := quadIdeal a₀ c₀ a₁ b₁ c₁
  set B := MvPolynomial (Fin 2) A ⧸ J
  let eB : B ≃ₗ[A] (Fin 4 → A) :=
    (quadQuotEquiv a₀ c₀ a₁ b₁ c₁).toLinearEquiv.trans (quadAlgLinearEquiv a₀ c₀ a₁ b₁ c₁)
  have hFree : Module.Free A B := Module.Free.of_equiv eB.symm
  have hFin : Module.Finite A B := Module.Finite.equiv eB.symm
  have hFlat : Module.Flat A B := Module.Flat.of_free
  refine ⟨hFin, hFlat, quad_isGlobalCI a₀ c₀ a₁ b₁ c₁, ?_⟩
  rcases quad_cotangent_free a₀ c₀ a₁ b₁ c₁ with ⟨eC⟩
  refine ⟨{1}, by simp [Ideal.span_singleton_one], fun g hg => ?_⟩
  simp only [Finset.mem_singleton] at hg
  subst hg
  let eLoc : LocalizedModule (Submonoid.powers (1 : B)) (quotExtension A 2 J).Cotangent
      ≃ₗ[Localization.Away (1 : B)]
      LocalizedModule (Submonoid.powers (1 : B)) (Fin 2 → B) :=
    LinearEquiv.ofLinearMap
      (LocalizedModule.map (Submonoid.powers (1 : B)) eC.toLinearMap)
      (LocalizedModule.map (Submonoid.powers (1 : B)) eC.symm.toLinearMap)
      (by rw [← locMap_comp, LinearEquiv.comp_symm, LocalizedModule.map_id])
      (by rw [← locMap_comp, LinearEquiv.symm_comp, LocalizedModule.map_id])
  exact ⟨eLoc.trans (locPiEquiv (1 : B))⟩

/-! ### Part 5: Counterexample A (`Fitt_0 < H_{B/A} = Ann(Ω^1)`, regular different) -/

private lemma counterexample_A :
    ∃ (A : Type) (_ : CommRing A) (J : Ideal (MvPolynomial (Fin 2) A)),
      IsFiniteFlatGlobalLCI A 2 J ∧
      (∀ x : MvPolynomial (Fin 2) A ⧸ J,
        (∀ d ∈ kaehlerDifferent A 2 J, d * x = 0) → x = 0) ∧
      gabberRameroIdealB A 2 J = omegaAnnIdeal A 2 J ∧
      kaehlerDifferent A 2 J < gabberRameroIdealB A 2 J := by
  let A := Polynomial ℚ
  let t : A := Polynomial.X
  let J := quadIdeal (0 : A) (-t) 0 0 (-t)
  let B := MvPolynomial (Fin 2) A ⧸ J
  let P := quotExtension A 2 J
  have hLCI : IsFiniteFlatGlobalLCI A 2 J := quad_isFiniteFlatGlobalLCI (0 : A) (-t) 0 0 (-t)
  have hker_eq : P.ker = J := by
    ext x; change Ideal.Quotient.mk J x = 0 ↔ x ∈ J; exact Ideal.Quotient.eq_zero_iff_mem
  have hf0_mem : quadF0 (0 : A) (-t) ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hf1_mem : quadF1 (0 : A) 0 (-t) ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let g0 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF0 (0 : A) (-t), hf0_mem⟩
  let g1 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF1 (0 : A) 0 (-t), hf1_mem⟩
  let x0 : B := Ideal.Quotient.mk J (MvPolynomial.X 0)
  let x1 : B := Ideal.Quotient.mk J (MvPolynomial.X 1)
  let tB : B := Ideal.Quotient.mk J (MvPolynomial.C t)
  have hx0_sq : x0 * x0 = tB := by
    have h0 : Ideal.Quotient.mk J (quadF0 (0 : A) (-t)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    simp only [quadF0, map_add, map_pow, map_zero, zero_mul, add_zero] at h0
    have : x0 ^ 2 - tB = 0 := by simpa [x0, tB, sub_eq_add_neg] using h0
    rw [sq] at this
    exact sub_eq_zero.mp this
  have hx1_sq : x1 * x1 = tB := by
    have h1 : Ideal.Quotient.mk J (quadF1 (0 : A) 0 (-t)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simp only [quadF1, map_add, map_pow, map_zero, zero_mul, add_zero] at h1
    have : x1 ^ 2 - tB = 0 := by simpa [x1, tB, sub_eq_add_neg] using h1
    rw [sq] at this
    exact sub_eq_zero.mp this
  have hdg0 : coordPartial A 2 J g0 = ![2 * x0, 0] := by
    ext i
    change cotangentSpaceCoordFun A 2 J (P.cotangentComplex g0) i = _
    rw [cotangentSpaceCoord_cotangentComplex_mk]
    fin_cases i
    · simp [quadF0, x0, sq, Derivation.leibniz, two_mul]
    · simp [quadF0]
  have hdg1 : coordPartial A 2 J g1 = ![0, 2 * x1] := by
    ext i
    change cotangentSpaceCoordFun A 2 J (P.cotangentComplex g1) i = _
    rw [cotangentSpaceCoord_cotangentComplex_mk]
    fin_cases i
    · simp [quadF1]
    · simp [quadF1, x1, sq, Derivation.leibniz, two_mul]
  have hdet_mem : 4 * x0 * x1 ∈ kaehlerDifferent A 2 J := by
    rw [kaehlerDifferent]
    apply Ideal.subset_span
    refine ⟨![g0, g1], ?_⟩
    have hM : (Matrix.of fun i j =>
        cotangentSpaceCoordFun A 2 J (P.cotangentComplex (![g0, g1] j)) i) =
        !![2 * x0, 0; 0, 2 * x1] := by
      ext i j
      fin_cases j
      · change coordPartial A 2 J g0 i = _
        rw [hdg0]; fin_cases i <;> rfl
      · change coordPartial A 2 J g1 i = _
        rw [hdg1]; fin_cases i <;> rfl
    rw [hM, Matrix.det_fin_two]
    simp; ring
  have hreg : ∀ x : B, (∀ d ∈ kaehlerDifferent A 2 J, d * x = 0) → x = 0 := by
    intro x hx
    have h0 := hx (4 * x0 * x1) hdet_mem
    have hsq : (4 * x0 * x1) * (4 * x0 * x1) * x = 0 := by rw [mul_assoc, h0, mul_zero]
    have h16 : (4 * x0 * x1) * (4 * x0 * x1) =
        Ideal.Quotient.mk J (MvPolynomial.C (16 * t ^ 2)) := by
      have : (4 * x0 * x1) * (4 * x0 * x1) = 16 * (x0 * x0) * (x1 * x1) := by ring
      rw [this, hx0_sq, hx1_sq]
      simp only [tB, sq, map_mul, map_ofNat]
      ring
    rw [h16] at hsq
    let e := quadQuotEquiv (0 : A) (-t) 0 0 (-t)
    have he0 : e (Ideal.Quotient.mk J (MvPolynomial.C (16 * t ^ 2)) * x) = 0 := by
      rw [hsq, map_zero]
    rw [map_mul] at he0
    have hC : e (Ideal.Quotient.mk J (MvPolynomial.C (16 * t ^ 2))) =
        algebraMap A (QuadAlg (0 : A) (-t) 0 0 (-t)) (16 * t ^ 2) :=
      e.commutes (16 * t ^ 2)
    rw [hC, quadAlg_algMap_mul] at he0
    have hne : (16 * t ^ 2 : A) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 Polynomial.X_ne_zero)
    have hex0 : e x = 0 := by
      rw [QuadAlg.zero_eq, QuadAlg.ext_iff] at he0 ⊢
      rcases he0 with ⟨h0, h1, h2, h3⟩
      exact ⟨(mul_eq_zero.mp h0).resolve_left hne,
             (mul_eq_zero.mp h1).resolve_left hne,
             (mul_eq_zero.mp h2).resolve_left hne,
             (mul_eq_zero.mp h3).resolve_left hne⟩
    exact e.injective (hex0.trans (map_zero e).symm)
  have heq : gabberRameroIdealB A 2 J = omegaAnnIdeal A 2 J :=
    universal_nzd_eq A 2 J hLCI.2.2.2 hreg
  have htB_mem : tB ∈ gabberRameroIdealB A 2 J := by
    rw [heq, omegaAnnIdeal_eq_absRightAnn]
    let half : B := Ideal.Quotient.mk J (MvPolynomial.C (Polynomial.C (1 / 2 : ℚ)))
    have hhalf2 : 2 * half = 1 := by
      have : (2 : B) = Ideal.Quotient.mk J (MvPolynomial.C (Polynomial.C (2 : ℚ))) := by
        simp only [map_ofNat]
      dsimp only [half]
      rw [this, ← map_mul, ← map_mul, ← map_mul]
      norm_num
    let τ : (Fin 2 → B) →ₗ[B] P.Cotangent :=
      { toFun := fun u => (u 0 * half * x0) • g0 + (u 1 * half * x1) • g1
        map_add' := fun u v => by simp [add_mul, add_smul]; abel
        map_smul' := fun c u => by simp [smul_add, mul_smul, mul_assoc] }
    refine ⟨τ, ?_⟩
    apply LinearMap.ext
    intro u
    ext i
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, τ, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      map_smul, hdg0, hdg1]
    fin_cases i
    · change u 0 * half * x0 * (2 * x0) + u 1 * half * x1 * 0 = tB * u 0
      calc
        u 0 * half * x0 * (2 * x0) + u 1 * half * x1 * 0 =
            u 0 * (2 * half) * (x0 * x0) := by ring
        _ = tB * u 0 := by rw [hhalf2, hx0_sq]; ring
    · change u 0 * half * x0 * 0 + u 1 * half * x1 * (2 * x1) = tB * u 1
      calc
        u 0 * half * x0 * 0 + u 1 * half * x1 * (2 * x1) =
            u 1 * (2 * half) * (x1 * x1) := by ring
        _ = tB * u 1 := by rw [hhalf2, hx1_sq]; ring
  have htB_nmem : tB ∉ kaehlerDifferent A 2 J := by
    have hsub : kaehlerDifferent A 2 J ≤ Ideal.span {4 * x0 * x1} := by
      rw [kaehlerDifferent, Ideal.span_le]
      rintro d ⟨v, rfl⟩
      have hv : ∀ j : Fin 2, ∃ c0 c1 : B, v j = c0 • g0 + c1 • g1 := by
        intro j
        rcases Algebra.Extension.Cotangent.mk_surjective (v j) with ⟨⟨z, hz⟩, hvj⟩
        have hzJ : z ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hz
        rw [show J = Ideal.span {quadF0 (0 : A) (-t), quadF1 (0 : A) 0 (-t)} from rfl,
          Ideal.mem_span_pair] at hzJ
        rcases hzJ with ⟨p0, p1, hp⟩
        refine ⟨Ideal.Quotient.mk J p0, Ideal.Quotient.mk J p1, ?_⟩
        rw [← hvj]
        dsimp only [g0, g1]
        rw [quotExt_cotangent_smul_mk, quotExt_cotangent_smul_mk, quotExt_cotangent_mk_add]
        congr 1; exact Subtype.ext hp.symm
      rcases hv 0 with ⟨a, b, hv0⟩
      rcases hv 1 with ⟨c, d', hv1⟩
      have hM : (Matrix.of fun i j =>
          cotangentSpaceCoordFun A 2 J (P.cotangentComplex (v j)) i) =
          !![a * (2 * x0), c * (2 * x0); b * (2 * x1), d' * (2 * x1)] := by
        ext i j
        fin_cases j
        · change coordPartial A 2 J (v 0) i = _
          rw [hv0, map_add, map_smul, map_smul, hdg0, hdg1]
          fin_cases i <;> simp
        · change coordPartial A 2 J (v 1) i = _
          rw [hv1, map_add, map_smul, map_smul, hdg0, hdg1]
          fin_cases i <;> simp
      rw [hM, Matrix.det_fin_two, SetLike.mem_coe, Ideal.mem_span_singleton]
      refine ⟨a * d' - c * b, ?_⟩
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    intro ht
    rcases Ideal.mem_span_singleton.mp (hsub ht) with ⟨z, hz⟩
    let e := quadQuotEquiv (0 : A) (-t) 0 0 (-t)
    have hez := congr_arg (fun y => (e y).k0) hz
    have hetB : (e tB).k0 = t := by
      have h1 : e tB = algebraMap A (QuadAlg (0 : A) (-t) 0 0 (-t)) t := e.commutes t
      rw [h1, quadAlg_algMap_eq]
    have he4 : e (4 * x0 * x1) = ⟨0, 0, 0, 4⟩ := by
      have hx0 : e x0 = ⟨0, 1, 0, 0⟩ := by
        change quadQuotEquiv (0 : A) (-t) 0 0 (-t) (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
        rw [quadQuotEquiv_mk]
        simp [quadEval, quadX0]
      have hx1 : e x1 = ⟨0, 0, 1, 0⟩ := by
        change quadQuotEquiv (0 : A) (-t) 0 0 (-t) (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = _
        rw [quadQuotEquiv_mk]
        simp [quadEval, quadX1]
      have h4 : (4 : QuadAlg (0 : A) (-t) 0 0 (-t)) = ⟨4, 0, 0, 0⟩ := by
        rw [show (4 : QuadAlg (0 : A) (-t) 0 0 (-t)) =
          algebraMap A (QuadAlg (0 : A) (-t) 0 0 (-t)) 4 from (map_ofNat _ 4).symm,
          quadAlg_algMap_eq]
      rw [map_mul, map_mul, map_ofNat, h4, hx0, hx1, QuadAlg.mul_eq, QuadAlg.mul_eq,
        QuadAlg.ext_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [QuadAlg.mulDef] <;> ring
    rw [hetB, map_mul, he4, QuadAlg.mul_eq] at hez
    dsimp [QuadAlg.mulDef] at hez
    have hdiv : t ^ 2 ∣ t := ⟨4 * (e z).k3, by linear_combination hez⟩
    have hdeg := Polynomial.natDegree_le_of_dvd hdiv (Polynomial.X_ne_zero : t ≠ 0)
    change (Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤
      (Polynomial.X : Polynomial ℚ).natDegree at hdeg
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    omega
  exact ⟨A, inferInstance, J, hLCI, hreg, heq,
    lt_of_le_of_ne (universal_comparison A 2 J hLCI.2.2.2).2.1
      (fun h => htB_nmem (h.symm ▸ htB_mem))⟩

/-! ### Part 6: Concrete 4-dim `ZMod 2`-algebra `NilRing` for Counterexamples B & C -/

private structure NilRing where
  c1 : ZMod 2
  cu : ZMod 2
  cv : ZMod 2
  cw : ZMod 2

private lemma NilRing.ext_iff {x y : NilRing} :
    x = y ↔ x.c1 = y.c1 ∧ x.cu = y.cu ∧ x.cv = y.cv ∧ x.cw = y.cw := by
  cases x; cases y; simp

private def NilRing.mulDef (x y : NilRing) : NilRing where
  c1 := x.c1 * y.c1
  cu := x.c1 * y.cu + x.cu * y.c1
  cv := x.c1 * y.cv + x.cv * y.c1
  cw := x.c1 * y.cw + x.cw * y.c1 + x.cu * y.cu + x.cv * y.cv

private def NilRing.zeroDef : NilRing := ⟨0, 0, 0, 0⟩
private def NilRing.oneDef : NilRing := ⟨1, 0, 0, 0⟩
private def NilRing.addDef (x y : NilRing) : NilRing :=
  ⟨x.c1 + y.c1, x.cu + y.cu, x.cv + y.cv, x.cw + y.cw⟩
private def NilRing.negDef (x : NilRing) : NilRing := ⟨-x.c1, -x.cu, -x.cv, -x.cw⟩
private def NilRing.subDef (x y : NilRing) : NilRing :=
  ⟨x.c1 - y.c1, x.cu - y.cu, x.cv - y.cv, x.cw - y.cw⟩

private instance : CommRing NilRing where
  zero := NilRing.zeroDef
  one := NilRing.oneDef
  add := NilRing.addDef
  neg := NilRing.negDef
  sub := NilRing.subDef
  mul := NilRing.mulDef
  nsmul n x := ⟨n • x.c1, n • x.cu, n • x.cv, n • x.cw⟩
  zsmul n x := ⟨n • x.c1, n • x.cu, n • x.cv, n • x.cw⟩
  natCast n := ⟨n, 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0⟩
  add_assoc x y z := by
    change NilRing.addDef (NilRing.addDef x y) z = NilRing.addDef x (NilRing.addDef y z)
    rw [NilRing.ext_iff]
    exact ⟨add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add x := by
    change NilRing.addDef NilRing.zeroDef x = x
    rw [NilRing.ext_iff]
    exact ⟨zero_add _, zero_add _, zero_add _, zero_add _⟩
  add_zero x := by
    change NilRing.addDef x NilRing.zeroDef = x
    rw [NilRing.ext_iff]
    exact ⟨add_zero _, add_zero _, add_zero _, add_zero _⟩
  add_comm x y := by
    change NilRing.addDef x y = NilRing.addDef y x
    rw [NilRing.ext_iff]
    exact ⟨add_comm _ _, add_comm _ _, add_comm _ _, add_comm _ _⟩
  neg_add_cancel x := by
    change NilRing.addDef (NilRing.negDef x) x = NilRing.zeroDef
    rw [NilRing.ext_iff]
    exact ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg x y := by
    change NilRing.subDef x y = NilRing.addDef x (NilRing.negDef y)
    rw [NilRing.ext_iff]
    exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _, sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  nsmul_zero x := by
    change (⟨(0 : ℕ) • x.c1, (0 : ℕ) • x.cu, (0 : ℕ) • x.cv, (0 : ℕ) • x.cw⟩ : NilRing) =
      NilRing.zeroDef
    rw [NilRing.ext_iff]
    exact ⟨zero_nsmul _, zero_nsmul _, zero_nsmul _, zero_nsmul _⟩
  nsmul_succ n x := by
    change (⟨(n + 1) • x.c1, (n + 1) • x.cu, (n + 1) • x.cv, (n + 1) • x.cw⟩ : NilRing) =
      NilRing.addDef ⟨n • x.c1, n • x.cu, n • x.cv, n • x.cw⟩ x
    rw [NilRing.ext_iff]
    exact ⟨succ_nsmul _ _, succ_nsmul _ _, succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_zero' x := by
    change (⟨(0 : ℤ) • x.c1, (0 : ℤ) • x.cu, (0 : ℤ) • x.cv, (0 : ℤ) • x.cw⟩ : NilRing) =
      NilRing.zeroDef
    rw [NilRing.ext_iff]
    exact ⟨zero_zsmul _, zero_zsmul _, zero_zsmul _, zero_zsmul _⟩
  zsmul_succ' n x := by
    change (⟨(↑(n.succ) : ℤ) • x.c1, (↑(n.succ) : ℤ) • x.cu,
        (↑(n.succ) : ℤ) • x.cv, (↑(n.succ) : ℤ) • x.cw⟩ : NilRing) =
      NilRing.addDef ⟨(↑n : ℤ) • x.c1, (↑n : ℤ) • x.cu, (↑n : ℤ) • x.cv, (↑n : ℤ) • x.cw⟩ x
    rw [NilRing.ext_iff]
    have h : ∀ u : ZMod 2, (↑(n.succ) : ℤ) • u = (↑n : ℤ) • u + u := fun u => by
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
    exact ⟨h _, h _, h _, h _⟩
  zsmul_neg' n x := by
    change (⟨(Int.negSucc n) • x.c1, (Int.negSucc n) • x.cu,
        (Int.negSucc n) • x.cv, (Int.negSucc n) • x.cw⟩ : NilRing) =
      NilRing.negDef ⟨(↑(n + 1) : ℤ) • x.c1, (↑(n + 1) : ℤ) • x.cu,
        (↑(n + 1) : ℤ) • x.cv, (↑(n + 1) : ℤ) • x.cw⟩
    rw [NilRing.ext_iff]
    have h : ∀ u : ZMod 2, (Int.negSucc n) • u = -((↑(n + 1) : ℤ) • u) := fun u => by
      rw [Int.negSucc_eq, neg_zsmul, ← Nat.cast_succ]
    exact ⟨h _, h _, h _, h _⟩
  mul_assoc x y z := by
    change NilRing.mulDef (NilRing.mulDef x y) z = NilRing.mulDef x (NilRing.mulDef y z)
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.mulDef] <;> ring
  one_mul x := by
    change NilRing.mulDef NilRing.oneDef x = x
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.oneDef, NilRing.mulDef] <;> ring
  mul_one x := by
    change NilRing.mulDef x NilRing.oneDef = x
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.oneDef, NilRing.mulDef] <;> ring
  zero_mul x := by
    change NilRing.mulDef NilRing.zeroDef x = NilRing.zeroDef
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.zeroDef, NilRing.mulDef] <;> ring
  mul_zero x := by
    change NilRing.mulDef x NilRing.zeroDef = NilRing.zeroDef
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.zeroDef, NilRing.mulDef] <;> ring
  left_distrib x y z := by
    change NilRing.mulDef x (NilRing.addDef y z) =
      NilRing.addDef (NilRing.mulDef x y) (NilRing.mulDef x z)
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.addDef, NilRing.mulDef] <;> ring
  right_distrib x y z := by
    change NilRing.mulDef (NilRing.addDef x y) z =
      NilRing.addDef (NilRing.mulDef x z) (NilRing.mulDef y z)
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.addDef, NilRing.mulDef] <;> ring
  mul_comm x y := by
    change NilRing.mulDef x y = NilRing.mulDef y x
    rw [NilRing.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [NilRing.mulDef] <;> ring
  natCast_zero := by
    change (⟨(0 : ℕ), 0, 0, 0⟩ : NilRing) = NilRing.zeroDef
    rw [NilRing.ext_iff]; exact ⟨Nat.cast_zero, rfl, rfl, rfl⟩
  natCast_succ n := by
    change (⟨(↑(n + 1) : ZMod 2), 0, 0, 0⟩ : NilRing) =
      NilRing.addDef ⟨(↑n : ZMod 2), 0, 0, 0⟩ NilRing.oneDef
    rw [NilRing.ext_iff]
    exact ⟨Nat.cast_succ n, (add_zero 0).symm, (add_zero 0).symm, (add_zero 0).symm⟩
  intCast_ofNat n := by
    change (⟨(↑(n : ℤ) : ZMod 2), 0, 0, 0⟩ : NilRing) = ⟨(↑n : ZMod 2), 0, 0, 0⟩
    rw [NilRing.ext_iff]; exact ⟨Int.cast_natCast n, rfl, rfl, rfl⟩
  intCast_negSucc n := by
    change (⟨(↑(Int.negSucc n) : ZMod 2), 0, 0, 0⟩ : NilRing) =
      NilRing.negDef ⟨(↑(n + 1) : ZMod 2), 0, 0, 0⟩
    rw [NilRing.ext_iff]
    exact ⟨Int.cast_negSucc n, neg_zero.symm, neg_zero.symm, neg_zero.symm⟩

private lemma NilRing.zero_eq : (0 : NilRing) = ⟨0, 0, 0, 0⟩ := rfl
private lemma NilRing.one_eq : (1 : NilRing) = ⟨1, 0, 0, 0⟩ := rfl
private lemma NilRing.add_eq (x y : NilRing) : x + y = NilRing.addDef x y := rfl
private lemma NilRing.mul_eq (x y : NilRing) : x * y = NilRing.mulDef x y := rfl

private def nilU : NilRing := ⟨0, 1, 0, 0⟩
private def nilV : NilRing := ⟨0, 0, 1, 0⟩
private def nilW : NilRing := ⟨0, 0, 0, 1⟩

private lemma nil_two_eq_zero : (2 : NilRing) = 0 := by
  have h2 : (2 : NilRing) = (1 : NilRing) + (1 : NilRing) := one_add_one_eq_two.symm
  rw [h2, NilRing.one_eq, NilRing.add_eq, NilRing.zero_eq, NilRing.ext_iff]
  dsimp [NilRing.addDef]
  exact ⟨by decide, by decide, by decide, by decide⟩

private lemma nil_u_sq : nilU * nilU = nilW := by
  rw [NilRing.mul_eq, NilRing.ext_iff]
  dsimp [nilU, nilW, NilRing.mulDef]
  exact ⟨by decide, by decide, by decide, by decide⟩

private lemma nil_v_sq : nilV * nilV = nilW := by
  rw [NilRing.mul_eq, NilRing.ext_iff]
  dsimp [nilV, nilW, NilRing.mulDef]
  exact ⟨by decide, by decide, by decide, by decide⟩

private lemma nil_u_v : nilU * nilV = 0 := by
  rw [NilRing.mul_eq, NilRing.zero_eq, NilRing.ext_iff]
  dsimp [nilU, nilV, NilRing.mulDef]
  exact ⟨by decide, by decide, by decide, by decide⟩

private lemma nil_w_ne_zero : nilW ≠ 0 := by
  intro h
  rw [NilRing.zero_eq, NilRing.ext_iff] at h
  exact absurd h.2.2.2 (by decide)

private lemma counterexample_B :
    ∃ (A : Type) (_ : CommRing A) (J : Ideal (MvPolynomial (Fin 2) A)),
      IsFiniteFlatGlobalLCI A 2 J ∧
      ¬ (omegaAnnIdeal A 2 J ≤ gabberRameroIdealB A 2 J) := by
  let J := quadIdeal (0 : NilRing) 0 nilU nilV 0
  let B := MvPolynomial (Fin 2) NilRing ⧸ J
  let P := quotExtension NilRing 2 J
  have hLCI := quad_isFiniteFlatGlobalLCI (0 : NilRing) 0 nilU nilV 0
  have hker_eq : P.ker = J := by
    ext x; change Ideal.Quotient.mk J x = 0 ↔ x ∈ J; exact Ideal.Quotient.eq_zero_iff_mem
  have hf0_mem : quadF0 (0 : NilRing) 0 ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hf1_mem : quadF1 nilU nilV 0 ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let g0 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF0 (0 : NilRing) 0, hf0_mem⟩
  let g1 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF1 nilU nilV 0, hf1_mem⟩
  let uB : B := Ideal.Quotient.mk J (MvPolynomial.C nilU)
  let vB : B := Ideal.Quotient.mk J (MvPolynomial.C nilV)
  let wB : B := Ideal.Quotient.mk J (MvPolynomial.C nilW)
  have h2B : (2 : B) = 0 := by
    have : (2 : B) = Ideal.Quotient.mk J (MvPolynomial.C (2 : NilRing)) := by simp only [map_ofNat]
    rw [this, nil_two_eq_zero, map_zero, map_zero]
  have hdg0 : coordPartial NilRing 2 J g0 = 0 := by
    ext i
    change cotangentSpaceCoordFun NilRing 2 J (P.cotangentComplex g0) i = 0
    rw [cotangentSpaceCoord_cotangentComplex_mk]
    fin_cases i
    · change Ideal.Quotient.mk J (MvPolynomial.pderiv 0 (quadF0 (0 : NilRing) 0)) = 0
      have hp : MvPolynomial.pderiv 0 (quadF0 (0 : NilRing) 0) = 2 * MvPolynomial.X 0 := by
        simp [quadF0, sq, Derivation.leibniz, two_mul]
      rw [hp, map_mul, map_ofNat, h2B, zero_mul]
    · simp [quadF0]
  have hdg1 : coordPartial NilRing 2 J g1 = ![vB, uB] := by
    ext i
    change cotangentSpaceCoordFun NilRing 2 J (P.cotangentComplex g1) i = _
    rw [cotangentSpaceCoord_cotangentComplex_mk]
    fin_cases i
    · simp [quadF1, vB]
    · change Ideal.Quotient.mk J (MvPolynomial.pderiv 1 (quadF1 nilU nilV 0)) = uB
      have hp : MvPolynomial.pderiv 1 (quadF1 nilU nilV 0) =
          2 * MvPolynomial.X 1 + MvPolynomial.C nilU := by
        simp [quadF1, sq, Derivation.leibniz, two_mul]
      rw [hp, map_add, map_mul, map_ofNat, h2B, zero_mul, zero_add]
  have hwB_mem : wB ∈ omegaAnnIdeal NilRing 2 J := by
    rw [omegaAnnIdeal_eq_absRightAnn]
    let τ : (Fin 2 → B) →ₗ[B] P.Cotangent :=
      { toFun := fun z => (z 0 * vB + z 1 * uB) • g1
        map_add' := fun z₁ z₂ => by simp [add_mul, add_smul]; abel
        map_smul' := fun c z => by
          change (c * z 0 * vB + c * z 1 * uB) • g1 = c • (z 0 * vB + z 1 * uB) • g1
          rw [← mul_smul]; congr 1; ring }
    refine ⟨τ, ?_⟩
    apply LinearMap.ext
    intro z
    ext i
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, τ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, hdg1]
    have huu : uB * uB = wB := by simp [uB, wB, ← map_mul, nil_u_sq]
    have hvv : vB * vB = wB := by simp [vB, wB, ← map_mul, nil_v_sq]
    have huv : uB * vB = 0 := by simp [uB, vB, ← map_mul, nil_u_v]
    fin_cases i
    · change (z 0 * vB + z 1 * uB) * vB = wB * z 0
      calc (z 0 * vB + z 1 * uB) * vB = z 0 * (vB * vB) + z 1 * (uB * vB) := by ring
        _ = wB * z 0 := by rw [hvv, huv]; ring
    · change (z 0 * vB + z 1 * uB) * uB = wB * z 1
      calc (z 0 * vB + z 1 * uB) * uB = z 0 * (uB * vB) + z 1 * (uB * uB) := by ring
        _ = wB * z 1 := by rw [huu, huv]; ring
  have hwB_nmem : wB ∉ gabberRameroIdealB NilRing 2 J := by
    rw [gabberRameroIdealB_eq_absLeftAnn]
    rintro ⟨σ, hσ⟩
    have hg0_zero : wB • g0 = 0 := by
      have := LinearMap.congr_fun hσ g0
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hdg0, map_zero] at this
      exact this.symm
    have hsq : MvPolynomial.C nilW * quadF0 (0 : NilRing) 0 ∈ J ^ 2 := by
      have hmk : Algebra.Extension.Cotangent.mk
          ⟨MvPolynomial.C nilW * quadF0 (0 : NilRing) 0, P.ker.mul_mem_left _ hf0_mem⟩ = 0 := by
        have hsm : wB • g0 = Algebra.Extension.Cotangent.mk
            ⟨MvPolynomial.C nilW * quadF0 (0 : NilRing) 0, P.ker.mul_mem_left _ hf0_mem⟩ := by
          change (algebraMap (MvPolynomial (Fin 2) NilRing) B (MvPolynomial.C nilW)) • _ = _
          rw [algebraMap_smul, ← map_smul]; rfl
        rw [← hsm, hg0_zero]
      have := (Ideal.toCotangent_eq_zero P.ker _).mp
        (congr_arg Algebra.Extension.Cotangent.val hmk)
      simpa [hker_eq] using this
    have hwB_eq_zero : wB = 0 := by
      have hJ2 : J ^ 2 = Ideal.span {quadF0 (0 : NilRing) 0 ^ 2,
          quadF0 (0 : NilRing) 0 * quadF1 nilU nilV 0, quadF1 nilU nilV 0 ^ 2} := by
        rw [sq, show J = Ideal.span {quadF0 (0 : NilRing) 0, quadF1 nilU nilV 0} from rfl,
          Ideal.span_mul_span]
        congr 1; ext z
        simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩
          · exact Or.inl (sq _).symm
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl (mul_comm _ _))
          · exact Or.inr (Or.inr (sq _).symm)
        · rintro (rfl | rfl | rfl)
          · exact ⟨_, Or.inl rfl, _, Or.inl rfl, (sq _).symm⟩
          · exact ⟨_, Or.inl rfl, _, Or.inr rfl, rfl⟩
          · exact ⟨_, Or.inr rfl, _, Or.inr rfl, (sq _).symm⟩
      rw [hJ2, Ideal.mem_span_insert] at hsq
      rcases hsq with ⟨p, w, hw, hpw⟩
      rw [Ideal.mem_span_pair] at hw
      rcases hw with ⟨q, r, rfl⟩
      have heq : (MvPolynomial.C nilW - p * quadF0 (0 : NilRing) 0 - q * quadF1 nilU nilV 0) *
          quadF0 (0 : NilRing) 0 = (r * quadF1 nilU nilV 0) * quadF1 nilU nilV 0 := by
        linear_combination hpw
      have hr1 : (r * quadF1 nilU nilV 0) * quadF1 nilU nilV 0 ∈
          Ideal.span {quadF0 (0 : NilRing) 0} := by
        rw [← heq, Ideal.mem_span_singleton]; exact ⟨_, mul_comm _ _⟩
      rcases Ideal.mem_span_singleton.mp (quadF1_nzd_mod_f0 _ _ _ _ _ _ hr1) with ⟨k, hk⟩
      have hc0 := quadF0_nzd _ _ _ (show
        (MvPolynomial.C nilW - p * quadF0 (0 : NilRing) 0 - (q + k) * quadF1 nilU nilV 0) *
          quadF0 (0 : NilRing) 0 = 0 by linear_combination heq + hk * quadF1 nilU nilV 0)
      have hmemJ : MvPolynomial.C nilW ∈ J := by
        have : MvPolynomial.C nilW = p * quadF0 (0 : NilRing) 0 + (q + k) * quadF1 nilU nilV 0 := by
          linear_combination hc0
        rw [this]
        exact J.add_mem (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert _ _)))
          (J.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmemJ
    let e := quadQuotEquiv (0 : NilRing) 0 nilU nilV 0
    have hew : (e wB).k0 = nilW := by
      have h1 : e wB = algebraMap NilRing (QuadAlg (0 : NilRing) 0 nilU nilV 0) nilW :=
        e.commutes nilW
      rw [h1, quadAlg_algMap_eq]
    rw [hwB_eq_zero, map_zero, QuadAlg.zero_eq] at hew
    exact nil_w_ne_zero hew.symm
  exact ⟨NilRing, inferInstance, J, hLCI, fun h => hwB_nmem (h hwB_mem)⟩

private lemma counterexample_C :
    ∃ (A : Type) (_ : CommRing A) (J : Ideal (MvPolynomial (Fin 2) A)),
      IsFiniteFlatGlobalLCI A 2 J ∧
      ¬ (gabberRameroIdealB A 2 J ≤ omegaAnnIdeal A 2 J) := by
  let J := quadIdeal nilU 0 0 nilV 0
  let B := MvPolynomial (Fin 2) NilRing ⧸ J
  let P := quotExtension NilRing 2 J
  have hLCI := quad_isFiniteFlatGlobalLCI nilU 0 0 nilV 0
  have hker_eq : P.ker = J := by
    ext x; change Ideal.Quotient.mk J x = 0 ↔ x ∈ J; exact Ideal.Quotient.eq_zero_iff_mem
  have hf0_mem : quadF0 nilU 0 ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hf1_mem : quadF1 (0 : NilRing) nilV 0 ∈ P.ker := by
    rw [hker_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let g0 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF0 nilU 0, hf0_mem⟩
  let g1 : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨quadF1 (0 : NilRing) nilV 0, hf1_mem⟩
  let uB : B := Ideal.Quotient.mk J (MvPolynomial.C nilU)
  let vB : B := Ideal.Quotient.mk J (MvPolynomial.C nilV)
  let wB : B := Ideal.Quotient.mk J (MvPolynomial.C nilW)
  have h2B : (2 : B) = 0 := by
    have : (2 : B) = Ideal.Quotient.mk J (MvPolynomial.C (2 : NilRing)) := by simp only [map_ofNat]
    rw [this, nil_two_eq_zero, map_zero, map_zero]
  have hdg0 : coordPartial NilRing 2 J g0 = ![uB, 0] := by
    ext i
    change cotangentSpaceCoordFun NilRing 2 J (P.cotangentComplex g0) i = _
    rw [cotangentSpaceCoord_cotangentComplex_mk]
    fin_cases i
    · change Ideal.Quotient.mk J (MvPolynomial.pderiv 0 (quadF0 nilU 0)) = uB
      have hp : MvPolynomial.pderiv 0 (quadF0 nilU 0) =
          2 * MvPolynomial.X 0 + MvPolynomial.C nilU := by
        simp [quadF0, sq, Derivation.leibniz, two_mul]
      rw [hp, map_add, map_mul, map_ofNat, h2B, zero_mul, zero_add]
    · simp [quadF0]
  have hdg1 : coordPartial NilRing 2 J g1 = ![vB, 0] := by
    ext i
    change cotangentSpaceCoordFun NilRing 2 J (P.cotangentComplex g1) i = _
    rw [cotangentSpaceCoord_cotangentComplex_mk]
    fin_cases i
    · simp [quadF1, vB]
    · change Ideal.Quotient.mk J (MvPolynomial.pderiv 1 (quadF1 (0 : NilRing) nilV 0)) = 0
      have hp : MvPolynomial.pderiv 1 (quadF1 (0 : NilRing) nilV 0) = 2 * MvPolynomial.X 1 := by
        simp [quadF1, sq, Derivation.leibniz, two_mul]
      rw [hp, map_mul, map_ofNat, h2B, zero_mul]
  have hspan_cot : ∀ y : P.Cotangent, ∃ c0 c1 : B, y = c0 • g0 + c1 • g1 := by
    intro y
    rcases Algebra.Extension.Cotangent.mk_surjective y with ⟨⟨z, hz⟩, rfl⟩
    have hzJ : (z : MvPolynomial (Fin 2) NilRing) ∈
        Ideal.span {quadF0 nilU 0, quadF1 (0 : NilRing) nilV 0} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [Ideal.mem_span_pair] at hzJ
    rcases hzJ with ⟨p0, p1, hp⟩
    refine ⟨Ideal.Quotient.mk J p0, Ideal.Quotient.mk J p1, ?_⟩
    dsimp only [g0, g1]
    rw [quotExt_cotangent_smul_mk, quotExt_cotangent_smul_mk, quotExt_cotangent_mk_add]
    congr 1; exact Subtype.ext hp.symm
  have hwB_mem : wB ∈ gabberRameroIdealB NilRing 2 J := by
    rw [gabberRameroIdealB_eq_absLeftAnn]
    let σ : (Fin 2 → B) →ₗ[B] P.Cotangent :=
      { toFun := fun z => (z 0 * uB) • g0 + (z 0 * vB) • g1
        map_add' := fun z₁ z₂ => by simp [add_mul, add_smul]; abel
        map_smul' := fun c z => by simp [smul_add, mul_smul, mul_assoc] }
    have huu : uB * uB = wB := by simp [uB, wB, ← map_mul, nil_u_sq]
    have hvv : vB * vB = wB := by simp [vB, wB, ← map_mul, nil_v_sq]
    have huv : uB * vB = 0 := by simp [uB, vB, ← map_mul, nil_u_v]
    refine ⟨σ, ?_⟩
    apply LinearMap.ext
    intro y
    rcases hspan_cot y with ⟨c0, c1, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, hdg0, hdg1, σ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    rw [huu, hvv, huv, mul_comm vB uB, huv, zero_smul, zero_smul, add_zero, zero_add]
  have hwB_nmem : wB ∉ omegaAnnIdeal NilRing 2 J := by
    rw [omegaAnnIdeal_eq_absRightAnn]
    rintro ⟨τ, hτ⟩
    have h1 := congr_fun (LinearMap.congr_fun hτ ![0, 1]) 1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h1
    rcases hspan_cot (τ ![0, 1]) with ⟨c0, c1, hc⟩
    rw [hc, map_add, map_smul, map_smul, hdg0, hdg1] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, add_zero] at h1
    let e := quadQuotEquiv nilU 0 0 nilV 0
    have hew : (e wB).k0 = nilW := by
      have h2 : e wB = algebraMap NilRing (QuadAlg nilU 0 0 nilV 0) nilW := e.commutes nilW
      rw [h2, quadAlg_algMap_eq]
    rw [← h1, map_zero, QuadAlg.zero_eq] at hew
    exact nil_w_ne_zero hew.symm
  exact ⟨NilRing, inferInstance, J, hLCI, fun h => hwB_nmem (h hwB_mem)⟩

end QuadGCI

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_141086.main :=
  ⟨fun A _ n J h => universal_comparison A n J h,
   fun A _ n J h hr => universal_nzd_eq A n J h hr,
   counterexample_A,
   counterexample_B,
   counterexample_C⟩
