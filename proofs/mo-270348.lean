import OMAStatements.S_mo_270348

-- Credit: @pankajarm

namespace OMA.P_mo_270348

open CategoryTheory HomologicalComplex Polynomial OMA.S_mo_270348

noncomputable section

private theorem moduleRegular {K : Type} [Field K] {M N : ModuleCat.{0} K}
    (f : M ⟶ N) : ∃ g : N ⟶ M, f ≫ g ≫ f = f := by
  let F := f.hom
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨r, hr⟩ := F.range.subtype.exists_leftInverse_of_injective F.range.ker_subtype
  refine ⟨ModuleCat.ofHom (s.comp r), ?_⟩
  apply ModuleCat.hom_ext
  ext x
  change F (s (r (F x))) = F x
  have hrx : r (F x) = F.rangeRestrict x :=
    DFunLike.congr_fun hr (F.rangeRestrict x)
  rw [hrx]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (F.rangeRestrict x))

/-- Over a field, the identity of a complex is homotopic to a map that kills boundaries
and has image in cycles. -/
private theorem complexProjection {K : Type} [Field K] (C : CochainComplex (ModuleCat.{0} K) ℤ) :
    ∃ u : C ⟶ C, Nonempty (Homotopy (𝟙 C) u) ∧
      (∀ i j, u.f i ≫ C.d i j = 0) ∧ (∀ i j, C.d i j ≫ u.f j = 0) := by
  choose g hg using fun i : ℤ => moduleRegular (C.d i (i + 1))
  let h (i j : ℤ) : C.X i ⟶ C.X j :=
    if e : j + 1 = i then eqToHom (congrArg C.X e.symm) ≫ g j else 0
  have next (i : ℤ) : (ComplexShape.up ℤ).next i = i + 1 := (ComplexShape.up ℤ).next_eq' rfl
  have hnext (i : ℤ) : dNext i h = C.d i (i + 1) ≫ g i := by
    unfold dNext
    change C.d i ((ComplexShape.up ℤ).next i) ≫ h ((ComplexShape.up ℤ).next i) i = _
    rw [next]
    simp [h]
  have hprev (i : ℤ) : prevD (i + 1) h = g i ≫ C.d i (i + 1) := by
    rw [prevD_eq h (ComplexShape.up_mk i (i + 1) rfl)]
    simp [h]
  let a (i : ℤ) := 𝟙 (C.X i) - dNext i h - prevD i h
  have ha₁ (i j : ℤ) : a i ≫ C.d i j = 0 := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · have e : j = i + 1 := hij.symm
      subst j
      have hz : prevD i h ≫ C.d i (i + 1) = 0 := by
        change (h i ((ComplexShape.up ℤ).prev i) ≫ C.d _ i) ≫ C.d i (i + 1) = 0
        rw [Category.assoc, HomologicalComplex.d_comp_d, Limits.comp_zero]
      simp only [a, hnext, Preadditive.sub_comp, Category.id_comp, Category.assoc, hg, hz, sub_self]
    · rw [C.shape _ _ hij, Limits.comp_zero]
  have ha₂ (i j : ℤ) : C.d i j ≫ a j = 0 := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · have e : j = i + 1 := hij.symm
      subst j
      have hz : C.d i (i + 1) ≫ dNext (i + 1) h = 0 := by
        rw [hnext, ← Category.assoc, HomologicalComplex.d_comp_d, Limits.zero_comp]
      simp only [a, Preadditive.comp_sub, Category.comp_id, hz, sub_zero, hprev, hg, sub_self]
    · rw [C.shape _ _ hij, Limits.zero_comp]
  let u : C ⟶ C := ⟨a, fun i j _ => (ha₁ i j).trans (ha₂ i j).symm⟩
  refine ⟨u, ⟨{ hom := h, zero := ?_, comm := ?_ }⟩, ha₁, ha₂⟩
  · intro i j hij
    exact dif_neg hij
  · intro i
    change 𝟙 (C.X i) = _ + _ + a i
    dsimp [a]
    abel

private theorem homotopyRegular (K : Type) [Field K] {X Y : ModuleHomotopy K}
    (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  let Q := HomotopyCategory.quotient (ModuleCat.{0} K) (ComplexShape.up ℤ)
  obtain ⟨C, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨D, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  obtain ⟨F, rfl⟩ := Q.map_surjective f
  obtain ⟨u, ⟨hu⟩, hu₁, hu₂⟩ := complexProjection C
  obtain ⟨v, ⟨hv⟩, hv₁, hv₂⟩ := complexProjection D
  -- Sandwich the degreewise inverse between maps that kill the differentials.
  let F' := u ≫ F ≫ v
  choose G hG using fun i : ℤ => moduleRegular (F'.f i)
  let G' : D ⟶ C := ⟨fun i => v.f i ≫ G i ≫ u.f i, by
    intro i j _
    calc
      (v.f i ≫ G i ≫ u.f i) ≫ C.d i j = 0 := by simp [Category.assoc, hu₁]
      _ = D.d i j ≫ v.f j ≫ G j ≫ u.f j := by
        rw [← Category.assoc (D.d i j) (v.f j), hv₂, Limits.zero_comp]⟩
  have hG' : u ≫ F ≫ G' ≫ F ≫ v = F' := by
    ext i : 1
    simpa only [F', G', comp_f, Category.assoc] using hG i
  have huQ : Q.map u = 𝟙 _ := (HomotopyCategory.eq_of_homotopy _ _ hu).symm.trans (Q.map_id _)
  have hvQ : Q.map v = 𝟙 _ := (HomotopyCategory.eq_of_homotopy _ _ hv).symm.trans (Q.map_id _)
  exact ⟨Q.map G', by
    simpa [F', Functor.map_comp, huQ, hvQ] using congrArg Q.map hG'⟩

private theorem perfRegular {R K : Type} [CommRing R] [Field K]
    (e : Perf R ≌ Perf K) {X Y : Perf R} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  let incl := (perfect K).ι
  obtain ⟨g, hg⟩ := homotopyRegular K (incl.map (e.functor.map f))
  let G := e.functor.preimage (incl.preimage g)
  refine ⟨G, e.functor.map_injective (incl.map_injective ?_)⟩
  simpa only [G, Functor.map_comp, Functor.map_preimage] using hg

private theorem ringRegular {R K : Type} [CommRing R] [Field K] (e : Perf R ≌ Perf K) (x : R) :
    ∃ y : R, x * y * x = x := by
  let M := ModuleCat.of R R
  let S := HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0
  let Q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  let P : Perf R := ⟨Q.obj (S.obj M), fun _ _ _ _ h => h⟩
  let m : M ⟶ M := ModuleCat.ofHom (LinearMap.mulLeft R x)
  let f : P ⟶ P := ObjectProperty.homMk (Q.map (S.map m))
  obtain ⟨g, hg⟩ := perfRegular e f
  have hg' : Q.map (S.map m) ≫ g.hom ≫ Q.map (S.map m) = Q.map (S.map m) :=
    congrArg (fun t : P ⟶ P => t.hom) hg
  obtain ⟨G, hG⟩ := Q.map_surjective (show Q.obj (S.obj M) ⟶ Q.obj (S.obj M) from g.hom)
  have hmap : Q.map (S.map m ≫ G ≫ S.map m) = Q.map (S.map m) := by
    simpa only [Functor.map_comp, hG] using hg'
  have H := HomotopyCategory.homotopyOfEq _ _ hmap
  have h0 := H.comm (0 : ℤ)
  have h0' : (S.map m).f 0 ≫ G.f 0 ≫ (S.map m).f 0 = (S.map m).f 0 := by
    simpa [S, dNext, prevD] using h0
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) M
  let b : M ⟶ M := i.inv ≫ G.f 0 ≫ i.hom
  have hb : m ≫ b ≫ m = m := by
    have h := congrArg (fun z => i.inv ≫ z ≫ i.hom) h0'
    simpa only [b, i, S, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] using h
  refine ⟨b.hom 1, ?_⟩
  have hb1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hb) (1 : R)
  have hbx : b.hom x = x * b.hom 1 := by simpa using b.hom.map_smul x (1 : R)
  change x * b.hom (x * 1) = x * 1 at hb1
  simpa [hbx, mul_assoc, mul_left_comm, mul_comm] using hb1

private abbrev Base := RatFunc (ZMod 2)

private noncomputable def poly : Polynomial Base := Polynomial.X ^ 2 - C RatFunc.X

private theorem poly_irred : Irreducible poly := by
  unfold poly
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hne : b ≠ 0 := by
    intro h
    exact RatFunc.X_ne_zero (by simpa [h] using hb.symm)
  have hd := congrArg RatFunc.intDegree hb
  rw [pow_two, RatFunc.intDegree_mul hne hne, RatFunc.intDegree_X] at hd
  omega

private local instance : Fact (Irreducible poly) := ⟨poly_irred⟩
private abbrev Extension := AdjoinRoot poly

private theorem root_sq : (AdjoinRoot.root poly : Extension) ^ 2 = algebraMap Base Extension RatFunc.X := by
  exact root_X_pow_sub_C_pow 2 RatFunc.X

private theorem hasDerivation : ∃ D : Derivation Base Extension Extension,
    D (AdjoinRoot.root poly) = 1 := by
  let z : DualNumber Extension :=
    TrivSqZeroExt.inl (AdjoinRoot.root poly) + TrivSqZeroExt.inr 1
  have ht : (2 : Extension) = 0 := by
    have h : (2 : Base) = 0 := CharP.cast_eq_zero Base 2
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap Base Extension) h
  have hf (r : Base) : ((algebraMap Base (DualNumber Extension)) r).fst =
      algebraMap Base Extension r := rfl
  have hs (r : Base) : ((algebraMap Base (DualNumber Extension)) r).snd = 0 := rfl
  have hz : poly.eval₂ (Algebra.ofId Base (DualNumber Extension)) z = 0 := by
    simp only [poly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    ext
    · simpa [z, pow_two, hf] using root_sq
    · simp [z, pow_two, Algebra.smul_def, mul_comm, ← two_mul, ht, hs]
  let ψ := AdjoinRoot.liftAlgHom poly (Algebra.ofId Base (DualNumber Extension)) z hz
  have hψ (x : Extension) : (ψ x).fst = x := by
    have he : (TrivSqZeroExt.fstHom Base Extension Extension).comp ψ = AlgHom.id Base Extension := by
      apply AdjoinRoot.algHom_ext
      simp [ψ, z]
    exact DFunLike.congr_fun he x
  let δ : Extension →ₗ[Base] Extension :=
    { toFun := fun x => (ψ x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [map_mul, ψ.commutes]
        simp [hf, hs] }
  let D := Derivation.mk' δ (by
    intro x y
    change (ψ (x * y)).snd = x • (ψ y).snd + y • (ψ x).snd
    simp [hψ, mul_comm])
  exact ⟨D, by change (ψ _).snd = 1; simp [ψ, z]⟩

private theorem tangentMapsToPolynomial (f : Extension) (hf : f ≠ 0) :
    ∃ (φ : TangentOn Base Extension f →+* Polynomial Extension)
      (x : TangentOn Base Extension f), φ x = Polynomial.X := by
  obtain ⟨D, hD⟩ := hasDerivation
  let l := (KaehlerDifferential.linearMapEquivDerivation Base Extension).symm D
  have hl : l (KaehlerDifferential.D Base Extension (AdjoinRoot.root poly)) = 1 := by
    simpa [l] using hD
  let L := (LinearMap.id.smulRight (X : Polynomial Extension)).comp l
  let φ₀ : TangentRing Base Extension →ₐ[Extension] Polynomial Extension :=
    SymmetricAlgebra.lift L
  have hu : IsUnit (φ₀ (algebraMap Extension (TangentRing Base Extension) f)) := by
    rw [φ₀.commutes]
    exact (isUnit_iff_ne_zero.mpr hf).map (algebraMap Extension (Polynomial Extension))
  let φ : TangentOn Base Extension f →+* Polynomial Extension :=
    IsLocalization.Away.lift (g := φ₀.toRingHom) _ hu
  refine ⟨φ, algebraMap _ _ (SymmetricAlgebra.ι Extension _
    (KaehlerDifferential.D Base Extension (AdjoinRoot.root poly))), ?_⟩
  rw [IsLocalization.Away.lift_eq]
  change φ₀ _ = _
  rw [SymmetricAlgebra.lift_ι_apply]
  simp [L, hl]


end

end OMA.P_mo_270348

open OMA.S_mo_270348 OMA.P_mo_270348

/-- The counterexample is the spectrum of a field. Its only open neighborhood is the
whole space, so allowing arbitrary open neighborhoods yields the same counterexample. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270348.main) := by
  intro H
  let : Fact (Irreducible OMA.P_mo_270348.poly) := ⟨poly_irred⟩
  let : Module.Finite Base Extension :=
    (Polynomial.monic_X_pow_sub_C RatFunc.X (by decide : 2 ≠ 0)).finite_adjoinRoot
  let p : PrimeSpectrum Extension := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨f, hf, e, _⟩ := H Base Extension 0 (ringKrullDim_eq_zero_of_field Extension) p
  have hf' : f ≠ 0 := fun h => hf (h ▸ p.asIdeal.zero_mem)
  let a := IsLocalization.atUnit Extension (Localization.Away f) f (isUnit_iff_ne_zero.mpr hf')
  let b := (MvPolynomial.isEmptyAlgEquiv (Localization.Away f) (Fin 0)).toRingEquiv.trans
    a.symm.toRingEquiv
  let : Field (MvPolynomial (Fin 0) (Localization.Away f)) := (b.toMulEquiv.isField (Field.toIsField Extension)).toField
  obtain ⟨φ, x, hx⟩ := tangentMapsToPolynomial f hf'
  obtain ⟨y, hy⟩ := ringRegular e x
  have h := congrArg φ hy
  simp only [map_mul, hx] at h
  have h' : Polynomial.X * φ y = 1 := mul_right_cancel₀ Polynomial.X_ne_zero (h.trans (one_mul _).symm)
  have h'' := congrArg (Polynomial.eval (0 : Extension)) h'
  simp at h''
