import OMAStatements.S_mo_439079

-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

namespace OMA.P_mo_439079

open S_mo_439079

universe u

private theorem discrete_of_finite_over_field {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) (hf : IsFinite f) : DiscreteTopology X := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  let φ : K →+* Γ(X, ⊤) := f.appTop.hom.comp e.inv.hom
  have hφ : φ.Finite :=
    f.finite_appTop.comp (RingHom.Finite.of_surjective _ e.symm.commRingCatIsoToRingEquiv.surjective)
  let : Algebra K Γ(X, ⊤) := φ.toAlgebra
  have : Module.Finite K Γ(X, ⊤) := hφ
  have : IsArtinianRing Γ(X, ⊤) := isArtinian_of_tower K inferInstance
  have : DiscreteTopology (Spec Γ(X, ⊤)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(X, ⊤)))
  exact X.isoSpec.hom.homeomorph.symm.discreteTopology

private theorem radicial_of_finite_connected {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] [GeometricallyConnected f] : UniversallyInjective f := by
  rw [universallyInjective_eq]
  intro Z Y fst g snd square
  have hsnd : IsFinite snd := MorphismProperty.of_isPullback square.flip ‹IsFinite f›
  have : GeometricallyConnected snd :=
    MorphismProperty.of_isPullback square.flip ‹GeometricallyConnected f›
  intro a b hab
  let y := snd a
  have ha : a ∈ Set.range (snd.fiberι y) := by rw [snd.range_fiberι]; rfl
  have hb : b ∈ Set.range (snd.fiberι y) := by rw [snd.range_fiberι]; exact hab.symm
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  have hfiber : IsFinite (snd.fiberToSpecResidueField y) :=
    MorphismProperty.of_isPullback (P := @IsFinite)
      (IsPullback.of_hasPullback snd (Y.fromSpecResidueField y)) hsnd
  have : DiscreteTopology (snd.fiber y) :=
    discrete_of_finite_over_field (snd.fiberToSpecResidueField y) hfiber
  have : Subsingleton (snd.fiber y) := subsingleton_of_preconnected_totallyDisconnected
  exact ha.symm.trans ((congrArg (snd.fiberι y) (Subsingleton.elim a' b')).trans hb)

private theorem point_pow_mul {S : Scheme.{u}} {T : Over S} (H : CommGrp (Over S))
    (x : T ⟶ H.X) (m : ℕ) : x ≫ multiplication H m = x ^ m := by
  simp [multiplication, MonObj.comp_pow]

private theorem point_one_left {S : Scheme.{u}} (T : Over S) (H : CommGrp (Over S)) :
    (1 : T ⟶ H.X).left = T.hom ≫ (unitOver H).left := by
  have h : (Over.mkIdTerminal.from T) ≫ unitOver H = (1 : T ⟶ H.X) :=
    MonObj.comp_one _
  simpa using (congrArg (fun z : T ⟶ H.X => z.left) h).symm

private theorem pow_prime_power_eq_one {A : Type*} [Monoid A] {p : ℕ}
    (h : ∀ a : A, a ^ p = 1 → a = 1) (n : ℕ) (a : A) (ha : a ^ (p ^ n) = 1) : a = 1 := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    apply ih
    apply h
    rw [← pow_mul, ← pow_succ]
    exact ha

private theorem points_trivial {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S)
    (T : Over S) (hT : Subsingleton (T ⟶ (G.levels.obj 1).X))
    (n : ℕ) (x : T ⟶ (G.levels.obj n).X) : x = 1 := by
  have hx : x ^ (p ^ n) = 1 := by
    rw [← point_pow_mul, G.killed n, MonObj.comp_one]
  by_cases hn : 1 ≤ n
  · apply pow_prime_power_eq_one (p := p) _ n x hx
    intro z hz
    have hz' : z ≫ multiplication (G.levels.obj n) p = 1 :=
      (point_pow_mul _ _ _).trans hz
    have hz'' : z.left ≫ (multiplication (G.levels.obj n) (p ^ 1)).left =
        T.hom ≫ (unitOver (G.levels.obj n)).left := by
      rw [pow_one, ← point_one_left]
      exact congrArg (fun a : T ⟶ (G.levels.obj n).X => a.left) hz'
    let square := G.kernel hn
    let z₁ : T ⟶ (G.levels.obj 1).X :=
      Over.homMk (square.lift z.left T.hom hz'') (square.lift_snd _ _ _)
    let i : (G.levels.obj 1).X ⟶ (G.levels.obj n).X :=
      (CommGrp.forget (Over S)).map (G.levels.map (homOfLE hn))
    have hzi : z₁ ≫ i = z := by
      apply Over.OverMorphism.ext
      exact square.lift_fst _ _ _
    have : IsMonHom i := (G.levels.map (homOfLE hn)).hom.hom.isMonHom_hom
    rw [← hzi, hT.elim z₁ 1, MonObj.one_comp]
  · have hn' : n = 0 := by omega
    simpa [hn'] using hx

private theorem radicial_levels {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S)
    (h : UniversallyInjective (G.levels.obj 1).X.hom) (n : ℕ) :
    UniversallyInjective (G.levels.obj n).X.hom := by
  apply ((tfae_universallyInjective _).out 0 1).mpr
  intro K _ a b hab
  let T : Over S := Over.mk (a ≫ (G.levels.obj n).X.hom)
  have hT : Subsingleton (T ⟶ (G.levels.obj 1).X) := by
    constructor
    intro c d
    apply Over.OverMorphism.ext
    have hpoints : ∀ (L : Type u) [Field L], Function.Injective
        (fun z : Spec (.of L) ⟶ (G.levels.obj 1).X.left =>
          z ≫ (G.levels.obj 1).X.hom) :=
      ((tfae_universallyInjective (G.levels.obj 1).X.hom).out 0 1).mp h
    exact hpoints K ((Over.w c).trans (Over.w d).symm)
  let a' : T ⟶ (G.levels.obj n).X := Over.homMk a rfl
  let b' : T ⟶ (G.levels.obj n).X := Over.homMk b hab.symm
  exact congrArg (fun z : T ⟶ (G.levels.obj n).X => z.left)
    ((points_trivial G T hT n a').trans (points_trivial G T hT n b').symm)

private theorem connected_of_radicial {S : Scheme.{u}} (H : CommGrp (Over S))
    (h : UniversallyInjective H.X.hom) : GeometricallyConnected H.X.hom := by
  constructor
  intro K _ y Z fst snd square
  have : UniversallyInjective snd := MorphismProperty.of_isPullback square h
  have : Subsingleton Z := snd.injective.subsingleton
  have he : (y ≫ (unitOver H).left) ≫ H.X.hom = 𝟙 _ ≫ y := by
    rw [Category.assoc, Over.w (unitOver H)]
    simp
  let z := square.lift (y ≫ (unitOver H).left) (𝟙 _) he
  apply connectedSpace_iff_univ.mpr
  exact ⟨⟨z (IsLocalRing.closedPoint K), Set.mem_univ _⟩,
    Set.subsingleton_univ.isPreconnected⟩

end OMA.P_mo_439079

open OMA.P_mo_439079 in
theorem OMA.solution : type_of% @OMA.S_mo_439079.main := by
  intro p hp S G
  constructor
  · intro h
    have := G.finite 1
    have := h 1
    exact radicial_of_finite_connected _
  · intro h n
    exact connected_of_radicial _ (radicial_levels G h n)
