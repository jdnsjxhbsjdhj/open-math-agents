import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1

/-! Follow the coefficient maps from stable finite Selmer images to the primary Selmer group. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H2

open EllipticCurveRank Filter CategoryTheory ContinuousCohomology TopRep WeierstrassCurve
open scoped Classical Topology

noncomputable section
local instance (W : Affine ℚ) : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩

private abbrev idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
private abbrev ρ (W : Affine ℚ) := W.galoisRepresentation.ρ
private abbrev K (W : Affine ℚ) (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
private abbrev rep (W : Affine ℚ) (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ W σ P.1,
      (by change m • ρ W σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K W m →+ K W m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ W 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ W (σ * τ) P.1 = ρ W σ (ρ W τ P.1); simp))
private def incl (W : Affine ℚ) (m : ℕ) : res idG (rep W m) ⟶ W.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨(K W m).subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
        fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
private def mul2 (W : Affine ℚ) (k : ℕ) : res idG (rep W (2 ^ (k + 1))) ⟶ rep W 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K W (2 ^ (k + 1)) →+ K W 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ W σ) (2 ^ k) P.1).symm⟩

private abbrev down (W : Affine ℚ) (k : ℕ) :=
  (map idG (mul2 W k) 1).hom.toAddMonoidHom

private abbrev forgetTorsion (W : Affine ℚ) (k : ℕ) :=
  (map idG (incl W (2 ^ (k + 1))) 1).hom.toAddMonoidHom

private def sel (W : Affine ℚ) (k : ℕ) :=
  W.tateShafarevich.comap (forgetTorsion W k)

private def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨Ideal.primaryComponent.map I (V.ρ σ).toLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change V.ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change V.ρ (σ * τ) P.1 = V.ρ σ (V.ρ τ P.1); simp))

/-- The preimage of the Tate–Shafarevich subgroup in the first cohomology of the geometric
2-primary torsion. -/
private def selmerTwoInf (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (primaryTwoRep W)) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let K := Ideal.primaryComponent V.V (Ideal.span {(2 : ℤ)})
  let rep := primaryTwoRep W
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let inc : res idG rep ⟶ V :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨K.subtype, continuous_subtype_val⟩, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let φ : continuousCohomology 1 rep →+ continuousCohomology 1 V :=
    (map idG inc 1).hom.toAddMonoidHom
  W.tateShafarevich.comap φ


private abbrev primary (W : Affine ℚ) :=
  Ideal.primaryComponent W.galoisRepresentation.V (Ideal.span {(2 : ℤ)})

private lemma mem_primary_of_killed (W : Affine ℚ) (n : ℕ)
    (x : W.galoisRepresentation.V) (hx : (2 ^ n : ℕ) • x = 0) :
    x ∈ primary W := by
  apply (Ideal.primaryComponent_mem _ _ x).2
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  have ha : a.1 ∈ Ideal.span {(2 : ℤ) ^ n} := by
    rw [← Ideal.span_singleton_pow]
    exact a.2
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  change a.1 • x = 0
  rw [hb, mul_comm, mul_smul]
  have hz : (2 : ℤ) ^ n • x = 0 := by exact_mod_cast hx
  rw [hz, smul_zero]

private def toPrimary (W : Affine ℚ) (n : ℕ) : res idG (rep W (2 ^ n)) ⟶ primaryTwoRep W :=
  ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨P.1, mem_primary_of_killed W n P.1 P.2⟩,
    Subtype.ext rfl⟩ (fun _ _ ↦ Subtype.ext rfl) :
    K W (2 ^ n) →+ primary W).toIntLinearMap, continuous_of_discreteTopology⟩,
    fun _ ↦ by ext P; rfl⟩

private abbrev toPrimaryH1 (W : Affine ℚ) (n : ℕ) :=
  (map idG (toPrimary W n) 1).hom.toAddMonoidHom

set_option maxHeartbeats 400000 in
private lemma cohomology_map_nsmul {X Y : TopRep ℤ (Field.absoluteGaloisGroup ℚ)}
    (f g : res idG X ⟶ Y) (n : ℕ) (h : ∀ x : X, f.hom x = n • g.hom x) :
    map idG f 1 = n • map idG g 1 := by
  apply (cancel_epi (π X 1)).mp
  rw [Preadditive.comp_nsmul, π_map, π_map, ← Preadditive.nsmul_comp]
  congr 1
  apply (cancel_mono ((homogeneousCochains Y).iCycles 1)).mp
  rw [Preadditive.nsmul_comp, HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i]
  ext : 1
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  ext a b
  exact h (((homogeneousCochains X).iCycles 1 z).1 a b)

def primaryIncl (W : Affine ℚ) : res idG (primaryTwoRep W) ⟶ W.galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep ℤ _)
    ⟨⟨(primary W).subtype, continuous_subtype_val⟩,
      fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma map_id_comp {X Y Z : TopRep ℤ (Field.absoluteGaloisGroup ℚ)}
    (f : res idG X ⟶ Y) (g : res idG Y ⟶ Z) :
    map idG (f ≫ g) 1 = map idG f 1 ≫ map idG g 1 := by
  exact map_comp idG idG f g 1

private lemma map_id_comp_apply {X Y Z : TopRep ℤ (Field.absoluteGaloisGroup ℚ)}
    (f : res idG X ⟶ Y) (g : res idG Y ⟶ Z) (j : res idG X ⟶ Z)
    (hj : (f ≫ g) = j) (y : continuousCohomology 1 X) :
    map idG (X := Y) g 1 (map idG (X := X) f 1 y) = map idG (X := X) j 1 y := by
  subst j
  exact ConcreteCategory.congr_hom (map_id_comp (X := X) (Y := Y) (Z := Z) f g).symm y

private lemma primary_nsmul (W : Affine ℚ) (k : ℕ)
    (y : continuousCohomology 1 (rep W (2 ^ (k + 1)))) :
    toPrimaryH1 W 1 (down W k y) = (2 ^ k : ℕ) • toPrimaryH1 W (k + 1) y := by
  have h := cohomology_map_nsmul (mul2 W k ≫ toPrimary W 1) (toPrimary W (k + 1))
    (2 ^ k) (fun x ↦ Subtype.ext rfl)
  have hc := map_id_comp (X := rep W (2 ^ (k + 1))) (Y := rep W 2)
    (Z := primaryTwoRep W) (mul2 W k) (toPrimary W 1)
  exact ConcreteCategory.congr_hom (hc.symm.trans h) y

private lemma primary_killed (W : Affine ℚ) (x : continuousCohomology 1 (rep W 2)) :
    (2 : ℕ) • toPrimaryH1 W 1 x = 0 := by
  have h := cohomology_map_nsmul (0 : res idG (rep W 2) ⟶ primaryTwoRep W)
    (toPrimary W 1) 2 (fun z ↦ Subtype.ext (show 0 = (2 : ℕ) • z.1 from z.2.symm))
  have h0 := cohomology_map_nsmul (0 : res idG (rep W 2) ⟶ primaryTwoRep W)
    (toPrimary W 1) 0 (fun _ ↦ by rw [zero_nsmul]; rfl)
  rw [zero_nsmul] at h0
  rw [h0] at h
  exact (ConcreteCategory.congr_hom h x).symm

set_option maxHeartbeats 1000000 in
theorem compatible : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H2 := by
  intro E d _ x k
  let W := E.quadraticTwist d
  have hx : x.1 ∈ (sel W k).map (down W k) :=
    (iInf_le (fun i ↦ (sel W i).map (down W i)) k) x.2
  obtain ⟨y, hy, hxy⟩ := hx
  have himage : toPrimaryH1 W (k + 1) y ∈ selmerTwoInf W := by
    change map idG (primaryIncl W) 1 (map idG (toPrimary W (k + 1)) 1 y) ∈ W.tateShafarevich
    have he : (toPrimary W (k + 1) ≫ primaryIncl W) = incl W (2 ^ (k + 1)) := by
      ext z
      rfl
    have hApply := map_id_comp_apply (X := rep W (2 ^ (k + 1))) (Y := primaryTwoRep W)
      (Z := W.galoisRepresentation) (toPrimary W (k + 1)) (primaryIncl W)
      (incl W (2 ^ (k + 1))) he y
    rw [hApply]
    exact hy
  let v : selmerTwoInf W := ⟨_, himage⟩
  have hv : ((2 ^ k : ℕ) • v).1 = toPrimaryH1 W 1 x.1 := by
    rw [← hxy, primary_nsmul]
    rfl
  refine ⟨⟨(2 ^ k : ℕ) • v, ⟨⟨v, rfl⟩, ?_⟩⟩, hv⟩
  apply Subtype.ext
  change (2 : ℕ) • ((2 ^ k : ℕ) • v).1 = 0
  rw [hv, primary_killed]

end
end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H2.compatible
