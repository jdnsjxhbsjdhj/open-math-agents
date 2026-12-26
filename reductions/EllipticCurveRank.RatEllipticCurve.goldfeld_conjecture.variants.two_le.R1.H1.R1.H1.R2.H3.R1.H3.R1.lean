import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The two low-corank cases of Smith's theorem exhaust the density of signed twists.
Count positive squarefree twists of corank at least two in the complement. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H3_R1

open EllipticCurveRank Finset Filter WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
open scoped Topology Classical

private noncomputable def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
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
private noncomputable def selmerTwoInf (W : Affine ℚ) :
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

/-- At every positive depth, the Selmer group contains the indicated number of cyclic factors. -/
private def hasCorankAtLeast (r : ℕ) (W : Affine ℚ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ f : (Fin r → ZMod (2 ^ k)) →+ selmerTwoInf W, Function.Injective f

private theorem one_of_two {W : Affine ℚ} (h : hasCorankAtLeast 2 W) :
    hasCorankAtLeast 1 W := by
  intro k hk
  obtain ⟨f, hf⟩ := h k hk
  let i : (Fin 1 → ZMod (2 ^ k)) →+ (Fin 2 → ZMod (2 ^ k)) :=
    { toFun := fun x _ ↦ x 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨f.comp i, fun x y hxy ↦ ?_⟩
  have hi : i x = i y := hf hxy
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact congrFun hi 0

private def corankZero (E : RatEllipticCurve) (H : ℕ) : Set ℤ :=
  {d ∈ RatEllipticCurve.twistIndexLE H | ¬ hasCorankAtLeast 1 (E.quadraticTwist d)}

private def corankOne (E : RatEllipticCurve) (H : ℕ) : Set ℤ :=
  {d ∈ RatEllipticCurve.twistIndexLE H | hasCorankAtLeast 1 (E.quadraticTwist d) ∧
    ¬ hasCorankAtLeast 2 (E.quadraticTwist d)}

private theorem count_bound (E : RatEllipticCurve) (H : ℕ) :
    (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
      hasCorankAtLeast 2 (E.quadraticTwist (a : ℤ)))).card) +
      (corankZero E H).ncard + (corankOne E H).ncard ≤ 2 * H := by
  let S := (Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
    hasCorankAtLeast 2 (E.quadraticTwist (a : ℤ)))
  let B : Set ℤ := (fun a : ℕ ↦ (a : ℤ)) '' (↑S : Set ℕ)
  let Z := corankZero E H
  let O := corankOne E H
  have hB : B ⊆ RatEllipticCurve.twistIndexLE H := by
    rintro _ ⟨a, ha, rfl⟩
    have hI := mem_Icc.mp (mem_filter.mp (show a ∈ S from ha)).1
    have hp : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (show 0 < a by omega)
    exact ⟨ne_of_gt hp, by rw [abs_of_pos hp]; exact_mod_cast hI.2⟩
  have hZ : Z ⊆ RatEllipticCurve.twistIndexLE H := fun _ hd ↦ hd.1
  have hO : O ⊆ RatEllipticCurve.twistIndexLE H := fun _ hd ↦ hd.1
  have hBZ : Disjoint B Z := Set.disjoint_left.mpr (by
    rintro _ ⟨a, ha, rfl⟩ hz
    exact hz.2 (one_of_two (mem_filter.mp (show a ∈ S from ha)).2.2))
  have hBO : Disjoint B O := Set.disjoint_left.mpr (by
    rintro _ ⟨a, ha, rfl⟩ ho
    exact ho.2.2 (mem_filter.mp (show a ∈ S from ha)).2.2)
  have hZO : Disjoint Z O := Set.disjoint_left.mpr fun _ hz ho ↦ hz.2 ho.2.1
  have hBZO : Disjoint (B ∪ Z) O := by exact Set.disjoint_union_left.mpr ⟨hBO, hZO⟩
  have hfin : (RatEllipticCurve.twistIndexLE H).Finite :=
    (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).subset fun _ hd ↦ abs_le.mp hd.2
  have hcard := Set.ncard_le_ncard (Set.union_subset (Set.union_subset hB hZ) hO) hfin
  rw [Set.ncard_union_eq hBZO ((hfin.subset hB).union (hfin.subset hZ)) (hfin.subset hO),
    Set.ncard_union_eq hBZ (hfin.subset hB) (hfin.subset hZ),
    RatEllipticCurve.ncard_twistIndexLE] at hcard
  have hBc : B.ncard = S.card := by
    calc
      B.ncard = (↑S : Set ℕ).ncard :=
        Set.ncard_image_of_injective _ Int.ofNat_injective
      _ = S.card := Set.ncard_coe_finset S
  rw [hBc] at hcard
  exact hcard

/-- The corank zero case of Smith's Theorem 1.1, arXiv 2503.17619. -/
def H1 : Prop := ∀ E : RatEllipticCurve,
  Tendsto (fun H : ℕ ↦ ((corankZero E H).ncard : ℝ) / (RatEllipticCurve.twistIndexLE H).ncard)
    atTop (𝓝 (1 / 2))

/-- The corank one case of Smith's Theorem 1.1, arXiv 2503.17619. -/
def H2 : Prop := ∀ E : RatEllipticCurve,
  Tendsto (fun H : ℕ ↦ ((corankOne E H).ncard : ℝ) / (RatEllipticCurve.twistIndexLE H).ncard)
    atTop (𝓝 (1 / 2))

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1.H3 := by
  intro hz ho E
  have upper : Tendsto
      (fun H : ℕ ↦ 2 * (1 - ((corankZero E H).ncard : ℝ) / (RatEllipticCurve.twistIndexLE H).ncard -
        ((corankOne E H).ncard : ℝ) / (RatEllipticCurve.twistIndexLE H).ncard))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hz E) |>.sub (ho E))
    convert h using 1
    norm_num
  change Tendsto (fun H : ℕ ↦
    (((Icc 1 H).filter (fun a : ℕ ↦ Squarefree a ∧
      hasCorankAtLeast 2 (E.quadraticTwist (a : ℤ)))).card : ℝ) / H) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun H ↦ by positivity) ?_ upper
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hcount := count_bound E H
  rw [RatEllipticCurve.ncard_twistIndexLE]
  push_cast
  apply (div_le_iff₀ hpos).mpr
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at hcast
  have heq : 2 * (1 - ((corankZero E H).ncard : ℝ) / (2 * (H : ℝ)) -
      ((corankOne E H).ncard : ℝ) / (2 * (H : ℝ))) * (H : ℝ) =
      2 * (H : ℝ) - ((corankZero E H).ncard : ℝ) - ((corankOne E H).ncard : ℝ) := by
    field_simp [ne_of_gt hpos]
  rw [heq]
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H3_R1
