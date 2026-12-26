import OMAReductions.R_mo_99144_R1
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Reduction of MO 99144 (R1.H2): compactification to proper threefolds and locally product cases

We reduce the open non-homogeneous step `OMA.R_mo_99144_R1.H2` of Gromov's uniform rationality
question for smooth rational complex threefolds into four independent components:

- `H1`: open subscheme inheritance of uniform rationality (if `X` embeds openly over `Spec ℂ` into
  a smooth complex scheme `Y` that is uniformly rational at all closed points, then `X` is
  uniformly rational at all closed points);
- `H2`: Zariski-local `(1 + 2)`-product stability for proper smooth integral complex threefolds
  (covering products `ℙ¹ × S` and Zariski-locally trivial `ℙ¹`-bundles over smooth rational
  surfaces `S`);
- `H3`: smooth compactification (Nagata compactification + Hironaka resolution of singularities:
  every smooth, integral, separated, quasi-compact rational complex threefold embeds as a dense
  open subscheme over `Spec ℂ` of a proper, smooth, integral complex threefold);
- `H4`: the open remainder of Gromov's question restricted to proper, smooth, integral rational
  complex threefolds that are neither homogeneous under `Aut_ℂ` nor Zariski-locally `(1 + 2)`-products.

In `main`, compactifying `X ↪ Y` via `H3` yields a proper smooth integral rational threefold `Y`;
if `Y` is homogeneous we close it directly by Gromov's homogeneity argument (recovering all
non-homogeneous open subschemes of homogeneous rational threefolds such as `ℙ³ \ Z`), otherwise
we split into `H2` and `H4`, and transfer uniform rationality back along `X ↪ Y` via `H1`.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OMA.R_mo_99144_R1_H2_R1

private lemma denseRange_comp_of_denseRange
    {U X Y : Scheme.{0}} (i : U ⟶ X) (ι : X ⟶ Y)
    (hi : DenseRange i) (hι : DenseRange ι) :
    DenseRange (i ≫ ι) := by
  have hcomp : ((i ≫ ι : U ⟶ Y) : U → Y) = (ι : X → Y) ∘ (i : U → X) := by
    ext u
    exact Scheme.Hom.comp_apply i ι u
  rw [hcomp]
  exact hι.comp hi ι.continuous

private lemma uniform_rational_of_transitive_aut
    (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of ℂ))
    (hInt : IsIntegral Y) (hSmooth : Smooth g)
    (hAut : ∀ y₁ ∈ closedPoints Y, ∀ y₂ ∈ closedPoints Y,
      ∃ φ : Y ≅ Y, φ.hom ≫ g = g ∧ φ.hom y₁ = y₂)
    (hRat : ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ))),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ g = j ≫ (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))) :
    ∀ y ∈ closedPoints Y,
      ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ))),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
        i ≫ g = j ≫ (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
  intro y hy
  obtain ⟨U, i, j, hi, hj, hdi, _hdj, hcomm⟩ := hRat
  have : IsIntegral Y := hInt
  have : Smooth g := hSmooth
  have : IsOpenImmersion i := hi
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have hne : (Set.range i).Nonempty := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl := hdi.closure_eq
    rw [h, closure_empty] at hcl
    have hy₀ : y₀ ∈ (∅ : Set Y) := hcl ▸ Set.mem_univ y₀
    exact hy₀
  obtain ⟨y₁, hy₁_range, hy₁_cp⟩ :=
    nonempty_inter_closedPoints hne hi.base_open.isOpen_range.isLocallyClosed
  obtain ⟨φ, hφg, hφy⟩ := hAut y₁ hy₁_cp y hy
  refine ⟨U, i ≫ φ.hom, j, inferInstance, hj, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hy₁_range
    refine ⟨u, ?_⟩
    rw [Scheme.Hom.comp_apply, hu, hφy]
  · rw [Category.assoc, hφg, hcomm]

/-- Open subscheme inheritance of uniform rationality: if `X` embeds as an open subscheme over
`Spec ℂ` into a smooth complex scheme `Y` that is uniformly rational at all closed points, then
`X` is uniformly rational at all closed points. -/
def H1 : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  ∀ (X Y : Scheme) (f : X ⟶ S) (g : Y ⟶ S) (ι : X ⟶ Y),
    IsOpenImmersion ι → Smooth g → ι ≫ g = f →
    (∀ y ∈ closedPoints Y,
      ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
        i ≫ g = j ≫ (AffineSpace (Fin 3) S ↘ S)) →
    ∀ x ∈ closedPoints X,
      ∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ x ∈ Set.range i ∧
        i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)

/-- Zariski-local product stability (covering products `ℙ¹ × S` and Zariski-locally trivial
`ℙ¹`-bundles over smooth rational surfaces `S`): if every closed point of a smooth proper integral
complex threefold `Y` has an open neighborhood isomorphic over `Spec ℂ` to `Z₁ ×_{Spec ℂ} Z₂` with
`Z₁` locally open in `𝔸¹_ℂ` and `Z₂` locally open in `𝔸²_ℂ`, then `Y` is uniformly rational at all
closed points. -/
def H2 : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  ∀ (Y : Scheme) (g : Y ⟶ S),
    IsIntegral Y → IsProper g → Smooth g →
    (∀ y ∈ closedPoints Y,
      ∃ (W Z₁ Z₂ : Scheme) (w : W ⟶ Y) (f₁ : Z₁ ⟶ S) (f₂ : Z₂ ⟶ S)
        (e : W ≅ pullback f₁ f₂),
        IsOpenImmersion w ∧ y ∈ Set.range w ∧
        e.hom ≫ pullback.fst f₁ f₂ ≫ f₁ = w ≫ g ∧
        (∀ z₁ : Z₁, ∃ (U₁ : Scheme) (i₁ : U₁ ⟶ Z₁) (j₁ : U₁ ⟶ AffineSpace (Fin 1) S),
          IsOpenImmersion i₁ ∧ IsOpenImmersion j₁ ∧ z₁ ∈ Set.range i₁ ∧
          i₁ ≫ f₁ = j₁ ≫ (AffineSpace (Fin 1) S ↘ S)) ∧
        (∀ z₂ : Z₂, ∃ (U₂ : Scheme) (i₂ : U₂ ⟶ Z₂) (j₂ : U₂ ⟶ AffineSpace (Fin 2) S),
          IsOpenImmersion i₂ ∧ IsOpenImmersion j₂ ∧ z₂ ∈ Set.range i₂ ∧
          i₂ ≫ f₂ = j₂ ≫ (AffineSpace (Fin 2) S ↘ S))) →
    ∀ y ∈ closedPoints Y,
      ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
        i ≫ g = j ≫ (AffineSpace (Fin 3) S ↘ S)

/-- Smooth compactification (Nagata compactification + Hironaka resolution of singularities):
every smooth, integral, separated, quasi-compact rational complex threefold admits a dense open
immersion over `Spec ℂ` into a proper, smooth, integral complex threefold. -/
def H3 : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  ∀ (X : Scheme) (f : X ⟶ S),
    IsIntegral X → IsSeparated f → Smooth f → QuasiCompact f →
    (∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)) →
    ∃ (Y : Scheme) (g : Y ⟶ S) (ι : X ⟶ Y),
      IsIntegral Y ∧ IsProper g ∧ Smooth g ∧
      IsOpenImmersion ι ∧ DenseRange ι ∧ ι ≫ g = f

/-- Open remainder: uniform rationality at closed points for proper, smooth, integral, rational
complex threefolds that are neither homogeneous under `Aut_ℂ` nor Zariski-locally `(1 + 2)`-products
of uniformly rational curve-chart and surface-chart schemes. -/
def H4 : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  ∀ (Y : Scheme) (g : Y ⟶ S),
    IsIntegral Y → IsProper g → Smooth g →
    ¬ (∀ y₁ ∈ closedPoints Y, ∀ y₂ ∈ closedPoints Y,
      ∃ φ : Y ≅ Y, φ.hom ≫ g = g ∧ φ.hom y₁ = y₂) →
    ¬ (∀ y ∈ closedPoints Y,
      ∃ (W Z₁ Z₂ : Scheme) (w : W ⟶ Y) (f₁ : Z₁ ⟶ S) (f₂ : Z₂ ⟶ S)
        (e : W ≅ pullback f₁ f₂),
        IsOpenImmersion w ∧ y ∈ Set.range w ∧
        e.hom ≫ pullback.fst f₁ f₂ ≫ f₁ = w ≫ g ∧
        (∀ z₁ : Z₁, ∃ (U₁ : Scheme) (i₁ : U₁ ⟶ Z₁) (j₁ : U₁ ⟶ AffineSpace (Fin 1) S),
          IsOpenImmersion i₁ ∧ IsOpenImmersion j₁ ∧ z₁ ∈ Set.range i₁ ∧
          i₁ ≫ f₁ = j₁ ≫ (AffineSpace (Fin 1) S ↘ S)) ∧
        (∀ z₂ : Z₂, ∃ (U₂ : Scheme) (i₂ : U₂ ⟶ Z₂) (j₂ : U₂ ⟶ AffineSpace (Fin 2) S),
          IsOpenImmersion i₂ ∧ IsOpenImmersion j₂ ∧ z₂ ∈ Set.range i₂ ∧
          i₂ ≫ f₂ = j₂ ≫ (AffineSpace (Fin 2) S ↘ S))) →
    (∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) S),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ g = j ≫ (AffineSpace (Fin 3) S ↘ S)) →
    ∀ y ∈ closedPoints Y,
      ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
        i ≫ g = j ≫ (AffineSpace (Fin 3) S ↘ S)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_99144_R1.H2 := by
  intro h1 h2 h3 h4 X f hInt hSep hSmooth hQC _hNotAut hRat
  obtain ⟨Y, g, ι, hIntY, hPropY, hSmoothY, hι, hDenseι, hιg⟩ :=
    h3 X f hInt hSep hSmooth hQC hRat
  have hRatY :
      ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ))),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
        i ≫ g = j ≫ (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
    obtain ⟨U, i, j, hi, hj, hdi, hdj, hcomm⟩ := hRat
    have : IsOpenImmersion i := hi
    have : IsOpenImmersion ι := hι
    refine ⟨U, i ≫ ι, j, inferInstance, hj, denseRange_comp_of_denseRange i ι hdi hDenseι, hdj, ?_⟩
    rw [Category.assoc, hιg, hcomm]
  have hUnifY :
      ∀ y ∈ closedPoints Y,
        ∃ (U : Scheme) (i : U ⟶ Y) (j : U ⟶ AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ))),
          IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
          i ≫ g = j ≫ (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
    by_cases hAutY :
        ∀ y₁ ∈ closedPoints Y, ∀ y₂ ∈ closedPoints Y,
          ∃ φ : Y ≅ Y, φ.hom ≫ g = g ∧ φ.hom y₁ = y₂
    · exact uniform_rational_of_transitive_aut Y g hIntY hSmoothY hAutY hRatY
    · by_cases hProdY :
          ∀ y ∈ closedPoints Y,
            ∃ (W Z₁ Z₂ : Scheme) (w : W ⟶ Y) (f₁ : Z₁ ⟶ Spec (CommRingCat.of ℂ))
              (f₂ : Z₂ ⟶ Spec (CommRingCat.of ℂ)) (e : W ≅ pullback f₁ f₂),
              IsOpenImmersion w ∧ y ∈ Set.range w ∧
              e.hom ≫ pullback.fst f₁ f₂ ≫ f₁ = w ≫ g ∧
              (∀ z₁ : Z₁, ∃ (U₁ : Scheme) (i₁ : U₁ ⟶ Z₁)
                (j₁ : U₁ ⟶ AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ))),
                IsOpenImmersion i₁ ∧ IsOpenImmersion j₁ ∧ z₁ ∈ Set.range i₁ ∧
                i₁ ≫ f₁ = j₁ ≫ (AffineSpace (Fin 1) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))) ∧
              (∀ z₂ : Z₂, ∃ (U₂ : Scheme) (i₂ : U₂ ⟶ Z₂)
                (j₂ : U₂ ⟶ AffineSpace (Fin 2) (Spec (CommRingCat.of ℂ))),
                IsOpenImmersion i₂ ∧ IsOpenImmersion j₂ ∧ z₂ ∈ Set.range i₂ ∧
                i₂ ≫ f₂ = j₂ ≫ (AffineSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)))
      · exact h2 Y g hIntY hPropY hSmoothY hProdY
      · exact h4 Y g hIntY hPropY hSmoothY hAutY hProdY hRatY
  exact h1 X Y f g ι hι hSmoothY hιg hUnifY

end OMA.R_mo_99144_R1_H2_R1
