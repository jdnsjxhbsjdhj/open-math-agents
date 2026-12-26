import Mathlib

/-
MathOverflow 426017 (T. Goodwillie): every smooth fibre bundle on M × I is isomorphic to the
pullback, along the projection, of a smooth bundle on M.

Model used here. A smooth bundle with fibre F over M × ℝ is a smooth cocycle: an open cover U i
and transition maps g i j z : F → F, jointly smooth in (z, y), with g i i = id and
g i j ∘ g j k = g i k. No structure group and no compactness of F is assumed.

Proved scope: for M a finite dimensional, Hausdorff, sigma compact smooth manifold (corners
allowed) and every radius R > 0, there is a smooth isomorphism h over M × (-R, R) from the
pullback of the bundle restricted to M × 0 onto the bundle itself, with smooth inverse k, equal to
the identity at time 0. Taking R > 1 covers M × [0, 1].

Caveats: the base is M × ℝ (a bundle over M × I given by a cocycle on an open neighbourhood);
the isomorphism is built over the bounded slab |t| < R, with R arbitrary, not over all of M × ℝ
at once; total spaces are not constructed, bundles and isomorphisms are given in chart form.
-/
namespace OMA.S_mo_426017

open scoped Manifold ContDiff

def FibreSmooth {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (J : ModelWithCorners ℝ E' H') {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    (S : Set (M × ℝ)) (a : M × ℝ → F → F) : Prop :=
  ContMDiffOn ((I.prod 𝓘(ℝ, ℝ)).prod J) J ∞ (fun q : (M × ℝ) × F => a q.1 q.2) (S ×ˢ Set.univ)

theorem main : ∀ {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (J : ModelWithCorners ℝ E' H') (F : Type) [TopologicalSpace F] [ChartedSpace H' F]
    (ι : Type) (U : ι → Set (M × ℝ)) (g : ι → ι → M × ℝ → F → F),
    (∀ i, IsOpen (U i)) → (∀ z, ∃ i, z ∈ U i) →
    (∀ i j, FibreSmooth I J (U i ∩ U j) (g i j)) →
    (∀ i z, z ∈ U i → ∀ y, g i i z y = y) →
    (∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → ∀ y, g i j z (g j k z y) = g i k z y) →
    ∀ R : ℝ, 0 < R → ∃ h k : ι → ι → M × ℝ → F → F,
      (∀ i j, FibreSmooth I J {z | |z.2| < R ∧ z ∈ U i ∧ (z.1, (0 : ℝ)) ∈ U j} (h i j)) ∧
      (∀ i j, FibreSmooth I J {z | |z.2| < R ∧ z ∈ U i ∧ (z.1, (0 : ℝ)) ∈ U j} (k j i)) ∧
      (∀ i j z, |z.2| < R → z ∈ U i → (z.1, (0 : ℝ)) ∈ U j →
        ∀ y, h i j z (k j i z y) = y ∧ k j i z (h i j z y) = y) ∧
      (∀ i i' j j' z, |z.2| < R → z ∈ U i → z ∈ U i' → (z.1, (0 : ℝ)) ∈ U j →
        (z.1, (0 : ℝ)) ∈ U j' →
        ∀ y, h i' j' z y = g i' i z (h i j z (g j j' (z.1, (0 : ℝ)) y))) ∧
      (∀ i j z, |z.2| < R → z.2 = 0 → z ∈ U i → (z.1, (0 : ℝ)) ∈ U j →
        ∀ y, h i j z y = g i j z y) := by
  sorry

end OMA.S_mo_426017
