import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Geometric realization of a finite 2-dimensional simplicial complex. -/
private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Points of `GeomReal m T` supported on a simplex `t`. -/
private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) :=
  {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

/-- A vertex whose link in `T` is a simple cycle of length at least 3. -/
private abbrev IsInteriorVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

/-- A vertex whose link in `T` is a simple path of length at least 1 (at least 2 neighbors). -/
private abbrev IsBoundaryVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 2 ≤ d) (pth : Fin d → Fin m),
    Function.Injective pth ∧ (∀ k, pth k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ (k : ℕ) (hk : k + 1 < d),
        t = {v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩})

/-- A finite triangulated compact 2-manifold with (possibly empty) boundary. -/
private abbrev IsSurfaceComplex (m : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ T, t.card = 3) ∧
  ∀ v : Fin m, IsInteriorVertex T v ∨ IsBoundaryVertex T v

/-- An edge contained in exactly one triangle of `T`. -/
private abbrev IsBoundaryEdge {m : ℕ} (T : Finset (Finset (Fin m))) (e : Finset (Fin m)) : Prop :=
  e.card = 2 ∧ (T.filter (fun t => e ⊆ t)).card = 1

/-- A finite triangulated compact subsurface with boundary embedded in `M`. -/
private abbrev IsTriangulatedSubsurface (M : Type) [TopologicalSpace M]
    (m : ℕ) (T : Finset (Finset (Fin m))) (f : GeomReal m T → M) : Prop :=
  IsSurfaceComplex m T ∧
  Topology.IsEmbedding f ∧
  ∀ (e : Finset (Fin m)), IsBoundaryEdge T e →
    ∀ x : GeomReal m T, (∀ v, x.1 v ≠ 0 → v ∈ e) → f x ∉ interior (Set.range f)

/-- Affine map determined by vertex positions `p : Fin m → E2`. -/
private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

/-- Small-mesh subdivision of triangulated subsurfaces with respect to any finite open cover. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    (m : ℕ) (T : Finset (Finset (Fin m))) (f : GeomReal m T → M),
    IsTriangulatedSubsurface M m T f →
    ∀ (k : ℕ) (U : Fin k → Set M),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      ∃ (m' : ℕ) (T' : Finset (Finset (Fin m'))) (f' : GeomReal m' T' → M),
        IsTriangulatedSubsurface M m' T' f' ∧
        Set.range f' = Set.range f ∧
        ∀ t ∈ T', ∃ i : Fin k, f' '' simplexSet t ⊆ U i

/-- Planar straight-line taming of finite simplicial 2-complexes embedded in `ℝ²`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (g : GeomReal m T → E2),
    (∀ t ∈ T, t.card = 3) →
    Topology.IsEmbedding g →
    ∃ (h : E2 ≃ₜ E2) (p : Fin m → E2),
      ∀ x : GeomReal m T, h (g x) = affineMap p x

/-- Piecewise-linear enlargement of an affine-embedded 2-complex in `ℝ²` to cover a compact set. -/
def H3 : Prop :=
  ∀ (m₀ : ℕ) (T₀ : Finset (Finset (Fin m₀))) (p : Fin m₀ → E2)
    (A W W' : Set E2),
    (∀ t ∈ T₀, t.card = 3) →
    (∀ v : Fin m₀, ∃ t ∈ T₀, v ∈ t) →
    Function.Injective (affineMap (T := T₀) p) →
    IsCompact A → IsOpen W → IsOpen W' → A ⊆ W → closure W ⊆ W' →
    (∀ v : Fin m₀, p v ∈ W' → IsInteriorVertex T₀ v ∨ IsBoundaryVertex T₀ v) →
    (∀ t ∈ T₀, (∃ v ∈ t, p v ∉ W') → Disjoint (affineMap (T := T₀) p '' simplexSet (T := T₀) t) W) →
    ∃ (m₁ : ℕ) (hm : m₀ ≤ m₁) (T₁ : Finset (Finset (Fin m₁))) (p₁ : Fin m₁ → E2),
      (∀ t ∈ T₁, t.card = 3) ∧
      (∀ v : Fin m₁, ∃ t ∈ T₁, v ∈ t) ∧
      (∀ v : Fin m₀, p₁ (Fin.castLE hm v) = p v) ∧
      Function.Injective (affineMap (T := T₁) p₁) ∧
      (Set.range (affineMap (T := T₀) p) ∪ A ⊆ Set.range (affineMap (T := T₁) p₁)) ∧
      (Set.range (affineMap (T := T₁) p₁) ⊆ Set.range (affineMap (T := T₀) p) ∪ W) ∧
      (∀ v : Fin m₁, m₀ ≤ v.val → p₁ v ∈ W') ∧
      (∀ t ∈ T₀, (∃ v ∈ t, p v ∉ W') → t.image (Fin.castLE hm) ∈ T₁) ∧
      (∀ t' ∈ T₁, (∃ v ∈ t', p₁ v ∉ W') → ∃ t ∈ T₀, t' = t.image (Fin.castLE hm)) ∧
      (∀ v : Fin m₁, p₁ v ∈ W' → IsInteriorVertex T₁ v ∨ IsBoundaryVertex T₁ v)

section

private lemma isClosed_simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    IsClosed (simplexSet (T := T) t) := by
  have heq : simplexSet (T := T) t = ⋂ (v : Fin m) (_ : v ∉ t), {x : GeomReal m T | x.1 v = 0} := by
    ext x
    simp only [simplexSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx v hv
      by_contra hne
      exact hv (hx v hne)
    · intro hx v hne
      by_contra hv
      exact hne (hx v hv)
  rw [heq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

private lemma isCompact_geomReal (m : ℕ) (T : Finset (Finset (Fin m))) :
    CompactSpace (GeomReal m T) := by
  let S : Set (Fin m → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin m) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin m) ∩
        ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne
        exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv
        exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  have hS_comp : IsCompact S := (isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hS_closed hS_sub
  exact isCompact_iff_compactSpace.mp hS_comp

private lemma continuous_affineMap {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2) :
    Continuous (affineMap (T := T) p) := by
  unfold affineMap
  exact continuous_finsetSum Finset.univ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

private noncomputable def vertexPoint {m : ℕ} {T : Finset (Finset (Fin m))}
    (v : Fin m) (hv : ∃ t ∈ T, v ∈ t) : GeomReal m T := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, ?_, ?_, ?_⟩
  · intro w
    dsimp only
    split_ifs <;> norm_num
  · simp
  · obtain ⟨t, ht, hvt⟩ := hv
    refine ⟨t, ht, fun w hw => ?_⟩
    by_cases h : w = v
    · exact h ▸ hvt
    · simp [h] at hw

private lemma affineMap_vertexPoint {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (v : Fin m) (hv : ∃ t ∈ T, v ∈ t) :
    affineMap p (vertexPoint v hv) = p v := by
  classical
  unfold affineMap vertexPoint
  simp

private lemma exists_mem_of_isInteriorVertex {m : ℕ} {T : Finset (Finset (Fin m))}
    {v : Fin m} (hv : IsInteriorVertex T v) : ∃ t ∈ T, v ∈ t := by
  obtain ⟨d, hd, cyc, _, _, hlink⟩ := hv
  let t0 : Finset (Fin m) := {v, cyc ⟨0, by omega⟩, cyc ⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩}
  have ht0 : t0 ∈ T ∧ v ∈ t0 := (hlink t0).mpr ⟨⟨0, by omega⟩, rfl⟩
  exact ⟨t0, ht0.1, ht0.2⟩

private lemma exists_mem_of_isBoundaryVertex {m : ℕ} {T : Finset (Finset (Fin m))}
    {v : Fin m} (hv : IsBoundaryVertex T v) : ∃ t ∈ T, v ∈ t := by
  obtain ⟨d, hd, pth, _, _, hlink⟩ := hv
  let t0 : Finset (Fin m) := {v, pth ⟨0, by omega⟩, pth ⟨1, by omega⟩}
  have ht0 : t0 ∈ T ∧ v ∈ t0 := (hlink t0).mpr ⟨0, by omega, rfl⟩
  exact ⟨t0, ht0.1, ht0.2⟩

private lemma exists_mem_of_isSurfaceComplex {m : ℕ} {T : Finset (Finset (Fin m))}
    (hS : IsSurfaceComplex m T) (v : Fin m) : ∃ t ∈ T, v ∈ t := by
  rcases hS.2 v with hi | hb
  · exact exists_mem_of_isInteriorVertex hi
  · exact exists_mem_of_isBoundaryVertex hb

private lemma exists_boundaryEdge_of_boundaryVertex {m : ℕ} {T : Finset (Finset (Fin m))}
    {v : Fin m} (hv : IsBoundaryVertex T v) :
    ∃ e : Finset (Fin m), IsBoundaryEdge T e ∧ v ∈ e := by
  classical
  obtain ⟨d, hd, pth, hinj, hne, hlink⟩ := hv
  let u := pth ⟨0, by omega⟩
  let e : Finset (Fin m) := {v, u}
  refine ⟨e, ⟨?_, ?_⟩, by simp [e]⟩
  · exact Finset.card_pair (hne ⟨0, by omega⟩).symm
  · let t0 : Finset (Fin m) := {v, pth ⟨0, by omega⟩, pth ⟨1, by omega⟩}
    have hfilt : T.filter (fun t => e ⊆ t) = {t0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨htT, het⟩
        have hvt : v ∈ t := het (by simp [e])
        have hut : u ∈ t := het (by simp [e])
        obtain ⟨k, hk, rfl⟩ := (hlink t).mp ⟨htT, hvt⟩
        have hmem : u = v ∨ u = pth ⟨k, by omega⟩ ∨ u = pth ⟨k + 1, hk⟩ := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hut
        rcases hmem with h1 | h2 | h3
        · exact absurd h1 (hne ⟨0, by omega⟩)
        · have hk0 : (⟨0, by omega⟩ : Fin d) = ⟨k, by omega⟩ := hinj h2
          have : k = 0 := by simpa using (congrArg Fin.val hk0).symm
          subst this
          rfl
        · have hk1 : (⟨0, by omega⟩ : Fin d) = ⟨k + 1, hk⟩ := hinj h3
          have : 0 = k + 1 := congrArg Fin.val hk1
          omega
      · rintro rfl
        have ht0 : t0 ∈ T ∧ v ∈ t0 := (hlink t0).mpr ⟨0, by omega, rfl⟩
        refine ⟨ht0.1, ?_⟩
        intro w hw
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [t0, u]
    rw [hfilt, Finset.card_singleton]

private lemma interiorVertex_of_range_univ {M : Type} [TopologicalSpace M]
    {m : ℕ} {T : Finset (Finset (Fin m))} {f : GeomReal m T → M}
    (hsub : IsTriangulatedSubsurface M m T f) (hrange : Set.range f = Set.univ)
    (v : Fin m) : IsInteriorVertex T v := by
  rcases hsub.1.2 v with hi | hb
  · exact hi
  · exfalso
    obtain ⟨e, he, hve⟩ := exists_boundaryEdge_of_boundaryVertex hb
    let x := vertexPoint v (exists_mem_of_isBoundaryVertex hb)
    have hnot := hsub.2.2 e he x (fun w hw => by
      have hwv : w = v := by
        by_contra h
        simp [x, vertexPoint, h] at hw
      exact hwv ▸ hve)
    rw [hrange, interior_univ] at hnot
    exact hnot (mem_univ _)

private lemma isInteriorVertex_iff_of_star_eq {m₁ m₂ : ℕ}
    {T₁ : Finset (Finset (Fin m₁))} {T₂ : Finset (Finset (Fin m₂))}
    (ι : Fin m₁ → Fin m₂) (hι : Function.Injective ι) (v : Fin m₁)
    (hstar : ∀ t' : Finset (Fin m₂), (t' ∈ T₂ ∧ ι v ∈ t') ↔
      ∃ t : Finset (Fin m₁), (t ∈ T₁ ∧ v ∈ t) ∧ t' = t.image ι) :
    IsInteriorVertex T₁ v ↔ IsInteriorVertex T₂ (ι v) := by
  constructor
  · rintro ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩
    refine ⟨d, hd, ι ∘ cyc, hι.comp hcyc_inj, fun k h => hcyc_ne k (hι h), fun t' => ?_⟩
    rw [hstar t']
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨k, rfl⟩ := (hlink t).mp ht
      exact ⟨k, by simp [Finset.image_insert]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨{v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩},
        (hlink _).mpr ⟨k, rfl⟩, by simp [Finset.image_insert]⟩
  · rintro ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩
    have hmem_range : ∀ k : Fin d, ∃ u : Fin m₁, ι u = cyc k := by
      intro k
      let t' : Finset (Fin m₂) := {ι v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}
      have ht' : t' ∈ T₂ ∧ ι v ∈ t' := (hlink t').mpr ⟨k, rfl⟩
      obtain ⟨t, _, heq⟩ := (hstar t').mp ht'
      have hck : cyc k ∈ t.image ι := by rw [← heq]; simp [t']
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hck
      exact ⟨u, hu⟩
    choose cyc₁ hcyc₁ using hmem_range
    refine ⟨d, hd, cyc₁, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      exact hcyc_inj (by rw [← hcyc₁ k₁, ← hcyc₁ k₂, heq])
    · intro k heq
      exact hcyc_ne k (by rw [← hcyc₁ k, heq])
    · intro t
      constructor
      · intro ht
        have ht' : t.image ι ∈ T₂ ∧ ι v ∈ t.image ι :=
          (hstar (t.image ι)).mpr ⟨t, ht, rfl⟩
        obtain ⟨k, hk⟩ := (hlink (t.image ι)).mp ht'
        refine ⟨k, ?_⟩
        apply Finset.image_injective hι
        rw [hk]
        simp [Finset.image_insert, hcyc₁]
      · rintro ⟨k, rfl⟩
        have ht' : ({v, cyc₁ k, cyc₁ ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m₁)).image ι ∈ T₂ ∧
            ι v ∈ ({v, cyc₁ k, cyc₁ ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m₁)).image ι := by
          apply (hlink _).mpr
          refine ⟨k, ?_⟩
          simp [Finset.image_insert, hcyc₁]
        obtain ⟨t₀, ht₀, heq⟩ := (hstar _).mp ht'
        have : ({v, cyc₁ k, cyc₁ ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m₁)) = t₀ :=
          Finset.image_injective hι heq
        exact this ▸ ht₀

private lemma isBoundaryVertex_iff_of_star_eq {m₁ m₂ : ℕ}
    {T₁ : Finset (Finset (Fin m₁))} {T₂ : Finset (Finset (Fin m₂))}
    (ι : Fin m₁ → Fin m₂) (hι : Function.Injective ι) (v : Fin m₁)
    (hstar : ∀ t' : Finset (Fin m₂), (t' ∈ T₂ ∧ ι v ∈ t') ↔
      ∃ t : Finset (Fin m₁), (t ∈ T₁ ∧ v ∈ t) ∧ t' = t.image ι) :
    IsBoundaryVertex T₁ v ↔ IsBoundaryVertex T₂ (ι v) := by
  constructor
  · rintro ⟨d, hd, pth, hpth_inj, hpth_ne, hlink⟩
    refine ⟨d, hd, ι ∘ pth, hι.comp hpth_inj, fun k h => hpth_ne k (hι h), fun t' => ?_⟩
    rw [hstar t']
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨k, hk, rfl⟩ := (hlink t).mp ht
      exact ⟨k, hk, by simp [Finset.image_insert]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩},
        (hlink _).mpr ⟨k, hk, rfl⟩, by simp [Finset.image_insert]⟩
  · rintro ⟨d, hd, pth, hpth_inj, hpth_ne, hlink⟩
    have hmem_range : ∀ k : Fin d, ∃ u : Fin m₁, ι u = pth k := by
      intro k
      by_cases hk : k.val + 1 < d
      · let t' : Finset (Fin m₂) := {ι v, pth ⟨k.val, by omega⟩, pth ⟨k.val + 1, hk⟩}
        have ht' : t' ∈ T₂ ∧ ι v ∈ t' := (hlink t').mpr ⟨k.val, hk, rfl⟩
        obtain ⟨t, _, heq⟩ := (hstar t').mp ht'
        have hpk : pth k ∈ t.image ι := by rw [← heq]; simp [t']
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hpk
        exact ⟨u, hu⟩
      · have hkpos : 0 < k.val := by omega
        let t' : Finset (Fin m₂) := {ι v, pth ⟨k.val - 1, by omega⟩, pth ⟨k.val, k.isLt⟩}
        have ht' : t' ∈ T₂ ∧ ι v ∈ t' :=
          (hlink t').mpr ⟨k.val - 1, by omega, by simp [t', Nat.sub_add_cancel hkpos]⟩
        obtain ⟨t, _, heq⟩ := (hstar t').mp ht'
        have hpk : pth k ∈ t.image ι := by rw [← heq]; simp [t']
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hpk
        exact ⟨u, hu⟩
    choose pth₁ hpth₁ using hmem_range
    refine ⟨d, hd, pth₁, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      exact hpth_inj (by rw [← hpth₁ k₁, ← hpth₁ k₂, heq])
    · intro k heq
      exact hpth_ne k (by rw [← hpth₁ k, heq])
    · intro t
      constructor
      · intro ht
        have ht' : t.image ι ∈ T₂ ∧ ι v ∈ t.image ι :=
          (hstar (t.image ι)).mpr ⟨t, ht, rfl⟩
        obtain ⟨k, hk, htk⟩ := (hlink (t.image ι)).mp ht'
        refine ⟨k, hk, ?_⟩
        apply Finset.image_injective hι
        rw [htk]
        simp [Finset.image_insert, hpth₁]
      · rintro ⟨k, hk, rfl⟩
        have ht' : ({v, pth₁ ⟨k, by omega⟩, pth₁ ⟨k + 1, hk⟩} : Finset (Fin m₁)).image ι ∈ T₂ ∧
            ι v ∈ ({v, pth₁ ⟨k, by omega⟩, pth₁ ⟨k + 1, hk⟩} : Finset (Fin m₁)).image ι := by
          apply (hlink _).mpr
          refine ⟨k, hk, ?_⟩
          simp [Finset.image_insert, hpth₁]
        obtain ⟨t₀, ht₀, heq⟩ := (hstar _).mp ht'
        have : ({v, pth₁ ⟨k, by omega⟩, pth₁ ⟨k + 1, hk⟩} : Finset (Fin m₁)) = t₀ :=
          Finset.image_injective hι heq
        exact this ▸ ht₀

private lemma affineMap_boundaryEdge_not_mem_interior {m : ℕ}
    {T : Finset (Finset (Fin m))} (hcard : ∀ t ∈ T, t.card = 3)
    (p : Fin m → E2) (hinj : Function.Injective (affineMap (T := T) p))
    {e : Finset (Fin m)} (he : IsBoundaryEdge T e)
    (x : GeomReal m T) (hx : ∀ v, x.1 v ≠ 0 → v ∈ e) :
    affineMap p x ∉ interior (Set.range (affineMap (T := T) p)) := by
  classical
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.1
  obtain ⟨t₀, ht₀_eq⟩ := Finset.card_eq_one.mp he.2
  have ht₀_mem : t₀ ∈ T ∧ ({u, v} : Finset (Fin m)) ⊆ t₀ := by
    have : t₀ ∈ T.filter (fun t => ({u, v} : Finset (Fin m)) ⊆ t) := by
      rw [ht₀_eq]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have ht₀T : t₀ ∈ T := ht₀_mem.1
  have hu_t₀ : u ∈ t₀ := ht₀_mem.2 (by simp)
  have hv_t₀ : v ∈ t₀ := ht₀_mem.2 (by simp)
  have hcard_diff : (t₀ \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ht₀_mem.2, hcard t₀ ht₀T, Finset.card_pair huv]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_diff
  have hw_mem : w ∈ t₀ \ {u, v} := by rw [hw_eq]; simp
  have hw_t₀ : w ∈ t₀ := (Finset.mem_sdiff.mp hw_mem).1
  have hwu : w ≠ u := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
  have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
  have ht₀_triple : t₀ = {u, v, w} := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      by_cases h1 : a = u
      · exact Or.inl h1
      · by_cases h2 : a = v
        · exact Or.inr (Or.inl h2)
        · have : a ∈ t₀ \ {u, v} := Finset.mem_sdiff.mpr ⟨ha, by simp [h1, h2]⟩
          rw [hw_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl)
      · exact hu_t₀
      · exact hv_t₀
      · exact hw_t₀
  -- Step 1: Every open-segment point s • p u + (1 - s) • p v with s ∈ (0, 1) is not in interior
  have hseg : ∀ s : ℝ, 0 < s → s < 1 →
      s • p u + (1 - s) • p v ∉ interior (Set.range (affineMap (T := T) p)) := by
    intro s hs0 hs1
    let xs : GeomReal m T :=
      ⟨fun a => if a = u then s else if a = v then 1 - s else 0,
        fun a => by dsimp only; split_ifs <;> linarith,
        by
          have hsum : ∑ a : Fin m, (if a = u then s else if a = v then 1 - s else 0) =
              s + (1 - s) := by
            rw [Finset.sum_eq_add u v (f := fun a => if a = u then s else if a = v then 1 - s else 0)
              huv (fun c _ hc => by simp [hc.1, hc.2]) (fun h => absurd (Finset.mem_univ u) h)
              (fun h => absurd (Finset.mem_univ v) h)]
            simp [huv.symm]
          linarith,
        ⟨t₀, ht₀T, fun a ha => by
          by_cases h1 : a = u
          · exact h1 ▸ hu_t₀
          · by_cases h2 : a = v
            · exact h2 ▸ hv_t₀
            · simp [h1, h2] at ha⟩⟩
    have haff_xs : affineMap p xs = s • p u + (1 - s) • p v := by
      unfold affineMap
      rw [Finset.sum_eq_add u v huv (fun c _ hc => by simp [xs, hc.1, hc.2])
        (fun h => absurd (Finset.mem_univ u) h)
        (fun h => absurd (Finset.mem_univ v) h)]
      simp [xs, huv.symm]
    let K_other : Set E2 := ⋃ t' ∈ (T.erase t₀ : Set (Finset (Fin m))), affineMap (T := T) p '' simplexSet (T := T) t'
    have hK_closed : IsClosed K_other := by
      have : CompactSpace (GeomReal m T) := isCompact_geomReal m T
      refine (T.erase t₀).finite_toSet.isClosed_biUnion fun t' _ => ?_
      exact ((isClosed_simplexSet t').isCompact.image (continuous_affineMap p)).isClosed
    have hxs_not_K : affineMap p xs ∉ K_other := by
      simp only [K_other, mem_iUnion, Finset.mem_coe, Finset.mem_erase, mem_image]
      rintro ⟨t', ⟨hne, ht'T⟩, z, hz_supp, hzeq⟩
      have hzx : z = xs := hinj hzeq
      subst hzx
      have hu_t' : u ∈ t' := hz_supp u (by simp [xs]; linarith)
      have hv_t' : v ∈ t' := hz_supp v (by simp [xs, huv.symm]; linarith)
      have hsub : ({u, v} : Finset (Fin m)) ⊆ t' := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      have hmem : t' ∈ T.filter (fun t => ({u, v} : Finset (Fin m)) ⊆ t) :=
        Finset.mem_filter.mpr ⟨ht'T, hsub⟩
      rw [ht₀_eq, Finset.mem_singleton] at hmem
      exact hne hmem
    obtain ⟨r, hr, hball_disj⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl _ hxs_not_K
    have hpuv : p u ≠ p v := by
      intro heq
      have h1 : affineMap p (vertexPoint u ⟨t₀, ht₀T, hu_t₀⟩) =
          affineMap p (vertexPoint v ⟨t₀, ht₀T, hv_t₀⟩) := by
        rw [affineMap_vertexPoint, affineMap_vertexPoint, heq]
      have h2 := hinj h1
      have h3 := congrArg (fun z : GeomReal m T => z.1 u) h2
      simp [vertexPoint, huv] at h3
    let d : E2 := p v - p u
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hpuv.symm
    let n₀ : E2 := WithLp.toLp 2 ![-(d 1), d 0]
    have hn₀_orth : inner ℝ n₀ d = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, n₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have hn₀_ne : n₀ ≠ 0 := by
      intro h0
      apply hd_ne
      apply PiLp.ext
      intro i
      fin_cases i
      · have := congrArg (fun z : E2 => z 1) h0
        simpa [n₀] using this
      · have := congrArg (fun z : E2 => z 0) h0
        simpa [n₀] using neg_eq_zero.mp this
    let n : E2 := if inner ℝ n₀ (p w - p u) ≤ 0 then n₀ else -n₀
    have hn_orth : inner ℝ n d = 0 := by
      by_cases h : inner ℝ n₀ (p w - p u) ≤ 0
      · simp [n, h, hn₀_orth]
      · simp [n, h, inner_neg_left, hn₀_orth]
    have hn_w : inner ℝ n (p w - p u) ≤ 0 := by
      by_cases h : inner ℝ n₀ (p w - p u) ≤ 0
      · simp [n, h]
      · simp only [n, h, ↓reduceIte, inner_neg_left]
        linarith
    have hn_ne : n ≠ 0 := by
      by_cases h : inner ℝ n₀ (p w - p u) ≤ 0
      · simpa [n, h] using hn₀_ne
      · simpa [n, h] using neg_ne_zero.mpr hn₀_ne
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
    rw [← haff_xs]
    intro hint
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    let ε : ℝ := min (δ / 2) (r / 2) / ‖n‖
    have hε : 0 < ε := div_pos (lt_min (half_pos hδ) (half_pos hr)) hn_pos
    let q : E2 := affineMap p xs + ε • n
    have hdist_q : dist q (affineMap p xs) = min (δ / 2) (r / 2) := by
      rw [dist_eq_norm]
      have : q - affineMap p xs = ε • n := by simp [q]
      rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt hε)]
      dsimp [ε]
      exact div_mul_cancel₀ _ (ne_of_gt hn_pos)
    have hq_in_range : q ∈ Set.range (affineMap (T := T) p) := by
      apply interior_subset
      apply hδ_sub
      rw [Metric.mem_ball, hdist_q]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hq_ball_r : q ∈ Metric.ball (affineMap p xs) r := by
      rw [Metric.mem_ball, hdist_q]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    obtain ⟨z, hz_eq⟩ := hq_in_range
    obtain ⟨t', ht'T, hz_supp⟩ := z.2.2.2
    have ht'_eq : t' = t₀ := by
      by_contra hne
      have hqK : q ∈ K_other := by
        simp only [K_other, mem_iUnion, Finset.mem_coe, Finset.mem_erase, mem_image]
        exact ⟨t', ⟨hne, ht'T⟩, z, hz_supp, hz_eq⟩
      exact hball_disj hq_ball_r hqK
    rw [ht'_eq] at hz_supp
    -- Compute inner ℝ n (q - p u) in two ways
    have h_pos : 0 < inner ℝ n (q - p u) := by
      have hq_diff : q - p u = (1 - s) • d + ε • n := by
        rw [show q = affineMap p xs + ε • n from rfl, haff_xs]
        dsimp [d]
        module
      rw [hq_diff, inner_add_right, inner_smul_right, inner_smul_right, hn_orth, mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
      exact mul_pos hε (sq_pos_of_pos hn_pos)
    have h_nonpos : inner ℝ n (q - p u) ≤ 0 := by
      rw [← hz_eq]
      have hz_sum : z.1 u + z.1 v + z.1 w = 1 := by
        have h1 := z.2.2.1
        have hsub_u : ∑ a : Fin m, z.1 a = ∑ a ∈ t₀, z.1 a := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha
          by_contra hne
          exact ha (hz_supp a hne)
        rw [hsub_u, ht₀_triple] at h1
        rw [Finset.sum_insert (by simp [huv, hwu.symm]),
          Finset.sum_insert (by simp [hwv.symm]), Finset.sum_singleton] at h1
        linarith
      have haff_z : affineMap p z - p u = z.1 v • d + z.1 w • (p w - p u) := by
        have hsub_p : affineMap p z = ∑ a ∈ t₀, z.1 a • p a := by
          unfold affineMap
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha
          have : z.1 a = 0 := by
            by_contra hne
            exact ha (hz_supp a hne)
          simp [this]
        rw [hsub_p, ht₀_triple, Finset.sum_insert (by simp [huv, hwu.symm]),
          Finset.sum_insert (by simp [hwv.symm]), Finset.sum_singleton]
        have hu_eq : z.1 u = 1 - z.1 v - z.1 w := by linarith
        rw [hu_eq]
        dsimp [d]
        module
      rw [haff_z, inner_add_right, inner_smul_right, inner_smul_right, hn_orth, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (z.2.1 w) hn_w
    linarith
  -- Step 2: General x supported on {u, v} is a limit of open-segment points
  have hx_sum : x.1 u + x.1 v = 1 := by
    have h1 := x.2.2.1
    have hsub : ∑ a : Fin m, x.1 a = ∑ a ∈ ({u, v} : Finset (Fin m)), x.1 a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      by_contra hne
      exact ha (hx a hne)
    rw [hsub, Finset.sum_pair huv] at h1
    exact h1
  have haff_x : affineMap p x = x.1 u • p u + x.1 v • p v := by
    unfold affineMap
    have hsub : ∑ a : Fin m, x.1 a • p a = ∑ a ∈ ({u, v} : Finset (Fin m)), x.1 a • p a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have : x.1 a = 0 := by
        by_contra hne
        exact ha (hx a hne)
      simp [this]
    rw [hsub, Finset.sum_pair huv]
  intro hint
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  let D := ‖p u - p v‖ + 1
  have hD : 0 < D := by positivity
  let t : ℝ := min (1 / 2) (δ / (2 * D))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let s : ℝ := (1 - t) * x.1 u + t * (1 / 2)
  have hs0 : 0 < s := by
    dsimp only [s]
    have hx0 := x.2.1 u
    nlinarith
  have hs1 : s < 1 := by
    dsimp only [s]
    have hx1 : x.1 u ≤ 1 := by linarith [x.2.1 v]
    nlinarith
  have hmem_ball : s • p u + (1 - s) • p v ∈ Metric.ball (affineMap p x) δ := by
    rw [Metric.mem_ball, dist_eq_norm, haff_x]
    have hdiff : s • p u + (1 - s) • p v - (x.1 u • p u + x.1 v • p v) =
        (t * (1 / 2 - x.1 u)) • (p u - p v) := by
      have hxv : x.1 v = 1 - x.1 u := by linarith
      rw [hxv]
      dsimp [s]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have h12 : |t * (1 / 2 - x.1 u)| ≤ t := by
      rw [abs_mul, abs_of_pos ht0]
      have hx0 := x.2.1 u
      have hx1 : x.1 u ≤ 1 := by linarith [x.2.1 v]
      have hab : |1 / 2 - x.1 u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    have h2 : t * ‖p u - p v‖ ≤ t * D := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) (le_of_lt ht0)
    have h3 : t * D ≤ δ / 2 := by
      have htD : t ≤ δ / (2 * D) := min_le_right _ _
      calc t * D ≤ (δ / (2 * D)) * D := mul_le_mul_of_nonneg_right htD (le_of_lt hD)
        _ = δ / 2 := by field_simp
    calc |t * (1 / 2 - x.1 u)| * ‖p u - p v‖
        ≤ t * ‖p u - p v‖ := mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      _ ≤ t * D := h2
      _ ≤ δ / 2 := h3
      _ < δ := half_lt_self hδ
  exact hseg s hs0 hs1 (hδ_sub hmem_ball)

private lemma exists_euclidean_chart {M : Type} [TopologicalSpace M]
    [ChartedSpace E2 M] (x : M) :
    ∃ (U : Set M) (_ : IsOpen U) (φ : U ≃ₜ E2) (hx : x ∈ U), φ ⟨x, hx⟩ = 0 := by
  let e := chartAt E2 x
  have hxs : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxs)
  let b : OpenPartialHomeomorph E2 E2 := OpenPartialHomeomorph.univBall (e x) r
  have hb : b.target ⊆ e.target := by
    simpa only [b, OpenPartialHomeomorph.univBall_target _ hr] using hball
  let l := b.trans e.symm
  have hls : l.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source]
    exact inter_eq_left.mpr fun y _ => hb (b.map_source (by simp [b]))
  have hl0 : l 0 = x := by
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.univBall_apply_zero]
    exact e.left_inv hxs
  have hxlt : x ∈ l.target := by
    have h0 : (0 : E2) ∈ l.source := by rw [hls]; trivial
    simpa only [hl0] using l.map_source h0
  let φ : l.target ≃ₜ E2 :=
    l.toHomeomorphSourceTarget.symm.trans
      ((Homeomorph.setCongr hls).trans (Homeomorph.Set.univ _))
  refine ⟨l.target, l.open_target, φ, hxlt, ?_⟩
  have hφ0 : φ.symm 0 = ⟨x, hxlt⟩ := by
    apply Subtype.ext
    change l 0 = x
    exact hl0
  rw [← hφ0, Homeomorph.apply_symm_apply]

private lemma exists_finite_chart_cover {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace E2 M] :
    ∃ (N : ℕ) (U : Fin N → Set M) (_ : ∀ i, IsOpen (U i))
      (φ : ∀ i, U i ≃ₜ E2),
      (⋃ i : Fin N, Subtype.val '' (φ i ⁻¹' Metric.closedBall (0 : E2) 1)) = Set.univ := by
  classical
  choose U hU φ hxU hφ0 using fun x : M => exists_euclidean_chart (M := M) x
  let B : M → Set M := fun x => Subtype.val '' (φ x ⁻¹' Metric.ball (0 : E2) 1)
  have hB_open : ∀ x : M, IsOpen (B x) := fun x =>
    (hU x).isOpenEmbedding_subtypeVal.isOpenMap _ (Metric.isOpen_ball.preimage (φ x).continuous)
  have hB_mem : ∀ x : M, x ∈ B x := fun x =>
    ⟨⟨x, hxU x⟩, by simp [hφ0 x], rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B hB_open (fun x _ => mem_iUnion.mpr ⟨x, hB_mem x⟩)
  let eFin := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s, fun i => U (eFin.symm i).1, fun i => hU (eFin.symm i).1,
    fun i => φ (eFin.symm i).1, ?_⟩
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  have hy := hs (mem_univ y)
  simp only [mem_iUnion] at hy
  obtain ⟨x, hxs, hyB⟩ := hy
  let idx : Fin (Fintype.card ↥s) := eFin ⟨x, hxs⟩
  refine ⟨idx, ?_⟩
  have hidx : eFin.symm idx = ⟨x, hxs⟩ := eFin.symm_apply_apply ⟨x, hxs⟩
  have hset : Subtype.val '' (φ (eFin.symm idx).1 ⁻¹' Metric.closedBall (0 : E2) 1) =
      Subtype.val '' (φ x ⁻¹' Metric.closedBall (0 : E2) 1) := by
    generalize eFin.symm idx = p at hidx ⊢
    subst hidx
    rfl
  rw [hset]
  obtain ⟨z, hz, rfl⟩ := hyB
  exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

private lemma chart_absorb (h1 : H1) (h2 : H2) (h3 : H3)
    {M : Type} [TopologicalSpace M] [T2Space M]
    (m : ℕ) (T : Finset (Finset (Fin m))) (f : GeomReal m T → M)
    (hsub : IsTriangulatedSubsurface M m T f)
    (U : Set M) (hU : IsOpen U) (φ : U ≃ₜ E2) :
    ∃ (m' : ℕ) (T' : Finset (Finset (Fin m'))) (f' : GeomReal m' T' → M),
      IsTriangulatedSubsurface M m' T' f' ∧
      Set.range f ∪ Subtype.val '' (φ ⁻¹' Metric.closedBall (0 : E2) 1) ⊆ Set.range f' := by
  classical
  let ballM : ℝ → Set M := fun r => Subtype.val '' (φ ⁻¹' Metric.ball (0 : E2) r)
  let cballM : ℝ → Set M := fun r => Subtype.val '' (φ ⁻¹' Metric.closedBall (0 : E2) r)
  have hballM_open : ∀ r : ℝ, IsOpen (ballM r) := fun r =>
    hU.isOpenEmbedding_subtypeVal.isOpenMap _ (Metric.isOpen_ball.preimage φ.continuous)
  have hcballM_closed : ∀ r : ℝ, IsClosed (cballM r) := fun r => by
    have hpre : φ ⁻¹' Metric.closedBall (0 : E2) r = φ.symm '' Metric.closedBall (0 : E2) r := by
      ext z
      exact ⟨fun hz => ⟨φ z, hz, φ.symm_apply_apply z⟩,
        fun ⟨w, hw, hweq⟩ => by rw [← hweq]; simpa using hw⟩
    dsimp only [cballM]
    rw [hpre]
    exact (((isCompact_closedBall (0 : E2) r).image φ.symm.continuous).image continuous_subtype_val).isClosed
  have hballM_sub_U : ∀ r : ℝ, ballM r ⊆ U := by
    rintro r _ ⟨z, _, rfl⟩
    exact z.2
  have hballM_mono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → ballM r₁ ⊆ ballM r₂ := by
    rintro r₁ r₂ h _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_ball h hz, rfl⟩
  have hball_sub_cball : ∀ r : ℝ, ballM r ⊆ cballM r := by
    rintro r _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hcball_sub_ball : ∀ {r₁ r₂ : ℝ}, r₁ < r₂ → cballM r₁ ⊆ ballM r₂ := by
    rintro r₁ r₂ h _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.closedBall_subset_ball h hz, rfl⟩
  -- Build the 4-set open cover of M
  let O : Fin 4 → Set M := ![
    ballM 2,
    ballM 3 \ cballM 1,
    ballM 4 \ cballM 2,
    (cballM 3)ᶜ
  ]
  have hO_open : ∀ i : Fin 4, IsOpen (O i) := fun i => by
    fin_cases i
    · exact hballM_open 2
    · exact (hballM_open 3).sdiff (hcballM_closed 1)
    · exact (hballM_open 4).sdiff (hcballM_closed 2)
    · exact (hcballM_closed 3).isOpen_compl
  have hO_cover : (⋃ i : Fin 4, O i) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h3 : x ∈ cballM 3
    · by_cases h2 : x ∈ cballM 2
      · by_cases h1 : x ∈ cballM 1
        · exact ⟨0, hcball_sub_ball (by norm_num : (1 : ℝ) < 2) h1⟩
        · exact ⟨1, hcball_sub_ball (by norm_num : (2 : ℝ) < 3) h2, h1⟩
      · exact ⟨2, hcball_sub_ball (by norm_num : (3 : ℝ) < 4) h3, h2⟩
    · exact ⟨3, h3⟩
  -- Step 1: Apply H1 to subdivide (m, T, f) finely with respect to O
  obtain ⟨m, T, f, hsub, hrange_sd, hmesh⟩ := h1 M m T f hsub 4 O hO_open hO_cover
  -- Suffices to cover range f ∪ cballM 1 since range f = range f_orig
  suffices hgoal : ∃ (m' : ℕ) (T' : Finset (Finset (Fin m'))) (f' : GeomReal m' T' → M),
      IsTriangulatedSubsurface M m' T' f' ∧ Set.range f ∪ cballM 1 ⊆ Set.range f' by
    rw [hrange_sd] at hgoal
    exact hgoal
  -- Split T into T_in and T_out
  let T_in : Finset (Finset (Fin m)) := T.filter (fun t => f '' simplexSet t ⊆ ballM 4)
  let T_out : Finset (Finset (Fin m)) := T \ T_in
  have hT_out_disj3 : ∀ t ∈ T_out, Disjoint (f '' simplexSet t) (cballM 3) := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_sdiff.mp ht).1
    have hnot : ¬(f '' simplexSet t ⊆ ballM 4) := fun h =>
      (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨htT, h⟩)
    obtain ⟨i, hi⟩ := hmesh t htT
    fin_cases i
    · exact absurd (hi.trans (hballM_mono (by norm_num))) hnot
    · exact absurd (hi.trans (sdiff_subset.trans (hballM_mono (by norm_num)))) hnot
    · exact absurd (hi.trans sdiff_subset) hnot
    · exact Set.disjoint_left.mpr fun y hy => hi hy
  let V_in : Finset (Fin m) := T_in.biUnion id
  let V_only_out : Finset (Fin m) := Finset.univ \ V_in
  let m₀ : ℕ := V_in.card
  let eIn : Fin m₀ ≃ ↥V_in := (V_in.equivFin).symm
  let ι₀ : Fin m₀ → Fin m := fun v => (eIn v).1
  have hι₀_inj : Function.Injective ι₀ := Subtype.val_injective.comp eIn.injective
  let T₀ : Finset (Finset (Fin m₀)) := T_in.image (fun t => Finset.univ.filter (fun v : Fin m₀ => ι₀ v ∈ t))
  have hT₀_img : ∀ t ∈ T_in,
      (Finset.univ.filter (fun v : Fin m₀ => ι₀ v ∈ t)).image ι₀ = t := by
    intro t ht
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hu
      have huV : u ∈ V_in := Finset.mem_biUnion.mpr ⟨t, ht, hu⟩
      exact ⟨eIn.symm ⟨u, huV⟩, by simp [ι₀, hu], by simp [ι₀]⟩
  have hT₀_mem_iff : ∀ t₀ : Finset (Fin m₀), t₀ ∈ T₀ ↔ t₀.image ι₀ ∈ T_in := by
    intro t₀
    constructor
    · intro ht₀
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht₀
      rw [hT₀_img t ht]
      exact ht
    · intro ht
      refine Finset.mem_image.mpr ⟨t₀.image ι₀, ht, ?_⟩
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, heq⟩; exact (hι₀_inj heq) ▸ hw
      · intro hv; exact ⟨v, hv, rfl⟩
  have hT₀_card : ∀ t₀ ∈ T₀, t₀.card = 3 := by
    intro t₀ ht₀
    have ht : t₀.image ι₀ ∈ T_in := (hT₀_mem_iff t₀).mp ht₀
    rw [← Finset.card_image_of_injective t₀ hι₀_inj]
    exact hsub.1.1 _ (Finset.mem_filter.mp ht).1
  have hT₀_cover : ∀ v : Fin m₀, ∃ t₀ ∈ T₀, v ∈ t₀ := by
    intro v
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp (eIn v).2
    refine ⟨Finset.univ.filter (fun w : Fin m₀ => ι₀ w ∈ t), Finset.mem_image_of_mem _ ht, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  -- Define embedding emb₀ : GeomReal m₀ T₀ → GeomReal m T
  let push₀ : (Fin m₀ → ℝ) → (Fin m → ℝ) := fun x u =>
    if hu : u ∈ V_in then x (eIn.symm ⟨u, hu⟩) else 0
  have hpush₀_apply : ∀ (x : Fin m₀ → ℝ) (v : Fin m₀), push₀ x (ι₀ v) = x v := by
    intro x v
    have hv : ι₀ v ∈ V_in := (eIn v).2
    simp only [push₀, hv, ↓reduceDIte]
    have : (⟨ι₀ v, hv⟩ : ↥V_in) = eIn v := Subtype.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hpush₀_sum : ∀ x : Fin m₀ → ℝ, ∑ u : Fin m, push₀ x u = ∑ v : Fin m₀, x v := by
    intro x
    have h1 : ∑ u : Fin m, push₀ x u = ∑ u ∈ V_in, push₀ x u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      simp [push₀, hu]
    rw [h1]
    have h2 : V_in = Finset.univ.image ι₀ := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hu; exact ⟨eIn.symm ⟨u, hu⟩, by simp [ι₀]⟩
      · rintro ⟨v, rfl⟩; exact (eIn v).2
    rw [h2, Finset.sum_image (fun a _ b _ h => hι₀_inj h)]
    exact Finset.sum_congr rfl fun v _ => hpush₀_apply x v
  let emb₀ : GeomReal m₀ T₀ → GeomReal m T := fun x =>
    ⟨push₀ x.1,
      fun u => by
        dsimp [push₀]
        split_ifs
        · exact x.2.1 _
        · exact le_rfl,
      by rw [hpush₀_sum]; exact x.2.2.1,
      by
        obtain ⟨t₀, ht₀, hsupp⟩ := x.2.2.2
        have ht : t₀.image ι₀ ∈ T_in := (hT₀_mem_iff t₀).mp ht₀
        refine ⟨t₀.image ι₀, (Finset.mem_filter.mp ht).1, fun u hu => ?_⟩
        by_cases huV : u ∈ V_in
        · simp only [push₀, huV, ↓reduceDIte] at hu
          refine Finset.mem_image.mpr ⟨eIn.symm ⟨u, huV⟩, hsupp _ hu, by simp [ι₀]⟩
        · simp [push₀, huV] at hu⟩
  have hemb₀_cont : Continuous emb₀ := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    dsimp [push₀]
    split_ifs with hu
    · exact (continuous_apply (eIn.symm ⟨u, hu⟩)).comp continuous_subtype_val
    · exact continuous_const
  have hemb₀_inj : Function.Injective emb₀ := by
    intro x y hxy
    apply Subtype.ext
    ext v
    have := congrArg (fun z : GeomReal m T => z.1 (ι₀ v)) hxy
    simpa [emb₀, hpush₀_apply] using this
  have hemb₀_in_ball4 : ∀ x : GeomReal m₀ T₀, f (emb₀ x) ∈ ballM 4 := by
    intro x
    obtain ⟨t₀, ht₀, hsupp⟩ := x.2.2.2
    have ht : t₀.image ι₀ ∈ T_in := (hT₀_mem_iff t₀).mp ht₀
    have ht_sub := (Finset.mem_filter.mp ht).2
    apply ht_sub
    refine ⟨emb₀ x, fun u hu => ?_, rfl⟩
    by_cases huV : u ∈ V_in
    · simp only [emb₀, push₀, huV, ↓reduceDIte] at hu
      exact Finset.mem_image.mpr ⟨eIn.symm ⟨u, huV⟩, hsupp _ hu, by simp [ι₀]⟩
    · simp [emb₀, push₀, huV] at hu
  -- Define g : GeomReal m₀ T₀ → E2 via φ ∘ f ∘ emb₀
  let g : GeomReal m₀ T₀ → E2 := fun x => φ ⟨f (emb₀ x), hballM_sub_U 4 (hemb₀_in_ball4 x)⟩
  have hg_cont : Continuous g :=
    φ.continuous.comp ((hsub.2.1.continuous.comp hemb₀_cont).subtype_mk _)
  have hg_inj : Function.Injective g := fun x y hxy =>
    hemb₀_inj (hsub.2.1.injective (congrArg Subtype.val (φ.injective hxy)))
  have : CompactSpace (GeomReal m₀ T₀) := isCompact_geomReal m₀ T₀
  have hg_emb : Topology.IsEmbedding g := (hg_cont.isClosedEmbedding hg_inj).isEmbedding
  -- Step 2: Apply H2 (Planar Taming) to (m₀, T₀, g)
  obtain ⟨h, p, hp_eq⟩ := h2 m₀ T₀ g hT₀_card hg_emb
  let A : Set E2 := h '' Metric.closedBall (0 : E2) 1
  let W : Set E2 := h '' Metric.ball (0 : E2) 2
  let W' : Set E2 := h '' Metric.ball (0 : E2) 3
  have hA_comp : IsCompact A := (isCompact_closedBall (0 : E2) 1).image h.continuous
  have hW_open : IsOpen W := h.isOpenMap _ Metric.isOpen_ball
  have hW'_open : IsOpen W' := h.isOpenMap _ Metric.isOpen_ball
  have hAW : A ⊆ W := image_mono (Metric.closedBall_subset_ball (by norm_num))
  have hWW' : closure W ⊆ W' := by
    rw [← h.image_closure]
    exact image_mono (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)))
  have hemb₀_vertex : ∀ v : Fin m₀,
      emb₀ (vertexPoint v (hT₀_cover v)) =
      vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v)) := by
    intro v
    apply Subtype.ext
    ext u
    dsimp [emb₀, push₀, vertexPoint]
    by_cases huV : u ∈ V_in
    · simp only [huV, ↓reduceDIte]
      by_cases h1 : eIn.symm ⟨u, huV⟩ = v
      · have h2 : u = ι₀ v := by
          have := congrArg (fun z => (eIn z).1) h1
          simpa [ι₀] using this
        rw [if_pos h1, if_pos h2]
      · have h2 : u ≠ ι₀ v := by
          intro heq
          apply h1
          apply eIn.injective
          apply Subtype.ext
          simpa [ι₀] using heq
        rw [if_neg h1, if_neg h2]
    · have h2 : u ≠ ι₀ v := fun heq => huV (heq ▸ (eIn v).2)
      simp only [huV, ↓reduceDIte, if_neg h2]
  have hp_val : ∀ v : Fin m₀, p v = h (φ ⟨f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))),
      hballM_sub_U 4 (hemb₀_vertex v ▸ hemb₀_in_ball4 (vertexPoint v (hT₀_cover v)))⟩) := by
    intro v
    have h1 := hp_eq (vertexPoint v (hT₀_cover v))
    rw [affineMap_vertexPoint] at h1
    rw [← h1]
    congr 1
    exact congrArg φ (Subtype.ext (congrArg f (hemb₀_vertex v)))
  have hp_inj : Function.Injective (affineMap (T := T₀) p) := by
    intro x y hxy
    rw [← hp_eq x, ← hp_eq y] at hxy
    exact hg_inj (h.injective hxy)
  -- Helper: p v ∈ W' ↔ f (vertexPoint (ι₀ v)) ∈ ballM 3
  have hp_mem_W'_iff : ∀ v : Fin m₀, p v ∈ W' ↔
      f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))) ∈ ballM 3 := by
    intro v
    rw [hp_val v]
    simp only [W', ballM, mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzeq := h.injective heq
      refine ⟨⟨f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))),
        hballM_sub_U 4 (hemb₀_vertex v ▸ hemb₀_in_ball4 (vertexPoint v (hT₀_cover v)))⟩, ?_, rfl⟩
      rw [← hzeq]; exact hz
    · rintro ⟨z, hz, hzeq⟩
      refine ⟨φ z, hz, ?_⟩
      congr 2
      exact Subtype.ext hzeq
  -- Verify star condition inside W' for T₀
  have hT₀_star_W' : ∀ v : Fin m₀, p v ∈ W' → IsInteriorVertex T₀ v ∨ IsBoundaryVertex T₀ v := by
    intro v hvW'
    have hfv3 : f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))) ∈ ballM 3 :=
      (hp_mem_W'_iff v).mp hvW'
    have hstar : ∀ t : Finset (Fin m), (t ∈ T ∧ ι₀ v ∈ t) ↔
        ∃ t₀ : Finset (Fin m₀), (t₀ ∈ T₀ ∧ v ∈ t₀) ∧ t = t₀.image ι₀ := by
      intro t
      constructor
      · rintro ⟨htT, hvt⟩
        have ht_in : t ∈ T_in := by
          by_contra hnot
          have ht_out : t ∈ T_out := Finset.mem_sdiff.mpr ⟨htT, hnot⟩
          have hdisj := hT_out_disj3 t ht_out
          have hmem : f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))) ∈
              f '' simplexSet t := by
            refine ⟨vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v)), fun a ha => ?_, rfl⟩
            have : a = ι₀ v := by by_contra hne; simp [vertexPoint, hne] at ha
            exact this ▸ hvt
          exact Set.disjoint_left.mp hdisj hmem (hball_sub_cball 3 hfv3)
        refine ⟨Finset.univ.filter (fun w : Fin m₀ => ι₀ w ∈ t),
          ⟨Finset.mem_image_of_mem _ ht_in, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvt⟩⟩,
          (hT₀_img t ht_in).symm⟩
      · rintro ⟨t₀, ⟨ht₀, hvt₀⟩, rfl⟩
        exact ⟨(Finset.mem_filter.mp ((hT₀_mem_iff t₀).mp ht₀)).1, Finset.mem_image_of_mem _ hvt₀⟩
    rcases hsub.1.2 (ι₀ v) with hi | hb
    · exact Or.inl ((isInteriorVertex_iff_of_star_eq ι₀ hι₀_inj v hstar).mpr hi)
    · exact Or.inr ((isBoundaryVertex_iff_of_star_eq ι₀ hι₀_inj v hstar).mpr hb)
  -- Verify disjointness from W when a triangle of T₀ has a vertex outside W'
  have hT₀_disj_W : ∀ t₀ ∈ T₀, (∃ v ∈ t₀, p v ∉ W') →
      Disjoint (affineMap (T := T₀) p '' simplexSet (T := T₀) t₀) W := by
    intro t₀ ht₀ ⟨v, hvt₀, hvnot⟩
    have ht_in : t₀.image ι₀ ∈ T_in := (hT₀_mem_iff t₀).mp ht₀
    have htT : t₀.image ι₀ ∈ T := (Finset.mem_filter.mp ht_in).1
    have hvnot3 : f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))) ∉ ballM 3 :=
      fun h => hvnot ((hp_mem_W'_iff v).mpr h)
    have hfv_mem : f (vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v))) ∈
        f '' simplexSet (t₀.image ι₀) := by
      refine ⟨vertexPoint (ι₀ v) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ v)), fun a ha => ?_, rfl⟩
      have : a = ι₀ v := by by_contra hne; simp [vertexPoint, hne] at ha
      exact this ▸ Finset.mem_image_of_mem _ hvt₀
    have ht_disj2 : Disjoint (f '' simplexSet (t₀.image ι₀)) (ballM 2) := by
      obtain ⟨i, hi⟩ := hmesh (t₀.image ι₀) htT
      fin_cases i
      · exact absurd (hballM_mono (by norm_num : (2 : ℝ) ≤ 3) (hi hfv_mem)) hvnot3
      · exact absurd (hi hfv_mem).1 hvnot3
      · exact Set.disjoint_left.mpr fun y hy hy2 => (hi hy).2 (hball_sub_cball 2 hy2)
      · exact Set.disjoint_left.mpr fun y hy hy2 =>
          (hi hy) (hball_sub_cball 3 (hballM_mono (by norm_num : (2 : ℝ) ≤ 3) hy2))
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ hyW
    rw [← hp_eq x] at hyW
    obtain ⟨z, hz, hzeq⟩ := hyW
    have hgx : g x = z := h.injective hzeq.symm
    have hfx2 : f (emb₀ x) ∈ ballM 2 := by
      refine ⟨⟨f (emb₀ x), hballM_sub_U 4 (hemb₀_in_ball4 x)⟩, ?_, rfl⟩
      change g x ∈ Metric.ball 0 2
      rw [hgx]; exact hz
    have hfx_simp : f (emb₀ x) ∈ f '' simplexSet (t₀.image ι₀) := by
      refine ⟨emb₀ x, fun u hu => ?_, rfl⟩
      by_cases huV : u ∈ V_in
      · simp only [emb₀, push₀, huV, ↓reduceDIte] at hu
        exact Finset.mem_image.mpr ⟨eIn.symm ⟨u, huV⟩, hx _ hu, by simp [ι₀]⟩
      · simp [emb₀, push₀, huV] at hu
    exact Set.disjoint_left.mp ht_disj2 hfx_simp hfx2
  -- Step 3: Apply H3 (PL Enlargement in E2)
  obtain ⟨m₁, hm, T₁, p₁, hT₁_card, hT₁_cover, hp₁_ext, hp₁_inj, hcov_sub, hsub_cov,
    hnew_W', hkeep_out, hfrom_out, hT₁_star_W'⟩ :=
    h3 m₀ T₀ p A W W' hT₀_card hT₀_cover hp_inj hA_comp hW_open hW'_open hAW hWW'
      hT₀_star_W' hT₀_disj_W
  -- Step 4: Glue T_out and T₁ along Fin V_only_out.card ⊕ Fin m₁ ≃ Fin m'
  let k_out : ℕ := V_only_out.card
  let eOut : Fin k_out ≃ ↥V_only_out := (V_only_out.equivFin).symm
  let m' : ℕ := k_out + m₁
  let eSum : Fin k_out ⊕ Fin m₁ ≃ Fin m' := finSumFinEquiv
  let ι_new : Fin m₁ → Fin m' := fun v => eSum (Sum.inr v)
  have hι_new_inj : Function.Injective ι_new := eSum.injective.comp Sum.inr_injective
  let ι_old : Fin m → Fin m' := fun u =>
    if hu : u ∈ V_in then ι_new (Fin.castLE hm (eIn.symm ⟨u, hu⟩))
    else eSum (Sum.inl (eOut.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩))
  have hι_old_inj : Function.Injective ι_old := by
    intro u₁ u₂ heq
    dsimp [ι_old] at heq
    split_ifs at heq with h1 h2 h2
    · have h3 := Fin.castLE_injective hm (hι_new_inj heq)
      have h4 := eIn.symm.injective h3
      exact congrArg Subtype.val h4
    · exact absurd (eSum.injective heq) (by simp)
    · exact absurd (eSum.injective heq) (by simp)
    · have h3 := Sum.inl_injective (eSum.injective heq)
      have h4 := eOut.symm.injective h3
      exact congrArg Subtype.val h4
  have hι_compat : ∀ v : Fin m₀, ι_old (ι₀ v) = ι_new (Fin.castLE hm v) := by
    intro v
    have hv : ι₀ v ∈ V_in := (eIn v).2
    simp only [ι_old, hv, ↓reduceDIte]
    have : (⟨ι₀ v, hv⟩ : ↥V_in) = eIn v := Subtype.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hι_old_new_eq : ∀ (u : Fin m) (v : Fin m₁),
      ι_old u = ι_new v ↔ ∃ w : Fin m₀, u = ι₀ w ∧ v = Fin.castLE hm w := by
    intro u v
    constructor
    · intro heq
      dsimp [ι_old] at heq
      split_ifs at heq with hu
      · refine ⟨eIn.symm ⟨u, hu⟩, by simp [ι₀], (hι_new_inj heq).symm⟩
      · exact absurd (eSum.injective heq) (by simp)
    · rintro ⟨w, rfl, rfl⟩
      exact hι_compat w
  let T' : Finset (Finset (Fin m')) :=
    T_out.image (Finset.image ι_old) ∪ T₁.image (Finset.image ι_new)
  have hT'_card : ∀ t' ∈ T', t'.card = 3 := by
    intro t' ht'
    rcases Finset.mem_union.mp ht' with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
      rw [Finset.card_image_of_injective t hι_old_inj]
      exact hsub.1.1 t (Finset.mem_sdiff.mp ht).1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.card_image_of_injective t hι_new_inj]
      exact hT₁_card t ht
  -- Key property: every vertex of T_out that lies in V_in maps outside W'
  have hout_not_W' : ∀ (w : Fin m₀), (∃ t ∈ T_out, ι₀ w ∈ t) → p w ∉ W' := by
    intro w ⟨t, ht, hwt⟩ hpW'
    have hf3 := (hp_mem_W'_iff w).mp hpW'
    have hmem : f (vertexPoint (ι₀ w) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ w))) ∈
        f '' simplexSet t := by
      refine ⟨vertexPoint (ι₀ w) (exists_mem_of_isSurfaceComplex hsub.1 (ι₀ w)), fun a ha => ?_, rfl⟩
      have : a = ι₀ w := by by_contra hne; simp [vertexPoint, hne] at ha
      exact this ▸ hwt
    exact Set.disjoint_left.mp (hT_out_disj3 t ht) hmem (hball_sub_cball 3 hf3)
  -- Key property: every point in range (affineMap p₁) maps into U via φ.symm ∘ h.symm
  let g₁ : GeomReal m₁ T₁ → M := fun x => (φ.symm (h.symm (affineMap p₁ x))).1
  have hg₁_cont : Continuous g₁ :=
    continuous_subtype_val.comp (φ.symm.continuous.comp (h.symm.continuous.comp (continuous_affineMap p₁)))
  have hg₁_inj : Function.Injective g₁ := fun x y hxy =>
    hp₁_inj (h.symm.injective (φ.symm.injective (Subtype.ext hxy)))
  have hg₁_sub : Set.range g₁ ⊆ Set.range f ∪ ballM 2 := by
    rintro y ⟨x, rfl⟩
    have hmem := hsub_cov (mem_range_self x)
    rcases hmem with ⟨z, hz⟩ | hW
    · left
      have hz' : affineMap p₁ x = h (g z) := by rw [← hz, hp_eq z]
      have hge : g₁ x = f (emb₀ z) := by
        dsimp [g₁]
        rw [hz', Homeomorph.symm_apply_apply]
        dsimp [g]
        rw [Homeomorph.symm_apply_apply]
      exact ⟨emb₀ z, hge.symm⟩
    · right
      obtain ⟨z, hz, hzeq⟩ := hW
      refine ⟨φ.symm z, by simpa using hz, ?_⟩
      dsimp [g₁]
      rw [← hzeq, Homeomorph.symm_apply_apply]
  -- Define pullbacks from C_out and C_in
  let C_out : Set (GeomReal m' T') :=
    ⋃ t ∈ (T_out : Set (Finset (Fin m))), simplexSet (T := T') (t.image ι_old)
  let C_in : Set (GeomReal m' T') :=
    ⋃ t ∈ (T₁ : Set (Finset (Fin m₁))), simplexSet (T := T') (t.image ι_new)
  have hCout_closed : IsClosed C_out :=
    T_out.finite_toSet.isClosed_biUnion fun t _ => isClosed_simplexSet _
  have hCin_closed : IsClosed C_in :=
    T₁.finite_toSet.isClosed_biUnion fun t _ => isClosed_simplexSet _
  have hC_cover : C_out ∪ C_in = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, C_out, C_in, mem_iUnion, Finset.mem_coe]
    obtain ⟨t', ht', hsupp⟩ := x.2.2.2
    rcases Finset.mem_union.mp ht' with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
      exact Or.inl ⟨t, ht, hsupp⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inr ⟨t, ht, hsupp⟩
  -- Pullback map on C_out and C_in
  have hpull_old_mem : ∀ x : GeomReal m' T', x ∈ C_out →
      (∀ u, 0 ≤ x.1 (ι_old u)) ∧ (∑ u : Fin m, x.1 (ι_old u) = 1) ∧
      ∃ t ∈ T, ∀ u, x.1 (ι_old u) ≠ 0 → u ∈ t := by
    intro x hx
    simp only [C_out, mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨t, ht, hsupp⟩ := hx
    refine ⟨fun u => x.2.1 (ι_old u), ?_, t, (Finset.mem_sdiff.mp ht).1, fun u hu => ?_⟩
    · rw [← Finset.sum_image (f := x.1) (g := ι_old) (fun a _ b _ h => hι_old_inj h)]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans x.2.2.1
      intro w _ hw
      by_contra hne
      have hmem := hsupp w hne
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hmem
      exact hw (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    · obtain ⟨u', hu't, heq⟩ := Finset.mem_image.mp (hsupp (ι_old u) hu)
      exact (hι_old_inj heq) ▸ hu't
  have hpull_new_mem : ∀ x : GeomReal m' T', x ∈ C_in →
      (∀ v, 0 ≤ x.1 (ι_new v)) ∧ (∑ v : Fin m₁, x.1 (ι_new v) = 1) ∧
      ∃ t ∈ T₁, ∀ v, x.1 (ι_new v) ≠ 0 → v ∈ t := by
    intro x hx
    simp only [C_in, mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨t, ht, hsupp⟩ := hx
    refine ⟨fun v => x.2.1 (ι_new v), ?_, t, ht, fun v hv => ?_⟩
    · rw [← Finset.sum_image (f := x.1) (g := ι_new) (fun a _ b _ h => hι_new_inj h)]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans x.2.2.1
      intro w _ hw
      by_contra hne
      have hmem := hsupp w hne
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
      exact hw (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    · obtain ⟨v', hv't, heq⟩ := Finset.mem_image.mp (hsupp (ι_new v) hv)
      exact (hι_new_inj heq) ▸ hv't
  -- Agreement on C_out ∩ C_in
  have hagree : ∀ (x : GeomReal m' T') (ho : x ∈ C_out) (hi : x ∈ C_in),
      f ⟨fun u => x.1 (ι_old u), hpull_old_mem x ho⟩ =
      g₁ ⟨fun v => x.1 (ι_new v), hpull_new_mem x hi⟩ := by
    intro x ho hi
    simp only [C_out, mem_iUnion, Finset.mem_coe] at ho
    simp only [C_in, mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨t_out, ht_out, hsupp_out⟩ := ho
    obtain ⟨t₁, ht₁, hsupp_in⟩ := hi
    -- x has some nonzero coordinate w
    have hex_nz : ∃ w : Fin m', x.1 w ≠ 0 := by
      by_contra h0
      push Not at h0
      have : ∑ w : Fin m', x.1 w = 0 := Finset.sum_eq_zero fun w _ => h0 w
      linarith [x.2.2.1]
    obtain ⟨w₀, hw₀⟩ := hex_nz
    obtain ⟨u₀, hu₀_t, rfl⟩ := Finset.mem_image.mp (hsupp_out w₀ hw₀)
    obtain ⟨v₀, hv₀_t, heq₀⟩ := Finset.mem_image.mp (hsupp_in (ι_old u₀) hw₀)
    obtain ⟨w₀', rfl, rfl⟩ := (hι_old_new_eq u₀ v₀).mp heq₀.symm
    have hp_notW' : p₁ (Fin.castLE hm w₀') ∉ W' := by
      rw [hp₁_ext w₀']
      exact hout_not_W' w₀' ⟨t_out, ht_out, hu₀_t⟩
    obtain ⟨t₀, ht₀, rfl⟩ := hfrom_out t₁ ht₁ ⟨Fin.castLE hm w₀', hv₀_t, hp_notW'⟩
    -- Build x₀ : GeomReal m₀ T₀ with x₀ w = x.1 (ι_old (ι₀ w))
    let x₀ : GeomReal m₀ T₀ :=
      ⟨fun w => x.1 (ι_new (Fin.castLE hm w)),
        fun w => x.2.1 _,
        by
          have h1 := (hpull_new_mem x (mem_iUnion.mpr ⟨t₀.image (Fin.castLE hm),
            mem_iUnion.mpr ⟨ht₁, hsupp_in⟩⟩)).2.1
          rw [← Finset.sum_image (f := fun v => x.1 (ι_new v)) (g := Fin.castLE hm)
            (fun a _ b _ h => Fin.castLE_injective hm h)]
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans h1
          intro v _ hv
          by_contra hne
          have hmem := hsupp_in (ι_new v) hne
          obtain ⟨v', hv't, heq⟩ := Finset.mem_image.mp hmem
          have hv' : v = v' := hι_new_inj heq.symm
          subst hv'
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv't
          exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ w)),
        ⟨t₀, ht₀, fun w hw => by
          have hmem := hsupp_in (ι_new (Fin.castLE hm w)) hw
          obtain ⟨v', hv't, heq⟩ := Finset.mem_image.mp hmem
          have hv' : Fin.castLE hm w = v' := hι_new_inj heq.symm
          obtain ⟨w', hw', heq'⟩ := Finset.mem_image.mp (hv' ▸ hv't)
          exact (Fin.castLE_injective hm heq') ▸ hw'⟩⟩
    have hfold : (⟨fun u => x.1 (ι_old u), hpull_old_mem x (mem_iUnion.mpr ⟨t_out,
        mem_iUnion.mpr ⟨ht_out, hsupp_out⟩⟩)⟩ : GeomReal m T) = emb₀ x₀ := by
      apply Subtype.ext
      ext u
      dsimp [emb₀, push₀, x₀]
      by_cases huV : u ∈ V_in
      · simp only [huV, ↓reduceDIte]
        have hEq : ι_old u = ι_new (Fin.castLE hm (eIn.symm ⟨u, huV⟩)) := by
          simp [ι_old, huV]
        rw [hEq]
      · simp only [huV, ↓reduceDIte]
        by_contra hne
        have hmem := hsupp_in (ι_old u) hne
        obtain ⟨v', _, heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨w, rfl, _⟩ := (hι_old_new_eq u v').mp heq.symm
        exact huV (eIn w).2
    have haff_eq : affineMap p₁ ⟨fun v => x.1 (ι_new v),
        hpull_new_mem x (mem_iUnion.mpr ⟨t₀.image (Fin.castLE hm),
          mem_iUnion.mpr ⟨ht₁, hsupp_in⟩⟩)⟩ = affineMap p x₀ := by
      unfold affineMap
      dsimp only
      symm
      refine (Finset.sum_congr rfl fun w _ =>
        show x₀.1 w • p w = x.1 (ι_new (Fin.castLE hm w)) • p₁ (Fin.castLE hm w) by
          simp [x₀, hp₁_ext w]).trans ?_
      rw [← Finset.sum_image (f := fun v => x.1 (ι_new v) • p₁ v) (g := Fin.castLE hm)
        (fun a _ b _ h => Fin.castLE_injective hm h)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have hzero : x.1 (ι_new v) = 0 := by
        by_contra hne
        have hmem := hsupp_in (ι_new v) hne
        obtain ⟨v', hv't, heq⟩ := Finset.mem_image.mp hmem
        have hv' : v = v' := hι_new_inj heq.symm
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (hv' ▸ hv't)
        exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      simp [hzero]
    rw [hfold]
    dsimp [g₁]
    rw [haff_eq, ← hp_eq x₀, Homeomorph.symm_apply_apply]
    dsimp [g]
    rw [Homeomorph.symm_apply_apply]
  -- Define f' : GeomReal m' T' → M
  let f' : GeomReal m' T' → M := fun x =>
    if ho : x ∈ C_out then f ⟨fun u => x.1 (ι_old u), hpull_old_mem x ho⟩
    else g₁ ⟨fun v => x.1 (ι_new v), hpull_new_mem x (by
      have := hC_cover ▸ mem_univ x
      exact (mem_union _ _ _).mp this |>.resolve_left ho)⟩
  have hf'_out : ∀ (x : GeomReal m' T') (ho : x ∈ C_out),
      f' x = f ⟨fun u => x.1 (ι_old u), hpull_old_mem x ho⟩ := fun x ho => dif_pos ho
  have hf'_in : ∀ (x : GeomReal m' T') (hi : x ∈ C_in),
      f' x = g₁ ⟨fun v => x.1 (ι_new v), hpull_new_mem x hi⟩ := by
    intro x hi
    dsimp only [f']
    by_cases ho : x ∈ C_out
    · rw [dif_pos ho, hagree x ho hi]
    · exact dif_neg ho
  -- Continuity of f' via closed pasting lemma
  have hf'_cont : Continuous f' := by
    rw [← continuousOn_univ, ← hC_cover]
    apply ContinuousOn.union_of_isClosed _ _ hCout_closed hCin_closed
    · have hcont_sub : Continuous (fun x : ↥C_out => f ⟨fun u => x.1.1 (ι_old u), hpull_old_mem x.1 x.2⟩) := by
        refine hsub.2.1.continuous.comp (Continuous.subtype_mk (continuous_pi fun u => ?_) _)
        exact (continuous_apply (ι_old u)).comp
          (continuous_subtype_val.comp (continuous_subtype_val : Continuous (fun x : ↥C_out => x.1)))
      rw [continuousOn_iff_continuous_restrict]
      exact hcont_sub.congr fun x => (hf'_out x.1 x.2).symm
    · have hcont_sub : Continuous (fun x : ↥C_in => g₁ ⟨fun v => x.1.1 (ι_new v), hpull_new_mem x.1 x.2⟩) := by
        refine hg₁_cont.comp (Continuous.subtype_mk (continuous_pi fun v => ?_) _)
        exact (continuous_apply (ι_new v)).comp
          (continuous_subtype_val.comp (continuous_subtype_val : Continuous (fun x : ↥C_in => x.1)))
      rw [continuousOn_iff_continuous_restrict]
      exact hcont_sub.congr fun x => (hf'_in x.1 x.2).symm
  -- Injectivity of f'
  have hf'_inj : Function.Injective f' := by
    have hcross : ∀ (x y : GeomReal m' T'), x ∈ C_out → y ∈ C_in → f' x = f' y → x = y := by
      intro x y hx hy hxy
      rw [hf'_out x hx, hf'_in y hy] at hxy
      let x_old : GeomReal m T := ⟨fun u => x.1 (ι_old u), hpull_old_mem x hx⟩
      let y_new : GeomReal m₁ T₁ := ⟨fun v => y.1 (ι_new v), hpull_new_mem y hy⟩
      -- f x_old lies outside cballM 3
      have hx_not3 : f x_old ∉ cballM 3 := by
        simp only [C_out, mem_iUnion, Finset.mem_coe] at hx
        obtain ⟨t, ht, hsupp⟩ := hx
        have hx_simp : f x_old ∈ f '' simplexSet t := by
          refine ⟨x_old, fun u hu => ?_, rfl⟩
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsupp (ι_old u) hu)
          exact (hι_old_inj heq) ▸ hu'
        exact Set.disjoint_left.mp (hT_out_disj3 t ht) hx_simp
      -- g₁ y_new = f x_old cannot lie in ballM 2, so affineMap p₁ y_new ∈ range (affineMap p)
      have hy_in_p : affineMap p₁ y_new ∈ Set.range (affineMap (T := T₀) p) := by
        rcases hsub_cov (mem_range_self y_new) with h1 | h2
        · exact h1
        · exfalso
          obtain ⟨z, hz, hzeq⟩ := h2
          have hgy2 : g₁ y_new ∈ ballM 2 := by
            refine ⟨φ.symm z, by simpa using hz, ?_⟩
            dsimp [g₁]
            rw [← hzeq, Homeomorph.symm_apply_apply]
          exact hx_not3 (hball_sub_cball 3 (hballM_mono (by norm_num : (2 : ℝ) ≤ 3) (hxy ▸ hgy2)))
      obtain ⟨z₀, hz₀⟩ := hy_in_p
      -- Show f x_old = f (emb₀ z₀), hence x_old = emb₀ z₀
      have hgz₀ : g₁ y_new = f (emb₀ z₀) := by
        dsimp [g₁]
        rw [← hz₀, ← hp_eq z₀, Homeomorph.symm_apply_apply]
        dsimp [g]
        rw [Homeomorph.symm_apply_apply]
      have hx_eq_z₀ : x_old = emb₀ z₀ := hsub.2.1.injective (hxy.trans hgz₀)
      -- Every vertex in support of z₀ belongs to T_out, so t₀ containing supp z₀ has vertex outside W'
      obtain ⟨t₀, ht₀, hz₀_supp⟩ := z₀.2.2.2
      have hex_nz : ∃ w : Fin m₀, z₀.1 w ≠ 0 := by
        by_contra h0
        push Not at h0
        have : ∑ w : Fin m₀, z₀.1 w = 0 := Finset.sum_eq_zero fun w _ => h0 w
        linarith [z₀.2.2.1]
      obtain ⟨w₀, hw₀⟩ := hex_nz
      simp only [C_out, mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨t_out, ht_out, hx_supp⟩ := hx
      have hw₀_out : ι₀ w₀ ∈ t_out := by
        have h1 : x_old.1 (ι₀ w₀) ≠ 0 := by
          rw [hx_eq_z₀]
          simpa [emb₀, hpush₀_apply] using hw₀
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hx_supp (ι_old (ι₀ w₀)) h1)
        exact (hι_old_inj heq) ▸ hu'
      have ht₀_lift : t₀.image (Fin.castLE hm) ∈ T₁ :=
        hkeep_out t₀ ht₀ ⟨w₀, hz₀_supp w₀ hw₀, hout_not_W' w₀ ⟨t_out, ht_out, hw₀_out⟩⟩
      -- Lift z₀ to z₁ : GeomReal m₁ T₁
      let z₁ : GeomReal m₁ T₁ :=
        ⟨fun v => if hv : v.val < m₀ then z₀.1 ⟨v.val, hv⟩ else 0,
          fun v => by dsimp only; split_ifs; exact z₀.2.1 _; exact le_rfl,
          by
            have h1 : ∑ v : Fin m₁, (if hv : v.val < m₀ then z₀.1 ⟨v.val, hv⟩ else 0) =
                ∑ v ∈ Finset.univ.image (Fin.castLE hm), (if hv : v.val < m₀ then z₀.1 ⟨v.val, hv⟩ else 0) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro v _ hv
              by_cases hlt : v.val < m₀
              · exfalso
                exact hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              · simp [hlt]
            rw [h1, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)]
            simpa using z₀.2.2.1,
          ⟨t₀.image (Fin.castLE hm), ht₀_lift, fun v hv => by
            by_cases hlt : v.val < m₀
            · simp only [hlt, ↓reduceDIte] at hv
              exact Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, hz₀_supp _ hv, Fin.ext rfl⟩
            · simp [hlt] at hv⟩⟩
      have haff_z₁ : affineMap p₁ z₁ = affineMap p z₀ := by
        unfold affineMap
        have h1 : ∑ v : Fin m₁, z₁.1 v • p₁ v =
            ∑ v ∈ Finset.univ.image (Fin.castLE hm), z₁.1 v • p₁ v := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          by_cases hlt : v.val < m₀
          · exfalso
            exact hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          · simp [z₁, hlt]
        rw [h1, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)]
        exact Finset.sum_congr rfl fun w _ => by
          simp [z₁, hp₁_ext w]
      have hy_eq_z₁ : y_new = z₁ := hp₁_inj (hz₀.symm.trans haff_z₁.symm)
      -- Now x and y have identical coordinates everywhere on Fin m'
      apply Subtype.ext
      ext a
      obtain ⟨s, rfl⟩ := eSum.surjective a
      rcases s with i_out | v₁
      · -- a = eSum (Sum.inl i_out), outside range ι_new, so y.1 a = 0; also outside V_in, so x.1 a = 0
        have hy0 : y.1 (eSum (Sum.inl i_out)) = 0 := by
          by_contra hne
          simp only [C_in, mem_iUnion, Finset.mem_coe] at hy
          obtain ⟨t₁, _, hy_supp⟩ := hy
          obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (hy_supp _ hne)
          exact absurd (eSum.injective heq) (by simp)
        have hx0 : x.1 (eSum (Sum.inl i_out)) = 0 := by
          have hu_eq : ι_old (eOut i_out).1 = eSum (Sum.inl i_out) := by
            have hnot : (eOut i_out).1 ∉ V_in := (Finset.mem_sdiff.mp (eOut i_out).2).2
            simp only [ι_old, hnot, ↓reduceDIte]
            congr 2
            have : (⟨(eOut i_out).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ : ↥V_only_out) =
                eOut i_out := Subtype.ext rfl
            rw [this, Equiv.symm_apply_apply]
          rw [← hu_eq]
          change x_old.1 (eOut i_out).1 = 0
          rw [hx_eq_z₀]
          have hnot : (eOut i_out).1 ∉ V_in := (Finset.mem_sdiff.mp (eOut i_out).2).2
          simp [emb₀, push₀, hnot]
        rw [hx0, hy0]
      · -- a = eSum (Sum.inr v₁) = ι_new v₁
        change x.1 (ι_new v₁) = y_new.1 v₁
        rw [hy_eq_z₁]
        by_cases hlt : v₁.val < m₀
        · let w : Fin m₀ := ⟨v₁.val, hlt⟩
          have hv1 : v₁ = Fin.castLE hm w := Fin.ext rfl
          rw [hv1, ← hι_compat w]
          change x_old.1 (ι₀ w) = z₁.1 (Fin.castLE hm w)
          rw [hx_eq_z₀]
          dsimp only [emb₀, z₁]
          rw [hpush₀_apply, dif_pos (show (Fin.castLE hm w).val < m₀ from w.isLt)]
          rfl
        · have hx0 : x.1 (ι_new v₁) = 0 := by
            by_contra hne
            obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (hx_supp (ι_new v₁) hne)
            obtain ⟨w, _, heq2⟩ := (hι_old_new_eq u v₁).mp heq
            have : v₁.val < m₀ := heq2 ▸ w.isLt
            exact hlt this
          simp [hx0, z₁, hlt]
    intro x y hxy
    have hx_cov := (mem_union _ _ _).mp (hC_cover ▸ mem_univ x)
    have hy_cov := (mem_union _ _ _).mp (hC_cover ▸ mem_univ y)
    rcases hx_cov with hxo | hxi <;> rcases hy_cov with hyo | hyi
    · rw [hf'_out x hxo, hf'_out y hyo] at hxy
      have heq := hsub.2.1.injective hxy
      apply Subtype.ext
      ext a
      by_cases ha : ∃ u : Fin m, ι_old u = a
      · obtain ⟨u, rfl⟩ := ha
        exact congrArg (fun z : GeomReal m T => z.1 u) heq
      · have hx0 : x.1 a = 0 := by
          by_contra hne
          simp only [C_out, mem_iUnion, Finset.mem_coe] at hxo
          obtain ⟨t, _, hsupp⟩ := hxo
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hsupp a hne)
          exact ha ⟨u, hu⟩
        have hy0 : y.1 a = 0 := by
          by_contra hne
          simp only [C_out, mem_iUnion, Finset.mem_coe] at hyo
          obtain ⟨t, _, hsupp⟩ := hyo
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hsupp a hne)
          exact ha ⟨u, hu⟩
        rw [hx0, hy0]
    · exact hcross x y hxo hyi hxy
    · exact (hcross y x hyo hxi hxy.symm).symm
    · rw [hf'_in x hxi, hf'_in y hyi] at hxy
      have heq := hg₁_inj hxy
      apply Subtype.ext
      ext a
      by_cases ha : ∃ v : Fin m₁, ι_new v = a
      · obtain ⟨v, rfl⟩ := ha
        exact congrArg (fun z : GeomReal m₁ T₁ => z.1 v) heq
      · have hx0 : x.1 a = 0 := by
          by_contra hne
          simp only [C_in, mem_iUnion, Finset.mem_coe] at hxi
          obtain ⟨t, _, hsupp⟩ := hxi
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hsupp a hne)
          exact ha ⟨v, hv⟩
        have hy0 : y.1 a = 0 := by
          by_contra hne
          simp only [C_in, mem_iUnion, Finset.mem_coe] at hyi
          obtain ⟨t, _, hsupp⟩ := hyi
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hsupp a hne)
          exact ha ⟨v, hv⟩
        rw [hx0, hy0]
  have : CompactSpace (GeomReal m' T') := isCompact_geomReal m' T'
  have hf'_emb : Topology.IsEmbedding f' := (hf'_cont.isClosedEmbedding hf'_inj).isEmbedding
  -- Surface complex property for T'
  have hT'_surface : IsSurfaceComplex m' T' := by
    refine ⟨hT'_card, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := eSum.surjective a
    rcases s with i_out | v₁
    · -- Vertex only in T_out: star in T' equals lifted star in T
      let u : Fin m := (eOut i_out).1
      have hu_not_in : u ∉ V_in := (Finset.mem_sdiff.mp (eOut i_out).2).2
      have hu_eq : ι_old u = eSum (Sum.inl i_out) := by
        simp only [ι_old, hu_not_in, ↓reduceDIte]
        congr 2
        have : (⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_not_in⟩⟩ : ↥V_only_out) =
            eOut i_out := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [← hu_eq]
      have hstar : ∀ t' : Finset (Fin m'), (t' ∈ T' ∧ ι_old u ∈ t') ↔
          ∃ t : Finset (Fin m), (t ∈ T ∧ u ∈ t) ∧ t' = t.image ι_old := by
        intro t'
        constructor
        · rintro ⟨ht', hu'⟩
          rcases Finset.mem_union.mp ht' with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨u', hu't, heq⟩ := Finset.mem_image.mp hu'
            exact ⟨t, ⟨(Finset.mem_sdiff.mp ht).1, (hι_old_inj heq) ▸ hu't⟩, rfl⟩
          · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hu'
            obtain ⟨w, huw, _⟩ := (hι_old_new_eq u v).mp heq.symm
            rw [huw] at hu_not_in
            exact absurd (eIn w).2 hu_not_in
        · rintro ⟨t, ⟨htT, hut⟩, rfl⟩
          have ht_out : t ∈ T_out := by
            refine Finset.mem_sdiff.mpr ⟨htT, fun htin => hu_not_in ?_⟩
            exact Finset.mem_biUnion.mpr ⟨t, htin, hut⟩
          exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht_out),
            Finset.mem_image_of_mem _ hut⟩
      rcases hsub.1.2 u with hi | hb
      · exact Or.inl ((isInteriorVertex_iff_of_star_eq ι_old hι_old_inj u hstar).mp hi)
      · exact Or.inr ((isBoundaryVertex_iff_of_star_eq ι_old hι_old_inj u hstar).mp hb)
    · -- Vertex a = ι_new v₁
      change IsInteriorVertex T' (ι_new v₁) ∨ IsBoundaryVertex T' (ι_new v₁)
      by_cases hvW' : p₁ v₁ ∈ W'
      · -- Inside W': no triangle of T_out contains ι_new v₁, so star in T' equals lifted star in T₁
        have hstar : ∀ t' : Finset (Fin m'), (t' ∈ T' ∧ ι_new v₁ ∈ t') ↔
            ∃ t₁ : Finset (Fin m₁), (t₁ ∈ T₁ ∧ v₁ ∈ t₁) ∧ t' = t₁.image ι_new := by
          intro t'
          constructor
          · rintro ⟨ht', hv'⟩
            rcases Finset.mem_union.mp ht' with h1 | h2
            · obtain ⟨t_out, ht_out, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨u, hut, heq⟩ := Finset.mem_image.mp hv'
              obtain ⟨w, rfl, rfl⟩ := (hι_old_new_eq u v₁).mp heq
              rw [hp₁_ext w] at hvW'
              exact absurd hvW' (hout_not_W' w ⟨t_out, ht_out, hut⟩)
            · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h2
              obtain ⟨v', hv't, heq⟩ := Finset.mem_image.mp hv'
              exact ⟨t₁, ⟨ht₁, (hι_new_inj heq) ▸ hv't⟩, rfl⟩
          · rintro ⟨t₁, ⟨ht₁, hv₁⟩, rfl⟩
            exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₁),
              Finset.mem_image_of_mem _ hv₁⟩
        rcases hT₁_star_W' v₁ hvW' with hi | hb
        · exact Or.inl ((isInteriorVertex_iff_of_star_eq ι_new hι_new_inj v₁ hstar).mp hi)
        · exact Or.inr ((isBoundaryVertex_iff_of_star_eq ι_new hι_new_inj v₁ hstar).mp hb)
      · -- Outside W': v₁ must be an old vertex castLE w, and star in T' equals lifted star of ι₀ w in T
        have hv_lt : v₁.val < m₀ := by
          by_contra hge
          exact hvW' (hnew_W' v₁ (Nat.le_of_not_lt hge))
        let w : Fin m₀ := ⟨v₁.val, hv_lt⟩
        have hv1_eq : v₁ = Fin.castLE hm w := Fin.ext rfl
        rw [hv1_eq, ← hι_compat w]
        have hp_notW' : p w ∉ W' := by
          rw [← hp₁_ext w, ← hv1_eq]
          exact hvW'
        have hstar : ∀ t' : Finset (Fin m'), (t' ∈ T' ∧ ι_old (ι₀ w) ∈ t') ↔
            ∃ t : Finset (Fin m), (t ∈ T ∧ ι₀ w ∈ t) ∧ t' = t.image ι_old := by
          intro t'
          constructor
          · rintro ⟨ht', hw'⟩
            rcases Finset.mem_union.mp ht' with h1 | h2
            · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨u, hut, heq⟩ := Finset.mem_image.mp hw'
              exact ⟨t, ⟨(Finset.mem_sdiff.mp ht).1, (hι_old_inj heq) ▸ hut⟩, rfl⟩
            · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h2
              rw [hι_compat w] at hw'
              obtain ⟨v', hv't, heq⟩ := Finset.mem_image.mp hw'
              have hw_in : Fin.castLE hm w ∈ t₁ := (hι_new_inj heq) ▸ hv't
              obtain ⟨t₀, ht₀, rfl⟩ := hfrom_out t₁ ht₁ ⟨Fin.castLE hm w, hw_in, by rwa [hp₁_ext w]⟩
              have ht_in : t₀.image ι₀ ∈ T_in := (hT₀_mem_iff t₀).mp ht₀
              have hwt₀ : w ∈ t₀ := by
                obtain ⟨w', hw't, heq'⟩ := Finset.mem_image.mp hw_in
                exact (Fin.castLE_injective hm heq') ▸ hw't
              refine ⟨t₀.image ι₀, ⟨(Finset.mem_filter.mp ht_in).1, Finset.mem_image_of_mem _ hwt₀⟩, ?_⟩
              ext a
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
                exact ⟨ι₀ w', ⟨w', hw', rfl⟩, hι_compat w'⟩
              · rintro ⟨u, ⟨w', hw', rfl⟩, rfl⟩
                exact ⟨Fin.castLE hm w', ⟨w', hw', rfl⟩, (hι_compat w').symm⟩
          · rintro ⟨t, ⟨htT, hwt⟩, rfl⟩
            by_cases htin : t ∈ T_in
            · let t₀ : Finset (Fin m₀) := Finset.univ.filter (fun z : Fin m₀ => ι₀ z ∈ t)
              have ht₀ : t₀ ∈ T₀ := Finset.mem_image_of_mem _ htin
              have hwt₀ : w ∈ t₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩
              have ht₁ : t₀.image (Fin.castLE hm) ∈ T₁ :=
                hkeep_out t₀ ht₀ ⟨w, hwt₀, hp_notW'⟩
              have himg : t.image ι_old = (t₀.image (Fin.castLE hm)).image ι_new := by
                rw [← hT₀_img t htin]
                ext a
                simp only [Finset.mem_image]
                constructor
                · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
                  exact ⟨Fin.castLE hm z, ⟨z, hz, rfl⟩, (hι_compat z).symm⟩
                · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
                  exact ⟨ι₀ z, ⟨z, hz, rfl⟩, hι_compat z⟩
              rw [himg]
              exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₁),
                by rw [← himg]; exact Finset.mem_image_of_mem _ hwt⟩
            · have ht_out : t ∈ T_out := Finset.mem_sdiff.mpr ⟨htT, htin⟩
              exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht_out),
                Finset.mem_image_of_mem _ hwt⟩
        rcases hsub.1.2 (ι₀ w) with hi | hb
        · exact Or.inl ((isInteriorVertex_iff_of_star_eq ι_old hι_old_inj (ι₀ w) hstar).mp hi)
        · exact Or.inr ((isBoundaryVertex_iff_of_star_eq ι_old hι_old_inj (ι₀ w) hstar).mp hb)
  -- Coverage: Set.range f ∪ cballM 1 ⊆ Set.range f'
  have hrange_cov : Set.range f ∪ cballM 1 ⊆ Set.range f' := by
    -- Helper: lift any x_new : GeomReal m₁ T₁ into GeomReal m' T'
    have hlift_new : ∀ y : GeomReal m₁ T₁, g₁ y ∈ Set.range f' := by
      intro y
      let y' : GeomReal m' T' :=
        ⟨fun a => match eSum.symm a with | Sum.inl _ => 0 | Sum.inr v => y.1 v,
          fun a => by dsimp only; cases eSum.symm a with | inl _ => exact le_rfl | inr v => exact y.2.1 v,
          by
            rw [← eSum.sum_comp]
            simp [y.2.2.1],
          by
            obtain ⟨t₁, ht₁, hsupp⟩ := y.2.2.2
            refine ⟨t₁.image ι_new, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₁),
              fun a ha => ?_⟩
            obtain ⟨s, rfl⟩ := eSum.surjective a
            rcases s with i | v
            · simp at ha
            · simp only [Equiv.symm_apply_apply] at ha
              exact Finset.mem_image_of_mem _ (hsupp v ha)⟩
      have hy'_in : y' ∈ C_in := by
        obtain ⟨t₁, ht₁, hsupp⟩ := y.2.2.2
        simp only [C_in, mem_iUnion, Finset.mem_coe]
        refine ⟨t₁, ht₁, fun a ha => ?_⟩
        obtain ⟨s, rfl⟩ := eSum.surjective a
        rcases s with i | v
        · simp [y'] at ha
        · simp only [y', Equiv.symm_apply_apply] at ha
          exact Finset.mem_image_of_mem _ (hsupp v ha)
      refine ⟨y', ?_⟩
      rw [hf'_in y' hy'_in]
      congr 1
      apply Subtype.ext
      ext v
      simp [y', ι_new]
    rintro z (⟨x, rfl⟩ | hz1)
    · obtain ⟨t, htT, hsupp⟩ := x.2.2.2
      by_cases htin : t ∈ T_in
      · -- x lies in T_in, lift to x₀ : GeomReal m₀ T₀
        let t₀ : Finset (Fin m₀) := Finset.univ.filter (fun w : Fin m₀ => ι₀ w ∈ t)
        have ht₀ : t₀ ∈ T₀ := Finset.mem_image_of_mem _ htin
        let x₀ : GeomReal m₀ T₀ :=
          ⟨fun w => x.1 (ι₀ w), fun w => x.2.1 _,
            by
              rw [← Finset.sum_image (f := x.1) (g := ι₀) (fun a _ b _ h => hι₀_inj h)]
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans x.2.2.1
              intro u _ hu
              by_contra hne
              have hut : u ∈ t := hsupp u hne
              have huV : u ∈ V_in := Finset.mem_biUnion.mpr ⟨t, htin, hut⟩
              exact hu (Finset.mem_image.mpr ⟨eIn.symm ⟨u, huV⟩, Finset.mem_univ _, by simp [ι₀]⟩),
            ⟨t₀, ht₀, fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp (ι₀ w) hw⟩⟩⟩
        have hx_emb : emb₀ x₀ = x := by
          apply Subtype.ext
          ext u
          dsimp [emb₀, push₀, x₀]
          by_cases huV : u ∈ V_in
          · simp [huV, ι₀]
          · simp only [huV, ↓reduceDIte]
            by_contra hne
            exact huV (Finset.mem_biUnion.mpr ⟨t, htin, hsupp u (Ne.symm hne)⟩)
        have hmem : affineMap p x₀ ∈ Set.range (affineMap (T := T₁) p₁) :=
          hcov_sub (Or.inl (mem_range_self x₀))
        obtain ⟨y, hy⟩ := hmem
        have hgy : g₁ y = f x := by
          dsimp [g₁]
          rw [hy, ← hp_eq x₀, Homeomorph.symm_apply_apply]
          dsimp [g]
          rw [Homeomorph.symm_apply_apply]
          exact congrArg f hx_emb
        exact hgy ▸ hlift_new y
      · -- x lies in T_out, lift directly via ι_old
        have ht_out : t ∈ T_out := Finset.mem_sdiff.mpr ⟨htT, htin⟩
        let x' : GeomReal m' T' :=
          ⟨fun a => match eSum.symm a with
            | Sum.inl i => x.1 (eOut i).1
            | Sum.inr v => if hv : v.val < m₀ then x.1 (ι₀ ⟨v.val, hv⟩) else 0,
            fun a => by
              dsimp only
              cases eSum.symm a with
              | inl i => exact x.2.1 _
              | inr v => dsimp only; split_ifs; exact x.2.1 _; exact le_rfl,
            by
              rw [← eSum.sum_comp]
              simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
              have h1 : ∑ i : Fin k_out, x.1 (eOut i).1 = ∑ u ∈ V_only_out, x.1 u := by
                rw [← Finset.sum_coe_sort V_only_out]
                exact Fintype.sum_equiv eOut (fun i => x.1 (eOut i).1) (fun u : ↥V_only_out => x.1 u.1) (fun _ => rfl)
              have h2 : ∑ v : Fin m₁, (if hv : v.val < m₀ then x.1 (ι₀ ⟨v.val, hv⟩) else 0) =
                  ∑ u ∈ V_in, x.1 u := by
                have hsub1 : ∑ v : Fin m₁, (if hv : v.val < m₀ then x.1 (ι₀ ⟨v.val, hv⟩) else 0) =
                    ∑ v ∈ Finset.univ.image (Fin.castLE hm),
                      (if hv : v.val < m₀ then x.1 (ι₀ ⟨v.val, hv⟩) else 0) := by
                  symm
                  apply Finset.sum_subset (Finset.subset_univ _)
                  intro v _ hv
                  by_cases hlt : v.val < m₀
                  · exfalso
                    exact hv (Finset.mem_image.mpr ⟨⟨v.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  · simp [hlt]
                rw [hsub1, Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hm h)]
                have hVi : V_in = Finset.univ.image ι₀ := by
                  ext u
                  simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  constructor
                  · intro hu; exact ⟨eIn.symm ⟨u, hu⟩, by simp [ι₀]⟩
                  · rintro ⟨w, rfl⟩; exact (eIn w).2
                rw [hVi, Finset.sum_image (fun a _ b _ h => hι₀_inj h)]
                exact Finset.sum_congr rfl fun w _ => by simp [w.isLt]
              rw [h1, h2, ← Finset.sum_union (Finset.disjoint_sdiff.symm)]
              have hun : V_only_out ∪ V_in = Finset.univ := by
                ext u; simp [V_only_out]
              rw [hun]
              exact x.2.2.1,
            ⟨t.image ι_old, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht_out), fun a ha => by
              obtain ⟨s, rfl⟩ := eSum.surjective a
              rcases s with i | v
              · simp only [Equiv.symm_apply_apply] at ha
                have hu_not : (eOut i).1 ∉ V_in := (Finset.mem_sdiff.mp (eOut i).2).2
                refine Finset.mem_image.mpr ⟨(eOut i).1, hsupp _ ha, ?_⟩
                simp only [ι_old, hu_not, ↓reduceDIte]
                congr 2
                have : (⟨(eOut i).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_not⟩⟩ : ↥V_only_out) =
                    eOut i := Subtype.ext rfl
                rw [this, Equiv.symm_apply_apply]
              · simp only [Equiv.symm_apply_apply] at ha
                by_cases hlt : v.val < m₀
                · simp only [hlt, ↓reduceDIte] at ha
                  let w : Fin m₀ := ⟨v.val, hlt⟩
                  refine Finset.mem_image.mpr ⟨ι₀ w, hsupp _ ha, ?_⟩
                  rw [hι_compat w]
                  rfl
                · simp [hlt] at ha⟩⟩
        have hx'_out : x' ∈ C_out := by
          simp only [C_out, mem_iUnion, Finset.mem_coe]
          refine ⟨t, ht_out, fun a ha => ?_⟩
          obtain ⟨s, rfl⟩ := eSum.surjective a
          rcases s with i | v
          · simp only [x', Equiv.symm_apply_apply] at ha
            have hu_not : (eOut i).1 ∉ V_in := (Finset.mem_sdiff.mp (eOut i).2).2
            refine Finset.mem_image.mpr ⟨(eOut i).1, hsupp _ ha, ?_⟩
            simp only [ι_old, hu_not, ↓reduceDIte]
            congr 2
            have : (⟨(eOut i).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_not⟩⟩ : ↥V_only_out) =
                eOut i := Subtype.ext rfl
            rw [this, Equiv.symm_apply_apply]
          · simp only [x', Equiv.symm_apply_apply] at ha
            by_cases hlt : v.val < m₀
            · simp only [hlt, ↓reduceDIte] at ha
              let w : Fin m₀ := ⟨v.val, hlt⟩
              refine Finset.mem_image.mpr ⟨ι₀ w, hsupp _ ha, ?_⟩
              rw [hι_compat w]
              rfl
            · simp [hlt] at ha
        refine ⟨x', ?_⟩
        rw [hf'_out x' hx'_out]
        congr 1
        apply Subtype.ext
        ext u
        dsimp [x', ι_old]
        split_ifs with hu
        · simp [ι_new, ι₀]
        · simp
    · -- z ∈ cballM 1: h (φ z) ∈ A ⊆ range (affineMap p₁)
      obtain ⟨zU, hzU, rfl⟩ := hz1
      have hmem : h (φ zU) ∈ Set.range (affineMap (T := T₁) p₁) :=
        hcov_sub (Or.inr ⟨φ zU, hzU, rfl⟩)
      obtain ⟨y, hy⟩ := hmem
      have hgy : g₁ y = zU.1 := by
        dsimp [g₁]
        rw [hy, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact hgy ▸ hlift_new y
  -- Also record range f' ⊆ range f ∪ ballM 2
  have hrange_upper : Set.range f' ⊆ Set.range f ∪ ballM 2 := by
    rintro z ⟨x, rfl⟩
    by_cases ho : x ∈ C_out
    · rw [hf'_out x ho]
      exact Or.inl (mem_range_self _)
    · have hi : x ∈ C_in := (mem_union _ _ _).mp (hC_cover ▸ mem_univ x) |>.resolve_left ho
      rw [hf'_in x hi]
      exact hg₁_sub (mem_range_self _)
  -- Boundary-edge condition for (m', T', f')
  have hbdry : ∀ (e : Finset (Fin m')), IsBoundaryEdge T' e →
      ∀ x : GeomReal m' T', (∀ a, x.1 a ≠ 0 → a ∈ e) → f' x ∉ interior (Set.range f') := by
    intro e he x hx
    obtain ⟨t', ht'_eq⟩ := Finset.card_eq_one.mp he.2
    have ht'_mem : t' ∈ T' ∧ e ⊆ t' :=
      Finset.mem_filter.mp (by rw [ht'_eq]; exact Finset.mem_singleton_self _)
    have hx_t' : ∀ a, x.1 a ≠ 0 → a ∈ t' := fun a ha => ht'_mem.2 (hx a ha)
    -- Helper: if e = e₀.image ι_old is a boundary edge of T and f' x ∉ cballM 2, done
    have hcase_old : ∀ (e₀ : Finset (Fin m)), e = e₀.image ι_old → IsBoundaryEdge T e₀ →
        x ∈ C_out → f' x ∉ cballM 2 → f' x ∉ interior (Set.range f') := by
      intro e₀ he₀ hbe₀ hxo hnot2 hint
      have hnot_old : f ⟨fun u => x.1 (ι_old u), hpull_old_mem x hxo⟩ ∉ interior (Set.range f) := by
        apply hsub.2.2 e₀ hbe₀ _
        intro u hu
        have hmem := hx (ι_old u) hu
        rw [he₀] at hmem
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
        exact (hι_old_inj heq) ▸ hu'
      rw [hf'_out x hxo] at hint hnot2
      have hopen : IsOpen (interior (Set.range f') ∩ (cballM 2)ᶜ) :=
        isOpen_interior.inter (hcballM_closed 2).isOpen_compl
      have hsub_f : interior (Set.range f') ∩ (cballM 2)ᶜ ⊆ Set.range f := by
        intro y ⟨hy1, hy2⟩
        rcases hrange_upper (interior_subset hy1) with h1 | h2
        · exact h1
        · exact absurd (hball_sub_cball 2 h2) hy2
      exact hnot_old (interior_maximal hsub_f hopen ⟨hint, hnot2⟩)
    rcases Finset.mem_union.mp ht'_mem.1 with h1 | h2
    · -- Unique triangle t' comes from T_out
      obtain ⟨t_out, ht_out, rfl⟩ := Finset.mem_image.mp h1
      have hxo : x ∈ C_out := by
        simp only [C_out, mem_iUnion, Finset.mem_coe]
        exact ⟨t_out, ht_out, hx_t'⟩
      let e₀ : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => ι_old u ∈ e)
      have he₀_img : e₀.image ι_old = e := by
        ext a
        simp only [Finset.mem_image, e₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro ha
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (ht'_mem.2 ha)
          exact ⟨u, ha, rfl⟩
      have he₀_card : e₀.card = 2 := by
        rw [← Finset.card_image_of_injective e₀ hι_old_inj, he₀_img]
        exact he.1
      have he₀_bdry : IsBoundaryEdge T e₀ := by
        refine ⟨he₀_card, ?_⟩
        have hfilt : T.filter (fun t => e₀ ⊆ t) = {t_out} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨htT, het⟩
            have ht'_in : t.image ι_old ∈ T' := by
              by_cases htin : t ∈ T_in
              · -- e₀ ⊆ t_out implies some vertex of e₀ is in t_out; hence if t ∈ T_in, t has vertex outside W'
                have hex_e : ∃ u : Fin m, u ∈ e₀ := Finset.card_pos.mp (by omega)
                obtain ⟨u, hue₀⟩ := hex_e
                have hut_out : u ∈ t_out := by
                  have := ht'_mem.2 (he₀_img ▸ Finset.mem_image_of_mem _ hue₀)
                  obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp this
                  exact (hι_old_inj heq) ▸ hu'
                have huV : u ∈ V_in := Finset.mem_biUnion.mpr ⟨t, htin, het hue₀⟩
                let w : Fin m₀ := eIn.symm ⟨u, huV⟩
                have hw_eq : ι₀ w = u := by simp [w, ι₀]
                let t₀ : Finset (Fin m₀) := Finset.univ.filter (fun z : Fin m₀ => ι₀ z ∈ t)
                have ht₀ : t₀ ∈ T₀ := Finset.mem_image_of_mem _ htin
                have hwt₀ : w ∈ t₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq ▸ het hue₀⟩
                have ht₁ : t₀.image (Fin.castLE hm) ∈ T₁ :=
                  hkeep_out t₀ ht₀ ⟨w, hwt₀, hout_not_W' w ⟨t_out, ht_out, hw_eq ▸ hut_out⟩⟩
                have himg : t.image ι_old = (t₀.image (Fin.castLE hm)).image ι_new := by
                  rw [← hT₀_img t htin]
                  ext a
                  simp only [Finset.mem_image]
                  constructor
                  · rintro ⟨u', ⟨z, hz, rfl⟩, rfl⟩
                    exact ⟨Fin.castLE hm z, ⟨z, hz, rfl⟩, (hι_compat z).symm⟩
                  · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
                    exact ⟨ι₀ z, ⟨z, hz, rfl⟩, hι_compat z⟩
                rw [himg]
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₁)
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨htT, htin⟩))
            have he_sub : e ⊆ t.image ι_old := by
              rw [← he₀_img]
              exact Finset.image_subset_image het
            have hmem : t.image ι_old ∈ T'.filter (fun s => e ⊆ s) :=
              Finset.mem_filter.mpr ⟨ht'_in, he_sub⟩
            rw [ht'_eq, Finset.mem_singleton] at hmem
            exact Finset.image_injective hι_old_inj hmem
          · rintro rfl
            refine ⟨(Finset.mem_sdiff.mp ht_out).1, fun u hu => ?_⟩
            have := ht'_mem.2 (he₀_img ▸ Finset.mem_image_of_mem _ hu)
            obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp this
            exact (hι_old_inj heq) ▸ hu'
        rw [hfilt, Finset.card_singleton]
      have hnot2 : f' x ∉ cballM 2 := by
        rw [hf'_out x hxo]
        have hx_simp : f ⟨fun u => x.1 (ι_old u), hpull_old_mem x hxo⟩ ∈ f '' simplexSet t_out := by
          refine ⟨_, fun u hu => ?_, rfl⟩
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hx_t' (ι_old u) hu)
          exact (hι_old_inj heq) ▸ hu'
        exact fun h2 => Set.disjoint_left.mp (hT_out_disj3 t_out ht_out) hx_simp
          (hball_sub_cball 3 (hcball_sub_ball (by norm_num : (2 : ℝ) < 3) h2))
      exact hcase_old e₀ he₀_img.symm he₀_bdry hxo hnot2
    · -- Unique triangle t' comes from T₁
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h2
      have hxi : x ∈ C_in := by
        simp only [C_in, mem_iUnion, Finset.mem_coe]
        exact ⟨t₁, ht₁, hx_t'⟩
      let e₁ : Finset (Fin m₁) := Finset.univ.filter (fun v : Fin m₁ => ι_new v ∈ e)
      have he₁_img : e₁.image ι_new = e := by
        ext a
        simp only [Finset.mem_image, e₁, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro ha
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (ht'_mem.2 ha)
          exact ⟨v, ha, rfl⟩
      have he₁_card : e₁.card = 2 := by
        rw [← Finset.card_image_of_injective e₁ hι_new_inj, he₁_img]
        exact he.1
      have he₁_bdry : IsBoundaryEdge T₁ e₁ := by
        refine ⟨he₁_card, ?_⟩
        have hfilt : T₁.filter (fun s => e₁ ⊆ s) = {t₁} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hsT, hes⟩
            have hmem : s.image ι_new ∈ T'.filter (fun q => e ⊆ q) :=
              Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsT),
                he₁_img ▸ Finset.image_subset_image hes⟩
            rw [ht'_eq, Finset.mem_singleton] at hmem
            exact Finset.image_injective hι_new_inj hmem
          · rintro rfl
            refine ⟨ht₁, fun v hv => ?_⟩
            have := ht'_mem.2 (he₁_img ▸ Finset.mem_image_of_mem _ hv)
            obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp this
            exact (hι_new_inj heq) ▸ hv'
        rw [hfilt, Finset.card_singleton]
      -- Split on whether f' x ∈ f' '' C_out
      by_cases hfx_out : f' x ∈ f' '' C_out
      · -- Then x ∈ C_out by injectivity of f'!
        obtain ⟨x₂, hx₂_out, hx₂_eq⟩ := hfx_out
        have hxo : x ∈ C_out := (hf'_inj hx₂_eq) ▸ hx₂_out
        -- Every vertex of e must be in range ι_old (in fact t₁ comes from T₀!)
        have hex_nz : ∃ a : Fin m', x.1 a ≠ 0 := by
          by_contra h0
          push Not at h0
          have : ∑ a : Fin m', x.1 a = 0 := Finset.sum_eq_zero fun a _ => h0 a
          linarith [x.2.2.1]
        obtain ⟨a₀, ha₀⟩ := hex_nz
        simp only [C_out, mem_iUnion, Finset.mem_coe] at hxo
        obtain ⟨t_out, ht_out, hsupp_out⟩ := hxo
        obtain ⟨u₀, hu₀_t, rfl⟩ := Finset.mem_image.mp (hsupp_out a₀ ha₀)
        obtain ⟨v₀, hv₀_t, heq₀⟩ := Finset.mem_image.mp (hx_t' (ι_old u₀) ha₀)
        obtain ⟨w₀, rfl, rfl⟩ := (hι_old_new_eq u₀ v₀).mp heq₀.symm
        have hp_notW' : p₁ (Fin.castLE hm w₀) ∉ W' := by
          rw [hp₁_ext w₀]
          exact hout_not_W' w₀ ⟨t_out, ht_out, hu₀_t⟩
        obtain ⟨t₀, ht₀, rfl⟩ := hfrom_out t₁ ht₁ ⟨Fin.castLE hm w₀, hv₀_t, hp_notW'⟩
        -- So t₁ = t₀.image (Fin.castLE hm), hence t₁.image ι_new = (t₀.image ι₀).image ι_old
        have ht₁_as_old : (t₀.image (Fin.castLE hm)).image ι_new = (t₀.image ι₀).image ι_old := by
          ext a
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨ι₀ z, ⟨z, hz, rfl⟩, hι_compat z⟩
          · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨Fin.castLE hm z, ⟨z, hz, rfl⟩, (hι_compat z).symm⟩
        let e₀ : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => ι_old u ∈ e)
        have he₀_img : e₀.image ι_old = e := by
          ext a
          simp only [Finset.mem_image, e₀, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro ha
            have ha' : a ∈ (t₀.image ι₀).image ι_old := ht₁_as_old ▸ ht'_mem.2 ha
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha'
            exact ⟨u, ha, rfl⟩
        have he₀_card : e₀.card = 2 := by
          rw [← Finset.card_image_of_injective e₀ hι_old_inj, he₀_img]
          exact he.1
        -- e₀ ⊆ t₀.image ι₀ ∈ T_in; check e₀ is a boundary edge of T
        have he₀_bdry : IsBoundaryEdge T e₀ := by
          refine ⟨he₀_card, ?_⟩
          have ht_in_mem : t₀.image ι₀ ∈ T_in := (hT₀_mem_iff t₀).mp ht₀
          have hfilt : T.filter (fun t => e₀ ⊆ t) = {t₀.image ι₀} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨htT, het⟩
              -- First show t cannot have all vertices in W'; actually e₀ contains ι₀ w₀? Wait:
              -- Check whether t ∈ T_in or t ∈ T_out!
              have ht'_in : t.image ι_old ∈ T' := by
                by_cases htin : t ∈ T_in
                · -- Does t have a vertex outside W'? Wait: what if BOTH vertices of e₀ are inside W'?
                  -- No! a₀ = ι_old (ι₀ w₀) has x.1 a₀ ≠ 0, so a₀ ∈ e, so ι₀ w₀ ∈ e₀ ⊆ t!
                  have hw₀_e₀ : ι₀ w₀ ∈ e₀ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx (ι_old (ι₀ w₀)) ha₀⟩
                  let s₀ : Finset (Fin m₀) := Finset.univ.filter (fun z : Fin m₀ => ι₀ z ∈ t)
                  have hs₀ : s₀ ∈ T₀ := Finset.mem_image_of_mem _ htin
                  have hws₀ : w₀ ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, het hw₀_e₀⟩
                  have hs₁ : s₀.image (Fin.castLE hm) ∈ T₁ :=
                    hkeep_out s₀ hs₀ ⟨w₀, hws₀, hout_not_W' w₀ ⟨t_out, ht_out, hu₀_t⟩⟩
                  have himg : t.image ι_old = (s₀.image (Fin.castLE hm)).image ι_new := by
                    rw [← hT₀_img t htin]
                    ext a
                    simp only [Finset.mem_image]
                    constructor
                    · rintro ⟨u', ⟨z, hz, rfl⟩, rfl⟩
                      exact ⟨Fin.castLE hm z, ⟨z, hz, rfl⟩, (hι_compat z).symm⟩
                    · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
                      exact ⟨ι₀ z, ⟨z, hz, rfl⟩, hι_compat z⟩
                  rw [himg]
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₁)
                · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨htT, htin⟩))
              have hmem : t.image ι_old ∈ T'.filter (fun q => e ⊆ q) :=
                Finset.mem_filter.mpr ⟨ht'_in, he₀_img ▸ Finset.image_subset_image het⟩
              rw [ht'_eq, Finset.mem_singleton, ht₁_as_old] at hmem
              exact Finset.image_injective hι_old_inj hmem
            · rintro rfl
              refine ⟨(Finset.mem_filter.mp ht_in_mem).1, fun u hu => ?_⟩
              have ha' : ι_old u ∈ (t₀.image ι₀).image ι_old :=
                ht₁_as_old ▸ ht'_mem.2 (he₀_img ▸ Finset.mem_image_of_mem _ hu)
              obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp ha'
              exact (hι_old_inj heq) ▸ hu'
          rw [hfilt, Finset.card_singleton]
        have hnot2 : f' x ∉ cballM 2 := by
          have hxo' : x ∈ C_out := by
            simp only [C_out, mem_iUnion, Finset.mem_coe]
            exact ⟨t_out, ht_out, hsupp_out⟩
          rw [hf'_out x hxo']
          have hx_simp : f ⟨fun u => x.1 (ι_old u), hpull_old_mem x hxo'⟩ ∈ f '' simplexSet t_out := by
            refine ⟨_, fun u hu => ?_, rfl⟩
            obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsupp_out (ι_old u) hu)
            exact (hι_old_inj heq) ▸ hu'
          exact fun h2 => Set.disjoint_left.mp (hT_out_disj3 t_out ht_out) hx_simp
            (hball_sub_cball 3 (hcball_sub_ball (by norm_num : (2 : ℝ) < 3) h2))
        exact hcase_old e₀ he₀_img.symm he₀_bdry
          (by simp only [C_out, mem_iUnion, Finset.mem_coe]; exact ⟨t_out, ht_out, hsupp_out⟩) hnot2
      · -- f' x ∉ f' '' C_out, so in the open neighborhood U ∩ (f' '' C_out)ᶜ, range f' = range g₁
        intro hint
        have hCout_img_closed : IsClosed (f' '' C_out) :=
          (hCout_closed.isCompact.image hf'_cont).isClosed
        let V : Set M := interior (Set.range f') ∩ U ∩ (f' '' C_out)ᶜ
        have hV_open : IsOpen V :=
          (isOpen_interior.inter hU).inter hCout_img_closed.isOpen_compl
        have hfx_V : f' x ∈ V := by
          refine ⟨⟨hint, ?_⟩, hfx_out⟩
          rw [hf'_in x hxi]
          exact (φ.symm (h.symm (affineMap p₁ _))).2
        have hV_sub : V ⊆ Set.range g₁ := by
          intro y ⟨⟨hy1, _⟩, hy3⟩
          obtain ⟨z, rfl⟩ := interior_subset hy1
          have hz_not_out : z ∉ C_out := fun hz => hy3 ⟨z, hz, rfl⟩
          have hz_in : z ∈ C_in :=
            (mem_union _ _ _).mp (hC_cover ▸ mem_univ z) |>.resolve_left hz_not_out
          rw [hf'_in z hz_in]
          exact mem_range_self _
        -- Transport V to E2 via h ∘ φ
        let V_E : Set E2 := (h ∘ φ) '' (Subtype.val ⁻¹' V)
        have hVE_open : IsOpen V_E := by
          have h1 : IsOpen (Subtype.val ⁻¹' V : Set U) := hV_open.preimage continuous_subtype_val
          dsimp only [V_E]
          rw [Set.image_comp]
          exact h.isOpenMap _ (φ.isOpenMap _ h1)
        have hVE_sub : V_E ⊆ Set.range (affineMap (T := T₁) p₁) := by
          rintro q ⟨u, huV, rfl⟩
          obtain ⟨z, hz⟩ := hV_sub huV
          refine ⟨z, ?_⟩
          have hu_eq : u = φ.symm (h.symm (affineMap p₁ z)) := Subtype.ext hz.symm
          rw [hu_eq]
          simp
        let x_new : GeomReal m₁ T₁ := ⟨fun v => x.1 (ι_new v), hpull_new_mem x hxi⟩
        have hx_new_VE : affineMap p₁ x_new ∈ V_E := by
          refine ⟨φ.symm (h.symm (affineMap p₁ x_new)), ?_, by simp⟩
          change g₁ x_new ∈ V
          rw [← hf'_in x hxi]
          exact hfx_V
        have haff_int : affineMap p₁ x_new ∈ interior (Set.range (affineMap (T := T₁) p₁)) :=
          interior_maximal hVE_sub hVE_open hx_new_VE
        exact affineMap_boundaryEdge_not_mem_interior hT₁_card p₁ hp₁_inj he₁_bdry x_new
          (fun v hv => by
            have hmem := hx (ι_new v) hv
            rw [← he₁_img] at hmem
            obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hmem
            exact (hι_new_inj heq) ▸ hv') haff_int
  exact ⟨m', T', f', ⟨hT'_surface, hf'_emb, hbdry⟩, hrange_cov⟩

end

theorem main : H1 → H2 → H3 → OMA.R_mo_424953_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 M _ _ _ _ _ _
  obtain ⟨N, U, hU, φ, hcov⟩ := exists_finite_chart_cover (M := M)
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ (m : ℕ) (T : Finset (Finset (Fin m))) (f : GeomReal m T → M),
        IsTriangulatedSubsurface M m T f ∧
        (∀ i : Fin N, i.val < k → Subtype.val '' (φ i ⁻¹' Metric.closedBall (0 : E2) 1) ⊆ Set.range f) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : IsEmpty (GeomReal 0 ∅) := ⟨fun x => by
        obtain ⟨t, ht, _⟩ := x.2.2.2
        exact Finset.notMem_empty t ht⟩
      refine ⟨0, ∅, isEmptyElim, ⟨⟨fun t ht => absurd ht (Finset.notMem_empty t), fun v => Fin.elim0 v⟩,
        ?_, fun e he x => isEmptyElim x⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      have : CompactSpace (GeomReal 0 ∅) := isCompact_geomReal 0 ∅
      exact (continuous_of_discreteTopology.isClosedEmbedding isEmptyElim).isEmbedding
    | succ k ih =>
      intro hk
      obtain ⟨m, T, f, hsub, hprev⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin N := ⟨k, hk⟩
      obtain ⟨m', T', f', hsub', hcov'⟩ := chart_absorb h1 h2 h3 m T f hsub (U idx) (hU idx) (φ idx)
      refine ⟨m', T', f', hsub', fun i hi => ?_⟩
      by_cases hik : i.val < k
      · exact (hprev i hik).trans (subset_union_left.trans hcov')
      · have hieq : i = idx := Fin.ext (by dsimp [idx]; omega)
        subst hieq
        exact subset_union_right.trans hcov'
  obtain ⟨m, T, f, hsub, hall⟩ := hstep N le_rfl
  have hrange : Set.range f = Set.univ := by
    ext x
    simp only [mem_univ, iff_true]
    have hx : x ∈ ⋃ i : Fin N, Subtype.val '' (φ i ⁻¹' Metric.closedBall (0 : E2) 1) := by
      rw [hcov]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hall i i.isLt hi
  have : CompactSpace (GeomReal m T) := isCompact_geomReal m T
  have hbij : Function.Bijective f := ⟨hsub.2.1.injective, Set.range_eq_univ.mp hrange⟩
  let e : GeomReal m T ≃ₜ M :=
    hsub.2.1.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  exact ⟨m, T, hsub.1.1, fun v => interiorVertex_of_range_univ hsub hrange v, ⟨e.symm⟩⟩

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1
