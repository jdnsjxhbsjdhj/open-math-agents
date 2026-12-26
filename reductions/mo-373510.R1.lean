import OMAStatements.S_mo_373510
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of Exotic Smooth Structures on Compact Hyperkahler Manifolds (`mo-373510`)

This file reduces `OMA.S_mo_373510.main` (whether homeomorphic compact hyperkahler manifolds
in arbitrary universes `u, v` and arbitrary complex dimensions `n, m` are diffeomorphic as
real smooth manifolds) to three canonical `Type 0` hypotheses:

1. `H1`: Topological invariance of dimension for nonempty open subsets of `ℂⁿ`.
2. `H2`: In complex dimension `2` (real dimension `4`, K3 surfaces), homeomorphic compact
   hyperkahler manifolds in `Type 0` are diffeomorphic as real smooth manifolds.
3. `H3`: In higher even complex dimensions `2 * k` (`k ≥ 2`), homeomorphic compact
   hyperkahler manifolds in `Type 0` are diffeomorphic as real smooth manifolds.

Inside `main`, we prove without extra assumptions:
- Every compact hyperkahler manifold has even complex dimension `n ≥ 2` (from the
  nondegeneracy and skew-symmetry of its global holomorphic two-form `sigma`).
- Compact-atlas universe descent: every `ClosedComplexManifold.{u} n` embeds into a
  finite product `Fin N × ComplexCoordinates n : Type 0`, and pushing the topology,
  complex atlas, Kähler form, and holomorphic two-forms forward yields a biholomorphic
  (hence both homeomorphic and real-smoothly diffeomorphic) `ClosedComplexManifold.{0} n`
  preserving `IsHyperkahler`.
- Local chart restriction reduces manifold dimension equality from a global homeomorphism
  to the Euclidean open-subset invariance of dimension `H1`.
-/

namespace OMA.R_mo_373510_R1

open OMA.S_mo_373510
open scoped ContDiff Manifold

universe u v

/-- Topological invariance of dimension for nonempty open subsets of `ℂⁿ`. -/
def H1 : Prop :=
  ∀ {n m : ℕ} (U : TopologicalSpace.Opens (ComplexCoordinates n))
    (V : TopologicalSpace.Opens (ComplexCoordinates m)),
    Nonempty U → Nonempty (U ≃ₜ V) → n = m

/-- In complex dimension `2` (K3 surfaces), homeomorphic compact hyperkahler manifolds
in `Type 0` are diffeomorphic as real smooth manifolds. -/
def H2 : Prop :=
  ∀ (X Y : ClosedComplexManifold.{0} 2),
    IsHyperkahler X → IsHyperkahler Y → Nonempty (X.carrier ≃ₜ Y.carrier) →
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates 2), 𝓘(ℝ, ComplexCoordinates 2)⟯ Y.carrier)

/-- In higher even complex dimensions `2 * k` (`k ≥ 2`), homeomorphic compact hyperkahler
manifolds in `Type 0` are diffeomorphic as real smooth manifolds. -/
def H3 : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (X Y : ClosedComplexManifold.{0} (2 * k)),
      IsHyperkahler X → IsHyperkahler Y → Nonempty (X.carrier ≃ₜ Y.carrier) →
        Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates (2 * k)),
          𝓘(ℝ, ComplexCoordinates (2 * k))⟯ Y.carrier)

section Helpers

/-! ### Part 1: Complex dimension of a compact hyperkahler manifold is even and at least 2 -/

private lemma alternating_expand {n : ℕ}
    (σ : ComplexCoordinates n [⋀^Fin 2]→L[ℂ] ℂ)
    (v w : ComplexCoordinates n) :
    σ ![v, w] = ∑ i : Fin n, ∑ j : Fin n,
      v i * w j * σ ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ)] := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : σ ![∑ i : Fin n, v i • Pi.single i (1 : ℂ), w] =
      ∑ i : Fin n, v i * σ ![Pi.single i (1 : ℂ), w] := by
    let f : ComplexCoordinates n →ₗ[ℂ] ℂ :=
      { toFun := fun x => σ ![x, w]
        map_add' := fun x y => by
          have h := σ.toContinuousMultilinearMap.map_update_add ![x, w] 0 x y
          have h0 : Function.update ![x, w] 0 (x + y) = ![x + y, w] := by
            ext k; fin_cases k <;> simp
          have h1' : Function.update ![x, w] 0 x = ![x, w] := by
            ext k; fin_cases k <;> simp
          have h2' : Function.update ![x, w] 0 y = ![y, w] := by
            ext k; fin_cases k <;> simp
          rw [h0, h1', h2'] at h
          exact h
        map_smul' := fun c x => by
          have h := σ.toContinuousMultilinearMap.map_update_smul ![x, w] 0 c x
          have h0 : Function.update ![x, w] 0 (c • x) = ![c • x, w] := by
            ext k; fin_cases k <;> simp
          have h1' : Function.update ![x, w] 0 x = ![x, w] := by
            ext k; fin_cases k <;> simp
          rw [h0, h1'] at h
          simpa using h }
    change f (∑ i : Fin n, v i • Pi.single i (1 : ℂ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  conv_lhs => rw [hv, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : σ ![Pi.single i (1 : ℂ), ∑ j : Fin n, w j • Pi.single j (1 : ℂ)] =
      ∑ j : Fin n, w j * σ ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ)] := by
    let g : ComplexCoordinates n →ₗ[ℂ] ℂ :=
      { toFun := fun y => σ ![Pi.single i (1 : ℂ), y]
        map_add' := fun x y => by
          have h := σ.toContinuousMultilinearMap.map_update_add ![Pi.single i (1 : ℂ), x] 1 x y
          have h0 : Function.update ![Pi.single i (1 : ℂ), x] 1 (x + y) =
              ![Pi.single i (1 : ℂ), x + y] := by
            ext k; fin_cases k <;> simp
          have h1' : Function.update ![Pi.single i (1 : ℂ), x] 1 x =
              ![Pi.single i (1 : ℂ), x] := by
            ext k; fin_cases k <;> simp
          have h2' : Function.update ![Pi.single i (1 : ℂ), x] 1 y =
              ![Pi.single i (1 : ℂ), y] := by
            ext k; fin_cases k <;> simp
          rw [h0, h1', h2'] at h
          exact h
        map_smul' := fun c x => by
          have h := σ.toContinuousMultilinearMap.map_update_smul ![Pi.single i (1 : ℂ), x] 1 c x
          have h0 : Function.update ![Pi.single i (1 : ℂ), x] 1 (c • x) =
              ![Pi.single i (1 : ℂ), c • x] := by
            ext k; fin_cases k <;> simp
          have h1' : Function.update ![Pi.single i (1 : ℂ), x] 1 x =
              ![Pi.single i (1 : ℂ), x] := by
            ext k; fin_cases k <;> simp
          rw [h0, h1'] at h
          simpa using h }
    change g (∑ j : Fin n, w j • Pi.single j (1 : ℂ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  conv_lhs => rw [hw, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma alternating_skew {n : ℕ}
    (σ : ComplexCoordinates n [⋀^Fin 2]→L[ℂ] ℂ)
    (v w : ComplexCoordinates n) :
    σ ![w, v] = -σ ![v, w] := by
  have h := σ.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
  have heq : (![v, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
    ext k
    fin_cases k <;> simp
  rw [heq] at h
  exact h

private lemma isHyperkahler_even_and_two_le {n : ℕ}
    (X : ClosedComplexManifold.{u} n) (hX : IsHyperkahler X) :
    Even n ∧ 2 ≤ n := by
  rcases hX with ⟨_, _, sigma, ⟨e, z, hz, hne⟩, hnondeg, _⟩
  let σ := sigma.form e z
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hne
    ext v
    have h01 : v 0 = v 1 := Subsingleton.elim _ _
    exact σ.map_eq_zero_of_eq v h01 (by decide)
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => σ ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ)]
  have hskew : A.transpose = -A := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.of_apply]
    exact alternating_skew σ _ _
  have hdet_ne : A.det ≠ 0 := by
    intro hdet
    rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
    rcases hdet with ⟨v, hv_ne, hv_zero⟩
    apply hv_ne
    apply hnondeg e z hz v
    intro w
    have hmul : ∀ i, ∑ j : Fin n, A i j * v j = 0 := fun i => by
      have := congr_fun hv_zero i
      simpa [Matrix.mulVec, dotProduct] using this
    have hwv : σ ![w, v] = 0 := by
      rw [alternating_expand σ w v]
      calc
        ∑ i : Fin n, ∑ j : Fin n, w i * v j * A i j
            = ∑ i : Fin n, w i * ∑ j : Fin n, A i j * v j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [hmul]
    have hvw := alternating_skew σ v w
    rw [hwv] at hvw
    exact neg_eq_zero.mp hvw.symm
  have hdet_eq : A.det = (-1 : ℂ) ^ n * A.det := by
    calc
      A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hskew]
      _ = (-1 : ℂ) ^ Fintype.card (Fin n) * A.det := Matrix.det_neg A
      _ = (-1 : ℂ) ^ n * A.det := by simp
  have hpow : (-1 : ℂ) ^ n = 1 := by
    have h1 : (1 : ℂ) * A.det = (-1 : ℂ) ^ n * A.det := by simpa using hdet_eq
    exact (mul_right_cancel₀ hdet_ne h1).symm
  have heven : Even n := by
    rcases Nat.even_or_odd n with h | ⟨k, rfl⟩
    · exact h
    · exfalso
      have : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [this] at hpow
      norm_num at hpow
  refine ⟨heven, ?_⟩
  rcases heven with ⟨k, hk⟩
  omega

/-! ### Part 2: Compact-atlas universe descent to `Type 0` -/

private lemma exists_equiv_type0 {n : ℕ} (X : ClosedComplexManifold.{u} n) :
    ∃ (α : Type 0), Nonempty (X.carrier ≃ α) := by
  have hcov : (Set.univ : Set X.carrier) ⊆
      ⋃ x : X.carrier, (chartAt (ComplexCoordinates n) x).source := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_chart_source (ComplexCoordinates n) y⟩
  have hopen : ∀ x : X.carrier, IsOpen (chartAt (ComplexCoordinates n) x).source := fun x =>
    (chartAt (ComplexCoordinates n) x).open_source
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  let idx : X.carrier → {x // x ∈ s} := fun y =>
    have hy : ∃ x ∈ s, y ∈ (chartAt (ComplexCoordinates n) x).source := by
      simpa [Set.mem_iUnion] using hs (Set.mem_univ y)
    ⟨hy.choose, hy.choose_spec.1⟩
  have hmem : ∀ y : X.carrier, y ∈ (chartAt (ComplexCoordinates n) (idx y).1).source := fun y =>
    (by simpa [Set.mem_iUnion] using hs (Set.mem_univ y) :
      ∃ x ∈ s, y ∈ (chartAt (ComplexCoordinates n) x).source).choose_spec.2
  let efin : {x // x ∈ s} ≃ Fin (Fintype.card {x // x ∈ s}) := Fintype.equivFin {x // x ∈ s}
  let embed : X.carrier → Fin (Fintype.card {x // x ∈ s}) × ComplexCoordinates n := fun y =>
    (efin (idx y), (chartAt (ComplexCoordinates n) (idx y).1) y)
  have hinj : Function.Injective embed := by
    intro y₁ y₂ heq
    have h1 : efin (idx y₁) = efin (idx y₂) := congrArg Prod.fst heq
    have hidx : idx y₁ = idx y₂ := efin.injective h1
    have h2 : (chartAt (ComplexCoordinates n) (idx y₁).1) y₁ =
        (chartAt (ComplexCoordinates n) (idx y₂).1) y₂ := congrArg Prod.snd heq
    have hidx1 : (idx y₁).1 = (idx y₂).1 := congrArg Subtype.val hidx
    rw [← hidx1] at h2
    have hm1 := hmem y₁
    have hm2 := hmem y₂
    rw [← hidx1] at hm2
    exact (chartAt (ComplexCoordinates n) (idx y₁).1).injOn hm1 hm2 h2
  exact ⟨Set.range embed, ⟨Equiv.ofInjective embed hinj⟩⟩

private def pushChart {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') (e : OpenPartialHomeomorph M H) : OpenPartialHomeomorph M' H :=
  h.symm.toOpenPartialHomeomorph.trans e

private lemma pushChart_trans_eq {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') (e₁ e₂ : OpenPartialHomeomorph M H) :
    (pushChart h e₁).symm.trans (pushChart h e₂) = e₁.symm.trans e₂ := by
  ext z
  · simp [pushChart]
  · simp [pushChart]
  · simp [pushChart]

private lemma pushChart_injective {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') : Function.Injective (pushChart (H := H) h) := by
  intro e₁ e₂ heq
  ext x
  · have := congrArg (fun f => f (h x)) heq
    simpa [pushChart] using this
  · have := congrArg (fun f => h.symm (f.symm x)) heq
    simpa [pushChart] using this
  · have := congrArg (fun f => h x ∈ f.source) heq
    simpa [pushChart] using this

private lemma pushChart_target {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') (e : OpenPartialHomeomorph M H) :
    (pushChart h e).target = e.target := by
  ext z
  simp [pushChart]

private lemma pushChart_symm_apply {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') (e : OpenPartialHomeomorph M H) (z : H) :
    (pushChart h e).symm z = h (e.symm z) := rfl

private lemma pushChart_apply {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') (e : OpenPartialHomeomorph M H) (y : M') :
    (pushChart h e) y = e (h.symm y) := rfl

private lemma pushChart_mem_source {H : Type*} {M : Type u} {M' : Type v}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') (e : OpenPartialHomeomorph M H) (y : M') :
    y ∈ (pushChart h e).source ↔ h.symm y ∈ e.source := by
  simp [pushChart]

private noncomputable def transferManifold {n : ℕ} (X : ClosedComplexManifold.{u} n)
    (α : Type v) (e : X.carrier ≃ α) :
    Σ' (Y : ClosedComplexManifold.{v} n) (h : X.carrier ≃ₜ Y.carrier),
      (Y.carrier = α) ∧
      (∀ c : OpenPartialHomeomorph X.carrier (ComplexCoordinates n),
        c ∈ atlas (ComplexCoordinates n) X.carrier →
        pushChart h c ∈ atlas (ComplexCoordinates n) Y.carrier) ∧
      (∀ c' : OpenPartialHomeomorph Y.carrier (ComplexCoordinates n),
        c' ∈ atlas (ComplexCoordinates n) Y.carrier →
        ∃ c ∈ atlas (ComplexCoordinates n) X.carrier, pushChart h c = c') ∧
      (∀ y : Y.carrier, chartAt (ComplexCoordinates n) y =
        pushChart h (chartAt (ComplexCoordinates n) (h.symm y))) := by
  letI tα : TopologicalSpace α := TopologicalSpace.induced e.symm X.topology
  let h : X.carrier ≃ₜ α :=
    { toEquiv := e
      continuous_toFun := continuous_induced_rng.mpr (by
        have heq : (fun x : X.carrier => e.symm (e x)) = id := funext e.symm_apply_apply
        change Continuous (fun x : X.carrier => e.symm (e x))
        rw [heq]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  letI cα : ChartedSpace (ComplexCoordinates n) α :=
    { atlas := pushChart h '' atlas (ComplexCoordinates n) X.carrier
      chartAt := fun y => pushChart h (chartAt (ComplexCoordinates n) (h.symm y))
      mem_chart_source := fun y => by
        rw [pushChart_mem_source]
        exact mem_chart_source (ComplexCoordinates n) (h.symm y)
      chart_mem_atlas := fun y =>
        ⟨chartAt (ComplexCoordinates n) (h.symm y),
          chart_mem_atlas (ComplexCoordinates n) (h.symm y), rfl⟩ }
  haveI hgr : HasGroupoid α (contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates n)) :=
    { compatible := by
        rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
        rw [pushChart_trans_eq]
        exact X.analytic.compatible he₁ he₂ }
  haveI hman : IsManifold 𝓘(ℂ, ComplexCoordinates n) ω α := IsManifold.mk' _ _ _
  haveI hcomp : CompactSpace α := h.compactSpace
  haveI ht2 : T2Space α := h.symm.isEmbedding.t2Space
  haveI hsc : SecondCountableTopology α := h.symm.isInducing.secondCountableTopology
  let Y : ClosedComplexManifold.{v} n :=
    { carrier := α
      topology := tα
      charted := cα
      analytic := hman
      compact := hcomp
      hausdorff := ht2
      secondCountable := hsc }
  refine ⟨Y, h, rfl, ?_, ?_, ?_⟩
  · intro c hc
    exact ⟨c, hc, rfl⟩
  · rintro c' ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  · intro y
    rfl

private lemma descendToType0 {n : ℕ} (X : ClosedComplexManifold.{u} n) (hX : IsHyperkahler X) :
    ∃ (Y : ClosedComplexManifold.{0} n),
      IsHyperkahler Y ∧
      Nonempty (X.carrier ≃ₜ Y.carrier) ∧
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates n)⟯ Y.carrier) := by
  obtain ⟨α, ⟨e⟩⟩ := exists_equiv_type0 X
  obtain ⟨Y, h, _, hpush_mem, hpush_surj, hchartAt⟩ := transferManifold X α e
  let toChartY : ComplexChart X → ComplexChart Y := fun c => ⟨pushChart h c.val, hpush_mem c.val c.prop⟩
  have htoChartY_bij : Function.Bijective toChartY := by
    constructor
    · intro c₁ c₂ hEq
      ext : 1
      exact pushChart_injective h (congrArg Subtype.val hEq)
    · intro c'
      obtain ⟨c, hc, heq⟩ := hpush_surj c'.val c'.prop
      exact ⟨⟨c, hc⟩, Subtype.ext heq⟩
  let chartEquiv : ComplexChart X ≃ ComplexChart Y := Equiv.ofBijective toChartY htoChartY_bij
  have hchartEquiv_val : ∀ c : ComplexChart X, (chartEquiv c).val = pushChart h c.val := fun _ => rfl
  have hchartEquiv_symm_push : ∀ c' : ComplexChart Y, pushChart h (chartEquiv.symm c').val = c'.val := by
    intro c'
    have := chartEquiv.apply_symm_apply c'
    exact congrArg Subtype.val this
  rcases hX with ⟨hX_sc, ⟨ωX⟩, sigmaX, ⟨e0, z0, hz0, hne0⟩, hnondegX, hspanX⟩
  have hY_sc : SimplyConnectedSpace Y.carrier :=
    @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ _ _ _ hX_sc h.symm.toHomotopyEquiv
  let ωY : KahlerForm Y :=
    { form := fun c' => ωX.form (chartEquiv.symm c')
      smooth := fun c' => by
        have ht : c'.val.target = (chartEquiv.symm c').val.target := by
          rw [← hchartEquiv_symm_push c', pushChart_target]
        rw [ht]
        exact ωX.smooth (chartEquiv.symm c')
      compatible := fun c₁' c₂' z hz hmem => by
        let c₁ := chartEquiv.symm c₁'
        let c₂ := chartEquiv.symm c₂'
        have hc₁ : pushChart h c₁.val = c₁'.val := hchartEquiv_symm_push c₁'
        have hc₂ : pushChart h c₂.val = c₂'.val := hchartEquiv_symm_push c₂'
        have hz1 : z ∈ c₁.val.target := by
          rwa [← hc₁, pushChart_target] at hz
        have hmem1 : c₁.val.symm z ∈ c₂.val.source := by
          rw [← hc₁, ← hc₂, pushChart_symm_apply, pushChart_mem_source] at hmem
          simpa using hmem
        have htrans : (fun w => c₂'.val (c₁'.val.symm w)) = (fun w => c₂.val (c₁.val.symm w)) := by
          funext w
          rw [← hc₁, ← hc₂, pushChart_symm_apply, pushChart_apply]
          simp
        have htrans_z : c₂'.val (c₁'.val.symm z) = c₂.val (c₁.val.symm z) := congr_fun htrans z
        dsimp only
        rw [htrans, htrans_z]
        exact ωX.compatible c₁ c₂ z hz1 hmem1
      closed := fun c' z hz => by
        have ht : c'.val.target = (chartEquiv.symm c').val.target := by
          rw [← hchartEquiv_symm_push c', pushChart_target]
        rw [ht] at hz ⊢
        exact ωX.closed (chartEquiv.symm c') z hz
      type_one_one := fun c' z hz v w => by
        have ht : c'.val.target = (chartEquiv.symm c').val.target := by
          rw [← hchartEquiv_symm_push c', pushChart_target]
        rw [ht] at hz
        exact ωX.type_one_one (chartEquiv.symm c') z hz v w
      positive := fun c' z hz v hv => by
        have ht : c'.val.target = (chartEquiv.symm c').val.target := by
          rw [← hchartEquiv_symm_push c', pushChart_target]
        rw [ht] at hz
        exact ωX.positive (chartEquiv.symm c') z hz v hv }
  let pushHol : HolomorphicTwoForm X → HolomorphicTwoForm Y := fun η =>
    { form := fun c' => η.form (chartEquiv.symm c')
      holomorphic := fun c' => by
        have ht : c'.val.target = (chartEquiv.symm c').val.target := by
          rw [← hchartEquiv_symm_push c', pushChart_target]
        rw [ht]
        exact η.holomorphic (chartEquiv.symm c')
      zero_outside_target := fun c' z hz => by
        have ht : c'.val.target = (chartEquiv.symm c').val.target := by
          rw [← hchartEquiv_symm_push c', pushChart_target]
        rw [ht] at hz
        exact η.zero_outside_target (chartEquiv.symm c') z hz
      compatible := fun c₁' c₂' z hz hmem => by
        let c₁ := chartEquiv.symm c₁'
        let c₂ := chartEquiv.symm c₂'
        have hc₁ : pushChart h c₁.val = c₁'.val := hchartEquiv_symm_push c₁'
        have hc₂ : pushChart h c₂.val = c₂'.val := hchartEquiv_symm_push c₂'
        have hz1 : z ∈ c₁.val.target := by
          rwa [← hc₁, pushChart_target] at hz
        have hmem1 : c₁.val.symm z ∈ c₂.val.source := by
          rw [← hc₁, ← hc₂, pushChart_symm_apply, pushChart_mem_source] at hmem
          simpa using hmem
        have htrans : (fun w => c₂'.val (c₁'.val.symm w)) = (fun w => c₂.val (c₁.val.symm w)) := by
          funext w
          rw [← hc₁, ← hc₂, pushChart_symm_apply, pushChart_apply]
          simp
        have htrans_z : c₂'.val (c₁'.val.symm z) = c₂.val (c₁.val.symm z) := congr_fun htrans z
        dsimp only
        rw [htrans, htrans_z]
        exact η.compatible c₁ c₂ z hz1 hmem1 }
  let pullHol : HolomorphicTwoForm Y → HolomorphicTwoForm X := fun η =>
    { form := fun c => η.form (chartEquiv c)
      holomorphic := fun c => by
        have ht : (chartEquiv c).val.target = c.val.target := pushChart_target h c.val
        rw [← ht]
        exact η.holomorphic (chartEquiv c)
      zero_outside_target := fun c z hz => by
        have ht : (chartEquiv c).val.target = c.val.target := pushChart_target h c.val
        rw [← ht] at hz
        exact η.zero_outside_target (chartEquiv c) z hz
      compatible := fun c₁ c₂ z hz hmem => by
        have hz1 : z ∈ (chartEquiv c₁).val.target := by
          rwa [hchartEquiv_val, pushChart_target]
        have hmem1 : (chartEquiv c₁).val.symm z ∈ (chartEquiv c₂).val.source := by
          rw [hchartEquiv_val, hchartEquiv_val, pushChart_symm_apply, pushChart_mem_source]
          simpa using hmem
        have htrans : (fun w => (chartEquiv c₂).val ((chartEquiv c₁).val.symm w)) =
            (fun w => c₂.val (c₁.val.symm w)) := by
          funext w
          rw [hchartEquiv_val, hchartEquiv_val, pushChart_symm_apply, pushChart_apply]
          simp
        have htrans_z : (chartEquiv c₂).val ((chartEquiv c₁).val.symm z) = c₂.val (c₁.val.symm z) :=
          congr_fun htrans z
        have hc := η.compatible (chartEquiv c₁) (chartEquiv c₂) z hz1 hmem1
        dsimp only at hc ⊢
        rwa [htrans, htrans_z] at hc }
  have hY_hk : IsHyperkahler Y := by
    refine ⟨hY_sc, ⟨ωY⟩, pushHol sigmaX, ?_, ?_, ?_⟩
    · refine ⟨chartEquiv e0, z0, ?_, ?_⟩
      · rw [hchartEquiv_val, pushChart_target]
        exact hz0
      · simpa [pushHol] using hne0
    · intro c' z hz v hvw
      have ht : c'.val.target = (chartEquiv.symm c').val.target := by
        rw [← hchartEquiv_symm_push c', pushChart_target]
      rw [ht] at hz
      exact hnondegX (chartEquiv.symm c') z hz v hvw
    · intro ηY
      obtain ⟨c, hc⟩ := hspanX (pullHol ηY)
      refine ⟨c, fun c' z => ?_⟩
      have h1 := hc (chartEquiv.symm c') z
      simpa [pullHol, pushHol] using h1
  have h_diffeo : X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates n)⟯ Y.carrier :=
    { toEquiv := h.toEquiv
      contMDiff_toFun := by
        intro x
        rw [contMDiffAt_iff]
        refine ⟨h.continuous.continuousAt, ?_⟩
        have hEq : (fun z => (extChartAt 𝓘(ℝ, ComplexCoordinates n) (h.toEquiv x))
            (h.toEquiv ((extChartAt 𝓘(ℝ, ComplexCoordinates n) x).symm z))) =ᶠ[nhds
              ((extChartAt 𝓘(ℝ, ComplexCoordinates n) x) x)] id := by
          filter_upwards [(chartAt (ComplexCoordinates n) x).open_target.mem_nhds
            ((chartAt (ComplexCoordinates n) x).map_source (mem_chart_source _ x))] with z hz
          change (chartAt (ComplexCoordinates n) (h x))
            (h ((chartAt (ComplexCoordinates n) x).symm z)) = z
          rw [hchartAt (h x), h.symm_apply_apply, pushChart_apply, h.symm_apply_apply]
          exact (chartAt (ComplexCoordinates n) x).right_inv hz
        refine contDiffWithinAt_id.congr_of_eventuallyEq
          (hEq.filter_mono nhdsWithin_le_nhds) ?_
        change (chartAt (ComplexCoordinates n) (h x))
          (h ((chartAt (ComplexCoordinates n) x).symm ((chartAt (ComplexCoordinates n) x) x))) =
          (chartAt (ComplexCoordinates n) x) x
        rw [hchartAt (h x), h.symm_apply_apply, pushChart_apply, h.symm_apply_apply,
          (chartAt (ComplexCoordinates n) x).left_inv (mem_chart_source _ x)]
      contMDiff_invFun := by
        intro y
        rw [contMDiffAt_iff]
        refine ⟨h.symm.continuous.continuousAt, ?_⟩
        have hy_mem : (extChartAt 𝓘(ℝ, ComplexCoordinates n) y) y ∈
            (chartAt (ComplexCoordinates n) (h.symm y)).target := by
          change (chartAt (ComplexCoordinates n) y) y ∈ _
          rw [hchartAt y, pushChart_apply]
          exact (chartAt (ComplexCoordinates n) (h.symm y)).map_source
            (mem_chart_source _ (h.symm y))
        have hEq : (fun z => (extChartAt 𝓘(ℝ, ComplexCoordinates n) (h.toEquiv.symm y))
            (h.toEquiv.symm ((extChartAt 𝓘(ℝ, ComplexCoordinates n) y).symm z))) =ᶠ[nhds
              ((extChartAt 𝓘(ℝ, ComplexCoordinates n) y) y)] id := by
          filter_upwards [(chartAt (ComplexCoordinates n) (h.symm y)).open_target.mem_nhds
            hy_mem] with z hz
          change (chartAt (ComplexCoordinates n) (h.symm y))
            (h.symm ((chartAt (ComplexCoordinates n) y).symm z)) = z
          rw [hchartAt y, pushChart_symm_apply, h.symm_apply_apply]
          exact (chartAt (ComplexCoordinates n) (h.symm y)).right_inv hz
        refine contDiffWithinAt_id.congr_of_eventuallyEq
          (hEq.filter_mono nhdsWithin_le_nhds) ?_
        change (chartAt (ComplexCoordinates n) (h.symm y))
          (h.symm ((chartAt (ComplexCoordinates n) y).symm ((chartAt (ComplexCoordinates n) y) y))) =
          (chartAt (ComplexCoordinates n) y) y
        rw [hchartAt y, pushChart_apply, pushChart_symm_apply, h.symm_apply_apply,
          (chartAt (ComplexCoordinates n) (h.symm y)).left_inv (mem_chart_source _ (h.symm y))] }
  exact ⟨Y, hY_hk, ⟨h⟩, ⟨h_diffeo⟩⟩

/-! ### Part 3: Local chart restriction reduces dimension equality to `H1` -/

private lemma dim_eq_of_homeomorph {n m : ℕ}
    (h1 : H1)
    (X : ClosedComplexManifold.{0} n) (Y : ClosedComplexManifold.{0} m)
    (hne : Nonempty X.carrier) (hhomeo : Nonempty (X.carrier ≃ₜ Y.carrier)) :
    n = m := by
  rcases hne with ⟨x₀⟩
  rcases hhomeo with ⟨φ⟩
  let eX := chartAt (ComplexCoordinates n) x₀
  let eY := chartAt (ComplexCoordinates m) (φ x₀)
  let W : Set X.carrier := eX.source ∩ φ ⁻¹' eY.source
  have hW_open : IsOpen W := eX.open_source.inter (eY.open_source.preimage φ.continuous)
  have hx₀W : x₀ ∈ W := ⟨mem_chart_source _ x₀, mem_chart_source _ (φ x₀)⟩
  let U : TopologicalSpace.Opens (ComplexCoordinates n) :=
    ⟨eX.target ∩ eX.symm ⁻¹' W, eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hW_open⟩
  let V : TopologicalSpace.Opens (ComplexCoordinates m) :=
    ⟨eY.target ∩ eY.symm ⁻¹' (φ.symm ⁻¹' W),
      eY.continuousOn_symm.isOpen_inter_preimage eY.open_target
        (hW_open.preimage φ.symm.continuous)⟩
  have hU_ne : Nonempty U :=
    ⟨⟨eX x₀, by
      refine ⟨eX.map_source (mem_chart_source _ x₀), ?_⟩
      simpa [eX.left_inv (mem_chart_source _ x₀)] using hx₀W⟩⟩
  have hto_mem : ∀ z : U, eY (φ (eX.symm z.1)) ∈ V := by
    rintro ⟨z, hzT, hzW⟩
    have hφmem : φ (eX.symm z) ∈ eY.source := hzW.2
    refine ⟨eY.map_source hφmem, ?_⟩
    simpa [Set.mem_preimage, eY.left_inv hφmem] using hzW
  have hinv_mem : ∀ w : V, eX (φ.symm (eY.symm w.1)) ∈ U := by
    rintro ⟨w, hwT, hwW⟩
    have hxmem : φ.symm (eY.symm w) ∈ eX.source := hwW.1
    refine ⟨eX.map_source hxmem, ?_⟩
    simpa [Set.mem_preimage, eX.left_inv hxmem] using hwW
  let ψ : U ≃ₜ V :=
    { toFun := fun z => ⟨eY (φ (eX.symm z.1)), hto_mem z⟩
      invFun := fun w => ⟨eX (φ.symm (eY.symm w.1)), hinv_mem w⟩
      left_inv := fun ⟨z, hzT, hzW⟩ => by
        ext1
        have hφmem : φ (eX.symm z) ∈ eY.source := hzW.2
        simp [eY.left_inv hφmem, eX.right_inv hzT]
      right_inv := fun ⟨w, hwT, hwW⟩ => by
        ext1
        have hxmem : φ.symm (eY.symm w) ∈ eX.source := hwW.1
        simp [eX.left_inv hxmem, eY.right_inv hwT]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1' : Continuous (fun z : U => eX.symm z.1) :=
          eX.continuousOn_symm.comp_continuous continuous_subtype_val (fun z => z.2.1)
        have h2' : Continuous (fun z : U => φ (eX.symm z.1)) := φ.continuous.comp h1'
        exact eY.continuousOn.comp_continuous h2' (fun z => z.2.2.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1' : Continuous (fun w : V => eY.symm w.1) :=
          eY.continuousOn_symm.comp_continuous continuous_subtype_val (fun w => w.2.1)
        have h2' : Continuous (fun w : V => φ.symm (eY.symm w.1)) := φ.symm.continuous.comp h1'
        exact eX.continuousOn.comp_continuous h2' (fun w => w.2.2.1) }
  exact h1 U V hU_ne ⟨ψ⟩

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_373510.main := by
  intro h1 h2 h3 n m X Y hX hY hhomeo
  obtain ⟨X₀, hX₀, ⟨hXX₀⟩, ⟨dXX₀⟩⟩ := descendToType0 X hX
  obtain ⟨Y₀, hY₀, ⟨hYY₀⟩, ⟨dYY₀⟩⟩ := descendToType0 Y hY
  rcases hhomeo with ⟨φ⟩
  have hhomeo₀ : Nonempty (X₀.carrier ≃ₜ Y₀.carrier) := ⟨hXX₀.symm.trans (φ.trans hYY₀)⟩
  have hX₀_ne : Nonempty X₀.carrier := by
    have := hX₀.1
    exact PathConnectedSpace.nonempty
  have hnm : n = m := dim_eq_of_homeomorph h1 X₀ Y₀ hX₀_ne hhomeo₀
  subst hnm
  obtain ⟨⟨k, hk⟩, h2le⟩ := isHyperkahler_even_and_two_le X₀ hX₀
  have hn2k : n = 2 * k := by omega
  subst hn2k
  have hd₀ : Nonempty (X₀.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates (2 * k)),
      𝓘(ℝ, ComplexCoordinates (2 * k))⟯ Y₀.carrier) := by
    by_cases hk1 : k = 1
    · subst hk1
      exact h2 X₀ Y₀ hX₀ hY₀ hhomeo₀
    · exact h3 k (by omega) X₀ Y₀ hX₀ hY₀ hhomeo₀
  rcases hd₀ with ⟨d₀⟩
  exact ⟨dXX₀.trans (d₀.trans dYY₀.symm)⟩

end OMA.R_mo_373510_R1
