import OMAReductions.R_mo_373281_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction of OMA.R_mo_373281_R1_H3_R1.H2 via smooth SU(3)-structures (which
canonically induce Spin(6)-structures via SU(3) -> SU(4) = Spin(6)), Zhubr
spin-bordism injectivity over K(H_2, 2), and Kreck modified surgery in dim 7:

  * H1: Every closed simply connected smooth 6-manifold diffeomorphic to a
    3-dimensional closed complex manifold with an SL(3, C)-atlas admits a
    smooth SU(3)-structure on its tangent bundle.
  * H2: Zhubr spin-bordism over second homology: any two homeomorphic closed
    simply connected smooth 6-manifolds with smooth SU(3)-structures admit a
    compact simply connected smooth 7-dimensional cobordism whose boundary
    inclusions induce isomorphisms on second integral singular homology.
  * H3: Kreck modified surgery in dimension 7: any compact simply connected
    smooth 7-dimensional cobordism inducing isomorphisms on second integral
    singular homology between homeomorphic closed simply connected smooth
    6-manifolds with SU(3)-structures can be upgraded to a smooth simply
    connected 7-dimensional h-cobordism.
-/

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1

open scoped ContDiff Manifold
open TopologicalSpace ContinuousMap CategoryTheory AlgebraicTopology
open OMA.S_mo_373281

/-- Every closed simply connected smooth 6-manifold diffeomorphic to a closed complex 3-fold with
an SL(3, C)-atlas admits a smooth SU(3)-structure on its tangent bundle. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 6)
  let C3 := ComplexCoordinates 3
  ∀ (X : ClosedComplexManifold.{0} 3)
    (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 6) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [SimplyConnectedSpace M],
    Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, C3), 𝓡 6⟯ M) →
    (∀ (e e' : ComplexChart X) (z : C3),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      (fderiv ℂ (fun w => e'.val (e.val.symm w)) z).toLinearMap.det = 1) →
    ∃ (U : M → Set E) (F : M → E → E →L[ℝ] C3),
      (∀ p, IsOpen (U p) ∧ chartAt E p p ∈ U p ∧ U p ⊆ (chartAt E p).target) ∧
      (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧
      (∀ p z, z ∈ U p → Function.Bijective (F p z)) ∧
      (∀ p q z, z ∈ U p → (chartAt E p).symm z ∈ (chartAt E q).source →
        chartAt E q ((chartAt E p).symm z) ∈ U q →
        ∃ L : C3 →ₗ[ℂ] C3, L.det = 1 ∧
          (∀ v, ∑ k : Fin 3, ‖L v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2) ∧
          ∀ w, L (F p z w) = F q (chartAt E q ((chartAt E p).symm z))
            (fderiv ℝ (fun u => chartAt E q ((chartAt E p).symm u)) z w))

/-- Zhubr spin-bordism injectivity and surgery below the middle dimension in dim 6/7. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 6)
  let C3 := ComplexCoordinates 3
  let su3 : ∀ (P : Type) [TopologicalSpace P] [ChartedSpace E P], Prop := fun P _ _ =>
    let c (p : P) := chartAt E p
    ∃ (U : P → Set E) (F : P → E → E →L[ℝ] C3),
      (∀ p, IsOpen (U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
      (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Function.Bijective (F p z)) ∧
      (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → c q ((c p).symm z) ∈ U q →
        ∃ L : C3 →ₗ[ℂ] C3, L.det = 1 ∧ (∀ v, ∑ k : Fin 3, ‖L v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2) ∧
          ∀ w, L (F p z w) = F q (c q ((c p).symm z)) (fderiv ℝ (fun u => c q ((c p).symm u)) z w))
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 6) ∞ M] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M] [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold (𝓡 6) ∞ N] [CompactSpace N] [T2Space N]
    [SecondCountableTopology N] [SimplyConnectedSpace N], su3 M → su3 N → Nonempty (M ≃ₜ N) →
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 7) W)
      (_ : IsManifold (𝓡∂ 7) ∞ W) (_ : CompactSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
      (_ : SimplyConnectedSpace W) (U₀ U₁ : Opens W)
      (c₀ : (M × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
      (c₁ : (N × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₁),
      Disjoint (U₀ : Set W) (U₁ : Set W) ∧
      Set.range (fun x => (c₀ (x, 0)).1) ∪ Set.range (fun y => (c₁ (y, 0)).1) =
        ModelWithCorners.boundary (I := 𝓡∂ 7) W ∧
      IsIso (F2.map (TopCat.ofHom (⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ : C(M, W)))) ∧
      IsIso (F2.map (TopCat.ofHom (⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ : C(N, W))))

/-- Kreck modified surgery in dimension 7 upgrading a 2-connected spin cobordism to an h-cobordism. -/
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 6); let C3 := Fin 3 → ℂ; let HS := EuclideanHalfSpace
  let su3 : ∀ (P : Type) [TopologicalSpace P] [ChartedSpace E P], Prop := fun P _ _ =>
    let c (p : P) := chartAt E p
    ∃ (U : P → Set E) (F : P → E → E →L[ℝ] C3),
      (∀ p, IsOpen (U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧ (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧
      (∀ p z, z ∈ U p → Function.Bijective (F p z)) ∧
      (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → c q ((c p).symm z) ∈ U q →
        ∃ L : C3 →ₗ[ℂ] C3, L.det = 1 ∧ (∀ v, ∑ k : Fin 3, ‖L v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2) ∧
          ∀ w, L (F p z w) = F q (c q ((c p).symm z)) (fderiv ℝ (fun u => c q ((c p).symm u)) z w))
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 6) ∞ M] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M] [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold (𝓡 6) ∞ N] [CompactSpace N] [T2Space N]
    [SecondCountableTopology N] [SimplyConnectedSpace N],
    let Cob (Q : ∀ (W : Type) [TopologicalSpace W], C(M, W) → C(N, W) → Prop) : Prop :=
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (HS 7) W) (_ : IsManifold (𝓡∂ 7) ∞ W)
        (_ : CompactSpace W) (_ : T2Space W) (_ : SecondCountableTopology W) (_ : SimplyConnectedSpace W)
        (U₀ U₁ : Opens W) (c₀ : (M × HS 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
        (c₁ : (N × HS 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₁), Disjoint (U₀ : Set W) (U₁ : Set W) ∧
        (Set.range fun x => (c₀ (x, 0)).1) ∪ (Set.range fun y => (c₁ (y, 0)).1) =
          ModelWithCorners.boundary (I := 𝓡∂ 7) W ∧
        Q W ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩
    su3 M → su3 N → Nonempty (M ≃ₜ N) →
    Cob (fun _ _ a b => IsIso (F2.map (TopCat.ofHom a)) ∧ IsIso (F2.map (TopCat.ofHom b))) →
    Cob (fun W _ a b => (∃ e : M ≃ₕ W, ∀ x, e x = a x) ∧ (∃ e : N ≃ₕ W, ∀ y, e y = b y))

theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1.H2 := by
  intro h1 h2 h3 X Y M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ hXM hYN hSLX hSLY hHomeo
  have hM := h1 X M hXM hSLX
  have hN := h1 Y N hYN hSLY
  have hCob := h2 M N hM hN hHomeo
  have hRes := h3 M N hM hN hHomeo hCob
  rcases hRes with ⟨W, tW, cW, mW, kW, hW, sW, scW, U₀, U₁, c₀, c₁, hdisj, hbd, he₀, he₁⟩
  exact ⟨W, tW, cW, mW, kW, hW, sW, scW, U₀, U₁, c₀, c₁, hdisj, hbd, he₀, he₁⟩

end OMA.R_mo_373281_R1_H3_R1_H2_R1
