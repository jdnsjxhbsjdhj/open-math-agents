import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of OMA.R_mo_373281_R1_H3_R1_H2_R1.H2 into three independent components:

  * Proved directly in this file:
    1. Algebraic SU(3) -> G_2 bridge: every element of SU(3) acting on C^3 + R = R^7 preserves
       the standard associative 3-form phi_0 on R^7 (combining preservation of the standard
       Kahler 2-form omega_0 and the real part of the holomorphic 3-form Omega_0).
    2. Functoriality of second integral singular homology under homeomorphisms and the
       2-out-of-3 deduction of H_2-isomorphisms for boundary inclusions from a map F : W -> K
       inducing an isomorphism on H_2.
  * Remaining hypotheses:
    * H1: Postnikov 2-stage map: every closed simply connected smooth 6-manifold M possesses a
      continuous map f : M -> K into a K(G, 2)-space K inducing an isomorphism on H_2(-; Z).
    * H2: Zhubr spin-bordism injectivity over K(G, 2) plus 0- and 1-surgery: homeomorphic
      closed simply connected smooth 6-manifolds with smooth SU(3)-structures are cobordant
      via a compact simply connected smooth 7-manifold W over K extending f and f o h^{-1},
      whose Spin structure ensures every continuous 2-sphere in W is homotopic to a smoothly
      framed embedding S^2 x R^5 -> W.
    * H3: Surgery in dimension 2: any compact simply connected smooth 7-cobordism (W_0, F_0)
      over a simply connected space K whose boundary maps induce H_2-isomorphisms and where
      every 2-sphere is homotopic to a framed embedding S^2 x R^5 -> W_0 can be surgered in
      the interior to a simply connected 7-cobordism (W, F) over K with the same boundary
      maps where F itself induces an H_2-isomorphism.
-/

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1

open scoped ContDiff Manifold
open TopologicalSpace ContinuousMap CategoryTheory AlgebraicTopology
open OMA.S_mo_373281

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 6)
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 6) ∞ M] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M],
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : SimplyConnectedSpace K) (f : C(M, K)),
      (∀ n : ℕ, 3 ≤ n → ∀ g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, K),
        ∃ k : K, g.Homotopic (.const _ k)) ∧
      IsIso (F2.map (TopCat.ofHom f))

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 6); let HS := EuclideanHalfSpace; let C3 := Fin 3 → ℂ
  let Sp (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let su3 : ∀ (P : Type) [TopologicalSpace P] [ChartedSpace E P], Prop := fun P _ _ =>
    let c := chartAt E
    ∃ (U : P → Set E) (F : P → E → E →L[ℝ] C3),
      (∀ p, IsOpen (U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧ (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧
      (∀ p z, z ∈ U p → Function.Bijective (F p z)) ∧
      (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → c q ((c p).symm z) ∈ U q →
        ∃ L : C3 →ₗ[ℂ] C3, L.det = 1 ∧ (∀ v, ∑ k, ‖L v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2) ∧
          ∀ w, L (F p z w) = F q (c q ((c p).symm z)) (fderiv ℝ (fun u => c q ((c p).symm u)) z w))
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 6) ∞ M] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M] [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold (𝓡 6) ∞ N] [CompactSpace N] [T2Space N]
    [SecondCountableTopology N] [SimplyConnectedSpace N] (h : M ≃ₜ N) (K : Type)
    [TopologicalSpace K] [SimplyConnectedSpace K] (f : C(M, K)), su3 M → su3 N →
    (∀ n, 3 ≤ n → ∀ g : C(Sp n, K), ∃ k, g.Homotopic (.const _ k)) →
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (HS 7) W) (_ : IsManifold (𝓡∂ 7) ∞ W)
      (_ : CompactSpace W) (_ : T2Space W) (_ : SecondCountableTopology W) (_ : SimplyConnectedSpace W)
      (U₀ U₁ : Opens W) (c₀ : (M × HS 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
      (c₁ : (N × HS 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₁) (F : C(W, K)), Disjoint (U₀ : Set W) (U₁ : Set W) ∧
      (Set.range fun x => (c₀ (x, 0)).1) ∪ (Set.range fun y => (c₁ (y, 0)).1) = ModelWithCorners.boundary (I := 𝓡∂ 7) W ∧
      (∀ x, F (c₀ (x, 0)).1 = f x) ∧ (∀ y, F (c₁ (y, 0)).1 = f (h.symm y)) ∧
      ∀ γ : C(Sp 2, W), ∃ (U : Opens W) (e : (Sp 2 × EuclideanSpace ℝ (Fin 5)) ≃ₘ⟮(𝓡 2).prod (𝓡 5), 𝓡∂ 7⟯ U),
        γ.Homotopic ⟨fun x => (e (x, 0)).1, by fun_prop⟩

def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 6); let HS := EuclideanHalfSpace
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 6) ∞ M] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M] [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold (𝓡 6) ∞ N] [CompactSpace N] [T2Space N]
    [SecondCountableTopology N] [SimplyConnectedSpace N] (K : Type) [TopologicalSpace K]
    [SimplyConnectedSpace K] (f : C(M, K)) (g : C(N, K)),
    let Cob (Q : ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (HS 7) W],
        C(M, W) → C(N, W) → C(W, K) → Prop) : Prop :=
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (HS 7) W) (_ : IsManifold (𝓡∂ 7) ∞ W)
        (_ : CompactSpace W) (_ : T2Space W) (_ : SecondCountableTopology W) (_ : SimplyConnectedSpace W)
        (U₀ U₁ : Opens W) (c₀ : (M × HS 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₀)
        (c₁ : (N × HS 1) ≃ₘ⟮(𝓡 6).prod (𝓡∂ 1), 𝓡∂ 7⟯ U₁) (F : C(W, K)),
        Disjoint (U₀ : Set W) (U₁ : Set W) ∧
        (Set.range fun x => (c₀ (x, 0)).1) ∪ (Set.range fun y => (c₁ (y, 0)).1) =
          ModelWithCorners.boundary (I := 𝓡∂ 7) W ∧
        (∀ x, F (c₀ (x, 0)).1 = f x) ∧ (∀ y, F (c₁ (y, 0)).1 = g y) ∧
        Q W ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ F
    IsIso (F2.map (TopCat.ofHom f)) → IsIso (F2.map (TopCat.ofHom g)) →
    Cob (fun W _ _ _ _ _ => ∀ γ : C(S2, W),
      ∃ (U : Opens W) (e : (S2 × EuclideanSpace ℝ (Fin 5)) ≃ₘ⟮(𝓡 2).prod (𝓡 5), 𝓡∂ 7⟯ U),
        γ.Homotopic ⟨fun x => (e (x, 0)).1, by fun_prop⟩) →
    Cob (fun _ _ _ _ _ F => IsIso (F2.map (TopCat.ofHom F)))

/-- Any unitary C-linear map on C^3 preserves the standard Kahler 2-form omega_0. -/
lemma unitary_preserves_omega0 (L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (hnorm : ∀ v, ∑ k : Fin 3, ‖L v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2)
    (u v : Fin 3 → ℂ) :
    ∑ k : Fin 3, ((L u k).re * (L v k).im - (L u k).im * (L v k).re) =
      ∑ k : Fin 3, ((u k).re * (v k).im - (u k).im * (v k).re) := by
  have h1 := hnorm (u + Complex.I • v)
  have h2 := hnorm (u - Complex.I • v)
  have hsub :
      (∑ k : Fin 3, ‖L (u + Complex.I • v) k‖ ^ 2) -
        (∑ k : Fin 3, ‖L (u - Complex.I • v) k‖ ^ 2) =
      (∑ k : Fin 3, ‖(u + Complex.I • v) k‖ ^ 2) -
        (∑ k : Fin 3, ‖(u - Complex.I • v) k‖ ^ 2) := by
    rw [h1, h2]
  have hterm : ∀ (a b : Fin 3 → ℂ) (k : Fin 3),
      ‖(a + Complex.I • b) k‖ ^ 2 - ‖(a - Complex.I • b) k‖ ^ 2 =
        -4 * ((a k).re * (b k).im - (a k).im * (b k).re) := by
    intro a b k
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hL1 : L (u + Complex.I • v) = L u + Complex.I • L v := by
    rw [map_add, map_smul]
  have hL2 : L (u - Complex.I • v) = L u - Complex.I • L v := by
    rw [map_sub, map_smul]
  rw [hL1, hL2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hsub
  simp_rw [hterm, ← Finset.mul_sum] at hsub
  linarith

/-- Any C-linear map on C^3 of determinant 1 preserves the complex volume determinant. -/
lemma sl3_preserves_det3 (L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (hdet : L.det = 1)
    (u v w : Fin 3 → ℂ) :
    (Matrix.of (fun i j : Fin 3 => ![L u, L v, L w] j i)).det =
      (Matrix.of (fun i j : Fin 3 => ![u, v, w] j i)).det := by
  let b := Pi.basisFun ℂ (Fin 3)
  let A : Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toMatrix b b L
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 => ![u, v, w] j i)
  have hAdet : A.det = 1 := by
    simpa [A, LinearMap.det_toMatrix] using hdet
  have hmul : A * M = Matrix.of (fun i j : Fin 3 => ![L u, L v, L w] j i) := by
    ext i j
    have hLvec : A.mulVec (![u, v, w] j) = L (![u, v, w] j) := by
      simp [A, b, LinearMap.toMatrix_mulVec_repr]
    have hEntry : (A * M) i j = (A.mulVec (![u, v, w] j)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, M]
    rw [hEntry, hLvec]
    fin_cases j <;> rfl
  rw [← hmul, Matrix.det_mul, hAdet, one_mul]

/-- Every element of SU(3) acting on C^3 + R = R^7 preserves the associative 3-form phi_0. -/
lemma su3_preserves_phi0 (L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (hdet : L.det = 1)
    (hnorm : ∀ v, ∑ k : Fin 3, ‖L v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2)
    (a b c : EuclideanSpace ℝ (Fin 7)) :
    let d (x y z : EuclideanSpace ℝ (Fin 7)) (i j k : Fin 7) :=
      x i * (y j * z k - y k * z j) - x j * (y i * z k - y k * z i) +
        x k * (y i * z j - y j * z i)
    let φ (x y z : EuclideanSpace ℝ (Fin 7)) :=
      d x y z 0 1 6 + d x y z 2 3 6 + d x y z 4 5 6 +
        d x y z 0 2 4 - d x y z 0 3 5 - d x y z 1 2 5 - d x y z 1 3 4
    let toC (x : EuclideanSpace ℝ (Fin 7)) : Fin 3 → ℂ :=
      ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]
    let lift (x : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
      WithLp.equiv 2 (Fin 7 → ℝ) |>.symm
        ![(L (toC x) 0).re, (L (toC x) 0).im,
          (L (toC x) 1).re, (L (toC x) 1).im,
          (L (toC x) 2).re, (L (toC x) 2).im, x 6]
    φ (lift a) (lift b) (lift c) = φ a b c := by
  intro d φ toC lift
  have hωab := unitary_preserves_omega0 L hnorm (toC a) (toC b)
  have hωac := unitary_preserves_omega0 L hnorm (toC a) (toC c)
  have hωbc := unitary_preserves_omega0 L hnorm (toC b) (toC c)
  have hΩ := congrArg Complex.re (sl3_preserves_det3 L hdet (toC a) (toC b) (toC c))
  have hc0 : ∀ (x y z : Fin 3 → ℂ), (![x, y, z] : Fin 3 → Fin 3 → ℂ) 0 = x := fun _ _ _ => rfl
  have hc1 : ∀ (x y z : Fin 3 → ℂ), (![x, y, z] : Fin 3 → Fin 3 → ℂ) 1 = y := fun _ _ _ => rfl
  have hc2 : ∀ (x y z : Fin 3 → ℂ), (![x, y, z] : Fin 3 → Fin 3 → ℂ) 2 = z := fun _ _ _ => rfl
  have hr0 : ∀ x, (toC x 0).re = x 0 := fun _ => rfl
  have hi0 : ∀ x, (toC x 0).im = x 1 := fun _ => rfl
  have hr1 : ∀ x, (toC x 1).re = x 2 := fun _ => rfl
  have hi1 : ∀ x, (toC x 1).im = x 3 := fun _ => rfl
  have hr2 : ∀ x, (toC x 2).re = x 4 := fun _ => rfl
  have hi2 : ∀ x, (toC x 2).im = x 5 := fun _ => rfl
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply,
    hc0, hc1, hc2, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    hr0, hi0, hr1, hi1, hr2, hi2] at hωab hωac hωbc hΩ
  have hL0 : ∀ x, (lift x) 0 = (L (toC x) 0).re := fun _ => rfl
  have hL1 : ∀ x, (lift x) 1 = (L (toC x) 0).im := fun _ => rfl
  have hL2 : ∀ x, (lift x) 2 = (L (toC x) 1).re := fun _ => rfl
  have hL3 : ∀ x, (lift x) 3 = (L (toC x) 1).im := fun _ => rfl
  have hL4 : ∀ x, (lift x) 4 = (L (toC x) 2).re := fun _ => rfl
  have hL5 : ∀ x, (lift x) 5 = (L (toC x) 2).im := fun _ => rfl
  have hL6 : ∀ x, (lift x) 6 = x 6 := fun _ => rfl
  dsimp only [φ, d]
  simp only [hL0, hL1, hL2, hL3, hL4, hL5, hL6]
  have hdt :
      ((L (toC a) 0).re * ((L (toC b) 0).im * c 6 - b 6 * (L (toC c) 0).im) -
        (L (toC a) 0).im * ((L (toC b) 0).re * c 6 - b 6 * (L (toC c) 0).re) +
        a 6 * ((L (toC b) 0).re * (L (toC c) 0).im - (L (toC b) 0).im * (L (toC c) 0).re)) +
      ((L (toC a) 1).re * ((L (toC b) 1).im * c 6 - b 6 * (L (toC c) 1).im) -
        (L (toC a) 1).im * ((L (toC b) 1).re * c 6 - b 6 * (L (toC c) 1).re) +
        a 6 * ((L (toC b) 1).re * (L (toC c) 1).im - (L (toC b) 1).im * (L (toC c) 1).re)) +
      ((L (toC a) 2).re * ((L (toC b) 2).im * c 6 - b 6 * (L (toC c) 2).im) -
        (L (toC a) 2).im * ((L (toC b) 2).re * c 6 - b 6 * (L (toC c) 2).re) +
        a 6 * ((L (toC b) 2).re * (L (toC c) 2).im - (L (toC b) 2).im * (L (toC c) 2).re)) =
      (a 0 * (b 1 * c 6 - b 6 * c 1) - a 1 * (b 0 * c 6 - b 6 * c 0) +
        a 6 * (b 0 * c 1 - b 1 * c 0)) +
      (a 2 * (b 3 * c 6 - b 6 * c 3) - a 3 * (b 2 * c 6 - b 6 * c 2) +
        a 6 * (b 2 * c 3 - b 3 * c 2)) +
      (a 4 * (b 5 * c 6 - b 6 * c 5) - a 5 * (b 4 * c 6 - b 6 * c 4) +
        a 6 * (b 4 * c 5 - b 5 * c 4)) := by
    linear_combination c 6 * hωab - b 6 * hωac + a 6 * hωbc
  linear_combination hdt + hΩ

/-- Precomposing an H_2-isomorphism with a homeomorphism yields an H_2-isomorphism. -/
lemma isIso_F2_comp_homeo {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] (h : M ≃ₜ N) (f : C(M, K))
    (hf : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (f.comp ⟨h.symm, h.symm.continuous⟩))) := by
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  have hcomp : TopCat.ofHom (f.comp ⟨h.symm, h.symm.continuous⟩) =
      (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of M) h.symm).hom ≫
        TopCat.ofHom f := by
    rfl
  change IsIso (F2.map (TopCat.ofHom (f.comp ⟨h.symm, h.symm.continuous⟩)))
  rw [hcomp, F2.map_comp]
  infer_instance

/-- 2-out-of-3 for H_2-isomorphisms along a composition P -> W -> K. -/
lemma isIso_F2_of_comp {P W K : Type} [TopologicalSpace P] [TopologicalSpace W]
    [TopologicalSpace K] (i : C(P, W)) (F : C(W, K))
    (hF : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom F)))
    (hFi : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (F.comp i)))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom i)) := by
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  have hcomp : TopCat.ofHom (F.comp i) = TopCat.ofHom i ≫ TopCat.ofHom F := rfl
  have hFi' : IsIso (F2.map (TopCat.ofHom i) ≫ F2.map (TopCat.ofHom F)) := by
    rw [← F2.map_comp, ← hcomp]
    exact hFi
  exact IsIso.of_isIso_comp_right (F2.map (TopCat.ofHom i)) (F2.map (TopCat.ofHom F))

theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM hN ⟨hHomeo⟩
  dsimp only [H1, H2, H3] at h1 h2 h3
  obtain ⟨K, tK, scK, f, hK3, hfIso⟩ := h1 M
  have hgIso := isIso_F2_comp_homeo hHomeo f hfIso
  have hCob0 := h2 M N hHomeo K f hM hN hK3
  obtain ⟨W, tW, cW, mW, kW, hW, sW, scW, U₀, U₁, c₀, c₁, F, hdisj, hbd, hFM, hFN, hFIso⟩ :=
    h3 M N K f (f.comp ⟨hHomeo.symm, hHomeo.symm.continuous⟩) hfIso hgIso hCob0
  have hFM_eq : F.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ = f := by
    ext x
    exact hFM x
  have hFN_eq : F.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ =
      f.comp ⟨hHomeo.symm, hHomeo.symm.continuous⟩ := by
    ext y
    exact hFN y
  have hFMIso :
      IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (F.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩))) := by
    rw [hFM_eq]
    exact hfIso
  have hFNIso :
      IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (F.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩))) := by
    rw [hFN_eq]
    exact hgIso
  refine ⟨W, tW, cW, mW, kW, hW, sW, scW, U₀, U₁, c₀, c₁, hdisj, hbd, ?_, ?_⟩
  · exact isIso_F2_of_comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ F hFIso hFMIso
  · exact isIso_F2_of_comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ F hFIso hFNIso

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1
