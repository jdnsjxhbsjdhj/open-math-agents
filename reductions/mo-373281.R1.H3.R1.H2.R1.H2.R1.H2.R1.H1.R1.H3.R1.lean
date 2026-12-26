import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 (Zhubr Spin-bordism
injectivity over a 2-Postnikov stage) via the Kreck-Su / Kirby-Siebenmann Spin-to-TopSpin
fiber factorization and Spin(7) boundary gluing:

  * Proved directly in this file:
    1. Algebraic Clifford-Spin(7) identities for the octonion multiplication map mu : R^7 x R^8 -> R^8:
       left negation, exact Clifford relation mu v (mu v x) = -(||v||^2) . x, norm multiplicativity
       ||mu v x|| = ||v|| * ||x||, and Spin(7) frame orientation reversal F |-> -F preserving Z W.
    2. Compact-Hausdorff closed-set pasting lemma along glued manifold boundaries: continuous maps
       on compact W1 and W2 agreeing on the common boundary component B assemble to a continuous
       map on the glued manifold W = W1 U_B W2.
    3. Pushforward of 2-torsion S^2-classes and cobordism homotopies along i : M -> P, collar
       homotopy equalization on B (via single_collar_upgrade from the grandparent reduction, leaving
       U0 and U1 untouched), and pasting onto the glued Spin(7) cobordism W.
  * Remaining hypotheses:
    * H1: Kirby-Siebenmann Spin-to-TopSpin bordism difference over M: for homeomorphic closed simply
      connected smooth Spin(7)-collared 6-manifolds M, N, (M, id_M) and (N, h^{-1}) are
      Spin(7)-cobordant over M modulo a closed simply connected Spin(7)-collared 6-manifold B mapped
      to M via a 2-torsion S^2-map (2 * H_2(f) = 0).
    * H2: Universal Spin(7) null-bordism of 2-torsion S^2-maps into simply connected 2-types:
      every closed simply connected Spin(7)-collared 6-manifold B mapped to a simply connected
      2-type P via B -> S^2 -> P with 2 * H_2(f) = 0 bounds a compact smooth Spin(7) 7-manifold
      over P (reflecting the vanishing of Omega_6^Spin(S^2) -> Omega_6^Spin(K(Z/2, 2))).
    * H3: Pure smooth Spin(7) boundary gluing: gluing a compact smooth Spin(7) 7-manifold X with
      boundary M u N u B to a compact smooth Spin(7) 7-manifold Y with boundary B along a simply
      connected 6-manifold B (no maps to P, no homeomorphism h, no homotopies).
-/

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open scoped ContDiff Manifold Topology
open TopologicalSpace ContinuousMap Function Set Metric CategoryTheory AlgebraicTopology TopCat

/-- Kirby-Siebenmann Spin-to-TopSpin bordism difference over M: homeomorphic closed simply connected
smooth Spin(7)-collared 6-manifolds are Spin(7)-cobordant over M modulo a simply connected
Spin(7)-collared 6-manifold mapped via a 2-torsion S^2-class. -/
def H1 : Prop :=
 let S n:=EuclideanSpace ℝ (Fin n);let E:=S 7;let R:=S 8;let H:=EuclideanHalfSpace;let J:=(𝓡 6).prod (𝓡∂ 1);let I:=𝓡∂ 7
 let K P [TopologicalSpace P]:=CompactSpace P∧T2Space P∧SecondCountableTopology P
 let μ (v:E) (x:R):R:=WithLp.toLp 2 (Fin.cons (-∑ k,v k*x k.succ) fun k=>let s:=Pi.single k (1:ℝ);let y j:=x j.succ;let d i j l:=v i*(y j*s l-y l*s j)-v j*(y i*s l-y l*s i)+v l*(y i*s j-y j*s i);v k*x 0+(d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4))
 let Z W [TopologicalSpace W] [ChartedSpace (H 7) W]:=let c:=extChartAt I;let t p q u:=c q ((c p).symm u)
 ∃ (U:W→Set E) (F:W→E→E→L[ℝ] E) (G:W→W→E→R→L[ℝ] R),let V p q:={z|z∈U p∧(c p).symm z∈(c q).source∧t p q z∈U q}
 (∀ p,IsOpen (I⁻¹' U p)∧c p p∈U p∧U p⊆(c p).target∧ContDiffOn ℝ ∞ (F p) (U p)∧∀ z∈U p,Bijective (F p z))∧∀ p q,ContDiffOn ℝ ∞ (G p q) (V p q)∧∀ z∈V p q,let g:=G p q z;(∀ x,‖g x‖=‖x‖)∧(∀ w x,g (μ (F p z w) x)=μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I) z w)) (g x))∧∀ r,z∈V p r→∀ x,G q r (t p q z) (g x)=G p r z x
 let L P [TopologicalSpace P] [ChartedSpace (S 6) P]:=IsManifold (𝓡 6) ∞ P∧K P∧SimplyConnectedSpace P∧∃ (Q:Type) (_:TopologicalSpace Q) (_:ChartedSpace (H 7) Q) (_:(P×H 1)≃ₘ⟮J,I⟯ Q),IsManifold I ∞ Q∧Z Q
 let S2:=sphere (0:S 3) 1
 ∀ (M N:Type) [TopologicalSpace M] [ChartedSpace (S 6) M] [TopologicalSpace N] [ChartedSpace (S 6) N] (h:M≃ₜN),L M→L N→
 ∃ (B W:Type) (_:TopologicalSpace B) (_:ChartedSpace (S 6) B) (q:C(B,S2)) (f:C(S2,M)) (_:TopologicalSpace W) (_:ChartedSpace (H 7) W) (U V O:Opens W) (a:(M×H 1)≃ₘ⟮J,I⟯ U) (b:(N×H 1)≃ₘ⟮J,I⟯ V) (c:(B×H 1)≃ₘ⟮J,I⟯ O) (F:C(W,M)),
 let b₀:C(M,W):=⟨fun x=>(a (x,0)).1,by fun_prop⟩;let b₁:C(N,W):=⟨fun y=>(b (y,0)).1,by fun_prop⟩;let b₂:C(B,W):=⟨fun z=>(c (z,0)).1,by fun_prop⟩
 L B∧2•((singularHomologyFunctor _ 2).obj (ModuleCat.of ℤ ℤ)).map (ofHom f)=0∧IsManifold I ∞ W∧K W∧Z W∧(U:Set W)∩V=∅∧((U:Set W)∪V)∩O=∅∧range b₀∪range b₁∪range b₂=I.boundary W∧(F.comp b₀).Homotopic (.id M)∧(F.comp b₁).Homotopic ⟨h.symm,h.symm.2⟩∧(F.comp b₂).Homotopic (f.comp q)

/-- Universal Spin(7) null-bordism of 2-torsion S^2-maps into simply connected 2-types. -/
def H2 : Prop :=
  let S n:=EuclideanSpace ℝ (Fin n);let E:=S 7;let R:=S 8;let H:=EuclideanHalfSpace;let J:=(𝓡 6).prod (𝓡∂ 1);let I:=𝓡∂ 7
  let K P [TopologicalSpace P]:=CompactSpace P∧T2Space P∧SecondCountableTopology P
  let μ (v:E) (x:R):R:=WithLp.toLp 2 (Fin.cons (-∑ k,v k*x k.succ) fun k=>let s:=Pi.single k (1:ℝ);let y j:=x j.succ;let d i j l:=v i*(y j*s l-y l*s j)-v j*(y i*s l-y l*s i)+v l*(y i*s j-y j*s i);v k*x 0+(d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4))
  let Z W [TopologicalSpace W] [ChartedSpace (H 7) W]:=let c:=extChartAt I;let t p q u:=c q ((c p).symm u)
  ∃ (U:W→Set E) (F:W→E→E→L[ℝ] E) (G:W→W→E→R→L[ℝ] R),let V p q:={z|z∈U p∧(c p).symm z∈(c q).source∧t p q z∈U q}
  (∀ p,IsOpen (I⁻¹' U p)∧c p p∈U p∧U p⊆(c p).target∧ContDiffOn ℝ ∞ (F p) (U p)∧∀ z∈U p,Bijective (F p z))∧∀ p q,ContDiffOn ℝ ∞ (G p q) (V p q)∧∀ z∈V p q,let g:=G p q z;(∀ x,‖g x‖=‖x‖)∧(∀ w x,g (μ (F p z w) x)=μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I) z w)) (g x))∧∀ r,z∈V p r→∀ x,G q r (t p q z) (g x)=G p r z x
  let L P [TopologicalSpace P] [ChartedSpace (S 6) P]:=IsManifold (𝓡 6) ∞ P∧K P∧SimplyConnectedSpace P∧∃ (Q:Type) (_:TopologicalSpace Q) (_:ChartedSpace (H 7) Q) (_:(P×H 1)≃ₘ⟮J,I⟯ Q),IsManifold I ∞ Q∧Z Q
  let S2:=sphere (0:S 3) 1
  ∀ (B P:Type) [TopologicalSpace B] [ChartedSpace (S 6) B] [TopologicalSpace P] [SimplyConnectedSpace P] (q:C(B,S2)) (f:C(S2,P)),L B→
  (∀ n≥3,∀ g:C(sphere (0:S (n+1)) 1,P),∃ p,g.Homotopic (.const _ p))→
  2•((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (.of ℤ ℤ)).map (ofHom f)=0→
  ∃ (W:Type) (_:TopologicalSpace W) (_:ChartedSpace (H 7) W) (V:Opens W) (d:(B×H 1)≃ₘ⟮J,I⟯ V) (F:C(W,P)),
  IsManifold I ∞ W∧K W∧Z W∧(range fun z=>(d (z,0)).1)=I.boundary W∧(F.comp ⟨fun z=>(d (z,0)).1,by fun_prop⟩).Homotopic (f.comp q)

/-- Pure smooth Spin(7) boundary gluing along a closed simply connected 6-manifold B. -/
def H3 : Prop :=
  let S n:=EuclideanSpace ℝ (Fin n);let E:=S 7;let R:=S 8;let H:=EuclideanHalfSpace;let J:=(𝓡 6).prod (𝓡∂ 1);let I:=𝓡∂ 7
  let K P [TopologicalSpace P]:=CompactSpace P∧T2Space P∧SecondCountableTopology P
  let μ (v:E) (x:R):R:=WithLp.toLp 2 (Fin.cons (-∑ k,v k*x k.succ) fun k=>let s:=Pi.single k (1:ℝ);let y j:=x j.succ;let d i j l:=v i*(y j*s l-y l*s j)-v j*(y i*s l-y l*s i)+v l*(y i*s j-y j*s i);v k*x 0+(d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4))
  let Z W [TopologicalSpace W] [ChartedSpace (H 7) W]:=let c:=extChartAt I;let t p q u:=c q ((c p).symm u)
  ∃ (U:W→Set E) (F:W→E→E→L[ℝ] E) (G:W→W→E→R→L[ℝ] R),let V p q:={z|z∈U p∧(c p).symm z∈(c q).source∧t p q z∈U q}
  (∀ p,IsOpen (I⁻¹' U p)∧c p p∈U p∧U p⊆(c p).target∧ContDiffOn ℝ ∞ (F p) (U p)∧∀ z∈U p,Bijective (F p z))∧∀ p q,ContDiffOn ℝ ∞ (G p q) (V p q)∧∀ z∈V p q,let g:=G p q z;(∀ x,‖g x‖=‖x‖)∧(∀ w x,g (μ (F p z w) x)=μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I) z w)) (g x))∧∀ r,z∈V p r→∀ x,G q r (t p q z) (g x)=G p r z x
  let M7 W [TopologicalSpace W] [ChartedSpace (H 7) W]:=IsManifold I ∞ W∧K W∧Z W
  let e {P W} {U:Set W} (c:P×H 1→U) x:=(c (x,0)).1
  ∀ (M N B X Y:Type) [TopologicalSpace M] [ChartedSpace (S 6) M] [TopologicalSpace N] [ChartedSpace (S 6) N] [TopologicalSpace B] [ChartedSpace (S 6) B] [TopologicalSpace X] [ChartedSpace (H 7) X] [TopologicalSpace Y] [ChartedSpace (H 7) Y]
  (U V O:Opens X) (a:(M×H 1)≃ₘ⟮J,I⟯ U) (b:(N×H 1)≃ₘ⟮J,I⟯ V) (c:(B×H 1)≃ₘ⟮J,I⟯ O) (Q:Opens Y) (d:(B×H 1)≃ₘ⟮J,I⟯ Q),
  SimplyConnectedSpace B∧M7 X∧M7 Y∧(U:Set X)∩V=∅∧((U:Set X)∪V)∩O=∅∧range (e a)∪range (e b)∪range (e c)=I.boundary X∧range (e d)=I.boundary Y→
  ∃ (W:Type) (_:TopologicalSpace W) (_:ChartedSpace (H 7) W) (p:C(X,W)) (q:C(Y,W)) (A D:Opens W) (f:(M×H 1)≃ₘ⟮J,I⟯ A) (g:(N×H 1)≃ₘ⟮J,I⟯ D),
  M7 W∧(A:Set W)∩D=∅∧range (e f)∪range (e g)=I.boundary W∧Injective p∧Injective q∧range p∪range q=univ∧(∀ u v,p u=q v↔∃ z,u=e c z∧v=e d z)∧(∀ x,e f x=p (e a x))∧(∀ y,e g y=p (e b y))

section Helpers

/-! Part 1: Algebraic Clifford-Spin(7) identities and Spin(7) orientation reversal -/

private abbrev E7 := EuclideanSpace ℝ (Fin 7)
private abbrev E8 := EuclideanSpace ℝ (Fin 8)

private def octMul (v : E7) (x : E8) : E8 :=
  WithLp.toLp 2 (Fin.cons (-∑ k, v k * x k.succ) fun k =>
    let y := WithLp.toLp 2 fun j => x j.succ
    let z := WithLp.toLp 2 (Pi.single k (1 : ℝ))
    let d i j l := v i * (y j * z l - y l * z j) - v j * (y i * z l - y l * z i) +
      v l * (y i * z j - y j * z i)
    v k * x 0 + (d 0 1 6 + d 2 3 6 + d 4 5 6 + d 0 2 4 - d 0 3 5 - d 1 2 5 - d 1 3 4))

private lemma octMul_apply_zero (v : E7) (x : E8) :
    octMul v x 0 = -(v 0 * x 1 + v 1 * x 2 + v 2 * x 3 + v 3 * x 4 + v 4 * x 5 + v 5 * x 6 + v 6 * x 7) := by
  change -∑ k : Fin 7, v k * x k.succ = _
  simp [Fin.sum_univ_seven]

private lemma octMul_apply_1 (v : E7) (x : E8) :
    octMul v x 1 = v 0 * x 0 + v 1 * x 7 - v 6 * x 2 + v 2 * x 5 - v 4 * x 3 - v 3 * x 6 + v 5 * x 4 := by
  change v 0 * x 0 + _ = _
  simp; ring

private lemma octMul_apply_2 (v : E7) (x : E8) :
    octMul v x 2 = v 1 * x 0 - v 0 * x 7 + v 6 * x 1 - v 2 * x 6 + v 5 * x 3 - v 3 * x 5 + v 4 * x 4 := by
  change v 1 * x 0 + _ = _
  simp; ring

private lemma octMul_apply_3 (v : E7) (x : E8) :
    octMul v x 3 = v 2 * x 0 + v 3 * x 7 - v 6 * x 4 - v 0 * x 5 + v 4 * x 1 + v 1 * x 6 - v 5 * x 2 := by
  change v 2 * x 0 + _ = _
  simp; ring

private lemma octMul_apply_4 (v : E7) (x : E8) :
    octMul v x 4 = v 3 * x 0 - v 2 * x 7 + v 6 * x 3 + v 0 * x 6 - v 5 * x 1 + v 1 * x 5 - v 4 * x 2 := by
  change v 3 * x 0 + _ = _
  simp; ring

private lemma octMul_apply_5 (v : E7) (x : E8) :
    octMul v x 5 = v 4 * x 0 + v 5 * x 7 - v 6 * x 6 + v 0 * x 3 - v 2 * x 1 - v 1 * x 4 + v 3 * x 2 := by
  change v 4 * x 0 + _ = _
  simp; ring

private lemma octMul_apply_6 (v : E7) (x : E8) :
    octMul v x 6 = v 5 * x 0 - v 4 * x 7 + v 6 * x 5 - v 0 * x 4 + v 3 * x 1 - v 1 * x 3 + v 2 * x 2 := by
  change v 5 * x 0 + _ = _
  simp; ring

private lemma octMul_apply_7 (v : E7) (x : E8) :
    octMul v x 7 = v 6 * x 0 + v 0 * x 2 - v 1 * x 1 + v 2 * x 4 - v 3 * x 3 + v 4 * x 6 - v 5 * x 5 := by
  change v 6 * x 0 + _ = _
  simp; ring

/-- Left negation of octonion Clifford multiplication. -/
lemma octMul_neg_left (v : E7) (x : E8) : octMul (-v) x = -octMul v x := by
  ext i
  fin_cases i
  · change octMul (-v) x 0 = -(octMul v x 0); rw [octMul_apply_zero, octMul_apply_zero]; simp; ring
  · change octMul (-v) x 1 = -(octMul v x 1); rw [octMul_apply_1, octMul_apply_1]; simp; ring
  · change octMul (-v) x 2 = -(octMul v x 2); rw [octMul_apply_2, octMul_apply_2]; simp; ring
  · change octMul (-v) x 3 = -(octMul v x 3); rw [octMul_apply_3, octMul_apply_3]; simp; ring
  · change octMul (-v) x 4 = -(octMul v x 4); rw [octMul_apply_4, octMul_apply_4]; simp; ring
  · change octMul (-v) x 5 = -(octMul v x 5); rw [octMul_apply_5, octMul_apply_5]; simp; ring
  · change octMul (-v) x 6 = -(octMul v x 6); rw [octMul_apply_6, octMul_apply_6]; simp; ring
  · change octMul (-v) x 7 = -(octMul v x 7); rw [octMul_apply_7, octMul_apply_7]; simp; ring

/-- Exact Clifford algebra Cl_7 relation: mu(v, mu(v, x)) = -||v||^2 . x. -/
lemma octMul_sq (v : E7) (x : E8) : octMul v (octMul v x) = -(‖v‖ ^ 2) • x := by
  have hv2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_seven, Real.norm_eq_abs, sq_abs]
  ext i
  fin_cases i
  · change octMul v (octMul v x) 0 = -(‖v‖ ^ 2) * x 0
    rw [octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_3, octMul_apply_4,
      octMul_apply_5, octMul_apply_6, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 1 = -(‖v‖ ^ 2) * x 1
    rw [octMul_apply_1, octMul_apply_zero, octMul_apply_2, octMul_apply_3, octMul_apply_4,
      octMul_apply_5, octMul_apply_6, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 2 = -(‖v‖ ^ 2) * x 2
    rw [octMul_apply_2, octMul_apply_zero, octMul_apply_1, octMul_apply_3, octMul_apply_4,
      octMul_apply_5, octMul_apply_6, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 3 = -(‖v‖ ^ 2) * x 3
    rw [octMul_apply_3, octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_4,
      octMul_apply_5, octMul_apply_6, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 4 = -(‖v‖ ^ 2) * x 4
    rw [octMul_apply_4, octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_3,
      octMul_apply_5, octMul_apply_6, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 5 = -(‖v‖ ^ 2) * x 5
    rw [octMul_apply_5, octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_3,
      octMul_apply_4, octMul_apply_6, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 6 = -(‖v‖ ^ 2) * x 6
    rw [octMul_apply_6, octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_3,
      octMul_apply_4, octMul_apply_5, octMul_apply_7, hv2]; ring
  · change octMul v (octMul v x) 7 = -(‖v‖ ^ 2) * x 7
    rw [octMul_apply_7, octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_3,
      octMul_apply_4, octMul_apply_5, octMul_apply_6, hv2]; ring

/-- Norm multiplicativity of octonion Clifford multiplication: ||mu(v, x)|| = ||v|| * ||x||. -/
lemma octMul_norm (v : E7) (x : E8) : ‖octMul v x‖ = ‖v‖ * ‖x‖ := by
  have hsq : ‖octMul v x‖ ^ 2 = (‖v‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_seven, Fin.sum_univ_eight, Real.norm_eq_abs, sq_abs,
      octMul_apply_zero, octMul_apply_1, octMul_apply_2, octMul_apply_3,
      octMul_apply_4, octMul_apply_5, octMul_apply_6, octMul_apply_7]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg x))).mp hsq

/-- Orientation reversal for Spin(7)-structures in dimension 7: negating the local frames F |-> -F
preserves the Spin(7) Clifford equivariance and cocycle conditions while reversing det(-I_7) = -1. -/
lemma spin7_neg_frame (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 7) W]
    (U : W → Set E7) (F : W → E7 → E7 →L[ℝ] E7) (G : W → W → E7 → E8 →L[ℝ] E8)
    (h1 : ∀ p, IsOpen ((𝓡∂ 7) ⁻¹' U p) ∧ extChartAt (𝓡∂ 7) p p ∈ U p ∧
      U p ⊆ (extChartAt (𝓡∂ 7) p).target ∧ ContDiffOn ℝ ∞ (F p) (U p) ∧
      ∀ z ∈ U p, Bijective (F p z))
    (h2 : ∀ p q,
      let c := extChartAt (𝓡∂ 7); let t p q u := c q ((c p).symm u)
      let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
      ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q,
        let g := G p q z
        (∀ x, ‖g x‖ = ‖x‖) ∧
        (∀ w x, g (octMul (F p z w) x) =
          octMul (F q (t p q z) (fderivWithin ℝ (t p q) (range (𝓡∂ 7)) z w)) (g x)) ∧
        ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (g x) = G p r z x) :
    let F' : W → E7 → E7 →L[ℝ] E7 := fun p z => -F p z
    (∀ p, IsOpen ((𝓡∂ 7) ⁻¹' U p) ∧ extChartAt (𝓡∂ 7) p p ∈ U p ∧
      U p ⊆ (extChartAt (𝓡∂ 7) p).target ∧ ContDiffOn ℝ ∞ (F' p) (U p) ∧
      ∀ z ∈ U p, Bijective (F' p z)) ∧
    ∀ p q,
      let c := extChartAt (𝓡∂ 7); let t p q u := c q ((c p).symm u)
      let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
      ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q,
        let g := G p q z
        (∀ x, ‖g x‖ = ‖x‖) ∧
        (∀ w x, g (octMul (F' p z w) x) =
          octMul (F' q (t p q z) (fderivWithin ℝ (t p q) (range (𝓡∂ 7)) z w)) (g x)) ∧
        ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (g x) = G p r z x := by
  refine ⟨fun p => ⟨(h1 p).1, (h1 p).2.1, (h1 p).2.2.1, (h1 p).2.2.2.1.neg, fun z hz => ?_⟩,
    fun p q => ⟨(h2 p q).1, fun z hz => ⟨((h2 p q).2 z hz).1, fun w x => ?_, ((h2 p q).2 z hz).2.2⟩⟩⟩
  · have hb := (h1 p).2.2.2.2 z hz
    refine ⟨fun a b hab => hb.1 (neg_inj.mp hab), fun y => ?_⟩
    obtain ⟨a, ha⟩ := hb.2 (-y)
    exact ⟨a, by change -(F p z a) = y; rw [ha, neg_neg]⟩
  · change G p q z (octMul (-(F p z w)) x) =
      octMul (-(F q (extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z))
        (fderivWithin ℝ (fun u => extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm u))
          (range (𝓡∂ 7)) z w))) (G p q z x)
    rw [octMul_neg_left, octMul_neg_left, map_neg, ((h2 p q).2 z hz).2.1 w x]

/-! Part 2: Compact-Hausdorff closed-set pasting along glued boundaries -/

/-- Pasting two continuous maps on compact spaces W1 and W2 onto a T2 space W covered by two
continuous injections p1 : W1 -> W and p2 : W2 -> W whose images meet exactly along B. -/
lemma closed_paste_of_gluing {B W₁ W₂ W P : Type}
    [TopologicalSpace W₁] [CompactSpace W₁]
    [TopologicalSpace W₂] [CompactSpace W₂]
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace P]
    (p₁ : C(W₁, W)) (p₂ : C(W₂, W))
    (b₂₁ : B → W₁) (b₂₂ : B → W₂)
    (hp₁_inj : Injective p₁) (hp₂_inj : Injective p₂)
    (hcov : range p₁ ∪ range p₂ = univ)
    (hglue : ∀ a b, p₁ a = p₂ b ↔ ∃ z : B, a = b₂₁ z ∧ b = b₂₂ z)
    (F₁ : C(W₁, P)) (F₂ : C(W₂, P))
    (hagree : ∀ z : B, F₁ (b₂₁ z) = F₂ (b₂₂ z)) :
    ∃ F : C(W, P), (∀ a : W₁, F (p₁ a) = F₁ a) ∧ (∀ b : W₂, F (p₂ b) = F₂ b) := by
  classical
  have hmem : ∀ w : W, w ∈ range p₁ ∨ w ∈ range p₂ := fun w => by
    have hw : w ∈ range p₁ ∪ range p₂ := hcov.symm ▸ mem_univ w
    exact hw
  let Ffun : W → P := fun w =>
    if hw : w ∈ range p₁ then F₁ hw.choose
    else F₂ ((hmem w).resolve_left hw).choose
  have hF₁ : ∀ a : W₁, Ffun (p₁ a) = F₁ a := by
    intro a
    have hw : p₁ a ∈ range p₁ := ⟨a, rfl⟩
    change (if h : p₁ a ∈ range p₁ then F₁ h.choose else _) = F₁ a
    rw [dif_pos hw]
    exact congrArg F₁ (hp₁_inj hw.choose_spec)
  have hF₂ : ∀ b : W₂, Ffun (p₂ b) = F₂ b := by
    intro b
    by_cases hw : p₂ b ∈ range p₁
    · change (if h : p₂ b ∈ range p₁ then F₁ h.choose else _) = F₂ b
      rw [dif_pos hw]
      obtain ⟨z, hz1, hz2⟩ := (hglue hw.choose b).mp hw.choose_spec
      rw [hz1, hz2]
      exact hagree z
    · change (if h : p₂ b ∈ range p₁ then F₁ h.choose else F₂ ((hmem (p₂ b)).resolve_left h).choose) = F₂ b
      rw [dif_neg hw]
      exact congrArg F₂ (hp₂_inj ((hmem (p₂ b)).resolve_left hw).choose_spec)
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_isClosed]
    intro S hS
    have hpre : Ffun ⁻¹' S = p₁ '' (F₁ ⁻¹' S) ∪ p₂ '' (F₂ ⁻¹' S) := by
      ext w
      constructor
      · intro hwS
        rcases hmem w with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · left; refine ⟨a, ?_, rfl⟩; simpa [hF₁ a] using hwS
        · right; refine ⟨b, ?_, rfl⟩; simpa [hF₂ b] using hwS
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · simpa [hF₁ a] using ha
        · simpa [hF₂ b] using hb
    rw [hpre]
    have hK₁ : IsClosed (p₁ '' (F₁ ⁻¹' S)) :=
      ((hS.preimage F₁.continuous).isCompact.image p₁.continuous).isClosed
    have hK₂ : IsClosed (p₂ '' (F₂ ⁻¹' S)) :=
      ((hS.preimage F₂.continuous).isCompact.image p₂.continuous).isClosed
    exact hK₁.union hK₂
  exact ⟨⟨Ffun, hF_cont⟩, hF₁, hF₂⟩

end Helpers

/-! Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 M N tM cM tN cN h P tP scP ι hLM hLN hP3 _hιIso
  dsimp only [H1, H2, H3] at h1 h2 h3
  let _ := tM; let _ := cM; let _ := tN; let _ := cN; let _ := tP; have _ := scP
  rcases h1 M N h hLM hLN with
    ⟨B, W₁, tB, cB, q, f₀, tW₁, cW₁, U₀, U₁, U₂, c₀, c₁, c₂, F₀,
     hLB, hf₀2, mW₁, ⟨kW₁, hW₁, sW₁⟩, zW₁, hd01, hd012, hbd₁, hF₀0, hF₀1, hF₀2⟩
  let _ := tB; let _ := cB; let _ := tW₁; let _ := cW₁
  have _ := mW₁; have _ := kW₁; have _ := hW₁; have _ := sW₁
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, P) := ι.comp f₀
  let F₁ : C(W₁, P) := ι.comp F₀
  have hf2 : 2 • ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (.of ℤ ℤ)).map (ofHom f) = 0 := by
    let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
    have hcomp : ofHom f = ofHom f₀ ≫ ofHom ι := rfl
    change 2 • F2.map (ofHom f) = 0
    rw [hcomp, F2.map_comp, ← Preadditive.nsmul_comp, hf₀2, Limits.zero_comp]
  rcases h2 B P q f hLB hP3 hf2 with
    ⟨W₂, tW₂, cW₂, V₂, d₂, F₂, mW₂, ⟨kW₂, hW₂, sW₂⟩, zW₂, hbd₂, hF₂2⟩
  let _ := tW₂; let _ := cW₂; have _ := mW₂; have _ := kW₂; have _ := hW₂; have _ := sW₂
  have _ : CompactSpace B := hLB.2.1.1
  have hF₁0 : (F₁.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩).Homotopic ι := by
    have h1' : F₁.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ =
        ι.comp (F₀.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩) := rfl
    rw [h1']
    have h2' : (ι.comp (F₀.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩)).Homotopic (ι.comp (.id M)) :=
      ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl ι) hF₀0
    simpa using h2'
  have hF₁1 : (F₁.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩).Homotopic
      (ι.comp ⟨h.symm, by fun_prop⟩) := by
    have h1' : F₁.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ =
        ι.comp (F₀.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩) := rfl
    rw [h1']
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl ι) hF₀1
  have hF₁2 : (F₁.comp ⟨fun z => (c₂ (z, 0)).1, by fun_prop⟩).Homotopic (f.comp q) := by
    have h1' : F₁.comp ⟨fun z => (c₂ (z, 0)).1, by fun_prop⟩ =
        ι.comp (F₀.comp ⟨fun z => (c₂ (z, 0)).1, by fun_prop⟩) := rfl
    have h2' : f.comp q = ι.comp (f₀.comp q) := rfl
    rw [h1', h2']
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl ι) hF₀2
  have hhomB : (F₁.comp ⟨fun z => (c₂ (z, 0)).1, by fun_prop⟩).Homotopic
      (F₂.comp ⟨fun z => (d₂ (z, 0)).1, by fun_prop⟩) :=
    hF₁2.trans hF₂2.symm
  obtain ⟨F₁', hF₁'_B, hF₁'_out⟩ :=
    OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1.single_collar_upgrade
      U₂ c₂.toHomeomorph F₁ (F₂.comp ⟨fun z => (d₂ (z, 0)).1, by fun_prop⟩) hhomB
  rcases h3 M N B W₁ W₂ U₀ U₁ U₂ c₀ c₁ c₂ V₂ d₂
      ⟨hLB.2.2.1, ⟨mW₁, ⟨kW₁, hW₁, sW₁⟩, zW₁⟩, ⟨mW₂, ⟨kW₂, hW₂, sW₂⟩, zW₂⟩,
       hd01, hd012, hbd₁, hbd₂⟩ with
    ⟨W, tW, cW, p₁, p₂, U₀', U₁', c₀', c₁', ⟨mW, ⟨kW, hW, sW⟩, zW⟩, hdisj, hbd,
     hp₁_inj, hp₂_inj, hcov, hglue, hc₀'_eq, hc₁'_eq⟩
  let _ := tW; let _ := cW; have _ := mW; have _ := kW; have _ := hW; have _ := sW
  obtain ⟨F, hF_p₁, _hF_p₂⟩ := closed_paste_of_gluing p₁ p₂
    (fun z : B => (c₂ (z, 0)).1) (fun z : B => (d₂ (z, 0)).1)
    hp₁_inj hp₂_inj hcov hglue F₁' F₂ hF₁'_B
  have hd02 : Disjoint (U₀ : Set W₁) U₂ := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨h0, h2⟩
    have : w ∈ ((U₀ : Set W₁) ∪ U₁) ∩ U₂ := ⟨Or.inl h0, h2⟩
    rw [hd012] at this; exact this
  have hd12 : Disjoint (U₁ : Set W₁) U₂ := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨h1', h2⟩
    have : w ∈ ((U₀ : Set W₁) ∪ U₁) ∩ U₂ := ⟨Or.inr h1', h2⟩
    rw [hd012] at this; exact this
  have hFM_eq : F.comp ⟨fun x => (c₀' (x, 0)).1, by fun_prop⟩ =
      F₁.comp ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩ := by
    ext x
    change F (c₀' (x, 0)).1 = F₁ (c₀ (x, 0)).1
    rw [hc₀'_eq x, hF_p₁ (c₀ (x, 0)).1]
    exact hF₁'_out (c₀ (x, 0)).1 (disjoint_left.mp hd02 (c₀ (x, 0)).2)
  have hFN_eq : F.comp ⟨fun y => (c₁' (y, 0)).1, by fun_prop⟩ =
      F₁.comp ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩ := by
    ext y
    change F (c₁' (y, 0)).1 = F₁ (c₁ (y, 0)).1
    rw [hc₁'_eq y, hF_p₁ (c₁ (y, 0)).1]
    exact hF₁'_out (c₁ (y, 0)).1 (disjoint_left.mp hd12 (c₁ (y, 0)).2)
  have hFM : (F.comp ⟨fun x => (c₀' (x, 0)).1, by fun_prop⟩).Homotopic ι := by
    rw [hFM_eq]; exact hF₁0
  have hFN : (F.comp ⟨fun y => (c₁' (y, 0)).1, by fun_prop⟩).Homotopic
      (ι.comp ⟨h.symm, by fun_prop⟩) := by
    rw [hFN_eq]; exact hF₁1
  exact ⟨W, tW, cW, U₀', U₁', c₀', c₁', F, mW, ⟨kW, hW, sW⟩, zW,
    Set.disjoint_iff_inter_eq_empty.mpr hdisj, hbd, hFM, hFN⟩

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
