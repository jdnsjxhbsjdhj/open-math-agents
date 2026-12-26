import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 eliminating G2-structures via
an explicit Spin(7) <-> G2 bridge and isolating the 2-Postnikov factorization and Zhubr
Spin-bordism injectivity theorem:

  * Proved directly in this file:
    1. Algebraic G2 subset SO(7) theorem: every R-linear endomorphism L of R^7 preserving the
       standard associative 3-form phi0 preserves the Euclidean inner product and has det L = 1
       (proved via the invariant 7-form iota_u phi0 /\ iota_v phi0 /\ phi0 = 144 <u, v> vol0).
    2. G2 -> Spin(7) bridge: every smooth 7-manifold with boundary carrying a smooth G2-structure
       canonically carries a smooth Spin(7)-structure (realized via octonion left multiplication
       on R^8 and the block-diagonal lift 1 + L).
    3. Explicit polynomial Spin(7) gauge transport over S^7 and smooth cube-root local inverse
       of c -> 4 c^3 - 3 c near 1: every smooth Spin(7) 7-manifold with boundary carrying a
       smooth global unit spinor section canonically carries a smooth G2-structure.
  * Remaining hypotheses:
    * H1: Smooth unit spinor section existence on compact smooth Spin(7) 7-manifolds with
      boundary (rank 8 > dim 7 transversality).
    * H2: Universal 2-Postnikov truncation of closed simply connected smooth 6-manifolds.
    * H3: Zhubr Spin-bordism injectivity over the 2-Postnikov stage for homeomorphic closed
      simply connected smooth Spin(7)-collared 6-manifolds.
-/

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped ContDiff Manifold Topology
open TopologicalSpace ContinuousMap Function Set Metric CategoryTheory AlgebraicTopology

/-- Existence of a smooth global unit spinor section on any compact smooth Spin(7) 7-manifold
with boundary. -/
def H1 : Prop :=
  let S n := EuclideanSpace ℝ (Fin n); let I7 := 𝓡∂ 7
  let e {n} := (WithLp.equiv 2 (Fin n → ℝ)).symm
  let φ (x y z : S 7) := let d i j k := x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i); d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4
  let μ (v : S 7) (x : S 8) : S 8 := e (Fin.cons (-∑ k, v k*x k.succ) fun k => v k*x 0+φ v (e fun j => x j.succ) (e (Pi.single k 1)))
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 7) W] [IsManifold I7 ∞ W]
    [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    (U : W → Set (S 7)) (F : W → S 7 → S 7 →L[ℝ] S 7) (G : W → W → S 7 → S 8 →L[ℝ] S 8),
    let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
    (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target ∧ ContDiffOn ℝ ∞ (F p) (U p) ∧
      ∀ z ∈ U p, Bijective (F p z) ∧ G p p z = .id ℝ (S 8)) →
    (∀ p q, ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q, (∀ x, ‖G p q z x‖ = ‖x‖) ∧
      (∀ w x, G p q z (μ (F p z w) x) = μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w)) (G p q z x)) ∧
      ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (G p q z x) = G p r z x) →
    ∃ s : W → S 7 → S 8, (∀ p, ContDiffOn ℝ ∞ (s p) (U p) ∧ ∀ z ∈ U p, ‖s p z‖ = 1) ∧
      ∀ p q z, z ∈ V p q → G p q z (s p z) = s q (t p q z)

/-- Universal 2-Postnikov truncation of a closed simply connected smooth 6-manifold M:
maps into any simply connected space K with vanishing higher homotopy groups factor up to
homotopy through a 2-type P receiving an H2-isomorphism from M. -/
def H2 : Prop :=
  let S := EuclideanSpace ℝ; let E := S (Fin 6)
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 6) ∞ M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M],
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : SimplyConnectedSpace P) (ι : C(M, P)),
      (∀ n ≥ 3, ∀ g : C(sphere (0 : S (Fin (n + 1))) 1, P), ∃ p, g.Homotopic (.const _ p)) ∧
      IsIso (F2.map (TopCat.ofHom ι)) ∧
      ∀ (K : Type) [TopologicalSpace K] [SimplyConnectedSpace K] (f : C(M, K)),
        (∀ n ≥ 3, ∀ g : C(sphere (0 : S (Fin (n + 1))) 1, K), ∃ k, g.Homotopic (.const _ k)) →
        ∃ g : C(P, K), (g.comp ι).Homotopic f

/-- Zhubr Spin-bordism injectivity over a 2-Postnikov stage: homeomorphic closed simply connected
smooth 6-manifolds with Spin(7)-collars are Spin(7)-cobordant over P (up to boundary homotopy)
for any 2-Postnikov map ι : M -> P inducing an isomorphism on H2(-; Z). -/
def H3 : Prop :=
  let S n:=EuclideanSpace ℝ (Fin n);let E:=S 7;let R:=S 8;let H:=EuclideanHalfSpace;let J:=(𝓡 6).prod (𝓡∂ 1);let I:=𝓡∂ 7
  let K P [TopologicalSpace P]:=CompactSpace P∧T2Space P∧SecondCountableTopology P
  let μ (v:E) (x:R):R:=WithLp.toLp 2 (Fin.cons (-∑ k,v k*x k.succ) fun k=>let y:=WithLp.toLp 2 fun j=>x j.succ;let z:=WithLp.toLp 2 (Pi.single k (1:ℝ));let d i j l:=v i*(y j*z l-y l*z j)-v j*(y i*z l-y l*z i)+v l*(y i*z j-y j*z i);v k*x 0+(d 0 1 6+d 2 3 6+d 4 5 6+d 0 2 4-d 0 3 5-d 1 2 5-d 1 3 4))
  let Z W [TopologicalSpace W] [ChartedSpace (H 7) W]:=let c:=extChartAt I;let t p q u:=c q ((c p).symm u)
    ∃ (U:W→Set E) (F:W→E→E→L[ℝ] E) (G:W→W→E→R→L[ℝ] R),let V p q:={z|z∈U p∧(c p).symm z∈(c q).source∧t p q z∈U q}
    (∀ p,IsOpen (I⁻¹' U p)∧c p p∈U p∧U p⊆(c p).target∧ContDiffOn ℝ ∞ (F p) (U p)∧∀ z∈U p,Bijective (F p z))∧
    ∀ p q,ContDiffOn ℝ ∞ (G p q) (V p q)∧∀ z∈V p q,let g:=G p q z;(∀ x,‖g x‖=‖x‖)∧(∀ w x,g (μ (F p z w) x)=μ (F q (t p q z) (fderivWithin ℝ (t p q) (range I) z w)) (g x))∧∀ r,z∈V p r→∀ x,G q r (t p q z) (g x)=G p r z x
  let L P [TopologicalSpace P] [ChartedSpace (S 6) P]:=IsManifold (𝓡 6) ∞ P∧K P∧SimplyConnectedSpace P∧∃ (Q:Type) (_:TopologicalSpace Q) (_:ChartedSpace (H 7) Q) (_:(P×H 1)≃ₘ⟮J,I⟯ Q),IsManifold I ∞ Q∧Z Q
  ∀ (M N:Type) [TopologicalSpace M] [ChartedSpace (S 6) M] [TopologicalSpace N] [ChartedSpace (S 6) N] (h:M≃ₜN) (P:Type) [TopologicalSpace P] [SimplyConnectedSpace P] (ι:C(M,P)),L M→L N→
  (∀ n≥3,∀ g:C(sphere (0:S (n+1)) 1,P),∃ p,g.Homotopic (.const _ p))→IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (.of ℤ ℤ)).map (TopCat.ofHom ι))→
  ∃ (W:Type) (_:TopologicalSpace W) (_:ChartedSpace (H 7) W) (U₀ U₁:Opens W) (c₀:(M×H 1)≃ₘ⟮J,I⟯ U₀) (c₁:(N×H 1)≃ₘ⟮J,I⟯ U₁) (F:C(W,P)),
  let b₀:C(M,W):=⟨fun x=>(c₀ (x,0)).1,by fun_prop⟩;let b₁:C(N,W):=⟨fun y=>(c₁ (y,0)).1,by fun_prop⟩
  IsManifold I ∞ W∧K W∧Z W∧Disjoint (U₀:Set W) U₁∧range b₀∪range b₁=I.boundary W∧(F.comp b₀).Homotopic ι∧(F.comp b₁).Homotopic (ι.comp ⟨h.symm,by fun_prop⟩)

section Helpers

/-! Part 1: Algebraic G2 subset SO(7) theorem -/

private abbrev E7 := EuclideanSpace ℝ (Fin 7)
private abbrev E8 := EuclideanSpace ℝ (Fin 8)

private def d3 (x y z : E7) (i j k : Fin 7) : ℝ :=
  x i * (y j * z k - y k * z j) - x j * (y i * z k - y k * z i) +
    x k * (y i * z j - y j * z i)

private def phi0 (x y z : E7) : ℝ :=
  d3 x y z 0 1 6 + d3 x y z 2 3 6 + d3 x y z 4 5 6 +
    d3 x y z 0 2 4 - d3 x y z 0 3 5 - d3 x y z 1 2 5 - d3 x y z 1 3 4

private noncomputable def e7 (i : Fin 7) : E7 :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm (Pi.single i 1)

private noncomputable def e8 (i : Fin 8) : E8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm (Pi.single i 1)

private lemma e7_apply (i j : Fin 7) : e7 i j = if j = i then 1 else 0 := by
  simp [e7]

private lemma e8_apply (i j : Fin 8) : e8 i j = if j = i then 1 else 0 := by
  simp [e8]

private def w2f (a b : Fin 7) (x y : E7) : ℝ := x a * y b - x b * y a

private lemma sum_perm_reindex (x : Fin 7 → E7) (t : Fin 7 → Fin 7) (τ : Equiv.Perm (Fin 7)) :
    ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 7, x (σ (τ k)) (t k) =
    (Equiv.Perm.sign τ : ℝ) * (Matrix.of (fun k j : Fin 7 => x j (t k))).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.mulRight τ⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ k : Fin 7, ((Equiv.mulRight τ⁻¹) σ) (τ k) = σ k := fun k => by
    change (σ * τ⁻¹) (τ k) = σ k
    simp
  have h2 : Equiv.Perm.sign ((Equiv.mulRight τ⁻¹) σ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
    change Equiv.Perm.sign (σ * τ⁻¹) = _
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  simp_rw [h1]
  rw [h2]
  simp only [Units.val_mul, Int.cast_mul, Matrix.transpose_apply, Matrix.of_apply]
  ring

private lemma sum_perm_w2_w2_d3 (a b c d e f g : Fin 7) (x : Fin 7 → E7) :
    ∑ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℝ) *
        w2f a b (x (σ 0)) (x (σ 1)) *
        w2f c d (x (σ 2)) (x (σ 3)) *
        d3 (x (σ 4)) (x (σ 5)) (x (σ 6)) e f g =
    24 * (Matrix.of (fun k j : Fin 7 => x j (![a, b, c, d, e, f, g] k))).det := by
  let t : Fin 7 → Fin 7 := ![a, b, c, d, e, f, g]
  have hterm : ∀ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℝ) *
        w2f a b (x (σ 0)) (x (σ 1)) *
        w2f c d (x (σ 2)) (x (σ 3)) *
        d3 (x (σ 4)) (x (σ 5)) (x (σ 6)) e f g =
      ∑ τ₁ : Equiv.Perm (Fin 2), ∑ τ₂ : Equiv.Perm (Fin 2), ∑ τ₃ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ) *
        ((Equiv.Perm.sign σ : ℝ) *
          (x (σ ⟨(τ₁ 0).val, by omega⟩) a * x (σ ⟨(τ₁ 1).val, by omega⟩) b *
           x (σ ⟨2 + (τ₂ 0).val, by omega⟩) c * x (σ ⟨2 + (τ₂ 1).val, by omega⟩) d *
           x (σ ⟨4 + (τ₃ 0).val, by omega⟩) e * x (σ ⟨4 + (τ₃ 1).val, by omega⟩) f *
           x (σ ⟨4 + (τ₃ 2).val, by omega⟩) g)) := by
    intro σ
    have h1 : w2f a b (x (σ 0)) (x (σ 1)) =
        ∑ τ₁ : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign τ₁ : ℝ) *
            (x (σ ⟨(τ₁ 0).val, by omega⟩) a * x (σ ⟨(τ₁ 1).val, by omega⟩) b) := by
      have hdet2 : w2f a b (x (σ 0)) (x (σ 1)) =
          (Matrix.of (fun i j : Fin 2 => x (σ ⟨i.val, by omega⟩) (![a, b] j))).det := by
        simp [w2f, Matrix.det_fin_two]
      rw [hdet2, Matrix.det_apply']
      refine Finset.sum_congr rfl fun τ₁ _ => ?_
      simp [Fin.prod_univ_two]
    have h2 : w2f c d (x (σ 2)) (x (σ 3)) =
        ∑ τ₂ : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign τ₂ : ℝ) *
            (x (σ ⟨2 + (τ₂ 0).val, by omega⟩) c * x (σ ⟨2 + (τ₂ 1).val, by omega⟩) d) := by
      have hdet2 : w2f c d (x (σ 2)) (x (σ 3)) =
          (Matrix.of (fun i j : Fin 2 => x (σ ⟨2 + i.val, by omega⟩) (![c, d] j))).det := by
        simp [w2f, Matrix.det_fin_two]
      rw [hdet2, Matrix.det_apply']
      refine Finset.sum_congr rfl fun τ₂ _ => ?_
      simp [Fin.prod_univ_two]
    have h3 : d3 (x (σ 4)) (x (σ 5)) (x (σ 6)) e f g =
        ∑ τ₃ : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign τ₃ : ℝ) *
            (x (σ ⟨4 + (τ₃ 0).val, by omega⟩) e * x (σ ⟨4 + (τ₃ 1).val, by omega⟩) f *
             x (σ ⟨4 + (τ₃ 2).val, by omega⟩) g) := by
      have hdet3 : d3 (x (σ 4)) (x (σ 5)) (x (σ 6)) e f g =
          (Matrix.of (fun i j : Fin 3 => x (σ ⟨4 + i.val, by omega⟩) (![e, f, g] j))).det := by
        simp [d3, Matrix.det_fin_three]; ring
      rw [hdet3, Matrix.det_apply']
      refine Finset.sum_congr rfl fun τ₃ _ => ?_
      simp [Fin.prod_univ_three]
    rw [h1, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    rw [h2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₃ _ => ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap1 : ∀ τ₁ : Equiv.Perm (Fin 2),
      ∑ σ : Equiv.Perm (Fin 7), ∑ τ₂ : Equiv.Perm (Fin 2), ∑ τ₃ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ) *
        ((Equiv.Perm.sign σ : ℝ) *
          (x (σ ⟨(τ₁ 0).val, by omega⟩) a * x (σ ⟨(τ₁ 1).val, by omega⟩) b *
           x (σ ⟨2 + (τ₂ 0).val, by omega⟩) c * x (σ ⟨2 + (τ₂ 1).val, by omega⟩) d *
           x (σ ⟨4 + (τ₃ 0).val, by omega⟩) e * x (σ ⟨4 + (τ₃ 1).val, by omega⟩) f *
           x (σ ⟨4 + (τ₃ 2).val, by omega⟩) g)) =
      ∑ τ₂ : Equiv.Perm (Fin 2), ∑ τ₃ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ) *
        ∑ σ : Equiv.Perm (Fin 7), (Equiv.Perm.sign σ : ℝ) *
          (x (σ ⟨(τ₁ 0).val, by omega⟩) a * x (σ ⟨(τ₁ 1).val, by omega⟩) b *
           x (σ ⟨2 + (τ₂ 0).val, by omega⟩) c * x (σ ⟨2 + (τ₂ 1).val, by omega⟩) d *
           x (σ ⟨4 + (τ₃ 0).val, by omega⟩) e * x (σ ⟨4 + (τ₃ 1).val, by omega⟩) f *
           x (σ ⟨4 + (τ₃ 2).val, by omega⟩) g) := by
    intro τ₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₃ _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hswap1]
  have hblock : ∀ (τ₁ : Equiv.Perm (Fin 2)) (τ₂ : Equiv.Perm (Fin 2)) (τ₃ : Equiv.Perm (Fin 3)),
      let idx7 : (Fin 2 ⊕ Fin 2) ⊕ Fin 3 ≃ Fin 7 :=
        (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 3))).trans finSumFinEquiv
      let τ : Equiv.Perm (Fin 7) :=
        idx7.symm.trans ((Equiv.sumCongr (Equiv.sumCongr τ₁ τ₂) τ₃).trans idx7)
      (Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ) *
      ∑ σ : Equiv.Perm (Fin 7), (Equiv.Perm.sign σ : ℝ) *
        (x (σ ⟨(τ₁ 0).val, by omega⟩) a * x (σ ⟨(τ₁ 1).val, by omega⟩) b *
         x (σ ⟨2 + (τ₂ 0).val, by omega⟩) c * x (σ ⟨2 + (τ₂ 1).val, by omega⟩) d *
         x (σ ⟨4 + (τ₃ 0).val, by omega⟩) e * x (σ ⟨4 + (τ₃ 1).val, by omega⟩) f *
         x (σ ⟨4 + (τ₃ 2).val, by omega⟩) g) =
      (Matrix.of (fun k j : Fin 7 => x j (t k))).det := by
    intro τ₁ τ₂ τ₃ idx7 τ
    have hprod : ∀ σ : Equiv.Perm (Fin 7),
        x (σ ⟨(τ₁ 0).val, by omega⟩) a * x (σ ⟨(τ₁ 1).val, by omega⟩) b *
         x (σ ⟨2 + (τ₂ 0).val, by omega⟩) c * x (σ ⟨2 + (τ₂ 1).val, by omega⟩) d *
         x (σ ⟨4 + (τ₃ 0).val, by omega⟩) e * x (σ ⟨4 + (τ₃ 1).val, by omega⟩) f *
         x (σ ⟨4 + (τ₃ 2).val, by omega⟩) g =
        ∏ k : Fin 7, x (σ (τ k)) (t k) := by
      intro σ
      rw [Fin.prod_univ_seven]
      have h0 : τ 0 = ⟨(τ₁ 0).val, by omega⟩ := by simp [τ, idx7]; rfl
      have h1 : τ 1 = ⟨(τ₁ 1).val, by omega⟩ := by simp [τ, idx7]; rfl
      have h2 : τ 2 = ⟨2 + (τ₂ 0).val, by omega⟩ := by simp [τ, idx7]; rfl
      have h3 : τ 3 = ⟨2 + (τ₂ 1).val, by omega⟩ := by simp [τ, idx7]; rfl
      have h4 : τ 4 = ⟨4 + (τ₃ 0).val, by omega⟩ := by simp [τ, idx7]; rfl
      have h5 : τ 5 = ⟨4 + (τ₃ 1).val, by omega⟩ := by simp [τ, idx7]; rfl
      have h6 : τ 6 = ⟨4 + (τ₃ 2).val, by omega⟩ := by simp [τ, idx7]; rfl
      simp [t, h0, h1, h2, h3, h4, h5, h6]
    simp_rw [hprod]
    rw [sum_perm_reindex x t τ]
    have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ * Equiv.Perm.sign τ₃ := by
      have hconj : τ = Equiv.permCongr idx7 (Equiv.Perm.sumCongr (Equiv.Perm.sumCongr τ₁ τ₂) τ₃) := by
        ext k; rfl
      rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr]
    rw [hsign]
    have hsq : ∀ u : ℤˣ, (u : ℝ) * (u : ℝ) = 1 := fun u => by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    push_cast
    calc
      (Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ) *
        ((Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ) *
          (Matrix.of (fun k j : Fin 7 => x j (t k))).det)
        = ((Equiv.Perm.sign τ₁ : ℝ) * (Equiv.Perm.sign τ₁ : ℝ)) *
          ((Equiv.Perm.sign τ₂ : ℝ) * (Equiv.Perm.sign τ₂ : ℝ)) *
          ((Equiv.Perm.sign τ₃ : ℝ) * (Equiv.Perm.sign τ₃ : ℝ)) *
          (Matrix.of (fun k j : Fin 7 => x j (t k))).det := by ring
      _ = (Matrix.of (fun k j : Fin 7 => x j (t k))).det := by rw [hsq, hsq, hsq]; ring
  simp_rw [hblock]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [t]
  norm_num
  ring

private def pairFactor (a b : Fin 7) : ℤ :=
  if a = b then 0 else if a < b then 1 else -1

private def rowProd7 (t : Fin 7 → Fin 7) (i : Fin 7) : ℤ :=
  ((List.finRange 7).map fun j => if i < j then pairFactor (t i) (t j) else 1).prod

private def tupleSign7 (t : Fin 7 → Fin 7) : ℤ :=
  ((List.finRange 7).map fun i => rowProd7 t i).prod

private lemma tupleSign7_eq_finset (t : Fin 7 → Fin 7) :
    tupleSign7 t =
      if ∀ i : Fin 7, ∀ j ∈ Finset.Ioi i, t i ≠ t j then
        ∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, if t i < t j then (1 : ℤ) else -1
      else 0 := by
  have hlist : ∀ (f : Fin 7 → ℤ), ((List.finRange 7).map f).prod = ∏ i : Fin 7, f i := fun f => by
    rw [← Fin.prod_univ_def]
  have hrow : ∀ i : Fin 7,
      rowProd7 t i = ∏ j ∈ Finset.Ioi i, pairFactor (t i) (t j) := fun i => by
    rw [rowProd7, hlist]
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j; simp [Finset.mem_Ioi]
  rw [tupleSign7, hlist]
  simp_rw [hrow]
  by_cases hinj : ∀ i : Fin 7, ∀ j ∈ Finset.Ioi i, t i ≠ t j
  · rw [if_pos hinj]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    simp [pairFactor, hinj i j hj]
  · rw [if_neg hinj]
    push Not at hinj
    obtain ⟨i, j, hj, hij⟩ := hinj
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero hj ?_
    simp [pairFactor, hij]

private lemma det_e7_tuple (t : Fin 7 → Fin 7) :
    (Matrix.of (fun k j : Fin 7 => e7 j (t k))).det = (tupleSign7 t : ℝ) := by
  rw [tupleSign7_eq_finset]
  by_cases hinj : ∀ i : Fin 7, ∀ j ∈ Finset.Ioi i, t i ≠ t j
  · have htinj : Function.Injective t := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (hinj i j (Finset.mem_Ioi.mpr hlt))
      · rfl
      · exact absurd hij.symm (hinj j i (Finset.mem_Ioi.mpr hgt))
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective t (Finite.injective_iff_bijective.mp htinj)
    have hM : Matrix.of (fun k j : Fin 7 => e7 j (t k)) = σ.permMatrix ℝ := by
      ext k j
      simp [σ, e7_apply, Equiv.Perm.permMatrix]
    rw [hM, Matrix.det_permutation, if_pos hinj]
    have hsign : (Equiv.Perm.sign σ : ℤ) =
        ∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, if σ i < σ j then (1 : ℤ) else -1 := by
      have hs := Equiv.Perm.sign_eq_prod_prod_Ioi σ
      have hcast := congrArg (Units.coeHom ℤ) hs
      simpa only [map_prod, Units.coeHom_apply, apply_ite Units.val, Units.val_one, Units.val_neg] using hcast
    have hσt : ∀ k : Fin 7, σ k = t k := fun _ => rfl
    simp_rw [hσt] at hsign
    exact_mod_cast hsign
  · rw [if_neg hinj, Int.cast_zero]
    push Not at hinj
    obtain ⟨i, j, hji, htij⟩ := hinj
    refine Matrix.det_zero_of_row_eq (ne_of_lt (Finset.mem_Ioi.mp hji)) ?_
    funext k
    simp [htij]

private def iotaTerms (i : Fin 7) : List (Fin 7 × Fin 7 × ℤ) :=
  match i with
  | 0 => [(1, 6, 1), (2, 4, 1), (3, 5, -1)]
  | 1 => [(0, 6, -1), (2, 5, -1), (3, 4, -1)]
  | 2 => [(0, 4, -1), (1, 5, 1), (3, 6, 1)]
  | 3 => [(0, 5, 1), (1, 4, 1), (2, 6, -1)]
  | 4 => [(0, 2, 1), (1, 3, -1), (5, 6, 1)]
  | 5 => [(0, 3, -1), (1, 2, -1), (4, 6, -1)]
  | 6 => [(0, 1, 1), (2, 3, 1), (4, 5, 1)]

private def phiTerms : List (Fin 7 × Fin 7 × Fin 7 × ℤ) :=
  [(0, 1, 6, 1), (2, 3, 6, 1), (4, 5, 6, 1), (0, 2, 4, 1),
   (0, 3, 5, -1), (1, 2, 5, -1), (1, 3, 4, -1)]

private def bInt (i j : Fin 7) : ℤ :=
  ((iotaTerms i).map fun p1 =>
    ((iotaTerms j).map fun p2 =>
      ((phiTerms).map fun p3 =>
        p1.2.2 * p2.2.2 * p3.2.2.2 *
          tupleSign7 ![p1.1, p1.2.1, p2.1, p2.2.1, p3.1, p3.2.1, p3.2.2.1]).sum).sum).sum

private lemma bInt_row0 : ∀ j : Fin 7, bInt 0 j = if (0 : Fin 7) = j then 6 else 0 := by decide +kernel
private lemma bInt_row1 : ∀ j : Fin 7, bInt 1 j = if (1 : Fin 7) = j then 6 else 0 := by decide +kernel
private lemma bInt_row2 : ∀ j : Fin 7, bInt 2 j = if (2 : Fin 7) = j then 6 else 0 := by decide +kernel
private lemma bInt_row3 : ∀ j : Fin 7, bInt 3 j = if (3 : Fin 7) = j then 6 else 0 := by decide +kernel
private lemma bInt_row4 : ∀ j : Fin 7, bInt 4 j = if (4 : Fin 7) = j then 6 else 0 := by decide +kernel
private lemma bInt_row5 : ∀ j : Fin 7, bInt 5 j = if (5 : Fin 7) = j then 6 else 0 := by decide +kernel
private lemma bInt_row6 : ∀ j : Fin 7, bInt 6 j = if (6 : Fin 7) = j then 6 else 0 := by decide +kernel

private lemma bInt_eq : ∀ i j : Fin 7, bInt i j = if i = j then 6 else 0 := by
  intro i j
  fin_cases i
  · exact bInt_row0 j
  · exact bInt_row1 j
  · exact bInt_row2 j
  · exact bInt_row3 j
  · exact bInt_row4 j
  · exact bInt_row5 j
  · exact bInt_row6 j

private lemma phi0_eq_sum_iota (u x y : E7) :
    phi0 u x y = ∑ i : Fin 7, u i *
      ((iotaTerms i).map fun p => (p.2.2 : ℝ) * w2f p.1 p.2.1 x y).sum := by
  rw [Fin.sum_univ_seven]
  simp only [iotaTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, w2f, phi0, d3]
  ring

private lemma phi0_eq_sum_phiTerms (x y z : E7) :
    phi0 x y z = ((phiTerms).map fun p => (p.2.2.2 : ℝ) * d3 x y z p.1 p.2.1 p.2.2.1).sum := by
  simp only [phiTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, phi0]
  ring

private noncomputable def form7Sum (u v : E7) (x : Fin 7 → E7) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 7),
    (Equiv.Perm.sign σ : ℝ) *
      phi0 u (x (σ 0)) (x (σ 1)) *
      phi0 v (x (σ 2)) (x (σ 3)) *
      phi0 (x (σ 4)) (x (σ 5)) (x (σ 6))

private lemma list_mul_sum {α : Type} (c : ℝ) (l : List α) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [mul_add, ih]

private lemma list_sum_mul {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map fun a => f a * c).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [add_mul, ih]

private lemma sum_list_map_sum {α : Type} (l : List α) (f : Equiv.Perm (Fin 7) → α → ℝ) :
    ∑ σ : Equiv.Perm (Fin 7), (l.map fun a => f σ a).sum =
      (l.map fun a => ∑ σ : Equiv.Perm (Fin 7), f σ a).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [Finset.sum_add_distrib, ih]

private lemma mul_three_list_sums {α β γ : Type} (s u v : ℝ)
    (l1 : List α) (l2 : List β) (l3 : List γ) (f1 : α → ℝ) (f2 : β → ℝ) (f3 : γ → ℝ) :
    s * (u * (l1.map f1).sum) * (v * (l2.map f2).sum) * (l3.map f3).sum =
      u * v * (l1.map fun a => (l2.map fun b => (l3.map fun c =>
        s * f1 a * f2 b * f3 c).sum).sum).sum := by
  rw [list_mul_sum u l1 f1, list_mul_sum s l1, list_sum_mul l1, list_sum_mul l1, list_mul_sum (u * v) l1]
  congr 1; refine List.map_congr_left fun a _ => ?_
  rw [list_mul_sum v l2 f2, list_mul_sum (s * (u * f1 a)) l2, list_sum_mul l2, list_mul_sum (u * v) l2]
  congr 1; refine List.map_congr_left fun b _ => ?_
  rw [list_mul_sum (s * (u * f1 a) * (v * f2 b)) l3 f3, list_mul_sum (u * v) l3]
  congr 1; refine List.map_congr_left fun c _ => ?_
  ring

private lemma form7Sum_eval_e7 (u v : E7) :
    form7Sum u v e7 = 144 * ∑ k : Fin 7, u k * v k := by
  unfold form7Sum
  have hexp : ∀ σ : Equiv.Perm (Fin 7),
      (Equiv.Perm.sign σ : ℝ) *
        phi0 u (e7 (σ 0)) (e7 (σ 1)) *
        phi0 v (e7 (σ 2)) (e7 (σ 3)) *
        phi0 (e7 (σ 4)) (e7 (σ 5)) (e7 (σ 6)) =
      ∑ i : Fin 7, ∑ j : Fin 7, u i * v j *
        (((iotaTerms i).map fun p1 =>
          ((iotaTerms j).map fun p2 =>
            ((phiTerms).map fun p3 =>
              (p1.2.2 : ℝ) * (p2.2.2 : ℝ) * (p3.2.2.2 : ℝ) *
                ((Equiv.Perm.sign σ : ℝ) *
                  w2f p1.1 p1.2.1 (e7 (σ 0)) (e7 (σ 1)) *
                  w2f p2.1 p2.2.1 (e7 (σ 2)) (e7 (σ 3)) *
                  d3 (e7 (σ 4)) (e7 (σ 5)) (e7 (σ 6)) p3.1 p3.2.1 p3.2.2.1)).sum).sum).sum) := by
    intro σ
    rw [phi0_eq_sum_iota u, phi0_eq_sum_iota v, phi0_eq_sum_phiTerms]
    rw [Finset.mul_sum (a := (Equiv.Perm.sign σ : ℝ)), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_three_list_sums]
    congr 1; congr 1; refine List.map_congr_left fun p1 _ => ?_
    congr 1; refine List.map_congr_left fun p2 _ => ?_
    congr 1; refine List.map_congr_left fun p3 _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 7,
      ∑ σ : Equiv.Perm (Fin 7), ∑ j : Fin 7, u i * v j *
        (((iotaTerms i).map fun p1 =>
          ((iotaTerms j).map fun p2 =>
            ((phiTerms).map fun p3 =>
              (p1.2.2 : ℝ) * (p2.2.2 : ℝ) * (p3.2.2.2 : ℝ) *
                ((Equiv.Perm.sign σ : ℝ) *
                  w2f p1.1 p1.2.1 (e7 (σ 0)) (e7 (σ 1)) *
                  w2f p2.1 p2.2.1 (e7 (σ 2)) (e7 (σ 3)) *
                  d3 (e7 (σ 4)) (e7 (σ 5)) (e7 (σ 6)) p3.1 p3.2.1 p3.2.2.1)).sum).sum).sum) =
      ∑ j : Fin 7, u i * v j * (24 * (bInt i j : ℝ)) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_list_map_sum]
    have hinner1 : ∀ p1 ∈ iotaTerms i,
        ∑ σ : Equiv.Perm (Fin 7),
          ((iotaTerms j).map fun p2 =>
            ((phiTerms).map fun p3 =>
              (p1.2.2 : ℝ) * (p2.2.2 : ℝ) * (p3.2.2.2 : ℝ) *
                ((Equiv.Perm.sign σ : ℝ) *
                  w2f p1.1 p1.2.1 (e7 (σ 0)) (e7 (σ 1)) *
                  w2f p2.1 p2.2.1 (e7 (σ 2)) (e7 (σ 3)) *
                  d3 (e7 (σ 4)) (e7 (σ 5)) (e7 (σ 6)) p3.1 p3.2.1 p3.2.2.1)).sum).sum =
        ((iotaTerms j).map fun p2 =>
          ((phiTerms).map fun p3 =>
            24 * ((p1.2.2 * p2.2.2 * p3.2.2.2 *
              tupleSign7 ![p1.1, p1.2.1, p2.1, p2.2.1, p3.1, p3.2.1, p3.2.2.1] : ℤ) : ℝ)).sum).sum := by
      intro p1 _
      rw [sum_list_map_sum]
      congr 1; refine List.map_congr_left fun p2 _ => ?_
      rw [sum_list_map_sum]
      congr 1; refine List.map_congr_left fun p3 _ => ?_
      rw [← Finset.mul_sum, sum_perm_w2_w2_d3, det_e7_tuple]
      push_cast; ring
    rw [List.map_congr_left hinner1]
    rw [bInt, Int.cast_list_sum, list_mul_sum, List.map_map]
    congr 1; refine List.map_congr_left fun p1 _ => ?_
    dsimp only [Function.comp_def]
    rw [Int.cast_list_sum, list_mul_sum, List.map_map]
    congr 1; refine List.map_congr_left fun p2 _ => ?_
    dsimp only [Function.comp_def]
    rw [Int.cast_list_sum, list_mul_sum, List.map_map]
    rfl
  simp_rw [h1, bInt_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; simp [hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma form7Sum_det_eq (L : E7 →ₗ[ℝ] E7)
    (hL : ∀ a b c, phi0 (L a) (L b) (L c) = phi0 a b c) (u v : E7) :
    L.det * form7Sum (L u) (L v) e7 = form7Sum u v e7 := by
  let M : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of (fun r c : Fin 7 => (L (e7 c)) r)
  let b : Module.Basis (Fin 7) ℝ E7 := (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis
  have hb : ∀ i : Fin 7, b i = e7 i := fun i => by
    simp [b, e7, EuclideanSpace.basisFun_apply]
  have hMdet : M.det = L.det := by
    have hmat : LinearMap.toMatrix b b L = M := by
      ext r c
      simp [M, LinearMap.toMatrix_apply, b, hb, EuclideanSpace.basisFun_repr]
    rw [← hmat, LinearMap.det_toMatrix]
  have halt : ∀ x : Fin 7 → E7,
      form7Sum (L u) (L v) x =
        ∑ i : Fin 7, ∑ j : Fin 7, (L u) i * (L v) j *
          (((iotaTerms i).map fun p1 =>
            ((iotaTerms j).map fun p2 =>
              ((phiTerms).map fun p3 =>
                (p1.2.2 : ℝ) * (p2.2.2 : ℝ) * (p3.2.2.2 : ℝ) *
                  (24 * (Matrix.of (fun k c : Fin 7 =>
                    x c (![p1.1, p1.2.1, p2.1, p2.2.1, p3.1, p3.2.1, p3.2.2.1] k))).det)).sum).sum).sum) := by
    intro x
    unfold form7Sum
    have hexp : ∀ σ : Equiv.Perm (Fin 7),
        (Equiv.Perm.sign σ : ℝ) *
          phi0 (L u) (x (σ 0)) (x (σ 1)) *
          phi0 (L v) (x (σ 2)) (x (σ 3)) *
          phi0 (x (σ 4)) (x (σ 5)) (x (σ 6)) =
        ∑ i : Fin 7, ∑ j : Fin 7, (L u) i * (L v) j *
          (((iotaTerms i).map fun p1 =>
            ((iotaTerms j).map fun p2 =>
              ((phiTerms).map fun p3 =>
                (p1.2.2 : ℝ) * (p2.2.2 : ℝ) * (p3.2.2.2 : ℝ) *
                  ((Equiv.Perm.sign σ : ℝ) *
                    w2f p1.1 p1.2.1 (x (σ 0)) (x (σ 1)) *
                    w2f p2.1 p2.2.1 (x (σ 2)) (x (σ 3)) *
                    d3 (x (σ 4)) (x (σ 5)) (x (σ 6)) p3.1 p3.2.1 p3.2.2.1)).sum).sum).sum) := by
      intro σ
      rw [phi0_eq_sum_iota (L u), phi0_eq_sum_iota (L v), phi0_eq_sum_phiTerms]
      rw [Finset.mul_sum (a := (Equiv.Perm.sign σ : ℝ)), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_three_list_sums]
      congr 1; congr 1; refine List.map_congr_left fun p1 _ => ?_
      congr 1; refine List.map_congr_left fun p2 _ => ?_
      congr 1; refine List.map_congr_left fun p3 _ => ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_list_map_sum]
    congr 1; refine List.map_congr_left fun p1 _ => ?_
    rw [sum_list_map_sum]
    congr 1; refine List.map_congr_left fun p2 _ => ?_
    rw [sum_list_map_sum]
    congr 1; refine List.map_congr_left fun p3 _ => ?_
    rw [← Finset.mul_sum, sum_perm_w2_w2_d3]
  have hmul_det : ∀ t : Fin 7 → Fin 7,
      (Matrix.of (fun k c : Fin 7 => (L (e7 c)) (t k))).det =
        (Matrix.of (fun k c : Fin 7 => e7 c (t k))).det * L.det := by
    intro t
    have hprod : Matrix.of (fun k c : Fin 7 => e7 c (t k)) * M =
        Matrix.of (fun k c : Fin 7 => (L (e7 c)) (t k)) := by
      ext k c
      simp only [Matrix.mul_apply, Matrix.of_apply, e7_apply, M]
      rw [Finset.sum_eq_single (t k)]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hprod, Matrix.det_mul, hMdet]
  have hL_eq : form7Sum (L u) (L v) (fun k => L (e7 k)) = form7Sum u v e7 := by
    unfold form7Sum
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hL, hL, hL]
  rw [← hL_eq, halt (fun k => L (e7 k)), halt e7]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm L.det ((L u) i * (L v) j), mul_assoc]
  congr 1
  rw [list_mul_sum]
  congr 1; refine List.map_congr_left fun p1 _ => ?_
  rw [list_mul_sum]
  congr 1; refine List.map_congr_left fun p2 _ => ?_
  rw [list_mul_sum]
  congr 1; refine List.map_congr_left fun p3 _ => ?_
  rw [hmul_det]
  ring

/-- Algebraic G2 subset SO(7): every R-linear map preserving phi0 preserves the Euclidean inner
product and has determinant 1. -/
lemma g2_subset_so7 (L : E7 →ₗ[ℝ] E7)
    (hL : ∀ a b c, phi0 (L a) (L b) (L c) = phi0 a b c) :
    L.det = 1 ∧ (∀ u v : E7, ∑ k : Fin 7, L u k * L v k = ∑ k : Fin 7, u k * v k) := by
  have hscaled : ∀ u v : E7,
      L.det * ∑ k : Fin 7, L u k * L v k = ∑ k : Fin 7, u k * v k := by
    intro u v
    have h := form7Sum_det_eq L hL u v
    rw [form7Sum_eval_e7, form7Sum_eval_e7] at h
    linarith
  let b : Module.Basis (Fin 7) ℝ E7 := (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis
  let A : Matrix (Fin 7) (Fin 7) ℝ := LinearMap.toMatrix b b L
  have hAdet : A.det = L.det := LinearMap.det_toMatrix b L
  have hAentry : ∀ r c : Fin 7, A r c = L (e7 c) r := fun r c => by
    simp [A, LinearMap.toMatrix_apply, b, e7, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  have hATA : L.det • (A.transpose * A) = 1 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      hAentry, Matrix.one_apply]
    have h := hscaled (e7 i) (e7 j)
    have hrhs : ∑ k : Fin 7, e7 i k * e7 j k = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [e7_apply, eq_comm]
      · intro k _ hki; simp [e7_apply, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact h.trans hrhs
  have hdet_pow : L.det ^ 9 = 1 := by
    have h1 := congrArg Matrix.det hATA
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
      hAdet] at h1
    linarith [show L.det ^ 7 * (L.det * L.det) = L.det ^ 9 by ring]
  have hdet1 : L.det = 1 := by
    have hpos : 0 < L.det := by
      have h0 := hscaled (e7 0) (e7 0)
      have hr : ∑ k : Fin 7, e7 0 k * e7 0 k = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [e7_apply]
        · intro k _ hk; simp [e7_apply, hk]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hr] at h0
      have hnn : 0 ≤ ∑ k : Fin 7, L (e7 0) k * L (e7 0) k :=
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      nlinarith
    nlinarith [show L.det ^ 9 - 1 = (L.det - 1) * (L.det ^ 8 + L.det ^ 7 + L.det ^ 6 + L.det ^ 5 +
        L.det ^ 4 + L.det ^ 3 + L.det ^ 2 + L.det + 1) by ring,
      pow_pos hpos 8, pow_pos hpos 7, pow_pos hpos 6, pow_pos hpos 5,
      pow_pos hpos 4, pow_pos hpos 3, pow_pos hpos 2]
  refine ⟨hdet1, fun u v => ?_⟩
  simpa [hdet1] using hscaled u v

/-! Part 2: Octonion multiplication, cross product algebra, and G2 <-> Spin(7) bridge -/

private noncomputable def dot7 (u v : E7) : ℝ := ∑ k : Fin 7, u k * v k
private noncomputable def tail7 (x : E8) : E7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm (fun k => x k.succ)
private noncomputable def cons8 (a : ℝ) (w : E7) : E8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm (Fin.cons a (fun k => w k))
private noncomputable def cross7 (u v : E7) : E7 :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm (fun k => phi0 u v (e7 k))
private noncomputable def octMul (v : E7) (x : E8) : E8 :=
  WithLp.toLp 2 (Fin.cons (- ∑ k : Fin 7, v k * x k.succ)
    (fun k : Fin 7 =>
      let w : E7 := WithLp.toLp 2 (fun j => x j.succ)
      v k * x 0 + phi0 v w (WithLp.toLp 2 (Pi.single k (1 : ℝ)))))

private lemma cons8_zero (a : ℝ) (w : E7) : cons8 a w 0 = a := rfl
private lemma cons8_succ (a : ℝ) (w : E7) (k : Fin 7) : cons8 a w k.succ = w k := rfl
private lemma tail7_apply (x : E8) (k : Fin 7) : tail7 x k = x k.succ := rfl

private lemma octMul_eq (v : E7) (x : E8) :
    octMul v x = cons8 (- dot7 v (tail7 x)) (x 0 • v + cross7 v (tail7 x)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro k; simp [octMul, cons8, tail7, cross7, e7]; ring

private lemma phi0_e7_0 (u v : E7) :
    phi0 u v (e7 0) = u 1 * v 6 - u 6 * v 1 + u 2 * v 4 - u 4 * v 2 - u 3 * v 5 + u 5 * v 3 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_e7_1 (u v : E7) :
    phi0 u v (e7 1) = -u 0 * v 6 + u 6 * v 0 - u 2 * v 5 + u 5 * v 2 - u 3 * v 4 + u 4 * v 3 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_e7_2 (u v : E7) :
    phi0 u v (e7 2) = u 3 * v 6 - u 6 * v 3 - u 0 * v 4 + u 4 * v 0 + u 1 * v 5 - u 5 * v 1 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_e7_3 (u v : E7) :
    phi0 u v (e7 3) = -u 2 * v 6 + u 6 * v 2 + u 0 * v 5 - u 5 * v 0 + u 1 * v 4 - u 4 * v 1 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_e7_4 (u v : E7) :
    phi0 u v (e7 4) = u 5 * v 6 - u 6 * v 5 + u 0 * v 2 - u 2 * v 0 - u 1 * v 3 + u 3 * v 1 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_e7_5 (u v : E7) :
    phi0 u v (e7 5) = -u 4 * v 6 + u 6 * v 4 - u 0 * v 3 + u 3 * v 0 - u 1 * v 2 + u 2 * v 1 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_e7_6 (u v : E7) :
    phi0 u v (e7 6) = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 + u 4 * v 5 - u 5 * v 4 := by
  simp only [phi0, d3, e7_apply, Fin.reduceEq, ↓reduceIte]; ring

private lemma phi0_eq_dot7_cross (u v z : E7) :
    phi0 u v z = dot7 (cross7 u v) z := by
  rw [dot7, Fin.sum_univ_seven]
  simp only [cross7, WithLp.equiv_symm_apply, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
    phi0_e7_4, phi0_e7_5, phi0_e7_6]
  simp only [phi0, d3]
  ring

private lemma dot7_comm (u v : E7) : dot7 u v = dot7 v u := by
  simp only [dot7]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma dot7_add_left (u₁ u₂ v : E7) : dot7 (u₁ + u₂) v = dot7 u₁ v + dot7 u₂ v := by
  simp only [dot7, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot7_add_right (u v₁ v₂ : E7) : dot7 u (v₁ + v₂) = dot7 u v₁ + dot7 u v₂ := by
  simp only [dot7, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot7_sub_left (u₁ u₂ v : E7) : dot7 (u₁ - u₂) v = dot7 u₁ v - dot7 u₂ v := by
  simp only [dot7, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot7_sub_right (u v₁ v₂ : E7) : dot7 u (v₁ - v₂) = dot7 u v₁ - dot7 u v₂ := by
  simp only [dot7, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot7_smul_left (r : ℝ) (u v : E7) : dot7 (r • u) v = r * dot7 u v := by
  simp only [dot7, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot7_smul_right (r : ℝ) (u v : E7) : dot7 u (r • v) = r * dot7 u v := by
  rw [dot7_comm, dot7_smul_left, dot7_comm]

private lemma dot7_neg_left (u v : E7) : dot7 (-u) v = -dot7 u v := by
  simpa using dot7_smul_left (-1) u v

private lemma dot7_neg_right (u v : E7) : dot7 u (-v) = -dot7 u v := by
  simpa using dot7_smul_right (-1) u v

private lemma cross7_add_left (u₁ u₂ v : E7) : cross7 (u₁ + u₂) v = cross7 u₁ v + cross7 u₂ v := by
  ext k; simp only [cross7, PiLp.add_apply, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_add_right (u v₁ v₂ : E7) : cross7 u (v₁ + v₂) = cross7 u v₁ + cross7 u v₂ := by
  ext k; simp only [cross7, PiLp.add_apply, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_sub_left (u₁ u₂ v : E7) : cross7 (u₁ - u₂) v = cross7 u₁ v - cross7 u₂ v := by
  ext k; simp only [cross7, PiLp.sub_apply, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_sub_right (u v₁ v₂ : E7) : cross7 u (v₁ - v₂) = cross7 u v₁ - cross7 u v₂ := by
  ext k; simp only [cross7, PiLp.sub_apply, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_smul_left (r : ℝ) (u v : E7) : cross7 (r • u) v = r • cross7 u v := by
  ext k; simp only [cross7, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_smul_right (r : ℝ) (u v : E7) : cross7 u (r • v) = r • cross7 u v := by
  ext k; simp only [cross7, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_neg_left (u v : E7) : cross7 (-u) v = -cross7 u v := by
  simpa using cross7_smul_left (-1) u v

private lemma cross7_neg_right (u v : E7) : cross7 u (-v) = -cross7 u v := by
  simpa using cross7_smul_right (-1) u v

private lemma cross7_anti (u v : E7) : cross7 u v = -cross7 v u := by
  ext k; simp only [cross7, PiLp.neg_apply, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma cross7_self (v : E7) : cross7 v v = 0 := by
  ext k; simp only [cross7, PiLp.zero_apply, WithLp.equiv_symm_apply, phi0, d3]; ring

private lemma dot7_cross_cyclic (u v w : E7) : dot7 u (cross7 v w) = dot7 v (cross7 w u) := by
  rw [dot7_comm u, dot7_comm v, ← phi0_eq_dot7_cross, ← phi0_eq_dot7_cross]
  simp only [phi0, d3]; ring

private lemma dot7_cross_left (v w : E7) : dot7 v (cross7 v w) = 0 := by
  rw [dot7_comm, ← phi0_eq_dot7_cross]; simp only [phi0, d3]; ring

private lemma dot7_cross_right (v w : E7) : dot7 w (cross7 v w) = 0 := by
  rw [dot7_comm, ← phi0_eq_dot7_cross]; simp only [phi0, d3]; ring

private lemma cross7_cross7_left (v w : E7) :
    cross7 v (cross7 v w) = dot7 v w • v - dot7 v v • w := by
  ext k
  match k with
  | 0 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring
  | 1 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring
  | 2 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring
  | 3 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring
  | 4 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring
  | 5 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring
  | 6 => simp only [cross7, dot7, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, Fin.sum_univ_seven, phi0_e7_0, phi0_e7_1, phi0_e7_2, phi0_e7_3,
      phi0_e7_4, phi0_e7_5, phi0_e7_6]; ring

private lemma dot7_cross7_cross7 (v w : E7) :
    dot7 (cross7 v w) (cross7 v w) = dot7 v v * dot7 w w - dot7 v w ^ 2 := by
  rw [dot7_cross_cyclic, cross7_anti v w, cross7_neg_right, dot7_neg_right, cross7_cross7_left,
    dot7_sub_right, dot7_smul_right, dot7_smul_right, dot7_comm w v]
  ring

private lemma cross7_polar (v u w : E7) :
    cross7 v (cross7 u w) + cross7 u (cross7 v w) =
      dot7 v w • u + dot7 u w • v - (2 * dot7 u v) • w := by
  have h := cross7_cross7_left (v + u) w
  rw [cross7_add_left, cross7_add_left, cross7_add_right, cross7_add_right,
    cross7_cross7_left, cross7_cross7_left, dot7_add_left, dot7_add_left, dot7_add_right,
    dot7_add_right, dot7_comm v u] at h
  ext k
  have hk := congrArg (fun z : E7 => z k) h
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
  linarith

private lemma cross7_left_assoc (v u w : E7) :
    cross7 (cross7 v u) w =
      -cross7 v (cross7 u w) - dot7 v u • w - dot7 u w • v + (2 * dot7 v w) • u := by
  have h := cross7_polar v w u
  have h1 : cross7 (cross7 v u) w = -cross7 w (cross7 v u) := cross7_anti _ _
  have h2 : cross7 v (cross7 w u) = -cross7 v (cross7 u w) := by rw [cross7_anti w u, cross7_neg_right]
  have h3 : cross7 w (cross7 v u) = -cross7 w (cross7 u v) := by rw [cross7_anti v u, cross7_neg_right]
  rw [h2] at h
  have hp : cross7 w (cross7 v u) =
      cross7 v (cross7 u w) + dot7 v u • w + dot7 w u • v - (2 * dot7 w v) • u := by
    ext k
    have hk := congrArg (fun z : E7 => z k) h
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  rw [h1, hp, dot7_comm w u, dot7_comm w v]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross7_vu_vw (v u w : E7) :
    cross7 (cross7 v u) (cross7 v w) =
      (-dot7 v v) • cross7 u w + (2 * dot7 v (cross7 u w)) • v +
        dot7 v u • cross7 v w - dot7 v w • cross7 v u := by
  rw [cross7_left_assoc v u (cross7 v w), dot7_cross_left]
  have h1 : cross7 u (cross7 v w) =
      -cross7 v (cross7 u w) + dot7 v w • u + dot7 u w • v - (2 * dot7 u v) • w := by
    have hp := cross7_polar v u w
    ext k
    have hk := congrArg (fun z : E7 => z k) hp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  rw [h1, cross7_sub_right, cross7_add_right, cross7_add_right, cross7_neg_right,
    cross7_smul_right, cross7_smul_right, cross7_smul_right, cross7_self, smul_zero,
    cross7_cross7_left, dot7_comm u v]
  have hcyc : dot7 u (cross7 v w) = -dot7 v (cross7 u w) := by
    rw [dot7_cross_cyclic, cross7_anti w u, dot7_neg_right]
  rw [hcyc]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul]
  ring

private lemma g2_preserves_cross (L : E7 →ₗ[ℝ] E7)
    (hL : ∀ a b c, phi0 (L a) (L b) (L c) = phi0 a b c) (u v : E7) :
    L (cross7 u v) = cross7 (L u) (L v) := by
  have ⟨_, hdot⟩ := g2_subset_so7 L hL
  have hbij := OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1.g2_linearMap_bijective L hL
  ext k
  obtain ⟨z, hz⟩ := hbij.2 (e7 k)
  have h1 : ∑ r : Fin 7, L (cross7 u v) r * (e7 k) r = L (cross7 u v) k := by
    rw [Finset.sum_eq_single k]
    · simp [e7_apply]
    · intro r _ hr; simp [e7_apply, hr]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [← h1, ← hz, hdot, ← dot7, ← phi0_eq_dot7_cross, ← hL, hz]
  rfl

private lemma sum_fin8_eq (f : Fin 8 → ℝ) :
    ∑ k : Fin 8, f k = f 0 + ∑ k : Fin 7, f k.succ := Fin.sum_univ_succ f

private noncomputable def block1CLM (L : E7 →L[ℝ] E7) : E8 →L[ℝ] E8 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => cons8 (x 0) (L (tail7 x))
      map_add' := fun x y => by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [cons8]
        · intro k
          have ht : tail7 (x + y) = tail7 x + tail7 y := by ext j; rfl
          simp [cons8, ht]
      map_smul' := fun r x => by
        ext i; refine Fin.cases ?_ ?_ i
        · simp [cons8]
        · intro k
          have ht : tail7 (r • x) = r • tail7 x := by ext j; rfl
          simp [cons8, ht] }

private noncomputable def e0ProjCLM : E8 →L[ℝ] E8 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => cons8 (x 0) 0
      map_add' := fun x y => by ext i; refine Fin.cases ?_ ?_ i <;> simp [cons8]
      map_smul' := fun r x => by ext i; refine Fin.cases ?_ ?_ i <;> simp [cons8] }

private noncomputable def block0Hom : (E7 →L[ℝ] E7) →L[ℝ] (E8 →L[ℝ] E8) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => LinearMap.toContinuousLinearMap
        { toFun := fun x => cons8 0 (L (tail7 x))
          map_add' := fun x y => by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [cons8]
            · intro k
              have ht : tail7 (x + y) = tail7 x + tail7 y := by ext j; rfl
              simp [cons8, ht]
          map_smul' := fun r x => by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [cons8]
            · intro k
              have ht : tail7 (r • x) = r • tail7 x := by ext j; rfl
              simp [cons8, ht] }
      map_add' := fun L₁ L₂ => by
        ext x i; refine Fin.cases ?_ ?_ i <;> simp [cons8]
      map_smul' := fun r L => by
        ext x i; refine Fin.cases ?_ ?_ i <;> simp [cons8] }

private lemma block1CLM_eq (L : E7 →L[ℝ] E7) : block1CLM L = e0ProjCLM + block0Hom L := by
  ext x i; refine Fin.cases ?_ ?_ i <;> simp [block1CLM, e0ProjCLM, block0Hom, cons8]

private lemma block1CLM_norm (L : E7 →L[ℝ] E7)
    (hdot : ∀ u v : E7, ∑ k : Fin 7, L u k * L v k = ∑ k : Fin 7, u k * v k) (x : E8) :
    ‖block1CLM L x‖ = ‖x‖ := by
  have hsq : ‖block1CLM L x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin8_eq, sum_fin8_eq]
    simp only [Real.norm_eq_abs, sq_abs, block1CLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, cons8_zero, cons8_succ]
    congr 1
    simpa only [sq, tail7_apply] using hdot (tail7 x) (tail7 x)
  nlinarith [norm_nonneg (block1CLM L x), norm_nonneg x]

private lemma block1CLM_octMul (L : E7 →L[ℝ] E7)
    (hL : ∀ a b c, phi0 (L a) (L b) (L c) = phi0 a b c) (v : E7) (x : E8) :
    block1CLM L (octMul v x) = octMul (L v) (block1CLM L x) := by
  have ⟨_, hdot⟩ := g2_subset_so7 L.toLinearMap hL
  have hcross := g2_preserves_cross L.toLinearMap hL v (tail7 x)
  rw [octMul_eq, octMul_eq]
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [block1CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      cons8_zero, dot7]
    have ht : tail7 (cons8 (x 0) (L (tail7 x))) = L (tail7 x) := by ext k; rfl
    rw [ht]
    have := hdot v (tail7 x)
    dsimp only [ContinuousLinearMap.coe_coe] at this
    linarith
  · intro k
    simp only [block1CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      cons8_succ, cons8_zero]
    have ht1 : tail7 (cons8 (-dot7 v (tail7 x)) (x 0 • v + cross7 v (tail7 x))) =
        x 0 • v + cross7 v (tail7 x) := by ext j; rfl
    have ht2 : tail7 (cons8 (x 0) (L (tail7 x))) = L (tail7 x) := by ext j; rfl
    rw [ht1, ht2, map_add, map_smul]
    have hc : L (cross7 v (tail7 x)) = cross7 (L v) (L (tail7 x)) := hcross
    rw [hc]

/-- Any isometry G of R^8 fixing e_0 and intertwining octMul via L forces L in G2. -/
private lemma spin7_stab_to_g2_alg (G : E8 →L[ℝ] E8) (L : E7 →ₗ[ℝ] E7)
    (hG0 : G (e8 0) = e8 0)
    (hGnorm : ∀ x : E8, ‖G x‖ = ‖x‖)
    (hGeq : ∀ (v : E7) (x : E8), G (octMul v x) = octMul (L v) (G x)) :
    ∀ a b c : E7, phi0 (L a) (L b) (L c) = phi0 a b c := by
  have hGdot : ∀ x y : E8, ∑ k : Fin 8, G x k * G y k = ∑ k : Fin 8, x k * y k := by
    intro x y
    have h1 := congrArg (fun r => r ^ 2) (hGnorm (x + y))
    have h2 := congrArg (fun r => r ^ 2) (hGnorm x)
    have h3 := congrArg (fun r => r ^ 2) (hGnorm y)
    rw [map_add] at h1
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1 h2 h3
    have hexp : ∀ p q : E8,
        ∑ k : Fin 8, (p k + q k) ^ 2 =
          (∑ k : Fin 8, p k ^ 2) + (∑ k : Fin 8, q k ^ 2) + 2 * ∑ k : Fin 8, p k * q k := by
      intro p q
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      ring
    have hx := hexp (G x) (G y)
    have hy := hexp x y
    have hGx : ∀ k : Fin 8, (G x + G y) k = G x k + G y k := fun _ => rfl
    have hxy : ∀ k : Fin 8, (x + y) k = x k + y k := fun _ => rfl
    simp_rw [hGx, hxy] at h1
    linarith
  have hG_vec : ∀ v : E7, G (cons8 0 v) = cons8 0 (L v) := by
    intro v
    have hmu : ∀ u : E7, octMul u (e8 0) = cons8 0 u := fun u => by
      rw [octMul_eq]
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [cons8, tail7, dot7, e8_apply]
      · intro k
        have ht : tail7 (e8 0) = 0 := by ext j; simp [tail7, e8_apply]
        simp [cons8, ht, e8_apply, cross7, phi0, d3]
    rw [← hmu v, hGeq, hG0, hmu (L v)]
  have hLdot : ∀ u v : E7, dot7 (L u) (L v) = dot7 u v := by
    intro u v
    have h := hGdot (cons8 0 u) (cons8 0 v)
    rw [hG_vec u, hG_vec v, sum_fin8_eq, sum_fin8_eq] at h
    simpa [dot7, cons8_zero, cons8_succ] using h
  have hLcross : ∀ a b : E7, L (cross7 a b) = cross7 (L a) (L b) := by
    intro a b
    have h1 := hGeq a (cons8 0 b)
    rw [hG_vec b] at h1
    have hmu : ∀ p q : E7, octMul p (cons8 0 q) = (-dot7 p q) • e8 0 + cons8 0 (cross7 p q) := by
      intro p q
      rw [octMul_eq]
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [cons8, tail7, dot7, e8_apply]
      · intro k
        have ht : tail7 (cons8 0 q) = q := by ext j; rfl
        rw [ht]
        simp [cons8, e8_apply]
    rw [hmu a b, hmu (L a) (L b), map_add, map_smul, hG0, hG_vec] at h1
    ext k
    have hk := congrArg (fun x : E8 => x k.succ) h1
    simpa [cons8_succ, e8_apply] using hk
  intro a b c
  rw [phi0_eq_dot7_cross, phi0_eq_dot7_cross, ← hLcross a b, hLdot]

/-! Part 3: Homogeneous polynomial Spin(7) gauge transport over S^7 -/

private noncomputable def LpolyCLM (c : ℝ) (v : E7) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (c ^ 2 - dot7 v v) • x + (2 * dot7 v x) • v + (2 * c) • cross7 v x
      map_add' := fun x y => by
        rw [dot7_add_right, cross7_add_right]; module
      map_smul' := fun r x => by
        rw [dot7_smul_right, cross7_smul_right]; simp only [RingHom.id_apply]; module }

private noncomputable def GpolyCLM (c : ℝ) (v : E7) : E8 →L[ℝ] E8 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        let a := x 0; let w := tail7 x; let vv := dot7 v v; let vw := dot7 v w; let N := c ^ 2 + vv
        cons8 (c * (c ^ 2 - 3 * vv) * a - (3 * c ^ 2 - vv) * vw)
          (((3 * c ^ 2 - vv) * a) • v + (c * N) • w - (4 * c * vw) • v - N • cross7 v w)
      map_add' := fun x y => by
        have ht : tail7 (x + y) = tail7 x + tail7 y := by ext j; rfl
        ext i; refine Fin.cases ?_ ?_ i
        · simp only [cons8_zero, ht, dot7_add_right, PiLp.add_apply]; ring
        · intro k
          simp only [cons8_succ, ht, dot7_add_right, cross7_add_right, PiLp.add_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r x => by
        have ht : tail7 (r • x) = r • tail7 x := by ext j; rfl
        ext i; refine Fin.cases ?_ ?_ i
        · simp only [cons8_zero, ht, dot7_smul_right, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
        · intro k
          simp only [cons8_succ, ht, dot7_smul_right, cross7_smul_right, PiLp.add_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma GpolyCLM_e0 (c : ℝ) (v : E7) :
    GpolyCLM c v (e8 0) = cons8 (c * (c ^ 2 - 3 * dot7 v v)) ((3 * c ^ 2 - dot7 v v) • v) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [GpolyCLM, cons8, tail7, dot7, e8_apply]
  · intro k
    have ht : tail7 (e8 0) = 0 := by ext j; simp [tail7, e8_apply]
    simp [GpolyCLM, cons8, ht, dot7, cross7, phi0, d3, e8_apply]

private lemma LpolyCLM_inv (c : ℝ) (v : E7) (h : c ^ 2 + dot7 v v = 1) (x : E7) :
    LpolyCLM c (-v) (LpolyCLM c v x) = x := by
  simp only [LpolyCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    dot7_neg_left, dot7_neg_right, cross7_neg_left, dot7_add_right, dot7_smul_right,
    dot7_cross_left, cross7_add_right, cross7_smul_right, cross7_self, cross7_cross7_left]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul]
  linear_combination (x k * (c ^ 2 + dot7 v v + 1)) * h

private lemma GpolyCLM_inv (c : ℝ) (v : E7) (h : c ^ 2 + dot7 v v = 1) (x : E8) :
    GpolyCLM c (-v) (GpolyCLM c v x) = x := by
  have hhom : GpolyCLM c (-v) (GpolyCLM c v x) = (c ^ 2 + dot7 v v) ^ 3 • x := by
    have ht : ∀ (a : ℝ) (w : E7), tail7 (cons8 a w) = w := fun _ _ => by ext k; rfl
    simp only [GpolyCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      cons8_zero, ht, dot7_neg_left, dot7_neg_right, cross7_neg_left, dot7_add_right,
      dot7_sub_right, dot7_smul_right, dot7_cross_left, cross7_add_right, cross7_sub_right,
      cross7_smul_right, cross7_self, cross7_cross7_left]
    ext i; refine Fin.cases ?_ ?_ i
    · simp only [cons8_zero, PiLp.smul_apply, smul_eq_mul]
      generalize dot7 v v = vv
      generalize dot7 v (tail7 x) = vw
      generalize x 0 = a
      ring
    · intro k
      simp only [cons8_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, tail7_apply]
      generalize dot7 v v = vv
      generalize dot7 v (tail7 x) = vw
      generalize x 0 = a
      generalize v k = vk
      generalize x k.succ = xk
      generalize cross7 v (tail7 x) k = vxwk
      ring
  rw [hhom, h, one_pow, one_smul]

private lemma GpolyCLM_norm (c : ℝ) (v : E7) (h : c ^ 2 + dot7 v v = 1) (x : E8) :
    ‖GpolyCLM c v x‖ = ‖x‖ := by
  have hsq : ‖GpolyCLM c v x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hhom : ‖GpolyCLM c v x‖ ^ 2 = (c ^ 2 + dot7 v v) ^ 3 * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin8_eq, sum_fin8_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have htail_sq : ∀ y : E8, ∑ k : Fin 7, y k.succ ^ 2 = dot7 (tail7 y) (tail7 y) := fun y => by
        simp only [dot7, tail7_apply, sq]
      rw [htail_sq, htail_sq]
      have ht : ∀ (a : ℝ) (w : E7), tail7 (cons8 a w) = w := fun _ _ => by ext k; rfl
      simp only [GpolyCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        cons8_zero, ht]
      simp only [dot7_add_left, dot7_add_right, dot7_sub_left, dot7_sub_right,
        dot7_smul_left, dot7_smul_right, dot7_cross_left, dot7_cross_right,
        dot7_cross7_cross7, dot7_comm (tail7 x) v, dot7_comm (cross7 v (tail7 x)) v,
        dot7_comm (cross7 v (tail7 x)) (tail7 x)]
      generalize dot7 v v = vv
      generalize dot7 v (tail7 x) = vw
      generalize dot7 (tail7 x) (tail7 x) = ww
      generalize x 0 = a
      ring
    rw [hhom, h, one_pow, one_mul]
  nlinarith [norm_nonneg (GpolyCLM c v x), norm_nonneg x]

private lemma GpolyCLM_octMul (c : ℝ) (v : E7) (h : c ^ 2 + dot7 v v = 1) (u : E7) (x : E8) :
    GpolyCLM c v (octMul u x) = octMul (LpolyCLM c v u) (GpolyCLM c v x) := by
  have hhom : (c ^ 2 + dot7 v v) • GpolyCLM c v (octMul u x) =
      octMul (LpolyCLM c v u) (GpolyCLM c v x) := by
    have ht : ∀ (a : ℝ) (w : E7), tail7 (cons8 a w) = w := fun _ _ => by ext k; rfl
    rw [octMul_eq, octMul_eq]
    simp only [GpolyCLM, LpolyCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, cons8_zero, ht]
    simp only [dot7_add_left, dot7_add_right, dot7_sub_right,
      dot7_smul_left, dot7_smul_right, dot7_cross_left,
      cross7_add_left, cross7_add_right, cross7_sub_right,
      cross7_smul_left, cross7_smul_right, cross7_self,
      cross7_cross7_left, cross7_left_assoc]
    have h1 : dot7 (cross7 v u) (tail7 x) = dot7 v (cross7 u (tail7 x)) := by
      rw [dot7_comm, dot7_cross_cyclic]
    have h2 : dot7 (cross7 v u) (cross7 v (tail7 x)) =
        dot7 v v * dot7 u (tail7 x) - dot7 v u * dot7 v (tail7 x) := by
      rw [dot7_cross_cyclic, cross7_anti (tail7 x) (cross7 v u), dot7_neg_right,
        cross7_left_assoc v u (tail7 x)]
      simp only [dot7_add_right, dot7_sub_right, dot7_neg_right, dot7_smul_right,
        dot7_cross_left, dot7_comm u (tail7 x)]
      ring
    have h3 : dot7 u (cross7 v (tail7 x)) = -dot7 v (cross7 u (tail7 x)) := by
      rw [dot7_cross_cyclic, cross7_anti (tail7 x) u, dot7_neg_right]
    have h4 : cross7 u (cross7 v (tail7 x)) =
        -cross7 v (cross7 u (tail7 x)) + dot7 v (tail7 x) • u + dot7 u (tail7 x) • v -
          (2 * dot7 u v) • tail7 x := by
      have hp := cross7_polar v u (tail7 x)
      ext k
      have hk := congrArg (fun z : E7 => z k) hp
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      linarith
    have h5 : cross7 u v = -cross7 v u := cross7_anti u v
    have h7 : dot7 u v = dot7 v u := dot7_comm _ _
    have h8 : dot7 (cross7 v (tail7 x)) v = 0 := by rw [dot7_comm]; exact dot7_cross_left _ _
    have h9 : dot7 (cross7 v u) v = 0 := by rw [dot7_comm]; exact dot7_cross_left _ _
    simp only [h1, h2, h3, h4, h5, h7, h8, h9, cross7_sub_right, cross7_add_right,
      cross7_neg_right, cross7_smul_right, cross7_cross7_left, cross7_self]
    ext i; refine Fin.cases ?_ ?_ i
    · simp only [PiLp.smul_apply, smul_eq_mul, cons8_zero]
      generalize dot7 v v = vv
      generalize dot7 v (tail7 x) = vw
      generalize dot7 v u = vu
      generalize dot7 u (tail7 x) = uw
      generalize dot7 v (cross7 u (tail7 x)) = uxv
      generalize x 0 = a
      ring
    · intro k
      simp only [PiLp.smul_apply, cons8_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul]
      generalize dot7 v v = vv
      generalize dot7 v (tail7 x) = vw
      generalize dot7 v u = vu
      generalize dot7 u (tail7 x) = uw
      generalize dot7 v (cross7 u (tail7 x)) = uxv
      generalize x 0 = a
      generalize u k = uk
      generalize v k = vk
      generalize tail7 x k = wk
      generalize cross7 u (tail7 x) k = uxwk
      generalize cross7 v u k = vxuk
      generalize cross7 v (tail7 x) k = vxwk
      generalize cross7 v (cross7 u (tail7 x)) k = vxuxwk
      ring
  simpa only [h, one_smul] using hhom

private lemma exists_smooth_cube_root_near_one :
    ∃ (g : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiffOn ℝ ∞ g (Metric.ball 1 δ) ∧
      ∀ a ∈ Metric.ball (1 : ℝ) δ, 1 / 2 < g a ∧ 4 * (g a) ^ 3 - 3 * g a = a := by
  let f : ℝ → ℝ := fun c => 4 * c ^ 3 - 3 * c
  have hf_all : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun c : ℝ => 4 * c ^ 3 - 3 * c)
    fun_prop
  have hf_deriv : ∀ c : ℝ, HasDerivAt f (12 * c ^ 2 - 3) c := fun c => by
    have h1 : HasDerivAt (fun t : ℝ => 4 * t ^ 3) (4 * (3 * c ^ 2)) c :=
      (hasDerivAt_pow 3 c).const_mul 4
    have h2 : HasDerivAt (fun t : ℝ => 3 * t) (3 * 1) c :=
      (hasDerivAt_id c).const_mul 3
    have h3 := h1.sub h2
    have hv : 4 * (3 * c ^ 2) - 3 * 1 = 12 * c ^ 2 - 3 := by ring
    rw [hv] at h3
    exact h3
  have h9ne : (12 * (1 : ℝ) ^ 2 - 3) ≠ 0 := by norm_num
  have hf' := (hf_deriv 1).hasFDerivAt_equiv h9ne
  let e : OpenPartialHomeomorph ℝ ℝ := hf_all.contDiffAt.toOpenPartialHomeomorph f hf' (by simp)
  have hf1 : f 1 = 1 := by norm_num [f]
  have he_src : (1 : ℝ) ∈ e.source := hf_all.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have he1 : (1 : ℝ) ∈ e.target := by
    simpa [e, hf1] using hf_all.contDiffAt.image_mem_toOpenPartialHomeomorph_target hf' (by simp)
  have he_symm1 : e.symm 1 = 1 := by
    simpa [e, hf1] using e.left_inv he_src
  have hev_t : ∀ᶠ a in nhds (1 : ℝ), a ∈ e.target := e.open_target.mem_nhds he1
  have hev_gt : ∀ᶠ a in nhds (1 : ℝ), (1 / 2 : ℝ) < e.symm a :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds he1)).eventually
      (Ioi_mem_nhds (by rw [he_symm1]; norm_num))
  have hall := hev_t.and hev_gt
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  refine ⟨e.symm, δ, hδ, ?_, fun a ha => ⟨(hball ha).2, ?_⟩⟩
  · intro a ha
    have hat : a ∈ e.target := (hball ha).1
    have hgt : 1 / 2 < e.symm a := (hball ha).2
    have hne : 12 * (e.symm a) ^ 2 - 3 ≠ 0 := by nlinarith
    have hderiv_e : HasDerivAt e (12 * (e.symm a) ^ 2 - 3) (e.symm a) := hf_deriv (e.symm a)
    have hcd_e : ContDiffAt ℝ ∞ e (e.symm a) := hf_all.contDiffAt
    exact (e.contDiffAt_symm_deriv hne hat hderiv_e hcd_e).contDiffWithinAt
  · exact e.right_inv (hball ha).1

private lemma exists_cube_root_Ioc (a : ℝ) (ha1 : -1 < a) (ha2 : a ≤ 1) :
    ∃ c : ℝ, 1 / 2 < c ∧ c ≤ 1 ∧ 4 * c ^ 3 - 3 * c = a := by
  let f : ℝ → ℝ := fun c => 4 * c ^ 3 - 3 * c
  have hf_cont : ContinuousOn f (Icc (1 / 2) 1) := by
    change ContinuousOn (fun c : ℝ => 4 * c ^ 3 - 3 * c) (Icc (1 / 2) 1)
    fun_prop
  have hmem : a ∈ Icc (f (1 / 2)) (f 1) := by
    have h12 : f (1 / 2) = -1 := by norm_num [f]
    have h1 : f 1 = 1 := by norm_num [f]
    rw [h12, h1]
    exact ⟨le_of_lt ha1, ha2⟩
  obtain ⟨c, ⟨hc1, hc2⟩, hfc⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hf_cont hmem
  have hc_gt : 1 / 2 < c := by
    rcases eq_or_lt_of_le hc1 with rfl | hlt
    · have : f (1 / 2) = -1 := by norm_num [f]
      linarith
    · exact hlt
  exact ⟨c, hc_gt, hc2, hfc⟩

private lemma exists_const_spin7_to_e0 (s₀ : E8) (hs₀ : ‖s₀‖ = 1) :
    ∃ (H : E8 →L[ℝ] E8) (Hinv : E8 →L[ℝ] E8) (K : E7 →L[ℝ] E7) (Kinv : E7 →L[ℝ] E7),
      H s₀ = e8 0 ∧
      (∀ x, Hinv (H x) = x) ∧ (∀ x, H (Hinv x) = x) ∧
      (∀ v, Kinv (K v) = v) ∧ (∀ v, K (Kinv v) = v) ∧
      (∀ x, ‖H x‖ = ‖x‖) ∧ (∀ x, ‖Hinv x‖ = ‖x‖) ∧
      (∀ v x, H (octMul v x) = octMul (K v) (H x)) ∧
      (∀ v x, Hinv (octMul v x) = octMul (Kinv v) (Hinv x)) := by
  have hsq : s₀ 0 ^ 2 + dot7 (tail7 s₀) (tail7 s₀) = 1 := by
    have h := congrArg (fun r => r ^ 2) hs₀
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
    simpa only [dot7, tail7_apply, sq] using h
  have hge : -1 ≤ s₀ 0 := by
    have hnn : 0 ≤ dot7 (tail7 s₀) (tail7 s₀) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    nlinarith
  have hle : s₀ 0 ≤ 1 := by
    have hnn : 0 ≤ dot7 (tail7 s₀) (tail7 s₀) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    nlinarith
  rcases eq_or_lt_of_le hge with hneg1 | hgt
  · have htail0 : tail7 s₀ = 0 := by
      have hdot0 : dot7 (tail7 s₀) (tail7 s₀) = 0 := by nlinarith
      ext k
      have hk : (tail7 s₀ k) ^ 2 ≤ dot7 (tail7 s₀) (tail7 s₀) := by
        simpa only [dot7, sq] using Finset.single_le_sum (f := fun j : Fin 7 => (tail7 s₀ j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      simp only [PiLp.zero_apply]
      nlinarith [sq_nonneg (tail7 s₀ k)]
    refine ⟨-ContinuousLinearMap.id ℝ E8, -ContinuousLinearMap.id ℝ E8,
      ContinuousLinearMap.id ℝ E7, ContinuousLinearMap.id ℝ E7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; refine Fin.cases ?_ ?_ i
      · simp [e8_apply, ← hneg1]
      · intro k
        have : s₀ k.succ = 0 := by simpa [tail7_apply] using congrArg (fun z : E7 => z k) htail0
        simp [e8_apply, this]
    · intro x; simp
    · intro x; simp
    · intro v; simp
    · intro v; simp
    · intro x; simp
    · intro x; simp
    · intro v x; rw [octMul_eq, octMul_eq]; ext i; refine Fin.cases ?_ ?_ i
      · simp [cons8, tail7, dot7]
      · intro k
        have ht : tail7 (-x) = -tail7 x := by ext j; rfl
        simp [cons8, ht, cross7_neg_right]; ring
    · intro v x; rw [octMul_eq, octMul_eq]; ext i; refine Fin.cases ?_ ?_ i
      · simp [cons8, tail7, dot7]
      · intro k
        have ht : tail7 (-x) = -tail7 x := by ext j; rfl
        simp [cons8, ht, cross7_neg_right]; ring
  · obtain ⟨c₀, hc_gt, _, hfc⟩ := exists_cube_root_Ioc (s₀ 0) hgt hle
    have hden_pos : 0 < 4 * c₀ ^ 2 - 1 := by nlinarith
    have hden_ne : 4 * c₀ ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
    let v₀ : E7 := (4 * c₀ ^ 2 - 1)⁻¹ • tail7 s₀
    have hv₀_sq : c₀ ^ 2 + dot7 v₀ v₀ = 1 := by
      have hdot : dot7 v₀ v₀ = (4 * c₀ ^ 2 - 1)⁻¹ ^ 2 * dot7 (tail7 s₀) (tail7 s₀) := by
        simp only [v₀, dot7_smul_left, dot7_smul_right]; ring
      rw [hdot]
      have hfac : dot7 (tail7 s₀) (tail7 s₀) = (1 - c₀ ^ 2) * (4 * c₀ ^ 2 - 1) ^ 2 := by
        nlinarith [hsq, hfc]
      rw [hfac, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hden_ne, one_pow, mul_one]
      ring
    have hv₀_neg_sq : c₀ ^ 2 + dot7 (-v₀) (-v₀) = 1 := by
      simpa only [dot7_neg_left, dot7_neg_right, neg_neg] using hv₀_sq
    have hGe0 : GpolyCLM c₀ v₀ (e8 0) = s₀ := by
      rw [GpolyCLM_e0]
      ext i; refine Fin.cases ?_ ?_ i
      · simp only [cons8_zero]; nlinarith [hv₀_sq, hfc]
      · intro k
        simp only [cons8_succ, PiLp.smul_apply, smul_eq_mul, v₀, tail7_apply]
        have h3 : 3 * c₀ ^ 2 - dot7 v₀ v₀ = 4 * c₀ ^ 2 - 1 := by linarith [hv₀_sq]
        rw [h3]
        field_simp [hden_ne]
    refine ⟨GpolyCLM c₀ (-v₀), GpolyCLM c₀ v₀, LpolyCLM c₀ (-v₀), LpolyCLM c₀ v₀,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hGe0]; exact GpolyCLM_inv c₀ v₀ hv₀_sq (e8 0)
    · intro x; simpa only [neg_neg] using GpolyCLM_inv c₀ (-v₀) hv₀_neg_sq x
    · intro x; exact GpolyCLM_inv c₀ v₀ hv₀_sq x
    · intro v; simpa only [neg_neg] using LpolyCLM_inv c₀ (-v₀) hv₀_neg_sq v
    · intro v; exact LpolyCLM_inv c₀ v₀ hv₀_sq v
    · intro x; exact GpolyCLM_norm c₀ (-v₀) hv₀_neg_sq x
    · intro x; exact GpolyCLM_norm c₀ v₀ hv₀_sq x
    · intro v x; exact GpolyCLM_octMul c₀ (-v₀) hv₀_neg_sq v x
    · intro v x; exact GpolyCLM_octMul c₀ v₀ hv₀_sq v x

/-! Part 4: Manifold bridges G2 -> Spin(7) and (Spin(7) + unit spinor section) -> G2 -/

private lemma e7_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E7) (k : Fin 7) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private noncomputable def eij7 (i j : Fin 7) : E7 →L[ℝ] E7 :=
  (EuclideanSpace.proj j : E7 →L[ℝ] ℝ).smulRight (e7 i)

private lemma e7_eq_sum_e7 (x : E7) : x = ∑ j : Fin 7, (x j) • e7 j := by
  ext k
  rw [e7_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, e7_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma clm_eq_sum_eij7 (A : E7 →L[ℝ] E7) :
    A = ∑ i : Fin 7, ∑ j : Fin 7, (A (e7 j) i) • eij7 i j := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext k
  conv_lhs => rw [e7_eq_sum_e7 x, map_sum]
  rw [e7_sum_apply]
  simp only [_root_.sum_apply, _root_.smul_apply, map_smul, e7_sum_apply,
    PiLp.smul_apply, smul_eq_mul, eij7, ContinuousLinearMap.smulRight_apply, e7_apply]
  conv_rhs =>
    rw [Finset.sum_eq_single k
      (fun i _ hik => by simp [hik.symm])
      (fun h => absurd (Finset.mem_univ k) h)]
  simp only [↓reduceIte, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x j * (A (e7 j) k) = (A (e7 j) k) * (x j)
  ring

private lemma contDiffOn_clm_comp_E7 {U : Set E7} {A B : E7 → E7 →L[ℝ] E7}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun z => (A z).comp (B z)) U := by
  have hcomp_eq : (fun z => (A z).comp (B z)) =
      fun z => ∑ i : Fin 7, ∑ j : Fin 7,
        (∑ r : Fin 7, (A z (e7 r) i) * (B z (e7 j) r)) • eij7 i j := by
    funext z
    rw [clm_eq_sum_eij7 ((A z).comp (B z))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change (A z) (B z (e7 j)) i = _
    conv_lhs => rw [e7_eq_sum_e7 (B z (e7 j)), map_sum]
    rw [e7_sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hcomp_eq]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have hsc : ContDiffOn ℝ ∞ (fun z => ∑ r : Fin 7, (A z (e7 r) i) * (B z (e7 j) r)) U :=
    ContDiffOn.sum fun r _ => by
      have hAr : ContDiffOn ℝ ∞ (fun z => A z (e7 r) i) U :=
        ((EuclideanSpace.proj i : E7 →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ E7 (e7 r))).contDiff.comp_contDiffOn hA
      have hBj : ContDiffOn ℝ ∞ (fun z => B z (e7 j) r) U :=
        ((EuclideanSpace.proj r : E7 →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ E7 (e7 j))).contDiff.comp_contDiffOn hB
      exact hAr.mul hBj
  exact hsc.smul contDiffOn_const

private lemma contDiffOn_LpolyCLM_comp {U : Set E7} {c : E7 → ℝ} {v : E7 → E7}
    (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun z => LpolyCLM (c z) (v z)) U := by
  have heq : (fun z => LpolyCLM (c z) (v z)) =
      fun z => ∑ i : Fin 7, ∑ j : Fin 7, (LpolyCLM (c z) (v z) (e7 j) i) • eij7 i j :=
    funext fun z => clm_eq_sum_eij7 (LpolyCLM (c z) (v z))
  rw [heq]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have hsc : ContDiffOn ℝ ∞ (fun z => LpolyCLM (c z) (v z) (e7 j) i) U := by
    have hcoord : ∀ k : Fin 7, ContDiffOn ℝ ∞ (fun z => v z k) U := fun k =>
      (EuclideanSpace.proj k : E7 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    have hdot : ∀ w : E7, ContDiffOn ℝ ∞ (fun z => dot7 (v z) w) U := fun w => by
      unfold dot7
      exact ContDiffOn.sum fun k _ => (hcoord k).mul contDiffOn_const
    have hdot2 : ContDiffOn ℝ ∞ (fun z => dot7 (v z) (v z)) U := by
      unfold dot7
      exact ContDiffOn.sum fun k _ => (hcoord k).mul (hcoord k)
    have hphi : ∀ a b : E7, ContDiffOn ℝ ∞ (fun z => phi0 (v z) a b) U := fun a b => by
      unfold phi0 d3
      have hd : ∀ r s t : Fin 7, ContDiffOn ℝ ∞ (fun z =>
          v z r * (a s * b t - a t * b s) - v z s * (a r * b t - a t * b r) +
            v z t * (a r * b s - a s * b r)) U := fun r s t =>
        (((hcoord r).mul contDiffOn_const).sub ((hcoord s).mul contDiffOn_const)).add
          ((hcoord t).mul contDiffOn_const)
      exact ((((((hd 0 1 6).add (hd 2 3 6)).add (hd 4 5 6)).add (hd 0 2 4)).sub
        (hd 0 3 5)).sub (hd 1 2 5)).sub (hd 1 3 4)
    change ContDiffOn ℝ ∞ (fun z =>
      (c z ^ 2 - dot7 (v z) (v z)) * (e7 j i) + (2 * dot7 (v z) (e7 j)) * v z i +
        (2 * c z) * phi0 (v z) (e7 j) (e7 i)) U
    exact ((((hc.pow 2).sub hdot2).mul contDiffOn_const).add
      ((contDiffOn_const.mul (hdot (e7 j))).mul (hcoord i))).add
      ((contDiffOn_const.mul hc).mul (hphi (e7 j) (e7 i)))
  exact hsc.smul contDiffOn_const

private lemma clm_isUnit_of_bijective (A : E7 →L[ℝ] E7) (hA : Bijective A) : IsUnit A := by
  let e : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
  refine ⟨⟨A, e.symm, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun x => e.apply_symm_apply x
  · exact ContinuousLinearMap.ext fun x => e.symm_apply_apply x

/-- Every smooth 7-manifold with boundary carrying a smooth G2-structure canonically carries
a smooth Spin(7)-structure. -/
lemma g2_to_spin7
    (Q : Type) [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 7) Q]
    [IsManifold (𝓡∂ 7) ∞ Q]
    (hQ : let I7 := 𝓡∂ 7; let c := extChartAt I7; let t p q u := c q ((c p).symm u)
      ∃ (U : Q → Set E7) (F : Q → E7 → E7 →L[ℝ] E7),
        (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
        (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
        (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
          ∃ L : E7 →ₗ[ℝ] E7, (∀ a b r, phi0 (L a) (L b) (L r) = phi0 a b r) ∧
            ∀ w, L (F p z w) = F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w))) :
    let I7 := 𝓡∂ 7; let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    ∃ (U : Q → Set E7) (F : Q → E7 → E7 →L[ℝ] E7) (G : Q → Q → E7 → E8 →L[ℝ] E8),
      (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target) ∧
      (∀ p, ContDiffOn ℝ ∞ (F p) (U p)) ∧ (∀ p z, z ∈ U p → Bijective (F p z)) ∧
      (∀ p q, ContDiffOn ℝ ∞ (G p q) {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}) ∧
      (∀ p q z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
        (∀ x : E8, ‖G p q z x‖ = ‖x‖) ∧
        ∀ (w : E7) (x : E8),
          G p q z (octMul (F p z w) x) =
            octMul (F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w)) (G p q z x)) ∧
      (∀ p z, z ∈ U p → G p p z = ContinuousLinearMap.id ℝ E8) ∧
      (∀ p q r z, z ∈ U p → (c p).symm z ∈ (c q).source → t p q z ∈ U q →
        (c p).symm z ∈ (c r).source → t p r z ∈ U r →
        ∀ x : E8, G q r (t p q z) (G p q z x) = G p r z x) := by
  intro I7 c t
  rcases hQ with ⟨U, F, hU, hF_cd, hF_bij, htrans⟩
  let V (p q : Q) : Set E7 := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
  let Ltr (p q : Q) (z : E7) : E7 →L[ℝ] E7 :=
    (F q (t p q z)).comp ((fderivWithin ℝ (t p q) (range I7) z).comp (Ring.inverse (F p z)))
  let G (p q : Q) (z : E7) : E8 →L[ℝ] E8 := block1CLM (Ltr p q z)
  have hF_inv : ∀ p z, z ∈ U p →
      (Ring.inverse (F p z)).comp (F p z) = ContinuousLinearMap.id ℝ E7 ∧
      (F p z).comp (Ring.inverse (F p z)) = ContinuousLinearMap.id ℝ E7 := by
    intro p z hz
    have hu := clm_isUnit_of_bijective (F p z) (hF_bij p z hz)
    exact ⟨Ring.inverse_mul_cancel (F p z) hu, Ring.mul_inverse_cancel (F p z) hu⟩
  have hF_inv_cd : ∀ p, ContDiffOn ℝ ∞ (fun z => Ring.inverse (F p z)) (U p) := by
    intro p z hz
    obtain ⟨u, hu_eq⟩ := clm_isUnit_of_bijective (F p z) (hF_bij p z hz)
    have hinv_at : ContDiffAt ℝ ∞ (Ring.inverse : (E7 →L[ℝ] E7) → (E7 →L[ℝ] E7)) (u : E7 →L[ℝ] E7) :=
      contDiffAt_ringInverse (𝕜 := ℝ) (x := u)
    rw [hu_eq] at hinv_at
    exact hinv_at.comp_contDiffWithinAt z (hF_cd p z hz)
  have ht_cd : ∀ p q,
      ContDiffOn ℝ ∞ (t p q) ((c p).target ∩ (c p).symm ⁻¹' (c q).source) := by
    intro p q
    have hc := (inferInstance : IsManifold I7 ∞ Q).compatible
      (chart_mem_atlas (EuclideanHalfSpace 7) p) (chart_mem_atlas (EuclideanHalfSpace 7) q)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
    dsimp only at hc
    have hfun : (I7 ∘ (chartAt (EuclideanHalfSpace 7) p).symm.trans (chartAt (EuclideanHalfSpace 7) q) ∘
        I7.symm) = t p q := by
      funext z; rfl
    have hset : I7.symm ⁻¹' ((chartAt (EuclideanHalfSpace 7) p).symm.trans
        (chartAt (EuclideanHalfSpace 7) q)).source ∩ range I7 =
        (c p).target ∩ (c p).symm ⁻¹' (c q).source := by
      ext z
      simp only [c, extChartAt_target, extChartAt_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.extend_coe_symm,
        Function.comp_apply]
      tauto
    rw [hfun, hset] at hc
    exact hc.1
  have hS_open_in_range : ∀ (p : Q) (A : Set E7),
      IsOpen (I7 ⁻¹' A) → A ⊆ range I7 → ∃ O : Set E7, IsOpen O ∧ A = O ∩ range I7 := by
    intro p A hA_open hA_sub
    have hA_ind : IsOpen ((Subtype.val : {x : E7 // 0 ≤ x 0} → E7) ⁻¹' A) := hA_open
    rw [isOpen_induced_iff] at hA_ind
    obtain ⟨O, hO_open, hO_eq⟩ := hA_ind
    refine ⟨O, hO_open, ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := hA_sub hz
      have hy : y ∈ (Subtype.val : {x : E7 // 0 ≤ x 0} → E7) ⁻¹' O := by
        rw [hO_eq]; exact hz
      exact ⟨hy, ⟨y, rfl⟩⟩
    · rintro ⟨hzO, ⟨y, rfl⟩⟩
      have hy : y ∈ (Subtype.val : {x : E7 // 0 ≤ x 0} → E7) ⁻¹' A := by
        rw [← hO_eq]; exact hzO
      exact hy
  have hV_sub_S : ∀ p q, V p q ⊆ (c p).target ∩ (c p).symm ⁻¹' (c q).source := fun p q z hz =>
    ⟨(hU p).2.2 hz.1, hz.2.1⟩
  have hS_sub_range : ∀ p q, (c p).target ∩ (c p).symm ⁻¹' (c q).source ⊆ range I7 := fun p q z hz =>
    extChartAt_target_subset_range p hz.1
  have hS_open : ∀ p q, IsOpen (I7 ⁻¹' ((c p).target ∩ (c p).symm ⁻¹' (c q).source)) := by
    intro p q
    have h1 : IsOpen (I7 ⁻¹' (c p).target) := by
      have : I7 ⁻¹' (c p).target = (chartAt (EuclideanHalfSpace 7) p).target := by
        ext y; simp [c, extChartAt_target]
      rw [this]; exact (chartAt (EuclideanHalfSpace 7) p).open_target
    have h2 : I7 ⁻¹' ((c p).target ∩ (c p).symm ⁻¹' (c q).source) =
        (chartAt (EuclideanHalfSpace 7) p).target ∩
          (chartAt (EuclideanHalfSpace 7) p).symm ⁻¹' (chartAt (EuclideanHalfSpace 7) q).source := by
      ext y; simp [c, extChartAt_target, extChartAt_source, extChartAt]
    rw [h2]
    exact (chartAt (EuclideanHalfSpace 7) p).open_target.inter
      ((chartAt (EuclideanHalfSpace 7) p).continuousOn_symm.isOpen_inter_preimage
        (chartAt (EuclideanHalfSpace 7) p).open_target
        (chartAt (EuclideanHalfSpace 7) q).open_source |> fun h => by
          simpa using h) |> fun h => by
            have := (chartAt (EuclideanHalfSpace 7) p).continuousOn_symm.isOpen_inter_preimage
              (chartAt (EuclideanHalfSpace 7) p).open_target
              (chartAt (EuclideanHalfSpace 7) q).open_source
            exact this
  have hfd_cd : ∀ p q, ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (t p q) (range I7) z) (V p q) := by
    intro p q
    set S := (c p).target ∩ (c p).symm ⁻¹' (c q).source
    obtain ⟨O, hO_open, hO_eq⟩ := hS_open_in_range p S (hS_open p q) (hS_sub_range p q)
    have hS_uniq : UniqueDiffOn ℝ S := by
      rw [hO_eq]
      exact I7.uniqueDiffOn.inter hO_open |> fun h => by
        rw [Set.inter_comm]; exact h
    have hfd_S : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (t p q) S z) S :=
      (contDiffOn_infty_iff_fderivWithin hS_uniq).mp (ht_cd p q) |>.2
    have hfd_eq : EqOn (fun z => fderivWithin ℝ (t p q) (range I7) z)
        (fun z => fderivWithin ℝ (t p q) S z) S := by
      intro z hz
      have hzO : z ∈ O := (hO_eq ▸ hz).1
      rw [hO_eq, Set.inter_comm]
      exact (fderivWithin_inter (hO_open.mem_nhds hzO)).symm
    exact (hfd_S.congr hfd_eq).mono (hV_sub_S p q)
  have hLtr_eq : ∀ p q z, z ∈ V p q → ∀ w,
      Ltr p q z (F p z w) = F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w) := by
    intro p q z hz w
    have hinv := (hF_inv p z hz.1).1
    change F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z (((Ring.inverse (F p z)).comp (F p z)) w)) = _
    rw [hinv]; rfl
  have hLtr_g2 : ∀ p q z, z ∈ V p q →
      ∀ a b r, phi0 (Ltr p q z a) (Ltr p q z b) (Ltr p q z r) = phi0 a b r := by
    intro p q z hz
    obtain ⟨L, hLphi, hLeq⟩ := htrans p q z hz.1 hz.2.1 hz.2.2
    have hEq : (Ltr p q z).toLinearMap = L := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := (hF_bij p z hz.1).2 v
      exact (hLtr_eq p q z hz w).trans (hLeq w).symm
    intro a b r
    have h1 : ∀ u, Ltr p q z u = L u := fun u => congrArg (fun f => f u) hEq
    simp_rw [h1]
    exact hLphi a b r
  refine ⟨U, F, G, hU, hF_cd, hF_bij, ?_, ?_, ?_, ?_⟩
  · intro p q
    have hFq : ContDiffOn ℝ ∞ (fun z => F q (t p q z)) (V p q) :=
      (hF_cd q).comp ((ht_cd p q).mono (hV_sub_S p q)) (fun z hz => hz.2.2)
    have h1 : ContDiffOn ℝ ∞ (fun z => (fderivWithin ℝ (t p q) (range I7) z).comp (Ring.inverse (F p z))) (V p q) :=
      (hfd_cd p q).clm_comp ((hF_inv_cd p).mono (fun z hz => hz.1))
    have hLcd : ContDiffOn ℝ ∞ (Ltr p q) (V p q) := hFq.clm_comp h1
    have hGfun : G p q = fun z => e0ProjCLM + block0Hom (Ltr p q z) :=
      funext fun z => block1CLM_eq (Ltr p q z)
    rw [hGfun]
    exact contDiffOn_const.add (block0Hom.contDiff.comp_contDiffOn hLcd)
  · intro p q z hz1 hz2 hz3
    have hzV : z ∈ V p q := ⟨hz1, hz2, hz3⟩
    have hphi := hLtr_g2 p q z hzV
    have ⟨_, hdot⟩ := g2_subset_so7 (Ltr p q z).toLinearMap hphi
    refine ⟨fun x => block1CLM_norm (Ltr p q z) hdot x, fun w x => ?_⟩
    change block1CLM (Ltr p q z) (octMul (F p z w) x) = _
    rw [block1CLM_octMul (Ltr p q z) hphi (F p z w) x, hLtr_eq p q z hzV w]
  · intro p z hz
    have hVpp : z ∈ V p p := by
      refine ⟨hz, (c p).map_target ((hU p).2.2 hz), ?_⟩
      change c p ((c p).symm z) ∈ U p
      rw [(c p).right_inv ((hU p).2.2 hz)]
      exact hz
    have hfd_id : fderivWithin ℝ (t p p) (range I7) z = ContinuousLinearMap.id ℝ E7 := by
      have hopen := hS_open p p
      obtain ⟨O, hO_open, hO_eq⟩ := hS_open_in_range p
        ((c p).target ∩ (c p).symm ⁻¹' (c p).source) hopen (hS_sub_range p p)
      have hzS : z ∈ (c p).target ∩ (c p).symm ⁻¹' (c p).source := hV_sub_S p p hVpp
      have hzO : z ∈ O := (hO_eq ▸ hzS).1
      have heq : t p p =ᶠ[𝓝[range I7] z] id := by
        filter_upwards [inter_mem_nhdsWithin (range I7) (hO_open.mem_nhds hzO)] with u hu
        have huS : u ∈ (c p).target ∩ (c p).symm ⁻¹' (c p).source := by
          rw [hO_eq]; exact ⟨hu.2, hu.1⟩
        exact (c p).right_inv huS.1
      rw [heq.fderivWithin_eq (by exact (c p).right_inv hzS.1)]
      exact fderivWithin_id (I7.uniqueDiffOn z (hS_sub_range p p hzS))
    have hLpp : Ltr p p z = ContinuousLinearMap.id ℝ E7 := by
      refine ContinuousLinearMap.ext fun w => ?_
      have htz : t p p z = z := (c p).right_inv ((hU p).2.2 hz)
      change F p (t p p z) (fderivWithin ℝ (t p p) (range I7) z (Ring.inverse (F p z) w)) = w
      rw [htz, hfd_id]
      exact congrArg (fun f => f w) (hF_inv p z hz).2
    ext x i
    refine Fin.cases ?_ ?_ i
    · simp [G, block1CLM, cons8]
    · intro k; simp [G, block1CLM, hLpp, cons8, tail7]
  · intro p q r z hz1 hz2 hz3 hz4 hz5 x
    have hVpq : z ∈ V p q := ⟨hz1, hz2, hz3⟩
    have hVpr : z ∈ V p r := ⟨hz1, hz4, hz5⟩
    have hVqr : t p q z ∈ V q r := by
      refine ⟨hz3, ?_, ?_⟩
      · have hsym : (c q).symm (t p q z) = (c p).symm z := (c q).left_inv hz2
        rw [hsym]; exact hz4
      · have hsym : (c q).symm (t p q z) = (c p).symm z := (c q).left_inv hz2
        change c r ((c q).symm (t p q z)) ∈ U r
        rw [hsym]; exact hz5
    have hchain : (fderivWithin ℝ (t q r) (range I7) (t p q z)).comp
        (fderivWithin ℝ (t p q) (range I7) z) = fderivWithin ℝ (t p r) (range I7) z := by
      have hdiff_pq : DifferentiableWithinAt ℝ (t p q) (range I7) z := by
        obtain ⟨O, hO_open, hO_eq⟩ := hS_open_in_range p
          ((c p).target ∩ (c p).symm ⁻¹' (c q).source) (hS_open p q) (hS_sub_range p q)
        have hzS := hV_sub_S p q hVpq
        have hdS := (ht_cd p q).differentiableOn (by simp) z hzS
        refine (hdS.hasFDerivWithinAt.mono_of_mem_nhdsWithin ?_).differentiableWithinAt
        rw [hO_eq, Set.inter_comm]
        exact inter_mem_nhdsWithin (range I7) (hO_open.mem_nhds (hO_eq ▸ hzS).1)
      have hdiff_qr : DifferentiableWithinAt ℝ (t q r) (range I7) (t p q z) := by
        obtain ⟨O, hO_open, hO_eq⟩ := hS_open_in_range q
          ((c q).target ∩ (c q).symm ⁻¹' (c r).source) (hS_open q r) (hS_sub_range q r)
        have hzS := hV_sub_S q r hVqr
        have hdS := (ht_cd q r).differentiableOn (by simp) (t p q z) hzS
        refine (hdS.hasFDerivWithinAt.mono_of_mem_nhdsWithin ?_).differentiableWithinAt
        rw [hO_eq, Set.inter_comm]
        exact inter_mem_nhdsWithin (range I7) (hO_open.mem_nhds (hO_eq ▸ hzS).1)
      have hmaps : MapsTo (t p q) ((c p).target ∩ (c p).symm ⁻¹' (c q).source) (range I7) := by
        intro u hu
        exact extChartAt_target_subset_range q ((c q).map_source hu.2)
      obtain ⟨O, hO_open, hO_eq⟩ := hS_open_in_range p
        ((c p).target ∩ (c p).symm ⁻¹' (c q).source) (hS_open p q) (hS_sub_range p q)
      have hzS := hV_sub_S p q hVpq
      have hcomp_deriv : HasFDerivWithinAt (t q r ∘ t p q)
          ((fderivWithin ℝ (t q r) (range I7) (t p q z)).comp
            (fderivWithin ℝ (t p q) (range I7) z)) (range I7) z := by
        have h1 := hdiff_qr.hasFDerivWithinAt.comp z (hdiff_pq.hasFDerivWithinAt.mono
          (by rw [hO_eq]; exact Set.inter_subset_right)) hmaps
        refine h1.mono_of_mem_nhdsWithin ?_
        rw [hO_eq, Set.inter_comm]
        exact inter_mem_nhdsWithin (range I7) (hO_open.mem_nhds (hO_eq ▸ hzS).1)
      have heq : (t q r ∘ t p q) =ᶠ[𝓝[range I7] z] t p r := by
        filter_upwards [inter_mem_nhdsWithin (range I7) (hO_open.mem_nhds (hO_eq ▸ hzS).1)] with u hu
        have huS : u ∈ (c p).target ∩ (c p).symm ⁻¹' (c q).source := by
          rw [hO_eq]; exact ⟨hu.2, hu.1⟩
        change c r ((c q).symm (c q ((c p).symm u))) = c r ((c p).symm u)
        rw [(c q).left_inv huS.2]
      have hcomp_eq := hcomp_deriv.congr_of_eventuallyEq heq.symm (by
        change c r ((c p).symm z) = c r ((c q).symm (c q ((c p).symm z)))
        rw [(c q).left_inv hz2])
      exact (hcomp_eq.fderivWithin (I7.uniqueDiffOn z (hS_sub_range p q hzS))).symm
    have hLcomp : (Ltr q r (t p q z)).comp (Ltr p q z) = Ltr p r z := by
      refine ContinuousLinearMap.ext fun w => ?_
      have hinvq := (hF_inv q (t p q z) hz3).1
      have hsym : t q r (t p q z) = t p r z := by
        change c r ((c q).symm (c q ((c p).symm z))) = c r ((c p).symm z)
        rw [(c q).left_inv hz2]
      change F r (t q r (t p q z)) (fderivWithin ℝ (t q r) (range I7) (t p q z)
        (((Ring.inverse (F q (t p q z))).comp (F q (t p q z)))
          (fderivWithin ℝ (t p q) (range I7) z (Ring.inverse (F p z) w)))) = _
      rw [hinvq, hsym]
      change F r (t p r z) (((fderivWithin ℝ (t q r) (range I7) (t p q z)).comp
        (fderivWithin ℝ (t p q) (range I7) z)) (Ring.inverse (F p z) w)) = _
      rw [hchain]
      rfl
    ext i; refine Fin.cases ?_ ?_ i
    · simp [G, block1CLM, cons8]
    · intro k
      have ht : tail7 (cons8 (x 0) (Ltr p q z (tail7 x))) = Ltr p q z (tail7 x) := by ext j; rfl
      simp only [G, block1CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, cons8_succ, ht]
      exact congrArg (fun f : E7 →L[ℝ] E7 => f (tail7 x) k) hLcomp

private lemma contDiffOn_gauge_frame
    (U' : Set E7) (g : ℝ → ℝ) (δ : ℝ)
    (H : E8 →L[ℝ] E8) (K : E7 →L[ℝ] E7)
    (sp : E7 → E8) (Fp : E7 → E7 →L[ℝ] E7)
    (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 1 δ))
    (hg_gt : ∀ a ∈ Metric.ball (1 : ℝ) δ, 1 / 2 < g a)
    (hsp_cd : ContDiffOn ℝ ∞ sp U')
    (hFp_cd : ContDiffOn ℝ ∞ Fp U')
    (hmem : ∀ z ∈ U', (H (sp z)) 0 ∈ Metric.ball (1 : ℝ) δ) :
    ContDiffOn ℝ ∞
      (fun z =>
        ((LpolyCLM (g ((H (sp z)) 0))
          (-((4 * (g ((H (sp z)) 0)) ^ 2 - 1)⁻¹ • tail7 (H (sp z))))).comp K).comp (Fp z)) U' := by
  have hst_cd : ContDiffOn ℝ ∞ (fun z => H (sp z)) U' :=
    H.contDiff.comp_contDiffOn hsp_cd
  have hst0_cd : ContDiffOn ℝ ∞ (fun z => (H (sp z)) 0) U' :=
    (EuclideanSpace.proj (0 : Fin 8) : E8 →L[ℝ] ℝ).contDiff.comp_contDiffOn hst_cd
  have hcfn_cd : ContDiffOn ℝ ∞ (fun z => g ((H (sp z)) 0)) U' :=
    hg_cd.comp hst0_cd hmem
  have htail_eq : (fun z => tail7 (H (sp z))) =
      fun z => ∑ k : Fin 7, ((H (sp z)) k.succ) • e7 k := by
    funext z; ext j
    rw [tail7_apply, e7_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, e7_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have htail_cd : ContDiffOn ℝ ∞ (fun z => tail7 (H (sp z))) U' := by
    rw [htail_eq]
    exact ContDiffOn.sum fun k _ =>
      ((EuclideanSpace.proj k.succ : E8 →L[ℝ] ℝ).contDiff.comp_contDiffOn hst_cd).smul contDiffOn_const
  have hvfn_cd : ContDiffOn ℝ ∞
      (fun z => (4 * (g ((H (sp z)) 0)) ^ 2 - 1)⁻¹ • tail7 (H (sp z))) U' := by
    have hden_cd : ContDiffOn ℝ ∞ (fun z => 4 * (g ((H (sp z)) 0)) ^ 2 - 1) U' :=
      (contDiffOn_const.mul (hcfn_cd.pow 2)).sub contDiffOn_const
    have hden_ne : ∀ z ∈ U', 4 * (g ((H (sp z)) 0)) ^ 2 - 1 ≠ 0 := fun z hz =>
      ne_of_gt (by nlinarith [hg_gt ((H (sp z)) 0) (hmem z hz)])
    exact (hden_cd.inv hden_ne).smul htail_cd
  have hpoly : ContDiffOn ℝ ∞
      (fun z => LpolyCLM (g ((H (sp z)) 0))
        (-((4 * (g ((H (sp z)) 0)) ^ 2 - 1)⁻¹ • tail7 (H (sp z))))) U' :=
    contDiffOn_LpolyCLM_comp hcfn_cd hvfn_cd.neg
  have h1 : ContDiffOn ℝ ∞
      (fun z => (LpolyCLM (g ((H (sp z)) 0))
        (-((4 * (g ((H (sp z)) 0)) ^ 2 - 1)⁻¹ • tail7 (H (sp z))))).comp K) U' :=
    contDiffOn_clm_comp_E7 hpoly contDiffOn_const
  exact contDiffOn_clm_comp_E7 h1 hFp_cd

/-- Every smooth Spin(7) 7-manifold with boundary carrying a smooth global unit spinor section
canonically carries a smooth G2-structure. -/
lemma spin7_section_to_g2
    (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 7) W]
    [IsManifold (𝓡∂ 7) ∞ W]
    (U : W → Set E7) (F : W → E7 → E7 →L[ℝ] E7) (G : W → W → E7 → E8 →L[ℝ] E8)
    (s : W → E7 → E8)
    (hU : ∀ p, IsOpen ((𝓡∂ 7) ⁻¹' U p) ∧ extChartAt (𝓡∂ 7) p p ∈ U p ∧ U p ⊆ (extChartAt (𝓡∂ 7) p).target)
    (hF_cd : ∀ p, ContDiffOn ℝ ∞ (F p) (U p))
    (hF_bij : ∀ p z, z ∈ U p → Bijective (F p z))
    (hG_eq : ∀ p q z, z ∈ U p → (extChartAt (𝓡∂ 7) p).symm z ∈ (extChartAt (𝓡∂ 7) q).source →
      extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z) ∈ U q →
      (∀ x : E8, ‖G p q z x‖ = ‖x‖) ∧
      ∀ (w : E7) (x : E8),
        G p q z (octMul (F p z w) x) =
          octMul (F q (extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z))
            (fderivWithin ℝ (fun u => extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm u))
              (range (𝓡∂ 7)) z w)) (G p q z x))
    (hs_cd : ∀ p, ContDiffOn ℝ ∞ (s p) (U p))
    (hs_norm : ∀ p z, z ∈ U p → ‖s p z‖ = 1)
    (hs_compat : ∀ p q z, z ∈ U p → (extChartAt (𝓡∂ 7) p).symm z ∈ (extChartAt (𝓡∂ 7) q).source →
      extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z) ∈ U q →
      G p q z (s p z) = s q (extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z))) :
    let I7 := 𝓡∂ 7; let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    ∃ (U' : W → Set E7) (F' : W → E7 → E7 →L[ℝ] E7),
      (∀ p, IsOpen (I7 ⁻¹' U' p) ∧ c p p ∈ U' p ∧ U' p ⊆ (c p).target) ∧
      (∀ p, ContDiffOn ℝ ∞ (F' p) (U' p)) ∧ (∀ p z, z ∈ U' p → Bijective (F' p z)) ∧
      (∀ p q z, z ∈ U' p → (c p).symm z ∈ (c q).source → t p q z ∈ U' q →
        ∃ L : E7 →ₗ[ℝ] E7, (∀ a b r, phi0 (L a) (L b) (L r) = phi0 a b r) ∧
          ∀ w, L (F' p z w) = F' q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w)) := by
  intro I7 c t
  obtain ⟨g, δ, hδ, hg_cd, hg_prop⟩ := exists_smooth_cube_root_near_one
  have hconst : ∀ p : W,
      ∃ (H : E8 →L[ℝ] E8) (Hinv : E8 →L[ℝ] E8) (K : E7 →L[ℝ] E7) (Kinv : E7 →L[ℝ] E7),
        H (s p (c p p)) = e8 0 ∧
        (∀ x, Hinv (H x) = x) ∧ (∀ x, H (Hinv x) = x) ∧
        (∀ v, Kinv (K v) = v) ∧ (∀ v, K (Kinv v) = v) ∧
        (∀ x, ‖H x‖ = ‖x‖) ∧ (∀ x, ‖Hinv x‖ = ‖x‖) ∧
        (∀ v x, H (octMul v x) = octMul (K v) (H x)) ∧
        (∀ v x, Hinv (octMul v x) = octMul (Kinv v) (Hinv x)) :=
    fun p => exists_const_spin7_to_e0 (s p (c p p)) (hs_norm p (c p p) (hU p).2.1)
  let H (p : W) := (hconst p).choose
  let Hinv (p : W) := (hconst p).choose_spec.choose
  let K (p : W) := (hconst p).choose_spec.choose_spec.choose
  let Kinv (p : W) := (hconst p).choose_spec.choose_spec.choose_spec.choose
  have hHK : ∀ p,
      H p (s p (c p p)) = e8 0 ∧
      (∀ x, Hinv p (H p x) = x) ∧ (∀ x, H p (Hinv p x) = x) ∧
      (∀ v, Kinv p (K p v) = v) ∧ (∀ v, K p (Kinv p v) = v) ∧
      (∀ x, ‖H p x‖ = ‖x‖) ∧ (∀ x, ‖Hinv p x‖ = ‖x‖) ∧
      (∀ v x, H p (octMul v x) = octMul (K p v) (H p x)) ∧
      (∀ v x, Hinv p (octMul v x) = octMul (Kinv p v) (Hinv p x)) :=
    fun p => (hconst p).choose_spec.choose_spec.choose_spec.choose_spec
  let st (p : W) (z : E7) : E8 := H p (s p z)
  let U' (p : W) : Set E7 := U p ∩ {z | (st p z) 0 ∈ Metric.ball (1 : ℝ) δ}
  let cfn (p : W) (z : E7) : ℝ := g ((st p z) 0)
  let vfn (p : W) (z : E7) : E7 := (4 * (cfn p z) ^ 2 - 1)⁻¹ • tail7 (st p z)
  let Gloc (p : W) (z : E7) : E8 →L[ℝ] E8 := (GpolyCLM (cfn p z) (-vfn p z)).comp (H p)
  let GlocInv (p : W) (z : E7) : E8 →L[ℝ] E8 := (Hinv p).comp (GpolyCLM (cfn p z) (vfn p z))
  let Lloc (p : W) (z : E7) : E7 →L[ℝ] E7 := (LpolyCLM (cfn p z) (-vfn p z)).comp (K p)
  let LlocInv (p : W) (z : E7) : E7 →L[ℝ] E7 := (Kinv p).comp (LpolyCLM (cfn p z) (vfn p z))
  let F' (p : W) (z : E7) : E7 →L[ℝ] E7 := (Lloc p z).comp (F p z)
  have hcv_sq : ∀ p z, z ∈ U' p → cfn p z ^ 2 + dot7 (vfn p z) (vfn p z) = 1 := by
    intro p z hz
    have hnorm : ‖st p z‖ = 1 := by rw [(hHK p).2.2.2.2.2.1]; exact hs_norm p z hz.1
    have hsq : (st p z) 0 ^ 2 + dot7 (tail7 (st p z)) (tail7 (st p z)) = 1 := by
      have h := congrArg (fun r => r ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
      simpa only [dot7, tail7_apply, sq] using h
    have ⟨hcgt, hfc⟩ := hg_prop ((st p z) 0) hz.2
    have hden_ne : 4 * (cfn p z) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
    have hdot : dot7 (vfn p z) (vfn p z) =
        (4 * (cfn p z) ^ 2 - 1)⁻¹ ^ 2 * dot7 (tail7 (st p z)) (tail7 (st p z)) := by
      simp only [vfn, dot7_smul_left, dot7_smul_right]; ring
    rw [hdot]
    have hfac : dot7 (tail7 (st p z)) (tail7 (st p z)) =
        (1 - (cfn p z) ^ 2) * (4 * (cfn p z) ^ 2 - 1) ^ 2 := by
      have hfc' : 4 * (cfn p z) ^ 3 - 3 * cfn p z = (st p z) 0 := hfc
      have hpoly_id : (4 * (cfn p z) ^ 3 - 3 * cfn p z) ^ 2 +
          (1 - (cfn p z) ^ 2) * (4 * (cfn p z) ^ 2 - 1) ^ 2 = 1 := by ring
      rw [hfc'] at hpoly_id
      linarith
    rw [hfac, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hden_ne, one_pow, mul_one]; ring
  have hcv_neg_sq : ∀ p z, z ∈ U' p → cfn p z ^ 2 + dot7 (-vfn p z) (-vfn p z) = 1 := by
    intro p z hz
    simpa only [dot7_neg_left, dot7_neg_right, neg_neg] using hcv_sq p z hz
  have hGloc_s : ∀ p z, z ∈ U' p → Gloc p z (s p z) = e8 0 := by
    intro p z hz
    have hsq := hcv_sq p z hz
    have ⟨hcgt, hfc⟩ := hg_prop ((st p z) 0) hz.2
    have hden_ne : 4 * (cfn p z) ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
    have hGe0 : GpolyCLM (cfn p z) (vfn p z) (e8 0) = st p z := by
      rw [GpolyCLM_e0]
      ext i; refine Fin.cases ?_ ?_ i
      · simp only [cons8_zero]
        have hfc' : 4 * (cfn p z) ^ 3 - 3 * cfn p z = (st p z) 0 := hfc
        nlinarith [hsq, hfc']
      · intro k
        simp only [cons8_succ, PiLp.smul_apply, smul_eq_mul, vfn, tail7_apply]
        have h3 : 3 * (cfn p z) ^ 2 - dot7 (vfn p z) (vfn p z) = 4 * (cfn p z) ^ 2 - 1 := by
          linarith [hsq]
        rw [h3]; field_simp [hden_ne]
    change GpolyCLM (cfn p z) (-vfn p z) (st p z) = e8 0
    rw [← hGe0]
    exact GpolyCLM_inv (cfn p z) (vfn p z) hsq (e8 0)
  have hGlocInv_e0 : ∀ p z, z ∈ U' p → GlocInv p z (e8 0) = s p z := by
    intro p z hz
    have h1 := hGloc_s p z hz
    change Hinv p (GpolyCLM (cfn p z) (vfn p z) (e8 0)) = s p z
    rw [← h1]
    change Hinv p (GpolyCLM (cfn p z) (vfn p z) (GpolyCLM (cfn p z) (-vfn p z) (H p (s p z)))) = s p z
    have hinv := GpolyCLM_inv (cfn p z) (-vfn p z) (hcv_neg_sq p z hz) (H p (s p z))
    simp only [neg_neg] at hinv
    rw [hinv, (hHK p).2.1]
  refine ⟨U', F', ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, (Set.inter_subset_left).trans (hU p).2.2⟩
    · have hcont : ContinuousOn (fun y : EuclideanHalfSpace 7 => (st p (I7 y)) 0) (I7 ⁻¹' U p) := by
        have h1 : ContinuousOn (fun z => (st p z) 0) (U p) :=
          ((EuclideanSpace.proj (0 : Fin 8)).continuous.comp (H p).continuous).comp_continuousOn
            (hs_cd p).continuousOn
        exact h1.comp I7.continuous.continuousOn (fun y hy => hy)
      have hpre : I7 ⁻¹' U' p = (I7 ⁻¹' U p) ∩ (fun y => (st p (I7 y)) 0) ⁻¹' Metric.ball 1 δ := rfl
      rw [hpre]
      exact hcont.isOpen_inter_preimage (hU p).1 Metric.isOpen_ball
    · refine ⟨(hU p).2.1, ?_⟩
      change (H p (s p (c p p))) 0 ∈ Metric.ball (1 : ℝ) δ
      rw [(hHK p).1, e8_apply, if_pos rfl]
      exact Metric.mem_ball_self hδ
  · intro p
    exact contDiffOn_gauge_frame (U' p) g δ (H p) (K p) (s p) (F p)
      hg_cd (fun a ha => (hg_prop a ha).1) ((hs_cd p).mono Set.inter_subset_left)
      ((hF_cd p).mono Set.inter_subset_left) (fun z hz => hz.2)
  · intro p z hz
    have hLbij : Bijective (Lloc p z) := by
      refine ⟨Function.LeftInverse.injective (g := LlocInv p z) fun v => ?_,
        Function.RightInverse.surjective (g := LlocInv p z) fun v => ?_⟩
      · change Kinv p (LpolyCLM (cfn p z) (vfn p z) (LpolyCLM (cfn p z) (-vfn p z) (K p v))) = v
        have hinv := LpolyCLM_inv (cfn p z) (-vfn p z) (hcv_neg_sq p z hz) (K p v)
        simp only [neg_neg] at hinv
        rw [hinv, (hHK p).2.2.2.1]
      · change LpolyCLM (cfn p z) (-vfn p z) (K p (Kinv p (LpolyCLM (cfn p z) (vfn p z) v))) = v
        rw [(hHK p).2.2.2.2.1]
        exact LpolyCLM_inv (cfn p z) (vfn p z) (hcv_sq p z hz) v
    exact hLbij.comp (hF_bij p z hz.1)
  · intro p q z hzp hzq_src hzq
    have hGpq := hG_eq p q z hzp.1 hzq_src hzq.1
    let G' : E8 →L[ℝ] E8 := (Gloc q (t p q z)).comp ((G p q z).comp (GlocInv p z))
    let Fpinv : E7 →L[ℝ] E7 := Ring.inverse (F p z)
    have hFp_inv : (F p z).comp Fpinv = ContinuousLinearMap.id ℝ E7 ∧
        Fpinv.comp (F p z) = ContinuousLinearMap.id ℝ E7 := by
      have hu := clm_isUnit_of_bijective (F p z) (hF_bij p z hzp.1)
      exact ⟨Ring.mul_inverse_cancel (F p z) hu, Ring.inverse_mul_cancel (F p z) hu⟩
    let L' : E7 →L[ℝ] E7 :=
      (F' q (t p q z)).comp ((fderivWithin ℝ (t p q) (range I7) z).comp
        (Fpinv.comp (LlocInv p z)))
    have hL'eq : ∀ w, L' (F' p z w) = F' q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w) := by
      intro w
      have hlinv : LlocInv p z (Lloc p z (F p z w)) = F p z w := by
        change Kinv p (LpolyCLM (cfn p z) (vfn p z) (LpolyCLM (cfn p z) (-vfn p z) (K p (F p z w)))) = _
        have hinv := LpolyCLM_inv (cfn p z) (-vfn p z) (hcv_neg_sq p z hzp) (K p (F p z w))
        simp only [neg_neg] at hinv
        rw [hinv, (hHK p).2.2.2.1]
      change F' q (t p q z) (fderivWithin ℝ (t p q) (range I7) z
        (Fpinv (LlocInv p z (Lloc p z (F p z w))))) = _
      rw [hlinv]
      have h2 : Fpinv (F p z w) = w := congrArg (fun f => f w) hFp_inv.2
      rw [h2]
    have hG'0 : G' (e8 0) = e8 0 := by
      change Gloc q (t p q z) (G p q z (GlocInv p z (e8 0))) = e8 0
      rw [hGlocInv_e0 p z hzp, hs_compat p q z hzp.1 hzq_src hzq.1, hGloc_s q (t p q z) hzq]
    have hG'norm : ∀ x, ‖G' x‖ = ‖x‖ := by
      intro x
      change ‖GpolyCLM (cfn q (t p q z)) (-vfn q (t p q z))
        (H q (G p q z (Hinv p (GpolyCLM (cfn p z) (vfn p z) x))))‖ = ‖x‖
      rw [GpolyCLM_norm _ _ (hcv_neg_sq q (t p q z) hzq), (hHK q).2.2.2.2.2.1,
        hGpq.1, (hHK p).2.2.2.2.2.2.1, GpolyCLM_norm _ _ (hcv_sq p z hzp)]
    have hG'eq : ∀ (v : E7) (x : E8), G' (octMul v x) = octMul (L' v) (G' x) := by
      intro v x
      -- Write v = F' p z w using bijectivity of F' p z
      have hF'bij : Bijective (F' p z) := by
        have hLbij : Bijective (Lloc p z) := by
          refine ⟨Function.LeftInverse.injective (g := LlocInv p z) fun u => ?_,
            Function.RightInverse.surjective (g := LlocInv p z) fun u => ?_⟩
          · change Kinv p (LpolyCLM (cfn p z) (vfn p z) (LpolyCLM (cfn p z) (-vfn p z) (K p u))) = u
            have hinv := LpolyCLM_inv (cfn p z) (-vfn p z) (hcv_neg_sq p z hzp) (K p u)
            simp only [neg_neg] at hinv; rw [hinv, (hHK p).2.2.2.1]
          · change LpolyCLM (cfn p z) (-vfn p z) (K p (Kinv p (LpolyCLM (cfn p z) (vfn p z) u))) = u
            rw [(hHK p).2.2.2.2.1]; exact LpolyCLM_inv (cfn p z) (vfn p z) (hcv_sq p z hzp) u
        exact hLbij.comp (hF_bij p z hzp.1)
      obtain ⟨w, rfl⟩ := hF'bij.2 v
      rw [hL'eq w]
      have h1 : GlocInv p z (octMul (F' p z w) x) = octMul (F p z w) (GlocInv p z x) := by
        change Hinv p (GpolyCLM (cfn p z) (vfn p z) (octMul (Lloc p z (F p z w)) x)) = _
        rw [GpolyCLM_octMul _ _ (hcv_sq p z hzp), (hHK p).2.2.2.2.2.2.2.2]
        have hlinv : Kinv p (LpolyCLM (cfn p z) (vfn p z) (Lloc p z (F p z w))) = F p z w := by
          change Kinv p (LpolyCLM (cfn p z) (vfn p z) (LpolyCLM (cfn p z) (-vfn p z) (K p (F p z w)))) = _
          have hinv := LpolyCLM_inv (cfn p z) (-vfn p z) (hcv_neg_sq p z hzp) (K p (F p z w))
          simp only [neg_neg] at hinv; rw [hinv, (hHK p).2.2.2.1]
        rw [hlinv]; rfl
      have h2 : G p q z (octMul (F p z w) (GlocInv p z x)) =
          octMul (F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w)) (G p q z (GlocInv p z x)) :=
        hGpq.2 w (GlocInv p z x)
      have h3 : ∀ (u : E7) (y : E8),
          Gloc q (t p q z) (octMul u y) = octMul (Lloc q (t p q z) u) (Gloc q (t p q z) y) := by
        intro u y
        change GpolyCLM (cfn q (t p q z)) (-vfn q (t p q z)) (H q (octMul u y)) = _
        rw [(hHK q).2.2.2.2.2.2.2.1, GpolyCLM_octMul _ _ (hcv_neg_sq q (t p q z) hzq)]
        rfl
      change Gloc q (t p q z) (G p q z (GlocInv p z (octMul (F' p z w) x))) = _
      rw [h1, h2, h3]
      rfl
    exact ⟨L'.toLinearMap, spin7_stab_to_g2_alg G' L'.toLinearMap hG'0 hG'norm hG'eq, hL'eq⟩

end Helpers

/-! Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 M N tM cM tN cN h K tK scK f hM6 hN6 hK3
  dsimp only [H1, H2, H3] at h1 h2 h3
  rcases hM6 with ⟨mM, kM, hM, sM, scM, QM, tQM, cQM, eQM, mQM, g2QM⟩
  rcases hN6 with ⟨mN, kN, hN, sN, scN, QN, tQN, cQN, eQN, mQN, g2QN⟩
  letI := tM; letI := cM; letI := tN; letI := cN; letI := tK; haveI := scK
  haveI := mM; haveI := kM; haveI := hM; haveI := sM; haveI := scM
  haveI := mN; haveI := kN; haveI := hN; haveI := sN; haveI := scN
  letI := tQM; letI := cQM; haveI := mQM
  letI := tQN; letI := cQN; haveI := mQN
  have hSpinM0 := g2_to_spin7 QM g2QM
  have hSpinN0 := g2_to_spin7 QN g2QN
  have hSpinM : let E7 := EuclideanSpace ℝ (Fin 7); let E8 := EuclideanSpace ℝ (Fin 8); let I7 := 𝓡∂ 7
      let c := extChartAt I7; let t p q u := c q ((c p).symm u)
      ∃ (U : QM → Set E7) (F : QM → E7 → E7 →L[ℝ] E7) (G : QM → QM → E7 → E8 →L[ℝ] E8),
        let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
        (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target ∧ ContDiffOn ℝ ∞ (F p) (U p) ∧
          ∀ z ∈ U p, Bijective (F p z)) ∧
        ∀ p q, ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q, (∀ x, ‖G p q z x‖ = ‖x‖) ∧
          (∀ w x, G p q z (octMul (F p z w) x) =
            octMul (F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w)) (G p q z x)) ∧
          ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (G p q z x) = G p r z x := by
    rcases hSpinM0 with ⟨U, F, G, a1, a2, a3, a4, a5, _, a7⟩
    exact ⟨U, F, G,
      fun p => ⟨(a1 p).1, (a1 p).2.1, (a1 p).2.2, a2 p, fun z hz => a3 p z hz⟩,
      fun p q => ⟨a4 p q, fun z hz => ⟨(a5 p q z hz.1 hz.2.1 hz.2.2).1,
        (a5 p q z hz.1 hz.2.1 hz.2.2).2,
        fun r hzr => a7 p q r z hz.1 hz.2.1 hz.2.2 hzr.2.1 hzr.2.2⟩⟩⟩
  have hSpinN : let E7 := EuclideanSpace ℝ (Fin 7); let E8 := EuclideanSpace ℝ (Fin 8); let I7 := 𝓡∂ 7
      let c := extChartAt I7; let t p q u := c q ((c p).symm u)
      ∃ (U : QN → Set E7) (F : QN → E7 → E7 →L[ℝ] E7) (G : QN → QN → E7 → E8 →L[ℝ] E8),
        let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
        (∀ p, IsOpen (I7 ⁻¹' U p) ∧ c p p ∈ U p ∧ U p ⊆ (c p).target ∧ ContDiffOn ℝ ∞ (F p) (U p) ∧
          ∀ z ∈ U p, Bijective (F p z)) ∧
        ∀ p q, ContDiffOn ℝ ∞ (G p q) (V p q) ∧ ∀ z ∈ V p q, (∀ x, ‖G p q z x‖ = ‖x‖) ∧
          (∀ w x, G p q z (octMul (F p z w) x) =
            octMul (F q (t p q z) (fderivWithin ℝ (t p q) (range I7) z w)) (G p q z x)) ∧
          ∀ r, z ∈ V p r → ∀ x, G q r (t p q z) (G p q z x) = G p r z x := by
    rcases hSpinN0 with ⟨U, F, G, a1, a2, a3, a4, a5, _, a7⟩
    exact ⟨U, F, G,
      fun p => ⟨(a1 p).1, (a1 p).2.1, (a1 p).2.2, a2 p, fun z hz => a3 p z hz⟩,
      fun p q => ⟨a4 p q, fun z hz => ⟨(a5 p q z hz.1 hz.2.1 hz.2.2).1,
        (a5 p q z hz.1 hz.2.1 hz.2.2).2,
        fun r hzr => a7 p q r z hz.1 hz.2.1 hz.2.2 hzr.2.1 hzr.2.2⟩⟩⟩
  obtain ⟨P, tP, scP, ι, hP3, hιIso, hPuniv⟩ := h2 M
  letI := tP; haveI := scP
  obtain ⟨g, hg⟩ := hPuniv K f hK3
  have hCob := h3 M N h P ι ⟨mM, ⟨kM, hM, sM⟩, scM, QM, tQM, cQM, eQM, mQM, hSpinM⟩
    ⟨mN, ⟨kN, hN, sN⟩, scN, QN, tQN, cQN, eQN, mQN, hSpinN⟩ hP3 hιIso
  rcases hCob with ⟨W, tW, cW, U₀, U₁, c₀, c₁, Fp, mW, ⟨kW, hW, sW⟩, hSpinW, hdisj, hbd, hhom0, hhom1⟩
  letI := tW; letI := cW; haveI := mW; haveI := kW; haveI := hW; haveI := sW
  rcases hSpinW with ⟨UW, FW, GW, hUW1, hUW2⟩
  have hGid : ∀ p z, z ∈ UW p → GW p p z = ContinuousLinearMap.id ℝ E8 := by
    intro p z hz
    have htz : extChartAt (𝓡∂ 7) p ((extChartAt (𝓡∂ 7) p).symm z) = z :=
      (extChartAt (𝓡∂ 7) p).right_inv ((hUW1 p).2.2.1 hz)
    have hVpp : z ∈ {u | u ∈ UW p ∧ (extChartAt (𝓡∂ 7) p).symm u ∈ (extChartAt (𝓡∂ 7) p).source ∧
        extChartAt (𝓡∂ 7) p ((extChartAt (𝓡∂ 7) p).symm u) ∈ UW p} :=
      ⟨hz, (extChartAt (𝓡∂ 7) p).map_target ((hUW1 p).2.2.1 hz), htz.symm ▸ hz⟩
    have h2 := (hUW2 p p).2 z hVpp
    refine ContinuousLinearMap.ext fun x => ?_
    have hcocy : GW p p z (GW p p z x) = GW p p z x := by
      have hc := h2.2.2 p hVpp x
      rwa [htz] at hc
    have hd := h2.1 (GW p p z x - x)
    rw [map_sub, hcocy, sub_self, norm_zero] at hd
    exact sub_eq_zero.mp (norm_eq_zero.mp hd.symm)
  obtain ⟨s, hs1, hs_compat⟩ := h1 W UW FW GW
    (fun p => ⟨(hUW1 p).1, (hUW1 p).2.1, (hUW1 p).2.2.1, (hUW1 p).2.2.2.1,
      fun z hz => ⟨(hUW1 p).2.2.2.2 z hz, hGid p z hz⟩⟩) hUW2
  have hG2W := spin7_section_to_g2 W UW FW GW s
    (fun p => ⟨(hUW1 p).1, (hUW1 p).2.1, (hUW1 p).2.2.1⟩)
    (fun p => (hUW1 p).2.2.2.1)
    (fun p z hz => (hUW1 p).2.2.2.2 z hz)
    (fun p q z hz1 hz2 hz3 => ⟨((hUW2 p q).2 z ⟨hz1, hz2, hz3⟩).1, ((hUW2 p q).2 z ⟨hz1, hz2, hz3⟩).2.1⟩)
    (fun p => (hs1 p).1)
    (fun p z hz => (hs1 p).2 z hz)
    (fun p q z hz1 hz2 hz3 => hs_compat p q z ⟨hz1, hz2, hz3⟩)
  let F : C(W, K) := g.comp Fp
  let b₀ : C(M, W) := ⟨fun x => (c₀ (x, 0)).1, by fun_prop⟩
  let b₁ : C(N, W) := ⟨fun y => (c₁ (y, 0)).1, by fun_prop⟩
  have hF0 : (F.comp b₀).Homotopic f := by
    have hcomp : F.comp b₀ = g.comp (Fp.comp b₀) := rfl
    rw [hcomp]
    exact (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g) hhom0).trans hg
  have hF1 : (F.comp b₁).Homotopic (f.comp ⟨h.symm, by fun_prop⟩) := by
    have hcomp : F.comp b₁ = g.comp (Fp.comp b₁) := rfl
    rw [hcomp]
    have hstep1 : (g.comp (Fp.comp b₁)).Homotopic (g.comp (ι.comp ⟨h.symm, by fun_prop⟩)) :=
      ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g) hhom1
    have hstep2 : (g.comp (ι.comp ⟨h.symm, by fun_prop⟩)).Homotopic (f.comp ⟨h.symm, by fun_prop⟩) := by
      have hassoc : g.comp (ι.comp ⟨h.symm, by fun_prop⟩) = (g.comp ι).comp ⟨h.symm, by fun_prop⟩ := rfl
      rw [hassoc]
      exact ContinuousMap.Homotopic.comp hg (ContinuousMap.Homotopic.refl _)
    exact hstep1.trans hstep2
  exact ⟨W, tW, cW, U₀, U₁, c₀, c₁, F, mW, kW, hW, sW, hG2W, hdisj, hbd, hF0, hF1⟩

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
