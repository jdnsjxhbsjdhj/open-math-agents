import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-
Proof of H2 of sub-reduction H2.R1:
Given simple-eigenvalue Gram rigidity on im(R u), orthogonal deflation onto the rank-4
eigenspace im(Q u) yields negative-block rigidity on im(P u), polynomial kernel transfer,
and cube-vanishing (J_C(z))^3 = 0 for every complex null vector z.

Credit: @bigdegenenergy
-/

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2

open scoped BigOperators ComplexOrder
open Matrix Topology Filter
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.K
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.K.B
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.OQ
  (mext trans minor9 rk_idem rank_lowerC sdC rn iso_sq cexp cone2 dec two_ker mem_two
   dpn nn nz adjL rank0 mvm shift3)

private abbrev M16 := Matrix (Fin 16) (Fin 16) ℝ
private abbrev V16 := Fin 16 → ℝ
private abbrev VC := Fin 16 → ℂ
private abbrev MC := Matrix (Fin 16) (Fin 16) ℂ

private lemma hTs (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (r : ℝ) (v : V16) :
    T (r • v) (r • v) = (r * r) • T v v := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

private lemma hnn (r : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : (r • v) ⬝ᵥ (r • v) = r * r := by
  rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

private def Lm (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (u : V16) : V16 →ₗ[ℝ] M16 where
  toFun w := Matrix.of fun i j => 2 * (T u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by
    ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by
    ext i j
    simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private lemma Lspec (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (u w y : V16) :
    Lm T u w *ᵥ y = (2 : ℝ) • (T u y *ᵥ w) := by
  have e : T u y = ∑ i, y i • T u (Pi.single i 1) := by
    have : y = ∑ j, y j • (Pi.single j 1 : V16) := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul]
  rw [e]
  ext i
  simp only [sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

private def TR (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (R : Type) [CommRing R] [Algebra ℝ R] :
    (Fin 16 → R) →ₗ[R] (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R :=
  LinearMap.mk₂ R
    (fun u v => Matrix.of fun l m =>
      ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m))
    (fun u u' v => by
      ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc])
    (fun u v v' => by
      ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib])
    (fun c u v => by
      ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring)

private lemma TRa (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (R : Type) [CommRing R] [Algebra ℝ R]
    (u v : Fin 16 → R) (l m) :
    TR T R u v l m =
      ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m) := rfl

private lemma TRn (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) {R S : Type} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) (l m) :
    φ (TR T R u v l m) = TR T S (φ ∘ u) (φ ∘ v) l m := by
  simp only [TRa, map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

private lemma TRr (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (u v : V16) : TR T ℝ u v = T u v := by
  ext l m
  have e : ∀ y : V16, y = ∑ j, y j • (Pi.single j 1 : V16) := fun y => by
    funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e u, e v]
  simp only [TRa, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

private lemma mvn (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) {R S : Type} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v z : Fin 16 → R) :
    φ ∘ (TR T R u v *ᵥ z) = TR T S (φ ∘ u) (φ ∘ v) *ᵥ (φ ∘ z) := by
  ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, TRn]

private structure Tr (a b c : ℝ) (J P Q R : M16) : Prop where
  s1 : P.transpose = P
  s2 : Q.transpose = Q
  s3 : R.transpose = R
  i1 : P * P = P
  i2 : Q * Q = Q
  i3 : R * R = R
  o12 : P * Q = 0
  o21 : Q * P = 0
  o13 : P * R = 0
  o31 : R * P = 0
  o23 : Q * R = 0
  o32 : R * Q = 0
  hJ : J = a • P + b • Q + c • R

private def HH (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w z : V16) : V16 :=
  Lm T u w *ᵥ ((Lm T u w).transpose *ᵥ z) - (a * (w ⬝ᵥ w)) • (T u u *ᵥ z)

private def HP (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) : V16 :=
  Lm T u w *ᵥ ((Lm T u w').transpose *ᵥ z) + Lm T u w' *ᵥ ((Lm T u w).transpose *ᵥ z) -
    (2 * a * (w ⬝ᵥ w')) • (T u u *ᵥ z)

private lemma HHp (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) (t : ℝ) :
    HH T a u (w + t • w') z = HH T a u w z + t • HP T a u w w' z + (t * t) • HH T a u w' z := by
  simp only [HH, HP, map_add, map_smul, transpose_add, transpose_smul, add_mulVec, mulVec_add,
    smul_mulVec, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm w' w]
  module

private lemma HPc (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) :
    HP T a u w w' z = HP T a u w' w z := by
  simp only [HP, dotProduct_comm w' w]; abel

private structure D3 (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ)
    (P Q R : V16 → M16) : Prop where
  ha : a < 0
  hb : 0 < b
  hc : 0 < c
  bc : b ≠ c
  pq : p + q + r = 8
  hp5 : p ≤ 5
  hq4 : q ≤ 4
  hr5 : r ≤ 5
  hs : ∀ u v, T u v = T v u
  ht : ∀ u v, (T u v).transpose = T u v
  hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v
  tr : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u)
  t1 : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)
  t2 : ∀ u : V16, u ⬝ᵥ u = 1 → (Q u).trace = (q : ℝ)
  t3 : ∀ u : V16, u ⬝ᵥ u = 1 → (R u).trace = (r : ℝ)
  k0 : ∀ u : V16, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0
  rigR : ∀ u : V16, u ⬝ᵥ u = 1 → ∀ w : V16, (T u u).mulVec w = 0 →
    ∀ z : V16, (R u).mulVec z = z → HH T c u w z = 0

namespace Tr
variable {a b c : ℝ} {J P Q R : M16} (t : Tr a b c J P Q R)
include t

private lemma NA : (P + Q + R) * J = J := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.i3,
    t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
private lemma AN : J * (P + Q + R) = J := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, t.i1, t.i2, t.i3,
    t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
private lemma AG (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    J * (a⁻¹ • P + b⁻¹ • Q + c⁻¹ • R) = P + Q + R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc,
    inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, one_smul]
private lemma GA (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a⁻¹ • P + b⁻¹ • Q + c⁻¹ • R) * J = P + Q + R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc,
    inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, one_smul]
private lemma Nt : (P + Q + R).transpose = P + Q + R := by
  rw [transpose_add, transpose_add, t.s1, t.s2, t.s3]
private lemma NN : (P + Q + R) * (P + Q + R) = P + Q + R := by
  simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31,
    t.o23, t.o32, add_zero, zero_add]
private lemma JP : J * P = a • P := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i1, t.o21, t.o31, smul_zero, add_zero]
private lemma JR : J * R = c • R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i3, t.o13, t.o23, smul_zero, zero_add]
private lemma gap : J * J - a • J = (b * (b - a)) • Q + (c * (c - a)) • R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  module
private lemma cub : J * ((J - b • 1) * (J - c • 1)) = (a * (a - b) * (a - c)) • P := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3,
    t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  module
omit t in
private lemma sqf {X : M16} (h1 : X.transpose = X) (h2 : X * X = X) (z : V16) :
    X *ᵥ z ⬝ᵥ z = X *ᵥ z ⬝ᵥ X *ᵥ z := by
  conv_lhs => rw [← h2, ← mulVec_mulVec, sym_dot h1]
private lemma split (z : V16) :
    J *ᵥ z ⬝ᵥ z = a * (P *ᵥ z ⬝ᵥ P *ᵥ z) + b * (Q *ᵥ z ⬝ᵥ Q *ᵥ z) + c * (R *ᵥ z ⬝ᵥ R *ᵥ z) := by
  rw [t.hJ]; simp only [add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul,
    sqf t.s1 t.i1, sqf t.s2 t.i2, sqf t.s3 t.i3]
private lemma rk (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : (P + Q + R).trace = n) :
    J.rank = n := by
  have h1 := rank_proj t.Nt t.NN
  rw [hn] at h1
  have h2 : (P + Q + R).rank = n := by exact_mod_cast h1
  refine le_antisymm ?_ ?_
  · rw [← h2]; conv_lhs => rw [← t.NA]
    exact Matrix.rank_mul_le_left _ _
  · rw [← h2, ← t.AG ha hb hc]; exact Matrix.rank_mul_le_left _ _
private lemma perm2 : Tr b a c J Q P R :=
  ⟨t.s2, t.s1, t.s3, t.i2, t.i1, t.i3, t.o21, t.o12, t.o23, t.o32, t.o13, t.o31,
   by rw [t.hJ]; abel⟩
private lemma perm3 : Tr c a b J R P Q :=
  ⟨t.s3, t.s1, t.s2, t.i3, t.i1, t.i2, t.o31, t.o13, t.o32, t.o23, t.o12, t.o21,
   by rw [t.hJ]; abel⟩
private lemma full : J * ((J - a • 1) * ((J - b • 1) * (J - c • 1))) = 0 := by
  have e : J * ((J - a • 1) * ((J - b • 1) * (J - c • 1))) =
      (J - a • 1) * (J * ((J - b • 1) * (J - c • 1))) := by
    simp only [← Matrix.mul_assoc]; congr 2
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [e, t.cub, Matrix.mul_smul, Matrix.sub_mul, t.JP, Matrix.smul_mul, Matrix.one_mul,
    sub_self, smul_zero]
end Tr

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16}
  (D : D3 T a b c p q r P Q R)
include D

private lemma hr : ∀ u, u ≠ 0 → (T u u).rank = 8 := by
  intro u hu
  obtain ⟨s, v, hr0, hv, rfl⟩ := normalize hu
  rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (D.tr v hv).rk D.ha.ne D.hb.ne' D.hc.ne' (n := 8)]
  rw [trace_add, trace_add, D.t1 v hv, D.t2 v hv, D.t3 v hv]; exact_mod_cast D.pq

private lemma self0 (v : V16) : T v v *ᵥ v = 0 := by
  by_cases hw : v = 0
  · subst hw; simp
  obtain ⟨s, v, _, hv, rfl⟩ := normalize hw
  rw [hTs, smul_mulVec, mulVec_smul, D.k0 v hv, smul_zero, smul_zero]

private lemma bianchi (u y : V16) : (2 : ℝ) • (T u y *ᵥ u) = -(T u u *ᵥ y) := by
  have e1 := D.self0 (u + (1 : ℝ) • y)
  have e2 := D.self0 (u + (-1 : ℝ) • y)
  rw [pencil_expand T D.hs] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, D.self0 u, D.self0 y] at e1 e2
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e2

private lemma u0 {u : V16} (hu : u ⬝ᵥ u = 1) : u ≠ 0 := by rintro rfl; simp at hu

private lemma NL {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) :
    (P u + Q u + R u) * Lm T u w = Lm T u w := by
  refine mext fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  rw [← mulVec_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, (D.tr u hu).NA]

private lemma TL {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) :
    T w w = (Lm T u w).transpose * (a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u) * Lm T u w := by
  have t := D.tr u hu
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have Gt : G.transpose = G := by
    rw [hG, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_smul,
      t.s1, t.s2, t.s3]
  rw [← hG]
  refine eq_of_quad (D.ht w w)
    (by simp only [transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]) fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  obtain ⟨z, hz⟩ := second_order T D.hs 8 D.hr (D.u0 hu) hw y (z := (2 : ℝ) • x)
    (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (D.ht u u), hw, dotProduct_zero, sym_dot (D.ht u y), ← hx] at h1
  have h2 : ((Lm T u w).transpose * G * Lm T u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ T u u *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
      ← dotProduct_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, hG,
      t.GA D.ha.ne D.hb.ne' D.hc.ne', smul_dotProduct, dotProduct_smul, sym_dot t.Nt,
      mulVec_mulVec, t.NA, smul_eq_mul, smul_eq_mul]
    ring
  rw [h2, D.hp]
  simp only [smul_eq_mul] at h1
  linarith

private lemma Rinv {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) (w0 : w ≠ 0) :
    ∃ X : M16, Lm T u w * X = P u + Q u + R u := by
  have t := D.tr u hu
  have r1 : 8 ≤ (Lm T u w).rank := by
    rw [← D.hr w w0, D.TL hu hw]; exact Matrix.rank_mul_le_right _ _
  have r2 : (P u + Q u + R u).rank ≤ 8 := by
    rw [← D.hr u (D.u0 hu), ← t.AG D.ha.ne D.hb.ne' D.hc.ne']
    exact Matrix.rank_mul_le_left _ _
  have h1 : LinearMap.range (Lm T u w).mulVecLin ≤
      LinearMap.range (P u + Q u + R u).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Lm T u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, D.NL hu hw]⟩
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
  have h4 : ∀ j, ∃ r, Lm T u w *ᵥ r = (P u + Q u + R u) *ᵥ (Pi.single j 1) := fun j => by
    have : (P u + Q u + R u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Lm T u w).mulVecLin := by
      rw [h3]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  choose r hr using h4
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  have := congrFun (hr j) i
  rw [mulVec_single_one] at this
  exact this

private lemma Hadd (u w z z' : V16) : HH T a u w (z + z') = HH T a u w z + HH T a u w z' := by
  simp only [HH, mulVec_add, smul_add]; abel

private lemma Hsm (u w z : V16) (t : ℝ) : HH T a u w (t • z) = t • HH T a u w z := by
  simp only [HH, mulVec_smul, smul_sub]; module

private lemma Hsym (u w z z' : V16) : HH T a u w z ⬝ᵥ z' = HH T a u w z' ⬝ᵥ z := by
  simp only [HH, sub_dotProduct, smul_dotProduct, adjL _ _ z', adjL _ _ z, D.ht,
    dotProduct_comm z, adjL (Lm T u w).transpose, transpose_transpose]

private lemma Hsq (u w z : V16) :
    HH T a u w z ⬝ᵥ z =
      (Lm T u w).transpose *ᵥ z ⬝ᵥ (Lm T u w).transpose *ᵥ z -
        a * (w ⬝ᵥ w) * (T u u *ᵥ z ⬝ᵥ z) := by
  simp only [HH, sub_dotProduct, smul_dotProduct, smul_eq_mul, adjL (Lm T u w)]

private lemma psd {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0)
    (z : V16) (hz : (P u + Q u + R u) *ᵥ z = z) : 0 ≤ HH T a u w z ⬝ᵥ z := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨X, hX⟩ := D.Rinv hu hw w0
  obtain ⟨x, hx⟩ : ∃ x, x = X *ᵥ (T u u *ᵥ z) := ⟨_, rfl⟩
  have h1 : Lm T u w *ᵥ x = T u u *ᵥ z := by
    rw [hx, mulVec_mulVec, hX, mulVec_mulVec, t.NA]
  have h2 : T w w *ᵥ x = (Lm T u w).transpose *ᵥ z := by
    rw [D.TL hu hw, ← mulVec_mulVec, h1, ← mulVec_mulVec, mulVec_mulVec (M := _ + _),
      t.GA D.ha.ne D.hb.ne' D.hc.ne', hz]
  have h3 : T u u *ᵥ z ⬝ᵥ z = T w w *ᵥ x ⬝ᵥ x := by
    rw [← h1, adjL, ← h2, dotProduct_comm]
  rw [D.Hsq, h3, ← h2]
  obtain ⟨s, v, _, hv, rfl⟩ := normalize w0
  have t' := D.tr v hv
  have g := congrArg (fun M => M *ᵥ x ⬝ᵥ x) t'.gap
  simp only [sub_mulVec, add_mulVec, smul_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct,
    smul_eq_mul, ← mulVec_mulVec, Tr.sqf t'.s2 t'.i2, Tr.sqf t'.s3 t'.i3] at g
  rw [sym_dot (D.ht v v)] at g
  rw [hTs, hnn s hv]
  simp only [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have e : s * s * (s * s * (T v v *ᵥ x ⬝ᵥ T v v *ᵥ x)) -
      a * (s * s) * (s * s * (T v v *ᵥ x ⬝ᵥ x)) =
      (s * s) * (s * s) * (b * (b - a) * (Q v *ᵥ x ⬝ᵥ Q v *ᵥ x) +
        c * (c - a) * (R v *ᵥ x ⬝ᵥ R v *ᵥ x)) := by
    rw [← g]; ring
  rw [e]
  have ha := D.ha; have hb := D.hb; have hc := D.hc
  have q1 := nn (Q v *ᵥ x); have q2 := nn (R v *ᵥ x)
  have : 0 < b - a := by linarith
  have : 0 < c - a := by linarith
  have := mul_self_nonneg s
  positivity

private lemma pos {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (_ : T u u *ᵥ w = 0)
    {φ : V16} (h : P u *ᵥ φ = 0) (hN : (P u + Q u + R u) *ᵥ φ = φ) :
    (-a * min b c * (w ⬝ᵥ w)) * (φ ⬝ᵥ φ) ≤ HH T a u w φ ⬝ᵥ φ := by
  have t := D.tr u hu
  rw [D.Hsq, t.split, h, zero_dotProduct]
  have e : φ ⬝ᵥ φ = Q u *ᵥ φ ⬝ᵥ Q u *ᵥ φ + R u *ᵥ φ ⬝ᵥ R u *ᵥ φ := by
    conv_lhs => rw [← hN]
    rw [hN]
    conv_lhs => arg 1; rw [← hN]
    simp only [add_mulVec, add_dotProduct, h, zero_dotProduct, zero_add,
      Tr.sqf t.s2 t.i2, Tr.sqf t.s3 t.i3]
  rw [e]
  have q0 := nn ((Lm T u w).transpose *ᵥ φ)
  have q1 := nn (Q u *ᵥ φ)
  have q2 := nn (R u *ᵥ φ)
  have q3 := nn w
  have k : 0 ≤ -a * (w ⬝ᵥ w) := mul_nonneg (by have := D.ha; linarith) q3
  have m1 := mul_nonneg k (mul_nonneg (sub_nonneg.2 (min_le_left b c)) q1)
  have m2 := mul_nonneg k (mul_nonneg (sub_nonneg.2 (min_le_right b c)) q2)
  linarith

private lemma graph {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) (w0 : w ≠ 0)
    (v : V16) (hv : P u *ᵥ v = v) :
    ∃ φ, P u *ᵥ φ = 0 ∧ (P u + Q u + R u) *ᵥ φ = φ ∧ HH T a u w (v + φ) = 0 := by
  have t := D.tr u hu
  have wp : 0 < w ⬝ᵥ w := lt_of_not_ge fun h => w0 (nz h)
  obtain ⟨s, v', _, hv', hwv⟩ := normalize w0
  have t' := D.tr v' hv'
  have hA : ∀ x, T w w *ᵥ (P v' *ᵥ x) = (a * (w ⬝ᵥ w)) • (P v' *ᵥ x) := fun x => by
    rw [hwv, hTs, hnn s hv', smul_mulVec, mulVec_mulVec, t'.JP, smul_mulVec, smul_smul]; ring_nf
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have AG : T u u * G = P u + Q u + R u := by rw [hG]; exact t.AG D.ha.ne D.hb.ne' D.hc.ne'
  have NG : (P u + Q u + R u) * G = G := by
    rw [hG]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  have TL := D.TL hu hw
  rw [← hG] at TL
  have hz : ∀ x, (Lm T u w).transpose *ᵥ (G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x))) =
      (a * (w ⬝ᵥ w)) • (P v' *ᵥ x) := fun x => by
    rw [← hA, TL]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hN : ∀ x, (P u + Q u + R u) *ᵥ (G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x))) =
      G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x)) := fun x => by rw [mulVec_mulVec, NG]
  have hH : ∀ x, HH T a u w (G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x))) = 0 := fun x => by
    have e : T u u *ᵥ (G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x))) = Lm T u w *ᵥ (P v' *ᵥ x) := by
      rw [mulVec_mulVec, AG, mulVec_mulVec, D.NL hu hw]
    rw [HH, hz, e, mulVec_smul, sub_self]
  obtain ⟨M, hM⟩ : ∃ M, M = P u * (G * (Lm T u w * P v')) := ⟨_, rfl⟩
  have Mx : ∀ x, M *ᵥ x = P u *ᵥ (G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x))) := fun x => by
    rw [hM]; simp only [mulVec_mulVec]
  have inj : ∀ x, M *ᵥ x = 0 → P v' *ᵥ x = 0 := fun x hx => by
    rw [Mx] at hx
    have h1 := D.pos hu hw hx (hN x)
    rw [hH, zero_dotProduct] at h1
    have k : 0 < -a * min b c * (w ⬝ᵥ w) :=
      mul_pos (mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)) wp
    have h2 := nz (nonpos_of_mul_nonpos_right h1 k)
    have h3 := hz x
    rw [h2, mulVec_zero] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (mul_ne_zero D.ha.ne wp.ne')
  have r1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (P v').mulVecLin
  have r3 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (P v').mulVecLin) :=
    Submodule.finrank_mono fun x hx => inj x hx
  have r4 : (P u).rank = (P v').rank := by
    have e1 := rank_proj t.s1 t.i1
    have e2 := rank_proj t'.s1 t'.i1
    rw [D.t1 u hu] at e1
    rw [D.t1 v' hv'] at e2
    exact_mod_cast e1.trans e2.symm
  have r5 : LinearMap.range M.mulVecLin ≤ LinearMap.range (P u).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Mx x).symm⟩
  have r6 := Submodule.eq_of_le_of_finrank_le r5 (by
    have : Module.finrank ℝ (LinearMap.range (P u).mulVecLin) =
        Module.finrank ℝ (LinearMap.range (P v').mulVecLin) := r4
    omega)
  have hv2 : v ∈ LinearMap.range M.mulVecLin := by rw [r6]; exact ⟨v, hv⟩
  obtain ⟨x, hx⟩ := hv2
  have hx' : M *ᵥ x = v := hx
  rw [Mx] at hx'
  have Nv : (P u + Q u + R u) *ᵥ v = v := by
    rw [← hv, mulVec_mulVec]; simp only [Matrix.add_mul, t.i1, t.o21, t.o31, add_zero]
  refine ⟨G *ᵥ (Lm T u w *ᵥ (P v' *ᵥ x)) - v,
    by rw [mulVec_sub, hx', hv, sub_self], by rw [mulVec_sub, hN, Nv], ?_⟩
  rw [add_sub_cancel]; exact hH x

private lemma low {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0)
    (v : V16) (hv : P u *ᵥ v = v) :
    (-a * min b c * (w ⬝ᵥ w)) * (HH T a u w v ⬝ᵥ v) ≤
      (Q u + R u) *ᵥ HH T a u w v ⬝ᵥ (Q u + R u) *ᵥ HH T a u w v := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨φ, h1, h2, h3⟩ := D.graph hu hw w0 v hv
  have p1 := D.pos hu hw h1 h2
  rw [D.Hadd] at h3
  have e0 : HH T a u w φ = -HH T a u w v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
  have e1 : HH T a u w v ⬝ᵥ v = -(HH T a u w v ⬝ᵥ φ) := by
    rw [D.Hsym u w v φ, e0, neg_dotProduct, neg_neg]
  have QRt : (Q u + R u).transpose = Q u + R u := by rw [transpose_add, t.s2, t.s3]
  have e2 : HH T a u w v ⬝ᵥ φ = (Q u + R u) *ᵥ HH T a u w v ⬝ᵥ φ := by
    have : (Q u + R u) *ᵥ φ = φ := by
      conv_rhs => rw [← h2]
      simp only [add_mulVec, h1, zero_add]
    rw [sym_dot QRt, this]
  rw [e0, neg_dotProduct, e2] at p1
  rw [e1, e2]
  obtain ⟨h, hh⟩ : ∃ h, h = (Q u + R u) *ᵥ HH T a u w v := ⟨_, rfl⟩
  rw [← hh] at p1 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = -a * min b c * (w ⬝ᵥ w) := ⟨_, rfl⟩
  rw [← hk] at p1 ⊢
  have k0 : 0 ≤ k := by
    rw [hk]
    exact mul_nonneg (mul_nonneg (by have := D.ha; linarith) (lt_min D.hb D.hc).le) (nn w)
  have s := nn (k • φ + h)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm φ h] at s
  have := mul_le_mul_of_nonneg_left p1 k0
  linarith

private lemma Pfix {u : V16} (hu : u ⬝ᵥ u = 1) (v : V16) (hv : P u *ᵥ v = v) :
    (P u + Q u + R u) *ᵥ v = v := by
  have t := D.tr u hu
  conv_lhs => rw [← hv, mulVec_mulVec]
  simp only [Matrix.add_mul, t.i1, t.o21, t.o31, add_zero, hv]

private lemma Hfix {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) (z : V16) :
    (P u + Q u + R u) *ᵥ HH T a u w z = HH T a u w z := by
  have t := D.tr u hu
  rw [HH, mulVec_sub, mulVec_smul, mulVec_mulVec, D.NL hu hw,
    mulVec_mulVec z (P u + Q u + R u) (T u u), t.NA]

private lemma zero {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0)
    (v : V16) (hv : P u *ᵥ v = v) (h : HH T a u w v ⬝ᵥ v = 0) : HH T a u w v = 0 := by
  have hh := D.Hfix hu hw v
  have N1 := D.Pfix hu v hv
  obtain ⟨y, hy⟩ : ∃ y, y = HH T a u w v := ⟨_, rfl⟩
  have key : ∀ t : ℝ, 0 ≤ 2 * t * (y ⬝ᵥ y) + t * t * (HH T a u w y ⬝ᵥ y) := fun t => by
    have := D.psd hu hw (v + t • y) (by rw [mulVec_add, mulVec_smul, N1, hy, hh])
    rw [D.Hadd, D.Hsm] at this
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, h] at this
    rw [D.Hsym u w y v, ← hy] at this
    linarith
  rw [← hy]
  refine nz ?_
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ : ∃ m, m = HH T a u w y ⬝ᵥ y := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact D.psd hu hw y (by rw [hy]; exact hh)
  rw [← hm] at key
  have k := key (-(y ⬝ᵥ y) / (m + 1))
  have e : 2 * (-(y ⬝ᵥ y) / (m + 1)) * (y ⬝ᵥ y) +
      -(y ⬝ᵥ y) / (m + 1) * (-(y ⬝ᵥ y) / (m + 1)) * m =
      -((y ⬝ᵥ y) ^ 2 * (m + 2)) / (m + 1) ^ 2 := by
    field_simp; ring
  rw [e] at k
  have : 0 < (y ⬝ᵥ y) ^ 2 * (m + 2) / (m + 1) ^ 2 := by positivity
  rw [neg_div] at k
  linarith

private lemma ker_add {u w w' : V16} (hw : T u u *ᵥ w = 0) (hw' : T u u *ᵥ w' = 0) (t : ℝ) :
    T u u *ᵥ (w + t • w') = 0 := by
  rw [mulVec_add, mulVec_smul, hw, hw', smul_zero, add_zero]

private lemma stepX {u : V16} (hu : u ⬝ᵥ u = 1) (v : V16) (hv : P u *ᵥ v = v)
    {w0 w1 : V16} (h0 : T u u *ᵥ w0 = 0) (h1 : T u u *ᵥ w1 = 0) (n0 : w0 ≠ 0)
    (f0 : HH T a u w0 v = 0) (hx : (Q u + R u) *ᵥ HP T a u w0 w1 v = 0) : HH T a u w1 v = 0 := by
  have Nv := D.Pfix hu v hv
  have f1 := D.psd hu h1 v Nv
  refine D.zero hu h1 v hv (le_antisymm ?_ f1)
  obtain ⟨F, hF⟩ : ∃ F, F = HH T a u w1 v ⬝ᵥ v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = HP T a u w0 w1 v ⬝ᵥ v := ⟨_, rfl⟩
  have pol : ∀ t : ℝ, HH T a u (w0 + t • w1) v ⬝ᵥ v = t * g + t * t * F := fun t => by
    rw [HHp, f0, hF, hg]
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add]
  have g0 : g = 0 := by
    have key : ∀ t : ℝ, 0 ≤ t * g + t * t * F := fun t => by
      rw [← pol]; exact D.psd hu (D.ker_add h0 h1 t) v Nv
    rw [← hF] at f1
    have k := key (-g / (F + 1))
    have e : -g / (F + 1) * g + -g / (F + 1) * (-g / (F + 1)) * F =
        -(g ^ 2 / (F + 1) ^ 2) := by field_simp; ring
    rw [e] at k
    have : g ^ 2 / (F + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    have h2 : g ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · have : 0 < (F + 1) ^ 2 := by positivity
        exact absurd h this.ne'
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  rw [← hF]
  by_contra hc
  push Not at hc
  obtain ⟨h, hh⟩ : ∃ h, h = (Q u + R u) *ᵥ HH T a u w1 v ⬝ᵥ (Q u + R u) *ᵥ HH T a u w1 v :=
    ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = -a * min b c := ⟨_, rfl⟩
  have k0 : 0 < k := by
    rw [hk]; exact mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)
  have wp : 0 < w0 ⬝ᵥ w0 := lt_of_not_ge fun h => n0 (nz h)
  have bd : ∀ t : ℝ, t ≠ 0 → k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F ≤ t * t * h :=
    fun t ht => by
      have l := D.low hu (D.ker_add h0 h1 t) v hv
      rw [pol, g0, HHp, f0, ← hk] at l
      simp only [mulVec_add, mulVec_smul, hx, smul_zero, zero_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, mulVec_zero, mul_zero] at l
      rw [← hh] at l
      have tp : 0 < t * t := mul_self_pos.2 ht
      refine le_of_mul_le_mul_left ?_ tp
      linarith
  have ct : Continuous fun t : ℝ => t * t * h - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    fun_prop
  have lt0 : (fun t : ℝ => t * t * h - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F) 0 < 0 := by
    have : 0 < k * (w0 ⬝ᵥ w0) * F := mul_pos (mul_pos k0 wp) hc
    simpa using this
  have ev := (ct.tendsto 0).eventually (gt_mem_nhds lt0)
  obtain ⟨t, _, h3⟩ :=
    ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have := bd t h3
  linarith

omit D in
private def MX (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (Z : M16) (u w1 v : V16) : V16 →ₗ[ℝ] V16 where
  toFun w := Z *ᵥ HP T a u w w1 v
  map_add' w w' := by
    rw [← mulVec_add]; congr 1
    simp only [HP, map_add, transpose_add, add_mulVec, mulVec_add, add_dotProduct]; module
  map_smul' s w := by
    rw [RingHom.id_apply, ← mulVec_smul]; congr 1
    simp only [HP, map_smul, transpose_smul, smul_mulVec, mulVec_smul, smul_dotProduct,
      smul_eq_mul]; module

private lemma rigid {u : V16} (hu : u ⬝ᵥ u = 1) {w1 : V16} (hw1 : T u u *ᵥ w1 = 0)
    (v : V16) (hv : P u *ᵥ v = v) : HH T a u w1 v = 0 := by
  have t := D.tr u hu
  have Lu : Lm T u u = -T u u := mext fun y => by rw [Lspec, D.bianchi, neg_mulVec]
  have Tv : T u u *ᵥ v = a • v := by rw [← hv, mulVec_mulVec, t.JP, smul_mulVec]
  have Hu : HH T a u u v = 0 := by
    rw [HH, Lu, transpose_neg, D.ht, neg_mulVec, neg_mulVec, mulVec_neg, neg_neg, Tv,
      mulVec_smul, Tv, hu, mul_one, sub_self]
  have Ku := D.self0 u
  have RkillH : ∀ w, T u u *ᵥ w = 0 → R u *ᵥ HH T a u w v = 0 := fun w hw => by
    let z := R u *ᵥ HH T a u w v
    have hz : R u *ᵥ z = z := by simp only [z, mulVec_mulVec, t.i3]
    have Tz : T u u *ᵥ z = c • z := by rw [← hz, mulVec_mulVec, t.JR, smul_mulVec]
    have zv : z ⬝ᵥ v = 0 := by
      rw [← hz, ← hv, sym_dot t.s3, mulVec_mulVec, t.o31, zero_mulVec, dotProduct_zero]
    have hshift : HH T a u w z = HH T c u w z + ((c - a) * (w ⬝ᵥ w)) • (T u u *ᵥ z) := by
      simp only [HH]; module
    have hdot : z ⬝ᵥ HH T a u w v = 0 := by
      rw [dotProduct_comm, D.Hsym, hshift, D.rigR u hu w hw z hz, zero_add, Tz, smul_smul,
        smul_dotProduct, zv, smul_zero]
    have hsq : z ⬝ᵥ z = 0 := by
      have := Tr.sqf t.s3 t.i3 (HH T a u w v)
      simpa only [z, dotProduct_comm (HH T a u w v)] using this.symm.trans hdot
    exact nz hsq.le
  have RkillP : ∀ w w', T u u *ᵥ w = 0 → T u u *ᵥ w' = 0 → R u *ᵥ HP T a u w w' v = 0 :=
    fun w w' hw hw' => by
      have hpe : HP T a u w w' v = HH T a u (w + (1 : ℝ) • w') v - HH T a u w v - HH T a u w' v := by
        have := HHp T a u w w' v 1
        linear_combination (norm := module) -this
      rw [hpe, mulVec_sub, mulVec_sub, RkillH _ (D.ker_add hw hw' 1), RkillH _ hw, RkillH _ hw',
        sub_zero, sub_zero]
  have QR_H : ∀ w, T u u *ᵥ w = 0 → (Q u + R u) *ᵥ HH T a u w v = Q u *ᵥ HH T a u w v :=
    fun w hw => by rw [add_mulVec, RkillH w hw, add_zero]
  have QR_P : ∀ w w', T u u *ᵥ w = 0 → T u u *ᵥ w' = 0 →
      (Q u + R u) *ᵥ HP T a u w w' v = Q u *ᵥ HP T a u w w' v :=
    fun w w' hw hw' => by rw [add_mulVec, RkillP w w' hw hw', add_zero]
  have rq : (Q u).rank ≤ 4 := by
    have e := rank_proj t.s2 t.i2
    rw [D.t2 u hu] at e
    have eq : (Q u).rank = q := by exact_mod_cast e
    exact eq ▸ D.hq4
  have k1 := LinearMap.finrank_range_add_finrank_ker (T u u).mulVecLin
  rw [Module.finrank_fin_fun] at k1
  have k2 : Module.finrank ℝ (LinearMap.range (T u u).mulVecLin) = 8 := D.hr u (D.u0 hu)
  let g : LinearMap.ker (T u u).mulVecLin →ₗ[ℝ] LinearMap.range (Q u).mulVecLin :=
    ((MX T a (Q u) u u v) ∘ₗ (LinearMap.ker (T u u).mulVecLin).subtype).codRestrict _
      fun _ => ⟨_, rfl⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℝ (LinearMap.range g) ≤ (Q u).rank := Submodule.finrank_le _
  obtain ⟨N, hN⟩ : ∃ N, N = (LinearMap.ker g).map (LinearMap.ker (T u u).mulVecLin).subtype :=
    ⟨_, rfl⟩
  have d5 : 4 ≤ Module.finrank ℝ N := by rw [hN, Submodule.finrank_map_subtype_eq]; omega
  have Nz : ∀ w0 ∈ N, T u u *ᵥ w0 = 0 ∧ HH T a u w0 v = 0 := by
    intro w0 h0
    rw [hN] at h0
    obtain ⟨⟨w, hw⟩, hg, rfl⟩ := h0
    refine ⟨hw, D.stepX hu v hv Ku hw (D.u0 hu) Hu ?_⟩
    show (Q u + R u) *ᵥ HP T a u u w v = 0
    rw [QR_P u w Ku hw, HPc]
    exact congrArg Subtype.val (show g ⟨w, hw⟩ = 0 from hg)
  let f : N →ₗ[ℝ] LinearMap.range (Q u).mulVecLin :=
    ((MX T a (Q u) u w1 v) ∘ₗ N.subtype).codRestrict _ fun _ => ⟨_, rfl⟩
  have e1 := LinearMap.finrank_range_add_finrank_ker f
  by_cases hk : LinearMap.ker f = ⊥
  · rw [hk, finrank_bot, add_zero] at e1
    have e2 : LinearMap.range f = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by
        have : Module.finrank ℝ (LinearMap.range (Q u).mulVecLin) = (Q u).rank := rfl
        omega))
    obtain ⟨⟨w0, h0⟩, hf⟩ :
        (⟨Q u *ᵥ (-HH T a u w1 v), ⟨_, rfl⟩⟩ : LinearMap.range (Q u).mulVecLin) ∈
          LinearMap.range f := by rw [e2]; trivial
    obtain ⟨z1, z2⟩ := Nz w0 h0
    have hf' : (Q u + R u) *ᵥ HP T a u w0 w1 v = (Q u + R u) *ᵥ (-HH T a u w1 v) := by
      rw [QR_P w0 w1 z1 hw1, mulVec_neg, QR_H w1 hw1, ← mulVec_neg]
      exact congrArg Subtype.val hf
    have hs : T u u *ᵥ (w0 + (1 : ℝ) • w1) = 0 := D.ker_add z1 hw1 1
    have hz : HH T a u (w0 + (1 : ℝ) • w1) v ⬝ᵥ v = 0 := by
      have l := D.low hu hs v hv
      have m0 : (Q u + R u) *ᵥ HH T a u (w0 + (1 : ℝ) • w1) v = 0 := by
        rw [HHp, z2, zero_add, one_smul, mul_one, one_smul, mulVec_add, hf', mulVec_neg,
          neg_add_cancel]
      rw [m0, dotProduct_zero] at l
      by_cases s0 : w0 + (1 : ℝ) • w1 = 0
      · rw [s0]; simp [HH]
      have sp : 0 < (w0 + (1 : ℝ) • w1) ⬝ᵥ (w0 + (1 : ℝ) • w1) := lt_of_not_ge fun h => s0 (nz h)
      have k : 0 < -a * min b c * ((w0 + (1 : ℝ) • w1) ⬝ᵥ (w0 + (1 : ℝ) • w1)) :=
        mul_pos (mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)) sp
      exact le_antisymm (nonpos_of_mul_nonpos_right l k) (D.psd hu hs v (D.Pfix hu v hv))
    by_cases s0 : w0 + (1 : ℝ) • w1 = 0
    · have : w1 = (-1 : ℝ) • w0 := by
        rw [one_smul] at s0
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right s0
      have h3 : HH T a u w1 v = HH T a u w0 v := by
        rw [this]
        simp only [HH, map_smul, transpose_smul, smul_mulVec, mulVec_smul, smul_dotProduct,
          dotProduct_smul, smul_eq_mul]
        module
      rw [h3, z2]
    refine D.zero hu hw1 v hv ?_
    have q1 := D.psd hu (D.ker_add z1 hw1 (-1)) v (D.Pfix hu v hv)
    have q2 := D.psd hu (D.ker_add z1 hw1 (1 / 2)) v (D.Pfix hu v hv)
    have q3 := D.psd hu hw1 v (D.Pfix hu v hv)
    rw [HHp, z2] at q1 q2 hz
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add] at q1 q2 hz
    linarith
  · obtain ⟨⟨w, hw⟩, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    obtain ⟨z1, z2⟩ := Nz w hw
    refine D.stepX hu v hv z1 hw1 (fun h => h2 (Subtype.ext h)) z2 ?_
    rw [QR_P w w1 z1 hw1]
    exact congrArg Subtype.val (show f ⟨w, hw⟩ = 0 from h1)

private lemma rigP {u : V16} (hu : u ⬝ᵥ u = 1) {w : V16} (hw : T u u *ᵥ w = 0) :
    T w w * ((T w w - (b * (w ⬝ᵥ w)) • 1) * (T w w - (c * (w ⬝ᵥ w)) • 1)) =
      ((a⁻¹) ^ 2 * (a * (a - b) * (a - c)) * (w ⬝ᵥ w) ^ 2) •
        ((Lm T u w).transpose * P u * Lm T u w) := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨L, hL⟩ : ∃ L, L = Lm T u w := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = w ⬝ᵥ w := ⟨_, rfl⟩
  have np : 0 < n := by rw [hn]; exact lt_of_not_ge fun h => w0 (nz h)
  have a0 := D.ha.ne
  have SP : L * (L.transpose * P u) = (a ^ 2 * n) • P u := mext fun y => by
    have h1 := D.rigid hu hw (P u *ᵥ y) (by rw [mulVec_mulVec, t.i1])
    have h2 : T u u *ᵥ (P u *ᵥ y) = a • (P u *ᵥ y) := by rw [mulVec_mulVec, t.JP, smul_mulVec]
    rw [HH, h2, sub_eq_zero, ← hL, ← hn] at h1
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, smul_mulVec, smul_smul]; ring_nf
  have PS : P u * (L * L.transpose) = (a ^ 2 * n) • P u := by
    have := congrArg Matrix.transpose SP
    simpa only [transpose_mul, transpose_transpose, transpose_smul, t.s1, Matrix.mul_assoc]
      using this
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have GP : P u * G = a⁻¹ • P u := by
    rw [hG]; simp only [Matrix.mul_add, Matrix.mul_smul, t.i1, t.o12, t.o13, smul_zero, add_zero]
  have TL := D.TL hu hw
  rw [← hG, ← hL] at TL
  obtain ⟨X, hX⟩ : ∃ X, X = (a ^ 2 * n)⁻¹ • (L.transpose * P u * L) := ⟨_, rfl⟩
  have an : a ^ 2 * n ≠ 0 := by positivity
  have PL : ∀ Y : M16, P u * (L * (L.transpose * Y)) = (a ^ 2 * n) • (P u * Y) := fun Y => by
    have := congrArg (fun M => M * Y) PS
    simpa only [Matrix.mul_assoc, Matrix.smul_mul] using this
  have X2 : X * X = X := by
    rw [hX]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL]
    rw [← Matrix.mul_assoc (P u) (P u), t.i1]
    simp only [smul_smul, inv_mul_cancel₀ an, mul_one]
  have XT : X * T w w = (a * n) • X := by
    rw [TL, hX]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL]
    rw [← Matrix.mul_assoc (P u) G, GP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp
  have Xt : X.transpose = X := by
    rw [hX]; simp only [transpose_smul, transpose_mul, transpose_transpose, t.s1, Matrix.mul_assoc]
  have Xr : X.rank = p := by
    refine le_antisymm ?_ ?_
    · have e := rank_proj t.s1 t.i1
      rw [D.t1 u hu] at e
      have e' : (P u).rank = p := by exact_mod_cast e
      rw [← e', hX, rank_smul' _ (inv_ne_zero an), Matrix.mul_assoc]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    · have e := rank_proj t.s1 t.i1
      rw [D.t1 u hu] at e
      have e' : (P u).rank = p := by exact_mod_cast e
      have e2 : P u =
          (a ^ 2 * n)⁻¹ • ((a ^ 2 * n)⁻¹ • (P u * L * ((a ^ 2 * n) • X) * (L.transpose * P u))) := by
        rw [hX]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL, smul_smul, SP, t.i1]
        conv_lhs => rw [← one_smul ℝ (P u)]
        congr 1; field_simp
      rw [← e']
      conv_lhs => rw [e2]
      rw [rank_smul' _ (inv_ne_zero an), rank_smul' _ (inv_ne_zero an)]
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
      rw [rank_smul' _ an]
  obtain ⟨s, v', _, hv', hwv⟩ := normalize w0
  have t' := D.tr v' hv'
  have ns : n = s * s := by rw [hn, hwv, hnn s hv']
  have Tw : T w w = n • T v' v' := by rw [hwv, hTs, ← ns]
  have XJ : X * T v' v' = a • X := by
    have := XT
    rw [Tw, Matrix.mul_smul, mul_comm a n, mul_smul] at this
    exact smul_right_injective _ np.ne' this
  have e3 : X * P v' = X := by
    have h1 := congrArg (fun M => X * M) t'.cub
    simp only [Matrix.mul_smul] at h1
    have g : ∀ z : ℝ, X * (T v' v' - z • 1) = (a - z) • X := fun z => by
      rw [Matrix.mul_sub, XJ, Matrix.mul_smul, Matrix.mul_one, sub_smul]
    rw [← Matrix.mul_assoc, XJ, Matrix.smul_mul, ← Matrix.mul_assoc, g, Matrix.smul_mul, g,
      smul_smul, smul_smul] at h1
    have k : a * (a - b) * (a - c) ≠ 0 := by
      have := D.ha; have := D.hb; have := D.hc
      exact mul_ne_zero (mul_ne_zero a0 (by linarith)) (by linarith)
    exact (smul_right_injective _ k (by simpa only [mul_assoc] using h1)).symm
  have e4 : P v' * X = X := by
    have := congrArg Matrix.transpose e3
    rwa [transpose_mul, Xt, t'.s1] at this
  have e5 : P v' = X := by
    have h1 : (P v' - X).trace = 0 := by
      have r1 := rank_proj Xt X2
      rw [Xr] at r1
      rw [trace_sub, D.t1 v' hv', ← r1, sub_self]
    have h2 : (P v' - X).transpose = P v' - X := by rw [transpose_sub, t'.s1, Xt]
    have h3 : (P v' - X) * (P v' - X) = P v' - X := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t'.i1, e4, e3, X2]; abel
    have h4 := rank_proj h2 h3
    rw [h1] at h4
    have h5 : (P v' - X).rank = 0 := by exact_mod_cast h4
    exact sub_eq_zero.1 (rank0 h5)
  have e6 : T w w * ((T w w - (b * n) • 1) * (T w w - (c * n) • 1)) =
      (n ^ 3) • (T v' v' * ((T v' v' - b • 1) * (T v' v' - c • 1))) := by
    rw [Tw, mul_comm b n, mul_comm c n, mul_smul, mul_smul, ← smul_sub, ← smul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [← hn, ← hL, e6, t'.cub, e5, hX, smul_smul, smul_smul]
  congr 1; field_simp

end D3

private structure C3 (TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC) (a b c : ℂ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  ab : a - b ≠ 0
  ac : a - c ≠ 0
  bc : b - c ≠ 0
  hs : ∀ u v, TC u v = TC v u
  ht : ∀ u v, (TC u v).transpose = TC u v
  hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v
  cub : ∀ u, u ⬝ᵥ u = 1 →
    ∀ y, TC u u *ᵥ ((TC u u - a • 1) *ᵥ ((TC u u - b • 1) *ᵥ ((TC u u - c • 1) *ᵥ y))) = 0
  rk : ∀ u, (TC u u).rank ≤ 8
  ea : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - a • 1).rank
  eb : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - b • 1).rank
  ec : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - c • 1).rank

namespace C3
variable {TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC} {a b c : ℂ} (C : C3 TC a b c)
include C

omit C in
private lemma sh (A : MC) (μ ν : ℂ) {d : VC} (h : A *ᵥ d = μ • d) :
    (A - ν • 1) *ᵥ d = (μ - ν) • d := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]

private lemma nope {w u z : VC} (hw : w ⬝ᵥ w = 0)
    (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) (hu : TC w w *ᵥ u = 0)
    (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) {μ : ℂ} (hμ : TC u u *ᵥ w = μ • w)
    (ss : ∀ d y : VC, TC u u *ᵥ y = d + μ • y → TC u u *ᵥ d = μ • d → d = 0)
    (hr : 11 ≤ (TC u u - μ • 1).rank) : False := by
  let W := LinearMap.ker (Matrix.of ![w, z]).mulVecLin
  let M : VC →ₗ[ℂ] VC :=
    { toFun := fun y => (2 : ℂ) • (TC w y *ᵥ u)
      map_add' := fun y y' => by rw [map_add, add_mulVec, smul_add]
      map_smul' := fun c y => by rw [map_smul, smul_mulVec, smul_comm]; rfl }
  have hx : ∀ y ∈ W, ∃ x, TC w w *ᵥ x = M y ∧
      TC u u *ᵥ y ⬝ᵥ y - μ * (y ⬝ᵥ y) = x ⬝ᵥ TC w w *ᵥ x := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    obtain ⟨x, h1, h2⟩ := cone2 C.hs C.ht C.hp hw hmax hu (y := y)
      (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
      (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero])
      (by rw [dotProduct_smul, smul_dotProduct, hz, smul_zero, smul_zero])
      (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
    refine ⟨x, h1, ?_⟩
    rw [← h2, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; ring
  let g : W →ₗ[ℂ] LinearMap.range (TC w w).mulVecLin := (M ∘ₗ W.subtype).codRestrict _ fun y => by
    obtain ⟨x, h1, -⟩ := hx y y.2
    exact ⟨x, h1⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℂ (LinearMap.range g) ≤ (TC w w).rank := Submodule.finrank_le _
  have d3 := C.rk w
  have d4 : 14 ≤ Module.finrank ℂ W := two_ker w z
  have d5 : (LinearMap.ker g).map W.subtype ≤ LinearMap.ker (TC u u - μ • 1).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
    have My : M y = 0 := congrArg Subtype.val (show g ⟨y, hy⟩ = 0 from hy0)
    show (TC u u - μ • 1) *ᵥ y = 0
    obtain ⟨x0, k1, k2⟩ := hx y hy
    rw [k1, My, dotProduct_zero] at k2
    have St : ∀ x y : VC, TC u u *ᵥ x ⬝ᵥ y = x ⬝ᵥ TC u u *ᵥ y := sdC (C.ht u u)
    have o : ∀ y', w ⬝ᵥ y' = 0 → z ⬝ᵥ y' = 0 → ((TC u u - μ • 1) *ᵥ y) ⬝ᵥ y' = 0 := by
      intro y' h1 h2
      have hy' : y' ∈ W := mem_two.2 ⟨h1, h2⟩
      obtain ⟨x1, l1, l2⟩ := hx y' hy'
      obtain ⟨x2, l3, l4⟩ := hx (y + y') (W.add_mem hy hy')
      have e : TC w w *ᵥ x2 = TC w w *ᵥ x1 := by rw [l3, map_add, My, zero_add, l1]
      have e2 : x2 ⬝ᵥ TC w w *ᵥ x2 = x1 ⬝ᵥ TC w w *ᵥ x1 := by
        rw [e, ← sdC (C.ht w w), e, dotProduct_comm]
      rw [e2, ← l2] at l4
      simp only [mulVec_add, add_dotProduct, dotProduct_add] at l4
      rw [show TC u u *ᵥ y' ⬝ᵥ y = TC u u *ᵥ y ⬝ᵥ y' by rw [St, dotProduct_comm],
        dotProduct_comm y' y] at l4
      simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * l4 - (1 / 2 : ℂ) * k2
    obtain ⟨d, hd'⟩ : ∃ d, d = (TC u u - μ • 1) *ᵥ y := ⟨_, rfl⟩
    rw [← hd'] at o ⊢
    have dd : d = TC u u *ᵥ y - μ • y := by rw [hd', sub_mulVec, smul_mulVec, one_mulVec]
    have dw : d ⬝ᵥ w = 0 := by
      rw [dd, sub_dotProduct, St, hμ, dotProduct_smul, smul_dotProduct, sub_self]
    have e := dec hw hz hd o dw
    have Ad : TC u u *ᵥ d = μ • d := by rw [e, mulVec_smul, hμ, smul_comm]
    exact ss d y (by rw [dd]; abel) Ad
  have d6 := Submodule.finrank_mono d5
  rw [Submodule.finrank_map_subtype_eq] at d6
  have d7 := rn (TC u u - μ • 1)
  omega

private lemma max_case {w : VC} (hw : w ⬝ᵥ w = 0) (w0 : w ≠ 0)
    (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank)
    (hn : ∃ x, TC w w *ᵥ x = 0 ∧ x ⬝ᵥ x ≠ 0) :
    ∃ u, u ⬝ᵥ u = 1 ∧ TC u u *ᵥ w = 0 := by
  obtain ⟨x, hx, hxx⟩ := hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ⬝ᵥ x) (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by rintro rfl; exact hxx (by rw [← hs]; simp)
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ • x := ⟨_, rfl⟩
  have u1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
  have wu : TC w w *ᵥ u = 0 := by rw [hu, mulVec_smul, hx, smul_zero]
  obtain ⟨z, hz⟩ : ∃ z : VC, z = star w := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 0 := by
    have := congrArg star hw
    rw [star_zero] at this
    rw [hz, ← this]; simp [dotProduct]
  have hd : w ⬝ᵥ z ≠ 0 := by
    rw [hz]; exact fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
  obtain ⟨v, hv⟩ : ∃ v, v = TC u u *ᵥ w := ⟨_, rfl⟩
  have e := dec (v := v) hw zz hd (fun y y1 y2 => by
      obtain ⟨x, h1, -⟩ := cone2 C.hs C.ht C.hp hw hmax wu (y := y)
        (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
        (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero])
        (by rw [dotProduct_smul, smul_dotProduct, zz, smul_zero, smul_zero])
        (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
      have k := congrArg (fun q => q ⬝ᵥ u) h1
      simp only [smul_dotProduct, smul_eq_mul] at k
      rw [sdC (C.ht w w), wu, dotProduct_zero, C.hp w y u u] at k
      rw [hv]; linear_combination (-1 / 2 : ℂ) * k)
    (by rw [hv, C.hp u u w w, wu, zero_dotProduct])
  obtain ⟨l, hl⟩ : ∃ l, l = (v ⬝ᵥ z) / (w ⬝ᵥ z) := ⟨_, rfl⟩
  rw [← hl, hv] at e
  have ev : ∀ {d : VC} {μ : ℂ}, TC u u *ᵥ d = μ • d →
      TC u u *ᵥ ((TC u u - a • 1) *ᵥ ((TC u u - b • 1) *ᵥ ((TC u u - c • 1) *ᵥ d))) =
      ((μ - c) * ((μ - b) * ((μ - a) * μ))) • d := fun {d μ} h => by
    simp only [sh _ μ _ h, mulVec_smul, h, smul_smul, mul_assoc]
  have cb := C.cub u u1 w
  rw [ev e] at cb
  have cb2 := (smul_eq_zero.1 cb).resolve_right w0
  have ab := C.ab; have ac := C.ac; have bc := C.bc
  have com : ∀ (d y : VC) (μ : ℂ), TC u u *ᵥ y = d + μ • y →
      ∀ ν, (TC u u - ν • 1) *ᵥ y = d + (μ - ν) • y := fun d y μ h ν => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]; abel
  have ssg : ∀ (d y : VC) (μ : ℂ), TC u u *ᵥ y = d + μ • y → TC u u *ᵥ d = μ • d →
      ((μ - c) * ((μ - b) * ((μ - a) * μ))) = 0 →
      ((μ - b) * ((μ - a) * μ) + (μ - c) * ((μ - a) * μ) +
        (μ - c) * ((μ - b) * μ) + (μ - c) * ((μ - b) * (μ - a))) • d = 0 :=
    fun d y μ h h' h0 => by
      have k := C.cub u u1 y
      simp only [com d y μ h, sh _ μ _ h', mulVec_add, mulVec_smul, h, h'] at k
      have h0' := congrArg (fun x : ℂ => x • y) h0
      linear_combination (norm := module) k - h0'
  rcases mul_eq_zero.1 cb2 with h | h
  · exfalso
    obtain rfl : l = c := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.ec u u1)
    have k := ssg d y l h1 h2 (by rw [sub_self, zero_mul])
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - b) * ((l - a) * l) ≠ 0 :=
      mul_ne_zero (fun h => bc (by linear_combination -h))
        (mul_ne_zero (fun h => ac (by linear_combination -h)) C.c0)
    intro h; exact this (by linear_combination h)
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    obtain rfl : l = b := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.eb u u1)
    have k := ssg d y l h1 h2 (by ring)
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - c) * ((l - a) * l) ≠ 0 :=
      mul_ne_zero bc (mul_ne_zero (fun h => ab (by linear_combination -h)) C.b0)
    intro h; exact this (by linear_combination h)
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    obtain rfl : l = a := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.ea u u1)
    have k := ssg d y l h1 h2 (by ring)
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - c) * ((l - b) * l) ≠ 0 := mul_ne_zero ac (mul_ne_zero ab C.a0)
    intro h; exact this (by linear_combination h)
  · rw [h, zero_smul] at e
    exact ⟨u, u1, e⟩

omit C in
private lemma rk_sc (k : ℂ) (A : MC) : (k • A).rank ≤ A.rank := by
  have h : k • A = (k • (1 : MC)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

omit C in
private lemma all (hs : ∀ u v, TC u v = TC v u) (f : MvPolynomial (Fin 16) ℝ)
    (h : ∀ w : VC, w ⬝ᵥ w = 0 → w ≠ 0 →
      (∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) → MvPolynomial.aeval w f = 0)
    (w0 : VC) (h0 : w0 ⬝ᵥ w0 = 0) : MvPolynomial.aeval w0 f = 0 := by
  have ne : ∃ v : VC, v ⬝ᵥ v = 0 ∧ v ≠ 0 := by
    refine ⟨Pi.single 0 1 + Complex.I • Pi.single 1 1, ?_, fun h => ?_⟩
    · simp [add_dotProduct, dotProduct_add]
    · have := congrFun h 0; simp at this
  obtain ⟨⟨w, hw, wn⟩, -, hm⟩ :=
    (measure fun v : {v : VC // v ⬝ᵥ v = 0 ∧ v ≠ 0} => 16 - (TC v v).rank).wf.has_min
      Set.univ ⟨⟨ne.choose, ne.choose_spec⟩, trivial⟩
  have le16 : ∀ v : VC, (TC v v).rank ≤ 16 := fun v => Matrix.rank_le_width (TC v v)
  have hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank := fun v hv => by
    by_cases v0 : v = 0
    · subst v0; simp
    have h1 : ¬ (16 - (TC v v).rank < 16 - (TC w w).rank) := hm ⟨v, hv, v0⟩ trivial
    have := le16 v; have := le16 w
    omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, w ⬝ᵥ e = 0 ∧ e ⬝ᵥ w0 = 0 ∧ e ⬝ᵥ e + 2 * (w ⬝ᵥ w0) = 0 := by
    by_cases hd : w ⬝ᵥ w0 = 0
    · exact ⟨0, by simp, by simp, by simp [hd]⟩
    obtain ⟨y, y1, y2, y3⟩ : ∃ y, w ⬝ᵥ y = 0 ∧ w0 ⬝ᵥ y = 0 ∧ y ⬝ᵥ y ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨y, hy, yn⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot
          (p := LinearMap.ker (Matrix.of ![w, w0]).mulVecLin) (by
            intro h
            have := two_ker w w0
            rw [h, finrank_bot] at this; omega)
      obtain ⟨y1, y2⟩ := mem_two.1 hy
      have := dec (v := y) hw h0 hd (fun y' h1 h2 => by
        have k := hh (y + y')
          (by rw [dotProduct_add, y1, h1, add_zero]) (by rw [dotProduct_add, y2, h2, add_zero])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hh y y1 y2, hh y' h1 h2,
          dotProduct_comm y' y] at k
        linear_combination (1 / 2 : ℂ) * k) (by rw [dotProduct_comm]; exact y1)
      rw [dotProduct_comm y w0, y2, zero_div, zero_smul] at this
      exact yn this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * (w ⬝ᵥ w0)) / (y ⬝ᵥ y))
      (n := 2) (by norm_num)
    refine ⟨s • y, by rw [dotProduct_smul, y1, smul_zero],
      by rw [smul_dotProduct, dotProduct_comm, y2, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs]
    field_simp; ring
  let γ : ℝ → VC := fun t => w + (t : ℂ) • e + ((t : ℂ) * t) • w0
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, e1, e2, h0,
      dotProduct_comm e w, dotProduct_comm w0 w, dotProduct_comm w0 e, smul_eq_mul]
    linear_combination ((t : ℂ) * t) * e3
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by simp only [γ, cexp hs]; fun_prop
  have hγ : Continuous γ := by fun_prop
  have ev := rank_lowerC (fun t => TC (γ t) (γ t)) hc
  have g00 : γ 0 = w := by simp [γ]
  have A0 : TC (γ 0) (γ 0) = TC w w := by rw [g00]
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 :=
    (hγ.tendsto 0).eventually (isOpen_ne.mem_nhds (by rw [g00]; exact wn))
  let P : Polynomial ℂ := MvPolynomial.aeval
    (fun i => Polynomial.C (w i) * Polynomial.X ^ 2 +
      Polynomial.C (e i) * Polynomial.X + Polynomial.C (w0 i)) f
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.aeval ((s ^ 2) • w + s • e + w0) f := fun s => by
    have h1 := MvPolynomial.map_aeval
      (fun i => Polynomial.C (w i) * Polynomial.X ^ 2 +
        Polynomial.C (e i) * Polynomial.X + Polynomial.C (w0 i))
      (Polynomial.evalRingHom s) f
    rw [show P.eval s = Polynomial.evalRingHom s P from rfl, h1, MvPolynomial.aeval_def,
      MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext r; simp
    · funext i; simp; ring
  have van : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → P.eval ((t : ℂ)⁻¹) = 0 := by
    filter_upwards [ev, ev2] with t ht hn t0
    rw [A0] at ht
    have tc : (t : ℂ) ≠ 0 := by exact_mod_cast t0
    have e' : (((t : ℂ)⁻¹) ^ 2) • w + ((t : ℂ)⁻¹) • e + w0 = (((t : ℂ)⁻¹) ^ 2) • γ t := by
      simp only [γ, smul_add, smul_smul]
      congr 2
      · congr 1; field_simp
      · rw [show ((t : ℂ)⁻¹) ^ 2 * ((t : ℂ) * t) = 1 by field_simp, one_smul]
    rw [hP, e']
    have k0 : ((t : ℂ)⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero tc)
    refine h _ (by rw [smul_dotProduct, dotProduct_smul, g0, smul_zero, smul_zero])
      (smul_ne_zero k0 hn) fun v hv => ((hmax v hv).trans ht).trans ?_
    have : TC (γ t) (γ t) = ((((t : ℂ)⁻¹) ^ 2)⁻¹ * (((t : ℂ)⁻¹) ^ 2)⁻¹) •
        TC ((((t : ℂ)⁻¹) ^ 2) • γ t) ((((t : ℂ)⁻¹) ^ 2) • γ t) := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
      rw [show (((t : ℂ)⁻¹) ^ 2)⁻¹ * (((t : ℂ)⁻¹) ^ 2)⁻¹ *
        ((t : ℂ)⁻¹) ^ 2 * ((t : ℂ)⁻¹) ^ 2 = 1 by field_simp, one_smul]
    conv_lhs => rw [this]
    exact rk_sc _ _
  have P0 : P = 0 := by
    have hinf : ({t : ℝ | t ≠ 0 → P.eval ((t : ℂ)⁻¹) = 0} \ {0}).Infinite :=
      (infinite_of_mem_nhds (0 : ℝ) van).diff (Set.finite_singleton 0)
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((hinf.image (f := fun t : ℝ => ((t : ℂ)⁻¹)) (fun x _ y _ hxy => by
        exact_mod_cast inv_injective hxy)).mono ?_)
    rintro _ ⟨t, ⟨ht, h2⟩, rfl⟩
    exact ht h2
  have := hP 0
  rw [P0] at this
  simpa using this.symm

end C3

section PolyTrans
variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

private lemma TRm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) :
    (TR T R u v).map φ = TR T S (φ ∘ u) (φ ∘ v) := by
  ext i j; exact TRn T φ u v i j

private def SH (R : Type) [CommRing R] [Algebra ℝ R] (b : ℝ) (u : Fin 16 → R) :
    Matrix (Fin 16) (Fin 16) R :=
  TR T R u u - (algebraMap ℝ R b * (u ⬝ᵥ u)) • 1

private lemma SHm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (b : ℝ) (u : Fin 16 → R) :
    (SH T R b u).map φ = SH T S b (φ ∘ u) := by
  ext i j
  simp only [SH, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    map_mul, AlgHom.commutes, dpn, TRn, Matrix.one_apply, apply_ite φ, map_one, map_zero]

private def FF (R : Type) [CommRing R] [Algebra ℝ R] (b c : ℝ) (u : Fin 16 → R) :
    Matrix (Fin 16) (Fin 16) R :=
  TR T R u u * (SH T R b u * SH T R c u)

private lemma FFm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (b c : ℝ) (u : Fin 16 → R) :
    (FF T R b c u).map φ = FF T S b c (φ ∘ u) := by
  have h : ∀ X Y : Matrix (Fin 16) (Fin 16) R, (X * Y).map φ = X.map φ * Y.map φ := fun X Y => by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [FF, h, h, TRm, SHm, SHm, FF]

private def LR (R : Type) [CommRing R] [Algebra ℝ R] (u : Fin 16 → R) :
    (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R where
  toFun w := Matrix.of fun i j => 2 * (TR T R u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by
    ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by
    ext i j
    simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private lemma LRm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (u w : Fin 16 → R) :
    (LR T R u w).map φ = LR T S (φ ∘ u) (φ ∘ w) := by
  ext i j
  have e : φ ∘ (Pi.single j 1 : Fin 16 → R) = Pi.single j 1 := by
    funext k; simp only [Function.comp_apply, Pi.single_apply, apply_ite φ, map_one, map_zero]
  have := congrFun (mvn T φ u (Pi.single j 1) w) i
  rw [e, Function.comp_apply] at this
  simp only [LR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, of_apply, map_mul,
    map_ofNat, this]

private def kv (R : Type) [CommRing R] [Algebra ℝ R] (a b c : ℝ) (u z : Fin 16 → R) :
    Fin 16 → R :=
  SH T R a u *ᵥ (SH T R b u *ᵥ (SH T R c u *ᵥ z))

private lemma kvm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (a b c : ℝ) (u z : Fin 16 → R) :
    φ ∘ kv T R a b c u z = kv T S a b c (φ ∘ u) (φ ∘ z) := by
  rw [kv, mvm, mvm, mvm, SHm, SHm, SHm, kv]

variable {T}

private lemma SHr (b : ℝ) (u : V16) : SH T ℝ b u = T u u - (b * (u ⬝ᵥ u)) • 1 := by
  rw [SH, TRr]; rfl
private lemma SHs (b ρ : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) :
    SH T ℝ b (ρ • v) = (ρ * ρ) • (T v v - b • 1) := by
  rw [SHr, hTs, hnn ρ hv, smul_sub, smul_smul, mul_comm b]
private lemma FFr (b c : ℝ) (u : V16) :
    FF T ℝ b c u = T u u * ((T u u - (b * (u ⬝ᵥ u)) • 1) * (T u u - (c * (u ⬝ᵥ u)) • 1)) := by
  rw [FF, SHr, SHr, TRr]
private lemma FFs (b c ρ : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) :
    FF T ℝ b c (ρ • v) = (ρ * ρ) ^ 3 • (T v v * ((T v v - b • 1) * (T v v - c • 1))) := by
  rw [FF, SHs _ _ hv, SHs _ _ hv, TRr, hTs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
private lemma LRr (u w : V16) : LR T ℝ u w = Lm T u w := by
  ext i j; simp only [LR, Lm, LinearMap.coe_mk, AddHom.coe_mk, of_apply, TRr]
private lemma SHc (b : ℝ) {u : VC} (hu : u ⬝ᵥ u = 1) : SH T ℂ b u = TR T ℂ u u - (b : ℂ) • 1 := by
  rw [SH, hu, mul_one]; rfl

private lemma trX {a b c : ℝ} {P Q R : V16 → M16} {p : ℕ}
    (h : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u))
    (ht : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)) (u : V16) :
    (FF T ℝ b c u).trace = a * (a - b) * (a - c) * p * (u ⬝ᵥ u) ^ 3 := by
  by_cases h0 : u = 0
  · subst h0; simp [FFr]
  obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
  rw [FFs _ _ _ hv, (h v hv).cub, smul_smul, trace_smul, ht v hv, hnn ρ hv, smul_eq_mul]; ring

end PolyTrans

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16}
  (D : D3 T a b c p q r P Q R)
include D

private lemma fullR (u : V16) : TR T ℝ u u * (SH T ℝ a u * (SH T ℝ b u * SH T ℝ c u)) = 0 := by
  by_cases h0 : u = 0
  · subst h0; simp [TRr]
  obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
  rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, hTs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).full, smul_zero]

private lemma idR (u z : V16) :
    (a ^ 2 * (u ⬝ᵥ u) ^ 4) • FF T ℝ b c (kv T ℝ a b c u z) =
      ((kv T ℝ a b c u z ⬝ᵥ kv T ℝ a b c u z) ^ 2) •
        ((LR T ℝ u (kv T ℝ a b c u z)).transpose * FF T ℝ b c u *
          LR T ℝ u (kv T ℝ a b c u z)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = kv T ℝ a b c u z := ⟨_, rfl⟩
  have kw : T u u *ᵥ w = 0 := by
    have := congrArg (fun M => M *ᵥ z) (D.fullR u)
    rw [hw, kv]; simpa only [← mulVec_mulVec, TRr, zero_mulVec] using this
  rw [← hw]
  by_cases h0 : u = 0
  · subst h0; simp [FFr, LRr]
  obtain ⟨ρ, v, hr0, hv, rfl⟩ := normalize h0
  have kvw : T v v *ᵥ w = 0 := by
    rw [hTs, smul_mulVec] at kw
    exact (smul_eq_zero.1 kw).resolve_left (mul_ne_zero hr0 hr0)
  have Ls : Lm T (ρ • v) w = ρ • Lm T v w := mext fun y => by
    rw [Lspec, smul_mulVec, Lspec, map_smul, LinearMap.smul_apply, smul_mulVec, smul_comm]
  rw [FFr, D.rigP hv kvw, FFs _ _ _ hv, (D.tr v hv).cub, LRr, Ls, hnn ρ hv]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := D.ha.ne
  field_simp

private lemma no8 (u : VC) (h : 9 ≤ (TR T ℂ u u).rank) : False := by
  obtain ⟨L, K, hLK⟩ := minor9 (TR T ℂ u u) h
  apply hLK
  exact trans (ι := Fin 16 ⊕ ((Fin 9 × Fin 16) ⊕ (Fin 16 × Fin 9)))
    (fun R _ _ x =>
      ((Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))) *
        TR T R (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)) *
        (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j)))) : Matrix (Fin 9) (Fin 9) R).det)
    (fun R S _ _ _ _ φ x => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
        TRn, of_apply]
      rfl)
    (fun x => by
      simp only [TRr]
      by_contra hd
      have h1 := Matrix.rank_of_isUnit _
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
      rw [Fintype.card_fin] at h1
      have h2 := (Matrix.rank_mul_le_left _ _).trans
        (Matrix.rank_mul_le_right
          (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j))) : Matrix (Fin 9) (Fin 16) ℝ)
          (T (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)))) |> (h1.symm.le.trans ·)
      by_cases h0 : (fun i => x (Sum.inl i) : V16) = 0
      · rw [h0] at h2; simp at h2
      · rw [D.hr _ h0] at h2; omega)
    (Sum.elim u (Sum.elim (fun i => L i.1 i.2) fun i => K i.1 i.2))

omit D in
private lemma trC {a b c : ℝ} {P Q R : V16 → M16} {p : ℕ}
    (h : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u))
    (ht : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)) {u : VC} (hu : u ⬝ᵥ u = 1) :
    (TR T ℂ u u * ((TR T ℂ u u - (b : ℂ) • 1) * (TR T ℂ u u - (c : ℂ) • 1))).trace =
      (a : ℂ) * (a - b) * (a - c) * p := by
  have := trans (ι := Fin 16)
    (fun R _ _ x =>
      (FF T R b c x).trace - algebraMap ℝ R (a * (a - b) * (a - c) * p) * (x ⬝ᵥ x) ^ 3)
    (fun R S _ _ _ _ φ x => by
      rw [map_sub, map_mul, AlgHom.commutes, map_pow, dpn, ← FFm]
      simp only [Matrix.trace, Matrix.diag, map_sum, Matrix.map_apply])
    (fun x => by rw [trX h ht x]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring) u
  rw [FF, SHc _ hu, SHc _ hu, hu] at this
  simp only [Complex.coe_algebraMap] at this
  push_cast at this
  linear_combination this

private lemma mkC : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast D.hb.ne'
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast D.hc.ne'
  have hab : (a : ℂ) - b ≠ 0 := by
    have : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
    exact_mod_cast this
  have hac : (a : ℂ) - c ≠ 0 := by
    have : a - c ≠ 0 := by have := D.ha; have := D.hc; intro h; linarith
    exact_mod_cast this
  have hbc : (b : ℂ) - c ≠ 0 := by
    have : b - c ≠ 0 := sub_ne_zero.2 D.bc
    exact_mod_cast this
  have hba : (b : ℂ) - a ≠ 0 := fun h => hab (by linear_combination -h)
  have hca : (c : ℂ) - a ≠ 0 := fun h => hac (by linear_combination -h)
  have hcb : (c : ℂ) - b ≠ 0 := fun h => hbc (by linear_combination -h)
  have ht : ∀ u v, (TR T ℂ u v).transpose = TR T ℂ u v := fun u v => by
    ext l m
    simp only [transpose_apply, TRa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← congrFun (congrFun (D.ht (Pi.single i 1) (Pi.single k 1)) l) m, transpose_apply]
  have cubG : ∀ {a b c : ℝ}
      (_ : ∀ u : V16, TR T ℝ u u * (SH T ℝ a u * (SH T ℝ b u * SH T ℝ c u)) = 0)
      (u : VC), u ⬝ᵥ u = 1 →
      TR T ℂ u u *
        ((TR T ℂ u u - (a : ℂ) • 1) * ((TR T ℂ u u - (b : ℂ) • 1) * (TR T ℂ u u - (c : ℂ) • 1))) =
        0 := by
    intro a b c h u hu
    ext l m
    have := trans (ι := Fin 16)
      (fun R _ _ x => (TR T R x x * (SH T R a x * (SH T R b x * SH T R c x))) l m)
      (fun R S _ _ _ _ φ x => by
        rw [← TRm T φ, ← SHm T φ, ← SHm T φ, ← SHm T φ]
        simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply])
      (fun x => by rw [h x]; rfl) u
    rw [SHc _ hu, SHc _ hu, SHc _ hu] at this
    exact this
  have hp5 := D.hp5; have hq4 := D.hq4; have hr5 := D.hr5
  have f1 := D.fullR
  have f2 : ∀ u : V16, TR T ℝ u u * (SH T ℝ b u * (SH T ℝ a u * SH T ℝ c u)) = 0 := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp [TRr]
    obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
    rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, hTs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).perm2.full, smul_zero]
  have f3 : ∀ u : V16, TR T ℝ u u * (SH T ℝ c u * (SH T ℝ a u * SH T ℝ b u)) = 0 := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp [TRr]
    obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
    rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, hTs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).perm3.full, smul_zero]
  refine ⟨ha, hb, hc, hab, hac, hbc, fun u v => ?_, ht, fun u v x y => ?_, fun u hu y => ?_,
    fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext l m
    rw [TRa, TRa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [D.hs (Pi.single k 1) (Pi.single i 1), mul_comm (u k)]
  · have := trans (ι := Fin 4 × Fin 16)
      (fun R _ _ x =>
        (TR T R (fun i => x (0, i)) (fun i => x (1, i)) *ᵥ fun i => x (2, i)) ⬝ᵥ
          (fun i => x (3, i)) -
        (TR T R (fun i => x (2, i)) (fun i => x (3, i)) *ᵥ fun i => x (0, i)) ⬝ᵥ
          (fun i => x (1, i)))
      (fun R S _ _ _ _ φ x => by simp only [map_sub, dpn, mvn]; rfl)
      (fun x => by simp only [TRr]; rw [D.hp, sub_self])
      (fun i => (![u, v, x, y] : Fin 4 → VC) i.1 i.2)
    exact sub_eq_zero.1 this
  · simp only [mulVec_mulVec]
    rw [cubG f1 u hu, zero_mulVec]
  · by_contra hh
    have h8 : 9 ≤ (TR T ℂ u u).rank := by omega
    exact D.no8 u h8
  · exact shift3 (mul_ne_zero (mul_ne_zero ha hab) hac) (cubG f1 u hu) (p := p) hp5
      (trC D.tr D.t1 hu)
  · exact shift3 (mul_ne_zero (mul_ne_zero hb hba) hbc) (cubG f2 u hu) (p := q) (by omega)
      (trC (fun v hv => (D.tr v hv).perm2) D.t2 hu)
  · exact shift3 (mul_ne_zero (mul_ne_zero hc hca) hcb) (cubG f3 u hu) (p := r) hr5
      (trC (fun v hv => (D.tr v hv).perm3) D.t3 hu)

private lemma idC (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) {u w : VC} (hu : u ⬝ᵥ u = 1)
    (hk : TR T ℂ u u *ᵥ w = 0) (l i : Fin 16) :
    (a : ℂ) ^ 2 * FF T ℂ b c w l i =
      (w ⬝ᵥ w) ^ 2 * ((LR T ℂ u w).transpose * FF T ℂ b c u * LR T ℂ u w) l i := by
  obtain ⟨z, hz⟩ : ∃ z, z = (-((a : ℂ) * b * c))⁻¹ • w := ⟨_, rfl⟩
  have k0 : (-((a : ℂ) * b * c)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero C.a0 C.b0) C.c0)
  have sh : ∀ (s : ℝ) (t : ℂ), SH T ℂ s u *ᵥ (t • w) = (-(s : ℂ) * t) • w := fun s t => by
    rw [SH, sub_mulVec, mulVec_smul, hk, smul_zero, hu, smul_mulVec, one_mulVec, smul_smul,
      mul_one, zero_sub, ← neg_smul, neg_mul]; rfl
  have wz : kv T ℂ a b c u z = w := by
    rw [kv, hz, sh, sh, sh]
    have e : -(a : ℂ) * (-(b : ℂ) * (-(c : ℂ) * (-((a : ℂ) * b * c))⁻¹)) = 1 := by
      rw [show -(a : ℂ) * (-(b : ℂ) * (-(c : ℂ) * (-((a : ℂ) * b * c))⁻¹)) =
        (-((a : ℂ) * b * c)) * (-((a : ℂ) * b * c))⁻¹ by ring]
      exact mul_inv_cancel₀ k0
    rw [e, one_smul]
  have := trans (ι := Fin 2 × Fin 16)
    (fun R _ _ x =>
      (algebraMap ℝ R (a ^ 2) * ((fun i => x (0, i)) ⬝ᵥ (fun i => x (0, i))) ^ 4) *
        FF T R b c (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i))) l i -
      ((kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)) ⬝ᵥ
        kv T R a b c (fun i => x (0, i)) (fun i => x (1, i))) ^ 2) *
        ((LR T R (fun i => x (0, i))
          (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)))).transpose *
          FF T R b c (fun i => x (0, i)) *
          LR T R (fun i => x (0, i))
            (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)))) l i)
    (fun R S _ _ _ _ φ x => by
      have e0 : (φ ∘ fun i => x (0, i)) = fun i => (φ ∘ x) (0, i) := rfl
      have e1 : (φ ∘ fun i => x (1, i)) = fun i => (φ ∘ x) (1, i) := rfl
      rw [← e0, ← e1, ← kvm T φ, ← FFm T φ, ← FFm T φ, ← LRm T φ]
      simp only [map_sub, map_mul, map_pow, AlgHom.commutes, dpn, Matrix.mul_apply, map_sum,
        Matrix.map_apply, Matrix.transpose_apply])
    (fun x => by
      have := congrFun (congrFun (D.idR (fun i => x (0, i)) (fun i => x (1, i))) l) i
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [this, sub_self])
    (fun i => (![u, z] : Fin 2 → VC) i.1 i.2)
  have e0 : (fun i => (![u, z] : Fin 2 → VC) 0 i) = u := rfl
  have e1 : (fun i => (![u, z] : Fin 2 → VC) 1 i) = z := rfl
  simp only [e0, e1, wz, hu, one_pow, mul_one, Complex.coe_algebraMap] at this
  push_cast at this
  exact sub_eq_zero.1 this

private lemma van (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) (z : VC) (hz : z ⬝ᵥ z = 0) :
    TR T ℂ z z * (TR T ℂ z z * TR T ℂ z z) = 0 := by
  have nul : ∀ (b c : ℝ) (w : VC), w ⬝ᵥ w = 0 →
      FF T ℂ b c w = TR T ℂ w w * (TR T ℂ w w * TR T ℂ w w) := fun b c w hw => by
    simp only [FF, SH, hw, mul_zero, zero_smul, sub_zero]
  rw [← nul b c z hz]
  ext l i
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 16) ℝ,
      f = FF T (MvPolynomial (Fin 16) ℝ) b c MvPolynomial.X l i := ⟨_, rfl⟩
  have ev : ∀ z : VC, MvPolynomial.aeval z f = FF T ℂ b c z l i := by
    intro z
    have e : (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] ℂ) ∘ MvPolynomial.X = z :=
      funext fun i => MvPolynomial.aeval_X z i
    have := congrFun (congrFun
      (FFm T (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] ℂ) b c MvPolynomial.X) l) i
    rw [e, Matrix.map_apply, ← hf] at this
    exact this
  rw [← ev, Matrix.zero_apply]
  refine C3.all C.hs f (fun w hw w0 hm => ?_) z hz
  rw [ev]
  by_cases hn : ∃ x, TR T ℂ w w *ᵥ x = 0 ∧ x ⬝ᵥ x ≠ 0
  · obtain ⟨u, u1, hk⟩ := C.max_case hw w0 hm hn
    have := D.idC C u1 hk l i
    rw [hw, zero_pow two_ne_zero, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ C.a0)
  · push Not at hn
    rw [nul b c w hw, iso_sq (C.ht w w) (C.rk w) hn, Matrix.mul_zero, Matrix.zero_apply]

end D3

private lemma pair_T {T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, T i j k l = -T j i k l)
    (h2 : ∀ i j k l, T i j k l = -T i j l k)
    (h3 : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0) (i j k l : Fin 16) :
    T i j k l = T k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h2 i j k l, h2 j k i l, h2 k i j l, h1 k l i j, h2 k l i j, h1 l i j k, h2 l i j k,
    h1 j k l i, h2 j k l i, h1 l i k j, h1 i k j l, h2 i k j l, h1 l j i k, h2 l j i k,
    h1 j l k i, h2 j l k i, h1 k l j i, h1 i j l k, h1 j l i k, h2 j l i k, h1 i l j k,
    h2 i l j k, h1 k j l i, h1 k i l j]

private noncomputable def mkBil (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) :
    V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16 :=
  LinearMap.mk₂ ℝ
    (fun u v => Matrix.of fun l i =>
      ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * T i j k l)
    (fun u u' v => by
      ext l i
      simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun c u v => by
      ext l i
      simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun u v v' => by
      ext l i
      simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun c u v => by
      ext l i
      simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)

private lemma mkBil_apply (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u v : V16) (l i : Fin 16) :
    mkBil T u v l i = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * T i j k l := rfl

private lemma mkBil_diag (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : V16) :
    mkBil T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l := by
  ext l i
  rw [mkBil_apply, of_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma sum4_rev (f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

private lemma Lm_mkBil (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u w : V16) :
    Lm (mkBil T) u w = Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l) := by
  ext l m
  simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, of_apply, mulVec, dotProduct, mkBil_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  have s1 : ∑ j, ∑ k, 2 * ((1 / 2 : ℝ) *
      (u j * (Pi.single m (1 : ℝ) : V16) k + (Pi.single m (1 : ℝ) : V16) j * u k) *
      T i j k l * w i) =
      (∑ j, ∑ k, (Pi.single m (1 : ℝ) : V16) k * (w i * u j * T i j k l)) +
      (∑ j, ∑ k, (Pi.single m (1 : ℝ) : V16) j * (w i * u k * T i j k l)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [s1]
  have p1 : ∑ j, ∑ k, (Pi.single m (1 : ℝ) : V16) k * (w i * u j * T i j k l) =
      ∑ j, w i * u j * T i j m l := by
    simp [Pi.single_apply]
  have p2 : ∑ j, ∑ k, (Pi.single m (1 : ℝ) : V16) j * (w i * u k * T i j k l) =
      ∑ k, w i * u k * T i m k l := by
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  rw [p1, p2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma TR_mkBil (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (z : VC) :
    TR (mkBil T) ℂ z z = Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ) := by
  ext l i
  rw [TRa, of_apply]
  have hsingle : ∀ j k : Fin 16,
      mkBil T (Pi.single j 1) (Pi.single k 1) l i = (1 / 2 : ℝ) * (T i j k l + T i k j l) := by
    intro j k
    rw [mkBil_apply]
    have s1 : ∑ a, ∑ b, (1 / 2 : ℝ) *
        ((Pi.single j (1 : ℝ) : V16) a * (Pi.single k (1 : ℝ) : V16) b +
          (Pi.single k (1 : ℝ) : V16) a * (Pi.single j (1 : ℝ) : V16) b) * T i a b l =
        (∑ a, ∑ b, (Pi.single j (1 : ℝ) : V16) a *
          ((Pi.single k (1 : ℝ) : V16) b * ((1 / 2 : ℝ) * T i a b l))) +
        (∑ a, ∑ b, (Pi.single k (1 : ℝ) : V16) a *
          ((Pi.single j (1 : ℝ) : V16) b * ((1 / 2 : ℝ) * T i a b l))) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [s1]
    simp [Pi.single_apply]
    ring
  simp only [hsingle, Complex.coe_algebraMap]
  push_cast
  have splitC : ∑ j, ∑ k, z j * z k * ((1 / 2 : ℂ) * ((T i j k l : ℂ) + (T i k j l : ℂ))) =
      (1 / 2 : ℂ) * (∑ j, ∑ k, z j * z k * (T i j k l : ℂ)) +
      (1 / 2 : ℂ) * (∑ j, ∑ k, z j * z k * (T i k j l : ℂ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [splitC]
  have swapC : ∑ j, ∑ k, z j * z k * (T i k j l : ℂ) = ∑ j, ∑ k, z j * z k * (T i j k l : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [swapC]
  ring

private lemma solve_H2 :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro T a b c P Q R hT hord hspec hrig z hz
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨ha, hc, hcb⟩ := hord
  have hb : 0 < b := hc.trans hcb
  have hbc : b ≠ c := hcb.ne'
  have hp4 := pair_T h1 h2 h3
  let B := mkBil T
  have hs : ∀ u v, B u v = B v u := fun u v => by
    ext l i; rw [mkBil_apply, mkBil_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have ht : ∀ u v, (B u v).transpose = B u v := fun u v => by
    ext l i
    rw [transpose_apply, mkBil_apply, mkBil_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : T l k j i = T i j k l := by rw [hp4 l k j i, h1 j i l k, h2 i j l k, neg_neg]
    rw [this]; ring
  have hp : ∀ u v x y, (B u v).mulVec x ⬝ᵥ y = (B x y).mulVec u ⬝ᵥ v := by
    have e : ∀ u v x y : V16, (B u v).mulVec x ⬝ᵥ y =
        ∑ l, ∑ i, ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k * x i * y l) * (T i j k l + T i k j l) := by
      intro u v x y
      simp only [B, mulVec, dotProduct, mkBil_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      have a1 : ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * T i j k l * x i * y l =
          ∑ j, ∑ k, (1 / 2 : ℝ) * (v k * u j) * T i k j l * x i * y l := Finset.sum_comm
      have a2 : ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * T i j k l * x i * y l =
          ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k) * T i j k l * x i * y l +
          ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * T i j k l * x i * y l := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [a2, a1]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    intro u v x y
    rw [e u v x y, e x y u v, sum4_rev fun l i j k =>
      (1 / 2 : ℝ) * (x j * y k * u i * v l) * (T i j k l + T i k j l)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have a1 : T j i l k = T i j k l := by rw [h1 j i l k, h2 i j l k, neg_neg]
    have a2 : T j l i k = T i k j l := hp4 j l i k
    rw [a1, a2]; ring
  have hk0 : ∀ u : V16, u ⬝ᵥ u = 1 → (B u u).mulVec u = 0 := by
    intro u _
    rw [show B u u = _ from mkBil_diag T u]
    ext l
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * T i j k l) * u i =
        -∑ i, (∑ j, ∑ k, u j * u k * T i j k l) * u i := by
      conv_lhs => simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [h1 j i k l]; ring
    linarith
  have htr : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (B u u) (P u) (Q u) (R u) := by
    intro u hu
    obtain ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oPR, oQR, -, -, -, hJ⟩ := hspec u hu
    have oQP : Q u * P u = 0 := by
      have := congrArg Matrix.transpose oPQ
      rwa [transpose_mul, sQ, sP, transpose_zero] at this
    have oRP : R u * P u = 0 := by
      have := congrArg Matrix.transpose oPR
      rwa [transpose_mul, sR, sP, transpose_zero] at this
    have oRQ : R u * Q u = 0 := by
      have := congrArg Matrix.transpose oQR
      rwa [transpose_mul, sR, sQ, transpose_zero] at this
    exact ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oQP, oPR, oRP, oQR, oRQ,
      (mkBil_diag T u).trans hJ⟩
  have hrigR : ∀ u : V16, u ⬝ᵥ u = 1 → ∀ w : V16, (B u u).mulVec w = 0 →
      ∀ x : V16, (R u).mulVec x = x → HH B c u w x = 0 := by
    intro u hu w hw x hx
    have hw' : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l).mulVec w = 0 := by
      rwa [← mkBil_diag T u]
    have hL := hrig u hu w hw' x hx
    rw [← Lm_mkBil T u w] at hL
    have Tx : (B u u).mulVec x = c • x := by
      rw [← hx, mulVec_mulVec, (htr u hu).JR, smul_mulVec]
    rw [HH, show Lm B u w = Lm (mkBil T) u w from rfl, hL, Tx, smul_smul]
    have : c ^ 2 * ∑ i, w i * w i = c * (w ⬝ᵥ w) * c := by simp only [dotProduct]; ring
    rw [this, sub_self]
  have D : D3 B a b c 3 4 1 P Q R :=
    ⟨ha, hb, hc, hbc, rfl, by decide, le_rfl, by decide, hs, ht, hp, htr,
      fun u hu => by rw [(hspec u hu).2.2.2.2.2.2.2.2.2.1]; norm_num,
      fun u hu => by rw [(hspec u hu).2.2.2.2.2.2.2.2.2.2.1]; norm_num,
      fun u hu => by rw [(hspec u hu).2.2.2.2.2.2.2.2.2.2.2.1]; norm_num,
      hk0, hrigR⟩
  have hvan := D.van D.mkC z hz
  rwa [show TR B ℂ z z = Matrix.of fun l i => ∑ j, ∑ k, z j * z k * (T i j k l : ℂ) from
    TR_mkBil T z] at hvan

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.solve_H2
