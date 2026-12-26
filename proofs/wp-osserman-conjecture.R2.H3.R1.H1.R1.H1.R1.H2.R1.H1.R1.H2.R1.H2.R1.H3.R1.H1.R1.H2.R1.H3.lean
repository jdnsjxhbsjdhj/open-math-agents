import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-
Proof of H3 of sub-reduction H2.R1:
From cube-vanishing of the complexified Jacobi matrix on the complex null cone, odd-degree
polynomial factorization of the rank-one eigenprojection R and null-cone norm division yield
a quadratic tensor representation of R on the unit sphere.

Credit: @bigdegenenergy
-/

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3

open scoped BigOperators
open MvPolynomial Matrix
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.LF
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.OQ

private noncomputable def rnz (x : Fin 16 → ℝ) : Fin 16 → ℝ := (√(x ⬝ᵥ x))⁻¹ • x

private lemma rnz_unit {x : Fin 16 → ℝ} (hx : 0 < x ⬝ᵥ x) : rnz x ⬝ᵥ rnz x = 1 := by
  rw [rnz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private def DualP (Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ w : Fin 16 → ℝ, ∑ i, w i * w i = 1 →
    (Q u).mulVec w = w → ∀ x : ℝ,
      (Real.cos x • u + Real.sin x • w) ⬝ᵥ (Real.cos x • u + Real.sin x • w) = 1 ∧
      (-Real.sin x • u + Real.cos x • w) ⬝ᵥ (-Real.sin x • u + Real.cos x • w) = 1 ∧
      (Q (Real.cos x • u + Real.sin x • w)).mulVec (-Real.sin x • u + Real.cos x • w) =
        -Real.sin x • u + Real.cos x • w

private lemma symm_zero_proj {M : Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : M.transpose = M) (h2 : M * M = M) (h3 : M.trace = 0) : M = 0 := by
  ext i j
  have hz : ∑ a, ∑ b, M a b * M a b = 0 := by
    have : (M * M.transpose).trace = 0 := by rw [h1, h2, h3]
    simpa [Matrix.trace, Matrix.mul_apply] using this
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_self_nonneg (M a b)).1 hz i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_self_nonneg (M i b)).1 h4 j (Finset.mem_univ j))

private lemma norm_hom : (∑ i : Fin 16, X i * X i : MvPolynomial (Fin 16) ℝ).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

private lemma norm_eval (u : Fin 16 → ℝ) :
    eval u (∑ i : Fin 16, X i * X i : MvPolynomial (Fin 16) ℝ) = ∑ i, u i * u i := by
  simp

private abbrev Jac (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

private def Spec (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
    (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
      Jac R u * E t u = t • E t u) ∧
    (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
    ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u

private def F4 (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R i j k l

section T3
variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

private lemma F4_jac (u v w : Fin 16 → ℝ) : w ⬝ᵥ (Jac R u).mulVec v = F4 R v u u w := by
  simp only [F4, Jac, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma F4_add1 (a a' b c d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R (x • a + y • a') b c d = x * F4 R a b c d + y * F4 R a' b c d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma F4_add2 (a b b' c d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R a (x • b + y • b') c d = x * F4 R a b c d + y * F4 R a b' c d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma F4_add3 (a b c c' d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R a b (x • c + y • c') d = x * F4 R a b c d + y * F4 R a b c' d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma F4_12 (h : ∀ i j k l, R i j k l = -R j i k l) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = -F4 R b a c d := by
  simp only [F4]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [h j i]; ring

private lemma F4_34 (h : ∀ i j k l, R i j k l = -R i j l k) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = -F4 R a b d c := by
  simp only [F4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h i j l k]; ring

private lemma pair (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h2 i j k l, h2 j k i l, h2 k i j l, h1 k l i j, h2 k l i j, h1 l i j k, h2 l i j k,
    h1 j k l i, h2 j k l i, h1 l i k j, h1 i k j l, h2 i k j l, h1 l j i k, h2 l j i k,
    h1 j l k i, h2 j l k i, h1 k l j i, h1 i j l k, h1 j l i k, h2 j l i k, h1 i l j k,
    h2 i l j k, h1 k j l i, h1 k i l j]

private lemma F4_pair (h : ∀ i j k l, R i j k l = R k l i j) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = F4 R c d a b := by
  have e : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp only [F4]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [h k l i j]; ring

private lemma mem_eig {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) {u v : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1)
    (huv : u ⬝ᵥ v = 0) (hv : (Jac R u).mulVec v = t • v) : (E t u).mulVec v = v := by
  classical
  obtain ⟨h1, h2, h3⟩ := h u hu
  have hs : v = ∑ s ∈ σ, (E s u).mulVec v := by
    have := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M.mulVec v) h3
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
      Matrix.vecMulVec_mulVec, huv] at this
    rw [this]; simp
  have hz : ∀ s ∈ σ, s ≠ t → (E s u).mulVec v = 0 := by
    intro s hs' hst
    have e0 : ∀ r ∈ σ, E s u * (Jac R u * E r u) = if r = s then s • E s u else 0 := by
      intro r hr
      rw [(h1 r hr).2.2.2, Matrix.mul_smul]
      split_ifs with hrs
      · rw [hrs, (h1 s hs').2.1]
      · rw [h2 s hs' r hr (Ne.symm hrs), smul_zero]
    have e1 : (E s u).mulVec ((Jac R u).mulVec v) = s • (E s u).mulVec v := by
      conv_lhs => rw [hs]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_mulVec]
      rw [Finset.sum_congr rfl fun r hr => by rw [e0 r hr], Finset.sum_eq_single_of_mem s hs']
      · rw [if_pos rfl, Matrix.smul_mulVec]
      · intro r _ hr; rw [if_neg hr, Matrix.zero_mulVec]
    rw [hv, Matrix.mulVec_smul] at e1
    have e2 : (t - s) • (E s u).mulVec v = 0 := by rw [sub_smul, e1, sub_self]
    exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm hst))
  conv_rhs => rw [hs]
  exact (Finset.sum_eq_single_of_mem t ht hz).symm

private lemma eig_sym (hp : ∀ i j k l, R i j k l = R k l i j)
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k) (u : Fin 16 → ℝ) :
    (Jac R u).transpose = Jac R u := by
  ext l i
  simp only [Jac, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp l k j i, h1 j i l k, h2 i j k l]; ring

private lemma duality {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hc : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1)
    {u w : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) (hw : ∑ i, w i * w i = 1)
    (hq : (E t u).mulVec w = w) : (Jac R w).mulVec u = t • u := by
  have hp := pair h1 h2 h3
  have hww : w ⬝ᵥ w = 1 := hw
  have huu : u ⬝ᵥ u = 1 := hu
  have hJw : (Jac R u).mulVec w = t • w := by
    conv_lhs => rw [← hq]
    rw [Matrix.mulVec_mulVec, ((h u hu).1 t ht).2.2.2, Matrix.smul_mulVec, hq]
  have key : ∀ x : Fin 16 → ℝ, x ⬝ᵥ x = 1 → u ⬝ᵥ x = 0 → F4 R w u x w = 0 := by
    intro x hx hux
    have hxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hux
    have hS : ∀ s : ℝ,
        ∑ i, (Real.cos s • u + Real.sin s • x) i * (Real.cos s • u + Real.sin s • x) i = 1 := by
      intro s
      change (Real.cos s • u + Real.sin s • x) ⬝ᵥ (Real.cos s • u + Real.sin s • x) = 1
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hx, huu, hux,
        hxu, smul_eq_mul]
      linear_combination Real.cos_sq_add_sin_sq s
    obtain ⟨e, he⟩ : ∃ e : ℝ → Fin 16 → ℝ,
        ∀ s, e s = (E t (Real.cos s • u + Real.sin s • x)).mulVec w := ⟨_, fun _ => rfl⟩
    have hec : Continuous e := by
      have : Continuous fun s : ℝ => E t (Real.cos s • u + Real.sin s • x) :=
        hc.comp (f := fun s : ℝ => (⟨Real.cos s • u + Real.sin s • x, hS s⟩ :
          {u : Fin 16 → ℝ // ∑ i, u i * u i = 1})) (Continuous.subtype_mk (by fun_prop) _)
      rw [show e = _ from funext he]
      exact this.matrix_mulVec continuous_const
    have he0 : e 0 = w := by rw [he]; simp [hq]
    have hid : ∀ s : ℝ, Real.sin s * (Real.cos s * (F4 R (e s) u x w + F4 R (e s) x u w) +
        Real.sin s * (F4 R (e s) x x w - F4 R (e s) u u w)) = 0 := by
      intro s
      have e1 : (Jac R (Real.cos s • u + Real.sin s • x)).mulVec (e s) = t • e s := by
        rw [he, Matrix.mulVec_mulVec, ((h _ (hS s)).1 t ht).2.2.2, Matrix.smul_mulVec]
      have e2 := congrArg (fun v => w ⬝ᵥ v) e1
      simp only [F4_jac, F4_add2, F4_add3, dotProduct_smul, smul_eq_mul] at e2
      have e3 : F4 R (e s) u u w = t * (w ⬝ᵥ e s) := by
        rw [← F4_jac, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, eig_sym hp h1 h2, hJw,
          smul_dotProduct, smul_eq_mul]
      linear_combination e2 - e3 + F4 R (e s) u u w * (1 - Real.cos_sq_add_sin_sq s)
    have cF : ∀ b c : Fin 16 → ℝ, Continuous fun s => F4 R (e s) b c w := by
      intro b c; unfold F4
      have : ∀ i, Continuous fun s => e s i := fun i => (continuous_apply i).comp hec
      fun_prop
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = Real.cos s * (F4 R (e s) u x w + F4 R (e s) x u w) +
        Real.sin s * (F4 R (e s) x x w - F4 R (e s) u u w) := ⟨_, fun _ => rfl⟩
    have cg : Continuous g := by
      rw [show g = _ from funext hg]
      exact (Real.continuous_cos.mul ((cF _ _).add (cF _ _))).add
        (Real.continuous_sin.mul ((cF _ _).sub (cF _ _)))
    have h0 : g 0 = 0 := by
      have t1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g 0)) :=
        cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hpos : 0 < Real.sin s :=
          Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_gt_three]))
        have := hid s
        rw [← hg] at this
        exact ((mul_eq_zero.1 this).resolve_left hpos.ne').symm
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]; infer_instance
      exact tendsto_nhds_unique t1 t2
    rw [hg, he0] at h0
    simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h0
    have e4 : F4 R w x u w = F4 R w u x w := by
      rw [F4_pair hp, F4_12 h1, F4_34 h2, neg_neg]
    linarith
  have huu2 : u ⬝ᵥ (Jac R w).mulVec u = t := by
    have e1 : F4 R w u u w = t := by rw [← F4_jac, hJw, dotProduct_smul, hww, smul_eq_mul, mul_one]
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]; exact e1
  obtain ⟨y, hy⟩ : ∃ y, y = (Jac R w).mulVec u - t • u := ⟨_, rfl⟩
  have huy : u ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, huu2, dotProduct_smul, huu, smul_eq_mul, mul_one, sub_self]
  by_cases hy0 : y = 0
  · rw [hy0] at hy; exact sub_eq_zero.1 hy.symm
  exfalso
  have hpos : 0 < y ⬝ᵥ y := T0.dot_self_pos hy0
  have hk := key (rnz y) (rnz_unit hpos) (by rw [rnz, dotProduct_smul, huy, smul_zero])
  have e5 : y ⬝ᵥ (Jac R w).mulVec u = F4 R w u y w := by
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]
  have e6 : F4 R w u (rnz y) w = (√(y ⬝ᵥ y))⁻¹ * F4 R w u y w := by
    have := F4_add3 (R := R) w u y 0 w (√(y ⬝ᵥ y))⁻¹ 0
    simpa [rnz] using this
  rw [e6] at hk
  have e7 := (mul_eq_zero.1 hk).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hpos).ne')
  have e8 : y ⬝ᵥ y = 0 := by
    have hyu : y ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huy
    have e9 := congrArg (fun v => y ⬝ᵥ v) hy
    simp only [dotProduct_sub, e5, e7, dotProduct_smul, hyu, smul_zero, sub_zero] at e9
    exact e9
  exact hpos.ne' e8

private lemma dual {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hc : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1)
    (hE0 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (E t u).mulVec u = 0) : DualP (E t) := by
  intro u hu w hw hq x
  have huu : u ⬝ᵥ u = 1 := hu
  have hww : w ⬝ᵥ w = 1 := hw
  have huw : u ⬝ᵥ w = 0 := by
    rw [← hq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ((h u hu).1 t ht).1, hE0 u hu,
      zero_dotProduct]
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  have hJw : (Jac R u).mulVec w = t • w := by
    conv_lhs => rw [← hq]
    rw [Matrix.mulVec_mulVec, ((h u hu).1 t ht).2.2.2, Matrix.smul_mulVec, hq]
  have hJu := duality h1 h2 h3 h ht hc hu hw hq
  have cs := Real.cos_sq_add_sin_sq x
  have a1 : (Real.cos x • u + Real.sin x • w) ⬝ᵥ (Real.cos x • u + Real.sin x • w) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw,
      hwu, smul_eq_mul]
    linear_combination cs
  have a2 : (-Real.sin x • u + Real.cos x • w) ⬝ᵥ (-Real.sin x • u + Real.cos x • w) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw,
      hwu, smul_eq_mul]
    linear_combination cs
  refine ⟨a1, a2, mem_eig h ht a1 ?_ ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw,
      hwu, smul_eq_mul]
    ring
  · have ext : ∀ a b : Fin 16 → ℝ, (∀ z, z ⬝ᵥ a = z ⬝ᵥ b) → a = b := by
      intro a b hab
      funext i
      have := hab (Pi.single i 1)
      simpa using this
    refine ext _ _ fun z => ?_
    have z1 : ∀ c d, F4 R u u c d = 0 := fun c d => by linarith [F4_12 h1 u u c d]
    have z2 : ∀ c d, F4 R w w c d = 0 := fun c d => by linarith [F4_12 h1 w w c d]
    have z3 : F4 R w u u z = t * (z ⬝ᵥ w) := by
      rw [← F4_jac, hJw, dotProduct_smul, smul_eq_mul]
    have z4 : F4 R u w w z = t * (z ⬝ᵥ u) := by
      rw [← F4_jac, hJu, dotProduct_smul, smul_eq_mul]
    have z5 : F4 R w u w z = -(t * (z ⬝ᵥ u)) := by rw [F4_12 h1, z4]
    have z6 : F4 R u w u z = -(t * (z ⬝ᵥ w)) := by rw [F4_12 h1, z3]
    rw [F4_jac]
    simp only [F4_add1, F4_add2, F4_add3, z1, z2, z3, z4, z5, z6, dotProduct_smul, dotProduct_add,
      smul_eq_mul]
    linear_combination (t * (Real.cos x * (z ⬝ᵥ w) - Real.sin x * (z ⬝ᵥ u))) * cs

private lemma jac_self (h1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) :
    (Jac R u).mulVec u = 0 := by
  funext l
  have e1 : F4 R u u u (Pi.single l 1) = 0 := by linarith [F4_12 h1 u u u (Pi.single l 1)]
  rw [← F4_jac] at e1
  simpa using e1

private lemma E_self {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    (E t u).mulVec u = 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := h u hu
  have huu : u ⬝ᵥ u = 1 := hu
  have e1 : E t u * ∑ s ∈ σ, E s u = E t u := by
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t ht, (h1 t ht).2.1]
    intro s hs hst
    exact h2 t ht s hs (Ne.symm hst)
  rw [← e1, h3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, huu]
  simp

private noncomputable def polyNorm : MvPolynomial (Fin 16) ℝ := ∑ i : Fin 16, X i * X i

private noncomputable def polyJac (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) :
    Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
  Matrix.of fun l i => ∑ j, ∑ k, X j * X k * C (R i j k l)

private noncomputable def polyTangent : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
  polyNorm • 1 - Matrix.vecMulVec X X

private noncomputable def polyFilter (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) :
    List ℝ → Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)
  | [] => polyTangent
  | a :: L => (polyJac R - (C a * polyNorm) • 1) * polyFilter R L

private lemma eval_q (r : ℝ) {v : Fin 16 → ℝ} (hv : v ⬝ᵥ v = 1) : eval (r • v) polyNorm = r * r := by
  have : eval (r • v) polyNorm = (r • v) ⬝ᵥ (r • v) := by simp [polyNorm, dotProduct]
  rw [this, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

private lemma eval_shift (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a r : ℝ)
    {v : Fin 16 → ℝ} (hv : v ⬝ᵥ v = 1) :
    (polyJac R - (C a * polyNorm) • 1).map (eval (r • v)) =
      (r * r) • (Jac R v - a • 1) := by
  have hn : eval (r • v) polyNorm = r * r := eval_q r hv
  ext l i
  dsimp only [Jac]
  have : ∑ j, ∑ k, r * v j * (r * v k) * R i j k l = r * r * ∑ j, ∑ k, v j * v k * R i j k l := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, hn, eval_C, mul_sub, ← this]
  congr 1
  · simp [polyJac]
  · by_cases e : l = i <;> simp [Matrix.one_apply, e] <;> ring

private lemma ev_filter {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) (r : ℝ) {v : Fin 16 → ℝ}
    (hv : v ⬝ᵥ v = 1) : ∀ L : List ℝ,
    (polyFilter R L).map (eval (r • v)) =
      (r * r) ^ (L.length + 1) • ∑ s ∈ σ, (L.map fun a => s - a).prod • E s v
  | [] => by
    have hn : eval (r • v) polyNorm = r * r := eval_q r hv
    have h1 : ∑ s ∈ σ, (([] : List ℝ).map fun a => s - a).prod • E s v = 1 - vecMulVec v v := by
      rw [← (h v hv).2.2]; exact Finset.sum_congr rfl fun s _ => by simp
    rw [h1]
    ext l i
    by_cases e : l = i <;>
      simp [polyFilter, polyTangent, hn, Matrix.vecMulVec_apply, e, Matrix.one_apply] <;> ring
  | a :: L => by
    rw [polyFilter, Matrix.map_mul, eval_shift R a r hv, ev_filter hR1 h r hv L, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, List.length_cons, pow_succ' _ (L.length + 1)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_smul, Matrix.sub_mul, ((h v hv).1 s hs).2.2.2, Matrix.smul_mul, Matrix.one_mul,
      ← sub_smul, smul_smul, List.map_cons, List.prod_cons, mul_comm]

private lemma ev_single {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 →
      (polyFilter R (σ.erase t).toList).map (eval (r • v)) =
        ((r * r) ^ ((σ.erase t).card + 1) * κ) • E t v := by
  refine ⟨((σ.erase t).toList.map fun a => t - a).prod, List.prod_ne_zero ?_, fun r v hv => ?_⟩
  · rw [List.mem_map]
    rintro ⟨s, hs, he⟩
    exact (Finset.mem_erase.1 (Finset.mem_toList.1 hs)).1 (sub_eq_zero.1 he).symm
  · rw [ev_filter hR1 h r hv, Finset.length_toList,
      Finset.sum_eq_single_of_mem t ht fun s hs hst => ?_, smul_smul]
    rw [List.prod_eq_zero
      (List.mem_map.2 ⟨s, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hst, hs⟩), sub_self s⟩),
      zero_smul]

private lemma unit_scale (x : Fin 16 → ℝ) : ∃ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 ∧ x = r • v := by
  by_cases hx : x = 0
  · exact ⟨0, Pi.single 0 1, by simp, by rw [hx, zero_smul]⟩
  · obtain ⟨r, _, u, hu, h⟩ := T2.sph hx
    exact ⟨r, u, hu, by rw [h]; rfl⟩

private lemma poly_proj (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) (t : ℝ)
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) (ht : t ∈ σ) :
    ∃ (d : ℕ) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)),
      d ≠ 0 ∧ (∀ l i, (w l i).IsHomogeneous (2 * d)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → E t u = Matrix.of fun l i => eval u (w l i) := by
  obtain ⟨κ, _, hκ⟩ := ev_single hR1 h ht
  have e : ∀ l i (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 →
      eval (r • v) (C κ⁻¹ * polyFilter R (σ.erase t).toList l i) =
        (r * r) ^ ((σ.erase t).card + 1) * E t v l i := by
    intro l i r v hv
    have := congrFun (congrFun (hκ r v hv) l) i
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [map_mul, eval_C, this]; field_simp
  refine ⟨(σ.erase t).card + 1, Matrix.of fun l i => C κ⁻¹ * polyFilter R (σ.erase t).toList l i,
    Nat.succ_ne_zero _, fun l i => ?_, fun u hu => ?_⟩
  · refine T2.homog_of_eval fun r x => ?_
    obtain ⟨ρ, v, hv, rfl⟩ := unit_scale x
    have h1 : (fun i => r * (ρ • v) i) = (r * ρ) • v := by funext i; simp [mul_assoc]
    rw [h1, Matrix.of_apply, e l i _ v hv, e l i _ v hv, pow_mul]
    rw [show r * ρ * (r * ρ) = r ^ 2 * (ρ * ρ) by ring, mul_pow]; ring
  · ext l i
    have := e l i 1 u hu
    rw [one_smul, one_mul, one_pow, one_mul] at this
    rw [Matrix.of_apply, Matrix.of_apply, this]

private lemma sq_hom {p g : MvPolynomial (Fin 16) ℝ} {D : ℕ}
    (h : p ^ 2 = g) (hg : g.IsHomogeneous (2 * D)) : p.IsHomogeneous D := by
  refine T2.homog_of_eval fun t x => ?_
  have h1 := T2.scal (map Complex.ofRealHom p) D x (fun t _ => by
    have e : ∀ y : Fin 16 → ℝ,
        Complex.normSq (eval (fun i => ((y i : ℝ) : ℂ)) (map Complex.ofRealHom p)) = eval y g :=
      fun y => by rw [T2.ev_real, Complex.normSq_ofReal, ← h, map_pow, pow_two]
    have e1 := e fun i => t * x i
    rw [e1, e x, T2.eval_scale hg]) t
  have e2 := T2.ev_real p fun i => t * x i
  rw [e2, T2.ev_real] at h1
  exact_mod_cast h1

private lemma proj_one {W : Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : W.transpose = W) (h2 : W * W = W) (h3 : W.trace = 1) :
    ∃ a : Fin 16 → ℝ, W = vecMulVec a a := by
  have hsq : ∀ k, W k k = ∑ i, W i k * W i k := fun k => by
    conv_lhs => rw [← h2, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← congrFun (congrFun h1 k) i, transpose_apply]
  obtain ⟨k, hk⟩ : ∃ k, W k k ≠ 0 := by
    by_contra hc
    push Not at hc
    have h4 : W.trace = 0 := Finset.sum_eq_zero fun i _ => hc i
    rw [h4] at h3
    exact zero_ne_one h3
  have hpos : 0 < W k k :=
    lt_of_le_of_ne (by rw [hsq k]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) hk.symm
  have rt : (√(W k k))⁻¹ * (√(W k k))⁻¹ = (W k k)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  obtain ⟨a, ha⟩ : ∃ a : Fin 16 → ℝ, a = fun i => (√(W k k))⁻¹ * W i k := ⟨_, rfl⟩
  have a1 : a ⬝ᵥ a = 1 := by
    have : a ⬝ᵥ a = (W k k)⁻¹ * ∑ i, W i k * W i k := by
      rw [ha, dotProduct, Finset.mul_sum, ← rt]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hsq, inv_mul_cancel₀ hk]
  have a2 : W.mulVec a = a := by
    funext i
    have : W i k = ∑ j, W i j * W j k := by conv_lhs => rw [← h2, Matrix.mul_apply]
    rw [ha]
    show ∑ j, W i j * ((√(W k k))⁻¹ * W j k) = (√(W k k))⁻¹ * W i k
    rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have a3 : vecMulVec a a * W = vecMulVec a a := by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h1, a2]
  have a4 : W * vecMulVec a a = vecMulVec a a := by rw [Matrix.mul_vecMulVec, a2]
  refine ⟨a, sub_eq_zero.1 (symm_zero_proj (M := W - vecMulVec a a) ?_ ?_ ?_)⟩
  · rw [transpose_sub, h1, Matrix.transpose_vecMulVec]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, a3, a4,
      Matrix.vecMulVec_mul_vecMulVec, a1]; simp
  · rw [trace_sub, h3, trace_vecMulVec, a1, sub_self]

private lemma rank_one {d : ℕ} (hd : d ≠ 0)
    {w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)}
    (hw : ∀ l i, (w l i).IsHomogeneous (2 * d))
    (hW : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∃ a : Fin 16 → ℝ, a ⬝ᵥ a = 1 ∧ (Matrix.of fun l i => eval u (w l i)) = vecMulVec a a) :
    ∃ (D : ℕ) (p : Fin 16 → MvPolynomial (Fin 16) ℝ), (∀ i, (p i).IsHomogeneous D) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => eval u (w l i)) =
          vecMulVec (fun i => eval u (p i)) (fun i => eval u (p i)) := by
  have ent : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∃ a : Fin 16 → ℝ, a ⬝ᵥ a = 1 ∧ ∀ i j, eval u (w i j) = a i * a j := fun u hu => by
    obtain ⟨a, h1, h2⟩ := hW u hu
    exact ⟨a, h1, fun i j => congrFun (congrFun h2 i) j⟩
  have m1 : ∀ k i j, w k k * w i j = w k i * w k j := fun k i j =>
    T2.hom_ext ((hw k k).mul (hw i j)) ((hw k i).mul (hw k j)) fun u hu => by
      obtain ⟨a, -, h⟩ := ent u hu
      rw [map_mul, map_mul, h, h, h, h]; ring
  have m2 : ∑ i, w i i = 1 * (∑ i, X i * X i) ^ d := by
    rw [one_mul]
    refine T2.hom_ext (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => hw i i)
      (norm_hom.pow d) fun u hu => ?_
    obtain ⟨a, h1, h⟩ := ent u hu
    rw [map_sum, map_pow, norm_eval, hu, one_pow, ← h1]
    exact Finset.sum_congr rfl fun i _ => h i i
  have e0 : ∑ i, (Pi.single 0 1 : Fin 16 → ℝ) i * (Pi.single 0 1 : Fin 16 → ℝ) i = 1 := by
    simp [Pi.single_apply]
  obtain ⟨k, hk⟩ : ∃ k, w k k ≠ 0 := by
    by_contra hc
    push Not at hc
    have := congrArg (eval (Pi.single 0 1 : Fin 16 → ℝ)) m2
    rw [Finset.sum_eq_zero fun i _ => hc i, map_zero, map_mul, map_one, map_pow,
      norm_eval, e0] at this
    norm_num at this
  obtain ⟨s, c, hc, hs⟩ := T2.sq_class Finset.univ (w k k) _ T2.irrR hk
    (fun i => w i i) (fun i => w k i) (fun i => by rw [m1, pow_two]) d hd 1 isUnit_one m2
  obtain ⟨c0, h00, rfl⟩ : ∃ c0 : ℝ, c0 ≠ 0 ∧ c = C c0 := by
    obtain ⟨b, hb⟩ := hc.exists_right_inv
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain
      (left_ne_zero_of_mul (hb ▸ one_ne_zero)) (right_ne_zero_of_mul (hb ▸ one_ne_zero))
    rw [hb, totalDegree_one] at h1
    have h2 := totalDegree_eq_zero_iff_eq_C.1 (show c.totalDegree = 0 by omega)
    refine ⟨_, fun h => ?_, h2⟩
    rw [h, map_zero] at h2
    exact hc.ne_zero h2
  obtain ⟨δ, hs⟩ : ∃ δ : ℕ, w k k = (C c0 * (∑ i, X i * X i) ^ δ) * s ^ 2 := by
    rcases hs with h | h
    · exact ⟨0, by rw [h, pow_zero, mul_one]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
  have s0 : s ≠ 0 := by rintro rfl; exact hk (by rw [hs]; ring)
  have hp : ∀ i, ∃ p, w k i = s * p := fun i => by
    have : s ^ 2 ∣ (w k i) ^ 2 :=
      ⟨(C c0 * (∑ i, X i * X i) ^ δ) * w i i, by rw [pow_two (w k i), ← m1, hs]; ring⟩
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 this
  choose p hp using hp
  have m3 : ∀ i j, (C c0 * (∑ i, X i * X i) ^ δ) * w i j = p i * p j := fun i j => by
    refine mul_left_cancel₀ (pow_ne_zero 2 s0) ?_
    have := m1 k i j
    rw [hs, hp i, hp j] at this
    linear_combination this
  have ev : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∀ i j, c0 * eval u (w i j) = eval u (p i) * eval u (p j) := fun u hu i j => by
    have := congrArg (eval u) (m3 i j)
    rwa [map_mul, map_mul, map_mul, map_pow, eval_C, norm_eval, hu, one_pow, mul_one] at this
  have cpos : 0 < c0 := by
    refine lt_of_le_of_ne ?_ h00.symm
    obtain ⟨a, h1, h⟩ := ent _ e0
    have : c0 = ∑ i,
        eval (Pi.single 0 1 : Fin 16 → ℝ) (p i) * eval (Pi.single 0 1 : Fin 16 → ℝ) (p i) := by
      have h5 : c0 = c0 * (a ⬝ᵥ a) := by rw [h1, mul_one]
      rw [h5, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← ev _ e0, h]
    rw [this]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨d + δ, fun i => C (√c0)⁻¹ * p i,
    fun i => (sq_hom (g := p i * p i) (pow_two _) ?_).C_mul _, fun u hu => ?_⟩
  · rw [← m3 i i, mul_assoc, show 2 * (d + δ) = 2 * δ + 2 * d by ring]
    exact ((norm_hom.pow δ).mul (hw i i)).C_mul _
  · ext i j
    rw [vecMulVec_apply, Matrix.of_apply, map_mul, map_mul, eval_C]
    have k : (√c0)⁻¹ * (√c0)⁻¹ * c0 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt cpos.le, inv_mul_cancel₀ h00]
    linear_combination (-eval u (w i j)) * k + ((√c0)⁻¹ * (√c0)⁻¹) * ev u hu i j

private lemma odd_deg {Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ} (hD : DualP Q)
    {D : ℕ} {p : Fin 16 → MvPolynomial (Fin 16) ℝ}
    (hp : ∀ i, (p i).IsHomogeneous D)
    (hQ : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      Q u = vecMulVec (fun i => eval u (p i)) (fun i => eval u (p i)))
    (h1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (fun i => eval u (p i)) ⬝ᵥ (fun i => eval u (p i)) = 1) : Odd D := by
  by_contra hodd
  have hev : Even D := Nat.not_odd_iff_even.1 hodd
  obtain ⟨u, hu⟩ : ∃ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 :=
    ⟨Pi.single 0 1, by simp [Pi.single_apply]⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 16 → ℝ, v = fun i => eval u (p i) := ⟨_, rfl⟩
  have hvv : v ⬝ᵥ v = 1 := by rw [hv]; exact h1 u hu
  have hc := hD u hu v hvv (by rw [hQ u hu, ← hv, Matrix.vecMulVec_mulVec, hvv]; simp)
  let f : ℝ → ℝ := fun x =>
    (fun i => eval (Real.cos x • u + Real.sin x • v) (p i)) ⬝ᵥ (-Real.sin x • u + Real.cos x • v)
  have hf : Continuous f := by
    have a1 : Continuous fun x : ℝ => Real.cos x • u + Real.sin x • v := by fun_prop
    have a2 : Continuous fun x : ℝ => -Real.sin x • u + Real.cos x • v := by fun_prop
    exact continuous_finsetSum _ fun i _ =>
      ((MvPolynomial.continuous_eval (p i)).comp a1).mul ((continuous_apply i).comp a2)
  have hf2 : ∀ x, f x * f x = 1 := fun x => by
    obtain ⟨b1, b2, b3⟩ := hc x
    rw [hQ _ b1, Matrix.vecMulVec_mulVec] at b3
    have b4 := congrArg (fun z => z ⬝ᵥ (-Real.sin x • u + Real.cos x • v)) b3
    have b5 : (-Real.sin x • u + Real.cos x • v) ⬝ᵥ (-Real.sin x • u + Real.cos x • v) = 1 := b2
    simp only [b5, smul_dotProduct, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at b4
    exact b4
  have f0 : f 0 = 1 := by
    show (fun i => eval (Real.cos 0 • u + Real.sin 0 • v) (p i)) ⬝ᵥ
      (-Real.sin 0 • u + Real.cos 0 • v) = 1
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_smul,
      zero_add, one_smul, ← hv, hvv]
  have f1 : f Real.pi = -1 := by
    show (fun i => eval (Real.cos Real.pi • u + Real.sin Real.pi • v) (p i)) ⬝ᵥ
      (-Real.sin Real.pi • u + Real.cos Real.pi • v) = -1
    rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_zero, zero_smul, zero_add]
    have : (fun i => eval ((-1 : ℝ) • u) (p i)) = v := by
      funext i
      have := T2.eval_scale (hp i) (-1) u
      rw [hev.neg_one_pow, one_mul] at this
      rw [hv]; exact this
    rw [this, dotProduct_smul, hvv]; simp
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hf
    ⟨Real.pi, by rw [f1]; norm_num⟩ ⟨0, by rw [f0]; norm_num⟩ (c := (0 : ℝ))
  have := hf2 x
  rw [hx] at this
  norm_num at this

private lemma final1 (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) (t : ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : Spec R σ m E) (ht : t ∈ σ) (hm : m t = 1) :
    ∃ (d : ℕ) (W : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)),
      ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
        (W.map (MvPolynomial.eval (r • v))) * (W.map (MvPolynomial.eval (r • v))).transpose =
          ((r * r) ^ (2 * d + 1)) • E t v := by
  classical
  obtain ⟨d, w, hd, hw, hE⟩ := poly_proj R σ m E t hR.1 h ht
  have hcont : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1 := by
    have : (fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1) =
        fun u => Matrix.of fun l i => eval u.1 (w l i) := funext fun u => hE u.1 u.2
    rw [this]
    exact continuous_matrix fun l i =>
      (MvPolynomial.continuous_eval (w l i)).comp continuous_subtype_val
  have hD' := dual hR.1 hR.2.1 hR.2.2 h ht hcont fun u hu => E_self h ht hu
  have h1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∃ a : Fin 16 → ℝ, a ⬝ᵥ a = 1 ∧ (Matrix.of fun l i => eval u (w l i)) = vecMulVec a a :=
    fun u hu => by
      obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t ht
      obtain ⟨a, ha⟩ := proj_one k1 k2 (by rw [k3, hm]; norm_num)
      exact ⟨a, by rw [← trace_vecMulVec, ← ha, k3, hm]; norm_num, by rw [← hE u hu, ha]⟩
  obtain ⟨_, p, hp, hpw⟩ := rank_one hd hw h1
  have hEp : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      E t u = vecMulVec (fun i => eval u (p i)) (fun i => eval u (p i)) :=
    fun u hu => by rw [hE u hu, hpw u hu]
  obtain ⟨e, rfl⟩ := odd_deg hD' hp hEp fun u hu => by
    rw [← trace_vecMulVec, ← hEp u hu, ((h u hu).1 t ht).2.2.1, hm]; norm_num
  let W : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ) := Matrix.of fun a _ => p a
  have hs : ∀ (r : ℝ) (v : Fin 16 → ℝ), W.map (eval (r • v)) = r ^ (2 * e + 1) • W.map (eval v) := by
    intro r v
    ext a j
    exact T2.eval_scale (hp a) r v
  have hD1 : ∀ v : Fin 16 → ℝ, ∑ i, v i * v i = 1 →
      W.map (eval v) * (W.map (eval v)).transpose = E t v := by
    intro v hv
    rw [hEp v hv]
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_one]; rfl
  refine ⟨e, W, fun r v hv => ?_⟩
  rw [hs, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD1 v hv, ← mul_pow]

end T3

private lemma solve_H3 :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  classical
  intro T a b c P Q R hT hord hspec hcub
  obtain ⟨ha, hc, hcb⟩ := hord
  have hb : 0 < b := hc.trans hcb
  have h0a : (0 : ℝ) ≠ a := ha.ne'
  have h0b : (0 : ℝ) ≠ b := hb.ne
  have h0c : (0 : ℝ) ≠ c := hc.ne
  have hab : a ≠ b := (ha.trans hb).ne
  have hac : a ≠ c := (ha.trans hc).ne
  have hbc : b ≠ c := hcb.ne'
  let σ : Finset ℝ := {0, a, b, c}
  let m : ℝ → ℕ := fun t => if t = a then 3 else if t = b then 4 else if t = c then 1 else 7
  let E0 : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ :=
    fun u => 1 - vecMulVec u u - (P u + Q u + R u)
  let E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ :=
    fun t u => if t = a then P u else if t = b then Q u else if t = c then R u else E0 u
  have hEa : ∀ u, E a u = P u := fun _ => if_pos rfl
  have hEb : ∀ u, E b u = Q u := fun _ => by simp [E, hab.symm]
  have hEc : ∀ u, E c u = R u := fun _ => by simp [E, hac.symm, hbc.symm]
  have hE0 : ∀ u, E 0 u = E0 u := fun _ => by simp [E, h0a, h0b, h0c]
  have hma : m a = 3 := if_pos rfl
  have hmb : m b = 4 := by simp [m, hab.symm]
  have hmc : m c = 1 := by simp [m, hac.symm, hbc.symm]
  have hm0 : m 0 = 7 := by simp [m, h0a, h0b, h0c]
  have hSpec : Spec T σ m E := by
    intro u hu
    obtain ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oPR, oQR, tP, tQ, tR, hJ⟩ := hspec u hu
    have oQP : Q u * P u = 0 := by
      have := congrArg Matrix.transpose oPQ
      rwa [transpose_mul, sQ, sP, transpose_zero] at this
    have oRP : R u * P u = 0 := by
      have := congrArg Matrix.transpose oPR
      rwa [transpose_mul, sR, sP, transpose_zero] at this
    have oRQ : R u * Q u = 0 := by
      have := congrArg Matrix.transpose oQR
      rwa [transpose_mul, sR, sQ, transpose_zero] at this
    have jP : Jac T u * P u = a • P u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * P u = a • P u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, iP, oQP, oRP, smul_zero, add_zero]
    have jQ : Jac T u * Q u = b • Q u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * Q u = b • Q u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, iQ, oPQ, oRQ, smul_zero, add_zero, zero_add]
    have jR : Jac T u * R u = c • R u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * R u = c • R u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, iR, oPR, oQR, smul_zero, zero_add]
    have Pj : P u * Jac T u = a • P u := by
      show P u * (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u
      rw [hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, iP, oPQ, oPR, smul_zero, add_zero]
    have Qj : Q u * Jac T u = b • Q u := by
      show Q u * (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = b • Q u
      rw [hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, iQ, oQP, oQR, smul_zero, add_zero, zero_add]
    have Rj : R u * Jac T u = c • R u := by
      show R u * (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = c • R u
      rw [hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, iR, oRP, oRQ, smul_zero, zero_add]
    have Ju := jac_self hT.1 u
    have Pu : (P u).mulVec u = 0 := by
      have h1 := congrArg (fun M => M.mulVec u) Pj
      rw [← mulVec_mulVec, Ju, mulVec_zero, smul_mulVec] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left ha.ne
    have Qu : (Q u).mulVec u = 0 := by
      have h1 := congrArg (fun M => M.mulVec u) Qj
      rw [← mulVec_mulVec, Ju, mulVec_zero, smul_mulVec] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left hb.ne'
    have Ru : (R u).mulVec u = 0 := by
      have h1 := congrArg (fun M => M.mulVec u) Rj
      rw [← mulVec_mulVec, Ju, mulVec_zero, smul_mulVec] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left hc.ne'
    have Pv : P u * vecMulVec u u = 0 := by rw [Matrix.mul_vecMulVec, Pu]; simp
    have Qv : Q u * vecMulVec u u = 0 := by rw [Matrix.mul_vecMulVec, Qu]; simp
    have Rv : R u * vecMulVec u u = 0 := by rw [Matrix.mul_vecMulVec, Ru]; simp
    have vP : vecMulVec u u * P u = 0 := by
      rw [Matrix.vecMulVec_mul, ← mulVec_transpose, sP, Pu]; simp
    have vQ : vecMulVec u u * Q u = 0 := by
      rw [Matrix.vecMulVec_mul, ← mulVec_transpose, sQ, Qu]; simp
    have vR : vecMulVec u u * R u = 0 := by
      rw [Matrix.vecMulVec_mul, ← mulVec_transpose, sR, Ru]; simp
    have vv : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
      rw [Matrix.vecMulVec_mul_vecMulVec, show u ⬝ᵥ u = 1 from hu]; simp
    have s0 : (E0 u).transpose = E0 u := by
      simp only [E0, transpose_sub, transpose_one, transpose_vecMulVec, transpose_add, sP, sQ, sR]
    have o0P : E0 u * P u = 0 := by
      simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vP, iP, oQP, oRP]
      abel
    have o0Q : E0 u * Q u = 0 := by
      simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vQ, oPQ, iQ, oRQ]
      abel
    have o0R : E0 u * R u = 0 := by
      simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vR, oPR, oQR, iR]
      abel
    have oP0 : P u * E0 u = 0 := by
      simp only [E0, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Pv, iP, oPQ, oPR]
      abel
    have oQ0 : Q u * E0 u = 0 := by
      simp only [E0, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Qv, oQP, iQ, oQR]
      abel
    have oR0 : R u * E0 u = 0 := by
      simp only [E0, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Rv, oRP, oRQ, iR]
      abel
    have i0 : E0 u * E0 u = E0 u := by
      have e1 : E0 u * vecMulVec u u = 0 := by
        simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vv, Pv, Qv, Rv]
        abel
      calc E0 u * E0 u = E0 u * (1 - vecMulVec u u - (P u + Q u + R u)) := rfl
        _ = E0 u := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, e1, o0P, o0Q, o0R]
          abel
    have t0 : (E0 u).trace = 7 := by
      simp only [E0, trace_sub, trace_add, trace_one, Fintype.card_fin, trace_vecMulVec,
        show u ⬝ᵥ u = 1 from hu, tP, tQ, tR]
      norm_num
    have j0 : Jac T u * E0 u = (0 : ℝ) • E0 u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * E0 u = (0 : ℝ) • E0 u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, oP0, oQ0, oR0, smul_zero, add_zero,
        zero_smul]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [hE0, hm0]; exact ⟨s0, i0, by rw [t0]; norm_num, j0⟩
      · rw [hEa, hma]; exact ⟨sP, iP, by rw [tP]; norm_num, jP⟩
      · rw [hEb, hmb]; exact ⟨sQ, iQ, by rw [tQ]; norm_num, jQ⟩
      · rw [hEc, hmc]; exact ⟨sR, iR, by rw [tR]; norm_num, jR⟩
    · intro s hs t ht hst
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
      · exact absurd rfl hst
      · rw [hE0, hEa]; exact o0P
      · rw [hE0, hEb]; exact o0Q
      · rw [hE0, hEc]; exact o0R
      · rw [hEa, hE0]; exact oP0
      · exact absurd rfl hst
      · rw [hEa, hEb]; exact oPQ
      · rw [hEa, hEc]; exact oPR
      · rw [hEb, hE0]; exact oQ0
      · rw [hEb, hEa]; exact oQP
      · exact absurd rfl hst
      · rw [hEb, hEc]; exact oQR
      · rw [hEc, hE0]; exact oR0
      · rw [hEc, hEa]; exact oRP
      · rw [hEc, hEb]; exact oRQ
      · exact absurd rfl hst
    · rw [Finset.sum_insert (by simp [h0a, h0b, h0c]),
        Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_pair hbc, hE0, hEa, hEb, hEc]
      simp only [E0]; abel
  obtain ⟨d, W, hW⟩ := final1 T σ m E c hT hSpec (by simp [σ]) hmc
  have k0 : c * (c - a) * (c - b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc.ne' (by linarith)) (by linarith)
  let M : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
    polyJac T * ((polyJac T - (C a * polyNorm) • 1) * (polyJac T - (C b * polyNorm) • 1))
  have hdiv : ∀ l, ∃ f : MvPolynomial (Fin 16) ℝ,
      (∀ z : Fin 16 → ℂ, z ⬝ᵥ z = 0 → MvPolynomial.aeval z f = 0) ∧
      ∀ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 →
        MvPolynomial.eval (r • v) f = (r * r) ^ 3 * R v l l := by
    intro l
    refine ⟨C (c * (c - a) * (c - b))⁻¹ * M l l, fun z hz => ?_, fun r v hv => ?_⟩
    · have hzn : aeval z polyNorm = 0 := by
        have hz' : ∑ i, z i * z i = 0 := hz
        simpa [polyNorm] using hz'
      let Jz : Matrix (Fin 16) (Fin 16) ℂ :=
        Matrix.of fun p q => ∑ j, ∑ k, z j * z k * (T q j k p : ℂ)
      have hJz : (polyJac T).map (aeval z) = Jz := by
        ext p q
        simp [polyJac, Jz]
      have hshC : ∀ s : ℝ, (polyJac T - (C s * polyNorm) • 1).map (aeval z) = Jz := fun s => by
        ext p q
        rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul,
          map_mul, map_mul, hzn, mul_zero, zero_mul, sub_zero, ← hJz]
        rfl
      have hM : M.map (aeval z) = 0 := by
        have hm1 : ∀ A B : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ),
            (A * B).map (aeval z) = A.map (aeval z) * B.map (aeval z) := fun A B => by
          ext p q; simp [Matrix.mul_apply]
        rw [show M = _ from rfl, hm1, hm1, hJz, hshC a, hshC b]
        exact hcub z hz
      have hMl : aeval z (M l l) = 0 := by
        have := congrFun (congrFun hM l) l
        simpa using this
      rw [map_mul, hMl, mul_zero]
    · obtain ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oPR, oQR, -, -, -, hJ⟩ := hspec v hv
      have oQP : Q v * P v = 0 := by
        have := congrArg Matrix.transpose oPQ
        rwa [transpose_mul, sQ, sP, transpose_zero] at this
      have oRP : R v * P v = 0 := by
        have := congrArg Matrix.transpose oPR
        rwa [transpose_mul, sR, sP, transpose_zero] at this
      have oRQ : R v * Q v = 0 := by
        have := congrArg Matrix.transpose oQR
        rwa [transpose_mul, sR, sQ, transpose_zero] at this
      have hJv : (polyJac T).map (eval (r • v)) = (r * r) • Jac T v := by
        simpa using eval_shift T 0 r hv
      have hcubR : Jac T v * ((Jac T v - a • 1) * (Jac T v - b • 1)) =
          (c * (c - a) * (c - b)) • R v := by
        change (Matrix.of fun p q => ∑ j, ∑ k, v j * v k * T q j k p) *
          (((Matrix.of fun p q => ∑ j, ∑ k, v j * v k * T q j k p) - a • 1) *
            ((Matrix.of fun p q => ∑ j, ∑ k, v j * v k * T q j k p) - b • 1)) = _
        rw [hJ]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
          iP, iQ, iR, oPQ, oQP, oPR, oRP, oQR, oRQ, smul_zero, add_zero, zero_add]
        module
      have hMr : M.map (eval (r • v)) = ((r * r) ^ 3 * (c * (c - a) * (c - b))) • R v := by
        rw [show M = _ from rfl, Matrix.map_mul, Matrix.map_mul, hJv,
          eval_shift T a r hv, eval_shift T b r hv]
        simp only [Matrix.smul_mul, Matrix.mul_smul, hcubR, smul_smul]
        congr 1; ring
      have hMl : eval (r • v) (M l l) = (r * r) ^ 3 * (c * (c - a) * (c - b)) * R v l l := by
        have := congrFun (congrFun hMr l) l
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      rw [map_mul, eval_C, hMl]
      linear_combination ((r * r) ^ 3 * R v l l) * inv_mul_cancel₀ k0
  obtain ⟨C1, hC1⟩ := desc (E := R) hdiv d W fun r v _ hv => by
    rw [← hEc v]
    exact hW r v hv
  obtain ⟨B, hB⟩ := lastq C1 hC1
  refine ⟨fun i l j k => B l i j k, fun u hu => ?_⟩
  ext l i
  exact (hB u hu l i).symm

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3.solve_H3
