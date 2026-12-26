import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-
Sub-reduction of shifted Gram rigidity for the simple middle eigenvalue in the (7; 3, 1, 4) regime
(a < 0 < c < b, traces 3, 4, 1) of the 16-dimensional Osserman conjecture:
  * H1: Existence of a homogeneous cubic polynomial eigenvector W for the rank-1 projection R
    satisfying W . W = |x|^6, X . W = 0, duality W(u + t W(u)) = (1 + t^2)(W(u) - t u), and
    the cubic filter identity J(J - a|x|^2)(J - b|x|^2) = c(c - a)(c - b) W W^T.
  * H2: Norm divisibility of W: the squared norm |x|^2 divides every component of W.
  * main: From norm divisibility, W = |x|^2 (K x) for a complex structure K (K^T = -K, K^2 = -1),
    and differentiating T(x, x) (K x) = c |x|^2 (K x) together with the second-order kernel
    identity T(w, w) = L(u, w)^T G(u) L(u, w) yields L(u, w) L(u, w)^T z = c^2 |w|^2 z on im(R u).

Credit: @bigdegenenergy
-/

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators
open Matrix MvPolynomial
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.K
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.K.B
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.LF
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.OQ (mext)

/-- Existence of a homogeneous cubic polynomial eigenvector field W for the simple middle
eigenvalue c (0 < c < b, a < 0, traces 3, 4, 1) satisfying norm, orthogonality, duality,
and the degree-6 spectral filter identity. -/
def H1 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < c ∧ c < b) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 4 ∧ (R u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    let q : MvPolynomial (Fin 16) ℝ := ∑ j : Fin 16, X j * X j
    let J : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
      Matrix.of fun p q' => ∑ j, ∑ k, X j * X k * C (T q' j k p)
    ∃ W : Fin 16 → MvPolynomial (Fin 16) ℝ,
      (∀ i, (W i).IsHomogeneous 3) ∧
      (∑ i, W i * W i = q ^ 3) ∧
      (∑ i, X i * W i = 0) ∧
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        R u = vecMulVec (fun i => eval u (W i)) (fun i => eval u (W i))) ∧
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ t : ℝ,
        (fun i => eval (u + t • fun j => eval u (W j)) (W i)) =
          (1 + t ^ 2) • ((fun i => eval u (W i)) - t • u)) ∧
      (J * ((J - Matrix.diagonal fun _ => C a * q) * (J - Matrix.diagonal fun _ => C b * q)) =
        Matrix.of fun l i => C (c * (c - a) * (c - b)) * (W l * W i))

/-- Norm divisibility of the cubic polynomial eigenvector field W in the (7; 3, 1, 4) middle-simple
regime: the squared Euclidean norm divides every component of W. -/
def H2 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < c ∧ c < b) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 4 ∧ (R u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    let q : MvPolynomial (Fin 16) ℝ := ∑ j : Fin 16, X j * X j
    let J : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
      Matrix.of fun p q' => ∑ j, ∑ k, X j * X k * C (T q' j k p)
    ∀ W : Fin 16 → MvPolynomial (Fin 16) ℝ,
      (∀ i, (W i).IsHomogeneous 3) →
      (∑ i, W i * W i = q ^ 3) →
      (∑ i, X i * W i = 0) →
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        R u = vecMulVec (fun i => eval u (W i)) (fun i => eval u (W i))) →
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ t : ℝ,
        (fun i => eval (u + t • fun j => eval u (W j)) (W i)) =
          (1 + t ^ 2) • ((fun i => eval u (W i)) - t • u)) →
      (J * ((J - Matrix.diagonal fun _ => C a * q) * (J - Matrix.diagonal fun _ => C b * q)) =
        Matrix.of fun l i => C (c * (c - a) * (c - b)) * (W l * W i)) →
      ∀ i : Fin 16, q ∣ W i

lemma pair_T {T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, T i j k l = -T j i k l)
    (h2 : ∀ i j k l, T i j k l = -T i j l k)
    (h3 : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0) (i j k l : Fin 16) :
    T i j k l = T k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h2 i j k l, h2 j k i l, h2 k i j l, h1 k l i j, h2 k l i j, h1 l i j k, h2 l i j k,
    h1 j k l i, h2 j k l i, h1 l i k j, h1 i k j l, h2 i k j l, h1 l j i k, h2 l j i k,
    h1 j l k i, h2 j l k i, h1 k l j i, h1 i j l k, h1 j l i k, h2 j l i k, h1 i l j k,
    h2 i l j k, h1 k j l i, h1 k i l j]

lemma sum4_rev (f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) :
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

lemma q_eval (x : Fin 16 → ℝ) :
    eval x (∑ j : Fin 16, X j * X j : MvPolynomial (Fin 16) ℝ) = x ⬝ᵥ x := by
  simp [dotProduct]

lemma linear_of_div {p q : MvPolynomial (Fin 16) ℝ}
    (hp : p.IsHomogeneous 3) (hdiv : p = (∑ j : Fin 16, X j * X j) * q) :
    q.IsHomogeneous 1 := by
  have h1 : ∀ (t : ℝ) (x : Fin 16 → ℝ), eval (fun i => t * x i) q = t * eval x q := by
    have hnz : ∀ (t : ℝ) (x : Fin 16 → ℝ), t ≠ 0 → x ≠ 0 →
        eval (fun i => t * x i) q = t * eval x q := by
      intro t x ht hx
      have hx2 : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra h
          push Not at h
          exact hx (funext h)
        exact lt_of_lt_of_le (mul_self_pos.2 hi)
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
      have hsc := T2.eval_scale hp t x
      rw [hdiv, map_mul, map_mul, q_eval, q_eval] at hsc
      have htx : (fun i => t * x i) ⬝ᵥ (fun i => t * x i) = t * t * (x ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [htx] at hsc
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht ht) hx2.ne') ?_
      linear_combination hsc
    have hc : Continuous fun (p : ℝ × (Fin 16 → ℝ)) =>
        eval (fun i => p.1 * p.2 i) q - p.1 * eval p.2 q := by
      have c1 : Continuous fun p : ℝ × (Fin 16 → ℝ) => (fun i => p.1 * p.2 i : Fin 16 → ℝ) :=
        continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
      exact ((MvPolynomial.continuous_eval q).comp c1).sub
        (continuous_fst.mul ((MvPolynomial.continuous_eval q).comp continuous_snd))
    intro t x
    have hdense : Dense {p : ℝ × (Fin 16 → ℝ) | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
      (dense_compl_singleton (0 : ℝ)).prod (dense_compl_singleton (0 : Fin 16 → ℝ))
    have h0 := Continuous.ext_on hdense hc continuous_const fun p hp => by
      simp only [Set.mem_setOf_eq] at hp
      exact sub_eq_zero.2 (hnz p.1 p.2 hp.1 hp.2)
    exact sub_eq_zero.1 (congrFun h0 (t, x))
  exact T2.homog_of_eval fun t x => by
    rw [pow_one]
    exact h1 t x

lemma hom1_eval {q : MvPolynomial (Fin 16) ℝ} (hq : q.IsHomogeneous 1) (x : Fin 16 → ℝ) :
    eval x q = ∑ j : Fin 16, eval (Pi.single j 1) q * x j := by
  have h1 : ∀ (a b : Fin 16 → ℝ), eval (a + b) q = eval a q + eval b q := by
    have hs : ∀ d ∈ q.support, ∃ j : Fin 16, d = Finsupp.single j 1 := by
      intro d hd
      have hdeg : d.sum (fun _ n => n) = 1 := by
        simpa [Finsupp.weight_apply] using hq (mem_support_iff.1 hd)
      have hne : d.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [Finsupp.sum, h] at hdeg
      obtain ⟨j, hj⟩ := hne
      have hge : 1 ≤ d j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
      have hle : d j ≤ d.sum (fun _ n => n) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
      have hdj : d j = 1 := by omega
      refine ⟨j, Finsupp.ext fun k => ?_⟩
      by_cases hkj : k = j
      · subst hkj; simp [hdj]
      · simp only [Finsupp.single_eq_of_ne hkj]
        by_contra hk0
        have hk : k ∈ d.support := Finsupp.mem_support_iff.2 hk0
        have hsum : d j + d k ≤ d.sum (fun _ n => n) := by
          have hsub : ({j, k} : Finset (Fin 16)) ⊆ d.support := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => d a) hsub
            (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair (Ne.symm hkj)] at this
        have hk1 : 1 ≤ d k := Nat.one_le_iff_ne_zero.2 hk0
        omega
    have hlin : ∀ v : Fin 16 → ℝ,
        eval v q = ∑ d ∈ q.support, q.coeff d * ∏ i : Fin 16, v i ^ d i := by
      intro v; rw [eval_eq']
    intro a b
    rw [hlin, hlin, hlin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨j, rfl⟩ := hs d hd
    have hprod : ∀ v : Fin 16 → ℝ, ∏ i : Fin 16, v i ^ (Finsupp.single j 1) i = v j := fun v => by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hprod, hprod, hprod, Pi.add_apply, mul_add]
  have hsm : ∀ (c : ℝ) (v : Fin 16 → ℝ), eval (c • v) q = c * eval v q := fun c v => by
    have heq : c • v = fun i => c * v i := rfl
    rw [heq]
    simpa [pow_one] using T2.eval_scale hq c v
  have hx : x = ∑ j : Fin 16, x j • (Pi.single j 1 : Fin 16 → ℝ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin 16)) (f : Fin 16 → Fin 16 → ℝ),
      eval (∑ j ∈ s, f j) q = ∑ j ∈ s, eval (f j) q := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty =>
      have := hsm 0 0
      simp only [zero_smul, zero_mul] at this
      simpa using this
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, h1, ih, Finset.sum_insert ha]
  conv_lhs => rw [hx]
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ => by rw [hsm, mul_comm]

lemma linear_rigidity
    (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hT : (∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0))
    (hord : a < 0 ∧ 0 < c ∧ c < b)
    (hspec : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 4 ∧ (R u).trace = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u)
    (K : Matrix (Fin 16) (Fin 16) ℝ) (hKt : K.transpose = -K) (hK2 : K * K = -1)
    (hKR : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → R u = vecMulVec (K *ᵥ u) (K *ᵥ u)) :
    ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      ∀ w : Fin 16 → ℝ, (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l).mulVec w = 0 →
        ∀ z : Fin 16 → ℝ, (R u).mulVec z = z →
          (Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l)).mulVec
            ((Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l)).transpose.mulVec z) =
            (c ^ 2 * ∑ i, w i * w i) • z := by
  obtain ⟨hT1, hT2, hT3⟩ := hT
  obtain ⟨ha, hc, hcb⟩ := hord
  have hb : 0 < b := hc.trans hcb
  have hp := pair_T hT1 hT2 hT3
  let B : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v => Matrix.of fun l i =>
        ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * T i j k l)
      (fun u u' v => by
        ext l i
        simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
      (fun s u v => by
        ext l i
        simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
      (fun u v v' => by
        ext l i
        simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
      (fun s u v => by
        ext l i
        simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
  have hBdiag : ∀ u : Fin 16 → ℝ, B u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l := by
    intro u; ext l i
    show ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * u k + u j * u k) * T i j k l =
      ∑ j, ∑ k, u j * u k * T i j k l
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hBs : ∀ x y, B x y = B y x := fun x y => by
    ext l i
    show ∑ j, ∑ k, (1 / 2 : ℝ) * (x j * y k + y j * x k) * T i j k l =
      ∑ j, ∑ k, (1 / 2 : ℝ) * (y j * x k + x j * y k) * T i j k l
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hBt : ∀ x y, (B x y).transpose = B x y := fun x y => by
    ext l i
    simp only [transpose_apply]
    show ∑ j, ∑ k, (1 / 2 : ℝ) * (x j * y k + y j * x k) * T l j k i =
      ∑ j, ∑ k, (1 / 2 : ℝ) * (x j * y k + y j * x k) * T i j k l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have e : T l k j i = T i j k l := by rw [hp l k j i, hT1 j i l k, hT2 i j l k]; ring
    rw [e]; ring
  have hBp : ∀ x y p q, B x y *ᵥ p ⬝ᵥ q = B p q *ᵥ x ⬝ᵥ y := by
    have ex : ∀ p q r s : Fin 16 → ℝ, B p q *ᵥ r ⬝ᵥ s =
        ∑ l, ∑ i, ∑ j, ∑ k, (1 / 2 : ℝ) * (p j * q k + q j * p k) * r i * s l * T i j k l := by
      intro p q r s
      simp only [dotProduct, mulVec]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (∑ j, ∑ k, (1 / 2 : ℝ) * (p j * q k + q j * p k) * T i j k l) * r i * s l = _
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    intro x y p q
    rw [ex, ex]
    have t1 : ∀ a b c d : Fin 16 → ℝ,
        (∑ l, ∑ i, ∑ j, ∑ k, a j * b k * c i * d l * T i j k l) =
        (∑ l, ∑ i, ∑ j, ∑ k, c j * d k * a i * b l * T i j k l) := by
      intro a b c d
      calc ∑ l, ∑ i, ∑ j, ∑ k, a j * b k * c i * d l * T i j k l
          = ∑ l, ∑ j, ∑ i, ∑ k, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ j, ∑ l, ∑ i, ∑ k, a j * b k * c i * d l * T i j k l := Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ l, ∑ k, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ k, ∑ l, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ∑ l, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ i, ∑ l, a j * b k * c i * d l * T i j k l := Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ i, ∑ l, c i * d l * a j * b k * T j i l k :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
                have e : T i j k l = T j i l k := by rw [hT1 i j k l, hT2 j i k l]; ring
                rw [e]; ring
        _ = ∑ l, ∑ i, ∑ j, ∑ k, c j * d k * a i * b l * T i j k l := rfl
    have t2 : ∀ a b c d : Fin 16 → ℝ,
        (∑ l, ∑ i, ∑ j, ∑ k, a j * b k * c i * d l * T i j k l) =
        (∑ l, ∑ i, ∑ j, ∑ k, d j * c k * b i * a l * T i j k l) := by
      intro a b c d
      calc ∑ l, ∑ i, ∑ j, ∑ k, a j * b k * c i * d l * T i j k l
          = ∑ i, ∑ l, ∑ j, ∑ k, a j * b k * c i * d l * T i j k l := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ l, ∑ k, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ l, ∑ k, a j * b k * c i * d l * T i j k l := Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ k, ∑ l, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ∑ l, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ l, ∑ i, a j * b k * c i * d l * T i j k l :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ l, ∑ i, d l * c i * b k * a j * T k l i j :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
                rw [hp i j k l]; ring
        _ = ∑ l, ∑ i, ∑ j, ∑ k, d j * c k * b i * a l * T i j k l := rfl
    have split : ∀ a b c d : Fin 16 → ℝ,
        (∑ l, ∑ i, ∑ j, ∑ k, (1 / 2 : ℝ) * (a j * b k + b j * a k) * c i * d l * T i j k l) =
        (1 / 2 : ℝ) * (∑ l, ∑ i, ∑ j, ∑ k, a j * b k * c i * d l * T i j k l) +
        (1 / 2 : ℝ) * (∑ l, ∑ i, ∑ j, ∑ k, b j * a k * c i * d l * T i j k l) := by
      intro a b c d
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [split x y p q, split p q x y, t1 x y p q, t2 y x p q]
  have hBsc : ∀ (r : ℝ) (x : Fin 16 → ℝ), B (r • x) (r • x) = (r * r) • B x x := fun r x => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  let Lm : (Fin 16 → ℝ) → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ :=
    fun u w => Matrix.of fun i j => 2 * (B u (Pi.single j 1) *ᵥ w) i
  have hLspec : ∀ u w y : Fin 16 → ℝ, Lm u w *ᵥ y = (2 : ℝ) • (B u y *ᵥ w) := by
    intro u w y
    have e : B u y = ∑ i, y i • B u (Pi.single i 1) := by
      have : y = ∑ j, y j • (Pi.single j 1 : Fin 16 → ℝ) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this]
      simp only [map_sum, map_smul]
    rw [e]
    ext i
    simp only [sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Lm, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hLmk : ∀ u w : Fin 16 → ℝ,
      Lm u w = Matrix.of fun l m => ∑ i, ∑ j, w i * u j * (T i j m l + T i m j l) := by
    intro u w; ext l m
    simp only [Lm, of_apply, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show 2 * ((∑ j, ∑ k, (1 / 2 : ℝ) * (u j * (Pi.single m (1 : ℝ) : Fin 16 → ℝ) k +
        (Pi.single m (1 : ℝ) : Fin 16 → ℝ) j * u k) * T i j k l) * w i) = _
    simp only [Finset.sum_mul, Finset.mul_sum]
    have s1 : ∑ j, ∑ k, 2 * ((1 / 2 : ℝ) *
        (u j * (Pi.single m (1 : ℝ) : Fin 16 → ℝ) k + (Pi.single m (1 : ℝ) : Fin 16 → ℝ) j * u k) *
        T i j k l * w i) =
        (∑ j, ∑ k, (Pi.single m (1 : ℝ) : Fin 16 → ℝ) k * (w i * u j * T i j k l)) +
        (∑ j, ∑ k, (Pi.single m (1 : ℝ) : Fin 16 → ℝ) j * (w i * u k * T i j k l)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [s1]
    have p1 : ∑ j, ∑ k, (Pi.single m (1 : ℝ) : Fin 16 → ℝ) k * (w i * u j * T i j k l) =
        ∑ j, w i * u j * T i j m l := by simp [Pi.single_apply]
    have p2 : ∑ j, ∑ k, (Pi.single m (1 : ℝ) : Fin 16 → ℝ) j * (w i * u k * T i j k l) =
        ∑ k, w i * u k * T i m k l := by simp [Pi.single_apply]
    rw [p1, p2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hKu : ∀ x : Fin 16 → ℝ, K *ᵥ x ⬝ᵥ K *ᵥ x = x ⬝ᵥ x := fun x => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hKt, neg_mulVec, neg_dotProduct, mulVec_mulVec,
      hK2, neg_mulVec, one_mulVec, neg_dotProduct, neg_neg]
  have hRK : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → R u *ᵥ (K *ᵥ u) = K *ᵥ u := fun u hu => by
    rw [hKR u hu, vecMulVec_mulVec, hKu u, show u ⬝ᵥ u = 1 from hu]
    simp
  have hBKK : ∀ x : Fin 16 → ℝ, B x x *ᵥ (K *ᵥ x) = (c * (x ⬝ᵥ x)) • (K *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    obtain ⟨r, v, _, hv, rfl⟩ := normalize hx
    obtain ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oPR, oQR, -, -, -, hJ⟩ := hspec v hv
    have hJR : B v v * R v = c • R v := by
      rw [hBdiag v, hJ]
      simp only [Matrix.add_mul, Matrix.smul_mul, iR, oPR, oQR, smul_zero, zero_add]
    have hJv : B v v *ᵥ (K *ᵥ v) = c • (K *ᵥ v) := by
      conv_lhs => rw [← hRK v hv, mulVec_mulVec, hJR, smul_mulVec, hRK v hv]
    rw [hBsc, mulVec_smul, smul_mulVec, mulVec_smul, hJv, smul_dotProduct, dotProduct_smul,
      hv, smul_eq_mul, smul_eq_mul, mul_one, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hrank : ∀ x : Fin 16 → ℝ, x ≠ 0 → (B x x).rank = 8 := by
    intro x hx
    obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hx
    obtain ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oPR, oQR, tP, tQ, tR, hJ⟩ := hspec v hv
    have oQP : Q v * P v = 0 := by
      have := congrArg Matrix.transpose oPQ
      rwa [transpose_mul, sQ, sP, transpose_zero] at this
    have oRP : R v * P v = 0 := by
      have := congrArg Matrix.transpose oPR
      rwa [transpose_mul, sR, sP, transpose_zero] at this
    have oRQ : R v * Q v = 0 := by
      have := congrArg Matrix.transpose oQR
      rwa [transpose_mul, sR, sQ, transpose_zero] at this
    have hNt : (P v + Q v + R v).transpose = P v + Q v + R v := by
      rw [transpose_add, transpose_add, sP, sQ, sR]
    have hNN : (P v + Q v + R v) * (P v + Q v + R v) = P v + Q v + R v := by
      simp only [Matrix.add_mul, Matrix.mul_add, iP, iQ, iR, oPQ, oQP, oPR, oRP, oQR, oRQ,
        add_zero, zero_add]
    have hNrk : (P v + Q v + R v).rank = 8 := by
      have h1 := rank_proj hNt hNN
      rw [trace_add, trace_add, tP, tQ, tR] at h1
      have h2 : (((P v + Q v + R v).rank : ℕ) : ℝ) = (8 : ℕ) := by rw [h1]; norm_num
      exact_mod_cast h2
    have hNA : (P v + Q v + R v) * B v v = B v v := by
      rw [hBdiag v, hJ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, iP, iQ, iR, oPQ, oQP, oPR, oRP,
        oQR, oRQ, add_zero, zero_add]
    have hAG : B v v * (a⁻¹ • P v + b⁻¹ • Q v + c⁻¹ • R v) = P v + Q v + R v := by
      rw [hBdiag v, hJ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, iP, iQ, iR,
        oPQ, oQP, oPR, oRP, oQR, oRQ, smul_zero, add_zero, zero_add, smul_smul,
        inv_mul_cancel₀ ha.ne, inv_mul_cancel₀ hb.ne', inv_mul_cancel₀ hc.ne', one_smul]
    have hrB : (B v v).rank = 8 := by
      refine le_antisymm ?_ ?_
      · rw [← hNrk]; conv_lhs => rw [← hNA]
        exact Matrix.rank_mul_le_left _ _
      · rw [← hNrk, ← hAG]; exact Matrix.rank_mul_le_left _ _
    rw [hBsc, rank_smul' _ (mul_ne_zero hr0 hr0), hrB]
  intro u hu w hw z hz
  have hu' : u ⬝ᵥ u = 1 := hu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu'
  rw [← hLmk u w]
  have hwB : B u u *ᵥ w = 0 := by simpa only [hBdiag u] using hw
  by_cases w0 : w = 0
  · subst w0
    have hLm0 : Lm u 0 = 0 := by ext i j; simp [Lm]
    simp [hLm0]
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
  have hJB : B u u = a • P u + b • Q u + c • R u := (hBdiag u).trans hJ
  have hNt : (P u + Q u + R u).transpose = P u + Q u + R u := by
    rw [transpose_add, transpose_add, sP, sQ, sR]
  have hNA : (P u + Q u + R u) * B u u = B u u := by
    rw [hJB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, iP, iQ, iR, oPQ, oQP, oPR, oRP,
      oQR, oRQ, add_zero, zero_add]
  let G : Matrix (Fin 16) (Fin 16) ℝ := a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u
  have hGt : G.transpose = G := by
    simp only [G, transpose_add, transpose_smul, sP, sQ, sR]
  have hAG : B u u * G = P u + Q u + R u := by
    rw [hJB]
    simp only [G, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, iP, iQ, iR,
      oPQ, oQP, oPR, oRP, oQR, oRQ, smul_zero, add_zero, zero_add, smul_smul,
      inv_mul_cancel₀ ha.ne, inv_mul_cancel₀ hb.ne', inv_mul_cancel₀ hc.ne', one_smul]
  have hGA : G * B u u = P u + Q u + R u := by
    rw [hJB]
    simp only [G, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, iP, iQ, iR,
      oPQ, oQP, oPR, oRP, oQR, oRQ, smul_zero, add_zero, zero_add, smul_smul,
      mul_inv_cancel₀ ha.ne, mul_inv_cancel₀ hb.ne', mul_inv_cancel₀ hc.ne', one_smul]
  have hNG : (P u + Q u + R u) * G = G := by
    simp only [G, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, iP, iQ, iR, oPQ, oQP, oPR, oRP,
      oQR, oRQ, add_zero, zero_add]
  have hNL : (P u + Q u + R u) * Lm u w = Lm u w := by
    refine mext fun y => ?_
    obtain ⟨x, hx⟩ := first_order B hBs 8 hrank hu0 hwB y
    rw [← mulVec_mulVec, hLspec, ← hx, mulVec_smul, mulVec_mulVec, hNA]
  have hTL : B w w = (Lm u w).transpose * G * Lm u w := by
    refine eq_of_quad (hBt w w)
      (by simp only [transpose_mul, transpose_transpose, hGt, Matrix.mul_assoc]) fun y => ?_
    obtain ⟨x, hx⟩ := first_order B hBs 8 hrank hu0 hwB y
    obtain ⟨q, hq⟩ := second_order B hBs 8 hrank hu0 hwB y (z := (2 : ℝ) • x)
      (by rw [mulVec_smul, hx])
    have h1 := congrArg (fun v => v ⬝ᵥ w) hq
    simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
    rw [sym_dot (hBt u u), hwB, dotProduct_zero, sym_dot (hBt u y), ← hx] at h1
    have h2 : ((Lm u w).transpose * G * Lm u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ B u u *ᵥ x) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
        ← dotProduct_mulVec, hLspec, ← hx, mulVec_smul, mulVec_mulVec, hGA, smul_dotProduct,
        dotProduct_smul, sym_dot hNt, mulVec_mulVec, hNA, smul_eq_mul, smul_eq_mul]
      ring
    rw [h2, hBp]
    simp only [smul_eq_mul] at h1
    linarith
  have hRinv : ∃ X : Matrix (Fin 16) (Fin 16) ℝ, Lm u w * X = P u + Q u + R u := by
    have r1 : 8 ≤ (Lm u w).rank := by
      rw [← hrank w w0, hTL]; exact Matrix.rank_mul_le_right _ _
    have r2 : (P u + Q u + R u).rank ≤ 8 := by
      rw [← hrank u hu0, ← hAG]; exact Matrix.rank_mul_le_left _ _
    have h1 : LinearMap.range (Lm u w).mulVecLin ≤
        LinearMap.range (P u + Q u + R u).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      exact ⟨Lm u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, hNL]⟩
    have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
    have h4 : ∀ j, ∃ r, Lm u w *ᵥ r = (P u + Q u + R u) *ᵥ (Pi.single j 1) := fun j => by
      have : (P u + Q u + R u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Lm u w).mulVecLin := by
        rw [h3]; exact ⟨_, rfl⟩
      exact this
    choose r hr using h4
    refine ⟨Matrix.of fun i j => r j i, ?_⟩
    ext i j
    have := congrFun (hr j) i
    rw [mulVec_single_one] at this
    exact this
  have hdiff : ∀ y : Fin 16 → ℝ,
      (2 : ℝ) • (B u y *ᵥ (K *ᵥ u)) + B u u *ᵥ (K *ᵥ y) =
        (2 * c * (u ⬝ᵥ y)) • (K *ᵥ u) + c • (K *ᵥ y) := by
    intro y
    have hpoly : ∀ t : ℝ,
        (B u u *ᵥ (K *ᵥ u) - (c * (u ⬝ᵥ u)) • (K *ᵥ u)) +
        t • ((2 : ℝ) • (B u y *ᵥ (K *ᵥ u)) + B u u *ᵥ (K *ᵥ y) -
          (2 * c * (u ⬝ᵥ y)) • (K *ᵥ u) - c • (K *ᵥ y)) +
        (t * t) • (B y y *ᵥ (K *ᵥ u) + (2 : ℝ) • (B u y *ᵥ (K *ᵥ y)) -
          (c * (y ⬝ᵥ y)) • (K *ᵥ u) - (2 * c * (u ⬝ᵥ y)) • (K *ᵥ y)) +
        (t * t * t) • (B y y *ᵥ (K *ᵥ y) - (c * (y ⬝ᵥ y)) • (K *ᵥ y)) = 0 := by
      intro t
      have h0 := hBKK (u + t • y)
      rw [pencil_expand B hBs, mulVec_add, mulVec_smul] at h0
      simp only [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm y u, hu'] at h0 ⊢
      linear_combination (norm := module) h0
    have e1 := hpoly 1
    have em1 := hpoly (-1)
    have e2 := hpoly 2
    have em2 := hpoly (-2)
    have h12 : (12 : ℝ) • ((2 : ℝ) • (B u y *ᵥ (K *ᵥ u)) + B u u *ᵥ (K *ᵥ y) -
        (2 * c * (u ⬝ᵥ y)) • (K *ᵥ u) - c • (K *ᵥ y)) = 0 := by
      linear_combination (norm := module) (8 : ℝ) • e1 - (8 : ℝ) • em1 - e2 + em2
    have h0' := (smul_eq_zero.1 h12).resolve_left (by norm_num)
    linear_combination (norm := module) h0'
  have hKu_w : K *ᵥ u ⬝ᵥ w = 0 := by
    have h1 : B u u *ᵥ (K *ᵥ u) ⬝ᵥ w = 0 := by
      rw [sym_dot (hBt u u), hwB, dotProduct_zero]
    rw [hBKK u, hu', mul_one, smul_dotProduct, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc.ne'
  have hLT : (Lm u w).transpose *ᵥ (K *ᵥ u) = (-c) • (K *ᵥ w) := by
    have hdot : ∀ y : Fin 16 → ℝ,
        y ⬝ᵥ (Lm u w).transpose *ᵥ (K *ᵥ u) = y ⬝ᵥ ((-c) • (K *ᵥ w)) := by
      intro y
      have hd := congrArg (fun v => v ⬝ᵥ w) (hdiff y)
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hKu_w, mul_zero, zero_add] at hd
      have h1 : B u u *ᵥ (K *ᵥ y) ⬝ᵥ w = 0 := by
        rw [sym_dot (hBt u u), hwB, dotProduct_zero]
      rw [h1, add_zero] at hd
      have h2 : y ⬝ᵥ (Lm u w).transpose *ᵥ (K *ᵥ u) = 2 * (B u y *ᵥ (K *ᵥ u) ⬝ᵥ w) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hLspec, smul_dotProduct,
          smul_eq_mul, dotProduct_comm (B u y *ᵥ w), dotProduct_mulVec, ← mulVec_transpose,
          hBt u y]
      have h3 : K *ᵥ y ⬝ᵥ w = -(y ⬝ᵥ K *ᵥ w) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hKt, neg_mulVec, neg_dotProduct,
          dotProduct_comm]
      rw [h2, hd, h3, dotProduct_smul, smul_eq_mul]; ring
    funext i
    have := hdot (Pi.single i 1)
    simpa [single_one_dotProduct] using this
  have hN_Ku : (P u + Q u + R u) *ᵥ (K *ᵥ u) = K *ᵥ u := by
    conv_lhs => rw [← hRK u hu, mulVec_mulVec]
    simp only [Matrix.add_mul, oPR, oQR, iR, zero_add, hRK u hu]
  have hLT0 : (Lm u w).transpose *ᵥ
      (G *ᵥ (Lm u w *ᵥ (K *ᵥ w)) + (w ⬝ᵥ w) • (K *ᵥ u)) = 0 := by
    rw [mulVec_add, mulVec_smul, hLT, mulVec_mulVec, mulVec_mulVec, ← hTL, hBKK w, smul_smul]
    module
  obtain ⟨X, hX⟩ := hRinv
  have hGL : G *ᵥ (Lm u w *ᵥ (K *ᵥ w)) + (w ⬝ᵥ w) • (K *ᵥ u) = 0 := by
    have hfix : (P u + Q u + R u) *ᵥ (G *ᵥ (Lm u w *ᵥ (K *ᵥ w)) + (w ⬝ᵥ w) • (K *ᵥ u)) =
        G *ᵥ (Lm u w *ᵥ (K *ᵥ w)) + (w ⬝ᵥ w) • (K *ᵥ u) := by
      rw [mulVec_add, mulVec_smul, mulVec_mulVec, hNG, hN_Ku]
    have hXt : X.transpose * (Lm u w).transpose = P u + Q u + R u := by
      rw [← transpose_mul, hX, hNt]
    have h0 := congrArg (fun v => X.transpose *ᵥ v) hLT0
    rw [mulVec_zero, mulVec_mulVec, hXt, hfix] at h0
    exact h0
  have hLKw : Lm u w *ᵥ (K *ᵥ w) = (-(c * (w ⬝ᵥ w))) • (K *ᵥ u) := by
    have h0 := congrArg (fun v => B u u *ᵥ v) hGL
    rw [mulVec_zero, mulVec_add, mulVec_smul, mulVec_mulVec, hAG, mulVec_mulVec, hNL,
      hBKK u, hu', mul_one, smul_smul] at h0
    linear_combination (norm := module) h0
  have hmain_Ku : Lm u w *ᵥ ((Lm u w).transpose *ᵥ (K *ᵥ u)) =
      (c ^ 2 * (w ⬝ᵥ w)) • (K *ᵥ u) := by
    rw [hLT, mulVec_smul, hLKw, smul_smul]
    congr 1; ring
  have hz_eq : z = ((K *ᵥ u) ⬝ᵥ z) • (K *ᵥ u) := by
    conv_lhs => rw [← hz, hKR u hu, vecMulVec_mulVec]
    simp [dotProduct_comm]
  rw [hz_eq, mulVec_smul, mulVec_smul, hmain_Ku, smul_smul, smul_smul, mul_comm]
  rfl

theorem main : H1 → H2 →
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 T a b c P Q R hT hord hspec
  obtain ⟨W, hWhom, hWsq, hWort, hWR, hWdual, hWfil⟩ := h1 T a b c P Q R hT hord hspec
  have hdiv := h2 T a b c P Q R hT hord hspec W hWhom hWsq hWort hWR hWdual hWfil
  choose L hL using hdiv
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := fun i => linear_of_div (hWhom i) (hL i)
  let K : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j => eval (Pi.single j 1) (L i)
  have hKL : ∀ x : Fin 16 → ℝ, (fun i => eval x (L i)) = K *ᵥ x := fun x => by
    funext i
    rw [hom1_eval (hLhom i) x]
    rfl
  have hKW : ∀ x : Fin 16 → ℝ, (fun i => eval x (W i)) = (x ⬝ᵥ x) • (K *ᵥ x) := fun x => by
    funext i
    rw [hL i, map_mul, q_eval]
    have := congrFun (hKL x) i
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg ((x ⬝ᵥ x) * ·) this
  have hKR : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → R u = vecMulVec (K *ᵥ u) (K *ᵥ u) := fun u hu => by
    have h1 := hKW u
    rw [show u ⬝ᵥ u = 1 from hu, one_smul] at h1
    rw [hWR u hu, h1]
  have hKort : ∀ x : Fin 16 → ℝ, x ⬝ᵥ (K *ᵥ x) = 0 := fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    have hx2 : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      exact lt_of_lt_of_le (mul_self_pos.2 hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
    have h0 := congrArg (eval x) hWort
    rw [map_sum, map_zero] at h0
    have h1 : (x ⬝ᵥ x) * (x ⬝ᵥ (K *ᵥ x)) = 0 := by
      rw [← h0]
      change (x ⬝ᵥ x) * ∑ i, x i * (K *ᵥ x) i = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun (hKW x) i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [map_mul, eval_X, hi]; ring
    exact (mul_eq_zero.1 h1).resolve_left hx2.ne'
  have hKt : K.transpose = -K := by
    ext i j
    simp only [transpose_apply, Matrix.neg_apply]
    have h1 := hKort (Pi.single i 1 + Pi.single j 1)
    have h2 := hKort (Pi.single i 1)
    have h3 := hKort (Pi.single j 1)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
      mulVec_single_one, col_apply] at h1 h2 h3
    linarith
  have hKsq : ∀ x : Fin 16 → ℝ, K *ᵥ x ⬝ᵥ K *ᵥ x = x ⬝ᵥ x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    have hx2 : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      exact lt_of_lt_of_le (mul_self_pos.2 hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
    have h0 := congrArg (eval x) hWsq
    rw [map_sum, map_pow, q_eval] at h0
    have h1 : (x ⬝ᵥ x) ^ 2 * (K *ᵥ x ⬝ᵥ K *ᵥ x) = (x ⬝ᵥ x) ^ 3 := by
      rw [← h0]
      change (x ⬝ᵥ x) ^ 2 * ∑ i, (K *ᵥ x) i * (K *ᵥ x) i = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun (hKW x) i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [map_mul, hi]; ring
    refine mul_left_cancel₀ (pow_ne_zero 2 hx2.ne') ?_
    linear_combination h1
  have hK2 : K * K = -1 := by
    have hKtk : K.transpose * K = 1 := by
      refine eq_of_quad (by simp) transpose_one fun x => ?_
      rw [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, one_mulVec, hKsq x]
    rw [hKt, Matrix.neg_mul] at hKtk
    exact neg_eq_iff_eq_neg.1 hKtk
  exact linear_rigidity T a b c P Q R hT hord hspec K hKt hK2 hKR

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
