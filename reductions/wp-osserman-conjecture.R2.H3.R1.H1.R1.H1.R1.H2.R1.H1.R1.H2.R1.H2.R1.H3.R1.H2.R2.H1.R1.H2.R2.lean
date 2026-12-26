import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1
import Mathlib

/-
Sub-reduction of norm divisibility for the cubic polynomial eigenvector field W 0 in the
(7; 3, 3, 2) regime of the 16-dimensional Osserman conjecture:
  * H1: Great-circle duality for every circle combination W_theta = cos theta * W 0 + sin theta * W 1
    along unit great circles u + t * W_theta(u).
  * H2: Horizontal complex-structure identity (D W 0 (u))^2 *v y = -y for all unit vectors u and
    all y orthogonal to both u and W 0(u).
  * main: From H1 and H2, Euler identity (D W 0(u) *v u = 3 W 0(u)) and the linear term of
    great-circle duality (D W 0(u) *v W 0(u) = -u) yield the matrix identity
    (D W 0(u))^2 + 1 + 2 u u^T + 2 W 0(u) W 0(u)^T = 0 on the unit sphere. Homogenizing gives
    q * ((D W 0)^2 + q^2 I + 2 q X X^T) = -2 W 0 W 0^T, so q divides (W 0 i)^2. Since q is
    irreducible (hence prime) in R[X_0, ..., X_15], q divides every component W 0 i.

Credit: @bigdegenenergy
-/

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2

open scoped BigOperators
open Matrix MvPolynomial
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1
  (q_eval eval_scale_hom hom1_eval)

/-- Great-circle duality for every orthonormal circle combination of W 0 and W 1 in the
(7; 3, 3, 2) regime. -/
def H1 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < b ∧ 0 < c ∧ b ≠ c) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u)ᵀ = P u ∧ (Q u)ᵀ = Q u ∧ (R u)ᵀ = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 3 ∧ (R u).trace = 2 ∧
      (of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    ∀ (W : Fin 2 → Fin 16 → MvPolynomial (Fin 16) ℝ),
      (∀ s i, (W s i).IsHomogeneous 3) →
      (∀ s t, ∑ i, W s i * W t i = if s = t then (∑ j, X j * X j) ^ 3 else 0) →
      (∀ s, ∑ i, X i * W s i = 0) →
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        R u = ∑ s, vecMulVec (fun i => eval u (W s i)) (fun i => eval u (W s i))) →
      ∀ (θ : ℝ) (u : Fin 16 → ℝ), ∑ i, u i * u i = 1 → ∀ t : ℝ,
        let Wθ : Fin 16 → MvPolynomial (Fin 16) ℝ :=
          fun i => C (Real.cos θ) * W 0 i + C (Real.sin θ) * W 1 i
        (fun i => eval (u + t • fun j => eval u (Wθ j)) (Wθ i)) =
          (1 + t ^ 2) • ((fun i => eval u (Wθ i)) - t • u)

/-- Horizontal complex-structure identity: given the (7; 3, 3, 2) spectral filter and great-circle
duality for all circle combinations of W 0 and W 1, the square of the Jacobian matrix of W 0 acts
as -1 on the 14-dimensional horizontal subspace orthogonal to u and W 0(u) at every unit vector u. -/
def H2 : Prop :=
  ∀ (T : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c : ℝ)
    (P Q R : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, T i j k l = -T j i k l) ∧ (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0)) →
    (a < 0 ∧ 0 < b ∧ 0 < c ∧ b ≠ c) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (P u)ᵀ = P u ∧ (Q u)ᵀ = Q u ∧ (R u)ᵀ = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 3 ∧ (R u).trace = 2 ∧
      (of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u + b • Q u + c • R u) →
    ∀ (q : MvPolynomial (Fin 16) ℝ), q = ∑ j, X j * X j →
    ∀ (J : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)),
      J = Matrix.of (fun p r => ∑ j, ∑ k, X j * X k * C (T r j k p)) →
    ∀ (W : Fin 2 → Fin 16 → MvPolynomial (Fin 16) ℝ),
      (∀ s i, (W s i).IsHomogeneous 3) →
      (∀ s t, ∑ i, W s i * W t i = if s = t then q ^ 3 else 0) →
      (∀ s, ∑ i, X i * W s i = 0) →
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        R u = ∑ s, vecMulVec (fun i => eval u (W s i)) (fun i => eval u (W s i))) →
      (J * ((J - Matrix.diagonal fun _ => C a * q) * (J - Matrix.diagonal fun _ => C b * q)) =
        Matrix.of fun l i => C (c * (c - a) * (c - b)) * ∑ s, W s l * W s i) →
      (∀ (θ : ℝ) (u : Fin 16 → ℝ), ∑ i, u i * u i = 1 → ∀ t : ℝ,
        let Wθ := fun i => C (Real.cos θ) * W 0 i + C (Real.sin θ) * W 1 i
        (fun i => eval (u + t • fun j => eval u (Wθ j)) (Wθ i)) =
          (1 + t ^ 2) • ((fun i => eval u (Wθ i)) - t • u)) →
      ∀ (u y : Fin 16 → ℝ), ∑ i, u i * u i = 1 →
        u ⬝ᵥ y = 0 → (fun i => eval u (W 0 i)) ⬝ᵥ y = 0 →
        let D : Matrix (Fin 16) (Fin 16) ℝ := of fun i j => eval u (pderiv j (W 0 i))
        (D * D) *ᵥ y = -y

lemma hom_ext {d : ℕ} {f g : MvPolynomial (Fin 16) ℝ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → eval u f = eval u g) : f = g := by
  refine MvPolynomial.funext fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have h0 : ∀ (p : MvPolynomial (Fin 16) ℝ), p.IsHomogeneous d →
        eval (0 : Fin 16 → ℝ) p = 0 ^ d * eval (Pi.single 0 1) p := fun p hp => by
      have := eval_scale_hom hp 0 (Pi.single 0 1)
      simpa using this
    rw [h0 f hf, h0 g hg]
    rcases d with _ | d
    · simp only [pow_zero, one_mul]
      exact h (Pi.single 0 1) (by simp [Pi.single_apply])
    · simp
  · have hpos : 0 < ∑ i, x i * x i := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h0; push Not at h0; exact hx (funext h0)
      exact lt_of_lt_of_le (mul_self_pos.2 hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
    let r := Real.sqrt (∑ i, x i * x i)
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    let u : Fin 16 → ℝ := fun i => r⁻¹ * x i
    have hu : ∑ i, u i * u i = 1 := by
      have hsq : r * r = ∑ i, x i * x i := Real.mul_self_sqrt hpos.le
      calc ∑ i, (r⁻¹ * x i) * (r⁻¹ * x i)
          = r⁻¹ * r⁻¹ * ∑ i, x i * x i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = r⁻¹ * r⁻¹ * (r * r) := by rw [hsq]
        _ = 1 := by field_simp
    have hrx : x = fun i => r * u i := funext fun i => by simp [u, hr.ne']
    rw [hrx, eval_scale_hom hf, eval_scale_hom hg, h u hu]

lemma line_coeff_one (p : MvPolynomial (Fin 16) ℝ) (u v : Fin 16 → ℝ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X) p).coeff 1 =
      ∑ j : Fin 16, eval u (pderiv j p) * v j := by
  let φ : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)
  have h0 : ∀ q : MvPolynomial (Fin 16) ℝ, (φ q).coeff 0 = eval u q := by
    intro q
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hcomp := MvPolynomial.map_aeval
      (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)
      (Polynomial.evalRingHom (0 : ℝ)) q
    change Polynomial.evalRingHom (0 : ℝ) (φ q) = eval u q
    rw [hcomp, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext r; simp
    · funext j; simp
  induction p using MvPolynomial.induction_on with
  | C a =>
    change (φ (C a)).coeff 1 = _
    simp [φ]
  | add p q hp hq =>
    change (φ (p + q)).coeff 1 = _
    rw [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, add_mul]
  | mul_X p k hp =>
    change (φ (p * X k)).coeff 1 = _
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hXk : φ (X k) = Polynomial.C (u k) + Polynomial.C (v k) * Polynomial.X := by
      simp [φ]
    rw [hXk, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp only [Nat.one_ne_zero, Nat.zero_ne_one, ↓reduceIte, zero_add, add_zero, h0 p]
    have hhp : (φ p).coeff 1 = ∑ j : Fin 16, eval u (pderiv j p) * v j := hp
    rw [hhp]
    have hpd : ∀ j : Fin 16,
        eval u (pderiv j (p * X k)) * v j =
          eval u (pderiv j p) * u k * v j + (if j = k then eval u p * v j else 0) := by
      intro j
      rw [(pderiv j).leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        eval_X]
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.single_eq_same, map_one, mul_one, ↓reduceIte]
        ring
      · simp only [Pi.single_eq_of_ne (Ne.symm hjk), map_zero, mul_zero, zero_mul, zero_add,
          if_neg hjk, add_zero]
        ring
    simp only [hpd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

lemma line_eval (p : MvPolynomial (Fin 16) ℝ) (u v : Fin 16 → ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X) p).eval t =
      eval (u + t • v) p := by
  have hcomp := MvPolynomial.map_aeval
    (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)
    (Polynomial.evalRingHom t) p
  change Polynomial.evalRingHom t _ = eval (u + t • v) p
  rw [hcomp, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  congr 1
  · ext r; simp
  · funext j
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma q_hom : (∑ j : Fin 16, X j * X j : MvPolynomial (Fin 16) ℝ).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    (isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ j)

private lemma grade_eq {f g : MvPolynomial (Fin 16) ℝ} {n : ℕ}
    (h : (f * g).IsHomogeneous n) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ a b : ℕ, a + b = n ∧ f.IsHomogeneous a ∧ g.IsHomogeneous b := by
  let Phi : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin 16) ℝ) :=
    MvPolynomial.aeval (fun i => Polynomial.C (X i) * Polynomial.X)
  have hPhi_hom : ∀ (p : MvPolynomial (Fin 16) ℝ) (m : ℕ), p.IsHomogeneous m →
      Phi p = Polynomial.C p * Polynomial.X ^ m := by
    intro p m hp
    have hcoeff : ∀ k, (Phi p).coeff k = if k = m then p else 0 := by
      intro k
      have hsum : Phi p = ∑ d ∈ p.support, Polynomial.C (monomial d (p.coeff d)) *
          Polynomial.X ^ (∑ i : Fin 16, d i) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [monomial_eq, map_mul]
        have hC : Phi (C (p.coeff d)) = Polynomial.C (C (p.coeff d)) := by
          simp [Phi, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
        have hP : Phi (d.prod fun i e => X i ^ e) =
            Polynomial.C (d.prod fun i e => X i ^ e) * Polynomial.X ^ (∑ i : Fin 16, d i) := by
          rw [Finsupp.prod, map_prod]
          calc ∏ i ∈ d.support, Phi (X i ^ d i)
              = ∏ i ∈ d.support, (Polynomial.C (X i ^ d i) * Polynomial.X ^ d i) := by
                  refine Finset.prod_congr rfl fun i _ => ?_
                  rw [map_pow, show Phi (X i) = Polynomial.C (X i) * Polynomial.X by simp [Phi],
                    mul_pow, ← map_pow]
            _ = (∏ i ∈ d.support, Polynomial.C (X i ^ d i)) * (∏ i ∈ d.support, Polynomial.X ^ d i) :=
                  Finset.prod_mul_distrib
            _ = Polynomial.C (∏ i ∈ d.support, X i ^ d i) * Polynomial.X ^ (∑ i ∈ d.support, d i) := by
                  rw [← map_prod, Finset.prod_pow_eq_pow_sum]
            _ = Polynomial.C (∏ i ∈ d.support, X i ^ d i) * Polynomial.X ^ (∑ i : Fin 16, d i) := by
                  congr 2
                  exact Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
        rw [hC, hP, ← mul_assoc, ← map_mul]
      rw [hsum, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hkm : k = m
      · subst hkm
        conv_rhs => rw [if_pos rfl, p.as_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdeg : ∑ i : Fin 16, d i = k := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp (mem_support_iff.1 hd)
        rw [if_pos hdeg.symm]
      · rw [if_neg hkm]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdeg : ∑ i : Fin 16, d i = m := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp (mem_support_iff.1 hd)
        rw [if_neg (by omega)]
    ext k
    rw [hcoeff k, Polynomial.coeff_C_mul_X_pow]
  have hPhi_coeff : ∀ (p : MvPolynomial (Fin 16) ℝ) (k : ℕ),
      (Phi p).coeff k = homogeneousComponent k p := by
    intro p k
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have h1 : ∀ j ∈ Finset.range (p.totalDegree + 1),
        (Phi (homogeneousComponent j p)).coeff k = if k = j then homogeneousComponent j p else 0 := by
      intro j _
      rw [hPhi_hom _ j (homogeneousComponent_isHomogeneous j p), Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl h1]
    by_cases hk : k ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem k hk (fun j _ hjk => if_neg (Ne.symm hjk)), if_pos rfl]
    · rw [homogeneousComponent_eq_zero k p (by simpa using hk)]
      exact Finset.sum_eq_zero fun j hj => if_neg fun hkj => hk (by rw [hkj]; exact hj)
  have hPhi_ne : ∀ p : MvPolynomial (Fin 16) ℝ, p ≠ 0 → Phi p ≠ 0 := by
    intro p hp h0
    apply hp
    rw [← sum_homogeneousComponent p]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← hPhi_coeff p k, h0, Polynomial.coeff_zero]
  have hPfg : Phi f * Phi g = Polynomial.C (f * g) * Polynomial.X ^ n := by
    rw [← map_mul, hPhi_hom (f * g) n h]
  have hdeg : (Phi f).natDegree + (Phi g).natDegree = n := by
    have h1 := congrArg Polynomial.natDegree hPfg
    rw [Polynomial.natDegree_mul (hPhi_ne f hf) (hPhi_ne g hg),
      Polynomial.natDegree_C_mul_X_pow n (f * g) (mul_ne_zero hf hg)] at h1
    exact h1
  have hndeg : ∀ (p : MvPolynomial (Fin 16) ℝ), p ≠ 0 →
      (Phi p).natTrailingDegree ≤ (Phi p).natDegree := fun p _ =>
    Polynomial.natTrailingDegree_le_natDegree (Phi p)
  have htr : (Phi f).natTrailingDegree + (Phi g).natTrailingDegree = n := by
    have h1 := congrArg Polynomial.natTrailingDegree hPfg
    have htr_rhs : (Polynomial.C (f * g) * Polynomial.X ^ n).natTrailingDegree = n := by
      have hne : Polynomial.C (f * g) * Polynomial.X ^ n ≠ 0 := by
        intro h0
        have := congrArg (fun P => P.coeff n) h0
        rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_zero] at this
        exact mul_ne_zero hf hg this
      have h2 := Polynomial.trailingDegree_eq_natTrailingDegree hne
      rw [Polynomial.trailingDegree_C_mul_X_pow n (mul_ne_zero hf hg)] at h2
      exact (WithTop.coe_eq_coe.1 h2).symm
    rw [Polynomial.natTrailingDegree_mul (hPhi_ne f hf) (hPhi_ne g hg), htr_rhs] at h1
    exact h1
  have hf_eq : (Phi f).natTrailingDegree = (Phi f).natDegree := by
    have := hndeg f hf; have := hndeg g hg; omega
  have hg_eq : (Phi g).natTrailingDegree = (Phi g).natDegree := by
    have := hndeg f hf; have := hndeg g hg; omega
  have hsingle : ∀ (p : MvPolynomial (Fin 16) ℝ),
      (Phi p).natTrailingDegree = (Phi p).natDegree →
      p.IsHomogeneous (Phi p).natDegree := by
    intro p heq
    have hp_eq : p = homogeneousComponent (Phi p).natDegree p := by
      conv_lhs => rw [← sum_homogeneousComponent p]
      by_cases hm : (Phi p).natDegree ∈ Finset.range (p.totalDegree + 1)
      · refine Finset.sum_eq_single_of_mem _ hm fun k _ hk => ?_
        rw [← hPhi_coeff p k]
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      · rw [homogeneousComponent_eq_zero _ p (by simpa using hm)]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ (Phi p).natDegree := fun h => hm (h ▸ hk)
        rw [← hPhi_coeff p k]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    have hhom := homogeneousComponent_isHomogeneous (Phi p).natDegree p
    rwa [← hp_eq] at hhom
  exact ⟨(Phi f).natDegree, (Phi g).natDegree, hdeg, hsingle f hf_eq, hsingle g hg_eq⟩

lemma q_irreducible : Irreducible (∑ j : Fin 16, X j * X j : MvPolynomial (Fin 16) ℝ) := by
  let q : MvPolynomial (Fin 16) ℝ := ∑ j : Fin 16, X j * X j
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg (eval (Pi.single 0 1 : Fin 16 → ℝ)) h
    rw [q_eval, map_zero] at this
    simp at this
  have hq_nu : ¬ IsUnit q := by
    intro hu
    obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h0 := congrArg (eval (0 : Fin 16 → ℝ)) hc
    have h1 := congrArg (eval (Pi.single 0 1 : Fin 16 → ℝ)) hc
    simp only [q, q_eval, eval_C] at h0 h1
    simp at h0 h1
    linarith
  refine ⟨hq_nu, fun f g hfg => ?_⟩
  have hf0 : f ≠ 0 := fun h => hq0 (show ∑ j, X j * X j = 0 by rw [hfg, h, zero_mul])
  have hg0 : g ≠ 0 := fun h => hq0 (show ∑ j, X j * X j = 0 by rw [hfg, h, mul_zero])
  obtain ⟨a, b, hab, hfa, hgb⟩ := grade_eq (hfg ▸ q_hom) hf0 hg0
  rcases (by omega : a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1)) with rfl | rfl | ⟨rfl, rfl⟩
  · left
    have hdeg0 : f.totalDegree = 0 := Nat.le_zero.1 hfa.totalDegree_le
    have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 hdeg0
    have hc : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, C_0])
    rw [hfC]
    exact (isUnit_iff_ne_zero.2 hc).map C
  · right
    have hdeg0 : g.totalDegree = 0 := Nat.le_zero.1 hgb.totalDegree_le
    have hgC : g = C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 hdeg0
    have hc : g.coeff 0 ≠ 0 := fun h => hg0 (by rw [hgC, h, C_0])
    rw [hgC]
    exact (isUnit_iff_ne_zero.2 hc).map C
  · exfalso
    let c : Fin 16 → ℝ := fun j => eval (Pi.single j 1) f
    have hc_ne : ∃ i : Fin 16, c i ≠ 0 := by
      by_contra h
      push Not at h
      apply hf0
      refine MvPolynomial.funext fun x => ?_
      rw [hom1_eval hfa x, map_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [show eval (Pi.single j 1) f = c j from rfl, h j, zero_mul]
    obtain ⟨i, hi⟩ := hc_ne
    let j : Fin 16 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases h0 : i = 0
      · subst h0; simp [j]
      · simp [j, h0]
    let v : Fin 16 → ℝ := c j • Pi.single i 1 - c i • Pi.single j 1
    have hfv : eval v f = 0 := by
      rw [hom1_eval hfa v]
      have h1 : ∀ k : Fin 16, eval (Pi.single k 1) f * v k =
          (if k = i then c i * c j else 0) - (if k = j then c j * c i else 0) := by
        intro k
        simp only [v, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm]
          · simp [hki, hkj]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hqv : eval v q = 0 := by
      rw [show q = f * g from hfg, map_mul, hfv, zero_mul]
    rw [q_eval] at hqv
    have hvj : v j = -c i := by
      simp [v, hij.symm]
    have hpos : 0 < v ⬝ᵥ v := by
      refine lt_of_lt_of_le (mul_self_pos.2 (show v j ≠ 0 by rw [hvj]; exact neg_ne_zero.2 hi)) ?_
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ j)
    linarith

theorem main : H1 → H2 →
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 T a b c P Q R hT hord hspec q hq J hJ W hWhom hWsq hWort hWR hWfil i
  subst hq
  have hdual := h1 T a b c P Q R hT hord hspec W hWhom hWsq hWort hWR
  have hhoriz := h2 T a b c P Q R hT hord hspec _ rfl J hJ W hWhom hWsq hWort hWR hWfil hdual
  let W0 : Fin 16 → MvPolynomial (Fin 16) ℝ := W 0
  let Dp : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
    Matrix.of fun r k => pderiv k (W0 r)
  let q0 : MvPolynomial (Fin 16) ℝ := ∑ j : Fin 16, X j * X j
  have hD_hom : ∀ r k, (Dp r k).IsHomogeneous 2 := fun r k => (hWhom 0 r).pderiv
  let M : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
    Matrix.of fun r s =>
      (∑ k : Fin 16, Dp r k * Dp k s) + (if r = s then q0 * q0 else 0) +
        C (2 : ℝ) * q0 * X r * X s
  have hM_hom : ∀ r s, (M r s).IsHomogeneous 4 := by
    intro r s
    refine ((MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ =>
      (hD_hom r k).mul (hD_hom k s)).add ?_).add ?_
    · split_ifs
      · exact q_hom.mul q_hom
      · exact isHomogeneous_zero _ _ _
    · have h2 : (C (2 : ℝ) * q0).IsHomogeneous 2 := q_hom.C_mul 2
      have h3 : (C (2 : ℝ) * q0 * X r).IsHomogeneous 3 := h2.mul (isHomogeneous_X ℝ r)
      exact h3.mul (isHomogeneous_X ℝ s)
  have hMu : ∀ (u : Fin 16 → ℝ), ∑ j, u j * u j = 1 → ∀ r s,
      eval u (M r s) = (-2 : ℝ) * (eval u (W0 r) * eval u (W0 s)) := by
    intro u hu
    have hu' : u ⬝ᵥ u = 1 := hu
    let w : Fin 16 → ℝ := fun j => eval u (W0 j)
    let Du : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun r k => eval u (Dp r k)
    have hww : w ⬝ᵥ w = 1 := by
      have h0 := congrArg (eval u) (hWsq 0 0)
      rw [if_pos rfl, map_sum, map_pow, q_eval, hu', one_pow] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm
    have huw : u ⬝ᵥ w = 0 := by
      have h0 := congrArg (eval u) (hWort 0)
      rw [map_sum, map_zero] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_X]
    have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
    have hDu_u : Du *ᵥ u = (3 : ℝ) • w := by
      funext r
      have heul := (hWhom 0 r).sum_X_mul_pderiv
      have hev := congrArg (eval u) heul
      rw [map_sum, map_nsmul, nsmul_eq_mul] at hev
      change ∑ k, eval u (pderiv k (W 0 r)) * u k = 3 * eval u (W 0 r)
      have hev' : ∑ x, eval u (X x * pderiv x (W 0 r)) = (3 : ℝ) * eval u (W 0 r) := by
        simpa using hev
      rw [← hev']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, eval_X, mul_comm]
    have hDu_w : Du *ᵥ w = -u := by
      have h0 := hdual 0 u hu
      funext r
      let p : Polynomial ℝ :=
        MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X) (W0 r)
      let rhs : Polynomial ℝ :=
        (1 + Polynomial.X ^ 2) * (Polynomial.C (w r) - Polynomial.C (u r) * Polynomial.X)
      have hpeq : p = rhs := by
        refine Polynomial.funext fun t => ?_
        rw [line_eval]
        have ht := congrFun (h0 t) r
        simp only [Real.cos_zero, Real.sin_zero, map_one, map_zero, one_mul, zero_mul, add_zero] at ht
        rw [show (fun j => eval u (W 0 j)) = w from rfl] at ht
        simp only [rhs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        have ht' : eval (u + t • w) (W0 r) = (1 + t ^ 2) * (w r - t * u r) := by
          simpa [W0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using ht
        rw [ht']
        ring
      have hc1 := congrArg (fun f => f.coeff 1) hpeq
      rw [line_coeff_one] at hc1
      have hrhs1 : rhs.coeff 1 = -u r := by
        have hexp : rhs = Polynomial.C (w r) + Polynomial.C (-u r) * Polynomial.X +
            Polynomial.C (w r) * Polynomial.X ^ 2 + Polynomial.C (-u r) * Polynomial.X ^ 3 := by
          simp only [rhs, map_neg]; ring
        rw [hexp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_mul_X_pow]
        norm_num
      rw [hrhs1] at hc1
      exact hc1
    have hD2_u : (Du * Du) *ᵥ u = (-3 : ℝ) • u := by
      rw [← mulVec_mulVec, hDu_u, mulVec_smul, hDu_w]; module
    have hD2_w : (Du * Du) *ᵥ w = (-3 : ℝ) • w := by
      rw [← mulVec_mulVec, hDu_w, mulVec_neg, hDu_u]; module
    have hmat_zero : ∀ x : Fin 16 → ℝ,
        (Du * Du + 1 + (2 : ℝ) • vecMulVec u u + (2 : ℝ) • vecMulVec w w) *ᵥ x = 0 := by
      intro x
      let α : ℝ := u ⬝ᵥ x
      let β : ℝ := w ⬝ᵥ x
      let y : Fin 16 → ℝ := x - α • u - β • w
      have huy : u ⬝ᵥ y = 0 := by
        simp only [y, dotProduct_sub, dotProduct_smul, hu', huw, smul_eq_mul, α, β]; ring
      have hwy : w ⬝ᵥ y = 0 := by
        simp only [y, dotProduct_sub, dotProduct_smul, hww, hwu, smul_eq_mul, α, β]; ring
      have hD2_y : (Du * Du) *ᵥ y = -y := hhoriz u y hu huy hwy
      have hx : x = α • u + β • w + y := by simp only [y]; abel
      have h1 : (Du * Du) *ᵥ x = α • ((-3 : ℝ) • u) + β • ((-3 : ℝ) • w) + (-y) := by
        conv_lhs => rw [hx]
        rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hD2_u, hD2_w, hD2_y]
      have h2 : vecMulVec u u *ᵥ x = α • u := by
        rw [vecMulVec_mulVec]; simp [α]
      have h3 : vecMulVec w w *ᵥ x = β • w := by
        rw [vecMulVec_mulVec]; simp [β]
      simp only [add_mulVec, one_mulVec, smul_mulVec, h1, h2, h3]
      conv_lhs => rw [hx]
      module
    intro r s
    have h0 := congrFun (hmat_zero (Pi.single s 1)) r
    rw [mulVec_single_one] at h0
    simp only [col_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, Pi.zero_apply, w] at h0
    have hMev : eval u (M r s) =
        (∑ k, Du r k * Du k s) + (if r = s then 1 else 0) + 2 * u r * u s := by
      simp only [M, q0, Matrix.of_apply, map_add, map_sum, map_mul, eval_C, eval_X]
      split_ifs <;> simp [Du, hu, mul_assoc]
    rw [hMev]
    linarith
  have hpoly : q0 * M i i = C (-2 : ℝ) * (W0 i * W0 i) := by
    refine hom_ext (d := 6) (q_hom.mul (hM_hom i i)) (((hWhom 0 i).mul (hWhom 0 i)).C_mul (-2))
      fun u hu => ?_
    rw [map_mul, map_mul, map_mul, eval_C, q_eval, show u ⬝ᵥ u = 1 from hu, one_mul]
    exact hMu u hu i i
  have hdvd_sq : q0 ∣ W0 i * W0 i := by
    refine ⟨C (-1 / 2 : ℝ) * M i i, ?_⟩
    have h1 := congrArg (C (-1 / 2 : ℝ) * ·) hpoly
    have h2 : C (-1 / 2 : ℝ) * (C (-2 : ℝ) * (W0 i * W0 i)) = W0 i * W0 i := by
      rw [← mul_assoc, ← C_mul]
      norm_num
    rw [h2] at h1
    rw [← h1]
    ring
  have hprime : Prime q0 := UniqueFactorizationMonoid.irreducible_iff_prime.1 q_irreducible
  rcases hprime.dvd_or_dvd hdvd_sq with h | h <;> exact h

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2
