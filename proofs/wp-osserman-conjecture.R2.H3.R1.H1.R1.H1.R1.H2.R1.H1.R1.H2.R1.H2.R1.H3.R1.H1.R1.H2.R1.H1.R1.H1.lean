import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-
Proof of H1 of sub-reduction H1.R1:
Constructs a homogeneous cubic polynomial eigenvector field W for the simple middle eigenvalue c
(a < 0 < c < b, traces 3, 4, 1) satisfying norm, orthogonality, duality on great circles, and
the degree-6 spectral filter identity J(J - a|x|^2)(J - b|x|^2) = c(c - a)(c - b) W W^T.

Credit: @bigdegenenergy
-/

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

open scoped BigOperators
open Matrix MvPolynomial
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.LF

private noncomputable def q16 : MvPolynomial (Fin 16) ℝ := ∑ j : Fin 16, X j * X j

private lemma q16_hom : q16.IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

private lemma q16_eval (x : Fin 16 → ℝ) : eval x q16 = x ⬝ᵥ x := by
  simp [q16, dotProduct]

private lemma q16_ne_zero : q16 ≠ 0 := by
  intro h
  have := congrArg (eval (Pi.single 0 1 : Fin 16 → ℝ)) h
  rw [q16_eval, map_zero] at this
  simp at this

private lemma hom_of_pow_div {k : ℕ} {p w : MvPolynomial (Fin 16) ℝ}
    (hp : p.IsHomogeneous (2 * k + 3)) (hdiv : p = q16 ^ k * w) :
    w.IsHomogeneous 3 := by
  have h1 : ∀ (t : ℝ) (x : Fin 16 → ℝ), eval (fun i => t * x i) w = t ^ 3 * eval x w := by
    have hnz : ∀ (t : ℝ) (x : Fin 16 → ℝ), t ≠ 0 → x ≠ 0 →
        eval (fun i => t * x i) w = t ^ 3 * eval x w := by
      intro t x ht hx
      have hx2 : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra h; push Not at h; exact hx (funext h)
        exact lt_of_lt_of_le (mul_self_pos.2 hi)
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
      have hsc := T2.eval_scale hp t x
      rw [hdiv, map_mul, map_mul, map_pow, map_pow, q16_eval, q16_eval] at hsc
      have htx : (fun i => t * x i) ⬝ᵥ (fun i => t * x i) = t ^ 2 * (x ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [htx, mul_pow, ← pow_mul] at hsc
      have hne : t ^ (2 * k) * (x ⬝ᵥ x) ^ k ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hx2.ne')
      refine mul_left_cancel₀ hne ?_
      have hexp : t ^ (2 * k + 3) = t ^ (2 * k) * t ^ 3 := pow_add t (2 * k) 3
      rw [hexp] at hsc
      linear_combination hsc
    have hc : Continuous fun (p : ℝ × (Fin 16 → ℝ)) =>
        eval (fun i => p.1 * p.2 i) w - p.1 ^ 3 * eval p.2 w := by
      have c1 : Continuous fun p : ℝ × (Fin 16 → ℝ) => (fun i => p.1 * p.2 i : Fin 16 → ℝ) :=
        continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
      exact ((MvPolynomial.continuous_eval w).comp c1).sub
        ((continuous_fst.pow 3).mul ((MvPolynomial.continuous_eval w).comp continuous_snd))
    intro t x
    have hdense : Dense {p : ℝ × (Fin 16 → ℝ) | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
      (dense_compl_singleton (0 : ℝ)).prod (dense_compl_singleton (0 : Fin 16 → ℝ))
    have h0 := Continuous.ext_on hdense hc continuous_const fun p hp => by
      simp only [Set.mem_ofPred_eq] at hp
      exact sub_eq_zero.2 (hnz p.1 p.2 hp.1 hp.2)
    exact sub_eq_zero.1 (congrFun h0 (t, x))
  exact T2.homog_of_eval h1

private lemma hom_mul_mat {d1 d2 : ℕ}
    {A B : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)}
    (hA : ∀ i j, (A i j).IsHomogeneous d1) (hB : ∀ i j, (B i j).IsHomogeneous d2) (i j : Fin 16) :
    ((A * B) i j).IsHomogeneous (d1 + d2) := by
  rw [Matrix.mul_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => (hA i k).mul (hB k j)

private lemma solve_H1 :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro T a b c P Q R hT hord hspec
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
  let JacU : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ :=
    fun u => Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l
  have hSpec : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        JacU u * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u := by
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
    have jP : JacU u * P u = a • P u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * P u = a • P u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, iP, oQP, oRP, smul_zero, add_zero]
    have jQ : JacU u * Q u = b • Q u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * Q u = b • Q u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, iQ, oPQ, oRQ, smul_zero, add_zero, zero_add]
    have jR : JacU u * R u = c • R u := by
      show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) * R u = c • R u
      rw [hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, iR, oPR, oQR, smul_zero, zero_add]
    have Pj : P u * JacU u = a • P u := by
      show P u * (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = a • P u
      rw [hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, iP, oPQ, oPR, smul_zero, add_zero]
    have Qj : Q u * JacU u = b • Q u := by
      show Q u * (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = b • Q u
      rw [hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, iQ, oQP, oQR, smul_zero, add_zero, zero_add]
    have Rj : R u * JacU u = c • R u := by
      show R u * (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) = c • R u
      rw [hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, iR, oRP, oRQ, smul_zero, zero_add]
    have Ju : (JacU u).mulVec u = 0 := T3.jac_self hT.1 u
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
      simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vP, iP, oQP, oRP]; abel
    have o0Q : E0 u * Q u = 0 := by
      simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vQ, oPQ, iQ, oRQ]; abel
    have o0R : E0 u * R u = 0 := by
      simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vR, oPR, oQR, iR]; abel
    have oP0 : P u * E0 u = 0 := by
      simp only [E0, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Pv, iP, oPQ, oPR]; abel
    have oQ0 : Q u * E0 u = 0 := by
      simp only [E0, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Qv, oQP, iQ, oQR]; abel
    have oR0 : R u * E0 u = 0 := by
      simp only [E0, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Rv, oRP, oRQ, iR]; abel
    have i0 : E0 u * E0 u = E0 u := by
      have e1 : E0 u * vecMulVec u u = 0 := by
        simp only [E0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, vv, Pv, Qv, Rv]; abel
      calc E0 u * E0 u = E0 u * (1 - vecMulVec u u - (P u + Q u + R u)) := rfl
        _ = E0 u := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, e1, o0P, o0Q, o0R]; abel
    have t0 : (E0 u).trace = 7 := by
      simp only [E0, trace_sub, trace_add, trace_one, Fintype.card_fin, trace_vecMulVec,
        show u ⬝ᵥ u = 1 from hu, tP, tQ, tR]
      norm_num
    have j0 : JacU u * E0 u = (0 : ℝ) • E0 u := by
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
  have hcσ : c ∈ σ := by simp [σ]
  obtain ⟨d, Cmat, hC⟩ := T3.final1 T σ m E c hT hSpec hcσ hmc
  let W0 : Fin 16 → MvPolynomial (Fin 16) ℝ := fun i => Cmat i 0
  have hW0_mul : ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 → ∀ l i,
      eval (r • v) (W0 l) * eval (r • v) (W0 i) = (r * r) ^ (2 * d + 1) * R v l i := by
    intro r v hv l i
    have h1 := congrFun (congrFun (hC r v hv).1 l) i
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hEc v] at h1
    exact h1
  have hW0_sum : ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
      ∑ i, eval (r • v) (W0 i) * eval (r • v) (W0 i) = (r * r) ^ (2 * d + 1) := by
    intro r v hv
    have h1 := congrFun (congrFun (hC r v hv).2 0) 0
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    simpa only [Matrix.transpose_apply, Matrix.map_apply, W0] using h1
  have hW0_hom : ∀ l, (W0 l).IsHomogeneous (2 * d + 1) := by
    intro l
    refine T3.sq_hom (pow_two (W0 l)) (T2.homog_of_eval fun t x => ?_)
    obtain ⟨ρ, v, hv, rfl⟩ := T3.unit_scale x
    have h1 : (fun i => t * (ρ • v) i) = (t * ρ) • v := by funext i; simp [mul_assoc]
    rw [h1, map_mul, map_mul, hW0_mul (t * ρ) v hv l l, hW0_mul ρ v hv l l]
    rw [show t * ρ * (t * ρ) = t ^ 2 * (ρ * ρ) by ring, mul_pow, ← pow_mul, mul_comm 2]
    ring
  have hW0_sq : ∑ i, W0 i * W0 i = q16 ^ (2 * d + 1) := by
    refine T2.hom_ext
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
        rw [show 2 * (2 * d + 1) = (2 * d + 1) + (2 * d + 1) by ring]
        exact (hW0_hom i).mul (hW0_hom i))
      (q16_hom.pow (2 * d + 1)) fun u hu => ?_
    rw [map_sum, map_pow, q16_eval, show u ⬝ᵥ u = 1 from hu, one_pow]
    have h1 := hW0_sum 1 u hu
    simp only [one_smul, one_mul, one_pow] at h1
    simpa only [map_mul] using h1
  have hW0_ort : ∑ i, X i * W0 i = 0 := by
    refine T2.hom_ext
      (MvPolynomial.IsHomogeneous.sum _ _ (1 + (2 * d + 1)) fun i _ =>
        (isHomogeneous_X ℝ i).mul (hW0_hom i))
      (MvPolynomial.isHomogeneous_zero _ _ _) fun u hu => ?_
    rw [map_sum, map_zero]
    have hRu : (R u).mulVec u = 0 := by
      have := T3.E_self (R := T) (σ := σ) (m := m) (E := E) hSpec hcσ hu
      rwa [hEc u] at this
    have hRmat : R u = vecMulVec (fun i => eval u (W0 i)) (fun i => eval u (W0 i)) := by
      ext l i
      have h1 := hW0_mul 1 u hu l i
      simp only [one_smul, one_mul, one_pow, one_mul] at h1
      rw [vecMulVec_apply, h1]
    have h1 := congrArg (fun v => u ⬝ᵥ v) hRu
    rw [hRmat, vecMulVec_mulVec, dotProduct_smul, dotProduct_zero, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, dotProduct_comm u] at h1
    have h0 : (fun i => eval u (W0 i)) ⬝ᵥ u = 0 := mul_self_eq_zero.1 h1
    simpa only [dotProduct, map_mul, eval_X, mul_comm] using h0
  let J : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
    Matrix.of fun p q' => ∑ j, ∑ k, X j * X k * C (T q' j k p)
  let shJ : ℝ → Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
    fun s => J - Matrix.diagonal fun _ => C s * q16
  let M : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ) :=
    J * (shJ a * shJ b)
  have hJhom : ∀ l i, (J l i).IsHomogeneous 2 := fun l i => by
    show (∑ j, ∑ k, X j * X k * C (T i j k l)).IsHomogeneous 2
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
        rw [mul_comm (X j * X k)]
        exact ((isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ k)).C_mul _
  have hsh_hom : ∀ (s : ℝ) (l i : Fin 16), (shJ s l i).IsHomogeneous 2 := by
    intro s l i
    show (J l i - (Matrix.diagonal fun _ => C s * q16) l i).IsHomogeneous 2
    refine (hJhom l i).sub ?_
    by_cases hli : l = i
    · subst hli; simp only [Matrix.diagonal_apply_eq]; exact q16_hom.C_mul s
    · simp only [Matrix.diagonal_apply_ne _ hli]; exact MvPolynomial.isHomogeneous_zero _ _ _
  have hMhom : ∀ l i, (M l i).IsHomogeneous 6 := fun l i =>
    hom_mul_mat hJhom (hom_mul_mat (hsh_hom a) (hsh_hom b)) l i
  have hM_eval : ∀ (u : Fin 16 → ℝ), ∑ i, u i * u i = 1 →
      M.map (eval u) = (c * (c - a) * (c - b)) • R u := by
    intro u hu
    obtain ⟨sP, sQ, sR, iP, iQ, iR, oPQ, oPR, oQR, -, -, -, hJu⟩ := hspec u hu
    have oQP : Q u * P u = 0 := by
      have := congrArg Matrix.transpose oPQ
      rwa [transpose_mul, sQ, sP, transpose_zero] at this
    have oRP : R u * P u = 0 := by
      have := congrArg Matrix.transpose oPR
      rwa [transpose_mul, sR, sP, transpose_zero] at this
    have oRQ : R u * Q u = 0 := by
      have := congrArg Matrix.transpose oQR
      rwa [transpose_mul, sR, sQ, transpose_zero] at this
    have hJe : J.map (eval u) = JacU u := by
      ext l i; simp [J, JacU]
    have hshe : ∀ s : ℝ, (shJ s).map (eval u) = JacU u - s • 1 := fun s => by
      ext l i
      show eval u (J l i - (Matrix.diagonal fun _ => C s * q16) l i) = (JacU u - s • 1) l i
      rw [map_sub]
      have h1 : eval u (J l i) = JacU u l i := congrFun (congrFun hJe l) i
      rw [h1]
      by_cases hli : l = i
      · subst hli
        simp only [Matrix.diagonal_apply_eq, map_mul, eval_C, q16_eval, show u ⬝ᵥ u = 1 from hu,
          mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      · simp only [Matrix.diagonal_apply_ne _ hli, map_zero, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hli, smul_eq_mul, mul_zero]
    rw [show M = J * (shJ a * shJ b) from rfl, Matrix.map_mul, Matrix.map_mul, hJe, hshe a, hshe b]
    show (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) *
      (((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) - a • 1) *
        ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l) - b • 1)) = _
    rw [hJu]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      iP, iQ, iR, oPQ, oQP, oPR, oRP, oQR, oRQ, smul_zero, add_zero, zero_add]
    module
  have hM_eq : ∀ l i, q16 ^ (2 * d + 1) * M l i = C (c * (c - a) * (c - b)) * q16 ^ 3 * (W0 l * W0 i) := by
    intro l i
    refine T2.hom_ext
      ((q16_hom.pow (2 * d + 1)).mul (hMhom l i))
      (by
        rw [show 2 * (2 * d + 1) + 6 = 2 * 3 + ((2 * d + 1) + (2 * d + 1)) by ring]
        exact ((q16_hom.pow 3).C_mul _).mul ((hW0_hom l).mul (hW0_hom i))) fun u hu => ?_
    have h1 := congrFun (congrFun (hM_eval u hu) l) i
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 := hW0_mul 1 u hu l i
    simp only [one_smul, one_mul, one_pow, one_mul] at h2
    simp only [map_mul, map_pow, eval_C, q16_eval, show u ⬝ᵥ u = 1 from hu, one_pow, one_mul,
      mul_one, h1, h2]
  -- Reduce d to 1 (degree 3)
  have hκ0 : c * (c - a) * (c - b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc.ne' (by linarith)) (by linarith)
  have hW_ex : ∃ W : Fin 16 → MvPolynomial (Fin 16) ℝ,
      (∀ i, (W i).IsHomogeneous 3) ∧
      (∑ i, W i * W i = q16 ^ 3) ∧
      (∑ i, X i * W i = 0) ∧
      (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        R u = vecMulVec (fun i => eval u (W i)) (fun i => eval u (W i))) ∧
      (∀ l i, M l i = C (c * (c - a) * (c - b)) * (W l * W i)) := by
    cases d with
    | zero =>
      refine ⟨fun i => q16 * W0 i, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        exact q16_hom.mul (hW0_hom i)
      · have : ∑ i, q16 * W0 i * (q16 * W0 i) = q16 ^ 2 * ∑ i, W0 i * W0 i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hW0_sq]; ring
      · have : ∑ i, X i * (q16 * W0 i) = q16 * ∑ i, X i * W0 i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hW0_ort, mul_zero]
      · intro u hu; ext l i
        have h1 := hW0_mul 1 u hu l i
        simp only [one_smul, one_mul, one_pow, one_mul] at h1
        simp only [vecMulVec_apply, map_mul, q16_eval, show u ⬝ᵥ u = 1 from hu, one_mul, h1]
      · intro l i
        have h1 := hM_eq l i
        simp only [Nat.mul_zero, zero_add, pow_one] at h1
        refine mul_left_cancel₀ q16_ne_zero ?_
        linear_combination h1
    | succ k =>
      have hM_k : ∀ l i, q16 ^ (2 * k) * M l i = C (c * (c - a) * (c - b)) * (W0 l * W0 i) := by
        intro l i
        have h1 := hM_eq l i
        refine mul_left_cancel₀ (pow_ne_zero 3 q16_ne_zero) ?_
        have h2 : q16 ^ 3 * (q16 ^ (2 * k) * M l i) = q16 ^ (2 * (k + 1) + 1) * M l i := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
        rw [h2, h1]; ring
      have hdvd : ∀ i, q16 ^ k ∣ W0 i := by
        intro i
        have hsq : (q16 ^ k) ^ 2 ∣ (W0 i) ^ 2 := by
          refine ⟨C (c * (c - a) * (c - b))⁻¹ * M i i, ?_⟩
          have h1 := congrArg (C (c * (c - a) * (c - b))⁻¹ * ·) (hM_k i i)
          simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ0, map_one, one_mul] at h1
          rw [pow_two, ← h1, ← pow_mul, mul_comm k 2]; ring
        exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 hsq
      choose W hW using hdvd
      refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have h1 : (W0 i).IsHomogeneous (2 * k + 3) := by
          convert hW0_hom i using 1; omega
        exact hom_of_pow_div h1 (hW i)
      · refine mul_left_cancel₀ (pow_ne_zero (2 * k) q16_ne_zero) ?_
        have h1 : q16 ^ (2 * k) * ∑ i, W i * W i = ∑ i, W0 i * W0 i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hW i, two_mul, pow_add]; ring
        rw [h1, hW0_sq, ← pow_add]; congr 1
      · refine mul_left_cancel₀ (pow_ne_zero k q16_ne_zero) ?_
        have h1 : q16 ^ k * ∑ i, X i * W i = ∑ i, X i * W0 i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hW i]; ring
        rw [h1, hW0_ort, mul_zero]
      · intro u hu; ext l i
        have h1 := hW0_mul 1 u hu l i
        simp only [one_smul, one_mul, one_pow, one_mul] at h1
        have h2 : ∀ j, eval u (W0 j) = eval u (W j) := fun j => by
          rw [hW j, map_mul, map_pow, q16_eval, show u ⬝ᵥ u = 1 from hu, one_pow, one_mul]
        rw [vecMulVec_apply, ← h2 l, ← h2 i, h1]
      · intro l i
        refine mul_left_cancel₀ (pow_ne_zero (2 * k) q16_ne_zero) ?_
        rw [hM_k l i, hW l, hW i, two_mul, pow_add]; ring
  obtain ⟨W, hWhom, hWsq, hWort, hWR, hWfil⟩ := hW_ex
  -- Prove duality on great circles
  have hcont : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E c u.1 := by
    have heq : (fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E c u.1) =
        fun u => vecMulVec (fun i => eval u.1 (W i)) (fun i => eval u.1 (W i)) :=
      funext fun u => by rw [hEc u.1, hWR u.1 u.2]
    rw [heq]
    refine continuous_matrix fun l i => ?_
    simp only [vecMulVec_apply]
    exact ((MvPolynomial.continuous_eval (W l)).comp continuous_subtype_val).mul
      ((MvPolynomial.continuous_eval (W i)).comp continuous_subtype_val)
  have hDual := T3.dual (σ := σ) (m := m) (E := E) hT.1 hT.2.1 hT.2.2 hSpec hcσ hcont fun u hu =>
    T3.E_self (R := T) (σ := σ) (m := m) (E := E) hSpec hcσ hu
  have hWdual : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ t : ℝ,
      (fun i => eval (u + t • fun j => eval u (W j)) (W i)) =
        (1 + t ^ 2) • ((fun i => eval u (W i)) - t • u) := by
    intro u hu t
    let v : Fin 16 → ℝ := fun i => eval u (W i)
    have hvv : v ⬝ᵥ v = 1 := by
      have h0 := congrArg (eval u) hWsq
      rw [map_sum, map_pow, q16_eval, show u ⬝ᵥ u = 1 from hu, one_pow] at h0
      simpa only [dotProduct, v, map_mul] using h0
    have hRv : (E c u).mulVec v = v := by
      rw [hEc u, hWR u hu, vecMulVec_mulVec]
      simp only [v, hvv, MulOpposite.op_one, one_smul]
    have hD := hDual u hu v hvv hRv
    let f : ℝ → ℝ := fun θ =>
      (fun i => eval (Real.cos θ • u + Real.sin θ • v) (W i)) ⬝ᵥ
        (-Real.sin θ • u + Real.cos θ • v)
    have hf_cont : Continuous f := by
      have c1 : Continuous fun θ : ℝ => Real.cos θ • u + Real.sin θ • v := by fun_prop
      have c2 : Continuous fun θ : ℝ => -Real.sin θ • u + Real.cos θ • v := by fun_prop
      exact continuous_finsetSum _ fun i _ =>
        ((MvPolynomial.continuous_eval (W i)).comp c1).mul ((continuous_apply i).comp c2)
    have hf_sq : ∀ θ : ℝ, f θ * f θ = 1 := fun θ => by
      obtain ⟨b1, b2, b3⟩ := hD θ
      rw [hEc, hWR _ b1, vecMulVec_mulVec] at b3
      have b4 := congrArg (fun z => z ⬝ᵥ (-Real.sin θ • u + Real.cos θ • v)) b3
      have b5 : (-Real.sin θ • u + Real.cos θ • v) ⬝ᵥ (-Real.sin θ • u + Real.cos θ • v) = 1 := b2
      simp only [b5, smul_dotProduct, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at b4
      exact b4
    have hf0 : f 0 = 1 := by
      show (fun i => eval (Real.cos 0 • u + Real.sin 0 • v) (W i)) ⬝ᵥ
        (-Real.sin 0 • u + Real.cos 0 • v) = 1
      simp [v, hvv]
    have hf1 : ∀ θ : ℝ, f θ = 1 := by
      intro θ
      have hsq := hf_sq θ
      have hpm : f θ = 1 ∨ f θ = -1 := by
        have : (f θ - 1) * (f θ + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      rcases hpm with h | h
      · exact h
      · exfalso
        obtain ⟨θ0, hθ0⟩ := mem_range_of_exists_le_of_exists_ge hf_cont
          ⟨θ, by rw [h]; norm_num⟩ ⟨0, by rw [hf0]; norm_num⟩ (c := (0 : ℝ))
        have := hf_sq θ0
        rw [hθ0] at this; norm_num at this
    have hWθ : ∀ θ : ℝ,
        (fun i => eval (Real.cos θ • u + Real.sin θ • v) (W i)) =
          -Real.sin θ • u + Real.cos θ • v := fun θ => by
      obtain ⟨b1, _, b3⟩ := hD θ
      rw [hEc, hWR _ b1, vecMulVec_mulVec] at b3
      have h1 : f θ = 1 := hf1 θ
      simpa only [f, h1, MulOpposite.op_one, one_smul] using b3
    let r : ℝ := √(1 + t ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r * r = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
    have hcos : Real.cos (Real.arctan t) = 1 / r := Real.cos_arctan t
    have hsin : Real.sin (Real.arctan t) = t / r := Real.sin_arctan t
    have hut : u + t • v = r • (Real.cos (Real.arctan t) • u + Real.sin (Real.arctan t) • v) := by
      rw [hcos, hsin]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hrpos.ne']
    funext i
    rw [hut]
    have hsc := T2.eval_scale (hWhom i) r
      (Real.cos (Real.arctan t) • u + Real.sin (Real.arctan t) • v)
    change eval (r • (Real.cos (Real.arctan t) • u + Real.sin (Real.arctan t) • v)) (W i) = _
    have hsc' : eval (r • (Real.cos (Real.arctan t) • u + Real.sin (Real.arctan t) • v)) (W i) =
        r ^ 3 * eval (Real.cos (Real.arctan t) • u + Real.sin (Real.arctan t) • v) (W i) := hsc
    have hr3 : r ^ 3 = r * (1 + t ^ 2) := by rw [pow_succ, pow_two, hr2]; ring
    rw [hsc', congrFun (hWθ (Real.arctan t)) i]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcos, hsin, hr3, v]
    field_simp [hrpos.ne']
    ring
  exact ⟨W, hWhom, hWsq, hWort, hWR, hWdual, Matrix.ext fun l i => hWfil l i⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1.solve_H1
