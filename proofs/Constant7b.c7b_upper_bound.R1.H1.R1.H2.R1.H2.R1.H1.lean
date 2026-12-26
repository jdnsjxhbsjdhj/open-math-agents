import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H1:
-- Bivariate Gel'fond multi-factor height inequality via Kronecker substitution,
-- complex Mahler measure, and Landau's root-reflection L2 invariance identity.

/-!
# Proof of bivariate Gel'fond multi-factor height inequality (`R1.H1`)

Proves the multi-factor coefficient bound for products of bivariate integer polynomials using
Kronecker substitution into `C[X]`, complex Mahler measure, and Landau's root-reflection L2
invariance identity.
-/

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H1

open Real

private noncomputable def maxCoeff (P : MvPolynomial (Fin 2) ℤ) : ℕ :=
  P.support.sup (fun m => (P.coeff m).natAbs)

private lemma finsupp_fin2_sum (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private noncomputable def polyNormSq (f : Polynomial ℂ) : ℝ :=
  ∑ k ∈ f.support, ‖f.coeff k‖ ^ 2

private lemma polyNormSq_nonneg (f : Polynomial ℂ) : 0 ≤ polyNormSq f := by
  unfold polyNormSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma polyNormSq_eq_sum_range (f : Polynomial ℂ) {N : ℕ}
    (hN : ∀ k, N ≤ k → f.coeff k = 0) :
    polyNormSq f = ∑ k ∈ Finset.range N, ‖f.coeff k‖ ^ 2 := by
  unfold polyNormSq
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    by_contra hle
    push Not at hle
    exact (Polynomial.mem_support_iff.mp hk) (hN k hle)
  · intro k _ hnot
    have hc : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hnot
    simp [hc]

private lemma norm_sq_sub_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * starRingEnd ℂ v).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma polyNormSq_mul_X_sub_C_eq (g : Polynomial ℂ) (a : ℂ) :
    polyNormSq (g * (Polynomial.X - Polynomial.C a)) =
      polyNormSq (g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1)) := by
  let N : ℕ := g.natDegree + 3
  have hg_zero : ∀ k, N - 1 ≤ k → g.coeff k = 0 := by
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h1_zero : ∀ k, N ≤ k → (g * (Polynomial.X - Polynomial.C a)).coeff k = 0 := by
    intro k hk
    rcases k with _ | j
    · omega
    · rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      have h1 : g.coeff j = 0 := hg_zero j (by omega)
      have h2 : g.coeff (j + 1) = 0 := hg_zero (j + 1) (by omega)
      simp [h1, h2]
  have h2_zero : ∀ k, N ≤ k →
      (g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1)).coeff k = 0 := by
    intro k hk
    rcases k with _ | j
    · omega
    · have hmul : g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1) =
          Polynomial.C (starRingEnd ℂ a) * (g * Polynomial.X) - g := by ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      have h1 : g.coeff j = 0 := hg_zero j (by omega)
      have h2 : g.coeff (j + 1) = 0 := hg_zero (j + 1) (by omega)
      simp [h1, h2]
  rw [polyNormSq_eq_sum_range _ h1_zero, polyNormSq_eq_sum_range _ h2_zero]
  have hN_eq : N = (N - 1) + 1 := by omega
  rw [hN_eq, Finset.sum_range_succ', Finset.sum_range_succ']
  have hc0_1 : ‖(g * (Polynomial.X - Polynomial.C a)).coeff 0‖ ^ 2 =
      ‖a‖ ^ 2 * ‖g.coeff 0‖ ^ 2 := by
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
      zero_sub, norm_neg, norm_mul, mul_pow]
    ring
  have hc0_2 : ‖(g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1)).coeff 0‖ ^ 2 =
      ‖g.coeff 0‖ ^ 2 := by
    have hmul : g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1) =
        Polynomial.C (starRingEnd ℂ a) * (g * Polynomial.X) - g := by ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_zero,
      mul_zero, zero_sub, norm_neg]
  rw [hc0_1, hc0_2]
  have hterm1 : ∀ k : ℕ,
      ‖(g * (Polynomial.X - Polynomial.C a)).coeff (k + 1)‖ ^ 2 =
        ‖g.coeff k‖ ^ 2 + ‖a‖ ^ 2 * ‖g.coeff (k + 1)‖ ^ 2 -
          2 * (g.coeff k * starRingEnd ℂ a * starRingEnd ℂ (g.coeff (k + 1))).re := by
    intro k
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      norm_sq_sub_complex, norm_mul, mul_pow, map_mul]
    have hre : g.coeff k * (starRingEnd ℂ (g.coeff (k + 1)) * starRingEnd ℂ a) =
        g.coeff k * starRingEnd ℂ a * starRingEnd ℂ (g.coeff (k + 1)) := by ring
    rw [hre]
    ring
  have hterm2 : ∀ k : ℕ,
      ‖(g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1)).coeff (k + 1)‖ ^ 2 =
        ‖a‖ ^ 2 * ‖g.coeff k‖ ^ 2 + ‖g.coeff (k + 1)‖ ^ 2 -
          2 * (g.coeff k * starRingEnd ℂ a * starRingEnd ℂ (g.coeff (k + 1))).re := by
    intro k
    have hmul : g * (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1) =
        Polynomial.C (starRingEnd ℂ a) * (g * Polynomial.X) - g := by ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      norm_sq_sub_complex, norm_mul, Complex.norm_conj, mul_pow]
    have hre : starRingEnd ℂ a * g.coeff k * starRingEnd ℂ (g.coeff (k + 1)) =
        g.coeff k * starRingEnd ℂ a * starRingEnd ℂ (g.coeff (k + 1)) := by ring
    rw [hre]
  simp_rw [hterm1, hterm2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  have hshift :
      ∑ k ∈ Finset.range (N - 1), ‖g.coeff (k + 1)‖ ^ 2 + ‖g.coeff 0‖ ^ 2 =
        ∑ k ∈ Finset.range (N - 1), ‖g.coeff k‖ ^ 2 := by
    rw [← Finset.sum_range_succ' (fun k => ‖g.coeff k‖ ^ 2) (N - 1),
      Finset.sum_range_succ (fun k => ‖g.coeff k‖ ^ 2) (N - 1), hg_zero (N - 1) le_rfl]
    simp
  have hshift' :
      ‖a‖ ^ 2 * ∑ k ∈ Finset.range (N - 1), ‖g.coeff (k + 1)‖ ^ 2 + ‖a‖ ^ 2 * ‖g.coeff 0‖ ^ 2 =
        ‖a‖ ^ 2 * ∑ k ∈ Finset.range (N - 1), ‖g.coeff k‖ ^ 2 := by
    rw [← mul_add, hshift]
  linarith

private noncomputable def reflFactor (a : ℂ) : Polynomial ℂ :=
  if 1 < ‖a‖ then Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1
  else Polynomial.X - Polynomial.C a

private lemma norm_leadingCoeff_reflFactor (a : ℂ) :
    ‖(reflFactor a).leadingCoeff‖ = max (1 : ℝ) ‖a‖ := by
  unfold reflFactor
  split_ifs with h
  · have ha_ne : starRingEnd ℂ a ≠ 0 := by
      intro h0
      have : ‖a‖ = 0 := by
        rw [← Complex.norm_conj, h0, norm_zero]
      linarith
    have hdeg : (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1).natDegree = 1 := by
      have h1 : (Polynomial.C (starRingEnd ℂ a) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ ha_ne
      have h2 : (1 : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_one
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
    have hlc : (Polynomial.C (starRingEnd ℂ a) * Polynomial.X - 1).leadingCoeff =
        starRingEnd ℂ a := by
      rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, if_pos rfl, mul_one, Polynomial.coeff_one, if_neg (by norm_num),
        sub_zero]
    rw [hlc, Complex.norm_conj, max_eq_right h.le]
  · have hlc : (Polynomial.X - Polynomial.C a).leadingCoeff = 1 :=
      (Polynomial.monic_X_sub_C a).leadingCoeff
    rw [hlc, norm_one, max_eq_left (not_lt.mp h)]

private lemma polyNormSq_refl_eq (s : Multiset ℂ) :
    ∀ h : Polynomial ℂ,
      polyNormSq (h * (s.map (fun a => Polynomial.X - Polynomial.C a)).prod) =
        polyNormSq (h * (s.map reflFactor).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro h
    simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have hstep1 :
        polyNormSq (h * ((Polynomial.X - Polynomial.C a) *
          (s.map (fun b => Polynomial.X - Polynomial.C b)).prod)) =
        polyNormSq ((h * reflFactor a) *
          (s.map (fun b => Polynomial.X - Polynomial.C b)).prod) := by
      have h1 :
          h * ((Polynomial.X - Polynomial.C a) *
            (s.map (fun b => Polynomial.X - Polynomial.C b)).prod) =
          (h * (s.map (fun b => Polynomial.X - Polynomial.C b)).prod) *
            (Polynomial.X - Polynomial.C a) := by ring
      have h2 :
          (h * reflFactor a) * (s.map (fun b => Polynomial.X - Polynomial.C b)).prod =
          (h * (s.map (fun b => Polynomial.X - Polynomial.C b)).prod) * reflFactor a := by ring
      rw [h1, h2]
      unfold reflFactor
      split_ifs
      · exact polyNormSq_mul_X_sub_C_eq _ a
      · rfl
    rw [hstep1, ih (h * reflFactor a)]
    congr 1
    ring

private noncomputable def polyMahler (f : Polynomial ℂ) : ℝ :=
  ‖f.leadingCoeff‖ * (f.roots.map (fun z => max (1 : ℝ) ‖z‖)).prod

private lemma polyMahler_nonneg (f : Polynomial ℂ) : 0 ≤ polyMahler f := by
  unfold polyMahler
  apply mul_nonneg (norm_nonneg _)
  apply Multiset.prod_nonneg
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
  exact le_trans zero_le_one (le_max_left _ _)

private lemma polyMahler_mul {f g : Polynomial ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyMahler (f * g) = polyMahler f * polyMahler g := by
  unfold polyMahler
  rw [Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul (mul_ne_zero hf hg),
    Multiset.map_add, Multiset.prod_add]
  ring

private lemma list_prod_poly_ne_zero {L : List (Polynomial ℂ)} (hL : ∀ f ∈ L, f ≠ 0) :
    L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons f tl ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL f (by simp)) (ih fun g hg => hL g (by simp [hg]))

private lemma polyMahler_list_prod {L : List (Polynomial ℂ)} (hL : ∀ f ∈ L, f ≠ 0) :
    polyMahler L.prod = (L.map polyMahler).prod := by
  induction L with
  | nil =>
    simp [polyMahler]
  | cons f tl ih =>
    have hf : f ≠ 0 := hL f (by simp)
    have htl : ∀ g ∈ tl, g ≠ 0 := fun g hg => hL g (by simp [hg])
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      polyMahler_mul hf (list_prod_poly_ne_zero htl), ih htl]

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.map_cons, Multiset.prod_cons, ih]

private lemma norm_leadingCoeff_sq_le_polyNormSq (f : Polynomial ℂ) :
    ‖f.leadingCoeff‖ ^ 2 ≤ polyNormSq f := by
  by_cases hf : f = 0
  · subst hf
    rw [Polynomial.leadingCoeff_zero, norm_zero, zero_pow (by norm_num)]
    exact polyNormSq_nonneg _
  · unfold polyNormSq
    have hmem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_nonzero hf
    have hle := Finset.single_le_sum (f := fun k => ‖f.coeff k‖ ^ 2)
      (fun k _ => sq_nonneg _) hmem
    rw [Polynomial.leadingCoeff]
    exact hle

private lemma polyMahler_le_sqrt_polyNormSq (f : Polynomial ℂ) :
    polyMahler f ≤ Real.sqrt (polyNormSq f) := by
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hfac := hsplit.eq_prod_roots
  let ftilde : Polynomial ℂ :=
    Polynomial.C f.leadingCoeff * (f.roots.map reflFactor).prod
  have hnorm_eq : polyNormSq f = polyNormSq ftilde := by
    conv_lhs => rw [hfac]
    exact polyNormSq_refl_eq f.roots (Polynomial.C f.leadingCoeff)
  have hlc_eq : ‖ftilde.leadingCoeff‖ = polyMahler f := by
    dsimp [ftilde, polyMahler]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_multiset_prod, norm_mul, norm_multiset_prod_complex]
    congr 1
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    ext a
    simp [norm_leadingCoeff_reflFactor]
  have hsq : polyMahler f ^ 2 ≤ polyNormSq f := by
    rw [← hlc_eq, hnorm_eq]
    exact norm_leadingCoeff_sq_le_polyNormSq ftilde
  calc polyMahler f = Real.sqrt (polyMahler f ^ 2) := (Real.sqrt_sq (polyMahler_nonneg f)).symm
    _ ≤ Real.sqrt (polyNormSq f) := Real.sqrt_le_sqrt hsq

private lemma norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) :
    ∀ k : ℕ,
      ‖(s.map (fun a => Polynomial.X - Polynomial.C a)).prod.coeff k‖ ≤
        (2 : ℝ) ^ s.card * (s.map (fun a => max (1 : ℝ) ‖a‖)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, mul_one]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    intro k
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons, pow_succ']
    set p : Polynomial ℂ := (s.map (fun b => Polynomial.X - Polynomial.C b)).prod
    set M : ℝ := (s.map (fun b => max (1 : ℝ) ‖b‖)).prod
    have hM0 : 0 ≤ M := by
      apply Multiset.prod_nonneg
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨b, _, rfl⟩
      exact le_trans zero_le_one (le_max_left _ _)
    have ha1 : (1 : ℝ) ≤ max (1 : ℝ) ‖a‖ := le_max_left _ _
    have ha2 : ‖a‖ ≤ max (1 : ℝ) ‖a‖ := le_max_right _ _
    have hmul_comm : (Polynomial.X - Polynomial.C a) * p = p * (Polynomial.X - Polynomial.C a) :=
      mul_comm _ _
    rw [hmul_comm]
    cases k with
    | zero =>
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
        zero_sub, norm_neg, norm_mul]
      have h0 := ih 0
      have hle1 : ‖p.coeff 0‖ * ‖a‖ ≤ ((2 : ℝ) ^ s.card * M) * max (1 : ℝ) ‖a‖ :=
        mul_le_mul h0 ha2 (norm_nonneg _) (by positivity)
      have hle2 : ((2 : ℝ) ^ s.card * M) * max (1 : ℝ) ‖a‖ ≤
          2 * (2 : ℝ) ^ s.card * (max (1 : ℝ) ‖a‖ * M) := by
        have hnn : 0 ≤ (2 : ℝ) ^ s.card * M * max (1 : ℝ) ‖a‖ := by positivity
        linarith
      exact le_trans hle1 hle2
    | succ j =>
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      have htri := norm_sub_le (p.coeff j) (p.coeff (j + 1) * a)
      rw [norm_mul] at htri
      have hj := ih j
      have hj1 := ih (j + 1)
      have h1 : ‖p.coeff j‖ ≤ (2 : ℝ) ^ s.card * (max (1 : ℝ) ‖a‖ * M) := by
        calc ‖p.coeff j‖ ≤ (2 : ℝ) ^ s.card * M := hj
          _ = (2 : ℝ) ^ s.card * (1 * M) := by ring
          _ ≤ (2 : ℝ) ^ s.card * (max (1 : ℝ) ‖a‖ * M) := by
              gcongr
      have h2 : ‖p.coeff (j + 1)‖ * ‖a‖ ≤ (2 : ℝ) ^ s.card * (max (1 : ℝ) ‖a‖ * M) := by
        calc ‖p.coeff (j + 1)‖ * ‖a‖
            ≤ ((2 : ℝ) ^ s.card * M) * max (1 : ℝ) ‖a‖ :=
              mul_le_mul hj1 ha2 (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ s.card * (max (1 : ℝ) ‖a‖ * M) := by ring
      linarith

private lemma norm_coeff_le_two_pow_mul_polyMahler (f : Polynomial ℂ) (k : ℕ) :
    ‖f.coeff k‖ ≤ (2 : ℝ) ^ f.natDegree * polyMahler f := by
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hfac := hsplit.eq_prod_roots
  have hdeg := hsplit.natDegree_eq_card_roots
  conv_lhs => rw [hfac]
  rw [Polynomial.coeff_C_mul, norm_mul, hdeg]
  unfold polyMahler
  have hstep := norm_coeff_prod_X_sub_C_le f.roots k
  calc ‖f.leadingCoeff‖ * ‖(f.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.coeff k‖
      ≤ ‖f.leadingCoeff‖ * ((2 : ℝ) ^ f.roots.card * (f.roots.map (fun a => max (1 : ℝ) ‖a‖)).prod) :=
        mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
    _ = (2 : ℝ) ^ f.roots.card * (‖f.leadingCoeff‖ * (f.roots.map (fun a => max (1 : ℝ) ‖a‖)).prod) := by
        ring

private noncomputable def kronecker (B : ℕ) : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom ℂ))
    ![Polynomial.X, Polynomial.X ^ B]

private lemma kronecker_eq_sum (B : ℕ) (Q : MvPolynomial (Fin 2) ℤ) :
    kronecker B Q =
      ∑ m ∈ Q.support, Polynomial.monomial (m 0 + m 1 * B) ((Q.coeff m : ℤ) : ℂ) := by
  unfold kronecker
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Int.coe_castRingHom,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← pow_mul, ← pow_add]
  rw [mul_comm B (m 1), Polynomial.C_mul_X_pow_eq_monomial]

private lemma kronecker_coeff_eq {B D : ℕ} (hDB : D < B) {Q : MvPolynomial (Fin 2) ℤ}
    (hQdeg : Q.totalDegree ≤ D) (m : Fin 2 →₀ ℕ) (hm : m ∈ Q.support) :
    (kronecker B Q).coeff (m 0 + m 1 * B) = ((Q.coeff m : ℤ) : ℂ) := by
  rw [kronecker_eq_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n hn hnm
    rw [Polynomial.coeff_monomial, if_neg]
    intro heq
    apply hnm
    have hm_deg : m 0 + m 1 ≤ D := by
      have := MvPolynomial.le_totalDegree hm
      rw [finsupp_fin2_sum] at this
      exact le_trans this hQdeg
    have hn_deg : n 0 + n 1 ≤ D := by
      have := MvPolynomial.le_totalDegree hn
      rw [finsupp_fin2_sum] at this
      exact le_trans this hQdeg
    have hm0 : m 0 < B := by omega
    have hn0 : n 0 < B := by omega
    have h0 : n 0 = m 0 := by
      have hmod := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt hm0] at hmod
      exact hmod
    have h1 : n 1 = m 1 := by
      have hdiv := congrArg (· / B) heq
      have hBpos : 0 < B := by omega
      rw [Nat.add_mul_div_right _ _ hBpos, Nat.add_mul_div_right _ _ hBpos,
        Nat.div_eq_of_lt hn0, Nat.div_eq_of_lt hm0, zero_add, zero_add] at hdiv
      exact hdiv
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro hnot
    exact False.elim (hnot hm)

private lemma kronecker_ne_zero {B D : ℕ} (hDB : D < B) {Q : MvPolynomial (Fin 2) ℤ}
    (hQ : Q ≠ 0) (hQdeg : Q.totalDegree ≤ D) :
    kronecker B Q ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ
  intro h0
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff (m 0 + m 1 * B)) h0
  rw [kronecker_coeff_eq hDB hQdeg m hm, Polynomial.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hm (Int.cast_eq_zero.mp hc)

private lemma kronecker_natDegree_le (B : ℕ) (hB : 1 ≤ B) (Q : MvPolynomial (Fin 2) ℤ) :
    (kronecker B Q).natDegree ≤ Q.totalDegree * B := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [kronecker_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Polynomial.coeff_monomial, if_neg]
  have hle := MvPolynomial.le_totalDegree hm
  rw [finsupp_fin2_sum] at hle
  have hbound : m 0 + m 1 * B ≤ (m 0 + m 1) * B := by
    have h1 : m 0 ≤ m 0 * B := Nat.le_mul_of_pos_right (m 0) (by omega)
    rw [add_mul]
    omega
  have hbound2 : (m 0 + m 1) * B ≤ Q.totalDegree * B := Nat.mul_le_mul_right B hle
  omega

private lemma support_card_le (P : MvPolynomial (Fin 2) ℤ) {D : ℕ} (hD : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ 2 := by
  let S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).image
      (fun p => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2)
  have hsub : P.support ⊆ S := by
    intro m hm
    have hdeg : m 0 + m 1 ≤ D := by
      have hle := MvPolynomial.le_totalDegree hm
      rw [finsupp_fin2_sum] at hle
      exact le_trans hle hD
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · ext i
      fin_cases i <;> simp
  calc P.support.card ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := Finset.card_image_le
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring

private lemma polyNormSq_kronecker_le {B D : ℕ} (hDB : D < B) {P : MvPolynomial (Fin 2) ℤ}
    (hPdeg : P.totalDegree ≤ D) :
    polyNormSq (kronecker B P) ≤ ((D + 1 : ℝ) ^ 2) * (maxCoeff P : ℝ) ^ 2 := by
  let emb : (Fin 2 →₀ ℕ) → ℕ := fun m => m 0 + m 1 * B
  have hsupp_sub : (kronecker B P).support ⊆ P.support.image emb := by
    intro k hk
    have hc : (kronecker B P).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    rw [kronecker_eq_sum, Polynomial.finsetSum_coeff] at hc
    by_contra hnot
    apply hc
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    intro heq
    apply hnot
    exact Finset.mem_image.mpr ⟨m, hm, heq⟩
  have hterm : ∀ k ∈ (kronecker B P).support, ‖(kronecker B P).coeff k‖ ^ 2 ≤ (maxCoeff P : ℝ) ^ 2 := by
    intro k hk
    rcases Finset.mem_image.mp (hsupp_sub hk) with ⟨m, hm, rfl⟩
    rw [kronecker_coeff_eq hDB hPdeg m hm]
    have hnorm : ‖((P.coeff m : ℤ) : ℂ)‖ = ((P.coeff m).natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnorm]
    have hle : ((P.coeff m).natAbs : ℝ) ≤ (maxCoeff P : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun s => (P.coeff s).natAbs) hm
    nlinarith
  calc polyNormSq (kronecker B P)
      ≤ ∑ _k ∈ (kronecker B P).support, (maxCoeff P : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((kronecker B P).support.card : ℝ) * (maxCoeff P : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.support.image emb).card : ℝ) * (maxCoeff P : ℝ) ^ 2 := by
        gcongr
    _ ≤ (P.support.card : ℝ) * (maxCoeff P : ℝ) ^ 2 := by
        gcongr
        exact_mod_cast Finset.card_image_le
    _ ≤ ((D + 1 : ℝ) ^ 2) * (maxCoeff P : ℝ) ^ 2 := by
        gcongr
        exact_mod_cast support_card_le P hPdeg

private lemma maxCoeff_le_two_pow_mul_polyMahler {B D : ℕ} (hDB : D < B) (hB : 1 ≤ B)
    {Q : MvPolynomial (Fin 2) ℤ} (hQdeg : Q.totalDegree ≤ D) :
    (maxCoeff Q : ℝ) ≤ (2 : ℝ) ^ (Q.totalDegree * B) * polyMahler (kronecker B Q) := by
  by_cases hne : Q.support.Nonempty
  · obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup Q.support hne (fun s => (Q.coeff s).natAbs)
    have hmc : maxCoeff Q = (Q.coeff m).natAbs := by
      simpa [maxCoeff, Finset.sup'_eq_sup] using hm_eq
    rw [hmc]
    have hnorm : ((Q.coeff m).natAbs : ℝ) = ‖(kronecker B Q).coeff (m 0 + m 1 * B)‖ := by
      rw [kronecker_coeff_eq hDB hQdeg m hm_mem, Complex.norm_intCast,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnorm]
    have h1 := norm_coeff_le_two_pow_mul_polyMahler (kronecker B Q) (m 0 + m 1 * B)
    have h2 : (2 : ℝ) ^ (kronecker B Q).natDegree ≤ (2 : ℝ) ^ (Q.totalDegree * B) :=
      pow_le_pow_right₀ (by norm_num) (kronecker_natDegree_le B hB Q)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (polyMahler_nonneg _))
  · have h0 : Q.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmc : maxCoeff Q = 0 := by simp [maxCoeff, h0]
    rw [hmc]
    simp only [Nat.cast_zero]
    exact mul_nonneg (by positivity) (polyMahler_nonneg _)

private lemma list_prod_le_prod_aux {L : List (MvPolynomial (Fin 2) ℤ)}
    {f g : MvPolynomial (Fin 2) ℤ → ℝ}
    (hf0 : ∀ Q ∈ L, 0 ≤ f Q) (hfg : ∀ Q ∈ L, f Q ≤ g Q) :
    (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    have htl0 : 0 ≤ (tl.map f).prod := List.prod_nonneg (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨R, hR, rfl⟩
      exact hf0 R (by simp [hR]))
    exact mul_le_mul (hfg Q (by simp))
      (ih (fun R hR => hf0 R (by simp [hR])) (fun R hR => hfg R (by simp [hR])))
      htl0 (le_trans (hf0 Q (by simp)) (hfg Q (by simp)))

private lemma list_prod_pow_mul (B : ℕ) (L : List (MvPolynomial (Fin 2) ℤ)) :
    (L.map (fun Q => (2 : ℝ) ^ (Q.totalDegree * B) * polyMahler (kronecker B Q))).prod =
      (2 : ℝ) ^ ((L.map MvPolynomial.totalDegree).sum * B) *
        (L.map (fun Q => polyMahler (kronecker B Q))).prod := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      List.map_cons, List.prod_cons, add_mul, pow_add]
    ring

private lemma list_map_natCast_prod (L : List (MvPolynomial (Fin 2) ℤ)) :
    ((L.map maxCoeff).prod : ℝ) = (L.map (fun Q => (maxCoeff Q : ℝ))).prod := by
  induction L with
  | nil => simp
  | cons Q tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Nat.cast_mul, ih]

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1.H1 := by
  open OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H1 in
  intro D L hL_ne hL_deg
  set B : ℕ := D + 1
  have hDB : D < B := Nat.lt_succ_self D
  have hB1 : 1 ≤ B := Nat.succ_pos D
  have hQ_deg_le : ∀ Q ∈ L, Q.totalDegree ≤ D := by
    intro Q hQ
    have hmem : Q.totalDegree ∈ L.map MvPolynomial.totalDegree :=
      List.mem_map.mpr ⟨Q, hQ, rfl⟩
    exact le_trans (List.le_sum_of_mem hmem) hL_deg
  change ((L.map maxCoeff).prod : ℝ) ≤
    (2 : ℝ) ^ (D * (D + 1)) * ((D + 1 : ℝ) ^ 2) * (maxCoeff L.prod : ℝ)
  rw [list_map_natCast_prod]
  have hstep1 :
      (L.map (fun Q => (maxCoeff Q : ℝ))).prod ≤
        (L.map (fun Q => (2 : ℝ) ^ (Q.totalDegree * B) * polyMahler (kronecker B Q))).prod :=
    list_prod_le_prod_aux
      (fun Q _ => Nat.cast_nonneg _)
      (fun Q hQ => maxCoeff_le_two_pow_mul_polyMahler hDB hB1 (hQ_deg_le Q hQ))
  rw [list_prod_pow_mul] at hstep1
  have hkron_ne : ∀ f ∈ L.map (kronecker B), f ≠ 0 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨Q, hQ, rfl⟩
    exact kronecker_ne_zero hDB (hL_ne Q hQ) (hQ_deg_le Q hQ)
  have hmahler_prod :
      (L.map (fun Q => polyMahler (kronecker B Q))).prod = polyMahler (kronecker B L.prod) := by
    have hmap : L.map (fun Q => polyMahler (kronecker B Q)) =
        (L.map (kronecker B)).map polyMahler := by
      rw [List.map_map]
      rfl
    rw [hmap, ← polyMahler_list_prod hkron_ne, map_list_prod]
  rw [hmahler_prod] at hstep1
  have hL_prod_deg : L.prod.totalDegree ≤ D := by
    have hmul_le : ∀ M : List (MvPolynomial (Fin 2) ℤ),
        M.prod.totalDegree ≤ (M.map MvPolynomial.totalDegree).sum := by
      intro M
      induction M with
      | nil => simp
      | cons Q tl ih =>
        rw [List.prod_cons, List.map_cons, List.sum_cons]
        exact le_trans (MvPolynomial.totalDegree_mul Q tl.prod) (Nat.add_le_add_left ih _)
    exact le_trans (hmul_le L) hL_deg
  have hmahler_le : polyMahler (kronecker B L.prod) ≤ (D + 1 : ℝ) * (maxCoeff L.prod : ℝ) := by
    have hlandau := polyMahler_le_sqrt_polyNormSq (kronecker B L.prod)
    have hns := polyNormSq_kronecker_le hDB hL_prod_deg
    have hsq : Real.sqrt (((D + 1 : ℝ) ^ 2) * (maxCoeff L.prod : ℝ) ^ 2) =
        (D + 1 : ℝ) * (maxCoeff L.prod : ℝ) := by
      rw [← mul_pow, Real.sqrt_sq (by positivity)]
    exact le_trans hlandau (hsq ▸ Real.sqrt_le_sqrt hns)
  have hmahler_le2 : polyMahler (kronecker B L.prod) ≤ ((D + 1 : ℝ) ^ 2) * (maxCoeff L.prod : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D]
    have hsq : (D + 1 : ℝ) ≤ (D + 1 : ℝ) ^ 2 := by nlinarith
    exact le_trans hmahler_le (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hpow_le : (2 : ℝ) ^ ((L.map MvPolynomial.totalDegree).sum * B) ≤ (2 : ℝ) ^ (D * (D + 1)) := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.mul_le_mul_right B hL_deg
  calc (L.map (fun Q => (maxCoeff Q : ℝ))).prod
      ≤ (2 : ℝ) ^ ((L.map MvPolynomial.totalDegree).sum * B) * polyMahler (kronecker B L.prod) := hstep1
    _ ≤ (2 : ℝ) ^ (D * (D + 1)) * (((D + 1 : ℝ) ^ 2) * (maxCoeff L.prod : ℝ)) :=
        mul_le_mul hpow_le hmahler_le2 (polyMahler_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (D * (D + 1)) * ((D + 1 : ℝ) ^ 2) * (maxCoeff L.prod : ℝ) := by ring
