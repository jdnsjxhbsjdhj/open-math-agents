import OMAStatements.S_mo_136292

/-!
Source: https://mathoverflow.net/questions/136292
Credit: @Student, @Kay0k1

Proof of the curvilinear dimension/codimension formulas, freeness of the
jet reparametrization action, and Iarrobino's Grassmannian dimension bound.

Scope caveat: Formalizes the curvilinear jet-quotient freeness, exact
dimension/codimension counts of the curvilinear Gorenstein locus, and
Iarrobino's Grassmannian dimension inequality. Does not construct the full
Hilbert scheme Hilb^k(P^n) or determine the exact maximum dimension of all
smoothable punctual components for arbitrary (n, k).
-/

open OMA.S_mo_136292

private lemma pow_coeff_congr {K : Type*} [CommRing K] (f g : Polynomial K)
    (hf0 : f.coeff 0 = 0) (hg0 : g.coeff 0 = 0) :
    ∀ (m : ℕ), 2 ≤ m → ∀ (d : ℕ),
      (∀ j < d, f.coeff j = g.coeff j) →
      (f ^ m).coeff d = (g ^ m).coeff d := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro d hfg
    cases m with
    | zero => omega
    | succ m' =>
      rw [pow_succ f (m' + 1), pow_succ g (m' + 1), Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h2 : ij.2 = 0
      · simp [h2, hf0, hg0]
      · by_cases h1 : ij.1 = 0
        · have hfpow0 : (f ^ (m' + 1)).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
              ← Polynomial.coeff_zero_eq_eval_zero, hf0, zero_pow (Nat.succ_ne_zero m')]
          have hgpow0 : (g ^ (m' + 1)).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
              ← Polynomial.coeff_zero_eq_eval_zero, hg0, zero_pow (Nat.succ_ne_zero m')]
          simp [h1, hfpow0, hgpow0]
        · have h1_lt : ij.1 < d := by omega
          have h2_eq : f.coeff ij.2 = g.coeff ij.2 := hfg ij.2 (by omega)
          have hpow_eq : (f ^ (m' + 1)).coeff ij.1 = (g ^ (m' + 1)).coeff ij.1 := by
            cases m' with
            | zero =>
              simp only [zero_add, pow_one]
              exact hfg ij.1 h1_lt
            | succ m'' =>
              exact ih (by omega) ij.1 (fun j hj => hfg j (by omega))
          rw [hpow_eq, h2_eq]

private lemma comp_coeff_eq_linear_add_higher {K : Type*} [CommRing K]
    (p f : Polynomial K) (hp0 : p.coeff 0 = 0) :
    ∀ d : ℕ,
      (p.comp f).coeff d =
        p.coeff 1 * f.coeff d +
        ∑ m ∈ (Finset.range (p.natDegree + 1)).filter (2 ≤ ·),
          p.coeff m * (f ^ m).coeff d := by
  intro d
  have hcomp : p.comp f =
      ∑ m ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff m) * f ^ m := by
    rw [Polynomial.comp_eq_aeval, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def]
    rfl
  rw [hcomp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  by_cases hd0 : p.natDegree = 0
  · simp only [hd0, zero_add, Finset.range_one, Finset.sum_singleton, hp0, zero_mul]
    have hp1 : p.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hp1, Finset.filter_singleton]
  · have hmem0 : (0 : ℕ) ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (by omega)
    have hmem1 : (1 : ℕ) ∈ (Finset.range (p.natDegree + 1)).erase 0 := by
      simp [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ hmem0, hp0, zero_mul, zero_add,
      ← Finset.add_sum_erase _ _ hmem1, pow_one]
    congr 2
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
    omega

private lemma jet_reparam_free {K : Type*} [CommRing K] [IsDomain K]
    (k : ℕ) (p f g : Polynomial K)
    (hp0 : p.coeff 0 = 0) (hp1 : IsUnit (p.coeff 1))
    (hf0 : f.coeff 0 = 0) (hg0 : g.coeff 0 = 0)
    (hcomp : ∀ d < k, (p.comp f).coeff d = (p.comp g).coeff d) :
    ∀ d < k, f.coeff d = g.coeff d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hdk
    cases d with
    | zero => rw [hf0, hg0]
    | succ d =>
      have heq := hcomp (d + 1) hdk
      rw [comp_coeff_eq_linear_add_higher p f hp0 (d + 1),
        comp_coeff_eq_linear_add_higher p g hp0 (d + 1)] at heq
      have hhigher :
          ∑ m ∈ (Finset.range (p.natDegree + 1)).filter (2 ≤ ·),
            p.coeff m * (f ^ m).coeff (d + 1) =
          ∑ m ∈ (Finset.range (p.natDegree + 1)).filter (2 ≤ ·),
            p.coeff m * (g ^ m).coeff (d + 1) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
        rw [pow_coeff_congr f g hf0 hg0 m hm2 (d + 1) (fun j hj => ih j hj (by omega))]
      rw [hhigher, add_right_cancel_iff] at heq
      exact hp1.mul_left_cancel heq

private lemma choose2_formula (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have heven : 2 ∣ (n + 1) * n := Nat.even_mul_pred_self (n + 1) |>.two_dvd
  rw [Nat.mul_div_cancel' heven, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_136292.main := by
  intro n k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Curvilinear dimension + (k - 1) = dimR n k
    intro hn hk
    unfold dimCurv dimCurv0 dimR
    zify [hn, hk]
    ring
  · -- Not codimension one on surfaces for k >= 3
    intro hk
    unfold dimCurv dimCurv0 dimR
    omega
  · -- Freeness of curvilinear reparametrization action
    intro K _ _ p f g hp0 hp1 hf0 hg0 hcomp
    exact jet_reparam_free k p f g hp0 hp1 hf0 hg0 hcomp
  · -- Iarrobino Grassmannian bound for all n >= 6
    intro hn
    dsimp only
    unfold dimR dimIarrobino
    set N := (n + 1).choose 2 with hN_def
    have h2N : 2 * N = n * (n + 1) := choose2_formula n
    have hN_ge : 21 ≤ N := by nlinarith
    have hprod_ge : 4 * ((N / 2) * (N - N / 2)) ≥ N * N - 1 := by
      have : 2 * (N / 2) = N ∨ 2 * (N / 2) + 1 = N := by omega
      rcases this with h | h
      · have hsub : N - N / 2 = N / 2 := by omega
        rw [hsub, show 4 * ((N / 2) * (N / 2)) = (2 * (N / 2)) * (2 * (N / 2)) by ring, h]
        exact Nat.sub_le (N * N) 1
      · have hsub : N - N / 2 = N / 2 + 1 := by omega
        rw [hsub]
        have hsq : 4 * ((N / 2) * (N / 2 + 1)) + 1 = N * N := by
          calc 4 * ((N / 2) * (N / 2 + 1)) + 1
              = (2 * (N / 2) + 1) * (2 * (N / 2) + 1) := by ring
            _ = N * N := by rw [h]
        omega
    have hpoly : 4 * (n * (n + 1 + N / 2)) < N * N - 1 := by
      have h1 : 2 * (N / 2) ≤ N := by omega
      have h2 : 4 * (n * (n + 1 + N / 2)) ≤ 4 * n * (n + 1) + 2 * n * N := by nlinarith
      -- Multiply by 4 to eliminate division
      have h3 : 4 * (4 * n * (n + 1) + 2 * n * N) < 4 * (N * N - 1) := by
        have hNN : 4 * (N * N) = (n * (n + 1)) * (n * (n + 1)) := by nlinarith
        have h1z : (6 : ℤ) ≤ n := by exact_mod_cast hn
        have hpoly_z : 4 * (4 * (n : ℤ) * ((n : ℤ) + 1) + (n : ℤ) * ((n : ℤ) * ((n : ℤ) + 1))) <
            ((n : ℤ) * ((n : ℤ) + 1)) * ((n : ℤ) * ((n : ℤ) + 1)) - 4 := by
          have ht : 0 ≤ (n : ℤ) - 6 := by linarith
          have hfac : ((n : ℤ) * ((n : ℤ) + 1)) * ((n : ℤ) * ((n : ℤ) + 1)) - 4 -
              4 * (4 * (n : ℤ) * ((n : ℤ) + 1) + (n : ℤ) * ((n : ℤ) * ((n : ℤ) + 1))) =
              ((n : ℤ) - 6) ^ 4 + 22 * ((n : ℤ) - 6) ^ 3 + 161 * ((n : ℤ) - 6) ^ 2 +
              404 * ((n : ℤ) - 6) + 80 := by
            ring
          have hpos : 0 < ((n : ℤ) - 6) ^ 4 + 22 * ((n : ℤ) - 6) ^ 3 +
              161 * ((n : ℤ) - 6) ^ 2 + 404 * ((n : ℤ) - 6) + 80 := by
            positivity
          linarith
        zify [show 1 ≤ N * N by nlinarith]
        have h2Nz : (2 * (N : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h2N
        have hNNz : 4 * ((N : ℤ) * (N : ℤ)) =
            ((n : ℤ) * ((n : ℤ) + 1)) * ((n : ℤ) * ((n : ℤ) + 1)) := by exact_mod_cast hNN
        nlinarith
      omega
    rw [mul_comm (n + 1 + N / 2) n]
    omega
  · -- Explicit small case n = 6, k = 17: 102 < 110
    unfold dimR dimIarrobino
    decide
