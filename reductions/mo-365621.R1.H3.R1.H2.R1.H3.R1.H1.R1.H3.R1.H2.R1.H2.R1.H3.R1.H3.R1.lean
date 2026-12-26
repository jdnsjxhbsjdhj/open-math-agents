import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Franel-Dedekind-Jordan L^2 diagonalization reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.

We reduce Franel's 1924 L^2 Farey discrepancy conjecture
  sum_{i < Phi(N)} (r_i - (i + 1) / Phi(N))^2 <= C * N^(-1 + eps)
to three hypotheses via exact sawtooth L^2 diagonalization:
  H1: Exact identity equating the discrete Farey L^2 discrepancy sum to
      (1 / Phi(N)) * int_0^1 (A_N(x) - x * Phi(N))^2 dx - 1 / (3 * Phi(N)) (unconditional);
  H2: Exact Franel-Dedekind-Jordan evaluation of the continuous Farey L^2 integral
      int_0^1 (A_N(x) - x * Phi(N))^2 dx =
        1/4 + (1/12) * sum_{1 <= d <= N} (J_2(d) / d^2) * S(N / d)^2 (unconditional),
      where S(X) = sum_{1 <= m <= X} (1 / m) * sum_{c | m} c * mu(c);
  H3: Square-root cancellation for the zeta(s + 1) / zeta(s) summatory function S(X),
      |S(X)| <= C * X^(1/2 + eps) for every eps > 0.

Inside this reduction we prove unconditionally:
  1. Exact Farey cardinality Phi(N) = sum_{1 <= q <= N} phi(q) and the elementary
     divisor-sum identity sum_{1 <= d <= N} Phi(N / d) = N * (N + 1) / 2.
  2. Elementary quadratic lower bound Phi(N) >= N^2 / 8 for all N >= 2.
  3. Exact lattice-point counting formula for Jordan's totient J_2(d), giving 0 <= J_2(d) <= d^2.
  4. Mean-value-theorem harmonic bound sum_{1 <= d <= N} d^(-1 - eps) <= 1 + 1 / eps.
  5. Combination of H1, H2, H3 into Franel's L^2 Farey discrepancy conjecture.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1

open scoped BigOperators

/-- Hypothesis 1: Exact Farey L^2 discrepancy to continuous counting integral identity. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let F : Finset ℚ := (Finset.Icc 1 N).biUnion fun q =>
      ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)
    let L : List ℚ := F.sort (· ≤ ·)
    ∑ i : Fin L.length,
        (((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)) ^ 2 =
      (1 / (L.length : ℝ)) *
        (∫ x in (0 : ℝ)..(1 : ℝ),
          ((∑ r ∈ F, Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x) -
            x * (L.length : ℝ)) ^ 2) -
      1 / (3 * (L.length : ℝ))

/-- Hypothesis 2: Exact Franel-Dedekind-Jordan diagonalization of the Farey counting L^2 integral. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let F : Finset ℚ := (Finset.Icc 1 N).biUnion fun q =>
      ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)
    (∫ x in (0 : ℝ)..(1 : ℝ),
        ((∑ r ∈ F, Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x) -
          x * (F.card : ℝ)) ^ 2) =
      1 / 4 + (1 / 12) *
        ∑ d ∈ Finset.Icc 1 N,
          ((∑ c ∈ d.divisors, (ArithmeticFunction.moebius c : ℝ) * ((d / c : ℕ) : ℝ) ^ 2) /
            (d : ℝ) ^ 2) *
          (∑ m ∈ Finset.Icc 1 (N / d),
            (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)) ^ 2

/-- Hypothesis 3: Square-root cancellation for the zeta(s + 1) / zeta(s) summatory function. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |∑ m ∈ Finset.Icc 1 X,
        (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)| ≤
      C * (X : ℝ) ^ ((1 : ℝ) / 2 + ε)

section Helpers

private def fareyFinset (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)

private def fareyList (N : ℕ) : List ℚ :=
  (fareyFinset N).sort (· ≤ ·)

private def phiSum (N : ℕ) : ℕ :=
  ∑ q ∈ Finset.Icc 1 N, Nat.totient q

private noncomputable def jordan2 (d : ℕ) : ℝ :=
  ∑ c ∈ d.divisors, (ArithmeticFunction.moebius c : ℝ) * ((d / c : ℕ) : ℝ) ^ 2

private noncomputable def harmonicMertens (X : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X,
    (∑ c ∈ m.divisors, (c : ℝ) * (ArithmeticFunction.moebius c : ℝ)) / (m : ℝ)

private lemma card_coprime_Icc_eq_totient {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).card = Nat.totient q := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · decide
  · have heq : (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime q a) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨ha1, haq⟩, hcop⟩
        refine ⟨?_, hcop.symm⟩
        rcases eq_or_lt_of_le haq with rfl | hlt
        · rw [Nat.coprime_self] at hcop
          omega
        · exact hlt
      · rintro ⟨haq, hcop⟩
        refine ⟨⟨?_, le_of_lt haq⟩, hcop.symm⟩
        by_contra ha0
        have ha_eq : a = 0 := by omega
        subst ha_eq
        rw [Nat.coprime_zero_right] at hcop
        omega
    rw [heq]
    rfl

private lemma fareyFinset_card_eq_phiSum (N : ℕ) : (fareyFinset N).card = phiSum N := by
  unfold fareyFinset phiSum
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [Finset.card_image_of_injective]
    · exact card_coprime_Icc_eq_totient hq1
    · intro a b hab
      have hdiv : (a : ℚ) = (b : ℚ) := (div_left_inj' hq0).mp hab
      exact_mod_cast hdiv
  · intro q1 hq1 q2 hq2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_image] at hr1 hr2
    rcases hr1 with ⟨a1, ha1, rfl⟩
    rcases hr2 with ⟨a2, ha2, heq⟩
    have hq1_pos : 0 < q1 := (Finset.mem_Icc.mp hq1).1
    have hq2_pos : 0 < q2 := (Finset.mem_Icc.mp hq2).1
    have hcop1 : Nat.Coprime a1 q1 := (Finset.mem_filter.mp ha1).2
    have hcop2 : Nat.Coprime a2 q2 := (Finset.mem_filter.mp ha2).2
    have hq1_ne : (q1 : ℚ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
    have hq2_ne : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2_pos.ne'
    have hcross_q : (a2 : ℚ) * (q1 : ℚ) = (a1 : ℚ) * (q2 : ℚ) := by
      have h := (div_eq_div_iff hq2_ne hq1_ne).mp heq
      exact h
    have hcross : a2 * q1 = a1 * q2 := by exact_mod_cast hcross_q
    have hdvd1 : q1 ∣ q2 := by
      have h : q1 ∣ a1 * q2 := ⟨a2, by linarith⟩
      exact hcop1.symm.dvd_of_dvd_mul_left h
    have hdvd2 : q2 ∣ q1 := by
      have h : q2 ∣ a2 * q1 := ⟨a1, by linarith⟩
      exact hcop2.symm.dvd_of_dvd_mul_left h
    exact hne (Nat.dvd_antisymm hdvd1 hdvd2)

private lemma two_mul_sum_phiSum_div (N : ℕ) :
    2 * ∑ d ∈ Finset.Icc 1 N, phiSum (N / d) = N * (N + 1) := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N).biUnion fun q =>
    (Finset.Icc 1 q).image fun a => (q, a)
  let T : ℕ → Finset (ℕ × ℕ) := fun d =>
    ((Finset.Icc 1 (N / d)).biUnion fun q' =>
      ((Finset.Icc 1 q').filter fun a' => Nat.Coprime a' q').image fun a' =>
        (d * q', d * a'))
  have hS_card : 2 * S.card = N * (N + 1) := by
    have hcard : S.card = ∑ q ∈ Finset.Icc 1 N, q := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        rw [Nat.card_Icc]
        omega
      · intro q1 _ q2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨a1, _, rfl⟩
        rcases hp2 with ⟨a2, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [hcard]
    clear hcard S T
    induction N with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      nlinarith
  have hT_card : ∀ d ∈ Finset.Icc 1 N, (T d).card = phiSum (N / d) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    unfold phiSum
    dsimp only [T]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q' hq' => ?_
      have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq').1
      rw [Finset.card_image_of_injective]
      · exact card_coprime_Icc_eq_totient hq'1
      · intro a1 a2 h
        have h2 := (Prod.mk.inj h).2
        exact Nat.eq_of_mul_eq_mul_left hd_pos h2
    · intro q1 _ q2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨a1, _, rfl⟩
      rcases hp2 with ⟨a2, _, h⟩
      have h1 := (Prod.mk.inj h).1
      exact hne (Nat.eq_of_mul_eq_mul_left hd_pos h1.symm)
  have hS_eq : S = (Finset.Icc 1 N).biUnion T := by
    ext ⟨q, a⟩
    simp only [S, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      Prod.mk.injEq]
    constructor
    · rintro ⟨q0, ⟨hq1, hqN⟩, a0, ⟨ha1, haq⟩, rfl, rfl⟩
      set d := Nat.gcd a0 q0
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q0 (by omega)
      have hd_dvd_a : d ∣ a0 := Nat.gcd_dvd_left a0 q0
      have hd_dvd_q : d ∣ q0 := Nat.gcd_dvd_right a0 q0
      have hd_le_q : d ≤ q0 := Nat.le_of_dvd (by omega) hd_dvd_q
      refine ⟨d, ⟨hd_pos, le_trans hd_le_q hqN⟩, q0 / d, ⟨?_, ?_⟩, a0 / d, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
      · exact Nat.div_pos hd_le_q hd_pos
      · exact Nat.div_le_div_right hqN
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_a) hd_pos
      · exact Nat.div_le_div_right haq
      · exact Nat.coprime_div_gcd_div_gcd hd_pos
      · exact Nat.mul_div_cancel' hd_dvd_q
      · exact Nat.mul_div_cancel' hd_dvd_a
    · rintro ⟨d, ⟨hd1, hdN⟩, q', ⟨hq'1, hq'N⟩, a', ⟨⟨ha'1, ha'q'⟩, _⟩, rfl, rfl⟩
      refine ⟨d * q', ⟨?_, ?_⟩, d * a', ⟨?_, ?_⟩, rfl, rfl⟩
      · exact Nat.mul_pos hd1 hq'1
      · calc d * q' ≤ d * (N / d) := Nat.mul_le_mul_left d hq'N
          _ ≤ N := Nat.mul_div_le N d
      · exact Nat.mul_pos hd1 ha'1
      · exact Nat.mul_le_mul_left d ha'q'
  have hT_disj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) T := by
    intro d1 hd1 d2 hd2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨q, a⟩ h1 h2
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨q1, _, a1, ⟨_, hcop1⟩, rfl, rfl⟩
    rcases h2 with ⟨q2, _, a2, ⟨_, hcop2⟩, hqeq, haeq⟩
    have hg1 : Nat.gcd (d1 * a1) (d1 * q1) = d1 := by
      rw [Nat.gcd_mul_left, hcop1.gcd_eq_one, mul_one]
    have hg2 : Nat.gcd (d2 * a2) (d2 * q2) = d2 := by
      rw [Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]
    rw [← hqeq, ← haeq] at hg1
    exact hne (hg1.symm.trans hg2)
  have hsum : S.card = ∑ d ∈ Finset.Icc 1 N, phiSum (N / d) := by
    rw [hS_eq, Finset.card_biUnion hT_disj]
    exact Finset.sum_congr rfl hT_card
  rw [← hsum]
  exact hS_card

private lemma phiSum_le_half_sq_add_half (M : ℕ) :
    (phiSum M : ℝ) ≤ (M : ℝ) ^ 2 / 2 + 1 / 2 := by
  rcases Nat.lt_or_ge M 2 with hM | hM
  · interval_cases M
    · unfold phiSum; norm_num
    · unfold phiSum; norm_num
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hphi_nat : phiSum M ≤ 1 + ∑ q ∈ Finset.Icc 2 M, (q - 1) := by
      unfold phiSum
      rw [hsplit, Finset.sum_insert (by simp), Nat.totient_one]
      refine Nat.add_le_add_left ?_ 1
      refine Finset.sum_le_sum fun q hq => ?_
      have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
      have hlt : Nat.totient q < q := Nat.totient_lt q (by omega)
      omega
    have hsum_eq : 2 * ∑ q ∈ Finset.Icc 2 M, (q - 1) = M * (M - 1) := by
      clear hphi_nat hsplit
      induction M, hM using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have hs : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        have hsub1 : n + 1 - 1 = n := by omega
        rw [hsub1]
        have hsub2 : n * (n - 1) + 2 * n = (n + 1) * n := by
          zify [show 1 ≤ n by omega]
          ring
        linarith
    have h1 : (phiSum M : ℝ) ≤ 1 + (∑ q ∈ Finset.Icc 2 M, (q - 1) : ℕ) := by
      exact_mod_cast hphi_nat
    have h2 : 2 * ((∑ q ∈ Finset.Icc 2 M, (q - 1) : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
      have hcast : ((2 * ∑ q ∈ Finset.Icc 2 M, (q - 1) : ℕ) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) := by
        exact_mod_cast hsum_eq
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at hcast
      exact hcast
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith

private lemma sum_inv_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h : Finset.Icc 2 2 = {2} := by decide
    rw [h, Finset.sum_singleton]
    norm_num
  | succ n hn ih =>
    have hs : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ hn_pos.ne' hpos1.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma phiSum_ge_eighth_sq (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 8 ≤ (phiSum N : ℝ) := by
  have htot : 2 * (∑ d ∈ Finset.Icc 1 N, (phiSum (N / d) : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) := by
    have hcast : ((2 * ∑ d ∈ Finset.Icc 1 N, phiSum (N / d) : ℕ) : ℝ) = ((N * (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_sum_phiSum_div N
    push_cast at hcast
    exact hcast
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_split : ∑ d ∈ Finset.Icc 1 N, (phiSum (N / d) : ℝ) =
      (phiSum N : ℝ) + ∑ d ∈ Finset.Icc 2 N, (phiSum (N / d) : ℝ) := by
    rw [hsplit, Finset.sum_insert (by simp), Nat.div_one]
  have htail : ∑ d ∈ Finset.Icc 2 N, (phiSum (N / d) : ℝ) ≤
      (N : ℝ) ^ 2 / 2 * (∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2) + ((N : ℝ) - 1) / 2 := by
    have hterm : ∑ d ∈ Finset.Icc 2 N, (phiSum (N / d) : ℝ) ≤
        ∑ d ∈ Finset.Icc 2 N, ((N : ℝ) ^ 2 / 2 * ((1 : ℝ) / (d : ℝ) ^ 2) + 1 / 2) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : 2 ≤ d := (Finset.mem_Icc.mp hd).1
        exact_mod_cast (by omega : 0 < d)
      have h1 := phiSum_le_half_sq_add_half (N / d)
      have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hsq : ((N / d : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (d : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (N / d), div_nonneg (Nat.cast_nonneg (α := ℝ) N) hd_pos.le]) hdiv_le
      have hrew : ((N : ℝ) / (d : ℝ)) ^ 2 / 2 = (N : ℝ) ^ 2 / 2 * ((1 : ℝ) / (d : ℝ) ^ 2) := by
        ring
      linarith
    refine le_trans hterm ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((N + 1 - 2 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : N + 1 - 2 = N - 1 := by omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcard]
    ring_nf
    exact le_rfl
  have hinv := sum_inv_sq_le N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htail2 : ∑ d ∈ Finset.Icc 2 N, (phiSum (N / d) : ℝ) ≤ 3 / 8 * (N : ℝ) ^ 2 - 1 / 2 := by
    have hmul : (N : ℝ) ^ 2 / 2 * (∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤
        (N : ℝ) ^ 2 / 2 * (3 / 4 - 1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have hsimp : (N : ℝ) ^ 2 / 2 * (3 / 4 - 1 / (N : ℝ)) + ((N : ℝ) - 1) / 2 =
        3 / 8 * (N : ℝ) ^ 2 - 1 / 2 := by
      field_simp [hN_pos.ne']
      ring
    linarith
  linarith

private lemma sum_moebius_divisors_real {n : ℕ} :
    ∑ c ∈ n.divisors, (ArithmeticFunction.moebius c : ℝ) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hr : ((∑ c ∈ n.divisors, ArithmeticFunction.moebius c : ℤ) : ℝ) =
      ((if n = 1 then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast h
  push_cast at hr
  convert hr using 1

private lemma card_filter_dvd_Icc {d c : ℕ} (hc : 1 ≤ c) (hdvd : c ∣ d) :
    ((Finset.Icc 1 d).filter fun x => c ∣ x).card = d / c := by
  have heq : (Finset.Icc 1 d).filter (fun x => c ∣ x) =
      (Finset.Icc 1 (d / c)).image fun k => c * k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxd⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hxd)
    · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hc hk1, ?_⟩, ⟨k, rfl⟩⟩
      calc c * k ≤ c * (d / c) := Nat.mul_le_mul_left c hkd
        _ = d := Nat.mul_div_cancel' hdvd
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
  rw [Nat.card_Icc]
  exact Nat.add_sub_cancel (d / c) 1

private lemma jordan2_le_sq {d : ℕ} (hd : 1 ≤ d) : jordan2 d ≤ (d : ℝ) ^ 2 := by
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 d) ×ˢ (Finset.Icc 1 d)
  let Q : Finset (ℕ × ℕ) := P.filter fun p => Nat.gcd (Nat.gcd p.1 p.2) d = 1
  have hQ_card : (Q.card : ℝ) = jordan2 d := by
    have h1 : (Q.card : ℝ) = ∑ p ∈ P, (if Nat.gcd (Nat.gcd p.1 p.2) d = 1 then (1 : ℝ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ p ∈ P, (if Nat.gcd (Nat.gcd p.1 p.2) d = 1 then (1 : ℝ) else 0) =
        ∑ p ∈ P, ∑ c ∈ (Nat.gcd (Nat.gcd p.1 p.2) d).divisors, (ArithmeticFunction.moebius c : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => sum_moebius_divisors_real.symm
    have h3 : ∑ p ∈ P, ∑ c ∈ (Nat.gcd (Nat.gcd p.1 p.2) d).divisors, (ArithmeticFunction.moebius c : ℝ) =
        ∑ p ∈ P, ∑ c ∈ d.divisors,
          if c ∣ p.1 ∧ c ∣ p.2 then (ArithmeticFunction.moebius c : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext c
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
      have hg0 : Nat.gcd (Nat.gcd p.1 p.2) d ≠ 0 := by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega
      constructor
      · rintro ⟨hcd, _⟩
        rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at hcd
        exact ⟨⟨hcd.2, by omega⟩, hcd.1.1, hcd.1.2⟩
      · rintro ⟨⟨hcd, _⟩, hc1, hc2⟩
        refine ⟨?_, hg0⟩
        rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
        exact ⟨⟨hc1, hc2⟩, hcd⟩
    rw [h1, h2, h3, Finset.sum_comm]
    unfold jordan2
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcd : c ∣ d := (Nat.mem_divisors.mp hc).1
    have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hcd (by omega)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : P.filter (fun p => c ∣ p.1 ∧ c ∣ p.2) =
        ((Finset.Icc 1 d).filter (fun x => c ∣ x)) ×ˢ ((Finset.Icc 1 d).filter (fun x => c ∣ x)) := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hfilt, Finset.card_product, card_filter_dvd_Icc hc1 hcd]
    push_cast
    ring
  have hQ_le : Q.card ≤ P.card := Finset.card_filter_le P _
  have hP_card : P.card = d ^ 2 := by
    simp only [P, Finset.card_product, Nat.card_Icc]
    have hsub : d + 1 - 1 = d := by omega
    rw [hsub, sq]
  rw [← hQ_card]
  exact_mod_cast (hQ_le.trans_eq hP_card)

private lemma rpow_neg_one_sub_le_diff {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    (d : ℝ) ^ (-1 - δ) ≤ (((d - 1 : ℕ) : ℝ) ^ (-δ) - (d : ℝ) ^ (-δ)) / δ := by
  set a : ℝ := ((d - 1 : ℕ) : ℝ)
  set b : ℝ := (d : ℝ)
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < d - 1)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by omega : d - 1 < d)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  let f : ℝ → ℝ := fun t => -t ^ (-δ) / δ
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos ht.1)
    exact ((((continuousAt_id.rpow_const (Or.inl ht_ne)).neg).div_const δ).continuousWithinAt)
  have hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ (-1 - δ)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt (lt_trans ha_pos ht.1)
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-δ)) ((-δ) * t ^ (-δ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have h2 : HasDerivAt f (-((-δ) * t ^ (-δ - 1)) / δ) t := (h1.neg).div_const δ
    have hsimp : -((-δ) * t ^ (-δ - 1)) / δ = t ^ (-1 - δ) := by
      have hexp : -δ - 1 = -1 - δ := by ring
      rw [hexp]
      field_simp [hδ.ne']
    rwa [hsimp] at h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-1 - δ)) hab hf_cont hf_deriv
  have hc_pos : 0 < c := lt_trans ha_pos hc.1
  have hcb : c ≤ b := le_of_lt hc.2
  have hle : b ^ (-1 - δ) ≤ c ^ (-1 - δ) := by
    have hneg : -1 - δ < 0 := by linarith
    have hpos : 0 < 1 + δ := by linarith
    have hrew1 : b ^ (-1 - δ) = (b ^ (1 + δ))⁻¹ := by
      have : -1 - δ = -(1 + δ) := by ring
      rw [this, Real.rpow_neg (le_trans hc_pos.le hcb)]
    have hrew2 : c ^ (-1 - δ) = (c ^ (1 + δ))⁻¹ := by
      have : -1 - δ = -(1 + δ) := by ring
      rw [this, Real.rpow_neg hc_pos.le]
    rw [hrew1, hrew2]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) (Real.rpow_le_rpow hc_pos.le hcb hpos.le)
  rw [hslope, hba, div_one] at hle
  have hdiff : f b - f a = (a ^ (-δ) - b ^ (-δ)) / δ := by
    dsimp only [f]
    ring
  rwa [hdiff] at hle

private lemma sum_rpow_neg_one_sub_le (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-1 - δ) ≤ 1 + 1 / δ := by
  have htail : ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-1 - δ) ≤ (1 - (N : ℝ) ^ (-δ)) / δ := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · have hemp : Finset.Icc 2 1 = ∅ := by decide
      rw [hemp, Finset.sum_empty]
      simp
    · induction N, hN2 using Nat.le_induction with
      | base =>
        have h : Finset.Icc 2 2 = {2} := by decide
        rw [h, Finset.sum_singleton]
        have h2 := rpow_neg_one_sub_le_diff (d := 2) le_rfl hδ
        simpa using h2
      | succ n hn ih =>
        have hs : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        have hstep := rpow_neg_one_sub_le_diff (d := n + 1) (by omega) hδ
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub] at hstep
        calc ((n + 1 : ℕ) : ℝ) ^ (-1 - δ) + ∑ d ∈ Finset.Icc 2 n, (d : ℝ) ^ (-1 - δ)
            ≤ ((n : ℝ) ^ (-δ) - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ + (1 - (n : ℝ) ^ (-δ)) / δ :=
              add_le_add hstep (ih (by omega))
          _ = (1 - ((n + 1 : ℕ) : ℝ) ^ (-δ)) / δ := by ring
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg N) (-δ)
  have hdiv : (1 - (N : ℝ) ^ (-δ)) / δ ≤ 1 / δ := by
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 ε hε
  obtain ⟨C₀, hC₀⟩ := h3 (ε / 2) (by linarith)
  set C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C₀ 0
  set C : ℝ := (2 / 3 : ℝ) * C₁ ^ 2 * (1 + 1 / ε)
  refine ⟨C, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlen_eq : (fareyList N).length = (fareyFinset N).card := Finset.length_sort _
  have hcard_eq : (fareyFinset N).card = phiSum N := fareyFinset_card_eq_phiSum N
  have hphi_ge : (N : ℝ) ^ 2 / 8 ≤ ((fareyList N).length : ℝ) := by
    rw [hlen_eq, hcard_eq]
    exact phiSum_ge_eighth_sq N hN
  have hlen_pos : (0 : ℝ) < ((fareyList N).length : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) ^ 2 / 8 := by positivity
    linarith
  have hh1 :
      ∑ i : Fin (fareyList N).length,
          ((((fareyList N)[i] : ℚ) : ℝ) -
            ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2 =
        (1 / ((fareyList N).length : ℝ)) *
          (∫ x in (0 : ℝ)..(1 : ℝ),
            ((∑ r ∈ fareyFinset N, Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x) -
              x * ((fareyList N).length : ℝ)) ^ 2) -
        1 / (3 * ((fareyList N).length : ℝ)) := h1 N hN
  have hh2 :
      (∫ x in (0 : ℝ)..(1 : ℝ),
          ((∑ r ∈ fareyFinset N, Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x) -
            x * ((fareyFinset N).card : ℝ)) ^ 2) =
        1 / 4 + (1 / 12) *
          ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2 :=
    h2 N hN
  have hcomb :
      ∑ i : Fin (fareyList N).length,
          ((((fareyList N)[i] : ℚ) : ℝ) -
            ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2 ≤
        (1 / (12 * ((fareyList N).length : ℝ))) *
          ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2 := by
    rw [hh1, hlen_eq, hh2]
    have hpos : (0 : ℝ) < ((fareyFinset N).card : ℝ) := by rwa [← hlen_eq]
    have hdiff :
        (1 / ((fareyFinset N).card : ℝ)) *
            (1 / 4 + (1 / 12) *
              ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2) -
          1 / (3 * ((fareyFinset N).card : ℝ)) =
        (1 / (12 * ((fareyFinset N).card : ℝ))) *
          ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2 -
          1 / (12 * ((fareyFinset N).card : ℝ)) := by
      field_simp [hpos.ne']
      ring
    rw [hdiff]
    have hsub_pos : 0 < 1 / (12 * ((fareyFinset N).card : ℝ)) := by positivity
    linarith
  have hsum_bd :
      ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2 ≤
        C₁ ^ 2 * (1 + 1 / ε) * (N : ℝ) ^ (1 + ε) := by
    have hterm :
        ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2 ≤
          ∑ d ∈ Finset.Icc 1 N, C₁ ^ 2 * (N : ℝ) ^ (1 + ε) * (d : ℝ) ^ (-1 - ε) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hX1 : 1 ≤ N / d := Nat.div_pos hdN (by omega)
      have hX_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / d)
      have hJ_le : jordan2 d / (d : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact jordan2_le_sq hd1
      have hS_abs : |harmonicMertens (N / d)| ≤ C₁ * ((N / d : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
        have hraw := hC₀ (N / d) hX1
        exact le_trans hraw (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
          (Real.rpow_nonneg hX_pos.le _))
      have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hS_le : |harmonicMertens (N / d)| ≤ C₁ * ((N : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2) := by
        refine le_trans hS_abs (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
        exact Real.rpow_le_rpow hX_pos.le hdiv_le (by linarith)
      have hS_sq : (harmonicMertens (N / d)) ^ 2 ≤ C₁ ^ 2 * (N : ℝ) ^ (1 + ε) * (d : ℝ) ^ (-1 - ε) := by
        have hrhs_nn : 0 ≤ C₁ * ((N : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2) :=
          mul_nonneg hC₁_nn (Real.rpow_nonneg (div_nonneg hN_pos.le hd_pos.le) _)
        have hsq := sq_le_sq' (by linarith [abs_nonneg (harmonicMertens (N / d)), hrhs_nn]) hS_le
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (((N : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2)) 2,
          ← Real.rpow_mul (div_nonneg hN_pos.le hd_pos.le)] at hsq
        have hexp : ((1 : ℝ) / 2 + ε / 2) * (2 : ℕ) = 1 + ε := by push_cast; ring
        rw [hexp, Real.div_rpow hN_pos.le hd_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hd_pos.le] at hsq
        have hneg : -(1 + ε) = -1 - ε := by ring
        rw [hneg, ← mul_assoc] at hsq
        exact hsq
      calc (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2
          ≤ 1 * (harmonicMertens (N / d)) ^ 2 :=
            mul_le_mul_of_nonneg_right hJ_le (sq_nonneg _)
        _ = (harmonicMertens (N / d)) ^ 2 := one_mul _
        _ ≤ C₁ ^ 2 * (N : ℝ) ^ (1 + ε) * (d : ℝ) ^ (-1 - ε) := hS_sq
    refine le_trans hterm ?_
    rw [← Finset.mul_sum]
    have hharm := sum_rpow_neg_one_sub_le N (by omega) hε
    have hfac_nn : 0 ≤ C₁ ^ 2 * (N : ℝ) ^ (1 + ε) := by positivity
    calc C₁ ^ 2 * (N : ℝ) ^ (1 + ε) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-1 - ε)
        ≤ C₁ ^ 2 * (N : ℝ) ^ (1 + ε) * (1 + 1 / ε) := mul_le_mul_of_nonneg_left hharm hfac_nn
      _ = C₁ ^ 2 * (1 + 1 / ε) * (N : ℝ) ^ (1 + ε) := by ring
  have hinv_len : 1 / (12 * ((fareyList N).length : ℝ)) ≤ (2 / 3 : ℝ) * (N : ℝ) ^ (-2 : ℝ) := by
    have h1 : 1 / (12 * ((fareyList N).length : ℝ)) ≤ 1 / (12 * ((N : ℝ) ^ 2 / 8)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (12 * ((N : ℝ) ^ 2 / 8)) = (2 / 3 : ℝ) * (N : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
        Real.rpow_natCast]
      field_simp [hN_pos.ne']
      ring
    linarith
  have hpow_comb : (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 + ε) = (N : ℝ) ^ ((-1 : ℝ) + ε) := by
    rw [← Real.rpow_add hN_pos]
    congr 1
    ring
  change ∑ i : Fin (fareyList N).length,
      ((((fareyList N)[i] : ℚ) : ℝ) -
        ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2 ≤
    C * (N : ℝ) ^ ((-1 : ℝ) + ε)
  refine le_trans hcomb ?_
  have hsum_nn : 0 ≤ C₁ ^ 2 * (1 + 1 / ε) * (N : ℝ) ^ (1 + ε) := by positivity
  calc (1 / (12 * ((fareyList N).length : ℝ))) *
        ∑ d ∈ Finset.Icc 1 N, (jordan2 d / (d : ℝ) ^ 2) * (harmonicMertens (N / d)) ^ 2
      ≤ (1 / (12 * ((fareyList N).length : ℝ))) * (C₁ ^ 2 * (1 + 1 / ε) * (N : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ ≤ ((2 / 3 : ℝ) * (N : ℝ) ^ (-2 : ℝ)) * (C₁ ^ 2 * (1 + 1 / ε) * (N : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_right hinv_len hsum_nn
    _ = ((2 / 3 : ℝ) * C₁ ^ 2 * (1 + 1 / ε)) * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 + ε)) := by
        ring
    _ = C * (N : ℝ) ^ ((-1 : ℝ) + ε) := by rw [hpow_comb]

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
