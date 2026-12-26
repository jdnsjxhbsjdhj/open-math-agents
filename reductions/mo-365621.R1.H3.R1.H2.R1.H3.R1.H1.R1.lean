import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Secondary major-arc peak reduction for mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.

We reduce the secondary major-arc peak integral
  integral alpha in intermPeak n, (bulkCosSum n alpha ^ 2 - bulkSinSum n alpha ^ 2) = o(2 * n)
at cutoffs Q1(N) = floor(N^(1/16)) and Q2(N) = floor(N^(1/8)) to three hypotheses:
  H1: Abel summation and Ramanujan-sum bound comparing expSum(N, a/q + beta) against
      (mu(q) / phi(q)) * geomSum(N, beta) in terms of the uniform AP Chebyshev error;
  H2: Decay to 0 of the absolute singular-series tail
      sum_{Q1(2*n) < q <= Q2(2*n)} (mu(q)^2 / phi(q)^2) * |ramanujanSum q (2*n)|;
  H3: Uniform power-saving Chebyshev error in arithmetic progressions up to Q2(N),
      |psi(x; q, r) - x / phi(q)| <= C * N^(17/32) (implied by GRH).

Inside this reduction we prove:
  1. Pairwise disjointness of secondary major arcs and exact arc decomposition of
     secAnnulus n = minorHalf (2 * n) cap secMajorArcs (2 * n).
  2. Elementary von Mangoldt to bulk-prime stripping and uniform pointwise approximation
     of bulkSum by the model (mu(q) / phi(q)) * geomSum(N, beta) on secAnnulus n.
  3. Eventual emptiness of the super-peak region E_bulk > N^(63/32) on secAnnulus n and
     unconditional removal of the low-energy region E_bulk <= N^(3/2).
  4. L^2 and L^1 model replacement via Parseval on [-1/2, 1/2] and AM-GM.
  5. Outer-wing decay for 1 <= q <= Q1 via Jordan inequality and q <= 2 * phi(q)^2,
     and half-Ramanujan factorization on Q1 < q <= Q2 combining H1, H2, H3 into the target.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1

open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

/-- Hypothesis 1: Abel summation and Ramanujan-sum bound for expSum(N, a/q + beta). -/
def H1 : Prop :=
  ∀ N q a : ℕ, 2 ≤ N → 1 ≤ q → a < q → Nat.Coprime a q →
    ∀ β B : ℝ, 0 ≤ B →
      (∀ x ∈ Finset.Icc 1 N,
        ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
              ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤ B) →
      ‖(∑ m ∈ Finset.Icc 1 N,
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))) -
        ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
          ∑ m ∈ Finset.Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖ ≤
        (1 + 2 * Real.pi * (N : ℝ) * |β|) * ((Nat.totient q : ℝ) * B + (q : ℝ) * Real.log (N : ℝ))

/-- Hypothesis 2: Decay to 0 of the absolute singular-series tail on Q1(2*n) < q <= Q2(2*n). -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      ∑ q ∈ Finset.Icc (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) + 1)
          (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Real.cos (2 * Real.pi * (a : ℝ) * ((2 * n : ℕ) : ℝ) / (q : ℝ))|)
    Filter.atTop (nhds 0)

/-- Hypothesis 3: Uniform power-saving Chebyshev error in arithmetic progressions up to Q2(N). -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt N))),
      ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∀ x ∈ Finset.Icc 1 N,
          |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
              ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤
            C * (N : ℝ) ^ ((17 : ℝ) / 32)

section Definitions

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private def secCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt N))

private noncomputable def secWidth (N : ℕ) : ℝ :=
  (secCutoff N : ℝ) / (N : ℝ)

private def majorArc (N q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth N) ((a : ℝ) / (q : ℝ) + arcWidth N)

private def majorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (arcCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      majorArc N q a

private def secMajorArc (N q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)

private def secMajorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (secCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      secMajorArc N q a

private def minorHalf (N : ℕ) : Set ℝ :=
  Set.Ioo (arcWidth N) (1 / 2 : ℝ) \ majorArcs N

private def secAnnulus (n : ℕ) : Set ℝ :=
  minorHalf (2 * n) ∩ secMajorArcs (2 * n)

private def secPiece (N q a : ℕ) : Set ℝ :=
  secMajorArc N q a ∩ minorHalf N

private def bulkPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private noncomputable def expSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α)

private noncomputable def bulkSum (n : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)

private noncomputable def geomSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, e ((m : ℝ) * β)

private noncomputable def modelSum (N q : ℕ) (β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β

private noncomputable def bulkCosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ bulkPrimes n, Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkSinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ bulkPrimes n, Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkEnergy (n : ℕ) (α : ℝ) : ℝ :=
  (bulkCosSum n α) ^ 2 + (bulkSinSum n α) ^ 2

private noncomputable def bulkDiff (n : ℕ) (α : ℝ) : ℝ :=
  (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2

private noncomputable def lowEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)

private noncomputable def highEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32)

private noncomputable def intermEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 2)

private def intermPeak (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) |
    lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n ∧
    α ∈ secMajorArcs (2 * n) ∧ intermEnergy n < bulkEnergy n α}

private def secLow (n : ℕ) : Set ℝ :=
  {α ∈ secAnnulus n | bulkEnergy n α ≤ intermEnergy n}

private def secSuper (n : ℕ) : Set ℝ :=
  {α ∈ secAnnulus n | highEnergy n < bulkEnergy n α}

private noncomputable def ramanujanSum (q N : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))

end Definitions

section ElementaryBounds

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma e_zero : e 0 = 1 := by
  unfold e; simp

private lemma arcCutoff_le_secCutoff (N : ℕ) : arcCutoff N ≤ secCutoff N := by
  unfold arcCutoff secCutoff
  exact Nat.sqrt_le_self _

private lemma arcWidth_le_secWidth (N : ℕ) : arcWidth N ≤ secWidth N := by
  unfold arcWidth secWidth
  exact div_le_div_of_nonneg_right (by exact_mod_cast arcCutoff_le_secCutoff N) (Nat.cast_nonneg _)

private lemma secWidth_nonneg (N : ℕ) : 0 ≤ secWidth N := by
  unfold secWidth; positivity

private lemma arcWidth_nonneg (N : ℕ) : 0 ≤ arcWidth N := by
  unfold arcWidth; positivity

private lemma secCutoff_pow8_le (N : ℕ) : (secCutoff N) ^ 8 ≤ N := by
  unfold secCutoff
  set s1 := Nat.sqrt N
  set s2 := Nat.sqrt s1
  set s3 := Nat.sqrt s2
  have h3 : s3 ^ 2 ≤ s2 := by simpa [sq] using Nat.sqrt_le s2
  have h2 : s2 ^ 2 ≤ s1 := by simpa [sq] using Nat.sqrt_le s1
  have h1 : s1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h4 : s3 ^ 4 ≤ s1 := by
    calc s3 ^ 4 = (s3 ^ 2) ^ 2 := by ring
      _ ≤ s2 ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ s1 := h2
  calc s3 ^ 8 = (s3 ^ 4) ^ 2 := by ring
    _ ≤ s1 ^ 2 := Nat.pow_le_pow_left h4 2
    _ ≤ N := h1

private lemma arcCutoff_pow16_le (N : ℕ) : (arcCutoff N) ^ 16 ≤ N := by
  have hsq : (arcCutoff N) ^ 2 ≤ secCutoff N := by
    unfold arcCutoff secCutoff
    simpa [sq] using Nat.sqrt_le (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))
  calc (arcCutoff N) ^ 16 = ((arcCutoff N) ^ 2) ^ 8 := by ring
    _ ≤ (secCutoff N) ^ 8 := Nat.pow_le_pow_left hsq 8
    _ ≤ N := secCutoff_pow8_le N

private lemma lt_arcCutoff_succ_pow16 (N : ℕ) : N < (arcCutoff N + 1) ^ 16 := by
  unfold arcCutoff
  set s1 := Nat.sqrt N
  set s2 := Nat.sqrt s1
  set s3 := Nat.sqrt s2
  set s4 := Nat.sqrt s3
  have h1 : N < (s1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  have h2 : s1 < (s2 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s1
  have h3 : s2 < (s3 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s2
  have h4 : s3 < (s4 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s3
  have h3' : s2 + 1 ≤ (s3 + 1) ^ 2 := h3
  have h4' : s3 + 1 ≤ (s4 + 1) ^ 2 := h4
  have h2' : s1 + 1 ≤ (s2 + 1) ^ 2 := h2
  have hs3 : s2 + 1 ≤ (s4 + 1) ^ 4 := by
    calc s2 + 1 ≤ (s3 + 1) ^ 2 := h3'
      _ ≤ ((s4 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h4' 2
      _ = (s4 + 1) ^ 4 := by ring
  have hs2 : s1 + 1 ≤ (s4 + 1) ^ 8 := by
    calc s1 + 1 ≤ (s2 + 1) ^ 2 := h2'
      _ ≤ ((s4 + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hs3 2
      _ = (s4 + 1) ^ 8 := by ring
  calc N < (s1 + 1) ^ 2 := h1
    _ ≤ ((s4 + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left hs2 2
    _ = (s4 + 1) ^ 16 := by ring

private lemma two_le_arcCutoff (N : ℕ) (hN : 2 ^ 16 ≤ N) : 2 ≤ arcCutoff N := by
  unfold arcCutoff
  have h1 : 2 ^ 8 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 2 ^ 4 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 2 ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma secCutoff_le_rpow (N : ℕ) :
    (secCutoff N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
  have hpow : ((secCutoff N : ℝ) ^ (8 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast secCutoff_pow8_le N
  calc (secCutoff N : ℝ)
      = ((secCutoff N : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)

private lemma half_rpow_le_arcCutoff (N : ℕ) (hN : 2 ^ 16 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (arcCutoff N : ℝ) := by
  have h2 : 2 ≤ arcCutoff N := two_le_arcCutoff N hN
  have hlt : (N : ℝ) < ((arcCutoff N : ℝ) + 1) ^ (16 : ℕ) := by
    exact_mod_cast lt_arcCutoff_succ_pow16 N
  have hr : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (arcCutoff N : ℝ) + 1 := by
    calc (N : ℝ) ^ ((1 : ℝ) / 16)
        ≤ (((arcCutoff N : ℝ) + 1) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (le_of_lt hlt) (by norm_num)
      _ = (arcCutoff N : ℝ) + 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h2r : (2 : ℝ) ≤ (arcCutoff N : ℝ) := by exact_mod_cast h2
  linarith

private lemma two_mul_secCutoff_cube_lt (N : ℕ) (hN : 2 ^ 16 ≤ N) :
    2 * secCutoff N ^ 3 < N := by
  have hQ2 : 2 ≤ secCutoff N := le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
  have h8 : secCutoff N ^ 8 ≤ N := secCutoff_pow8_le N
  have hpow : 2 * secCutoff N ^ 3 < secCutoff N ^ 8 := by
    have h4 : 2 < secCutoff N ^ 5 := by
      calc 2 < 2 ^ 5 := by norm_num
        _ ≤ secCutoff N ^ 5 := Nat.pow_le_pow_left hQ2 5
    have hpos : 0 < secCutoff N ^ 3 := by positivity
    calc 2 * secCutoff N ^ 3 < secCutoff N ^ 5 * secCutoff N ^ 3 := Nat.mul_lt_mul_of_pos_right h4 hpos
      _ = secCutoff N ^ 8 := by ring
  omega

private lemma secWidth_lt_quarter (N : ℕ) (hN : 2 ^ 16 ≤ N) : secWidth N < 1 / 4 := by
  unfold secWidth
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [div_lt_iff₀ hNpos]
  have hQ2 : 2 ≤ secCutoff N := le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
  have hlt : 4 * secCutoff N < N := by
    have h3 := two_mul_secCutoff_cube_lt N hN
    have hsq : 4 ≤ 2 * secCutoff N ^ 2 := by nlinarith
    nlinarith
  have hltr : (4 : ℝ) * (secCutoff N : ℝ) < (N : ℝ) := by exact_mod_cast hlt
  linarith

private lemma odd_le_totient_sq : ∀ m : ℕ, 1 ≤ m → Odd m → m ≤ (Nat.totient m) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; simp
    have hm2 : 2 ≤ m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_ge3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      by_contra hlt
      have hp_eq2 : p = 2 := by omega
      rw [hp_eq2] at hp_dvd
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hp_dvd
      omega
    set k := m.factorization p
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    set r := m / p ^ k
    have hmul : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => by rw [hr0, mul_zero] at hmul; omega
    have hr_lt : r < m := by
      have hpk_ge : 2 ≤ p ^ k := le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by omega) p)
      nlinarith
    have hr_odd : Odd r := by
      obtain ⟨j, hj⟩ := hodd
      by_contra heven
      rw [Nat.not_odd_iff_even] at heven
      obtain ⟨t, ht⟩ := heven
      have : 2 ∣ m := ⟨p ^ k * t, by rw [← hmul, ht]; ring⟩
      omega
    have hcop : Nat.Coprime (p ^ k) r := by
      have hnot_dvd : ¬ p ∣ r := by
        intro hdvd
        have h1 : p ^ (k + 1) ∣ m := by
          obtain ⟨t, ht⟩ := hdvd
          exact ⟨t, by rw [← hmul, ht]; ring⟩
        have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      exact ((hp.coprime_iff_not_dvd).mpr hnot_dvd).pow_left k
    have hpk_le : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow hp hk_pos]
      have h1 : p ≤ (p - 1) ^ 2 := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by simpa [sq] using Nat.le_mul_self (p ^ (k - 1))
      calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1
        _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
    have hr_le : r ≤ (Nat.totient r) ^ 2 := ih r hr_lt hr_pos hr_odd
    rw [← hmul, Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul hpk_le hr_le

private lemma nat_le_two_mul_totient_sq (q : ℕ) (hq : 1 ≤ q) :
    q ≤ 2 * (Nat.totient q) ^ 2 := by
  set k := q.factorization 2
  have h2k_dvd : 2 ^ k ∣ q := Nat.ordProj_dvd q 2
  set m := q / 2 ^ k
  have hmul : 2 ^ k * m = q := Nat.mul_div_cancel' h2k_dvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
  have hnot_dvd : ¬ 2 ∣ m := by
    intro hdvd
    have h1 : 2 ^ (k + 1) ∣ q := by
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨t, by rw [← hmul, ht]; ring⟩
    have hle : k + 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
  have hcop : Nat.Coprime (2 ^ k) m := ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot_dvd).pow_left k
  have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero hk0)]
      have hsub : 2 - 1 = 1 := rfl
      rw [hsub, mul_one, ← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_le : m ≤ (Nat.totient m) ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  rw [← hmul, Nat.totient_mul hcop, mul_pow]
  calc 2 ^ k * m ≤ (2 * (Nat.totient (2 ^ k)) ^ 2) * (Nat.totient m) ^ 2 :=
        Nat.mul_le_mul h2k_le hm_le
    _ = 2 * ((Nat.totient (2 ^ k)) ^ 2 * (Nat.totient m) ^ 2) := by ring

private lemma sum_inv_sqrt_le (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (Q : ℝ) := by
  induction Q with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        push_cast at h1 ⊢
        nlinarith
      rw [div_le_iff₀ hk1_pos]
      nlinarith
    linarith

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)) (by linarith)
  rw [Real.log_rpow hxpos] at h1
  linarith

end ElementaryBounds

section ExponentialAndGeomBounds

private lemma bulkCos_add_sin_mul_I (n : ℕ) (α : ℝ) :
    (bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I =
      e (-(n : ℝ) * α) * bulkSum n α := by
  unfold bulkCosSum bulkSinSum bulkSum
  rw [Finset.mul_sum]
  simp only [Complex.ofReal_sum]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : e (-(n : ℝ) * α) * e ((p : ℝ) * α) = e (((p : ℝ) - (n : ℝ)) * α) := by
    rw [← e_add]; congr 1; ring
  have heul : e (((p : ℝ) - (n : ℝ)) * α) =
      (Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) +
      (Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) * Complex.I := by
    unfold e
    have harg : 2 * Real.pi * Complex.I * ((((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) =
        (((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  calc ((Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℝ) : ℂ) +
        ((Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℝ) : ℂ) * Complex.I
      = (Real.log (p : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) +
           (Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) * Complex.I) := by
        push_cast; ring
    _ = (Real.log (p : ℝ) : ℂ) * e (((p : ℝ) - (n : ℝ)) * α) := by rw [heul]
    _ = (Real.log (p : ℝ) : ℂ) * (e (-(n : ℝ) * α) * e ((p : ℝ) * α)) := by rw [he]
    _ = e (-(n : ℝ) * α) * ((Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) := by ring

private lemma bulkEnergy_eq_norm_sq (n : ℕ) (α : ℝ) :
    bulkEnergy n α = ‖bulkSum n α‖ ^ 2 := by
  have h := bulkCos_add_sin_mul_I n α
  have hnorm_cs : ‖(bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I‖ ^ 2 = bulkEnergy n α := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold bulkEnergy
    simp [sq]
  rw [← hnorm_cs, h, norm_mul, norm_e, one_mul]

private lemma bulkDiff_eq_re (n : ℕ) (α : ℝ) :
    bulkDiff n α = ((bulkSum n α) ^ 2 * e (-((2 * n : ℕ) : ℝ) * α)).re := by
  have h := bulkCos_add_sin_mul_I n α
  have hsq : ((bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I) ^ 2 =
      (bulkSum n α) ^ 2 * e (-((2 * n : ℕ) : ℝ) * α) := by
    rw [h, mul_pow]
    have he2 : e (-(n : ℝ) * α) ^ 2 = e (-((2 * n : ℕ) : ℝ) * α) := by
      rw [sq, ← e_add]
      congr 1; push_cast; ring
    rw [he2]; ring
  rw [← hsq]
  unfold bulkDiff
  have hexp : ((bulkCosSum n α : ℂ) + (bulkSinSum n α : ℂ) * Complex.I) ^ 2 =
      (((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2 : ℝ) : ℂ) +
      ((2 * bulkCosSum n α * bulkSinSum n α : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (bulkSinSum n α : ℂ) ^ 2 * Complex.I_sq
  rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma norm_geomSum_le_nat (N : ℕ) (β : ℝ) : ‖geomSum N β‖ ≤ (N : ℝ) := by
  unfold geomSum
  calc ‖∑ m ∈ Finset.Icc 1 N, e ((m : ℝ) * β)‖
      ≤ ∑ m ∈ Finset.Icc 1 N, ‖e ((m : ℝ) * β)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl fun m _ => norm_e _
    _ = (N : ℝ) := by simp

private lemma norm_geomSum_le_inv_two_abs (N : ℕ) {β : ℝ} (hβ0 : 0 < |β|) (hβhalf : |β| ≤ 1 / 2) :
    ‖geomSum N β‖ ≤ 1 / (2 * |β|) := by
  have hpow : ∀ m : ℕ, e ((m : ℝ) * β) = e β ^ m := by
    intro m
    induction m with
    | zero => simp [e_zero]
    | succ k ih =>
      rw [pow_succ, ← ih, ← e_add]
      congr 1; push_cast; ring
  have hgeom : (e β - 1) * geomSum N β = e β * (e β ^ N - 1) := by
    unfold geomSum
    have hshift : ∑ m ∈ Finset.Icc 1 N, e ((m : ℝ) * β) =
        e β * ∑ k ∈ Finset.range N, e β ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [hpow m, ← pow_succ', Nat.sub_add_cancel hm.1]
    rw [hshift]
    have hgs := geom_sum_mul (e β) N
    linear_combination e β * hgs
  have hnorm_prod : ‖e β - 1‖ * ‖geomSum N β‖ ≤ 2 := by
    rw [← norm_mul, hgeom, norm_mul, norm_e, one_mul]
    calc ‖e β ^ N - 1‖ ≤ ‖e β ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hnorm_diff : 4 * |β| ≤ ‖e β - 1‖ := by
    unfold e
    have harg : 2 * Real.pi * Complex.I * (β : ℂ) = Complex.I * ((2 * Real.pi * β : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
    have hhalf : (2 * Real.pi * β) / 2 = Real.pi * β := by ring
    rw [hhalf, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsin_abs : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
      have hsin_nn : 0 ≤ Real.sin (Real.pi * |β|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      rcases le_or_gt 0 β with hβ | hβ
      · rw [abs_of_nonneg hβ] at hsin_nn ⊢
        exact abs_of_nonneg hsin_nn
      · have hneg : Real.pi * β = -(Real.pi * |β|) := by rw [abs_of_neg hβ]; ring
        rw [hneg, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    rw [hsin_abs]
    have hsin := Real.mul_le_sin (x := Real.pi * |β|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have hcalc : 2 * (2 / Real.pi * (Real.pi * |β|)) = 4 * |β| := by
      field_simp [Real.pi_ne_zero]
      ring
    linarith
  have h4pos : 0 < 4 * |β| := by positivity
  have hle : 4 * |β| * ‖geomSum N β‖ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)) hnorm_prod
  rw [le_div_iff₀ (by positivity : 0 < 2 * |β|)]
  linarith

private lemma integral_norm_geomSum_sq_Icc (N : ℕ) :
    ∫ β in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖geomSum N β‖ ^ 2 = (N : ℝ) := by
  have hpt : ∀ β : ℝ, ‖geomSum N β‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * β) := by
    intro β
    have hre : ‖geomSum N β‖ ^ 2 = (geomSum N β * starRingEnd ℂ (geomSum N β)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    unfold geomSum
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e_neg, ← e_add]
    unfold e
    have harg : 2 * Real.pi * Complex.I * (((m : ℝ) * β + -((k : ℝ) * β) : ℝ) : ℂ) =
        (((2 * Real.pi * ((m : ℝ) - (k : ℝ)) * β : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hpt]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  rw [intervalIntegral.integral_finsetSum]
  · calc ∑ m ∈ Finset.Icc 1 N, ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * β)
        = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * β) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          exact intervalIntegral.integral_finsetSum fun k _ =>
            (Continuous.intervalIntegrable (by fun_prop) _ _)
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if m = k then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
          by_cases hmk : m = k
          · subst hmk; simp; norm_num
          · rw [if_neg hmk]
            set d : ℤ := (m : ℤ) - (k : ℤ)
            have hd0 : d ≠ 0 := by omega
            have hcast : ((m : ℝ) - (k : ℝ)) = (d : ℝ) := by simp [d]
            rw [hcast]
            have hne : (2 * Real.pi * (d : ℝ)) ≠ 0 := by
              have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
              exact mul_ne_zero (by positivity) hdr
            have hcomp := intervalIntegral.integral_comp_mul_left
              (f := Real.cos) (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hne
            have hfun : (fun β : ℝ => Real.cos (2 * Real.pi * (d : ℝ) * β)) =
                (fun β : ℝ => Real.cos ((2 * Real.pi * (d : ℝ)) * β)) := rfl
            rw [hfun, hcomp, integral_cos]
            have hb : 2 * Real.pi * (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) * Real.pi := by ring
            have ha : 2 * Real.pi * (d : ℝ) * -(1 / 2 : ℝ) = -((d : ℝ) * Real.pi) := by ring
            rw [hb, ha, Real.sin_neg, Real.sin_int_mul_pi]
            ring
      _ = ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          simp [hm]
      _ = (N : ℝ) := by simp
  · intro m _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma integral_norm_geomSum_Icc_le (N : ℕ) (hN : 2 ^ 16 ≤ N) :
    ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ≤
      Real.sqrt (2 * (secCutoff N : ℝ)) := by
  have hQ2 : 2 ≤ secCutoff N := le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
  have hQ2pos : (0 : ℝ) < (secCutoff N : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hW_pos : 0 < secWidth N := by unfold secWidth; positivity
  have hW_lt : secWidth N < 1 / 2 := lt_trans (secWidth_lt_quarter N hN) (by norm_num)
  set t : ℝ := (N : ℝ) / Real.sqrt (2 * (secCutoff N : ℝ))
  have ht_pos : 0 < t := by positivity
  have hsub : Set.Icc (-secWidth N) (secWidth N) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    intro x hx; simp only [Set.mem_Icc] at hx ⊢; constructor <;> linarith
  have hcont_norm : Continuous (fun β : ℝ => ‖geomSum N β‖) := by
    unfold geomSum e; fun_prop
  have hcont_sq : Continuous (fun β : ℝ => ‖geomSum N β‖ ^ 2) := hcont_norm.pow 2
  have hsq_le : ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ^ 2 ≤ (N : ℝ) := by
    calc ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ^ 2
        ≤ ∫ β in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖geomSum N β‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set (hcont_sq.integrableOn_Icc)
            (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
      _ = (N : ℝ) := integral_norm_geomSum_sq_Icc N
  have hamgm : ∀ β : ℝ, ‖geomSum N β‖ ≤ (1 / 2 : ℝ) * (t + ‖geomSum N β‖ ^ 2 / t) := by
    intro β
    have h0 : 0 ≤ (‖geomSum N β‖ - t) ^ 2 := sq_nonneg _
    have h1 : 2 * t * ‖geomSum N β‖ ≤ t ^ 2 + ‖geomSum N β‖ ^ 2 := by nlinarith
    have h2 : ‖geomSum N β‖ ≤ (t ^ 2 + ‖geomSum N β‖ ^ 2) / (2 * t) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (t ^ 2 + ‖geomSum N β‖ ^ 2) / (2 * t) = (1 / 2 : ℝ) * (t + ‖geomSum N β‖ ^ 2 / t) := by
      field_simp [ht_pos.ne']
    linarith
  have hi1 : IntegrableOn (fun β : ℝ => ‖geomSum N β‖) (Set.Icc (-secWidth N) (secWidth N)) volume :=
    hcont_norm.integrableOn_Icc
  have hi2 : IntegrableOn (fun β : ℝ => (1 / 2 : ℝ) * (t + ‖geomSum N β‖ ^ 2 / t))
      (Set.Icc (-secWidth N) (secWidth N)) volume :=
    (continuous_const.mul (continuous_const.add (hcont_sq.div_const t))).integrableOn_Icc
  have hmono : ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ≤
      ∫ β in Set.Icc (-secWidth N) (secWidth N), (1 / 2 : ℝ) * (t + ‖geomSum N β‖ ^ 2 / t) :=
    MeasureTheory.setIntegral_mono_on hi1 hi2 measurableSet_Icc fun β _ => hamgm β
  have hconst_int : ∫ _β in Set.Icc (-secWidth N) (secWidth N), t = 2 * secWidth N * t := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have heval : ∫ β in Set.Icc (-secWidth N) (secWidth N), (1 / 2 : ℝ) * (t + ‖geomSum N β‖ ^ 2 / t) =
      (1 / 2 : ℝ) * (2 * secWidth N * t + (∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ^ 2) / t) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add ((continuous_const : Continuous (fun _β : ℝ => t)).integrableOn_Icc)
        ((hcont_sq.div_const t).integrableOn_Icc),
      hconst_int, MeasureTheory.integral_div]
  have hterm1 : 2 * secWidth N * t = Real.sqrt (2 * (secCutoff N : ℝ)) := by
    unfold secWidth
    have hs : Real.sqrt (2 * (secCutoff N : ℝ)) * Real.sqrt (2 * (secCutoff N : ℝ)) =
        2 * (secCutoff N : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsne : Real.sqrt (2 * (secCutoff N : ℝ)) ≠ 0 := by positivity
    dsimp only [t]
    field_simp [hNpos.ne', hsne]
    linarith
  have hterm2 : (N : ℝ) / t = Real.sqrt (2 * (secCutoff N : ℝ)) := by
    dsimp only [t]
    field_simp [hNpos.ne']
  calc ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖
      ≤ (1 / 2 : ℝ) * (2 * secWidth N * t +
          (∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ^ 2) / t) := by linarith [hmono, heval]
    _ ≤ (1 / 2 : ℝ) * (2 * secWidth N * t + (N : ℝ) / t) := by
        have : (∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ^ 2) / t ≤ (N : ℝ) / t :=
          div_le_div_of_nonneg_right hsq_le (le_of_lt ht_pos)
        linarith
    _ = Real.sqrt (2 * (secCutoff N : ℝ)) := by rw [hterm1, hterm2]; ring

private lemma norm_expSum_sub_bulkSum_le (n : ℕ) (hn : 2 ^ 15 ≤ n) (α : ℝ) :
    ‖expSum (2 * n) α - bulkSum n α‖ ≤ 4 * Real.sqrt ((2 * n : ℕ) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
  set N := 2 * n
  have hN16 : 2 ^ 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsub_fin : bulkPrimes n ⊆ Finset.Icc 1 N := by
    intro p hp
    simp only [bulkPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_Icc]
    omega
  have hmatch : bulkSum n α =
      ∑ p ∈ bulkPrimes n, (ArithmeticFunction.vonMangoldt p : ℂ) * e ((p : ℝ) * α) := by
    unfold bulkSum
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [bulkPrimes, Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  have hdiff_eq : expSum N α - bulkSum n α =
      ∑ m ∈ Finset.Icc 1 N \ bulkPrimes n, (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α) := by
    unfold expSum
    rw [hmatch, Finset.sum_sdiff_eq_sub hsub_fin]
  rw [hdiff_eq]
  have hnorm_le : ‖∑ m ∈ Finset.Icc 1 N \ bulkPrimes n,
        (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α)‖ ≤
      ∑ m ∈ Finset.Icc 1 N \ bulkPrimes n, ArithmeticFunction.vonMangoldt m := by
    calc ‖∑ m ∈ Finset.Icc 1 N \ bulkPrimes n,
            (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α)‖
        ≤ ∑ m ∈ Finset.Icc 1 N \ bulkPrimes n,
            ‖(ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.Icc 1 N \ bulkPrimes n, ArithmeticFunction.vonMangoldt m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg
            ArithmeticFunction.vonMangoldt_nonneg]
  set S_small : Finset ℕ := Finset.Icc 1 (Nat.sqrt N)
  set S_large : Finset ℕ := Finset.Icc (N - Nat.sqrt N + 1) N
  set S_pp : Finset ℕ := (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have hcover : (Finset.Icc 1 N \ bulkPrimes n).filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0) ⊆
      S_small ∪ (S_large ∪ S_pp) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, bulkPrimes] at hm
    simp only [Finset.mem_union, S_small, S_large, S_pp, Finset.mem_Icc, Finset.mem_filter]
    have hpp : IsPrimePow m := by
      by_contra hnot
      exact hm.2 (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot])
    by_cases hpr : m.Prime
    · have hsqrt3 : 3 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      have hmax : max 3 (Nat.sqrt N) = Nat.sqrt N := max_eq_right hsqrt3
      by_cases hlo : m ≤ Nat.sqrt N
      · left; exact ⟨hm.1.1.1, hlo⟩
      · right; left
        have hhi : N - Nat.sqrt N < m := by
          by_contra hnot
          have hmem : m ∈ bulkPrimes n := by
            simp only [bulkPrimes, Finset.mem_filter, Finset.mem_Icc]
            change (max 3 (Nat.sqrt N) ≤ m ∧ m ≤ N - Nat.sqrt N) ∧ m.Prime
            rw [hmax]
            exact ⟨⟨by omega, by omega⟩, hpr⟩
          exact hm.1.2 (by simpa [bulkPrimes] using hmem)
        exact ⟨by omega, hm.1.1.2⟩
    · right; right; exact ⟨hm.1.1, hpp, hpr⟩
  have hsum_le : ∑ m ∈ Finset.Icc 1 N \ bulkPrimes n, ArithmeticFunction.vonMangoldt m ≤
      (∑ m ∈ S_small, ArithmeticFunction.vonMangoldt m) +
      (∑ m ∈ S_large, ArithmeticFunction.vonMangoldt m) +
      (∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m) := by
    have hunion_le : ∀ A B : Finset ℕ,
        ∑ m ∈ A ∪ B, ArithmeticFunction.vonMangoldt m ≤
          (∑ m ∈ A, ArithmeticFunction.vonMangoldt m) + ∑ m ∈ B, ArithmeticFunction.vonMangoldt m := by
      intro A B
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun m => ArithmeticFunction.vonMangoldt m)
      have hnn : 0 ≤ ∑ m ∈ A ∩ B, ArithmeticFunction.vonMangoldt m :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      linarith
    have hfilt : ∑ m ∈ Finset.Icc 1 N \ bulkPrimes n, ArithmeticFunction.vonMangoldt m =
        ∑ m ∈ (Finset.Icc 1 N \ bulkPrimes n).filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0),
          ArithmeticFunction.vonMangoldt m := by
      rw [Finset.sum_filter_ne_zero]
    rw [hfilt]
    calc ∑ m ∈ (Finset.Icc 1 N \ bulkPrimes n).filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0),
            ArithmeticFunction.vonMangoldt m
        ≤ ∑ m ∈ S_small ∪ (S_large ∪ S_pp), ArithmeticFunction.vonMangoldt m :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (∑ m ∈ S_small, ArithmeticFunction.vonMangoldt m) +
            ∑ m ∈ S_large ∪ S_pp, ArithmeticFunction.vonMangoldt m :=
          hunion_le S_small (S_large ∪ S_pp)
      _ ≤ (∑ m ∈ S_small, ArithmeticFunction.vonMangoldt m) +
            ((∑ m ∈ S_large, ArithmeticFunction.vonMangoldt m) +
             ∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m) := by
          have := hunion_le S_large S_pp
          linarith
      _ = _ := by ring
  have hlam_le : ∀ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m ≤ Real.log (N : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    exact le_trans ArithmeticFunction.vonMangoldt_le_log
      (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2))
  have hsmall_le : ∑ m ∈ S_small, ArithmeticFunction.vonMangoldt m ≤
      (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
    calc ∑ m ∈ S_small, ArithmeticFunction.vonMangoldt m
        ≤ ∑ _m ∈ S_small, Real.log (N : ℝ) := Finset.sum_le_sum fun m hm => by
          apply hlam_le
          simp only [S_small, Finset.mem_Icc] at hm ⊢
          exact ⟨hm.1, le_trans hm.2 (Nat.sqrt_le_self N)⟩
      _ = (S_small.card : ℝ) * Real.log (N : ℝ) := by simp
      _ = (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by simp [S_small]
  have hlarge_le : ∑ m ∈ S_large, ArithmeticFunction.vonMangoldt m ≤
      (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
    calc ∑ m ∈ S_large, ArithmeticFunction.vonMangoldt m
        ≤ ∑ _m ∈ S_large, Real.log (N : ℝ) := Finset.sum_le_sum fun m hm => by
          apply hlam_le
          simp only [S_large, Finset.mem_Icc] at hm ⊢
          omega
      _ = (S_large.card : ℝ) * Real.log (N : ℝ) := by simp
      _ ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
          have hcard : S_large.card ≤ Nat.sqrt N := by
            simp only [S_large, Nat.card_Icc]
            have hle : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogN_nn
  have hpp_le : ∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m ≤
      (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
    have hfiber : ∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m =
        ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
          ∑ m ∈ S_pp.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S_pp)
        (t := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime) (g := Nat.minFac)]
      intro m hm
      simp only [S_pp, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨p, k, hp, hk, hpk⟩ := hm.2.1
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact hm.2.2 (hpk ▸ hp.nat_prime)
      have hmin : m.minFac = p := by
        subst hpk
        have hne : p ^ k ≠ 1 := by
          have := hp.nat_prime.two_le
          have := Nat.le_self_pow (by omega : k ≠ 0) p
          omega
        have hmp := Nat.minFac_prime hne
        have hdvd := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
        exact (hp.nat_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
      rw [hmin]
      have hp2_le : p ^ 2 ≤ N := by
        calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.nat_prime.pos hk2
          _ = m := hpk
          _ ≤ N := hm.1.2
      exact ⟨⟨hp.nat_prime.two_le, Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)⟩, hp.nat_prime⟩
    rw [hfiber]
    have hinner : ∀ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
        ∑ m ∈ S_pp.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m ≤
          Real.log (N : ℝ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hsub_p : S_pp.filter (fun m => m.minFac = p) ⊆
          (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k) := by
        intro m hm
        simp only [Finset.mem_filter, S_pp, Finset.mem_Icc] at hm
        simp only [Finset.mem_image, Finset.mem_Icc]
        obtain ⟨q, k, hq, hk, hqk⟩ := hm.1.2.1
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hqk
          exact hm.1.2.2 (hqk ▸ hq.nat_prime)
        have hqp : q = p := by
          have hne : q ^ k ≠ 1 := by
            have := hq.nat_prime.two_le
            have := Nat.le_self_pow (by omega : k ≠ 0) q
            omega
          have hmp := Nat.minFac_prime hne
          have hdvd := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ k))
          have hmin : (q ^ k).minFac = q :=
            (hq.nat_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
          rw [hqk] at hmin
          exact hmin.symm.trans hm.2
        subst hqp
        refine ⟨k, ⟨hk2, ?_⟩, hqk⟩
        exact Nat.le_log_of_pow_le hp.2.one_lt (hqk.symm ▸ hm.1.1.2)
      calc ∑ m ∈ S_pp.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m
          ≤ ∑ m ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k),
              ArithmeticFunction.vonMangoldt m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
            Finset.sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = ∑ _k ∈ Finset.Icc 2 (Nat.log p N), Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
              ArithmeticFunction.vonMangoldt_apply_prime hp.2]
        _ = ((Finset.Icc 2 (Nat.log p N)).card : ℝ) * Real.log (p : ℝ) := by simp
        _ ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
            have hcard : (Finset.Icc 2 (Nat.log p N)).card ≤ Nat.log p N := by
              simp only [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (Real.log_nonneg (by exact_mod_cast hp.2.one_le))
        _ = Real.log ((p ^ (Nat.log p N) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]
        _ ≤ Real.log (N : ℝ) := by
            refine Real.log_le_log (by exact_mod_cast pow_pos hp.2.pos _) ?_
            exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
    calc ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
            ∑ m ∈ S_pp.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m
        ≤ ∑ _p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime, Real.log (N : ℝ) :=
          Finset.sum_le_sum hinner
      _ = (((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by simp
      _ ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
          have hcard : ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).card ≤ Nat.sqrt N := by
            calc ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).card
                ≤ (Finset.Icc 2 (Nat.sqrt N)).card := Finset.card_filter_le _ _
              _ ≤ Nat.sqrt N := by simp only [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogN_nn
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : Nat.sqrt N ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    exact_mod_cast hsq
  calc ‖∑ m ∈ Finset.Icc 1 N \ bulkPrimes n,
          (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α)‖
      ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) + (Nat.sqrt N : ℝ) * Real.log (N : ℝ) +
          (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by linarith [hnorm_le, hsum_le, hsmall_le, hlarge_le, hpp_le]
    _ = 3 * (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by ring
    _ ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by nlinarith

end ExponentialAndGeomBounds

section ArcGeometry

private lemma secMajorArc_disjoint {N q₁ q₂ a₁ a₂ : ℕ} (hN : 2 ^ 16 ≤ N)
    (hq₁ : 1 ≤ q₁) (hq₁Q : q₁ ≤ secCutoff N)
    (hq₂ : 1 ≤ q₂) (hq₂Q : q₂ ≤ secCutoff N)
    (hcop₁ : Nat.Coprime a₁ q₁) (hcop₂ : Nat.Coprime a₂ q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) :
    Disjoint (secMajorArc N q₁ a₁) (secMajorArc N q₂ a₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [secMajorArc, Set.mem_Icc] at hx₁ hx₂
  have hne_cross : (a₁ : ℤ) * (q₂ : ℤ) ≠ (a₂ : ℤ) * (q₁ : ℤ) := by
    intro heq
    have hnat : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast heq
    have hd₁ : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have hd₂ : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hd₁ hd₂
    subst hqeq
    have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hnat
    exact hne (Prod.ext rfl haeq)
  have habs_real : (1 : ℝ) ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_cross)
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
  have hdiff_ge : 1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| := by
    have hsub : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [hq₁pos.ne', hq₂pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    exact div_le_div_of_nonneg_right habs_real (le_of_lt (mul_pos hq₁pos hq₂pos))
  have hdiff_le : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤ 2 * secWidth N := by
    rw [abs_le]; constructor <;> linarith
  have hQpos : (0 : ℝ) < (secCutoff N : ℝ) := by
    have : 1 ≤ secCutoff N := le_trans hq₁ hq₁Q
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq12_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (secCutoff N : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ (secCutoff N : ℝ) := by exact_mod_cast hq₁Q
    have h2 : (q₂ : ℝ) ≤ (secCutoff N : ℝ) := by exact_mod_cast hq₂Q
    nlinarith
  have hinv_ge : 1 / (secCutoff N : ℝ) ^ 2 ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hq12_le
  have h2W_lt : 2 * secWidth N < 1 / (secCutoff N : ℝ) ^ 2 := by
    unfold secWidth
    rw [mul_div_assoc', div_lt_div_iff₀ hNpos (sq_pos_of_pos hQpos)]
    have hlt : (2 : ℝ) * (secCutoff N : ℝ) ^ 3 < (N : ℝ) := by
      exact_mod_cast two_mul_secCutoff_cube_lt N hN
    nlinarith
  linarith

private lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  exact Finset.measurableSet_biUnion _ fun _ _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma measurableSet_secMajorArcs (N : ℕ) : MeasurableSet (secMajorArcs N) := by
  unfold secMajorArcs
  exact Finset.measurableSet_biUnion _ fun _ _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma measurableSet_minorHalf (N : ℕ) : MeasurableSet (minorHalf N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma measurableSet_secAnnulus (n : ℕ) : MeasurableSet (secAnnulus n) :=
  (measurableSet_minorHalf (2 * n)).inter (measurableSet_secMajorArcs (2 * n))

private lemma measurableSet_secPiece (N q a : ℕ) : MeasurableSet (secPiece N q a) :=
  measurableSet_Icc.inter (measurableSet_minorHalf N)

private lemma secAnnulus_subset_Icc (n : ℕ) :
    secAnnulus n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := by
  intro α hα
  exact ⟨le_trans (arcWidth_nonneg (2 * n)) (le_of_lt hα.1.1.1), le_of_lt hα.1.1.2⟩

private lemma secAnnulus_eq_biUnion (n : ℕ) :
    secAnnulus n =
      ⋃ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
        ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          secPiece (2 * n) q a := by
  ext α
  simp only [secAnnulus, secMajorArcs, secPiece, Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hm, q, hq, a, ha, haM⟩
    exact ⟨q, hq, a, ha, haM, hm⟩
  · rintro ⟨q, hq, a, ha, haM, hm⟩
    exact ⟨hm, q, hq, a, ha, haM⟩

private lemma setIntegral_secAnnulus_eq_sum (n : ℕ) (hn : 2 ^ 15 ≤ n)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ α in secAnnulus n, f α =
      ∑ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in secPiece (2 * n) q a, f α := by
  have hN : 2 ^ 16 ≤ 2 * n := by omega
  rw [secAnnulus_eq_biUnion n]
  have houter_meas : ∀ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
      MeasurableSet (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        secPiece (2 * n) q a) := fun _ _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_secPiece _ _ _
  have houter_disj : Set.Pairwise (Finset.Icc 1 (secCutoff (2 * n)) : Set ℕ)
      (Function.onFun Disjoint fun q =>
        ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), secPiece (2 * n) q a) := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_iUnion_left]; intro a₁
    rw [Set.disjoint_iUnion_left]; intro ha₁
    rw [Set.disjoint_iUnion_right]; intro a₂
    rw [Set.disjoint_iUnion_right]; intro ha₂
    simp only [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    exact (secMajorArc_disjoint hN hq₁.1 hq₁.2 hq₂.1 hq₂.2 ha₁.2 ha₂.2
      (fun h => hne (congrArg Prod.fst h))).mono Set.inter_subset_left Set.inter_subset_left
  have houter_int : ∀ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
      IntegrableOn f (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        secPiece (2 * n) q a) volume := fun _ _ =>
    integrableOn_finset_iUnion.mpr fun _ _ => hf.integrableOn_Icc.mono_set Set.inter_subset_left
  rw [MeasureTheory.integral_biUnion_finset _ houter_meas houter_disj houter_int]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hinner_disj : Set.Pairwise ((Finset.range q).filter (fun a => Nat.Coprime a q) : Set ℕ)
      (Function.onFun Disjoint fun a => secPiece (2 * n) q a) := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    simp only [Finset.mem_Icc] at hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    exact (secMajorArc_disjoint hN hq.1 hq.2 hq.1 hq.2 ha₁.2 ha₂.2
      (fun h => hne (congrArg Prod.snd h))).mono Set.inter_subset_left Set.inter_subset_left
  rw [MeasureTheory.integral_biUnion_finset _ (fun _ _ => measurableSet_secPiece _ _ _)
    hinner_disj (fun _ _ => hf.integrableOn_Icc.mono_set Set.inter_subset_left)]

private lemma volume_secMajorArcs_toReal_le (N : ℕ) (_hN : 1 ≤ N) :
    (volume (secMajorArcs N)).toReal ≤ 2 * (secCutoff N : ℝ) ^ 3 / (N : ℝ) := by
  have hW_nn : 0 ≤ secWidth N := secWidth_nonneg N
  have hvol_le : volume (secMajorArcs N) ≤
      ∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          volume (secMajorArc N q a) := by
    unfold secMajorArcs
    refine le_trans (MeasureTheory.measure_biUnion_finset_le _ _) ?_
    exact Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
  have hsum_eq : ∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          volume (secMajorArc N q a) =
      ENNReal.ofReal ((∑ q ∈ Finset.Icc 1 (secCutoff N),
        ((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) * (2 * secWidth N)) := by
    have hinner : ∀ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          volume (secMajorArc N q a) =
        ENNReal.ofReal ((((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) * (2 * secWidth N)) := by
      intro q _
      have harc : ∀ a, volume (secMajorArc N q a) = ENNReal.ofReal (2 * secWidth N) := by
        intro a; unfold secMajorArc; rw [Real.volume_Icc]; congr 1; ring
      simp_rw [harc]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hinner, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← Finset.sum_mul]
  rw [hsum_eq] at hvol_le
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hcard_sum : ∑ q ∈ Finset.Icc 1 (secCutoff N),
      (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (secCutoff N : ℝ) ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 (secCutoff N),
            (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
        ≤ ∑ _q ∈ Finset.Icc 1 (secCutoff N), (secCutoff N : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Finset.mem_Icc] at hq
          have hle : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card ≤ secCutoff N :=
            le_trans (Finset.card_filter_le _ _) (by simpa using hq.2)
          exact_mod_cast hle
      _ = (secCutoff N : ℝ) ^ 2 := by simp [sq]
  calc (volume (secMajorArcs N)).toReal
      ≤ (∑ q ∈ Finset.Icc 1 (secCutoff N),
          (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)) * (2 * secWidth N) := htoReal
    _ ≤ (secCutoff N : ℝ) ^ 2 * (2 * secWidth N) :=
        mul_le_mul_of_nonneg_right hcard_sum (by linarith)
    _ = 2 * (secCutoff N : ℝ) ^ 3 / (N : ℝ) := by unfold secWidth; ring

private lemma secPiece_subset_wings {N q a : ℕ}
    (hq1 : 1 ≤ q) (hqQ1 : q ≤ arcCutoff N) (ha : a < q) (hcop : Nat.Coprime a q) :
    secPiece N q a ⊆
      Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) - arcWidth N) ∪
      Set.Icc ((a : ℝ) / (q : ℝ) + arcWidth N) ((a : ℝ) / (q : ℝ) + secWidth N) := by
  intro α hα
  have hmem2 : α ∈ secMajorArc N q a := hα.1
  have hnot1 : α ∉ majorArc N q a := by
    intro hmem1
    apply hα.2.2
    unfold majorArcs
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, hqQ1⟩) ?_
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcop⟩) hmem1
  simp only [secMajorArc, Set.mem_Icc] at hmem2
  simp only [majorArc, Set.mem_Icc, not_and_or, not_le] at hnot1
  simp only [Set.mem_union, Set.mem_Icc]
  rcases hnot1 with hlt | hgt
  · exact Or.inl ⟨hmem2.1, le_of_lt hlt⟩
  · exact Or.inr ⟨le_of_lt hgt, hmem2.2⟩

private lemma secPiece_eq_secMajorArc {N q a : ℕ} (hN : 2 ^ 16 ≤ N)
    (hq1 : arcCutoff N < q) (hq2 : q ≤ secCutoff N)
    (ha : a < q) (hcop : Nat.Coprime a q) (h2a : 2 * a < q) :
    secPiece N q a = secMajorArc N q a := by
  refine Set.inter_eq_left.mpr fun α hα => ?_
  have hQ2pos : (0 : ℝ) < (secCutoff N : ℝ) := by
    have : 2 ≤ secCutoff N := le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_ge3 : 3 ≤ q := by
    have := two_le_arcCutoff N hN; omega
  have ha_ge1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    have : q = 1 := by simpa using hcop
    omega
  have h2W_lt : 2 * secWidth N < 1 / (secCutoff N : ℝ) ^ 2 := by
    unfold secWidth
    rw [mul_div_assoc', div_lt_div_iff₀ hNpos (sq_pos_of_pos hQ2pos)]
    have hlt : (2 : ℝ) * (secCutoff N : ℝ) ^ 3 < (N : ℝ) := by
      exact_mod_cast two_mul_secCutoff_cube_lt N hN
    nlinarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqle : (q : ℝ) ≤ (secCutoff N : ℝ) := by exact_mod_cast hq2
  have h1q : 1 / (secCutoff N : ℝ) ^ 2 ≤ 1 / (2 * (q : ℝ)) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hQ2ge2 : (2 : ℝ) ≤ (secCutoff N : ℝ) := by
      exact_mod_cast le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
    nlinarith
  have hW_lt_1_2q : secWidth N < 1 / (2 * (q : ℝ)) := by linarith [secWidth_nonneg N]
  simp only [secMajorArc, Set.mem_Icc] at hα
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hW1_le : arcWidth N ≤ secWidth N := arcWidth_le_secWidth N
    have ha1r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge1
    have h1 : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right ha1r (le_of_lt hqpos)
    have h2 : 2 * secWidth N < 1 / (q : ℝ) := by
      have : 1 / (2 * (q : ℝ)) = (1 / 2 : ℝ) * (1 / (q : ℝ)) := by ring
      linarith
    linarith
  · have hsub : 1 / 2 - (a : ℝ) / (q : ℝ) ≥ 1 / (2 * (q : ℝ)) := by
      have hle : (2 * a + 1 : ℕ) ≤ q := by omega
      have hler : (2 : ℝ) * (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hle
      rw [ge_iff_le]
      have h1 : 1 / (2 * (q : ℝ)) + (a : ℝ) / (q : ℝ) = (2 * (a : ℝ) + 1) / (2 * (q : ℝ)) := by
        field_simp [hqpos.ne']; ring
      have h2 : (2 * (a : ℝ) + 1) / (2 * (q : ℝ)) ≤ (q : ℝ) / (2 * (q : ℝ)) :=
        div_le_div_of_nonneg_right hler (by positivity)
      have h3 : (q : ℝ) / (2 * (q : ℝ)) = 1 / 2 := by field_simp [hqpos.ne']
      linarith
    linarith
  · intro hmem1
    unfold majorArcs at hmem1
    simp only [Set.mem_iUnion] at hmem1
    obtain ⟨q', hq', a', ha', hα1⟩ := hmem1
    simp only [Finset.mem_Icc] at hq'
    simp only [Finset.mem_filter, Finset.mem_range] at ha'
    have hα2' : α ∈ secMajorArc N q' a' := by
      have hW := arcWidth_le_secWidth N
      simp only [majorArc, Set.mem_Icc] at hα1
      simp only [secMajorArc, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    have hdisj := secMajorArc_disjoint hN (by omega) hq2 hq'.1
      (le_trans hq'.2 (arcCutoff_le_secCutoff N)) hcop ha'.2 (fun h => by
        have : q = q' := congrArg Prod.fst h
        omega)
    exact Set.disjoint_left.mp hdisj hα hα2'

private lemma secPiece_eq_empty_of_ge {N q a : ℕ} (hN : 2 ^ 16 ≤ N)
    (hq1 : arcCutoff N < q) (hq2 : q ≤ secCutoff N)
    (hcop : Nat.Coprime a q) (h2a : q ≤ 2 * a) :
    secPiece N q a = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hα
  have hq_ge3 : 3 ≤ q := by have := two_le_arcCutoff N hN; omega
  have h2a_gt : q < 2 * a := by
    by_contra hle
    have heq : 2 * a = q := by omega
    have hdvd : a ∣ q := ⟨2, by linarith⟩
    have hg : Nat.gcd a q = a := Nat.gcd_eq_left hdvd
    have ha1 : a = 1 := by rw [Nat.coprime_iff_gcd_eq_one, hg] at hcop; exact hcop
    omega
  have hQ2pos : (0 : ℝ) < (secCutoff N : ℝ) := by
    have : 2 ≤ secCutoff N := le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have h2W_lt : 2 * secWidth N < 1 / (secCutoff N : ℝ) ^ 2 := by
    unfold secWidth
    rw [mul_div_assoc', div_lt_div_iff₀ hNpos (sq_pos_of_pos hQ2pos)]
    have hlt : (2 : ℝ) * (secCutoff N : ℝ) ^ 3 < (N : ℝ) := by
      exact_mod_cast two_mul_secCutoff_cube_lt N hN
    nlinarith
  have h1q : 1 / (secCutoff N : ℝ) ^ 2 ≤ 1 / (2 * (q : ℝ)) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have hqle : (q : ℝ) ≤ (secCutoff N : ℝ) := by exact_mod_cast hq2
    have hQ2ge2 : (2 : ℝ) ≤ (secCutoff N : ℝ) := by
      exact_mod_cast le_trans (two_le_arcCutoff N hN) (arcCutoff_le_secCutoff N)
    nlinarith
  have hW_lt : secWidth N < 1 / (2 * (q : ℝ)) := by linarith [secWidth_nonneg N]
  have hge : 1 / 2 + 1 / (2 * (q : ℝ)) ≤ (a : ℝ) / (q : ℝ) := by
    have hle : q + 1 ≤ 2 * a := by omega
    have hler : (q : ℝ) + 1 ≤ 2 * (a : ℝ) := by exact_mod_cast hle
    have h1 : 1 / 2 + 1 / (2 * (q : ℝ)) = ((q : ℝ) + 1) / (2 * (q : ℝ)) := by
      field_simp [hqpos.ne']
    have h2 : ((q : ℝ) + 1) / (2 * (q : ℝ)) ≤ (2 * (a : ℝ)) / (2 * (q : ℝ)) :=
      div_le_div_of_nonneg_right hler (by positivity)
    have h3 : (2 * (a : ℝ)) / (2 * (q : ℝ)) = (a : ℝ) / (q : ℝ) := by field_simp [hqpos.ne']
    linarith
  have hα1 := hα.1
  have hα2 := hα.2.1.2
  simp only [secMajorArc, Set.mem_Icc] at hα1
  linarith

end ArcGeometry

section MainReduction

private lemma modelInnerIntegral_im_eq_zero (N : ℕ) :
    (∫ β in Set.Icc (-secWidth N) (secWidth N),
      (geomSum N β) ^ 2 * e (-(N : ℝ) * β)).im = 0 := by
  have hW_nn : 0 ≤ secWidth N := secWidth_nonneg N
  have hcont : Continuous (fun β : ℝ => (geomSum N β) ^ 2 * e (-(N : ℝ) * β)) := by
    unfold geomSum e; fun_prop
  have him_comm :
      (∫ β in Set.Icc (-secWidth N) (secWidth N), (geomSum N β) ^ 2 * e (-(N : ℝ) * β)).im =
      ∫ β in Set.Icc (-secWidth N) (secWidth N), ((geomSum N β) ^ 2 * e (-(N : ℝ) * β)).im := by
    simpa using (Complex.imCLM.integral_comp_comm hcont.integrableOn_Icc).symm
  rw [him_comm, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -secWidth N ≤ secWidth N)]
  have hodd : ∀ β : ℝ,
      ((geomSum N (-β)) ^ 2 * e (-(N : ℝ) * (-β))).im =
      -((geomSum N β) ^ 2 * e (-(N : ℝ) * β)).im := by
    intro β
    have hg : geomSum N (-β) = starRingEnd ℂ (geomSum N β) := by
      unfold geomSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← e_neg]; congr 1; ring
    have he : e (-(N : ℝ) * (-β)) = starRingEnd ℂ (e (-(N : ℝ) * β)) := by
      rw [← e_neg]; congr 1; ring
    rw [hg, he, ← map_pow, ← map_mul, Complex.conj_im]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun β : ℝ => ((geomSum N β) ^ 2 * e (-(N : ℝ) * β)).im)
    (a := -secWidth N) (b := secWidth N)
  simp only [neg_neg] at hneg
  have hrew : ∫ β in (-secWidth N)..(secWidth N),
        ((geomSum N (-β)) ^ 2 * e (-(N : ℝ) * (-β))).im =
      -(∫ β in (-secWidth N)..(secWidth N),
        ((geomSum N β) ^ 2 * e (-(N : ℝ) * β)).im) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

private lemma half_ramanujanSum_eq (q N : ℕ) (hq : 3 ≤ q) :
    2 * ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q ∧ 2 * a < q),
          Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) =
      ramanujanSum q N := by
  set S := (Finset.range q).filter (fun a => Nat.Coprime a q)
  set S_lo := (Finset.range q).filter (fun a => Nat.Coprime a q ∧ 2 * a < q)
  set S_hi := (Finset.range q).filter (fun a => Nat.Coprime a q ∧ q < 2 * a)
  have hpart : S = S_lo ∪ S_hi := by
    ext a
    simp only [S, S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha, hcop⟩
      by_cases hlt : 2 * a < q
      · exact Or.inl ⟨ha, hcop, hlt⟩
      · right; refine ⟨ha, hcop, ?_⟩
        by_contra hle
        have heq : 2 * a = q := by omega
        have hdvd : a ∣ q := ⟨2, by linarith⟩
        have ha1 : a = 1 := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left hdvd] at hcop; exact hcop
        omega
    · rintro (⟨ha, hcop, _⟩ | ⟨ha, hcop, _⟩) <;> exact ⟨ha, hcop⟩
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2
    omega
  have hhi_eq : ∑ a ∈ S_hi, Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) =
      ∑ a ∈ S_lo, Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) := by
    refine Finset.sum_nbij (fun a => q - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_range] at ha ⊢
      exact ⟨by omega, (Nat.coprime_self_sub_left (le_of_lt ha.1)).mpr ha.2.1, by omega⟩
    · intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, S_hi, Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_coe, S_lo, Finset.mem_filter, Finset.mem_range] at hb
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        subst hb0
        have : q = 1 := by simpa using hb.2.1
        omega
      refine ⟨q - b, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, S_hi, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.coprime_self_sub_left (le_of_lt hb.1)).mpr hb.2.1, by omega⟩
    · intro a ha
      simp only [S_hi, Finset.mem_filter, Finset.mem_range] at ha
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have hsub : 2 * Real.pi * ((q - a : ℕ) : ℝ) * (N : ℝ) / (q : ℝ) =
          (N : ℝ) * (2 * Real.pi) - 2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (le_of_lt ha.1)]
        field_simp [hqne]
      rw [hsub, Real.cos_nat_mul_two_pi_sub]
  unfold ramanujanSum
  change 2 * ∑ a ∈ S_lo, Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) =
    ∑ a ∈ S, Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ))
  rw [hpart, Finset.sum_union hdisj, hhi_eq]
  ring

private lemma continuous_bulkDiff (n : ℕ) : Continuous (bulkDiff n) := by
  unfold bulkDiff bulkCosSum bulkSinSum; fun_prop

private lemma continuous_bulkEnergy (n : ℕ) : Continuous (bulkEnergy n) := by
  unfold bulkEnergy bulkCosSum bulkSinSum; fun_prop

private lemma measurableSet_secLow (n : ℕ) : MeasurableSet (secLow n) := by
  have heq : secLow n = secAnnulus n ∩ (bulkEnergy n) ⁻¹' Set.Iic (intermEnergy n) := rfl
  rw [heq]
  exact (measurableSet_secAnnulus n).inter
    (measurableSet_Iic.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_intermPeak (n : ℕ) : MeasurableSet (intermPeak n) := by
  have heq : intermPeak n =
      (secAnnulus n ∩ (bulkEnergy n) ⁻¹' Set.Ioc (lowEnergy n) (highEnergy n)) ∩
      (bulkEnergy n) ⁻¹' Set.Ioi (intermEnergy n) := by
    ext α
    simp only [intermPeak, secAnnulus, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc,
      Set.mem_Ioi, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact ((measurableSet_secAnnulus n).inter
    (measurableSet_Ioc.preimage (continuous_bulkEnergy n).measurable)).inter
    (measurableSet_Ioi.preimage (continuous_bulkEnergy n).measurable)

private lemma secLow_integral_isLittleO :
    (fun n : ℕ => ∫ α in secLow n, bulkDiff n α) =o[Filter.atTop]
      (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h2n_atTop : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact h.congr fun n => by push_cast; rfl
  have hdecay : Tendsto (fun n : ℕ => (2 : ℝ) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 8))
      Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp h2n_atTop).const_mul 2
    simpa [neg_div] using h
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 8) ≤ c := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdecay) c hc
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    have hd := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact le_of_lt hd
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hge
  set N := 2 * n
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsub_M2 : secLow n ⊆ secMajorArcs N := fun _ h => h.1.2
  have hsub_Icc : secLow n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := fun _ h => secAnnulus_subset_Icc n h.1
  have hvol_M2_fin : volume (secMajorArcs N) ≠ ⊤ := by
    have hfin : volume (secMajorArcs N) ≤
        ∑ q ∈ Finset.Icc 1 (secCutoff N),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            volume (secMajorArc N q a) := by
      unfold secMajorArcs
      exact le_trans (MeasureTheory.measure_biUnion_finset_le _ _)
        (Finset.sum_le_sum fun _ _ => MeasureTheory.measure_biUnion_finset_le _ _)
    refine ne_top_of_le_ne_top ?_ hfin
    exact ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ =>
      ENNReal.sum_lt_top.mpr fun _ _ => measure_Icc_lt_top)
  have hvol_le : (volume (secLow n)).toReal ≤ 2 * (secCutoff N : ℝ) ^ 3 / (N : ℝ) :=
    le_trans (ENNReal.toReal_mono hvol_M2_fin (measure_mono hsub_M2))
      (volume_secMajorArcs_toReal_le N (by omega))
  have hvol_fin : volume (secLow n) ≠ ⊤ := ne_top_of_le_ne_top hvol_M2_fin (measure_mono hsub_M2)
  have hbound : ‖∫ α in secLow n, bulkDiff n α‖ ≤ (volume (secLow n)).toReal * intermEnergy n := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (f := bulkDiff n) (μ := volume.restrict (secLow n))
    have h2 : ∫ α in secLow n, ‖bulkDiff n α‖ ≤ ∫ _α in secLow n, intermEnergy n := by
      refine MeasureTheory.setIntegral_mono_on
        ((continuous_bulkDiff n).norm.integrableOn_Icc.mono_set hsub_Icc)
        (integrableOn_const (hs := hvol_fin)) (measurableSet_secLow n) fun α hα => ?_
      rw [Real.norm_eq_abs]
      have habs : |bulkDiff n α| ≤ bulkEnergy n α := by
        unfold bulkDiff bulkEnergy
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (bulkCosSum n α), sq_nonneg (bulkSinSum n α)]
      exact le_trans habs hα.2
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def] at h2
    exact le_trans h1 h2
  have hQ3 : (secCutoff N : ℝ) ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 8) := by
    calc (secCutoff N : ℝ) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (secCutoff_le_rpow N) 3
      _ = (N : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hvol_rpow : (volume (secLow n)).toReal * intermEnergy n ≤
      (2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ) := by
    unfold intermEnergy
    have hrpow_id : (2 * (N : ℝ) ^ ((3 : ℝ) / 8) / (N : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 2) =
        2 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ) := by
      have h1 : (N : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 2) = (N : ℝ) ^ ((15 : ℝ) / 8) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have h2 : (N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ) = (N : ℝ) ^ ((7 : ℝ) / 8) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; norm_num
      have h3 : (N : ℝ) ^ ((15 : ℝ) / 8) = (N : ℝ) ^ ((7 : ℝ) / 8) * (N : ℝ) := by
        conv_rhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; norm_num
      rw [div_mul_eq_mul_div, mul_assoc, h1, h3, ← mul_assoc, mul_div_cancel_right₀ _ hNpos.ne', ← h2]
      ring
    calc (volume (secLow n)).toReal * (N : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (2 * (secCutoff N : ℝ) ^ 3 / (N : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 8) / (N : ℝ)) * (N : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)) (by positivity)
      _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ) := hrpow_id
  have hnormN : ‖((2 * n : ℕ) : ℝ)‖ = (N : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hnormN]
  exact le_trans hbound (le_trans hvol_rpow (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)))

private lemma outerWings_model_bound (n : ℕ) (hn : 2 ^ 15 ≤ n) :
    |∑ q ∈ Finset.Icc 1 (arcCutoff (2 * n)),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ α in secPiece (2 * n) q a,
          ((modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))) ^ 2 *
            e (-((2 * n : ℕ) : ℝ) * α)).re| ≤
      2 * Real.sqrt 2 * ((2 * n : ℕ) : ℝ) / Real.sqrt (arcCutoff (2 * n) : ℝ) := by
  set N := 2 * n
  have hN : 2 ^ 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ1_ge2 : 2 ≤ arcCutoff N := two_le_arcCutoff N hN
  have hQ1pos : (0 : ℝ) < (arcCutoff N : ℝ) := by positivity
  have hW1_pos : 0 < arcWidth N := by unfold arcWidth; positivity
  have hW2_lt : secWidth N < 1 / 2 := lt_trans (secWidth_lt_quarter N hN) (by norm_num)
  have hW1_le_W2 : arcWidth N ≤ secWidth N := arcWidth_le_secWidth N
  have hwing_int : ∫ β in Set.Icc (arcWidth N) (secWidth N), (1 : ℝ) / (4 * β ^ 2) ≤
      (N : ℝ) / (4 * (arcCutoff N : ℝ)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hW1_le_W2]
    have hderiv : ∀ x ∈ Set.uIcc (arcWidth N) (secWidth N),
        HasDerivAt (fun t : ℝ => -(1 : ℝ) / (4 * t)) ((1 : ℝ) / (4 * x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hW1_le_W2] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hW1_pos hx.1
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxpos.ne'
      have h2 := h1.const_mul (-(1 / 4 : ℝ))
      have heq1 : (fun t : ℝ => -(1 / 4 : ℝ) * t⁻¹) = (fun t : ℝ => -(1 : ℝ) / (4 * t)) := by
        ext t; ring
      have heq2 : -(1 / 4 : ℝ) * -(x ^ 2)⁻¹ = (1 : ℝ) / (4 * x ^ 2) := by ring
      rw [heq1, heq2] at h2
      exact h2
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (4 * t ^ 2)) (Set.uIcc (arcWidth N) (secWidth N)) := by
      intro x hx
      rw [Set.uIcc_of_le hW1_le_W2] at hx
      have hxne : 4 * x ^ 2 ≠ 0 := by have : 0 < x := lt_of_lt_of_le hW1_pos hx.1; positivity
      exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hxne).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    have h1 : -(1 : ℝ) / (4 * secWidth N) ≤ 0 := by
      have : 0 < 4 * secWidth N := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt this)
    have h2 : -( -(1 : ℝ) / (4 * arcWidth N)) = (N : ℝ) / (4 * (arcCutoff N : ℝ)) := by
      unfold arcWidth; field_simp [hNpos.ne', hQ1pos.ne']
    linarith
  have hterm : ∀ q ∈ Finset.Icc 1 (arcCutoff N),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        |∫ α in secPiece N q a,
            ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re| ≤
          (1 / (Nat.totient q : ℝ) ^ 2) * ((N : ℝ) / (2 * (arcCutoff N : ℝ))) := by
    intro q hq a ha
    simp only [Finset.mem_Icc] at hq
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hq_pos : 0 < q := by omega
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
    have hmu_le : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have hmu2_le : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (ArithmeticFunction.moebius q : ℝ), sq_abs (ArithmeticFunction.moebius q : ℝ)]
    set c := (a : ℝ) / (q : ℝ)
    have hsub := secPiece_subset_wings hq.1 hq.2 ha.1 ha.2
    have hcont_f : Continuous (fun α : ℝ => ((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re) := by
      unfold modelSum geomSum e; fun_prop
    have hpt : ∀ α ∈ Set.Icc (c - secWidth N) (c - arcWidth N) ∪ Set.Icc (c + arcWidth N) (c + secWidth N),
        |((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re| ≤
          (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)) := by
      intro α hα
      have hβ_ge : arcWidth N ≤ |α - c| := by
        rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hβ_le : |α - c| ≤ secWidth N := by
        rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hβ_pos : 0 < |α - c| := lt_of_lt_of_le hW1_pos hβ_ge
      have hβ_half : |α - c| ≤ 1 / 2 := le_trans hβ_le (le_of_lt hW2_lt)
      have hgeom := norm_geomSum_le_inv_two_abs N hβ_pos hβ_half
      have hnorm_re : |((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re| ≤
          ‖modelSum N q (α - c)‖ ^ 2 := by
        calc |((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re|
            ≤ ‖(modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)‖ := Complex.abs_re_le_norm _
          _ = ‖modelSum N q (α - c)‖ ^ 2 := by rw [norm_mul, norm_pow, norm_e, mul_one]
      have hmodel_sq : ‖modelSum N q (α - c)‖ ^ 2 ≤
          (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)) := by
        unfold modelSum
        rw [norm_mul, norm_div, mul_pow, div_pow, Complex.norm_intCast, Complex.norm_natCast,
          sq_abs]
        have hgeom_sq : ‖geomSum N (α - c)‖ ^ 2 ≤ 1 / (4 * (α - c) ^ 2) := by
          calc ‖geomSum N (α - c)‖ ^ 2 ≤ (1 / (2 * |α - c|)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hgeom 2
            _ = 1 / (4 * (α - c) ^ 2) := by rw [div_pow, one_pow, mul_pow, sq_abs]; ring
        exact mul_le_mul (div_le_div_of_nonneg_right hmu2_le (sq_nonneg _)) hgeom_sq
          (sq_nonneg _) (by positivity)
      exact le_trans hnorm_re hmodel_sq
    have hcont_l : ContinuousOn (fun α : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)))
        (Set.Icc (c - secWidth N) (c - arcWidth N)) := by
      intro x hx
      have hne : 4 * (x - c) ^ 2 ≠ 0 := by
        have hlt : x - c < 0 := by linarith [hx.2]
        exact ne_of_gt (by nlinarith)
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)) hne)).continuousWithinAt
    have hcont_r : ContinuousOn (fun α : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)))
        (Set.Icc (c + arcWidth N) (c + secWidth N)) := by
      intro x hx
      have hne : 4 * (x - c) ^ 2 ≠ 0 := by
        have hgt : 0 < x - c := by linarith [hx.1]
        exact ne_of_gt (by nlinarith)
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)) hne)).continuousWithinAt
    have hint_u : IntegrableOn (fun α : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)))
        (Set.Icc (c - secWidth N) (c - arcWidth N) ∪ Set.Icc (c + arcWidth N) (c + secWidth N)) volume :=
      (hcont_l.integrableOn_Icc).union (hcont_r.integrableOn_Icc)
    have hdisj_lr : Disjoint (Set.Icc (c - secWidth N) (c - arcWidth N))
        (Set.Icc (c + arcWidth N) (c + secWidth N)) := by
      rw [Set.disjoint_left]; intro x h1 h2; simp only [Set.mem_Icc] at h1 h2; linarith
    have hint_left : ∫ α in Set.Icc (c - secWidth N) (c - arcWidth N), (1 : ℝ) / (4 * (α - c) ^ 2) =
        ∫ β in Set.Icc (arcWidth N) (secWidth N), (1 : ℝ) / (4 * β ^ 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : c - secWidth N ≤ c - arcWidth N),
        ← intervalIntegral.integral_of_le hW1_le_W2]
      have h1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) c (a := c - secWidth N) (b := c - arcWidth N)
      have h1a : c - secWidth N - c = -secWidth N := by ring
      have h1b : c - arcWidth N - c = -arcWidth N := by ring
      rw [h1a, h1b] at h1
      rw [h1]
      have h2 := intervalIntegral.integral_comp_neg
        (f := fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (a := arcWidth N) (b := secWidth N)
      simp only [neg_sq] at h2
      exact h2.symm
    have hint_right : ∫ α in Set.Icc (c + arcWidth N) (c + secWidth N), (1 : ℝ) / (4 * (α - c) ^ 2) =
        ∫ β in Set.Icc (arcWidth N) (secWidth N), (1 : ℝ) / (4 * β ^ 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : c + arcWidth N ≤ c + secWidth N),
        ← intervalIntegral.integral_of_le hW1_le_W2]
      have h1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) c (a := c + arcWidth N) (b := c + secWidth N)
      have h1a : c + arcWidth N - c = arcWidth N := by ring
      have h1b : c + secWidth N - c = secWidth N := by ring
      rw [h1a, h1b] at h1
      exact h1
    calc |∫ α in secPiece N q a, ((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re|
        ≤ ∫ α in secPiece N q a, |((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (f := fun α => ((modelSum N q (α - c)) ^ 2 * e (-(N : ℝ) * α)).re)
            (μ := volume.restrict (secPiece N q a))
      _ ≤ ∫ α in secPiece N q a, (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)) :=
          MeasureTheory.setIntegral_mono_on
            ((hcont_f.abs).integrableOn_Icc.mono_set Set.inter_subset_left)
            (hint_u.mono_set hsub) (measurableSet_secPiece N q a) fun α hα => hpt α (hsub hα)
      _ ≤ ∫ α in (Set.Icc (c - secWidth N) (c - arcWidth N) ∪ Set.Icc (c + arcWidth N) (c + secWidth N)),
            (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2)) :=
          MeasureTheory.setIntegral_mono_set hint_u (Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
      _ = (∫ α in Set.Icc (c - secWidth N) (c - arcWidth N),
            (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2))) +
          (∫ α in Set.Icc (c + arcWidth N) (c + secWidth N),
            (1 / (Nat.totient q : ℝ) ^ 2) * (1 / (4 * (α - c) ^ 2))) :=
          MeasureTheory.setIntegral_union hdisj_lr measurableSet_Icc
            hcont_l.integrableOn_Icc hcont_r.integrableOn_Icc
      _ = (1 / (Nat.totient q : ℝ) ^ 2) *
            (2 * ∫ β in Set.Icc (arcWidth N) (secWidth N), (1 : ℝ) / (4 * β ^ 2)) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            hint_left, hint_right]
          ring
      _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (2 * ((N : ℝ) / (4 * (arcCutoff N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hwing_int]) (by positivity)
      _ = (1 / (Nat.totient q : ℝ) ^ 2) * ((N : ℝ) / (2 * (arcCutoff N : ℝ))) := by ring
  calc |∑ q ∈ Finset.Icc 1 (arcCutoff N),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ α in secPiece N q a,
              ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re|
      ≤ ∑ q ∈ Finset.Icc 1 (arcCutoff N),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            |∫ α in secPiece N q a,
              ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (arcCutoff N),
          ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (1 / (Nat.totient q : ℝ) ^ 2) * ((N : ℝ) / (2 * (arcCutoff N : ℝ))) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => hterm q hq a ha
    _ = ((N : ℝ) / (2 * (arcCutoff N : ℝ))) *
          ∑ q ∈ Finset.Icc 1 (arcCutoff N), (1 : ℝ) / (Nat.totient q : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_Icc] at hq
        have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
        have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
          rw [Nat.totient_eq_card_coprime]; congr 1; ext a; simp [Nat.coprime_comm]
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp [hphi_pos.ne']
    _ ≤ ((N : ℝ) / (2 * (arcCutoff N : ℝ))) *
          (Real.sqrt 2 * ∑ q ∈ Finset.Icc 1 (arcCutoff N), (1 : ℝ) / Real.sqrt (q : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Finset.mem_Icc] at hq
        have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
        have hle : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by
          exact_mod_cast nat_le_two_mul_totient_sq q hq.1
        have hsq := Real.sqrt_le_sqrt hle
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hphi_pos)] at hsq
        have hphi_ge : Real.sqrt (q : ℝ) / Real.sqrt 2 ≤ (Nat.totient q : ℝ) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
        have h1 := one_div_le_one_div_of_le (by positivity) hphi_ge
        have h2 : 1 / (Real.sqrt (q : ℝ) / Real.sqrt 2) = Real.sqrt 2 * (1 / Real.sqrt (q : ℝ)) := by
          field_simp [Real.sqrt_pos.mpr hqr_pos]
        linarith
    _ ≤ ((N : ℝ) / (2 * (arcCutoff N : ℝ))) * (Real.sqrt 2 * (2 * Real.sqrt (arcCutoff N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (arcCutoff N)) (Real.sqrt_nonneg _))
          (by positivity)
    _ ≤ 2 * Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ) := by
        have hsq : Real.sqrt (arcCutoff N : ℝ) * Real.sqrt (arcCutoff N : ℝ) = (arcCutoff N : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hsrpos : 0 < Real.sqrt (arcCutoff N : ℝ) := Real.sqrt_pos.mpr hQ1pos
        have heq : ((N : ℝ) / (2 * (arcCutoff N : ℝ))) * (Real.sqrt 2 * (2 * Real.sqrt (arcCutoff N : ℝ))) =
            Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ) := by
          field_simp [hQ1pos.ne', hsrpos.ne']
          nlinarith
        rw [heq]
        have hnn : 0 ≤ Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ) := by positivity
        calc Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ)
            ≤ 2 * (Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ)) := by linarith
          _ = 2 * Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ) := by ring

private lemma secondaryArcs_model_bound (n : ℕ) (hn : 2 ^ 15 ≤ n) :
    |∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ α in secPiece (2 * n) q a,
          ((modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))) ^ 2 *
            e (-((2 * n : ℕ) : ℝ) * α)).re| ≤
      ((2 * n : ℕ) : ℝ) *
        ∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
          ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
            |ramanujanSum q (2 * n)| := by
  set N := 2 * n
  have hN : 2 ^ 16 ≤ N := by omega
  have hW_nn : 0 ≤ secWidth N := secWidth_nonneg N
  have hW_lt : secWidth N < 1 / 2 := lt_trans (secWidth_lt_quarter N hN) (by norm_num)
  set I_c : ℂ := ∫ β in Set.Icc (-secWidth N) (secWidth N), (geomSum N β) ^ 2 * e (-(N : ℝ) * β)
  have hI_im : I_c.im = 0 := modelInnerIntegral_im_eq_zero N
  have hI_re_le : |I_c.re| ≤ (N : ℝ) := by
    have hcont : Continuous (fun β : ℝ => ‖geomSum N β‖ ^ 2) := by unfold geomSum e; fun_prop
    have hsub : Set.Icc (-secWidth N) (secWidth N) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      intro x hx; simp only [Set.mem_Icc] at hx ⊢; constructor <;> linarith
    calc |I_c.re| ≤ ‖I_c‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖(geomSum N β) ^ 2 * e (-(N : ℝ) * β)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ ^ 2 := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
          rw [norm_mul, norm_pow, norm_e, mul_one]
      _ ≤ ∫ β in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ‖geomSum N β‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hcont.integrableOn_Icc
            (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
      _ = (N : ℝ) := integral_norm_geomSum_sq_Icc N
  have hinner_eq : ∀ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ α in secPiece N q a,
          ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re =
      ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * ramanujanSum q N) * I_c.re := by
    intro q hq
    simp only [Finset.mem_Icc] at hq
    have hq_ge3 : 3 ≤ q := by have := two_le_arcCutoff N hN; omega
    have hfilt : ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in secPiece N q a,
            ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re =
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q ∧ 2 * a < q),
          ∫ β in Set.Icc (-secWidth N) (secWidth N),
            ((modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))).re := by
      have hsub_s : (Finset.range q).filter (fun a => Nat.Coprime a q ∧ 2 * a < q) ⊆
          (Finset.range q).filter (fun a => Nat.Coprime a q) := by
        intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
      rw [← Finset.sum_subset hsub_s]
      · refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        rw [secPiece_eq_secMajorArc hN (by omega) hq.2 ha.1 ha.2.1 ha.2.2]
        unfold secMajorArc
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - secWidth N ≤ (a : ℝ) / (q : ℝ) + secWidth N),
          ← intervalIntegral.integral_of_le (by linarith : -secWidth N ≤ secWidth N)]
        have hsh := intervalIntegral.integral_comp_add_left
          (f := fun α : ℝ => ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re)
          ((a : ℝ) / (q : ℝ)) (a := -secWidth N) (b := secWidth N)
        have h1 : (a : ℝ) / (q : ℝ) + -secWidth N = (a : ℝ) / (q : ℝ) - secWidth N := by ring
        rw [h1] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun β _ => ?_
        congr 2; congr 1; ring
      · intro a ha hnot
        simp only [Finset.mem_filter, Finset.mem_range] at ha hnot
        have h2a : q ≤ 2 * a := by omega
        rw [secPiece_eq_empty_of_ge hN (by omega) hq.2 ha.2 h2a, MeasureTheory.setIntegral_empty]
    rw [hfilt]
    have hfactor : ∀ a : ℕ,
        ∫ β in Set.Icc (-secWidth N) (secWidth N),
          ((modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))).re =
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) * I_c.re := by
      intro a
      have hcont : Continuous (fun β : ℝ =>
          (modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by
        unfold modelSum geomSum e; fun_prop
      have hre_comm :
          ∫ β in Set.Icc (-secWidth N) (secWidth N),
            ((modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))).re =
          (∫ β in Set.Icc (-secWidth N) (secWidth N),
            (modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))).re := by
        simpa using (Complex.reCLM.integral_comp_comm hcont.integrableOn_Icc)
      rw [hre_comm]
      have hpull : ∫ β in Set.Icc (-secWidth N) (secWidth N),
            (modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
          (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) * I_c := by
        have hpt : ∀ β : ℝ,
            (modelSum N q β) ^ 2 * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
            ((((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ)))) * ((geomSum N β) ^ 2 * e (-(N : ℝ) * β)) := by
          intro β
          unfold modelSum
          have hesp : e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) * e (-(N : ℝ) * β) := by
            rw [← e_add]; congr 1; ring
          rw [hesp, mul_pow, div_pow]
          push_cast; ring
        simp_rw [hpt]
        rw [MeasureTheory.integral_const_mul]
      rw [hpull, mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, hI_im, mul_zero, sub_zero]
      have he_re : (e (-(N : ℝ) * ((a : ℝ) / (q : ℝ)))).re =
          Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) := by
        unfold e
        have harg : 2 * Real.pi * Complex.I * ((-(N : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
            ((-(2 * Real.pi * (a : ℝ) * (N : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [he_re]
      ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hhalf := half_ramanujanSum_eq q N hq_ge3
    rw [← hhalf]
    ring
  rw [Finset.sum_congr rfl hinner_eq]
  calc |∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
          ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
            ((1 / 2 : ℝ) * ramanujanSum q N) * I_c.re|
      ≤ ∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
          |((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
            ((1 / 2 : ℝ) * ramanujanSum q N) * I_c.re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
          (N : ℝ) * (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
            |ramanujanSum q N|) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : (1 / 2 : ℝ) * |ramanujanSum q N| * |I_c.re| ≤ (N : ℝ) * |ramanujanSum q N| := by
          nlinarith [abs_nonneg (ramanujanSum q N), abs_nonneg I_c.re]
        have h2 : 0 ≤ (ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 := by positivity
        nlinarith
    _ = (N : ℝ) * ∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
          ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
            |ramanujanSum q N| := by rw [← Finset.mul_sum]

private lemma bulkSum_sub_modelSum_bound (h1 : H1) {C : ℝ}
    (hC : ∀ N : ℕ, 2 ≤ N →
      ∀ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt N))),
        ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∀ x ∈ Finset.Icc 1 N,
            |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
                ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤
              C * (N : ℝ) ^ ((17 : ℝ) / 32))
    (n : ℕ) (hn : 2 ^ 15 ≤ n)
    (q : ℕ) (hq : q ∈ Finset.Icc 1 (secCutoff (2 * n)))
    (a : ℕ) (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q))
    (α : ℝ) (hα : α ∈ secMajorArc (2 * n) q a) :
    ‖bulkSum n α - modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))‖ ≤
      (8 * (max C 0 + 1) + 16) * ((2 * n : ℕ) : ℝ) ^ ((25 : ℝ) / 32) := by
  set C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  have hC_le : C ≤ C₀ := le_max_left C 0
  set N := 2 * n
  have hN2 : 2 ≤ N := by omega
  have hN16 : 2 ^ 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  simp only [Finset.mem_Icc] at hq
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hα_eq : α = (a : ℝ) / (q : ℝ) + β := by ring
  have hβ_le : |β| ≤ secWidth N := by
    simp only [secMajorArc, Set.mem_Icc] at hα
    rw [abs_le]; constructor <;> linarith
  have hB : 0 ≤ C₀ * (N : ℝ) ^ ((17 : ℝ) / 32) := by positivity
  have hcheb : ∀ x ∈ Finset.Icc 1 N,
      ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
            ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤
          C₀ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    intro x hx r hr
    exact le_trans (hC N hN2 q (Finset.mem_Icc.mpr hq) r hr x hx)
      (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have habel := h1 N q a hN2 hq.1 ha.1 ha.2 β (C₀ * (N : ℝ) ^ ((17 : ℝ) / 32)) hB hcheb
  have habel' : ‖expSum N α - modelSum N q β‖ ≤
      (1 + 2 * Real.pi * (N : ℝ) * |β|) *
        ((Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((17 : ℝ) / 32)) + (q : ℝ) * Real.log (N : ℝ)) := by
    unfold expSum modelSum geomSum e
    rw [hα_eq]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using habel
  have hNβ : (N : ℝ) * |β| ≤ (secCutoff N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hβ_le (le_of_lt hNpos)
    have h2 : (N : ℝ) * secWidth N = (secCutoff N : ℝ) := by
      unfold secWidth; field_simp [hNpos.ne']
    linarith
  have hQ2_ge1 : (1 : ℝ) ≤ (secCutoff N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 2)
      (le_trans (two_le_arcCutoff N hN16) (arcCutoff_le_secCutoff N))
  have hfac1 : 1 + 2 * Real.pi * (N : ℝ) * |β| ≤ 8 * (secCutoff N : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hmul : 2 * Real.pi * (N : ℝ) * |β| ≤ 2 * Real.pi * (secCutoff N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hNβ (by positivity : 0 ≤ 2 * Real.pi)
      linarith
    nlinarith
  have hphi_le : (Nat.totient q : ℝ) ≤ (secCutoff N : ℝ) := by
    exact_mod_cast le_trans (Nat.totient_le q) hq.2
  have hq_le : (q : ℝ) ≤ (secCutoff N : ℝ) := by exact_mod_cast hq.2
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have h2 := log_le_four_rpow_quarter (x := (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N))
    have h3 : 4 * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((17 : ℝ) / 32) := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 32) := by
        have h216 : ((2 : ℝ) ^ (16 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN16
        have hr := Real.rpow_le_rpow (by positivity) h216 (by norm_num : (0 : ℝ) ≤ 9 / 32)
        have hpow : (((2 : ℝ) ^ (16 : ℕ)) ^ ((9 : ℝ) / 32)) = (2 : ℝ) ^ ((9 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [hpow] at hr
        have h2ge : (4 : ℝ) ≤ (2 : ℝ) ^ ((9 : ℝ) / 2) := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith
      have hadd : (N : ℝ) ^ ((9 : ℝ) / 32) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((17 : ℝ) / 32) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 4)]
    linarith
  have hfac2 : (Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((17 : ℝ) / 32)) + (q : ℝ) * Real.log (N : ℝ) ≤
      (secCutoff N : ℝ) * (C₀ + 1) * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have h1 := mul_le_mul_of_nonneg_right hphi_le (by positivity : 0 ≤ C₀ * (N : ℝ) ^ ((17 : ℝ) / 32))
    have h2 := mul_le_mul hq_le hlog_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (by positivity)
    linarith
  have hQ2_sq : (secCutoff N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (secCutoff N : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (secCutoff_le_rpow N) 2
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have habel_fin : ‖expSum N α - modelSum N q β‖ ≤ 8 * (C₀ + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by
    have hprod : (1 + 2 * Real.pi * (N : ℝ) * |β|) *
          ((Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((17 : ℝ) / 32)) + (q : ℝ) * Real.log (N : ℝ)) ≤
        (8 * (secCutoff N : ℝ)) * ((secCutoff N : ℝ) * (C₀ + 1) * (N : ℝ) ^ ((17 : ℝ) / 32)) :=
      mul_le_mul hfac1 hfac2 (by
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        positivity) (by positivity)
    have hadd : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((17 : ℝ) / 32) = (N : ℝ) ^ ((25 : ℝ) / 32) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc ‖expSum N α - modelSum N q β‖
        ≤ (8 * (secCutoff N : ℝ)) * ((secCutoff N : ℝ) * (C₀ + 1) * (N : ℝ) ^ ((17 : ℝ) / 32)) :=
          le_trans habel' hprod
      _ = 8 * (C₀ + 1) * ((secCutoff N : ℝ) ^ 2 * (N : ℝ) ^ ((17 : ℝ) / 32)) := by ring
      _ ≤ 8 * (C₀ + 1) * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((17 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hQ2_sq (by positivity)) (by positivity)
      _ = 8 * (C₀ + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by rw [hadd]
  have hstrip : ‖bulkSum n α - expSum N α‖ ≤ 16 * (N : ℝ) ^ ((25 : ℝ) / 32) := by
    rw [norm_sub_rev]
    have hs := norm_expSum_sub_bulkSum_le n hn α
    have hlog4 := log_le_four_rpow_quarter (x := (N : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N))
    have hmul : 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 16 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have hsr : Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hlog4 (by positivity : 0 ≤ 4 * Real.sqrt (N : ℝ))
      linarith
    have hrpow_le : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((25 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    linarith
  have htri : ‖bulkSum n α - modelSum N q β‖ ≤
      ‖bulkSum n α - expSum N α‖ + ‖expSum N α - modelSum N q β‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (bulkSum n α - expSum N α) (expSum N α - modelSum N q β)
  have hKeq : (8 * (C₀ + 1) + 16) * (N : ℝ) ^ ((25 : ℝ) / 32) =
      16 * (N : ℝ) ^ ((25 : ℝ) / 32) + 8 * (C₀ + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by ring
  linarith

private lemma secSuper_eventually_empty {K : ℝ} (hK_pos : 0 < K)
    (happrox : ∀ n : ℕ, 2 ^ 15 ≤ n →
      ∀ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∀ α ∈ secMajorArc (2 * n) q a,
            ‖bulkSum n α - modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))‖ ≤
              K * ((2 * n : ℕ) : ℝ) ^ ((25 : ℝ) / 32)) :
    ∀ᶠ n : ℕ in Filter.atTop, secSuper n = ∅ := by
  have h2n_atTop : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact h.congr fun n => by push_cast; rfl
  have hdecay : Tendsto (fun n : ℕ =>
      (2 + K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 64)) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp h2n_atTop).const_mul (2 + K)
    simpa [neg_div] using h
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (2 + K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 64) ≤ 1 := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdecay) 1 zero_lt_one
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    have hd := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact le_of_lt hd
  filter_upwards [hev, Filter.eventually_ge_atTop (2 ^ 15)] with n hn hge
  set N := 2 * n
  have hN16 : 2 ^ 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  ext α
  simp only [secSuper, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hα
  rw [secAnnulus_eq_biUnion n] at hα
  simp only [Set.mem_iUnion] at hα
  obtain ⟨q, hq, a, ha, hαp⟩ := hα
  simp only [Finset.mem_Icc] at hq
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have herr := happrox n hge q (Finset.mem_Icc.mpr hq) a
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha.1, ha.2⟩) α hαp.1
  have hmodel_le : ‖modelSum N q β‖ ≤ 2 * (N : ℝ) ^ ((62 : ℝ) / 64) := by
    have hmu_le : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    unfold modelSum
    rw [norm_mul, norm_div, Complex.norm_natCast]
    by_cases hqQ1 : q ≤ arcCutoff N
    · have hwings := secPiece_subset_wings hq.1 hqQ1 ha.1 ha.2 hαp
      have hW1_pos : 0 < arcWidth N := by
        have := two_le_arcCutoff N hN16; unfold arcWidth; positivity
      have hβ_ge : arcWidth N ≤ |β| := by
        dsimp only [β]
        rcases hwings with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hβ_le : |β| ≤ secWidth N := by
        have h1 := hαp.1
        simp only [secMajorArc, Set.mem_Icc] at h1
        dsimp only [β]
        rw [abs_le]; constructor <;> linarith
      have hgeom := norm_geomSum_le_inv_two_abs N (lt_of_lt_of_le hW1_pos hβ_ge)
        (le_trans hβ_le (le_of_lt (lt_trans (secWidth_lt_quarter N hN16) (by norm_num))))
      have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
      have hinv_le : 1 / (2 * |β|) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) := by
        have h1 : 1 / (2 * |β|) ≤ 1 / (2 * arcWidth N) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 1 / (2 * arcWidth N) = (N : ℝ) / (2 * (arcCutoff N : ℝ)) := by
          unfold arcWidth; field_simp [hNpos.ne']
        have hQ1_ge := half_rpow_le_arcCutoff N hN16
        have h3 : (N : ℝ) / (2 * (arcCutoff N : ℝ)) ≤ (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 16)) :=
          div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) (by linarith)
        have h4 : (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 16)) = (N : ℝ) ^ ((15 : ℝ) / 16) := by
          conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_sub hNpos]; norm_num
        linarith
      have hpow_le : (N : ℝ) ^ ((15 : ℝ) / 16) ≤ (N : ℝ) ^ ((62 : ℝ) / 64) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      calc ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * ‖geomSum N β‖
          ≤ (1 / 1) * (N : ℝ) ^ ((15 : ℝ) / 16) :=
            mul_le_mul (div_le_div₀ (by norm_num) hmu_le zero_lt_one hphi1)
              (le_trans hgeom hinv_le) (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (N : ℝ) ^ ((62 : ℝ) / 64) := by linarith [Real.rpow_pos_of_pos hNpos ((62 : ℝ) / 64)]
    · have hq_gt : arcCutoff N < q := lt_of_not_ge hqQ1
      have hq_tot : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by
        exact_mod_cast nat_le_two_mul_totient_sq q hq.1
      have hQ1_ge := half_rpow_le_arcCutoff N hN16
      have hq_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (q : ℝ) :=
        le_trans hQ1_ge (by exact_mod_cast le_of_lt hq_gt)
      have hphi_sq : ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 ≤ (Nat.totient q : ℝ) ^ 2 := by
        have hpow2 : ((N : ℝ) ^ ((1 : ℝ) / 32)) ^ (2 : ℕ) = (N : ℝ) ^ ((1 : ℝ) / 16) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 = (1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 16) := by
          rw [mul_pow, hpow2]; norm_num
        rw [h1]; linarith
      have hphi_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 32) ≤ (Nat.totient q : ℝ) := by
        nlinarith [hphi_pos, Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 32)]
      have hdiv : (N : ℝ) / (Nat.totient q : ℝ) ≤ 2 * (N : ℝ) ^ ((62 : ℝ) / 64) := by
        have h1 : (N : ℝ) / (Nat.totient q : ℝ) ≤ (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 32)) :=
          div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) hphi_ge
        have h2 : (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 32)) = 2 * (N : ℝ) ^ ((62 : ℝ) / 64) := by
          have hr : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 32) = (N : ℝ) ^ ((62 : ℝ) / 64) := by
            conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_sub hNpos]; norm_num
          calc (N : ℝ) / ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 32))
              = 2 * ((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 32)) := by ring
            _ = 2 * (N : ℝ) ^ ((62 : ℝ) / 64) := by rw [hr]
        linarith
      calc ‖(ArithmeticFunction.moebius q : ℂ)‖ / (Nat.totient q : ℝ) * ‖geomSum N β‖
          ≤ (1 / (Nat.totient q : ℝ)) * (N : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right hmu_le (le_of_lt hphi_pos))
              (norm_geomSum_le_nat N β) (norm_nonneg _) (by positivity)
        _ = (N : ℝ) / (Nat.totient q : ℝ) := by ring
        _ ≤ 2 * (N : ℝ) ^ ((62 : ℝ) / 64) := hdiv
  have hbulk_le : ‖bulkSum n α‖ ≤ (N : ℝ) ^ ((63 : ℝ) / 64) := by
    have htri : ‖bulkSum n α‖ ≤ ‖modelSum N q β‖ + ‖bulkSum n α - modelSum N q β‖ := by
      simpa [add_sub_cancel] using norm_add_le (modelSum N q β) (bulkSum n α - modelSum N q β)
    have herr_le : (N : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) ^ ((62 : ℝ) / 64) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hsum : ‖bulkSum n α‖ ≤ (2 + K) * (N : ℝ) ^ ((62 : ℝ) / 64) := by nlinarith
    have hprod : (2 + K) * (N : ℝ) ^ ((62 : ℝ) / 64) =
        ((2 + K) * (N : ℝ) ^ (-(1 : ℝ) / 64)) * (N : ℝ) ^ ((63 : ℝ) / 64) := by
      rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
    rw [hprod] at hsum
    exact le_trans hsum (by nlinarith [Real.rpow_pos_of_pos hNpos ((63 : ℝ) / 64)])
  rw [bulkEnergy_eq_norm_sq n α]
  unfold highEnergy
  calc ‖bulkSum n α‖ ^ 2 ≤ ((N : ℝ) ^ ((63 : ℝ) / 64)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) hbulk_le 2
    _ = (N : ℝ) ^ ((63 : ℝ) / 32) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

private lemma secAnnulus_err_bound {K : ℝ} (hK_pos : 0 < K)
    (happrox : ∀ n : ℕ, 2 ^ 15 ≤ n →
      ∀ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∀ α ∈ secMajorArc (2 * n) q a,
            ‖bulkSum n α - modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))‖ ≤
              K * ((2 * n : ℕ) : ℝ) ^ ((25 : ℝ) / 32))
    (n : ℕ) (hge : 2 ^ 15 ≤ n) :
    |∑ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ((∫ α in secPiece (2 * n) q a, bulkDiff n α) -
         (∫ α in secPiece (2 * n) q a,
           ((modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))) ^ 2 *
             e (-((2 * n : ℕ) : ℝ) * α)).re))| ≤
      ((2 * K ^ 2) * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 16) +
       (2 * Real.sqrt 2 * K) * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 32)) * ((2 * n : ℕ) : ℝ) := by
  set N := 2 * n
  have hN16 : 2 ^ 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set modelTerm : ℕ → ℕ → ℝ := fun q a =>
    ∫ α in secPiece N q a, ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re
  set errTerm : ℕ → ℕ → ℝ := fun q a =>
    (∫ α in secPiece N q a, bulkDiff n α) - modelTerm q a
  have herr_piece : ∀ q ∈ Finset.Icc 1 (secCutoff N),
      ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        |errTerm q a| ≤
          (2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
          2 * (1 / (Nat.totient q : ℝ)) * Real.sqrt (2 * (secCutoff N : ℝ)) *
            (K * (N : ℝ) ^ ((25 : ℝ) / 32)) := by
    intro q hq a ha
    simp only [Finset.mem_Icc] at hq
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    set c_aq : ℝ := (a : ℝ) / (q : ℝ)
    have hcont_b : Continuous (bulkDiff n) := continuous_bulkDiff n
    have hcont_m : Continuous (fun α : ℝ => ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re) := by
      unfold modelSum geomSum e; fun_prop
    have hsub_eq : errTerm q a =
        ∫ α in secPiece N q a,
          (bulkDiff n α - ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re) := by
      dsimp only [errTerm, modelTerm]
      have hi_b : IntegrableOn (bulkDiff n) (secPiece N q a) volume :=
        hcont_b.integrableOn_Icc.mono_set Set.inter_subset_left
      have hi_m : IntegrableOn (fun α : ℝ => ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re)
          (secPiece N q a) volume :=
        hcont_m.integrableOn_Icc.mono_set Set.inter_subset_left
      exact (MeasureTheory.integral_sub hi_b hi_m).symm
    rw [hsub_eq]
    have hpt : ∀ α ∈ secPiece N q a,
        |bulkDiff n α - ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re| ≤
          (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
          2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
            (K * (N : ℝ) ^ ((25 : ℝ) / 32)) := by
      intro α hα
      rw [bulkDiff_eq_re n α]
      have hdiff_re : |((bulkSum n α) ^ 2 * e (-(N : ℝ) * α)).re -
            ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re| ≤
          ‖bulkSum n α - modelSum N q (α - c_aq)‖ ^ 2 +
            2 * ‖modelSum N q (α - c_aq)‖ * ‖bulkSum n α - modelSum N q (α - c_aq)‖ := by
        set Z := bulkSum n α
        set W := modelSum N q (α - c_aq)
        have hsub_c : ((Z ^ 2 * e (-(N : ℝ) * α)).re - (W ^ 2 * e (-(N : ℝ) * α)).re) =
            (((Z - W) ^ 2 + 2 * W * (Z - W)) * e (-(N : ℝ) * α)).re := by
          have : Z ^ 2 * e (-(N : ℝ) * α) - W ^ 2 * e (-(N : ℝ) * α) =
              ((Z - W) ^ 2 + 2 * W * (Z - W)) * e (-(N : ℝ) * α) := by ring
          rw [← Complex.sub_re, this]
        rw [hsub_c]
        calc |(((Z - W) ^ 2 + 2 * W * (Z - W)) * e (-(N : ℝ) * α)).re|
            ≤ ‖((Z - W) ^ 2 + 2 * W * (Z - W)) * e (-(N : ℝ) * α)‖ := Complex.abs_re_le_norm _
          _ = ‖(Z - W) ^ 2 + 2 * W * (Z - W)‖ := by rw [norm_mul, norm_e, mul_one]
          _ ≤ ‖(Z - W) ^ 2‖ + ‖2 * W * (Z - W)‖ := norm_add_le _ _
          _ = ‖Z - W‖ ^ 2 + 2 * ‖W‖ * ‖Z - W‖ := by
              rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]
      have he := happrox n hge q (Finset.mem_Icc.mpr hq) a
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha.1, ha.2⟩) α hα.1
      have hmu_le : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hW_le : ‖modelSum N q (α - c_aq)‖ ≤ (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ := by
        unfold modelSum
        rw [norm_mul, norm_div, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hmu_le (le_of_lt hphi_pos)) (norm_nonneg _)
      have hsq_e : ‖bulkSum n α - modelSum N q (α - c_aq)‖ ^ 2 ≤
          (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) he 2
      have hcross : 2 * ‖modelSum N q (α - c_aq)‖ * ‖bulkSum n α - modelSum N q (α - c_aq)‖ ≤
          2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
            (K * (N : ℝ) ^ ((25 : ℝ) / 32)) := by
        have := mul_le_mul hW_le he (norm_nonneg _) (by positivity)
        linarith
      linarith
    have hcont_rhs : Continuous (fun α : ℝ =>
        (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
        2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
          (K * (N : ℝ) ^ ((25 : ℝ) / 32))) := by
      unfold geomSum e; fun_prop
    have hgeom_shift : ∫ α in secMajorArc N q a, ‖geomSum N (α - c_aq)‖ =
        ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ := by
      unfold secMajorArc
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [secWidth_nonneg N] : c_aq - secWidth N ≤ c_aq + secWidth N),
        ← intervalIntegral.integral_of_le (by linarith [secWidth_nonneg N] : -secWidth N ≤ secWidth N)]
      have hsh := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => ‖geomSum N β‖) c_aq (a := c_aq - secWidth N) (b := c_aq + secWidth N)
      have h1 : c_aq - secWidth N - c_aq = -secWidth N := by ring
      have h2 : c_aq + secWidth N - c_aq = secWidth N := by ring
      rw [h1, h2] at hsh
      exact hsh
    have hconst_arc : ∫ _α in secMajorArc N q a, (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 =
        (2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 := by
      unfold secMajorArc
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [secWidth_nonneg N])]
      ring
    calc |∫ α in secPiece N q a,
            (bulkDiff n α - ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re)|
        ≤ ∫ α in secPiece N q a,
            |bulkDiff n α - ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (f := fun α => bulkDiff n α - ((modelSum N q (α - c_aq)) ^ 2 * e (-(N : ℝ) * α)).re)
            (μ := volume.restrict (secPiece N q a))
      _ ≤ ∫ α in secPiece N q a,
            ((K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
             2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
               (K * (N : ℝ) ^ ((25 : ℝ) / 32))) :=
          MeasureTheory.setIntegral_mono_on
            ((hcont_b.sub hcont_m).abs.integrableOn_Icc.mono_set Set.inter_subset_left)
            (hcont_rhs.integrableOn_Icc.mono_set Set.inter_subset_left)
            (measurableSet_secPiece N q a) hpt
      _ ≤ ∫ α in secMajorArc N q a,
            ((K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
             2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
               (K * (N : ℝ) ^ ((25 : ℝ) / 32))) :=
          MeasureTheory.setIntegral_mono_set hcont_rhs.integrableOn_Icc
            (Eventually.of_forall fun _ => by positivity) Set.inter_subset_left.eventuallyLE
      _ = (2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
            2 * (1 / (Nat.totient q : ℝ)) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) *
              ∫ β in Set.Icc (-secWidth N) (secWidth N), ‖geomSum N β‖ := by
          have hcont_g : Continuous (fun α : ℝ => ‖geomSum N (α - c_aq)‖) := by
            unfold geomSum e; fun_prop
          have hrew : (fun α : ℝ =>
              2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
                (K * (N : ℝ) ^ ((25 : ℝ) / 32))) =
              (fun α : ℝ => (2 * (1 / (Nat.totient q : ℝ)) * (K * (N : ℝ) ^ ((25 : ℝ) / 32))) *
                ‖geomSum N (α - c_aq)‖) := by ext α; ring
          have hi_c : IntegrableOn (fun _α : ℝ => (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2)
              (secMajorArc N q a) volume := continuous_const.integrableOn_Icc
          have hi_g : IntegrableOn (fun α : ℝ =>
              2 * (1 / (Nat.totient q : ℝ)) * ‖geomSum N (α - c_aq)‖ *
                (K * (N : ℝ) ^ ((25 : ℝ) / 32))) (secMajorArc N q a) volume :=
            ((continuous_const.mul hcont_g).mul continuous_const).integrableOn_Icc
          rw [MeasureTheory.integral_add hi_c hi_g,
            hconst_arc, hrew, MeasureTheory.integral_const_mul, hgeom_shift]
      _ ≤ (2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
            2 * (1 / (Nat.totient q : ℝ)) * Real.sqrt (2 * (secCutoff N : ℝ)) *
              (K * (N : ℝ) ^ ((25 : ℝ) / 32)) := by
          have hg := integral_norm_geomSum_Icc_le N hN16
          have hmul := mul_le_mul_of_nonneg_left hg
            (by positivity : 0 ≤ 2 * (1 / (Nat.totient q : ℝ)) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)))
          linarith
  have h1 : |∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), errTerm q a| ≤
      ∑ q ∈ Finset.Icc 1 (secCutoff N),
        ((Nat.totient q : ℝ) * ((2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2) +
         2 * Real.sqrt (2 * (secCutoff N : ℝ)) * (K * (N : ℝ) ^ ((25 : ℝ) / 32))) := by
    calc |∑ q ∈ Finset.Icc 1 (secCutoff N),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), errTerm q a|
        ≤ ∑ q ∈ Finset.Icc 1 (secCutoff N),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), |errTerm q a| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ q ∈ Finset.Icc 1 (secCutoff N),
            ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ((2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2 +
               2 * (1 / (Nat.totient q : ℝ)) * Real.sqrt (2 * (secCutoff N : ℝ)) *
                 (K * (N : ℝ) ^ ((25 : ℝ) / 32))) :=
          Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => herr_piece q hq a ha
      _ = ∑ q ∈ Finset.Icc 1 (secCutoff N),
            ((Nat.totient q : ℝ) * ((2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2) +
             2 * Real.sqrt (2 * (secCutoff N : ℝ)) * (K * (N : ℝ) ^ ((25 : ℝ) / 32))) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          simp only [Finset.mem_Icc] at hq
          have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
          have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
            rw [Nat.totient_eq_card_coprime]; congr 1; ext a; simp [Nat.coprime_comm]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          field_simp [hphi_pos.ne']
  rw [Finset.sum_add_distrib] at h1
  have hpartA : ∑ q ∈ Finset.Icc 1 (secCutoff N),
        (Nat.totient q : ℝ) * ((2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2) ≤
      (2 * K ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 16) * (N : ℝ) := by
    rw [← Finset.sum_mul]
    have hsum_phi : ∑ q ∈ Finset.Icc 1 (secCutoff N), (Nat.totient q : ℝ) ≤ (secCutoff N : ℝ) ^ 2 := by
      calc ∑ q ∈ Finset.Icc 1 (secCutoff N), (Nat.totient q : ℝ)
          ≤ ∑ _q ∈ Finset.Icc 1 (secCutoff N), (secCutoff N : ℝ) :=
            Finset.sum_le_sum fun q hq => by
              simp only [Finset.mem_Icc] at hq
              exact_mod_cast le_trans (Nat.totient_le q) hq.2
        _ = (secCutoff N : ℝ) ^ 2 := by simp [sq]
    have hQ3 : (secCutoff N : ℝ) ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 8) := by
      calc (secCutoff N : ℝ) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (secCutoff_le_rpow N) 3
        _ = (N : ℝ) ^ ((3 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hsq_rpow : ((N : ℝ) ^ ((25 : ℝ) / 32)) ^ (2 : ℕ) = (N : ℝ) ^ ((25 : ℝ) / 16) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hcomb : (N : ℝ) ^ ((3 : ℝ) / 8) / (N : ℝ) * (N : ℝ) ^ ((25 : ℝ) / 16) =
        (N : ℝ) ^ (-(1 : ℝ) / 16) * (N : ℝ) := by
      have ha : (N : ℝ) ^ ((3 : ℝ) / 8) * (N : ℝ) ^ ((25 : ℝ) / 16) = (N : ℝ) ^ ((31 : ℝ) / 16) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hb : (N : ℝ) ^ ((31 : ℝ) / 16) = (N : ℝ) ^ ((15 : ℝ) / 16) * (N : ℝ) := by
        conv_rhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; norm_num
      have hc : (N : ℝ) ^ (-(1 : ℝ) / 16) * (N : ℝ) = (N : ℝ) ^ ((15 : ℝ) / 16) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]; norm_num
      rw [div_mul_eq_mul_div, ha, hb, mul_div_cancel_right₀ _ hNpos.ne', hc]
    calc (∑ q ∈ Finset.Icc 1 (secCutoff N), (Nat.totient q : ℝ)) *
            ((2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2)
        ≤ (secCutoff N : ℝ) ^ 2 * ((2 * secWidth N) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_phi (by have := secWidth_nonneg N; positivity)
      _ = 2 * K ^ 2 * ((secCutoff N : ℝ) ^ 3 / (N : ℝ) * ((N : ℝ) ^ ((25 : ℝ) / 32)) ^ (2 : ℕ)) := by
          unfold secWidth; ring
      _ ≤ 2 * K ^ 2 * ((N : ℝ) ^ ((3 : ℝ) / 8) / (N : ℝ) * (N : ℝ) ^ ((25 : ℝ) / 16)) := by
          rw [hsq_rpow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ3 (le_of_lt hNpos)) (by positivity))
            (by positivity)
      _ = (2 * K ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 16) * (N : ℝ) := by rw [hcomb]; ring
  have hpartB : ∑ _q ∈ Finset.Icc 1 (secCutoff N),
        2 * Real.sqrt (2 * (secCutoff N : ℝ)) * (K * (N : ℝ) ^ ((25 : ℝ) / 32)) ≤
      (2 * Real.sqrt 2 * K) * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hcard_eq : ((secCutoff N + 1 - 1 : ℕ) : ℝ) = (secCutoff N : ℝ) := by simp
    rw [hcard_eq, Real.sqrt_mul (by norm_num)]
    have hQ32 : (secCutoff N : ℝ) * Real.sqrt (secCutoff N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 16) := by
      rw [Real.sqrt_eq_rpow]
      have hq1 : (secCutoff N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := secCutoff_le_rpow N
      have hq2 : (secCutoff N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
        calc (secCutoff N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hq1 (by norm_num)
          _ = (N : ℝ) ^ ((1 : ℝ) / 16) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      calc (secCutoff N : ℝ) * (secCutoff N : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 16) :=
            mul_le_mul hq1 hq2 (by positivity) (by positivity)
        _ = (N : ℝ) ^ ((3 : ℝ) / 16) := by rw [← Real.rpow_add hNpos]; norm_num
    have hcomb : (N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((25 : ℝ) / 32) =
        (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      conv_rhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    calc (secCutoff N : ℝ) * (2 * (Real.sqrt 2 * Real.sqrt (secCutoff N : ℝ)) *
            (K * (N : ℝ) ^ ((25 : ℝ) / 32)))
        = (2 * Real.sqrt 2 * K) *
            (((secCutoff N : ℝ) * Real.sqrt (secCutoff N : ℝ)) * (N : ℝ) ^ ((25 : ℝ) / 32)) := by ring
      _ ≤ (2 * Real.sqrt 2 * K) * ((N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((25 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hQ32 (by positivity)) (by positivity)
      _ = (2 * Real.sqrt 2 * K) * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := by rw [hcomb]; ring
  linarith

private lemma secAnnulus_integral_isLittleO (h2 : H2) {K : ℝ} (hK_pos : 0 < K)
    (happrox : ∀ n : ℕ, 2 ^ 15 ≤ n →
      ∀ q ∈ Finset.Icc 1 (secCutoff (2 * n)),
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∀ α ∈ secMajorArc (2 * n) q a,
            ‖bulkSum n α - modelSum (2 * n) q (α - (a : ℝ) / (q : ℝ))‖ ≤
              K * ((2 * n : ℕ) : ℝ) ^ ((25 : ℝ) / 32)) :
    (fun n : ℕ => ∫ α in secAnnulus n, bulkDiff n α) =o[Filter.atTop]
      (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h2n_atTop : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact h.congr fun n => by push_cast; rfl
  have hdec1 : Tendsto (fun n : ℕ =>
      (2 * K ^ 2) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 16)) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp h2n_atTop).const_mul (2 * K ^ 2)
    simpa [neg_div] using h
  have hdec2 : Tendsto (fun n : ℕ =>
      (2 * Real.sqrt 2 * K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32)) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp h2n_atTop).const_mul (2 * Real.sqrt 2 * K)
    simpa [neg_div] using h
  have hdec3 : Tendsto (fun n : ℕ =>
      (4 * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32))) Filter.atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp h2n_atTop).const_mul 4
    simpa [neg_div] using h
  have h2' : Tendsto (fun n : ℕ =>
      ∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |ramanujanSum q (2 * n)|) Filter.atTop (𝓝 0) := h2
  have hsum_dec : Tendsto (fun n : ℕ =>
      (2 * K ^ 2) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 16) +
      (2 * Real.sqrt 2 * K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) +
      4 * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) +
      ∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |ramanujanSum q (2 * n)|) Filter.atTop (𝓝 0) := by
    have h := ((hdec1.add hdec2).add hdec3).add h2'
    simp only [add_zero] at h
    exact h
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (2 * K ^ 2) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 16) +
      (2 * Real.sqrt 2 * K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) +
      4 * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) +
      ∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |ramanujanSum q (2 * n)| ≤ c := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hsum_dec) c hc
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    have hd := hN₁ n hn
    have hnn1 : 0 ≤ (2 * K ^ 2) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 16) := by positivity
    have hnn2 : 0 ≤ (2 * Real.sqrt 2 * K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) := by positivity
    have hnn3 : 0 ≤ 4 * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) := by positivity
    have hnn4 : 0 ≤ ∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |ramanujanSum q (2 * n)| := Finset.sum_nonneg fun _ _ => by positivity
    have hnn : 0 ≤ (2 * K ^ 2) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 16) +
        (2 * Real.sqrt 2 * K) * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) +
        4 * (((2 * n : ℕ) : ℝ)) ^ (-(1 : ℝ) / 32) +
        ∑ q ∈ Finset.Icc (arcCutoff (2 * n) + 1) (secCutoff (2 * n)),
          ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
            |ramanujanSum q (2 * n)| := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact le_of_lt hd
  filter_upwards [hev, Filter.eventually_ge_atTop (2 ^ 15)] with n hn hge
  set N := 2 * n
  have hN16 : 2 ^ 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [setIntegral_secAnnulus_eq_sum n hge (continuous_bulkDiff n)]
  set modelTerm : ℕ → ℕ → ℝ := fun q a =>
    ∫ α in secPiece N q a, ((modelSum N q (α - (a : ℝ) / (q : ℝ))) ^ 2 * e (-(N : ℝ) * α)).re
  set errTerm : ℕ → ℕ → ℝ := fun q a =>
    (∫ α in secPiece N q a, bulkDiff n α) - modelTerm q a
  have hsplit_sum :
      ∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in secPiece N q a, bulkDiff n α =
      (∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), errTerm q a) +
      (∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [errTerm]; ring
  have herr_total := secAnnulus_err_bound hK_pos happrox n hge
  have hmodel_split :
      ∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a =
      (∑ q ∈ Finset.Icc 1 (arcCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a) +
      (∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a) := by
    have hdisj : Disjoint (Finset.Icc 1 (arcCutoff N)) (Finset.Icc (arcCutoff N + 1) (secCutoff N)) := by
      rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 (secCutoff N) =
        Finset.Icc 1 (arcCutoff N) ∪ Finset.Icc (arcCutoff N + 1) (secCutoff N) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_union]
      have := arcCutoff_le_secCutoff N
      have := two_le_arcCutoff N hN16
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hwing_bound : |∑ q ∈ Finset.Icc 1 (arcCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a| ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := by
    have hw := outerWings_model_bound n hge
    have hQ1_ge := half_rpow_le_arcCutoff N hN16
    have hsr_ge : (1 / Real.sqrt 2) * (N : ℝ) ^ ((1 : ℝ) / 32) ≤ Real.sqrt (arcCutoff N : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hQ1_ge
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one,
        Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 16)), ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      have hexp : (1 : ℝ) / 16 * (1 / 2) = (1 : ℝ) / 32 := by norm_num
      rwa [hexp] at h1
    have hdiv : 2 * Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ) ≤
        4 * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := by
      have h1 : 2 * Real.sqrt 2 * (N : ℝ) / Real.sqrt (arcCutoff N : ℝ) ≤
          2 * Real.sqrt 2 * (N : ℝ) / ((1 / Real.sqrt 2) * (N : ℝ) ^ ((1 : ℝ) / 32)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsr_ge
      have h2 : 2 * Real.sqrt 2 * (N : ℝ) / ((1 / Real.sqrt 2) * (N : ℝ) ^ ((1 : ℝ) / 32)) =
          4 * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := by
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hrneg : (N : ℝ) ^ (-(1 : ℝ) / 32) = ((N : ℝ) ^ ((1 : ℝ) / 32))⁻¹ := by
          rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]
        rw [hrneg]
        have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
        have hrne : (N : ℝ) ^ ((1 : ℝ) / 32) ≠ 0 := by positivity
        field_simp [hs2ne, hrne]
        nlinarith
      linarith
    exact le_trans hw hdiv
  have herr_total' : |∑ q ∈ Finset.Icc 1 (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), errTerm q a| ≤
      ((2 * K ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 16) +
       (2 * Real.sqrt 2 * K) * (N : ℝ) ^ (-(1 : ℝ) / 32)) * (N : ℝ) := herr_total
  have hsec_bound' : |∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a| ≤
      (N : ℝ) * ∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |ramanujanSum q N| := secondaryArcs_model_bound n hge
  have hnormN : ‖((2 * n : ℕ) : ℝ)‖ = (N : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [Real.norm_eq_abs, hnormN, hsplit_sum, hmodel_split]
  set E1 : ℝ := ∑ q ∈ Finset.Icc 1 (secCutoff N),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), errTerm q a
  set M1 : ℝ := ∑ q ∈ Finset.Icc 1 (arcCutoff N),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a
  set M2 : ℝ := ∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), modelTerm q a
  have habs_tri : |E1 + (M1 + M2)| ≤ |E1| + |M1| + |M2| := by
    have h1 := abs_add_le E1 (M1 + M2)
    have h2 := abs_add_le M1 M2
    linarith
  have hmul_c := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg N)
  have hsum_le : |E1| + |M1| + |M2| ≤
      ((2 * K ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 16) +
       (2 * Real.sqrt 2 * K) * (N : ℝ) ^ (-(1 : ℝ) / 32) +
       4 * (N : ℝ) ^ (-(1 : ℝ) / 32) +
       ∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
         ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
           |ramanujanSum q N|) * (N : ℝ) := by
    have h1 : |E1| ≤ ((2 * K ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 16) +
        (2 * Real.sqrt 2 * K) * (N : ℝ) ^ (-(1 : ℝ) / 32)) * (N : ℝ) := herr_total'
    have h2 : |M1| ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) := hwing_bound
    have h3 : |M2| ≤ (∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          |ramanujanSum q N|) * (N : ℝ) := by rw [mul_comm]; exact hsec_bound'
    have hadd := add_le_add (add_le_add h1 h2) h3
    calc |E1| + |M1| + |M2|
        ≤ (((2 * K ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 16) +
            (2 * Real.sqrt 2 * K) * (N : ℝ) ^ (-(1 : ℝ) / 32)) * (N : ℝ) +
            4 * (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ)) +
            (∑ q ∈ Finset.Icc (arcCutoff N + 1) (secCutoff N),
              ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
                |ramanujanSum q N|) * (N : ℝ) := hadd
      _ = _ := by ring
  exact le_trans habs_tri (le_trans hsum_le hmul_c)

end MainReduction

theorem main : H1 → H2 → H3 → OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3
  change (fun n : ℕ => ∫ α in intermPeak n, bulkDiff n α) =o[Filter.atTop]
    (fun n : ℕ => ((2 * n : ℕ) : ℝ))
  obtain ⟨C, hC⟩ := h3
  set K : ℝ := 8 * (max C 0 + 1) + 16
  have hK_pos : 0 < K := by have : 0 ≤ max C 0 := le_max_right C 0; positivity
  have happrox := bulkSum_sub_modelSum_bound h1 hC
  have hsuper_empty := secSuper_eventually_empty hK_pos happrox
  have hannulus_o := secAnnulus_integral_isLittleO h2 hK_pos happrox
  have hdiff_o := hannulus_o.sub secLow_integral_isLittleO
  refine hdiff_o.congr' ?_ EventuallyEq.rfl
  filter_upwards [hsuper_empty, Filter.eventually_ge_atTop 1] with n hempty hge
  set N := 2 * n
  have hlow_le_interm : lowEnergy n ≤ intermEnergy n := by
    unfold lowEnergy intermEnergy
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hden1 : (1 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 N + 1)
    have h1 : (N : ℝ) / ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
      div_le_self (by positivity) hden1
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have hunion : secAnnulus n = secLow n ∪ intermPeak n := by
    ext α
    simp only [Set.mem_union, secLow, intermPeak, secAnnulus, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hM2⟩
      by_cases hle : bulkEnergy n α ≤ intermEnergy n
      · exact Or.inl ⟨⟨hm, hM2⟩, hle⟩
      · right
        have hgt : intermEnergy n < bulkEnergy n α := lt_of_not_ge hle
        have hnot_super : ¬ highEnergy n < bulkEnergy n α := by
          intro hsup
          have hmem : α ∈ secSuper n := ⟨⟨hm, hM2⟩, hsup⟩
          rw [hempty] at hmem
          exact hmem
        exact ⟨hm, lt_of_le_of_lt hlow_le_interm hgt, le_of_not_gt hnot_super, hM2, hgt⟩
    · rintro (⟨⟨hm, hM2⟩, _⟩ | ⟨hm, _, _, hM2, _⟩) <;> exact ⟨hm, hM2⟩
  have hdisj : Disjoint (secLow n) (intermPeak n) := by
    rw [Set.disjoint_left]
    intro α h1 h2
    linarith [h1.2, h2.2.2.2.2]
  have hi_low : IntegrableOn (bulkDiff n) (secLow n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => secAnnulus_subset_Icc n h.1)
  have hi_peak : IntegrableOn (bulkDiff n) (intermPeak n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => secAnnulus_subset_Icc n ⟨h.1, h.2.2.2.1⟩)
  rw [hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_intermPeak n) hi_low hi_peak]
  ring

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1
