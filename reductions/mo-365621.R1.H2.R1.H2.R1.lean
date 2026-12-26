import OMAReductions.R_mo_365621_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Major-arc exponential-sum replacement reduction for mo-365621.R1.H2.R1.H2.

We decompose the major-arc exponential-sum replacement error
  sum_{q <= Q(2*n)} sum_{(a, q) = 1} integral_{-W(2*n)}^{W(2*n)}
    (S(2*n, a/q + beta)^2 - ((moebius q / totient q) * v(2*n, beta))^2)
    * e(-2*n * (a/q + beta)) d beta
  = o(singularSeries(2*n) * (2*n))
at cutoff Q(N) = floor(N^(1/16)) and half-width W(N) = Q(N) / N into three hypotheses:
  H1: Abel summation and Ramanujan-sum bound reducing S(N, a/q + beta) - (mu(q)/phi(q)) v(N, beta)
      to the uniform Chebyshev prime-counting error in arithmetic progressions mod q.
  H2: Sharp L^1 bound integral_{-W(N)}^{W(N)} norm(v(N, beta)) d beta <= 1 + log(2 * Q(N)).
  H3: Uniform power-saving error bound |psi(x; q, r) - x / phi(q)| <= C * N^(3/4)
      for 1 <= q <= Q(N), gcd(r, q) = 1, and 1 <= x <= N (implied by GRH).

Inside this reduction we prove:
  1. Positivity of twinPrimeConstant and singularSeries (2 * n) >= 2 * twinPrimeConstant.
  2. Cutoff bounds Q(N)^16 <= N and Q(N) <= N^(1/16).
  3. Algebraic splitting S^2 - M^2 = (S - M)^2 + 2 * M * (S - M), termwise integral bounds,
     exact cancellation of totient(q) in the cross term, and power-saving decay N^(-1/32) -> 0.
-/

namespace OMA.R_mo_365621_R1_H2_R1_H2_R1

open OMA.S_mo_365621 Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private noncomputable def expSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt m : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

private noncomputable def geomSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConstant *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Hypothesis 1: Abel summation and Ramanujan-sum bound for S(N, a/q + beta). -/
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

/-- Hypothesis 2: Sharp L^1 bound for the geometric sum on [-W(N), W(N)]. -/
def H2 : Prop :=
  ∀ N : ℕ, 16 ≤ N →
    ∫ β in Set.Icc
      (-((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) : ℝ) / (N : ℝ)))
      ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) : ℝ) / (N : ℝ)),
      ‖∑ m ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖ ≤
      1 + Real.log (2 * (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) : ℝ))

/-- Hypothesis 3: Uniform power-saving Chebyshev error in arithmetic progressions up to q <= N^(1/16). -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))),
      ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∀ x ∈ Finset.Icc 1 N,
          |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
              ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤
            C * (N : ℝ) ^ ((3 : ℝ) / 4)

section AuxiliaryBounds

private lemma twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  unfold twinPrimeConstant
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
    intro p
    have hp : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.2
    have h2 : (4 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
    have h3 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact h2
    linarith
  have hsum_nat : Summable (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) ^ 2))) := by
    simpa [one_div] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => p.val - 1) := by
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    have ha : 2 < a.val := a.property.2
    have hb : 2 < b.val := b.property.2
    omega
  have hsum_dom : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) :=
    hsum_nat.comp_injective hinj
  have hsum_log : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
        (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) hsum_dom ?_
    intro p
    have hp3 : 3 ≤ p.val := p.property.2
    have hp3r : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp3
    have hcast : ((p.val - 1 : ℕ) : ℝ) = (p.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hx0 : 0 ≤ 1 / ((p.val : ℝ) - 1) ^ 2 := by positivity
    have hx1 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hsq
    have hlog_le0 : Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt (hpos p)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0, hcast]
    have h1 : 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := hpos p
    have hinv : (1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹ =
        1 + (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
      field_simp [h1.ne']
      ring
    have hlog : -Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) =
        Real.log (1 + (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
      rw [← Real.log_inv, hinv]
    rw [hlog]
    have hle := Real.log_le_sub_one_of_pos (by positivity :
      0 < 1 + (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2))
    have hle2 : (1 / ((p.val : ℝ) - 1) ^ 2) / (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤
        2 * (1 / ((p.val : ℝ) - 1) ^ 2) := by
      rw [div_le_iff₀ h1]
      nlinarith
    linarith
  rw [← Real.rexp_tsum_eq_tprod hpos hsum_log]
  exact Real.exp_pos _

private lemma singularSeries_ge (N : ℕ) : 2 * twinPrimeConstant ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    rw [one_le_div (by linarith)]
    linarith
  nlinarith

private lemma arcCutoff_pow_sixteen_le (N : ℕ) : arcCutoff N ^ 16 ≤ N := by
  unfold arcCutoff
  set a1 := Nat.sqrt N
  set a2 := Nat.sqrt a1
  set a3 := Nat.sqrt a2
  set a4 := Nat.sqrt a3
  have h4 : a4 ^ 2 ≤ a3 := by simpa [sq] using Nat.sqrt_le a3
  have h3 : a3 ^ 2 ≤ a2 := by simpa [sq] using Nat.sqrt_le a2
  have h2 : a2 ^ 2 ≤ a1 := by simpa [sq] using Nat.sqrt_le a1
  have h1 : a1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  calc a4 ^ 16 = (((a4 ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((a3 ^ 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h4 2) 2) 2
    _ ≤ (a2 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
    _ ≤ a1 ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ N := h1

private lemma one_le_arcCutoff (N : ℕ) (hN : 1 ≤ N) : 1 ≤ arcCutoff N := by
  unfold arcCutoff
  have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma arcCutoff_le_rpow (N : ℕ) :
    (arcCutoff N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
  have h16 : ((arcCutoff N : ℝ) ^ (16 : ℕ)) ≤ (N : ℝ) := by
    exact_mod_cast arcCutoff_pow_sixteen_le N
  have h16' : (arcCutoff N : ℝ) ^ (16 : ℝ) ≤ (N : ℝ) := by
    simpa [Real.rpow_natCast] using h16
  have hr := Real.rpow_le_rpow (by positivity) h16' (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [← Real.rpow_mul (by positivity)] at hr
  norm_num at hr
  exact hr

private lemma log_le_two_mul_rpow_three_quarters {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * x ^ ((3 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((3 : ℝ) / 4)) ≤ x ^ ((3 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  have hpow_nonneg : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
  linarith

private lemma one_add_log_two_mul_le {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log (2 * x) ≤ 66 * x ^ ((1 : ℝ) / 32) := by
  have hxpos : 0 < x := by linarith
  have h2x_pos : 0 < 2 * x := by linarith
  have h1 : Real.log ((2 * x) ^ ((1 : ℝ) / 32)) ≤ (2 * x) ^ ((1 : ℝ) / 32) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2x_pos _)
  rw [Real.log_rpow h2x_pos] at h1
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hmul : (2 * x) ^ ((1 : ℝ) / 32) ≤ 2 * x ^ ((1 : ℝ) / 32) := by
    rw [Real.mul_rpow (by norm_num) (le_of_lt hxpos)]
    exact mul_le_mul_of_nonneg_right h2pow (by positivity)
  have h1le : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 32) :=
    Real.one_le_rpow hx (by norm_num)
  linarith

private lemma norm_exp_neg_two_pi_I (N : ℕ) (α : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))‖ = 1 := by
  have harg : -(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)) =
      ((-(2 * Real.pi * (N : ℝ) * α) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma card_coprime_filter (q : ℕ) :
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp [Nat.coprime_comm]

end AuxiliaryBounds

theorem main : H1 → H2 → H3 → OMA.R_mo_365621_R1_H2_R1.H2 := by
  intro h1 h2 h3
  change (fun n : ℕ =>
    ∑ q ∈ Finset.Icc 1 (arcCutoff (2 * n)),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ β in Set.Icc (-arcWidth (2 * n)) (arcWidth (2 * n)),
          (expSum (2 * n) ((a : ℝ) / (q : ℝ) + β) ^ 2 -
            (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum (2 * n) β) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))))
    =o[Filter.atTop]
  (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
  obtain ⟨C, hC⟩ := h3
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC_le : C ≤ C₀ := le_max_left C 0
  set K : ℝ := 9 * (C₀ + 2)
  have hK_pos : 0 < K := by positivity
  have hC2_pos : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hbound : ∀ n : ℕ, 8 ≤ n →
      ‖∑ q ∈ Finset.Icc 1 (arcCutoff (2 * n)),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ β in Set.Icc (-arcWidth (2 * n)) (arcWidth (2 * n)),
            (expSum (2 * n) ((a : ℝ) / (q : ℝ) + β) ^ 2 -
              (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum (2 * n) β) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖ ≤
      (2 * K ^ 2 + 132 * K) * ((2 * n : ℕ) : ℝ) ^ ((31 : ℝ) / 32) := by
    intro n hn
    set N : ℕ := 2 * n
    have hN16 : 16 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    set Q : ℕ := arcCutoff N
    have hQ1 : 1 ≤ Q := one_le_arcCutoff N (by omega)
    have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQleN : (Q : ℝ) ≤ (N : ℝ) := by
      have h16 : Q ^ 16 ≤ N := arcCutoff_pow_sixteen_le N
      have hle : Q ≤ Q ^ 16 := Nat.le_self_pow (by norm_num) Q
      exact_mod_cast le_trans hle h16
    have hQrpow : (Q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := arcCutoff_le_rpow N
    set W : ℝ := arcWidth N
    have hW_nonneg : 0 ≤ W := by unfold W arcWidth; positivity
    set U : ℝ := K * (Q : ℝ) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 4)
    have hU_nonneg : 0 ≤ U := by positivity
    have hL1 : ∫ β in Set.Icc (-W) W, ‖geomSum N β‖ ≤ 1 + Real.log (2 * (Q : ℝ)) :=
      h2 N hN16
    have hlog_le : 1 + Real.log (2 * (Q : ℝ)) ≤ 66 * (N : ℝ) ^ ((1 : ℝ) / 32) := by
      have hmono : Real.log (2 * (Q : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith [one_add_log_two_mul_le hN1]
    have hL1_le : ∫ β in Set.Icc (-W) W, ‖geomSum N β‖ ≤ 66 * (N : ℝ) ^ ((1 : ℝ) / 32) :=
      le_trans hL1 hlog_le
    have hE_bound : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∀ β ∈ Set.Icc (-W) W,
          ‖expSum N ((a : ℝ) / (q : ℝ) + β) -
            ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β‖ ≤ U := by
      intro q hq a ha β hβ
      simp only [Finset.mem_Icc] at hq
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      have hB_nonneg : 0 ≤ C₀ * (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      have hB_hyp : ∀ x ∈ Finset.Icc 1 N,
          ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
                ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤
              C₀ * (N : ℝ) ^ ((3 : ℝ) / 4) := by
        intro x hx r hr
        have h1' := hC N hN2 q (Finset.mem_Icc.mpr hq) r hr x hx
        exact le_trans h1' (mul_le_mul_of_nonneg_right hC_le (by positivity))
      have h1_res := h1 N q a hN2 hq.1 ha.1 ha.2 β (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4)) hB_nonneg hB_hyp
      have hbeta_abs : |β| ≤ W := abs_le.mpr hβ
      have hNbeta : (N : ℝ) * |β| ≤ (Q : ℝ) := by
        have hmul : (N : ℝ) * |β| ≤ (N : ℝ) * W :=
          mul_le_mul_of_nonneg_left hbeta_abs (le_of_lt hNpos)
        have hNW : (N : ℝ) * W = (Q : ℝ) := by
          have hW : W = (Q : ℝ) / (N : ℝ) := rfl
          rw [hW]
          field_simp [hNpos.ne']
        linarith
      have hpi : 1 + 2 * Real.pi * (N : ℝ) * |β| ≤ 9 * (Q : ℝ) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have h1' : 2 * Real.pi * (N : ℝ) * |β| ≤ 2 * 4 * (Q : ℝ) := by
          have : 2 * Real.pi * ((N : ℝ) * |β|) ≤ 2 * 4 * (Q : ℝ) :=
            mul_le_mul (by linarith) hNbeta (by positivity) (by norm_num)
          linarith
        linarith
      have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq.2
      have hphi_le : (Nat.totient q : ℝ) ≤ (Q : ℝ) := by
        have : Nat.totient q ≤ q := Nat.totient_le q
        have : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hlogN : Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) :=
        log_le_two_mul_rpow_three_quarters hN1
      have hsecond : (Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4)) + (q : ℝ) * Real.log (N : ℝ) ≤
          (C₀ + 2) * (Q : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
        have ht1 : (Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4)) ≤
            (Q : ℝ) * (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hphi_le hB_nonneg
        have ht2 : (q : ℝ) * Real.log (N : ℝ) ≤ (Q : ℝ) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul hqQ hlogN (Real.log_nonneg hN1) (le_of_lt hQpos)
        linarith
      have hprod : (1 + 2 * Real.pi * (N : ℝ) * |β|) *
          ((Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4)) + (q : ℝ) * Real.log (N : ℝ)) ≤ U := by
        have h1nonneg : 0 ≤ (Nat.totient q : ℝ) * (C₀ * (N : ℝ) ^ ((3 : ℝ) / 4)) + (q : ℝ) * Real.log (N : ℝ) := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
          positivity
        have hm := mul_le_mul hpi hsecond h1nonneg (by positivity)
        have hUeq : 9 * (Q : ℝ) * ((C₀ + 2) * (Q : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4)) = U := by
          unfold U K
          ring
        linarith
      exact le_trans h1_res hprod
    have hinner_int : ∀ q ∈ Finset.Icc 1 Q,
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ β in Set.Icc (-W) W,
            (expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
              (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖ ≤
          (2 * W) * U ^ 2 +
            (2 * U / (Nat.totient q : ℝ)) * (66 * (N : ℝ) ^ ((1 : ℝ) / 32)) := by
      intro q hq a ha
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hmu_le : ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)‖ ≤
          1 / (Nat.totient q : ℝ) := by
        rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
        have hmu1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
        exact div_le_div_of_nonneg_right hmu1 (le_of_lt hphi_pos)
      have hf_cont : Continuous (fun β : ℝ =>
          ‖(expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
            (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖) := by
        unfold expSum geomSum
        fun_prop
      have hg_cont : Continuous (fun β : ℝ =>
          U ^ 2 + (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖) := by
        unfold geomSum
        fun_prop
      have hpt : ∀ β ∈ Set.Icc (-W) W,
          ‖(expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
            (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖ ≤
          U ^ 2 + (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖ := by
        intro β hβ
        set S := expSum N ((a : ℝ) / (q : ℝ) + β)
        set M := ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β
        set E := S - M
        have hE : ‖E‖ ≤ U := hE_bound q hq a ha β hβ
        have hM : ‖M‖ ≤ (1 / (Nat.totient q : ℝ)) * ‖geomSum N β‖ := by
          unfold M
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hmu_le (norm_nonneg _)
        have halg : S ^ 2 - M ^ 2 = E ^ 2 + 2 * M * E := by
          unfold E
          ring
        rw [norm_mul, norm_exp_neg_two_pi_I, mul_one, halg]
        calc ‖E ^ 2 + 2 * M * E‖
            ≤ ‖E ^ 2‖ + ‖2 * M * E‖ := norm_add_le _ _
          _ = ‖E‖ ^ 2 + 2 * ‖M‖ * ‖E‖ := by
              rw [norm_pow, norm_mul, norm_mul]
              norm_num
          _ ≤ U ^ 2 + 2 * ((1 / (Nat.totient q : ℝ)) * ‖geomSum N β‖) * U := by
              have hsq : ‖E‖ ^ 2 ≤ U ^ 2 := by nlinarith [norm_nonneg E]
              have hlin : 2 * ‖M‖ * ‖E‖ ≤ 2 * ((1 / (Nat.totient q : ℝ)) * ‖geomSum N β‖) * U := by
                have h2M : 2 * ‖M‖ ≤ 2 * ((1 / (Nat.totient q : ℝ)) * ‖geomSum N β‖) := by linarith
                exact mul_le_mul h2M hE (norm_nonneg E) (by positivity)
              linarith
          _ = U ^ 2 + (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖ := by ring
      have hstep1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun β : ℝ =>
          (expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
            (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))))
        (μ := volume.restrict (Set.Icc (-W) W))
      have hstep2 : ∫ β in Set.Icc (-W) W,
            ‖(expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
              (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖ ≤
          ∫ β in Set.Icc (-W) W, (U ^ 2 + (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖) :=
        MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc hg_cont.integrableOn_Icc
          measurableSet_Icc hpt
      have hconst_int : IntegrableOn (fun _ : ℝ => U ^ 2) (Set.Icc (-W) W) volume :=
        continuous_const.integrableOn_Icc
      have hgeom_int : IntegrableOn (fun β : ℝ => (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖)
          (Set.Icc (-W) W) volume := by
        have : Continuous (fun β : ℝ => (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖) := by
          unfold geomSum; fun_prop
        exact this.integrableOn_Icc
      have hsplit : ∫ β in Set.Icc (-W) W, (U ^ 2 + (2 * U / (Nat.totient q : ℝ)) * ‖geomSum N β‖) =
          (2 * W) * U ^ 2 +
            (2 * U / (Nat.totient q : ℝ)) * ∫ β in Set.Icc (-W) W, ‖geomSum N β‖ := by
        rw [MeasureTheory.integral_add hconst_int hgeom_int,
          MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const,
          MeasureTheory.Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ W - (-W)), smul_eq_mul]
        ring
      have hstep3 : (2 * W) * U ^ 2 +
            (2 * U / (Nat.totient q : ℝ)) * ∫ β in Set.Icc (-W) W, ‖geomSum N β‖ ≤
          (2 * W) * U ^ 2 +
            (2 * U / (Nat.totient q : ℝ)) * (66 * (N : ℝ) ^ ((1 : ℝ) / 32)) := by
        have hcoef_nonneg : 0 ≤ 2 * U / (Nat.totient q : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hL1_le hcoef_nonneg]
      linarith
    calc ‖∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ β in Set.Icc (-W) W,
                (expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
                  (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
                Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ β in Set.Icc (-W) W,
                (expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
                  (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
                Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ((Q : ℝ) * ((2 * W) * U ^ 2) + 2 * U * (66 * (N : ℝ) ^ ((1 : ℝ) / 32))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
          have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hphi_le : (Nat.totient q : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast le_trans (Nat.totient_le q) hqQ
          calc ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ∫ β in Set.Icc (-W) W,
                    (expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
                      (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
                    Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖
              ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ‖∫ β in Set.Icc (-W) W,
                    (expSum N ((a : ℝ) / (q : ℝ) + β) ^ 2 -
                      (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum N β) ^ 2) *
                    Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ((2 * W) * U ^ 2 +
                    (2 * U / (Nat.totient q : ℝ)) * (66 * (N : ℝ) ^ ((1 : ℝ) / 32))) :=
                Finset.sum_le_sum fun a ha => hinner_int q hq a ha
            _ = (Nat.totient q : ℝ) * ((2 * W) * U ^ 2 +
                  (2 * U / (Nat.totient q : ℝ)) * (66 * (N : ℝ) ^ ((1 : ℝ) / 32))) := by
                rw [Finset.sum_const, nsmul_eq_mul, card_coprime_filter]
            _ = (Nat.totient q : ℝ) * ((2 * W) * U ^ 2) +
                  2 * U * (66 * (N : ℝ) ^ ((1 : ℝ) / 32)) := by
                field_simp [hphi_pos.ne']
            _ ≤ (Q : ℝ) * ((2 * W) * U ^ 2) +
                  2 * U * (66 * (N : ℝ) ^ ((1 : ℝ) / 32)) := by
                have hnn : 0 ≤ (2 * W) * U ^ 2 := by positivity
                linarith [mul_le_mul_of_nonneg_right hphi_le hnn]
      _ = (Q : ℝ) * ((Q : ℝ) * ((2 * W) * U ^ 2) + 2 * U * (66 * (N : ℝ) ^ ((1 : ℝ) / 32))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (2 * K ^ 2 + 132 * K) * (N : ℝ) ^ ((31 : ℝ) / 32) := by
          have hterm1 : (Q : ℝ) * ((Q : ℝ) * ((2 * W) * U ^ 2)) ≤
              2 * K ^ 2 * (N : ℝ) ^ ((31 : ℝ) / 32) := by
            have heq : (Q : ℝ) * ((Q : ℝ) * ((2 * W) * U ^ 2)) =
                2 * K ^ 2 * (Q : ℝ) ^ 7 * ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (N : ℝ) := by
              have hW : W = (Q : ℝ) / (N : ℝ) := rfl
              rw [hW]
              unfold U
              field_simp [hNpos.ne']
            rw [heq]
            have hQ7 : (Q : ℝ) ^ 7 ≤ (N : ℝ) ^ ((7 : ℝ) / 16) := by
              calc (Q : ℝ) ^ 7 ≤ ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ (7 : ℕ) :=
                    pow_le_pow_left₀ (le_of_lt hQpos) hQrpow 7
                _ = (N : ℝ) ^ ((7 : ℝ) / 16) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos)]
                    norm_num
            have hNpow : ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 4)) 2,
                ← Real.rpow_mul (le_of_lt hNpos)]
              have hdiv : (N : ℝ) ^ ((3 : ℝ) / 4 * (2 : ℕ)) / (N : ℝ) ^ (1 : ℝ) =
                  (N : ℝ) ^ ((3 : ℝ) / 4 * (2 : ℕ) - 1) :=
                (Real.rpow_sub hNpos _ _).symm
              rw [Real.rpow_one] at hdiv
              rw [hdiv]
              norm_num
            have hcombine : 2 * K ^ 2 * (Q : ℝ) ^ 7 * ((N : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 / (N : ℝ) =
                2 * K ^ 2 * ((Q : ℝ) ^ 7 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
              rw [mul_div_assoc, hNpow]
              ring
            rw [hcombine]
            have hmul_pow : (Q : ℝ) ^ 7 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((31 : ℝ) / 32) := by
              calc (Q : ℝ) ^ 7 * (N : ℝ) ^ ((1 : ℝ) / 2)
                  ≤ (N : ℝ) ^ ((7 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_right hQ7 (by positivity)
                _ = (N : ℝ) ^ ((15 : ℝ) / 16) := by
                    rw [← Real.rpow_add hNpos]
                    norm_num
                _ ≤ (N : ℝ) ^ ((31 : ℝ) / 32) :=
                    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            exact mul_le_mul_of_nonneg_left hmul_pow (by positivity)
          have hterm2 : (Q : ℝ) * (2 * U * (66 * (N : ℝ) ^ ((1 : ℝ) / 32))) ≤
              132 * K * (N : ℝ) ^ ((31 : ℝ) / 32) := by
            have heq : (Q : ℝ) * (2 * U * (66 * (N : ℝ) ^ ((1 : ℝ) / 32))) =
                132 * K * ((Q : ℝ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 32)) := by
              unfold U
              ring
            rw [heq]
            have hQ3 : (Q : ℝ) ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 16) := by
              calc (Q : ℝ) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ (3 : ℕ) :=
                    pow_le_pow_left₀ (le_of_lt hQpos) hQrpow 3
                _ = (N : ℝ) ^ ((3 : ℝ) / 16) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos)]
                    norm_num
            have hmul_pow : (Q : ℝ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 32) ≤
                (N : ℝ) ^ ((31 : ℝ) / 32) := by
              calc (Q : ℝ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 32)
                  ≤ (N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 32) := by
                    have h1' : (Q : ℝ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤
                        (N : ℝ) ^ ((3 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 4) :=
                      mul_le_mul_of_nonneg_right hQ3 (by positivity)
                    exact mul_le_mul_of_nonneg_right h1' (by positivity)
                _ = (N : ℝ) ^ ((31 : ℝ) / 32) := by
                    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
                    norm_num
            exact mul_le_mul_of_nonneg_left hmul_pow (by positivity)
          linarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h2n_atTop : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n : ℕ => by exact_mod_cast (by omega : n ≤ 2 * n))
      tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun n : ℕ =>
      ((2 * K ^ 2 + 132 * K) / (2 * twinPrimeConstant)) *
        ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32)))
      Filter.atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-((1 : ℝ) / 32))) Filter.atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 32)
    have hcomp := (h0.comp h2n_atTop).const_mul ((2 * K ^ 2 + 132 * K) / (2 * twinPrimeConstant))
    simpa [mul_zero] using hcomp
  filter_upwards [Filter.eventually_ge_atTop 8, hrpow_zero.eventually (gt_mem_nhds hc)] with n hn hsmall
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hSge : 2 * twinPrimeConstant ≤ singularSeries (2 * n) := singularSeries_ge (2 * n)
  have hSpos : 0 < singularSeries (2 * n) := by linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (le_of_lt hSpos) (le_of_lt hNpos))]
  have hrew : (2 * K ^ 2 + 132 * K) * ((2 * n : ℕ) : ℝ) ^ ((31 : ℝ) / 32) =
      (((2 * K ^ 2 + 132 * K) / (2 * twinPrimeConstant)) * ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32))) *
        (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) := by
    have hrpow_eq : ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32)) * ((2 * n : ℕ) : ℝ) =
        ((2 * n : ℕ) : ℝ) ^ ((31 : ℝ) / 32) := by
      calc ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32)) * ((2 * n : ℕ) : ℝ)
          = ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32)) * ((2 * n : ℕ) : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = ((2 * n : ℕ) : ℝ) ^ ((31 : ℝ) / 32) := by
            rw [← Real.rpow_add hNpos]
            norm_num
    have hC2_ne : (2 * twinPrimeConstant) ≠ 0 := by positivity
    calc (2 * K ^ 2 + 132 * K) * ((2 * n : ℕ) : ℝ) ^ ((31 : ℝ) / 32)
        = (2 * K ^ 2 + 132 * K) * (((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32)) * ((2 * n : ℕ) : ℝ)) := by
          rw [hrpow_eq]
      _ = (((2 * K ^ 2 + 132 * K) / (2 * twinPrimeConstant)) * ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32))) *
            (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) := by
          field_simp [hC2_ne]
  calc ‖∑ q ∈ Finset.Icc 1 (arcCutoff (2 * n)),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ β in Set.Icc (-arcWidth (2 * n)) (arcWidth (2 * n)),
              (expSum (2 * n) ((a : ℝ) / (q : ℝ) + β) ^ 2 -
                (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * geomSum (2 * n) β) ^ 2) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)))‖
      ≤ (2 * K ^ 2 + 132 * K) * ((2 * n : ℕ) : ℝ) ^ ((31 : ℝ) / 32) := hbound n hn
    _ = (((2 * K ^ 2 + 132 * K) / (2 * twinPrimeConstant)) * ((2 * n : ℕ) : ℝ) ^ (-((1 : ℝ) / 32))) *
          (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) := hrew
    _ ≤ c * (2 * twinPrimeConstant * ((2 * n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity)
    _ ≤ c * (singularSeries (2 * n) * ((2 * n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSge (le_of_lt hNpos)) (le_of_lt hc)

end OMA.R_mo_365621_R1_H2_R1_H2_R1
