import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H1.R1.H2
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Lemma 4.1 and Theorem 4.2; the reduction to characters as in Davenport, Multiplicative
-- Number Theory, Chapter 28.
-- Credit: @bigdegenenergy

/-!
The step is the modified Bombieri-Vinogradov estimate for the moduli above a power of log N.
Every proof of Bombieri-Vinogradov first expands the residue class condition in Dirichlet
characters. This file separates that elementary step from the analytic estimate.

* H1 (analytic) is the estimate in character form: the sum over the same moduli of
  (1 / phi(q)) times the sum over the nonprincipal characters chi mod q of |psi(x, chi)|
  is at most K N / (phi(q0) (log N) ^ C). This is the quantity that the large sieve, the
  zero density estimates for smooth moduli and the exceptional modulus Z control in BFM.
* H2 (elementary) is the orthogonality bound for one modulus: the error in the class a mod q
  is at most (1 / phi(q)) times the sum over the nonprincipal characters of |psi(x, chi)|,
  plus q log x / phi(q). The second term bounds the prime powers that divide q, which the
  principal character omits (at most omega(q) <= q primes, each with total weight <= log x).

main takes M q = (sum of |psi(x, chi)| + q log x) / phi(q). The first part is H1. For the
second part, phi(q0) <= phi(q) since q0 divides q, there are at most 2 Q moduli with
Q = N ^ (1/2 - delta), and 2 Q * Q * 2 log N * (log N) ^ C <= N once
4 (log N) ^ (C + 1) <= N ^ (2 delta).
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped Classical in
/-- Large-moduli Bombieri-Vinogradov with the exceptional prime `Z`, in character form. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C → ∃ B : ℕ,
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
        ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) ∧
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              (∑ q ∈ ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
                    (fun q : ℕ => log (N : ℝ) ^ B < (q : ℝ)),
                  (∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1),
                    ‖∑ n ∈ Finset.Icc 1 x,
                      χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    (q.totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

open scoped Classical in
/-- Orthogonality of characters, with the principal character's loss at the primes of `q`. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ a : ℕ, Nat.Coprime a q → ∀ x : ℕ,
    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)| ≤
      ((∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖∑ n ∈ Finset.Icc 1 x,
            χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) +
        (q : ℝ) * log (x : ℝ)) / (q.totient : ℝ)

lemma eventually_logpow (δ C : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 4 * log (N : ℝ) ^ (C + 1) ≤ (N : ℝ) ^ (2 * δ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (C + 1) (by linarith : (0 : ℝ) < 2 * δ)).def
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : ∀ᶠ y : ℝ in atTop, 1 ≤ y := eventually_ge_atTop 1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (h.and h2))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h3, h4⟩ := hN₁ N hN
  have hL : 0 ≤ log (N : ℝ) := Real.log_nonneg h4
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h3
  linarith

open scoped Classical in
theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨c, hc, h1⟩ h2
  refine ⟨c, hc, fun δ hδ hδ2 C hC => ?_⟩
  obtain ⟨B, ε₁, hε₁, h1⟩ := h1 δ hδ hδ2 C hC
  refine ⟨B, ε₁, hε₁, fun ε hε hεlt => ?_⟩
  obtain ⟨K, N₀, h1⟩ := h1 ε hε hεlt
  obtain ⟨N₁, hN₁⟩ := eventually_logpow δ C hδ
  refine ⟨K + 1, max N₀ (max N₁ 3), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨Z, hZ, h1⟩ := h1 N hN0
  refine ⟨Z, hZ, fun q₀ hq₀ hq₀N hq₀p x hx1 hx2 => ?_⟩
  have hsum := h1 q₀ hq₀ hq₀N hq₀p x hx1 hx2
  set A : ℕ → ℝ := fun q => ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1),
      ‖∑ n ∈ Finset.Icc 1 x,
        χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ with hA
  refine ⟨fun q => (A q + (q : ℝ) * log (x : ℝ)) / (q.totient : ℝ), ?_, ?_⟩
  · intro q hq _ a ha
    exact h2 q (Finset.mem_filter.mp hq).2.1 a ha x
  · set S := ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
        (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
        (fun q : ℕ => log (N : ℝ) ^ B < (q : ℝ)) with hS
    have hsplit : ∀ q ∈ S, (A q + (q : ℝ) * log (x : ℝ)) / (q.totient : ℝ) =
        A q / (q.totient : ℝ) + (q : ℝ) * log (x : ℝ) / (q.totient : ℝ) := fun q _ => add_div _ _ _
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hN0r : (0 : ℝ) < (N : ℝ) := by linarith
    have hL1 : 1 ≤ log (N : ℝ) := by
      have h3 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h4 := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at h4
    have hq0 : q₀ ≠ 0 := hq₀.ne_zero
    have hP : (0 : ℝ) < (q₀.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
    set Q : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2 - δ) with hQ
    have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (by linarith)
    have hxr : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    have hx3 : (x : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hx2
    have hlogx : log (x : ℝ) ≤ 2 * log (N : ℝ) := by
      have h3 : log (x : ℝ) ≤ log (3 * (N : ℝ)) := Real.log_le_log (by linarith) hx3
      rw [Real.log_mul (by norm_num) (by linarith)] at h3
      have h4 : log (3 : ℝ) ≤ log (N : ℝ) := Real.log_le_log (by norm_num) hNr
      linarith
    have hlogx0 : 0 ≤ log (x : ℝ) := Real.log_nonneg (by linarith)
    have hterm : ∀ q ∈ S, (q : ℝ) * log (x : ℝ) / (q.totient : ℝ) ≤
        Q * log (x : ℝ) / (q₀.totient : ℝ) := by
      intro q hq
      have h3 := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      have hqQ : (q : ℝ) < Q := Nat.lt_ceil.mp (Finset.mem_range.mp h3.1)
      have hqpos := h3.2.1
      have hdvd := h3.2.2.1
      have htot : (q₀.totient : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hqpos) (Nat.totient_dvd_of_dvd hdvd)
      calc (q : ℝ) * log (x : ℝ) / (q.totient : ℝ) ≤ Q * log (x : ℝ) / (q.totient : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_right hqQ.le hlogx0
        _ ≤ Q * log (x : ℝ) / (q₀.totient : ℝ) :=
            div_le_div_of_nonneg_left (by nlinarith) hP htot
    have hcard : (S.card : ℝ) ≤ 2 * Q := by
      have h3 : S.card ≤ ⌈Q⌉₊ := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_range _).le
        intro q hq
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h4 : ((⌈Q⌉₊ : ℕ) : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith)
      have h5 : (S.card : ℝ) ≤ ((⌈Q⌉₊ : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have hsecond : ∑ q ∈ S, (q : ℝ) * log (x : ℝ) / (q.totient : ℝ) ≤
        (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hQQ : Q * Q * (N : ℝ) ^ (2 * δ) = (N : ℝ) := by
        rw [hQ, ← Real.rpow_add hN0r, ← Real.rpow_add hN0r]
        have : (1 : ℝ) / 2 - δ + ((1 : ℝ) / 2 - δ) + 2 * δ = 1 := by ring
        rw [this, Real.rpow_one]
      have hLC : 0 < log (N : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) C
      have hLC1 : log (N : ℝ) ^ (C + 1) = log (N : ℝ) ^ C * log (N : ℝ) :=
        Real.rpow_add_one (by linarith) C
      have key := hN₁ N hN1
      rw [hLC1] at key
      rw [le_div_iff₀ (mul_pos hP hLC)]
      have hQ0 : 0 ≤ Q := by linarith
      have e1 : (S.card : ℝ) * (Q * log (x : ℝ) / (q₀.totient : ℝ)) * ((q₀.totient : ℝ) *
          log (N : ℝ) ^ C) = (S.card : ℝ) * Q * log (x : ℝ) * log (N : ℝ) ^ C := by
        field_simp
      rw [e1]
      have hb1 : (S.card : ℝ) * Q * log (x : ℝ) * log (N : ℝ) ^ C ≤
          2 * Q * Q * (2 * log (N : ℝ)) * log (N : ℝ) ^ C := by
        have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        have := mul_le_mul hcard hlogx hlogx0 (by linarith)
        have h5 : (S.card : ℝ) * log (x : ℝ) * Q ≤ 2 * Q * (2 * log (N : ℝ)) * Q :=
          mul_le_mul_of_nonneg_right this hQ0
        have h6 := mul_le_mul_of_nonneg_right h5 hLC.le
        nlinarith
      have hb2 : 2 * Q * Q * (2 * log (N : ℝ)) * log (N : ℝ) ^ C ≤
          Q * Q * (N : ℝ) ^ (2 * δ) := by
        have hQQ0 : 0 ≤ Q * Q := mul_nonneg hQ0 hQ0
        have := mul_le_mul_of_nonneg_left key hQQ0
        nlinarith
      linarith
    have hfinal : (K + 1) * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) =
        K * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) +
          (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by ring
    rw [hfinal]
    exact add_le_add hsum hsecond

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1
