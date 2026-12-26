import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite-Product, Closed-Form Tail Approximation, and Rational Verification Decomposition of H2

We decompose `OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1.H2` (the normalized combined lower bound on the
finite range `30004 ≤ N < 200000` with `N % 6 = 4`) into three hypotheses:

* `H1`: Exact finite-product upper bound `F N ≤ F_up N`, retaining all primes `p ≤ 317` together
  with all prime factors of `N`, `N + 2`, and `N + 4`.
* `H2`: Closed-form rational tail approximation bound
  `tailNorm ≤ tailApprox + 23 / 1000`, replacing the off-arc Dirichlet-kernel factor by its
  leading `sin^2` Ramanujan-sum average `(200 * q) / (987 * Q)`.
* `H3`: Purely rational finite-range inequality
  `((52 / 100) + 30 / Q) * F_up ≤ (∑ q ∈ Icc 1 Q, A q) - (tailApprox + 23 / 1000)`.
-/

namespace OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1

open Finset Real Complex
open scoped Classical

/-- Finite-product upper bound on the Euler product `F` for `30004 ≤ N < 200000`, `N % 6 = 4`. -/
def H1 : Prop :=
  ∀ N : ℕ, 30004 ≤ N → N < 200000 → N % 6 = 4 →
    let aLocal (p : ℕ) : ℝ :=
      if p = 2 then 1
      else if p = 3 then 2
      else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let F : ℝ := ∏' p : Nat.Primes, (1 + aLocal (p : ℕ))
    let S317 : Finset ℕ :=
      ((range 318).filter Nat.Prime) ∪ N.primeFactors ∪ (N + 2).primeFactors ∪ (N + 4).primeFactors
    F ≤ ∏ p ∈ S317, (1 + aLocal p)

/-- Closed-form rational approximation upper bound on `tailNorm`. -/
def H2 : Prop :=
  ∀ N : ℕ, 30004 ≤ N → N < 200000 → N % 6 = 4 →
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    let aLocalGen (M : ℤ) (p : ℕ) : ℝ :=
      if p = 2 then (if (2 : ℤ) ∣ M then 1 else -1)
      else if p = 3 then (if (3 : ℤ) ∣ M - 1 then 2 else -1)
      else if (p : ℤ) ∣ M + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if (p : ℤ) ∣ M ∨ (p : ℤ) ∣ M + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let AGen (M : ℤ) (q : ℕ) : ℝ :=
      if Squarefree q then ∏ p ∈ q.primeFactors, aLocalGen M p else 0
    let tailApprox : ℝ :=
      ∑ q ∈ Icc 2 Q,
        ((200 * (q : ℝ)) / (987 * (Q : ℝ))) *
          ((1 / 2 : ℝ) * AGen (N : ℤ) q - (1 / 4 : ℝ) * AGen (-1 : ℤ) q -
            (1 / 4 : ℝ) * AGen (2 * (N : ℤ) + 1) q)
    let phi2 (q : ℕ) : ℕ :=
      ((range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)).card
    let c2 (q b : ℕ) : ℂ :=
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q),
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))
    let coef (q b : ℕ) : ℝ :=
      ((c2 q b / (phi2 q : ℂ)) ^ 2 *
        Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re
    let V (q b a : ℕ) : ℂ :=
      ∑ n ∈ range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I *
          ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (b : ℂ) / (q : ℂ)) * (n : ℂ))
    let tailNorm : ℝ :=
      ∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        coef q b *
          ((∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
            Complex.normSq (V q b a)) / ((N + 1 : ℕ) : ℝ) ^ 2)
    tailNorm ≤ tailApprox + (23 / 1000 : ℝ)

/-- Purely rational finite-range inequality for `30004 ≤ N < 200000`, `N % 6 = 4`. -/
def H3 : Prop :=
  ∀ N : ℕ, 30004 ≤ N → N < 200000 → N % 6 = 4 →
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    let aLocal (p : ℕ) : ℝ :=
      if p = 2 then 1
      else if p = 3 then 2
      else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let A (q : ℕ) : ℝ :=
      if Squarefree q then ∏ p ∈ q.primeFactors, aLocal p else 0
    let S317 : Finset ℕ :=
      ((range 318).filter Nat.Prime) ∪ N.primeFactors ∪ (N + 2).primeFactors ∪ (N + 4).primeFactors
    let F_up : ℝ := ∏ p ∈ S317, (1 + aLocal p)
    let aLocalGen (M : ℤ) (p : ℕ) : ℝ :=
      if p = 2 then (if (2 : ℤ) ∣ M then 1 else -1)
      else if p = 3 then (if (3 : ℤ) ∣ M - 1 then 2 else -1)
      else if (p : ℤ) ∣ M + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if (p : ℤ) ∣ M ∨ (p : ℤ) ∣ M + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let AGen (M : ℤ) (q : ℕ) : ℝ :=
      if Squarefree q then ∏ p ∈ q.primeFactors, aLocalGen M p else 0
    let tailApprox : ℝ :=
      ∑ q ∈ Icc 2 Q,
        ((200 * (q : ℝ)) / (987 * (Q : ℝ))) *
          ((1 / 2 : ℝ) * AGen (N : ℤ) q - (1 / 4 : ℝ) * AGen (-1 : ℤ) q -
            (1 / 4 : ℝ) * AGen (2 * (N : ℤ) + 1) q)
    ((52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ)) * F_up ≤
      (∑ q ∈ Icc 1 Q, A q) - (tailApprox + (23 / 1000 : ℝ))

lemma Q_ge_one (N : ℕ) (hN : 30004 ≤ N) : 1 ≤ ⌊(Real.log (N : ℝ)) ^ 2⌋₊ := by
  have hN_real : (30004 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlog : (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.lt_log_iff_exp_lt hx0).mpr (by linarith)
  have hsq : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  exact Nat.le_floor (by simpa using hsq)

theorem main : H1 → H2 → H3 → OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 N hN30 hN200 hN6
  set Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  have hQ1 : 1 ≤ Q := Q_ge_one N hN30
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQle : (Q : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hdiv_le : (30 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (30 : ℝ) / (Q : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hQpos hQle
  have hF_nn : (0 : ℝ) ≤ ∏' p : Nat.Primes, (1 +
      if (p : ℕ) = 2 then 1
      else if (p : ℕ) = 3 then 2
      else if (p : ℕ) ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if (p : ℕ) ∣ N ∨ (p : ℕ) ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2) :=
    tprod_nonneg (OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1.one_add_aLocal_nonneg N)
  have hF_le := h1 N hN30 hN200 hN6
  have hT_le := h2 N hN30 hN200 hN6
  have hRat := h3 N hN30 hN200 hN6
  dsimp only at hF_le hT_le hRat ⊢
  have hcoeff_nn : (0 : ℝ) ≤ (52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ) := by positivity
  have hstep1 := mul_le_mul_of_nonneg_right (show (52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (52 / 100 : ℝ) + (30 : ℝ) / (Q : ℝ) by linarith) hF_nn
  have hstep2 := mul_le_mul_of_nonneg_left hF_le hcoeff_nn
  linarith

end OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1_H2_R1
