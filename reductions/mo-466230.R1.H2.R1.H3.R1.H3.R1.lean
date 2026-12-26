import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Euler-Product, Local-Sum, Finite-Range, and Asymptotic Tail/Truncation Decomposition of H3

We decompose `OMA.R_mo_466230_R1_H2_R1_H3_R1.H3` (the truncated singular series minus off-arc
Dirichlet-kernel tail lower bound for `30004 ≤ N` and `N % 6 = 4`) into four hypotheses:

* `H1`: Exact Euler-product factorization `S4 N = (2 * C2)^2 * F N` and exact local Ramanujan-type
  sum evaluation `∑ b, coef N q b = A N q` for every `N % 6 = 4` and `1 ≤ q`.
* `H2`: Normalized combined lower bound on the finite transition range `30004 ≤ N < 200000`.
* `H3`: Normalized off-arc Dirichlet-kernel tail upper bound
  `tailNorm N ≤ (1 / 100 + 1 / (3 * log N)) * F N` for `200000 ≤ N` and `N % 6 = 4`.
* `H4`: Normalized truncated singular-series lower bound
  `(53 / 100 + 30 / (log N)^2 + 1 / (3 * log N)) * F N ≤ ∑ q ∈ Icc 1 Q, A N q`
  for `200000 ≤ N` and `N % 6 = 4`.
-/

namespace OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1

open Finset Real Complex
open scoped Classical

/-- Exact Euler-product factorization of `S4` and exact local sum evaluation of `coef`. -/
def H1 : Prop :=
  ∀ N : ℕ, N % 6 = 4 →
    let S4 : ℝ :=
      (27 / 2 : ℝ) * ∏' p : Nat.Primes,
        if 5 ≤ (p : ℕ) then
          (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
            (1 - 1 / (p : ℝ)) ^ 4
        else 1
    let C2 : ℝ := ∏' p : Nat.Primes,
      if 3 ≤ (p : ℕ) then ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 else 1
    let aLocal (p : ℕ) : ℝ :=
      if p = 2 then 1
      else if p = 3 then 2
      else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let A (q : ℕ) : ℝ :=
      if Squarefree q then ∏ p ∈ q.primeFactors, aLocal p else 0
    let F : ℝ := ∏' p : Nat.Primes, (1 + aLocal (p : ℕ))
    let phi2 (q : ℕ) : ℕ :=
      ((range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q)).card
    let c2 (q b : ℕ) : ℂ :=
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q ∧ Nat.Coprime (r + 2) q),
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (r : ℂ) / (q : ℂ))
    let coef (q b : ℕ) : ℝ :=
      ((c2 q b / (phi2 q : ℂ)) ^ 2 *
        Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (N : ℂ) / (q : ℂ))).re
    S4 = (2 * C2) ^ 2 * F ∧
    ∀ q : ℕ, 1 ≤ q →
      (∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), coef q b) = A q

/-- Combined normalized bound on the finite range `30004 ≤ N < 200000` with `N % 6 = 4`. -/
def H2 : Prop :=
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
    let F : ℝ := ∏' p : Nat.Primes, (1 + aLocal (p : ℕ))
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
    ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * F ≤
      (∑ q ∈ Icc 1 Q, A q) - tailNorm

/-- Asymptotic normalized off-arc Dirichlet-kernel tail bound for `200000 ≤ N`, `N % 6 = 4`. -/
def H3 : Prop :=
  ∀ N : ℕ, 200000 ≤ N → N % 6 = 4 →
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    let aLocal (p : ℕ) : ℝ :=
      if p = 2 then 1
      else if p = 3 then 2
      else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let F : ℝ := ∏' p : Nat.Primes, (1 + aLocal (p : ℕ))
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
    tailNorm ≤ ((1 / 100 : ℝ) + (1 : ℝ) / (3 * Real.log (N : ℝ))) * F

/-- Asymptotic normalized truncated singular-series lower bound for `200000 ≤ N`, `N % 6 = 4`. -/
def H4 : Prop :=
  ∀ N : ℕ, 200000 ≤ N → N % 6 = 4 →
    let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
    let aLocal (p : ℕ) : ℝ :=
      if p = 2 then 1
      else if p = 3 then 2
      else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
    let A (q : ℕ) : ℝ :=
      if Squarefree q then ∏ p ∈ q.primeFactors, aLocal p else 0
    let F : ℝ := ∏' p : Nat.Primes, (1 + aLocal (p : ℕ))
    ((53 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2 + (1 : ℝ) / (3 * Real.log (N : ℝ))) * F ≤
      ∑ q ∈ Icc 1 Q, A q

lemma one_add_aLocal_nonneg (N : ℕ) (p : Nat.Primes) :
    (0 : ℝ) ≤ 1 + (if (p : ℕ) = 2 then 1
      else if (p : ℕ) = 3 then 2
      else if (p : ℕ) ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
      else if (p : ℕ) ∣ N ∨ (p : ℕ) ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
      else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2) := by
  have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
  split_ifs with h2 h3 hd2 hd04
  · norm_num
  · norm_num
  · have hp5 : 5 ≤ (p : ℕ) := by
      have hp_prime := p.prop
      by_contra hlt
      have : (p : ℕ) = 2 ∨ (p : ℕ) = 3 ∨ (p : ℕ) = 4 := by omega
      rcases this with h | h | h
      · exact h2 h
      · exact h3 h
      · rw [h] at hp_prime; norm_num at hp_prime
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have : (0 : ℝ) ≤ (2 : ℝ) / ((p : ℝ) - 2) := by positivity
    linarith
  · have hp5 : 5 ≤ (p : ℕ) := by
      have hp_prime := p.prop
      by_contra hlt
      have : (p : ℕ) = 2 ∨ (p : ℕ) = 3 ∨ (p : ℕ) = 4 := by omega
      rcases this with h | h | h
      · exact h2 h
      · exact h3 h
      · rw [h] at hp_prime; norm_num at hp_prime
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hnum : (0 : ℝ) ≤ (p : ℝ) - 4 := by linarith
    have hden : (0 : ℝ) ≤ ((p : ℝ) - 2) ^ 2 := by positivity
    have : (0 : ℝ) ≤ ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2 := div_nonneg hnum hden
    linarith
  · have hp5 : 5 ≤ (p : ℕ) := by
      have hp_prime := p.prop
      by_contra hlt
      have : (p : ℕ) = 2 ∨ (p : ℕ) = 3 ∨ (p : ℕ) = 4 := by omega
      rcases this with h | h | h
      · exact h2 h
      · exact h3 h
      · rw [h] at hp_prime; norm_num at hp_prime
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hden : (9 : ℝ) ≤ ((p : ℝ) - 2) ^ 2 := by nlinarith
    have hden_pos : (0 : ℝ) < ((p : ℝ) - 2) ^ 2 := by linarith
    have hden_ne : ((p : ℝ) - 2) ^ 2 ≠ 0 := hden_pos.ne'
    rw [show 1 + (-4 : ℝ) / ((p : ℝ) - 2) ^ 2 = (((p : ℝ) - 2) ^ 2 - 4) / ((p : ℝ) - 2) ^ 2 by
      rw [sub_div, div_self hden_ne]; ring]
    exact div_nonneg (by linarith) hden_pos.le

lemma tail_eq_factor (N Q : ℕ) (K : ℝ) (cf : ℕ → ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
        (K / ((N + 1 : ℕ) : ℝ)) * cf q b * v q b a) =
    K * ((N + 1 : ℕ) : ℝ) *
      (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        cf q b *
          ((∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
            v q b a) / ((N + 1 : ℕ) : ℝ) ^ 2)) := by
  have hM : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  field_simp [hM]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_466230_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 N hN30 hN6
  let S4 : ℝ :=
    (27 / 2 : ℝ) * ∏' p : Nat.Primes,
      if 5 ≤ (p : ℕ) then
        (1 - (({0, (p : ℕ) - 2, N % (p : ℕ), (N + 2) % (p : ℕ)} : Finset ℕ).card : ℝ) / (p : ℝ)) /
          (1 - 1 / (p : ℝ)) ^ 4
      else 1
  let Q : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  let C2 : ℝ := ∏' p : Nat.Primes,
    if 3 ≤ (p : ℕ) then ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 else 1
  let aLocal (p : ℕ) : ℝ :=
    if p = 2 then 1
    else if p = 3 then 2
    else if p ∣ N + 2 then (2 : ℝ) / ((p : ℝ) - 2)
    else if p ∣ N ∨ p ∣ N + 4 then ((p : ℝ) - 4) / ((p : ℝ) - 2) ^ 2
    else (-4 : ℝ) / ((p : ℝ) - 2) ^ 2
  let A (q : ℕ) : ℝ :=
    if Squarefree q then ∏ p ∈ q.primeFactors, aLocal p else 0
  let F : ℝ := ∏' p : Nat.Primes, (1 + aLocal (p : ℕ))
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
  have h1N := h1 N hN6
  have hS4_eq : S4 = (2 * C2) ^ 2 * F := h1N.1
  have hcoef_eq :
      (∑ q ∈ Icc 1 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), coef q b) =
      ∑ q ∈ Icc 1 Q, A q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    exact h1N.2 q (Finset.mem_Icc.mp hq).1
  have hnorm :
      ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * F ≤
        (∑ q ∈ Icc 1 Q, A q) - tailNorm := by
    by_cases hlt : N < 200000
    · exact h2 N hN30 hlt hN6
    · have hge : 200000 ≤ N := by omega
      have ht : tailNorm ≤ ((1 / 100 : ℝ) + (1 : ℝ) / (3 * Real.log (N : ℝ))) * F :=
        h3 N hge hN6
      have htr : ((53 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          (1 : ℝ) / (3 * Real.log (N : ℝ))) * F ≤ ∑ q ∈ Icc 1 Q, A q :=
        h4 N hge hN6
      linarith
  have hF_nn : (0 : ℝ) ≤ F := tprod_nonneg (one_add_aLocal_nonneg N)
  have hfac_nn : (0 : ℝ) ≤ (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnorm hfac_nn
  have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hstep :
      ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * (S4 * (N : ℝ)) ≤
        (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
          (((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * F) := by
    rw [hS4_eq]
    have hcoeff_nn : (0 : ℝ) ≤
        ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((2 * C2) ^ 2 * F) := by
      positivity
    calc
      ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * (((2 * C2) ^ 2 * F) * (N : ℝ))
          = (((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((2 * C2) ^ 2 * F)) *
              (N : ℝ) := by ring
      _ ≤ (((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((2 * C2) ^ 2 * F)) *
              ((N + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN_le hcoeff_nn
      _ = (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
              (((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * F) := by ring
  have htail_eq := tail_eq_factor N Q ((2 * C2) ^ 2) coef (fun q b a => Complex.normSq (V q b a))
  dsimp only
  change
    ((52 / 100 : ℝ) + (30 : ℝ) / (Real.log (N : ℝ)) ^ 2) * (S4 * (N : ℝ)) ≤
      (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
        (∑ q ∈ Icc 1 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), coef q b) -
      (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
          ((2 * C2) ^ 2 / ((N + 1 : ℕ) : ℝ)) * coef q b * Complex.normSq (V q b a))
  rw [hcoef_eq, htail_eq]
  linarith

end OMA.R_mo_466230_R1_H2_R1_H3_R1_H3_R1
