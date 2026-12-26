import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Theorem 4.2; Davenport, Multiplicative Number Theory, Ch. 28 (large sieve range).
-- Credit: @bigdegenenergy

/-!
The step is the primitive core of large-conductor Bombieri-Vinogradov with an exceptional
prime `Z`. This file splits the sum over characters by the size of the conductor.

* `H1` (small conductors) keeps the characters with `cond χ ≤ N ^ (2 ε)`. Because
  `q₀ < N ^ ε`, a conductor in this range can share most of its size with `q₀`, so the
  saving `1 / φ(q₀)` must come from zero density estimates and the zero-free region for
  smooth moduli. The exceptional prime `Z` enters only here.
* `H2` (large conductors) keeps the characters with `cond χ > N ^ (2 ε)`. Then the part
  of the conductor outside `q₀` is larger than `N ^ ε`, and the classical large sieve
  bound `(x / U + x ^ (5/6) + x ^ (1/2) U) (log x) ^ 4` for conductors near `U` gives the
  estimate for every `B` and `Z` when `ε < min δ (1/12)`.

Both parts are sub-sums of the target sum with nonnegative terms. `main` adds them with
`B` from `H1`, `ε₁' = min ε₁ ε₂`, `K = K₁ + K₂` and `N₀ = max N₁ N₂`.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open scoped Classical in
/-- Small-conductor range `(log N) ^ B < cond χ ≤ N ^ (2 ε)` of the primitive core, with the
exceptional prime `Z`. This range needs the zero density and zero-free region estimates for
moduli that share a large smooth factor with `q₀`. -/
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
                  (∑ χ ∈ (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
                      fun χ : DirichletCharacter ℂ q => log (N : ℝ) ^ B < (χ.conductor : ℝ)).filter
                      fun χ : DirichletCharacter ℂ q => (χ.conductor : ℝ) ≤ (N : ℝ) ^ (2 * ε)),
                    ‖∑ n ∈ Finset.Icc 1 x,
                      χ.primitiveCharacter (n : ZMod χ.conductor) *
                        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    (q.totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

open scoped Classical in
/-- Large-conductor range `cond χ > N ^ (2 ε)` of the primitive core. This is the classical
large sieve range of Bombieri-Vinogradov (Vaughan identity plus the multiplicative large
sieve); it holds for every `B` and every `Z`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ B Z : ℕ,
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              (∑ q ∈ ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
                    (fun q : ℕ => log (N : ℝ) ^ B < (q : ℝ)),
                  (∑ χ ∈ (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
                      fun χ : DirichletCharacter ℂ q => log (N : ℝ) ^ B < (χ.conductor : ℝ)).filter
                      fun χ : DirichletCharacter ℂ q => (N : ℝ) ^ (2 * ε) < (χ.conductor : ℝ)),
                    ‖∑ n ∈ Finset.Icc 1 x,
                      χ.primitiveCharacter (n : ZMod χ.conductor) *
                        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    (q.totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

open scoped Classical in
theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c, hc, hA⟩ hB
  refine ⟨c, hc, fun δ hδ hδ2 C hC => ?_⟩
  obtain ⟨B, ε₁, hε₁, hA⟩ := hA δ hδ hδ2 C hC
  obtain ⟨ε₂, hε₂, hB⟩ := hB δ hδ hδ2 C hC
  refine ⟨B, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεlt => ?_⟩
  obtain ⟨K₁, N₁, hA⟩ := hA ε hε (lt_of_lt_of_le hεlt (min_le_left _ _))
  obtain ⟨K₂, N₂, hB⟩ := hB ε hε (lt_of_lt_of_le hεlt (min_le_right _ _))
  refine ⟨K₁ + K₂, max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨Z, hZ, hA⟩ := hA N (le_trans (le_max_left _ _) hN)
  refine ⟨Z, hZ, fun q₀ h1 h2 h3 x hx1 hx2 => ?_⟩
  have a := hA q₀ h1 h2 h3 x hx1 hx2
  have b := hB N (le_trans (le_max_right _ _) hN) B Z q₀ h1 h2 h3 x hx1 hx2
  rw [add_mul, add_div]
  refine le_trans (le_of_eq ?_) (add_le_add a b)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun χ : DirichletCharacter ℂ q => (χ.conductor : ℝ) ≤ (N : ℝ) ^ (2 * ε))]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr (fun χ _ => not_le)) (fun _ _ => rfl)

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
