import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Theorem 4.2; the split by conductor as in Davenport, Multiplicative Number Theory, Ch. 28.
-- Credit: @bigdegenenergy

/-!
The step is the large-moduli Bombieri-Vinogradov estimate in character form. Every proof of it
splits the nonprincipal characters by their conductor, because the two parts need different
tools. This file makes that split.

* `H1` (large conductors) is the same estimate restricted to the characters whose conductor
  exceeds `(log N) ^ B`. This is where the large sieve, the zero density estimate for smooth
  moduli and the exceptional prime `Z` of BFM Lemma 4.1 enter.
* `H2` (small conductors) is the same estimate restricted to the nonprincipal characters whose
  conductor is at most `(log N) ^ B`, for every `B` and every `Z`. It follows from the
  Siegel-Walfisz theorem for the primitive characters of conductor at most `(log N) ^ B`: each
  character mod `q` is induced by one of at most `(log N) ^ (2 B)` primitive characters, the
  imprimitive character differs from its primitive one only at the primes of `q`, and
  the sum of `1 / φ(q)` over the multiples `q` of `q₀` up to `N` is at most
  `O(log N / φ(q₀))`. No exceptional modulus is needed here.

`main` splits each inner character sum with `Finset.sum_filter_add_sum_filter_not`, takes `Z`
from `H1`, and adds the two constants.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open scoped Classical in
/-- Large-moduli Bombieri-Vinogradov with exceptional prime `Z`, characters of large conductor. -/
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
                  (∑ χ ∈ ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
                      fun χ : DirichletCharacter ℂ q => log (N : ℝ) ^ B < (χ.conductor : ℝ)),
                    ‖∑ n ∈ Finset.Icc 1 x,
                      χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    (q.totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

open scoped Classical in
/-- Siegel-Walfisz part: nonprincipal characters of conductor at most `(log N) ^ B`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C → ∀ B : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              (∑ q ∈ ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
                    (fun q : ℕ => log (N : ℝ) ^ B < (q : ℝ)),
                  (∑ χ ∈ ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
                      fun χ : DirichletCharacter ℂ q => ¬ log (N : ℝ) ^ B < (χ.conductor : ℝ)),
                    ‖∑ n ∈ Finset.Icc 1 x,
                      χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    (q.totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

open scoped Classical in
theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨c, hc, h1⟩ := h1
  refine ⟨c, hc, fun δ hδ hδ2 C hC => ?_⟩
  obtain ⟨B, ε₁, hε₁, h1⟩ := h1 δ hδ hδ2 C hC
  refine ⟨B, ε₁, hε₁, fun ε hε hεlt => ?_⟩
  obtain ⟨K₁, N₁, h1⟩ := h1 ε hε hεlt
  obtain ⟨K₂, N₂, h2⟩ := h2 δ hδ hδ2 C hC B ε hε
  refine ⟨K₁ + K₂, max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨Z, hZ, h1⟩ := h1 N (le_trans (le_max_left _ _) hN)
  have h2 := h2 N (le_trans (le_max_right _ _) hN) Z
  refine ⟨Z, hZ, fun q₀ hq₀ hq₀N hq₀p x hx1 hx2 => ?_⟩
  have e1 := h1 q₀ hq₀ hq₀N hq₀p x hx1 hx2
  have e2 := h2 q₀ hq₀ hq₀N hq₀p x hx1 hx2
  have hsplit : (K₁ + K₂) * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C) =
      K₁ * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C) +
        K₂ * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C) := by ring
  rw [hsplit]
  refine le_trans (le_of_eq ?_) (add_le_add e1 e2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← add_div, Finset.sum_filter_add_sum_filter_not]

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
