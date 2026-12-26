import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1
-- Credit: @bigdegenenergy
-- H1 below is word for word H1 of reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.lean
-- (Banks, Freiberg and Maynard, Theorem 1.1, prime normalisation, strictly increasing shifts),
-- and H2 is word for word H2 of that file (log p_n / log n tends to 1). One proof of each leaf
-- closes both branches.

/-!
The grid step from the paper's theorem

Put beta_i = a_i / (n + 1). These shifts are nonnegative and strictly increasing, so H1 gives
i < j and a strictly increasing sequence of indices along which the prime gap divided by
log p_k tends to beta_j - beta_i. Multiplying by log p_k / log k, which tends to 1 by H2, gives
the index normalisation of the limit point set.
-/

open Filter Real Set Erdos5
open scoped Topology

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1

/-- Banks, Freiberg and Maynard, Theorem 1.1, in the prime normalisation `log pₙ`, for strictly
increasing nonnegative shifts. Deep input (Maynard and Tao sieve plus Erdős and Rankin). -/
def H1 : Prop := ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → StrictMono β →
    ∃ i j, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 (β j - β i))

/-- Passing from the prime normalisation to the index normalisation: `log pₙ / log n → 1`. -/
def H2 : Prop := Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n) / log n) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2.H1 := by
  intro h1 h2 n a ha
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨i, j, hij, m, hm, hlim⟩ := h1 (fun i => (a i : ℝ) / ((n : ℝ) + 1))
    (fun i => by positivity)
    (fun x y hxy => div_lt_div_of_pos_right (by exact_mod_cast ha hxy) hd)
  refine ⟨i, j, hij, (mem_limitPointSet_iff _).2 ⟨m, hm, ?_⟩⟩
  have h := hlim.mul (h2.comp hm.tendsto_atTop)
  rw [mul_one] at h
  refine h.congr fun k => ?_
  have hp : 0 < log (Nat.nth Nat.Prime (m k)) :=
    Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime (m k)).one_lt)
  simp only [Function.comp_apply, normalizedGap]
  rw [div_mul_div_cancel₀ hp.ne']

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1
