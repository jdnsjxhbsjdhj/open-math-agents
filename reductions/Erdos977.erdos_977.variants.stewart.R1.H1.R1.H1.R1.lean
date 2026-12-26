import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Stewart's bound at `n = d = ord_p 2` to Wieferich primes of large order

Write `X(p) = p * exp (-log p / (51.9 log log p)) * log 2` and `v = v_p (2^d - 1)`.

* `H1` (deep, Yu's p-adic linear forms in logarithms): the bound `v < X(p) * log d` for the
  large Wieferich primes (`p^2` divides `2^d - 1`) for which the trivial bound below is too weak,
  that is `X(p) * log d * log p ≤ d * log 2`.
* `H2` (elementary): if `v ≤ 1` then `v < X(p) * log d` for every prime `p > 16`.
* `H3` (elementary, trivial bound): `p^v ≤ 2^d - 1 < 2^d`, so `v * log p < d * log 2`.

`main` splits on `v ≤ 1` (`H2`), then on whether the trivial bound `H3` already suffices,
and uses `H1` in the remaining case.
-/

namespace OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1

open Real

/-- Stewart's bound for large Wieferich primes where the trivial bound fails. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → C < p → p ^ 2 ∣ 2 ^ orderOf (2 : ZMod p) - 1 →
    (p * exp (-log p / (51.9 * log (log p))) * log 2 * log (orderOf (2 : ZMod p))) * log p ≤
      (orderOf (2 : ZMod p) : ℝ) * log 2 →
    (padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) : ℝ) <
      p * exp (-log p / (51.9 * log (log p))) * log 2 * log (orderOf (2 : ZMod p))

/-- The non-Wieferich case. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 16 < p → padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) ≤ 1 →
    (padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) : ℝ) <
      p * exp (-log p / (51.9 * log (log p))) * log 2 * log (orderOf (2 : ZMod p))

/-- The trivial bound `p ^ v < 2 ^ d`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p →
    (padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) : ℝ) * log p <
      (orderOf (2 : ZMod p) : ℝ) * log 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩ h2 h3
  refine ⟨max C 16, ?_⟩
  intro p hp hpC
  have hp16 : 16 < p := lt_of_le_of_lt (le_max_right _ _) hpC
  have hCp : C < p := lt_of_le_of_lt (le_max_left _ _) hpC
  by_cases hv : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) ≤ 1
  · exact h2 p hp hp16 hv
  · have hv2 : 2 ≤ padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) := by omega
    have hdvd : p ^ 2 ∣ 2 ^ orderOf (2 : ZMod p) - 1 :=
      (pow_dvd_pow p hv2).trans pow_padicValNat_dvd
    by_cases hX : (p * exp (-log p / (51.9 * log (log p))) * log 2 *
        log (orderOf (2 : ZMod p))) * log p ≤ (orderOf (2 : ZMod p) : ℝ) * log 2
    · exact hC p hp hCp hdvd hX
    · rw [not_le] at hX
      have ht := h3 p hp (by omega)
      have hlogp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < p))
      exact lt_of_mul_lt_mul_right (ht.trans hX) hlogp.le

end OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1
