import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Theorem 4.2; the reduction to primitive characters as in Davenport, Multiplicative Number
-- Theory, Ch. 28.
-- Credit: @bigdegenenergy

/-!
The step is the large-conductor part of the character form of Bombieri-Vinogradov with an
exceptional prime `Z`. Every proof of it first replaces each character `χ` mod `q` by the
primitive character `χ*` mod `cond χ` that induces it, because the large sieve and the zero
density estimates are statements about primitive characters. This file makes that step.

* `H1` (primitive core) is the same estimate with `ψ(x, χ)` replaced by `ψ(x, χ*)`. This is
  BFM Theorem 4.2 in primitive form: the large sieve, the zero density estimate for smooth
  moduli and the exceptional prime `Z` of BFM Lemma 4.1 enter here.
* `H2` (transfer) is the elementary bound `‖ψ(x, χ) - ψ(x, χ*)‖ ≤ ω(q) log x`. The two sums
  differ only at the prime powers `p ^ k ≤ x` with `p ∣ q`, and each prime gives at most
  `log x`.

`main` takes `ε₁' = min ε₁ δ`. The total transfer error is at most `4 Q ^ 2 log N` with
`Q = N ^ (1/2 - δ)`, and this is at most `N / (φ(q₀) (log N) ^ C)` because `φ(q₀) < N ^ δ`.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open scoped Classical in
/-- Large-conductor Bombieri-Vinogradov with exceptional prime `Z`, primitive characters. -/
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
                      χ.primitiveCharacter (n : ZMod χ.conductor) *
                        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) /
                    (q.totient : ℝ)) ≤
                K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

/-- A character sum and the sum of its primitive character differ by at most `ω(q) log x`. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, ∀ x : ℕ,
    ‖(∑ n ∈ Finset.Icc 1 x, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      ∑ n ∈ Finset.Icc 1 x, χ.primitiveCharacter (n : ZMod χ.conductor) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      (q.primeFactors.card : ℝ) * log (x : ℝ)

lemma eventually_logpow (δ C : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 4 * log (N : ℝ) ^ (C + 1) ≤ (N : ℝ) ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (C + 1) hδ).def (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : ∀ᶠ y : ℝ in atTop, 1 ≤ y := eventually_ge_atTop 1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (h.and h2))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h3, h4⟩ := hN₁ N hN
  have hL : 0 ≤ log (N : ℝ) := Real.log_nonneg h4
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h3
  linarith

lemma card_primeFactors_le (q : ℕ) : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by
  have h : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_mem_primeFactors hp⟩
  have := Finset.card_le_card h
  rw [Nat.card_Icc] at this
  exact_mod_cast (by omega : q.primeFactors.card ≤ q)

lemma card_chars_le (q : ℕ) [NeZero q] (F : Finset (DirichletCharacter ℂ q)) :
    (F.card : ℝ) ≤ (q.totient : ℝ) := by
  have h1 : F.card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ F
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    at h1
  exact_mod_cast h1

lemma transfer (h2 : H2) (q : ℕ) (hqpos : 0 < q) (F : Finset (DirichletCharacter ℂ q))
    (x : ℕ) (Q : ℝ) (hqQ : (q : ℝ) ≤ Q) (hlogx0 : 0 ≤ log (x : ℝ)) :
    (∑ χ ∈ F, ‖∑ n ∈ Finset.Icc 1 x,
          χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) / (q.totient : ℝ) ≤
      (∑ χ ∈ F, ‖∑ n ∈ Finset.Icc 1 x,
          χ.primitiveCharacter (n : ZMod χ.conductor) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) / (q.totient : ℝ) +
        Q * log (x : ℝ) := by
  have : NeZero q := ⟨hqpos.ne'⟩
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hpt : ∀ χ ∈ F, ‖∑ n ∈ Finset.Icc 1 x,
        χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 x,
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ +
        (q.primeFactors.card : ℝ) * log (x : ℝ) := by
    intro χ _
    have := h2 q hqpos χ x
    have h5 := norm_sub_norm_le (∑ n ∈ Finset.Icc 1 x,
        χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      (∑ n ∈ Finset.Icc 1 x, χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
    linarith
  have hsumF := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsumF
  have hcF := card_chars_le q F
  have hω := card_primeFactors_le q
  have hω0 : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hb : (F.card : ℝ) * ((q.primeFactors.card : ℝ) * log (x : ℝ)) ≤
      (q.totient : ℝ) * (Q * log (x : ℝ)) := by
    have e1 : (q.primeFactors.card : ℝ) * log (x : ℝ) ≤ Q * log (x : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogx0
    exact mul_le_mul hcF e1 (mul_nonneg hω0 hlogx0) hφ.le
  rw [div_add' _ _ _ hφ.ne', div_le_div_iff_of_pos_right hφ]
  linarith

open scoped Classical in
theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨c, hc, h1⟩ h2
  refine ⟨c, hc, fun δ hδ hδ2 C hC => ?_⟩
  obtain ⟨B, ε₁, hε₁, h1⟩ := h1 δ hδ hδ2 C hC
  refine ⟨B, min ε₁ δ, lt_min hε₁ hδ, fun ε hε hεlt => ?_⟩
  have hε1 : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεδ : ε ≤ δ := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
  obtain ⟨K, N₀, h1⟩ := h1 ε hε hε1
  obtain ⟨N₁, hN₁⟩ := eventually_logpow δ C hδ
  refine ⟨K + 1, max N₀ (max N₁ 3), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨Z, hZ, h1⟩ := h1 N hN0
  refine ⟨Z, hZ, fun q₀ hq₀ hq₀N hq₀p x hx1 hx2 => ?_⟩
  have hsum := h1 q₀ hq₀ hq₀N hq₀p x hx1 hx2
  set S := ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
      (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
      (fun q : ℕ => log (N : ℝ) ^ B < (q : ℝ)) with hS
  set Q : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2 - δ) with hQ
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN0r : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4 := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h4
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (by linarith)
  have hxr : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx3 : (x : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hx2
  have hlogx : log (x : ℝ) ≤ 2 * log (N : ℝ) := by
    have h3 : log (x : ℝ) ≤ log (3 * (N : ℝ)) := Real.log_le_log (by linarith) hx3
    rw [Real.log_mul (by norm_num) (by linarith)] at h3
    have h4 : log (3 : ℝ) ≤ log (N : ℝ) := Real.log_le_log (by norm_num) hNr
    linarith
  have hlogx0 : 0 ≤ log (x : ℝ) := Real.log_nonneg (by linarith)
  -- per-modulus transfer
  have hterm : ∀ q ∈ S,
      (∑ χ ∈ ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
          fun χ : DirichletCharacter ℂ q => log (N : ℝ) ^ B < (χ.conductor : ℝ)),
        ‖∑ n ∈ Finset.Icc 1 x,
          χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) / (q.totient : ℝ) ≤
      (∑ χ ∈ ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
          fun χ : DirichletCharacter ℂ q => log (N : ℝ) ^ B < (χ.conductor : ℝ)),
        ‖∑ n ∈ Finset.Icc 1 x,
          χ.primitiveCharacter (n : ZMod χ.conductor) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) / (q.totient : ℝ) +
        Q * log (x : ℝ) := by
    intro q hq
    have h3 := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    have hqQ : (q : ℝ) < Q := Nat.lt_ceil.mp (Finset.mem_range.mp h3.1)
    exact transfer h2 q h3.2.1 _ x Q hqQ.le hlogx0
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ 2 * Q := by
    have h3 : S.card ≤ ⌈Q⌉₊ := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_range _).le
      intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h4 : ((⌈Q⌉₊ : ℕ) : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith)
    have h5 : (S.card : ℝ) ≤ ((⌈Q⌉₊ : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hq0 : q₀ ≠ 0 := hq₀.ne_zero
  have hP : (0 : ℝ) < (q₀.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hPle : (q₀.totient : ℝ) ≤ (N : ℝ) ^ δ := by
    have e1 : (q₀.totient : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.totient_le q₀
    have e2 : (N : ℝ) ^ ε ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) hεδ
    linarith
  have hsecond : (S.card : ℝ) * (Q * log (x : ℝ)) ≤
      (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by
    have hQQ : Q * Q * (N : ℝ) ^ δ * (N : ℝ) ^ δ = (N : ℝ) := by
      rw [hQ, ← Real.rpow_add hN0r, ← Real.rpow_add hN0r, ← Real.rpow_add hN0r]
      have : (1 : ℝ) / 2 - δ + ((1 : ℝ) / 2 - δ) + δ + δ = 1 := by ring
      rw [this, Real.rpow_one]
    have hLC : 0 < log (N : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) C
    have hLC1 : log (N : ℝ) ^ (C + 1) = log (N : ℝ) ^ C * log (N : ℝ) :=
      Real.rpow_add_one (by linarith) C
    have key := hN₁ N hN1
    rw [hLC1] at key
    rw [le_div_iff₀ (mul_pos hP hLC)]
    have hQ0 : 0 ≤ Q := by linarith
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hb1 : (S.card : ℝ) * (Q * log (x : ℝ)) ≤ 2 * Q * (Q * (2 * log (N : ℝ))) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hlogx hQ0)
        (mul_nonneg hQ0 hlogx0) (by linarith)
    have hb2 : (S.card : ℝ) * (Q * log (x : ℝ)) * ((q₀.totient : ℝ) * log (N : ℝ) ^ C) ≤
        2 * Q * (Q * (2 * log (N : ℝ))) * ((N : ℝ) ^ δ * log (N : ℝ) ^ C) :=
      mul_le_mul hb1 (mul_le_mul_of_nonneg_right hPle hLC.le)
        (mul_nonneg hP.le hLC.le) (by nlinarith)
    have hNd : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hN0r.le _
    have hb3 : 2 * Q * (Q * (2 * log (N : ℝ))) * ((N : ℝ) ^ δ * log (N : ℝ) ^ C) =
        Q * Q * (N : ℝ) ^ δ * (4 * (log (N : ℝ) ^ C * log (N : ℝ))) := by ring
    have hb4 : Q * Q * (N : ℝ) ^ δ * (4 * (log (N : ℝ) ^ C * log (N : ℝ))) ≤
        Q * Q * (N : ℝ) ^ δ * (N : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left key (by positivity)
    linarith
  have hfinal : (K + 1) * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) =
      K * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) +
        (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by ring
  rw [hfinal]
  exact add_le_add hsum hsecond

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
