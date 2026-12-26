import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Frequency-zero short sums of non-pretentious multiplicative functions, reduced
to the discrete mean-square (L2) form of Matomaki-Radziwill (Annals 2016,
Theorem 1; Matomaki-Radziwill-Tao, arXiv:1503.05121, Theorem A.1).

The parent leaf asks for the L1 bound
`sum over v < X of |sum over r < k of f(v+r+1)| <= e L X` for all `k <= L`,
under a lower bound on the pretentious distance of `f` from every twisted
character `chi(p) p^(it)`, `q <= (log X)^(1/125)`, over the primes in
`(exp((log X)^(3/4)), X]`.

Glue (proved in `main`):
* lengths `k <= (e/2) L` are trivial, since every short sum has norm at most `k`;
* for longer `k`, Cauchy-Schwarz turns an L2 bound `e1 k^2 X` with `e1 = (e/2)^2`
  into the L1 bound `(e/2) k X <= e L X`;
* only the trivial character mod `1` is used, and the distance over the restricted prime
  range is at most the distance over all primes `p <= X` (all terms are nonnegative).
  This gives the standard Matomaki-Radziwill hypothesis
  `K <= sum over p <= X of (1 - Re(f(p) p^(-it)))/p` for all `|t| <= X`.

The two hypotheses split the length range at `exp(sqrt(log X))`, the range of
MRT Theorem A.1 as stated elsewhere in this tree family:
* `H1` (short sums, `M <= k <= exp(sqrt(log X))`): the Matomaki-Radziwill core.
* `H2` (long sums, `exp(sqrt(log X)) < k <= X`): Halasz plus Matomaki-Radziwill at
  large lengths (a long sum splits into short blocks).
Both are true by Matomaki-Radziwill; a Liouville probe gives L2 ratio about `1/k`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1

open Finset Filter Topology
open scoped ComplexConjugate

/-- Short range `M ≤ k ≤ exp (sqrt (log X))`: discrete L² Matomaki-Radziwill bound. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ k : ℕ, M ≤ k → (k : ℝ) ≤ Real.exp (Real.sqrt (Real.log (X : ℝ))) → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ t : ℝ, |t| ≤ X → K ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖ ^ 2) ≤ e * (k : ℝ) ^ 2 * (X : ℝ)

/-- Long range `exp (sqrt (log X)) < k ≤ X`: discrete L² bound for long sums. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ k : ℕ, M ≤ k → Real.exp (Real.sqrt (Real.log (X : ℝ))) < (k : ℝ) → k ≤ X → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ t : ℝ, |t| ≤ X → K ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖ ^ 2) ≤ e * (k : ℝ) ^ 2 * (X : ℝ)

theorem norm_short_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (v k : ℕ) :
    ‖∑ r ∈ range k, f (v+r+1)‖ ≤ k := by
  calc ‖∑ r ∈ range k, f (v+r+1)‖ ≤ ∑ r ∈ range k, ‖f (v+r+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range k, (1 : ℝ) := Finset.sum_le_sum fun r _ => hf _
    _ = k := by simp

theorem twist_term (f : ℕ → ℂ) (χ : DirichletCharacter ℂ 1) (t : ℝ) (p : ℕ) :
    f p * conj (χ (p : ZMod 1) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) =
      f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ)) := by
  have h1 : (p : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h1, MulChar.map_one, one_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem term_nonneg (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) (p : ℕ) :
    0 ≤ (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hn : ‖f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖Complex.exp (-Complex.I * t * Real.log (p : ℝ))‖ = 1 := by
      have : -Complex.I * t * Real.log (p : ℝ) = ((-(t * Real.log p) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
    exact hf p
  have := Complex.re_le_norm (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ)))
  linarith

theorem full_dist (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (X : ℕ) (t : ℝ) (K : ℝ)
    (hK : K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) :
    K ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
  refine hK.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => term_nonneg f hf t p)
  intro p hp
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨by omega, hp.1.1.2⟩, hp.1.2⟩

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 e he
  set e1 : ℝ := (e/2)^2 with he1
  have he1p : 0 < e1 := by positivity
  obtain ⟨K1, M1, hx1⟩ := h1 e1 he1p
  obtain ⟨K2, M2, hx2⟩ := h2 e1 he1p
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (max M1 M2 : ℕ) / e)
  refine ⟨max K1 K2, M, ?_⟩
  filter_upwards [hx1, hx2, eventually_ge_atTop 3] with X hX1 hX2 hX3
  intro L hL hLX f hf hmul hK k hk
  have hXR : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hLR : (M : ℝ) ≤ L := by exact_mod_cast hL
  have hkL : (k : ℝ) ≤ L := by exact_mod_cast hk
  by_cases hsmall : (k : ℝ) ≤ e / 2 * L
  · calc (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖)
        ≤ ∑ _v ∈ range X, (k : ℝ) := Finset.sum_le_sum fun v _ => norm_short_le f hf v k
      _ = (k : ℝ) * X := by simp [mul_comm]
      _ ≤ (e / 2 * L) * X := mul_le_mul_of_nonneg_right hsmall hXR
      _ ≤ e * (L : ℝ) * (X : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · push Not at hsmall
    have hMe : 2 * ((max M1 M2 : ℕ) : ℝ) < e * M := by
      have := (div_lt_iff₀ he).mp hM
      linarith
    have hkM : ((max M1 M2 : ℕ) : ℝ) < k := by nlinarith
    have hkM' : max M1 M2 < k := by exact_mod_cast hkM
    have hk1 : M1 ≤ k := by omega
    have hk2 : M2 ≤ k := by omega
    have hkX : k ≤ X := hk.trans hLX
    have hlog : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1/125 : ℝ) := by
      apply Real.one_le_rpow _ (by norm_num)
      have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX3
      have he3 : Real.exp 1 ≤ X := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) he3
    have hD : ∀ K0 : ℝ, K0 ≤ max K1 K2 → ∀ t : ℝ, |t| ≤ X →
        K0 ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
      intro K0 hK0 t ht
      have := hK 1 one_pos (by exact_mod_cast hlog) 1 t ht
      simp only [twist_term] at this
      exact hK0.trans (full_dist f hf X t _ this)
    have hL2 : (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖ ^ 2) ≤ e1 * (k : ℝ) ^ 2 * (X : ℝ) := by
      by_cases hshort : (k : ℝ) ≤ Real.exp (Real.sqrt (Real.log (X : ℝ)))
      · exact hX1 k hk1 hshort f hf hmul (hD K1 (le_max_left _ _))
      · push Not at hshort
        exact hX2 k hk2 hshort hkX f hf hmul (hD K2 (le_max_right _ _))
    have hcs := sq_sum_le_card_mul_sum_sq (s := range X) (f := fun v => ‖∑ r ∈ range k, f (v+r+1)‖)
    simp only [Finset.card_range] at hcs
    have hS0 : 0 ≤ ∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq : (∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖) ^ 2 ≤ (e / 2 * k * X) ^ 2 := by
      calc _ ≤ (X : ℝ) * ∑ v ∈ range X, ‖∑ r ∈ range k, f (v+r+1)‖ ^ 2 := hcs
        _ ≤ (X : ℝ) * (e1 * (k : ℝ) ^ 2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hL2 hXR
        _ = (e / 2 * k * X) ^ 2 := by rw [he1]; ring
    have hB0 : 0 ≤ e / 2 * k * X := by positivity
    have hle := (pow_le_pow_iff_left₀ hS0 hB0 (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
    calc _ ≤ e / 2 * k * X := hle
      _ ≤ e / 2 * L * X := by
        have : e / 2 * (k : ℝ) ≤ e / 2 * L := mul_le_mul_of_nonneg_left hkL (by positivity)
        exact mul_le_mul_of_nonneg_right this hXR
      _ ≤ e * (L : ℝ) * (X : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) L]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1
