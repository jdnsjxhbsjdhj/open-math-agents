import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1
-- of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Decouples the Linnik-Gallagher hypothesis `H1` of
`Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1` into four independent,
unconditionally known analytic number theory theorems:

- `H1`: Explicit formula for primitive nonprincipal Dirichlet character von Mangoldt sums
  up to truncation height `2 <= T <= y` (Davenport, Ch. 19; contour shifted to `Re(s) in [1/4, 3/8]`).
- `H2`: Log-free zero-density estimate `N*(sigma, T, Q) <= C * (Q^2 * T)^(12 * (1 - sigma))`
  for primitive nonprincipal Dirichlet L-functions (Gallagher 1970, Jutila 1977).
- `H3`: Landau-Page-Siegel real zero-free region for conductors `q <= X^(1/80)` avoiding
  at most one exceptional prime `p_0 >= log (log X)` (or `p_0 = 0`).
- `H4`: Linnik-Deuring-Heilbronn lower bound for primes in dyadic intervals `(X, 2*X]` in
  reduced residue classes modulo squarefree `W' <= X^(1/80)` whenever no divisor character
  has a real zero in `(1 - c / log X, 1)`.

The theorem `main` deduces Part 1 (the Linnik lower bound) directly from `H3` and `H4`, and
deduces Part 2 (Gallagher's mean-value bound over `r_1 | W'` and `2 <= r_2 <= (log X)^B`)
from `H1` and `H2` by injectively embedding `(r_1, r_2) |-> r_1 * r_2` into `[2, X^(1/79)]`
and summing over a dyadic height and horizontal `1 / log X` box decomposition at truncation
height `T = X^(3/79)`.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt Classical

/-- Explicit formula for nonprincipal primitive Dirichlet character von Mangoldt sums
with truncation height `2 <= T <= y`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y q : ℕ) [NeZero q], 2 ≤ y → 2 ≤ q →
      ∀ T : ℝ, 2 ≤ T → T ≤ (y : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
          ∃ Z : Finset ℂ,
            (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
              (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) ∧
            ‖∑ n ∈ Finset.Icc 1 y, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
              (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (y : ℝ) ^ ρ.re / ‖ρ‖) +
              C * ((y : ℝ) * (Real.log ((q * y : ℕ) : ℝ)) ^ 2 / T +
                Real.sqrt (y : ℝ) * (Real.log ((q * y : ℕ) : ℝ)) ^ 2)

/-- Log-free zero-density estimate for primitive nonprincipal Dirichlet L-functions
(Gallagher 1970 / Jutila 1977). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Q : ℕ) (σ T : ℝ), 1 ≤ Q → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ T →
      ∀ Z : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ,
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        ∑ q ∈ Finset.range Q,
          ∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive)).erase 1,
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          C * (((Q : ℝ) ^ 2 * T) ^ (12 * (1 - σ)))

/-- Landau-Page-Siegel real zero-free region avoiding at most one exceptional prime
`p₀ ≥ log (log X)` (or `p₀ = 0`). -/
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      (p₀ = 0 ∨ (p₀.Prime ∧ Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) →
        (p₀.Prime → ¬ p₀ ∣ q) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
          ∀ β : ℝ, 1 - c / Real.log (X : ℝ) < β → β < 1 →
            DirichletCharacter.LFunction χ (β : ℂ) ≠ 0

/-- Linnik-Deuring-Heilbronn lower bound in `(X, 2 * X]` modulo squarefree `W' ≤ X ^ (1 / 80)`
when no primitive divisor character has a real zero in `(1 - c / log X, 1)`. -/
def H4 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ W' : ℕ, 1 ≤ W' → Squarefree W' → (W' : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) →
      (∀ (d : ℕ) [NeZero d], d ∣ W' → 2 ≤ d →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ β : ℝ, 1 - c / Real.log (X : ℝ) < β → β < 1 →
            DirichletCharacter.LFunction χ (β : ℂ) ≠ 0) →
      ∀ a : ℕ, Nat.Coprime a W' →
        c₀ * (X : ℝ) / (W'.totient : ℝ) ≤
          ∑ n ∈ Finset.Ioc X (2 * X), if n % W' = a % W' then (Λ n : ℝ) else 0

section Helpers

private noncomputable def primNonprinc (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1

private lemma primNonprinc_eq_any {d : ℕ} (inst : DecidableEq (DirichletCharacter ℂ d))
    (pinst : DecidablePred (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)) :
    @Finset.erase _ inst (@Finset.filter _ (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive) pinst Finset.univ) 1 =
      primNonprinc d := by
  ext χ
  simp [primNonprinc]

private lemma primNonprinc_one : primNonprinc 1 = ∅ := by
  ext χ
  simp only [primNonprinc, Finset.notMem_empty, iff_false, Finset.mem_erase]
  intro h
  exact h.1 (DirichletCharacter.level_one χ)

private lemma card_primNonprinc_le (q : ℕ) [NeZero q] : (primNonprinc q).card ≤ q := by
  have h1 : (primNonprinc q).card ≤ Fintype.card (DirichletCharacter ℂ q) :=
    Finset.card_le_univ _
  have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.card (DirichletCharacter ℂ q) :=
    (Nat.card_eq_fintype_card).symm
  have h3 : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  exact h1.trans (by rw [h2, h3]; exact Nat.totient_le q)

private lemma sum_Ioc_eq_sub_Icc (X : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc X (2 * X), f n =
      (∑ n ∈ Finset.Icc 1 (2 * X), f n) - (∑ n ∈ Finset.Icc 1 X, f n) := by
  have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Ioc X (2 * X)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1
    rw [Finset.mem_Ioc] at hn2
    omega
  have hunion : Finset.Icc 1 X ∪ Finset.Ioc X (2 * X) = Finset.Icc 1 (2 * X) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma sum_mul_le_sum_Icc {W' Q : ℕ} (R2 : Finset ℕ) (f : ℕ → ℝ)
    (hf_nn : ∀ q, 0 ≤ f q)
    (hR2_cop : ∀ r₂ ∈ R2, Nat.Coprime r₂ W')
    (hR2_ge : ∀ r₂ ∈ R2, 2 ≤ r₂)
    (hprod_le : ∀ r₁ ∈ W'.divisors, ∀ r₂ ∈ R2, r₁ * r₂ ≤ Q) :
    ∑ r₁ ∈ W'.divisors, ∑ r₂ ∈ R2, f (r₁ * r₂) ≤ ∑ q ∈ Finset.Icc 2 Q, f q := by
  rw [← Finset.sum_product']
  let S : Finset (ℕ × ℕ) := W'.divisors ×ˢ R2
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (S : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    have ha1 : a₁ ∣ W' := (Nat.mem_divisors.mp (Finset.mem_product.mp h1).1).1
    have ha1_pos : 0 < a₁ := Nat.pos_of_mem_divisors (Finset.mem_product.mp h1).1
    have ha2 : a₂ ∣ W' := (Nat.mem_divisors.mp (Finset.mem_product.mp h2).1).1
    have hb1 : Nat.Coprime b₁ W' := hR2_cop b₁ (Finset.mem_product.mp h1).2
    have hb2 : Nat.Coprime b₂ W' := hR2_cop b₂ (Finset.mem_product.mp h2).2
    have hg1 : Nat.gcd (a₁ * b₁) W' = a₁ := by
      rw [hb1.gcd_mul_right_cancel a₁, Nat.gcd_eq_left ha1]
    have hg2 : Nat.gcd (a₂ * b₂) W' = a₂ := by
      rw [hb2.gcd_mul_right_cancel a₂, Nat.gcd_eq_left ha2]
    have ha_eq : a₁ = a₂ := by dsimp only at heq; rw [← hg1, ← hg2, heq]
    have hb_eq : b₁ = b₂ := by
      subst ha_eq
      exact Nat.eq_of_mul_eq_mul_left ha1_pos heq
    exact Prod.ext ha_eq hb_eq
  have hsub : S.image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ Finset.Icc 2 Q := by
    intro q hq
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
    have hr1 : 1 ≤ r₁ := Nat.pos_of_mem_divisors (Finset.mem_product.mp hmem).1
    have hr2 : 2 ≤ r₂ := hR2_ge r₂ (Finset.mem_product.mp hmem).2
    have hle : r₁ * r₂ ≤ Q :=
      hprod_le r₁ (Finset.mem_product.mp hmem).1 r₂ (Finset.mem_product.mp hmem).2
    exact Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩
  calc ∑ p ∈ S, f (p.1 * p.2)
      = ∑ q ∈ S.image (fun p : ℕ × ℕ => p.1 * p.2), f q := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ Finset.Icc 2 Q, f q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hf_nn q)

private lemma geom_sum_half_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hring : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n := by ring
  linarith

private lemma geom_sum_exp_neg_tenth_le (n : ℕ) :
    ∑ m ∈ Finset.range n, Real.exp (-(1 / 10 : ℝ) * (m : ℝ)) ≤ 11 := by
  have hr_eq : ∀ m : ℕ, Real.exp (-(1 / 10 : ℝ) * (m : ℝ)) = (Real.exp (-(1 / 10 : ℝ))) ^ m := by
    intro m
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [hr_eq]
  have hr_le : Real.exp (-(1 / 10 : ℝ)) ≤ 10 / 11 := by
    have h1 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
      have := Real.add_one_le_exp (1 / 10 : ℝ)
      linarith
    rw [Real.exp_neg]
    calc (Real.exp (1 / 10 : ℝ))⁻¹ ≤ (11 / 10 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = 10 / 11 := by norm_num
  have hle : ∑ m ∈ Finset.range n, (Real.exp (-(1 / 10 : ℝ))) ^ m ≤
      ∑ m ∈ Finset.range n, (10 / 11 : ℝ) ^ m := by
    apply Finset.sum_le_sum
    intro m _
    exact pow_le_pow_left₀ (Real.exp_pos _).le hr_le m
  have hgeom := geom_sum_eq (by norm_num : (10 / 11 : ℝ) ≠ 1) n
  have hnn : (0 : ℝ) ≤ (10 / 11 : ℝ) ^ n := by positivity
  have hring : ((10 / 11 : ℝ) ^ n - 1) / (10 / 11 - 1) = 11 - 11 * (10 / 11 : ℝ) ^ n := by ring
  linarith

private lemma sum_Icc_two_eq_range (Q : ℕ) (f : ℕ → ℝ) (hf1 : f 1 = 0) :
    ∑ q ∈ Finset.Icc 2 Q, f q = ∑ q ∈ Finset.range Q, f (q + 1) := by
  cases Q with
  | zero => simp
  | succ Q' =>
    have h1 : Finset.Icc 1 (Q' + 1) = insert 1 (Finset.Icc 2 (Q' + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (Q' + 1) := by simp
    have h2 : ∑ q ∈ Finset.Icc 1 (Q' + 1), f q = ∑ q ∈ Finset.Icc 2 (Q' + 1), f q := by
      rw [h1, Finset.sum_insert hnot, hf1, zero_add]
    rw [← h2]
    symm
    refine Finset.sum_nbij (fun q => q + 1) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_range] at hq
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _
      rfl

private def boxPred (L : ℝ) (k m : ℕ) (ρ : ℂ) : Prop :=
  1 - ((m : ℝ) + 1) / L ≤ ρ.re ∧ ρ.re ≤ 1 - (m : ℝ) / L ∧
  (if k = 0 then (0 : ℝ) else (2 : ℝ) ^ (k - 1)) ≤ |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ k

private lemma box_cover_point {L T : ℝ} (hL_pos : 0 < L) (hT_ge : 2 ≤ T)
    {ρ : ℂ} (hre_lo : (1 / 2 : ℝ) ≤ ρ.re) (hre_hi : ρ.re ≤ 1) (him_le : |ρ.im| ≤ T) :
    ∃ k ∈ Finset.range (Nat.log 2 ⌈T⌉₊ + 2), ∃ m ∈ Finset.range (⌊L / 2⌋₊ + 1),
      boxPred L k m ρ := by
  set m : ℕ := ⌊(1 - ρ.re) * L⌋₊
  have h1m_nn : 0 ≤ (1 - ρ.re) * L := mul_nonneg (by linarith) hL_pos.le
  have hm_le : (m : ℝ) ≤ (1 - ρ.re) * L := Nat.floor_le h1m_nn
  have hm_lt : (1 - ρ.re) * L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_re_hi : ρ.re ≤ 1 - (m : ℝ) / L := by
    have : (m : ℝ) / L ≤ 1 - ρ.re := (div_le_iff₀ hL_pos).mpr hm_le
    linarith
  have hm_re_lo : 1 - ((m : ℝ) + 1) / L ≤ ρ.re := by
    have : 1 - ρ.re ≤ ((m : ℝ) + 1) / L := (le_div_iff₀ hL_pos).mpr hm_lt.le
    linarith
  have hm_in : m ∈ Finset.range (⌊L / 2⌋₊ + 1) := by
    rw [Finset.mem_range]
    have hle_half : (1 - ρ.re) * L ≤ L / 2 := by nlinarith
    have : m ≤ ⌊L / 2⌋₊ := Nat.floor_mono hle_half
    omega
  by_cases him1 : |ρ.im| ≤ 1
  · refine ⟨0, Finset.mem_range.mpr (by omega), m, hm_in, hm_re_lo, hm_re_hi, ?_, ?_⟩
    · simp [abs_nonneg]
    · simpa using him1
  · push Not at him1
    set n : ℕ := ⌊|ρ.im|⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by simpa using him1.le)
    set k : ℕ := Nat.log 2 n + 1
    have hk0 : k ≠ 0 := by omega
    have hn_le_ceil : n ≤ ⌈T⌉₊ := by
      have h1 : (n : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
      have h2 : (n : ℝ) ≤ T := h1.trans him_le
      exact_mod_cast (h2.trans (Nat.le_ceil T))
    have hk_in : k ∈ Finset.range (Nat.log 2 ⌈T⌉₊ + 2) := by
      rw [Finset.mem_range]
      have := Nat.log_mono_right (b := 2) hn_le_ceil
      omega
    have him_lo : (2 : ℝ) ^ (k - 1) ≤ |ρ.im| := by
      have hpow : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hpowR : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
      have hnR : (n : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
      have hksub : k - 1 = Nat.log 2 n := by omega
      rw [hksub]
      exact hpowR.trans hnR
    have him_hi : |ρ.im| ≤ (2 : ℝ) ^ k := by
      have hpow : n < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hpowR : (n : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow
      have hnlt : |ρ.im| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    refine ⟨k, hk_in, m, hm_in, hm_re_lo, hm_re_hi, ?_, him_hi⟩
    rw [if_neg hk0]
    exact him_lo

private lemma sum_le_box_double_sum {L : ℝ} {K1 M : ℕ}
    (Z : Finset ℂ) (w : ℂ → ℝ) (hw_nn : ∀ ρ, 0 ≤ w ρ)
    (hcov : ∀ ρ ∈ Z, ∃ k ∈ Finset.range K1, ∃ m ∈ Finset.range M, boxPred L k m ρ) :
    ∑ ρ ∈ Z, w ρ ≤
      ∑ k ∈ Finset.range K1, ∑ m ∈ Finset.range M, ∑ ρ ∈ Z.filter (boxPred L k m), w ρ := by
  simp_rw [Finset.sum_filter]
  have hswap :
      ∑ k ∈ Finset.range K1, ∑ m ∈ Finset.range M, ∑ ρ ∈ Z, (if boxPred L k m ρ then w ρ else 0) =
      ∑ ρ ∈ Z, ∑ k ∈ Finset.range K1, ∑ m ∈ Finset.range M, (if boxPred L k m ρ then w ρ else 0) := by
    calc ∑ k ∈ Finset.range K1, ∑ m ∈ Finset.range M, ∑ ρ ∈ Z, (if boxPred L k m ρ then w ρ else 0)
        = ∑ k ∈ Finset.range K1, ∑ ρ ∈ Z, ∑ m ∈ Finset.range M, (if boxPred L k m ρ then w ρ else 0) := by
          congr 1; ext k; exact Finset.sum_comm
      _ = ∑ ρ ∈ Z, ∑ k ∈ Finset.range K1, ∑ m ∈ Finset.range M, (if boxPred L k m ρ then w ρ else 0) :=
          Finset.sum_comm
  rw [hswap]
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨k₀, hk₀, m₀, hm₀, hP₀⟩ := hcov ρ hρ
  have hm_le : (if boxPred L k₀ m₀ ρ then w ρ else 0) ≤
      ∑ m ∈ Finset.range M, if boxPred L k₀ m ρ then w ρ else 0 :=
    Finset.single_le_sum (f := fun m => if boxPred L k₀ m ρ then w ρ else 0)
      (fun m _ => by split_ifs <;> [exact hw_nn ρ; exact le_refl 0]) hm₀
  rw [if_pos hP₀] at hm_le
  refine hm_le.trans (Finset.single_le_sum
    (f := fun k => ∑ m ∈ Finset.range M, if boxPred L k m ρ then w ρ else 0)
    (fun k _ => Finset.sum_nonneg fun m _ => ?_) hk₀)
  split_ifs
  · exact hw_nn ρ
  · exact le_refl 0

private lemma box_single_bound
    {X y Q k m : ℕ} {T C_dens : ℝ}
    (hC_pos : 0 < C_dens)
    (hX_ge : 100 ≤ X)
    (hL_ge : 120 ≤ Real.log (X : ℝ))
    (hy_le : y ≤ 2 * X)
    (hQ_pos : 1 ≤ Q)
    (hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 79 : ℝ))
    (hT_ge : 2 ≤ T)
    (hT_eq : T = (X : ℝ) ^ (3 / 79 : ℝ))
    (hTk_le : (2 : ℝ) ^ k ≤ 3 * T)
    (Zf : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ)
    (hZf_prop : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Zf q χ,
      DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hDens : ∀ (Qm : ℕ) (σ Tm : ℝ), 1 ≤ Qm → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ Tm →
      ∀ Z : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ,
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ Tm) →
        ∑ q ∈ Finset.range Qm,
          ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          C_dens * (((Qm : ℝ) ^ 2 * Tm) ^ (12 * (1 - σ)))) :
    ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
      ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred (Real.log (X : ℝ)) k m),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (y : ℝ) ^ ρ.re / ‖ρ‖ ≤
    12 * C_dens * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(1 / 10 : ℝ) * (m : ℝ)) := by
  set L : ℝ := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_exp : (X : ℝ) = Real.exp L := (Real.exp_log hX_pos).symm
  have hL_pos : 0 < L := by linarith
  have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hy_le_2X : (y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hy_le
  set Tk : ℝ := (2 : ℝ) ^ k
  have hTk_ge1 : 1 ≤ Tk := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hTk_pos : 0 < Tk := by linarith
  have hpt :
      ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
        ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (y : ℝ) ^ ρ.re / ‖ρ‖ ≤
      (4 * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(m : ℝ))) *
        (∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro χ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro ρ hρ
    have hρ_in := (Finset.mem_filter.mp hρ).1
    have hρ_P := (Finset.mem_filter.mp hρ).2
    obtain ⟨_, hre_lo, hre_hi, _⟩ := hZf_prop (q + 1) χ ρ hρ_in
    have hnorm_ge : (1 / 2 : ℝ) * Tk ≤ ‖ρ‖ := by
      by_cases hk0 : k = 0
      · subst hk0
        have : (1 / 2 : ℝ) ≤ ‖ρ‖ := hre_lo.trans (Complex.re_le_norm ρ)
        simpa [Tk] using this
      · have him_ge : (2 : ℝ) ^ (k - 1) ≤ |ρ.im| := by
          have := hρ_P.2.2.1
          rwa [if_neg hk0] at this
        have hpow_eq : (1 / 2 : ℝ) * Tk = (2 : ℝ) ^ (k - 1) := by
          dsimp only [Tk]
          have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hk1]
          linarith
        rw [hpow_eq]
        exact him_ge.trans (Complex.abs_im_le_norm ρ)
    have hnorm_pos : 0 < ‖ρ‖ := by linarith
    have hy_re : (y : ℝ) ^ ρ.re ≤ 2 * (X : ℝ) * Real.exp (-(m : ℝ)) := by
      have h1 : (y : ℝ) ^ ρ.re ≤ (2 * (X : ℝ)) ^ ρ.re :=
        Real.rpow_le_rpow hy_nn hy_le_2X (by linarith)
      have h2 : (2 * (X : ℝ)) ^ ρ.re = (2 : ℝ) ^ ρ.re * (X : ℝ) ^ ρ.re :=
        Real.mul_rpow (by norm_num) hX_pos.le
      have h2pow : (2 : ℝ) ^ ρ.re ≤ 2 := by
        calc (2 : ℝ) ^ ρ.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hre_hi
          _ = 2 := Real.rpow_one 2
      have hXpow : (X : ℝ) ^ ρ.re ≤ (X : ℝ) * Real.exp (-(m : ℝ)) := by
        calc (X : ℝ) ^ ρ.re ≤ (X : ℝ) ^ (1 - (m : ℝ) / L) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 hρ_P.2.1
          _ = Real.exp (L * (1 - (m : ℝ) / L)) := by rw [hX_exp, ← Real.exp_mul]
          _ = Real.exp (L + -(m : ℝ)) := by
              congr 1
              calc L * (1 - (m : ℝ) / L) = L - L * ((m : ℝ) / L) := by ring
                _ = L - (m : ℝ) := by rw [mul_div_cancel₀ _ hL_pos.ne']
                _ = L + -(m : ℝ) := by ring
          _ = (X : ℝ) * Real.exp (-(m : ℝ)) := by rw [Real.exp_add, ← hX_exp]
      calc (y : ℝ) ^ ρ.re ≤ (2 : ℝ) ^ ρ.re * (X : ℝ) ^ ρ.re := h2 ▸ h1
        _ ≤ 2 * ((X : ℝ) * Real.exp (-(m : ℝ))) :=
            mul_le_mul h2pow hXpow (Real.rpow_nonneg hX_pos.le _) (by norm_num)
        _ = 2 * (X : ℝ) * Real.exp (-(m : ℝ)) := by ring
    have hdiv : (y : ℝ) ^ ρ.re / ‖ρ‖ ≤ 4 * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(m : ℝ)) := by
      have hinv : ((1 / 2 : ℝ) ^ k) = Tk⁻¹ := by
        dsimp only [Tk]
        rw [one_div, inv_pow]
      rw [hinv, div_le_iff₀ hnorm_pos]
      have hmul : 4 * (X : ℝ) * Tk⁻¹ * Real.exp (-(m : ℝ)) * ‖ρ‖ ≥
          4 * (X : ℝ) * Tk⁻¹ * Real.exp (-(m : ℝ)) * ((1 / 2 : ℝ) * Tk) := by
        gcongr
      have hsimp : 4 * (X : ℝ) * Tk⁻¹ * Real.exp (-(m : ℝ)) * ((1 / 2 : ℝ) * Tk) =
          2 * (X : ℝ) * Real.exp (-(m : ℝ)) := by
        field_simp [hTk_pos.ne']
        ring
      linarith
    calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (y : ℝ) ^ ρ.re / ‖ρ‖
        = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * ((y : ℝ) ^ ρ.re / ‖ρ‖) := by
            ring
      _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (4 * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(m : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
      _ = (4 * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(m : ℝ))) *
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by ring
  set σ : ℝ := max (1 / 2 : ℝ) (1 - ((m : ℝ) + 1) / L)
  have hσ_lo : (1 / 2 : ℝ) ≤ σ := le_max_left _ _
  have hσ_hi : σ ≤ 1 := by
    refine max_le (by norm_num) ?_
    have : 0 ≤ ((m : ℝ) + 1) / L := by positivity
    linarith
  have h1mσ_le : 1 - σ ≤ ((m : ℝ) + 1) / L := by
    have : 1 - ((m : ℝ) + 1) / L ≤ σ := le_max_right _ _
    linarith
  have hdens_app := hDens Q σ Tk hQ_pos hσ_lo hσ_hi hTk_ge1
    (fun q _ χ => (Zf q χ).filter (boxPred L k m)) (by
      intro q _ χ ρ hρ
      have h1 := hZf_prop q χ ρ (Finset.mem_filter.mp hρ).1
      have h2 := (Finset.mem_filter.mp hρ).2
      exact ⟨h1.1, max_le h1.2.1 h2.1, h1.2.2.1, h2.2.2.2⟩)
  have hQ2Tk_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 * Tk := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
    nlinarith
  have hQ2Tk_le : (Q : ℝ) ^ 2 * Tk ≤ 3 * (X : ℝ) ^ (5 / 79 : ℝ) := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 / 79 : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 79 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (X : ℝ) ^ ((1 / 79 : ℝ) * 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        _ = (X : ℝ) ^ (2 / 79 : ℝ) := by norm_num
    calc (Q : ℝ) ^ 2 * Tk ≤ (X : ℝ) ^ (2 / 79 : ℝ) * (3 * (X : ℝ) ^ (3 / 79 : ℝ)) := by
          rw [← hT_eq]
          exact mul_le_mul hQ2 hTk_le hTk_pos.le (Real.rpow_nonneg hX_pos.le _)
      _ = 3 * ((X : ℝ) ^ (2 / 79 : ℝ) * (X : ℝ) ^ (3 / 79 : ℝ)) := by ring
      _ = 3 * (X : ℝ) ^ ((2 / 79 : ℝ) + (3 / 79 : ℝ)) := by rw [← Real.rpow_add hX_pos]
      _ = 3 * (X : ℝ) ^ (5 / 79 : ℝ) := by norm_num
  have hdens_exp : ((Q : ℝ) ^ 2 * Tk) ^ (12 * (1 - σ)) ≤
      Real.exp ((9 / 10 : ℝ) * ((m : ℝ) + 1)) := by
    have h1 : ((Q : ℝ) ^ 2 * Tk) ^ (12 * (1 - σ)) ≤
        ((Q : ℝ) ^ 2 * Tk) ^ (12 * (((m : ℝ) + 1) / L)) :=
      Real.rpow_le_rpow_of_exponent_le hQ2Tk_ge1 (by linarith)
    have h2 : ((Q : ℝ) ^ 2 * Tk) ^ (12 * (((m : ℝ) + 1) / L)) ≤
        (3 * (X : ℝ) ^ (5 / 79 : ℝ)) ^ (12 * (((m : ℝ) + 1) / L)) :=
      Real.rpow_le_rpow (by linarith) hQ2Tk_le (by positivity)
    have hbase_pos : 0 < 3 * (X : ℝ) ^ (5 / 79 : ℝ) := by positivity
    have hlog3_le : Real.log 3 ≤ 11 / 10 := by
      have h3 : (3 : ℝ) ≤ Real.exp (11 / 10 : ℝ) := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 6
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h3
    have hlog_base : Real.log (3 * (X : ℝ) ^ (5 / 79 : ℝ)) ≤ (11 / 10 : ℝ) + (5 / 79 : ℝ) * L := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
        Real.log_rpow hX_pos]
      dsimp only [L]
      linarith
    have hexp_le : Real.log (3 * (X : ℝ) ^ (5 / 79 : ℝ)) * (12 * (((m : ℝ) + 1) / L)) ≤
        (9 / 10 : ℝ) * ((m : ℝ) + 1) := by
      have hfac : ((11 / 10 : ℝ) + (5 / 79 : ℝ) * L) * (12 / L) ≤ 9 / 10 := by
        rw [mul_div_assoc', div_le_iff₀ hL_pos]
        linarith
      have hmul1 : Real.log (3 * (X : ℝ) ^ (5 / 79 : ℝ)) * (12 * (((m : ℝ) + 1) / L)) ≤
          ((11 / 10 : ℝ) + (5 / 79 : ℝ) * L) * (12 * (((m : ℝ) + 1) / L)) :=
        mul_le_mul_of_nonneg_right hlog_base (by positivity)
      have hrw : ((11 / 10 : ℝ) + (5 / 79 : ℝ) * L) * (12 * (((m : ℝ) + 1) / L)) =
          (((11 / 10 : ℝ) + (5 / 79 : ℝ) * L) * (12 / L)) * ((m : ℝ) + 1) := by ring
      rw [hrw] at hmul1
      have hmul2 : (((11 / 10 : ℝ) + (5 / 79 : ℝ) * L) * (12 / L)) * ((m : ℝ) + 1) ≤
          (9 / 10 : ℝ) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      exact hmul1.trans hmul2
    calc ((Q : ℝ) ^ 2 * Tk) ^ (12 * (1 - σ))
        ≤ (3 * (X : ℝ) ^ (5 / 79 : ℝ)) ^ (12 * (((m : ℝ) + 1) / L)) := h1.trans h2
      _ = Real.exp (Real.log (3 * (X : ℝ) ^ (5 / 79 : ℝ)) * (12 * (((m : ℝ) + 1) / L))) :=
          Real.rpow_def_of_pos hbase_pos _
      _ ≤ Real.exp ((9 / 10 : ℝ) * ((m : ℝ) + 1)) := Real.exp_le_exp.mpr hexp_le
  have hexp910_le3 : Real.exp (9 / 10 : ℝ) ≤ 3 := by
    have h1 : Real.exp (9 / 10 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hprod_exp : Real.exp (-(m : ℝ)) * Real.exp ((9 / 10 : ℝ) * ((m : ℝ) + 1)) =
      Real.exp (9 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * (m : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
        ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (y : ℝ) ^ ρ.re / ‖ρ‖
      ≤ (4 * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(m : ℝ))) *
          (C_dens * (((Q : ℝ) ^ 2 * Tk) ^ (12 * (1 - σ)))) :=
        hpt.trans (mul_le_mul_of_nonneg_left hdens_app (by positivity))
    _ ≤ (4 * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(m : ℝ))) *
          (C_dens * Real.exp ((9 / 10 : ℝ) * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdens_exp hC_pos.le) (by positivity)
    _ = 4 * C_dens * (X : ℝ) * ((1 / 2 : ℝ) ^ k) *
          (Real.exp (-(m : ℝ)) * Real.exp ((9 / 10 : ℝ) * ((m : ℝ) + 1))) := by ring
    _ = 4 * C_dens * (X : ℝ) * ((1 / 2 : ℝ) ^ k) *
          (Real.exp (9 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ) * (m : ℝ))) := by rw [hprod_exp]
    _ ≤ 4 * C_dens * (X : ℝ) * ((1 / 2 : ℝ) ^ k) *
          (3 * Real.exp (-(1 / 10 : ℝ) * (m : ℝ))) := by gcongr
    _ = 12 * C_dens * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(1 / 10 : ℝ) * (m : ℝ)) := by ring

private lemma zero_sum_bound
    {X y Q : ℕ} {T C_dens : ℝ}
    (hC_pos : 0 < C_dens)
    (hX_ge : 100 ≤ X)
    (hL_ge : 120 ≤ Real.log (X : ℝ))
    (hy_le : y ≤ 2 * X)
    (hQ_pos : 1 ≤ Q)
    (hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 79 : ℝ))
    (hT_ge : 2 ≤ T)
    (hT_eq : T = (X : ℝ) ^ (3 / 79 : ℝ))
    (Zf : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ)
    (hZf_prop : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Zf q χ,
      DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hDens : ∀ (Qm : ℕ) (σ Tm : ℝ), 1 ≤ Qm → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ Tm →
      ∀ Z : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ,
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ Tm) →
        ∑ q ∈ Finset.range Qm,
          ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          C_dens * (((Qm : ℝ) ^ 2 * Tm) ^ (12 * (1 - σ)))) :
    ∑ q ∈ Finset.range Q,
      ∑ χ ∈ primNonprinc (q + 1),
        ∑ ρ ∈ Zf (q + 1) χ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (y : ℝ) ^ ρ.re / ‖ρ‖ ≤
      264 * C_dens * (X : ℝ) := by
  set L : ℝ := Real.log (X : ℝ)
  have hL_pos : 0 < L := by linarith
  have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  set K : ℕ := Nat.log 2 ⌈T⌉₊ + 1
  set M : ℕ := ⌊L / 2⌋₊ + 1
  have hT_ceil_pos : 0 < ⌈T⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h2K_le : ((2 : ℝ) ^ K) ≤ 3 * T := by
    have hpow : 2 ^ (Nat.log 2 ⌈T⌉₊) ≤ ⌈T⌉₊ := Nat.pow_log_le_self 2 hT_ceil_pos.ne'
    have hpowR : (2 : ℝ) ^ (Nat.log 2 ⌈T⌉₊) ≤ (⌈T⌉₊ : ℝ) := by exact_mod_cast hpow
    have hceil_lt : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [K]
    rw [pow_succ]
    linarith
  have hsplit :
      ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
        ∑ ρ ∈ Zf (q + 1) χ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (y : ℝ) ^ ρ.re / ‖ρ‖ ≤
      ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.range M,
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (y : ℝ) ^ ρ.re / ‖ρ‖ := by
    have h1 :
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ Zf (q + 1) χ,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (y : ℝ) ^ ρ.re / ‖ρ‖ ≤
        ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.range M,
            ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (y : ℝ) ^ ρ.re / ‖ρ‖ := by
      apply Finset.sum_le_sum; intro q _
      apply Finset.sum_le_sum; intro χ _
      refine sum_le_box_double_sum (Zf (q + 1) χ) _ (fun ρ =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hy_nn _)) (norm_nonneg _)) ?_
      intro ρ hρ
      obtain ⟨_, hre_lo, hre_hi, him_le⟩ := hZf_prop (q + 1) χ ρ hρ
      exact box_cover_point hL_pos hT_ge hre_lo hre_hi him_le
    refine h1.trans (le_of_eq ?_)
    have hswap1 : ∀ q ∈ Finset.range Q,
        ∑ χ ∈ primNonprinc (q + 1), ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.range M,
          ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (y : ℝ) ^ ρ.re / ‖ρ‖ =
        ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.range M, ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ (Zf (q + 1) χ).filter (boxPred L k m),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (y : ℝ) ^ ρ.re / ‖ρ‖ := by
      intro q _
      rw [Finset.sum_comm]
      congr 1; ext k
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
    congr 1; ext k
    exact Finset.sum_comm
  calc ∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
        ∑ ρ ∈ Zf (q + 1) χ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (y : ℝ) ^ ρ.re / ‖ρ‖
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.range M,
          12 * C_dens * (X : ℝ) * ((1 / 2 : ℝ) ^ k) * Real.exp (-(1 / 10 : ℝ) * (m : ℝ)) := by
        refine hsplit.trans (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m _ => ?_)
        have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hTk_le : (2 : ℝ) ^ k ≤ 3 * T :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le).trans h2K_le
        exact box_single_bound hC_pos hX_ge hL_ge hy_le hQ_pos hQ_le hT_ge hT_eq hTk_le Zf hZf_prop hDens
    _ = 12 * C_dens * (X : ℝ) *
          (∑ k ∈ Finset.range (K + 1), ((1 / 2 : ℝ) ^ k)) *
          (∑ m ∈ Finset.range M, Real.exp (-(1 / 10 : ℝ) * (m : ℝ))) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ 12 * C_dens * (X : ℝ) * 2 * 11 := by
        have hk := geom_sum_half_le (K + 1)
        have hm := geom_sum_exp_neg_tenth_le M
        have h1 : 12 * C_dens * (X : ℝ) * (∑ k ∈ Finset.range (K + 1), ((1 / 2 : ℝ) ^ k)) ≤
            12 * C_dens * (X : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        exact mul_le_mul h1 hm (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    _ = 264 * C_dens * (X : ℝ) := by ring

private lemma char_bound_one
    {X Q q : ℕ} [NeZero q] {T C_exp : ℝ}
    (hC_exp_pos : 0 < C_exp)
    (hX100 : 100 ≤ X)
    (hq2 : 2 ≤ q) (hqQ : q ≤ Q)
    (hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 79 : ℝ))
    (hT2 : 2 ≤ T) (hT_eq : T = (X : ℝ) ^ (3 / 79 : ℝ))
    (χ : DirichletCharacter ℂ q)
    (Z1 Z2 : Finset ℂ)
    (hb1 : ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      (∑ ρ ∈ Z1, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        (X : ℝ) ^ ρ.re / ‖ρ‖) +
      C_exp * ((X : ℝ) * (Real.log ((q * X : ℕ) : ℝ)) ^ 2 / T +
        Real.sqrt (X : ℝ) * (Real.log ((q * X : ℕ) : ℝ)) ^ 2))
    (hb2 : ‖∑ n ∈ Finset.Icc 1 (2 * X), (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      (∑ ρ ∈ Z2, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        ((2 * X : ℕ) : ℝ) ^ ρ.re / ‖ρ‖) +
      C_exp * (((2 * X : ℕ) : ℝ) * (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2 / T +
        Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2)) :
    ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      (∑ ρ ∈ Z2, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        ((2 * X : ℕ) : ℝ) ^ ρ.re / ‖ρ‖) +
      (∑ ρ ∈ Z1, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        (X : ℝ) ^ ρ.re / ‖ρ‖) +
      54 * (C_exp * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have htri : ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 (2 * X), (Λ n : ℂ) * χ (n : ZMod q)‖ +
      ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ := by
    rw [sum_Ioc_eq_sub_Icc]
    exact norm_sub_le _ _
  have hq_le_X : (q : ℝ) ≤ (X : ℝ) := by
    calc (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      _ ≤ (X : ℝ) ^ (1 / 79 : ℝ) := hQ_le
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hlog_qX : Real.log ((q * X : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hle : ((q * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 : ℕ) := by
      push_cast
      nlinarith [sq_nonneg (X : ℝ)]
    calc Real.log ((q * X : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega : 0 < q) (by omega : 0 < X)) hle
      _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_q2X : Real.log ((q * (2 * X) : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hle : ((q * (2 * X) : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 : ℕ) := by
      push_cast
      have h2leX : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
      nlinarith [sq_nonneg (X : ℝ)]
    calc Real.log ((q * (2 * X) : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega : 0 < q) (by omega : 0 < 2 * X)) hle
      _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_qX_nn : 0 ≤ Real.log ((q * X : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ q * X))
  have hlog_q2X_nn : 0 ≤ Real.log ((q * (2 * X) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ q * (2 * X)))
  have hsq_qX : (Real.log ((q * X : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (X : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hlog_qX_nn hlog_qX 2
    linarith [show (3 * Real.log (X : ℝ)) ^ 2 = 9 * (Real.log (X : ℝ)) ^ 2 by ring]
  have hsq_q2X : (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (X : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hlog_q2X_nn hlog_q2X 2
    linarith [show (3 * Real.log (X : ℝ)) ^ 2 = 9 * (Real.log (X : ℝ)) ^ 2 by ring]
  have hT_le_sqrt : T ≤ Real.sqrt (X : ℝ) := by
    rw [hT_eq, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hsqrtX_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) / T := by
    rw [le_div_iff₀ (by linarith : 0 < T)]
    calc Real.sqrt (X : ℝ) * T ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hT_le_sqrt (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
  have hsqrt2X_le : Real.sqrt ((2 * X : ℕ) : ℝ) ≤ 2 * (X : ℝ) / T := by
    have h1 : Real.sqrt ((2 * X : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (X : ℝ)]
    linarith [show 2 * ((X : ℝ) / T) = 2 * (X : ℝ) / T by ring]
  set E : ℝ := C_exp * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T
  have herr1 : C_exp * ((X : ℝ) * (Real.log ((q * X : ℕ) : ℝ)) ^ 2 / T +
      Real.sqrt (X : ℝ) * (Real.log ((q * X : ℕ) : ℝ)) ^ 2) ≤ 18 * E := by
    have h1 : (X : ℝ) * (Real.log ((q * X : ℕ) : ℝ)) ^ 2 / T ≤
        (X : ℝ) * (9 * (Real.log (X : ℝ)) ^ 2) / T := by
      gcongr
    have h2 : Real.sqrt (X : ℝ) * (Real.log ((q * X : ℕ) : ℝ)) ^ 2 ≤
        ((X : ℝ) / T) * (9 * (Real.log (X : ℝ)) ^ 2) :=
      mul_le_mul hsqrtX_le hsq_qX (sq_nonneg _) (by positivity)
    have h3 : (X : ℝ) * (9 * (Real.log (X : ℝ)) ^ 2) / T +
        ((X : ℝ) / T) * (9 * (Real.log (X : ℝ)) ^ 2) =
        18 * ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T) := by ring
    have hsum := add_le_add h1 h2
    rw [h3] at hsum
    calc C_exp * _ ≤ C_exp * (18 * ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T)) :=
          mul_le_mul_of_nonneg_left hsum hC_exp_pos.le
      _ = 18 * E := by dsimp only [E]; ring
  have herr2 : C_exp * (((2 * X : ℕ) : ℝ) * (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2 / T +
      Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2) ≤ 36 * E := by
    have hcast2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; rfl
    have h1 : ((2 * X : ℕ) : ℝ) * (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2 / T ≤
        (2 * (X : ℝ)) * (9 * (Real.log (X : ℝ)) ^ 2) / T := by
      rw [hcast2X]
      gcongr
    have h2 : Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((q * (2 * X) : ℕ) : ℝ)) ^ 2 ≤
        (2 * (X : ℝ) / T) * (9 * (Real.log (X : ℝ)) ^ 2) :=
      mul_le_mul hsqrt2X_le hsq_q2X (sq_nonneg _) (by positivity)
    have h3 : (2 * (X : ℝ)) * (9 * (Real.log (X : ℝ)) ^ 2) / T +
        (2 * (X : ℝ) / T) * (9 * (Real.log (X : ℝ)) ^ 2) =
        36 * ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T) := by ring
    have hsum := add_le_add h1 h2
    rw [h3] at hsum
    calc C_exp * _ ≤ C_exp * (36 * ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T)) :=
          mul_le_mul_of_nonneg_left hsum hC_exp_pos.le
      _ = 36 * E := by dsimp only [E]; ring
  linarith

private lemma part2_total_bound
    {X B W' p₀ : ℕ} {C_exp C_dens : ℝ}
    (hC_exp_pos : 0 < C_exp) (hC_dens_pos : 0 < C_dens)
    (hX100 : 100 ≤ X) (hlog120 : 120 ≤ Real.log (X : ℝ))
    (hT2 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 79 : ℝ))
    (hlogB : (Real.log (X : ℝ)) ^ B ≤ (X : ℝ) ^ ((1 / 79 : ℝ) - (1 / 80 : ℝ)))
    (herr : 54 * C_exp * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ (1 / 79 : ℝ))
    (hW'1 : 1 ≤ W') (hW'le : (W' : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ))
    (hExp : ∀ (y q : ℕ) [NeZero q], 2 ≤ y → 2 ≤ q →
      ∀ T : ℝ, 2 ≤ T → T ≤ (y : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
          ∃ Z : Finset ℂ,
            (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
              (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) ∧
            ‖∑ n ∈ Finset.Icc 1 y, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
              (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (y : ℝ) ^ ρ.re / ‖ρ‖) +
              C_exp * ((y : ℝ) * (Real.log ((q * y : ℕ) : ℝ)) ^ 2 / T +
                Real.sqrt (y : ℝ) * (Real.log ((q * y : ℕ) : ℝ)) ^ 2))
    (hDens : ∀ (Q : ℕ) (σ T : ℝ), 1 ≤ Q → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ T →
      ∀ Z : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ,
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        ∑ q ∈ Finset.range Q,
          ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          C_dens * (((Q : ℝ) ^ 2 * T) ^ (12 * (1 - σ)))) :
    ∑ r₁ ∈ W'.divisors,
      ∑ r₂ ∈ (Finset.Icc 2 ⌊(Real.log (X : ℝ)) ^ B⌋₊).filter
        (fun r₂ => Squarefree r₂ ∧ Nat.Coprime r₂ W' ∧ (p₀.Prime → ¬ p₀ ∣ r₂)),
        ∑ χ ∈ (Finset.univ.filter
          (fun χ : DirichletCharacter ℂ (r₁ * r₂) => χ.IsPrimitive)).erase 1,
          ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod (r₁ * r₂))‖ ≤
      (528 * C_dens + 1) * (X : ℝ) := by
  set Q : ℕ := ⌊(X : ℝ) ^ (1 / 79 : ℝ)⌋₊
  set T : ℝ := (X : ℝ) ^ (3 / 79 : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 79 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hQ_pos : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 79 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    exact Nat.le_floor (by simpa using h1)
  have hT_le_X : T ≤ (X : ℝ) := by
    calc T = (X : ℝ) ^ (3 / 79 : ℝ) := rfl
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hT_le_2X : T ≤ ((2 * X : ℕ) : ℝ) := by push_cast; linarith
  set R2 : Finset ℕ := (Finset.Icc 2 ⌊(Real.log (X : ℝ)) ^ B⌋₊).filter
    (fun r₂ => Squarefree r₂ ∧ Nat.Coprime r₂ W' ∧ (p₀.Prime → ¬ p₀ ∣ r₂))
  let charSum (q : ℕ) : ℝ :=
    ∑ χ ∈ primNonprinc q, ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod q)‖
  have hcharSum_nn : ∀ q, 0 ≤ charSum q := fun q =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hprod_le_Q : ∀ r₁ ∈ W'.divisors, ∀ r₂ ∈ R2, r₁ * r₂ ≤ Q := by
    intro r₁ hr₁ r₂ hr₂
    have hr1_le : r₁ ≤ W' := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hr₁).1
    have hr2_le : r₂ ≤ ⌊(Real.log (X : ℝ)) ^ B⌋₊ :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := by linarith
    have hr2_R : (r₂ : ℝ) ≤ (Real.log (X : ℝ)) ^ B :=
      le_trans (by exact_mod_cast hr2_le) (Nat.floor_le (pow_nonneg hlog_nn B))
    have hr1_R : (r₁ : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) :=
      le_trans (by exact_mod_cast hr1_le) hW'le
    have hprod_R : ((r₁ * r₂ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 79 : ℝ) := by
      push_cast
      calc (r₁ : ℝ) * (r₂ : ℝ)
          ≤ (X : ℝ) ^ (1 / 80 : ℝ) * (Real.log (X : ℝ)) ^ B :=
            mul_le_mul hr1_R hr2_R (Nat.cast_nonneg r₂) (Real.rpow_nonneg hX_pos.le _)
        _ ≤ (X : ℝ) ^ (1 / 80 : ℝ) * (X : ℝ) ^ ((1 / 79 : ℝ) - (1 / 80 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((1 / 80 : ℝ) + ((1 / 79 : ℝ) - (1 / 80 : ℝ))) :=
            (Real.rpow_add hX_pos _ _).symm
        _ = (X : ℝ) ^ (1 / 79 : ℝ) := by norm_num
    exact Nat.le_floor hprod_R
  have hembed : ∑ r₁ ∈ W'.divisors, ∑ r₂ ∈ R2, charSum (r₁ * r₂) ≤
      ∑ q ∈ Finset.Icc 2 Q, charSum q :=
    sum_mul_le_sum_Icc R2 charSum hcharSum_nn
      (fun r₂ hr₂ => (Finset.mem_filter.mp hr₂).2.2.1)
      (fun r₂ hr₂ => (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1)
      hprod_le_Q
  let Z1 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Finset ℂ :=
    if h : 2 ≤ q ∧ χ.IsPrimitive ∧ χ ≠ 1 then
      Classical.choose (hExp X q (by omega) h.1 T hT2 hT_le_X χ h.2.1 h.2.2)
    else ∅
  let Z2 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Finset ℂ :=
    if h : 2 ≤ q ∧ χ.IsPrimitive ∧ χ ≠ 1 then
      Classical.choose (hExp (2 * X) q (by omega) h.1 T hT2 hT_le_2X χ h.2.1 h.2.2)
    else ∅
  have hZ1_prop : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z1 q χ,
      DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
    intro q _ χ ρ hρ
    dsimp only [Z1] at hρ
    split_ifs at hρ with h
    · exact (Classical.choose_spec (hExp X q (by omega) h.1 T hT2 hT_le_X χ h.2.1 h.2.2)).1 ρ hρ
    · exact absurd hρ (Finset.notMem_empty ρ)
  have hZ2_prop : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z2 q χ,
      DirichletCharacter.LFunction χ ρ = 0 ∧ (1 / 2 : ℝ) ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := by
    intro q _ χ ρ hρ
    dsimp only [Z2] at hρ
    split_ifs at hρ with h
    · exact (Classical.choose_spec (hExp (2 * X) q (by omega) h.1 T hT2 hT_le_2X χ h.2.1 h.2.2)).1 ρ hρ
    · exact absurd hρ (Finset.notMem_empty ρ)
  set errPerChar : ℝ := 54 * (C_exp * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / T)
  have hchar1 : charSum 1 = 0 := by
    dsimp only [charSum]
    rw [primNonprinc_one, Finset.sum_empty]
  have hsum_range : ∑ q ∈ Finset.Icc 2 Q, charSum q = ∑ q ∈ Finset.range Q, charSum (q + 1) :=
    sum_Icc_two_eq_range Q charSum hchar1
  have hrange_bound :
      ∑ q ∈ Finset.range Q, charSum (q + 1) ≤
        (∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ Z2 (q + 1) χ,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              ((2 * X : ℕ) : ℝ) ^ ρ.re / ‖ρ‖) +
        (∑ q ∈ Finset.range Q, ∑ χ ∈ primNonprinc (q + 1),
          ∑ ρ ∈ Z1 (q + 1) χ,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (X : ℝ) ^ ρ.re / ‖ρ‖) +
        (∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ) * errPerChar) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hq_lt : q < Q := Finset.mem_range.mp hq
    by_cases hq0 : q = 0
    · subst hq0
      simp [charSum, primNonprinc_one]
    · have hq2 : 2 ≤ q + 1 := by omega
      have hqQ : q + 1 ≤ Q := by omega
      dsimp only [charSum]
      calc ∑ χ ∈ primNonprinc (q + 1),
            ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod (q + 1))‖
          ≤ ∑ χ ∈ primNonprinc (q + 1),
              (((∑ ρ ∈ Z2 (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                  ((2 * X : ℕ) : ℝ) ^ ρ.re / ‖ρ‖) +
                (∑ ρ ∈ Z1 (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                  (X : ℝ) ^ ρ.re / ‖ρ‖)) + errPerChar) := by
            apply Finset.sum_le_sum
            intro χ hχ
            simp only [primNonprinc, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and] at hχ
            have hcond : 2 ≤ q + 1 ∧ χ.IsPrimitive ∧ χ ≠ 1 := ⟨hq2, hχ.2, hχ.1⟩
            have hb1 := (Classical.choose_spec
              (hExp X (q + 1) (by omega) hq2 T hT2 hT_le_X χ hχ.2 hχ.1)).2
            have hb2 := (Classical.choose_spec
              (hExp (2 * X) (q + 1) (by omega) hq2 T hT2 hT_le_2X χ hχ.2 hχ.1)).2
            have hZ1_eq : Z1 (q + 1) χ = Classical.choose
                (hExp X (q + 1) (by omega) hq2 T hT2 hT_le_X χ hχ.2 hχ.1) := by
              dsimp only [Z1]; rw [dif_pos hcond]
            have hZ2_eq : Z2 (q + 1) χ = Classical.choose
                (hExp (2 * X) (q + 1) (by omega) hq2 T hT2 hT_le_2X χ hχ.2 hχ.1) := by
              dsimp only [Z2]; rw [dif_pos hcond]
            rw [← hZ1_eq] at hb1
            rw [← hZ2_eq] at hb2
            exact char_bound_one hC_exp_pos hX100 hq2 hqQ hQ_le hT2 rfl χ
              (Z1 (q + 1) χ) (Z2 (q + 1) χ) hb1 hb2
        _ = (∑ χ ∈ primNonprinc (q + 1),
              ∑ ρ ∈ Z2 (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                ((2 * X : ℕ) : ℝ) ^ ρ.re / ‖ρ‖) +
            (∑ χ ∈ primNonprinc (q + 1),
              ∑ ρ ∈ Z1 (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (X : ℝ) ^ ρ.re / ‖ρ‖) +
            ((primNonprinc (q + 1)).card : ℝ) * errPerChar := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hz1 := zero_sum_bound hC_dens_pos hX100 hlog120 (by omega : X ≤ 2 * X)
    hQ_pos hQ_le hT2 rfl Z1 hZ1_prop hDens
  have hz2 := zero_sum_bound hC_dens_pos hX100 hlog120 (le_refl (2 * X))
    hQ_pos hQ_le hT2 rfl Z2 hZ2_prop hDens
  have hcard_sum : ∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    calc ∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ)
        ≤ ∑ _q ∈ Finset.range Q, (Q : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have h1 : (primNonprinc (q + 1)).card ≤ q + 1 := card_primNonprinc_le (q + 1)
          have h2 : q + 1 ≤ Q := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
          exact_mod_cast h1.trans h2
      _ = (Q : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have herr_total : (∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ) * errPerChar) ≤ (X : ℝ) := by
    rw [← Finset.sum_mul]
    have herr_nn : 0 ≤ errPerChar := by dsimp only [errPerChar]; positivity
    have hQ2_le : (Q : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 / 79 : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 79 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (X : ℝ) ^ ((1 / 79 : ℝ) * 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        _ = (X : ℝ) ^ (2 / 79 : ℝ) := by norm_num
    have hmul_T : (X : ℝ) ^ (2 / 79 : ℝ) * (X : ℝ) ^ (1 / 79 : ℝ) = T := by
      rw [← Real.rpow_add hX_pos]
      dsimp only [T]
      norm_num
    calc (∑ q ∈ Finset.range Q, ((primNonprinc (q + 1)).card : ℝ)) * errPerChar
        ≤ (Q : ℝ) ^ 2 * errPerChar := mul_le_mul_of_nonneg_right hcard_sum herr_nn
      _ ≤ (X : ℝ) ^ (2 / 79 : ℝ) * errPerChar := mul_le_mul_of_nonneg_right hQ2_le herr_nn
      _ = ((X : ℝ) ^ (2 / 79 : ℝ) * (54 * C_exp * (Real.log (X : ℝ)) ^ 2)) / T * (X : ℝ) := by
          dsimp only [errPerChar]; ring
      _ ≤ ((X : ℝ) ^ (2 / 79 : ℝ) * (X : ℝ) ^ (1 / 79 : ℝ)) / T * (X : ℝ) := by
          gcongr
      _ = (X : ℝ) := by
          rw [hmul_T, div_self (by linarith : T ≠ 0), one_mul]
  have hgoal_eq :
      ∑ r₁ ∈ W'.divisors,
        ∑ r₂ ∈ R2,
          ∑ χ ∈ (Finset.univ.filter
            (fun χ : DirichletCharacter ℂ (r₁ * r₂) => χ.IsPrimitive)).erase 1,
            ‖∑ n ∈ Finset.Ioc X (2 * X), (Λ n : ℂ) * χ (n : ZMod (r₁ * r₂))‖ =
      ∑ r₁ ∈ W'.divisors, ∑ r₂ ∈ R2, charSum (r₁ * r₂) := by
    apply Finset.sum_congr rfl; intro r₁ _
    apply Finset.sum_congr rfl; intro r₂ _
    dsimp only [charSum]
    rw [primNonprinc_eq_any]
  rw [hgoal_eq]
  calc ∑ r₁ ∈ W'.divisors, ∑ r₂ ∈ R2, charSum (r₁ * r₂)
      ≤ ∑ q ∈ Finset.Icc 2 Q, charSum q := hembed
    _ = ∑ q ∈ Finset.range Q, charSum (q + 1) := hsum_range
    _ ≤ 264 * C_dens * (X : ℝ) + 264 * C_dens * (X : ℝ) + (X : ℝ) := by linarith
    _ = (528 * C_dens + 1) * (X : ℝ) := by ring

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨C_exp, hC_exp_pos, hExp⟩ := h1
  obtain ⟨C_dens, hC_dens_pos, hDens_raw⟩ := h2
  have hDens : ∀ (Q : ℕ) (σ T : ℝ), 1 ≤ Q → (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 1 ≤ T →
      ∀ Z : (q : ℕ) → [NeZero q] → DirichletCharacter ℂ q → Finset ℂ,
        (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ ρ ∈ Z q χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        ∑ q ∈ Finset.range Q,
          ∑ χ ∈ primNonprinc (q + 1),
            ∑ ρ ∈ Z (q + 1) χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          C_dens * (((Q : ℝ) ^ 2 * T) ^ (12 * (1 - σ))) := by
    intro Q σ T hQ hσ1 hσ2 hT Z hZ
    have h := hDens_raw Q σ T hQ hσ1 hσ2 hT Z hZ
    refine (le_of_eq ?_).trans h
    apply Finset.sum_congr rfl; intro q _
    rw [primNonprinc_eq_any]
  obtain ⟨c, hc_pos, h3_ev⟩ := h3
  obtain ⟨c₀, hc₀_pos, h4_ev⟩ := h4 c hc_pos
  refine ⟨c₀, hc₀_pos, fun B => ?_⟩
  refine ⟨528 * C_dens + 1, by positivity, ?_⟩
  have hlog_B_ev : ∀ᶠ X : ℕ in Filter.atTop,
      (Real.log (X : ℝ)) ^ B ≤ (X : ℝ) ^ ((1 / 79 : ℝ) - (1 / 80 : ℝ)) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0 : ℝ) < (1 / 79 : ℝ) - (1 / 80 : ℝ))).bound
      (by norm_num : (0 : ℝ) < 1)
    have hcomp := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hcomp, Filter.eventually_ge_atTop 2] with X hX hX2
    have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_gt1.le
    have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
    simp only [Real.norm_eq_abs, one_mul, Real.rpow_natCast] at hX
    rw [abs_of_nonneg (pow_nonneg hlog_nn B), abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at hX
    exact hX
  have hlog_ge_ev : ∀ᶠ X : ℕ in Filter.atTop, 120 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 120)
  have hT_ge2_ev : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ≤ (X : ℝ) ^ (3 / 79 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 79)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  have herr_ev : ∀ᶠ X : ℕ in Filter.atTop,
      54 * C_exp * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ (1 / 79 : ℝ) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 79)).bound
      (show (0 : ℝ) < (54 * C_exp)⁻¹ by positivity)
    have hcomp := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hcomp, Filter.eventually_ge_atTop 2] with X hX hX2
    have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_gt1.le
    have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
    simp only [Real.norm_eq_abs] at hX
    rw [show (Real.log (X : ℝ)) ^ (2 : ℝ) = (Real.log (X : ℝ)) ^ (2 : ℕ) by norm_cast] at hX
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at hX
    have h54 : 0 < 54 * C_exp := by positivity
    calc 54 * C_exp * (Real.log (X : ℝ)) ^ 2
        ≤ 54 * C_exp * ((54 * C_exp)⁻¹ * (X : ℝ) ^ (1 / 79 : ℝ)) :=
          mul_le_mul_of_nonneg_left hX h54.le
      _ = (X : ℝ) ^ (1 / 79 : ℝ) := by field_simp [h54.ne']
  filter_upwards [h3_ev, h4_ev, hlog_B_ev, hlog_ge_ev, hT_ge2_ev, herr_ev,
    Filter.eventually_ge_atTop 100] with X h3X h4X hlogB hlog120 hT2 herr hX100
  obtain ⟨p₀, hp₀_spec, hp₀_zf⟩ := h3X
  refine ⟨p₀, hp₀_spec, fun W' hW'1 hW'sq hW'le hp₀W' => ⟨?_, ?_⟩⟩
  · refine h4X W' hW'1 hW'sq hW'le ?_
    intro d _ hd_dvd hd2 χ hχ_prim hχ_ne β hβ_lo hβ_hi
    have hd_le_W' : d ≤ W' := Nat.le_of_dvd (by omega) hd_dvd
    have hd_le_X : (d : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) :=
      le_trans (by exact_mod_cast hd_le_W') hW'le
    have hp₀d : p₀.Prime → ¬ p₀ ∣ d := fun hp hdvd => hp₀W' hp (hdvd.trans hd_dvd)
    exact hp₀_zf d hd2 hd_le_X hp₀d χ hχ_prim hχ_ne β hβ_lo hβ_hi
  · exact part2_total_bound hC_exp_pos hC_dens_pos hX100 hlog120 hT2 hlogB herr hW'1 hW'le hExp hDens

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1
