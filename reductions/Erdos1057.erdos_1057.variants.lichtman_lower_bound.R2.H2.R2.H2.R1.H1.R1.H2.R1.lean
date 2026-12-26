import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2`
(Lichtman arXiv:2211.09641 Proposition 5.2 / Maynard arXiv:2006.06572 Section 10 sieve asymptotics
for `r in {0, 1}` uniformly on `(K, Y]` at level `332 / 625` with optional roughness filter on `Im`).

We reduce `H2` to three clean inputs:
1. `H1`: Elementary Selberg upper bound sieve on intervals `(A, B]`.
2. `H2`: Elementary Fundamental Lemma active Buchstab-sieve discrepancy bound at fixed endpoint
   `X = floor(c * x)` with truncation `z_0 = floor(x ^ (1 / (50 * R)))`, `R = floor(10 log log x) + 1`.
3. `H3`: Quadrilinear stopped Type II sieve estimate (Lichtman Propositions 5.1 and 12.2 / Maynard
   Proposition 10.1) at fixed endpoint `X = floor(c * x)` for stopped Buchstab divisors in `(w, w * z]`.

Inside `main`, we completely formalize:
1. Elementary Euler totient upper bound `sum_{u in box} 1 / phi(q(u)) <= 256` (valid for both
   full `Im0` and filtered `Im subseteq Im0`).
2. Elimination of uniformity `forall k in (K, Y]` via a constant-size monotonicity grid of
   fixed endpoints `k_j = floor(c_j * x)` using `H1` and the pointwise bound `w_1(n) <= 6 * w_0(n)`.
3. Elimination of the lower endpoint `Nat.sqrt Y` (using `q(u) > sqrt Y` so no `n in (1, sqrt Y]`
   satisfies `n = 1 [MOD q(u)]`, and the coprime sum is `O(sqrt x)`).
4. Exact Finset stopping-time Buchstab identity by induction on `B`, decomposing both `r = 0`
   and `r = 1` weights into active Fundamental-Lemma sums (`H2`) plus stopped Type II sums (`H3`).
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1

/-- Selberg upper bound sieve: the number of `z`-rough integers in `(A, B]` is at most
`(B - A) / log z + z ^ 2` for `A <= B` and `2 <= z`. -/
def H1 : Prop :=
  ∀ (A B z : ℕ), A ≤ B → 2 ≤ z →
    (((Finset.Ioc A B).filter (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) / Real.log (z : ℝ) + (z : ℝ) ^ 2

/-- Fundamental Lemma active Buchstab-sieve discrepancy bound at fixed endpoint `X = ⌊c * x⌋₊`
with truncation `R = ⌊10 * log (log x)⌋₊ + 1` and `z₀ = ⌊x ^ (1 / (50 * R))⌋₊`, at level `332 / 625`
with optional `x ^ 0.2844`-roughness filter on `Im`. -/
def H2 : Prop :=
  ∀ c r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    0 < c → c ≤ 2 →
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊r₁ * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊r₂ * x ^ (1249 / 40000 : ℝ)⌋₊
        let Is := Finset.Ioc ⌊s₁ * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊s₂ * x ^ (1247 / 80000 : ℝ)⌋₊
        let It := Finset.Ioc ⌊t₁ * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊t₂ * x ^ (1247 / 80000 : ℝ)⌋₊
        let Im0 := Finset.Ioc ⌊m₁ * x ^ (293 / 625 : ℝ)⌋₊ ⌊m₂ * x ^ (293 / 625 : ℝ)⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let X := ⌊c * x⌋₊
        let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
        let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
        let R := ⌊10 * Real.log (Real.log x)⌋₊ + 1
        let z₀ := ⌊x ^ ((1 : ℝ) / (50 * (R : ℝ)))⌋₊
        let act (d₀ : ℕ) := (Finset.Icc 1 w).filter (fun d =>
          Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
        let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
        let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
          (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
          (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ d ∈ act 1, (-1 : ℝ) ^ d.primeFactors.card *
            (if d ∣ n ∧ ∀ p ∈ (n / d).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u| ≤
          ε * x / Real.log x ∧
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime, ∑ d ∈ act p₀, (-1 : ℝ) ^ d.primeFactors.card *
            (if p₀ * d ∣ n ∧ ∀ p ∈ (n / (p₀ * d)).primeFactors, z₀ < p then (1 : ℝ) else 0)) *
            Δ n u| ≤
          ε * x / Real.log x

/-- Quadrilinear stopped Type II sieve estimate (Lichtman Propositions 5.1 and 12.2 / Maynard
Proposition 10.1) at fixed endpoint `X = ⌊c * x⌋₊` for stopped Buchstab divisors in `(w, w * z]`,
at level `332 / 625` with optional `x ^ 0.2844`-roughness filter on `Im`. -/
def H3 : Prop :=
  ∀ c r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    0 < c → c ≤ 2 →
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊r₁ * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊r₂ * x ^ (1249 / 40000 : ℝ)⌋₊
        let Is := Finset.Ioc ⌊s₁ * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊s₂ * x ^ (1247 / 80000 : ℝ)⌋₊
        let It := Finset.Ioc ⌊t₁ * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊t₂ * x ^ (1247 / 80000 : ℝ)⌋₊
        let Im0 := Finset.Ioc ⌊m₁ * x ^ (293 / 625 : ℝ)⌋₊ ⌊m₂ * x ^ (293 / 625 : ℝ)⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let X := ⌊c * x⌋₊
        let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
        let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
        let R := ⌊10 * Real.log (Real.log x)⌋₊ + 1
        let z₀ := ⌊x ^ ((1 : ℝ) / (50 * (R : ℝ)))⌋₊
        let stp (d₀ : ℕ) := (Finset.Icc 1 (w * z)).filter (fun d =>
          1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
            ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
        let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
        let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
          (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
          (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ d ∈ stp 1, (-1 : ℝ) ^ d.primeFactors.card *
            (if d ∣ n ∧ ∀ p ∈ (n / d).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0)) * Δ n u| ≤
          ε * x / Real.log x ∧
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime, ∑ d ∈ stp p₀, (-1 : ℝ) ^ d.primeFactors.card *
            (if p₀ * d ∣ n ∧ ∀ p ∈ (n / (p₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0)) *
            Δ n u| ≤
          ε * x / Real.log x

section Helpers

/- Section 1: Elementary Euler totient upper bound on `box` -/

private lemma totient_mul_ge (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
      have hgtot_pos : 0 < (a.gcd b).totient := Nat.totient_pos.mpr hgpos
      have hgtot_le : (a.gcd b).totient ≤ a.gcd b := Nat.totient_le _
      have heq := Nat.totient_gcd_mul_totient_mul a b
      have hmul : (a.gcd b).totient * (a.totient * b.totient) ≤ (a.gcd b).totient * (a * b).totient := by
        calc (a.gcd b).totient * (a.totient * b.totient)
            ≤ (a.gcd b) * (a.totient * b.totient) := Nat.mul_le_mul_right _ hgtot_le
          _ = a.totient * b.totient * a.gcd b := by ring
          _ = (a.gcd b).totient * (a * b).totient := heq.symm
      exact Nat.le_of_mul_le_mul_left hmul hgtot_pos

private lemma nat_div_totient_eq_powerset_sum {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hprod : ((Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hpm1_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hprod_pm1_pos : 0 < ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) :=
    Finset.prod_pos hpm1_pos
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' hprod_pm1_pos.ne']
    linarith
  rw [hratio]
  have hone : ∀ p ∈ n.primeFactors,
      (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_cast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
      have : p = (p - 1) + 1 := by omega
      exact_mod_cast this
    have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (hpm1_pos p hp).ne'
    rw [hp_cast]
    field_simp
  rw [Finset.prod_congr rfl hone, Finset.prod_one_add]

private lemma sum_div_totient_le (B : ℕ) :
    ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (B : ℝ) := by
  let P := (Finset.Icc 1 B).filter Nat.Prime
  have hsub_pf : ∀ n ∈ Finset.Icc 1 B, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hnI := Finset.mem_Icc.mp hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le,
      le_trans (Nat.le_of_dvd (by omega) hdvd) hnI.2⟩, hpr⟩
  have hrewrite : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hstep1 : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
        ∑ n ∈ Finset.Icc 1 B, ∑ T ∈ P.powerset,
          if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [nat_div_totient_eq_powerset_sum (Finset.mem_Icc.mp hn).1, ← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hTn
        refine ⟨hTn.trans (hsub_pf n hn), ?_⟩
        refine Finset.prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors (hTn hp)).prime) ?_
        intro p hp
        exact Nat.dvd_of_mem_primeFactors (hTn hp)
      · rintro ⟨hTP, hdvd⟩ p hpT
        have hpP : p ∈ P := hTP hpT
        have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
        have hpn : p ∣ n := dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, by have := (Finset.mem_Icc.mp hn).1; omega⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hrewrite]
  have hmult_card : ∀ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
        (B : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
    intro T hTP
    set d := ∏ p ∈ T, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hTP hp)).2.pos)
    have hcard_nat : ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card ≤ B / d := by
      have himg : (Finset.Icc 1 B).filter (fun n => d ∣ n) ⊆ (Finset.Icc 1 (B / d)).image (fun k => d * k) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnB⟩, k, rfl⟩ := hn
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_mul_pos_left (by omega : 0 < d * k)
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnB)
      calc ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card
          ≤ ((Finset.Icc 1 (B / d)).image (fun k => d * k)).card := Finset.card_le_card himg
        _ ≤ (Finset.Icc 1 (B / d)).card := Finset.card_image_le
        _ ≤ B / d := by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl]
    have hcast : (∏ p ∈ T, (p : ℝ)) = (d : ℝ) := by simp [d]
    rw [hcast]
    calc (((Finset.Icc 1 B).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ((B / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (B : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hbound1 : ∑ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
        (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤
      (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_le_sum (fun T hTP => ?_)
    have hprod_nn : 0 ≤ ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    calc (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
        ≤ ((B : ℝ) / (∏ p ∈ T, (p : ℝ))) * (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hmult_card T hTP) hprod_nn
      _ = (B : ℝ) * ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          congr 1
          refine Finset.prod_congr rfl (fun p _ => ?_)
          ring
  have hprod_le_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))
        ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
          refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))]
      _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) :=
          (Real.exp_sum P _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hsub2 : P ⊆ Finset.Icc 2 B := by
            intro p hp
            have h := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨h.2.two_le, (Finset.mem_Icc.mp h.1).2⟩
          calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
              ≤ ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
            _ ≤ 1 := by
                have htelesc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 2 m,
                    (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih =>
                    cases m with
                    | zero => simp
                    | succ r =>
                      have hsum_eq : ∑ k ∈ Finset.Icc 2 (r + 2),
                          (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) =
                          1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by
                        clear ih
                        induction r with
                        | zero => norm_num [Finset.Icc_self]
                        | succ j ihj =>
                          have hsplit : Finset.Icc 2 (j + 3) = insert (j + 3) (Finset.Icc 2 (j + 2)) := by
                            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                          rw [hsplit, Finset.sum_insert (by simp), ihj]
                          have hne1 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hne2 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hsub1 : ((j + 3 - 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by norm_cast
                          rw [hsub1]
                          have hcast : ((j + 3 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
                          rw [hcast]
                          field_simp
                          ring
                      rw [hsum_eq]
                      have : (0 : ℝ) ≤ (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by positivity
                      linarith
                exact htelesc B
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
      ≤ (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := hbound1
    _ ≤ (B : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left hprod_le_exp (Nat.cast_nonneg B)
    _ ≤ (B : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp3 (Nat.cast_nonneg B)
    _ = 3 * (B : ℝ) := by ring

private lemma sum_inv_totient_Ioc_le {A B : ℕ} (hA : 1 ≤ A) (hBA : (B : ℝ) ≤ (4 / 3 : ℝ) * (A : ℝ)) :
    ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  calc ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (Nat.totient n : ℝ)
      ≤ ∑ n ∈ Finset.Ioc A B, ((n : ℝ) / (A : ℝ)) / (Nat.totient n : ℝ) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hAn : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
        have h1le : (1 : ℝ) ≤ (n : ℝ) / (A : ℝ) := (one_le_div hApos).mpr hAn
        exact div_le_div_of_nonneg_right h1le (Nat.cast_nonneg _)
    _ = (1 / (A : ℝ)) * ∑ n ∈ Finset.Ioc A B, (n : ℝ) / (Nat.totient n : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        ring
    _ ≤ (1 / (A : ℝ)) * ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn
        have h := Finset.mem_Ioc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    _ ≤ (1 / (A : ℝ)) * (3 * (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_div_totient_le B) (by positivity)
    _ ≤ (1 / (A : ℝ)) * (3 * ((4 / 3 : ℝ) * (A : ℝ))) := by gcongr
    _ = 4 := by field_simp

private lemma sum_inv_totient_box_le
    (Ir Is It Im : Finset ℕ)
    (hIr : ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) ≤ 4)
    (hIs : ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) ≤ 4)
    (hIt : ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) ≤ 4)
    (hIm : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4)
    (hIr0 : ∀ r ∈ Ir, 0 < r) (hIs0 : ∀ s ∈ Is, 0 < s)
    (hIt0 : ∀ t ∈ It, 0 < t) (hIm0 : ∀ m ∈ Im, 0 < m) :
    ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 := by
  have hpt : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by
    intro u hu
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hu).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 : u.2.2.1 ∈ It :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 : u.2.2.2 ∈ Im :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    have hp1 : 0 < Nat.totient u.1 := Nat.totient_pos.mpr (hIr0 u.1 hu1)
    have hp2 : 0 < Nat.totient u.2.1 := Nat.totient_pos.mpr (hIs0 u.2.1 hu2)
    have hp3 : 0 < Nat.totient u.2.2.1 := Nat.totient_pos.mpr (hIt0 u.2.2.1 hu3)
    have hp4 : 0 < Nat.totient u.2.2.2 := Nat.totient_pos.mpr (hIm0 u.2.2.2 hu4)
    have hmul : Nat.totient u.1 * Nat.totient u.2.1 * Nat.totient u.2.2.1 * Nat.totient u.2.2.2 ≤
        Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) := by
      have h12 := totient_mul_ge u.1 u.2.1
      have h123 := le_trans (Nat.mul_le_mul_right _ h12) (totient_mul_ge (u.1 * u.2.1) u.2.2.1)
      exact le_trans (Nat.mul_le_mul_right _ h123) (totient_mul_ge (u.1 * u.2.1 * u.2.2.1) u.2.2.2)
    have hmul_r : ((Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
        (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ)) ≤
        (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by
      exact_mod_cast hmul
    have hpos_r : 0 < (Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
        (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ) := by positivity
    calc (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
        ≤ (1 : ℝ) / ((Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
            (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ)) :=
          one_div_le_one_div_of_le hpos_r hmul_r
      _ = ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
            ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by
          field_simp
  calc ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
      ≤ ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
          ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
            ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ)) * (∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ)) *
          (∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ)) * (∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ)) := by
        simp_rw [Finset.sum_product]
        have h1 : ∀ r s t, ∑ m ∈ Im,
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) *
              ((1 : ℝ) / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) =
            (((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) *
              ((1 : ℝ) / (Nat.totient t : ℝ))) * ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) :=
          fun r s t => (Finset.mul_sum Im _ _).symm
        simp_rw [h1, ← Finset.sum_mul]
        congr 1
        have h2 : ∀ r s, ∑ t ∈ It,
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) *
              ((1 : ℝ) / (Nat.totient t : ℝ)) =
            (((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ))) *
              ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) :=
          fun r s => (Finset.mul_sum It _ _).symm
        simp_rw [h2, ← Finset.sum_mul]
        congr 1
        have h3 : ∀ r, ∑ s ∈ Is,
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) =
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) :=
          fun r => (Finset.mul_sum Is _ _).symm
        simp_rw [h3, ← Finset.sum_mul]
    _ ≤ 4 * 4 * 4 * 4 := by
        have h1 : 0 ≤ ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h2 : 0 ≤ ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h3 : 0 ≤ ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h4 : 0 ≤ ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        gcongr
    _ = 256 := by norm_num

/- Section 2: Exact Finset Stopping-Time Buchstab Identity -/

private lemma rough_step_prime {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (if ∀ q ∈ m.primeFactors, p < q then (1 : ℝ) else 0) =
      (if ∀ q ∈ m.primeFactors, p - 1 < q then (1 : ℝ) else 0) -
        (if p ∣ m ∧ ∀ q ∈ (m / p).primeFactors, p ≤ q then (1 : ℝ) else 0) := by
  have hm0 : m ≠ 0 := by omega
  by_cases hgt : ∀ q ∈ m.primeFactors, p < q
  · have hge : ∀ q ∈ m.primeFactors, p - 1 < q := fun q hq => lt_of_le_of_lt (Nat.sub_le p 1) (hgt q hq)
    have hndvd : ¬ (p ∣ m) := by
      intro hdvd
      have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩
      exact lt_irrefl p (hgt p hmem)
    have hnot : ¬ (p ∣ m ∧ ∀ q ∈ (m / p).primeFactors, p ≤ q) := fun h => hndvd h.1
    rw [if_pos hgt, if_pos hge, if_neg hnot]; norm_num
  · by_cases hge : ∀ q ∈ m.primeFactors, p - 1 < q
    · have hp_mem : p ∈ m.primeFactors := by
        push_neg at hgt
        obtain ⟨q, hq, hqp⟩ := hgt
        have hqge : p - 1 < q := hge q hq
        have hqp_eq : q = p := by omega
        rwa [← hqp_eq]
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
      have hdiv_ge : ∀ q ∈ (m / p).primeFactors, p ≤ q := by
        intro q hq
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_m : q ∣ m := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpdvd)
        have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm0⟩
        have := hge q hq_mem
        omega
      rw [if_neg hgt, if_pos hge, if_pos ⟨hpdvd, hdiv_ge⟩]; norm_num
    · have hnot : ¬ (p ∣ m ∧ ∀ q ∈ (m / p).primeFactors, p ≤ q) := by
        rintro ⟨hpdvd, hdiv⟩
        push_neg at hge
        obtain ⟨q, hq, hqle⟩ := hge
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hp2 : 2 ≤ p := hp.two_le
        have hqp_ne : q ≠ p := by omega
        have hq_cop : Nat.Coprime q p := (hq_prime.coprime_iff_not_dvd).mpr (fun hd => hqp_ne ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq_prime.ne_one))
        have hq_dvd_div : q ∣ m / p := by
          have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
          rw [← hm_eq] at hq_dvd_m
          exact hq_cop.dvd_of_dvd_mul_left hq_dvd_m
        have hmdiv0 : m / p ≠ 0 := by
          have hple : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
          exact Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, hple⟩
        have hq_in_div : q ∈ (m / p).primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_div, hmdiv0⟩
        have := hdiv q hq_in_div
        omega
      rw [if_neg hgt, if_neg hge, if_neg hnot]; norm_num

private lemma minFac_mul_of_lt {p d : ℕ} (hp : p.Prime) (hd1 : 1 < d)
    (hpf : ∀ q ∈ d.primeFactors, q < p) :
    (p * d).minFac = d.minFac := by
  have hd_mf_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_mf_dvd : d.minFac ∣ d := Nat.minFac_dvd d
  have hd_mf_mem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hd_mf_prime, hd_mf_dvd, by omega⟩
  have hd_mf_lt : d.minFac < p := hpf d.minFac hd_mf_mem
  have hpd_gt1 : 1 < p * d := by nlinarith [hp.two_le]
  have hmf_prime : (p * d).minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_le : (p * d).minFac ≤ d.minFac := Nat.minFac_le_of_dvd hd_mf_prime.two_le (dvd_mul_of_dvd_right hd_mf_dvd p)
  have hmf_dvd : (p * d).minFac ∣ p * d := Nat.minFac_dvd (p * d)
  have hmf_dvd_d : (p * d).minFac ∣ d := by
    rcases hmf_prime.dvd_mul.mp hmf_dvd with h1 | h2
    · have := (hp.eq_one_or_self_of_dvd _ h1).resolve_left hmf_prime.ne_one
      omega
    · exact h2
  have hd_le : d.minFac ≤ (p * d).minFac := Nat.minFac_le_of_dvd hmf_prime.two_le hmf_dvd_d
  omega

private lemma squarefree_mul_prime_of_not_dvd {p d : ℕ} (hp : p.Prime) (hd : Squarefree d)
    (hndvd : ¬ p ∣ d) : Squarefree (p * d) := by
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hd⟩

private lemma card_primeFactors_mul_prime {p d : ℕ} (hp : p.Prime) (hd0 : d ≠ 0) (hndvd : ¬ p ∣ d) :
    (p * d).primeFactors.card = d.primeFactors.card + 1 := by
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  rw [hcop.primeFactors_mul, hp.primeFactors, Finset.card_union_of_disjoint]
  · simp [add_comm]
  · rw [Finset.disjoint_singleton_left]
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors hmem)

private lemma buchstab_step_not_prime {z₀ w k d₀ m : ℕ} (hd₀1 : 1 ≤ d₀) (hd₀w : d₀ ≤ w) (hm : 1 ≤ m)
    (hp : ¬ (k + 1).Prime)
    (ih : (if ∀ q ∈ m.primeFactors, k < q then (1 : ℝ) else 0) =
      (∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
          Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ k),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) +
      (∑ d ∈ (Finset.Icc 1 (w * k)).filter (fun d =>
          1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
            ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ k),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0))) :
    (if ∀ q ∈ m.primeFactors, k + 1 < q then (1 : ℝ) else 0) =
      (∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
          Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ k + 1),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) +
      (∑ d ∈ (Finset.Icc 1 (w * (k + 1))).filter (fun d =>
          1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
            ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ k + 1),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) := by
  have hpf_iff : (∀ q ∈ m.primeFactors, k + 1 < q) ↔ (∀ q ∈ m.primeFactors, k < q) := by
    constructor
    · intro h q hq; have := h q hq; omega
    · intro h q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hqk := h q hq
      have hqne : q ≠ k + 1 := fun heq => hp (heq ▸ hq_prime)
      omega
  have hact_eq : (Finset.Icc 1 w).filter (fun d =>
        Squarefree d ∧ d₀ * d ≤ w ∧ ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k + 1) =
      (Finset.Icc 1 w).filter (fun d =>
        Squarefree d ∧ d₀ * d ≤ w ∧ ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hI, hsq, hle, hpf⟩
      refine ⟨hI, hsq, hle, fun q hq => ?_⟩
      have h1 := hpf q hq
      have hqne : q ≠ k + 1 := fun heq => hp (heq ▸ Nat.prime_of_mem_primeFactors hq)
      exact ⟨h1.1, by omega⟩
    · rintro ⟨hI, hsq, hle, hpf⟩
      exact ⟨hI, hsq, hle, fun q hq => ⟨(hpf q hq).1, by have := (hpf q hq).2; omega⟩⟩
  have hstop_eq : (Finset.Icc 1 (w * (k + 1))).filter (fun d =>
        1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
          ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k + 1) =
      (Finset.Icc 1 (w * k)).filter (fun d =>
        1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
          ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd1', _⟩, hd1, hsq, hgtw, hlew, hpf⟩
      have hpfk : ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k := by
        intro q hq
        have h1 := hpf q hq
        have hqne : q ≠ k + 1 := fun heq => hp (heq ▸ Nat.prime_of_mem_primeFactors hq)
        exact ⟨h1.1, by omega⟩
      have hmf_le_k : d.minFac ≤ k := by
        have hmem : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩
        exact (hpfk d.minFac hmem).2
      have hd_le_wk : d ≤ w * k := by
        have h1 : d / d.minFac ≤ w := by nlinarith
        have h2 : d = (d / d.minFac) * d.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd d)).symm
        calc d = (d / d.minFac) * d.minFac := h2
          _ ≤ w * k := Nat.mul_le_mul h1 hmf_le_k
      exact ⟨⟨hd1', hd_le_wk⟩, hd1, hsq, hgtw, hlew, hpfk⟩
    · rintro ⟨⟨hd1', hd_le_wk⟩, hd1, hsq, hgtw, hlew, hpfk⟩
      exact ⟨⟨hd1', le_trans hd_le_wk (Nat.mul_le_mul_left w (by omega))⟩,
        hd1, hsq, hgtw, hlew, fun q hq => ⟨(hpfk q hq).1, by have := (hpfk q hq).2; omega⟩⟩
  rw [if_congr hpf_iff rfl rfl, hact_eq, hstop_eq]
  exact ih

private lemma buchstab_act_ndvd {z₀ w k d₀ : ℕ} (hp : (k + 1).Prime) :
    ((Finset.Icc 1 w).filter (fun d =>
      Squarefree d ∧ d₀ * d ≤ w ∧ ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k + 1)).filter (fun d => ¬ (k + 1) ∣ d) =
    (Finset.Icc 1 w).filter (fun d =>
      Squarefree d ∧ d₀ * d ≤ w ∧ ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k) := by
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hI, hsq, hle, hpf⟩, hndvd⟩
    refine ⟨hI, hsq, hle, fun q hq => ?_⟩
    have h1 := hpf q hq
    have hqne : q ≠ k + 1 := fun heq => hndvd (heq ▸ Nat.dvd_of_mem_primeFactors hq)
    exact ⟨h1.1, by omega⟩
  · rintro ⟨hI, hsq, hle, hpf⟩
    refine ⟨⟨hI, hsq, hle, fun q hq => ⟨(hpf q hq).1, by have := (hpf q hq).2; omega⟩⟩, ?_⟩
    intro hdvd
    have hmem : k + 1 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
    have := (hpf (k + 1) hmem).2; omega

private lemma buchstab_stop_ndvd {z₀ w k d₀ : ℕ} (hd₀1 : 1 ≤ d₀) (hp : (k + 1).Prime) :
    ((Finset.Icc 1 (w * (k + 1))).filter (fun d =>
      1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
        ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k + 1)).filter (fun d => ¬ (k + 1) ∣ d) =
    (Finset.Icc 1 (w * k)).filter (fun d =>
      1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
        ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k) := by
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1', _⟩, hd1, hsq, hgtw, hlew, hpf⟩, hndvd⟩
    have hpfk : ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k := by
      intro q hq; have h1 := hpf q hq
      have hqne : q ≠ k + 1 := fun heq => hndvd (heq ▸ Nat.dvd_of_mem_primeFactors hq)
      exact ⟨h1.1, by omega⟩
    have hmf_le_k : d.minFac ≤ k := by
      have hmem : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩
      exact (hpfk d.minFac hmem).2
    have hd_le_wk : d ≤ w * k := by
      have h1 : d / d.minFac ≤ w := by nlinarith
      have h2 : d = (d / d.minFac) * d.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd d)).symm
      calc d = (d / d.minFac) * d.minFac := h2
        _ ≤ w * k := Nat.mul_le_mul h1 hmf_le_k
    exact ⟨⟨hd1', hd_le_wk⟩, hd1, hsq, hgtw, hlew, hpfk⟩
  · rintro ⟨⟨hd1', hd_le_wk⟩, hd1, hsq, hgtw, hlew, hpfk⟩
    have hd_le_wp : d ≤ w * (k + 1) := le_trans hd_le_wk (Nat.mul_le_mul_left w (by omega))
    refine ⟨⟨⟨hd1', hd_le_wp⟩, hd1, hsq, hgtw, hlew,
      fun q hq => ⟨(hpfk q hq).1, by have := (hpfk q hq).2; omega⟩⟩, ?_⟩
    intro hdvd
    have hmem : k + 1 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
    have := (hpfk (k + 1) hmem).2; omega

private lemma buchstab_stopping_identity (z₀ w : ℕ) (B : ℕ) (hB : z₀ ≤ B) :
    ∀ (d₀ : ℕ), 1 ≤ d₀ → d₀ ≤ w →
      ∀ (m : ℕ), 1 ≤ m →
        (if ∀ q ∈ m.primeFactors, B < q then (1 : ℝ) else 0) =
          (∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
              Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ B),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) +
          (∑ d ∈ (Finset.Icc 1 (w * B)).filter (fun d =>
              1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
                ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ B),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) := by
  induction B, hB using Nat.le_induction with
  | base =>
    intro d₀ hd₀1 hd₀w m hm
    have hact : (Finset.Icc 1 w).filter (fun d =>
        Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z₀) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd1, _⟩, _, _, hpf⟩
        by_contra hne1
        have hne0 : d ≠ 0 := by omega
        have hmf_mem : d.minFac ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd d, hne0⟩
        have := hpf d.minFac hmf_mem
        omega
      · rintro rfl
        refine ⟨⟨le_refl 1, by omega⟩, squarefree_one, by simpa using hd₀w, by simp⟩
    have hstop : (Finset.Icc 1 (w * z₀)).filter (fun d =>
        1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
          ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z₀) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro _ hd1 _ _ _ hpf
      have hmf_mem : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩
      have := hpf d.minFac hmf_mem
      omega
    rw [hact, hstop, Finset.sum_singleton, Finset.sum_empty, add_zero,
        Nat.primeFactors_one, Finset.card_empty, pow_zero, one_mul, Nat.div_one]
    simp only [one_dvd, true_and]
  | succ k hk ih =>
    intro d₀ hd₀1 hd₀w m hm
    set p := k + 1
    by_cases hp : p.Prime
    · have hp_gt : z₀ < p := by omega
      have hstep := rough_step_prime hp hm
      have hp_sub : p - 1 = k := by omega
      rw [hp_sub] at hstep
      let actP := (Finset.Icc 1 w).filter (fun d =>
        Squarefree d ∧ d₀ * d ≤ w ∧ ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ p)
      let actK := (Finset.Icc 1 w).filter (fun d =>
        Squarefree d ∧ d₀ * d ≤ w ∧ ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k)
      let stopP := (Finset.Icc 1 (w * p)).filter (fun d =>
        1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
          ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ p)
      let stopK := (Finset.Icc 1 (w * k)).filter (fun d =>
        1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
          ∀ q ∈ d.primeFactors, z₀ < q ∧ q ≤ k)
      have hact_ndvd : actP.filter (fun d => ¬ p ∣ d) = actK := buchstab_act_ndvd hp
      have hstop_ndvd : stopP.filter (fun d => ¬ p ∣ d) = stopK := buchstab_stop_ndvd hd₀1 hp
      by_cases hd₀p : d₀ * p ≤ w
      · -- Subcase B: d₀ * p ≤ w
        have hact_dvd : actP.filter (fun d => p ∣ d) =
            ((Finset.Icc 1 w).filter (fun d' =>
              Squarefree d' ∧ (d₀ * p) * d' ≤ w ∧ ∀ q ∈ d'.primeFactors, z₀ < q ∧ q ≤ k)).image (fun d' => p * d') := by
          ext d
          simp only [actP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hd1, hdw⟩, hsq, hle, hpf⟩, hdvd⟩
            obtain ⟨d', rfl⟩ := hdvd
            have hd'1 : 1 ≤ d' := Nat.pos_of_mul_pos_left (by omega : 0 < p * d')
            have hd'w : d' ≤ w := le_trans (Nat.le_mul_of_pos_left d' hp.pos) hdw
            have hsq' : Squarefree d' := hsq.squarefree_of_dvd (dvd_mul_left d' p)
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              have hpp : p * p ∣ p * d' := mul_dvd_mul_left p hpd'
              exact hp.not_isUnit (hsq p hpp)
            refine ⟨d', ⟨⟨hd'1, hd'w⟩, hsq', by linarith, fun q hq => ?_⟩, rfl⟩
            have hq_mem : q ∈ (p * d').primeFactors :=
              Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
                dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p, by omega⟩
            have h1 := hpf q hq_mem
            have hqne : q ≠ p := fun heq => hndvd' (heq ▸ Nat.dvd_of_mem_primeFactors hq)
            exact ⟨h1.1, by omega⟩
          · rintro ⟨d', ⟨⟨hd'1, _⟩, hsq', hle', hpf'⟩, rfl⟩
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              have hmem : p ∈ d'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd', by omega⟩
              have := (hpf' p hmem).2
              omega
            have hsq : Squarefree (p * d') := squarefree_mul_prime_of_not_dvd hp hsq' hndvd'
            have hle : d₀ * (p * d') ≤ w := by linarith
            have h1 : 1 ≤ p * d' := by nlinarith [hp.two_le]
            have hdw : p * d' ≤ w := by nlinarith
            refine ⟨⟨⟨h1, hdw⟩, hsq, hle, fun q hq => ?_⟩, dvd_mul_right p d'⟩
            have hq_prime := Nat.prime_of_mem_primeFactors hq
            rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqp | hqd'
            · have heq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq_prime.ne_one
              rw [heq]; exact ⟨hp_gt, le_refl p⟩
            · have hq_mem' : q ∈ d'.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hqd', by omega⟩
              exact ⟨(hpf' q hq_mem').1, by have := (hpf' q hq_mem').2; omega⟩
        have hstop_dvd : stopP.filter (fun d => p ∣ d) =
            ((Finset.Icc 1 (w * k)).filter (fun d' =>
              1 < d' ∧ Squarefree d' ∧ w < (d₀ * p) * d' ∧ (d₀ * p) * (d' / d'.minFac) ≤ w ∧
                ∀ q ∈ d'.primeFactors, z₀ < q ∧ q ≤ k)).image (fun d' => p * d') := by
          ext d
          simp only [stopP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hd1', _⟩, hd1, hsq, hgtw, hlew, hpf⟩, hdvd⟩
            obtain ⟨d', rfl⟩ := hdvd
            have hd'pos : 0 < d' := Nat.pos_of_mul_pos_left (by omega : 0 < p * d')
            have hd'gt1 : 1 < d' := by
              by_contra hle1
              have hd'eq : d' = 1 := by omega
              rw [hd'eq, mul_one] at hgtw
              omega
            have hsq' : Squarefree d' := hsq.squarefree_of_dvd (dvd_mul_left d' p)
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              exact hp.not_isUnit (hsq p (mul_dvd_mul_left p hpd'))
            have hpf' : ∀ q ∈ d'.primeFactors, z₀ < q ∧ q ≤ k := by
              intro q hq
              have hq_mem : q ∈ (p * d').primeFactors :=
                Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
                  dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p, by omega⟩
              have h1 := hpf q hq_mem
              have hqne : q ≠ p := fun heq => hndvd' (heq ▸ Nat.dvd_of_mem_primeFactors hq)
              exact ⟨h1.1, by omega⟩
            have hmf_eq : (p * d').minFac = d'.minFac :=
              minFac_mul_of_lt hp hd'gt1 (fun q hq => by have := (hpf' q hq).2; omega)
            have hdiv_eq : (p * d') / d'.minFac = p * (d' / d'.minFac) :=
              Nat.mul_div_assoc p (Nat.minFac_dvd d')
            have hlew' : (d₀ * p) * (d' / d'.minFac) ≤ w := by
              rw [hmf_eq, hdiv_eq] at hlew
              linarith
            have hmf_le_k : d'.minFac ≤ k := by
              have hmem : d'.minFac ∈ d'.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d', by omega⟩
              exact (hpf' d'.minFac hmem).2
            have hd'_le_wk : d' ≤ w * k := by
              have h1 : d' / d'.minFac ≤ w := by
                have hdp1 : 1 ≤ d₀ * p := by nlinarith [hp.two_le]
                nlinarith
              have h2 : d' = (d' / d'.minFac) * d'.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd d')).symm
              calc d' = (d' / d'.minFac) * d'.minFac := h2
                _ ≤ w * k := Nat.mul_le_mul h1 hmf_le_k
            exact ⟨d', ⟨⟨by omega, hd'_le_wk⟩, hd'gt1, hsq', by linarith, hlew', hpf'⟩, rfl⟩
          · rintro ⟨d', ⟨⟨_, _⟩, hd'gt1, hsq', hgtw', hlew', hpf'⟩, rfl⟩
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              have hmem : p ∈ d'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd', by omega⟩
              have := (hpf' p hmem).2
              omega
            have hsq : Squarefree (p * d') := squarefree_mul_prime_of_not_dvd hp hsq' hndvd'
            have hmf_eq : (p * d').minFac = d'.minFac :=
              minFac_mul_of_lt hp hd'gt1 (fun q hq => by have := (hpf' q hq).2; omega)
            have hdiv_eq : (p * d') / d'.minFac = p * (d' / d'.minFac) :=
              Nat.mul_div_assoc p (Nat.minFac_dvd d')
            have hlew : d₀ * ((p * d') / (p * d').minFac) ≤ w := by
              rw [hmf_eq, hdiv_eq]
              linarith
            have hmf_le_p : d'.minFac ≤ p := by
              have hmem : d'.minFac ∈ d'.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d', by omega⟩
              have := (hpf' d'.minFac hmem).2
              omega
            have hpd'_le_wp : p * d' ≤ w * p := by
              have h1 : p * (d' / d'.minFac) ≤ w := by nlinarith
              have h2 : p * d' = (p * (d' / d'.minFac)) * d'.minFac := by
                rw [mul_assoc, Nat.div_mul_cancel (Nat.minFac_dvd d')]
              calc p * d' = (p * (d' / d'.minFac)) * d'.minFac := h2
                _ ≤ w * p := Nat.mul_le_mul h1 hmf_le_p
            refine ⟨⟨⟨by nlinarith [hp.two_le], hpd'_le_wp⟩, by nlinarith [hp.two_le], hsq, by linarith, hlew, fun q hq => ?_⟩, dvd_mul_right p d'⟩
            have hq_prime := Nat.prime_of_mem_primeFactors hq
            rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqp | hqd'
            · have heq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq_prime.ne_one
              rw [heq]; exact ⟨hp_gt, le_refl p⟩
            · have hq_mem' : q ∈ d'.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hqd', by omega⟩
              exact ⟨(hpf' q hq_mem').1, by have := (hpf' q hq_mem').2; omega⟩
        -- Combine using IH at (d₀, k, m) and (d₀ * p, k, m / p)
        have hsum_act : ∑ d ∈ actP, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0) =
            (∑ d ∈ actK, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) -
            (if p ∣ m then
              ∑ d' ∈ (Finset.Icc 1 w).filter (fun d' =>
                Squarefree d' ∧ (d₀ * p) * d' ≤ w ∧ ∀ q ∈ d'.primeFactors, z₀ < q ∧ q ≤ k),
                ((-1 : ℝ) ^ d'.primeFactors.card) *
                  (if d' ∣ (m / p) ∧ ∀ q ∈ ((m / p) / d').primeFactors, z₀ < q then (1 : ℝ) else 0)
            else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not actP (fun d => p ∣ d), hact_ndvd, hact_dvd,
            Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
          rw [add_comm, sub_eq_add_neg]
          congr 1
          by_cases hpm : p ∣ m
          · rw [if_pos hpm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun d' hd' => ?_)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hd'
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              have hmem : p ∈ d'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd', by omega⟩
              have := (hd'.2.2.2 p hmem).2
              omega
            rw [card_primeFactors_mul_prime hp (by omega) hndvd', pow_succ]
            have hdvd_iff : (p * d' ∣ m) ↔ (d' ∣ m / p) := by
              constructor
              · rintro ⟨c, rfl⟩
                rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
                exact dvd_mul_right d' c
              · rintro ⟨c, hc⟩
                refine ⟨c, ?_⟩
                have := Nat.mul_div_cancel' hpm
                rw [hc] at this
                linarith
            rw [Nat.div_div_eq_div_mul]
            simp only [hdvd_iff]
            ring
          · rw [if_neg hpm, neg_zero]
            refine Finset.sum_eq_zero (fun d' _ => ?_)
            have hnot : ¬ (p * d' ∣ m) := fun hd => hpm (dvd_trans (dvd_mul_right p d') hd)
            simp [hnot]
        have hsum_stop : ∑ d ∈ stopP, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0) =
            (∑ d ∈ stopK, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) -
            (if p ∣ m then
              ∑ d' ∈ (Finset.Icc 1 (w * k)).filter (fun d' =>
                1 < d' ∧ Squarefree d' ∧ w < (d₀ * p) * d' ∧ (d₀ * p) * (d' / d'.minFac) ≤ w ∧
                  ∀ q ∈ d'.primeFactors, z₀ < q ∧ q ≤ k),
                ((-1 : ℝ) ^ d'.primeFactors.card) *
                  (if d' ∣ (m / p) ∧ ∀ q ∈ ((m / p) / d').primeFactors, d'.minFac ≤ q then (1 : ℝ) else 0)
            else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not stopP (fun d => p ∣ d), hstop_ndvd, hstop_dvd,
            Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
          rw [add_comm, sub_eq_add_neg]
          congr 1
          by_cases hpm : p ∣ m
          · rw [if_pos hpm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun d' hd' => ?_)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hd'
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              have hmem : p ∈ d'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd', by omega⟩
              have := (hd'.2.2.2.2.2 p hmem).2
              omega
            have hmf_eq : (p * d').minFac = d'.minFac :=
              minFac_mul_of_lt hp hd'.2.1 (fun q hq => by have := (hd'.2.2.2.2.2 q hq).2; omega)
            rw [card_primeFactors_mul_prime hp (by omega) hndvd', pow_succ, hmf_eq]
            have hdvd_iff : (p * d' ∣ m) ↔ (d' ∣ m / p) := by
              constructor
              · rintro ⟨c, rfl⟩
                rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
                exact dvd_mul_right d' c
              · rintro ⟨c, hc⟩
                refine ⟨c, ?_⟩
                have := Nat.mul_div_cancel' hpm
                rw [hc] at this
                linarith
            rw [Nat.div_div_eq_div_mul]
            simp only [hdvd_iff]
            ring
          · rw [if_neg hpm, neg_zero]
            refine Finset.sum_eq_zero (fun d' _ => ?_)
            have hnot : ¬ (p * d' ∣ m) := fun hd => hpm (dvd_trans (dvd_mul_right p d') hd)
            simp [hnot]
        change (if ∀ q ∈ m.primeFactors, p < q then (1 : ℝ) else 0) =
          (∑ d ∈ actP, _) + (∑ d ∈ stopP, _)
        rw [hsum_act, hsum_stop, hstep]
        have hih1 := ih d₀ hd₀1 hd₀w m hm
        by_cases hpm : p ∣ m
        · have hmdiv1 : 1 ≤ m / p := by
            have hple : p ≤ m := Nat.le_of_dvd (by omega) hpm
            exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hple)
          have hih2 := ih (d₀ * p) (by nlinarith [hp.two_le]) hd₀p (m / p) hmdiv1
          have hge_iff : (∀ q ∈ (m / p).primeFactors, p ≤ q) ↔ (∀ q ∈ (m / p).primeFactors, k < q) := by
            constructor <;> intro h q hq <;> have := h q hq <;> omega
          have hif_eq : (if p ∣ m ∧ ∀ q ∈ (m / p).primeFactors, p ≤ q then (1 : ℝ) else 0) =
              (if ∀ q ∈ (m / p).primeFactors, k < q then (1 : ℝ) else 0) := by
            simp only [hpm, true_and, hge_iff]
          rw [if_pos hpm, if_pos hpm, hif_eq]
          linarith only [hih1, hih2]
        · rw [if_neg hpm, if_neg hpm]
          have hif0 : (if p ∣ m ∧ ∀ q ∈ (m / p).primeFactors, p ≤ q then (1 : ℝ) else 0) = 0 := by
            simp [hpm]
          rw [hif0]
          linarith only [hih1]
      · -- Subcase A: d₀ * p > w
        have hd₀p_gt : w < d₀ * p := by omega
        have hact_dvd : actP.filter (fun d => p ∣ d) = ∅ := by
          ext d
          simp only [actP, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨⟨hd1, _⟩, _, hle, _⟩ hdvd
          have hple : p ≤ d := Nat.le_of_dvd (by omega) hdvd
          have : d₀ * p ≤ d₀ * d := Nat.mul_le_mul_left d₀ hple
          omega
        have hstop_dvd : stopP.filter (fun d => p ∣ d) = {p} := by
          ext d
          simp only [stopP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hd1', _⟩, hd1, hsq, hgtw, hlew, hpf⟩, hdvd⟩
            obtain ⟨d', rfl⟩ := hdvd
            by_contra hne
            have hd'gt1 : 1 < d' := by
              have hd'pos : 0 < d' := Nat.pos_of_mul_pos_left (by omega : 0 < p * d')
              by_contra hle1
              have : d' = 1 := by omega
              rw [this, mul_one] at hne
              exact hne rfl
            have hndvd' : ¬ p ∣ d' := by
              intro hpd'
              exact hp.not_isUnit (hsq p (mul_dvd_mul_left p hpd'))
            have hpf' : ∀ q ∈ d'.primeFactors, q < p := by
              intro q hq
              have hq_mem : q ∈ (p * d').primeFactors :=
                Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
                  dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p, by omega⟩
              have h1 := (hpf q hq_mem).2
              have hqne : q ≠ p := fun heq => hndvd' (heq ▸ Nat.dvd_of_mem_primeFactors hq)
              omega
            have hmf_eq : (p * d').minFac = d'.minFac := minFac_mul_of_lt hp hd'gt1 hpf'
            have hdiv_eq : (p * d') / d'.minFac = p * (d' / d'.minFac) :=
              Nat.mul_div_assoc p (Nat.minFac_dvd d')
            have hdmf_pos : 1 ≤ d' / d'.minFac := by
              have h1 : d'.minFac ≤ d' := Nat.minFac_le (by omega)
              exact (Nat.le_div_iff_mul_le (Nat.minFac_pos d')).mpr (by simpa using h1)
            rw [hmf_eq, hdiv_eq] at hlew
            have : d₀ * p ≤ d₀ * (p * (d' / d'.minFac)) := by nlinarith
            omega
          · rintro rfl
            have h1 : 1 ≤ w := by omega
            have hp_le_wp : p ≤ w * p := Nat.le_mul_of_pos_left p (by omega)
            have hmf_p : p.minFac = p := hp.minFac_eq
            refine ⟨⟨⟨hp.one_lt.le, hp_le_wp⟩, hp.one_lt, hp.squarefree, hd₀p_gt, ?_, ?_⟩, dvd_refl p⟩
            · rw [hmf_p, Nat.div_self hp.pos, mul_one]; exact hd₀w
            · intro q hq
              rw [hp.primeFactors, Finset.mem_singleton] at hq
              rw [hq]; exact ⟨hp_gt, le_refl p⟩
        have hsum_act : ∑ d ∈ actP, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0) =
            ∑ d ∈ actK, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, z₀ < q then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not actP (fun d => p ∣ d), hact_dvd, hact_ndvd,
              Finset.sum_empty, zero_add]
        have hsum_stop : ∑ d ∈ stopP, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0) =
            (∑ d ∈ stopK, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ m ∧ ∀ q ∈ (m / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) -
            (if p ∣ m ∧ ∀ q ∈ (m / p).primeFactors, p ≤ q then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not stopP (fun d => p ∣ d), hstop_dvd, hstop_ndvd]
          rw [Finset.sum_singleton, hp.primeFactors, Finset.card_singleton, hp.minFac_eq]
          ring
        change (if ∀ q ∈ m.primeFactors, p < q then (1 : ℝ) else 0) =
          (∑ d ∈ actP, _) + (∑ d ∈ stopP, _)
        rw [hsum_act, hsum_stop, hstep]
        have hih1 := ih d₀ hd₀1 hd₀w m hm
        linarith only [hih1]
    · exact buchstab_step_not_prime hd₀1 hd₀w hm hp (ih d₀ hd₀1 hd₀w m hm)

private lemma buchstab_part2_pointwise {z₀ z w n : ℕ} (hz₀z : z₀ ≤ z) (hzw : z ≤ w) (hn : 1 ≤ n) :
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) =
      (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
        ∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
            Squarefree d ∧ p₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
          ((-1 : ℝ) ^ d.primeFactors.card) *
            (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, z₀ < q then (1 : ℝ) else 0)) +
      (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
        ∑ d ∈ (Finset.Icc 1 (w * z)).filter (fun d =>
            1 < d ∧ Squarefree d ∧ w < p₀ * d ∧ p₀ * (d / d.minFac) ≤ w ∧
              ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
          ((-1 : ℝ) ^ d.primeFactors.card) *
            (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) := by
  have hlhs : (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) =
      ∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
        (if p₀ ∣ n then (if ∀ q ∈ (n / p₀).primeFactors, z < q then (1 : ℝ) else 0) else 0) := by
    rw [← Finset.sum_filter]
    have hfeq : ((Finset.Ioc z w).filter Nat.Prime).filter (fun p₀ => p₀ ∣ n) =
        (Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hfeq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext p; simp only [Finset.mem_filter]; tauto
  rw [hlhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p₀ hp₀ => ?_)
  have hp₀_mem := Finset.mem_filter.mp hp₀
  have hp₀_prime : p₀.Prime := hp₀_mem.2
  have hp₀_le_w : p₀ ≤ w := (Finset.mem_Ioc.mp hp₀_mem.1).2
  by_cases hpdvd : p₀ ∣ n
  · rw [if_pos hpdvd]
    have hndiv1 : 1 ≤ n / p₀ := by
      have hple : p₀ ≤ n := Nat.le_of_dvd (by omega) hpdvd
      exact (Nat.le_div_iff_mul_le hp₀_prime.pos).mpr (by simpa using hple)
    have hid := buchstab_stopping_identity z₀ w z hz₀z p₀ hp₀_prime.one_lt.le hp₀_le_w (n / p₀) hndiv1
    rw [hid]
    have hdvd_iff : ∀ d : ℕ, (d ∣ n / p₀) ↔ (p₀ * d ∣ n) := by
      intro d
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have := Nat.mul_div_cancel' hpdvd
        rw [hc] at this
        linarith
      · rintro ⟨c, rfl⟩
        rw [mul_assoc, Nat.mul_div_cancel_left _ hp₀_prime.pos]
        exact dvd_mul_right d c
    congr 1
    · refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Nat.div_div_eq_div_mul]
      simp only [hdvd_iff]
    · refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Nat.div_div_eq_div_mul]
      simp only [hdvd_iff]
  · rw [if_neg hpdvd]
    have hzero1 : ∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
        Squarefree d ∧ p₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, z₀ < q then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun d _ => ?_)
      have hnot : ¬ (p₀ * d ∣ n) := fun hd => hpdvd (dvd_trans (dvd_mul_right p₀ d) hd)
      simp [hnot]
    have hzero2 : ∑ d ∈ (Finset.Icc 1 (w * z)).filter (fun d =>
        1 < d ∧ Squarefree d ∧ w < p₀ * d ∧ p₀ * (d / d.minFac) ≤ w ∧
          ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun d _ => ?_)
      have hnot : ¬ (p₀ * d ∣ n) := fun hd => hpdvd (dvd_trans (dvd_mul_right p₀ d) hd)
      simp [hnot]
    rw [hzero1, hzero2, add_zero]

/- Section 3: Monotonicity Grid and Lower-Endpoint Elimination -/

private lemma w1_le_six_w0 {z w n Y : ℕ} (hn1 : 1 ≤ n) (hnY : n ≤ Y)
    (hYlt : (Y : ℝ) < ((z + 1 : ℕ) : ℝ) ^ 7) :
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) ≤
      6 * (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) := by
  set S := (Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)
  by_cases hS : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hS
    have hp₀' := Finset.mem_filter.mp hp₀
    have hp₀_gt : z < p₀ := (Finset.mem_Ioc.mp hp₀'.1).1
    have hrough : ∀ q ∈ n.primeFactors, z < q := by
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
      have hn_eq : p₀ * (n / p₀) = n := Nat.mul_div_cancel' hp₀'.2.2.1
      rw [← hn_eq] at hq_dvd
      rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqd
      · have heq : q = p₀ := (hp₀'.2.1.eq_one_or_self_of_dvd q hqp).resolve_left hq_prime.ne_one
        omega
      · have hndiv0 : n / p₀ ≠ 0 := by
          have hple : p₀ ≤ n := Nat.le_of_dvd (by omega) hp₀'.2.2.1
          exact Nat.div_ne_zero_iff.mpr ⟨hp₀'.2.1.ne_zero, hple⟩
        exact hp₀'.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqd, hndiv0⟩)
    rw [if_pos hrough, mul_one]
    have hprod_dvd : (∏ p ∈ S, p) ∣ n := by
      refine Finset.prod_primes_dvd n (fun p hp => (Finset.mem_filter.mp hp).2.1.prime) ?_
      intro p hp
      exact (Finset.mem_filter.mp hp).2.2.1
    have hprod_le_n : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    have hpow_le : (z + 1) ^ S.card ≤ ∏ p ∈ S, p := by
      calc (z + 1) ^ S.card = ∏ _p ∈ S, (z + 1) := by simp
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p hp => by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega)
    have hcard_lt7 : S.card < 7 := by
      by_contra hge7
      push_neg at hge7
      have hpow7 : (z + 1) ^ 7 ≤ (z + 1) ^ S.card := Nat.pow_le_pow_right (by omega) hge7
      have hleY : (z + 1) ^ 7 ≤ Y := le_trans hpow7 (le_trans hpow_le (le_trans hprod_le_n hnY))
      have hleY_r : ((z + 1 : ℕ) : ℝ) ^ 7 ≤ (Y : ℝ) := by exact_mod_cast hleY
      linarith
    have hcard_le6 : S.card ≤ 6 := by omega
    exact_mod_cast hcard_le6
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty, Nat.cast_zero]
    split_ifs <;> norm_num

private lemma diff_between_monotone {box : Finset (ℕ × ℕ × ℕ × ℕ)} {L k1 k k2 : ℕ}
    (hk1 : k1 ≤ k) (hk2 : k ≤ k2) (hLk1 : L ≤ k1)
    (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n)
    (f : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ) (g : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ)
    (hf_nn : ∀ n u, 0 ≤ f n u) (hg_nn : ∀ n u, 0 ≤ g n u) :
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc L k, w n * (f n u - g n u)| ≤
      max |∑ u ∈ box, ∑ n ∈ Finset.Ioc L k1, w n * (f n u - g n u)|
          |∑ u ∈ box, ∑ n ∈ Finset.Ioc L k2, w n * (f n u - g n u)| +
        ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2, w n * g n u := by
  let A (m : ℕ) := ∑ u ∈ box, ∑ n ∈ Finset.Ioc L m, w n * f n u
  let B (m : ℕ) := ∑ u ∈ box, ∑ n ∈ Finset.Ioc L m, w n * g n u
  have hS : ∀ m, ∑ u ∈ box, ∑ n ∈ Finset.Ioc L m, w n * (f n u - g n u) = A m - B m := by
    intro m
    dsimp only [A, B]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  have hA_mono : ∀ {a b : ℕ}, a ≤ b → A a ≤ A b := by
    intro a b hab
    refine Finset.sum_le_sum (fun u _ => ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hab) ?_
    intro n _ _
    exact mul_nonneg (hw_nn n) (hf_nn n u)
  have hB_mono : ∀ {a b : ℕ}, a ≤ b → B a ≤ B b := by
    intro a b hab
    refine Finset.sum_le_sum (fun u _ => ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hab) ?_
    intro n _ _
    exact mul_nonneg (hw_nn n) (hg_nn n u)
  have hB_diff : B k2 - B k1 = ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2, w n * g n u := by
    dsimp only [B]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hunion : Finset.Ioc L k2 = Finset.Ioc L k1 ∪ Finset.Ioc k1 k2 := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc L k1) (Finset.Ioc k1 k2) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hS k, hS k1, hS k2, ← hB_diff]
  have hA1 : A k1 ≤ A k := hA_mono hk1
  have hA2 : A k ≤ A k2 := hA_mono hk2
  have hB1 : B k1 ≤ B k := hB_mono hk1
  have hB2 : B k ≤ B k2 := hB_mono hk2
  rw [abs_le]
  constructor
  · have h1 : -(max |A k1 - B k1| |A k2 - B k2|) ≤ A k1 - B k1 := by
      have := neg_le_of_abs_le (le_max_left |A k1 - B k1| |A k2 - B k2|)
      linarith
    linarith
  · have h2 : A k2 - B k2 ≤ max |A k1 - B k1| |A k2 - B k2| :=
      le_trans (le_abs_self _) (le_max_right _ _)
    linarith

private lemma tail_sqrt_bound {box : Finset (ℕ × ℕ × ℕ × ℕ)} {L X : ℕ} (hL1 : 1 ≤ L) (hLX : L ≤ X)
    (w : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w n) (hw_le : ∀ n ∈ Finset.Ioc 1 L, w n ≤ 6)
    (hmod_gt : ∀ u ∈ box, L < u.1 * u.2.1 * u.2.2.1 * u.2.2.2)
    (htot : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256) :
    |(∑ u ∈ box, ∑ n ∈ Finset.Ioc L X, w n *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))) -
     (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w n *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0)))| ≤
      1536 * (L : ℝ) := by
  have hunion : Finset.Ioc 1 X = Finset.Ioc 1 L ∪ Finset.Ioc L X := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 1 L) (Finset.Ioc L X) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2; omega
  have hdiff : (∑ u ∈ box, ∑ n ∈ Finset.Ioc L X, w n *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))) -
      (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w n *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))) =
      ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 L, w n *
        (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
          (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [hunion, Finset.sum_union hdisj, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_mem := Finset.mem_Ioc.mp hn
    have hq_gt : L < u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := hmod_gt u hu
    have hnot_mod : ¬ (n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]) := by
      intro hmod
      rw [Nat.ModEq] at hmod
      have h1 : n % (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) = n := Nat.mod_eq_of_lt (by omega)
      have h2 : 1 % (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    simp [hnot_mod]
  rw [hdiff, abs_of_nonneg]
  · calc ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 L, w n *
            (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
              (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0)
        ≤ ∑ u ∈ box, ∑ _n ∈ Finset.Ioc 1 L,
            6 * ((1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun n hn => ?_))
          split_ifs
          · exact mul_le_mul_of_nonneg_right (hw_le n hn) (by positivity)
          · rw [mul_zero]; positivity
      _ = ((Finset.Ioc 1 L).card : ℝ) * 6 *
            ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (L : ℝ) * 6 * 256 := by
          have hcard : ((Finset.Ioc 1 L).card : ℝ) ≤ (L : ℝ) := by
            have : (Finset.Ioc 1 L).card = L - 1 := Nat.card_Ioc 1 L
            rw [this]
            exact_mod_cast Nat.sub_le L 1
          have hsum_nn : 0 ≤ ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          gcongr
      _ = 1536 * (L : ℝ) := by ring
  · refine Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun n _ => ?_))
    apply mul_nonneg (hw_nn n)
    split_ifs <;> positivity

private lemma exists_grid_bracket (f : ℕ → ℕ) (hf : ∀ i, f i ≤ f (i + 1)) (M k : ℕ)
    (hk1 : f 0 < k) (hk2 : k ≤ f M) :
    ∃ j ∈ Finset.range M, f j < k ∧ k ≤ f (j + 1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h : k ≤ f M
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), h1, h2⟩
    · exact ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), by omega, hk2⟩

/- Section 4: Asymptotic Filter Helpers -/

private lemma ev_rpow_ratio_small {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  have hdiff : 0 < b - a := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (max C 1)] with x hx1 hpow
  have hx0 : 0 < x := by linarith
  calc C * x ^ a ≤ max C 1 * x ^ a := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = x ^ b := by rw [← Real.rpow_add hx0]; ring_nf

private lemma ev_log_small_rpow {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ α := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop hα
    exact h1.tendsto_div_nhds_zero
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ α ≤ 1 / max C 1 := by
    have hpos : (0 : ℝ) < 1 / max C 1 := by positivity
    exact (tendsto_order.mp ht).2 _ hpos |>.mono (fun _ h => le_of_lt h)
  filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hxpow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hmax_pos : 0 < max C 1 := by positivity
  have h1 := (div_le_iff₀ hxpow_pos).mp hx
  have h2 : max C 1 * Real.log x ≤ x ^ α := by
    have := mul_le_mul_of_nonneg_left h1 hmax_pos.le
    have hsimp : max C 1 * (1 / max C 1 * x ^ α) = x ^ α := by field_simp
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  nlinarith [le_max_left C 1]

private lemma ev_z0_le_z :
    ∀ᶠ x : ℝ in atTop,
      ⌊x ^ ((1 : ℝ) / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ)))⌋₊ ≤
        ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have hR1 : (1 : ℝ) ≤ ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_pos _)
  have hden : (50 : ℝ) ≤ 50 * ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ) := by linarith
  have hdiv : (1 : ℝ) / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ)) ≤ 1 / 50 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

private lemma ev_z_le_w :
    ∀ᶠ x : ℝ in atTop,
      ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ ≤ ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le hx1
  norm_num

private lemma ev_sqrt_lt_cstart {c_start : ℝ} (hc : 0 < c_start) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (2 * x) + 2 ≤ c_start * x := by
  filter_upwards [ev_rpow_ratio_small (by norm_num : (1 / 2 : ℝ) < 1) (4 / c_start),
    eventually_ge_atTop (4 / c_start), eventually_ge_atTop (1 : ℝ)] with x hpow hx4 hx1
  have hsq : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by linarith)]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (1 / 2 : ℝ)]
  rw [Real.rpow_one] at hpow
  have h1 : 4 * x ^ (1 / 2 : ℝ) ≤ c_start * x := by
    have := mul_le_mul_of_nonneg_left hpow hc.le
    have hsimp : c_start * (4 / c_start * x ^ (1 / 2 : ℝ)) = 4 * x ^ (1 / 2 : ℝ) := by field_simp
    linarith
  have h2 : 4 ≤ c_start * x := by
    have := mul_le_mul_of_nonneg_left hx4 hc.le
    have hsimp : c_start * (4 / c_start) = 4 := by field_simp
    linarith
  linarith

private lemma ev_sqrt_lt_mod {θ : ℝ} (hθ : 33 / 64 < θ) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (2 * x) + 1 < x ^ θ := by
  filter_upwards [ev_rpow_ratio_small (by linarith : (1 / 2 : ℝ) < θ) 4,
    eventually_ge_atTop (1 : ℝ)] with x hpow hx1
  have hsq : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by linarith)]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (1 / 2 : ℝ)]
  have h1 : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  linarith

private lemma ev_sqrt_err {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 1536 * Real.sqrt (2 * x) ≤ (ε / 6) * x / Real.log x := by
  filter_upwards [ev_rpow_ratio_small (by norm_num : (3 / 4 : ℝ) < 1) (20000 / ε),
    ev_log_small_rpow (by norm_num : (0 : ℝ) < 1 / 4) 1,
    eventually_gt_atTop (Real.exp 1)] with x hpow hlog hxe
  have hx1 : 1 < x := lt_trans (by linarith [Real.exp_one_gt_d9]) hxe
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [le_div_iff₀ hlog_pos]
  have hsq : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx0.le]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg hx0.le (1 / 2 : ℝ)]
  have hlog' : Real.log x ≤ x ^ (1 / 4 : ℝ) := by linarith
  have hmul : Real.sqrt (2 * x) * Real.log x ≤ 2 * x ^ (3 / 4 : ℝ) := by
    calc Real.sqrt (2 * x) * Real.log x
        ≤ (2 * x ^ (1 / 2 : ℝ)) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul hsq hlog' hlog_pos.le (by positivity)
      _ = 2 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
      _ = 2 * x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  rw [Real.rpow_one] at hpow
  have h3 : 20000 * x ^ (3 / 4 : ℝ) ≤ ε * x := by
    have := mul_le_mul_of_nonneg_left hpow hε0.le
    have hsimp : ε * (20000 / ε * x ^ (3 / 4 : ℝ)) = 20000 * x ^ (3 / 4 : ℝ) := by field_simp
    linarith
  have h3' : (20000 / 6 : ℝ) * x ^ (3 / 4 : ℝ) ≤ (ε / 6) * x := by
    have hmul6 : (20000 / 6 : ℝ) * x ^ (3 / 4 : ℝ) = (20000 * x ^ (3 / 4 : ℝ)) / 6 := by ring
    have hmul6' : (ε / 6) * x = (ε * x) / 6 := by ring
    rw [hmul6, hmul6']
    exact div_le_div_of_nonneg_right h3 (by norm_num)
  have hmul' : 1536 * Real.sqrt (2 * x) * Real.log x = 1536 * (Real.sqrt (2 * x) * Real.log x) := by ring
  have hnn : 0 ≤ x ^ (3 / 4 : ℝ) := by positivity
  linarith only [hmul, hmul', h3', hnn]

private lemma ev_z2_err {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      1536 * ((x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 + 1) ≤ (ε / 4) * x / Real.log x := by
  filter_upwards [ev_rpow_ratio_small (by norm_num : (1 / 2 : ℝ) < 1) (20000 / ε),
    ev_log_small_rpow (by norm_num : (0 : ℝ) < 1 / 5) 1,
    eventually_gt_atTop (Real.exp 1)] with x hpow hlog hxe
  have hx1 : 1 < x := lt_trans (by linarith [Real.exp_one_gt_d9]) hxe
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [le_div_iff₀ hlog_pos]
  have hz2 : (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 ≤ x ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have h1le : (1 : ℝ) ≤ x ^ (3 / 10 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
  have hlog' : Real.log x ≤ x ^ (1 / 5 : ℝ) := by linarith
  have hmul : ((x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 + 1) * Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    calc ((x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 + 1) * Real.log x
        ≤ (2 * x ^ (3 / 10 : ℝ)) * x ^ (1 / 5 : ℝ) :=
          mul_le_mul (by linarith) hlog' hlog_pos.le (by positivity)
      _ = 2 * (x ^ (3 / 10 : ℝ) * x ^ (1 / 5 : ℝ)) := by ring
      _ = 2 * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  rw [Real.rpow_one] at hpow
  have h3 : 20000 * x ^ (1 / 2 : ℝ) ≤ ε * x := by
    have := mul_le_mul_of_nonneg_left hpow hε0.le
    have hsimp : ε * (20000 / ε * x ^ (1 / 2 : ℝ)) = 20000 * x ^ (1 / 2 : ℝ) := by field_simp
    linarith
  have h3' : (20000 / 4 : ℝ) * x ^ (1 / 2 : ℝ) ≤ (ε / 4) * x := by
    have hmul4 : (20000 / 4 : ℝ) * x ^ (1 / 2 : ℝ) = (20000 * x ^ (1 / 2 : ℝ)) / 4 := by ring
    have hmul4' : (ε / 4) * x = (ε * x) / 4 := by ring
    rw [hmul4, hmul4']
    exact div_le_div_of_nonneg_right h3 (by norm_num)
  have hmul' : 1536 * ((x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 + 1) * Real.log x =
      1536 * (((x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 + 1) * Real.log x) := by ring
  have hnn : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  linarith only [hmul, hmul', h3', hnn]

private lemma ev_z_ge2 :
    ∀ᶠ x : ℝ in atTop, 2 ≤ ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7 + 1 / 1000)).eventually_ge_atTop 4] with x hx
  exact Nat.le_floor (by linarith)

private lemma ev_log_z :
    ∀ᶠ x : ℝ in atTop,
      (1 / 7 : ℝ) * Real.log x ≤ Real.log ((⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ : ℕ) : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7 + 1 / 1000)).eventually_ge_atTop 4,
    eventually_gt_atTop (1 : ℝ)] with x hx_gap hx4 hx1
  have hx0 : 0 < x := by linarith
  have hhalf : x ^ (1 / 7 : ℝ) ≤ ((⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ : ℕ) : ℝ) := by
    have hfl : x ^ (1 / 7 + 1 / 1000 : ℝ) - 1 ≤ ((⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one (x ^ (1 / 7 + 1 / 1000 : ℝ))]
    have h2x : 2 * x ^ (1 / 7 : ℝ) ≤ x ^ (1 / 7 + 1 / 1000 : ℝ) := by
      calc 2 * x ^ (1 / 7 : ℝ) ≤ x ^ (1 / 1000 : ℝ) * x ^ (1 / 7 : ℝ) :=
            mul_le_mul_of_nonneg_right hx_gap (by positivity)
        _ = x ^ (1 / 7 + 1 / 1000 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
    have hx17 : (1 : ℝ) ≤ x ^ (1 / 7 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
    linarith
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hhalf
  rwa [Real.log_rpow hx0] at hlog

private lemma ev_z7_gt :
    ∀ᶠ x : ℝ in atTop, 2 * x < ((⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ 7 := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 1000)).eventually_ge_atTop 3,
    eventually_gt_atTop (1 : ℝ)] with x hpow hx1
  have hx0 : 0 < x := by linarith
  have hlt : x ^ (1 / 7 + 1 / 1000 : ℝ) < ((⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hpow7 : (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 7 < ((⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have heq : (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 7 = x * x ^ (7 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_one_add' hx0.le (by norm_num)]
    congr 1; norm_num
  rw [heq] at hpow7
  nlinarith

private lemma grid_point_bound
    (box : Finset (ℕ × ℕ × ℕ × ℕ)) (Y X z₀ z w : ℕ) (x ε : ℝ)
    (hsqrtY1 : 1 ≤ Nat.sqrt Y) (hsqrt_le_X : Nat.sqrt Y ≤ X)
    (hz0z : z₀ ≤ z) (hzw : z ≤ w) (hw1 : 1 ≤ w)
    (hY_le_2x : (Y : ℝ) ≤ 2 * x) (hz7 : 2 * x < ((z + 1 : ℕ) : ℝ) ^ 7)
    (hmod_gt : ∀ u ∈ box, Nat.sqrt Y < u.1 * u.2.1 * u.2.2.1 * u.2.2.2)
    (htot : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256)
    (hsq_err : 1536 * (Nat.sqrt Y : ℝ) ≤ (ε / 6) * x / Real.log x)
    (hact0 : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
          Squarefree d ∧ 1 * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if d ∣ n ∧ ∀ q ∈ (n / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
      (ε / 6) * x / Real.log x)
    (hact1 : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
        ∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
            Squarefree d ∧ p₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
          ((-1 : ℝ) ^ d.primeFactors.card) *
            (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, z₀ < q then (1 : ℝ) else 0)) *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
      (ε / 6) * x / Real.log x)
    (hstp0 : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (∑ d ∈ (Finset.Icc 1 (w * z)).filter (fun d =>
          1 < d ∧ Squarefree d ∧ w < 1 * d ∧ 1 * (d / d.minFac) ≤ w ∧
            ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
        ((-1 : ℝ) ^ d.primeFactors.card) *
          (if d ∣ n ∧ ∀ q ∈ (n / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
      (ε / 6) * x / Real.log x)
    (hstp1 : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
        ∑ d ∈ (Finset.Icc 1 (w * z)).filter (fun d =>
            1 < d ∧ Squarefree d ∧ w < p₀ * d ∧ p₀ * (d / d.minFac) ≤ w ∧
              ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
          ((-1 : ℝ) ^ d.primeFactors.card) *
            (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
      (ε / 6) * x / Real.log x) :
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) X,
      (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
      (ε / 2) * x / Real.log x ∧
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) X,
      (((Finset.Ioc z w).filter
        (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) *
        ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
         (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
           (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
      (ε / 2) * x / Real.log x := by
  let w0 : ℕ → ℝ := fun n => if ∀ q ∈ n.primeFactors, z < q then 1 else 0
  let w1 : ℕ → ℝ := fun n =>
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ)
  let Δ : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ := fun n u =>
    (if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
    (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0)
  have hw0_nn : ∀ n, 0 ≤ w0 n := fun n => by dsimp [w0]; split_ifs <;> norm_num
  have hw1_nn : ∀ n, 0 ≤ w1 n := fun n => Nat.cast_nonneg _
  have hw0_le6 : ∀ n ∈ Finset.Ioc 1 (Nat.sqrt Y), w0 n ≤ 6 := fun n _ => by dsimp [w0]; split_ifs <;> norm_num
  have hw1_le6 : ∀ n ∈ Finset.Ioc 1 (Nat.sqrt Y), w1 n ≤ 6 := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnY : n ≤ Y := le_trans (Finset.mem_Ioc.mp hn).2 (Nat.sqrt_le_self Y)
    have h := w1_le_six_w0 (w := w) hn1 hnY (lt_of_le_of_lt hY_le_2x hz7)
    calc w1 n ≤ 6 * (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) := h
      _ ≤ 6 := by split_ifs <;> norm_num
  constructor
  · have hdecomp : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w0 n * Δ n u =
        (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
              Squarefree d ∧ 1 * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ n ∧ ∀ q ∈ (n / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) * Δ n u) +
        (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ d ∈ (Finset.Icc 1 (w * z)).filter (fun d =>
              1 < d ∧ Squarefree d ∧ w < 1 * d ∧ 1 * (d / d.minFac) ≤ w ∧
                ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ n ∧ ∀ q ∈ (n / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) * Δ n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hid := buchstab_stopping_identity z₀ w z hz0z 1 (le_refl 1) hw1 n hn1
      dsimp only [w0]; rw [hid, add_mul]
    have hfull : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w0 n * Δ n u| ≤ (ε / 3) * x / Real.log x := by
      rw [hdecomp]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ (ε / 6) * x / Real.log x + (ε / 6) * x / Real.log x := add_le_add hact0 hstp0
        _ = (ε / 3) * x / Real.log x := by ring
    have htail := tail_sqrt_bound hsqrtY1 hsqrt_le_X w0 hw0_nn hw0_le6 hmod_gt htot
    have hsub := abs_sub_le (∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) X, w0 n * Δ n u)
      (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w0 n * Δ n u) 0
    simp only [sub_zero] at hsub
    have heq : (ε / 3) * x / Real.log x + (ε / 6) * x / Real.log x = (ε / 2) * x / Real.log x := by ring
    linarith
  · have hdecomp : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w1 n * Δ n u =
        (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
            ∑ d ∈ (Finset.Icc 1 w).filter (fun d =>
                Squarefree d ∧ p₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
              ((-1 : ℝ) ^ d.primeFactors.card) *
                (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, z₀ < q then (1 : ℝ) else 0)) * Δ n u) +
        (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
            ∑ d ∈ (Finset.Icc 1 (w * z)).filter (fun d =>
                1 < d ∧ Squarefree d ∧ w < p₀ * d ∧ p₀ * (d / d.minFac) ≤ w ∧
                  ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z),
              ((-1 : ℝ) ^ d.primeFactors.card) *
                (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) * Δ n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hid := buchstab_part2_pointwise hz0z hzw hn1
      dsimp only [w1]; rw [hid, add_mul]
    have hfull : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w1 n * Δ n u| ≤ (ε / 3) * x / Real.log x := by
      rw [hdecomp]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ (ε / 6) * x / Real.log x + (ε / 6) * x / Real.log x := add_le_add hact1 hstp1
        _ = (ε / 3) * x / Real.log x := by ring
    have htail := tail_sqrt_bound hsqrtY1 hsqrt_le_X w1 hw1_nn hw1_le6 hmod_gt htot
    have hsub := abs_sub_le (∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) X, w1 n * Δ n u)
      (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, w1 n * Δ n u) 0
    simp only [sub_zero] at hsub
    have heq : (ε / 3) * x / Real.log x + (ε / 6) * x / Real.log x = (ε / 2) * x / Real.log x := by ring
    linarith

private lemma sum_inv_totient_scaled_Ioc_le {a b y : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 9 / 8) (hy : 16 ≤ y) :
    ∑ n ∈ Finset.Ioc ⌊a * y⌋₊ ⌊b * y⌋₊, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
  have hA1 : 1 ≤ ⌊a * y⌋₊ := Nat.le_floor (by push_cast; nlinarith only [ha, hy])
  have hA_gt : a * y - 1 ≤ (⌊a * y⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (a * y)]
  have hB_le : (⌊b * y⌋₊ : ℝ) ≤ b * y := Nat.floor_le (by nlinarith only [ha, hab, hy])
  exact sum_inv_totient_Ioc_le hA1 (by nlinarith only [ha, hb, hy, hA_gt, hB_le])

private lemma grid_cell_bound
    (box : Finset (ℕ × ℕ × ℕ × ℕ)) (Y k1 k2 z w M : ℕ) (x ε : ℝ)
    (hε0 : 0 < ε) (hx0 : 0 < x) (hlogx_pos : 0 < Real.log x)
    (hM_pos_r : (0 : ℝ) < (M : ℝ)) (hM_gt : (200000 : ℝ) / ε < (M : ℝ))
    (hk_le : k1 ≤ k2) (hk2_le_Y : k2 ≤ Y) (hz2 : 2 ≤ z)
    (hY_le_2x : (Y : ℝ) ≤ 2 * x) (hz7 : 2 * x < ((z + 1 : ℕ) : ℝ) ^ 7)
    (hlogz : (1 / 7 : ℝ) * Real.log x ≤ Real.log (z : ℝ))
    (hz_le_rpow : (z : ℝ) ≤ x ^ (1 / 7 + 1 / 1000 : ℝ))
    (hz2_err : 1536 * ((x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 + 1) ≤ (ε / 4) * x / Real.log x)
    (hlen : ((k2 - k1 : ℕ) : ℝ) ≤ (3 / (M : ℝ)) * x)
    (hselb : (((Finset.Ioc k1 k2).filter (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) ≤
      ((k2 - k1 : ℕ) : ℝ) / Real.log (z : ℝ) + (z : ℝ) ^ 2)
    (htot : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256) :
    ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2,
      (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) *
        (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
          (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0) ≤
      (ε / 2) * x / Real.log x ∧
    ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2,
      (((Finset.Ioc z w).filter
        (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) *
        (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
          (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0) ≤
      (ε / 2) * x / Real.log x := by
  let w0 : ℕ → ℝ := fun n => if ∀ q ∈ n.primeFactors, z < q then 1 else 0
  let w1 : ℕ → ℝ := fun n =>
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ)
  let g : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ := fun n u =>
    if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0
  have hw0_nn : ∀ n, 0 ≤ w0 n := fun n => by dsimp [w0]; split_ifs <;> norm_num
  have hg_nn : ∀ n u, 0 ≤ g n u := fun n u => by dsimp [g]; split_ifs <;> positivity
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hcard_bound : (((Finset.Ioc k1 k2).filter
      (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) ≤
      (21 / (M : ℝ)) * (x / Real.log x) + (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 := by
    have hdiv1 : ((k2 - k1 : ℕ) : ℝ) / Real.log (z : ℝ) ≤
        ((3 / (M : ℝ)) * x) / ((1 / 7 : ℝ) * Real.log x) :=
      div_le_div₀ (by positivity) hlen (by positivity) hlogz
    have hdiv_eq : ((3 / (M : ℝ)) * x) / ((1 / 7 : ℝ) * Real.log x) = (21 / (M : ℝ)) * (x / Real.log x) := by
      field_simp; ring
    have hz2_le : (z : ℝ) ^ 2 ≤ (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_rpow 2
    linarith only [hselb, hdiv1, hdiv_eq, hz2_le]
  have hsum_rough : 1536 * (((Finset.Ioc k1 k2).filter
      (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) ≤ (ε / 2) * x / Real.log x := by
    have h1_part : 1536 * ((21 / (M : ℝ)) * (x / Real.log x)) ≤ (ε / 4) * x / Real.log x := by
      have hM_bound : 1536 * (21 / (M : ℝ)) ≤ ε / 4 := by
        have hmul := (div_lt_iff₀ hε0).mp hM_gt
        have hmul' : 200000 < ε * (M : ℝ) := by linarith only [hmul, mul_comm (M : ℝ) ε]
        have : 1536 * 21 ≤ (ε / 4) * (M : ℝ) := by linarith only [hmul']
        calc 1536 * (21 / (M : ℝ)) = (1536 * 21) / (M : ℝ) := by ring
          _ ≤ ((ε / 4) * (M : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right this hM_pos_r.le
          _ = ε / 4 := by field_simp
      have hpos_xl : 0 ≤ x / Real.log x := by positivity
      calc 1536 * ((21 / (M : ℝ)) * (x / Real.log x))
          = (1536 * (21 / (M : ℝ))) * (x / Real.log x) := by ring
        _ ≤ (ε / 4) * (x / Real.log x) := mul_le_mul_of_nonneg_right hM_bound hpos_xl
        _ = (ε / 4) * x / Real.log x := by ring
    have h2_part : 1536 * (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 ≤ (ε / 4) * x / Real.log x := by
      linarith only [hz2_err]
    have hmul_card := mul_le_mul_of_nonneg_left hcard_bound (by norm_num : (0 : ℝ) ≤ 1536)
    have hdist : 1536 * ((21 / (M : ℝ)) * (x / Real.log x) + (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2) =
        1536 * ((21 / (M : ℝ)) * (x / Real.log x)) + 1536 * (x ^ (1 / 7 + 1 / 1000 : ℝ)) ^ 2 := by ring
    have heps_sum : (ε / 4) * x / Real.log x + (ε / 4) * x / Real.log x = (ε / 2) * x / Real.log x := by ring
    linarith only [hmul_card, hdist, heps_sum, h1_part, h2_part]
  have hcell_gen : ∀ (w' : ℕ → ℝ),
      (∀ n ∈ Finset.Ioc k1 k2, w' n ≤ 6 * w0 n) →
      ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2, w' n * g n u ≤ (ε / 2) * x / Real.log x := by
    intro w' hw'
    have hinner : ∑ n ∈ Finset.Ioc k1 k2, w0 n =
        (((Finset.Ioc k1 k2).filter (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) := by
      dsimp only [w0]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2, w' n * g n u
        ≤ ∑ u ∈ box, ∑ n ∈ Finset.Ioc k1 k2,
            (6 * w0 n) * ((1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun n hn => ?_))
          have hg_le : g n u ≤ (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by
            dsimp only [g]; split_ifs
            · exact le_rfl
            · positivity
          calc w' n * g n u ≤ (6 * w0 n) * g n u := mul_le_mul_of_nonneg_right (hw' n hn) (hg_nn n u)
            _ ≤ (6 * w0 n) * ((1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) :=
              mul_le_mul_of_nonneg_left hg_le (by linarith only [hw0_nn n])
      _ = (∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) *
            (6 * ∑ n ∈ Finset.Ioc k1 k2, w0 n) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [mul_comm]
      _ ≤ 256 * (6 * ∑ n ∈ Finset.Ioc k1 k2, w0 n) := by
          apply mul_le_mul_of_nonneg_right htot
          have : 0 ≤ ∑ n ∈ Finset.Ioc k1 k2, w0 n := Finset.sum_nonneg (fun n _ => hw0_nn n)
          linarith only [this]
      _ = 1536 * (((Finset.Ioc k1 k2).filter (fun n => ∀ q ∈ n.primeFactors, z < q)).card : ℝ) := by
          rw [hinner]; ring
      _ ≤ (ε / 2) * x / Real.log x := hsum_rough
  refine ⟨hcell_gen w0 (fun n _ => by linarith only [hw0_nn n]), hcell_gen w1 (fun n hn => ?_)⟩
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  have hnY : n ≤ Y := le_trans (Finset.mem_Ioc.mp hn).2 hk2_le_Y
  exact w1_le_six_w0 (w := w) hn1 hnY (lt_of_le_of_lt hY_le_2x hz7)

end Helpers


theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 c_x a_r b_r a_s b_s a_t b_t a_m b_m
    hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough δ ε hδ0 hδ1 hε0
  set θ : ℝ := 332 / 625
  have hθ1 : (33 / 64 : ℝ) < θ := by dsimp [θ]; norm_num
  set αr : ℝ := 1249 / 40000
  set αs : ℝ := 1247 / 80000
  set αm : ℝ := 293 / 625
  have hαr_pos : 0 < αr := by dsimp [αr]; norm_num
  have hαs_pos : 0 < αs := by dsimp [αs]; norm_num
  have hαm_pos : 0 < αm := by dsimp [αm]; norm_num
  have hα_sum : αr + αs + αs + αm = θ := by dsimp [αr, αs, αm, θ]; norm_num
  set c_start : ℝ := (δ / 2) * c_x
  have hc_start_pos : 0 < c_start := by positivity
  have hc_start_lt : c_start < c_x := by dsimp [c_start]; nlinarith
  set M : ℕ := ⌊(200000 : ℝ) / ε⌋₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_gt : (200000 : ℝ) / ε < (M : ℝ) := by
    have := Nat.lt_floor_add_one ((200000 : ℝ) / ε)
    dsimp [M]; push_cast; linarith
  let cgrid : ℕ → ℝ := fun j => c_start + ((j : ℝ) / (M : ℝ)) * (c_x - c_start)
  have hcgrid_pos : ∀ j, 0 < cgrid j := by
    intro j; dsimp [cgrid]
    have h1 : 0 ≤ ((j : ℝ) / (M : ℝ)) * (c_x - c_start) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hcgrid_le : ∀ j ≤ M, cgrid j ≤ 2 := by
    intro j hj; dsimp [cgrid]
    have hdiv : (j : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos_r).mpr (by exact_mod_cast hj)
    have hsub : 0 ≤ c_x - c_start := by linarith
    nlinarith
  have hcgrid_mono : ∀ j, cgrid j ≤ cgrid (j + 1) := by
    intro j; dsimp [cgrid]
    have h1 : (j : ℝ) / (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hM_pos_r.le
    have hsub : 0 ≤ c_x - c_start := by linarith
    nlinarith
  have hcgrid_step : ∀ j, cgrid (j + 1) - cgrid j ≤ 2 / (M : ℝ) := by
    intro j; dsimp [cgrid]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have heq : (c_start + ((j : ℝ) + 1) / (M : ℝ) * (c_x - c_start)) -
        (c_start + (j : ℝ) / (M : ℝ) * (c_x - c_start)) = (c_x - c_start) / (M : ℝ) := by
      field_simp; ring
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hM_pos_r.le
  have hcgrid_0 : cgrid 0 = c_start := by dsimp [cgrid]; simp
  have hcgrid_M : cgrid M = c_x := by dsimp [cgrid]; rw [div_self hM_pos_r.ne', one_mul]; ring
  set η : ℝ := ε / 6
  have hη_pos : 0 < η := by positivity
  have hgrid_ev : ∀ j ∈ Finset.range (M + 1),
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊a_r * x ^ αr⌋₊ ⌊b_r * x ^ αr⌋₊
        let Is := Finset.Ioc ⌊a_s * x ^ αs⌋₊ ⌊b_s * x ^ αs⌋₊
        let It := Finset.Ioc ⌊a_t * x ^ αs⌋₊ ⌊b_t * x ^ αs⌋₊
        let Im0 := Finset.Ioc ⌊a_m * x ^ αm⌋₊ ⌊b_m * x ^ αm⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let X := ⌊cgrid j * x⌋₊
        let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
        let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
        let R := ⌊10 * Real.log (Real.log x)⌋₊ + 1
        let z₀ := ⌊x ^ ((1 : ℝ) / (50 * (R : ℝ)))⌋₊
        let actSet := fun d₀ : ℕ => (Finset.Icc 1 w).filter (fun d =>
          Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
        let stopSet := fun d₀ : ℕ => (Finset.Icc 1 (w * z)).filter (fun d =>
          1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
            ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
        let Δ := fun (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) =>
          (if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
          (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
            (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0)
        (|∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
            (∑ d ∈ actSet 1, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ n ∧ ∀ q ∈ (n / d).primeFactors, z₀ < q then (1 : ℝ) else 0)) * Δ n u| ≤
          η * x / Real.log x ∧
         |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
            (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
              ∑ d ∈ actSet p₀, ((-1 : ℝ) ^ d.primeFactors.card) *
                (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, z₀ < q then (1 : ℝ) else 0)) *
              Δ n u| ≤
          η * x / Real.log x) ∧
        (|∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
            (∑ d ∈ stopSet 1, ((-1 : ℝ) ^ d.primeFactors.card) *
              (if d ∣ n ∧ ∀ q ∈ (n / d).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) *
              Δ n u| ≤
          η * x / Real.log x ∧
         |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
            (∑ p₀ ∈ (Finset.Ioc z w).filter Nat.Prime,
              ∑ d ∈ stopSet p₀, ((-1 : ℝ) ^ d.primeFactors.card) *
                (if p₀ * d ∣ n ∧ ∀ q ∈ (n / (p₀ * d)).primeFactors, d.minFac ≤ q then (1 : ℝ) else 0)) *
              Δ n u| ≤
          η * x / Real.log x) := by
    intro j hj
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ev2 := h2 (cgrid j) a_r b_r a_s b_s a_t b_t a_m b_m
      (hcgrid_pos j) (hcgrid_le j hjM) har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough η hη_pos
    have ev3 := h3 (cgrid j) a_r b_r a_s b_s a_t b_t a_m b_m
      (hcgrid_pos j) (hcgrid_le j hjM) har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough η hη_pos
    filter_upwards [ev2, ev3] with x hx2 hx3
    exact ⟨hx2, hx3⟩
  have hall_grid := (eventually_all_finset (Finset.range (M + 1))).mpr hgrid_ev
  have ev_box_big : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ x ^ αr ∧ (16 : ℝ) ≤ x ^ αs ∧ (16 : ℝ) ≤ x ^ αm := by
    filter_upwards [(tendsto_rpow_atTop hαr_pos).eventually_ge_atTop 16,
      (tendsto_rpow_atTop hαs_pos).eventually_ge_atTop 16,
      (tendsto_rpow_atTop hαm_pos).eventually_ge_atTop 16] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have ev_gap1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ (1 / (M : ℝ)) * x := by
    filter_upwards [eventually_ge_atTop (M : ℝ)] with x hx
    rw [one_div_mul_eq_div, one_le_div hM_pos_r]; exact hx
  filter_upwards [hall_grid, ev_sqrt_lt_cstart hc_start_pos, ev_sqrt_lt_mod hθ1, ev_sqrt_err hε0,
    ev_z2_err hε0, ev_z_ge2, ev_log_z, ev_z7_gt, ev_box_big, ev_gap1, ev_z0_le_z, ev_z_le_w,
    eventually_ge_atTop (max (Real.exp 2) (4 / δ))] with
    x hgrid hsq_cs hsq_mod hsq_err hz2_err hz2 hlogz hz7 hbox_big hgap1 hz0z hzw hxbig
  have hxe2 : Real.exp 2 ≤ x := le_trans (le_max_left _ _) hxbig
  have hx4d : 4 / δ ≤ x := le_trans (le_max_right _ _) hxbig
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_pos 2, Real.add_one_le_exp (2 : ℝ)]) hxe2
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  set Ir := Finset.Ioc ⌊a_r * x ^ αr⌋₊ ⌊b_r * x ^ αr⌋₊
  set Is := Finset.Ioc ⌊a_s * x ^ αs⌋₊ ⌊b_s * x ^ αs⌋₊
  set It := Finset.Ioc ⌊a_t * x ^ αs⌋₊ ⌊b_t * x ^ αs⌋₊
  set Im0 := Finset.Ioc ⌊a_m * x ^ αm⌋₊ ⌊b_m * x ^ αm⌋₊
  set Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  set box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  set Y := ⌊c_x * x⌋₊
  set K := ⌊δ * (Y : ℝ)⌋₊
  set z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
  set w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
  set R := ⌊10 * Real.log (Real.log x)⌋₊ + 1
  set z₀ := ⌊x ^ ((1 : ℝ) / (50 * (R : ℝ)))⌋₊
  have hIm_sub : Im ⊆ Im0 := by
    dsimp [Im]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.rfl
  have htot_Im : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIm_sub (fun _ _ _ => by positivity))
      (sum_inv_totient_scaled_Ioc_le ham1 hamb hbm hbox_big.2.2)
  have htot_box : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 := by
    refine sum_inv_totient_box_le Ir Is It Im
      (sum_inv_totient_scaled_Ioc_le har1 harb hbr hbox_big.1)
      (sum_inv_totient_scaled_Ioc_le has1 hasb hbs hbox_big.2.1)
      (sum_inv_totient_scaled_Ioc_le hat1 hatb hbt hbox_big.2.1)
      htot_Im ?_ ?_ ?_ ?_
    · intro r hr; have := (Finset.mem_Ioc.mp hr).1; omega
    · intro s hs; have := (Finset.mem_Ioc.mp hs).1; omega
    · intro t ht; have := (Finset.mem_Ioc.mp ht).1; omega
    · intro m hm; have := (Finset.mem_Ioc.mp (hIm_sub hm)).1; omega
  have hY_le_2x : (Y : ℝ) ≤ 2 * x := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hcx2, hx0])
  have hsqrtY_le : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (2 * x) := by
    have h1 : (Nat.sqrt Y : ℝ) ^ 2 ≤ (Y : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le Y
    calc (Nat.sqrt Y : ℝ) = Real.sqrt ((Nat.sqrt Y : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (le_trans h1 hY_le_2x)
  have hmod_gt : ∀ u ∈ box, Nat.sqrt Y < u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := by
    intro u hu
    have hu1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hu).1).1
    have hu2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1).1
    have hu3 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1).1
    have hu4 := (Finset.mem_Ioc.mp (hIm_sub (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2)).1
    have hr_gt : x ^ αr < (u.1 : ℝ) :=
      lt_of_le_of_lt (by nlinarith only [har1, Real.rpow_pos_of_pos hx0 αr]) ((Nat.floor_lt (by positivity)).mp hu1)
    have hs_gt : x ^ αs < (u.2.1 : ℝ) :=
      lt_of_le_of_lt (by nlinarith only [has1, Real.rpow_pos_of_pos hx0 αs]) ((Nat.floor_lt (by positivity)).mp hu2)
    have ht_gt : x ^ αs < (u.2.2.1 : ℝ) :=
      lt_of_le_of_lt (by nlinarith only [hat1, Real.rpow_pos_of_pos hx0 αs]) ((Nat.floor_lt (by positivity)).mp hu3)
    have hm_gt : x ^ αm < (u.2.2.2 : ℝ) :=
      lt_of_le_of_lt (by nlinarith only [ham1, Real.rpow_pos_of_pos hx0 αm]) ((Nat.floor_lt (by positivity)).mp hu4)
    have hprod_gt : x ^ θ < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) := by
      push_cast
      have hpow : x ^ αr * x ^ αs * x ^ αs * x ^ αm = x ^ θ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, hα_sum]
      rw [← hpow]
      have p1 : 0 < x ^ αr := Real.rpow_pos_of_pos hx0 αr
      have p2 : 0 < x ^ αs := Real.rpow_pos_of_pos hx0 αs
      have p3 : 0 < x ^ αm := Real.rpow_pos_of_pos hx0 αm
      have m1 : x ^ αr * x ^ αs < (u.1 : ℝ) * (u.2.1 : ℝ) := mul_lt_mul'' hr_gt hs_gt p1.le p2.le
      have m2 : x ^ αr * x ^ αs * x ^ αs < (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) :=
        mul_lt_mul'' m1 ht_gt (by positivity) p2.le
      exact mul_lt_mul'' m2 hm_gt (by positivity) p3.le
    exact_mod_cast (lt_trans (lt_of_le_of_lt hsqrtY_le (by linarith only [hsq_mod])) hprod_gt)
  let kgrid : ℕ → ℕ := fun j => ⌊cgrid j * x⌋₊
  have hkgrid_mono : ∀ j, kgrid j ≤ kgrid (j + 1) := fun j =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (hcgrid_mono j) hx0.le)
  have hsqrt_le_k0 : Nat.sqrt Y ≤ kgrid 0 := by
    have : Real.sqrt (2 * x) + 1 ≤ cgrid 0 * x := by rw [hcgrid_0]; linarith only [hsq_cs]
    exact Nat.le_floor (le_trans hsqrtY_le (by linarith only [this]))
  have hsqrtY_ge1 : 1 ≤ Nat.sqrt Y := Nat.sqrt_pos.mpr (by
    have : 1 ≤ Y := Nat.le_floor (by push_cast; nlinarith only [hcx1, hx1])
    omega)
  have hk0_le_K : kgrid 0 ≤ K := by
    apply Nat.floor_mono; rw [hcgrid_0]
    have hY_gt : c_x * x - 1 ≤ (Y : ℝ) := by linarith only [Nat.lt_floor_add_one (c_x * x)]
    have hcx2' : 2 ≤ c_x * x := by nlinarith only [hcx1, hxe2, Real.add_one_le_exp (2 : ℝ)]
    dsimp [c_start]; nlinarith only [hδ0, hY_gt, hcx2']
  have hkM_eq_Y : kgrid M = Y := by dsimp [kgrid]; rw [hcgrid_M]
  let w0 : ℕ → ℝ := fun n => if ∀ q ∈ n.primeFactors, z < q then 1 else 0
  let w1 : ℕ → ℝ := fun n =>
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ)
  let f : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ := fun n u =>
    if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then 1 else 0
  let g : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ := fun n u =>
    if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0
  have hw0_nn : ∀ n, 0 ≤ w0 n := fun n => by dsimp [w0]; split_ifs <;> norm_num
  have hw1_nn : ∀ n, 0 ≤ w1 n := fun n => Nat.cast_nonneg _
  have hf_nn : ∀ n u, 0 ≤ f n u := fun n u => by dsimp [f]; split_ifs <;> norm_num
  have hg_nn : ∀ n u, 0 ≤ g n u := fun n u => by dsimp [g]; split_ifs <;> positivity
  have hgrid_bound : ∀ j ∈ Finset.range (M + 1),
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) (kgrid j), w0 n * (f n u - g n u)| ≤
        (ε / 2) * x / Real.log x ∧
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) (kgrid j), w1 n * (f n u - g n u)| ≤
        (ε / 2) * x / Real.log x := by
    intro j hj
    have hgj := hgrid j hj
    have hsqrt_le_kj : Nat.sqrt Y ≤ kgrid j :=
      le_trans hsqrt_le_k0 ((monotone_nat_of_le_succ hkgrid_mono) (Nat.zero_le j))
    exact grid_point_bound box Y (kgrid j) z₀ z w x ε hsqrtY_ge1 hsqrt_le_kj hz0z hzw (by omega)
      hY_le_2x hz7 hmod_gt htot_box (le_trans (by linarith) hsq_err) hgj.1.1 hgj.1.2 hgj.2.1 hgj.2.2
  have hcell_bound : ∀ j ∈ Finset.range M,
      ∑ u ∈ box, ∑ n ∈ Finset.Ioc (kgrid j) (kgrid (j + 1)), w0 n * g n u ≤ (ε / 2) * x / Real.log x ∧
      ∑ u ∈ box, ∑ n ∈ Finset.Ioc (kgrid j) (kgrid (j + 1)), w1 n * g n u ≤ (ε / 2) * x / Real.log x := by
    intro j hj
    have hkj_le : kgrid j ≤ kgrid (j + 1) := hkgrid_mono j
    have hkj1_le_Y : kgrid (j + 1) ≤ Y := by
      rw [← hkM_eq_Y]
      exact (monotone_nat_of_le_succ hkgrid_mono) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hlen : ((kgrid (j + 1) - kgrid j : ℕ) : ℝ) ≤ (3 / (M : ℝ)) * x := by
      rw [Nat.cast_sub hkj_le]
      have h1' : (kgrid (j + 1) : ℝ) ≤ cgrid (j + 1) * x := Nat.floor_le (by positivity)
      have h2' : cgrid j * x - 1 ≤ (kgrid j : ℝ) := by linarith only [Nat.lt_floor_add_one (cgrid j * x)]
      have hmul : (cgrid (j + 1) - cgrid j) * x ≤ (2 / (M : ℝ)) * x :=
        mul_le_mul_of_nonneg_right (hcgrid_step j) hx0.le
      have hdist1 : (cgrid (j + 1) - cgrid j) * x = cgrid (j + 1) * x - cgrid j * x := by ring
      have hdist2 : (2 / (M : ℝ)) * x + (1 / (M : ℝ)) * x = (3 / (M : ℝ)) * x := by ring
      linarith only [h1', h2', hmul, hgap1, hdist1, hdist2]
    exact grid_cell_bound box Y (kgrid j) (kgrid (j + 1)) z w M x ε hε0 hx0 hlogx_pos hM_pos_r hM_gt
      hkj_le hkj1_le_Y hz2 hY_le_2x hz7 hlogz (Nat.floor_le (by positivity)) hz2_err hlen
      (h1 (kgrid j) (kgrid (j + 1)) z hkj_le hz2) htot_box
  dsimp only
  intro k hk
  have hk_mem := Finset.mem_Ioc.mp hk
  have hk_gt_k0 : kgrid 0 < k := lt_of_le_of_lt hk0_le_K hk_mem.1
  have hk_le_kM : k ≤ kgrid M := by rw [hkM_eq_Y]; exact hk_mem.2
  obtain ⟨j, hj, hj1, hj2⟩ := exists_grid_bracket kgrid hkgrid_mono M k hk_gt_k0 hk_le_kM
  have hj_in : j ∈ Finset.range (M + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
  have hj1_in : j + 1 ∈ Finset.range (M + 1) :=
    Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj))
  have hsqrt_le_kj : Nat.sqrt Y ≤ kgrid j :=
    le_trans hsqrt_le_k0 ((monotone_nat_of_le_succ hkgrid_mono) (Nat.zero_le j))
  have hb0 := hgrid_bound j hj_in
  have hb1 := hgrid_bound (j + 1) hj1_in
  have hc := hcell_bound j hj
  constructor
  · have hm := diff_between_monotone (box := box) (le_of_lt hj1) hj2 hsqrt_le_kj w0 hw0_nn f g hf_nn hg_nn
    have hmax : max |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) (kgrid j), w0 n * (f n u - g n u)|
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) (kgrid (j + 1)), w0 n * (f n u - g n u)| ≤
        (ε / 2) * x / Real.log x := max_le hb0.1 hb1.1
    calc |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, w0 n * (f n u - g n u)|
        ≤ (ε / 2) * x / Real.log x + (ε / 2) * x / Real.log x := by linarith only [hm, hmax, hc.1]
      _ = ε * x / Real.log x := by ring
  · have hm := diff_between_monotone (box := box) (le_of_lt hj1) hj2 hsqrt_le_kj w1 hw1_nn f g hf_nn hg_nn
    have hmax : max |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) (kgrid j), w1 n * (f n u - g n u)|
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) (kgrid (j + 1)), w1 n * (f n u - g n u)| ≤
        (ε / 2) * x / Real.log x := max_le hb0.2 hb1.2
    calc |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, w1 n * (f n u - g n u)|
        ≤ (ε / 2) * x / Real.log x + (ε / 2) * x / Real.log x := by linarith only [hm, hmax, hc.2]
      _ = ε * x / Real.log x := by ring

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1
