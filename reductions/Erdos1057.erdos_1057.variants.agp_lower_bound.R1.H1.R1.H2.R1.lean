import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Alford-Granville-Pomerance (1994) reduction for the Section 4 prime reservoir
(`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2`).

We reduce the AGP Section 4 prime-production target to two classical analytic
number theory theorems from Alford, Granville, and Pomerance, Annals of
Mathematics 139 (1994), 703-722:

* `H1`: Friedlander (1989) / AGP Section 3 smooth-shifted primes
  (`q ∈ (c u^13, u^13]` with `q - 1 ∣ W ≤ 4^(u^4)`).
* `H2`: AGP Theorem 2.1 lower bound on primes `p ≡ 1 [MOD d]` up to
  `d ≤ x^(83/200)` outside a bounded set of exceptional moduli.

The Brun-Titchmarsh upper bound for `d^2 ≤ x` is proved completely inside the
file via the Selberg lambda-squared sieve, together with the sieve/pigeonhole
reservoir construction, Davenport exponent estimate, binomial ratio bound, and
interval covering for all sufficiently large real `X`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1

open Finset Real
open scoped BigOperators Classical

/-- Smooth-shifted primes (Friedlander 1989 / AGP 1994 Section 3, with `y = u^4`, `y^(13/4) = u^13`):
for all large `u`, there exist `W ≤ 4^(u^4)` and at least `c * u^13 / log(u+2)` primes `q`
in `(c * u^13, u^13]` with `q - 1 ∣ W`. -/
def H1 : Prop :=
  ∃ (c : ℝ) (U₀ : ℕ), 0 < c ∧
    ∀ u : ℕ, U₀ ≤ u →
      ∃ (W : ℕ) (Q : Finset ℕ),
        0 < W ∧ W ≤ 4 ^ (u ^ 4) ∧
        (∀ q ∈ Q, q.Prime ∧ q - 1 ∣ W ∧
          c * ((u : ℝ) ^ 13) < (q : ℝ) ∧ (q : ℝ) ≤ (u : ℝ) ^ 13) ∧
        c * ((u : ℝ) ^ 13) / Real.log ((u + 2 : ℕ) : ℝ) ≤ (Q.card : ℝ)

/-- Uniform primes in arithmetic progressions `1 mod d` up to `d ≤ x^(83/200)` outside a bounded
set of exceptional moduli (AGP 1994 Theorem 2.1, since `83/200 = 0.415 < 5/12`). -/
def H2 : Prop :=
  ∃ (c : ℝ) (X₀ K : ℕ) (E : ℕ → Finset ℕ),
    0 < c ∧ (∀ x, (E x).card ≤ K ∧ ∀ b ∈ E x, 1 < b) ∧
    ∀ x d : ℕ, X₀ ≤ x → 1 ≤ d → d ^ 200 ≤ x ^ 83 → (∀ b ∈ E x, ¬ b ∣ d) →
      c * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ)

namespace BrunTitchmarsh
open Finset Real ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Counting multiples of `k` in the arithmetic progression `n ≡ 1 [MOD d]`, `1 ≤ n ≤ x`,
when `Nat.Coprime k d`. -/
lemma card_mult_in_ap {x d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hcop : Nat.Coprime k d) :
    |((((Finset.Icc 1 x).filter (fun n => n ≡ 1 [MOD d] ∧ k ∣ n)).card : ℝ) -
        (x : ℝ) / ((d * k : ℕ) : ℝ))| ≤ 1 := by
  set M := d * k
  have hMpos : 0 < M := Nat.mul_pos hd hk
  have hMpos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  let cr := Nat.chineseRemainder hcop 0 1
  set r := cr.val % M
  have hr_lt : r < M := Nat.mod_lt _ hMpos
  have hr_modk : r ≡ 0 [MOD k] := by
    have h1 : cr.val ≡ 0 [MOD k] := cr.property.1
    have h2 : r ≡ cr.val [MOD k] := by
      have hkdvd : k ∣ M := dvd_mul_left k d
      exact (Nat.mod_modEq cr.val M).of_dvd hkdvd
    exact h2.trans h1
  have hr_modd : r ≡ 1 [MOD d] := by
    have h1 : cr.val ≡ 1 [MOD d] := cr.property.2
    have h2 : r ≡ cr.val [MOD d] := by
      have hddvd : d ∣ M := dvd_mul_right d k
      exact (Nat.mod_modEq cr.val M).of_dvd hddvd
    exact h2.trans h1
  have hfilt_eq : (Finset.Icc 1 x).filter (fun n => n ≡ 1 [MOD d] ∧ k ∣ n) =
      (Finset.Icc 1 x).filter (fun n => n ≡ r [MOD M]) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hIcc, hnd, hkn⟩
      refine ⟨hIcc, (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨?_, ?_⟩⟩
      · exact hnd.trans hr_modd.symm
      · exact ((Nat.modEq_zero_iff_dvd).mpr hkn).trans hr_modk.symm
    · rintro ⟨hIcc, hnM⟩
      have ⟨hnd, hnk⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mpr hnM
      exact ⟨hIcc, hnd.trans hr_modd, (Nat.modEq_zero_iff_dvd).mp (hnk.trans hr_modk)⟩
  rw [hfilt_eq]
  by_cases hr0 : r = 0
  · have hcard : ((Finset.Icc 1 x).filter (fun n => n ≡ r [MOD M])).card = x / M := by
      have himg : (Finset.Icc 1 x).filter (fun n => n ≡ r [MOD M]) =
          (Finset.Icc 1 (x / M)).image (fun q => M * q) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hr0]
        constructor
        · rintro ⟨⟨h1, hnx⟩, hmod⟩
          have hdvd : M ∣ n := (Nat.modEq_zero_iff_dvd).mp hmod
          obtain ⟨q, rfl⟩ := hdvd
          refine ⟨q, ⟨?_, ?_⟩, rfl⟩
          · exact Nat.pos_of_mul_pos_left (show 0 < M * q by omega)
          · exact (Nat.le_div_iff_mul_le hMpos).mpr (by rw [mul_comm]; exact hnx)
        · rintro ⟨q, ⟨hq1, hqx⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hMpos hq1, ?_⟩, (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right M q)⟩
          have := (Nat.le_div_iff_mul_le hMpos).mp hqx
          linarith
      rw [himg, Finset.card_image_of_injOn]
      · rw [Nat.card_Icc, Nat.add_sub_cancel]
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hMpos hab
    rw [hcard, abs_le]
    have hlo : (x : ℝ) / (M : ℝ) - 1 < ((x / M : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod x M
      have hmod_lt : (x % M : ℕ) < M := Nat.mod_lt x hMpos
      have h1 : (M : ℝ) * ((x / M : ℕ) : ℝ) + (x % M : ℕ) = (x : ℝ) := by exact_mod_cast hdiv
      have h2 : ((x % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hmod_lt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos_r]
      nlinarith
    have hhi : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hMpos_r]
      exact_mod_cast Nat.div_mul_le_self x M
    constructor <;> linarith
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hxr : x < r
    · have hemp : (Finset.Icc 1 x).filter (fun n => n ≡ r [MOD M]) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hmod
        have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
        have hnm : n % M = r % M := hmod
        rw [Nat.mod_eq_of_lt (by omega : n < M), Nat.mod_eq_of_lt hr_lt] at hnm
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      rw [div_le_one hMpos_r]
      exact_mod_cast (show x ≤ M by omega)
    · have hrx : r ≤ x := Nat.le_of_not_lt hxr
      have hcard : ((Finset.Icc 1 x).filter (fun n => n ≡ r [MOD M])).card = (x - r) / M + 1 := by
        have himg : (Finset.Icc 1 x).filter (fun n => n ≡ r [MOD M]) =
            (Finset.range ((x - r) / M + 1)).image (fun q => M * q + r) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, hnx⟩, hmod⟩
            have hnm : n % M = r := by
              have : n % M = r % M := hmod
              rwa [Nat.mod_eq_of_lt hr_lt] at this
            have hnr : r ≤ n := by
              have := Nat.div_add_mod n M
              omega
            refine ⟨n / M, ?_, ?_⟩
            · have hq : M * (n / M) + r = n := by
                have := Nat.div_add_mod n M
                omega
              have hle : n / M ≤ (x - r) / M :=
                (Nat.le_div_iff_mul_le hMpos).mpr (by rw [mul_comm]; omega)
              omega
            · have := Nat.div_add_mod n M
              omega
          · rintro ⟨q, hq, rfl⟩
            refine ⟨⟨by omega, ?_⟩, ?_⟩
            · have hqle : q ≤ (x - r) / M := by omega
              have := (Nat.le_div_iff_mul_le hMpos).mp hqle
              rw [mul_comm] at this
              omega
            · rw [Nat.ModEq, Nat.mul_add_mod]
        rw [himg, Finset.card_image_of_injOn]
        · rw [Finset.card_range]
        · intro a _ b _ hab
          dsimp only at hab
          exact Nat.eq_of_mul_eq_mul_left hMpos (by omega)
      rw [hcard, abs_le]
      have hhi : (((x - r) / M + 1 : ℕ) : ℝ) - (x : ℝ) / (M : ℝ) ≤ 1 := by
        have h1 : (((x - r) / M : ℕ) : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hMpos_r]
          have : (x - r) / M * M ≤ x := (Nat.div_mul_le_self (x - r) M).trans (Nat.sub_le x r)
          exact_mod_cast this
        push_cast
        linarith
      have hlo : -1 ≤ (((x - r) / M + 1 : ℕ) : ℝ) - (x : ℝ) / (M : ℝ) := by
        have hdiv := Nat.div_add_mod (x - r) M
        have hmod_lt : (x - r) % M < M := Nat.mod_lt (x - r) hMpos
        have h1 : (M : ℝ) * (((x - r) / M : ℕ) : ℝ) + (((x - r) % M : ℕ) : ℝ) = ((x - r : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        have h2 : (((x - r) % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hmod_lt
        have h3 : ((x - r : ℕ) : ℝ) = (x : ℝ) - (r : ℝ) := Nat.cast_sub hrx
        have hr_le_M : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_lt.le
        have hmul : (x : ℝ) - (M : ℝ) ≤ (M : ℝ) * (((x - r) / M : ℕ) : ℝ) + (M : ℝ) := by linarith
        have hdiv_le : (x : ℝ) / (M : ℝ) - 1 ≤ (((x - r) / M : ℕ) : ℝ) + 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hMpos_r]
          linarith
        push_cast
        linarith
      exact ⟨hlo, hhi⟩

/-- Inverse of lcm expanded via Euler's totient sum over divisors of gcd. -/
lemma lcm_inv_eq_sum_totient {m₁ m₂ : ℕ} (h1 : 0 < m₁) (h2 : 0 < m₂) :
    (1 : ℝ) / (Nat.lcm m₁ m₂ : ℝ) =
      ∑ r ∈ (Nat.gcd m₁ m₂).divisors, (Nat.totient r : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ)) := by
  have hgl : (Nat.gcd m₁ m₂ : ℝ) * (Nat.lcm m₁ m₂ : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm m₁ m₂
  have hsum : ∑ r ∈ (Nat.gcd m₁ m₂).divisors, (Nat.totient r : ℝ) = (Nat.gcd m₁ m₂ : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Nat.sum_totient (Nat.gcd m₁ m₂)
  rw [← Finset.sum_div, hsum]
  have hm1 : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hm2 : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
  have hlcm : (Nat.lcm m₁ m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_pos h1 h2).ne'
  rw [div_eq_div_iff hlcm (mul_ne_zero hm1 hm2), one_mul]
  linarith

/-- For squarefree `m ≥ 1`, `∑ a ∈ m.divisors, 1 / φ(a) = m / φ(m)`. -/
lemma sum_inv_totient_divisors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) / (Nat.totient m : ℝ) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hphim_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
  have hterm : ∀ a ∈ m.divisors, (Nat.totient m : ℝ) * ((1 : ℝ) / (Nat.totient a : ℝ)) =
      (Nat.totient (m / a) : ℝ) := by
    intro a ha
    have hadvd : a ∣ m := Nat.dvd_of_mem_divisors ha
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hadvd hm_pos
    have hcop : Nat.Coprime a (m / a) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg_sq : Nat.gcd a (m / a) * Nat.gcd a (m / a) ∣ m := by
        have h1 : Nat.gcd a (m / a) ∣ a := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd a (m / a) ∣ m / a := Nat.gcd_dvd_right _ _
        have h3 := mul_dvd_mul h1 h2
        rwa [Nat.mul_div_cancel' hadvd] at h3
      exact Nat.isUnit_iff.mp (hm _ hg_sq)
    have hmul : Nat.totient m = Nat.totient a * Nat.totient (m / a) := by
      have : a * (m / a) = m := Nat.mul_div_cancel' hadvd
      conv_lhs => rw [← this]
      exact Nat.totient_mul hcop
    have hphia_ne : (Nat.totient a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr ha_pos).ne'
    have hmul_r : (Nat.totient m : ℝ) = (Nat.totient a : ℝ) * (Nat.totient (m / a) : ℝ) := by
      exact_mod_cast hmul
    rw [hmul_r]
    field_simp
  have hsum : (Nat.totient m : ℝ) * ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
    have hbij : ∑ a ∈ m.divisors, (Nat.totient (m / a) : ℝ) =
        ∑ b ∈ m.divisors, (Nat.totient b : ℝ) := by
      refine Finset.sum_nbij (fun a => m / a) ?_ ?_ ?_ ?_
      · intro a ha
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hm.ne_zero⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₁)
        have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₂)
        have hdiv_pos : 0 < m / a₁ :=
          Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors ha₁))
            (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha₁) hm_pos)
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
      · intro b hb
        refine ⟨m / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hm.ne_zero⟩, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm.ne_zero
      · intro _ _; rfl
    rw [hbij, ← Nat.cast_sum]
    exact_mod_cast Nat.sum_totient m
  rw [eq_div_iff hphim_pos.ne', mul_comm]
  exact hsum

/-- Selberg upper bound on integers in `[1, x]` congruent to `1 mod d` and coprime to all
primes `≤ z` not dividing `d`: at most `x / (d * G) + z^2`. -/
lemma selberg_sieve_ap {x d z : ℕ} (hd : 1 ≤ d) (hz : 1 ≤ z) :
    let S := (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let A := (Finset.Icc 1 x).filter (fun n => n ≡ 1 [MOD d])
    ((A.filter (fun n => ∀ m ∈ S, m ∣ n → m = 1)).card : ℝ) ≤
      (x : ℝ) / ((d : ℝ) * G) + (z : ℝ) ^ 2 := by
  intro S G A
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left d⟩
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2.1
  have hS_cop : ∀ m ∈ S, Nat.Coprime m d := fun m hm => (Finset.mem_filter.mp hm).2.2
  have hG_ge1 : (1 : ℝ) ≤ G := by
    have hterm : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) (fun r _ => by positivity) h1S
    simpa using hterm
  have hG_pos : 0 < G := by linarith
  -- Optimal Selberg weights
  let u (r : ℕ) : ℝ := ((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))
  let lam (m : ℕ) : ℝ := (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r), ((μ (r / m) : ℤ) : ℝ) * u r
  -- Alternative formula for lam m when m ∈ S
  have hlam_alt : ∀ m ∈ S,
      lam m = ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
        ∑ k ∈ S.filter (fun k => k ≤ z / m ∧ Nat.Coprime k m), (1 : ℝ) / (Nat.totient k : ℝ) := by
    intro m hm
    have hm_pos : 0 < m := hS_pos m hm
    have hm_sq : Squarefree m := hS_sq m hm
    have hm_cop : Nat.Coprime m d := hS_cop m hm
    have hbij : ∑ r ∈ S.filter (fun r => m ∣ r), ((μ (r / m) : ℤ) : ℝ) * u r =
        ∑ k ∈ S.filter (fun k => k ≤ z / m ∧ Nat.Coprime k m),
          ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
      refine Finset.sum_nbij (fun r => r / m) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        have hr_sq := hS_sq r hrS
        have hr_le := hS_le r hrS
        have hr_cop := hS_cop r hrS
        have hk_pos : 0 < r / m := Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) hmr) hm_pos
        have hk_le_z : r / m ≤ z := (Nat.div_le_self r m).trans hr_le
        have hk_le_zm : r / m ≤ z / m := Nat.div_le_div_right hr_le
        have hk_sq : Squarefree (r / m) := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hk_cop_d : Nat.Coprime (r / m) d := hr_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hmr)
        have hk_cop_m : Nat.Coprime (r / m) m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd (r / m) m * Nat.gcd (r / m) m ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left (r / m) m) (Nat.gcd_dvd_right (r / m) m)
            rwa [Nat.div_mul_cancel hmr] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_z⟩,
          hk_sq, hk_cop_d⟩, hk_le_zm, hk_cop_m⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [heq] at h1
        exact h1.symm.trans h2
      · intro k hk
        obtain ⟨hkS, hkle, hkcopm⟩ := Finset.mem_filter.mp hk
        have hmk_pos : 0 < m * k := Nat.mul_pos hm_pos (hS_pos k hkS)
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        have hmk_sq : Squarefree (m * k) :=
          (Nat.squarefree_mul hkcopm.symm).mpr ⟨hm_sq, hS_sq k hkS⟩
        have hmk_cop : Nat.Coprime (m * k) d := hm_cop.mul_left (hS_cop k hkS)
        refine ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩, hmk_sq, hmk_cop⟩, dvd_mul_right m k⟩,
          Nat.mul_div_cancel_left k hm_pos⟩
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        set k := r / m
        have hmk : m * k = r := Nat.mul_div_cancel' hmr
        have hr_sq := hS_sq r hrS
        have hk_sq : Squarefree k := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hcop_mk : Nat.Coprime m k := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd m k * Nat.gcd m k ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k)
            rwa [hmk] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        have hmu_mul : μ r = μ m * μ k := by
          rw [← hmk]
          exact isMultiplicative_moebius.map_mul_of_coprime hcop_mk
        have hmu_k_sq : ((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) = 1 := by
          have : (μ k) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree hk_sq
          have h1 : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ k : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient r : ℝ) = (Nat.totient m : ℝ) * (Nat.totient k : ℝ) := by
          rw [← hmk, Nat.totient_mul hcop_mk, Nat.cast_mul]
        dsimp only [u]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        have hphim_ne : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
        have hphik_ne : (Nat.totient k : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) hmr) hm_pos)).ne'
        calc ((μ k : ℤ) : ℝ) * (((μ m : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) / (G * ((Nat.totient m : ℝ) * (Nat.totient k : ℝ))))
            = (((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ)) * ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ) * (Nat.totient k : ℝ)) := by ring
          _ = ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
              rw [hmu_k_sq]; ring
    dsimp only [lam]
    rw [hbij, ← Finset.mul_sum]
    ring
  -- Property 1: lam 1 = 1
  have hlam_one : lam 1 = 1 := by
    rw [hlam_alt 1 h1S]
    have hfilt : S.filter (fun k => k ≤ z / 1 ∧ Nat.Coprime k 1) = S := by
      ext k
      simp only [Finset.mem_filter, Nat.div_one, and_iff_left_iff_imp]
      intro h; exact ⟨hS_le k h, Nat.coprime_one_right k⟩
    rw [hfilt, moebius_apply_one, Nat.totient_one]
    simp only [Int.cast_one, Nat.cast_one, mul_one, one_mul]
    have : (1 : ℝ) / G * G = 1 := by field_simp
    exact this
  -- Property 2: |lam m| ≤ 1 for all m ∈ S
  have hlam_abs : ∀ m ∈ S, |lam m| ≤ 1 := by
    intro m hm
    rw [hlam_alt m hm]
    have hm_sq := hS_sq m hm
    have hm_pos := hS_pos m hm
    have hm_cop := hS_cop m hm
    let Sm := S.filter (fun k => k ≤ z / m ∧ Nat.Coprime k m)
    have hprod_le : (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) ≤ G := by
      rw [← sum_inv_totient_divisors_of_squarefree hm_sq, Finset.sum_mul]
      have hpair : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
          ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hcop_ak : Nat.Coprime a k :=
          (Finset.mem_filter.mp hk).2.2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
        rw [Nat.totient_mul hcop_ak, Nat.cast_mul, one_div_mul_one_div]
      rw [hpair]
      have himg_sub : (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2) ⊆ S := by
        intro r hr
        obtain ⟨⟨a, k⟩, hak, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨ha, hk⟩ := Finset.mem_product.mp hak
        obtain ⟨hkS, hkle, hkcopm⟩ := Finset.mem_filter.mp hk
        have hadvd := Nat.dvd_of_mem_divisors ha
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hadvd hm_pos
        have ha_le : a ≤ m := Nat.le_of_dvd hm_pos hadvd
        have hak_pos : 0 < a * k := Nat.mul_pos ha_pos (hS_pos k hkS)
        have hak_le : a * k ≤ z := by
          have h1 : a * k ≤ m * (z / m) := Nat.mul_le_mul ha_le hkle
          exact h1.trans (Nat.mul_div_le z m)
        have hcop_ak : Nat.Coprime a k := hkcopm.symm.coprime_dvd_left hadvd
        have hak_sq : Squarefree (a * k) :=
          (Nat.squarefree_mul hcop_ak).mpr ⟨hm_sq.squarefree_of_dvd hadvd, hS_sq k hkS⟩
        have hak_cop : Nat.Coprime (a * k) d :=
          (hm_cop.coprime_dvd_left hadvd).mul_left (hS_cop k hkS)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hak_pos, hak_le⟩, hak_sq, hak_cop⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(m.divisors ×ˢ Sm) : Set (ℕ × ℕ)) := by
        rintro ⟨a₁, k₁⟩ h1 ⟨a₂, k₂⟩ h2 heq
        dsimp only at heq
        obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp h1
        obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp h2
        have hcop1 : Nat.Coprime k₁ m := (Finset.mem_filter.mp hk₁).2.2
        have hcop2 : Nat.Coprime k₂ m := (Finset.mem_filter.mp hk₂).2.2
        have hgcd1 : Nat.gcd (a₁ * k₁) m = a₁ := by
          rw [mul_comm, hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₁)]
        have hgcd2 : Nat.gcd (a₂ * k₂) m = a₂ := by
          rw [mul_comm, hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₂)]
        have ha_eq : a₁ = a₂ := by rw [← hgcd1, heq, hgcd2]
        have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha₁) hm_pos
        have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [ha_eq] at heq ⊢)
        exact Prod.ext ha_eq hk_eq
      calc ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
          = ∑ r ∈ (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
            (Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
              (fun x hx y hy hxy => hinj hx hy hxy)).symm
        _ ≤ ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
    have hmu_abs : |((μ m : ℤ) : ℝ)| = 1 := by
      have : |μ m| = 1 := abs_moebius_eq_one_of_squarefree hm_sq
      exact_mod_cast this
    have hnonneg : 0 ≤ (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) := by
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have heq_abs : |((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
        ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)| =
        ((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G := by
      have hre : ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
          ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
          ((μ m : ℤ) : ℝ) * (((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G) := by
        ring
      rw [hre, abs_mul, hmu_abs, one_mul, abs_of_nonneg (div_nonneg hnonneg hG_pos.le)]
    rw [heq_abs, div_le_one hG_pos]
    exact hprod_le
  -- Property 3: Möbius inversion ∑_{m ∈ S, r ∣ m} lam m / m = u r for all r ∈ S
  have hmob_inv : ∀ r ∈ S, ∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ) = u r := by
    intro r hr
    have hinner : ∀ m ∈ S.filter (fun m => r ∣ m),
        lam m / (m : ℝ) = ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t := by
      intro m hm
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (hS_pos m (Finset.mem_filter.mp hm).1).ne'
      dsimp only [lam]
      field_simp
    rw [Finset.sum_congr rfl hinner]
    -- Rewrite both filters using ite over S and swap sums
    have hswap : ∑ m ∈ S.filter (fun m => r ∣ m), ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t =
        ∑ t ∈ S.filter (fun t => r ∣ t),
          (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t := by
      have hL : ∑ m ∈ S.filter (fun m => r ∣ m), ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t =
          ∑ m ∈ S, ∑ t ∈ S, if r ∣ m ∧ m ∣ t then ((μ (t / m) : ℤ) : ℝ) * u t else 0 := by
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hrm : r ∣ m <;> simp [hrm]
      have hR : ∑ t ∈ S.filter (fun t => r ∣ t),
          (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
          ∑ t ∈ S, ∑ m ∈ S, if r ∣ m ∧ m ∣ t then ((μ (t / m) : ℤ) : ℝ) * u t else 0 := by
        simp_rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hrt : r ∣ t
        · simp only [hrt, ↓reduceIte]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        · simp only [hrt, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro m _
          have : ¬ (r ∣ m ∧ m ∣ t) := fun h => hrt (h.1.trans h.2)
          simp [this]
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    have hcollapse : ∀ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
        if t = r then u r else 0 := by
      intro t ht
      obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp ht
      have hr_pos := hS_pos r hr
      have ht_pos := hS_pos t htS
      set q := t / r
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr_pos
      have hbij : ∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ) =
          ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) := by
        refine Finset.sum_nbij (fun m => t / m) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨_, hrm, hmt⟩ := Finset.mem_filter.mp hm
          refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
          obtain ⟨a, rfl⟩ := hrm
          obtain ⟨b, hb⟩ := hmt
          have hqeq : q = a * b := by
            have : r * (a * b) = t := by linarith
            dsimp only [q]
            rw [← this, Nat.mul_div_cancel_left _ hr_pos]
          have htm : t / (r * a) = b := by
            have : r * a * b = t := hb.symm
            rw [← this, Nat.mul_div_cancel_left _ (Nat.mul_pos hr_pos (by
              have : 0 < r * a := by
                have := hS_pos (r * a) (Finset.mem_filter.mp hm).1
                exact this
              exact Nat.pos_of_mul_pos_left this))]
          rw [hqeq, htm]
          exact dvd_mul_left b a
        · intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2.2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2.2
          have hd_pos : 0 < t / m₁ := Nat.div_pos (Nat.le_of_dvd ht_pos (Finset.mem_filter.mp hm₁).2.2)
            (hS_pos m₁ (Finset.mem_filter.mp hm₁).1)
          rw [heq] at h1
          exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
        · intro k hk
          have hkq : k ∣ q := Nat.dvd_of_mem_divisors hk
          have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkq hq_pos
          have hkt : k ∣ t := hkq.trans (Nat.div_dvd_of_dvd hrt)
          refine ⟨t / k, ?_, Nat.div_div_self hkt ht_pos.ne'⟩
          have htk_dvd : t / k ∣ t := Nat.div_dvd_of_dvd hkt
          have htk_pos : 0 < t / k := Nat.div_pos (Nat.le_of_dvd ht_pos hkt) hk_pos
          have htk_le : t / k ≤ z := (Nat.le_of_dvd ht_pos htk_dvd).trans (hS_le t htS)
          have htk_sq : Squarefree (t / k) := (hS_sq t htS).squarefree_of_dvd htk_dvd
          have htk_cop : Nat.Coprime (t / k) d := (hS_cop t htS).coprime_dvd_left htk_dvd
          have hr_dvd_tk : r ∣ t / k := by
            obtain ⟨c, hc⟩ := hkq
            refine ⟨c, ?_⟩
            have h1 : t = r * (k * c) := by
              have := Nat.mul_div_cancel' hrt
              rw [← this]; change r * q = r * (k * c); rw [hc]
            have h2 : k * (r * c) = t := by linarith
            rw [← h2, Nat.mul_div_cancel_left _ hk_pos]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨htk_pos, htk_le⟩, htk_sq, htk_cop⟩, hr_dvd_tk, htk_dvd⟩
        · intro _ _; rfl
      rw [hbij]
      have hmz : ∑ k ∈ q.divisors, (μ k : ℤ) = if q = 1 then 1 else 0 := by
        have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f q) moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
        have h2 : ∑ x ∈ q.divisorsAntidiagonal, μ x.1 * (ζ : ArithmeticFunction ℤ) x.2 =
            ∑ k ∈ q.divisors, μ k := by
          rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ζ : ArithmeticFunction ℤ) b)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : q / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_divisors hk))
            (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hq_pos)).ne'
          simp [ArithmeticFunction.zeta_apply, hne]
        rw [← h2]
        exact h1
      have hmz_r : ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) = if q = 1 then 1 else 0 := by
        rw [← Int.cast_sum, hmz]
        split_ifs <;> simp
      rw [hmz_r]
      by_cases htr : t = r
      · have hq1 : q = 1 := by simp [q, htr, Nat.div_self hr_pos]
        simp [htr, hq1]
      · have hqne1 : q ≠ 1 := by
          intro hq1
          have := Nat.mul_div_cancel' hrt
          rw [show t / r = 1 from hq1, mul_one] at this
          exact htr this.symm
        simp [htr, hqne1]
    rw [Finset.sum_congr rfl hcollapse]
    simp [Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩]
  -- Property 4: Main quadratic form = 1 / G
  have hmain : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) = 1 / G := by
    have hexpand : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
          if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
      have h1 := lcm_inv_eq_sum_totient (hS_pos m₁ hm₁) (hS_pos m₂ hm₂)
      have hdiv_sub : (Nat.gcd m₁ m₂).divisors ⊆ S := by
        intro r hr
        have hdvd := Nat.dvd_of_mem_divisors hr
        have hr1 : r ∣ m₁ := hdvd.trans (Nat.gcd_dvd_left _ _)
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr1 (hS_pos m₁ hm₁)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, (Nat.le_of_dvd (hS_pos m₁ hm₁) hr1).trans (hS_le m₁ hm₁)⟩,
          (hS_sq m₁ hm₁).squarefree_of_dvd hr1, (hS_cop m₁ hm₁).coprime_dvd_left hr1⟩
      have hdiv_eq : (Nat.gcd m₁ m₂).divisors = S.filter (fun r => r ∣ m₁ ∧ r ∣ m₂) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨h12, hne⟩
          exact ⟨hdiv_sub (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h12.1 h12.2, hne⟩), h12⟩
        · rintro ⟨_, h12⟩
          exact ⟨h12, (Nat.gcd_pos_of_pos_left m₂ (hS_pos m₁ hm₁)).ne'⟩
      rw [div_eq_mul_one_div, h1, Finset.mul_sum, hdiv_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hexpand]
    -- Swap r to the outermost sum
    have hswap : ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
        (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) =
        ∑ r ∈ S, (Nat.totient r : ℝ) * (∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ)) ^ 2 := by
      have h1 : ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
          (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) =
          ∑ r ∈ S, ∑ m₁ ∈ S, ∑ m₂ ∈ S,
          (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) := by
        calc ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
              (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0)
            = ∑ m₁ ∈ S, ∑ r ∈ S, ∑ m₂ ∈ S,
              (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r ∈ S, ∑ m₁ ∈ S, ∑ m₂ ∈ S,
              (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) :=
              Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      by_cases h1 : r ∣ m₁
      · simp only [h1, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        split_ifs <;> ring
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hswap]
    have hterm : ∀ r ∈ S, (Nat.totient r : ℝ) * (∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ)) ^ 2 =
        (1 / G ^ 2) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      rw [hmob_inv r hr]
      dsimp only [u]
      have hmu_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by
        have : (μ r) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree (hS_sq r hr)
        exact_mod_cast this
      have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (hS_pos r hr)).ne'
      rw [div_pow, hmu_sq, mul_pow]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (1 / G ^ 2) * G = 1 / G
    field_simp
  -- Now apply Selberg's inequality to A
  have hsieve_ineq : ((A.filter (fun n => ∀ m ∈ S, m ∣ n → m = 1)).card : ℝ) ≤
      ∑ n ∈ A, (∑ m ∈ S.filter (fun m => m ∣ n), lam m) ^ 2 := by
    have hle : ∑ n ∈ A, (if ∀ m ∈ S, m ∣ n → m = 1 then (1 : ℝ) else 0) ≤
        ∑ n ∈ A, (∑ m ∈ S.filter (fun m => m ∣ n), lam m) ^ 2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs with hgood
      · have hfilt : S.filter (fun m => m ∣ n) = {1} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hmS, hmn⟩; exact hgood m hmS hmn
          · rintro rfl; exact ⟨h1S, one_dvd n⟩
        rw [hfilt, Finset.sum_singleton, hlam_one, one_pow]
      · exact sq_nonneg _
    simpa [Finset.sum_boole] using hle
  -- Expand the square and swap sums
  have hexp_sq : ∑ n ∈ A, (∑ m ∈ S.filter (fun m => m ∣ n), lam m) ^ 2 =
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ *
        ((A.filter (fun n => Nat.lcm m₁ m₂ ∣ n)).card : ℝ) := by
    have hstep1 : ∀ n ∈ A, (∑ m ∈ S.filter (fun m => m ∣ n), lam m) ^ 2 =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, if Nat.lcm m₁ m₂ ∣ n then lam m₁ * lam m₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      by_cases h1 : m₁ ∣ n
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        by_cases h2 : m₂ ∣ n
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have : ¬ Nat.lcm m₁ m₂ ∣ n := fun h => h2 ((Nat.dvd_lcm_right m₁ m₂).trans h)
          simp [h2, this]
      · simp only [h1, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro m₂ _
        have : ¬ Nat.lcm m₁ m₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left m₁ m₂).trans h)
        simp [this]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Apply card_mult_in_ap to each pair (m₁, m₂)
  have hbound_pairs : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ *
      ((A.filter (fun n => Nat.lcm m₁ m₂ ∣ n)).card : ℝ) ≤
      (x : ℝ) / (d : ℝ) * (∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ)) +
        (S.card : ℝ) ^ 2 := by
    have hdiff : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ *
        (((A.filter (fun n => Nat.lcm m₁ m₂ ∣ n)).card : ℝ) -
          (x : ℝ) / ((d * Nat.lcm m₁ m₂ : ℕ) : ℝ)) ≤ (S.card : ℝ) ^ 2 := by
      calc ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ *
            (((A.filter (fun n => Nat.lcm m₁ m₂ ∣ n)).card : ℝ) -
              (x : ℝ) / ((d * Nat.lcm m₁ m₂ : ℕ) : ℝ))
          ≤ ∑ m₁ ∈ S, ∑ m₂ ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => ?_
            have hlcm_pos : 1 ≤ Nat.lcm m₁ m₂ := Nat.lcm_pos (hS_pos m₁ hm₁) (hS_pos m₂ hm₂)
            have hlcm_cop : Nat.Coprime (Nat.lcm m₁ m₂) d := by
              exact ((hS_cop m₁ hm₁).mul_left (hS_cop m₂ hm₂)).coprime_dvd_left (Nat.lcm_dvd_mul m₁ m₂)
            have hrem := card_mult_in_ap (x := x) hd hlcm_pos hlcm_cop
            have hfilt_eq : A.filter (fun n => Nat.lcm m₁ m₂ ∣ n) =
                (Finset.Icc 1 x).filter (fun n => n ≡ 1 [MOD d] ∧ Nat.lcm m₁ m₂ ∣ n) := by
              ext n; simp [A, and_assoc]
            rw [hfilt_eq]
            have hle1 : |lam m₁ * lam m₂ *
                ((((Finset.Icc 1 x).filter (fun n => n ≡ 1 [MOD d] ∧ Nat.lcm m₁ m₂ ∣ n)).card : ℝ) -
                  (x : ℝ) / ((d * Nat.lcm m₁ m₂ : ℕ) : ℝ))| ≤ 1 := by
              rw [abs_mul, abs_mul]
              have h12 : |lam m₁| * |lam m₂| ≤ 1 :=
                mul_le_one₀ (hlam_abs m₁ hm₁) (abs_nonneg _) (hlam_abs m₂ hm₂)
              exact mul_le_one₀ h12 (abs_nonneg _) hrem
            exact (le_abs_self _).trans hle1
        _ = (S.card : ℝ) ^ 2 := by simp [sq]
    have hsplit : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ *
        ((A.filter (fun n => Nat.lcm m₁ m₂ ∣ n)).card : ℝ) -
        (x : ℝ) / (d : ℝ) * (∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ)) =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ *
          (((A.filter (fun n => Nat.lcm m₁ m₂ ∣ n)).card : ℝ) -
            (x : ℝ) / ((d * Nat.lcm m₁ m₂ : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Nat.cast_mul]
      ring
    linarith
  have hScard_le : (S.card : ℝ) ≤ (z : ℝ) := by
    have : S.card ≤ z := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hS_sq_le : (S.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hScard_le 2
  rw [hexp_sq] at hsieve_ineq
  rw [hmain] at hbound_pairs
  have hmain_eq : (x : ℝ) / (d : ℝ) * (1 / G) = (x : ℝ) / ((d : ℝ) * G) := by ring
  linarith

/-- Harmonic sum bounds `Real.log z`. -/
lemma log_le_harmonic (z : ℕ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  have hstep : ∀ n ∈ Finset.Icc 1 z,
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
    have hEq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
      push_cast; field_simp; ring
    rwa [hEq] at hle
  have htel : ∑ n ∈ Finset.Icc 1 z, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
      Real.log ((z + 1 : ℕ) : ℝ) := by
    have hrec : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        Real.log ((k + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
        ring
    exact hrec z
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast (show z ≤ z + 1 by omega))
  exact hlog_le.trans (htel ▸ Finset.sum_le_sum hstep)

/-- Sum of `1 / k` over `P`-smooth integers `k ∈ [1, z]` is at most `∏_{p ∈ P} p / (p - 1)`. -/
lemma sum_inv_smooth_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => ∀ p ∈ k.primeFactors, p ∈ P), (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ P, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  induction P using Finset.induction_on with
  | empty =>
    have hfilt : (Finset.Icc 1 z).filter (fun k => ∀ p ∈ k.primeFactors, p ∈ (∅ : Finset ℕ)) = {1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, imp_false, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk1, _⟩, hemp⟩
        by_contra hk_ne1
        have hgt1 : 1 < k := by omega
        exact hemp k.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, by omega⟩)
      · rintro rfl
        exact ⟨⟨le_rfl, hz⟩, fun p hp => by simp at hp⟩
    rw [hfilt, Finset.sum_singleton, Finset.prod_empty]
    simp
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let Sp := (Finset.Icc 1 z).filter (fun k => ∀ q ∈ k.primeFactors, q ∈ P)
    let Spp := (Finset.Icc 1 z).filter (fun k => ∀ q ∈ k.primeFactors, q ∈ insert p P)
    have hcover : Spp ⊆ (Finset.range (z + 1) ×ˢ Sp).image (fun x => p ^ x.1 * x.2) := by
      intro k hk
      obtain ⟨hkIcc, hkfac⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkz⟩ := Finset.mem_Icc.mp hkIcc
      set e := k.factorization p
      have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      set k' := k / p ^ e
      have hk_eq : p ^ e * k' = k := Nat.mul_div_cancel' hpe_dvd
      have hk'_pos : 1 ≤ k' := by
        have hpos : 0 < p ^ e * k' := by omega
        exact Nat.pos_of_mul_pos_left hpos
      have hk'_le : k' ≤ z := (Nat.div_le_self k (p ^ e)).trans hkz
      have he_le : e < z + 1 := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ k := Nat.le_of_dvd (by omega) hpe_dvd
        omega
      have hk'_in_Sp : k' ∈ Sp := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, hk'_le⟩, fun q hq => ?_⟩
        have hq_in_k : q ∈ k.primeFactors := by
          have ⟨hqp, hqdk', _⟩ := Nat.mem_primeFactors.mp hq
          exact Nat.mem_primeFactors.mpr ⟨hqp, hqdk'.trans (Nat.div_dvd_of_dvd hpe_dvd), by omega⟩
        rcases Finset.mem_insert.mp (hkfac q hq_in_k) with rfl | hqP
        · exfalso
          have hpdvd : q ∣ k' := (Nat.mem_primeFactors.mp hq).2.1
          have hpe1 : q ^ (e + 1) ∣ k := by
            obtain ⟨t, ht⟩ := hpdvd
            refine ⟨t, ?_⟩
            rw [Nat.pow_succ, ← hk_eq, ht]
            ring
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
          omega
        · exact hqP
      exact Finset.mem_image.mpr ⟨(e, k'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_le, hk'_in_Sp⟩, hk_eq⟩
    have hsum_le : ∑ k ∈ Spp, (1 : ℝ) / (k : ℝ) ≤
        (∑ e ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ e)) * ∑ k' ∈ Sp, (1 : ℝ) / (k' : ℝ) := by
      have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2) (↑(Finset.range (z + 1) ×ˢ Sp) : Set (ℕ × ℕ)) := by
        rintro ⟨e₁, k₁⟩ h1 ⟨e₂, k₂⟩ h2 heq
        dsimp only at heq
        have hk1S := (Finset.mem_product.mp h1).2
        have hk2S := (Finset.mem_product.mp h2).2
        have hnd1 : ¬ p ∣ k₁ := fun h => hpP ((Finset.mem_filter.mp hk1S).2 p
          (Nat.mem_primeFactors.mpr ⟨hp, h, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1S).1).1; omega⟩))
        have hnd2 : ¬ p ∣ k₂ := fun h => hpP ((Finset.mem_filter.mp hk2S).2 p
          (Nat.mem_primeFactors.mpr ⟨hp, h, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2S).1).1; omega⟩))
        have hk1_ne : k₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1S).1).1; omega
        have hk2_ne : k₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2S).1).1; omega
        have hf1 : (p ^ e₁ * k₁).factorization p = e₁ := by
          rw [Nat.factorization_mul (pow_ne_zero e₁ hp.ne_zero) hk1_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
        have hf2 : (p ^ e₂ * k₂).factorization p = e₂ := by
          rw [Nat.factorization_mul (pow_ne_zero e₂ hp.ne_zero) hk2_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
        have he_eq : e₁ = e₂ := by rw [← hf1, heq, hf2]
        have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e₁) (by rwa [he_eq] at heq ⊢)
        exact Prod.ext he_eq hk_eq
      calc ∑ k ∈ Spp, (1 : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ (Finset.range (z + 1) ×ˢ Sp).image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ = ∑ x ∈ Finset.range (z + 1) ×ˢ Sp, (1 : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ) :=
            Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
        _ = (∑ e ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ e)) * ∑ k' ∈ Sp, (1 : ℝ) / (k' : ℝ) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ => ?_
            rw [Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div]
    have hgeom : ∑ e ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ e) ≤
        (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hr_lt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt1
      have hrew : ∑ e ∈ Finset.range (z + 1), (1 : ℝ) / ((p : ℝ) ^ e) =
          ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ e := by
        refine Finset.sum_congr rfl fun e _ => by rw [one_div_pow]
      rw [hrew, geom_sum_eq hr_lt1.ne]
      have h1 : (1 - (1 / (p : ℝ)) ^ (z + 1)) / (1 - 1 / (p : ℝ)) ≤ 1 / (1 - 1 / (p : ℝ)) := by
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (z + 1)])
          (by linarith)
      have hEq1 : (((1 : ℝ) / (p : ℝ)) ^ (z + 1) - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ (z + 1)) / (1 - 1 / (p : ℝ)) := by
        have hne1 : (1 : ℝ) / (p : ℝ) - 1 ≠ 0 := by linarith
        have hne2 : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by linarith
        rw [div_eq_div_iff hne1 hne2]
        ring
      have hEq2 : 1 / (1 - 1 / (p : ℝ)) = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [hEq1, ← hEq2]
      exact h1
    rw [Finset.prod_insert hpP]
    exact hsum_le.trans (mul_le_mul hgeom (ih hP') (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))

/-- Euler product formula in `ℝ`: `∏_{p ∈ m.primeFactors} p / (p - 1) = m / φ(m)`. -/
lemma prod_primeFactors_div_eq_div_totient {m : ℕ} (hm : 0 < m) :
    ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) = (m : ℝ) / (Nat.totient m : ℝ) := by
  have hQ := Nat.totient_eq_mul_prod_factors m
  have hR : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congr_arg (Rat.cast (K := ℝ)) hQ
    simpa [Rat.cast_prod] using this
  have hphim_ne : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hprod_mul : (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.one_lt
    rw [Nat.cast_sub hpP.one_lt.le, Nat.cast_one]
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hprod_ne : (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod_mul; norm_num at hprod_mul
  rw [hR]
  have hstep : (m : ℝ) / ((m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by
    field_simp
  rw [hstep]
  exact eq_inv_of_mul_eq_one_right hprod_mul

/-- Lower bound on the Selberg sum `G`: `(φ(d) / d) * log z ≤ G`. -/
lemma selberg_G_lower_bound {d z : ℕ} (hd : 1 ≤ d) (hz : 1 ≤ z) :
    ((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (z : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m d),
        (1 : ℝ) / (Nat.totient r : ℝ) := by
  set S := (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m d)
  set G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  let Sd := (Finset.Icc 1 z).filter (fun a => ∀ p ∈ a.primeFactors, p ∈ d.primeFactors)
  let Sr (r : ℕ) := (Finset.Icc 1 z).filter (fun s => ∀ p ∈ s.primeFactors, p ∈ r.primeFactors)
  have hharm : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤ ((d : ℝ) / (Nat.totient d : ℝ)) * G := by
    -- Cover Icc 1 z by products a * (r * s)
    let T := Sd ×ˢ S.sigma Sr
    let prodFn (x : ℕ × (Σ _r : ℕ, ℕ)) : ℕ := x.1 * (x.2.1 * x.2.2)
    have hcover : Finset.Icc 1 z ⊆ T.image prodFn := by
      intro n hn
      obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn
      have hn_ne : n ≠ 0 := by omega
      let a := ∏ p ∈ n.primeFactors.filter (· ∈ d.primeFactors), p ^ (n.factorization p)
      let b := ∏ p ∈ n.primeFactors.filter (· ∉ d.primeFactors), p ^ (n.factorization p)
      have hab : a * b = n := by
        dsimp only [a, b]
        rw [Finset.prod_filter_mul_prod_filter_not]
        exact Nat.prod_factorization_pow_eq_self hn_ne
      have ha_pos : 1 ≤ a := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hb_pos : 1 ≤ b := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have ha_le : a ≤ z := (Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩).trans hnz
      have hb_le : b ≤ z := (Nat.le_of_dvd (by omega) ⟨a, by rw [mul_comm, hab]⟩).trans hnz
      have ha_in : a ∈ Sd := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, fun p hp => ?_⟩
        have ⟨hqp, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hp
        obtain ⟨q, hq_in, hq_dvd_pow⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hq_dvd
        have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_in).1
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hqp hq_prime).mp (hqp.dvd_of_dvd_pow hq_dvd_pow)
        exact hpq ▸ (Finset.mem_filter.mp hq_in).2
      have hb_cop : Nat.Coprime b d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hg_pos : 0 < Nat.gcd b d := Nat.gcd_pos_of_pos_left d (by omega)
        set q := (Nat.gcd b d).minFac
        have hqp : q.Prime := Nat.minFac_prime hne
        have hqb : q ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
        have hqd : q ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
        obtain ⟨p, hp_in, hq_dvd_pow⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqb
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_in).1
        have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow hq_dvd_pow)
        have hpd : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hqp_eq ▸ hqd, by omega⟩
        exact (Finset.mem_filter.mp hp_in).2 hpd
      let r := ∏ p ∈ b.primeFactors, p
      have hr_dvd_b : r ∣ b := Nat.prod_primeFactors_dvd b
      have hr_pos : 1 ≤ r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      have hr_le : r ≤ z := (Nat.le_of_dvd (by omega) hr_dvd_b).trans hb_le
      have hr_sq : Squarefree r := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        have hpr : p ∣ r := (dvd_mul_left p p).trans hpp
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpr
        have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
        subst hp_eq
        have hr_split : r = p * ∏ q ∈ b.primeFactors.erase p, q := (Finset.mul_prod_erase _ _ hq).symm
        rw [hr_split] at hpp
        have hp_dvd_rest : p ∣ ∏ q ∈ b.primeFactors.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
        obtain ⟨q, hq', hpq'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp_dvd_rest
        have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq').2
        exact (Finset.mem_erase.mp hq').1 ((Nat.prime_dvd_prime_iff_eq hp hqp').mp hpq').symm
      have hr_in : r ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_sq, hb_cop.coprime_dvd_left hr_dvd_b⟩
      set s := b / r
      have hrs : r * s = b := Nat.mul_div_cancel' hr_dvd_b
      have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd_b) hr_pos
      have hs_le : s ≤ z := (Nat.div_le_self b r).trans hb_le
      have hs_in : s ∈ Sr r := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, fun p hp => ?_⟩
        have ⟨hpp, hps, _⟩ := Nat.mem_primeFactors.mp hp
        have hpb : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hpp, hps.trans (Nat.div_dvd_of_dvd hr_dvd_b), by omega⟩
        exact Nat.mem_primeFactors.mpr ⟨hpp, Finset.dvd_prod_of_mem _ hpb, by omega⟩
      exact Finset.mem_image.mpr ⟨(a, ⟨r, s⟩),
        Finset.mem_product.mpr ⟨ha_in, Finset.mem_sigma.mpr ⟨hr_in, hs_in⟩⟩, by simp [prodFn, hrs, hab]⟩
    have hsum1 : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
        ∑ x ∈ T, (1 : ℝ) / (prodFn x : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ T.image prodFn, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ x ∈ T, (1 : ℝ) / (prodFn x : ℝ) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    have hsum_T : ∑ x ∈ T, (1 : ℝ) / (prodFn x : ℝ) =
        (∑ a ∈ Sd, (1 : ℝ) / (a : ℝ)) *
          ∑ r ∈ S, ((1 : ℝ) / (r : ℝ)) * ∑ s ∈ Sr r, (1 : ℝ) / (s : ℝ) := by
      dsimp only [T, prodFn]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.cast_mul, Nat.cast_mul]
      ring
    have hSd_le : ∑ a ∈ Sd, (1 : ℝ) / (a : ℝ) ≤ (d : ℝ) / (Nat.totient d : ℝ) := by
      calc ∑ a ∈ Sd, (1 : ℝ) / (a : ℝ)
          ≤ ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
            sum_inv_smooth_le d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) z hz
        _ = (d : ℝ) / (Nat.totient d : ℝ) := prod_primeFactors_div_eq_div_totient hd
    have hS_le : ∑ r ∈ S, ((1 : ℝ) / (r : ℝ)) * ∑ s ∈ Sr r, (1 : ℝ) / (s : ℝ) ≤ G := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hSr_le : ∑ s ∈ Sr r, (1 : ℝ) / (s : ℝ) ≤ (r : ℝ) / (Nat.totient r : ℝ) := by
        calc ∑ s ∈ Sr r, (1 : ℝ) / (s : ℝ)
            ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
              sum_inv_smooth_le r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) z hz
          _ = (r : ℝ) / (Nat.totient r : ℝ) := prod_primeFactors_div_eq_div_totient hr_pos
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      calc ((1 : ℝ) / (r : ℝ)) * ∑ s ∈ Sr r, (1 : ℝ) / (s : ℝ)
          ≤ ((1 : ℝ) / (r : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) :=
            mul_le_mul_of_nonneg_left hSr_le (by positivity)
        _ = (1 : ℝ) / (Nat.totient r : ℝ) := by field_simp
    calc ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)
        ≤ (∑ a ∈ Sd, (1 : ℝ) / (a : ℝ)) *
            ∑ r ∈ S, ((1 : ℝ) / (r : ℝ)) * ∑ s ∈ Sr r, (1 : ℝ) / (s : ℝ) :=
          hsum_T ▸ hsum1
      _ ≤ ((d : ℝ) / (Nat.totient d : ℝ)) * G :=
          mul_le_mul hSd_le hS_le (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
  have hlog := (log_le_harmonic z hz).trans hharm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hphid_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (Nat.totient d : ℝ) / (d : ℝ) by positivity)
  have hsimp : (Nat.totient d : ℝ) / (d : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ) * G) = G := by
    field_simp
  rwa [hsimp] at hmul

/-- Elementary bound: `(Real.log x) ^ 4 ≤ 4096 * x` for all `x ≥ 1`. -/
lemma log_pow_four_le (x : ℝ) (hx : 1 ≤ x) : (Real.log x) ^ 4 ≤ 4096 * x := by
  let t := Real.sqrt (Real.sqrt (Real.sqrt x))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have ht8 : t ^ 8 = x := by
    dsimp only [t]
    have h1 : Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt (Real.sqrt x) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    calc Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 8
        = ((Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 2) ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2, h3]
  have hlog : Real.log x ≤ 8 * t := by
    rw [← ht8, Real.log_pow]
    have h1 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    push_cast
    linarith
  have ht4_le : t ^ 4 ≤ x := by
    have ht_ge1 : 1 ≤ t := by
      by_contra hlt
      push Not at hlt
      have : t ^ 8 < 1 := pow_lt_one₀ ht_pos.le hlt (by omega)
      linarith
    calc t ^ 4 ≤ t ^ 8 := pow_le_pow_right₀ ht_ge1 (by omega)
      _ = x := ht8
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (Real.log x) ^ 4 ≤ (8 * t) ^ 4 := pow_le_pow_left₀ hlog_nn hlog 4
    _ = 4096 * t ^ 4 := by ring
    _ ≤ 4096 * x := by linarith

theorem brun_titchmarsh :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧
      ∀ x d : ℕ, X₀ ≤ x → 1 ≤ d → d ^ 2 ≤ x →
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ) ≤
          C * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
  refine ⟨30, 65536, by norm_num, fun x d hx hd hd2 => ?_⟩
  have hq_ge : 256 ≤ x / d := by
    have hsq : d ^ 2 ≤ x := hd2
    by_contra hlt
    have hlt' : x / d ≤ 255 := by omega
    have hx_le : x < 256 * d := by
      have := Nat.lt_mul_div_succ x hd
      have h1 : x / d + 1 ≤ 256 := by omega
      nlinarith
    have hd_lt : d < 256 := by nlinarith
    nlinarith
  set z := Nat.sqrt (Nat.sqrt (x / d))
  have hz_ge4 : 4 ≤ z := by
    have h1 : 16 ≤ Nat.sqrt (x / d) := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hz_pos : 1 ≤ z := by omega
  have hz4_le : z ^ 4 ≤ x / d := by
    have h1 : z ^ 2 ≤ Nat.sqrt (x / d) := by
      simpa [sq] using Nat.sqrt_le (Nat.sqrt (x / d))
    have h2 : (z ^ 2) ^ 2 ≤ Nat.sqrt (x / d) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : Nat.sqrt (x / d) ^ 2 ≤ x / d := by simpa [sq] using Nat.sqrt_le (x / d)
    have h4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    linarith
  have hz4d_le : z ^ 4 * d ≤ x := by
    have h1 : z ^ 4 * d ≤ (x / d) * d := Nat.mul_le_mul_right d hz4_le
    exact h1.trans (Nat.div_mul_le_self x d)
  -- Upper bound on x in terms of z: x ≤ z ^ 11
  have hx_le_z11 : x ≤ z ^ 11 := by
    have hs1 : x / d < (Nat.sqrt (x / d) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (x / d)
    have hs2 : Nat.sqrt (x / d) < (z + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt (x / d))
    have hs2' : Nat.sqrt (x / d) + 1 ≤ 2 * z ^ 2 := by
      nlinarith [hz_ge4]
    have hxd_lt : x / d < 4 * z ^ 4 := by
      have h1 : (Nat.sqrt (x / d) + 1) ^ 2 ≤ (2 * z ^ 2) ^ 2 := Nat.pow_le_pow_left hs2' 2
      have h2 : (2 * z ^ 2) ^ 2 = 4 * z ^ 4 := by ring
      omega
    have hx_lt : x < 8 * d * z ^ 4 := by
      have h1 : x < d * (x / d + 1) := Nat.lt_mul_div_succ x hd
      have h2 : x / d + 1 ≤ 4 * z ^ 4 := by omega
      nlinarith
    have hx2_lt : x ^ 2 < 64 * x * z ^ 8 := by
      have h1 : x ^ 2 < (8 * d * z ^ 4) ^ 2 := Nat.pow_lt_pow_left hx_lt (by omega)
      have h2 : (8 * d * z ^ 4) ^ 2 = 64 * d ^ 2 * z ^ 8 := by ring
      nlinarith [hd2]
    have hx_lt_64 : x < 64 * z ^ 8 := by nlinarith
    have h64 : 64 ≤ z ^ 3 := by
      calc 64 = 4 ^ 3 := by norm_num
        _ ≤ z ^ 3 := Nat.pow_le_pow_left hz_ge4 3
    calc x ≤ 64 * z ^ 8 := hx_lt_64.le
      _ ≤ z ^ 3 * z ^ 8 := Nat.mul_le_mul_right _ h64
      _ = z ^ 11 := by rw [← Nat.pow_add]
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlog_cmp : Real.log (x : ℝ) ≤ 11 * Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
      (by exact_mod_cast hx_le_z11 : (x : ℝ) ≤ ((z ^ 11 : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h1
    simpa using h1
  -- Split primes p ∈ [1, x] with p ≡ 1 [MOD d] into p ≤ z and p > z
  let S := (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m d)
  let A := (Finset.Icc 1 x).filter (fun n => n ≡ 1 [MOD d])
  let Pset := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])
  have hsplit_P : Pset ⊆ Finset.Icc 1 z ∪ A.filter (fun n => ∀ m ∈ S, m ∣ n → m = 1) := by
    intro p hp
    obtain ⟨hpIcc, hpPrime, hpMod⟩ := Finset.mem_filter.mp hp
    by_cases hpz : p ≤ z
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, hpz⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpIcc, hpMod⟩, fun m hmS hmp => ?_⟩
      rcases hpPrime.eq_one_or_self_of_dvd m hmp with rfl | rfl
      · rfl
      · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).2
        omega
  have hP_card : (Pset.card : ℝ) ≤
      (z : ℝ) + ((A.filter (fun n => ∀ m ∈ S, m ∣ n → m = 1)).card : ℝ) := by
    have h1 : Pset.card ≤ (Finset.Icc 1 z).card + (A.filter (fun n => ∀ m ∈ S, m ∣ n → m = 1)).card :=
      (Finset.card_le_card hsplit_P).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at h1
    have h2 : Pset.card ≤ z + (A.filter (fun n => ∀ m ∈ S, m ∣ n → m = 1)).card := by omega
    exact_mod_cast h2
  set G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  have hsieve := selberg_sieve_ap (x := x) hd hz_pos
  have hG_lb := selberg_G_lower_bound hd hz_pos
  have hphid_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmain_le : (x : ℝ) / ((d : ℝ) * G) ≤ 11 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
    have hden_ge : (Nat.totient d : ℝ) * Real.log (z : ℝ) ≤ (d : ℝ) * G := by
      have h1 := mul_le_mul_of_nonneg_left hG_lb hd_pos.le
      have hsimp : (d : ℝ) * ((Nat.totient d : ℝ) / (d : ℝ) * Real.log (z : ℝ)) =
          (Nat.totient d : ℝ) * Real.log (z : ℝ) := by field_simp
      linarith
    have h1 : (x : ℝ) / ((d : ℝ) * G) ≤ (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (z : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by positivity) hden_ge
    have h2 : (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (z : ℝ)) ≤
        11 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (x : ℝ) * ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
          (x : ℝ) * ((Nat.totient d : ℝ) * (11 * Real.log (z : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_cmp hphid_pos.le) (Nat.cast_nonneg x)
      linarith
    exact h1.trans h2
  -- Error bound: z + z^2 ≤ 16 * x / (φ(d) * log x)
  have herr_le : (z : ℝ) + (z : ℝ) ^ 2 ≤ 16 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
    have hz2d4 : ((z : ℝ) ^ 2 * (d : ℝ)) ^ 4 ≤ (x : ℝ) ^ 3 := by
      have hnat : (z ^ 2 * d) ^ 4 ≤ x ^ 3 := by
        calc (z ^ 2 * d) ^ 4 = (z ^ 4 * d) ^ 2 * d ^ 2 := by ring
          _ ≤ x ^ 2 * x := Nat.mul_le_mul (Nat.pow_le_pow_left hz4d_le 2) hd2
          _ = x ^ 3 := by ring
      exact_mod_cast hnat
    have hlog4 := log_pow_four_le (x : ℝ) (by exact_mod_cast (show 1 ≤ x by omega))
    have hprod4 : ((z : ℝ) ^ 2 * (d : ℝ) * Real.log (x : ℝ)) ^ 4 ≤ (8 * (x : ℝ)) ^ 4 := by
      calc ((z : ℝ) ^ 2 * (d : ℝ) * Real.log (x : ℝ)) ^ 4
          = ((z : ℝ) ^ 2 * (d : ℝ)) ^ 4 * (Real.log (x : ℝ)) ^ 4 := by ring
        _ ≤ (x : ℝ) ^ 3 * (4096 * (x : ℝ)) :=
            mul_le_mul hz2d4 hlog4 (pow_nonneg hlogx_pos.le 4) (by positivity)
        _ = (8 * (x : ℝ)) ^ 4 := by ring
    have hz2d_log : (z : ℝ) ^ 2 * (d : ℝ) * Real.log (x : ℝ) ≤ 8 * (x : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hprod4
    have hphid_le_d : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    have hz_le_z2 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
      have : z ≤ z ^ 2 := by nlinarith
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    have hstep1 : ((z : ℝ) + (z : ℝ) ^ 2) * ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
        (2 * (z : ℝ) ^ 2) * ((d : ℝ) * Real.log (x : ℝ)) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hphid_le_d hlogx_pos.le)
        (by positivity) (by positivity)
    linarith
  have htotal : (Pset.card : ℝ) ≤ 27 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
    have h1 : 11 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) +
        16 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) =
        27 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by ring
    linarith
  have h27_30 : 27 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
      30 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) x]) (by positivity)
  exact htotal.trans h27_30

end BrunTitchmarsh

lemma support_mem {I : Finset ℕ} (hprime : ∀ q ∈ I, q.Prime) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ I, q) : p ∈ I := by
  obtain ⟨q, hq, pq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp hdvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hprime q hq)).mp pq]

lemma products_injective {S T : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (hsame : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    exact support_mem ht (hs p hp) (hsame ▸ Finset.dvd_prod_of_mem (fun q => q) hp)
  · intro hp
    exact support_mem hs (ht p hp) (hsame.symm ▸ Finset.dvd_prod_of_mem (fun q => q) hp)


lemma exponent_zmod_units_le {Q : Finset ℕ} {W : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hWpos : 0 < W) (hW : ∀ q ∈ Q, q - 1 ∣ W) :
    Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ ≤ W := by
  set L := ∏ q ∈ Q, q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ q hq).pos
  have : NeZero L := ⟨hLpos.ne'⟩
  have hdvd : Monoid.exponent (ZMod L)ˣ ∣ W := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hcast : ((u.val.val : ℕ) : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val u.val
    rw [← hcast, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    by_cases hL1 : L = 1
    · have hmod1 : ∀ a b : ℕ, a ≡ b [MOD L] := fun a b => by
        rw [hL1]; exact Nat.modEq_one
      exact hmod1 _ _
    have hpow_ge : 1 ≤ u.val.val ^ W := by
      have hne : u.val.val ≠ 0 := by
        intro hz
        have h0 : (u : ZMod L) = 0 := by rw [← hcast, hz, Nat.cast_zero]
        have h1 : (1 : ZMod L) = 0 := by
          calc (1 : ZMod L) = (u : ZMod L) * (↑u⁻¹ : ZMod L) := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            _ = 0 := by rw [h0, zero_mul]
        have hL1' : L = 1 := by
          have := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
          exact Nat.eq_one_of_dvd_one this
        exact hL1 hL1'
      exact Nat.one_le_pow W u.val.val (Nat.pos_of_ne_zero hne)
    refine ((Nat.modEq_iff_dvd' hpow_ge).mpr ?_).symm
    apply Finset.prod_primes_dvd _ (fun q hq => (hQ q hq).prime)
    intro q hq
    have : Fact q.Prime := ⟨hQ q hq⟩
    have hqL : q ∣ L := Finset.dvd_prod_of_mem _ hq
    have hnz : (u.val.val : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hqdvd
      have hcop : Nat.Coprime u.val.val L := by
        have hu := ZMod.isUnit_iff_coprime u.val.val L
        rw [hcast] at hu
        exact hu.mp u.isUnit
      exact (hQ q hq).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqdvd hqL)
    obtain ⟨j, hj⟩ := hW q hq
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow_ge, Nat.cast_pow,
      hj, pow_mul, ZMod.pow_card_sub_one_eq_one hnz, one_pow, Nat.cast_one, sub_self]
  exact Nat.le_of_dvd hWpos hdvd

lemma davenport_threshold_zmod_le {L W : ℕ} (hLpos : 0 < L)
    (hexp : Monoid.exponent (ZMod L)ˣ ≤ W) :
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤
      (W : ℝ) * (1 + Real.log (L : ℝ)) := by
  have : NeZero L := ⟨hLpos.ne'⟩
  set e := Monoid.exponent (ZMod L)ˣ
  set N := Nat.card (ZMod L)ˣ
  have hN_eq : N = Nat.totient L := by
    simp only [N, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hNpos : 0 < N := by rw [hN_eq]; exact Nat.totient_pos.mpr hLpos
  have he_dvd : e ∣ N := by
    dsimp only [e, N]
    rw [Nat.card_eq_fintype_card]
    exact Group.exponent_dvd_card
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hNpos
  have hNL : N ≤ L := by rw [hN_eq]; exact Nat.totient_le L
  have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hepos
  have hdiv_pos : (0 : ℝ) < (N : ℝ) / (e : ℝ) :=
    div_pos (by exact_mod_cast hNpos) (by exact_mod_cast hepos)
  have hdiv_le : (N : ℝ) / (e : ℝ) ≤ (L : ℝ) := by
    calc (N : ℝ) / (e : ℝ) ≤ (N : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) zero_lt_one he1
      _ = (N : ℝ) := div_one _
      _ ≤ (L : ℝ) := by exact_mod_cast hNL
  have hlog_le : Real.log ((N : ℝ) / (e : ℝ)) ≤ Real.log (L : ℝ) :=
    Real.log_le_log hdiv_pos hdiv_le
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  calc (e : ℝ) * (1 + Real.log ((N : ℝ) / (e : ℝ)))
      ≤ (e : ℝ) * (1 + Real.log (L : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg e)
    _ ≤ (W : ℝ) * (1 + Real.log (L : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hexp) (by linarith)

lemma totient_mul_prime_ge {d q : ℕ} (hq : q.Prime) :
    (q - 1) * Nat.totient d ≤ Nat.totient (d * q) := by
  rw [mul_comm d q]
  by_cases h : q ∣ d
  · rw [Nat.totient_mul_of_prime_of_dvd hq h]
    exact Nat.mul_le_mul_right d.totient (Nat.sub_le q 1)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hq h]

lemma choose_lower_bound {N r : ℕ} (hr : r ≤ N) :
    N ^ r ≤ N.choose r * r ^ r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hprod : ∏ k ∈ Finset.range r, (N * (r - k)) ≤ ∏ k ∈ Finset.range r, (r * (N - k)) := by
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k hk => ?_)
    have hkr : k < r := Finset.mem_range.mp hk
    have hle : k * r ≤ k * N := Nat.mul_le_mul_left k hr
    have hkN : k ≤ N := hkr.le.trans hr
    zify [hkr.le, hkN]
    nlinarith
  have hlhs : ∏ k ∈ Finset.range r, (N * (r - k)) = N ^ r * r.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Nat.descFactorial_self r, Nat.descFactorial_eq_prod_range]
  have hrhs : ∏ k ∈ Finset.range r, (r * (N - k)) = r ^ r * N.descFactorial r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_prod_range]
  rw [hlhs, hrhs, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
  have hprod' : N ^ r * r.factorial ≤ (N.choose r * r ^ r) * r.factorial := by
    calc N ^ r * r.factorial ≤ r ^ r * (r.factorial * N.choose r) := hprod
      _ = (N.choose r * r ^ r) * r.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hprod' hfac_pos

lemma choose_upper_bound (N n : ℕ) : N.choose n ≤ N ^ n := by
  have h1 : n.factorial * N.choose n = N.descFactorial n :=
    (Nat.descFactorial_eq_factorial_mul_choose N n).symm
  have h2 : N.choose n ≤ n.factorial * N.choose n :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
  exact h2.trans (h1.le.trans (Nat.descFactorial_le_pow N n))


lemma exists_large_log (B : ℝ) : ∃ U : ℕ, ∀ u : ℕ, U ≤ u → B ≤ Real.log (u : ℝ) := by
  refine ⟨⌈Real.exp B⌉₊ + 1, fun u hu => ?_⟩
  have hle : Real.exp B ≤ (u : ℝ) := by
    have h1 : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp B⌉₊ : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show ⌈Real.exp B⌉₊ ≤ u by omega)
    exact h1.trans h2
  have hpos : 0 < Real.exp B := Real.exp_pos B
  have := Real.log_le_log hpos hle
  rwa [Real.log_exp] at this

lemma exists_poly_le_exp_u4 (C : ℝ) (d : ℕ) :
    ∃ U : ℕ, ∀ u : ℕ, U ≤ u → C * ((u : ℝ) ^ d) ≤ ((2 ^ (u ^ 4) : ℕ) : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨U, hU⟩ := exists_large_log (max 1 (max C 1 / Real.log 2 + (d : ℝ) / Real.log 2 + 1))
  refine ⟨max U 2, fun u hu => ?_⟩
  have huU : U ≤ u := (le_max_left U 2).trans hu
  have hu2 : 2 ≤ u := (le_max_right U 2).trans hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlu : max 1 (max C 1 / Real.log 2 + (d : ℝ) / Real.log 2 + 1) ≤ Real.log (u : ℝ) := hU u huU
  have h1 : Real.log (u : ℝ) ≤ (u : ℝ) := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hC1 : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlogC : Real.log (max C 1) ≤ max C 1 :=
    (Real.log_le_sub_one_of_pos hmax_pos).trans (by linarith)
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have hbound : Real.log (max C 1) + (d : ℝ) * Real.log (u : ℝ) ≤ ((u ^ 4 : ℕ) : ℝ) * Real.log 2 := by
    have hu_ge_bound : max C 1 / Real.log 2 + (d : ℝ) / Real.log 2 + 1 ≤ (u : ℝ) :=
      (le_max_right _ _).trans (hlu.trans h1)
    have hmul : max C 1 + (d : ℝ) ≤ (u : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hu_ge_bound hlog2.le
      have hdiv : (max C 1 / Real.log 2 + (d : ℝ) / Real.log 2 + 1) * Real.log 2 =
          max C 1 + (d : ℝ) + Real.log 2 := by field_simp
      rw [hdiv] at this
      linarith
    have hu2_le_u4 : (u : ℝ) * (u : ℝ) ≤ (u : ℝ) ^ 4 := by
      have : u * u ≤ u ^ 4 := by
        calc u * u = u ^ 2 := (sq u).symm
          _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hlu_nn : (0 : ℝ) ≤ Real.log (u : ℝ) := Real.log_nonneg hu_ge1
    have h1' : max C 1 + (d : ℝ) * Real.log (u : ℝ) ≤ (max C 1 + (d : ℝ)) * (u : ℝ) := by
      nlinarith
    have h2' : (max C 1 + (d : ℝ)) * (u : ℝ) ≤ ((u : ℝ) * Real.log 2) * (u : ℝ) :=
      mul_le_mul_of_nonneg_right hmul hu_pos.le
    have h3' : ((u : ℝ) * Real.log 2) * (u : ℝ) ≤ ((u ^ 4 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      nlinarith
    linarith
  have hexp_le := Real.exp_le_exp.mpr hbound
  have hlhs_eq : Real.exp (Real.log (max C 1) + (d : ℝ) * Real.log (u : ℝ)) =
      max C 1 * ((u : ℝ) ^ d) := by
    rw [Real.exp_add, Real.exp_log hmax_pos, ← Real.log_pow, Real.exp_log (pow_pos hu_pos d)]
  have hrhs_eq : Real.exp (((u ^ 4 : ℕ) : ℝ) * Real.log 2) = ((2 ^ (u ^ 4) : ℕ) : ℝ) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
    push_cast
    rfl
  rw [hlhs_eq, hrhs_eq] at hexp_le
  exact (mul_le_mul_of_nonneg_right hC1 (pow_nonneg hu_pos.le d)).trans hexp_le

lemma sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) :
    ∑ a ∈ s, (t.filter (fun b => P a b)).card =
    ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma davenport_bound_of_u {u W : ℕ} {Q' : Finset ℕ}
    (hu10 : 10 ≤ u) (hWpos : 0 < W) (hWle : W ≤ 4 ^ (u ^ 4))
    (hQ'_prime : ∀ q ∈ Q', q.Prime) (hQ'_dvdW : ∀ q ∈ Q', q - 1 ∣ W)
    (hQ'_hi : ∀ q ∈ Q', q ≤ u ^ 13)
    (hexp1 : 20 * ((u : ℝ) ^ 14) ≤ ((2 ^ (u ^ 4) : ℕ) : ℝ)) :
    (Monoid.exponent (ZMod (∏ q ∈ Q', q))ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod (∏ q ∈ Q', q))ˣ : ℝ) /
        (Monoid.exponent (ZMod (∏ q ∈ Q', q))ˣ : ℝ))) ≤
      ((2 ^ (3 * u ^ 4) : ℕ) : ℝ) := by
  set L : ℕ := ∏ q ∈ Q', q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ'_prime q hq).pos
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlu_le_u : Real.log (u : ℝ) ≤ (u : ℝ) :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hexp_le : Monoid.exponent (ZMod L)ˣ ≤ W := exponent_zmod_units_le hQ'_prime hWpos hQ'_dvdW
  have hdav1 := davenport_threshold_zmod_le hLpos hexp_le
  have hL_le : L ≤ (u ^ 13) ^ (u ^ 13) := by
    have hQ'_le_u13 : Q'.card ≤ u ^ 13 := by
      have hsub : Q' ⊆ Finset.Icc 1 (u ^ 13) := fun q hq =>
        Finset.mem_Icc.mpr ⟨(hQ'_prime q hq).pos, hQ'_hi q hq⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    calc L = ∏ q ∈ Q', q := rfl
      _ ≤ ∏ _q ∈ Q', u ^ 13 := Finset.prod_le_prod' hQ'_hi
      _ = (u ^ 13) ^ Q'.card := by simp
      _ ≤ (u ^ 13) ^ (u ^ 13) := Nat.pow_le_pow_right (Nat.one_le_pow 13 u (by omega)) hQ'_le_u13
  have hlogL : Real.log (L : ℝ) ≤ 13 * ((u : ℝ) ^ 13) * Real.log (u : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast hLpos)
      (by exact_mod_cast hL_le : (L : ℝ) ≤ (((u ^ 13) ^ (u ^ 13) : ℕ) : ℝ))
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h1logL : 1 + Real.log (L : ℝ) ≤ ((2 ^ (u ^ 4) : ℕ) : ℝ) := by
    have hu14_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ 14 := by
      have : 1 ≤ u ^ 14 := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    have : (u : ℝ) ^ 13 * (u : ℝ) = (u : ℝ) ^ 14 := by ring
    nlinarith [pow_nonneg hu_pos.le 13]
  have hW_le_2 : (W : ℝ) ≤ ((2 ^ (2 * u ^ 4) : ℕ) : ℝ) := by
    have h1 : W ≤ 2 ^ (2 * u ^ 4) := by
      calc W ≤ 4 ^ (u ^ 4) := hWle
        _ = (2 ^ 2) ^ (u ^ 4) := by norm_num
        _ = 2 ^ (2 * u ^ 4) := (Nat.pow_mul 2 2 _).symm
    exact_mod_cast h1
  have hprod_le : (W : ℝ) * (1 + Real.log (L : ℝ)) ≤ ((2 ^ (3 * u ^ 4) : ℕ) : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
    calc (W : ℝ) * (1 + Real.log (L : ℝ))
        ≤ ((2 ^ (2 * u ^ 4) : ℕ) : ℝ) * ((2 ^ (u ^ 4) : ℕ) : ℝ) :=
          mul_le_mul hW_le_2 h1logL (by linarith [Real.log_nonneg hL1]) (by positivity)
      _ = ((2 ^ (3 * u ^ 4) : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, ← Nat.pow_add]
          congr 2
          ring
  linarith

lemma target_ge_pow_u4 {u r Qcard : ℕ} {c2 c3 : ℝ}
    (hu10 : 10 ≤ u) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hr_pos : 0 < r) (hr_le_Q : r ≤ Qcard)
    (hQ_ge : c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ)) ≤ (Qcard : ℝ))
    (hr_le : (r : ℝ) ≤ ((83 * 20000 * Real.log 2) / 2600) * ((u : ℝ) ^ 4) / Real.log (u : ℝ))
    (hr_ge : (9999 / 10000 : ℝ) * (((83 * 20000 * Real.log 2) / 2600) * ((u : ℝ) ^ 4) / Real.log (u : ℝ)) ≤ (r : ℝ))
    (hlu_pos : 0 < Real.log (u : ℝ))
    (hlu2 : -1000 * Real.log (c2 ^ 2 / (4 * ((83 * 20000 * Real.log 2) / 2600))) + 1 ≤ Real.log (u : ℝ))
    (hexp2 : (80000 * Real.log 2 / c3 + 1) * ((u : ℝ) ^ 4) ≤ ((2 ^ (u ^ 4) : ℕ) : ℝ)) :
    ((2 ^ (5736 * u ^ 4) : ℕ) : ℝ) ≤
      (c3 / (4 * Real.log ((2 ^ (20000 * u ^ 4) : ℕ) : ℝ))) * (c2 ^ r) * (Qcard.choose r : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  set M : ℝ := (83 * 20000 * Real.log 2) / 2600
  have hMpos : 0 < M := by positivity
  set A : ℝ := c2 ^ 2 / (4 * M)
  have hApos : 0 < A := by positivity
  set x : ℕ := 2 ^ (20000 * u ^ 4)
  have hlogx : Real.log (x : ℝ) = 20000 * ((u : ℝ) ^ 4) * Real.log 2 := by
    dsimp only [x]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hlogx_pos : 0 < Real.log (x : ℝ) := by rw [hlogx]; positivity
  have hchoose_r : ((Qcard : ℝ) / (r : ℝ)) ^ r ≤ (Qcard.choose r : ℝ) := by
    have hch_r : ((Qcard : ℝ) ^ r) ≤ (Qcard.choose r : ℝ) * ((r : ℝ) ^ r) := by
      exact_mod_cast choose_lower_bound hr_le_Q
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    rw [div_pow, div_le_iff₀ (pow_pos hr_pos_r r)]
    exact hch_r
  have hbase_ge : A * ((u : ℝ) ^ 9) ≤ c2 * ((Qcard : ℝ) / (r : ℝ)) := by
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have h1 : (c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ))) /
        (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ)) ≤ (Qcard : ℝ) / (r : ℝ) := by
      calc (c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ))) /
            (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ))
          ≤ (Qcard : ℝ) / (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ)) :=
            div_le_div_of_nonneg_right hQ_ge (by positivity)
        _ ≤ (Qcard : ℝ) / (r : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr_pos_r hr_le
    have h2' := mul_le_mul_of_nonneg_left h1 hc2.le
    have hsimp : c2 * ((c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ))) /
        (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ))) = A * ((u : ℝ) ^ 9) := by
      dsimp only [A]
      field_simp
    rwa [hsimp] at h2'
  have hTarget_lb : (c3 / (4 * Real.log (x : ℝ))) * (A * ((u : ℝ) ^ 9)) ^ r ≤
      (c3 / (4 * Real.log (x : ℝ))) * (c2 ^ r) * (Qcard.choose r : ℝ) := by
    have hpow : (A * ((u : ℝ) ^ 9)) ^ r ≤ c2 ^ r * ((Qcard : ℝ) / (r : ℝ)) ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase_ge r
    have hmul : (c3 / (4 * Real.log (x : ℝ))) * (A * ((u : ℝ) ^ 9)) ^ r ≤
        (c3 / (4 * Real.log (x : ℝ))) * (c2 ^ r * (Qcard.choose r : ℝ)) :=
      mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hchoose_r (by positivity)))
        (by positivity)
    linarith
  have hlog_main : ((5736 * u ^ 4 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log ((c3 / (4 * Real.log (x : ℝ))) * (A * ((u : ℝ) ^ 9)) ^ r) := by
    have hpos1 : 0 < c3 / (4 * Real.log (x : ℝ)) := by positivity
    have hpos2 : 0 < (A * ((u : ℝ) ^ 9)) ^ r := by positivity
    rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow,
      Real.log_mul hApos.ne' (pow_pos hu_pos 9).ne', Real.log_pow]
    have hlog_A : (8999 / 1000 : ℝ) * Real.log (u : ℝ) ≤
        Real.log A + ((9 : ℕ) : ℝ) * Real.log (u : ℝ) := by
      push_cast
      linarith
    have hr_term : 5740 * ((u : ℝ) ^ 4) * Real.log 2 ≤
        (r : ℝ) * (Real.log A + ((9 : ℕ) : ℝ) * Real.log (u : ℝ)) := by
      have h1 : (r : ℝ) * ((8999 / 1000 : ℝ) * Real.log (u : ℝ)) ≤
          (r : ℝ) * (Real.log A + ((9 : ℕ) : ℝ) * Real.log (u : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_A (Nat.cast_nonneg r)
      have h2' : (9999 / 10000 : ℝ) * (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ)) *
          ((8999 / 1000 : ℝ) * Real.log (u : ℝ)) ≤
          (r : ℝ) * ((8999 / 1000 : ℝ) * Real.log (u : ℝ)) :=
        mul_le_mul_of_nonneg_right hr_ge (by positivity)
      have hsimp : (9999 / 10000 : ℝ) * (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ)) *
          ((8999 / 1000 : ℝ) * Real.log (u : ℝ)) =
          ((9999 / 10000 : ℝ) * (83 * 20000 / 2600) * (8999 / 1000)) *
            ((u : ℝ) ^ 4) * Real.log 2 := by
        dsimp only [M]
        field_simp
      rw [hsimp] at h2'
      have hcoef : (5740 : ℝ) ≤ (9999 / 10000 : ℝ) * (83 * 20000 / 2600) * (8999 / 1000) := by
        norm_num
      have h3' : 5740 * ((u : ℝ) ^ 4) * Real.log 2 ≤
          ((9999 / 10000 : ℝ) * (83 * 20000 / 2600) * (8999 / 1000)) *
            ((u : ℝ) ^ 4) * Real.log 2 := by
        nlinarith [pow_nonneg hu_pos.le 4]
      exact h3'.trans (h2'.trans h1)
    have hlog_pre : -(4 * ((u : ℝ) ^ 4) * Real.log 2) ≤ Real.log (c3 / (4 * Real.log (x : ℝ))) := by
      have hinv : 4 * Real.log (x : ℝ) / c3 ≤ ((2 ^ (u ^ 4) : ℕ) : ℝ) := by
        rw [hlogx]
        have hcoef : 4 * (20000 * (u : ℝ) ^ 4 * Real.log 2) / c3 =
            (80000 * Real.log 2 / c3) * (u : ℝ) ^ 4 := by ring
        rw [hcoef]
        nlinarith [pow_nonneg hu_pos.le 4]
      have hinv4 : 4 * Real.log (x : ℝ) / c3 ≤ ((2 ^ (4 * u ^ 4) : ℕ) : ℝ) := by
        have hpow : 2 ^ (u ^ 4) ≤ 2 ^ (4 * u ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
        exact hinv.trans (by exact_mod_cast hpow)
      have hlog_inv := Real.log_le_log (by positivity) hinv4
      rw [Real.log_div (by positivity) hc3.ne'] at hlog_inv
      rw [Real.log_div hc3.ne' (by positivity)]
      have hlog2p : Real.log ((2 ^ (4 * u ^ 4) : ℕ) : ℝ) = 4 * ((u : ℝ) ^ 4) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        push_cast
        ring
      rw [hlog2p] at hlog_inv
      linarith
    push_cast at hr_term ⊢
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_main
  have hlhs : Real.exp (((5736 * u ^ 4 : ℕ) : ℝ) * Real.log 2) =
      ((2 ^ (5736 * u ^ 4) : ℕ) : ℝ) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
    push_cast
    rfl
  rw [hlhs, Real.exp_log (by positivity)] at hexp
  exact hexp.trans hTarget_lb

lemma sieve_pigeonhole_reservoir {u r x : ℕ} {c2 c3 C4 : ℝ} {Q' D : Finset ℕ}
    (hc2 : 0 < c2) (hc3 : 0 < c3) (hC4 : 0 < C4)
    (hu_pos : 0 < u) (hx_ge2 : 2 ≤ x) (hD_ne : D.Nonempty)
    (hQ'_prime : ∀ q ∈ Q', q.Prime) (hQ'_hi_nat : ∀ q ∈ Q', q ≤ u ^ 13)
    (hD_props : ∀ d ∈ D,
      0 < d ∧ d ∣ (∏ q ∈ Q', q) ∧ u ^ 13 < d ∧ d ≤ u ^ (13 * r) ∧
      (c2 * ((u : ℝ) ^ 13)) ^ r < (d : ℝ) ∧ d ≤ x ∧
      c3 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ) ∧
      (∀ q ∈ Q',
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card : ℝ) ≤
          C4 * (x : ℝ) / ((Nat.totient (d * q) : ℝ) * Real.log (x : ℝ))))
    (hsieve_bound : C4 * (∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤ c3 / 2) :
    ∃ (k : ℕ) (P : Finset ℕ),
      Nat.Coprime k (∏ q ∈ Q', q) ∧
      (∀ p ∈ P, p.Prime ∧ p ≤ x ∧ ¬ p ∣ k * (∏ q ∈ Q', q) ∧
        k ∣ p - 1 ∧ p - 1 ∣ k * (∏ q ∈ Q', q)) ∧
      (c3 / (4 * Real.log (x : ℝ))) * (c2 ^ r) * (D.card : ℝ) ≤ (P.card : ℝ) := by
  set L : ℕ := ∏ q ∈ Q', q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ'_prime q hq).pos
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx_ge2)
  have hc2u13r_pos : 0 < (c2 * ((u : ℝ) ^ 13)) ^ r := by positivity
  set Kmax : ℕ := ⌈(x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r⌉₊
  have hKmax_le : (Kmax : ℝ) ≤ 2 * (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r := by
    obtain ⟨d0, hd0⟩ := hD_ne
    have hd0_props := hD_props d0 hd0
    have hratio_ge1 : 1 ≤ (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r := by
      rw [one_le_div hc2u13r_pos]
      exact hd0_props.2.2.2.2.1.le.trans (by exact_mod_cast hd0_props.2.2.2.2.2.1)
    have hceil : (Kmax : ℝ) < (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2x : 2 * ((x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r) =
        2 * (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r := by ring
    linarith
  let Kset : Finset ℕ := (Finset.Icc 1 Kmax).filter (fun k => Nat.Coprime k L)
  have hKset_card : (Kset.card : ℝ) ≤ 2 * (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r := by
    have h1 : Kset.card ≤ Kmax :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast h1 : (Kset.card : ℝ) ≤ (Kmax : ℝ)).trans hKmax_le
  have hgood_d : ∀ d ∈ D,
      c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ)) ≤
        ((Kset.filter (fun k => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) := by
    intro d hd
    obtain ⟨hd_pos, -, -, hd_le, hd_lo_real, -, hAd_lo, hBq_hi⟩ := hD_props d hd
    let Ad := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])
    let Agood := Ad.filter (fun p => Nat.Coprime ((p - 1) / d) L)
    let B (q : ℕ) := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])
    have hcover : Ad ⊆ Agood ∪ Q'.biUnion B := by
      intro p hp
      by_cases hcop : Nat.Coprime ((p - 1) / d) L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hcop⟩)
      · apply Finset.mem_union_right
        have hnot1 : Nat.gcd ((p - 1) / d) L ≠ 1 := hcop
        set g := Nat.gcd ((p - 1) / d) L
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hLpos
        have hg_gt1 : 1 < g := by omega
        set q := g.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
        have hq_dvd_L : q ∣ L := hq_dvd_g.trans (Nat.gcd_dvd_right _ _)
        have hq_in_Q' : q ∈ Q' := support_mem hQ'_prime hq_prime hq_dvd_L
        have hq_dvd_k : q ∣ (p - 1) / d := hq_dvd_g.trans (Nat.gcd_dvd_left _ _)
        obtain ⟨hpIcc, hpPrime, hpMod⟩ := Finset.mem_filter.mp hp
        have hd_dvd : d ∣ p - 1 := (Nat.modEq_iff_dvd' hpPrime.one_lt.le).mp hpMod.symm
        have hdq_dvd : d * q ∣ p - 1 := by
          obtain ⟨t, ht⟩ := hq_dvd_k
          refine ⟨t, ?_⟩
          have hmul := Nat.mul_div_cancel' hd_dvd
          rw [ht] at hmul
          linarith
        have hpMod' : p ≡ 1 [MOD d * q] := ((Nat.modEq_iff_dvd' hpPrime.one_lt.le).mpr hdq_dvd).symm
        exact Finset.mem_biUnion.mpr ⟨q, hq_in_Q', Finset.mem_filter.mpr ⟨hpIcc, hpPrime, hpMod'⟩⟩
    have hcard_union : Ad.card ≤ Agood.card + ∑ q ∈ Q', (B q).card := by
      calc Ad.card ≤ (Agood ∪ Q'.biUnion B).card := Finset.card_le_card hcover
        _ ≤ Agood.card + (Q'.biUnion B).card := Finset.card_union_le _ _
        _ ≤ Agood.card + ∑ q ∈ Q', (B q).card := Nat.add_le_add_left Finset.card_biUnion_le _
    have htot_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hB_sum_hi : (∑ q ∈ Q', ((B q).card : ℝ)) ≤
        (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
      have hBq : ∀ q ∈ Q', ((B q).card : ℝ) ≤
          C4 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) *
            ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
        intro q hq
        have hq_prime := hQ'_prime q hq
        have hbt_q := hBq_hi q hq
        have htot_ge : (((q - 1 : ℕ) : ℝ) * (Nat.totient d : ℝ)) ≤ (Nat.totient (d * q) : ℝ) := by
          exact_mod_cast totient_mul_prime_ge hq_prime
        have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
          have : 0 < q - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
          exact_mod_cast this
        have hden_le : (((q - 1 : ℕ) : ℝ) * (Nat.totient d : ℝ)) * Real.log (x : ℝ) ≤
            (Nat.totient (d * q) : ℝ) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_right htot_ge hlogx_pos.le
        have hdiv_le : C4 * (x : ℝ) / ((Nat.totient (d * q) : ℝ) * Real.log (x : ℝ)) ≤
            C4 * (x : ℝ) / ((((q - 1 : ℕ) : ℝ) * (Nat.totient d : ℝ)) * Real.log (x : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        have hEq : C4 * (x : ℝ) / ((((q - 1 : ℕ) : ℝ) * (Nat.totient d : ℝ)) * Real.log (x : ℝ)) =
            C4 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) *
              ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by field_simp
        exact hbt_q.trans (hdiv_le.trans_eq hEq)
      calc ∑ q ∈ Q', ((B q).card : ℝ)
          ≤ ∑ q ∈ Q', (C4 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) *
              ((1 : ℝ) / ((q - 1 : ℕ) : ℝ))) := Finset.sum_le_sum hBq
        _ = (C4 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ))) *
              (∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ = (C4 * (∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) *
              ((x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ))) := by ring
        _ ≤ (c3 / 2) * ((x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_right hsieve_bound (by positivity)
        _ = (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by ring
    have hAgood_lo : c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ)) ≤
        (Agood.card : ℝ) := by
      have hcast : (Ad.card : ℝ) ≤ (Agood.card : ℝ) + ∑ q ∈ Q', ((B q).card : ℝ) := by
        exact_mod_cast hcard_union
      have htot_le_u : (Nat.totient d : ℝ) ≤ (u : ℝ) ^ (13 * r) := by
        have h1 : d.totient ≤ u ^ (13 * r) := (Nat.totient_le d).trans hd_le
        exact_mod_cast h1
      have hdiv1 : c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ)) ≤
          (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by
        have hEq : (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) =
            c3 * (x : ℝ) / (2 * (Nat.totient d : ℝ) * Real.log (x : ℝ)) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have hAgood_mid : (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
          (Agood.card : ℝ) := by
        have hdiff : c3 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) -
            (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) =
            (c3 / 2) * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) := by ring
        linarith
      exact hdiv1.trans hAgood_mid
    let f : ℕ → ℕ := fun p => (p - 1) / d
    have hf_maps : Agood.image f ⊆ Kset.filter (fun k => (d * k + 1).Prime ∧ d * k + 1 ≤ x) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hpAd, hcop⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpIcc, hpPrime, hpMod⟩ := Finset.mem_filter.mp hpAd
      obtain ⟨_, hpx⟩ := Finset.mem_Icc.mp hpIcc
      have hd_dvd : d ∣ p - 1 := (Nat.modEq_iff_dvd' hpPrime.one_lt.le).mp hpMod.symm
      have hdk : d * ((p - 1) / d) + 1 = p := by
        rw [Nat.mul_div_cancel' hd_dvd]
        have := hpPrime.one_lt
        omega
      have hk_pos : 1 ≤ (p - 1) / d := by
        have hp2 := hpPrime.two_le
        have hmul_pos : 0 < d * ((p - 1) / d) := by omega
        exact Nat.pos_of_mul_pos_left hmul_pos
      have hk_le : (p - 1) / d ≤ Kmax := by
        have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have h1 : (((p - 1) / d : ℕ) : ℝ) ≤ (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r := by
          have hmul : (d : ℝ) * (((p - 1) / d : ℕ) : ℝ) ≤ (x : ℝ) := by
            have : d * ((p - 1) / d) ≤ x := by omega
            exact_mod_cast this
          calc (((p - 1) / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) :=
                (le_div_iff₀ hd_pos_r).mpr (by linarith)
            _ ≤ (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg x) hc2u13r_pos hd_lo_real.le
        have h2 : (((p - 1) / d : ℕ) : ℝ) ≤ (Kmax : ℝ) := h1.trans (Nat.le_ceil _)
        exact Nat.cast_le.mp h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hcop⟩,
        hdk.symm ▸ hpPrime, hdk.symm ▸ hpx⟩
    have hf_inj : Set.InjOn f (↑Agood : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : d ∣ p₁ - 1 := by
        obtain ⟨hpAd, _⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, hpP, hpM⟩ := Finset.mem_filter.mp hpAd
        exact (Nat.modEq_iff_dvd' hpP.one_lt.le).mp hpM.symm
      have h2 : d ∣ p₂ - 1 := by
        obtain ⟨hpAd, _⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨_, hpP, hpM⟩ := Finset.mem_filter.mp hpAd
        exact (Nat.modEq_iff_dvd' hpP.one_lt.le).mp hpM.symm
      have hp1_1 : 1 ≤ p₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1.one_lt.le
      have hp2_1 : 1 ≤ p₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1.one_lt.le
      have e1 : p₁ - 1 = d * f p₁ := (Nat.mul_div_cancel' h1).symm
      have e2 : p₂ - 1 = d * f p₂ := (Nat.mul_div_cancel' h2).symm
      have e3 : p₁ - 1 = p₂ - 1 := by rw [e1, e2, heq]
      omega
    have hcard_le : Agood.card ≤ (Kset.filter (fun k => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card := by
      rw [← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_le_card hf_maps
    exact hAgood_lo.trans (by exact_mod_cast hcard_le)
  have hsum_ge : (D.card : ℝ) * (c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ))) ≤
      ∑ k ∈ Kset, ((D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) := by
    have hcomm : ∑ d ∈ D, ((Kset.filter (fun k => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) =
        ∑ k ∈ Kset, ((D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      congr 1
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [← hcomm]
    calc (D.card : ℝ) * (c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ)))
        = ∑ _d ∈ D, (c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ D, ((Kset.filter (fun k => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) :=
          Finset.sum_le_sum hgood_d
  set Target : ℝ := (c3 / (4 * Real.log (x : ℝ))) * (c2 ^ r) * (D.card : ℝ)
  have hTarget_pos : 0 < Target := by
    have hD_pos_r : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hD_ne
    positivity
  have hKset_mul : (Kset.card : ℝ) * Target ≤
      ∑ k ∈ Kset, ((D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) := by
    have hstep : (2 * (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r) * Target =
        (D.card : ℝ) * (c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ))) := by
      dsimp only [Target]
      rw [mul_pow, ← pow_mul]
      field_simp
      norm_num
    calc (Kset.card : ℝ) * Target
        ≤ (2 * (x : ℝ) / (c2 * ((u : ℝ) ^ 13)) ^ r) * Target :=
          mul_le_mul_of_nonneg_right hKset_card hTarget_pos.le
      _ = (D.card : ℝ) * (c3 * (x : ℝ) / (2 * ((u : ℝ) ^ (13 * r)) * Real.log (x : ℝ))) := hstep
      _ ≤ ∑ k ∈ Kset, ((D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) := hsum_ge
  have hKset_ne : Kset.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, Nat.coprime_one_left L⟩⟩
    have hKmax_pos : 0 < Kmax := Nat.ceil_pos.mpr (by positivity)
    omega
  have hex_k : ∃ k ∈ Kset, Target ≤ ((D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ k ∈ Kset, ((D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card : ℝ) <
        ∑ _k ∈ Kset, Target := Finset.sum_lt_sum_of_nonempty hKset_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨k, hkK, hk_ge⟩ := hex_k
  obtain ⟨hkIcc, hkL⟩ := Finset.mem_filter.mp hkK
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hkIcc).1
  let P : Finset ℕ := (D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).image (fun d => d * k + 1)
  have hP_card_eq : P.card = (D.filter (fun d => (d * k + 1).Prime ∧ d * k + 1 ≤ x)).card := by
    apply Finset.card_image_of_injOn
    intro d₁ _ d₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hk_pos (Nat.succ.inj heq)
  refine ⟨k, P, hkL, ?_, by rwa [hP_card_eq]⟩
  intro p hp
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hdD, hprime, hle_x⟩ := Finset.mem_filter.mp hd
  obtain ⟨-, hd_dvdL, hd_gt_u13, -, -, -, -, -⟩ := hD_props d hdD
  refine ⟨hprime, hle_x, ?_, ⟨d, by rw [Nat.add_sub_cancel, mul_comm]⟩, ?_⟩
  · intro hdvd
    rcases hprime.dvd_mul.mp hdvd with hpk | hpL
    · have h1 : d * k + 1 ∣ 1 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpk d)).mp (dvd_refl _)
      exact absurd (Nat.le_of_dvd Nat.one_pos h1) (not_le.mpr hprime.one_lt)
    · have hmem : d * k + 1 ∈ Q' := support_mem hQ'_prime hprime hpL
      have hle : d * k + 1 ≤ u ^ 13 := hQ'_hi_nat _ hmem
      have hge : d ≤ d * k := Nat.le_mul_of_pos_right d hk_pos
      omega
  · rcases hd_dvdL with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [Nat.add_sub_cancel, ht]
    ring

lemma divisor_props_of_subset {u r : ℕ} {c2 : ℝ} {Q' S : Finset ℕ} {E : ℕ → Finset ℕ}
    (hu10 : 10 ≤ u) (hc2 : 0 < c2) (hc2u_ge2 : (2 : ℝ) ≤ c2 * (u : ℝ))
    (hr_ge2 : 2 ≤ r) (hlu_pos : 0 < Real.log (u : ℝ))
    (hr_le : (r : ℝ) ≤ ((83 * 20000 * Real.log 2) / 2600) * ((u : ℝ) ^ 4) / Real.log (u : ℝ))
    (hQ'_prime : ∀ q ∈ Q', q.Prime) (hQ'_lo : ∀ q ∈ Q', c2 * ((u : ℝ) ^ 13) < (q : ℝ))
    (hQ'_hi : ∀ q ∈ Q', q ≤ u ^ 13)
    (hQ'_disj : ∀ q ∈ Q', q ∉ (E (2 ^ (20000 * u ^ 4))).image Nat.minFac)
    (hE : ∀ b ∈ E (2 ^ (20000 * u ^ 4)), 1 < b)
    (hSQ' : S ⊆ Q') (hScard : S.card = r) :
    let x := 2 ^ (20000 * u ^ 4)
    let d := ∏ q ∈ S, q
    0 < d ∧ d ∣ (∏ q ∈ Q', q) ∧ u ^ 13 < d ∧ d ≤ u ^ (13 * r) ∧
      (c2 * ((u : ℝ) ^ 13)) ^ r < (d : ℝ) ∧ d ^ 200 ≤ x ^ 83 ∧ d ≤ x ∧
      (∀ b ∈ E x, ¬ b ∣ d) ∧ (∀ q ∈ Q', (d * q) ^ 2 ≤ x) := by
  intro x d
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlu_le_u : Real.log (u : ℝ) ≤ (u : ℝ) :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hu_le_u4 : u ≤ u ^ 4 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlogx : Real.log (x : ℝ) = 20000 * ((u : ℝ) ^ 4) * Real.log 2 := by
    dsimp only [x]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hd_pos : 0 < d := Finset.prod_pos fun q hq => (hQ'_prime q (hSQ' hq)).pos
  have hd_dvdL : d ∣ ∏ q ∈ Q', q := Finset.prod_dvd_prod_of_subset S Q' _ hSQ'
  have hd_le : d ≤ u ^ (13 * r) := by
    calc d ≤ ∏ _q ∈ S, u ^ 13 := Finset.prod_le_prod' fun q hq => hQ'_hi q (hSQ' hq)
      _ = (u ^ 13) ^ S.card := Finset.prod_const _
      _ = u ^ (13 * r) := by rw [hScard, ← Nat.pow_mul]
  have hd_lo_real : (c2 * ((u : ℝ) ^ 13)) ^ r < (d : ℝ) := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [d]
    rw [Nat.cast_prod]
    calc (c2 * ((u : ℝ) ^ 13)) ^ r
        = ∏ _q ∈ S, (c2 * ((u : ℝ) ^ 13)) := by rw [Finset.prod_const, hScard]
      _ < ∏ q ∈ S, (q : ℝ) :=
          Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity)
            (fun q hq => hQ'_lo q (hSQ' hq)) hSne
  have hd_gt_u13 : u ^ 13 < d := by
    have hbase : ((u : ℝ) ^ 12) ≤ c2 * ((u : ℝ) ^ 13) := by
      have : (u : ℝ) ^ 13 = (u : ℝ) * (u : ℝ) ^ 12 := by ring
      nlinarith [pow_nonneg hu_pos.le 12]
    have hpow : ((u : ℝ) ^ 13) < (c2 * ((u : ℝ) ^ 13)) ^ r := by
      have h1 : (u : ℝ) ^ 13 < ((u : ℝ) ^ 12) ^ 2 := by
        have : u ^ 13 < u ^ 24 := Nat.pow_lt_pow_right (by omega) (by omega)
        have h24 : ((u : ℝ) ^ 12) ^ 2 = (u : ℝ) ^ 24 := by ring
        rw [h24]
        exact_mod_cast this
      have h2' : ((u : ℝ) ^ 12) ^ 2 ≤ (c2 * ((u : ℝ) ^ 13)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
      have h3' : (c2 * ((u : ℝ) ^ 13)) ^ 2 ≤ (c2 * ((u : ℝ) ^ 13)) ^ r := by
        have hge1 : (1 : ℝ) ≤ c2 * ((u : ℝ) ^ 13) := by
          have : (1 : ℝ) ≤ (u : ℝ) ^ 12 := by exact_mod_cast (Nat.one_le_pow 12 u (by omega))
          linarith
        exact pow_le_pow_right₀ hge1 hr_ge2
      linarith
    exact_mod_cast (hpow.trans hd_lo_real)
  have hrM : (r : ℝ) * Real.log (u : ℝ) ≤ ((83 * 20000 * Real.log 2) / 2600) * ((u : ℝ) ^ 4) :=
    (le_div_iff₀ hlu_pos).mp hr_le
  have hd_200 : d ^ 200 ≤ x ^ 83 := by
    have hlog_le : Real.log (((u ^ (13 * r)) ^ 200 : ℕ) : ℝ) ≤ Real.log ((x ^ 83 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Real.log_pow, hlogx]
      have : ((200 : ℕ) : ℝ) * (((13 * r : ℕ) : ℝ) * Real.log (u : ℝ)) =
          2600 * ((r : ℝ) * Real.log (u : ℝ)) := by push_cast; ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_left hrM (by norm_num : (0 : ℝ) ≤ 2600)
      have hsimp : 2600 * (83 * 20000 * Real.log 2 / 2600 * (u : ℝ) ^ 4) =
          ((83 : ℕ) : ℝ) * (20000 * (u : ℝ) ^ 4 * Real.log 2) := by push_cast; ring
      exact hmul.trans_eq hsimp
    have hnat : (u ^ (13 * r)) ^ 200 ≤ x ^ 83 := by
      have := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
      exact_mod_cast this
    exact (Nat.pow_le_pow_left hd_le 200).trans hnat
  have hd_le_x : d ≤ x := by
    have h1 : d ^ 200 ≤ x ^ 200 :=
      hd_200.trans (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))
    exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le x) h1
  have hd_noE : ∀ b ∈ E x, ¬ b ∣ d := by
    intro b hb hbdvd
    have hb1 : 1 < b := hE b hb
    have hmf_prime : b.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : b.minFac ∣ d := (Nat.minFac_dvd b).trans hbdvd
    have hmf_inQ' : b.minFac ∈ Q' :=
      hSQ' (support_mem (fun q hq => hQ'_prime q (hSQ' hq)) hmf_prime hmf_dvd)
    exact hQ'_disj b.minFac hmf_inQ' (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  have hdq_sq : ∀ q ∈ Q', (d * q) ^ 2 ≤ x := by
    intro q hq
    have hle_prod : d * q ≤ u ^ (13 * r + 13) := by
      calc d * q ≤ u ^ (13 * r) * u ^ 13 := Nat.mul_le_mul hd_le (hQ'_hi q hq)
        _ = u ^ (13 * r + 13) := (Nat.pow_add u _ _).symm
    have hlog_le : Real.log (((u ^ (13 * r + 13)) ^ 2 : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, hlogx]
      have h1 : 26 * ((r : ℝ) * Real.log (u : ℝ)) ≤ 16600 * ((u : ℝ) ^ 4) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hrM (by norm_num : (0 : ℝ) ≤ 26)
        linarith
      have h2' : 26 * Real.log (u : ℝ) ≤ 3400 * ((u : ℝ) ^ 4) * Real.log 2 := by
        have hu_le_u4_r : (u : ℝ) ≤ (u : ℝ) ^ 4 := by exact_mod_cast hu_le_u4
        nlinarith
      have hLHS : ((2 : ℕ) : ℝ) * (((13 * r + 13 : ℕ) : ℝ) * Real.log (u : ℝ)) =
          26 * ((r : ℝ) * Real.log (u : ℝ)) + 26 * Real.log (u : ℝ) := by push_cast; ring
      linarith
    have hnat : (u ^ (13 * r + 13)) ^ 2 ≤ x := by
      have := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
      exact_mod_cast this
    exact (Nat.pow_le_pow_left hle_prod 2).trans hnat
  exact ⟨hd_pos, hd_dvdL, hd_gt_u13, hd_le, hd_lo_real, hd_200, hd_le_x, hd_noE, hdq_sq⟩

lemma sieve_sum_bound {u : ℕ} {c2 c3 C4 : ℝ} {Q' : Finset ℕ}
    (hu10 : 10 ≤ u) (hc2 : 0 < c2) (hc3 : 0 < c3) (hC4 : 0 < C4)
    (hc2u_ge2 : (2 : ℝ) ≤ c2 * (u : ℝ)) (hlu_pos : 0 < Real.log (u : ℝ))
    (hlu_big : 4 * C4 * C4 / (13 * c2 * c3) + 1 ≤ Real.log (u : ℝ))
    (hQ'_prime : ∀ q ∈ Q', q.Prime) (hQ'_lo : ∀ q ∈ Q', c2 * ((u : ℝ) ^ 13) < (q : ℝ))
    (hQ'_card_le : (Q'.card : ℝ) ≤ C4 * ((u : ℝ) ^ 13) / (13 * Real.log (u : ℝ))) :
    C4 * (∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤ c3 / 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hu13_ge_u : u ≤ u ^ 13 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum_recip : ∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤
      2 * C4 / (13 * c2 * Real.log (u : ℝ)) := by
    have hterm : ∀ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 2 / (c2 * ((u : ℝ) ^ 13)) := by
      intro q hq
      have hq_lo := hQ'_lo q hq
      have hq1 : 1 ≤ q := (hQ'_prime q hq).one_lt.le
      have hc2u13_ge2 : (2 : ℝ) ≤ c2 * ((u : ℝ) ^ 13) := by
        have : (u : ℝ) ≤ (u : ℝ) ^ 13 := by exact_mod_cast hu13_ge_u
        nlinarith
      have hqm1 : c2 * ((u : ℝ) ^ 13) / 2 ≤ ((q - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hq1, Nat.cast_one]
        linarith
      calc (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1 / (c2 * ((u : ℝ) ^ 13) / 2) :=
            one_div_le_one_div_of_le (by positivity) hqm1
        _ = 2 / (c2 * ((u : ℝ) ^ 13)) := by field_simp
    calc ∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ)
        ≤ ∑ _q ∈ Q', 2 / (c2 * ((u : ℝ) ^ 13)) := Finset.sum_le_sum hterm
      _ = (Q'.card : ℝ) * (2 / (c2 * ((u : ℝ) ^ 13))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C4 * ((u : ℝ) ^ 13) / (13 * Real.log (u : ℝ))) * (2 / (c2 * ((u : ℝ) ^ 13))) :=
          mul_le_mul_of_nonneg_right hQ'_card_le (by positivity)
      _ = 2 * C4 / (13 * c2 * Real.log (u : ℝ)) := by field_simp
  have hmul : C4 * (2 * C4 / (13 * c2 * Real.log (u : ℝ))) ≤ c3 / 2 := by
    have hden : 0 < 13 * c2 * Real.log (u : ℝ) := by positivity
    have h1 : 4 * C4 * C4 / (13 * c2 * c3) ≤ Real.log (u : ℝ) := by linarith
    have h2' := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 13 * c2 * c3 by positivity)
    have hsimp : (13 * c2 * c3) * (4 * C4 * C4 / (13 * c2 * c3)) = 4 * C4 * C4 := by field_simp
    rw [hsimp] at h2'
    rw [mul_div_assoc', div_le_iff₀ hden]
    linarith
  exact (mul_le_mul_of_nonneg_left hsum_recip hC4.le).trans hmul

lemma exists_reservoir_of_u (h2 : H1) (h3 : H2) :
    ∃ U₁ : ℕ, 6 ≤ U₁ ∧ ∀ u : ℕ, U₁ ≤ u →
      ∃ (k L : ℕ) (P : Finset ℕ),
        0 < L ∧ Nat.Coprime k L ∧
        (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ (20000 * u ^ 4) ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ p - 1 ∣ k * L) ∧
        (Monoid.exponent (ZMod L)ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤
          ((2 ^ (3 * u ^ 4) : ℕ) : ℝ) ∧
        2 ^ (5736 * u ^ 4) ≤ P.card := by
  obtain ⟨c2, U₀, hc2, hQ_ex⟩ := h2
  obtain ⟨c3, X₀3, K, E, hc3, hE, hAP_lo⟩ := h3
  obtain ⟨C4, X₀4, hC4, hBT⟩ := BrunTitchmarsh.brun_titchmarsh
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := (83 * 20000 * Real.log 2) / 2600
  have hMpos : 0 < M := by positivity
  set A : ℝ := c2 ^ 2 / (4 * M)
  obtain ⟨U_log1, hU_log1⟩ := exists_large_log (max 10 (4 * C4 * C4 / (13 * c2 * c3) + 1))
  obtain ⟨U_log2, hU_log2⟩ := exists_large_log (max 10 (-1000 * Real.log A + 1))
  obtain ⟨U_exp1, hU_exp1⟩ := exists_poly_le_exp_u4 20 14
  obtain ⟨U_exp2, hU_exp2⟩ := exists_poly_le_exp_u4 (80000 * Real.log 2 / c3 + 1) 4
  let U_K : ℕ := ⌈4 * (K : ℝ) / c2⌉₊ + 10
  let U_c2 : ℕ := ⌈2 / c2⌉₊ + 10
  let U_M1 : ℕ := ⌈10000 / M⌉₊ + 10
  let U_M2 : ℕ := ⌈4 * M / c2⌉₊ + 10
  let U_a : ℕ := max (max U₀ 10) (max X₀3 X₀4)
  let U_b : ℕ := max (max U_log1 U_log2) (max U_exp1 U_exp2)
  let U_c : ℕ := max (max U_K U_c2) (max U_M1 U_M2)
  let U₁ : ℕ := max (max U_a U_b) U_c
  refine ⟨U₁, ?_, fun u hu => ?_⟩
  · have h1 : 10 ≤ U_a := le_trans (le_max_right U₀ 10) (le_max_left _ _)
    have h2' : U_a ≤ U₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hu_a : U_a ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu_b : U_b ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu_c : U_c ≤ u := le_trans (le_max_right _ _) hu
  have huU0 : U₀ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_a
  have hu10 : 10 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_a
  have huX3 : X₀3 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_a
  have huX4 : X₀4 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu_a
  have hu_log1 : U_log1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_b
  have hu_log2 : U_log2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_b
  have hu_exp1 : U_exp1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_b
  have hu_exp2 : U_exp2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu_b
  have hu_K : U_K ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_c
  have hu_c2 : U_c2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_c
  have hu_M1 : U_M1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_c
  have hu_M2 : U_M2 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu_c
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlu_ge10 : 10 ≤ Real.log (u : ℝ) := (le_max_left _ _).trans (hU_log1 u hu_log1)
  have hlu_pos : 0 < Real.log (u : ℝ) := by linarith
  have hlu_le_u : Real.log (u : ℝ) ≤ (u : ℝ) :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hc2u_ge2 : (2 : ℝ) ≤ c2 * (u : ℝ) := by
    have h1 : 2 / c2 ≤ (⌈2 / c2⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : (⌈2 / c2⌉₊ : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show ⌈2 / c2⌉₊ ≤ u by omega)
    have h3' := mul_le_mul_of_nonneg_left (h1.trans h2') hc2.le
    have hsimp : c2 * (2 / c2) = 2 := by field_simp
    linarith
  obtain ⟨W, Q, hWpos, hWle, hQprop, hQcard⟩ := hQ_ex u huU0
  set x : ℕ := 2 ^ (20000 * u ^ 4)
  have hu_le_u4 : u ≤ u ^ 4 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hx_ge_u : u ≤ x := by
    calc u ≤ 2 ^ u := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (20000 * u ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hx3 : X₀3 ≤ x := huX3.trans hx_ge_u
  have hx4 : X₀4 ≤ x := huX4.trans hx_ge_u
  have hu13_ge_u : u ≤ u ^ 13 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
  have hu13_ge_X4 : X₀4 ≤ u ^ 13 := huX4.trans hu13_ge_u
  let Bbad : Finset ℕ := (E x).image Nat.minFac
  let Q' : Finset ℕ := Q \ Bbad
  have hQ'_sub : Q' ⊆ Q := Finset.sdiff_subset
  have hQ'_prime : ∀ q ∈ Q', q.Prime := fun q hq => (hQprop q (hQ'_sub hq)).1
  have hQ'_dvdW : ∀ q ∈ Q', q - 1 ∣ W := fun q hq => (hQprop q (hQ'_sub hq)).2.1
  have hQ'_lo : ∀ q ∈ Q', c2 * ((u : ℝ) ^ 13) < (q : ℝ) := fun q hq => (hQprop q (hQ'_sub hq)).2.2.1
  have hQ'_hi_nat : ∀ q ∈ Q', q ≤ u ^ 13 := fun q hq => by exact_mod_cast (hQprop q (hQ'_sub hq)).2.2.2
  have hQ'_disj : ∀ q ∈ Q', q ∉ Bbad := fun q hq => (Finset.mem_sdiff.mp hq).2
  have hlog_u2 : Real.log ((u + 2 : ℕ) : ℝ) ≤ 2 * Real.log (u : ℝ) := by
    have hle : ((u + 2 : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by
      have : u + 2 ≤ u ^ 2 := by nlinarith
      exact_mod_cast this
    have := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow] at this
  have hlog_u2_pos : 0 < Real.log ((u + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < u + 2 by omega))
  have hQcard_lu : c2 * ((u : ℝ) ^ 13) / (2 * Real.log (u : ℝ)) ≤ (Q.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) hlog_u2_pos hlog_u2).trans hQcard
  have hK_le : (K : ℝ) ≤ c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ)) := by
    have hKu : 4 * (K : ℝ) / c2 ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 * (K : ℝ) / c2⌉₊ ≤ u by omega))
    have h4K : 4 * (K : ℝ) ≤ c2 * (u : ℝ) := by
      have := mul_le_mul_of_nonneg_left hKu hc2.le
      have hsimp : c2 * (4 * (K : ℝ) / c2) = 4 * (K : ℝ) := by field_simp
      linarith
    have hu2_le_u13 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 13 := by
      exact_mod_cast (Nat.pow_le_pow_right (show 1 ≤ u by omega) (show 2 ≤ 13 by omega))
    rw [le_div_iff₀ (by positivity)]
    calc (K : ℝ) * (4 * Real.log (u : ℝ)) = (4 * (K : ℝ)) * Real.log (u : ℝ) := by ring
      _ ≤ (c2 * (u : ℝ)) * (u : ℝ) := mul_le_mul h4K hlu_le_u hlu_pos.le (by positivity)
      _ = c2 * (u : ℝ) ^ 2 := by ring
      _ ≤ c2 * (u : ℝ) ^ 13 := mul_le_mul_of_nonneg_left hu2_le_u13 hc2.le
  have hBbad_card : Bbad.card ≤ K := Finset.card_image_le.trans (hE x).1
  have hQ'_card_ge : c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ)) ≤ (Q'.card : ℝ) := by
    have hsub_le : Q.card - Bbad.card ≤ Q'.card := by
      simpa only [Q'] using Finset.le_card_sdiff Bbad Q
    have hBK : (Bbad.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hBbad_card
    have hhalf : c2 * ((u : ℝ) ^ 13) / (2 * Real.log (u : ℝ)) =
        2 * (c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ))) := by ring
    have hQ_ge_B_nat : Bbad.card ≤ Q.card := by
      exact_mod_cast (by linarith : (Bbad.card : ℝ) ≤ (Q.card : ℝ))
    have hcast : (Q.card : ℝ) - (Bbad.card : ℝ) ≤ (Q'.card : ℝ) := by
      rw [← Nat.cast_sub hQ_ge_B_nat]
      exact_mod_cast hsub_le
    linarith
  have hQ'_card_le : (Q'.card : ℝ) ≤ C4 * ((u : ℝ) ^ 13) / (13 * Real.log (u : ℝ)) := by
    have hsub : Q' ⊆ (Finset.Icc 1 (u ^ 13)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 1]) := by
      intro q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hQ'_prime q hq).pos, hQ'_hi_nat q hq⟩,
        hQ'_prime q hq, Nat.modEq_one⟩
    have hle1 : (Q'.card : ℝ) ≤
        (((Finset.Icc 1 (u ^ 13)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 1])).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbt1 := hBT (u ^ 13) 1 hu13_ge_X4 le_rfl (by omega)
    have hlog13 : Real.log ((u ^ 13 : ℕ) : ℝ) = 13 * Real.log (u : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; ring
    simp only [Nat.totient_one, Nat.cast_one, one_mul, hlog13] at hbt1
    exact hle1.trans (by simpa [Nat.cast_pow] using hbt1)
  have hsieve_bound : C4 * (∑ q ∈ Q', (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤ c3 / 2 :=
    sieve_sum_bound hu10 hc2 hc3 hC4 hc2u_ge2 hlu_pos ((le_max_right _ _).trans (hU_log1 u hu_log1))
      hQ'_prime hQ'_lo hQ'_card_le
  set r : ℕ := ⌊M * ((u : ℝ) ^ 4) / Real.log (u : ℝ)⌋₊
  have hr_le_real : (r : ℝ) ≤ M * ((u : ℝ) ^ 4) / Real.log (u : ℝ) := Nat.floor_le (by positivity)
  have hr_ge_sub : M * ((u : ℝ) ^ 4) / Real.log (u : ℝ) - 1 < (r : ℝ) := by
    have := Nat.lt_floor_add_one (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ))
    linarith
  have hMu_big : 10000 ≤ M * ((u : ℝ) ^ 4) / Real.log (u : ℝ) := by
    have h1 : 10000 / M ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈10000 / M⌉₊ ≤ u by omega))
    have h2' : 10000 ≤ M * (u : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hMpos.le
      have hsimp : M * (10000 / M) = 10000 := by field_simp
      linarith
    have hu_sq_le : (u : ℝ) * (u : ℝ) ≤ (u : ℝ) ^ 4 := by
      have : u * u ≤ u ^ 4 := by
        calc u * u = u ^ 2 := (sq u).symm
          _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    rw [le_div_iff₀ hlu_pos]
    calc 10000 * Real.log (u : ℝ) ≤ (M * (u : ℝ)) * (u : ℝ) :=
          mul_le_mul h2' hlu_le_u hlu_pos.le (by positivity)
      _ = M * ((u : ℝ) * (u : ℝ)) := by ring
      _ ≤ M * (u : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hu_sq_le hMpos.le
  have hr_ge_real : (9999 / 10000 : ℝ) * (M * ((u : ℝ) ^ 4) / Real.log (u : ℝ)) ≤ (r : ℝ) := by
    linarith
  have hr_ge2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_le_Q' : r ≤ Q'.card := by
    have hM_le : 4 * M / c2 ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 * M / c2⌉₊ ≤ u by omega))
    have h4M : 4 * M ≤ c2 * (u : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM_le hc2.le
      have hsimp : c2 * (4 * M / c2) = 4 * M := by field_simp
      linarith
    have hu5_le_u13 : (u : ℝ) ^ 5 ≤ (u : ℝ) ^ 13 := by
      exact_mod_cast (Nat.pow_le_pow_right (show 1 ≤ u by omega) (show 5 ≤ 13 by omega))
    have hstep : M * ((u : ℝ) ^ 4) / Real.log (u : ℝ) ≤
        c2 * ((u : ℝ) ^ 13) / (4 * Real.log (u : ℝ)) := by
      rw [div_le_div_iff₀ hlu_pos (by positivity)]
      have h5 : (4 * M) * (u : ℝ) ^ 4 ≤ c2 * (u : ℝ) ^ 5 := by
        calc (4 * M) * (u : ℝ) ^ 4 ≤ (c2 * (u : ℝ)) * (u : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right h4M (by positivity)
          _ = c2 * (u : ℝ) ^ 5 := by ring
      calc M * (u : ℝ) ^ 4 * (4 * Real.log (u : ℝ))
          = ((4 * M) * (u : ℝ) ^ 4) * Real.log (u : ℝ) := by ring
        _ ≤ (c2 * (u : ℝ) ^ 5) * Real.log (u : ℝ) := mul_le_mul_of_nonneg_right h5 hlu_pos.le
        _ ≤ (c2 * (u : ℝ) ^ 13) * Real.log (u : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu5_le_u13 hc2.le) hlu_pos.le
    exact_mod_cast (hr_le_real.trans (hstep.trans hQ'_card_ge))
  set L : ℕ := ∏ q ∈ Q', q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ'_prime q hq).pos
  let D : Finset ℕ := (Q'.powersetCard r).image (fun S => ∏ q ∈ S, q)
  have hD_card : D.card = Q'.card.choose r := by
    have hinj : Set.InjOn (fun S => ∏ q ∈ S, q) (↑(Q'.powersetCard r) : Set (Finset ℕ)) := by
      intro S hS T hT heq
      exact products_injective
        (fun p hp => hQ'_prime p ((Finset.mem_powersetCard.mp hS).1 hp))
        (fun p hp => hQ'_prime p ((Finset.mem_powersetCard.mp hT).1 hp)) heq
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
  have hD_ne : D.Nonempty := by
    rw [← Finset.card_pos, hD_card]
    exact Nat.choose_pos hr_le_Q'
  have hD_props : ∀ d ∈ D,
      0 < d ∧ d ∣ L ∧ u ^ 13 < d ∧ d ≤ u ^ (13 * r) ∧
      (c2 * ((u : ℝ) ^ 13)) ^ r < (d : ℝ) ∧ d ≤ x ∧
      c3 * (x : ℝ) / ((Nat.totient d : ℝ) * Real.log (x : ℝ)) ≤
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ) ∧
      (∀ q ∈ Q',
        (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card : ℝ) ≤
          C4 * (x : ℝ) / ((Nat.totient (d * q) : ℝ) * Real.log (x : ℝ))) := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hSQ', hScard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hd_pos, hd_dvdL, hd_gt, hd_le, hd_lo, hd_200, hd_le_x, hd_noE, hdq_sq⟩ :=
      divisor_props_of_subset hu10 hc2 hc2u_ge2 hr_ge2 hlu_pos hr_le_real
        hQ'_prime hQ'_lo hQ'_hi_nat hQ'_disj (hE x).2 hSQ' hScard
    exact ⟨hd_pos, hd_dvdL, hd_gt, hd_le, hd_lo, hd_le_x,
      hAP_lo x _ hx3 hd_pos hd_200 hd_noE,
      fun q hq => hBT x (_ * q) hx4 (Nat.mul_pos hd_pos (hQ'_prime q hq).pos) (hdq_sq q hq)⟩
  have hx_ge2 : 2 ≤ x := le_trans (by omega : 2 ≤ u) hx_ge_u
  have hu_pos_nat : 0 < u := by omega
  have hr_pos_nat : 0 < r := by omega
  obtain ⟨k, P, hkL, hP, hP_ge⟩ :=
    sieve_pigeonhole_reservoir hc2 hc3 hC4 hu_pos_nat hx_ge2 hD_ne hQ'_prime hQ'_hi_nat
      hD_props hsieve_bound
  have hTarget_ge := target_ge_pow_u4 hu10 hc2 hc3 hr_pos_nat hr_le_Q' hQ'_card_ge hr_le_real
    hr_ge_real hlu_pos ((le_max_right _ _).trans (hU_log2 u hu_log2)) (hU_exp2 u hu_exp2)
  rw [← hD_card] at hTarget_ge
  have hP_card_ge : 2 ^ (5736 * u ^ 4) ≤ P.card := Nat.cast_le.mp (hTarget_ge.trans hP_ge)
  have hdav := davenport_bound_of_u hu10 hWpos hWle hQ'_prime hQ'_dvdW hQ'_hi_nat (hU_exp1 u hu_exp1)
  exact ⟨k, L, P, hLpos, hkL, hP, hdav, hP_card_ge⟩


lemma reservoir_witness_of_interval {u k L : ℕ} {P : Finset ℕ}
    (hu : 6 ≤ u) (hL : 0 < L) (hkL : Nat.Coprime k L)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ (20000 * u ^ 4) ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ p - 1 ∣ k * L)
    (hdav : (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤
      ((2 ^ (3 * u ^ 4) : ℕ) : ℝ))
    (hPcard : 2 ^ (5736 * u ^ 4) ≤ P.card)
    {t m : ℕ} (ht_lo : 2 ^ (4 * u ^ 4) ≤ t) (ht_hi : t ≤ 2 ^ (10 * u ^ 4))
    (hm_lo : (2 ^ (20000 * u ^ 4)) ^ t ≤ m) (hm_hi : m < (2 ^ (20000 * u ^ 4)) ^ (t + 1))
    {X : ℝ} (hXm_lo : (m : ℝ) ≤ X) (hXm_hi : X < ((m + 1 : ℕ) : ℝ)) :
    let b := 2 ^ (20000 * u ^ 4)
    let n₀ := ⌊((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ) *
      (1 + Real.log ((Nat.totient L : ℝ) / ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ)))⌋₊
    Nat.Coprime k L ∧ 0 < b ∧ n₀ + 2 ≤ t ∧ t ≤ P.card ∧ ((b ^ t : ℕ) : ℝ) ≤ X ∧
      (∀ p ∈ P, p.Prime ∧ p ≤ b ∧ p - 1 ∣ k * L ∧ p ≡ 1 [MOD k] ∧ Nat.Coprime p L) ∧
      X ^ (2 / 7 : ℝ) * (P.card.choose n₀ : ℝ) < (P.card.choose t : ℝ) := by
  have : NeZero L := ⟨hL.ne'⟩
  have hcard_tot : Nat.card (ZMod L)ˣ = Nat.totient L := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  set b := 2 ^ (20000 * u ^ 4)
  set n := 2 ^ (3 * u ^ 4)
  set n₀ := ⌊((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ) *
    (1 + Real.log ((Nat.totient L : ℝ) / ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ)))⌋₊
  have hdav' : ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ) *
      (1 + Real.log ((Nat.totient L : ℝ) / ((Monoid.exponent (ZMod L)ˣ : ℕ) : ℝ))) ≤ (n : ℝ) := by
    simpa [hcard_tot] using hdav
  have hn0_le : n₀ ≤ n := (Nat.floor_mono hdav').trans_eq (Nat.floor_natCast n)
  have hu4 : 81 ≤ u ^ 4 := by
    have : 3 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have h2u4 : 1000 ≤ 2 ^ (u ^ 4) := by
    have : 2 ^ 10 ≤ 2 ^ (u ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have htn_mul : 1000 * n ≤ t := by
    calc 1000 * n ≤ 2 ^ (u ^ 4) * 2 ^ (3 * u ^ 4) := Nat.mul_le_mul_right n h2u4
      _ = 2 ^ (u ^ 4 + 3 * u ^ 4) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (4 * u ^ 4) := by ring_nf
      _ ≤ t := ht_lo
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
  have hnt2 : n₀ + 2 ≤ t := by omega
  have ht_pos : 1000 ≤ t := by omega
  have htP : t ≤ P.card := by
    calc t ≤ 2 ^ (10 * u ^ 4) := ht_hi
      _ ≤ 2 ^ (5736 * u ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ P.card := hPcard
  have hb_pos : 0 < b := Nat.pow_pos (by omega)
  have hbt_X : ((b ^ t : ℕ) : ℝ) ≤ X :=
    (by exact_mod_cast hm_lo : ((b ^ t : ℕ) : ℝ) ≤ (m : ℝ)).trans hXm_lo
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≤ b ∧ p - 1 ∣ k * L ∧ p ≡ 1 [MOD k] ∧ Nat.Coprime p L := by
    intro p hp
    obtain ⟨hpPrime, hpb, hndvd, hkd, hdiv⟩ := hP p hp
    refine ⟨hpPrime, hpb, hdiv, ((Nat.modEq_iff_dvd' hpPrime.one_lt.le).mpr hkd).symm, ?_⟩
    exact Nat.Coprime.coprime_dvd_right (dvd_mul_left L k)
      ((Nat.Prime.coprime_iff_not_dvd hpPrime).mpr hndvd)
  have hP_pos : 1 ≤ P.card := by omega
  have hch_n0_le : P.card.choose n₀ ≤ P.card ^ n :=
    (choose_upper_bound P.card n₀).trans (Nat.pow_le_pow_right hP_pos hn0_le)
  have hch_n0_pos : 0 < P.card.choose n₀ := Nat.choose_pos (by omega)
  have hPsub : P.card.choose n₀ * P.card ^ (t - n) ≤ P.card.choose t * t ^ t := by
    calc P.card.choose n₀ * P.card ^ (t - n)
        ≤ P.card ^ n * P.card ^ (t - n) := Nat.mul_le_mul_right _ hch_n0_le
      _ = P.card ^ (n + (t - n)) := (Nat.pow_add P.card n (t - n)).symm
      _ = P.card ^ t := by rw [Nat.add_sub_of_le (by omega)]
      _ ≤ P.card.choose t * t ^ t := choose_lower_bound htP
  have h7 : (P.card.choose n₀) ^ 7 * P.card ^ (7 * (t - n)) ≤
      (P.card.choose t) ^ 7 * t ^ (7 * t) := by
    have := Nat.pow_le_pow_left hPsub 7
    rw [mul_pow, ← Nat.pow_mul, mul_comm (t - n) 7, mul_pow, ← Nat.pow_mul, mul_comm t 7] at this
    exact this
  have hleft_le : (m + 1) ^ 2 * t ^ (7 * t) ≤ 2 ^ ((40070 * t + 40000) * u ^ 4) := by
    have hm1 : (m + 1) ^ 2 ≤ 2 ^ (40000 * (t + 1) * u ^ 4) := by
      calc (m + 1) ^ 2 ≤ (b ^ (t + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 2 ^ (40000 * (t + 1) * u ^ 4) := by
            dsimp only [b]
            rw [← Nat.pow_mul, ← Nat.pow_mul]
            congr 1
            ring
    have ht7 : t ^ (7 * t) ≤ 2 ^ (70 * t * u ^ 4) := by
      calc t ^ (7 * t) ≤ (2 ^ (10 * u ^ 4)) ^ (7 * t) := Nat.pow_le_pow_left ht_hi _
        _ = 2 ^ (10 * u ^ 4 * (7 * t)) := by rw [← Nat.pow_mul]
        _ = 2 ^ (70 * t * u ^ 4) := by congr 1; ring
    calc (m + 1) ^ 2 * t ^ (7 * t)
        ≤ 2 ^ (40000 * (t + 1) * u ^ 4) * 2 ^ (70 * t * u ^ 4) := Nat.mul_le_mul hm1 ht7
      _ = 2 ^ (40000 * (t + 1) * u ^ 4 + 70 * t * u ^ 4) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((40070 * t + 40000) * u ^ 4) := by congr 1; ring
  have hright_ge : 2 ^ (40152 * (t - n) * u ^ 4) ≤ P.card ^ (7 * (t - n)) := by
    calc 2 ^ (40152 * (t - n) * u ^ 4)
        = (2 ^ (5736 * u ^ 4)) ^ (7 * (t - n)) := by rw [← Nat.pow_mul]; congr 1; ring
      _ ≤ P.card ^ (7 * (t - n)) := Nat.pow_le_pow_left hPcard _
  have hexp_lt : (40070 * t + 40000) * u ^ 4 < 40152 * (t - n) * u ^ 4 := by
    have hcore : 40070 * t + 40000 < 40152 * (t - n) := by omega
    exact Nat.mul_lt_mul_of_pos_right hcore (by omega)
  have hmid_lt : (m + 1) ^ 2 * t ^ (7 * t) < P.card ^ (7 * (t - n)) := by
    calc (m + 1) ^ 2 * t ^ (7 * t)
        ≤ 2 ^ ((40070 * t + 40000) * u ^ 4) := hleft_le
      _ < 2 ^ (40152 * (t - n) * u ^ 4) := Nat.pow_lt_pow_right (by omega) hexp_lt
      _ ≤ P.card ^ (7 * (t - n)) := hright_ge
  have hmul_lt : ((m + 1) ^ 2 * (P.card.choose n₀) ^ 7) * t ^ (7 * t) <
      (P.card.choose t) ^ 7 * t ^ (7 * t) := by
    calc ((m + 1) ^ 2 * (P.card.choose n₀) ^ 7) * t ^ (7 * t)
        = (P.card.choose n₀) ^ 7 * ((m + 1) ^ 2 * t ^ (7 * t)) := by ring
      _ < (P.card.choose n₀) ^ 7 * P.card ^ (7 * (t - n)) :=
          Nat.mul_lt_mul_of_pos_left hmid_lt (Nat.pow_pos hch_n0_pos)
      _ ≤ (P.card.choose t) ^ 7 * t ^ (7 * t) := h7
  have hnat_lt : (m + 1) ^ 2 * (P.card.choose n₀) ^ 7 < (P.card.choose t) ^ 7 :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pow_pos hb_pos) hm_lo
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (by exact_mod_cast hm_pos) hXm_lo
  have hreal_lt : ((m + 1 : ℕ) : ℝ) ^ 2 * (P.card.choose n₀ : ℝ) ^ 7 <
      (P.card.choose t : ℝ) ^ 7 := by
    exact_mod_cast hnat_lt
  have hX2_lt : X ^ 2 < ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hch_n0_pos_r : (0 : ℝ) < (P.card.choose n₀ : ℝ) ^ 7 := by
    exact_mod_cast (Nat.pow_pos hch_n0_pos : 0 < (P.card.choose n₀) ^ 7)
  have hpow7_lt : (X ^ (2 / 7 : ℝ) * (P.card.choose n₀ : ℝ)) ^ 7 < (P.card.choose t : ℝ) ^ 7 := by
    have hlhs : (X ^ (2 / 7 : ℝ) * (P.card.choose n₀ : ℝ)) ^ 7 =
        X ^ 2 * (P.card.choose n₀ : ℝ) ^ 7 := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (2 / 7 : ℝ)) 7, ← Real.rpow_mul hX_pos.le]
      have h27 : (2 / 7 : ℝ) * ((7 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h27, Real.rpow_two]
    rw [hlhs]
    exact (mul_lt_mul_of_pos_right hX2_lt hch_n0_pos_r).trans hreal_lt
  have hratio : X ^ (2 / 7 : ℝ) * (P.card.choose n₀ : ℝ) < (P.card.choose t : ℝ) :=
    lt_of_pow_lt_pow_left₀ 7 (Nat.cast_nonneg _) hpow7_lt
  exact ⟨hkL, hb_pos, hnt2, htP, hbt_X, hP', hratio⟩

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨U₁, hU₁, hres⟩ := exists_reservoir_of_u h1 h2
  let f : ℕ → ℕ := fun u => (2 ^ (20000 * u ^ 4)) ^ (2 ^ (4 * u ^ 4))
  unfold OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1.H2
  rw [Filter.eventually_atTop]
  refine ⟨((f U₁ : ℕ) : ℝ), fun X hX => ?_⟩
  have hX_nn : (0 : ℝ) ≤ X := le_trans (Nat.cast_nonneg _) hX
  set m : ℕ := ⌊X⌋₊
  have hm : f U₁ ≤ m := Nat.le_floor hX
  have hXm_lo : (m : ℝ) ≤ X := Nat.floor_le hX_nn
  have hXm_hi : X < ((m + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one X
  have hf_gt : ∀ u : ℕ, u < f u := by
    intro u
    dsimp only [f]
    have hpow1 : 1 ≤ 2 ^ (4 * u ^ 4) := Nat.one_le_pow _ _ (by omega)
    have h1' : 2 ^ u ≤ (2 ^ (20000 * u ^ 4)) ^ (2 ^ (4 * u ^ 4)) := by
      rw [← Nat.pow_mul]
      refine Nat.pow_le_pow_right (by omega) ?_
      by_cases hu0 : u = 0
      · simp [hu0]
      have hu_le : u ≤ u ^ 4 := by
        calc u = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ 4 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hu0) (by omega)
      calc u ≤ 20000 * u ^ 4 := by omega
        _ ≤ 20000 * u ^ 4 * 2 ^ (4 * u ^ 4) := Nat.le_mul_of_pos_right _ hpow1
    exact lt_of_lt_of_le Nat.lt_two_pow_self h1'
  let Su := (Finset.Icc U₁ m).filter (fun u => f u ≤ m)
  have hU₁_in : U₁ ∈ Su := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hm⟩
    exact (hf_gt U₁).le.trans hm
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image Su id ⟨U₁, hU₁_in⟩
  obtain ⟨huIcc, hfu_le⟩ := Finset.mem_filter.mp hu_mem
  have huU₁ : U₁ ≤ u := (Finset.mem_Icc.mp huIcc).1
  have hu6 : 6 ≤ u := hU₁.trans huU₁
  have hfu1_gt : m < f (u + 1) := by
    by_contra! hle
    have hu1_in : u + 1 ∈ Su := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hle⟩
      exact (hf_gt (u + 1)).le.trans hle
    have := hu_max (u + 1) hu1_in
    simp only [id_eq] at this
    omega
  set x : ℕ := 2 ^ (20000 * u ^ 4)
  have hoverlap : f (u + 1) ≤ x ^ (2 ^ (10 * u ^ 4)) := by
    dsimp only [f, x]
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hu1_4 : (u + 1) ^ 4 ≤ 2 * u ^ 4 := by
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu6
      have hL : (6 + v + 1) ^ 4 = v ^ 4 + 28 * v ^ 3 + 294 * v ^ 2 + 1372 * v + 2401 := by ring
      have hR : 2 * (6 + v) ^ 4 = 2 * v ^ 4 + 48 * v ^ 3 + 432 * v ^ 2 + 1728 * v + 2592 := by ring
      omega
    have hu4_pos : 1 ≤ u ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hpow_le : 2 * 2 ^ (4 * (u + 1) ^ 4) ≤ 2 ^ (10 * u ^ 4) := by
      calc 2 * 2 ^ (4 * (u + 1) ^ 4)
          = 2 ^ (4 * (u + 1) ^ 4 + 1) := by rw [Nat.pow_succ]; ring
        _ ≤ 2 ^ (10 * u ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 20000 * (u + 1) ^ 4 * 2 ^ (4 * (u + 1) ^ 4)
        ≤ 20000 * (2 * u ^ 4) * 2 ^ (4 * (u + 1) ^ 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20000 hu1_4)
      _ = 20000 * u ^ 4 * (2 * 2 ^ (4 * (u + 1) ^ 4)) := by ring
      _ ≤ 20000 * u ^ 4 * 2 ^ (10 * u ^ 4) := Nat.mul_le_mul_left _ hpow_le
  have hm_lt_max : m < x ^ (2 ^ (10 * u ^ 4)) := lt_of_lt_of_le hfu1_gt hoverlap
  let St := (Finset.Icc (2 ^ (4 * u ^ 4)) (2 ^ (10 * u ^ 4))).filter (fun t => x ^ t ≤ m)
  have htmin_in : 2 ^ (4 * u ^ 4) ∈ St := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hfu_le⟩
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image St id ⟨2 ^ (4 * u ^ 4), htmin_in⟩
  obtain ⟨htIcc, hxt_le⟩ := Finset.mem_filter.mp ht_mem
  obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp htIcc
  have hxt1_gt : m < x ^ (t + 1) := by
    by_contra! hle
    have ht_lt_hi : t < 2 ^ (10 * u ^ 4) := by
      by_contra! heq
      have hteq : t = 2 ^ (10 * u ^ 4) := le_antisymm ht_hi heq
      rw [hteq] at hxt_le
      omega
    have ht1_in : t + 1 ∈ St :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
    have := ht_max (t + 1) ht1_in
    simp only [id_eq] at this
    omega
  obtain ⟨k, L, P, hLpos, hkL, hP, hdav, hPcard⟩ := hres u huU₁
  exact ⟨k, L, x, t, P,
    reservoir_witness_of_interval hu6 hLpos hkL hP hdav hPcard ht_lo ht_hi hxt_le hxt1_gt hXm_lo hXm_hi⟩

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1
