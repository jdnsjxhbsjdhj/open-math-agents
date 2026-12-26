import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R1

-- Reduction Erdos5.erdos_5.variants.pintz.R1.H1.R3 of step Erdos5.erdos_5.variants.pintz.R1.H1
-- Credit: @ordinarybob
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-! Split step Erdos5.erdos_5.variants.pintz.R1.H1 into Bombieri-Vinogradov (H1) and a
finite-scale rational-shift consecutive-prime theorem (H2) obtained via the Maynard-Tao sieve
and an elementary upper bound on intervening primes. All glue is proved here: lacunary
compression below c0, rational approximation of real tuples, shift-to-gap log conversion,
and infinite-fiber subsequence extraction. -/

open Erdos5 Filter Set
open scoped Topology

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R3

/-- Bombieri-Vinogradov theorem in theta form for arbitrary coprime residues. -/
def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, (a q).Coprime q) →
    (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
        Real.log p - x / (q.totient : ℝ)|) ≤ C * x / Real.log x ^ A

/-- From Bombieri-Vinogradov, there exist a fixed tuple size k >= 2 and c0 in (0, 1] such that
any strictly increasing rational tuple in [0, c0) is realized arbitrarily far out by shifts
containing a pair of consecutive primes. -/
def H2 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, (a q).Coprime q) →
    (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
        Real.log p - x / (q.totient : ℝ)|) ≤ C * x / Real.log x ^ A) →
  ∃ (k : ℕ) (c₀ : ℝ), 2 ≤ k ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ (Q : ℕ) (a : Fin k → ℕ), 0 < Q → StrictMono a →
      (∀ i, (a i : ℝ) < c₀ * (Q : ℝ)) →
      ∀ ε > (0 : ℝ), ∀ X : ℕ,
        ∃ (n : ℕ) (h : Fin k → ℕ), X ≤ n ∧ StrictMono h ∧
          (∀ i, |(h i : ℝ) / Real.log (n : ℝ) - (a i : ℝ) / (Q : ℝ)| < ε) ∧
          ∃ i j : Fin k, i < j ∧ ∃ r : ℕ,
            Nat.nth Nat.Prime r = n + h i ∧ Nat.nth Nat.Prime (r + 1) = n + h j

lemma log_le_sqrt_r3 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have h : 0 < Real.sqrt x / 2 := by positivity
  have heq : Real.log (Real.sqrt x / 2) = Real.log x / 2 - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le]
  linarith only [Real.log_le_sub_one_of_pos h, heq, Real.log_two_lt_d9]

lemma lacunary_pow_le {N : ℕ} {β : Fin N → ℝ}
    (hlac : ∀ i j : Fin N, i < j → 2 * β i < β j) :
    ∀ (d i : ℕ) (hi : i + d < N), (2 : ℝ) ^ d * β ⟨i, by omega⟩ ≤ β ⟨i + d, hi⟩ := by
  intro d
  induction d with
  | zero =>
    intro i hi
    simp
  | succ d ih =>
    intro i hi
    have hprev := ih i (by omega)
    have hstep := hlac ⟨i + d, by omega⟩ ⟨i + (d + 1), hi⟩ (by simp [Fin.lt_def])
    rw [pow_succ']
    linarith

lemma approx_tuple_by_rationals {k : ℕ} {c₀ : ℝ} (β : Fin k → ℝ)
    (hβ : ∀ i, 0 < β i ∧ β i < c₀) (hmono : StrictMono β)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : ℕ) (a : Fin k → ℕ), 0 < Q ∧ StrictMono a ∧
      (∀ i, (a i : ℝ) < c₀ * (Q : ℝ)) ∧
      (∀ i, |(a i : ℝ) / (Q : ℝ) - β i| < δ) := by
  have hclose : ∀ᶠ Q : ℕ in atTop, ∀ i : Fin k,
      |(⌊(Q : ℝ) * β i⌋₊ : ℝ) / (Q : ℝ) - β i| < δ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop ⌈1 / δ⌉₊] with Q hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := by
      have : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hQ
      exact_mod_cast this
    have h1 : 1 / δ < (Q : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hQ)
    have hinv : 1 / (Q : ℝ) < δ := by
      rw [div_lt_iff₀ hQpos]
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    have hnn : 0 ≤ (Q : ℝ) * β i := mul_nonneg hQpos.le (hβ i).1.le
    have hfl_le : (⌊(Q : ℝ) * β i⌋₊ : ℝ) ≤ (Q : ℝ) * β i := Nat.floor_le hnn
    have hfl_gt : (Q : ℝ) * β i - 1 < (⌊(Q : ℝ) * β i⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Q : ℝ) * β i)]
    have hdiv_le : (⌊(Q : ℝ) * β i⌋₊ : ℝ) / (Q : ℝ) ≤ β i := by
      rw [div_le_iff₀ hQpos]; linarith
    have hdiv_gt : β i - 1 / (Q : ℝ) < (⌊(Q : ℝ) * β i⌋₊ : ℝ) / (Q : ℝ) := by
      rw [lt_div_iff₀ hQpos]
      have : (β i - 1 / (Q : ℝ)) * (Q : ℝ) = (Q : ℝ) * β i - 1 := by field_simp
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have hstrict : ∀ᶠ Q : ℕ in atTop, ∀ p : Fin k × Fin k,
      p.1 < p.2 → ⌊(Q : ℝ) * β p.1⌋₊ < ⌊(Q : ℝ) * β p.2⌋₊ := by
    apply eventually_all.mpr
    intro p
    by_cases hp : p.1 < p.2
    · have hgap : 0 < β p.2 - β p.1 := sub_pos.mpr (hmono hp)
      filter_upwards [eventually_gt_atTop ⌈1 / (β p.2 - β p.1)⌉₊] with Q hQ _
      have hQpos : (0 : ℝ) < (Q : ℝ) := by
        have : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hQ
        exact_mod_cast this
      have h1 : 1 / (β p.2 - β p.1) < (Q : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hQ)
      have hdiff : 1 < (Q : ℝ) * (β p.2 - β p.1) := by
        have := (div_lt_iff₀ hgap).mp h1
        linarith
      have hnn1 : 0 ≤ (Q : ℝ) * β p.1 := mul_nonneg hQpos.le (hβ p.1).1.le
      have hfl1 : (⌊(Q : ℝ) * β p.1⌋₊ : ℝ) ≤ (Q : ℝ) * β p.1 := Nat.floor_le hnn1
      have hlt_real : ((⌊(Q : ℝ) * β p.1⌋₊ + 1 : ℕ) : ℝ) < (Q : ℝ) * β p.2 := by
        push_cast; linarith
      exact Nat.lt_of_succ_le (Nat.le_floor hlt_real.le)
    · filter_upwards with Q hlt
      exact (hp hlt).elim
  obtain ⟨Q, hQ0, hQc, hQs⟩ :=
    ((eventually_gt_atTop 0).and (hclose.and hstrict)).exists
  refine ⟨Q, fun i => ⌊(Q : ℝ) * β i⌋₊, hQ0, fun i j hij => hQs (i, j) hij, ?_, hQc⟩
  intro i
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ0
  have hfl : (⌊(Q : ℝ) * β i⌋₊ : ℝ) ≤ (Q : ℝ) * β i :=
    Nat.floor_le (mul_nonneg hQpos.le (hβ i).1.le)
  have hlt : (Q : ℝ) * β i < c₀ * (Q : ℝ) := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (hβ i).2 hQpos
  linarith

lemma approx_gap_of_shifts_r3 {k : ℕ} {β : Fin k → ℝ} (hβ : ∀ r, 0 < β r ∧ β r < 1)
    {h : Fin k → ℕ} (hh : StrictMono h) {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hn16 : 16 ≤ n) (hnlog : 4 / ε < Real.log n)
    (happrox : ∀ r, |(h r : ℝ) / Real.log n - β r| < ε / 4)
    {i j : Fin k} (hij : i < j) :
    |((h j - h i : ℕ) : ℝ) / Real.log ((n + h i : ℕ) : ℝ) - (β j - β i)| < ε := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hbound (r : Fin k) : (h r : ℝ) / Real.log n < 2 := by
    have := (abs_lt.mp (happrox r)).2
    linarith [(hβ r).2]
  have hhi_le : (h i : ℝ) ≤ 2 * Real.log n := by
    have := (div_lt_iff₀ hlogn).mp (hbound i)
    linarith
  have h2log_le_n : 2 * Real.log n ≤ (n : ℝ) := by
    have hs := log_le_sqrt_r3 hn0
    have hsq : 2 * Real.sqrt n ≤ n := by
      have : (2 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; norm_num; linarith
      nlinarith [Real.mul_self_sqrt hn0.le]
    linarith
  have hnhi_ge : (n : ℝ) ≤ ((n + h i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n (h i)
  have hnhi_le : ((n + h i : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    linarith
  have hlog_ge : Real.log n ≤ Real.log ((n + h i : ℕ) : ℝ) := Real.log_le_log hn0 hnhi_ge
  have hlog_le : Real.log ((n + h i : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    have h1 := Real.log_le_log (by linarith) hnhi_le
    rw [Real.log_mul (by norm_num) hn0.ne'] at h1
    linarith
  have hlogp0 : 0 < Real.log ((n + h i : ℕ) : ℝ) := lt_of_lt_of_le hlogn hlog_ge
  set A : ℝ := ((h j - h i : ℕ) : ℝ)
  have hcast : A = (h j : ℝ) - (h i : ℝ) := Nat.cast_sub (hh.monotone hij.le)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hAdiv : A / Real.log n ≤ 2 := by
    rw [hcast, sub_div]
    have h1 := hbound j
    have h2 : 0 ≤ (h i : ℝ) / Real.log n := by positivity
    linarith
  have hdiff1 : |A / Real.log n - (β j - β i)| < ε / 2 := by
    have heq : A / Real.log n - (β j - β i) =
        ((h j : ℝ) / Real.log n - β j) - ((h i : ℝ) / Real.log n - β i) := by
      rw [hcast, sub_div]; ring
    rw [heq]
    calc
      |((h j : ℝ) / Real.log n - β j) - ((h i : ℝ) / Real.log n - β i)|
          ≤ |(h j : ℝ) / Real.log n - β j| + |(h i : ℝ) / Real.log n - β i| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add (happrox j) (happrox i)
      _ = ε / 2 := by ring
  have hdiff2 : |A / Real.log ((n + h i : ℕ) : ℝ) - A / Real.log n| < ε / 2 := by
    have hnonpos : A / Real.log ((n + h i : ℕ) : ℝ) ≤ A / Real.log n :=
      div_le_div_of_nonneg_left hA0 hlogn hlog_ge
    rw [abs_of_nonpos (sub_nonpos.mpr hnonpos), neg_sub]
    have heq : A / Real.log n - A / Real.log ((n + h i : ℕ) : ℝ) =
        (A / Real.log n) * ((Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
          Real.log ((n + h i : ℕ) : ℝ)) := by
      field_simp
    rw [heq]
    have hnum : Real.log ((n + h i : ℕ) : ℝ) - Real.log n ≤ 1 := by
      linarith [Real.log_two_lt_d9]
    have hfrac : (Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
        Real.log ((n + h i : ℕ) : ℝ) ≤ 1 / Real.log n := by
      calc
        (Real.log ((n + h i : ℕ) : ℝ) - Real.log n) / Real.log ((n + h i : ℕ) : ℝ)
            ≤ 1 / Real.log ((n + h i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogp0.le
        _ ≤ 1 / Real.log n := one_div_le_one_div_of_le hlogn hlog_ge
    have hprod : (A / Real.log n) * ((Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
        Real.log ((n + h i : ℕ) : ℝ)) ≤ 2 / Real.log n := by
      calc
        (A / Real.log n) * ((Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
            Real.log ((n + h i : ℕ) : ℝ))
            ≤ 2 * (1 / Real.log n) :=
          mul_le_mul hAdiv hfrac (by positivity) (by norm_num)
        _ = 2 / Real.log n := by ring
    have hlt : 2 / Real.log n < ε / 2 := by
      rw [div_lt_iff₀ hlogn]
      have h4 := (div_lt_iff₀ hε0).mp hnlog
      linarith
    linarith
  calc
    |A / Real.log ((n + h i : ℕ) : ℝ) - (β j - β i)|
        = |(A / Real.log ((n + h i : ℕ) : ℝ) - A / Real.log n) +
            (A / Real.log n - (β j - β i))| := by ring_nf
    _ ≤ |A / Real.log ((n + h i : ℕ) : ℝ) - A / Real.log n| +
          |A / Real.log n - (β j - β i)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff2 hdiff1
    _ = ε := by ring

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_pintz_R1.H1 := by
  intro h1 h2
  obtain ⟨k, c₀, hk2, hc₀_pos, hc₀_le, hcore⟩ := h2 h1
  let s : ℕ := ⌈1 / c₀⌉₊ + 1
  have hs_pow : 1 / c₀ < (2 : ℝ) ^ s := by
    have h1 : 1 / c₀ ≤ (⌈1 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (⌈1 / c₀⌉₊ : ℝ) < (s : ℝ) := by dsimp [s]; push_cast; linarith
    linarith
  refine ⟨k + s, fun β hβ hlac => ?_⟩
  let β' : Fin k → ℝ := fun i => β ⟨i.val, by omega⟩
  have hβ'_c₀ : ∀ i : Fin k, 0 < β' i ∧ β' i < c₀ := by
    intro i
    refine ⟨(hβ ⟨i.val, by omega⟩).1, ?_⟩
    have hpow := lacunary_pow_le hlac s i.val (by omega)
    have hlt1 : β ⟨i.val + s, by omega⟩ < 1 := (hβ ⟨i.val + s, by omega⟩).2
    have hprod : (2 : ℝ) ^ s * β' i < 1 := lt_of_le_of_lt hpow hlt1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hdiv : β' i < 1 / (2 : ℝ) ^ s := by
      rw [lt_div_iff₀ h2pos]; linarith
    have hinv : 1 / (2 : ℝ) ^ s < c₀ := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hc₀_pos).mp hs_pow
      linarith
    linarith
  have hβ'_one : ∀ i : Fin k, 0 < β' i ∧ β' i < 1 := fun i =>
    ⟨(hβ'_c₀ i).1, lt_of_lt_of_le (hβ'_c₀ i).2 hc₀_le⟩
  have hβ'_mono : StrictMono β' := by
    intro i j hij
    have hlt : (⟨i.val, by omega⟩ : Fin (k + s + 2)) < ⟨j.val, by omega⟩ :=
      Fin.mk_lt_mk.mpr hij
    have h2 := hlac ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
    linarith [(hβ'_c₀ i).1]
  have hex : ∀ u : ℕ, ∃ p : Fin k × Fin k, p.1 < p.2 ∧ ∃ r : ℕ, u ≤ r ∧
      |(primeGap r : ℝ) / Real.log (Nat.nth Nat.Prime r : ℝ) - (β' p.2 - β' p.1)| <
        1 / ((u : ℝ) + 1) := by
    intro u
    set ε : ℝ := 1 / ((u : ℝ) + 1) with hεdef
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) u]
    obtain ⟨Q, a, hQ, ha_mono, ha_lt, ha_approx⟩ :=
      approx_tuple_by_rationals β' hβ'_c₀ hβ'_mono (show 0 < ε / 8 by positivity)
    set X : ℕ := max 16 (max (⌈Real.exp (4 / ε)⌉₊ + 1) (Nat.nth Nat.Prime u + 1)) with hXdef
    obtain ⟨n, h, hnX, hh_mono, hh_approx, i, j, hij, r, hr, hr1⟩ :=
      hcore Q a hQ ha_mono ha_lt (ε / 8) (by positivity) X
    have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hnX
    have hnexp : Real.exp (4 / ε) < (n : ℝ) := by
      have h1 : ⌈Real.exp (4 / ε)⌉₊ + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnX
      have h2 : Real.exp (4 / ε) ≤ (⌈Real.exp (4 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈Real.exp (4 / ε)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast h1
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnlog : 4 / ε < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hnexp
    have happrox : ∀ t : Fin k, |(h t : ℝ) / Real.log n - β' t| < ε / 4 := by
      intro t
      have htri := abs_add_le ((h t : ℝ) / Real.log n - (a t : ℝ) / (Q : ℝ))
        ((a t : ℝ) / (Q : ℝ) - β' t)
      have heq : (h t : ℝ) / Real.log n - β' t =
          ((h t : ℝ) / Real.log n - (a t : ℝ) / (Q : ℝ)) +
          ((a t : ℝ) / (Q : ℝ) - β' t) := by ring
      rw [heq]
      linarith [htri, hh_approx t, ha_approx t]
    have hgap : primeGap r = h j - h i := by
      unfold primeGap
      rw [hr, hr1]
      omega
    have hur : u ≤ r := by
      have h1 : Nat.nth Nat.Prime u + 1 ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnX
      have hlt : Nat.nth Nat.Prime u < Nat.nth Nat.Prime r := by rw [hr]; omega
      exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hlt).le
    refine ⟨(i, j), hij, r, hur, ?_⟩
    rw [hgap, hr]
    exact approx_gap_of_shifts_r3 hβ'_one hh_mono hε0 hε1 hn16 hnlog happrox hij
  choose p hp_lt r hur hdist using hex
  obtain ⟨⟨i, j⟩, hinf0⟩ := Finite.exists_infinite_fiber p
  have hinf : (p ⁻¹' {(i, j)}).Infinite := Set.infinite_coe_iff.mp hinf0
  obtain ⟨u₀, hu₀⟩ := hinf.nonempty
  have hij : i < j := by
    have h := hp_lt u₀
    have heq : p u₀ = (i, j) := hu₀
    simpa [heq] using h
  have hcl : MapClusterPt (β' j - β' i) atTop
      (fun t : ℕ => (primeGap t : ℝ) / Real.log (Nat.nth Nat.Prime t : ℝ)) := by
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro δ hδ
    rw [frequently_atTop]
    intro K
    obtain ⟨u, hu_mem, hu_gt⟩ := hinf.exists_gt (max K ⌈1 / δ⌉₊)
    have hpu : p u = (i, j) := hu_mem
    have hku : K ≤ r u := le_trans (le_trans (le_max_left _ _) hu_gt.le) (hur u)
    refine ⟨r u, hku, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 := hdist u
    rw [hpu] at h1
    have h2 : 1 / ((u : ℝ) + 1) ≤ δ := by
      have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hgt : (⌈1 / δ⌉₊ : ℝ) < (u : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hu_gt
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ hδ).mp hceil
      nlinarith
    linarith
  obtain ⟨seq, hseq_mono, hseq_lim⟩ := hcl.tendsto_subseq
  refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, Fin.mk_lt_mk.mpr hij,
    seq, hseq_mono, hseq_lim⟩

end OMA.R_Erdos5_erdos_5_variants_pintz_R1_H1_R3
