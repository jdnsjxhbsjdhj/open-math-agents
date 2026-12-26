import FormalConjectures.ErdosProblems.«821»

/-! Smooth shifted primes and large totient fibers. Credit: @bigdegenenergy. -/

open Filter Nat
open scoped BigOperators

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R3

/-- The analytic input from Lichtman's shifted-prime estimate (arXiv:2211.09641).
The prime 2 can be discarded at the cost of shrinking the positive constant:
`x / (log x)^A` tends to infinity. -/
def H1 : Prop :=
  ∃ (θ C : ℝ) (A : ℕ), 0 ≤ θ ∧ θ < 1 - 0.71568 ∧ 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∃ s : Finset ℕ,
      C * (x : ℝ) / (Real.log (x : ℝ)) ^ A ≤ (s.card : ℝ) ∧
      ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ x ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (x : ℝ) ^ θ

/-- A finite pigeonhole estimate for products of distinct smooth shifted primes. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (x y k : ℕ), k ≤ s.card →
    (∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ x ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ y) →
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ x ^ k ∧
      s.card.choose k ≤ (k * x + 1) ^ (y + 1) * Erdos821.g n

theorem choose_lb {m k L : ℕ} (hk : 0 < k) (h : k * L ≤ m + 1 - k) :
    L ^ k ≤ m.choose k := by
  apply Nat.le_of_mul_le_mul_left (c := k ^ k) _ (pow_pos hk _)
  calc
    k ^ k * L ^ k = (k * L) ^ k := (mul_pow ..).symm
    _ ≤ (m + 1 - k) ^ k := Nat.pow_le_pow_left h _
    _ ≤ m.descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ = k ! * m.choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)

private theorem power_scale (hf : H2) (D Y R : ℕ) (hYD : Y + 1 ≤ D)
    (hDR : (0.71568 : ℝ) * D < R)
    (h : ∀ N : ℕ, ∃ t ≥ N, ∃ s : Finset ℕ, t ^ (Y + R + 3) ≤ s.card ∧
      ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ t ^ D ∧
        ∀ q ∈ (p - 1).primeFactors, q ≤ t ^ Y) :
    ∃ c > (0.71568 : ℝ), {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨c, hc, hc'⟩ := exists_between ((lt_div_iff₀ hD).2 hDR)
  have hcD : c * (D : ℝ) < R := (lt_div_iff₀ hD).1 hc'
  have hc0 : 0 ≤ c := by linarith
  refine ⟨c, hc, Set.infinite_of_forall_exists_gt ?_⟩
  intro B
  obtain ⟨t, ht, s, hcard, hs⟩ := h (B + 2 * (2 * D + 1) + 2)
  let k := t ^ (Y + 1)
  let x := t ^ D
  let y := t ^ Y
  let L := t ^ (R + 1)
  have ht2 : 2 ≤ t := by omega
  have hp (i : ℕ) : 0 < t ^ i := pow_pos (by omega) _
  have hk : 0 < k := hp _
  have hkx : k ≤ x := pow_le_pow_right' (by omega : 1 ≤ t) hYD
  have hky : k = t * y := by dsimp [k, y]; rw [pow_succ, mul_comm]
  have hky2 : y + 1 ≤ 2 * y := by have : 0 < y := hp _; omega
  have hL : 1 ≤ L := hp _
  have hcard' : k * L + k ≤ s.card := by
    calc
      k * L + k ≤ 2 * (k * L) := by
        have hh : k ≤ k * L := by simpa using Nat.mul_le_mul_left k hL
        omega
      _ ≤ t * (k * L) := Nat.mul_le_mul_right _ ht2
      _ = t ^ (Y + R + 3) := by
        dsimp [k, L]
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      _ ≤ s.card := hcard
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := hf s x y k (by omega) hs
  have hbase : k * x + 1 ≤ t ^ (2 * D + 1) := by
    calc
      k * x + 1 ≤ x * x + 1 := by gcongr
      _ ≤ 2 * (x * x) := by have : 0 < x * x := mul_pos (hp D) (hp D); omega
      _ ≤ t * (x * x) := Nat.mul_le_mul_right _ ht2
      _ = t ^ (2 * D + 1) := by
        dsimp [x]
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
  have hcount : (k * x + 1) ^ (y + 1) ≤ t ^ k := by
    calc
      (k * x + 1) ^ (y + 1) ≤ (t ^ (2 * D + 1)) ^ (y + 1) := Nat.pow_le_pow_left hbase _
      _ = t ^ ((2 * D + 1) * (y + 1)) := (pow_mul ..).symm
      _ ≤ t ^ k := by
        apply pow_le_pow_right' (by omega : 1 ≤ t)
        rw [hky]
        calc
          (2 * D + 1) * (y + 1) ≤ (2 * D + 1) * (2 * y) := Nat.mul_le_mul_left _ hky2
          _ = (2 * (2 * D + 1)) * y := by ring
          _ ≤ t * y := Nat.mul_le_mul_right _ (by omega)
  have hchoose : L ^ k ≤ s.card.choose k := choose_lb hk (by omega)
  have hprod : t ^ k * (t ^ R) ^ k ≤ t ^ k * Erdos821.g n := by
    rw [← mul_pow, ← pow_succ']
    exact hchoose.trans (hn₃.trans (Nat.mul_le_mul_right _ hcount))
  have hg : (t ^ R) ^ k ≤ Erdos821.g n := Nat.le_of_mul_le_mul_left hprod (hp k)
  refine ⟨n, ?_, ?_⟩
  · have hzero : (0 : ℝ) ≤ t := by positivity
    have ht' : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    change (n : ℝ) ^ c < (Erdos821.g n : ℝ)
    calc
      (n : ℝ) ^ c ≤ (((t : ℝ) ^ D) ^ k) ^ c := by
        apply Real.rpow_le_rpow (by positivity) _ hc0
        exact_mod_cast hn₂
      _ = (t : ℝ) ^ ((D : ℝ) * k * c) := by
        rw [← pow_mul, ← Real.rpow_natCast_mul hzero, Nat.cast_mul]
      _ < (t : ℝ) ^ ((R : ℝ) * k) := by
        apply Real.rpow_lt_rpow_of_exponent_lt ht'
        calc
          (D : ℝ) * k * c = (c * D) * k := by ring
          _ < _ := mul_lt_mul_of_pos_right hcD hk'
      _ = ((t : ℝ) ^ R) ^ k := by rw [Real.rpow_mul_natCast hzero, Real.rpow_natCast]
      _ ≤ (Erdos821.g n : ℝ) := by exact_mod_cast hg
  · have htk : t ≤ k := by
      rw [hky]
      simpa using Nat.mul_le_mul_left t (hp Y)
    exact (show B < t by omega).trans_le (htk.trans ((Nat.lt_two_pow_self (n := k)).le.trans hn₁))

open Real

 theorem main : H1 → H2 → type_of% @Erdos821.erdos_821.variants.lichtman := by
  intro ha hf
  obtain ⟨θ, C, A, hθ0, hθ, hC, h⟩ := ha
  obtain ⟨σ, hσ, hσ1⟩ := exists_between (show θ + 0.71568 < (1 : ℝ) by linarith)
  have hδ : 0 < σ - (θ + 0.71568) := sub_pos.mpr hσ
  have hlog := (isLittleO_log_rpow_rpow_atTop (A : ℝ) (sub_pos.mpr hσ1)).bound hC
  have hlog' : ∀ᶠ x : ℕ in atTop, ‖log (x : ℝ) ^ (A : ℝ)‖ ≤ C * ‖(x : ℝ) ^ (1 - σ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hpower : ∀ᶠ x : ℕ in atTop, ∃ s : Finset ℕ,
      (x : ℝ) ^ σ ≤ (s.card : ℝ) ∧ ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ x ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (x : ℝ) ^ θ := by
    filter_upwards [h, hlog', eventually_ge_atTop (2 : ℕ)] with x hx hl hx2
    obtain ⟨s, hsC, hs⟩ := hx
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hx0 : (0 : ℝ) ≤ x := by positivity
    have hp : 0 < log (x : ℝ) := log_pos hx1
    rw [rpow_natCast, norm_of_nonneg (pow_nonneg hp.le _),
      norm_of_nonneg (rpow_nonneg hx0 _)] at hl
    refine ⟨s, le_trans ((le_div_iff₀ (pow_pos hp _)).2 ?_) hsC, hs⟩
    calc
      (x : ℝ) ^ σ * log (x : ℝ) ^ A ≤ (x : ℝ) ^ σ * (C * (x : ℝ) ^ (1 - σ)) :=
        mul_le_mul_of_nonneg_left hl (rpow_nonneg hx0 _)
      _ = C * ((x : ℝ) ^ σ * (x : ℝ) ^ (1 - σ)) := by ring
      _ = C * x := by rw [← rpow_add (lt_trans zero_lt_one hx1), show σ + (1 - σ) = 1 by ring, rpow_one]
  obtain ⟨D, hD⟩ := exists_nat_gt (6 / (σ - (θ + 0.71568)))
  have hD0 : (0 : ℝ) < D := lt_trans (div_pos (by norm_num) hδ) hD
  have hgap := (div_lt_iff₀ hδ).1 hD
  let Y := ⌈θ * (D : ℝ)⌉₊
  let R := ⌊0.71568 * (D : ℝ)⌋₊ + 1
  have hYlo : θ * (D : ℝ) ≤ Y := Nat.le_ceil _
  have hYhi : (Y : ℝ) < θ * D + 1 := Nat.ceil_lt_add_one (mul_nonneg hθ0 hD0.le)
  have hRlo : (0.71568 : ℝ) * D < R := by
    dsimp [R]
    push_cast
    exact Nat.lt_floor_add_one _
  have hRhi : (R : ℝ) ≤ 0.71568 * D + 1 := by
    dsimp [R]
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  have hS : ((Y + R + 3 : ℕ) : ℝ) ≤ σ * D := by
    push_cast
    linarith only [hYhi, hRhi, hgap]
  have hYD : Y + 1 ≤ D := by
    have hh : σ * (D : ℝ) < D := by simpa using mul_lt_mul_of_pos_right hσ1 hD0
    have hr0 : (0 : ℝ) ≤ R := by positivity
    have hy : ((Y + 1 : ℕ) : ℝ) ≤ D := by
      push_cast at hS ⊢
      linarith only [hh, hr0, hS]
    exact_mod_cast hy
  refine power_scale hf D Y R hYD hRlo ?_
  obtain ⟨X, hX⟩ := eventually_atTop.mp hpower
  intro N
  let t := max (max X N) 1
  have hXt : X ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNt : N ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht1 : 1 ≤ t := le_max_right _ _
  have hXpow : X ≤ t ^ D := hXt.trans (by
    simpa using pow_le_pow_right' ht1 (show 1 ≤ D by omega))
  obtain ⟨s, hsc, hs⟩ := hX (t ^ D) hXpow
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht0 : (0 : ℝ) ≤ t := by positivity
  refine ⟨t, hNt, s, ?_, ?_⟩
  · have hh : (t : ℝ) ^ (Y + R + 3 : ℕ) ≤ (s.card : ℝ) := by
      calc
        (t : ℝ) ^ (Y + R + 3 : ℕ) = (t : ℝ) ^ ((Y + R + 3 : ℕ) : ℝ) := (rpow_natCast ..).symm
        _ ≤ (t : ℝ) ^ (σ * D) := rpow_le_rpow_of_exponent_le ht1' hS
        _ = ((t : ℝ) ^ D) ^ σ := by rw [mul_comm σ, rpow_natCast_mul ht0]
        _ ≤ (s.card : ℝ) := by exact_mod_cast hsc
    exact_mod_cast hh
  · intro p hp
    obtain ⟨hp', hp3, hpx, hq⟩ := hs p hp
    refine ⟨hp', hp3, hpx, ?_⟩
    intro q hq'
    have hh : (q : ℝ) ≤ (t : ℝ) ^ Y := by
      calc
        (q : ℝ) ≤ ((t : ℝ) ^ D) ^ θ := by exact_mod_cast hq q hq'
        _ = (t : ℝ) ^ (θ * D) := by rw [mul_comm θ, rpow_natCast_mul ht0]
        _ ≤ (t : ℝ) ^ (Y : ℝ) := rpow_le_rpow_of_exponent_le ht1' hYlo
        _ = _ := rpow_natCast ..
    exact_mod_cast hh

end OMA.R_Erdos821_erdos_821_variants_lichtman_R3
