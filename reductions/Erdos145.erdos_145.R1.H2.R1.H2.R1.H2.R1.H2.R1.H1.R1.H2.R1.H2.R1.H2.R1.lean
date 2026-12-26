import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Reduction of the narrow-band high-prime collision core to counting dyadic
solutions of a * u^2 = b * v^2 + h with u, v coprime. For small U * V the
congruence count gives U * V + X / (U * V) (H1); for large U * V the Pell-box
bound gives h^2 * X^2 / (U * V)^2 (H2); the critical strip X^(16/25) <= U * V
<= X^(137/200) with balanced scales U, V in [X^(29/100), X^(36/100)] is the
Heath-Brown square-sieve / approximate determinant core (H3). -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset Filter
open scoped Topology BigOperators

private lemma linear_le_two_pow (q : ℕ) (hq : 16 ≤ q) : 2100 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma pow_2100_le_two_pow (M : ℕ) (hM : 33600 ≤ M) : M ^ 2100 ≤ 2 ^ M := by
  set q := M / 2100
  have hq : 16 ≤ q := by omega
  have hMlt : M ≤ 2100 * (q + 1) := by omega
  have hlin : M ≤ 2 ^ q := le_trans hMlt (linear_le_two_pow q hq)
  calc
    M ^ 2100 ≤ (2 ^ q) ^ 2100 := Nat.pow_le_pow_left hlin 2100
    _ = 2 ^ (q * 2100) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self M 2100)

private lemma prime_lt_two_pow {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M) (hle : p ≤ 2 ^ M) :
    p < 2 ^ M := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h2dvd : 2 ∣ p := by
    rw [heq]
    exact dvd_pow_self 2 (by omega)
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd).symm
  have h4 : 4 ≤ 2 ^ M := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  omega

private lemma card_filter_highCount_le (n k : ℕ) (x : ℝ)
    (hx100 : 100 ≤ x) (hM : 33600 ≤ n * k)
    (hx_hi : x < (((2 : ℝ) ^ n) ^ k) ^ 3) :
    let M := n * k
    let L := M / 100
    let X := 2 * ⌊x⌋₊ + 5 + L
    let bad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)
    let highCount (v : ℕ) : ℕ :=
      ((Ioc (2 ^ (9 * M / 10)) (2 ^ M)).filter fun p =>
        p.Prime ∧ ∃ j ∈ Icc 1 L, p ^ 2 ∣ v + j).card
    let diagQuadCount (X U V h : ℕ) : ℕ :=
      ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
        ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
          Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
    (bad.filter fun v => L / 10 ≤ highCount v).card ≤
      L * ∑ r ∈ Ico (9 * M / 10) M, ∑ s ∈ Ico (9 * M / 10) M, ∑ h ∈ Icc 1 L,
        diagQuadCount X (2 ^ r) (2 ^ s) h := by
  classical
  intro M L X bad highCount diagQuadCount
  set S := bad.filter fun v => L / 10 ≤ highCount v
  let diagSet (r s h : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((((Icc 1 (X / (2 ^ r) ^ 2)) ×ˢ (Icc 1 (X / (2 ^ s) ^ 2))) ×ˢ
      ((Ico (2 ^ r) (2 * 2 ^ r)) ×ˢ (Ico (2 ^ s) (2 * 2 ^ s)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h)
  let cover : Finset ℕ :=
    (Ico (9 * M / 10) M).biUnion fun r =>
      (Ico (9 * M / 10) M).biUnion fun s =>
        (Icc 1 L).biUnion fun h =>
          (Icc 1 L).biUnion fun j =>
            (diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j
  have h2pow : ((2 : ℝ) ^ n) ^ k = (2 : ℝ) ^ M := by
    rw [← pow_mul]
  have hX_lt : (X : ℝ) < 16 * (2 : ℝ) ^ (3 * M) := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxh : x < (2 : ℝ) ^ (3 * M) := by
      have h1 : (((2 : ℝ) ^ n) ^ k) ^ 3 = (2 : ℝ) ^ (3 * M) := by
        rw [h2pow, ← pow_mul, mul_comm M 3]
      linarith
    have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (3 * M) := by
      have hnat : L ≤ 2 ^ (3 * M) := by
        have h1 : L ≤ M := Nat.div_le_self M 100
        have h2 : M < 2 ^ M := Nat.lt_two_pow_self
        have h3 : 2 ^ M ≤ 2 ^ (3 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast hnat
    have hXcast : (X : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 + (L : ℝ) := by
      dsimp [X]; push_cast; ring
    have h2M_big : (5 : ℝ) ≤ (2 : ℝ) ^ (3 * M) := by
      have hnat : 5 ≤ 2 ^ (3 * M) := by
        calc
          5 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (3 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    linarith
  have hX_lt_nat : X < 16 * 2 ^ (3 * M) := by
    exact_mod_cast hX_lt
  have hsub : S ⊆ cover := by
    intro v hv
    have hv_mem := mem_filter.mp hv
    have hv_range : v < 2 * ⌊x⌋₊ + 5 := mem_range.mp (mem_filter.mp hv_mem.1).1
    have hL10 : 2 ≤ L / 10 := by dsimp [L]; omega
    have hcard2 : 1 < highCount v := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hcard2
    rcases mem_filter.mp hp₁ with ⟨hp₁_ioc, hp₁_pr, j₁, hj₁_icc, hdvd₁⟩
    rcases mem_filter.mp hp₂ with ⟨hp₂_ioc, hp₂_pr, j₂, hj₂_icc, hdvd₂⟩
    have hp₁_lo : 2 ^ (9 * M / 10) < p₁ := (mem_Ioc.mp hp₁_ioc).1
    have hp₁_hi : p₁ ≤ 2 ^ M := (mem_Ioc.mp hp₁_ioc).2
    have hp₂_lo : 2 ^ (9 * M / 10) < p₂ := (mem_Ioc.mp hp₂_ioc).1
    have hp₂_hi : p₂ ≤ 2 ^ M := (mem_Ioc.mp hp₂_ioc).2
    have hj_ne : j₁ ≠ j₂ := by
      intro hjeq
      rw [hjeq] at hdvd₁
      have hcop : Nat.Coprime (p₁ ^ 2) (p₂ ^ 2) :=
        ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hpne).pow 2 2
      have hprod_dvd : p₁ ^ 2 * p₂ ^ 2 ∣ v + j₂ := hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂
      have hj₂_pos : 1 ≤ j₂ := (mem_Icc.mp hj₂_icc).1
      have hle : p₁ ^ 2 * p₂ ^ 2 ≤ v + j₂ := Nat.le_of_dvd (by omega) hprod_dvd
      have hprod_big : 16 * 2 ^ (3 * M) ≤ p₁ ^ 2 * p₂ ^ 2 := by
        have h1 : 2 ^ (9 * M / 10) ≤ p₁ := le_of_lt hp₁_lo
        have h2 : 2 ^ (9 * M / 10) ≤ p₂ := le_of_lt hp₂_lo
        have hpow_ge : 3 * M + 4 ≤ 4 * (9 * M / 10) := by omega
        calc
          16 * 2 ^ (3 * M) = 2 ^ (3 * M + 4) := by rw [pow_add]; ring
          _ ≤ 2 ^ (4 * (9 * M / 10)) := Nat.pow_le_pow_right (by norm_num) hpow_ge
          _ = (2 ^ (9 * M / 10)) ^ 2 * (2 ^ (9 * M / 10)) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          _ ≤ p₁ ^ 2 * p₂ ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left h2 2)
      have hvj_le : v + j₂ ≤ X := by
        have hj₂_le : j₂ ≤ L := (mem_Icc.mp hj₂_icc).2
        dsimp [X]; omega
      omega
    have hpack :
        ∀ {q₁ q₂ i₁ i₂ : ℕ},
          q₁.Prime → q₂.Prime → q₁ ≠ q₂ →
          2 ^ (9 * M / 10) < q₁ → q₁ ≤ 2 ^ M →
          2 ^ (9 * M / 10) < q₂ → q₂ ≤ 2 ^ M →
          i₁ ∈ Icc 1 L → i₂ ∈ Icc 1 L → i₂ < i₁ →
          q₁ ^ 2 ∣ v + i₁ → q₂ ^ 2 ∣ v + i₂ → v ∈ cover := by
      intro q₁ q₂ i₁ i₂ hq₁ hq₂ hqne hq₁_lo hq₁_hi hq₂_lo hq₂_hi hi₁ hi₂ hilt hd₁ hd₂
      rcases hd₁ with ⟨a, ha⟩
      rcases hd₂ with ⟨b, hb⟩
      set r := Nat.log 2 q₁
      set s := Nat.log 2 q₂
      set h := i₁ - i₂
      have hq₁_lt : q₁ < 2 ^ M := prime_lt_two_pow hq₁ (by omega) hq₁_hi
      have hq₂_lt : q₂ < 2 ^ M := prime_lt_two_pow hq₂ (by omega) hq₂_hi
      have hr_lo : 9 * M / 10 ≤ r := by
        have := Nat.log_mono_right (b := 2) (le_of_lt hq₁_lo)
        rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
      have hr_hi : r < M := Nat.log_lt_of_lt_pow hq₁.ne_zero hq₁_lt
      have hs_lo : 9 * M / 10 ≤ s := by
        have := Nat.log_mono_right (b := 2) (le_of_lt hq₂_lo)
        rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
      have hs_hi : s < M := Nat.log_lt_of_lt_pow hq₂.ne_zero hq₂_lt
      have hq₁_ico : q₁ ∈ Ico (2 ^ r) (2 * 2 ^ r) := by
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hq₁.ne_zero, ?_⟩
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q₁
      have hq₂_ico : q₂ ∈ Ico (2 ^ s) (2 * 2 ^ s) := by
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hq₂.ne_zero, ?_⟩
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q₂
      have hi₁_bounds := mem_Icc.mp hi₁
      have hi₂_bounds := mem_Icc.mp hi₂
      have hh_icc : h ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have : a = 0 := by omega
        rw [this, mul_zero] at ha
        omega
      have hb_pos : 1 ≤ b := by
        by_contra hb0
        have : b = 0 := by omega
        rw [this, mul_zero] at hb
        omega
      have ha_le : a ≤ X / (2 ^ r) ^ 2 := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have h1 : (2 ^ r) ^ 2 ≤ q₁ ^ 2 := Nat.pow_le_pow_left (mem_Ico.mp hq₁_ico).1 2
        have h2 : a * (2 ^ r) ^ 2 ≤ q₁ ^ 2 * a := by
          calc
            a * (2 ^ r) ^ 2 ≤ a * q₁ ^ 2 := Nat.mul_le_mul_left a h1
            _ = q₁ ^ 2 * a := mul_comm _ _
        have h3 : v + i₁ ≤ X := by dsimp [X]; omega
        omega
      have hb_le : b ≤ X / (2 ^ s) ^ 2 := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have h1 : (2 ^ s) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (mem_Ico.mp hq₂_ico).1 2
        have h2 : b * (2 ^ s) ^ 2 ≤ q₂ ^ 2 * b := by
          calc
            b * (2 ^ s) ^ 2 ≤ b * q₂ ^ 2 := Nat.mul_le_mul_left b h1
            _ = q₂ ^ 2 * b := mul_comm _ _
        have h3 : v + i₂ ≤ X := by dsimp [X]; omega
        omega
      have heq : a * q₁ ^ 2 = b * q₂ ^ 2 + h := by
        have h1 : a * q₁ ^ 2 = v + i₁ := by rw [mul_comm, ← ha]
        have h2 : b * q₂ ^ 2 = v + i₂ := by rw [mul_comm, ← hb]
        omega
      have ht_mem : ((a, b), (q₁, q₂)) ∈ diagSet r s h := by
        refine mem_filter.mpr ⟨?_, (Nat.coprime_primes hq₁ hq₂).mpr hqne, heq⟩
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩,
          mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, mem_product.mpr ⟨hq₁_ico, hq₂_ico⟩⟩
      have hv_eq : a * q₁ ^ 2 - i₁ = v := by
        have h1 : a * q₁ ^ 2 = v + i₁ := by rw [mul_comm, ← ha]
        omega
      refine mem_biUnion.mpr ⟨r, mem_Ico.mpr ⟨hr_lo, hr_hi⟩,
        mem_biUnion.mpr ⟨s, mem_Ico.mpr ⟨hs_lo, hs_hi⟩,
          mem_biUnion.mpr ⟨h, hh_icc,
            mem_biUnion.mpr ⟨i₁, hi₁, mem_image.mpr ⟨((a, b), (q₁, q₂)), ht_mem, hv_eq⟩⟩⟩⟩⟩
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact hpack hp₂_pr hp₁_pr hpne.symm hp₂_lo hp₂_hi hp₁_lo hp₁_hi hj₂_icc hj₁_icc hlt hdvd₂ hdvd₁
    · exact hpack hp₁_pr hp₂_pr hpne hp₁_lo hp₁_hi hp₂_lo hp₂_hi hj₁_icc hj₂_icc hgt hdvd₁ hdvd₂
  calc
    S.card ≤ cover.card := card_le_card hsub
    _ ≤ ∑ r ∈ Ico (9 * M / 10) M,
          ((Ico (9 * M / 10) M).biUnion fun s =>
            (Icc 1 L).biUnion fun h =>
              (Icc 1 L).biUnion fun j =>
                (diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j).card := card_biUnion_le
    _ ≤ ∑ r ∈ Ico (9 * M / 10) M, ∑ s ∈ Ico (9 * M / 10) M, ∑ h ∈ Icc 1 L,
          L * diagQuadCount X (2 ^ r) (2 ^ s) h := by
      apply sum_le_sum
      intro r _
      refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
      refine card_biUnion_le.trans (sum_le_sum fun h _ => ?_)
      calc
        ((Icc 1 L).biUnion fun j =>
            (diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j).card
          ≤ ∑ j ∈ Icc 1 L, ((diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j).card :=
            card_biUnion_le
        _ ≤ ∑ _j ∈ Icc 1 L, (diagSet r s h).card :=
            sum_le_sum fun j _ => card_image_le
        _ = L * diagQuadCount X (2 ^ r) (2 ^ s) h := by
            rw [sum_const, Nat.card_Icc, smul_eq_mul]
            simp [diagSet, diagQuadCount]
    _ = L * ∑ r ∈ Ico (9 * M / 10) M, ∑ s ∈ Ico (9 * M / 10) M, ∑ h ∈ Icc 1 L,
          diagQuadCount X (2 ^ r) (2 ^ s) h := by
      simp_rw [mul_sum]

/-- Congruence bound: fixing coprime (u, v) leaves at most 1 + X / (U^2 * V^2) choices for a. -/
def H1 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∀ X U V h : ℕ, 1 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    (diagQuadCount X U V h : ℝ) ≤ (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V)

/-- Pell-box bound: fixing (a, b) leaves at most h^2 pairs (u, v) in a dyadic box. -/
def H2 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∀ X U V h : ℕ, 1 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    (diagQuadCount X U V h : ℝ) ≤ (h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2

/-- Critical-strip core: balanced scales U, V in [X^(29/100), X^(36/100)] and
X^(16/25) <= U * V <= X^(137/200) with logarithmic shift h <= Nat.log 2 X. -/
def H3 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 36 →
    X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 36 →
    X ^ 16 ≤ (U * V) ^ 25 → (U * V) ^ 200 ≤ X ^ 137 →
    h ≤ Nat.log 2 X →
    (diagQuadCount X U V h : ℝ) ^ 25 ≤ C * (X : ℝ) ^ 16

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 n hn
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  obtain ⟨C3, hC3, hb3⟩ := h3
  set K0 : ℝ := (2 : ℝ) ^ 100 + C3 ^ 4 + 1
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by
    dsimp [K0]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ 100 + C3 ^ 4 := by positivity
    linarith
  have hK0_pos : (0 : ℝ) < K0 := by linarith
  refine ⟨8400, K0 + 3, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx100
  intro k hk hlow hhigh
  set M := n * k
  set L := M / 100
  set X := 2 * ⌊x⌋₊ + 5 + L
  have hM : 33600 ≤ M := by dsimp [M]; nlinarith
  have h2pow : ((2 : ℝ) ^ n) ^ k = (2 : ℝ) ^ M := by
    rw [← pow_mul]
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlowM : ((2 : ℝ) ^ M) ^ 14 ≤ x ^ 5 := by rwa [← h2pow]
  have hhighM : x < ((2 : ℝ) ^ M) ^ 3 := by rwa [← h2pow]
  have hx_ge_2pow2M : (2 : ℝ) ^ (2 * M) ≤ x := by
    have hpow5 : ((2 : ℝ) ^ (2 * M)) ^ 5 ≤ x ^ 5 := by
      calc
        ((2 : ℝ) ^ (2 * M)) ^ 5 = (2 : ℝ) ^ (10 * M) := by rw [← pow_mul]; ring_nf
        _ ≤ (2 : ℝ) ^ (14 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ M) ^ 14 := by rw [← pow_mul, mul_comm M 14]
        _ ≤ x ^ 5 := hlowM
    exact (pow_le_pow_iff_left₀ (by positivity) hx_pos.le (by norm_num : 5 ≠ 0)).mp hpow5
  have hX_ge_2x : 2 * x ≤ (X : ℝ) := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hXcast : (X : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 + (L : ℝ) := by dsimp [X]; push_cast; ring
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  have hX_le_3x : (X : ℝ) ≤ 3 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hL_le : (L : ℝ) ≤ x - 5 := by
      have h1 : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M 100
      have h2 : (M : ℝ) + 5 ≤ (2 : ℝ) ^ (2 * M) := by
        have hnat : M + 5 ≤ 2 ^ (2 * M) := by
          have := Nat.lt_two_pow_self (n := M)
          have hpow : 2 ^ M * 2 ≤ 2 ^ (2 * M) := by
            calc
              2 ^ M * 2 = 2 ^ (M + 1) := by rw [pow_succ]
              _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hnat
      linarith
    have hXcast : (X : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 + (L : ℝ) := by dsimp [X]; push_cast; ring
    linarith
  have hX100 : 100 ≤ X := by
    have : (100 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge_1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hL_le_logX : L ≤ Nat.log 2 X := by
    have h2M_le_X : 2 ^ (2 * M) ≤ X := by
      have : ((2 ^ (2 * M) : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hlog := Nat.log_mono_right (b := 2) h2M_le_X
    rw [Nat.log_pow (by norm_num : 1 < 2)] at hlog
    have : L ≤ 2 * M := by dsimp [L]; omega
    omega
  have hX_lt_3pow : X ≤ 3 * 2 ^ (3 * M) := by
    have h1 : (X : ℝ) ≤ (3 * 2 ^ (3 * M) : ℕ) := by
      have h3M : ((2 : ℝ) ^ M) ^ 3 = (2 : ℝ) ^ (3 * M) := by rw [← pow_mul, mul_comm M 3]
      push_cast; linarith
    exact_mod_cast h1
  have hbound_term : ∀ r ∈ Ico (9 * M / 10) M, ∀ s ∈ Ico (9 * M / 10) M, ∀ h ∈ Icc 1 L,
      (diagQuadCount X (2 ^ r) (2 ^ s) h : ℝ) ^ 100 ≤
        K0 * (M : ℝ) ^ 200 * (X : ℝ) ^ 64 := by
    intro r hr s hs h hh
    set U := 2 ^ r
    set V := 2 ^ s
    have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
    have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by norm_num)
    have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
    have hhL : h ≤ L := (mem_Icc.mp hh).2
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
    have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
    have hU_lo : X ^ 29 ≤ U ^ 100 := by
      have h3_29 : 3 ^ 29 ≤ 2 ^ 47 := by norm_num
      have hexp : 47 + 87 * M ≤ 100 * r := by
        have hrlo := (mem_Ico.mp hr).1
        omega
      calc
        X ^ 29 ≤ (3 * 2 ^ (3 * M)) ^ 29 := Nat.pow_le_pow_left hX_lt_3pow 29
        _ = 3 ^ 29 * 2 ^ (87 * M) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ 47 * 2 ^ (87 * M) := Nat.mul_le_mul_right _ h3_29
        _ = 2 ^ (47 + 87 * M) := by rw [← pow_add]
        _ ≤ 2 ^ (100 * r) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = U ^ 100 := by dsimp [U]; rw [← pow_mul, mul_comm r 100]
    have hV_lo : X ^ 29 ≤ V ^ 100 := by
      have h3_29 : 3 ^ 29 ≤ 2 ^ 47 := by norm_num
      have hexp : 47 + 87 * M ≤ 100 * s := by
        have hslo := (mem_Ico.mp hs).1
        omega
      calc
        X ^ 29 ≤ (3 * 2 ^ (3 * M)) ^ 29 := Nat.pow_le_pow_left hX_lt_3pow 29
        _ = 3 ^ 29 * 2 ^ (87 * M) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ 47 * 2 ^ (87 * M) := Nat.mul_le_mul_right _ h3_29
        _ = 2 ^ (47 + 87 * M) := by rw [← pow_add]
        _ ≤ 2 ^ (100 * s) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = V ^ 100 := by dsimp [V]; rw [← pow_mul, mul_comm s 100]
    have hU_hi : U ^ 100 ≤ X ^ 36 := by
      have h5 : (U ^ 100 : ℝ) ^ 5 ≤ (X ^ 36 : ℝ) ^ 5 := by
        have hrhi : r ≤ M := le_of_lt (mem_Ico.mp hr).2
        have hUle : (U : ℝ) ≤ (2 : ℝ) ^ M := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hrhi
        calc
          (U ^ 100 : ℝ) ^ 5 ≤ (((2 : ℝ) ^ M) ^ 100) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hUle 100) 5
          _ = (2 : ℝ) ^ (500 * M) := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ ≤ (2 : ℝ) ^ (504 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = (((2 : ℝ) ^ M) ^ 14) ^ 36 := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ ≤ (x ^ 5) ^ 36 := pow_le_pow_left₀ (by positivity) hlowM 36
          _ = (x ^ 36) ^ 5 := by rw [← pow_mul, ← pow_mul]
          _ ≤ ((X : ℝ) ^ 36) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx_pos.le (by linarith) 36) 5
      have hR : (U ^ 100 : ℝ) ≤ (X ^ 36 : ℝ) :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp h5
      exact_mod_cast hR
    have hV_hi : V ^ 100 ≤ X ^ 36 := by
      have h5 : (V ^ 100 : ℝ) ^ 5 ≤ (X ^ 36 : ℝ) ^ 5 := by
        have hshi : s ≤ M := le_of_lt (mem_Ico.mp hs).2
        have hVle : (V : ℝ) ≤ (2 : ℝ) ^ M := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hshi
        calc
          (V ^ 100 : ℝ) ^ 5 ≤ (((2 : ℝ) ^ M) ^ 100) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hVle 100) 5
          _ = (2 : ℝ) ^ (500 * M) := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ ≤ (2 : ℝ) ^ (504 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = (((2 : ℝ) ^ M) ^ 14) ^ 36 := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ ≤ (x ^ 5) ^ 36 := pow_le_pow_left₀ (by positivity) hlowM 36
          _ = (x ^ 36) ^ 5 := by rw [← pow_mul, ← pow_mul]
          _ ≤ ((X : ℝ) ^ 36) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx_pos.le (by linarith) 36) 5
      have hR : (V ^ 100 : ℝ) ≤ (X ^ 36 : ℝ) :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp h5
      exact_mod_cast hR
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hM200_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 200 := one_le_pow₀ hMge1
    by_cases hlo : X ^ 16 ≤ (U * V) ^ 25
    · by_cases hhi : (U * V) ^ 200 ≤ X ^ 137
      · have hb := hb3 X U V h hX100 hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hlo hhi (le_trans hhL hL_le_logX)
        calc
          (diagQuadCount X U V h : ℝ) ^ 100
            = ((diagQuadCount X U V h : ℝ) ^ 25) ^ 4 := by rw [← pow_mul]
          _ ≤ (C3 * (X : ℝ) ^ 16) ^ 4 := pow_le_pow_left₀ (by positivity) hb 4
          _ = C3 ^ 4 * (X : ℝ) ^ 64 := by rw [mul_pow, ← pow_mul]
          _ ≤ K0 * (M : ℝ) ^ 200 * (X : ℝ) ^ 64 := by
            have hC4 : C3 ^ 4 ≤ K0 := by
              dsimp [K0]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 100 by positivity]
            have h1 : C3 ^ 4 ≤ K0 * (M : ℝ) ^ 200 :=
              le_trans hC4 (le_mul_of_one_le_right hK0_pos.le hM200_ge1)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      · have hgt : X ^ 137 ≤ (U * V) ^ 200 := le_of_lt (Nat.lt_of_not_ge hhi)
        have hgtR : (X : ℝ) ^ 137 ≤ ((U : ℝ) * V) ^ 200 := by exact_mod_cast hgt
        have hb := h2 X U V h (by omega) hU1 hV1 hh1
        have hdiv : ((X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2) ^ 100 ≤ (X : ℝ) ^ 63 := by
          rw [div_pow, ← pow_mul, ← pow_mul, div_le_iff₀ (by positivity)]
          calc
            (X : ℝ) ^ 200 = (X : ℝ) ^ 63 * (X : ℝ) ^ 137 := by rw [← pow_add]
            _ ≤ (X : ℝ) ^ 63 * ((U : ℝ) * V) ^ 200 :=
              mul_le_mul_of_nonneg_left hgtR (by positivity)
        have hhM : (h : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_trans hhL (Nat.div_le_self M 100)
        calc
          (diagQuadCount X U V h : ℝ) ^ 100
            ≤ ((h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2) ^ 100 :=
              pow_le_pow_left₀ (by positivity) hb 100
          _ = (h : ℝ) ^ 200 * ((X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2) ^ 100 := by
              rw [mul_div_assoc, mul_pow, ← pow_mul]
          _ ≤ (M : ℝ) ^ 200 * (X : ℝ) ^ 63 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hhM 200) hdiv (by positivity) (by positivity)
          _ ≤ K0 * (M : ℝ) ^ 200 * (X : ℝ) ^ 64 := by
              have hX63 : (X : ℝ) ^ 63 ≤ (X : ℝ) ^ 64 := pow_le_pow_right₀ hX_ge_1 (by norm_num)
              have h1 : (M : ℝ) ^ 200 ≤ K0 * (M : ℝ) ^ 200 :=
                le_mul_of_one_le_left (by positivity) hK0_ge1
              exact mul_le_mul h1 hX63 (by positivity) (by positivity)
    · have hlt : (U * V) ^ 25 ≤ X ^ 16 := le_of_lt (Nat.lt_of_not_ge hlo)
      have hUV100 : ((U : ℝ) * V) ^ 100 ≤ (X : ℝ) ^ 64 := by
        have hnat : (U * V) ^ 100 ≤ X ^ 64 := by
          calc
            (U * V) ^ 100 = ((U * V) ^ 25) ^ 4 := by rw [← pow_mul]
            _ ≤ (X ^ 16) ^ 4 := Nat.pow_le_pow_left hlt 4
            _ = X ^ 64 := by rw [← pow_mul]
        exact_mod_cast hnat
      have hUV58 : (X : ℝ) ^ 58 ≤ ((U : ℝ) * V) ^ 100 := by
        have hnat : X ^ 58 ≤ (U * V) ^ 100 := by
          calc
            X ^ 58 = X ^ 29 * X ^ 29 := by rw [← pow_add]
            _ ≤ U ^ 100 * V ^ 100 := Nat.mul_le_mul hU_lo hV_lo
            _ = (U * V) ^ 100 := by rw [mul_pow]
        exact_mod_cast hnat
      have hXUV100 : ((X : ℝ) / ((U : ℝ) * V)) ^ 100 ≤ (X : ℝ) ^ 64 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        calc
          (X : ℝ) ^ 100 = (X : ℝ) ^ 42 * (X : ℝ) ^ 58 := by rw [← pow_add]
          _ ≤ (X : ℝ) ^ 64 * ((U : ℝ) * V) ^ 100 :=
            mul_le_mul (pow_le_pow_right₀ hX_ge_1 (by norm_num)) hUV58 (by positivity) (by positivity)
      have hb := h1 X U V h (by omega) hU1 hV1 hh1
      set m := max ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V))
      have hm_le : (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V) ≤ 2 * m := by
        linarith [le_max_left ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V)),
          le_max_right ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V))]
      have hm100 : m ^ 100 ≤ (X : ℝ) ^ 64 := by
        rcases max_choice ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V)) with hm | hm
        · dsimp [m]; rw [hm]; exact hUV100
        · dsimp [m]; rw [hm]; exact hXUV100
      calc
        (diagQuadCount X U V h : ℝ) ^ 100
          ≤ (2 * m) ^ 100 := pow_le_pow_left₀ (by positivity) (hb.trans hm_le) 100
        _ = (2 : ℝ) ^ 100 * m ^ 100 := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ 100 * (X : ℝ) ^ 64 := mul_le_mul_of_nonneg_left hm100 (by positivity)
        _ ≤ K0 * (M : ℝ) ^ 200 * (X : ℝ) ^ 64 := by
          have h2le : (2 : ℝ) ^ 100 ≤ K0 := by
            dsimp [K0]; linarith [show (0 : ℝ) ≤ C3 ^ 4 by positivity]
          have h1 : (2 : ℝ) ^ 100 ≤ K0 * (M : ℝ) ^ 200 :=
            le_trans h2le (le_mul_of_one_le_right hK0_pos.le hM200_ge1)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
  set S := ((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)).filter fun v =>
      (M / 100) / 10 ≤ ((Ioc (2 ^ (9 * M / 10)) (2 ^ M)).filter fun p =>
        p.Prime ∧ ∃ j ∈ Icc 1 (M / 100), p ^ 2 ∣ v + j).card
  have hS_nat := card_filter_highCount_le n k x hx100 hM hhigh
  set T := (Ico (9 * M / 10) M) ×ˢ ((Ico (9 * M / 10) M) ×ˢ (Icc 1 L))
  have hT_card : (T.card : ℝ) ≤ (M : ℝ) ^ 3 := by
    have hnat : T.card ≤ M ^ 3 := by
      rw [card_product, card_product, Nat.card_Ico, Nat.card_Icc]
      have h1 : M - 9 * M / 10 ≤ M := Nat.sub_le M _
      have h2 : L + 1 - 1 ≤ M := by dsimp [L]; omega
      calc
        (M - 9 * M / 10) * ((M - 9 * M / 10) * (L + 1 - 1))
          ≤ M * (M * M) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
        _ = M ^ 3 := by ring
    exact_mod_cast hnat
  have hS_sum : (S.card : ℝ) ≤ (L : ℝ) * ∑ t ∈ T, (diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 : ℝ) := by
    have hsum_eq :
        ∑ t ∈ T, diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 =
          ∑ r ∈ Ico (9 * M / 10) M, ∑ s ∈ Ico (9 * M / 10) M, ∑ h ∈ Icc 1 L,
            diagQuadCount X (2 ^ r) (2 ^ s) h := by
      dsimp [T]
      rw [sum_product]
      apply sum_congr rfl
      intro r _
      rw [sum_product]
    have hnat : S.card ≤ L * ∑ t ∈ T, diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 := by
      rw [hsum_eq]; exact hS_nat
    exact_mod_cast hnat
  have hS100 : (S.card : ℝ) ^ 100 ≤ K0 * (M : ℝ) ^ 600 * (X : ℝ) ^ 64 := by
    by_cases hTne : T.Nonempty
    · obtain ⟨t0, ht0_mem, ht0_max⟩ :=
        T.exists_max_image (fun t => (diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 : ℝ)) hTne
      have hsum_le :
          ∑ t ∈ T, (diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 : ℝ) ≤
            (T.card : ℝ) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by
        calc
          _ ≤ ∑ _t ∈ T, (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) :=
            sum_le_sum fun t ht => ht0_max t ht
          _ = (T.card : ℝ) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
      have hL_le_M : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M 100
      have hS_le : (S.card : ℝ) ≤ (M : ℝ) ^ 4 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by
        calc
          (S.card : ℝ) ≤ (L : ℝ) * ((T.card : ℝ) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ)) :=
            hS_sum.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          _ = ((L : ℝ) * (T.card : ℝ)) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by ring
          _ ≤ ((M : ℝ) * (M : ℝ) ^ 3) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hL_le_M hT_card (by positivity) (by positivity)) (by positivity)
          _ = (M : ℝ) ^ 4 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by ring
      rcases mem_product.mp ht0_mem with ⟨hr0, hsh0⟩
      rcases mem_product.mp hsh0 with ⟨hs0, hh0⟩
      have hmax100 := hbound_term t0.1 hr0 t0.2.1 hs0 t0.2.2 hh0
      calc
        (S.card : ℝ) ^ 100
          ≤ ((M : ℝ) ^ 4 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ)) ^ 100 :=
            pow_le_pow_left₀ (by positivity) hS_le 100
        _ = (M : ℝ) ^ 400 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) ^ 100 := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (M : ℝ) ^ 400 * (K0 * (M : ℝ) ^ 200 * (X : ℝ) ^ 64) :=
            mul_le_mul_of_nonneg_left hmax100 (by positivity)
        _ = K0 * (M : ℝ) ^ 600 * (X : ℝ) ^ 64 := by
            have hM600 : (M : ℝ) ^ 400 * (M : ℝ) ^ 200 = (M : ℝ) ^ 600 := by rw [← pow_add]
            calc
              (M : ℝ) ^ 400 * (K0 * (M : ℝ) ^ 200 * (X : ℝ) ^ 64)
                = K0 * ((M : ℝ) ^ 400 * (M : ℝ) ^ 200) * (X : ℝ) ^ 64 := by ac_rfl
              _ = K0 * (M : ℝ) ^ 600 * (X : ℝ) ^ 64 := by rw [hM600]
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne, sum_empty, mul_zero] at hS_sum
      have hS0 : (S.card : ℝ) = 0 := le_antisymm hS_sum (Nat.cast_nonneg _)
      rw [hS0, zero_pow (by norm_num)]
      positivity
  have hM8400 : (M : ℝ) ^ 8400 ≤ x ^ 4 := by
    have hM2100 : (M : ℝ) ^ 2100 ≤ x := by
      have h1 : (M : ℝ) ^ 2100 ≤ (2 : ℝ) ^ M := by exact_mod_cast pow_2100_le_two_pow M hM
      have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc
      (M : ℝ) ^ 8400 = ((M : ℝ) ^ 2100) ^ 4 := by rw [← pow_mul]
      _ ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hM2100 4
  have h1400 : (((2 : ℝ) ^ n) ^ k * (S.card : ℝ)) ^ 1400 ≤ ((K0 + 3) * x) ^ 1400 := by
    have hK0_nn : (0 : ℝ) ≤ K0 := hK0_pos.le
    have hK3_ge1 : (1 : ℝ) ≤ K0 + 3 := by linarith only [hK0_ge1]
    have hK0_le_K3 : K0 ≤ K0 + 3 := by linarith only [hK0_ge1]
    have h3_le_K3 : (3 : ℝ) ≤ K0 + 3 := by linarith only [hK0_ge1]
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
    have hstep1 : (((2 : ℝ) ^ n) ^ k * (S.card : ℝ)) ^ 1400 =
        ((((2 : ℝ) ^ n) ^ k) ^ 14) ^ 100 * ((S.card : ℝ) ^ 100) ^ 14 := by
      rw [mul_pow, ← pow_mul (((2 : ℝ) ^ n) ^ k) 14 100, ← pow_mul (S.card : ℝ) 100 14]
    have hstep2 : (x ^ 5) ^ 100 * (K0 * (M : ℝ) ^ 600 * (X : ℝ) ^ 64) ^ 14 =
        x ^ 500 * K0 ^ 14 * (M : ℝ) ^ 8400 * (X : ℝ) ^ 896 := by
      rw [mul_pow, mul_pow, ← pow_mul x 5 100, ← pow_mul (M : ℝ) 600 14, ← pow_mul (X : ℝ) 64 14]
      rw [show 5 * 100 = 500 by rfl, show 600 * 14 = 8400 by rfl, show 64 * 14 = 896 by rfl]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    have hstep3 : x ^ 500 * K0 ^ 14 * x ^ 4 * (3 * x) ^ 896 =
        (K0 ^ 14 * (3 : ℝ) ^ 896) * x ^ 1400 := by
      rw [mul_pow]
      have hx_exp : x ^ 500 * x ^ 4 * x ^ 896 = x ^ 1400 := by
        rw [← pow_add, ← pow_add]
      calc
        x ^ 500 * K0 ^ 14 * x ^ 4 * ((3 : ℝ) ^ 896 * x ^ 896)
          = (K0 ^ 14 * (3 : ℝ) ^ 896) * (x ^ 500 * x ^ 4 * x ^ 896) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (K0 ^ 14 * (3 : ℝ) ^ 896) * x ^ 1400 := by rw [hx_exp]
    have hconst : K0 ^ 14 * (3 : ℝ) ^ 896 ≤ (K0 + 3) ^ 1400 := by
      have h14 : K0 ^ 14 ≤ (K0 + 3) ^ 14 := pow_le_pow_left₀ hK0_nn hK0_le_K3 14
      have h896 : (3 : ℝ) ^ 896 ≤ (K0 + 3) ^ 896 := pow_le_pow_left₀ (by norm_num) h3_le_K3 896
      have h910 : (K0 + 3) ^ 910 ≤ (K0 + 3) ^ 1400 := pow_le_pow_right₀ hK3_ge1 (by norm_num)
      calc
        K0 ^ 14 * (3 : ℝ) ^ 896 ≤ (K0 + 3) ^ 14 * (K0 + 3) ^ 896 :=
          mul_le_mul h14 h896 (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith only [hK3_ge1]) _)
        _ = (K0 + 3) ^ 910 := by rw [← pow_add]
        _ ≤ (K0 + 3) ^ 1400 := h910
    calc
      (((2 : ℝ) ^ n) ^ k * (S.card : ℝ)) ^ 1400
        = ((((2 : ℝ) ^ n) ^ k) ^ 14) ^ 100 * ((S.card : ℝ) ^ 100) ^ 14 := hstep1
      _ ≤ (x ^ 5) ^ 100 * (K0 * (M : ℝ) ^ 600 * (X : ℝ) ^ 64) ^ 14 :=
          mul_le_mul (pow_le_pow_left₀ (pow_nonneg (by rw [h2pow]; exact h2M_pos.le) 14) hlow 100)
            (pow_le_pow_left₀ (pow_nonneg hS_nn 100) hS100 14)
            (pow_nonneg (pow_nonneg hS_nn 100) 14)
            (pow_nonneg (pow_nonneg hx_pos.le 5) 100)
      _ = x ^ 500 * K0 ^ 14 * (M : ℝ) ^ 8400 * (X : ℝ) ^ 896 := hstep2
      _ ≤ x ^ 500 * K0 ^ 14 * x ^ 4 * (3 * x) ^ 896 := by
          have h1 : x ^ 500 * K0 ^ 14 * (M : ℝ) ^ 8400 ≤ x ^ 500 * K0 ^ 14 * x ^ 4 :=
            mul_le_mul_of_nonneg_left hM8400
              (mul_nonneg (pow_nonneg hx_pos.le 500) (pow_nonneg hK0_nn 14))
          exact mul_le_mul h1 (pow_le_pow_left₀ hX_nn hX_le_3x 896)
            (pow_nonneg hX_nn 896)
            (mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le 500) (pow_nonneg hK0_nn 14))
              (pow_nonneg hx_pos.le 4))
      _ = (K0 ^ 14 * (3 : ℝ) ^ 896) * x ^ 1400 := hstep3
      _ ≤ (K0 + 3) ^ 1400 * x ^ 1400 :=
          mul_le_mul_of_nonneg_right hconst (pow_nonneg hx_pos.le 1400)
      _ = ((K0 + 3) * x) ^ 1400 := by rw [mul_pow]
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by rw [h2pow]; exact h2M_pos.le) (Nat.cast_nonneg _))
    (mul_nonneg (by linarith only [hK0_ge1]) hx_pos.le) (by norm_num : 1400 ≠ 0)).mp h1400

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
