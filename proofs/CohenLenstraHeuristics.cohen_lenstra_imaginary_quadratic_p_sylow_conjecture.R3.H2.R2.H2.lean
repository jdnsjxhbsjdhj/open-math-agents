import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H2_R2
import Mathlib

-- Proof of CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R3.H2.R2.H2
-- Credit: @longvvy

/-!
Proof of `CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R3.H2.R2.H2`:
finite factorial-moment identity for the Cohen–Lenstra nullity distribution.

Set `q = (p : ℝ)⁻¹` and `η m = ∏ i ∈ range m, (1 - q ^ (i + 1)) > 0`. For `s < t` the falling
`p`-factorial `∏ i ∈ range t, (p ^ s - p ^ i)` vanishes, while for `s ≥ t` it equals
`p ^ (s * t) * η s / η (s - t)`. Dividing both sides by `η r / η (r - t)` and shifting `s = k + t`
with `n = r - t` reduces the identity to
  `S n t := ∑ k ∈ range (n + 1), q ^ (k * (k + t)) * (η n / (η k * η (n - k))) * (η (n + t) / η (k + t)) = 1`.
Applying the `q`-Pascal identity `C_q(n + 1, k) = q ^ k * C_q(n, k) + C_q(n, k - 1)` and
`1 / η (k + t) = (1 - q ^ (k + t + 1)) / η (k + t + 1)` telescopes `S (n + 1) t` identically
into `S n (t + 1)`, so induction on `n` (uniformly in `t`) gives `S n t = 1`.
-/

open Finset

private noncomputable def etaQ (q : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - q ^ (i + 1))

private lemma etaQ_zero (q : ℝ) : etaQ q 0 = 1 := by
  simp [etaQ]

private lemma etaQ_succ (q : ℝ) (m : ℕ) : etaQ q (m + 1) = etaQ q m * (1 - q ^ (m + 1)) := by
  simp [etaQ, Finset.prod_range_succ]

private lemma etaQ_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) : 0 < etaQ q m := by
  unfold etaQ
  refine Finset.prod_pos fun i _ => ?_
  have hpow : q ^ (i + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero i)
  linarith

private lemma etaQ_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) : etaQ q m ≠ 0 :=
  (etaQ_pos hq0 hq1 m).ne'

private noncomputable def qBinom (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then etaQ q n / (etaQ q k * etaQ q (n - k)) else 0

private lemma qBinom_pascal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k : ℕ) (hk : k ≤ n + 1) :
    qBinom q (n + 1) k = q ^ k * qBinom q n k + (if k = 0 then 0 else qBinom q n (k - 1)) := by
  have hne : ∀ m, etaQ q m ≠ 0 := etaQ_ne_zero hq0 hq1
  by_cases hk0 : k = 0
  · subst hk0
    simp [qBinom, etaQ_zero, div_self (hne _)]
  · by_cases hkn : k = n + 1
    · subst hkn
      have hnot : ¬ n + 1 ≤ n := by omega
      simp [qBinom, hnot, etaQ_zero, div_self (hne _)]
    · have hk_le : k ≤ n := by omega
      have hkm_le : k - 1 ≤ n := by omega
      have h1 : n + 1 - k = (n - k) + 1 := by omega
      have h2 : k = (k - 1) + 1 := by omega
      have h3 : n - (k - 1) = n + 1 - k := by omega
      simp only [qBinom, hk, hk_le, hkm_le, hk0, ↓reduceIte]
      rw [h3, etaQ_succ q n]
      have hsub1 : etaQ q (n + 1 - k) = etaQ q (n - k) * (1 - q ^ (n + 1 - k)) := by
        rw [h1, etaQ_succ]
      have hsub2 : etaQ q k = etaQ q (k - 1) * (1 - q ^ k) := by
        conv_lhs => rw [h2]
        rw [etaQ_succ, ← h2]
      have hpow_add : q ^ k * q ^ (n + 1 - k) = q ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hne1 : etaQ q (k - 1) ≠ 0 := hne _
      have hne2 : etaQ q (n - k) ≠ 0 := hne _
      have hne3 : 1 - q ^ k ≠ 0 := by
        have : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 hk0
        linarith
      have hne4 : 1 - q ^ (n + 1 - k) ≠ 0 := by
        have : q ^ (n + 1 - k) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        linarith
      rw [hsub1, hsub2]
      field_simp [hne1, hne2, hne3, hne4]
      linear_combination etaQ q n * hpow_add

private lemma q_moment_sum_eq_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n t : ℕ,
      ∑ k ∈ range (n + 1), q ^ (k * (k + t)) * qBinom q n k * (etaQ q (n + t) / etaQ q (k + t)) = 1 := by
  intro n
  induction n with
  | zero =>
    intro t
    have hne := etaQ_ne_zero hq0 hq1 t
    simp [qBinom, etaQ_zero, div_self hne]
  | succ n ih =>
    intro t
    have hne : ∀ m, etaQ q m ≠ 0 := etaQ_ne_zero hq0 hq1
    have hsplit :
        ∑ k ∈ range (n + 2),
          q ^ (k * (k + t)) * qBinom q (n + 1) k * (etaQ q (n + 1 + t) / etaQ q (k + t)) =
        (∑ k ∈ range (n + 2),
          q ^ (k * (k + t)) * (q ^ k * qBinom q n k) * (etaQ q (n + 1 + t) / etaQ q (k + t))) +
        (∑ k ∈ range (n + 2),
          q ^ (k * (k + t)) * (if k = 0 then 0 else qBinom q n (k - 1)) *
            (etaQ q (n + 1 + t) / etaQ q (k + t))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [qBinom_pascal hq0 hq1 n k hk_le]
      ring
    rw [hsplit]
    have hsum1 :
        ∑ k ∈ range (n + 2),
          q ^ (k * (k + t)) * (q ^ k * qBinom q n k) * (etaQ q (n + 1 + t) / etaQ q (k + t)) =
        (∑ k ∈ range (n + 1),
          q ^ (k * (k + (t + 1))) * qBinom q n k * (etaQ q (n + (t + 1)) / etaQ q (k + (t + 1)))) -
        (∑ k ∈ range (n + 1),
          q ^ ((k + 1) * (k + 1 + t)) * qBinom q n k * (etaQ q (n + 1 + t) / etaQ q (k + 1 + t))) := by
      rw [Finset.sum_range_succ]
      have hlast : qBinom q n (n + 1) = 0 := by simp [qBinom]
      rw [hlast, mul_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnt : n + (t + 1) = n + 1 + t := by omega
      have hkt : k + (t + 1) = k + 1 + t := by omega
      have hkt' : k + 1 + t = (k + t) + 1 := by omega
      have heta_rel :
          etaQ q (n + 1 + t) / etaQ q (k + t) =
            (1 - q ^ (k + 1 + t)) * (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)) := by
        rw [hkt', etaQ_succ]
        have h1 : etaQ q (k + t) ≠ 0 := hne _
        have h2 : 1 - q ^ (k + t + 1) ≠ 0 := by
          have : q ^ (k + t + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
          linarith
        field_simp [h1, h2]
      rw [hnt, hkt, heta_rel]
      have hp1 : q ^ (k * (k + t)) * q ^ k = q ^ (k * (k + 1 + t)) := by
        rw [← pow_add]
        congr 1
        ring
      have hp2 : q ^ (k * (k + 1 + t)) * q ^ (k + 1 + t) = q ^ ((k + 1) * (k + 1 + t)) := by
        rw [← pow_add]
        congr 1
        ring
      calc
        q ^ (k * (k + t)) * (q ^ k * qBinom q n k) *
            ((1 - q ^ (k + 1 + t)) * (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)))
            = (q ^ (k * (k + t)) * q ^ k) * (1 - q ^ (k + 1 + t)) * qBinom q n k *
                (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)) := by ring
        _ = (q ^ (k * (k + 1 + t)) - q ^ (k * (k + 1 + t)) * q ^ (k + 1 + t)) * qBinom q n k *
              (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)) := by rw [hp1]; ring
        _ = q ^ (k * (k + 1 + t)) * qBinom q n k * (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)) -
            q ^ ((k + 1) * (k + 1 + t)) * qBinom q n k * (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)) := by
              rw [hp2]; ring
    have hsum2 :
        ∑ k ∈ range (n + 2),
          q ^ (k * (k + t)) * (if k = 0 then 0 else qBinom q n (k - 1)) *
            (etaQ q (n + 1 + t) / etaQ q (k + t)) =
        ∑ k ∈ range (n + 1),
          q ^ ((k + 1) * (k + 1 + t)) * qBinom q n k * (etaQ q (n + 1 + t) / etaQ q (k + 1 + t)) := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, sub_add_cancel]
    exact ih (t + 1)

private lemma falling_pow_eq_eta {p : ℝ} (hp : 1 < p) (s t : ℕ) (hts : t ≤ s) :
    (∏ i ∈ range t, (p ^ s - p ^ i)) = p ^ (s * t) * (etaQ p⁻¹ s / etaQ p⁻¹ (s - t)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p⁻¹ := inv_pos.mpr hp0
  have hq1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hne : ∀ m, etaQ p⁻¹ m ≠ 0 := etaQ_ne_zero hq0 hq1
  have hprod_factor :
      ∏ i ∈ range t, (p ^ s - p ^ i) =
        p ^ (s * t) * ∏ i ∈ range t, (1 - (p⁻¹) ^ (s - i)) := by
    have hps : p ^ (s * t) = ∏ _i ∈ range t, p ^ s := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hps, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have his : i < s := lt_of_lt_of_le (Finset.mem_range.mp hi) hts
    have hpow : p ^ s * (p⁻¹) ^ (s - i) = p ^ i := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hp0.ne'), ← pow_add]
      congr 1
      omega
    rw [mul_sub, mul_one, hpow]
  rw [hprod_factor]
  congr 1
  have heta_split : etaQ p⁻¹ s = etaQ p⁻¹ (s - t) * ∏ i ∈ range t, (1 - (p⁻¹) ^ (s - i)) := by
    have hrec : ∀ d : ℕ, d ≤ s →
        etaQ p⁻¹ s = etaQ p⁻¹ (s - d) * ∏ i ∈ range d, (1 - (p⁻¹) ^ (s - i)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hd' : d ≤ s := by omega
        have hsd : s - d = (s - (d + 1)) + 1 := by omega
        rw [ih hd', Finset.prod_range_succ, hsd, etaQ_succ]
        have h1 : s - (d + 1) + 1 = s - d := by omega
        rw [h1]
        ring
    exact hrec t hts
  rw [heta_split, mul_div_cancel_left₀ _ (hne (s - t))]

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H2_R2.H2 := by
  intro p hp_fact _hp2 r t htr
  have hp_prime : p.Prime := hp_fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp0
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hne : ∀ m, etaQ (p : ℝ)⁻¹ m ≠ 0 := etaQ_ne_zero hq0 hq1
  have heta_eq : ∀ m, (∏ i ∈ range m, (1 - 1 / (p : ℝ) ^ (i + 1))) = etaQ (p : ℝ)⁻¹ m := by
    intro m
    unfold etaQ
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [one_div, inv_pow]
  dsimp only
  simp_rw [heta_eq]
  rw [falling_pow_eq_eta hp1 r t htr, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0.ne')]
  have hzero_lt : ∀ s ∈ range t,
      (∏ i ∈ range t, ((p : ℝ) ^ s - (p : ℝ) ^ i)) *
        (etaQ (p : ℝ)⁻¹ r ^ 2 / ((p : ℝ) ^ (s * s) * etaQ (p : ℝ)⁻¹ s ^ 2 * etaQ (p : ℝ)⁻¹ (r - s))) = 0 := by
    intro s hs
    have hst : s < t := Finset.mem_range.mp hs
    have hprod0 : ∏ i ∈ range t, ((p : ℝ) ^ s - (p : ℝ) ^ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hst) (sub_self _)
    rw [hprod0, zero_mul]
  let n : ℕ := r - t
  have hr_eq : r = t + n := by omega
  have hsum_shift :
      ∑ s ∈ range (r + 1),
        (∏ i ∈ range t, ((p : ℝ) ^ s - (p : ℝ) ^ i)) *
          (etaQ (p : ℝ)⁻¹ r ^ 2 / ((p : ℝ) ^ (s * s) * etaQ (p : ℝ)⁻¹ s ^ 2 * etaQ (p : ℝ)⁻¹ (r - s))) =
      ∑ k ∈ range (n + 1),
        (∏ i ∈ range t, ((p : ℝ) ^ (t + k) - (p : ℝ) ^ i)) *
          (etaQ (p : ℝ)⁻¹ r ^ 2 /
            ((p : ℝ) ^ ((t + k) * (t + k)) * etaQ (p : ℝ)⁻¹ (t + k) ^ 2 * etaQ (p : ℝ)⁻¹ (r - (t + k)))) := by
    have hr1 : r + 1 = t + (n + 1) := by omega
    rw [hr1, Finset.sum_range_add]
    rw [Finset.sum_eq_zero hzero_lt, zero_add]
  rw [hsum_shift]
  have hterm : ∀ k ∈ range (n + 1),
      (∏ i ∈ range t, ((p : ℝ) ^ (t + k) - (p : ℝ) ^ i)) *
        (etaQ (p : ℝ)⁻¹ r ^ 2 /
          ((p : ℝ) ^ ((t + k) * (t + k)) * etaQ (p : ℝ)⁻¹ (t + k) ^ 2 * etaQ (p : ℝ)⁻¹ (r - (t + k)))) =
      (etaQ (p : ℝ)⁻¹ r / etaQ (p : ℝ)⁻¹ n) *
        (((p : ℝ)⁻¹) ^ (k * (k + t)) * qBinom (p : ℝ)⁻¹ n k *
          (etaQ (p : ℝ)⁻¹ (n + t) / etaQ (p : ℝ)⁻¹ (k + t))) := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [falling_pow_eq_eta hp1 (t + k) t (by omega)]
    have htk_sub : t + k - t = k := by omega
    have hr_sub : r - (t + k) = n - k := by omega
    have hnt_eq : n + t = r := by omega
    have hkt_eq : k + t = t + k := by omega
    rw [htk_sub, hr_sub, hnt_eq, hkt_eq]
    simp only [qBinom, hkn, ↓reduceIte]
    have hpow_rel : (p : ℝ) ^ ((t + k) * (t + k)) = (p : ℝ) ^ ((t + k) * t) * (p : ℝ) ^ (k * (t + k)) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hpow_rel, inv_pow]
    have h1 : etaQ (p : ℝ)⁻¹ r ≠ 0 := hne _
    have h2 : etaQ (p : ℝ)⁻¹ n ≠ 0 := hne _
    have h3 : etaQ (p : ℝ)⁻¹ k ≠ 0 := hne _
    have h4 : etaQ (p : ℝ)⁻¹ (t + k) ≠ 0 := hne _
    have h5 : etaQ (p : ℝ)⁻¹ (n - k) ≠ 0 := hne _
    have h6 : (p : ℝ) ^ ((t + k) * t) ≠ 0 := pow_ne_zero _ hp0.ne'
    have h7 : (p : ℝ) ^ (k * (t + k)) ≠ 0 := pow_ne_zero _ hp0.ne'
    field_simp [h1, h2, h3, h4, h5, h6, h7]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, q_moment_sum_eq_one hq0 hq1 n t, mul_one]
