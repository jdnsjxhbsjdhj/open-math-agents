import OMAReductions.R_mo_429783_R2_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof of `mo-429783.R2.H2.R1.H2`:
From the prime-gap second-moment bound `∑_{k < π(n)} (p_{k+1} - p_k)^2 = o(n^{5/4})`,
deduce that almost all `x ∈ [1, n]` have a prime in `(x, x + ⌊x^{1/4}⌋]`.
-/

namespace OMA.P_mo_429783_R2_H2_R1_H2

open Finset Filter Topology

private lemma nth_prime_le_and_lt {x : ℕ} (hx : 2 ≤ x) :
    let k := Nat.primeCounting x - 1
    k < Nat.primeCounting x ∧
    k.nth Nat.Prime ≤ x ∧
    x < (k + 1).nth Nat.Prime := by
  have hpc_pos : 1 ≤ Nat.primeCounting x := by
    rw [Nat.primeCounting, Nat.primeCounting']
    have h2 : 2 ∈ (Finset.range (x + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_pos.mpr ⟨2, h2⟩
  set k := Nat.primeCounting x - 1
  have hk_lt : k < Nat.primeCounting x := by omega
  have hcount_eq : Nat.count Nat.Prime (x + 1) = k + 1 := by
    rw [← Nat.primeCounting', ← Nat.primeCounting]
    omega
  have hle : k.nth Nat.Prime ≤ x := by
    have hlt_succ : k.nth Nat.Prime < x + 1 := by
      have h1 : k < Nat.count Nat.Prime (x + 1) := by omega
      exact (Nat.nth_lt_of_lt_count h1)
    omega
  have hlt : x < (k + 1).nth Nat.Prime := by
    by_contra hnot
    push Not at hnot
    have hcnt := Nat.count_monotone Nat.Prime (show (k + 1).nth Nat.Prime + 1 ≤ x + 1 by omega)
    have hsucc : Nat.count Nat.Prime ((k + 1).nth Nat.Prime + 1) = k + 2 := by
      rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)]
    omega
  exact ⟨hk_lt, hle, hlt⟩

private lemma lt_add_one_pow_four_sqrt_sqrt (m : ℕ) :
    m < (m.sqrt.sqrt + 1) ^ 4 := by
  have h1 : m < (m.sqrt + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt m
  have h2 : m.sqrt < (m.sqrt.sqrt + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt m.sqrt
  have h3 : m.sqrt + 1 ≤ (m.sqrt.sqrt + 1) ^ 2 := h2
  calc m < (m.sqrt + 1) ^ 2 := h1
    _ ≤ ((m.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = (m.sqrt.sqrt + 1) ^ 4 := by ring

private lemma real_sqrt_sqrt_le (K n : ℕ) (hK : 1 ≤ K) (hn : 16 * K ≤ n) :
    Real.sqrt (Real.sqrt (n : ℝ)) ≤
      Real.sqrt (Real.sqrt (32 * (K : ℝ))) * (((n / K).sqrt.sqrt : ℕ) : ℝ) := by
  set m := n / K
  have hm : 16 ≤ m := by
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hms_pos : 1 ≤ m.sqrt.sqrt := by
    have h1 : 4 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
    have h2 : 2 ≤ m.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  have hm_lt : m < (2 * m.sqrt.sqrt) ^ 4 := by
    calc m < (m.sqrt.sqrt + 1) ^ 4 := lt_add_one_pow_four_sqrt_sqrt m
      _ ≤ (2 * m.sqrt.sqrt) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hn_le : n ≤ 2 * K * m := by
    have hdiv : n < (m + 1) * K := by
      have h1 : n < m * K + K := Nat.lt_div_mul_add (a := n) (b := K) (by omega)
      nlinarith
    nlinarith
  have hn_le' : (n : ℝ) ≤ 32 * (K : ℝ) * ((m.sqrt.sqrt : ℕ) : ℝ) ^ 4 := by
    have hnat : n ≤ 32 * K * m.sqrt.sqrt ^ 4 := by
      have h16 : (2 * m.sqrt.sqrt) ^ 4 = 16 * m.sqrt.sqrt ^ 4 := by ring
      rw [h16] at hm_lt
      nlinarith
    exact_mod_cast hnat
  have hnonneg : 0 ≤ ((m.sqrt.sqrt : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq1 : Real.sqrt (n : ℝ) ≤
      Real.sqrt (32 * (K : ℝ)) * ((m.sqrt.sqrt : ℕ) : ℝ) ^ 2 := by
    calc Real.sqrt (n : ℝ)
        ≤ Real.sqrt (32 * (K : ℝ) * (((m.sqrt.sqrt : ℕ) : ℝ) ^ 2) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc (n : ℝ) ≤ 32 * (K : ℝ) * ((m.sqrt.sqrt : ℕ) : ℝ) ^ 4 := hn_le'
            _ = 32 * (K : ℝ) * (((m.sqrt.sqrt : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (32 * (K : ℝ)) * Real.sqrt ((((m.sqrt.sqrt : ℕ) : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (32 * (K : ℝ)) * ((m.sqrt.sqrt : ℕ) : ℝ) ^ 2 := by
          rw [Real.sqrt_sq (by positivity)]
  calc Real.sqrt (Real.sqrt (n : ℝ))
      ≤ Real.sqrt (Real.sqrt (32 * (K : ℝ)) * ((m.sqrt.sqrt : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hsq1
    _ = Real.sqrt (Real.sqrt (32 * (K : ℝ))) * Real.sqrt (((m.sqrt.sqrt : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
    _ = Real.sqrt (Real.sqrt (32 * (K : ℝ))) * ((m.sqrt.sqrt : ℕ) : ℝ) := by
        rw [Real.sqrt_sq hnonneg]

private lemma bad_large_card_mul_le (m n : ℕ) (hm : 2 ≤ m) :
    let badLarge := (Finset.Ioc m n).filter fun x =>
      ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty
    m.sqrt.sqrt * badLarge.card ≤
      ∑ k ∈ Finset.range (Nat.primeCounting n),
        ((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 := by
  intro badLarge
  let g : ℕ → ℕ := fun k => (k + 1).nth Nat.Prime - k.nth Nat.Prime
  let bigGaps := (Finset.range (Nat.primeCounting n)).filter fun k => m.sqrt.sqrt < g k
  have hsub : badLarge ⊆ bigGaps.biUnion fun k =>
      Finset.Ico (k.nth Nat.Prime) ((k + 1).nth Nat.Prime) := by
    intro x hx
    simp only [badLarge, Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hmx, hxn⟩, hno⟩
    have hx2 : 2 ≤ x := by omega
    obtain ⟨hk_lt, hle, hlt⟩ := nth_prime_le_and_lt hx2
    set k := Nat.primeCounting x - 1
    have hpc_le : Nat.primeCounting x ≤ Nat.primeCounting n := Nat.monotone_primeCounting hxn
    have hk_range : k ∈ Finset.range (Nat.primeCounting n) :=
      Finset.mem_range.mpr (by omega)
    have hnext_gt : x + x.sqrt.sqrt < (k + 1).nth Nat.Prime := by
      by_contra hle_next
      push Not at hle_next
      apply hno
      refine ⟨(k + 1).nth Nat.Prime, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hle_next⟩,
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)⟩⟩
    have hsqrt_mono : m.sqrt.sqrt ≤ x.sqrt.sqrt :=
      Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (by omega))
    have hgap_gt : m.sqrt.sqrt < g k := by
      dsimp only [g]
      omega
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_filter.mpr ⟨hk_range, hgap_gt⟩, Finset.mem_Ico.mpr ⟨hle, hlt⟩⟩
  have hcard : badLarge.card ≤ ∑ k ∈ bigGaps, g k := by
    calc badLarge.card
        ≤ (bigGaps.biUnion fun k => Finset.Ico (k.nth Nat.Prime) ((k + 1).nth Nat.Prime)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ bigGaps, (Finset.Ico (k.nth Nat.Prime) ((k + 1).nth Nat.Prime)).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ bigGaps, g k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.card_Ico]
  calc m.sqrt.sqrt * badLarge.card
      ≤ m.sqrt.sqrt * ∑ k ∈ bigGaps, g k := Nat.mul_le_mul_left _ hcard
    _ = ∑ k ∈ bigGaps, m.sqrt.sqrt * g k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ bigGaps, g k ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hlt : m.sqrt.sqrt < g k := (Finset.mem_filter.mp hk).2
        rw [pow_two]
        exact Nat.mul_le_mul_right (g k) hlt.le
    _ ≤ ∑ k ∈ Finset.range (Nat.primeCounting n), g k ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end OMA.P_mo_429783_R2_H2_R1_H2

theorem OMA.solution : OMA.R_mo_429783_R2_H2_R1.H2 := by
  intro hmom
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 / ε)
  have hK1 : 1 ≤ K := by
    by_contra h0
    have : K = 0 := by omega
    subst this
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hinvK : (1 : ℝ) / K < ε / 2 := by
    rw [div_lt_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hε).mp hK_gt
    linarith
  let C : ℝ := Real.sqrt (Real.sqrt (32 * (K : ℝ)))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hmom_ev := (Metric.tendsto_atTop.mp hmom) (ε / (2 * C)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hmom_ev
  refine ⟨max N₀ (16 * K), fun n hn => ?_⟩
  have hn_N0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_16K : 16 * K ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let bad := (Finset.Icc 1 n).filter fun x =>
    ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty
  have hnonneg : 0 ≤ (bad.card : ℝ) / n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  let m := n / K
  have hm16 : 16 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  let badLarge := (Finset.Ioc m n).filter fun x =>
    ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty
  have hsplit : bad.card ≤ m + badLarge.card := by
    have hsub : bad ⊆ Finset.Icc 1 m ∪ badLarge := by
      intro x hx
      simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hx
      by_cases hxm : x ≤ m
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hx.1.1, hxm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hx.1.2⟩, hx.2⟩)
    calc bad.card
        ≤ (Finset.Icc 1 m ∪ badLarge).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 m).card + badLarge.card := Finset.card_union_le _ _
      _ = m + badLarge.card := by simp
  have hm_div : (m : ℝ) / n ≤ 1 / K := by
    rw [div_le_div_iff₀ hn_pos hK_pos, one_mul]
    exact_mod_cast Nat.div_mul_le_self n K
  have hss_pos : (0 : ℝ) < ((m.sqrt.sqrt : ℕ) : ℝ) := by
    have h1 : 4 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
    have h2 : 2 ≤ m.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (show 0 < m.sqrt.sqrt by omega)
  have hS_nonneg : (0 : ℝ) ≤ (∑ k ∈ Finset.range (Nat.primeCounting n),
      (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) := by positivity
  have hbad_bound : ((m.sqrt.sqrt : ℕ) : ℝ) * (badLarge.card : ℝ) ≤
      (∑ k ∈ Finset.range (Nat.primeCounting n),
        (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) := by
    have hnat := OMA.P_mo_429783_R2_H2_R1_H2.bad_large_card_mul_le m n (by omega)
    exact_mod_cast hnat
  have hss_le : Real.sqrt (Real.sqrt (n : ℝ)) ≤ C * ((m.sqrt.sqrt : ℕ) : ℝ) :=
    OMA.P_mo_429783_R2_H2_R1_H2.real_sqrt_sqrt_le K n hK1 hn_16K
  have hr4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hmom_n := hN₀ n hn_N0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmom_n
  have hlarge_div : (badLarge.card : ℝ) / n < ε / 2 := by
    have h1 : (badLarge.card : ℝ) / n ≤
        C * ((∑ k ∈ Finset.range (Nat.primeCounting n),
          (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) /
          ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))) := by
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos (mul_pos hn_pos hr4_pos)]
      have h2 : (badLarge.card : ℝ) * ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) ≤
          (badLarge.card : ℝ) * ((n : ℝ) * (C * ((m.sqrt.sqrt : ℕ) : ℝ))) := by
        gcongr
      have h3 : (badLarge.card : ℝ) * ((n : ℝ) * (C * ((m.sqrt.sqrt : ℕ) : ℝ))) =
          C * (n : ℝ) * (((m.sqrt.sqrt : ℕ) : ℝ) * (badLarge.card : ℝ)) := by ring
      have h4 : C * (n : ℝ) * (((m.sqrt.sqrt : ℕ) : ℝ) * (badLarge.card : ℝ)) ≤
          C * (n : ℝ) * (∑ k ∈ Finset.range (Nat.primeCounting n),
            (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) := by
        gcongr
      linarith
    have h2 : C * ((∑ k ∈ Finset.range (Nat.primeCounting n),
        (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) /
        ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))) < C * (ε / (2 * C)) :=
      mul_lt_mul_of_pos_left hmom_n hC_pos
    have h3 : C * (ε / (2 * C)) = ε / 2 := by field_simp
    linarith
  have hsplitR : (bad.card : ℝ) / n ≤ (m : ℝ) / n + (badLarge.card : ℝ) / n := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    exact_mod_cast hsplit
  linarith
