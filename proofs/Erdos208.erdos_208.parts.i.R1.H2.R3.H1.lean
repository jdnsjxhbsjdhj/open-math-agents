import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R3

/-!
# Proof of `Erdos208.erdos_208.parts.i.R1.H2.R3.H1`

For `h` sufficiently large and any `x : ℕ`, let
`S = (Icc 1 h).filter (fun i => ∀ p ∈ Nat.primesLE h, ¬ p * p ∣ x + i)`.
Each `p ∈ Nat.primesLE h` removes at most `h / (p * p) + 1` elements from `Icc 1 h`.
Splitting `p = 2, 3` and telescoping `1 / (k * k) ≤ 1 / (k - 1) - 1 / k` for `5 ≤ k ≤ h` gives
`∑ p ∈ Nat.primesLE h, 1 / (p : ℝ)^2 ≤ 11 / 18`, while `Chebyshev.eventually_primeCounting_le`
gives `(Nat.primesLE h).card ≤ h / 8` for `h` sufficiently large. Hence at most
`(11 / 18 + 1 / 8) * h < (3 / 4) * h` elements are removed, leaving `h ≤ 4 * S.card`.
-/

namespace OMA.P_Erdos208_erdos_208_parts_i_R1_H2_R3_H1

open Finset Filter

private lemma card_dvd_Icc (h x d : ℕ) (_hd : 0 < d) :
    ((Icc 1 h).filter (fun i => d ∣ x + i)).card ≤ h / d + 1 := by
  set T := (Icc 1 h).filter (fun i => d ∣ x + i)
  by_cases hne : T.Nonempty
  · set i0 := T.min' hne
    have hi0_mem : i0 ∈ T := min'_mem T hne
    have hi0_dvd : d ∣ x + i0 := (mem_filter.mp hi0_mem).2
    have hcard : T.card ≤ (range (h / d + 1)).card := by
      apply card_le_card_of_injOn (fun i => (i - i0) / d)
      · intro i hi
        have hi_le : i ≤ h := (mem_Icc.mp (mem_filter.mp hi).1).2
        have hdiv : (i - i0) / d ≤ h / d := Nat.div_le_div_right (Nat.sub_le i i0 |>.trans hi_le)
        exact mem_range.mpr (Nat.lt_succ_of_le hdiv)
      · intro i hi j hj heq
        have hi0i : i0 ≤ i := min'_le T i hi
        have hi0j : i0 ≤ j := min'_le T j hj
        have hdi : d ∣ i - i0 := by
          have hsub := Nat.dvd_sub (mem_filter.mp hi).2 hi0_dvd
          rwa [show x + i - (x + i0) = i - i0 by omega] at hsub
        have hdj : d ∣ j - i0 := by
          have hsub := Nat.dvd_sub (mem_filter.mp hj).2 hi0_dvd
          rwa [show x + j - (x + i0) = j - i0 by omega] at hsub
        have hmi : d * ((i - i0) / d) = i - i0 := Nat.mul_div_cancel' hdi
        have hmj : d * ((j - i0) / d) = j - i0 := Nat.mul_div_cancel' hdj
        dsimp only at heq
        rw [heq] at hmi
        omega
    simpa only [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

private lemma sum_telescope_Icc (n : ℕ) (hn : 4 ≤ n) :
    ∑ k ∈ Icc 5 n, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 4 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Icc 5 (m + 1) = insert (m + 1) (Icc 5 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 5 m := by simp
    rw [hIcc, sum_insert hnot, ih]
    push_cast
    ring

private lemma inv_sq_le_diff {k : ℕ} (hk : 5 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hdiff : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    field_simp
    ring
  rw [hdiff]
  apply one_div_le_one_div_of_le (mul_pos hk0 hk1)
  nlinarith

private lemma sum_inv_sq_primesLE (h : ℕ) (hh : 5 ≤ h) :
    ∑ p ∈ Nat.primesLE h, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 11 / 18 := by
  have hsub : Nat.primesLE h ⊆ insert 2 (insert 3 (Icc 5 h)) := by
    intro p hp
    obtain ⟨hple, hpp⟩ := Nat.mem_primesLE.mp hp
    have hp2 : 2 ≤ p := hpp.two_le
    have hne4 : p ≠ 4 := by rintro rfl; norm_num at hpp
    simp only [mem_insert, mem_Icc]
    omega
  have hnn : ∀ k ∈ insert 2 (insert 3 (Icc 5 h)), (0 : ℝ) ≤ 1 / ((k : ℝ) * (k : ℝ)) :=
    fun _ _ => by positivity
  have hle1 := sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)
  have h2not : (2 : ℕ) ∉ insert 3 (Icc 5 h) := by simp
  have h3not : (3 : ℕ) ∉ Icc 5 h := by simp
  rw [sum_insert h2not, sum_insert h3not] at hle1
  have htail : ∑ k ∈ Icc 5 h, (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ 1 / 4 - 1 / (h : ℝ) := by
    calc ∑ k ∈ Icc 5 h, (1 : ℝ) / ((k : ℝ) * (k : ℝ))
        ≤ ∑ k ∈ Icc 5 h, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          sum_le_sum fun k hk => inv_sq_le_diff (mem_Icc.mp hk).1
      _ = 1 / 4 - 1 / (h : ℝ) := sum_telescope_Icc h (by omega)
  have hhpos : (0 : ℝ) ≤ 1 / (h : ℝ) := by positivity
  have h23 : (1 : ℝ) / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) +
      (1 : ℝ) / (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = 13 / 36 := by norm_num
  linarith

private lemma few_primes_eight : ∀ᶠ n : ℕ in atTop, 8 * (Nat.primesLE n).card ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
      (show (0 : ℝ) < 1 by norm_num)),
      (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (8 * (Real.log 4 + 1))]
    with n hn hl
  change 8 * (Real.log 4 + 1) ≤ Real.log (n : ℝ) at hl
  simp only [Nat.floor_natCast] at hn
  rw [Nat.primesLE_card_eq_primeCounting]
  have hp : 0 < Real.log (n : ℝ) := by
    linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  suffices (8 : ℝ) * (Nat.primeCounting n : ℝ) ≤ n by exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]

theorem prove_H1 : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R3.H1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp few_primes_eight
  refine ⟨max N 5, ?_⟩
  intro h hh x
  have hN' : 8 * (Nat.primesLE h).card ≤ h := hN h (le_of_max_le_left hh)
  have hh5 : 5 ≤ h := le_of_max_le_right hh
  let S := (Icc 1 h).filter (fun i => ∀ p ∈ Nat.primesLE h, ¬ p * p ∣ x + i)
  refine ⟨S, ?_, ?_⟩
  · have hSsub : S ⊆ Icc 1 h := filter_subset _ _
    have hcov : Icc 1 h \ S ⊆ (Nat.primesLE h).biUnion (fun p => (Icc 1 h).filter (fun i => p * p ∣ x + i)) := by
      intro i hi
      obtain ⟨hiIcc, hinS⟩ := mem_sdiff.mp hi
      have hex : ∃ p ∈ Nat.primesLE h, p * p ∣ x + i := by
        by_contra hall
        push Not at hall
        exact hinS (mem_filter.mpr ⟨hiIcc, hall⟩)
      obtain ⟨p, hp, hdvd⟩ := hex
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hiIcc, hdvd⟩⟩
    have hbad_le : (Icc 1 h \ S).card ≤
        (∑ p ∈ Nat.primesLE h, h / (p * p)) + (Nat.primesLE h).card := by
      calc (Icc 1 h \ S).card
          ≤ ((Nat.primesLE h).biUnion (fun p => (Icc 1 h).filter (fun i => p * p ∣ x + i))).card :=
            card_le_card hcov
        _ ≤ ∑ p ∈ Nat.primesLE h, ((Icc 1 h).filter (fun i => p * p ∣ x + i)).card :=
            card_biUnion_le
        _ ≤ ∑ p ∈ Nat.primesLE h, (h / (p * p) + 1) := by
            apply sum_le_sum
            intro p hp
            have hpp := (Nat.mem_primesLE.mp hp).2
            exact card_dvd_Icc h x (p * p) (Nat.mul_pos hpp.pos hpp.pos)
        _ = (∑ p ∈ Nat.primesLE h, h / (p * p)) + (Nat.primesLE h).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hdiv_real : ((∑ p ∈ Nat.primesLE h, h / (p * p) : ℕ) : ℝ) ≤ (11 / 18 : ℝ) * (h : ℝ) := by
      push_cast
      calc ∑ p ∈ Nat.primesLE h, ((h / (p * p) : ℕ) : ℝ)
          ≤ ∑ p ∈ Nat.primesLE h, (h : ℝ) / ((p : ℝ) * (p : ℝ)) := by
            apply sum_le_sum
            intro p _
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := h) (n := p * p))
        _ = (h : ℝ) * ∑ p ∈ Nat.primesLE h, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro p _
            ring
        _ ≤ (h : ℝ) * (11 / 18 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_primesLE h hh5) (Nat.cast_nonneg h)
        _ = (11 / 18 : ℝ) * (h : ℝ) := by ring
    have hpi_real : ((Nat.primesLE h).card : ℝ) ≤ (1 / 8 : ℝ) * (h : ℝ) := by
      have h8 : (8 : ℝ) * ((Nat.primesLE h).card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hN'
      linarith
    have hbad_real : ((Icc 1 h \ S).card : ℝ) ≤ (3 / 4 : ℝ) * (h : ℝ) := by
      have h1 : ((Icc 1 h \ S).card : ℝ) ≤
          ((∑ p ∈ Nat.primesLE h, h / (p * p) : ℕ) : ℝ) + ((Nat.primesLE h).card : ℝ) := by
        exact_mod_cast hbad_le
      linarith
    have hsplit : S.card + (Icc 1 h \ S).card = h := by
      have hc := card_sdiff_add_card_eq_card hSsub
      rw [Nat.card_Icc] at hc
      omega
    have hsplit_real : (S.card : ℝ) + ((Icc 1 h \ S).card : ℝ) = (h : ℝ) := by
      exact_mod_cast hsplit
    have h4S : (h : ℝ) ≤ 4 * (S.card : ℝ) := by linarith
    exact_mod_cast h4S
  · intro i hi
    obtain ⟨hiIcc, havoid⟩ := mem_filter.mp hi
    obtain ⟨h1, hh'⟩ := mem_Icc.mp hiIcc
    exact ⟨h1, hh', fun p hp hple => havoid p (Nat.mem_primesLE.mpr ⟨hple, hp⟩)⟩

end OMA.P_Erdos208_erdos_208_parts_i_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R3.H1 :=
  OMA.P_Erdos208_erdos_208_parts_i_R1_H2_R3_H1.prove_H1
