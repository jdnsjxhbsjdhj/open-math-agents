import OMAReductions.R_OeisA228828_conjecture_R1_H2_R2

-- Credit: @Marwangasser1
-- Proof of H2: uniform budget for nonprime, nonsquare prime powers below Y^3.

open scoped ArithmeticFunction

theorem OMA.solution : OMA.R_OeisA228828_conjecture_R1_H2_R2.H2 := by
  classical
  intro Y S hY hS
  let P : Finset ℕ := (Finset.range (Y + 1)).filter Nat.Prime
  let T : Finset ℕ := S.filter IsPrimePow
  have hP_card : P.card = Nat.primeCounting Y := by
    simp [P, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsum_eq : ∑ m ∈ S, Λ m = ∑ m ∈ T, Real.log (m.minFac : ℝ) := by
    simp only [ArithmeticFunction.vonMangoldt_apply, T, Finset.sum_filter]
  have hT_decomp :
      ∀ m ∈ T, ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p ^ k = m ∧ m.minFac = p ∧ p ∈ P := by
    intro m hm
    obtain ⟨hmS, hpp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlt, hnp, hnsq⟩ := hS m hmS
    obtain ⟨p, k, hp, _, hpk⟩ := hpp
    have hp_prime : p.Prime := Nat.prime_iff.mpr hp
    have hk3 : 3 ≤ k := by
      by_contra hlt3
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · rw [pow_one] at hpk
        exact hnp (hpk ▸ hp_prime)
      · exact hnsq ⟨p, by rw [← hpk, pow_two]⟩
    have hm_ne_one : m ≠ 1 := by
      have h2 : 2 ≤ p := hp_prime.two_le
      have h8 : 2 ^ 3 ≤ p ^ k :=
        (Nat.pow_le_pow_left h2 3).trans (Nat.pow_le_pow_right hp_prime.pos hk3)
      omega
    have hmin_prime : m.minFac.Prime := Nat.minFac_prime hm_ne_one
    have hmin_dvd : m.minFac ∣ p := by
      have h1 : m.minFac ∣ p ^ k := hpk ▸ Nat.minFac_dvd m
      exact hmin_prime.dvd_of_dvd_pow h1
    have hmin_eq : m.minFac = p := (Nat.prime_dvd_prime_iff_eq hmin_prime hp_prime).mp hmin_dvd
    have hp_lt_Y : p < Y := by
      by_contra hge
      push Not at hge
      have h1 : Y ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hge 3
      have h2 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos hk3
      omega
    have hp_mem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
    exact ⟨p, k, hp_prime, hk3, hpk, hmin_eq, hp_mem⟩
  have hmaps : ∀ m ∈ T, m.minFac ∈ P := by
    intro m hm
    obtain ⟨p, _, _, _, _, hmin, hpP⟩ := hT_decomp m hm
    exact hmin ▸ hpP
  rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber :
      ∀ p ∈ P,
        ∑ m ∈ T.filter (fun m ↦ m.minFac = p), Real.log (m.minFac : ℝ) ≤
          Real.log (↑(Y ^ 3) : ℝ) := by
    intro p hpP
    have hp : p.Prime := (Finset.mem_filter.mp hpP).2
    set Tp := T.filter (fun m ↦ m.minFac = p)
    have hconst :
        ∑ m ∈ Tp, Real.log (m.minFac : ℝ) = (Tp.card : ℝ) * Real.log (p : ℝ) := by
      calc ∑ m ∈ Tp, Real.log (m.minFac : ℝ)
          = ∑ _m ∈ Tp, Real.log (p : ℝ) :=
            Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
        _ = (Tp.card : ℝ) * Real.log (p : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : Tp ⊆ (Finset.Icc 1 (Nat.log p (Y ^ 3))).image (fun k ↦ p ^ k) := by
      intro m hm
      obtain ⟨hmT, hmin⟩ := Finset.mem_filter.mp hm
      obtain ⟨q, k, _, hk3, hqk, hmin_q, _⟩ := hT_decomp m hmT
      have hqp : q = p := hmin_q.symm.trans hmin
      have hpk : p ^ k = m := hqp ▸ hqk
      have hlt : p ^ k < Y ^ 3 := hpk.symm ▸ (hS m (Finset.mem_filter.mp hmT).1).1
      have hk_le : k ≤ Nat.log p (Y ^ 3) := Nat.le_log_of_pow_le hp.one_lt hlt.le
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, hpk⟩
    have hcard : Tp.card ≤ Nat.log p (Y ^ 3) := by
      calc Tp.card
          ≤ ((Finset.Icc 1 (Nat.log p (Y ^ 3))).image (fun k ↦ p ^ k)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.log p (Y ^ 3))).card := Finset.card_image_le
        _ = Nat.log p (Y ^ 3) := by simp [Nat.card_Icc]
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hpow_le : (p : ℝ) ^ Nat.log p (Y ^ 3) ≤ (↑(Y ^ 3) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by positivity : Y ^ 3 ≠ 0)
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ Nat.log p (Y ^ 3) := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    calc (Tp.card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p (Y ^ 3) : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nonneg
      _ = Real.log ((p : ℝ) ^ Nat.log p (Y ^ 3)) := (Real.log_pow (p : ℝ) _).symm
      _ ≤ Real.log (↑(Y ^ 3) : ℝ) := Real.log_le_log hpow_pos hpow_le
  calc ∑ p ∈ P, ∑ m ∈ T.filter (fun m ↦ m.minFac = p), Real.log (m.minFac : ℝ)
      ≤ ∑ _p ∈ P, Real.log (↑(Y ^ 3) : ℝ) := Finset.sum_le_sum hfiber
    _ = (P.card : ℝ) * Real.log (↑(Y ^ 3) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.primeCounting Y : ℝ) * Real.log (↑(Y ^ 3) : ℝ) := by rw [hP_card]
