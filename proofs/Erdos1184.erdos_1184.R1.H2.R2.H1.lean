import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R2.H1 := by
  intro k x a hk ha hax
  rw [← Finset.sum_filter]
  let S := ((Finset.Icc 1 x).filter fun d => ∀ p ∈ d.primeFactors, k < p).filter
    fun d => d ∣ a
  have mem (d : ℕ) : d ∈ S ↔ d ∣ a ∧ ∀ p ∈ d.primeFactors, k < p := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1 ha, (Nat.le_of_dvd ha h.1).trans hax⟩, h.2⟩, h.1⟩⟩
  have hs : S.Nonempty := ⟨1, (mem 1).mpr (by simp)⟩
  let m := S.max' hs
  obtain ⟨hma, hm⟩ := (mem m).mp (S.max'_mem hs)
  have hmpos := Nat.pos_of_dvd_of_pos hma ha
  have heq : S = m.divisors := by
    ext d
    rw [Nat.mem_divisors]
    constructor
    · intro hd
      obtain ⟨hda, hd'⟩ := (mem d).mp hd
      have hl : Nat.lcm d m ∈ S := by
        refine (mem _).mpr ⟨Nat.lcm_dvd hda hma, ?_⟩
        intro p hp
        obtain ⟨pr, hdv, _⟩ := Nat.mem_primeFactors.mp hp
        rcases pr.dvd_or_dvd_of_dvd_lcm hdv with h | h
        · exact hd' p (Nat.mem_primeFactors.mpr
            ⟨pr, h, (Nat.pos_of_dvd_of_pos hda ha).ne'⟩)
        · exact hm p (Nat.mem_primeFactors.mpr ⟨pr, h, hmpos.ne'⟩)
      have e : Nat.lcm d m = m := le_antisymm (S.le_max' _ hl)
        (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.lcm_dvd hda hma) ha)
          (Nat.dvd_lcm_right d m))
      exact ⟨e ▸ Nat.dvd_lcm_left d m, hmpos.ne'⟩
    · rintro ⟨hd, hn⟩
      exact (mem d).mpr ⟨hd.trans hma, fun p hp => hm p (Nat.primeFactors_mono hd hn hp)⟩
  have iff_large : k < a.maxPrimeFac ↔ m ≠ 1 := by
    constructor
    · intro h
      have ha' : 1 < a := by
        by_contra! hle
        have : a = 1 := by omega
        simp [this] at h
        omega
      have pr := Nat.prime_maxPrimeFac_of_one_lt a ha'
      have hp : a.maxPrimeFac ∈ S := (mem _).mpr
        ⟨Nat.maxPrimeFac_dvd, by simpa [pr.primeFactors]⟩
      exact ne_of_gt (pr.one_lt.trans_le (S.le_max' _ hp))
    · intro h
      have pr := Nat.minFac_prime h
      have hd := Nat.minFac_dvd m
      exact (hm _ (Nat.mem_primeFactors.mpr ⟨pr, hd, hmpos.ne'⟩)).trans_le
        (Nat.le_maxPrimeFac (by omega : a ≠ 0) pr (hd.trans hma))
  change (∑ d ∈ S, (μ d : ℝ)) = _
  rw [heq, ← Int.cast_sum, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]
  by_cases h : m = 1 <;> simp [iff_large, h]
