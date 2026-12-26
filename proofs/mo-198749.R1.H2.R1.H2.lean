import OMAReductions.R_mo_198749_R1_H2_R1

private lemma not_dvd_multiset_prod {p : ℕ} (hp : Nat.Prime p) (s : Multiset ℕ) :
    (∀ q ∈ s, ¬ p ∣ q) → ¬ p ∣ s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simpa only [Multiset.prod_zero] using hp.not_dvd_one
  | cons a s ih =>
    intro hs h
    rw [Multiset.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hss
    · exact hs a (Multiset.mem_cons_self a s) ha
    · exact ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)) hss

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1.H2 := by
  intro n p hp G w hw hcnt hndvd
  have hp_mem : p ∈ w.cycleType := Multiset.count_pos.mp (by omega)
  obtain ⟨c, τ, hw_eq, hdisj, hc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hp_mem
  have hct : w.cycleType = {p} + τ.cycleType := by
    rw [hw_eq, hdisj.cycleType_mul, hc.cycleType, hcard]
  have hτ_ndvd : ∀ q ∈ τ.cycleType, ¬ p ∣ q := by
    intro q hq
    have hq_w : q ∈ w.cycleType := by
      rw [hct]
      exact Multiset.mem_add.mpr (Or.inr hq)
    have hq_ne : q ≠ p := by
      intro hqp
      subst hqp
      have hpos : 0 < τ.cycleType.count q := Multiset.count_pos.mpr hq
      have hadd : w.cycleType.count q = 1 + τ.cycleType.count q := by
        rw [hct, Multiset.count_add, Multiset.count_singleton_self]
      omega
    exact hndvd q hq_w hq_ne
  let m : ℕ := τ.cycleType.prod
  have hndvd_m : ¬ p ∣ m := not_dvd_multiset_prod hp τ.cycleType hτ_ndvd
  have hτ_pow : τ ^ m = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← τ.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr fun q hq => Multiset.dvd_prod hq
  have hg_eq : w ^ m = c ^ m := by
    rw [hw_eq, hdisj.commute.mul_pow, hτ_pow, mul_one]
  have hc_ord : orderOf c = p := by
    rw [hc.orderOf, hcard]
  refine ⟨w ^ m, G.pow_mem hw m, ?_, ?_⟩
  · rw [hg_eq, hc.pow_iff, hc_ord]
    exact (hp.coprime_iff_not_dvd.mpr hndvd_m).symm
  · rw [hg_eq, hc.support_pow_eq_iff.mpr (by rwa [hc_ord]), hcard]
