import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1
import Mathlib

-- Step mo-198749.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction mo-198749.R1.H2.R1.H3.R1
-- Credit: @tanaeem-moosa

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1.H1 := by
  intro n p hp hhalf w x hwx hwp
  classical
  let c : Equiv.Perm (Fin n) := w.cycleOf x
  have hc_cyc : c.IsCycle := w.isCycle_cycleOf hwx
  have hcx : c x ≠ x := by
    have h1 : c x = w x := by simpa [c] using w.cycleOf_pow_apply_self x 1
    rw [h1]
    exact hwx
  have hcp : c ^ p = 1 := by
    rw [hc_cyc.pow_eq_one_iff' hcx]
    exact (w.cycleOf_pow_apply_self x p).trans hwp
  have hord_dvd : orderOf c ∣ p := orderOf_dvd_of_pow_eq_one hcp
  have hord_eq : orderOf c = c.support.card := hc_cyc.orderOf
  have hc_ge2 : 2 ≤ c.support.card := hc_cyc.two_le_card_support
  have hc_card : c.support.card = p := by
    rcases hp.eq_one_or_self_of_dvd (orderOf c) hord_dvd with h1 | hself
    · omega
    · omega
  have hc_mem : c ∈ w.cycleFactorsFinset :=
    w.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hwx)
  have hp_mem : p ∈ w.cycleType := by
    rw [Equiv.Perm.cycleType_def]
    exact Multiset.mem_map.mpr ⟨c, hc_mem, hc_card⟩
  have hsum_le : w.cycleType.sum ≤ n := by
    simpa using w.sum_cycleType_le
  refine ⟨?_, ?_⟩
  · have hge1 : 1 ≤ w.cycleType.count p := Multiset.count_pos.mpr hp_mem
    have hle1 : w.cycleType.count p ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ w.cycleType.count p := by omega
      have hrep : Multiset.replicate 2 p ≤ w.cycleType :=
        Multiset.le_count_iff_replicate_le.mp hge2
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hrep
      have hsum_eq : w.cycleType.sum = 2 * p + r.sum := by
        rw [hr, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      omega
    omega
  · intro q hq hqne hdvd
    have hq_ge2 : 2 ≤ q := by
      rw [Equiv.Perm.cycleType_def] at hq
      obtain ⟨d, hd_mem, hd_card⟩ := Multiset.mem_map.mp hq
      have hd_cyc : d.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd_mem).1
      rw [← hd_card]
      exact hd_cyc.two_le_card_support
    obtain ⟨k, hk⟩ := hdvd
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · omega
      · exact hqne (by omega)
    obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hq
    have hsum_eq : w.cycleType.sum = q + r.sum := by
      rw [hr, Multiset.sum_cons]
    have hq_ge2p : 2 * p ≤ q := by
      rw [hk]
      nlinarith
    omega
