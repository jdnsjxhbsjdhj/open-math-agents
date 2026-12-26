import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R5
import Mathlib

open Finset

private lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R5.H1 := by
  intro k B hB2 hkB
  let P := ∏ q ∈ (range (B + 1)).filter Nat.Prime, q
  let M := (k + 1).factorial * P
  have h2mem : 2 ∈ (range (B + 1)).filter Nat.Prime :=
    mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  have hPpos : 0 < P := prod_pos fun q hq => (mem_filter.1 hq).2.pos
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos (dvd_prod_of_mem _ h2mem)
  have hMlt : k + 1 < M := by
    have h1 := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hP2
    dsimp [M]
    omega
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.1 hpdvd with hfac | hprim
    · exact (hp.dvd_factorial.1 hfac).trans (by omega)
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hprim
      have hq_info := mem_filter.1 hq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_info.2).1 hpq
      have hq_le : q ≤ B := Nat.lt_succ_iff.1 (mem_range.1 hq_info.1)
      omega
  · intro t
    let n := M * (t + 1) - 1
    have hMge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hkn : k < n := by dsimp [n]; omega
    have hMdiv : M ∣ n + 1 := by rw [hn1]; exact dvd_mul_right M (t + 1)
    refine ⟨hkn, fun p hp hpB => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp_prim : p ∣ P :=
      dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
    have hstable : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul pow_padicValNat_dvd hp_prim).trans hMdiv
    refine ⟨hstable, ?_⟩
    have hsum : ∑ i ∈ range (k + 1), padicValNat p (n - i) =
        padicValNat p (k + 1).factorial := by
      rw [← padicValNat_factorial_eq_sum p (k + 1)]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hi_ne : i + 1 ≠ 0 := by omega
      have hni_ne : n - i ≠ 0 := by omega
      set v := padicValNat p (i + 1)
      have hv_le : v ≤ padicValNat p (k + 1).factorial :=
        (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).1
          (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
      have hps : p ^ (v + 1) ∣ n + 1 :=
        (Nat.pow_dvd_pow p (by omega)).trans hstable
      have hpi : p ^ v ∣ i + 1 := pow_padicValNat_dvd
      have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
        rw [padicValNat_dvd_iff_le hi_ne]; omega
      have hsplit : (n - i) + (i + 1) = n + 1 := by omega
      have hpni : p ^ v ∣ n - i := by
        have hsum' : p ^ v ∣ (n - i) + (i + 1) := by
          rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
        exact (Nat.dvd_add_iff_left hpi).2 hsum'
      have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
        intro h
        apply hpi_not
        rw [← hsplit] at hps
        exact (Nat.dvd_add_iff_right h).2 hps
      have hlow := (padicValNat_dvd_iff_le hni_ne).1 hpni
      have hup : ¬ v + 1 ≤ padicValNat p (n - i) := fun h =>
        hpni_not ((padicValNat_dvd_iff_le hni_ne).2 h)
      omega
    change ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1).factorial + 1
    omega
