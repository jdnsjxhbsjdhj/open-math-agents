import OMAReductions.R_oeis_a036845_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a036845_R1_H2_R1_H1

open Finset

lemma prod_le_card_succ_mul_prod_sub_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∏ p ∈ P, p ≤ (P.card + 1) * ∏ p ∈ P, (p - 1) := by
  set r := P.card
  let e : Fin r ↪o ℕ := P.orderEmbOfFin rfl
  have he_ge : ∀ i : Fin r, i.val + 2 ≤ e i := by
    intro i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero =>
      exact hP (e ⟨0, hn⟩) (Finset.orderEmbOfFin_mem P rfl ⟨0, hn⟩)
    | succ k ih =>
      have hk := ih (by omega)
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hn⟩ :=
        e.strictMono (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hn⟩ from Nat.lt_succ_self k)
      simp only at hk ⊢
      omega
  have hmap : Finset.univ.map e.toEmbedding = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem P rfl i
    · simp [r]
  have hprod_p : ∏ p ∈ P, p = ∏ i : Fin r, e i := by
    rw [← hmap, Finset.prod_map]
    rfl
  have hprod_sub : ∏ p ∈ P, (p - 1) = ∏ i : Fin r, (e i - 1) := by
    rw [← hmap, Finset.prod_map]
    rfl
  rw [hprod_p, hprod_sub]
  have hstep : ∏ i : Fin r, (e i * (i.val + 1)) ≤ ∏ i : Fin r, ((i.val + 2) * (e i - 1)) := by
    apply Finset.prod_le_prod'
    intro i _
    have hge := he_ge i
    have h1 : 1 ≤ e i := by omega
    zify [h1]
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hstep
  have hfac1 : ∏ i : Fin r, (i.val + 1) = r.factorial := by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm]
      simp [ih]
  have hfac2 : ∏ i : Fin r, (i.val + 2) = (r + 1) * r.factorial := by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.factorial_succ]
      ring
  rw [hfac1, hfac2, mul_assoc, mul_comm (r.factorial), ← mul_assoc] at hstep
  exact Nat.le_of_mul_le_mul_right hstep (Nat.factorial_pos r)

end OMA.P_oeis_a036845_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a036845_R1_H2_R1.H1 := by
  intro t m hm
  by_cases hm0 : m = 0
  · subst hm0; simp
  set P := m.primeFactors
  set Q := P.erase 2
  have hP_ge2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have htot_eq : m.totient * ∏ p ∈ P, p = m * ∏ p ∈ P, (p - 1) := by
    have h := Nat.totient_mul_prod_primeFactors m
    -- Wait: let's prove via Nat.totient_eq_mul_prod_factors or Nat.totient_eq_div_primeFactors_mul
    exact h
  have hP_dvd : (∏ p ∈ P, p) ∣ m := Nat.prod_primeFactors_dvd m
  have hP_pos : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hsub_pos : 0 < ∏ p ∈ P, (p - 1) :=
    Finset.prod_pos fun p hp => by have := hP_ge2 p hp; omega
  have hQ_le_tot : 2 ^ Q.card ≤ m.totient := by
    have h2Q : 2 ^ Q.card ≤ ∏ p ∈ Q, (p - 1) := by
      calc 2 ^ Q.card = ∏ _p ∈ Q, 2 := by simp
        _ ≤ ∏ p ∈ Q, (p - 1) := Finset.prod_le_prod' fun p hp => by
            have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
            have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
            have h2 := hpP.two_le
            omega
    have hQ_le_P : ∏ p ∈ Q, (p - 1) ≤ ∏ p ∈ P, (p - 1) := by
      by_cases h2 : 2 ∈ P
      · rw [← Finset.mul_prod_erase P (fun p => p - 1) h2]
        simp [Q]
      · simp [Q, Finset.erase_eq_of_notMem h2]
    have hP_le_tot : ∏ p ∈ P, (p - 1) ≤ m.totient := by
      rcases hP_dvd with ⟨c, hc⟩
      have hcpos : 1 ≤ c := by
        by_contra h0
        have : c = 0 := by omega
        rw [this, mul_zero] at hc; exact hm0 hc
      have hmul : m.totient * ∏ p ∈ P, p = (c * ∏ p ∈ P, (p - 1)) * ∏ p ∈ P, p := by
        rw [htot_eq, hc]; ring
      have heq : m.totient = c * ∏ p ∈ P, (p - 1) :=
        Nat.eq_of_mul_eq_mul_right hP_pos hmul
      rw [heq]
      exact Nat.le_mul_of_pos_left _ hcpos
    exact h2Q.trans (hQ_le_P.trans hP_le_tot)
  have hQ_le_t : Q.card ≤ t :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hQ_le_tot.trans hm)
  have hP_le_t1 : P.card ≤ t + 1 := by
    by_cases h2 : 2 ∈ P
    · have hc : Q.card = P.card - 1 := Finset.card_erase_of_mem h2
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨2, h2⟩
      omega
    · have hc : Q = P := Finset.erase_eq_of_notMem h2
      rw [hc] at hQ_le_t
      omega
  have hprod_bound := OMA.P_oeis_a036845_R1_H2_R1_H1.prod_le_card_succ_mul_prod_sub_one P hP_ge2
  have hstep : m * ∏ p ∈ P, (p - 1) ≤ ((t + 2) * m.totient) * ∏ p ∈ P, (p - 1) := by
    calc m * ∏ p ∈ P, (p - 1)
        = m.totient * ∏ p ∈ P, p := htot_eq.symm
      _ ≤ m.totient * ((P.card + 1) * ∏ p ∈ P, (p - 1)) := Nat.mul_le_mul_left _ hprod_bound
      _ = ((P.card + 1) * m.totient) * ∏ p ∈ P, (p - 1) := by ring
      _ ≤ ((t + 2) * m.totient) * ∏ p ∈ P, (p - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_of_mul_le_mul_right hstep hsub_pos
