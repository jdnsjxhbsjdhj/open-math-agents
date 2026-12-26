import OMAReductions.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H1

private def isPrimeSmall (n : ℕ) : Bool :=
  2 ≤ n && (List.range 26).all fun d => d < 2 || d * d > n || n % d != 0

private theorem prime_of_isPrimeSmall {n : ℕ} (hn : n < 676) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  set r := n.minFac
  have hr2 : 2 ≤ r := (Nat.minFac_prime (by omega)).two_le
  have hrd : r ∣ n := Nat.minFac_dvd n
  have hrsq : r * r ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hrlt : r < 26 := by nlinarith
  rcases hall r (List.mem_range.mpr hrlt) with (h1 | h3) | hmod
  · omega
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hrd)

private def wits : Array ℕ := #[5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3]

private def checkWits : Bool :=
  wits.size == 75 &&
  (List.range 75).all fun i =>
    let n := 468 + 2 * i
    let p := wits[i]!
    decide (p ≤ n - p) && decide (p < n) && isPrimeSmall p && isPrimeSmall (n - p)

private theorem checkWits_true : checkWits = true := by
  decide +kernel

theorem h1_proof : OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hev
  rcases hev with ⟨m, rfl⟩
  let i := m - 234
  have hi : i < 75 := by omega
  have hni : 468 + 2 * i = m + m := by omega
  have h := checkWits_true
  unfold checkWits at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hc := h.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hple, hplt⟩, hpp⟩, hpq⟩ := hc
  refine ⟨wits[i]!, 468 + 2 * i - wits[i]!,
    prime_of_isPrimeSmall (by omega) hpp,
    prime_of_isPrimeSmall (by omega) hpq, hple, ?_⟩
  omega

end OMA.P_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a100593_R3_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a100593_R3_H1_R1_H2_R1_H2_R1_H1.h1_proof
