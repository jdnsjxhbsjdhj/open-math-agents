import OMAReductions.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Solution_oeis_a189025

private def witnesses : Array ℕ := #[
  751, 751, 757, 757, 761, 761, 761, 761, 769, 769,
  773, 773, 773, 773, 773, 773, 773, 787, 787, 787,
  787, 787, 797, 797, 797, 797, 797, 797, 809, 811,
  811, 811, 811, 811, 821, 823, 823, 827, 829, 829,
  829, 829, 829, 839, 839, 839, 839, 839, 839, 839,
  853, 853, 857, 859, 859, 863, 863, 863, 863, 863,
  863, 863, 877, 877, 881, 883, 883, 887, 887, 887,
  887, 887, 887, 887, 887
]

private def noDivBelow (p : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | k + 1 => (p % k != 0) && noDivBelow p k

private theorem noDivBelow_sound {p m : ℕ} (h : noDivBelow p m = true) :
    ∀ d, 2 ≤ d → d < m → ¬ d ∣ p := by
  induction m with
  | zero => intro d _ hd; omega
  | succ k ih =>
    match k with
    | 0 => intro d _ hd; omega
    | 1 => intro d hd1 hd2; omega
    | k' + 2 =>
      simp only [noDivBelow, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro d hd1 hd2 hdvd
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd2) with hlt | rfl
      · exact ih h.2 d hd1 hlt hdvd
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)

private theorem prime_of_noDivBelow {p : ℕ} (h2 : 2 ≤ p) (hlt : p < 32 * 32)
    (hnd : noDivBelow p 32 = true) : p.Prime := by
  by_contra hp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hp
  have hmf2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf32 : p.minFac < 32 := by nlinarith
  exact noDivBelow_sound hnd p.minFac hmf2 hmf32 (Nat.minFac_dvd p)

private def checkIdx (i : ℕ) : Bool :=
  let n := 754 + 2 * i
  let p := witnesses.getD i 0
  Nat.ble 2 p && Nat.blt p 1024 && noDivBelow p 32 &&
    Nat.ble p n && Nat.blt ((n - p) ^ 2) (4 * n)

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkIdx k && checkAll k

private theorem checkAll_sound {m : ℕ} (h : checkAll m = true) :
    ∀ i, i < m → checkIdx i = true := by
  induction m with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

private theorem checkAll_75 : checkAll 75 = true := by decide +kernel

private theorem witness_ok (i : ℕ) (hi : i < 75) :
    let n := 754 + 2 * i
    let p := witnesses.getD i 0
    p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  have h := checkAll_sound checkAll_75 i hi
  simp only [checkIdx, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨h2, hlt⟩, hnd⟩, hle⟩, hsq⟩
  exact ⟨prime_of_noDivBelow h2 hlt hnd, hle, hsq⟩

end OMA.Solution_oeis_a189025

theorem OMA.solution :
    OMA.R_oeis_a189025_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  rcases heven with ⟨k, hk⟩
  have hi : k - 377 < 75 := by omega
  have hn : n = 754 + 2 * (k - 377) := by omega
  rw [hn]
  exact ⟨_, OMA.Solution_oeis_a189025.witness_ok (k - 377) hi⟩
