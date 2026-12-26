import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-! Density lift for `CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R1.H2.R1.H1`.

Let `C z = #{n ∈ [1, z) | P n}` and `Co z` count the odd ones. An even `2 * k ∈ [1, z)` with
`P (2 * k)` gives `k ∈ [1, (z + 1) / 2)` with `P k`, so `C z ≤ Co z + C ((z + 1) / 2)`.
With `4 * d * Co z < z` for `z ≥ M` (`M = N₀ + 3`), strong induction gives
`4 * d * C z ≤ 3 * z + 4 * d * M` for all `z`; then `d * C X < X` once `X > 4 * d * M`. -/

section CollatzProof

open Classical

namespace OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H1

theorem halveC (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n : ℕ, 0 < n → P (2 * n) → P n)
    (z : ℕ) :
    ((Finset.Ico 1 z).filter P).card ≤
      ((Finset.Ico 1 z).filter (fun n => Odd n ∧ P n)).card +
        ((Finset.Ico 1 ((z + 1) / 2)).filter P).card := by
  have hsp : (((Finset.Ico 1 z).filter P).filter (fun n => Odd n)).card +
      (((Finset.Ico 1 z).filter P).filter (fun n => ¬ Odd n)).card =
      ((Finset.Ico 1 z).filter P).card :=
    Finset.card_filter_add_card_filter_not _
  have hodd : (((Finset.Ico 1 z).filter P).filter (fun n => Odd n)).card ≤
      ((Finset.Ico 1 z).filter (fun n => Odd n ∧ P n)).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1, hn.2, hn.1.2⟩
  have heven : (((Finset.Ico 1 z).filter P).filter (fun n => ¬ Odd n)).card ≤
      ((Finset.Ico 1 ((z + 1) / 2)).filter P).card := by
    calc (((Finset.Ico 1 z).filter P).filter (fun n => ¬ Odd n)).card
        ≤ (((Finset.Ico 1 ((z + 1) / 2)).filter P).image (fun k => 2 * k)).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hn ⊢
          obtain ⟨⟨⟨h1, h2⟩, hPn⟩, hne⟩ := hn
          obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := by
            rw [Nat.not_odd_iff_even] at hne
            obtain ⟨k, hk⟩ := hne
            exact ⟨k, by omega⟩
          exact ⟨k, ⟨⟨by omega, by omega⟩, hP k (by omega) hPn⟩, rfl⟩
      _ ≤ ((Finset.Ico 1 ((z + 1) / 2)).filter P).card := Finset.card_image_le
  omega

theorem key (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n : ℕ, 0 < n → P (2 * n) → P n)
    (d M : ℕ) (hM : 3 ≤ M)
    (hO : ∀ z : ℕ, M ≤ z → 4 * (d * ((Finset.Ico 1 z).filter (fun n => Odd n ∧ P n)).card) < z) :
    ∀ z : ℕ, 4 * (d * ((Finset.Ico 1 z).filter P).card) ≤ 3 * z + 4 * (d * M) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    by_cases hz : z < M
    · have hc : ((Finset.Ico 1 z).filter P).card ≤ M := by
        calc ((Finset.Ico 1 z).filter P).card ≤ (Finset.Ico 1 z).card := Finset.card_filter_le _ _
          _ = z - 1 := Nat.card_Ico 1 z
          _ ≤ M := by omega
      have := Nat.mul_le_mul_left d hc
      omega
    · have h1 := halveC P hP z
      have h2 := ih ((z + 1) / 2) (by omega)
      have h3 := hO z (by omega)
      have h4 := Nat.mul_le_mul_left d h1
      rw [Nat.mul_add] at h4
      omega

end OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro P hP hdens d hd
  obtain ⟨N₀, hN₀⟩ := hdens (4 * d) (by omega)
  have hO : ∀ z : ℕ, N₀ + 3 ≤ z →
      4 * (d * ((Finset.Ico 1 z).filter (fun n => Odd n ∧ P n)).card) < z := by
    intro z hz
    have h := hN₀ z (by omega) ((Finset.Ico 1 z).filter (fun n => Odd n ∧ P n)) (by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      exact ⟨hn.1.2, hn.2.1, hn.2.2⟩)
    rw [Nat.mul_assoc] at h
    exact h
  have hkey := key P hP d (N₀ + 3) (by omega) hO
  refine ⟨4 * (d * (N₀ + 3)) + 1, fun X hX S hS => ?_⟩
  have hsub : S ⊆ (Finset.Ico 1 X).filter P := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hS n hn
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨h2, h1⟩, h3⟩
  have hc := Nat.mul_le_mul_left d (Finset.card_le_card hsub)
  have h4 := hkey X
  omega

end CollatzProof
