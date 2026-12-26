import OMAReductions.R_Erdos813_erdos_813_R2

namespace OMA.R_Erdos813_erdos_813_R2_H2_R1

open Erdos813

/-- The fixed exponent 3/8 lies strictly below the Bucić–Sudakov exponent 5/12. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    EverySevenHasTriangle G → n ^ 3 ≤ G.cliqueNum ^ 8

/-- Construct graphs only at geometric sizes, allowing a fixed loss K. -/
def H2 : Prop :=
  ∃ d K : ℕ, 0 < d ∧ ∀ j : ℕ,
    ∃ G : SimpleGraph (Fin ((2 ^ (2 * d + 2)) ^ j)),
      EverySevenHasTriangle G ∧ G.cliqueNum ≤ K * (2 ^ d) ^ j

/-- Restricting to fewer vertices preserves the local condition and the clique cap. -/
def H3 : Prop :=
  ∀ m n : ℕ, m ≤ n → ∀ G : SimpleGraph (Fin n), EverySevenHasTriangle G →
    ∃ F : SimpleGraph (Fin m), EverySevenHasTriangle F ∧ F.cliqueNum ≤ G.cliqueNum

theorem main : H1 → H2 → H3 → OMA.R_Erdos813_erdos_813_R2.H2 := by
  rintro ⟨N, lower⟩ ⟨d, K, hd, build⟩ restrict
  let b := 2 * d + 2
  have hb : 2 < b := by unfold b; omega
  refine ⟨24, b, N ^ 27 + 1, (K * 2 ^ d) ^ (2 * b), by decide, hb, ?_, ?_⟩
  · intro n
    obtain ⟨G, hg, he⟩ : ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧
        G.cliqueNum = h n :=
      Nat.sInf_mem (s := {k : ℕ | ∃ G : SimpleGraph (Fin n),
        EverySevenHasTriangle G ∧ G.cliqueNum = k})
        ⟨_, ⊤, everySevenHasTriangle_top n, rfl⟩
    rw [← he]
    change n ^ 27 ≤ (N ^ 27 + 1) * G.cliqueNum ^ 72
    by_cases hn : N ≤ n
    · calc
        _ = (n ^ 3) ^ 9 := by rw [← pow_mul]
        _ ≤ (G.cliqueNum ^ 8) ^ 9 := Nat.pow_le_pow_left (lower n hn G hg) _
        _ ≤ _ := by rw [← pow_mul]; exact Nat.le_mul_of_pos_left _ (by omega)
    · by_cases hz : n = 0
      · simp [hz]
      have hp : 0 < G.cliqueNum := by
        let v : Fin n := ⟨0, by omega⟩
        have hs : G.IsClique (↑({v} : Finset (Fin n))) := by simp
        change 1 ≤ G.cliqueNum
        simpa using hs.card_le_cliqueNum
      exact (Nat.pow_le_pow_left (by omega : n ≤ N) 27).trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · intro n
    have cap (m : ℕ) (G : SimpleGraph (Fin m)) (hg : EverySevenHasTriangle G) :
        h m ≤ G.cliqueNum := Nat.sInf_le (s := {k : ℕ | ∃ F : SimpleGraph (Fin m),
          EverySevenHasTriangle F ∧ F.cliqueNum = k}) ⟨G, hg, rfl⟩
    by_cases hn : n = 0
    · subst n
      obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin 0)).exists_isNClique_cliqueNum
      have hzero : h 0 = 0 := by
        have hl := cap 0 ⊤ (everySevenHasTriangle_top 0)
        rw [← hs.card_eq] at hl
        simpa using hl.trans (Finset.card_le_univ s)
      rw [hzero, zero_pow (by omega : 2 * b ≠ 0)]
      exact Nat.zero_le _
    obtain ⟨j, lo, hi⟩ := exists_nat_pow_near (by omega : 1 ≤ n)
      (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : b ≠ 0))
    obtain ⟨G, hg, small⟩ := build (j + 1)
    obtain ⟨F, hf, le⟩ := restrict n _ hi.le G hg
    have bound := (cap n F hf).trans (le.trans small)
    calc
      _ ≤ (K * (2 ^ d) ^ (j + 1)) ^ (2 * b) := Nat.pow_le_pow_left bound _
      _ = (K * 2 ^ d) ^ (2 * b) * ((2 ^ b) ^ j) ^ (b - 2) := by
        rw [pow_succ, mul_comm ((2 ^ d) ^ j), ← mul_assoc, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2
        unfold b
        rw [Nat.add_sub_cancel]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)

end OMA.R_Erdos813_erdos_813_R2_H2_R1
