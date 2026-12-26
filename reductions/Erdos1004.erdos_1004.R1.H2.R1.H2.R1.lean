import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1

namespace OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1

open Finset

/-- Each forbidden point rules out at most L possible starts. -/
def H1 : Prop :=
  ∀ (X L : ℕ) (S : Finset ℕ), L * S.card < X →
    ∃ n < X, ∀ i < L, n + i + 1 ∉ S

/-- An averaged shifted totient estimate. Count pairs by their left endpoint
and positive gap, allowing the right endpoint to extend past the cutoff. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ^ d * (∑ h ∈ range (k ^ d),
      ((range (2 ^ k + k ^ d)).filter fun m =>
        Nat.totient m = Nat.totient (m + h + 1)).card) < 2 ^ k

theorem sparse_gap : H1 := by
  intro X L S h
  let bad := fun i : ℕ => (range X).filter fun n => n + i + 1 ∈ S
  have bound : ((range L).biUnion bad).card ≤ L * S.card := by
    calc
      _ ≤ (range L).card * S.card := by
        refine card_biUnion_le_card_mul _ _ _ fun i _ => ?_
        refine card_le_card_of_injOn (fun n => n + i + 1) ?_ ?_
        · exact fun n hn => (mem_filter.mp hn).2
        · exact fun a _ b _ hab => Nat.add_right_cancel (Nat.add_right_cancel hab)
      _ = _ := by rw [card_range]
  by_contra! hall
  have sub : range X ⊆ (range L).biUnion bad := by
    intro n hn
    obtain ⟨i, hi, hiS⟩ := hall n (mem_range.mp hn)
    exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hn, hiS⟩⟩
  exact (lt_irrefl X) (by simpa using (card_le_card sub).trans_lt (bound.trans_lt h))

theorem main : H1 → H2 → OMA.R_Erdos1004_erdos_1004_R1_H2_R1.H2 := by
  intro gap estimate d hd
  obtain ⟨K, hK⟩ := estimate d hd
  refine ⟨K, fun k hk => ?_⟩
  let C := fun h : ℕ => (range (2 ^ k + k ^ d)).filter fun m =>
    Nat.totient m = Nat.totient (m + h + 1)
  have small : k ^ d * ((range (k ^ d)).biUnion C).card < 2 ^ k :=
    (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt (hK k hk)
  obtain ⟨n, hn, avoid⟩ := gap _ _ _ small
  refine ⟨n, hn.le, ?_⟩
  intro i j hij hj heq
  apply avoid i (hij.trans hj)
  refine mem_biUnion.mpr ⟨j - i - 1, mem_range.mpr (by omega), ?_⟩
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega), ?_⟩
  rwa [show n + i + 1 + (j - i - 1) + 1 = n + j + 1 by omega]

end OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1
