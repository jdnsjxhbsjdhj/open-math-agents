import OMAReductions.R_Erdos1052_erdos_1052_R27

namespace OMA.R_Erdos1052_erdos_1052_R27_H2_R1

open Finset

/-- The number of distinct primes supplied by the even prime power is sublinear
in its exponent. The free cutoff lets us absorb any fixed positive density. -/
def H1 : Prop :=
  ∀ a k : ℕ, k * (2 ^ a + 1 : ℕ).primeFactors.card ≤ a + 1 + k * 2 ^ k

lemma supply_bound : H1 := by
  intro a k
  let m : ℕ := 2 ^ a + 1
  let S := m.primeFactors.filter (fun p => 2 ^ k ≤ p)
  have hs : S ⊆ m.primeFactors := filter_subset _ _
  have hp : 2 ^ (k * S.card) ≤ m := by
    rw [pow_mul, ← prod_const]
    calc
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p h => (mem_filter.mp h).2)
      _ ≤ m := Nat.le_of_dvd (by unfold m; positivity)
        ((prod_dvd_prod_of_subset _ _ _ hs).trans m.prod_primeFactors_dvd)
  have hb : k * S.card ≤ a + 1 := by
    apply (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    apply hp.trans
    unfold m
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ a := by positivity
    omega
  have hsub : m.primeFactors ⊆ S ∪ range (2 ^ k) := by
    intro p h
    rcases le_or_gt (2 ^ k) p with h' | h'
    · exact mem_union_left _ (mem_filter.mpr ⟨h, h'⟩)
    · exact mem_union_right _ (mem_range.mpr h')
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hc
  exact (Nat.mul_le_mul_left k hc).trans (by rw [mul_add]; exact Nat.add_le_add_right hb _)

/-- A positive fraction of the budget, up to additive error, must remain after
charging the primes absent from 2^a+1 and all valuation excess above one.
Only the two exceptional residue classes contribute to that excess. -/
def H2 : Prop :=
  ∃ d B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    let a := padicValNat 2 n
    let S := n.primeFactors.erase 2
    let T := S.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 7)
    d * ((S \ (2 ^ a + 1 : ℕ).primeFactors).card +
      (S.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 3)).card +
      ((∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2) - T.card)) +
      a ≤ d * a + B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R27.H2 := by
  intro supply ⟨d, B, gap⟩
  refine ⟨2 * B + 1 + (2 * d) * 2 ^ (2 * d), ?_⟩
  intro n hn ha he part budget _ _
  have g := gap n hn ha he
  dsimp only at g
  let a := padicValNat 2 n
  let S := n.primeFactors.erase 2
  let P := (2 ^ a + 1 : ℕ).primeFactors
  have hc : S.card ≤ (S \ P).card + P.card := by
    have sub : S ⊆ (S \ P) ∪ P := by
      intro p h
      by_cases hp : p ∈ P
      · exact mem_union_right _ hp
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hp⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have h : a ≤ d * P.card + B := by
    have aux : a ≤ (S \ P).card +
        (S.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 3)).card +
        ((∑ p ∈ S.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 7),
          (1 + p ^ n.factorization p).factorization 2) -
          (S.filter (fun p => Odd (n.factorization p) ∧ p % 8 = 7)).card) + P.card := by
      unfold P S a at *
      omega
    have hm := Nat.mul_le_mul_left d aux
    rw [mul_add] at hm
    unfold P S a at *
    omega
  have hs := supply a (2 * d)
  rw [mul_assoc] at hs
  unfold P at h
  omega

end OMA.R_Erdos1052_erdos_1052_R27_H2_R1
