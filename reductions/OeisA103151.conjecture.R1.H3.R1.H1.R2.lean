import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1

-- Reduction OeisA103151.conjecture.R1.H3.R1.H1.R2 of step OeisA103151.conjecture.R1.H3.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R2

open OeisA103151

-- A bounded search for witnesses, independent of the analytic estimates.
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n < 10000000 → n % 6 = 0 → ¬ (2 * n - 5).Prime →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧ (2 * n + 1 - 2 * p).Prime

-- Lower bound on the support of a binary prime-power convolution.
-- The elements of S index distinct representations by their first coordinate.
def H2 : Prop :=
  ∀ n : ℕ, 10000000 ≤ n → n % 6 = 0 → ¬ (2 * n - 5).Prime →
    ∃ S : Finset ℕ, 4 * Nat.sqrt (2 * n + 1) < S.card ∧
      ∀ p ∈ S, p ≠ 2 ∧ 2 * p < 2 * n + 1 ∧
        (∃ r k : ℕ, r.Prime ∧ 0 < k ∧ p = r ^ k) ∧
        (∃ r k : ℕ, r.Prime ∧ 0 < k ∧ 2 * n + 1 - 2 * p = r ^ k)

-- A one-variable counting estimate independent of the linear relation.
def H3 : Prop :=
  ∀ x : ℕ, 20000001 ≤ x →
    ∃ B : Finset ℕ, B.card ≤ 2 * Nat.sqrt x ∧
      ∀ y : ℕ, y ≤ x → (∃ r k : ℕ, r.Prime ∧ 0 < k ∧ y = r ^ k) →
        ¬ y.Prime → y ∈ B

lemma counted (n p : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (hlt : 2 * p < 2 * n + 1) (hq : (2 * n + 1 - 2 * p).Prime) : a n ≥ 1 := by
  have h : 0 < a n := by
    unfold a
    apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hne, hlt, hq⟩⟩
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA103151_conjecture_R1_H3_R1.H1 := by
  intro small corr powers n hn hmod hcomp heven
  have h6 : n % 6 = 0 := by omega
  by_cases h : n < 10000000
  · obtain ⟨p, hp, hne, hlt, hq⟩ := small n hn h h6 hcomp
    exact counted n p hp hne hlt hq
  obtain ⟨S, hs, rep⟩ := corr n (by omega) h6 hcomp
  obtain ⟨B, hb, cover⟩ := powers (2 * n + 1) (by omega)
  -- Each bad second coordinate excludes at most one first coordinate.
  let f : ℕ → ℕ := fun q => (2 * n + 1 - q) / 2
  have hi : (B.image f).card ≤ B.card := Finset.card_image_le
  have hu := Finset.card_union_le B (B.image f)
  by_contra none
  have sub : S ⊆ B ∪ B.image f := by
    intro p hmem
    obtain ⟨hne, hlt, pp, pq⟩ := rep p hmem
    apply Finset.mem_union.mpr
    by_cases hp : p.Prime
    · right
      have bad : ¬ (2 * n + 1 - 2 * p).Prime :=
        fun hq => none (counted n p hp hne hlt hq)
      apply Finset.mem_image.mpr
      refine ⟨2 * n + 1 - 2 * p, cover (2 * n + 1 - 2 * p) (by omega) pq bad, ?_⟩
      dsimp [f]
      omega
    · exact Or.inl (cover p (by omega) pp hp)
  have hs' := Finset.card_le_card sub
  omega

end OMA.R_OeisA103151_conjecture_R1_H3_R1_H1_R2
