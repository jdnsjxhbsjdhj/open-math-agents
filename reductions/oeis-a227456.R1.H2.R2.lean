import OMAReductions.R_oeis_a227456_R1

-- Reduction oeis-a227456.R1.H2.R2 of step oeis-a227456.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a227456_R1_H2_R2

/- A transition from a nonmultiple of three to a positive multiple of
three would give a composite multiple of three. Cut at the unique exit
from the multiples. Allow exceptional endpoints on both sides. -/
def H1 : Prop :=
  ∀ n : ℕ, 120 ≤ n →
    (∃ s : Equiv.Perm (Fin (n + 1)), s 0 = 0 ∧ s (Fin.last n) = 1 ∧
      ∀ k : Fin (n + 1), k ≠ Fin.last n →
        (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime) →
    ∃ E F : Finset ℕ, E.card ≤ (n + 1) / 12 ∧ F.card ≤ (n + 1) / 12 ∧
      ∀ a b : ℕ, 0 < a → a ≤ n + 1 → a % 3 = 0 → a ∉ E →
        b ≤ n + 1 → b % 3 = 2 → b ∉ F →
        ∃ (s : Equiv.Perm (Fin ((n + 1) + 1))) (j : Fin ((n + 1) + 1)),
          s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧ j.val = (n + 1) / 3 ∧
          (s j).val = a ∧ (s (j + 1)).val = b ∧
          ∀ k, k ≠ Fin.last (n + 1) → k ≠ j →
            (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime

/-- A matching of prime edges between two residue classes, with no path constraints. -/
def H2 : Prop :=
  ∀ m : ℕ, 121 ≤ m →
    ∃ (S : Finset ℕ) (f : ℕ → ℕ), 2 * (m / 12) < S.card ∧
      Set.InjOn f (↑S : Set ℕ) ∧
      ∀ a ∈ S, 0 < a ∧ a ≤ m ∧ a % 3 = 0 ∧ f a ≤ m ∧ f a % 3 = 2 ∧
        (4 * (a ^ 2 + f a) - 1).Prime

lemma surviving_edge (S E F : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f (↑S : Set ℕ)) (h : E.card + F.card < S.card) :
    ∃ a ∈ S, a ∉ E ∧ f a ∉ F := by
  classical
  by_contra hn
  have hi : Set.InjOn f (↑(S \ E) : Set ℕ) := by
    intro a ha b hb hab
    exact hf (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
  have hs : (S \ E).image f ⊆ F := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨has, hae⟩ := Finset.mem_sdiff.mp ha
    by_contra hbad
    exact hn ⟨a, has, hae, hbad⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi] at hc
  have hu : S ⊆ E ∪ (S \ E) := by
    intro a ha
    by_cases he : a ∈ E
    · exact Finset.mem_union.mpr (.inl he)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨ha, he⟩))
  have ht := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a227456_R1.H2 := by
  intro paths bridges n hn old
  obtain ⟨E, F, he, hf, build⟩ := paths n hn old
  obtain ⟨S, f, hsize, hinj, edge⟩ := bridges (n + 1) (by omega)
  obtain ⟨a, ha, hae, hbf⟩ := surviving_edge S E F f hinj (by omega)
  obtain ⟨hp, hu, hr, hv, ht, prime⟩ := edge a ha
  obtain ⟨s, j, hz, hl, _, hj, hj', rest⟩ :=
    build a (f a) hp hu hr hae hv ht hbf
  refine ⟨s, hz, hl, ?_⟩
  intro k hk
  by_cases h : k = j
  · subst k
    rw [hj, hj']
    exact prime
  · exact rest k hk h

end OMA.R_oeis_a227456_R1_H2_R2
