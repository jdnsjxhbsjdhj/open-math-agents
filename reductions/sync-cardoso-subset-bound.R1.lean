import OMAStatements.S_sync_cardoso_subset_bound
import Mathlib

/-!
Reduction of `sync-cardoso-subset-bound` by proving the exact singleton case
`S.card = 1` directly (the empty word merges `{q}` and satisfies
`0 + ceilDiv (n - 1) 1 * (2n - ceilDiv n 1 - 1) = (n - 1)²`) and proving
`ceilDiv a 1 = a`, then splitting all remaining subsets (`2 ≤ S.card ≤ n`) into:
* `H1`: full-set synchronization (`S.card = n`, Černý's `(n - 1)²` bound);
* `H2`: small proper subsets (`2 ≤ S.card` and `2 * S.card ≤ n`);
* `H3`: large proper subsets (`S.card < n` and `n < 2 * S.card`).
-/

namespace OMA.R_sync_cardoso_subset_bound_R1

open OMA.S_sync_cardoso_subset_bound

private lemma ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  unfold ceilDiv; simp

private lemma base_card_one {n k : ℕ} (δ : Aut n k) (S : Finset (Fin n)) (hS : S.card = 1) :
    ∃ w : List (Fin k),
      w.length + ceilDiv (n - 1) 1 * (2 * n - 1 * ceilDiv n 1 - 1) ≤ (n - 1) ^ 2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hS
  refine ⟨[], ?_, q, fun p hp => by simp [Finset.mem_singleton.mp hp, act]⟩
  simp only [List.length_nil, zero_add, ceilDiv_one, one_mul]
  have heq : 2 * n - n - 1 = n - 1 := by omega
  rw [heq, sq]

/-- Full-set synchronization (`S.card = n`, Černý's `(n - 1)²` bound). -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    1 ≤ n →
    ∃ w : List (Fin k), w.length ≤ (n - 1) ^ 2 ∧ Reset δ w

/-- Small proper subsets (`2 ≤ S.card` and `2 * S.card ≤ n`). -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    ∀ S : Finset (Fin n), 2 ≤ S.card → 2 * S.card ≤ n →
    let s := S.card
    ∃ w : List (Fin k), w.length + ceilDiv (n - s) s * (2 * n - s * ceilDiv n s - 1) ≤ (n - 1) ^ 2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

/-- Large proper subsets (`S.card < n` and `n < 2 * S.card`, `2 ≤ S.card`). -/
def H3 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card < n → n < 2 * S.card →
    let s := S.card
    ∃ w : List (Fin k), w.length + ceilDiv (n - s) s * (2 * n - s * ceilDiv n s - 1) ≤ (n - 1) ^ 2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sync_cardoso_subset_bound.main := by
  intro h1 h2 h3 n k δ hreset S hne
  have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hs_le : S.card ≤ n := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_fin] using this
  by_cases hs1 : S.card = 1
  · dsimp only
    rw [hs1]
    exact base_card_one δ S hs1
  · by_cases hsn : S.card = n
    · dsimp only
      rw [hsn]
      obtain ⟨w, hwl, q, hq⟩ := h1 n k δ hreset (by omega)
      refine ⟨w, ?_, q, fun p _ => hq p⟩
      have hcd : ceilDiv (n - n) n = 0 := by
        unfold ceilDiv; simp only [Nat.sub_self, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      rw [hcd, zero_mul, add_zero]
      exact hwl
    · by_cases hhalf : 2 * S.card ≤ n
      · exact h2 n k δ hreset S (by omega) hhalf
      · exact h3 n k δ hreset S (by omega) (by omega) (by omega)

end OMA.R_sync_cardoso_subset_bound_R1
