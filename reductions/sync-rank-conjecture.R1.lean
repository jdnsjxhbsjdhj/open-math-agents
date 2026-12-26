import OMAStatements.S_sync_rank_conjecture
import Mathlib

/-!
Reduction of `sync-rank-conjecture` by proving the exact base case `n = 1`
(the empty word achieves minimum rank `1` and length `0`) and the full-rank
(permutation automaton) case directly (every word acts injectively, so the
empty word achieves minimum rank `n` and length `0`), then splitting all
remaining automata (`2 ≤ n` with some non-injective letter) into:
* `H1`: synchronizing automata (minimum rank `1`, i.e., Černý's conjecture);
* `H2`: non-synchronizing automata (minimum rank at least `2`).
-/

namespace OMA.R_sync_rank_conjecture_R1

open OMA.S_sync_rank_conjecture

private lemma rank_ge_one {n k : ℕ} (hn : 1 ≤ n) (δ : Aut n k) (w : List (Fin k)) :
    1 ≤ rank δ w := by
  unfold rank
  exact Finset.card_pos.mpr ⟨act δ w ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private lemma rank_nil (n k : ℕ) (δ : Aut n k) : rank δ [] = n := by
  unfold rank act
  have : (fun q : Fin n => List.foldl δ q []) = id := by ext q; rfl
  simp [this]

private lemma permutation_case {n k : ℕ} (δ : Aut n k)
    (hperm : ∀ a : Fin k, Function.Injective (fun q : Fin n => δ q a)) :
    ∃ w : List (Fin k), (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w) ^ 2 := by
  refine ⟨[], fun v => ?_, by simp [rank_nil]⟩
  rw [rank_nil]
  have hinj : Function.Injective (act δ v) := by
    induction v with
    | nil => intro x y h; simpa [act] using h
    | cons a tl ih =>
      intro x y h
      have h1 : act δ tl (δ x a) = act δ tl (δ y a) := by simpa [act] using h
      exact hperm a (ih h1)
  unfold rank
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma exists_min_rank {n k : ℕ} (hn : 1 ≤ n) (δ : Aut n k) :
    ∃ r : ℕ, 1 ≤ r ∧ (∃ w : List (Fin k), rank δ w = r) ∧
      ∀ v : List (Fin k), r ≤ rank δ v := by
  classical
  let P : ℕ → Prop := fun r => ∃ w : List (Fin k), rank δ w = r
  have hex : ∃ r, P r := ⟨rank δ [], [], rfl⟩
  let r := Nat.find hex
  have hr : P r := Nat.find_spec hex
  obtain ⟨w, hw⟩ := hr
  refine ⟨r, hw ▸ rank_ge_one hn δ w, ⟨w, hw⟩, fun v => Nat.find_min' hex ⟨v, rfl⟩⟩

/-- Synchronizing automata on `n ≥ 2` states (minimum rank equals `1`, Černý bound). -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 2 ≤ n →
    (∃ v : List (Fin k), rank δ v = 1) →
    ∃ w : List (Fin k), rank δ w = 1 ∧ w.length ≤ (n - 1) ^ 2

/-- Non-synchronizing automata on `n ≥ 2` states with minimum rank at least `2`. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 2 ≤ n →
    (∃ a : Fin k, ¬ Function.Injective (fun q : Fin n => δ q a)) →
    (∀ v : List (Fin k), 2 ≤ rank δ v) →
    ∃ w : List (Fin k), (∀ v, rank δ w ≤ rank δ v) ∧ w.length ≤ (n - rank δ w) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_sync_rank_conjecture.main := by
  intro h1 h2 n k δ hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨[], fun v => ?_, by simp [rank_nil]⟩
    rw [rank_nil]; exact rank_ge_one hn δ v
  · by_cases hperm : ∀ a : Fin k, Function.Injective (fun q : Fin n => δ q a)
    · exact permutation_case δ hperm
    · push Not at hperm
      by_cases hsync : ∃ v : List (Fin k), rank δ v = 1
      · obtain ⟨w, hw1, hwl⟩ := h1 n k δ (by omega) hsync
        exact ⟨w, fun v => hw1.symm ▸ rank_ge_one hn δ v, by simpa [hw1] using hwl⟩
      · push Not at hsync
        have hge2 : ∀ v : List (Fin k), 2 ≤ rank δ v := fun v => by
          have := rank_ge_one hn δ v
          have := hsync v
          omega
        exact h2 n k δ (by omega) hperm hge2

end OMA.R_sync_rank_conjecture_R1
