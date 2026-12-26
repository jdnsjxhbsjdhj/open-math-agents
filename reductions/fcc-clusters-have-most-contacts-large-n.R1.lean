import OMAStatements.S_fcc_clusters_have_most_contacts_large_n
import Mathlib

/-!
Reduction of `fcc-clusters-have-most-contacts-large-n` by proving the exact
inequality `cA n ≤ c n` for every `n` (via nonemptiness and finiteness of the
contact sets, using a lattice packing along the `x`-axis in `A`) and splitting
the remaining upper bound `c n ≤ cA n` into:
* `H1`: packings whose contact graph is connected;
* `H2`: packings whose contact graph is disconnected.
-/

namespace OMA.R_fcc_clusters_have_most_contacts_large_n_R1

open OMA.S_fcc_clusters_have_most_contacts_large_n

private lemma lattice_line_mem (k : ℕ) :
    (fun a : Fin 3 => if a = 0 then (2 * k : ℝ) / Real.sqrt 2 else 0) ∈ A := by
  refine ⟨fun a => if a = 0 then 2 * (k : ℤ) else 0, ?_, ?_⟩
  · refine ⟨(k : ℤ), by simp; ring⟩
  · intro a; fin_cases a <;> simp

private lemma contacts_set_bddAbove (n : ℕ) :
    BddAbove {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨x, _, rfl⟩
  unfold contacts
  calc Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}
      ≤ (Set.univ : Set (Fin n × Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Nat.card (Fin n × Fin n) := Set.ncard_univ _
    _ = n * n := by simp [Nat.card_eq_fintype_card]

private lemma cA_set_nonempty (n : ℕ) :
    {m | ∃ x : Fin n → Fin 3 → ℝ, (∀ i, x i ∈ A) ∧ Packing x ∧ contacts x = m}.Nonempty := by
  let x : Fin n → Fin 3 → ℝ := fun i a => if a = 0 then (2 * i.val : ℝ) / Real.sqrt 2 else 0
  have hmem : ∀ i, x i ∈ A := fun i => lattice_line_mem i.val
  have hpack : Packing x := by
    intro i j hij
    unfold sqDist
    rw [Fin.sum_univ_three]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 : ℤ) ≤ ((i.val : ℤ) - (j.val : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by omega
        nlinarith
      · have : (1 : ℤ) ≤ (i.val : ℤ) - j.val := by omega
        nlinarith
    have h1r : (1 : ℝ) ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by exact_mod_cast h1
    simp only [x, ↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have heq : ((2 * (i.val : ℝ)) / Real.sqrt 2 - (2 * (j.val : ℝ)) / Real.sqrt 2) ^ 2 =
        2 * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      rw [← sub_div, div_pow, hsq2]; ring
    rw [heq]
    linarith
  exact ⟨contacts x, x, hmem, hpack, rfl⟩

private lemma cA_le_c (n : ℕ) : cA n ≤ c n := by
  unfold cA c
  refine csSup_le (cA_set_nonempty n) ?_
  rintro m ⟨x, _, hpx, rfl⟩
  exact le_csSup (contacts_set_bddAbove n) ⟨x, hpx, rfl⟩

/-- Connected packings: for sufficiently large `n`, every packing whose contact graph is
connected has at most `cA n` contacts. -/
def H1 : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    (SimpleGraph.fromRel fun i j : Fin n => sqDist (x i) (x j) = 1).Connected →
    contacts x ≤ cA n

/-- Disconnected packings: for sufficiently large `n`, every packing whose contact graph is
disconnected has at most `cA n` contacts. -/
def H2 : Prop :=
  ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ x : Fin n → Fin 3 → ℝ, Packing x →
    ¬ (SimpleGraph.fromRel fun i j : Fin n => sqDist (x i) (x j) = 1).Connected →
    contacts x ≤ cA n

theorem main : H1 → H2 → type_of% @OMA.S_fcc_clusters_have_most_contacts_large_n.main := by
  rintro ⟨n₁, h1⟩ ⟨n₂, h2⟩
  refine ⟨max n₁ n₂, fun n hn => le_antisymm ?_ (cA_le_c n)⟩
  unfold c
  obtain ⟨_, x0, _, hpx0, rfl⟩ := cA_set_nonempty n
  refine csSup_le ⟨contacts x0, x0, hpx0, rfl⟩ ?_
  rintro m ⟨x, hpx, rfl⟩
  by_cases hc : (SimpleGraph.fromRel fun i j : Fin n => sqDist (x i) (x j) = 1).Connected
  · exact h1 n (le_trans (le_max_left _ _) hn) x hpx hc
  · exact h2 n (le_trans (le_max_right _ _) hn) x hpx hc

end OMA.R_fcc_clusters_have_most_contacts_large_n_R1
