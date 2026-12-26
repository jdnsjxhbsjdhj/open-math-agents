import OMAStatements.S_truncated_octahedron_clusters_most_contacts
import Mathlib

/-!
Reduction of `truncated-octahedron-clusters-most-contacts` by proving the
nonemptiness and finite upper bound for the contact-number set defining `c n`,
and splitting the asymptotic equality into its two mathematically distinct
halves:
* `H1`: upper bound (no unit-diameter sphere packing on `nk k` spheres exceeds
  `6 * nk k - 6 * (8 k² - 11 k + 4)` contacts for large `k`);
* `H2`: lower bound (existence of a packing on `nk k` spheres achieving at
  least `6 * nk k - 6 * (8 k² - 11 k + 4)` contacts, realized by the fcc
  truncated octahedron).
-/

namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1

open OMA.S_truncated_octahedron_clusters_most_contacts

private lemma contacts_set_nonempty (n : ℕ) :
    {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m}.Nonempty := by
  let x : Fin n → Fin 3 → ℝ := fun i a => if a = 0 then (i.val : ℝ) else 0
  have hpack : Packing x := by
    intro i j hij
    unfold sqDist
    rw [Fin.sum_univ_three]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h1 : (1 : ℝ) ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      have hsq : (1 : ℤ) ≤ ((i.val : ℤ) - (j.val : ℤ)) ^ 2 := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by omega
          nlinarith
        · have : (1 : ℤ) ≤ (i.val : ℤ) - j.val := by omega
          nlinarith
      exact_mod_cast hsq
    simp only [x, ↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact h1
  exact ⟨contacts x, x, hpack, rfl⟩

private lemma contacts_set_bddAbove (n : ℕ) :
    BddAbove {m | ∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨x, _, rfl⟩
  unfold contacts
  calc Set.ncard {p : Fin n × Fin n | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1}
      ≤ (Set.univ : Set (Fin n × Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Nat.card (Fin n × Fin n) := Set.ncard_univ _
    _ = n * n := by simp [Nat.card_eq_fintype_card]

/-- Upper bound: for all sufficiently large `k ≥ 2`, every unit-diameter packing of `nk k`
spheres has at most `6 * nk k - 6 * (8 k² - 11 k + 4)` contacts. -/
def H1 : Prop :=
  ∃ k₁ : ℕ, ∀ k ≥ k₁, 2 ≤ k →
    ∀ x : Fin (nk k) → Fin 3 → ℝ, Packing x →
      (contacts x : ℤ) ≤ 6 * nk k - 6 * (8 * (k : ℤ) ^ 2 - 11 * k + 4)

/-- Lower bound: for all sufficiently large `k ≥ 2`, some unit-diameter packing of `nk k`
spheres achieves at least `6 * nk k - 6 * (8 k² - 11 k + 4)` contacts. -/
def H2 : Prop :=
  ∃ k₂ : ℕ, ∀ k ≥ k₂, 2 ≤ k →
    ∃ x : Fin (nk k) → Fin 3 → ℝ, Packing x ∧
      6 * nk k - 6 * (8 * (k : ℤ) ^ 2 - 11 * k + 4) ≤ (contacts x : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_truncated_octahedron_clusters_most_contacts.main := by
  rintro ⟨k₁, h1⟩ ⟨k₂, h2⟩
  refine ⟨max k₁ k₂, fun k hk hk2 => ?_⟩
  have hle : (c (nk k) : ℤ) ≤ 6 * nk k - 6 * (8 * (k : ℤ) ^ 2 - 11 * k + 4) := by
    have hmem : c (nk k) ∈ {m | ∃ x : Fin (nk k) → Fin 3 → ℝ, Packing x ∧ contacts x = m} :=
      Nat.sSup_mem (contacts_set_nonempty (nk k)) (contacts_set_bddAbove (nk k))
    obtain ⟨x, hpx, hcx⟩ := hmem
    rw [← hcx]
    exact h1 k (le_trans (le_max_left _ _) hk) hk2 x hpx
  obtain ⟨x, hpx, hcx⟩ := h2 k (le_trans (le_max_right _ _) hk) hk2
  have hge : contacts x ≤ c (nk k) :=
    le_csSup (contacts_set_bddAbove (nk k)) ⟨x, hpx, rfl⟩
  omega

end OMA.R_truncated_octahedron_clusters_most_contacts_R1
