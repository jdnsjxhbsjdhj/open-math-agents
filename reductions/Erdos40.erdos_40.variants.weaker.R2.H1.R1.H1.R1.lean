import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1_H1_R1

open AdditiveCombinatorics Filter Real Set Classical
open OMA.R_Erdos40_erdos_40_variants_weaker_R2

/-- Density forces many close pairs uniformly over dyadic windows. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) →
    ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop] (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ))) →
    ∃ K T : ℕ, 0 < K ∧ ∀ m t : ℕ, T ≤ t → t ≤ m →
      let S := (Finset.Icc 1 (2 ^ (m + t))).filter (· ∈ A)
      t * 2 ^ m ≤ K * ((S ×ˢ S).filter
        (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < 2 ^ m)).card

theorem density_estimate : H1 := by
  intro A hcap hdense
  exact cap_close_pairs_in_dyadic_window hcap hdense

/-- Finite packing problem. If ordered rectangles (including touching pairs)
have distinct diagonal sums, some window up to a uniform height B has
fewer than t/K close pairs per unit of the distance cutoff. -/
def H2 : Prop :=
  ∀ K T : ℕ, 0 < K → ∃ B : ℕ, ∀ F : Finset ℕ,
    F ⊆ Finset.Icc 1 (2 ^ B) →
    Set.InjOn (fun q : ℕ × ℕ × ℕ ↦ q.2.1 + q.2.2 + q.1)
      {q | 0 < q.1 ∧ q.2.1 + q.1 ≤ q.2.2 ∧
        q.2.1 ∈ F ∧ q.2.1 + q.1 ∈ F ∧ q.2.2 ∈ F ∧ q.2.2 + q.1 ∈ F} →
    ∃ m t : ℕ, T ≤ t ∧ t ≤ m ∧ m + t ≤ B ∧
      let S := F.filter (· ≤ 2 ^ (m + t))
      K * ((S ×ˢ S).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < 2 ^ m)).card < t * 2 ^ m

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1.H1 := by
  intro lower sparse A hcap _ _ _ _ hdense
  obtain ⟨K, T, hK, many⟩ := lower A hcap hdense
  obtain ⟨B, bound⟩ := sparse K T hK
  let F := (Finset.Icc 1 (2 ^ B)).filter (· ∈ A)
  have sub : ∀ x ∈ F, x ∈ A := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  specialize bound F (Finset.filter_subset _ _) ((cap_four_rectangle_sum_inj hcap).mono (by
    rintro q ⟨hd, hxy, hx, hxd, hy, hyd⟩
    exact ⟨hd, hxy, sub _ hx, sub _ hxd, sub _ hy, sub _ hyd⟩))
  obtain ⟨m, t, ht, htm, hb, few⟩ := bound
  have hp : (2 : ℕ) ^ (m + t) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hb
  have eq : F.filter (· ≤ 2 ^ (m + t)) =
      (Finset.Icc 1 (2 ^ (m + t))).filter (· ∈ A) := by
    ext x
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
      fun h ↦ ⟨⟨⟨h.1.1, h.1.2.trans hp⟩, h.2⟩, h.1.2⟩⟩
  dsimp only at few
  rw [eq] at few
  exact (Nat.not_lt_of_ge (many m t ht htm)) few

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1_H1_R1
