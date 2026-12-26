import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_R1

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_R1_H2_R1

/-- A finite moment bound for a family of sets with no k-element subset
in any fiber. This follows by bounding each summand separately. -/
def H1 : Prop :=
  ∀ (D : Finset ℕ) (F : ℕ → Finset ℕ) (k d : ℕ),
    (∀ n ∈ D, ∀ s : Finset ℕ, s ⊆ F n → s.card ≠ k) →
    (∑ n ∈ D, (F n).card ^ d) ≤ D.card * k ^ d

/-- A lower bound for ordinary moments of truncated odd-prime difference
counts. The power counts ordered tuples with repetitions allowed.
The order m² allows even very sparse large values to contribute. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 1 ≤ N ∧
    let P := fun a : ℕ => ∑ i ∈ Finset.Icc 1 a, Nat.nth Nat.Prime i
    N * m ^ (m ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 N,
        ((Finset.range N).filter (fun a =>
          P a + n ∈ (Finset.range (N + 1)).image P)).card ^ (m ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos358_erdos_358_variants_prime_set_R1.H2 := by
  intro bound moments k
  obtain ⟨N, hN, h⟩ := moments (k + 1) (by omega)
  let P := fun a : ℕ => ∑ i ∈ Finset.Icc 1 a, Nat.nth Nat.Prime i
  let F := fun n : ℕ => (Finset.range N).filter (fun a =>
    P a + n ∈ (Finset.range (N + 1)).image P)
  by_contra fail
  have upper := bound (Finset.Icc 1 N) F k ((k + 1) ^ 2) (by
    intro n hn s hs hk
    apply fail
    refine ⟨n, (Finset.mem_Icc.mp hn).1, s, hk, ?_⟩
    intro a ha
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hs ha)).2
    exact ⟨b, hb.symm⟩)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at upper
  exact (not_lt_of_ge (le_trans h upper))
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self k)
      (by positivity)) hN)

end OMA.R_Erdos358_erdos_358_variants_prime_set_R1_H2_R1
