import OMAReductions.R_Erdos1146_erdos_1146_R1

namespace OMA.R_Erdos1146_erdos_1146_R1_H2_R1

open scoped Classical

-- A uniform gain is needed only below a cutoff strictly above f(m)/m.
def H1 : Prop :=
  ∀ (f g : ℕ → ℕ) (m K : ℕ), 0 < m → f m < m → 0 < K →
    (∀ n : ℕ, 1 ≤ n → f n ≤ g n) →
    (∀ n : ℕ, 1 ≤ n → n ≤ 2 * m * (n - f n) →
      n ≤ K * (g n - f n)) →
    ∃ r s : ℕ, 0 < s ∧ (∃ N : ℕ, 1 ≤ N ∧ s * f N < r * N) ∧
      ∀ n : ℕ, 1 ≤ n → r * n ≤ s * g n

-- Finite expansion: count distinct vacant endpoints of forward smooth jumps.
-- Only the initial segment through n is constrained.
def H2 : Prop :=
  ∀ p q d : ℕ, 0 < p → 0 < q → 0 < d →
    ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ) (B : Set ℕ), 1 ≤ n →
      (∀ i : ℕ, 1 ≤ i → i ≤ n →
        p * i ≤ q * ((Finset.Ioc 0 i).filter fun x => x ∈ B).card) →
      n ≤ d * (n - ((Finset.Ioc 0 n).filter fun x => x ∈ B).card) →
      n ≤ K * ((Finset.Ioc 0 n).filter fun x =>
        x ∉ B ∧ ∃ y a b : ℕ, (y = 0 ∨ y ∈ B) ∧ x = y + 2 ^ a * 3 ^ b).card

theorem main : H1 → H2 → OMA.R_Erdos1146_erdos_1146_R1.H2 := by
  intro sep expand B hp hm
  obtain ⟨p, q, pp, pq, lower⟩ := hp
  obtain ⟨m, pm, missing⟩ := hm
  obtain ⟨K, pk, gain⟩ := expand p q (2 * m) pp pq (by omega)
  let F := fun n : ℕ => (Finset.Ioc 0 n).filter fun x => x ∈ B
  let G := fun n : ℕ => (Finset.Ioc 0 n).filter fun x =>
    x ∈ B ∨ ∃ a b : ℕ, 2 ^ a * 3 ^ b ≤ x ∧
      (x = 2 ^ a * 3 ^ b ∨ x - 2 ^ a * 3 ^ b ∈ B)
  have sub (n : ℕ) : F n ⊆ G n := by
    intro x hx
    obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hi, Or.inl hb⟩
  apply sep (fun n => (F n).card) (fun n => (G n).card) m K pm _ pk
    (fun n _ => Finset.card_le_card (sub n))
  · intro n hn holes
    refine (gain n B hn (fun i hi _ => lower i hi) holes).trans ?_
    apply Nat.mul_le_mul_left
    rw [← Finset.card_sdiff_of_subset (sub n)]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hi, out, y, a, b, hy, eq⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hi, Or.inr
      ⟨a, b, by omega, ?_⟩⟩, fun hf => out (Finset.mem_filter.mp hf).2⟩
    rcases hy with h | h
    · left
      omega
    · right
      rwa [eq, Nat.add_sub_cancel]
  · have strict : F m ⊂ Finset.Ioc 0 m := by
      refine ⟨Finset.filter_subset _ _, fun rev => missing ?_⟩
      exact (Finset.mem_filter.mp (rev (Finset.mem_Ioc.mpr ⟨pm, le_rfl⟩))).2
    simpa using Finset.card_lt_card strict

end OMA.R_Erdos1146_erdos_1146_R1_H2_R1
