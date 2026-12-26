import OMAReductions.R_Erdos727_erdos_727_R1

-- Reduction Erdos727.erdos_727.R1.H4.R4 of step Erdos727.erdos_727.R1.H4
-- Credit: @PythonProgrammer77

/-! For a fixed width, deleting any bounded collection of prime tests changes the
density of survivors by zero, uniformly over all long intervals. The remaining
positive upper Banach density assertion concerns only primes beyond the cutoff.
The local estimate is the fixed-prime digit argument used by Pomerance,
Divisors of the Middle Binomial Coefficient (2015), adapted to the squared
product of a whole shifted window. -/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R4

open Finset
open scoped Classical

/-- A fixed set of small primes loses an arbitrarily small proportion in every sufficiently long interval. -/
def H1 : Prop :=
  ∀ k B D : ℕ, ∃ L : ℕ, ∀ a X : ℕ, L ≤ X → ∃ E : Finset ℕ,
    D*E.card ≤ X ∧ ∀ n ∈ Ico a (a+X), n ∉ E → ∀ p ∈ Nat.primesLE B, 2*(∏ i ∈ Icc 1 k, (n+i)).factorization p ≤ n.centralBinom.factorization p

/-- After some fixed prime cutoff, large-prime survivors occupy a positive fraction of arbitrarily long intervals. -/
def H2 : Prop :=
  ∀ k ≥ 4, ∃ B D : ℕ, ∀ L : ℕ, ∃ a X : ℕ, L ≤ X ∧
    X ≤ D * ((Ico a (a+X)).filter (fun n => ∀ p ∈ (∏ i ∈ Icc 1 k, (n+i)).primeFactors,
      B < p → 2*(∏ i ∈ Icc 1 k, (n+i)).factorization p ≤ n.centralBinom.factorization p)).card

theorem main : H1 → H2 → OMA.R_Erdos727_erdos_727_R1.H4 := by
  classical
  intro small large k hk
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨B,D,supply⟩ := large k hk
  obtain ⟨L,cut⟩ := small k B (2*D)
  obtain ⟨a,X,hX,hsize⟩ := supply (L+2*D*(bound+1)+1)
  obtain ⟨E,hE,cover⟩ := cut a X (by omega)
  let G := (Ico a (a+X)).filter (fun n => ∀ p ∈ (∏ i ∈ Icc 1 k, (n+i)).primeFactors,
    B < p → 2*(∏ i ∈ Icc 1 k, (n+i)).factorization p ≤ n.centralBinom.factorization p)
  change X ≤ D*G.card at hsize
  have hex : ∃ n ∈ G, n ∉ E ∧ bound < n := by
    by_contra! missing
    have sub : G ⊆ E ∪ range (bound+1) := by
      intro n hn
      by_cases e : n ∈ E
      · exact mem_union_left _ e
      · exact mem_union_right _ (mem_range.mpr (by have := missing n hn e; omega))
    have hcard := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at hcard
    have scaled := Nat.mul_le_mul_left D hcard
    rw [Nat.mul_add] at scaled
    rw [Nat.mul_assoc] at hE
    rw [Nat.mul_assoc] at hX
    omega
  obtain ⟨n,hn,hne,hgt⟩ := hex
  obtain ⟨hint,hlarge⟩ := mem_filter.mp hn
  refine ⟨n, ?_, hgt⟩
  apply OMA.R_Erdos727_erdos_727_R1.dvd_of_carries
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  rw [← OMA.R_Erdos727_erdos_727_R1.kummer n p prime, ← Nat.centralBinom_eq_two_mul_choose]
  by_cases hl : p ≤ B
  · exact cover n hint hne p (Nat.mem_primesLE.mpr ⟨hl,prime⟩)
  · exact hlarge p hp (by omega)

end OMA.R_Erdos727_erdos_727_R1_H4_R4
