import OMAReductions.R_Erdos1160_erdos_1160_R3

namespace OMA.R_Erdos1160_erdos_1160_R3_H2_R1

open Erdos1160

/-- Finiteness by transport of multiplication tables to a fixed carrier.
This ensures that the target count does not take the infinite-set default. -/
def H1 : Prop := ∀ k : ℕ, k + 1 < 3619 → (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = (2 ^ (k + 1))}).Finite

/-- Direct product cancellation for a single cyclic factor of order two. -/
def H2 : Prop :=
  ∀ k : ℕ, k + 1 < 3619 → ∀ G H : FiniteGrp.{0},
    Nat.card G = 2 ^ k → Nat.card H = 2 ^ k →
    Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (G × Multiplicative (ZMod 2))) = Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (H × Multiplicative (ZMod 2))) → Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G = Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) H

/-- Each non-power of two only needs comparison with its immediate dyadic ceiling. -/
def H3 : Prop :=
  ∀ k n : ℕ, k + 1 < 3619 → 2 ^ k < n → n < 2 ^ (k + 1) →
    g n ≤ g (2 ^ (k + 1))

lemma step (hf : H1) (hc : H2) (k : ℕ) (hk : k + 1 < 3619) :
    g (2 ^ k) ≤ g (2 ^ (k + 1)) := by
  classical
  have reps : ∀ x ∈ Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = (2 ^ k)}, ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ k ∧ Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G = x :=
    fun _ hx => hx
  letI : Nonempty FiniteGrp.{0} := ⟨FiniteGrp.of (Multiplicative (ZMod 2))⟩
  choose! r hr he using reps
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = (2 ^ k)}).ncard ≤ (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = (2 ^ (k + 1))}).ncard
  apply Set.ncard_le_ncard_of_injOn (fun x => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of ((r x) × Multiplicative (ZMod 2)))) _ _ (hf k hk)
  · intro x hx
    refine ⟨FiniteGrp.of ((r x) × Multiplicative (ZMod 2)), ?_, rfl⟩
    change Nat.card (r x × Multiplicative (ZMod 2)) = 2 ^ (k + 1)
    rw [Nat.card_prod, hr x hx, pow_succ]
    have ht : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      change Nat.card (ZMod 2) = 2
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [ht]
  · intro x hx y hy h
    exact (he x hx).symm.trans ((hc k hk (r x) (r y) (hr x hx) (hr y hy) h).trans (he y hy))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R3.H2 := by
  intro hf hc hs n m hm hn hnm
  induction m with
  | zero =>
    rw [pow_zero] at hnm ⊢
    obtain rfl : n = 1 := by omega
    exact le_rfl
  | succ k ih =>
    rcases le_or_gt n (2 ^ k) with h | h
    · exact (ih (by omega) h).trans (step hf hc k hm)
    rcases hnm.eq_or_lt with e | l
    · rw [e]
    exact hs k n hm h l

end OMA.R_Erdos1160_erdos_1160_R3_H2_R1
