import OMAReductions.R_oeis_a284047_R1
import Mathlib

/-!
# A284047: finite prime incidences force a visit

Credit: @Zihanbubu. Source: Ilya Gutkovskiy, https://oeis.org/A284047.
We work with the relational rule in #79316 and the range question from
@eltociear (#205480). No assumption that the walk can always be extended.

Before the first hit of m, each visit to a prime neighbour of m spends
a smaller unused successor of the parity of m. The start at 1 is already
spent. Consequently floor(m/2) incidences suffice, even without any
information on their order. The prime incidence assertion H2 is open.
-/

namespace OMA.R_oeis_a284047_R1_H2_R1
open OMA.S_oeis_a284047 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA284047 a → ∀ m : ℕ, 2 ≤ m → ∀ s : Finset ℕ,
    (∀ i ∈ s, 1 ≤ i ∧ (m + a i).Prime ∧ (m^2 + (a i)^2).Prime) →
    (∀ i ∈ s, ∀ j, 1 ≤ j → j ≤ i+1 → a j ≠ m) →
    s.card < m / 2

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA284047 a → ∀ m : ℕ, 2 ≤ m → ∃ s : Finset ℕ,
    m / 2 ≤ s.card ∧
      ∀ i ∈ s, 1 ≤ i ∧ (m + a i).Prime ∧ (m^2 + (a i)^2).Prime

theorem capacity : H1 := by
  intro a ha m hm s adj miss
  have pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
    by_cases h : n = 1
    · simp [h, ha.1]
    · exact (ha.2 n (by omega)).1.1
  have step (i : ℕ) (hi : i ∈ s) :
      2 ≤ a (i+1) ∧ a (i+1) < m ∧ a (i+1) % 2 = m % 2 := by
    obtain ⟨il, hp, hq⟩ := adj i hi
    have h := ha.2 (i+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have le : a (i+1) ≤ m := h.2
      ⟨by omega, fun j hj hj' => miss i hi j hj (by omega), hp, hq⟩
    have ne := miss i hi (i+1) (by omega) le_rfl
    have no1 := h.1.2.1 1 le_rfl (by omega)
    rw [ha.1] at no1
    have p1 := h.1.1
    have p2 := pos i il
    have u := hp.eq_two_or_odd
    have v := h.1.2.2.1.eq_two_or_odd
    omega
  have fresh (i j : ℕ) (hi : i ∈ s) (hij : i < j) : a (i+1) ≠ a (j+1) := by
    have il := (adj i hi).1
    exact (ha.2 (j+1) (by omega)).1.2.1 (i+1) (by omega) (by omega)
  have card : s.card ≤ (Ico 1 (m/2)).card := by
    apply card_le_card_of_injOn (fun i => a (i+1) / 2)
    · intro i hi
      have h := step i hi
      change a (i+1) / 2 ∈ Ico 1 (m/2)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i hi j hj e
      change a (i+1) / 2 = a (j+1) / 2 at e
      have h := step i hi
      have g := step j hj
      have eq : a (i+1) = a (j+1) := by omega
      rcases lt_trichotomy i j with ij|ij|ij
      · exact False.elim (fresh i j hi ij eq)
      · exact ij
      · exact False.elim (fresh j i hj ij eq.symm)
  rw [Nat.card_Ico] at card
  omega

theorem main : H1 → H2 → OMA.R_oeis_a284047_R1.H2 := by
  intro bound hits a ha m hm
  by_cases h : m = 1
  · exact ⟨1, le_rfl, ha.1.trans h.symm⟩
  have m2 : 2 ≤ m := by omega
  obtain ⟨s, big, adj⟩ := hits a ha m m2
  by_contra miss
  exact Nat.not_lt_of_ge big (bound a ha m m2 s adj
    fun _ _ j hj _ he => miss ⟨j,hj,he⟩)

end OMA.R_oeis_a284047_R1_H2_R1
