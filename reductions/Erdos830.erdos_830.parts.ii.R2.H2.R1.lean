import OMAReductions.R_Erdos830_erdos_830_parts_ii_R2

/-!
Count congruences for the second aliquot step over a small family of large primes.
A nonzero discrepancy has few such prime factors, whereas zero contributes
the entire family. The cutoff on the discrepancy keeps every exact return.
-/

open Finset
open scoped ArithmeticFunction.sigma Classical

namespace OMA.R_Erdos830_erdos_830_parts_ii_R2_H2_R1

/-- Elementary prime packing bound, by taking the j-th power of the
product of the distinct prime divisors of d in P and comparing with x^(2*j). -/
def H1 : Prop :=
  ∀ j x d : ℕ, 1 ≤ j → 2 ≤ x → 0 < d → d ≤ x ^ 2 →
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ x < p ^ j) → (P.filter fun p => p ∣ d).card ≤ 2 * j

/-- Lower bound on total modular incidences. Only divisibility tests
are imposed on the discrepancy, with no simultaneous congruence required. -/
def H2 : Prop :=
  let partner := fun a : ℕ => σ 1 a - a
  let gap := fun a : ℕ => Nat.dist (σ 1 (partner a)) (a + partner a)
  let starts := fun x : ℕ =>
    (Icc 1 x).filter fun a => a < partner a ∧ partner a ≤ x ∧ gap a ≤ x ^ 2
  ∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ x < p ^ j) ∧ P.card ^ j ≤ x ∧
      (2 * j + 1) * x ≤ ∑ a ∈ starts x, (P.filter fun p => p ∣ gap a).card

theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_ii_R2.H2 := by
  intro pack many j hj
  obtain ⟨X, hX⟩ := many j hj
  refine ⟨max X 2, fun x hx => ?_⟩
  obtain ⟨hxX, hx2⟩ := max_le_iff.mp hx
  obtain ⟨P, hp, hsize, hsum⟩ := hX x hxX
  let partner := fun a : ℕ => σ 1 a - a
  let gap := fun a : ℕ => Nat.dist (σ 1 (partner a)) (a + partner a)
  let starts := fun x : ℕ =>
    (Icc 1 x).filter fun a => a < partner a ∧ partner a ≤ x ∧ gap a ≤ x ^ 2
  let Z := (starts x).filter fun a => gap a = 0
  have hs : (starts x).card ≤ x := by
    unfold starts
    exact (card_filter_le _ _).trans (by simp)
  have bound : x ≤ Z.card * P.card := by
    have h := calc
      (2 * j + 1) * x ≤ ∑ a ∈ starts x, (P.filter fun p => p ∣ gap a).card := hsum
      _ ≤ ∑ a ∈ starts x, (2 * j + if gap a = 0 then P.card else 0) := by
        apply sum_le_sum
        intro a ha
        by_cases hz : gap a = 0
        · rw [if_pos hz]
          exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
        · rw [if_neg hz, add_zero]
          exact pack j x (gap a) hj hx2 (Nat.pos_of_ne_zero hz)
            (mem_filter.mp ha).2.2.2 P hp
      _ = (starts x).card * (2 * j) + Z.card * P.card := by
        rw [sum_add_distrib, ← sum_filter]
        simp [Z]
      _ ≤ x * (2 * j) + Z.card * P.card := by gcongr
    rw [add_mul, one_mul, mul_comm (2 * j)] at h
    exact Nat.le_of_add_le_add_left h
  have power : x ^ (j - 1) ≤ Z.card ^ j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
    calc
      x ^ (j - 1) * x = x ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj]
      _ ≤ (Z.card * P.card) ^ j := Nat.pow_le_pow_left bound j
      _ ≤ Z.card ^ j * x := by rw [mul_pow]; gcongr
  refine power.trans (Nat.pow_le_pow_left ?_ j)
  apply card_le_card_of_injOn (fun a => (a, partner a))
  · intro a ha
    obtain ⟨ha', hz⟩ := mem_filter.mp ha
    obtain ⟨hai, hab, hbx, _⟩ := mem_filter.mp ha'
    have ha1 := (mem_Icc.mp hai).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hai, mem_Icc.mpr ⟨ha1.trans hab.le, hbx⟩⟩,
      hab.le, ?_⟩
    change IsAmicable a (partner a)
    refine ⟨?_, ?_, hab.ne⟩
    · change a < partner a at hab
      unfold partner at hab ⊢
      omega
    · change gap a = 0 at hz
      unfold gap Nat.dist at hz
      omega
  · intro a _ b _ h
    exact congrArg Prod.fst h

end OMA.R_Erdos830_erdos_830_parts_ii_R2_H2_R1
