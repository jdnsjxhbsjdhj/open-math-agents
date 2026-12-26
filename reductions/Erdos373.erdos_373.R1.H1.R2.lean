import OMAReductions.R_Erdos373_erdos_373_R1

/-!
Writing n = m(m+1) = a x³ turns the consecutive pair into the integral
point (x, 2m+1) on y² = 4a x³ + 1. The coefficient a costs at most two
copies of the radical. Thus only points with x larger than a require a
height estimate. H2 is an open polynomial height problem for this family.
-/

namespace OMA.R_Erdos373_erdos_373_R1_H1_R2

/-- Extract the cube part by reducing each prime exponent modulo three. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ a x : ℕ, 0 < a ∧ n = a * x ^ 3 ∧
    a ≤ (∏ p ∈ n.primeFactors, p) ^ 2

/-- Uniform bound on the large abscissas in a family of cubic twists. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a x y : ℕ, 0 < a → a < x → y ^ 2 = 4 * a * x ^ 3 + 1 →
    x ≤ (2 * a) ^ C

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_R1.H1 := by
  rintro extract ⟨C, height⟩
  refine ⟨2 + 3 * (3 * (C + 1)), (Set.finite_singleton 0).subset ?_⟩
  intro m hm
  by_cases h : m = 0
  · exact h
  exfalso
  have mp : 0 < m := Nat.pos_of_ne_zero h
  have np : 0 < m * (m + 1) := by positivity
  obtain ⟨a, x, ha, he, hb⟩ := extract _ np
  let R := ∏ p ∈ (m * (m + 1)).primeFactors, p
  have hr : 2 ≤ R := by
    have hd : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨k + 1, by omega⟩ _
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    · exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, np.ne'⟩)
  have hx : x ≤ R ^ (3 * (C + 1)) := by
    rw [pow_mul]
    have ht : 2 * a ≤ R ^ 3 := by
      rw [show 3 = 1 + 2 by decide, pow_add, pow_one]
      exact Nat.mul_le_mul hr hb
    rcases le_or_gt x a with hxa | hax
    · exact (hxa.trans (by omega : a ≤ R ^ 3)).trans
        (Nat.le_self_pow (by omega) _)
    have hy : (2 * m + 1) ^ 2 = 4 * a * x ^ 3 + 1 := by
      calc
        _ = 4 * (m * (m + 1)) + 1 := by ring
        _ = _ := by rw [he]; ring
    exact (height a x _ ha hax hy).trans ((Nat.pow_le_pow_left ht C).trans
      (Nat.pow_le_pow_right (by positivity) (by omega)))
  apply Nat.not_lt_of_ge _ hm
  calc
    m + 1 ≤ m * (m + 1) := Nat.le_mul_of_pos_left _ mp
    _ = a * x ^ 3 := he
    _ ≤ R ^ 2 * (R ^ (3 * (C + 1))) ^ 3 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hx 3)
    _ = R ^ (2 + 3 * (3 * (C + 1))) := by rw [pow_add, mul_comm 3 (3 * (C + 1)), pow_mul R (3 * (C + 1))]

end OMA.R_Erdos373_erdos_373_R1_H1_R2
