import OMAReductions.R_Erdos385_erdos_385_parts_ii_R1

namespace OMA.R_Erdos385_erdos_385_parts_ii_R1_H2_R1

open Finset Filter

/-- Three distinct prime divisors above the cube root would have product exceeding m. -/
def H1 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 0 < m →
    (∀ r ∈ S, r.Prime ∧ m < r ^ 3 ∧ r ∣ m) → #S ≤ 2

/-- Count primes by the least factor of the floor quotient, allowing even zero remainder. -/
def H2 : Prop :=
  ∀ T : ℕ, ∀ᶠ n : ℕ in atTop, (∀ J : ℕ, 1 ≤ J → 2 * J + 2 ≤ n →
      (∀ k ∈ Icc J (2 * J), ∃ p ∈ Nat.primesLE (2 * J + T), (n : ZMod p) = (k : ZMod p)) ∨
      ∃ k ∈ Icc J (2 * J), (n - k).Prime) →
    ∀ p q : ℕ, p.Prime → q.Composite → p ≤ q.minFac → T + 1 < p →
      n + T = p * (q + 1) → ∃ S : Finset ℕ, 2 * (T + 1) < #S ∧
        ∀ r ∈ S, r.Prime ∧ n + T < r ^ 3 ∧ 2 ≤ (n + T) / r ∧
          (n + T) % r < ((n + T) / r).minFac

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_parts_ii_R1.H2 := by
  intro bound many T
  filter_upwards [many T, eventually_ge_atTop 1] with n hn hn1
  intro screen p q hp hq hmin hT he
  obtain ⟨S, hsize, good⟩ := hn screen p q hp hq hmin hT he
  let N := n + T
  let B := fun i : ℕ => S.filter (fun r => r ∣ N - i)
  have small : ∀ i ∈ range (T + 1), #(B i) ≤ 2 := by
    intro i hi
    have hi' := mem_range.mp hi
    apply bound (N - i) _ (by dsimp [N]; omega)
    intro r hr
    obtain ⟨hs, hd⟩ := mem_filter.mp hr
    exact ⟨(good r hs).1, lt_of_le_of_lt (Nat.sub_le N i) (good r hs).2.1, hd⟩
  have total : #((range (T + 1)).biUnion B) ≤ 2 * (T + 1) := by
    calc
      _ ≤ ∑ i ∈ range (T + 1), #(B i) := card_biUnion_le
      _ ≤ ∑ _i ∈ range (T + 1), 2 := sum_le_sum small
      _ = _ := by simp [mul_comm]
  obtain ⟨r, hr, hout⟩ := not_subset.mp
    (show ¬ S ⊆ (range (T + 1)).biUnion B from
      fun h => (not_le.mpr hsize) ((card_le_card h).trans total))
  obtain ⟨prime, _, hdiv, rough⟩ := good r hr
  have eq : N - N % r = r * (N / r) := by have := Nat.mod_add_div N r; omega
  have large : T < N % r := by
    by_contra! h
    apply hout
    refine mem_biUnion.mpr ⟨N % r, mem_range.mpr (by omega), mem_filter.mpr ⟨hr, ?_⟩⟩
    rw [eq]
    exact dvd_mul_right _ _
  change 2 ≤ N / r at hdiv
  have hprod := Nat.mul_le_mul prime.two_le hdiv
  refine ⟨N % r, large, show N % r + 1 < N by omega, ?_, ?_⟩
  · rw [show n + T = N from rfl, eq]
    exact Nat.not_prime_mul prime.ne_one (by omega)
  intro s hs hle hd
  change s ∣ N - N % r at hd
  rw [eq] at hd
  rcases hs.dvd_mul.mp hd with h | h
  · exact (not_le.mpr (Nat.mod_lt N prime.pos)) ((prime.eq_one_or_self_of_dvd s h).resolve_left hs.ne_one ▸ hle)
  · exact (not_le.mpr rough) ((Nat.minFac_le_of_dvd hs.two_le h).trans hle)

end OMA.R_Erdos385_erdos_385_parts_ii_R1_H2_R1
