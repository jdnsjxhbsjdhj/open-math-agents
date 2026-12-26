import OMAReductions.R_Erdos1055_erdos_1055_R1

namespace OMA.R_Erdos1055_erdos_1055_R1_H2_R1

open Erdos1055

/-- The base arithmetic problem: unbounded primes one below a 3-smooth number. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ q : ℕ, B < q ∧ q.Prime ∧ (q + 1).primeFactors ⊆ {2, 3}

/-- A single extension suffices for each sufficiently large prime t.
The only allowed prime factors of q + 1 are 2, 3 and t, and t must occur. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ t : ℕ, N < t → t.Prime → ∃ q : ℕ, q.Prime ∧
    t ∈ (q + 1).primeFactors ∧ (q + 1).primeFactors ⊆ {2, 3, t}

/-- Computation rules for the strong recursion defining the classes. -/
def H3 : Prop :=
  (∀ x : ℕ, IsOfClass 1 x ↔ (x + 1).primeFactors ⊆ {2, 3}) ∧
  (∀ (n : ℕ+) (x : ℕ), IsOfClass (n + 1) x ↔
    (∀ m : ℕ+, m ≤ n → ¬ IsOfClass m x) ∧
    (∀ t ∈ (x + 1).primeFactors, ∃ m : ℕ+, m ≤ n ∧ IsOfClass m t) ∧
    (∃ t ∈ (x + 1).primeFactors, ∀ m : ℕ+, m ≤ n → IsOfClass m t → m = n))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1055_erdos_1055_R1.H2 := by
  rintro seeds ⟨N, extend⟩ ⟨base, step⟩
  have small : ∀ x : ℕ, x ∈ ({2, 3} : Finset ℕ) → IsOfClass 1 x := by
    intro x hx
    rw [base]
    simp at hx
    rcases hx with rfl | rfl
    · change Nat.primeFactors 3 ⊆ {2, 3}
      rw [Nat.prime_three.primeFactors]
      simp
    · change Nat.primeFactors (2 ^ 2) ⊆ {2, 3}
      rw [Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two]
      simp
  -- Carry exclusion of lower classes along with the prime at each stage.
  have unbounded (r : ℕ+) (B : ℕ) : ∃ q : ℕ, B < q ∧ q.Prime ∧ IsOfClass r q ∧
      ∀ m : ℕ+, m < r → ¬ IsOfClass m q := by
    induction r using PNat.recOn generalizing B with
    | one =>
      obtain ⟨q, hq, prime, hs⟩ := seeds B
      exact ⟨q, hq, prime, (base q).mpr hs, fun m hm => (not_lt_of_ge (PNat.one_le m) hm).elim⟩
    | succ n ih =>
      obtain ⟨t, ht, pt, ct, lower⟩ := ih (max N (B + 3))
      obtain ⟨hN, hB⟩ := max_lt_iff.mp ht
      obtain ⟨q, pq, htq, support⟩ := extend t hN pt
      have ht_le := Nat.le_of_mem_primeFactors htq
      have rank (m : ℕ+) (hm : m ≤ n) (hc : IsOfClass m t) : m = n :=
        hm.eq_or_lt.resolve_right (fun h => lower m h hc)
      -- The factor t excludes class 1 by size and all other lower classes by rank.
      have exclude (m : ℕ+) (hm : m ≤ n) : ¬ IsOfClass m q := by
        intro hc
        induction m using PNat.recOn with
        | one =>
          have h := (base q).mp hc htq
          simp at h
          omega
        | succ k _ =>
          obtain ⟨j, hj, hju⟩ := ((step k q).mp hc).2.1 t htq
          exact lower j (lt_of_le_of_lt hj (PNat.add_one_le_iff.mp hm)) hju
      refine ⟨q, by omega, pq, (step n q).mpr ⟨exclude, ?_, t, htq, rank⟩,
        fun m hm => exclude m (PNat.lt_add_one_iff.mp hm)⟩
      intro x hx
      by_cases he : x = t
      · subst x
        exact ⟨n, le_rfl, ct⟩
      · refine ⟨1, PNat.one_le n, small x ?_⟩
        simpa [he] using support hx
  intro r p _
  obtain ⟨q, hq, prime, hc, _⟩ := unbounded r p
  exact ⟨q, hq, prime, hc⟩

end OMA.R_Erdos1055_erdos_1055_R1_H2_R1
