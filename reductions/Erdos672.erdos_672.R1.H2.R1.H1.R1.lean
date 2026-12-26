import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1

namespace OMA.R_Erdos672_erdos_672_R1_H2_R1_H1_R1

/-- Search for a modular orbit hitting the prescribed tables. Only the first two
residues need order and coprimality tests. The coefficient test is one power test. -/
def H1 : Prop :=
  ∃ (k p m s d b : ℕ) (a : ℕ → ℕ),
    4 ≤ k ∧ p.Prime ∧
    (∀ i < k, a i ∣ primorial (k - 1) ^ (p - 1)) ∧
    (∏ i ∈ Finset.range k, a i) = b ^ p ∧
    (s % m).Coprime ((s + d) % m) ∧ s % m < (s + d) % m ∧
    ∀ i < k, (s + i * d) % m ∈
      ((Finset.range m).filter fun x => 0 < a i * x ^ p ∧ 2 * (a i * x ^ p) < m).image
        (fun x => (a i * x ^ p) % m)

/-- Valuations of a nonzero product that is a power, for arbitrary finite families. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ → ℕ) (b p : ℕ),
    (∀ i ∈ S, a i ≠ 0) → (∏ i ∈ S, a i) = b ^ p →
    ∀ r : ℕ, p ∣ ∑ i ∈ S, (a i).factorization r

theorem main : H1 → H2 → OMA.R_Erdos672_erdos_672_R1_H2_R1.H1 := by
  intro horbit hval
  obtain ⟨k, p, m, s, d, b, a, hk, hp, ha, hb, hc, hs, hits⟩ := horbit
  have roots (i : ℕ) : ∃ x : ℕ, i < k →
      0 < a i * x ^ p ∧ 2 * (a i * x ^ p) < m ∧
      a i * x ^ p = (s + i * d) % m := by
    by_cases hi : i < k
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hits i hi)
      obtain ⟨_, hpos, hsmall⟩ := Finset.mem_filter.mp hx
      change a i * x ^ p % m = _ at he
      rw [Nat.mod_eq_of_lt (by omega : a i * x ^ p < m)] at he
      exact ⟨x, fun _ => ⟨hpos, hsmall, he⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using roots
  let t := fun i => a i * x i ^ p
  have he (i : ℕ) (hi : i < k) : t i = (s + i * d) % m := (hx i hi).2.2
  have hzero : t 0 = s % m := by simpa using he 0 (by omega)
  have hone : t 1 = (s + d) % m := by simpa using he 1 (by omega)
  refine ⟨k, p, a, x, hk, hp, fun i hi => (hx i hi).1, ?_, ?_, ?_, ha, ?_⟩
  · change (t 0).Coprime (t 1)
    rwa [hzero, hone]
  · change t 0 < t 1
    rwa [hzero, hone]
  · intro i hi
    change t (i + 2) + t i = 2 * t (i + 1)
    have small (j : ℕ) (hj : j < k) : 2 * t j < m := (hx j hj).2.1
    have hleft : t (i + 2) + t i < m := by
      have := small i (by omega)
      have := small (i + 2) hi
      omega
    have hright := small (i + 1) (by omega)
    rw [← Nat.mod_eq_of_lt hleft, ← Nat.mod_eq_of_lt hright, two_mul,
      he (i + 2) hi, he i (by omega), he (i + 1) (by omega),
      ← Nat.add_mod, ← Nat.add_mod]
    congr 1
    ring
  · intro r _ _
    apply hval (Finset.range k) a b p _ hb r
    intro i hi hz
    have hpos := (hx i (Finset.mem_range.mp hi)).1
    simp [hz] at hpos

end OMA.R_Erdos672_erdos_672_R1_H2_R1_H1_R1
