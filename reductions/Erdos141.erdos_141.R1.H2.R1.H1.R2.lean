import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1

namespace OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2

/-- Finite sieving by CRT. Assign each unwanted offset a distinct prime
larger than the interval, and take their product as the modulus. -/
def H1 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ), (∀ s ∈ S, s ≤ L) →
    ∃ a M : ℕ, 0 < M ∧ (∀ s ∈ S, Nat.Coprime (a + s) M) ∧
      ∀ t ≤ L, t ∉ S → ∃ q : ℕ, 1 < q ∧ q ∣ M ∧ q ∣ a + t

/-- Prime tuples in a compatible residue class, restricted to equally
spaced offsets. Only one translate beyond the modulus is needed. -/
def H2 : Prop :=
  ∀ (k d a M : ℕ), 11 ≤ k → 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ b : ℕ, ∀ i < k, ¬ q ∣ b + i * d) →
    (∀ i < k, Nat.Coprime (a + i * d) M) →
    ∃ x : ℕ, M < a + M * x ∧ ∀ i < k, (a + M * x + i * d).Prime

lemma admissible (k q : ℕ) (hq : q.Prime) :
    ∃ b : ℕ, ∀ i < k, ¬ q ∣ b + i * k.factorial := by
  by_cases h : q ≤ k
  · refine ⟨1, fun i _ hi => hq.not_dvd_one ?_⟩
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (hq.dvd_factorial.mpr h) i)).mpr hi
  · refine ⟨k.factorial, fun i hi hd => ?_⟩
    rw [add_comm, ← Nat.succ_mul] at hd
    rcases hq.dvd_mul.mp hd with hdiv | hdiv
    · exact h (le_trans (Nat.le_of_dvd (Nat.succ_pos i) hdiv) hi)
    · exact h (hq.dvd_factorial.mp hdiv)

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_R1_H2_R1.H1 := by
  intro sieve tuples k hk
  let d := k.factorial
  have hd : 0 < d := Nat.factorial_pos k
  let S := (Finset.range k).image (fun i => i * d)
  have mem (i : ℕ) (hi : i < k) : i * d ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  obtain ⟨a, M, hM, hc, cover⟩ := sieve (k * d) S (by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact Nat.mul_le_mul_right d (Finset.mem_range.mp hi).le)
  obtain ⟨x, hx, primes⟩ := tuples k d a M hk hd hM (admissible k)
    (fun i hi => hc _ (mem i hi))
  refine ⟨a + M * x, d, hd, primes, ?_⟩
  intro n hn m hlo hhi hm
  let t := m - (a + M * x)
  have tl : n * d < t := by unfold t; omega
  have tu : t < (n + 1) * d := by unfold t; omega
  have outside : t ∉ S := by
    intro ht
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp ht
    change i * d = t at he
    rcases le_or_gt i n with h | h
    · exact tl.not_ge (he ▸ Nat.mul_le_mul_right d h : t ≤ n * d)
    · exact tu.not_ge (he ▸ Nat.mul_le_mul_right d h : (n + 1) * d ≤ t)
  obtain ⟨q, hq, hdiv, ht⟩ := cover t
    (tu.le.trans (Nat.mul_le_mul_right d hn.le)) outside
  have qm : q ∣ m := by
    rw [show m = a + t + M * x by unfold t; omega]
    exact dvd_add ht (dvd_mul_of_dvd_left hdiv x)
  have qle := Nat.le_of_dvd hM hdiv
  rcases (Nat.dvd_prime hm).mp qm with h | h <;> omega

end OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2
