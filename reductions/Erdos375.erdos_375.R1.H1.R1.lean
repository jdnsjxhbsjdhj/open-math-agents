import OMAReductions.R_Erdos375_erdos_375_R1

namespace OMA.R_Erdos375_erdos_375_R1_H1_R1

/-- Certificates for the interiors of the gaps (7,11), (23,29), (113,127). -/
def H1 : Prop :=
  let valid := fun (a m : ℕ) (f : Fin m → ℕ) =>
    (∀ i j : Fin m, f i = f j → i = j) ∧
    ∀ i : Fin m, (f i).Prime ∧ f i ∣ a + i.val + 1
  valid 7 3 ![2,3,5] ∧ valid 23 5 ![2,5,13,3,7] ∧
  valid 113 13 ![19,23,29,13,59,17,2,11,61,41,31,5,3]

theorem certificates : H1 := by
  unfold H1
  decide +kernel

/-- Outside three exceptional starting primes, the number of integers strictly
between successive primes is at most the square root of the smaller prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 7 → p ≠ 23 → p ≠ 113 →
  ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p - 1) * (q - p - 1) ≤ p

/-- Restrict a certificate by translating indices into the larger block. -/
lemma restrictBlock {a m n k : ℕ} {f : Fin m → ℕ} (hf : (∀ i j : Fin m, f i = f j → i = j) ∧
    ∀ i : Fin m, (f i).Prime ∧ f i ∣ a + i.val + 1)
    (lo : a ≤ n) (hi : n + k ≤ a + m) :
    ∃ g : Fin k → ℕ, Function.Injective g ∧ ∀ i : Fin k,
      (g i).Prime ∧ g i ∣ n + i.val + 1 := by
  let t : Fin k → Fin m := fun i => ⟨n - a + i.val, by omega⟩
  refine ⟨fun i => f (t i), ?_, ?_⟩
  · intro i j h
    have e := congrArg Fin.val (hf.1 (t i) (t j) h)
    simp only [t] at e
    exact Fin.ext (by omega)
  · intro i
    have h := hf.2 (t i)
    rw [show a + (t i).val + 1 = n + i.val + 1 by simp only [t]; omega] at h
    exact h

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1.H1 := by
  intro cert gaps n hn k kn sq hc
  have two : 2 ≤ n := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at sq
  let S := (Finset.range (n + 1)).filter Nat.Prime
  have ne : S.Nonempty := ⟨2, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let p := S.max' ne
  have pm : p ∈ S := Finset.max'_mem S ne
  obtain ⟨le, pp⟩ := Finset.mem_filter.mp pm
  have pn : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp le)
  have bound : ∀ q : ℕ, q.Prime → p < q → n + k < q := by
    intro q hq pq
    have nq : n < q := by
      by_contra! h
      have mem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
      exact (not_le_of_gt pq) (Finset.le_max' S q mem)
    by_contra! h
    apply hc (q - n - 1) (by omega)
    rwa [show n + (q - n - 1) + 1 = q by omega]
  by_cases e : p = 7
  · have := bound 11 (by decide) (by omega)
    exact restrictBlock cert.1 (by omega) (by omega)
  by_cases b : p = 23
  · have := bound 29 (by decide) (by omega)
    exact restrictBlock cert.2.1 (by omega) (by omega)
  by_cases c : p = 113
  · have := bound 127 (by decide) (by omega)
    exact restrictBlock cert.2.2 (by omega) (by omega)
  obtain ⟨q, hq, pq, small⟩ := gaps p pp e b c
  have := bound q hq pq
  have d : k ≤ q - p - 1 := by omega
  exact False.elim (sq.not_ge ((Nat.mul_le_mul d d).trans (small.trans pn)))

end OMA.R_Erdos375_erdos_375_R1_H1_R1
