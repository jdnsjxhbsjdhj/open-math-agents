import OMAReductions.R_Erdos386_erdos_386_variants_forall_R1

namespace OMA.R_Erdos386_erdos_386_variants_forall_R1_H2_R1

open Finset


def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
    Squarefree (∏ p ∈ s, p) ∧
    ∀ r : ℕ, r.Prime → (r ∣ (∏ p ∈ s, p) ↔ r ∈ s)

/-- A small simultaneous residue solution. Restricting the block to primes
above k is a strengthening. The size bound rules out a cofactor of two or more. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ N : ℕ, ∃ n a b : ℕ, max N (k + 2) ≤ n ∧ k < a ∧
    (∀ p ∈ ((Icc a b).filter Nat.Prime), ∃ i < k, p ∣ n - i) ∧
    n.descFactorial k < k.factorial * (2 * ∏ p ∈ ((Icc a b).filter Nat.Prime), p)

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_forall_R1.H2 := by
  intro h₁ h₂ k hk N
  obtain ⟨n,a,b,hn,ha,hr,hs⟩ := h₂ k hk N
  have hp : ∀ p ∈ ((Icc a b).filter Nat.Prime), Nat.Prime p :=
    fun _ h => (mem_filter.mp h).2
  have hd : (∏ p ∈ ((Icc a b).filter Nat.Prime), p) ∣ n.choose k := by
    apply Finset.prod_primes_dvd _ (fun p h => Nat.prime_iff.mp (hp p h))
    intro p h
    obtain ⟨i,hi,hd⟩ := hr p h
    have ht : p ∣ n.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      exact hd.trans (dvd_prod_of_mem (fun j => n - j) (mem_range.mpr hi))
    rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
    exact ((hp p h).dvd_mul.mp ht).resolve_left (fun hf =>
      (ha.trans_le (mem_Icc.mp (mem_filter.mp h).1).1).not_ge
        ((hp p h).dvd_factorial.mp hf))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hs
  have hu := Nat.lt_of_mul_lt_mul_left hs
  have he : n.choose k = ∏ p ∈ ((Icc a b).filter Nat.Prime), p := by
    obtain ⟨c,hc⟩ := hd
    have hz := Nat.choose_pos (show k ≤ n by omega)
    rcases c with _ | ⟨_ | c⟩
    · simp [hc] at hz
    · simpa using hc
    · rw [hc, mul_comm 2] at hu
      exact False.elim ((Nat.lt_of_mul_lt_mul_left hu).not_ge (by omega))
  refine ⟨n, hn, ?_⟩
  rw [he]
  obtain ⟨hf,hm⟩ := h₁ _ hp
  refine ⟨hf,a,b,fun r h => ?_⟩
  rw [hm r h]
  simp [h]

end OMA.R_Erdos386_erdos_386_variants_forall_R1_H2_R1
