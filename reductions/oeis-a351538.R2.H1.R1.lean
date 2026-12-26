import OMAReductions.R_oeis_a351538_R2

namespace OMA.R_oeis_a351538_R2_H1_R1
open OMA.S_oeis_a351538

/-- Beyond the square case, the same quadratic cyclotomic factor occurs in
sigma(r^(3t+2)) for every positive t. -/
def H1 : Prop := ∀ q r a t : ℕ, q.Prime → r.Prime → 2 < q → 2 < r →
    q ≠ r → Odd a → 0 < t → InSeq (2 * (q^a * r^(3*t+2))) →
    A351555 (2 * (q^a * r^(3*t+2))) ≠ 0

/-- Retain only numbers outside the entire exponent class 2 modulo 3. -/
def H2 : Prop := ∀ k : ℕ, InSeq k → (k/2).primeFactors.card ≤ 2 →
    (¬ ∃ q r a t : ℕ, q.Prime ∧ r.Prime ∧ 2 < q ∧ 2 < r ∧ q ≠ r ∧
      Odd a ∧ k = 2 * (q^a * r^(3*t+2))) → A351555 k ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a351538_R2.H1 := by
  intro extend other k hk card outside
  by_cases hf : ∃ q r a t : ℕ, q.Prime ∧ r.Prime ∧ 2 < q ∧ 2 < r ∧ q ≠ r ∧
      Odd a ∧ k = 2 * (q^a * r^(3*t+2))
  · obtain ⟨q,r,a,t,hq,hr,hq2,hr2,ne,odd,rfl⟩ := hf
    cases t with
    | zero => exact (outside ⟨q,r,a,hq,hr,hq2,hr2,ne,odd,rfl⟩).elim
    | succ t => exact extend q r a (t+1) hq hr hq2 hr2 ne odd (by omega) hk
  · exact other k hk card hf
end OMA.R_oeis_a351538_R2_H1_R1
