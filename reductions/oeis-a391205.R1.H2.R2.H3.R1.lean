import OMAReductions.R_oeis_a391205_R1_H2_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a391205_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ p t : ℕ, p ≤ 300 → 8 ≤ p →
  (∀ k : Fin 15, ∀ i, i < p → k.val*2^(k.val-1)*t / 10^i % 10 ≠ 7) →
  t % 10^6 ∈ ([13,45,58,1005,2008,20005] : List ℕ) →
  t % 10^(p+7) ≠ t % 10^6 →
  ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^p*t)^k)

def H2 : Prop :=
  ∀ p t : ℕ, 300 < p → 8 ≤ p →
  (∀ k : Fin 15, ∀ i, i < p → k.val*2^(k.val-1)*t / 10^i % 10 ≠ 7) →
  t % 10^6 ∈ ([13,45,58,1005,2008,20005] : List ℕ) →
  t % 10^(p+7) ≠ t % 10^6 →
  ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^p*t)^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R2.H3 := by
  intro h1 h2 p t
  by_cases hle : p ≤ 300
  · exact h1 p t hle
  · exact h2 p t (by omega)

end OMA.R_oeis_a391205_R1_H2_R2_H3_R1
