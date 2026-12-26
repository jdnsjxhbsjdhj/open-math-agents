import OMAReductions.R_Erdos1052_erdos_1052_R31

namespace OMA.R_Erdos1052_erdos_1052_R31_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R31

/-- A denominator-free union bound for the loss from replacing x+1 by x
on a tail of prime powers, valid for arbitrary natural weights. -/
def H1 : Prop :=
  ∀ (T : Finset ℕ) (x : ℕ → ℕ) (M : ℕ), (∀ p ∈ T, M ≤ x p) →
    M * (∏ p ∈ T, (1 + x p)) ≤
      M * (∏ p ∈ T, x p) + T.card * (∏ p ∈ T, (1 + x p))

theorem tail_bound : H1 := by
  intro T x M
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    intro h
    have hm := h p (mem_insert_self _ _)
    have hi := ih (fun q hq => h q (mem_insert_of_mem hq))
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    have he := Nat.mul_le_mul_right (∏ q ∈ T, (1 + x q))
      (show M ≤ 1 + x p by omega)
    linarith only [Nat.mul_le_mul_left (x p) hi, he,
      Nat.zero_le (T.card * (∏ q ∈ T, (1 + x q)))]

/-- Sparse prefix problem. For sufficiently large dyadic exponent, find a
scale at or below the dyadic block where the product of all strictly
smaller full prime powers is less than the scale divided by twice the
support size. Only the distribution below the dyadic block enters the test. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    B < n.factorization 2 →
    ∃ M : ℕ, M ≤ 2 ^ n.factorization 2 ∧
      2 * n.primeFactors.card *
        (∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p < M),
          p ^ n.factorization p) < M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R31.H2 := by
  intro ht
  rintro ⟨B, hb⟩
  refine ⟨B, ?_⟩
  intro n hn ha hprod _ _ _
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  by_contra! hlarge
  obtain ⟨M, hM, hgap⟩ := hb n hn hlarge
  let x := fun p : ℕ => p ^ n.factorization p
  let S := n.primeFactors.filter (fun p => x p < M)
  let T := n.primeFactors.filter (fun p => ¬ x p < M)
  let P := ∏ p ∈ S, x p
  let Q := ∏ p ∈ S, (1 + x p)
  let U := ∏ p ∈ T, x p
  let V := ∏ p ∈ T, (1 + x p)
  have hn0 : 0 < n := hn.2
  have hpu : P * U = n := by
    unfold P U S T
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact prod_primeFactors_pow_self hn0.ne'
  have heq : Q * V = 2 * (P * U) := by
    rw [hpu]
    unfold Q V S T
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact hprod
  have htwo : 2 ∈ T := by
    refine mem_filter.mpr ⟨?_, not_lt.mpr hM⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hu : 0 < U := Nat.pos_of_mul_pos_left (hpu.symm ▸ hn0 : 0 < P * U)
  have hp : 0 < P := Nat.pos_of_mul_pos_right (hpu.symm ▸ hn0 : 0 < P * U)
  have huv : U < V := by
    unfold U V
    rw [← mul_prod_erase T x htwo, ← mul_prod_erase T (fun p => 1 + x p) htwo]
    have hz : 0 < ∏ p ∈ T.erase 2, x p := by
      unfold U at hu
      rw [← mul_prod_erase T x htwo] at hu
      exact Nat.pos_of_mul_pos_left hu
    have hl : (∏ p ∈ T.erase 2, x p) ≤ ∏ p ∈ T.erase 2, (1 + x p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => by omega)
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) hl (hz.trans_le hl)
  have hq : Q + 1 ≤ 2 * P := by
    by_contra! h
    have hi := Nat.mul_le_mul_right V (show 2 * P ≤ Q by omega)
    nlinarith [Nat.mul_lt_mul_of_pos_left huv hp]
  have hh : M * V ≤ M * U + T.card * V :=
    ht T x M (fun p h => le_of_not_gt (mem_filter.mp h).2)
  change 2 * n.primeFactors.card * P < M at hgap
  have hg : 2 * T.card * P < M :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (card_le_card (filter_subset _ _)))) hgap
  have hv : 0 < V := hu.trans huv
  linarith only [Nat.mul_le_mul_left (2 * P) hh,
    Nat.mul_le_mul_right (M * V) hq, congrArg (fun z : ℕ => M * z) heq,
    Nat.mul_lt_mul_of_pos_right hg hv]

end OMA.R_Erdos1052_erdos_1052_R31_H2_R1
