import OMAReductions.R_Erdos1052_erdos_1052_R23

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R23

/-- Removing the dyadic block converts the product equation into an exact
relation between the odd unitary sum and its deficit. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ≤ padicValNat 2 n → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    ∃ m : ℕ, let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
           Odd m ∧ u < 2 * m ∧
      u = 2 ^ padicValNat 2 n * (2 * m - u)

/-- Uniform relative deficit for deficient odd numbers whose unitary sum
is divisible by sixteen times the deficit. The multiplier may have odd factors. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
           Odd m → u < 2 * m →
    16 * (2 * m - u) ∣ u →
    2 * m ≤ C * (2 * m - u)

theorem odd_part : H1 := by
  let sigmaU := fun m : ℕ => ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  intro n hn ha he
  have hf := Nat.factorization_def n Nat.prime_two
  have ht : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let S := n.primeFactors.erase 2
  have hs : S ⊆ n.primeFactors := erase_subset _ _
  let m := ∏ p ∈ S, p ^ n.factorization p
  have hm : m ≠ 0 := ppart_ne_zero hs
  have hp : m.primeFactors = S := primeFactors_ppart hs
  have ho : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm⟩
    rw [hp] at hmem
    exact notMem_erase 2 _ hmem
  have hn' : 2 ^ padicValNat 2 n * m = n := by
    rw [← hf]
    exact (mul_prod_erase _ (fun p => p ^ n.factorization p) ht).trans
      (prod_primeFactors_pow_self hn.ne')
  have hsum : (1 + 2 ^ padicValNat 2 n) * sigmaU m = 2 * n := by
    unfold sigmaU
    rw [hp, prod_congr (s₂ := S) (g := fun p => 1 + p ^ n.factorization p)
      rfl (fun p h => by rw [show m.factorization p = _ from factorization_ppart hs p, if_pos h]),
      ← hf]
    exact (mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) ht).trans he
  have hpos : 0 < sigmaU m := prod_pos fun _ _ => by positivity
  have heq : sigmaU m + 2 ^ padicValNat 2 n * sigmaU m =
      2 ^ padicValNat 2 n * (2 * m) := by
    rw [← one_add_mul, hsum, mul_left_comm, hn']
  have hlt : sigmaU m < 2 * m := by
    by_contra! h
    have := Nat.mul_le_mul_left (2 ^ padicValNat 2 n) h
    omega
  refine ⟨m, ho, hlt, ?_⟩
  rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R23.H2 := by
  rintro h1 ⟨C, hC⟩
  refine ⟨C, ?_⟩
  let sigmaU := fun m : ℕ => ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  intro n hn ha he _
  obtain ⟨m, ho, hl, hs⟩ := h1 n hn.2 ha he
  have hd : 16 * (2 * m - sigmaU m) ∣ sigmaU m := by
    exact (mul_dvd_mul_right (pow_dvd_pow 2 ha) _).trans (dvd_of_eq hs.symm)
  have hb := hC m ho hl hd
  have hp : 2 ^ padicValNat 2 n ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * m - sigmaU m from Nat.sub_pos_of_lt hl)
    rw [← hs]
    exact hl.le.trans hb
  exact (Nat.lt_two_pow_self).le.trans hp

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1
