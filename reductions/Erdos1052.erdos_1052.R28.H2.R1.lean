import OMAReductions.R_Erdos1052_erdos_1052_R28

namespace OMA.R_Erdos1052_erdos_1052_R28_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R28

/-- Telescoping estimate for odd powerful components. For odd p ≥ 3,
(1 + 1/p²) ≤ ((p+1)/p) / ((p+3)/(p+2)), so the product is at most 4/3. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ s, 3 ≤ p ∧ Odd p ∧ 2 ≤ e p) →
    3 * (∏ p ∈ s, (1 + p ^ e p)) ≤ 4 * (∏ p ∈ s, p ^ e p)

/-- Uniform relative deficiency for odd m with two distinct primes occurring
exactly once, restricted to those for which the unitary sum divided by
the deficiency is a power of two. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, Odd m →
    (∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors,
      p ≠ q ∧ m.factorization p = 1 ∧ m.factorization q = 1) →
    let S := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    S < 2 * m → (∃ k : ℕ, S = (2 * m - S) * 2 ^ k) →
    m ≤ C * (2 * m - S)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R28.H2 := by
  intro hpow ⟨C, hgap⟩
  refine ⟨2 * C, ?_⟩
  intro n hn ha hprod _
  let a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have he : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ht : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    unfold a
    omega
  let t := n.primeFactors.erase 2
  have sub : t ⊆ n.primeFactors := erase_subset _ _
  let m := ∏ p ∈ t, p ^ n.factorization p
  have hm0 : m ≠ 0 := ppart_ne_zero sub
  have hm : m.primeFactors = t := primeFactors_ppart sub
  have ho : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm0⟩
    rw [hm] at hmem
    exact (notMem_erase _ _) hmem
  let S := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  have hS : S = ∏ p ∈ t, (1 + p ^ n.factorization p) := by
    unfold S
    rw [hm]
    refine prod_congr rfl fun p hp => ?_
    have hf : m.factorization p = n.factorization p :=
      (factorization_ppart sub p).trans (if_pos hp)
    rw [hf]
  have hn' := prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ ht, he] at hn'
  change 2 ^ a * m = n at hn'
  rw [← mul_prod_erase _ _ ht, he] at hprod
  have bal : (1 + 2 ^ a) * S = 2 * (2 ^ a * m) := by
    rw [hS, hn']
    exact hprod
  have h16 : 16 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have lower : 32 * m ≤ 17 * S := by
    by_contra! h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h16
    rw [hd] at bal
    nlinarith [Nat.mul_le_mul_left d (show S ≤ 2*m by omega)]
  have info : ∀ p ∈ m.primeFactors, 3 ≤ p ∧ Odd p ∧ 1 ≤ m.factorization p := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := (mem_erase.mp (hm ▸ hp : p ∈ t)).1
    exact ⟨by have := pr.two_le; omega, pr.odd_of_ne_two ne,
      pr.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)⟩
  have self := prod_primeFactors_pow_self hm0
  have one : ∃ p ∈ m.primeFactors, m.factorization p = 1 := by
    by_contra! h
    have b := hpow m.primeFactors m.factorization fun p hp => by
      obtain ⟨h1,h2,h3⟩ := info p hp
      exact ⟨h1,h2,by have := h p hp; omega⟩
    rw [self] at b
    change 3 * S ≤ 4 * m at b
    omega
  obtain ⟨p,hp,ep⟩ := one
  have two : ∃ q ∈ m.primeFactors, p ≠ q ∧ m.factorization q = 1 := by
    by_contra! h
    have b := hpow (m.primeFactors.erase p) m.factorization fun q hq => by
      obtain ⟨hne,hq'⟩ := mem_erase.mp hq
      obtain ⟨h1,h2,h3⟩ := info q hq'
      exact ⟨h1,h2,by have := h q hq' (Ne.symm hne); omega⟩
    have bp := (info p hp).1
    have ub : 9 * S ≤ 16 * m := by
      unfold S
      rw [← mul_prod_erase _ _ hp, ep, pow_one]
      rw [← mul_prod_erase _ _ hp, ep, pow_one] at self
      have aux := Nat.mul_le_mul (show 3*(1+p) ≤ 4*p by omega) b
      conv_rhs => rw [← self]
      nlinarith
    omega
  obtain ⟨q,hq,hne,eq⟩ := two
  have lt : S < 2 * m := by
    by_contra! h
    nlinarith [Nat.pos_of_ne_zero hm0, Nat.mul_le_mul_left (2 ^ a) h]
  have ratio : S = (2*m-S) * 2 ^ a := by
    nlinarith [congrArg (fun x : ℕ => x * 2 ^ a) (Nat.sub_add_cancel lt.le)]
  have bound := hgap m ho ⟨p,hp,q,hq,hne,ep,eq⟩ lt ⟨a,ratio⟩
  change m ≤ C * (2*m-S) at bound
  have ub : 2 ^ a ≤ 2 * C := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt lt)
    nlinarith
  exact (Nat.lt_two_pow_self (n := a)).le.trans ub

end OMA.R_Erdos1052_erdos_1052_R28_H2_R1
