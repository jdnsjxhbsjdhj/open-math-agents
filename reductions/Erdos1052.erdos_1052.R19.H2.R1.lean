import OMAReductions.R_Erdos1052_erdos_1052_R19

namespace OMA.R_Erdos1052_erdos_1052_R19_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R19

/-- Elementary gap. If x+1 is a pure power 2^b, reducing a modulo b
would give x ∣ 1+2^(a%b) < x. Otherwise the odd part is at least three. -/
def H1 : Prop :=
  ∀ a x : ℕ, 5 ≤ x → x ∣ 1 + 2 ^ a →
    2 ^ (1 + (1 + x).factorization 2) ≤ x
lemma elementary_gap : H1 := by
  intro a x hx hd
  let b := (1 + x).factorization 2
  have hn : 1 + x ≠ 0 := by omega
  have dvd : 2 ^ b ∣ 1 + x := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr le_rfl
  obtain ⟨k, hk⟩ := dvd
  have hne : k ≠ 1 := by
    intro he
    rw [he, mul_one] at hk
    have hb : 0 < b := by
      by_contra! h
      rw [show b = 0 by omega, pow_zero] at hk
      omega
    have hm : 2 ^ b ≡ 1 [MOD x] := by
      rw [← hk]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl x)).add_left 1
    have hr : 2 ^ a ≡ 2 ^ (a % b) [MOD x] := by
      calc
        2 ^ a = 2 ^ (a % b) * (2 ^ b) ^ (a / b) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ ≡ 2 ^ (a % b) [MOD x] := by
          simpa using (hm.pow (a / b)).mul_left (2 ^ (a % b))
    have hl := Nat.le_of_dvd (by positivity : 0 < 1 + 2 ^ (a % b))
      (Nat.modEq_zero_iff_dvd.mp ((hr.add_left 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have hs : 2 ^ (a % b + 1) ≤ (2 : ℕ) ^ b :=
      Nat.pow_le_pow_right (by decide) (Nat.mod_lt a hb)
    rw [pow_succ] at hs
    omega
  have htwo : k ≠ 2 := by
    intro he
    have ht : 2 ^ (b + 1) ∣ 1 + x := by rw [hk, he, pow_succ]
    have : b + 1 ≤ b := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp ht
    omega
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hl := Nat.mul_le_mul_left (2 ^ b) (show 3 ≤ k by omega)
  change 2 ^ (1 + b) ≤ x
  rw [pow_add, pow_one]
  have : 0 < 2 ^ b := by positivity
  omega


/-- Only the dyadic contributions outside the fully supplied components
need to be controlled. The small component 3 is included here. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    let D := (n.primeFactors.erase 2).filter fun p =>
      5 ≤ p ^ n.factorization p ∧ p ^ n.factorization p ∣ 1 + 2 ^ padicValNat 2 n
    ∑ p ∈ (n.primeFactors.erase 2) \ D, (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R19.H2 := by
  rintro gap ⟨B, bound⟩
  have fin : {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ B + B + 1}.Finite := by
    refine ((Set.finite_Iic (B + B + 1)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
    rintro n ⟨hn, hk⟩
    exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩
  obtain ⟨A, hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha _ _ _
  apply hA
  refine ⟨n, ⟨hn, ?_⟩, rfl⟩
  let S := n.primeFactors.erase 2
  let D := (n.primeFactors.erase 2).filter fun p =>
    5 ≤ p ^ n.factorization p ∧ p ^ n.factorization p ∣ 1 + 2 ^ padicValNat 2 n
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  let E := S \ D
  let a := padicValNat 2 n
  have sub : D ⊆ S := filter_subset _ _
  have sub' : D ⊆ n.primeFactors := sub.trans (erase_subset _ _)
  have hd : (∏ p ∈ D, p ^ n.factorization p) ∣ 1 + 2 ^ a := by
    rw [← Nat.factorization_le_iff_dvd (ppart_ne_zero sub') (by positivity)]
    intro q
    rw [factorization_ppart sub']
    split_ifs with hq
    · exact ((Nat.prime_of_mem_primeFactors (sub' hq)).pow_dvd_iff_le_factorization
        (by positivity : 1 + 2 ^ a ≠ 0)).mp (mem_filter.mp hq).2.2
    · exact Nat.zero_le _
  have cost : D.card + ∑ p ∈ D, w p ≤ a + 1 := by
    apply (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    calc
      _ = ∏ p ∈ D, 2 ^ (1 + w p) := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib]; simp
      _ ≤ ∏ p ∈ D, p ^ n.factorization p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        exact gap a _ (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
      _ ≤ 1 + 2 ^ a := Nat.le_of_dvd (by positivity) hd
      _ ≤ 2 ^ (a + 1) := by rw [pow_succ]; have : 0 < 2 ^ a := by positivity
                            omega
  have bal : (∑ p ∈ E, w p) + ∑ p ∈ D, w p = a + 1 :=
    (sum_sdiff sub).trans (two_adic_balance hn (by omega)).symm
  have ext : ∑ p ∈ E, w p ≤ B := bound n hn ha
  have ce : E.card ≤ ∑ p ∈ E, w p := by
    calc
      _ = ∑ _p ∈ E, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hne, hm⟩ := mem_erase.mp (mem_sdiff.mp hp).1
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by positivity :
          1 + p ^ n.factorization p ≠ 0)).mp
        rw [add_comm, ← even_iff_two_dvd]
        exact ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne).pow.add_one
  have cs : E.card + D.card = S.card := card_sdiff_add_card_eq_card sub
  have cn : n.primeFactors.card ≤ S.card + 1 := by
    have h : n.primeFactors ⊆ insert 2 S := by
      intro p hp
      by_cases he : p = 2
      · simp [he]
      exact mem_insert_of_mem (mem_erase.mpr ⟨he, hp⟩)
    exact (card_le_card h).trans (card_insert_le _ _)
  omega

end OMA.R_Erdos1052_erdos_1052_R19_H2_R1
