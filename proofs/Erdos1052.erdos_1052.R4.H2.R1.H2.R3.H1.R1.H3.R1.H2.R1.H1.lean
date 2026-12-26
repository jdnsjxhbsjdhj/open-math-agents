import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1

/-!
For `2 ≤ j`, put `x = q ^ 3 ^ (j - 1) = y + 1` and `N = x ^ 2 - x + 1 = (y + 1) * y + 1`.
Then `q ^ 3 ^ j + 1 = (x + 1) * N`, `N` is odd, `9 ∤ N` and `N ≥ 57`, so `N` has a prime
factor `p ≠ 3`, and `p ∤ x + 1` (as `(x + 1) ^ 2 + 3 = N + 3 (x + 1)`). The order of `q`
modulo `p` divides `2 * 3 ^ j`; it does not divide `2 * 3 ^ (j - 1)` (else `x ≡ ±1`), so
`3 ^ j` divides it. Hence `9 ∣ p - 1`, and the primes for distinct `j` are distinct.
For `j ≤ k + 1`, `q ^ 3 ^ j + 1 ∣ q ^ e + 1` since `e / 3 ^ j` is odd.
-/

namespace OMA.E1052S5B

theorem key (q j : ℕ) (hq : q.Prime) (hj : 2 ≤ j) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q ^ 3 ^ j + 1 ∧ 3 ^ j ∣ orderOf (q : ZMod p) ∧
      orderOf (q : ZMod p) ∣ 2 * 3 ^ j := by
  have hj3 : 3 ^ j = 3 ^ (j - 1) * 3 := by
    rw [← pow_succ]
    congr 1
    omega
  have hx8 : 8 ≤ q ^ 3 ^ (j - 1) := by
    have h1 : 3 ≤ 3 ^ (j - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ 3 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ q ^ 3 ^ (j - 1) := Nat.pow_le_pow_left hq.two_le _
  obtain ⟨y, hy⟩ : ∃ y, q ^ 3 ^ (j - 1) = y + 1 := ⟨q ^ 3 ^ (j - 1) - 1, by omega⟩
  have hy7 : 7 ≤ y := by omega
  have hxj : q ^ 3 ^ j = (y + 1) ^ 3 := by rw [hj3, pow_mul, hy]
  have hfac : q ^ 3 ^ j + 1 = (y + 2) * ((y + 1) * y + 1) := by rw [hxj]; ring
  have hN9 : ¬ 9 ∣ (y + 1) * y + 1 := by
    have hz : ∀ z : ZMod 9, (z + 1) * z + 1 ≠ 0 := by decide
    intro h9
    apply hz (y : ZMod 9)
    have h := (ZMod.natCast_eq_zero_iff ((y + 1) * y + 1) 9).2 h9
    push_cast at h
    exact h
  have hN4 : 4 ≤ (y + 1) * y + 1 := by nlinarith
  have hNodd : ((y + 1) * y + 1) % 2 = 1 := by
    have h : Even ((y + 1) * y) := by rw [mul_comm]; exact Nat.even_mul_succ_self y
    exact Nat.odd_iff.1 h.add_one
  obtain ⟨M, hMN, hM3, hM1⟩ : ∃ M, M ∣ (y + 1) * y + 1 ∧ ¬ 3 ∣ M ∧ M ≠ 1 := by
    by_cases h3 : 3 ∣ (y + 1) * y + 1
    · obtain ⟨M, hM⟩ := h3
      refine ⟨M, ⟨3, by rw [hM, mul_comm]⟩, fun h => hN9 ?_, fun h => ?_⟩
      · rw [hM]
        exact (by norm_num : (9 : ℕ) ∣ 3 * 3).trans (Nat.mul_dvd_mul_left 3 h)
      · rw [h] at hM
        omega
    · exact ⟨_, dvd_refl _, h3, by omega⟩
  have hpr : M.minFac.Prime := Nat.minFac_prime hM1
  have hpM : M.minFac ∣ M := Nat.minFac_dvd M
  have hpN : M.minFac ∣ (y + 1) * y + 1 := hpM.trans hMN
  have hp3 : M.minFac ≠ 3 := fun h => hM3 (h ▸ hpM)
  have hpx : ¬ M.minFac ∣ y + 2 := by
    intro h
    have h1 : M.minFac ∣ ((y + 1) * y + 1) + 3 * (y + 2) := dvd_add hpN (dvd_mul_of_dvd_right h 3)
    have h2 : ((y + 1) * y + 1) + 3 * (y + 2) = (y + 2) ^ 2 + 3 := by ring
    rw [h2] at h1
    have h3 : M.minFac ∣ 3 := (Nat.dvd_add_right (dvd_pow h two_ne_zero)).1 h1
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1 h3)
  have hpdvd : M.minFac ∣ q ^ 3 ^ j + 1 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hpN _
  refine ⟨M.minFac, hpr, hpdvd, ?_⟩
  have := Fact.mk hpr
  have hcast : ((q ^ 3 ^ j + 1 : ℕ) : ZMod M.minFac) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hpdvd
  push_cast at hcast
  have hneg : (q : ZMod M.minFac) ^ 3 ^ j = -1 := eq_neg_of_add_eq_zero_left hcast
  have hz1 : (q : ZMod M.minFac) ^ (2 * 3 ^ j) = 1 := by
    rw [pow_mul', hneg, neg_one_sq]
  have hodvd : orderOf (q : ZMod M.minFac) ∣ 2 * 3 ^ j := orderOf_dvd_of_pow_eq_one hz1
  refine ⟨?_, hodvd⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.1 hodvd
  obtain ⟨i, hij, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hb
  rcases Nat.lt_or_ge i j with hlt | hge
  · exfalso
    have hdv : orderOf (q : ZMod M.minFac) ∣ 2 * 3 ^ (j - 1) := by
      rw [← hab]
      exact Nat.mul_dvd_mul ha (Nat.pow_dvd_pow 3 (by omega))
    have hw2 : ((y + 1 : ℕ) : ZMod M.minFac) ^ 2 = 1 := by
      rw [← hy]
      push_cast
      rw [← pow_mul, mul_comm]
      exact orderOf_dvd_iff_pow_eq_one.1 hdv
    have hfact : (((y + 1 : ℕ) : ZMod M.minFac) - 1) * (((y + 1 : ℕ) : ZMod M.minFac) + 1) = 0 := by
      linear_combination hw2
    rcases mul_eq_zero.1 hfact with h1 | h1
    · have hN0 : (((y + 1) * y + 1 : ℕ) : ZMod M.minFac) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hpN
      push_cast at hN0 h1
      have hy0 : (y : ZMod M.minFac) = 0 := by linear_combination h1
      rw [hy0] at hN0
      simp at hN0
    · apply hpx
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast at h1 ⊢
      linear_combination h1
  · rw [← hab, (show i = j by omega)]
    exact dvd_mul_left _ _

end OMA.E1052S5B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1.H1 := by
  intro q e k hq he hk
  have hkey : ∀ j ∈ Finset.Icc 2 (k + 1), ∃ p : ℕ, p.Prime ∧ p ∣ q ^ 3 ^ j + 1 ∧
      3 ^ j ∣ orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ 2 * 3 ^ j :=
    fun j hj => OMA.E1052S5B.key q j hq (Finset.mem_Icc.1 hj).1
  choose! f hf using hkey
  have hcard : (Finset.Icc 2 (k + 1)).card = k := by simp
  calc k = (Finset.Icc 2 (k + 1)).card := hcard.symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        have hj' : j ∈ Finset.Icc 2 (k + 1) := Finset.mem_coe.1 hj
        apply Finset.mem_coe.2
        obtain ⟨hp, hdvd, h3o, _⟩ := hf j hj'
        have hjk := Finset.mem_Icc.1 hj'
        have he0 : 1 + q ^ e ≠ 0 := by positivity
        have hdiv : q ^ 3 ^ j + 1 ∣ 1 + q ^ e := by
          obtain ⟨t, ht⟩ : 3 ^ j ∣ e := (Nat.pow_dvd_pow 3 hjk.2).trans hk
          have htodd : Odd t := Odd.of_dvd_nat he ⟨3 ^ j, by rw [ht, mul_comm]⟩
          have h := htodd.nat_add_dvd_pow_add_pow (q ^ 3 ^ j) 1
          rwa [one_pow, ← pow_mul, ← ht, add_comm (q ^ e)] at h
        have hpe : f j ∣ 1 + q ^ e := hdvd.trans hdiv
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpe, he0⟩, ?_⟩
        have := Fact.mk hp
        have hq0 : (q : ZMod (f j)) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          have h1 : f j ∣ q ^ 3 ^ j := dvd_pow h0 (by positivity)
          exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 hdvd))
        have h9 : 9 ∣ f j - 1 :=
          ((by norm_num : (9 : ℕ) ∣ 3 ^ 2).trans (Nat.pow_dvd_pow 3 hjk.1)).trans
            (h3o.trans (ZMod.orderOf_dvd_card_sub_one hq0))
        have := hp.two_le
        omega
      · intro j1 hj1 j2 hj2 heq
        have hj1' : j1 ∈ Finset.Icc 2 (k + 1) := Finset.mem_coe.1 hj1
        have hj2' : j2 ∈ Finset.Icc 2 (k + 1) := Finset.mem_coe.1 hj2
        obtain ⟨-, -, a1, b1⟩ := hf j1 hj1'
        obtain ⟨-, -, a2, b2⟩ := hf j2 hj2'
        rw [heq] at a1 b1
        have hc : ∀ i : ℕ, Nat.Coprime (3 ^ i) 2 := fun i => Nat.Coprime.pow_left i (by norm_num)
        have l1 : 3 ^ j1 ∣ 3 ^ j2 := (hc j1).dvd_of_dvd_mul_left (a1.trans b2)
        have l2 : 3 ^ j2 ∣ 3 ^ j1 := (hc j2).dvd_of_dvd_mul_left (a2.trans b1)
        have e1 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 l1
        have e2 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 l2
        omega
