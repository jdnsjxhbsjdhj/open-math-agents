import OMAReductions.R_mo_239499_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The local sign at a prime depends on its cofactor. The reduction excludes
small cofactors and twelve prime divisors before the remaining cases. -/

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1

private theorem candidate_odd {n : ℕ} (hn : n % 2 = 1) :
    (4 + n ^ 2) % 2 = 1 := by
  rw [Nat.add_mod, Nat.pow_mod n, hn]

private theorem two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hp.two_le
  omega

private theorem blocked_check (q : ℕ) (hq : q ∈ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ).toFinset)
    (r : Fin (2 * (q - 1))) (hr : (r : ℕ) % 2 = 1) :
    (2 ^ ((((r : ℕ) ^ 2 + 3) / 2) % (q - 1)) + 1) % q ≠ 0 := by
  revert q
  decide +kernel

private theorem blocked_has_bad_sign {n q : ℕ} (hn : n % 2 = 1)
    (hq : q.Prime) (hq4 : q % 4 = 1) (hb : q ∈ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ)) :
    (2 : ZMod q) ^ (((4 + n ^ 2) - 1) / 2) ≠ -1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h2 := two_ne_zero hq (by omega)
  let d := q - 1
  let r := n % (2 * d)
  let k := n / (2 * d)
  have hrepr : n = r + 2 * d * k := (Nat.mod_add_div n (2 * d)).symm
  have hshift : n ^ 2 + 3 = r ^ 2 + 3 + 2 * (d * (k * (2 * r + 2 * d * k))) := by
    conv_lhs => rw [hrepr]
    ring
  have hexp : ((4 + n ^ 2) - 1) / 2 = (r ^ 2 + 3) / 2 + d * (k * (2 * r + 2 * d * k)) := by
    omega
  have hpow : (2 : ZMod q) ^ d = 1 := ZMod.pow_card_sub_one_eq_one h2
  rw [hexp, pow_add, pow_mul, hpow, one_pow, mul_one]
  have hpos : 0 < 2 * d := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hq.two_le))
  let f : Fin (2 * (q - 1)) := ⟨r, Nat.mod_lt _ hpos⟩
  have hrodd : r % 2 = 1 := by
    have he : (2 * d * k) % 2 = 0 := by
      rw [mul_assoc, Nat.mul_mod]
      simp
    have h := congrArg (fun t : ℕ => t % 2) hrepr
    rw [hn, Nat.add_mod, he, Nat.add_zero, Nat.mod_mod] at h
    exact h.symm
  intro hsign
  let e := (r ^ 2 + 3) / 2
  have he : (2 : ZMod q) ^ e = (2 : ZMod q) ^ (e % d) := by
    nth_rw 1 [← Nat.mod_add_div e d]
    rw [pow_add, pow_mul, hpow, one_pow, mul_one]
  rw [show (r ^ 2 + 3) / 2 = e from rfl, he] at hsign
  apply blocked_check q (List.mem_toFinset.mpr hb) f hrodd
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  change ((2 ^ (e % d) + 1 : ℕ) : ZMod q) = 0
  push_cast
  rw [hsign, neg_add_cancel]

private theorem prime_factor_mod_four {n p : ℕ} (hn : n % 2 = 1)
    (hp : p.Prime) (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have := candidate_odd hn
    omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨(n : ZMod p) / 2, ?_⟩
    field_simp [two_ne_zero hp hp2]
    linear_combination -hz
  have hmod := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hs
  omega

private theorem cofactor_of_sign {N q m : ℕ} (hNo : N % 2 = 1)
    (hq : q.Prime) (hq4 : q % 4 = 1) (hN : N = q * m)
    (hpass : (2 : ZMod q) ^ ((N - 1) / 2) = -1) :
    (2 : ZMod q) ^ ((m - 1) / 2) = if q % 8 = 1 then -1 else 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hqo : q % 2 = 1 := by omega
  have hmo : m % 2 = 1 := by
    rwa [hN, Nat.mul_mod, hqo, one_mul, Nat.mod_mod] at hNo
  have hm : m = 2 * (m / 2) + 1 := by omega
  have hqsub : q = (q - 1) + 1 := by omega
  have hmprod : q * m = 2 * (q * (m / 2)) + q := by
    conv_lhs => rw [hm]
    ring
  have hqprod : q * (m / 2) = (q - 1) * (m / 2) + m / 2 := by
    conv_lhs => rw [hqsub]
    ring
  have hsplit : (N - 1) / 2 =
      (q - 1) * (m / 2) + q / 2 + (m - 1) / 2 := by
    have he := hN.trans (hmprod.trans (by rw [hqprod]))
    omega
  have htwo := two_ne_zero hq hq2
  rw [hsplit, pow_add, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one htwo,
    one_pow, one_mul] at hpass
  by_cases hq8 : q % 8 = 1
  · have hs := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
    rw [if_pos hq8]
    rwa [(ZMod.euler_criterion q htwo).mp hs, one_mul] at hpass
  · have hns : ¬ IsSquare (2 : ZMod q) := by
      intro hs
      have h := (ZMod.exists_sq_eq_two_iff hq2).mp hs
      omega
    have hneg : (2 : ZMod q) ^ (q / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one q htwo with h | h
      · exact (hns ((ZMod.euler_criterion q htwo).mpr h)).elim
      · exact h
    rw [if_neg hq8]
    rw [hneg, neg_one_mul] at hpass
    exact neg_injective hpass

private theorem classify_small_cofactor (m : Fin 101) (hm : 1 < (m : ℕ))
    (h17 : ¬ 17 ∣ (m : ℕ)) (hs : (m : ℕ).primeFactorsList.Nodup)
    (h4 : ∀ r ∈ (m : ℕ).primeFactors, r % 4 = 1) :
    (m : ℕ).Prime ∨ (m : ℕ) = 65 := by
  revert m
  decide +kernel

/-- Exclude small semiprime factors and the squarefree cofactor sixty-five. -/
def H1 : Prop := ∀ n p q : ℕ, n % 2 = 1 → (p.Prime ∧ p < q ∨ p = 65 ∧ q ≠ 5) → q.Prime →
  p % 4 = 1 → q % 4 = 1 → p ≤ 100 → 4 + n ^ 2 = p * q →
  ((2 : ZMod q) ^ ((p - 1) / 2) = if q % 8 = 1 then -1 else 1) → False

/-- Exclude semiprimes whose smaller prime exceeds one hundred. -/
def H2 : Prop := ∀ n p q : ℕ, n % 2 = 1 → p.Prime → q.Prime →
  let blocked := ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ)
  p % 4 = 1 → q % 4 = 1 → p ∉ blocked → q ∉ blocked →
  p < q → 100 < p → 4 + n ^ 2 = p * q →
  ((2 : ZMod p) ^ ((q - 1) / 2) = if p % 8 = 1 then -1 else 1) → ((2 : ZMod q) ^ ((p - 1) / 2) = if q % 8 = 1 then -1 else 1) → False

/-- Exclude the remaining squarefree products of at least three primes. -/
def H3 : Prop := ∀ n : ℕ, n % 2 = 1 →
  let N := 4 + n ^ 2
  ¬ 17 ∣ N → Squarefree N → 3 ≤ N.primeFactorsList.length →
  (∀ q : ℕ, q.Prime → q ∣ N →
    q % 4 = 1 ∧ q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) ∧ 100 < N / q ∧
    ((2 : ZMod q) ^ ((N / q - 1) / 2) = if q % 8 = 1 then -1 else 1)) → False

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R1.H1 := by
  intro hsmall hlarge hmany n hn N h17 hsf hcomp
  by_contra hfail
  have hsign (q : ℕ) (hq : q.Prime) (hd : q ∣ N) :
      (2 : ZMod q) ^ ((N - 1) / 2) = -1 := by
    by_contra hne
    exact hfail ⟨q, hq, hd, hne⟩
  have hNo : N % 2 = 1 := candidate_odd hn
  have hp4 (q : ℕ) (hq : q.Prime) (hd : q ∣ N) : q % 4 = 1 :=
    prime_factor_mod_four hn hq hd
  have hallowed (q : ℕ) (hq : q.Prime) (hd : q ∣ N) : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) :=
    fun hb => blocked_has_bad_sign hn hq (hp4 q hq hd) hb (hsign q hq hd)
  have hproduct := Nat.prod_primeFactorsList hsf.ne_zero
  have hnodup := hsf.nodup_primeFactorsList
  have hnone : N ≠ 1 := by dsimp [N]; omega
  have hpair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
      (he : N = p * q) : False := by
    have hpN : p ∣ N := he ▸ dvd_mul_right p q
    have hqN : q ∣ N := he ▸ dvd_mul_left q p
    have hap := hp4 p hp hpN
    have haq := hp4 q hq hqN
    have hcq := cofactor_of_sign hNo hq haq (he.trans (Nat.mul_comm p q)) (hsign q hq hqN)
    by_cases hle : p ≤ 100
    · exact hsmall n p q hn (Or.inl ⟨hp, hpq⟩) hq hap haq hle he hcq
    · have hcp := cofactor_of_sign hNo hp hap he (hsign p hp hpN)
      exact hlarge n p q hn hp hq hap haq (hallowed p hp hpN) (hallowed q hq hqN)
        hpq (by omega) he hcp hcq
  rcases hlist : N.primeFactorsList with _ | ⟨p, _ | ⟨q, _ | ⟨r, tail⟩⟩⟩
  · exact hnone (by simpa [hlist] using hproduct.symm)
  · have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := N) (by simp [hlist])
    have he : N = p := by simpa [hlist] using hproduct.symm
    exact hcomp (he.symm ▸ hp)
  · have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := N) (by simp [hlist])
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := N) (by simp [hlist])
    have he : N = p * q := by simpa [hlist] using hproduct.symm
    have hne : p ≠ q := by simpa [hlist] using hnodup
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpair p q hp hq h he
    · exact hpair q p hq hp h (he.trans (Nat.mul_comm p q))
  · have hlen : 3 ≤ N.primeFactorsList.length := by simp [hlist]
    apply hmany n hn h17 hsf hlen
    intro q hq hd
    have h4 := hp4 q hq hd
    let m := N / q
    have hqm : N = q * m := (Nat.mul_div_cancel' hd).symm
    have hmN : m ∣ N := hqm ▸ dvd_mul_left m q
    have hcofactor := cofactor_of_sign hNo hq h4 hqm (hsign q hq hd)
    refine ⟨h4, hallowed q hq hd, ?_, hcofactor⟩
    change 100 < m
    by_contra hlarge
    have hsmall' : m ≤ 100 := by omega
    have hm0 : m ≠ 0 := by
      intro he
      rw [he, mul_zero] at hqm
      exact hsf.ne_zero hqm
    have hm1 : m ≠ 1 := by
      intro he
      rw [he, mul_one] at hqm
      exact hcomp (hqm.symm ▸ hq)
    have hm17 : ¬ 17 ∣ m := fun he => h17 (he.trans hmN)
    have hm4 (s : ℕ) (hs : s ∈ m.primeFactors) : s % 4 = 1 :=
      hp4 s (Nat.prime_of_mem_primeFactors hs) ((Nat.dvd_of_mem_primeFactors hs).trans hmN)
    rcases classify_small_cofactor ⟨m, Nat.lt_succ_of_le hsmall'⟩ (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩) hm17
        (hsf.squarefree_of_dvd hmN).nodup_primeFactorsList hm4 with hmprime | hm65
    · have hlength := (Nat.perm_primeFactorsList_mul hq.ne_zero hmprime.ne_zero).length_eq
      rw [← hqm, Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hmprime] at hlength
      simp at hlength
      omega
    · have he : N = q * 65 := hqm.trans (congrArg (q * ·) hm65)
      have hq5 : q ≠ 5 := by
        intro h
        have hsq : 5 * 5 ∣ N := by
          rw [he, h]
          decide
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf 5 (by decide)) hsq
      exact hsmall n 65 q hn (Or.inr ⟨rfl, hq5⟩) hq (by decide) h4 (by decide)
        (he.trans (Nat.mul_comm q 65)) (hm65 ▸ hcofactor)

end OMA.R_mo_239499_R1_H2_R1_H1_R1
