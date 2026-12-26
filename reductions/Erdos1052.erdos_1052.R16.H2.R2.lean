import OMAReductions.R_Erdos1052_erdos_1052_R16

/-!
# Removing the unique source of the factor three

When 3 occurs exactly once, precisely one component d has 3 dividing d + 1.
Remove both 3 and d. Every remaining prime power is 1 modulo 3. Write M
for their product and P for the product of their successors. The equation
becomes 2P(1+d) = 3Md, so reducing 2P/M recovers the missing component.
In particular the two tests below use only the remaining prime powers.

H1 is elementary arithmetic. Since d and d+1 are coprime, cancellation
gives 2P = gd and M = g((d+1)/3). Modulo 3 we have g = P = (-1)^k
and M = 1, giving the residue of d modulo 9. H2 and H3 ask for bounds
on the number of remaining bases, separating a missing power of two
from a missing odd prime power. Bounded support suffices by the parent's
finiteness theorem for fixed support size.
-/

namespace OMA.R_Erdos1052_erdos_1052_R16_H2_R2

open Finset

/-- The reduced numerator, denominator and residue of the missing component. -/
def H1 : Prop :=
  ∀ M P d k : ℕ, M % 3 = 1 → P % 3 = 2 ^ k % 3 →
    3 ∣ 1 + d → 2 * P * (1 + d) = 3 * M * d →
    let g := Nat.gcd M (2 * P)
    2 * P / g = d ∧ 3 * (M / g) = 1 + d ∧
      d % 9 = (if k % 2 = 0 then 2 else 5)

/-- All remaining components are odd. The reduced numerator must be a power of two. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    2 ∉ S →
    let M := ∏ p ∈ S, p ^ e p
    let P := ∏ p ∈ S, (1 + p ^ e p)
    let g := Nat.gcd M (2 * P)
    let D := 2 * P / g
    3 * (M / g) = 1 + D →
    D % 9 = (if S.card % 2 = 0 then 2 else 5) →
    (∃ a : ℕ, 4 ≤ a ∧ D = 2 ^ a) → S.card ≤ K

/-- The power of two remains. The reduced numerator has one new odd prime base. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    2 ∈ S → 4 ≤ e 2 →
    let M := ∏ p ∈ S, p ^ e p
    let P := ∏ p ∈ S, (1 + p ^ e p)
    let g := Nat.gcd M (2 * P)
    let D := 2 * P / g
    3 * (M / g) = 1 + D →
    D % 9 = (if S.card % 2 = 0 then 2 else 5) →
    (∃ q b : ℕ, q.Prime ∧ q ∉ S ∧ 0 < b ∧ D = q ^ b) → S.card ≤ K

/-- Isolate the sole component whose successor is divisible by three. -/
lemma isolate {n : ℕ} (hn : n ≠ 0) (h3 : n.factorization 3 = 1)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∃ r ∈ n.primeFactors.erase 3, 3 ∣ 1 + r ^ n.factorization r ∧
      ∀ p ∈ (n.primeFactors.erase 3).erase r, p ^ n.factorization p % 3 = 1 := by
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have hsum : ∑ p ∈ n.primeFactors, f p = 1 := by
    have h := congrArg (fun x : ℕ => x.factorization 3) hprod
    rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, h3,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.factorization_prod (fun _ _ => by positivity)] at h
    simpa [f] using h
  obtain ⟨r, hr, hfr⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum]; decide :
    ∑ p ∈ n.primeFactors, f p ≠ 0)
  have hd : 3 ∣ 1 + r ^ n.factorization r := by
    by_contra h
    exact hfr (Nat.factorization_eq_zero_of_not_dvd h)
  have hr3 : r ≠ 3 := by
    rintro rfl
    simp [h3] at hd
  refine ⟨r, mem_erase.mpr ⟨hr3, hr⟩, hd, ?_⟩
  intro p hp
  obtain ⟨hpr, hp'⟩ := mem_erase.mp hp
  obtain ⟨hp3, hpn⟩ := mem_erase.mp hp'
  have hzero : ¬ 3 ∣ p ^ n.factorization p := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors hpn)).mp (Nat.prime_three.dvd_of_dvd_pow h)).symm
  have htwo : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have hfp : 0 < f p := Nat.prime_three.factorization_pos_of_dvd (by positivity) h
    rw [← sum_erase_add _ f hr] at hsum
    have hle : f p ≤ ∑ q ∈ n.primeFactors.erase r, f q :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hpr, hpn⟩)
    omega
  omega

/-- Reduce the number of bases to the size bounds for the two numerator tests. -/
lemma support_bound (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → 4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
      n.primeFactors.card ≤ K := by
  obtain ⟨A, ha⟩ := h2
  obtain ⟨B, hb⟩ := h3
  refine ⟨max A B + 2, ?_⟩
  intro n hn h4 ht hprod
  have htwo : 4 ≤ n.factorization 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have hm2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.ne'⟩
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hm3 : 3 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ?_, hn.ne'⟩
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨r, hr, hd, hres⟩ := isolate hn.ne' ht hprod
  let S := (n.primeFactors.erase 3).erase r
  let e := fun p : ℕ => n.factorization p
  let M := ∏ p ∈ S, p ^ e p
  let P := ∏ p ∈ S, (1 + p ^ e p)
  let d := r ^ e r
  have hbase : ∀ p ∈ n.primeFactors, p.Prime ∧ 0 < e p := by
    intro p hp
    obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hp', hp'.factorization_pos_of_dvd hn.ne' hpn⟩
  have hS : ∀ p ∈ S, p.Prime ∧ 0 < e p ∧ p ^ e p % 3 = 1 := by
    intro p hp
    obtain ⟨hp', he⟩ := hbase p (mem_erase.mp (mem_erase.mp hp).2).2
    exact ⟨hp', he, hres p hp⟩
  have hm : M % 3 = 1 := by
    have h : M ≡ ∏ _p ∈ S, (1 : ℕ) [MOD 3] :=
      Nat.ModEq.prod (fun p hp => (hS p hp).2.2)
    rw [prod_const_one] at h
    exact h
  have hpmod : P % 3 = 2 ^ S.card % 3 := by
    have h : P ≡ ∏ _p ∈ S, (2 : ℕ) [MOD 3] := by
      apply Nat.ModEq.prod
      intro p hp
      exact (Nat.ModEq.refl 1).add (show p ^ e p ≡ 1 [MOD 3] from (hS p hp).2.2)
    rw [prod_const] at h
    exact h
  have hnprod := OMA.R_Erdos1052_erdos_1052_R16.prod_primeFactors_pow_self hn.ne'
  rw [← mul_prod_erase _ _ hm3, ← mul_prod_erase _ _ hr, ht, pow_one] at hnprod hprod
  change 3 * (d * M) = n at hnprod
  change (1 + 3) * ((1 + d) * P) = 2 * n at hprod
  have heq : 2 * P * (1 + d) = 3 * M * d := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = (1 + 3) * ((1 + d) * P) := by ring
      _ = 2 * n := hprod
      _ = 2 * (3 * M * d) := by rw [← hnprod]; ring
  obtain ⟨hnum, hden, hmod⟩ := h1 M P d S.card hm hpmod hd heq
  rw [← hnum] at hden hmod
  have hcard : S.card ≤ max A B := by
    by_cases hr2 : r = 2
    · have hnot : 2 ∉ S := by simp [S, hr2]
      apply le_trans _ (le_max_left A B)
      apply ha S e hS hnot hden hmod
      exact ⟨e 2, htwo, hnum.trans (by simp [d, hr2])⟩
    · have hmem : 2 ∈ S :=
        mem_erase.mpr ⟨Ne.symm hr2, mem_erase.mpr ⟨by decide, hm2⟩⟩
      obtain ⟨hrp, hre⟩ := hbase r (mem_erase.mp hr).2
      apply le_trans _ (le_max_right A B)
      apply hb S e hS hmem htwo hden hmod
      exact ⟨r, e r, hrp, notMem_erase _ _, hre, hnum⟩
  unfold S at hcard
  rw [card_erase_of_mem hr, card_erase_of_mem hm3] at hcard
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R16.H2 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := support_bound h1 h2 h3
  have hfin := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R16.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn h4 ht hprod _ _ _
  apply hA
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr (hK n hn.2 h4 ht hprod)) ⟨hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R16_H2_R2
