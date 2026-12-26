import OMAReductions.R_Erdos1052_erdos_1052_R12

/-!
# The primes outside the divisors of 2^a + 1

Write a = v₂(n). Since a is even, each odd prime dividing 2^a + 1
is 1 modulo 4. Each therefore contributes just one to the valuation sum,
and their product bounds their number by a/2. Thus the primes outside this
set supply more than half the valuation sum. Only primes congruent to 7
modulo 12 occurring to odd exponent can supply more than one each.

We separate the number of outside primes from the largest individual
contribution. Cubic growth bounds for both suffice, allowing both quantities
to grow with a. The fixed length product lemma H1 is proved below using
Dickson's lemma, independently of either growth bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R12_H3_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R12

/-- A fixed length equation on positive integers, without primality conditions. -/
def H1 : Prop :=
  ∀ k : ℕ, {x : Fin k → ℕ | (∀ i : Fin k, 0 < x i) ∧
    ∏ i, (1 + x i) = 2 * ∏ i, x i}.Finite

/-- Count only the odd primes which do not divide the forced divisor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ((n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1)).card ^ 3 ≤
      C * (padicValNat 2 n + 1)

/-- Control a single residue class of primes with odd exponent. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ p ∈ n.primeFactors, p % 12 = 7 → Odd (n.factorization p) →
      padicValNat 2 (p + 1) ^ 3 ≤ D * (padicValNat 2 n + 1)

/-- Comparable solutions have to coincide, by cross multiplication. -/
theorem fixed_length : H1 := by
  intro k
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (fun t : ℕ => (f t).val)
  let x := (f i).val
  let y := (f j).val
  obtain ⟨hx, ex⟩ := (f i).property
  obtain ⟨hy, ey⟩ := (f j).property
  have hne : x ≠ y := fun h => hij.ne (f.injective (Subtype.ext h))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  have hlt : x l < y l := lt_of_le_of_ne (hle l) hl
  have hprod : ∏ t, ((1 + y t) * x t) < ∏ t, ((1 + x t) * y t) := by
    refine prod_lt_prod (fun t _ => Nat.mul_pos (by omega) (hx t)) (fun t _ => ?_)
      ⟨l, mem_univ _, ?_⟩
    · rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y t)]
      exact Nat.add_le_add_right (hle t) _
    · rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y l)]
      exact Nat.add_lt_add_right hlt _
  change ∏ t, (1 + x t) = 2 * ∏ t, x t at ex
  change ∏ t, (1 + y t) = 2 * ∏ t, y t at ey
  rw [prod_mul_distrib, prod_mul_distrib, ex, ey, mul_assoc, mul_assoc,
    mul_comm (∏ t, y t)] at hprod
  exact lt_irrefl _ hprod

lemma finite_rank (h : H1) (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((h k).image (fun x : Fin k → ℕ => ∏ i, x i)).subset ?_
  rintro n ⟨hn, hk⟩
  let e := (equivFinOfCardEq hk).symm
  let x := fun i : Fin k => (e i).val ^ n.factorization (e i).val
  have transfer (g : ℕ → ℕ) :
      ∏ i, g (x i) = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
    rw [← prod_finset_coe _ n.primeFactors]
    exact Fintype.prod_equiv e (fun i => g (x i))
      (fun p => g (p.val ^ n.factorization p.val)) (fun _ => rfl)
  have he : ∏ i, x i = n := (transfer id).trans (prod_primeFactors_pow_self hn.2.ne')
  refine ⟨x, ⟨fun i => pow_pos (Nat.prime_of_mem_primeFactors (e i).property).pos _, ?_⟩, he⟩
  rw [he]
  exact (transfer (fun q => 1 + q)).trans (prod_eq_two_mul hn)

/-- The forced divisor can contain at most a/2 odd prime factors. -/
lemma count_seed {a : ℕ} (ha : 1 ≤ a) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 4 ≤ p ∧ p ∣ 2 ^ a + 1) : 2 * s.card ≤ a := by
  have hsub : s ⊆ (2 ^ a + 1).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2.2, by positivity⟩
  have hb : 2 ^ (2 * s.card) ≤ 2 ^ a + 1 := calc
    _ = ∏ _p ∈ s, 4 := by rw [pow_mul, prod_const]; rfl
    _ ≤ ∏ p ∈ s, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2.1)
    _ ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity)
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd _))
  by_contra! h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 1 ≤ 2 * s.card by omega)
  have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [pow_succ] at hpow
  omega

lemma seed_mod {p a : ℕ} (hp : p.Prime) (ha : Even a) (hd : p ∣ 2 ^ a + 1) :
    p % 4 ≠ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← two_mul, mul_comm 2 k, pow_mul] at hz
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)

-- Odd-exponent LTE as in the residual factor argument of reduction R14.
theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

lemma high_term {p e : ℕ} (hp : Odd p) (hm : p ^ e % 6 = 1)
    (h : 1 < padicValNat 2 (1 + p ^ e)) :
    p % 12 = 7 ∧ Odd e ∧ padicValNat 2 (1 + p ^ e) = padicValNat 2 (p + 1) := by
  have hd : 4 ∣ 1 + p ^ e :=
    (padicValNat_dvd_iff_le (by omega : 1 + p ^ e ≠ 0)).mpr (show 2 ≤ _ from h)
  have he : Odd e := by
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ho
    · have hs : (p ^ k) ^ 2 % 4 = 1 := by
        exact_mod_cast Int.sq_mod_four_eq_one_of_odd
          (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
      rw [← two_mul, mul_comm 2 k, pow_mul] at hd
      omega
    · exact ho
  have hv : padicValNat 2 (1 + p ^ e) = padicValNat 2 (p + 1) := by
    rw [add_comm, odd_power_valuation hp he]
  have hd' : 4 ∣ p + 1 :=
    (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mpr (show 2 ≤ padicValNat 2 (p + 1) by omega)
  refine ⟨?_, he, hv⟩
  obtain ⟨k, rfl⟩ := he
  have hs : p ^ 2 % 3 = 0 ∨ p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have hr : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hr] <;> decide
  rw [pow_succ, pow_mul] at hm
  have hm' : (p ^ 2) ^ k * p % 3 = 1 := by omega
  have hpow : (p ^ 2) ^ k % 3 = 0 ∨ (p ^ 2) ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hs with hs | hs
    · rw [hs]
      cases k <;> simp
    · simp [hs]
  rw [Nat.mul_mod] at hm'
  rcases hpow with hpow | hpow <;> simp [hpow] at hm' <;> omega

lemma combine {a k v C D : ℕ} (h : a + 1 ≤ 2 * (k * v))
    (hk : k ^ 3 ≤ C * (a + 1)) (hv : v ^ 3 ≤ D * (a + 1)) :
    a + 1 ≤ 8 * C * D := by
  apply Nat.le_of_mul_le_mul_right (c := (a + 1) ^ 2) _ (by positivity)
  calc
    _ = (a + 1) ^ 3 := by ring
    _ ≤ (2 * (k * v)) ^ 3 := Nat.pow_le_pow_left h _
    _ = 8 * (k ^ 3 * v ^ 3) := by ring
    _ ≤ 8 * (C * (a + 1) * (D * (a + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hv)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R12.H3 := by
  rintro h1 ⟨C, hc⟩ ⟨D, hd⟩
  refine ((Set.finite_Iic (8 * C * (D + 1) + 1)).biUnion
    (fun k _ => finite_rank h1 k)).subset ?_
  rintro n ⟨hn, h3, ha, he, hr, hm, _, hsum⟩
  let a := padicValNat 2 n
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => p ∣ 2 ^ a + 1)
  let T := O.filter (fun p => ¬ p ∣ 2 ^ a + 1)
  let w := fun p : ℕ => padicValNat 2 (1 + p ^ n.factorization p)
  have ha1 : 1 ≤ a := by unfold a; omega
  have hp (p : ℕ) (h : p ∈ O) : p.Prime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)
  have high (p : ℕ) (h : p ∈ O) (hw : 1 < w p) :=
    high_term ((hp p h).odd_of_ne_two (mem_erase.mp h).1) (hm p h).2 hw
  have hs : 2 * S.card ≤ a := by
    apply count_seed ha1
    intro p h
    obtain ⟨ho, hdiv⟩ := mem_filter.mp h
    have htwo := (hp p ho).two_le
    have hne := (mem_erase.mp ho).1
    have hmod := seed_mod (hp p ho) he hdiv
    exact ⟨hp p ho, by omega, hdiv⟩
  have hs' : ∑ p ∈ S, w p ≤ S.card := by
    calc
      _ ≤ ∑ _p ∈ S, 1 := by
        apply sum_le_sum
        intro p h
        obtain ⟨ho, hdiv⟩ := mem_filter.mp h
        by_contra! hw
        have hr' := (high p ho hw).1
        have hmod := seed_mod (hp p ho) he hdiv
        omega
      _ = _ := by simp
  have heq : ∑ p ∈ S, w p + ∑ p ∈ T, w p = a + 1 :=
    (sum_filter_add_sum_filter_not O (fun p => p ∣ 2 ^ a + 1) w).trans hsum
  have ht : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at heq
    omega
  obtain ⟨q, hq, hmax⟩ := exists_max_image T w ht
  have hbound : ∑ p ∈ T, w p ≤ T.card * w q := by
    simpa using sum_le_card_nsmul T w (w q) hmax
  have hv : w q ^ 3 ≤ (D + 1) * (a + 1) := by
    rw [add_mul, one_mul]
    by_cases hw : 1 < w q
    · have ho := (mem_filter.mp hq).1
      obtain ⟨hmod, hodd, hval⟩ := high q ho hw
      change w q = _ at hval
      rw [hval]
      exact (hd n hn h3 q (mem_of_mem_erase ho) hmod hodd).trans (Nat.le_add_right _ _)
    · have hw' := Nat.pow_le_pow_left (show w q ≤ 1 by omega) 3
      omega
  have hab := combine (a := a) (k := T.card) (v := w q) (C := C) (D := D + 1)
    (by omega) (hc n hn h3) hv
  have hcard : O.card ≤ a + 1 := card_odd_primeFactors_le hn ha1
  have herase : n.primeFactors.card - 1 ≤ O.card := pred_card_le_card_erase
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, Set.mem_Iic.mpr (by omega), hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R12_H3_R2
