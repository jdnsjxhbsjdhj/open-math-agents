import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1

/-!
For p = 2m + 1 congruent to 3 modulo 4, the middle factorial of a surviving
prime must be 1. Descending j steps from the middle gives
  (2j-1)‼ (m-j)! = (-2)^j mod p.
Thus we can sieve with the prime factors of a fixed sequence of integers.
We erase 2j+1 at each step since it corresponds to the excluded index k = 0.
Smaller odd primes already divide the double factorial, so they cannot occur.

The analytic inputs compare an upper bound from the prime number theorem
in the progression 3 mod 4 with a lower bound on the logarithmic weight
of the distinct prime factors collected by this sieve.
-/

open Asymptotics Filter Nat

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2

/-- The middle case of Wilson reflection for primes congruent to 3 modulo 4. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ((p / 2)! : ZMod p) ^ 2 = 1

/-- The upper half of the prime number theorem for the progression 3 mod 4. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    (({p : ℕ | p.Prime ∧ p % 4 = 3} ∩ Set.Icc 0 x).ncard : ℝ) * Real.log x ≤
      (1 / 2 + ε) * x

/-- A lower bound on the log weight of distinct prime factors of shifted
odd double factorials, omitting the boundary factor at each index. -/
def H3 : Prop :=
  let factors : ℕ → Finset ℕ := fun j =>
    let d : ℤ := (2 * j - 1)‼
    ((d + 2 ^ j) * (d + (-2) ^ j)).natAbs.primeFactors.erase (2 * j + 1)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    (1 / 2 - ε) * x ≤
      ∑ p ∈ ((Finset.range x).biUnion factors).filter (fun p => p ≤ x ∧ p % 4 = 3),
        Real.log p

section Proof

private theorem odd_step (j : ℕ) :
    (2 * (j + 1) - 1)‼ = (2 * j + 1) * (2 * j - 1)‼ := by
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_one]

private theorem past_middle {p m j : ℕ} (hm : p = 2 * m + 1) (hj : m < j) :
    ((2 * j - 1)‼ : ZMod p) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [odd_step, Nat.cast_mul]
    by_cases he : m = j
    · rw [← he, ← hm, ZMod.natCast_self, zero_mul]
    · rw [ih (by omega), mul_zero]

private theorem descend {p m j : ℕ} (hm : p = 2 * m + 1) (hj : j ≤ m) :
    ((2 * j - 1)‼ : ZMod p) * ((m - j)! : ZMod p) = (-2) ^ j * (m ! : ZMod p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht : ((2 * j + 1 : ℕ) : ZMod p) = -2 * ((m - j : ℕ) : ZMod p) := by
      have hs : 2 * j + 1 + 2 * (m - j) = p := by omega
      have hz := congrArg (fun n : ℕ => (n : ZMod p)) hs
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ZMod.natCast_self] at hz
      push_cast
      linear_combination hz
    have hf : ((m - j)! : ZMod p) =
        ((m - j : ℕ) : ZMod p) * ((m - (j + 1))! : ZMod p) := by
      have he : m - j = m - (j + 1) + 1 := by omega
      nth_rw 1 [he]
      rw [Nat.factorial_succ, Nat.cast_mul, ← he]
    rw [odd_step, Nat.cast_mul, ht, _root_.pow_succ',
      mul_assoc (-2 : ZMod p) ((-2) ^ j), ← ih (by omega), hf]
    ring

private theorem excluded {p j : ℕ} (hp : p.Prime) (hr : p % 4 = 3)
    (hsq : ((p / 2)! : ZMod p) ^ 2 = 1)
    (ha : ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 →
      (k ! : ZMod p) ≠ -1 ∧ (k ! : ZMod p) ≠ (-1) ^ k)
    (hne : p ≠ 2 * j + 1)
    (hd : p ∣ (((((2 * j - 1)‼ : ℤ) + 2 ^ j) *
      (((2 * j - 1)‼ : ℤ) + (-2) ^ j))).natAbs) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p / 2
  have hm : p = 2 * m + 1 := by dsimp [m]; omega
  have ho : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hmid : (m ! : ZMod p) = 1 :=
    (sq_eq_one_iff.mp hsq).resolve_right (ha m (by omega) (by omega)).1
  have ht : (2 : ZMod p) ≠ 0 := by
    intro he
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
  push_cast at hz
  have hD : ((2 * j - 1)‼ : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_add, zero_add] at hz
    exact mul_ne_zero (pow_ne_zero j ht) (pow_ne_zero j (neg_ne_zero.mpr ht)) hz
  have hj : j < m := by
    by_contra! h
    exact hD (past_middle hm (by omega))
  have hmul := descend hm hj.le
  rw [hmid, mul_one] at hmul
  obtain ⟨hneg, hpar⟩ := ha (m - j) (by omega) (by omega)
  rcases mul_eq_zero.mp hz with h | h
  · apply hpar
    apply mul_left_cancel₀ hD
    rw [hmul, eq_neg_of_add_eq_zero_left h]
    have he : (-1 : ZMod p) ^ (m - j) = -((-1 : ZMod p) ^ j) := by
      have heven : Even (2 * j) := even_two_mul j
      calc
        _ = (-1 : ZMod p) ^ (m - j) * (-1) ^ (2 * j) := by
          rw [heven.neg_one_pow, mul_one]
        _ = _ := by
          rw [← pow_add, show m - j + 2 * j = m + j by omega, pow_add,
            ho.neg_one_pow, neg_one_mul]
    rw [he, neg_pow]
    ring
  · apply hneg
    apply mul_left_cancel₀ hD
    rw [hmul, eq_neg_of_add_eq_zero_left h]
    ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1072_erdos_1072_variants_littleo_R1.H2 := by
  intro hsq hupper hlower
  let A : Set ℕ := {p : ℕ | p.Prime ∧ p % 4 = 3 ∧
    ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 →
      (k ! : ZMod p) ≠ -1 ∧ (k ! : ZMod p) ≠ (-1) ^ k}
  let factors : ℕ → Finset ℕ := fun j =>
    let d : ℤ := (2 * j - 1)‼
    ((d + 2 ^ j) * (d + (-2) ^ j)).natAbs.primeFactors.erase (2 * j + 1)
  change (fun x : ℕ => ((A ∩ Set.Icc 0 x).ncard : ℝ)) =o[atTop]
    (fun x : ℕ => (x : ℝ) / Real.log x)
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hupper (ε / 2) (half_pos hε), hlower (ε / 2) (half_pos hε),
    eventually_ge_atTop 2] with x hu hl hx
  let P := {p : ℕ | p.Prime ∧ p % 4 = 3} ∩ Set.Icc 0 x
  let S := A ∩ Set.Icc 0 x
  let B := ((Finset.range x).biUnion factors).filter (fun p => p ≤ x ∧ p % 4 = 3)
  have hB : (B : Set ℕ) ⊆ P := by
    intro p hp
    obtain ⟨hm, hle, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
    exact ⟨⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hj).2, hr⟩, Nat.zero_le _, hle⟩
  have hdis : Disjoint S (B : Set ℕ) := by
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨⟨hp, hr, ha⟩, _⟩ hb
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hb).1
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hj
    exact excluded hp hr (hsq p hp hr) ha hne (Nat.dvd_of_mem_primeFactors hd)
  have hsub : S ∪ (B : Set ℕ) ⊆ P := by
    apply Set.union_subset _ hB
    exact fun p hp => ⟨⟨hp.1.1, hp.1.2.1⟩, hp.2⟩
  have hfin : P.Finite := (Set.finite_Icc 0 x).subset Set.inter_subset_right
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_union_eq hdis (hfin.subset (Set.Subset.trans Set.subset_union_left hsub)),
    Set.ncard_coe_finset] at hcard
  have hc : (S.ncard : ℝ) + B.card ≤ P.ncard := by exact_mod_cast hcard
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hw : (∑ p ∈ B, Real.log p) ≤ (B.card : ℝ) * Real.log x := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ ?_
    intro p hp
    have hm := hB hp
    exact Real.log_le_log (by exact_mod_cast hm.1.1.pos) (by exact_mod_cast hm.2.2)
  change (P.ncard : ℝ) * Real.log x ≤ _ at hu
  change _ ≤ ∑ p ∈ B, Real.log p at hl
  change ‖(S.ncard : ℝ)‖ ≤ ε * ‖(x : ℝ) / Real.log x‖
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ S.ncard),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ x / Real.log x), ← mul_div_assoc,
    le_div_iff₀ hlog]
  linarith only [mul_le_mul_of_nonneg_right hc hlog.le, hu, hl, hw]

end Proof

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R2
