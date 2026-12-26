import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R2.H3.R1.H2.R1.H3.R1.H1`

Exact target (`H1`):
`closes [(3, 2, true), (5, 2, false), (11, 1, false), (107, 1, false)] 109 3 (10 ^ 21)`.

## Attribution
- Mathematical framework: W. Fang, *"There is no odd weird number below $10^{21}$"*, arXiv:2207.12906 (2022).
- Defining reduction: `reductions/Erdos470...R2.H3.R1.H2.R1.H3.R1.lean` (blob `8a1bd94fe946fd0a8c064f1108e6bca61f4529f0`).
- Adapted Lean 4 subset-sum interval lifting, AM-GM deficiency bounds, linear-witness prime cover
  certificates, and modular divisibility sieve from prior accepted `@bdolan02` proofs (including
  sibling cutoff 129 `H3` and cutoff 195 `H3`).

## Proof Outline
1. **Prefix abundancy & AM-GM dichotomy:**
   - Any `(e5, e11, e107)` with `e5 ≥ 3 ∧ e11 ≥ 2` either has an abundant proper prefix
     (`(4,2,1)`, `(3,3,1)`, `(3,2,2)` all satisfy `2 * M ≤ σ(M)`) or is `(3,2,1)` which is killed
     directly by AM-GM on deficiency of `n / r^c`. Hence **`e5 = 2 ∨ e11 = 1`**.
   - Universal prefix abundancy `< 474331 / 238500` gives `p ≤ 533` unconditionally; at `(2,1,1)`,
     abundancy gives `q ≤ 417`; elsewhere `M ≥ 5 * 264825` bounds `q` below `U_p / 24`.
2. **Subset-sum interval lifting & excess forcing (`E ∈ {2, 22}`):**
   - Base `2475 = 9 · 25 · 11` covers `[0, 2338] \ {2, 7, 22}` (18-divisor DP).
   - Mod-5 lifting (`99.divisors` hits all residues mod 5 with sum `≤ 12`), mod-11 lifting
     (`225.divisors` hits all residues mod 11 with sum `≤ 18`), an exact 4-case `107` step,
     and standard `GoodCov23` lifting give `GoodCov23 m.divisors U_m` with `2475 * U_m = 2338 * m`
     for `m = n / r^c`.
   - If `24 * r + 22 ≤ U_m`, standard lifting across `r^c` forces `E < 23`. Otherwise `c = 1`
     (by size) and `2 * m - σ(m) ≥ 2` (by parity + size), and an elementary `k = (E - 23) / r`
     decomposition excludes `E ≥ 23` directly.
   - `E = 7` forces `σ(n)` odd, hence all exponents even (`e5 = 2`, `e11, e107, a, b, c ≥ 2`),
     which is killed by AM-GM on `(2,2,2)`. Hence **`σ(n) = 2 * n + 2 ∨ σ(n) = 2 * n + 22`**.
3. **Collapse to 3 prefixes & pure odd-integer `q`-range sieve:**
   - Since `3 ∣ n`, `3 ∤ E`, and `5, 11, 107 ≡ 2 (mod 3)`, all of `e5, e11, e107` are even, forcing
     `e5 = 2`, `e11 ∈ {2, 4, 6, 8}`, `e107 ∈ {2, 4}`. Divisibility by `5` eliminates `e11 = 4`,
     size eliminates `(6,4)` and `(8,4)`, and AM-GM eliminates `(8,2)`, leaving only
     **`(2,2,2)`, `(2,2,4)`, `(2,6,2)`**.
   - AM-GM caps `a + b + c ≤ 5` for `(2,2,2)` and `a + b + c = 3` for `(2,2,4)` and `(2,6,2)`.
   - Linear-witness covers for `p ∈ [109, 533]` (length 213) and a pure odd-integer `q`-range
     sieve (requiring no primality certificate on `q`) eliminate all 9,136 surviving `(p, q)` pairs.
-/

namespace Erdos470Cutoff109H1

/- ### 1. Basic `sigmaPE`, multiplicative divisor sums, and `GoodCov23` -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * sigmaPE p e

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := rfl
private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = p * p + p + 1 := by simp [sigmaPE]; ring
private lemma sigmaPE_three (p : ℕ) : sigmaPE p 3 = p * p * p + p * p + p + 1 := by
  simp [sigmaPE]; ring
private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := rfl

private lemma sigmaPE_eq_sum_range (p : ℕ) :
    ∀ e, sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    rw [sigmaPE_succ_eq, sigmaPE_eq_sum_range p e]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (pow_succ' p i).symm

private lemma sigmaPE_ge_pow (p : ℕ) : ∀ e, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    rw [sigmaPE_succ_eq, pow_succ']
    exact le_trans (Nat.mul_le_mul_left p (sigmaPE_ge_pow p e)) (Nat.le_add_left _ _)

private lemma sigmaPE_ge_mul_add_one (p : ℕ) : ∀ e, 1 ≤ e → p ^ (e - 1) * (p + 1) ≤ sigmaPE p e
  | 0, h => by omega
  | 1, _ => by simp [sigmaPE]
  | e + 2, _ => by
    have ih := sigmaPE_ge_mul_add_one p (e + 1) (by omega)
    rw [sigmaPE_succ_eq]
    have hpow : p ^ (e + 1) * (p + 1) = p * (p ^ e * (p + 1)) := by rw [pow_succ']; ring
    have hmul : p * (p ^ e * (p + 1)) ≤ p * sigmaPE p (e + 1) := Nat.mul_le_mul_left p ih
    simpa [Nat.add_sub_cancel, hpow] using Nat.le_add_left_of_le hmul

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ e, sigmaPE p e * (p - 1) < p * p ^ e
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_sub_lt hp e
    rw [sigmaPE_succ_eq]
    have h1 : (1 + p * sigmaPE p e) * (p - 1) = (p - 1) + p * (sigmaPE p e * (p - 1)) := by ring
    rw [h1, pow_succ']
    have h2 : p * (sigmaPE p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      simpa [Nat.mul_succ] using this
    omega

private lemma sigmaPE_lt_frac {p x : ℕ} (hp : 2 ≤ p) (hxp : x ≤ p) (hx : 2 ≤ x) (e : ℕ) :
    sigmaPE p e * (x - 1) < x * p ^ e := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp e
  have h2 : p * (x - 1) ≤ x * (p - 1) := by
    zify [show 1 ≤ x by omega, show 1 ≤ p by omega]; nlinarith
  have h3 : sigmaPE p e * (x - 1) * (p - 1) < x * p ^ e * (p - 1) := by
    calc sigmaPE p e * (x - 1) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (x - 1) := by ring
      _ < (p * p ^ e) * (x - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = (p * (x - 1)) * p ^ e := by ring
      _ ≤ (x * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = x * p ^ e * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sigmaPE_ratio_mono {p e1 e2 : ℕ} (h : e1 ≤ e2) :
    sigmaPE p e1 * p ^ e2 ≤ sigmaPE p e2 * p ^ e1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    have h1 : sigmaPE p e1 * p ^ (e1 + k + 1) = (sigmaPE p e1 * p ^ (e1 + k)) * p := by
      rw [pow_succ]; ring
    have h2 : (sigmaPE p e1 * p ^ (e1 + k)) * p ≤ (sigmaPE p (e1 + k) * p ^ e1) * p :=
      Nat.mul_le_mul_right p ih
    have h3 : (sigmaPE p (e1 + k) * p ^ e1) * p = (p * sigmaPE p (e1 + k)) * p ^ e1 := by ring
    have h4 : (p * sigmaPE p (e1 + k)) * p ^ e1 ≤ sigmaPE p (e1 + k + 1) * p ^ e1 :=
      Nat.mul_le_mul_right _ (by rw [sigmaPE_succ_eq]; exact Nat.le_add_left _ _)
    exact le_trans (le_trans (le_of_eq h1) (le_trans h2 (le_of_eq h3))) h4

private lemma two_dvd_sigmaPE_of_odd {p : ℕ} (hp : Odd p) : ∀ k, 2 ∣ sigmaPE p (2 * k + 1)
  | 0 => by
    rw [show 2 * 0 + 1 = 1 by rfl, sigmaPE_one]
    rcases hp with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
  | k + 1 => by
    have ih := two_dvd_sigmaPE_of_odd hp k
    have hstep : sigmaPE p (2 * (k + 1) + 1) = 1 + p + p * p * sigmaPE p (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sigmaPE_succ_eq, sigmaPE_succ_eq]
      ring
    rw [hstep]
    rcases hp with ⟨m, rfl⟩
    rcases ih with ⟨t, ht⟩
    rw [ht]
    exact ⟨m + 1 + (2 * m + 1) * (2 * m + 1) * t, by ring⟩

private lemma three_dvd_sigmaPE_of_mod3 {p : ℕ} (hp : p % 3 = 2) : ∀ k, 3 ∣ sigmaPE p (2 * k + 1)
  | 0 => by
    rw [show 2 * 0 + 1 = 1 by rfl, sigmaPE_one]
    omega
  | k + 1 => by
    have ih := three_dvd_sigmaPE_of_mod3 hp k
    have hstep : sigmaPE p (2 * (k + 1) + 1) = (1 + p) + p * p * sigmaPE p (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sigmaPE_succ_eq, sigmaPE_succ_eq]
      ring
    rw [hstep]
    have h1 : 3 ∣ 1 + p := by omega
    exact dvd_add h1 (dvd_mul_of_dvd_right ih _)

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum_range]

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (e : ℕ) :
    ∑ d ∈ (m * p ^ e).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p e := by
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow hp e]

private lemma ndvd_mul2 {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b := fun h => (hp.dvd_mul.mp h).elim ha hb

private lemma ndvd_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (e : ℕ) :
    ¬ p ∣ q ^ e := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma ndvd_9 {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) : ¬ p ∣ 9 := by
  intro h
  have h1 : p ∣ 3 ^ 2 := by simpa using h
  have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h1)
  omega

private lemma abundant_lt_sigma {n : ℕ} (hAb : n.Abundant) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hn : 0 < n := by
    by_contra h0
    have hzero : n = 0 := by omega
    subst hzero
    simp [Nat.Abundant] at hAb
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  rw [Nat.Abundant] at hAb
  omega

private lemma def_lt_sigma {n d : ℕ}
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) (hdvd : d ∣ n) (hlt : d < n) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hD : d.Deficient := hdef d hmem
  rw [Nat.Deficient] at hD
  have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
    have hdpos : d ≠ 0 := by intro h0; subst h0; omega
    rw [← Nat.insert_self_properDivisors hdpos, Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff (f := fun d : ℕ => d) hTsub
  omega

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private lemma hasSum_disjoint_union {A B : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint A B) (ha : HasSum A a) (hb : HasSum B b) :
    HasSum (A ∪ B) (a + b) := by
  rcases ha with ⟨Sa, hSa, rfl⟩
  rcases hb with ⟨Sb, hSb, rfl⟩
  have hdisj' : Disjoint Sa Sb :=
    Finset.disjoint_left.mpr fun x hxA hxB => Finset.disjoint_left.mp hdisj (hSa hxA) (hSb hxB)
  refine ⟨Sa ∪ Sb, Finset.union_subset_union hSa hSb, ?_⟩
  rw [Finset.sum_union hdisj']

private lemma hasSum_image_mul {A : Finset ℕ} {p a : ℕ} (hp : 0 < p) (ha : HasSum A a) :
    HasSum (A.image (p * ·)) (p * a) := by
  rcases ha with ⟨S, hS, rfl⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private def GoodCov23 (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 23 ≤ s → s ≤ U → HasSum D s

/- ### 2. Base `2475 = 9 · 25 · 11` DP, mod-5/mod-11/107 lifting, and `GoodCov23` induction -/

private def dpStep (d : ℕ) (mask : ℕ) : ℕ :=
  mask ||| (mask <<< d)

private def dpBuild : List ℕ → ℕ → ℕ
  | [], mask => mask
  | d :: ds, mask => dpBuild ds (dpStep d mask)

private def bitSet (mask s : ℕ) : Bool :=
  mask.testBit s

private lemma bitSet_zero_iff (s : ℕ) : bitSet 1 s = true ↔ s = 0 := by
  cases s with
  | zero => simp [bitSet]
  | succ k => simp [bitSet, Nat.testBit_succ]

private lemma bitSet_dpStep {d mask s : ℕ} (h : bitSet (dpStep d mask) s = true) :
    bitSet mask s = true ∨ (d ≤ s ∧ bitSet mask (s - d) = true) := by
  unfold bitSet dpStep at h
  unfold bitSet
  rw [Nat.testBit_or, Nat.testBit_shiftLeft] at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Or.inl h1
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, hm⟩
    exact Or.inr ⟨by simpa using hd, hm⟩

private lemma dpBuild_sound :
    ∀ (ds : List ℕ) (D : Finset ℕ) (mask : ℕ),
      (∀ s, bitSet mask s = true → HasSum D s) →
      (∀ d ∈ ds, d ∉ D) →
      ds.Nodup →
      ∀ s, bitSet (dpBuild ds mask) s = true → HasSum (D ∪ ds.toFinset) s
  | [], D, mask, hbase, _, _, s, hs => by
    simpa [dpBuild] using hbase s hs
  | d :: ds, D, mask, hbase, hdisj, hnodup, s, hs => by
    rw [dpBuild] at hs
    rw [List.nodup_cons] at hnodup
    have hbase' : ∀ t, bitSet (dpStep d mask) t = true → HasSum (insert d D) t := by
      intro t ht
      rcases bitSet_dpStep ht with h1 | ⟨hdle, h2⟩
      · rcases hbase t h1 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
      · rcases hbase (t - d) h2 with ⟨S, hSsub, hSsum⟩
        have hd_not_S : d ∉ S := fun hdS => hdisj d List.mem_cons_self (hSsub hdS)
        refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
        rw [Finset.sum_insert hd_not_S, hSsum]
        omega
    have hdisj' : ∀ x ∈ ds, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnodup.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hD
    have hres := dpBuild_sound ds (insert d D) (dpStep d mask) hbase' hdisj' hnodup.2 s hs
    have hunion : insert d D ∪ ds.toFinset = D ∪ (d :: ds).toFinset := by
      ext x; simp
    rwa [hunion] at hres

private def divs2475 : List ℕ :=
  [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 75, 99, 165, 225, 275, 495, 825, 2475]

private def checkBase2475Mask : Bool :=
  let mask := dpBuild divs2475 1
  (List.range 2339).all fun s =>
    s == 2 || s == 7 || s == 22 || bitSet mask s

private lemma checkBase2475Mask_ok : checkBase2475Mask = true := by decide +kernel
private lemma divs2475_nodup : divs2475.Nodup := by decide

private lemma divs2475_sub : divs2475.toFinset ⊆ (2475 : ℕ).divisors := by
  intro x hx
  have hmem : x ∈ divs2475 := List.mem_toFinset.mp hx
  have hdvd : x ∣ 2475 := by fin_cases hmem <;> norm_num
  exact Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩

private lemma base2475_hasSum {s : ℕ} (hs : s ≤ 2338) (h2 : s ≠ 2) (h7 : s ≠ 7) (h22 : s ≠ 22) :
    HasSum (2475 : ℕ).divisors s := by
  have hall := List.all_eq_true.mp checkBase2475Mask_ok s (List.mem_range.mpr (by omega))
  have hbit : bitSet (dpBuild divs2475 1) s = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ((h | h) | h) | h
    · exact absurd h h2
    · exact absurd h h7
    · exact absurd h h22
    · exact h
  have hbase : ∀ t, bitSet 1 t = true → HasSum (∅ : Finset ℕ) t := by
    intro t ht
    rw [bitSet_zero_iff] at ht; subst ht
    exact ⟨∅, Finset.Subset.refl _, by simp⟩
  have hres := dpBuild_sound divs2475 ∅ 1 hbase (fun _ _ => by simp) divs2475_nodup s hbit
  rw [Finset.empty_union] at hres
  rcases hres with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub divs2475_sub, hSsum⟩

private lemma base2475_goodCov : GoodCov23 (2475 : ℕ).divisors 2338 :=
  fun _ hlo hhi => base2475_hasSum hhi (by omega) (by omega) (by omega)

-- Mod-5 representatives in `99.divisors`: {0, 1, 12, 3, 4}, all ≤ 12.
private lemma base99_res5 (r : ℕ) (hr : r < 5) :
    ∃ t, t ≤ 12 ∧ t % 5 = r ∧ HasSum (99 : ℕ).divisors t := by
  have h1 : 1 ∈ (99 : ℕ).divisors := by decide
  have h3 : 3 ∈ (99 : ℕ).divisors := by decide
  have h11 : 11 ∈ (99 : ℕ).divisors := by decide
  interval_cases r
  · exact ⟨0, by norm_num, by norm_num, ∅, Finset.empty_subset _, by simp⟩
  · exact ⟨1, by norm_num, by norm_num, {1}, by simpa, by simp⟩
  · refine ⟨12, by norm_num, by norm_num, {1, 11}, ?_, by decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · exact ⟨3, by norm_num, by norm_num, {3}, by simpa, by simp⟩
  · refine ⟨4, by norm_num, by norm_num, {1, 3}, ?_, by decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

-- Mod-11 representatives in `225.divisors`: all ≤ 18.
private def res11Table (r : ℕ) : ℕ :=
  match r with
  | 0 => 0 | 1 => 1 | 2 => 13 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 6 | 7 => 18 | 8 => 8 | 9 => 9 | _ => 10

private def divs225 : List ℕ := [1, 3, 5, 9, 15, 25, 45, 75, 225]

private def checkRes11 : Bool :=
  let mask := dpBuild divs225 1
  (List.range 11).all fun r =>
    let t := res11Table r
    t ≤ 18 && t % 11 == r && bitSet mask t

private lemma checkRes11_ok : checkRes11 = true := by decide +kernel
private lemma divs225_nodup : divs225.Nodup := by decide

private lemma divs225_sub : divs225.toFinset ⊆ (225 : ℕ).divisors := by
  intro x hx
  have hmem : x ∈ divs225 := List.mem_toFinset.mp hx
  have hdvd : x ∣ 225 := by fin_cases hmem <;> norm_num
  exact Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩

private lemma base225_res11 (r : ℕ) (hr : r < 11) :
    res11Table r ≤ 18 ∧ res11Table r % 11 = r ∧ HasSum (225 : ℕ).divisors (res11Table r) := by
  have hall := List.all_eq_true.mp checkRes11_ok r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  rcases hall with ⟨⟨hle, hmod⟩, hbit⟩
  have hbase : ∀ t, bitSet 1 t = true → HasSum (∅ : Finset ℕ) t := by
    intro t ht
    rw [bitSet_zero_iff] at ht; subst ht
    exact ⟨∅, Finset.Subset.refl _, by simp⟩
  have hres := dpBuild_sound divs225 ∅ 1 hbase (fun _ _ => by simp) divs225_nodup (res11Table r) hbit
  rw [Finset.empty_union] at hres
  rcases hres with ⟨S, hSsub, hSsum⟩
  exact ⟨hle, hmod, S, Finset.Subset.trans hSsub divs225_sub, hSsum⟩

private lemma base9_pow5_11_goodCov :
    ∀ k5, GoodCov23 (9 * 5 ^ (k5 + 2) * 11).divisors (2338 * 5 ^ k5)
  | 0 => by simpa using base2475_goodCov
  | k5 + 1 => by
    have ih := base9_pow5_11_goodCov k5
    have hprev_sub : (9 * 5 ^ (k5 + 2) * 11).divisors ⊆ (9 * 5 ^ (k5 + 3) * 11).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) ?_, by positivity⟩
      exact mul_dvd_mul_right (mul_dvd_mul_left 9 (pow_dvd_pow 5 (by omega))) 11
    have h99_sub : (99 : ℕ).divisors ⊆ (9 * 5 ^ (k5 + 3) * 11).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) ?_, by positivity⟩
      exact ⟨5 ^ (k5 + 3), by ring⟩
    have himg_sub : (9 * 5 ^ (k5 + 2) * 11).divisors.image (5 * ·) ⊆ (9 * 5 ^ (k5 + 3) * 11).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show (9 : ℕ) * 5 ^ (k5 + 3) * 11 = 5 * (9 * 5 ^ (k5 + 2) * 11) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left 5 (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint (99 : ℕ).divisors ((9 * 5 ^ (k5 + 2) * 11).divisors.image (5 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      have h5 : (5 : ℕ) ∣ 99 := dvd_trans (dvd_mul_right 5 d) (Nat.dvd_of_mem_divisors hx1)
      omega
    intro s hlo hhi
    by_cases hsU : s ≤ 2338 * 5 ^ k5
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · have hpow_ge : 1 ≤ 5 ^ k5 := Nat.one_le_pow k5 5 (by norm_num)
      have hU_ge : 2338 ≤ 2338 * 5 ^ k5 := by nlinarith
      rcases base99_res5 (s % 5) (Nat.mod_lt s (by norm_num)) with ⟨t, ht_le, ht_mod, htSum⟩
      have hq_lo : 23 ≤ (s - t) / 5 := by omega
      have hq_hi : (s - t) / 5 ≤ 2338 * 5 ^ k5 := by
        apply Nat.div_le_of_le_mul
        have : 5 * (2338 * 5 ^ k5) = 2338 * 5 ^ (k5 + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + 5 * ((s - t) / 5) = s := by omega
      have hqSum := ih ((s - t) / 5) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul (by norm_num) hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset h99_sub himg_sub), hSsum⟩

private lemma base9_pow5_pow11_goodCov (k5 : ℕ) :
    ∀ k11, GoodCov23 (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1)).divisors (2338 * 5 ^ k5 * 11 ^ k11)
  | 0 => by simpa using base9_pow5_11_goodCov k5
  | k11 + 1 => by
    have ih := base9_pow5_pow11_goodCov k5 k11
    have hprev_sub : (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1)).divisors ⊆
        (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 2)).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) ?_, by positivity⟩
      exact mul_dvd_mul_left _ (pow_dvd_pow 11 (by omega))
    have h225_sub : (225 : ℕ).divisors ⊆ (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 2)).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) ?_, by positivity⟩
      have h1 : (225 : ℕ) ∣ 9 * 5 ^ (k5 + 2) := by
        rw [show (225 : ℕ) = 9 * 5 ^ 2 by norm_num]
        exact mul_dvd_mul_left 9 (pow_dvd_pow 5 (by omega))
      exact dvd_mul_of_dvd_left h1 _
    have himg_sub : (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1)).divisors.image (11 * ·) ⊆
        (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 2)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show (9 : ℕ) * 5 ^ (k5 + 2) * 11 ^ (k11 + 2) = 11 * (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1)) by
        rw [pow_succ]; ring]
      exact mul_dvd_mul_left 11 (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint (225 : ℕ).divisors ((9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1)).divisors.image (11 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      have h11 : (11 : ℕ) ∣ 225 := dvd_trans (dvd_mul_right 11 d) (Nat.dvd_of_mem_divisors hx1)
      omega
    intro s hlo hhi
    by_cases hsU : s ≤ 2338 * 5 ^ k5 * 11 ^ k11
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · have hpow_ge : 1 ≤ 5 ^ k5 * 11 ^ k11 :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))
      have hU_ge : 2338 ≤ 2338 * 5 ^ k5 * 11 ^ k11 := by nlinarith
      rcases base225_res11 (s % 11) (Nat.mod_lt s (by norm_num)) with ⟨ht_le, ht_mod, htSum⟩
      set t := res11Table (s % 11)
      have hq_lo : 23 ≤ (s - t) / 11 := by omega
      have hq_hi : (s - t) / 11 ≤ 2338 * 5 ^ k5 * 11 ^ k11 := by
        apply Nat.div_le_of_le_mul
        have : 11 * (2338 * 5 ^ k5 * 11 ^ k11) = 2338 * 5 ^ k5 * 11 ^ (k11 + 1) := by
          rw [pow_succ]; ring
        omega
      have hdecomp : t + 11 * ((s - t) / 11) = s := by omega
      have hqSum := ih ((s - t) / 11) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul (by norm_num) hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset h225_sub himg_sub), hSsum⟩

private lemma goodCov23_mul_107_one {m U : ℕ} (hm : 0 < m) (hnd : ¬ 107 ∣ m)
    (h2475 : (2475 : ℕ) ∣ m) (hcov : GoodCov23 m.divisors U) (hU : 2338 ≤ U) :
    GoodCov23 (m * 107).divisors (U * 107) := by
  have h2475_sub : (2475 : ℕ).divisors ⊆ m.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) h2475, hm.ne'⟩
  have hM0_sub : m.divisors ⊆ (m * 107).divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
  have hM1_sub : m.divisors.image (107 * ·) ⊆ (m * 107).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
    rw [mul_comm m 107]; exact mul_dvd_mul_left 107 (Nat.dvd_of_mem_divisors hd)
  have hdisj : Disjoint m.divisors (m.divisors.image (107 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
    exact hnd (dvd_trans (dvd_mul_right 107 d) (Nat.dvd_of_mem_divisors hx1))
  have hasSum_m : ∀ x, x ≤ U → x ≠ 2 → x ≠ 7 → x ≠ 22 → HasSum m.divisors x := fun x hx h2 h7 h22 => by
    by_cases h23 : 23 ≤ x
    · exact hcov x h23 hx
    · rcases base2475_hasSum (by omega) h2 h7 h22 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub h2475_sub, hSsum⟩
  intro s hlo hhi
  by_cases hsU : s ≤ U
  · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
  · set q0 := s / 107
    set r0 := s % 107
    have hq0_ge : 21 ≤ q0 := by omega
    have hq0_le : q0 ≤ U := by omega
    have hr0_lt : r0 < 107 := Nat.mod_lt s (by norm_num)
    have hqt : ∃ q t, t + 107 * q = s ∧ q ≤ U ∧ q ≠ 2 ∧ q ≠ 7 ∧ q ≠ 22 ∧
        t ≤ U ∧ t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22 := by
      by_cases hq22 : q0 = 22
      · exact ⟨21, r0 + 107, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
      · by_cases hrbad : r0 = 2 ∨ r0 = 7 ∨ r0 = 22
        · by_cases hq23 : q0 = 23
          · exact ⟨21, r0 + 214, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega⟩
          · exact ⟨q0 - 1, r0 + 107, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega⟩
        · exact ⟨q0, r0, by omega, hq0_le, by omega, by omega, hq22,
            by omega, by omega, by omega, by omega⟩
    rcases hqt with ⟨q, t, hdecomp, hqU, hq2, hq7, hq22', htU, ht2, ht7, ht22⟩
    have hcomb := hasSum_disjoint_union hdisj
      (hasSum_m t htU ht2 ht7 ht22) (hasSum_image_mul (by norm_num) (hasSum_m q hqU hq2 hq7 hq22'))
    rw [hdecomp] at hcomb
    rcases hcomb with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hM1_sub), hSsum⟩

private lemma goodCov23_mul_107_pow {m U : ℕ} (hm : 0 < m) (hnd : ¬ 107 ∣ m)
    (h2475 : (2475 : ℕ) ∣ m) (hcov : GoodCov23 m.divisors U) (hU : 2338 ≤ U) :
    ∀ k, GoodCov23 (m * 107 ^ (k + 1)).divisors (U * 107 ^ (k + 1))
  | 0 => by simpa using goodCov23_mul_107_one hm hnd h2475 hcov hU
  | k + 1 => by
    have ih := goodCov23_mul_107_pow hm hnd h2475 hcov hU k
    have hM0_sub : m.divisors ⊆ (m * 107 ^ (k + 2)).divisors := fun x hx =>
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hMe_sub : (m * 107 ^ (k + 1)).divisors.image (107 * ·) ⊆ (m * 107 ^ (k + 2)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * 107 ^ (k + 2) = 107 * (m * 107 ^ (k + 1)) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left 107 (Nat.dvd_of_mem_divisors hd)
    have hprev_sub : (m * 107 ^ (k + 1)).divisors ⊆ (m * 107 ^ (k + 2)).divisors := fun x hx =>
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx)
        (mul_dvd_mul_left m (pow_dvd_pow 107 (by omega))), by positivity⟩
    have hdisj : Disjoint m.divisors ((m * 107 ^ (k + 1)).divisors.image (107 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right 107 d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U * 107 ^ (k + 1)
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · have hpow_ge : 107 ≤ 107 ^ (k + 1) := by
        calc 107 = 107 ^ 1 := by norm_num
          _ ≤ 107 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hU_ge : 2338 * 107 ≤ U * 107 ^ (k + 1) := Nat.mul_le_mul hU hpow_ge
      set t := 23 + (s - 23) % 107
      have hq_lo : 23 ≤ (s - t) / 107 := by omega
      have hq_hi : (s - t) / 107 ≤ U * 107 ^ (k + 1) := by
        apply Nat.div_le_of_le_mul
        have : 107 * (U * 107 ^ (k + 1)) = U * 107 ^ (k + 2) := by rw [pow_succ]; ring
        rw [this]; exact le_trans (Nat.sub_le s t) hhi
      have hdecomp : t + 107 * ((s - t) / 107) = s := by omega
      have htSum := hcov t (by omega) (by omega)
      have hqSum := ih ((s - t) / 107) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul (by norm_num) hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov23_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov23 m.divisors U) (hstep : 24 * p + 22 ≤ U) (e : ℕ) :
    GoodCov23 (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := fun x hx =>
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint m.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U
    · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · set t := 23 + (s - 23) % p
      have hmod_lt : (s - 23) % p < p := Nat.mod_lt _ hppos
      have ht1 : 23 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 23 * p ≤ s - t := by omega
      have hq_lo : 23 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 23) - (s - 23) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 23) p
          have : (s - 23) - (s - 23) % p = p * ((s - 23) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht1 ht2
      have hqSum := ih ((s - t) / p) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

/- ### 3. Exact `σ(n)` formula, generic AM-GM, `e5 = 2 ∨ e11 = 1`, and `p ≤ 533` -/

private lemma sigma_9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide

private lemma sig_M_formula (e5 e11 e107 : ℕ) :
    ∑ d ∈ (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107).divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp107 : Nat.Prime 107 := by norm_num
  have hnd5 : ¬ 5 ∣ 9 := by norm_num
  have hnd11 : ¬ 11 ∣ 9 * 5 ^ e5 := ndvd_mul2 hp11 (by norm_num) (ndvd_pow hp11 hp5 (by omega) e5)
  have hnd107 : ¬ 107 ∣ 9 * 5 ^ e5 * 11 ^ e11 :=
    ndvd_mul2 hp107 (ndvd_mul2 hp107 (by norm_num) (ndvd_pow hp107 hp5 (by omega) e5))
      (ndvd_pow hp107 hp11 (by omega) e11)
  rw [sig_mul_pow hp107 hnd107 e107, sig_mul_pow hp11 hnd11 e11, sig_mul_pow hp5 hnd5 e5, sigma_9]

private lemma sig_n_formula {e5 e11 e107 p a q b r c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r) :
    ∑ d ∈ (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c).divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp107 : Nat.Prime 107 := by norm_num
  have hndp : ¬ p ∣ 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_9 hp (by omega))
      (ndvd_pow hp hp5 (by omega) e5)) (ndvd_pow hp hp11 (by omega) e11))
      (ndvd_pow hp hp107 (by omega) e107)
  have hndq : ¬ q ∣ 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_9 hq (by omega))
      (ndvd_pow hq hp5 (by omega) e5)) (ndvd_pow hq hp11 (by omega) e11))
      (ndvd_pow hq hp107 (by omega) e107)) (ndvd_pow hq hp (by omega) a)
  have hndr : ¬ r ∣ 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_9 hr (by omega))
      (ndvd_pow hr hp5 (by omega) e5)) (ndvd_pow hr hp11 (by omega) e11))
      (ndvd_pow hr hp107 (by omega) e107)) (ndvd_pow hr hp (by omega) a))
      (ndvd_pow hr hq (by omega) b)
  rw [sig_mul_pow hr hndr c, sig_mul_pow hq hndq b, sig_mul_pow hp hndp a, sig_M_formula]

private lemma sig_m_formula {e5 e11 e107 p a q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) :
    ∑ d ∈ (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b).divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 * sigmaPE p a * sigmaPE q b := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp107 : Nat.Prime 107 := by norm_num
  have hndp : ¬ p ∣ 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_9 hp (by omega))
      (ndvd_pow hp hp5 (by omega) e5)) (ndvd_pow hp hp11 (by omega) e11))
      (ndvd_pow hp hp107 (by omega) e107)
  have hndq : ¬ q ∣ 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_9 hq (by omega))
      (ndvd_pow hq hp5 (by omega) e5)) (ndvd_pow hq hp11 (by omega) e11))
      (ndvd_pow hq hp107 (by omega) e107)) (ndvd_pow hq hp (by omega) a)
  rw [sig_mul_pow hq hndq b, sig_mul_pow hp hndp a, sig_M_formula]

private lemma amgm_pq_bound {M S p a q b : ℕ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hS_lt : S < 2 * M)
    (hdef : S * sigmaPE p a * sigmaPE q b < 2 * (M * p ^ a * q ^ b)) :
    4 * S ^ 2 < (2 * M - S) ^ 2 * (p * q) := by
  have hpa := sigmaPE_ge_mul_add_one p a ha
  have hqb := sigmaPE_ge_mul_add_one q b hb
  have hpa_eq : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hqb_eq : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hdef1 : S * (p + 1) * (q + 1) < 2 * M * p * q := by
    have hle : S * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) ≤ S * sigmaPE p a * sigmaPE q b := by
      have : S * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) =
          S * (p ^ (a - 1) * (p + 1)) * (q ^ (b - 1) * (q + 1)) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left S hpa) hqb
    have hlt' : S * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) <
        2 * M * p * q * (p ^ (a - 1) * q ^ (b - 1)) := by
      have : 2 * M * p * q * (p ^ (a - 1) * q ^ (b - 1)) = 2 * (M * p ^ a * q ^ b) := by
        rw [hpa_eq, hqb_eq]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt'
  set D := 2 * M - S
  have hD_sum : D + S = 2 * M := by omega
  have h1 : S * (p + q) < D * (p * q) := by
    have : (D + S) * p * q = D * (p * q) + S * (p * q) := by ring
    rw [← hD_sum] at hdef1
    nlinarith
  have h2 : (S * (p + q)) ^ 2 < (D * (p * q)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have hamgm : 4 * (p * q) ≤ (p + q) ^ 2 := by
    have : (p + q : ℤ) ^ 2 - 4 * (p * q : ℤ) = ((p : ℤ) - q) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ ((p : ℤ) - q) ^ 2 := sq_nonneg _
    zify; linarith
  have hsq : 4 * S ^ 2 * (p * q) ≤ (S * (p + q)) ^ 2 := by
    have : (S * (p + q)) ^ 2 = S ^ 2 * (p + q) ^ 2 := by ring
    rw [this]; have := Nat.mul_le_mul_left (S ^ 2) hamgm; linarith
  have hlt2 : 4 * S ^ 2 * (p * q) < (D ^ 2 * (p * q)) * (p * q) := by
    have : (D * (p * q)) ^ 2 = (D ^ 2 * (p * q)) * (p * q) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right hlt2

private lemma amgm_sum_bound {M S p a q b r c : ℕ}
    (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hS_lt : S < 2 * M)
    (hdef : S * sigmaPE p a * sigmaPE q b < 2 * (M * p ^ a * q ^ b))
    (hlt : M * p ^ a * q ^ b * r ^ c < 10 ^ 21) :
    M ^ 2 * (4 * S ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) < (2 * M - S) ^ 6 * (10 ^ 21) ^ 2 := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  set D := 2 * M - S
  have hD_pos : 0 < D := by omega
  have hM_pos : 0 < M := by omega
  have hpq := amgm_pq_bound hp_pos hq_pos ha hb hS_lt hdef
  have hr2 : 4 * S ^ 2 < D ^ 2 * (r * r) :=
    lt_of_lt_of_le hpq (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  have hcube : (4 * S ^ 2) ^ 3 < D ^ 6 * (p * q * r) ^ 2 := by
    have h2' : (4 * S ^ 2) ^ 2 < (D ^ 2 * (p * q)) ^ 2 := Nat.pow_lt_pow_left hpq (by norm_num)
    have h3' : (4 * S ^ 2) ^ 2 * (4 * S ^ 2) < (D ^ 2 * (p * q)) ^ 2 * (D ^ 2 * (r * r)) :=
      Nat.mul_lt_mul_of_lt_of_le h2' (le_of_lt hr2) (by positivity)
    have hL : (4 * S ^ 2) ^ 2 * (4 * S ^ 2) = (4 * S ^ 2) ^ 3 := by ring
    have hR : (D ^ 2 * (p * q)) ^ 2 * (D ^ 2 * (r * r)) = D ^ 6 * (p * q * r) ^ 2 := by ring
    rw [← hL, ← hR]; exact h3'
  have hpa_eq : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hqb_eq : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hrc_eq : r ^ c = r ^ (c - 1) * r := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
  have hextra : 109 ^ (a + b + c - 3) ≤ p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1) := by
    have h1' : 109 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp109 (a - 1)
    have h2' : 109 ^ (b - 1) ≤ q ^ (b - 1) := Nat.pow_le_pow_left (by omega) (b - 1)
    have h3' : 109 ^ (c - 1) ≤ r ^ (c - 1) := Nat.pow_le_pow_left (by omega) (c - 1)
    have hsum : a + b + c - 3 = (a - 1) + (b - 1) + (c - 1) := by omega
    rw [hsum, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
  have hn_ge : M * (p * q * r) * 109 ^ (a + b + c - 3) ≤ M * p ^ a * q ^ b * r ^ c := by
    have heq : M * p ^ a * q ^ b * r ^ c =
        (M * (p * q * r)) * (p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1)) := by
      rw [hpa_eq, hqb_eq, hrc_eq]; ring
    rw [heq]; exact Nat.mul_le_mul_left _ hextra
  have hn_sq : (M * (p * q * r) * 109 ^ (a + b + c - 3)) ^ 2 < (10 ^ 21) ^ 2 :=
    Nat.pow_lt_pow_left (lt_of_le_of_lt hn_ge hlt) (by norm_num)
  have hstep1 : M ^ 2 * (4 * S ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) <
      D ^ 6 * (M * (p * q * r) * 109 ^ (a + b + c - 3)) ^ 2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hcube
      (show 0 < M ^ 2 * 109 ^ (2 * (a + b + c - 3)) by positivity)
    have hL : M ^ 2 * 109 ^ (2 * (a + b + c - 3)) * (4 * S ^ 2) ^ 3 =
        M ^ 2 * (4 * S ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) := by ring
    have hR : M ^ 2 * 109 ^ (2 * (a + b + c - 3)) * (D ^ 6 * (p * q * r) ^ 2) =
        D ^ 6 * (M * (p * q * r) * 109 ^ (a + b + c - 3)) ^ 2 := by
      rw [mul_comm 2 (a + b + c - 3), pow_mul]; ring
    rw [← hL, ← hR]; exact hmul
  exact lt_trans hstep1 (Nat.mul_lt_mul_of_pos_left hn_sq (by positivity))

private lemma prefix_ratio_mono {e5 e11 e107 f5 f11 f107 : ℕ}
    (h5 : f5 ≤ e5) (h11 : f11 ≤ e11) (h107 : f107 ≤ e107) :
    (13 * sigmaPE 5 f5 * sigmaPE 11 f11 * sigmaPE 107 f107) *
      (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107) ≤
    (13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107) *
      (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) := by
  have m5 := sigmaPE_ratio_mono (p := 5) h5
  have m11 := sigmaPE_ratio_mono (p := 11) h11
  have m107 := sigmaPE_ratio_mono (p := 107) h107
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul m5 m11) m107
  have h117 := Nat.mul_le_mul_left (13 * 9) hmul
  have hL : 13 * 9 * (sigmaPE 5 f5 * 5 ^ e5 * (sigmaPE 11 f11 * 11 ^ e11) * (sigmaPE 107 f107 * 107 ^ e107)) =
      (13 * sigmaPE 5 f5 * sigmaPE 11 f11 * sigmaPE 107 f107) * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107) := by ring
  have hR : 13 * 9 * (sigmaPE 5 e5 * 5 ^ f5 * (sigmaPE 11 e11 * 11 ^ f11) * (sigmaPE 107 e107 * 107 ^ f107)) =
      (13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107) * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) := by ring
  rw [← hL, ← hR]; exact h117

private lemma force_e5_2_or_e11_1 {e5 e11 e107 p a q b r c : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he107 : 1 ≤ e107)
    (hp : p.Prime) (hq : q.Prime) (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : ∀ d ∈ (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient) :
    e5 = 2 ∨ e11 = 1 := by
  by_contra h
  have h3 : 3 ≤ e5 := by omega
  have h2 : 2 ≤ e11 := by omega
  set M := 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107
  set S := 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107
  have hM_lt_n : M < M * (p ^ a * q ^ b * r ^ c) := by
    have hM_pos : 0 < M := by positivity
    have h1 : 1 < p ^ a * q ^ b * r ^ c := by
      have hp1 : 109 ≤ p ^ a := le_trans hp109 (by calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha)
      have hq1 : 1 ≤ q ^ b := Nat.one_le_pow _ _ (by omega)
      have hr1 : 1 ≤ r ^ c := Nat.one_le_pow _ _ (by omega)
      have hpq : 109 ≤ p ^ a * q ^ b := le_trans hp1 (Nat.le_mul_of_pos_right _ hq1)
      have hpqr : 109 ≤ p ^ a * q ^ b * r ^ c := le_trans hpq (Nat.le_mul_of_pos_right _ hr1)
      omega
    nlinarith
  have hM_def : S < 2 * M := by
    have hdvd : M ∣ 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c :=
      ⟨p ^ a * q ^ b * r ^ c, by dsimp only [M]; ring⟩
    have hlt' : M < 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c := by
      have : M * (p ^ a * q ^ b * r ^ c) = 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c := by
        dsimp only [M]; ring
      rw [← this]; exact hM_lt_n
    have hd := def_lt_sigma hdef hdvd hlt'
    rw [sig_M_formula] at hd; exact hd
  have kill_ab : ∀ f5 f11 f107, f5 ≤ e5 → f11 ≤ e11 → f107 ≤ e107 →
      2 * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) ≤
        13 * sigmaPE 5 f5 * sigmaPE 11 f11 * sigmaPE 107 f107 → False := by
    intro f5 f11 f107 hf5 hf11 hf107 hab
    have hmono := prefix_ratio_mono hf5 hf11 hf107
    have hMf_pos : 0 < 9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107 := by positivity
    have h1 : 2 * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) * M ≤ S * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) :=
      le_trans (Nat.mul_le_mul_right M hab) hmono
    have h2' : S * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) < (2 * M) * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) :=
      Nat.mul_lt_mul_of_pos_right hM_def hMf_pos
    have h3' : 2 * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) * M = (2 * M) * (9 * 5 ^ f5 * 11 ^ f11 * 107 ^ f107) := by ring
    omega
  by_cases h4 : 4 ≤ e5
  · exact kill_ab 4 2 1 h4 h2 he107 (by decide)
  · by_cases h11_3 : 3 ≤ e11
    · exact kill_ab 3 3 1 h3 h11_3 he107 (by decide)
    · by_cases h107_2 : 2 ≤ e107
      · exact kill_ab 3 2 2 h3 h2 h107_2 (by decide)
      · -- (e5, e11, e107) = (3, 2, 1): AM-GM kill!
        have he5_eq : e5 = 3 := by omega
        have he11_eq : e11 = 2 := by omega
        have he107_eq : e107 = 1 := by omega
        subst he5_eq; subst he11_eq; subst he107_eq
        set m := 9 * 5 ^ 3 * 11 ^ 2 * 107 ^ 1 * p ^ a * q ^ b
        have hm_pos : 0 < m := by
          have hp_pos : 0 < p := by omega
          have hq_pos : 0 < q := by omega
          positivity
        have hm_lt : m < m * r ^ c := by
          have : 1 < r ^ c := by
            have : 109 ≤ r ^ c := le_trans (by omega : 109 ≤ r) (by calc r = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
            omega
          nlinarith
        have hm_def := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
        rw [sig_m_formula hp hq hp109 hqlt] at hm_def
        have hS321 : 13 * sigmaPE 5 3 * sigmaPE 11 2 * sigmaPE 107 1 = 29130192 := by decide
        have hM321 : 9 * 5 ^ 3 * 11 ^ 2 * 107 ^ 1 = 14565375 := by norm_num
        dsimp only [m] at hm_def hlt
        rw [hS321, hM321] at hm_def
        rw [hM321] at hlt
        have hamgm := amgm_sum_bound hp109 hqlt hrlt ha hb hc (by norm_num) hm_def hlt
        have hge : 14565375 ^ 2 * (4 * 29130192 ^ 2) ^ 3 ≤
            14565375 ^ 2 * (4 * 29130192 ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
        have hbig : (2 * 14565375 - 29130192) ^ 6 * (10 ^ 21) ^ 2 ≤
            14565375 ^ 2 * (4 * 29130192 ^ 2) ^ 3 := by norm_num
        exact absurd (le_trans hbig hge) (not_le_of_gt hamgm)

private lemma univ_prefix_ub {e5 e11 e107 : ℕ} (hor : e5 = 2 ∨ e11 = 1) :
    13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 * 238500 <
      474331 * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107) := by
  have h107 : sigmaPE 107 e107 * 106 < 107 * 107 ^ e107 := sigmaPE_mul_sub_lt (by norm_num) e107
  rcases hor with rfl | rfl
  · have hs5 : sigmaPE 5 2 = 31 := by decide
    have h11 : sigmaPE 11 e11 * 10 < 11 * 11 ^ e11 := sigmaPE_mul_sub_lt (by norm_num) e11
    have hmul : (sigmaPE 11 e11 * 10) * (sigmaPE 107 e107 * 106) <
        (11 * 11 ^ e11) * (107 * 107 ^ e107) :=
      Nat.mul_lt_mul_of_lt_of_le h11 (le_of_lt h107) (by positivity)
    have hsc := Nat.mul_lt_mul_of_pos_left hmul (by norm_num : 0 < 13 * 31 * 9 * 25)
    rw [hs5]
    have hL : (13 * 31 * sigmaPE 11 e11 * sigmaPE 107 e107 * 238500) =
        (13 * 31 * 9 * 25) * ((sigmaPE 11 e11 * 10) * (sigmaPE 107 e107 * 106)) := by ring
    have hR : 474331 * (9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107) =
        (13 * 31 * 9 * 25) * ((11 * 11 ^ e11) * (107 * 107 ^ e107)) := by ring
    rw [hL, hR]; exact hsc
  · have hs11 : sigmaPE 11 1 = 12 := by decide
    have h5 : sigmaPE 5 e5 * 4 < 5 * 5 ^ e5 := sigmaPE_mul_sub_lt (by norm_num) e5
    have hmul : (sigmaPE 5 e5 * 4) * (sigmaPE 107 e107 * 106) <
        (5 * 5 ^ e5) * (107 * 107 ^ e107) :=
      Nat.mul_lt_mul_of_lt_of_le h5 (le_of_lt h107) (by positivity)
    rw [hs11]
    have hscaled : (13 * sigmaPE 5 e5 * 12 * sigmaPE 107 e107 * 238500) * (4 * 106) <
        (474331 * (9 * 5 ^ e5 * 11 ^ 1 * 107 ^ e107)) * (4 * 106) := by
      have h1 : (13 * sigmaPE 5 e5 * 12 * sigmaPE 107 e107 * 238500) * (4 * 106) =
          (13 * 12 * 238500) * ((sigmaPE 5 e5 * 4) * (sigmaPE 107 e107 * 106)) := by ring
      have h2 := Nat.mul_lt_mul_of_pos_left hmul (by norm_num : 0 < 13 * 12 * 238500)
      have h3 : (13 * 12 * 238500) * ((5 * 5 ^ e5) * (107 * 107 ^ e107)) ≤
          (474331 * (9 * 5 ^ e5 * 11 ^ 1 * 107 ^ e107)) * (4 * 106) := by
        have hL' : (13 * 12 * 238500) * ((5 * 5 ^ e5) * (107 * 107 ^ e107)) =
            19905210000 * (5 ^ e5 * 107 ^ e107) := by ring
        have hR' : (474331 * (9 * 5 ^ e5 * 11 ^ 1 * 107 ^ e107)) * (4 * 106) =
            19910518056 * (5 ^ e5 * 107 ^ e107) := by ring
        rw [hL', hR']
        exact Nat.mul_le_mul_right _ (by norm_num)
      rw [h1]; exact lt_of_lt_of_le h2 h3
    exact Nat.lt_of_mul_lt_mul_right hscaled

private lemma univ_p_le_533 {e5 e11 e107 p a q b r c : ℕ}
    (hor : e5 = 2 ∨ e11 = 1) (hp_odd : Odd p)
    (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hab : 2 * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c) <
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c) : p ≤ 533 := by
  set M := 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107
  set S := 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107
  have hM_pos : 0 < M := by positivity
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hpm1 : 0 < p - 1 := by omega
  have hpref : S * 238500 < 474331 * M := univ_prefix_ub hor
  have hp1 : sigmaPE p a * (p - 1) < p * p ^ a := sigmaPE_mul_sub_lt (by omega) a
  have hq1 : sigmaPE q b * (p + 1) < (p + 2) * q ^ b :=
    sigmaPE_lt_frac (x := p + 2) (by omega) hqlt (by omega) b
  have hr1 : sigmaPE r c * (p + 3) < (p + 4) * r ^ c :=
    sigmaPE_lt_frac (x := p + 4) (by omega) (by omega) (by omega) c
  have hprod :
      2 * 238500 * (p - 1) * (p + 1) * (p + 3) * (M * p ^ a * q ^ b * r ^ c) <
      474331 * p * (p + 2) * (p + 4) * (M * p ^ a * q ^ b * r ^ c) := by
    have hL : 2 * 238500 * (p - 1) * (p + 1) * (p + 3) * (M * p ^ a * q ^ b * r ^ c) =
        (2 * (M * p ^ a * q ^ b * r ^ c)) * (238500 * ((p - 1) * (p + 1) * (p + 3))) := by ring
    have h1 : (2 * (M * p ^ a * q ^ b * r ^ c)) * (238500 * ((p - 1) * (p + 1) * (p + 3))) <
        (S * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (238500 * ((p - 1) * (p + 1) * (p + 3))) :=
      Nat.mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : (S * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (238500 * ((p - 1) * (p + 1) * (p + 3))) =
        (S * 238500) * (sigmaPE p a * (p - 1)) * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) := by ring
    have h3 : (S * 238500) * (sigmaPE p a * (p - 1)) * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) <
        (474331 * M) * (p * p ^ a) * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hpref (le_of_lt hp1) (by positivity))
        (le_of_lt hq1) (by positivity)) (le_of_lt hr1) (by positivity)
    have hR : (474331 * M) * (p * p ^ a) * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) =
        474331 * p * (p + 2) * (p + 4) * (M * p ^ a * q ^ b * r ^ c) := by ring
    linarith
  have hineq : 2 * 238500 * (p - 1) * (p + 1) * (p + 3) < 474331 * p * (p + 2) * (p + 4) :=
    Nat.lt_of_mul_lt_mul_right hprod
  by_contra h
  have hge : 535 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  have hid : 2 * 238500 * (535 + k - 1) * (535 + k + 1) * (535 + k + 3) =
      474331 * (535 + k) * (535 + k + 2) * (535 + k + 4) +
      (1413840345 + 773496907 * k + 2868759 * k ^ 2 + 2669 * k ^ 3) := by
    have : 535 + k - 1 = 534 + k := by omega
    rw [this]; ring
  have hle : 474331 * (535 + k) * (535 + k + 2) * (535 + k + 4) ≤
      2 * 238500 * (535 + k - 1) * (535 + k + 1) * (535 + k + 3) := by
    rw [hid]; exact Nat.le_add_right _ _
  exact absurd hle (not_le_of_gt hineq)

private lemma q_le_417_at_211 {p a q b r c : ℕ} (hq_odd : Odd q)
    (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hab : 2 * (9 * 5 ^ 2 * 11 ^ 1 * 107 ^ 1 * p ^ a * q ^ b * r ^ c) <
      13 * sigmaPE 5 2 * sigmaPE 11 1 * sigmaPE 107 1 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c) : q ≤ 417 := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hqm1 : 0 < q - 1 := by omega
  have hM : 9 * 5 ^ 2 * 11 ^ 1 * 107 ^ 1 = 264825 := by norm_num
  have hS : 13 * sigmaPE 5 2 * sigmaPE 11 1 * sigmaPE 107 1 = 522288 := by decide
  rw [hM, hS] at hab
  have hp1 : sigmaPE p a * 108 < 109 * p ^ a := sigmaPE_lt_frac (x := 109) (by omega) hp109 (by norm_num) a
  have hq1 : sigmaPE q b * (q - 1) < q * q ^ b := sigmaPE_mul_sub_lt (by omega) b
  have hr1 : sigmaPE r c * (q + 1) < (q + 2) * r ^ c :=
    sigmaPE_lt_frac (x := q + 2) (by omega) hrlt (by omega) c
  have hprod :
      2 * 264825 * 108 * (q - 1) * (q + 1) * (p ^ a * q ^ b * r ^ c) <
      522288 * 109 * q * (q + 2) * (p ^ a * q ^ b * r ^ c) := by
    have hL : 2 * 264825 * 108 * (q - 1) * (q + 1) * (p ^ a * q ^ b * r ^ c) =
        (2 * (264825 * p ^ a * q ^ b * r ^ c)) * (108 * (q - 1) * (q + 1)) := by ring
    have h1 : (2 * (264825 * p ^ a * q ^ b * r ^ c)) * (108 * (q - 1) * (q + 1)) <
        (522288 * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (108 * (q - 1) * (q + 1)) :=
      Nat.mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : (522288 * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (108 * (q - 1) * (q + 1)) =
        522288 * (sigmaPE p a * 108) * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) := by ring
    have h3 : 522288 * (sigmaPE p a * 108) * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) <
        522288 * (109 * p ^ a) * (q * q ^ b) * ((q + 2) * r ^ c) :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hp1 (by norm_num)) (le_of_lt hq1) (by positivity))
        (le_of_lt hr1) (by positivity)
    have hR : 522288 * (109 * p ^ a) * (q * q ^ b) * ((q + 2) * r ^ c) =
        522288 * 109 * q * (q + 2) * (p ^ a * q ^ b * r ^ c) := by ring
    linarith
  have hineq : 2 * 264825 * 108 * (q - 1) * (q + 1) < 522288 * 109 * q * (q + 2) :=
    Nat.lt_of_mul_lt_mul_right hprod
  by_contra h
  have hge : 419 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  have hid : 2 * 264825 * 108 * (419 + k - 1) * (419 + k + 1) =
      522288 * 109 * (419 + k) * (419 + k + 2) +
      (130412592 + 114754320 * k + 272808 * k ^ 2) := by
    have : 419 + k - 1 = 418 + k := by omega
    rw [this]; ring
  have hle : 522288 * 109 * (419 + k) * (419 + k + 2) ≤
      2 * 264825 * 108 * (419 + k - 1) * (419 + k + 1) := by
    rw [hid]; exact Nat.le_add_right _ _
  exact absurd hle (not_le_of_gt hineq)

private lemma prime_ge_113 {q : ℕ} (hq : q.Prime) (h111 : 111 ≤ q) : 113 ≤ q := by
  by_contra h
  have hcases : q = 111 ∨ q = 112 := by omega
  rcases hcases with rfl | rfl <;> exact absurd hq (by norm_num)

private lemma prime_ge_127 {r : ℕ} (hr : r.Prime) (h115 : 115 ≤ r) : 127 ≤ r := by
  by_contra h
  have hle : r ≤ 126 := by omega
  interval_cases r <;> exact absurd hr (by norm_num)

/- ### 4. Forcing `σ(n) = 2 * n + 2 ∨ σ(n) = 2 * n + 22` -/

private lemma excess_lt_23_of_cov {m Um r c : ℕ}
    (hr : r.Prime) (hr127 : 127 ≤ r) (hc : 1 ≤ c) (hndr : ¬ r ∣ m)
    (hm_big : 3261849525 ≤ m) (h2475_m : (2475 : ℕ) ∣ m)
    (hUm_eq : 2475 * Um = 2338 * m) (hcovm : GoodCov23 m.divisors Um)
    (hm_def : ∑ d ∈ m.divisors, d < 2 * m)
    (hdef2_fn : c = 1 → ¬ 24 * r + 22 ≤ Um → ∑ d ∈ m.divisors, d + 2 ≤ 2 * m)
    (hlt : m * r ^ c < 10 ^ 21) (hw : (m * r ^ c).Weird) :
    (∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c) < 23 := by
  have hr_pos : 0 < r := by omega
  have hm_pos : 0 < m := by omega
  have hrc_ge : 127 ≤ r ^ c := le_trans hr127 (by calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
  have hn_pos : 0 < m * r ^ c := Nat.mul_pos hm_pos (by omega)
  have hAb : 2 * (m * r ^ c) < ∑ d ∈ (m * r ^ c).divisors, d := abundant_lt_sigma hw.1
  have hsig_split : ∑ d ∈ (m * r ^ c).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE r c :=
    sig_mul_pow hr hndr c
  have hr_bound : sigmaPE r c * (r - 1) < r * r ^ c := sigmaPE_mul_sub_lt (by omega) c
  have hsig_ub : (∑ d ∈ (m * r ^ c).divisors, d) * (r - 1) < 2 * (m * r ^ c) * r := by
    rw [hsig_split]
    calc (∑ d ∈ m.divisors, d) * sigmaPE r c * (r - 1)
        = (∑ d ∈ m.divisors, d) * (sigmaPE r c * (r - 1)) := by ring
      _ ≤ (2 * m) * (sigmaPE r c * (r - 1)) := Nat.mul_le_mul_right _ (le_of_lt hm_def)
      _ < (2 * m) * (r * r ^ c) := Nat.mul_lt_mul_of_pos_left hr_bound (by omega)
      _ = 2 * (m * r ^ c) * r := by ring
  set n := m * r ^ c
  set E := (∑ d ∈ n.divisors, d) - 2 * n
  have hE_bound : E * (r - 1) < 2 * n := by
    have h1 : (2 * n + E) * (r - 1) < 2 * n * r := by
      have : 2 * n + E = ∑ d ∈ n.divisors, d := Nat.add_sub_of_le (le_of_lt hAb)
      rw [this]; exact hsig_ub
    have hr_eq : (r - 1) + 1 = r := by omega
    have h2 : (2 * n + E) * (r - 1) + 2 * n = 2 * n * r + E * (r - 1) := by
      calc (2 * n + E) * (r - 1) + 2 * n
          = 2 * n * ((r - 1) + 1) + E * (r - 1) := by ring
        _ = 2 * n * r + E * (r - 1) := by rw [hr_eq]
    linarith only [h1, h2]
  have hE_126 : E * 126 < 2 * n := lt_of_le_of_lt (Nat.mul_le_mul_left E (by omega)) hE_bound
  have hE_lt_n : E < n := by linarith only [hE_126]
  have hnot_hasSum : ¬ HasSum n.divisors E := by
    intro ⟨T, hTdiv, hTsum⟩
    have hTprop : T ⊆ n.properDivisors := by
      intro x hx
      have hxd := hTdiv hx
      have hne : x ≠ n := by
        intro hxn; subst hxn
        have hle : n ≤ ∑ d ∈ T, d :=
          Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hx
        rw [hTsum] at hle
        exact not_le_of_gt hE_lt_n hle
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mem_divisors hxd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors hxd)) hne⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hTprop hTsum)
  have h2475_sub_m : (2475 : ℕ).divisors ⊆ m.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) h2475_m, hm_pos.ne'⟩
  have hm_sub_n : m.divisors ⊆ n.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, hn_pos.ne'⟩
  by_contra hE23
  have hE_ge23 : 23 ≤ E := by clear * - hE23; omega
  by_cases hstep_r : 24 * r + 22 ≤ Um
  · have hcovn : GoodCov23 n.divisors (Um * r ^ c) :=
      goodCov23_mul_prime_pow hm_pos hr hndr hcovm hstep_r c
    have hUn : 2475 * (Um * r ^ c) = 2338 * n := by
      have : 2475 * (Um * r ^ c) = (2475 * Um) * r ^ c := by ring
      rw [this, hUm_eq]; dsimp only [n]; ring
    have hE_le : E ≤ Um * r ^ c := by linarith only [hE_126, hUn]
    exact hnot_hasSum (hcovn E hE_ge23 hE_le)
  · have hc1 : c = 1 := by
      by_contra hcne
      have hc2 : 2 ≤ c := by clear * - hc hcne; omega
      have hr2_le : r ^ 2 ≤ r ^ c := Nat.pow_le_pow_right (by clear * - hr127; omega) hc2
      have hlt_r2 : 3261849525 * r ^ 2 < 10 ^ 21 :=
        lt_of_le_of_lt (Nat.mul_le_mul hm_big hr2_le) hlt
      have hr_lt : r < 554000 := by
        by_contra hrge
        have h1 : 554000 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by clear * - hrge; omega) 2
        have h2 : 10 ^ 21 ≤ 3261849525 * 554000 ^ 2 := by norm_num
        nlinarith only [hlt_r2, h1, h2]
      linarith only [hstep_r, hUm_eq, hm_big, hr_lt]
    have hdef2 : ∑ d ∈ m.divisors, d + 2 ≤ 2 * m := hdef2_fn hc1 hstep_r
    subst hc1
    by_cases hE_le_Um : E ≤ Um
    · rcases hcovm E hE_ge23 hE_le_Um with ⟨S, hSsub, hSsum⟩
      exact hnot_hasSum ⟨S, Finset.Subset.trans hSsub hm_sub_n, hSsum⟩
    · have hE_ub2 : E + 2 * r < 2 * m := by
        have h1 : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * (r + 1) := by
          rw [hsig_split, sigmaPE_one]
        have h2 : n = m * r := by dsimp only [n]; ring
        have h3 : 2 * n + E = ∑ d ∈ n.divisors, d := Nat.add_sub_of_le (le_of_lt hAb)
        nlinarith only [h1, h2, h3, hdef2, hm_def, hr_pos]
      have hr_le_Um : r + 22 ≤ Um := by linarith only [hE_ub2, hE_le_Um, hUm_eq, hm_big]
      set k := (E - 23) / r
      have hk_le51 : k ≤ 51 := by
        have hE_lt : E < 52 * r + 23 := by linarith only [hE_ub2, hUm_eq, hstep_r, hr127]
        have hsub : E - 23 < 52 * r := by clear * - hE_lt hr_pos; omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hr_pos).mpr (by linarith only [hsub]))
      have hmr_sub : m.divisors.image (r * ·) ⊆ n.divisors := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        refine Nat.mem_divisors.mpr ⟨?_, hn_pos.ne'⟩
        rw [show n = r * m by dsimp only [n]; ring]
        exact mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hd)
      have hdisj_mr : Disjoint m.divisors (m.divisors.image (r * ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
        exact hndr (dvd_trans (dvd_mul_right r d) (Nat.dvd_of_mem_divisors hx1))
      have close_k : ∀ k', k' ≤ 2338 → k' ≠ 2 → k' ≠ 7 → k' ≠ 22 →
          k' * r + 23 ≤ E → E ≤ k' * r + Um → False := by
        intro k' hk'U h2 h7 h22 hlo' hhi'
        rcases base2475_hasSum hk'U h2 h7 h22 with ⟨Sk, hSksub, hSksum⟩
        have hkSum : HasSum (m.divisors.image (r * ·)) (r * k') :=
          hasSum_image_mul hr_pos ⟨Sk, Finset.Subset.trans hSksub h2475_sub_m, hSksum⟩
        have htSum : HasSum m.divisors (E - k' * r) :=
          hcovm (E - k' * r) (by clear * - hlo'; omega) (by clear * - hhi'; omega)
        have hcomb := hasSum_disjoint_union hdisj_mr htSum hkSum
        have hde : (E - k' * r) + r * k' = E := by
          have : r * k' = k' * r := mul_comm r k'; clear * - hlo' this; omega
        rw [hde] at hcomb
        rcases hcomb with ⟨S, hSsub, hSsum⟩
        exact hnot_hasSum ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hm_sub_n hmr_sub), hSsum⟩
      have hmod_eq : k * r + (E - 23) % r = E - 23 := by
        have := Nat.div_add_mod (E - 23) r
        rw [mul_comm] at this
        exact this
      have hmod_lt : (E - 23) % r < r := Nat.mod_lt _ hr_pos
      by_cases hkbad : k = 2 ∨ k = 7 ∨ k = 22
      · rcases hkbad with hk2 | hk7 | hk22
        · rw [hk2] at hmod_eq
          have hE_le : E ≤ 3 * r + 22 := by clear * - hmod_eq hmod_lt hE_ge23; omega
          have hE_lo : 1 * r + 23 ≤ E := by clear * - hmod_eq hE_ge23; omega
          have hE_Um : E ≤ 1 * r + Um := by linarith only [hE_le, hE_ub2, hUm_eq, hm_big]
          exact close_k 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_lo hE_Um
        · rw [hk7] at hmod_eq
          have hE_le : E ≤ 8 * r + 22 := by clear * - hmod_eq hmod_lt hE_ge23; omega
          have hE_lo : 6 * r + 23 ≤ E := by clear * - hmod_eq hE_ge23; omega
          have h9r : 9 * r < 2 * m := by clear * - hmod_eq hE_ge23 hE_ub2; omega
          have hE_Um : E ≤ 6 * r + Um := by linarith only [hE_le, h9r, hUm_eq, hm_big]
          exact close_k 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_lo hE_Um
        · rw [hk22] at hmod_eq
          have hE_le : E ≤ 23 * r + 22 := by clear * - hmod_eq hmod_lt hE_ge23; omega
          have hE_lo : 21 * r + 23 ≤ E := by clear * - hmod_eq hE_ge23; omega
          have h24r : 24 * r < 2 * m := by clear * - hmod_eq hE_ge23 hE_ub2; omega
          have hE_Um : E ≤ 21 * r + Um := by linarith only [hE_le, h24r, hUm_eq, hm_big]
          exact close_k 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_lo hE_Um
      · have hk_ne2 : k ≠ 2 := fun h => hkbad (Or.inl h)
        have hk_ne7 : k ≠ 7 := fun h => hkbad (Or.inr (Or.inl h))
        have hk_ne22 : k ≠ 22 := fun h => hkbad (Or.inr (Or.inr h))
        have hE_lo : k * r + 23 ≤ E := by clear * - hmod_eq hE_ge23; omega
        have hE_Um : E ≤ k * r + Um := by clear * - hmod_eq hmod_lt hr_le_Um hE_ge23; omega
        exact close_k k (by clear * - hk_le51; omega) hk_ne2 hk_ne7 hk_ne22 hE_lo hE_Um

private lemma kill_excess_7 {k5 k11 k107 p a q b r c : ℕ}
    (hor : k5 + 2 = 2 ∨ k11 + 1 = 1)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hr_odd : Odd r)
    (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hm_def : ∑ d ∈ (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b).divisors, d <
      2 * (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b))
    (hsig7 : ∑ d ∈ (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b * r ^ c).divisors, d =
      2 * (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b * r ^ c) + 7) : False := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hsig_odd : Odd (∑ d ∈ (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b * r ^ c).divisors, d) :=
    ⟨9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b * r ^ c + 3, by rw [hsig7]; ring⟩
  have hsig_form := sig_n_formula (e5 := k5 + 2) (e11 := k11 + 1) (e107 := k107 + 1)
    (a := a) (b := b) (c := c) hp hq hr hp109 hqlt hrlt
  have h2ndvd : ¬ 2 ∣ 13 * sigmaPE 5 (k5 + 2) * sigmaPE 11 (k11 + 1) * sigmaPE 107 (k107 + 1) *
      sigmaPE p a * sigmaPE q b * sigmaPE r c := by
    rw [← hsig_form]; rcases hsig_odd with ⟨t, ht⟩; intro ⟨u, hu⟩; clear * - ht hu; omega
  have heven_all : ∀ x e, Odd x → (¬ 2 ∣ sigmaPE x e) → 2 ∣ e := by
    intro x e hx hnd
    by_contra hodd
    have : Odd e := ⟨e / 2, by omega⟩
    rcases this with ⟨j, rfl⟩
    exact hnd (two_dvd_sigmaPE_of_odd hx j)
  have he11_ev : 2 ∣ k11 + 1 := heven_all 11 (k11 + 1) (by decide) fun hd =>
    h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _)
  have he107_ev : 2 ∣ k107 + 1 := heven_all 107 (k107 + 1) (by decide) fun hd =>
    h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _)
  have ha_ev : 2 ∣ a := heven_all p a hp_odd fun hd =>
    h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
  have hb_ev : 2 ∣ b := heven_all q b hq_odd fun hd =>
    h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  have hc_ev : 2 ∣ c := heven_all r c hr_odd fun hd =>
    h2ndvd (dvd_mul_of_dvd_right hd _)
  have hk11_ge : 2 ≤ k11 + 1 := by rcases he11_ev with ⟨j, hj⟩; clear * - hj; omega
  have hk107_ge : 2 ≤ k107 + 1 := by rcases he107_ev with ⟨j, hj⟩; clear * - hj; omega
  have ha2 : 2 ≤ a := by rcases ha_ev with ⟨j, hj⟩; clear * - ha hj; omega
  have hb2 : 2 ≤ b := by rcases hb_ev with ⟨j, hj⟩; clear * - hb hj; omega
  have hc2 : 2 ≤ c := by rcases hc_ev with ⟨j, hj⟩; clear * - hc hj; omega
  have hk5_0 : k5 = 0 := by clear * - hor hk11_ge; omega
  subst hk5_0
  set M222 : ℕ := 311699025
  set S222 : ℕ := 619443643
  have hM222 : 9 * 5 ^ 2 * 11 ^ 2 * 107 ^ 2 = M222 := by norm_num
  have hS222 : 13 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 107 2 = S222 := by decide
  have hmono := prefix_ratio_mono (e5 := 2) (e11 := k11 + 1) (e107 := k107 + 1)
    (f5 := 2) (f11 := 2) (f107 := 2) (le_refl 2) hk11_ge hk107_ge
  rw [hM222, hS222] at hmono
  rw [sig_m_formula hp hq hp109 hqlt] at hm_def
  have hdef222 : S222 * sigmaPE p a * sigmaPE q b < 2 * (M222 * p ^ a * q ^ b) := by
    set Mcur := 9 * 5 ^ (0 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1)
    set Scur := 13 * sigmaPE 5 (0 + 2) * sigmaPE 11 (k11 + 1) * sigmaPE 107 (k107 + 1)
    have hMcur_pos : 0 < Mcur := by positivity
    have h1 : S222 * sigmaPE p a * sigmaPE q b * Mcur ≤ Scur * sigmaPE p a * sigmaPE q b * M222 := by
      have := Nat.mul_le_mul_right (sigmaPE p a * sigmaPE q b) hmono
      have hL : S222 * Mcur * (sigmaPE p a * sigmaPE q b) = S222 * sigmaPE p a * sigmaPE q b * Mcur := by ring
      have hR : Scur * M222 * (sigmaPE p a * sigmaPE q b) = Scur * sigmaPE p a * sigmaPE q b * M222 := by ring
      rw [← hL, ← hR]; exact this
    have h2 : Scur * sigmaPE p a * sigmaPE q b * M222 < 2 * (M222 * p ^ a * q ^ b) * Mcur := by
      have := Nat.mul_lt_mul_of_pos_right hm_def (by norm_num : 0 < M222)
      have hR : 2 * (9 * 5 ^ (0 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b) * M222 =
          2 * (M222 * p ^ a * q ^ b) * Mcur := by dsimp only [Mcur]; ring
      rw [← hR]; exact this
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  have hpq := amgm_pq_bound hp_pos hq_pos ha hb (by norm_num) hdef222
  set D222 := 2 * M222 - S222
  have hD222_pos : 0 < D222 := by norm_num
  have hr2 : 4 * S222 ^ 2 < D222 ^ 2 * (r * r) :=
    lt_of_lt_of_le hpq (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by clear * - hqlt hrlt; omega) (by clear * - hrlt; omega)))
  have hcube : (4 * S222 ^ 2) ^ 3 < D222 ^ 6 * (p ^ 2 * q ^ 2 * r ^ 2) := by
    have h2' : (4 * S222 ^ 2) ^ 2 < (D222 ^ 2 * (p * q)) ^ 2 := Nat.pow_lt_pow_left hpq (by norm_num)
    have h3' : (4 * S222 ^ 2) ^ 2 * (4 * S222 ^ 2) < (D222 ^ 2 * (p * q)) ^ 2 * (D222 ^ 2 * (r * r)) :=
      Nat.mul_lt_mul_of_lt_of_le h2' (le_of_lt hr2) (lt_of_le_of_lt (Nat.zero_le _) hr2)
    have hL : (4 * S222 ^ 2) ^ 2 * (4 * S222 ^ 2) = (4 * S222 ^ 2) ^ 3 := by ring
    have hR : (D222 ^ 2 * (p * q)) ^ 2 * (D222 ^ 2 * (r * r)) = D222 ^ 6 * (p ^ 2 * q ^ 2 * r ^ 2) := by ring
    rw [← hL, ← hR]; exact h3'
  have hM_ge222 : M222 ≤ 9 * 5 ^ (0 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) := by
    rw [← hM222]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 5 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk11_ge))
      (Nat.pow_le_pow_right (by norm_num) hk107_ge)
  have hn_ge222 : M222 * (p ^ 2 * q ^ 2 * r ^ 2) ≤
      9 * 5 ^ (0 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b * r ^ c := by
    have h1 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by clear * - hp109; omega) ha2
    have h2 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right (by clear * - hp109 hqlt; omega) hb2
    have h3 : r ^ 2 ≤ r ^ c := Nat.pow_le_pow_right (by clear * - hp109 hqlt hrlt; omega) hc2
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge222 h1) h2) h3
    have hL : M222 * (p ^ 2 * q ^ 2 * r ^ 2) = M222 * p ^ 2 * q ^ 2 * r ^ 2 := by ring
    rw [hL]; exact h4
  have hmul1 : M222 * (4 * S222 ^ 2) ^ 3 < D222 ^ 6 * (M222 * (p ^ 2 * q ^ 2 * r ^ 2)) := by
    have := Nat.mul_lt_mul_of_pos_left hcube (by norm_num : 0 < M222)
    have hR : M222 * (D222 ^ 6 * (p ^ 2 * q ^ 2 * r ^ 2)) = D222 ^ 6 * (M222 * (p ^ 2 * q ^ 2 * r ^ 2)) := by ring
    rw [← hR]; exact this
  have hmul2 : D222 ^ 6 * (M222 * (p ^ 2 * q ^ 2 * r ^ 2)) < D222 ^ 6 * 10 ^ 21 :=
    Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hn_ge222 hlt) (by positivity)
  have hbig : D222 ^ 6 * 10 ^ 21 ≤ M222 * (4 * S222 ^ 2) ^ 3 := by norm_num [D222, M222, S222]
  exact absurd hbig (not_le_of_gt (lt_trans hmul1 hmul2))

private lemma force_excess_2_or_22 {e5 e11 e107 p a q b r c : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he107 : 1 ≤ e107)
    (hor : e5 = 2 ∨ e11 = 1)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hr_odd : Odd r)
    (hp109 : 109 ≤ p) (hp533 : p ≤ 533) (hqlt : p + 2 ≤ q) (hq113 : 113 ≤ q)
    (hrlt : q + 2 ≤ r) (hr127 : 127 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hw : (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c).Weird)
    (hdef : ∀ d ∈ (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient) :
    let n := 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c
    ∑ d ∈ n.divisors, d = 2 * n + 2 ∨ ∑ d ∈ n.divisors, d = 2 * n + 22 := by
  dsimp only
  obtain ⟨k5, rfl⟩ : ∃ k, e5 = k + 2 := ⟨e5 - 2, by omega⟩
  obtain ⟨k11, rfl⟩ : ∃ k, e11 = k + 1 := ⟨e11 - 1, by omega⟩
  obtain ⟨k107, rfl⟩ : ∃ k, e107 = k + 1 := ⟨e107 - 1, by omega⟩
  set m := 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a * q ^ b
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hm_pos : 0 < m := by positivity
  have hn_pos : 0 < m * r ^ c := by positivity
  have hAb : 2 * (m * r ^ c) < ∑ d ∈ (m * r ^ c).divisors, d := abundant_lt_sigma hw.1
  have hp5 : Nat.Prime 5 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp107 : Nat.Prime 107 := by norm_num
  have h5k_ge : 1 ≤ 5 ^ k5 := Nat.one_le_pow _ _ (by norm_num)
  have h11k_ge : 1 ≤ 11 ^ k11 := Nat.one_le_pow _ _ (by norm_num)
  have h107_ge : 107 ≤ 107 ^ (k107 + 1) := by
    calc 107 = 107 ^ 1 := by norm_num
      _ ≤ 107 ^ (k107 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpa_ge : 109 ≤ p ^ a := le_trans hp109 (by calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha)
  have hqb_ge : 113 ≤ q ^ b := le_trans hq113 (by calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb)
  have hrc_ge : 127 ≤ r ^ c := le_trans hr127 (by calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
  have hcov1 : GoodCov23 (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1)).divisors (2338 * 5 ^ k5 * 11 ^ k11) :=
    base9_pow5_pow11_goodCov k5 k11
  have h2475_m0 : (2475 : ℕ) ∣ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) := by
    rw [show (2475 : ℕ) = 9 * 5 ^ 2 * 11 ^ 1 by norm_num]
    exact mul_dvd_mul (mul_dvd_mul_left 9 (pow_dvd_pow 5 (by omega))) (pow_dvd_pow 11 (by omega))
  have hnd107 : ¬ 107 ∣ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) :=
    ndvd_mul2 hp107 (ndvd_mul2 hp107 (by norm_num) (ndvd_pow hp107 hp5 (by omega) _))
      (ndvd_pow hp107 hp11 (by omega) _)
  have hU1_ge : 2338 ≤ 2338 * 5 ^ k5 * 11 ^ k11 := by
    have : 1 ≤ 5 ^ k5 * 11 ^ k11 := Nat.mul_pos h5k_ge h11k_ge
    nlinarith
  have hcov2 : GoodCov23 (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1)).divisors
      (2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1)) :=
    goodCov23_mul_107_pow (by positivity) hnd107 h2475_m0 hcov1 hU1_ge k107
  have hU2_ge : 2338 * 107 ≤ 2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) :=
    Nat.mul_le_mul hU1_ge h107_ge
  have hndp : ¬ p ∣ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_9 hp (by omega))
      (ndvd_pow hp hp5 (by omega) _)) (ndvd_pow hp hp11 (by omega) _))
      (ndvd_pow hp hp107 (by omega) _)
  have hstep_p : 24 * p + 22 ≤ 2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) :=
    le_trans (by omega : 24 * p + 22 ≤ 24 * 533 + 22) (le_trans (by norm_num) hU2_ge)
  have hcov3 : GoodCov23 (9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a).divisors
      (2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) * p ^ a) :=
    goodCov23_mul_prime_pow (by positivity) hp hndp hcov2 hstep_p a
  have hndq : ¬ q ∣ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_9 hq (by omega))
      (ndvd_pow hq hp5 (by omega) _)) (ndvd_pow hq hp11 (by omega) _))
      (ndvd_pow hq hp107 (by omega) _)) (ndvd_pow hq hp (by omega) _)
  have hstep_q : 24 * q + 22 ≤ 2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) * p ^ a := by
    by_cases h000 : k5 = 0 ∧ k11 = 0 ∧ k107 = 0
    · rcases h000 with ⟨rfl, rfl, rfl⟩
      have hab_sig : 2 * (9 * 5 ^ 2 * 11 ^ 1 * 107 ^ 1 * p ^ a * q ^ b * r ^ c) <
          13 * sigmaPE 5 2 * sigmaPE 11 1 * sigmaPE 107 1 *
            sigmaPE p a * sigmaPE q b * sigmaPE r c := by
        rw [← sig_n_formula hp hq hr hp109 hqlt hrlt]; exact hAb
      have hq417 := q_le_417_at_211 hq_odd hp109 hqlt hrlt hab_sig
      have hU3_ge : 2338 * 107 * 109 ≤ 2338 * 5 ^ 0 * 11 ^ 0 * 107 ^ (0 + 1) * p ^ a := by
        simpa using Nat.mul_le_mul_left (2338 * 107) hpa_ge
      omega
    · have h5_ge : 5 ≤ 5 ^ k5 * 11 ^ k11 * 107 ^ k107 := by
        have h107k : 1 ≤ 107 ^ k107 := Nat.one_le_pow _ _ (by norm_num)
        by_cases hk5 : 1 ≤ k5
        · have : 5 ≤ 5 ^ k5 := by calc 5 = 5 ^ 1 := by norm_num
            _ ≤ 5 ^ k5 := Nat.pow_le_pow_right (by norm_num) hk5
          have : 1 ≤ 11 ^ k11 * 107 ^ k107 := Nat.mul_pos h11k_ge h107k
          nlinarith
        · by_cases hk11 : 1 ≤ k11
          · have : 11 ≤ 11 ^ k11 := by calc 11 = 11 ^ 1 := by norm_num
              _ ≤ 11 ^ k11 := Nat.pow_le_pow_right (by norm_num) hk11
            nlinarith
          · have hk107 : 1 ≤ k107 := by omega
            have : 107 ≤ 107 ^ k107 := by calc 107 = 107 ^ 1 := by norm_num
              _ ≤ 107 ^ k107 := Nat.pow_le_pow_right (by norm_num) hk107
            nlinarith
      have hM_big : 1324125 ≤ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) := by
        have heq : 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) =
            264825 * (5 ^ k5 * 11 ^ k11 * 107 ^ k107) := by
          rw [pow_add 5 k5 2, pow_succ 11 k11, pow_succ 107 k107]; ring
        rw [heq]; linarith only [h5_ge]
      have hq_lt : q < 2640000 := by
        by_contra hqbig
        have hq_ge' : 2640000 ≤ q ^ b := le_trans (by clear * - hqbig; omega : 2640000 ≤ q) (by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb)
        have hr_ge' : 2640000 ≤ r ^ c := le_trans (by clear * - hqbig hrlt; omega : 2640000 ≤ r) (by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
        have h1 := Nat.mul_le_mul hM_big hpa_ge
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul h1 hq_ge') hr_ge'
        have hbig : 10 ^ 21 ≤ 1324125 * 109 * 2640000 * 2640000 := by norm_num
        exact absurd (le_trans hbig h2) (not_le_of_gt hlt)
      have hU3_eq : 2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) * p ^ a =
          (2338 * 107) * (5 ^ k5 * 11 ^ k11 * 107 ^ k107) * p ^ a := by
        rw [pow_succ 107 k107]; ring
      have hU3_big : 2338 * 107 * 5 * 109 ≤ 2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) * p ^ a := by
        rw [hU3_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left (2338 * 107) h5_ge) hpa_ge
      clear * - hq_lt hU3_big; omega
  set Um := 2338 * 5 ^ k5 * 11 ^ k11 * 107 ^ (k107 + 1) * p ^ a * q ^ b
  have hcovm : GoodCov23 m.divisors Um :=
    goodCov23_mul_prime_pow (by positivity) hq hndq hcov3 hstep_q b
  have hUm_eq : 2475 * Um = 2338 * m := by
    dsimp only [Um, m]; rw [pow_add 5 k5 2, pow_succ 11 k11]; ring
  have hndr : ¬ r ∣ m :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_9 hr (by omega))
      (ndvd_pow hr hp5 (by omega) _)) (ndvd_pow hr hp11 (by omega) _))
      (ndvd_pow hr hp107 (by omega) _)) (ndvd_pow hr hp (by omega) _)) (ndvd_pow hr hq (by omega) _)
  have hm_lt : m < m * r ^ c := by
    have : 1 < r ^ c := by clear * - hrc_ge; omega
    nlinarith only [hm_pos, this]
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
  have h2475_m : (2475 : ℕ) ∣ m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2475_m0 _) _) _
  have hm_big : 3261849525 ≤ m := by
    have hM_ge : 264825 ≤ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) := by
      have heq : 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) =
          264825 * (5 ^ k5 * 11 ^ k11 * 107 ^ k107) := by
        rw [pow_add 5 k5 2, pow_succ 11 k11, pow_succ 107 k107]; ring
      have h1 : 1 ≤ 5 ^ k5 * 11 ^ k11 * 107 ^ k107 :=
        Nat.mul_pos (Nat.mul_pos h5k_ge h11k_ge) (Nat.one_le_pow _ _ (by norm_num))
      rw [heq]; nlinarith only [h1]
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hM_ge hpa_ge) hqb_ge
    exact le_trans (by norm_num) h1
  have hdef2_fn : c = 1 → ¬ 24 * r + 22 ≤ Um → ∑ d ∈ m.divisors, d + 2 ≤ 2 * m := by
    intro hc1 hstep_r
    by_contra h1
    have hsigm_odd : Odd (∑ d ∈ m.divisors, d) := ⟨m - 1, by clear * - hm_def h1 hm_pos; omega⟩
    rw [sig_m_formula hp hq hp109 hqlt] at hsigm_odd
    have h2ndvd : ¬ 2 ∣ 13 * sigmaPE 5 (k5 + 2) * sigmaPE 11 (k11 + 1) *
        sigmaPE 107 (k107 + 1) * sigmaPE p a * sigmaPE q b := by
      rcases hsigm_odd with ⟨t, ht⟩; intro ⟨u, hu⟩; clear * - ht hu; omega
    have heven_all : ∀ x e, Odd x → (¬ 2 ∣ sigmaPE x e) → 2 ∣ e := by
      intro x e hx hnd
      by_contra hodd
      have : Odd e := ⟨e / 2, by omega⟩
      rcases this with ⟨j, rfl⟩
      exact hnd (two_dvd_sigmaPE_of_odd hx j)
    have he11_ev : 2 ∣ k11 + 1 := heven_all 11 (k11 + 1) (by decide) fun hd =>
      h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hd _) _) _) _)
    have he107_ev : 2 ∣ k107 + 1 := heven_all 107 (k107 + 1) (by decide) fun hd =>
      h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
    have ha_ev : 2 ∣ a := heven_all p a hp_odd fun hd =>
      h2ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    have hb_ev : 2 ∣ b := heven_all q b hq_odd fun hd =>
      h2ndvd (dvd_mul_of_dvd_right hd _)
    have hk11_ge : 2 ≤ k11 + 1 := by rcases he11_ev with ⟨j, hj⟩; clear * - hj; omega
    have hk107_ge : 2 ≤ k107 + 1 := by rcases he107_ev with ⟨j, hj⟩; clear * - hj; omega
    have ha_ge2 : 2 ≤ a := by rcases ha_ev with ⟨j, hj⟩; clear * - ha hj; omega
    have hb_ge2 : 2 ≤ b := by rcases hb_ev with ⟨j, hj⟩; clear * - hb hj; omega
    have hm_huge : 47200000000000000 ≤ m := by
      have h1' : 9 * 5 ^ 2 * 11 ^ 2 * 107 ^ 2 ≤ 9 * 5 ^ (k5 + 2) * 11 ^ (k11 + 1) * 107 ^ (k107 + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) (by omega)))
          (Nat.pow_le_pow_right (by norm_num) hk11_ge)) (Nat.pow_le_pow_right (by norm_num) hk107_ge)
      have h2' : 109 ^ 2 ≤ p ^ a := le_trans (Nat.pow_le_pow_left hp109 2) (Nat.pow_le_pow_right (by clear * - hp109; omega) ha_ge2)
      have h3' : 113 ^ 2 ≤ q ^ b := le_trans (Nat.pow_le_pow_left hq113 2) (Nat.pow_le_pow_right (by clear * - hq113; omega) hb_ge2)
      have h4' := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
      exact le_trans (by norm_num) h4'
    have hr_tiny : r < 22000 := by
      by_contra hrge
      have hmr_ge : 47200000000000000 * 22000 ≤ m * r := Nat.mul_le_mul hm_huge (by clear * - hrge; omega)
      have hlt' : m * r < 10 ^ 21 := by rw [hc1, pow_one] at hlt; exact hlt
      have hbig : 10 ^ 21 ≤ 47200000000000000 * 22000 := by norm_num
      exact not_le_of_gt hlt' (le_trans hbig hmr_ge)
    linarith only [hstep_r, hUm_eq, hm_huge, hr_tiny]
  have hE_lt_23 := excess_lt_23_of_cov hr hr127 hc hndr hm_big h2475_m hUm_eq hcovm hm_def hdef2_fn hlt hw
  have h2475_sub_n : (2475 : ℕ).divisors ⊆ (m * r ^ c).divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_divisors hx) h2475_m) _, hn_pos.ne'⟩
  have hnot_hasSum : ¬ HasSum (m * r ^ c).divisors ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) := by
    intro ⟨T, hTdiv, hTsum⟩
    have hE_lt_n : (∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c) < m * r ^ c := by
      have : 23 ≤ m * r ^ c := le_trans (by norm_num) (Nat.mul_le_mul hm_big hrc_ge)
      clear * - hE_lt_23 this; omega
    have hTprop : T ⊆ (m * r ^ c).properDivisors := by
      intro x hx
      have hxd := hTdiv hx
      have hne : x ≠ m * r ^ c := by
        intro hxn; subst hxn
        have hle : m * r ^ c ≤ ∑ d ∈ T, d :=
          Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hx
        rw [hTsum] at hle
        exact not_le_of_gt hE_lt_n hle
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mem_divisors hxd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors hxd)) hne⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hTprop hTsum)
  have hE_bad : ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) = 2 ∨
      ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) = 7 ∨
      ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) = 22 := by
    by_contra h
    have h2 : ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) ≠ 2 := fun h' => h (Or.inl h')
    have h7 : ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) ≠ 7 := fun h' => h (Or.inr (Or.inl h'))
    have h22 : ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) ≠ 22 := fun h' => h (Or.inr (Or.inr h'))
    rcases base2475_hasSum (by clear * - hE_lt_23; omega) h2 h7 h22 with ⟨S, hSsub, hSsum⟩
    exact hnot_hasSum ⟨S, Finset.Subset.trans hSsub h2475_sub_n, hSsum⟩
  have hE_eq : ∑ d ∈ (m * r ^ c).divisors, d = 2 * (m * r ^ c) + ((∑ d ∈ (m * r ^ c).divisors, d) - 2 * (m * r ^ c)) :=
    (Nat.add_sub_of_le (le_of_lt hAb)).symm
  rcases hE_bad with h2 | h7 | h22
  · left; rw [hE_eq, h2]
  · exfalso
    have hsig7 : ∑ d ∈ (m * r ^ c).divisors, d = 2 * (m * r ^ c) + 7 := by rw [hE_eq, h7]
    exact kill_excess_7 hor hp hq hr hp_odd hq_odd hr_odd hp109 hqlt hrlt ha hb hc hlt hm_def hsig7
  · right; rw [hE_eq, h22]

/- ### 5. Linear-witness prime covers for `p ∈ [109, 533]` and pure odd-integer `q`-range sieve -/

private def goodF (e n : ℕ) : Bool :=
  let s := sigmaPE n e
  s % 3 != 0 && s % 5 != 0 && s % 107 != 0

private lemma goodF_of_eq {e n A B : ℕ}
    (h3 : 3 ∣ B) (h5 : 5 ∣ B) (h107 : 107 ∣ B)
    (heq : A = B + 2 ∨ A = B + 22) (hdvd : sigmaPE n e ∣ A) : goodF e n = true := by
  have hnd : ∀ d, d ∣ B → ¬ d ∣ 2 → ¬ d ∣ 22 → ¬ d ∣ sigmaPE n e := fun d hdB hnd2 hnd22 hd => by
    have hdA : d ∣ A := dvd_trans hd hdvd
    rcases heq with h2 | h22
    · rw [h2] at hdA; exact hnd2 ((Nat.dvd_add_right hdB).mp hdA)
    · rw [h22] at hdA; exact hnd22 ((Nat.dvd_add_right hdB).mp hdA)
  unfold goodF
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h; exact hnd 3 h3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact hnd 5 h5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact hnd 107 h107 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)

private def checkFiltPrimeCover (filt : ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | n, w :: ws, ps =>
    if w == 0 then
      match ps with
      | p :: ps' => p == n && checkFiltPrimeCover filt (n + 2) ws ps'
      | [] => false
    else if w == 1 then
      !(filt n) && checkFiltPrimeCover filt (n + 2) ws ps
    else
      decide (1 < w ∧ w < n ∧ n % w == 0) && checkFiltPrimeCover filt (n + 2) ws ps
  | _, [], _ :: _ => false

private lemma checkFiltPrimeCover_sound {filt : ℕ → Bool} {lo : ℕ} {ws ps : List ℕ}
    (hcov : checkFiltPrimeCover filt lo ws ps = true)
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hf : filt p = true) (hlo_odd : lo % 2 = 1)
    (hge : lo ≤ p) (hlt : p < lo + 2 * ws.length) : p ∈ ps := by
  induction ws generalizing lo ps with
  | nil => simp at hlt; omega
  | cons w ws ih =>
    simp only [List.length_cons] at hlt
    by_cases hp_eq : p = lo
    · rw [hp_eq] at hp hf
      unfold checkFiltPrimeCover at hcov
      split_ifs at hcov with hw0 hw1
      · cases ps with
        | nil => simp at hcov
        | cons q ps' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcov
          rw [hp_eq, ← hcov.1]; exact List.mem_cons_self
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcov
        rw [hf] at hcov; cases hcov.1
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
        rcases hcov.1 with ⟨hgt1, hlt_lo, hmod⟩
        have hdvd : w ∣ lo := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd w hdvd with h1 | hself <;> omega
    · have hge' : lo + 2 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
      have hlo_odd' : (lo + 2) % 2 = 1 := by omega
      have hlt' : p < (lo + 2) + 2 * ws.length := by omega
      unfold checkFiltPrimeCover at hcov
      split_ifs at hcov with hw0 hw1
      · cases ps with
        | nil => simp at hcov
        | cons q ps' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcov
          exact List.mem_cons_of_mem q (ih hcov.2 hlo_odd' hge' hlt')
      · simp only [Bool.and_eq_true] at hcov
        exact ih hcov.2 hlo_odd' hge' hlt'
      · simp only [Bool.and_eq_true] at hcov
        exact ih hcov.2 hlo_odd' hge' hlt'

private def gp1 : List ℕ :=
[
  127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373,
  397, 421, 433, 457, 463, 487, 523
]

private def wits1 : List ℕ :=
[
  1, 3, 1, 5, 3, 7, 11, 3, 5, 0, 3, 1, 7, 3, 1, 1, 3, 11, 5, 3, 1, 0, 3, 5, 0, 3, 7, 0,
  3, 1, 13, 3, 1, 5, 3, 1, 0, 3, 5, 11, 3, 1, 0, 3, 1, 1, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3,
  13, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 5, 13, 3, 1, 11, 3, 1, 7, 3, 1, 5, 3, 1, 0, 3, 5,
  0, 3, 1, 0, 3, 7, 17, 3, 1, 5, 3, 13, 7, 3, 5, 0, 3, 1, 0, 3, 1, 11, 3, 17, 5, 3, 7, 0,
  3, 5, 0, 3, 11, 7, 3, 1, 1, 3, 1, 5, 3, 1, 19, 3, 5, 0, 3, 7, 0, 3, 13, 1, 3, 1, 5, 3,
  1, 17, 3, 5, 0, 3, 1, 13, 3, 11, 1, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 1, 0, 3, 19, 1, 3, 1,
  5, 3, 1, 11, 3, 5, 0, 3, 1, 0, 3, 1, 7, 3, 11, 5, 3, 1, 13, 3, 5, 0, 3, 1, 17, 3, 7, 1,
  3, 1, 5, 3, 1, 7, 3, 5, 11, 3, 1, 0, 3, 17, 23, 3, 13
]

private def gp2 : List ℕ :=
[
  113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293,
  311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509,
  521
]

private def wits2 : List ℕ :=
[
  1, 3, 0, 5, 3, 7, 11, 3, 5, 1, 3, 0, 7, 3, 0, 1, 3, 11, 5, 3, 0, 1, 3, 5, 1, 3, 7, 1,
  3, 0, 13, 3, 0, 5, 3, 0, 1, 3, 5, 11, 3, 0, 1, 3, 0, 1, 3, 7, 5, 3, 11, 1, 3, 5, 7, 3,
  13, 1, 3, 0, 1, 3, 0, 5, 3, 0, 1, 3, 5, 13, 3, 0, 11, 3, 0, 7, 3, 0, 5, 3, 0, 1, 3, 5,
  1, 3, 0, 1, 3, 7, 17, 3, 0, 5, 3, 13, 7, 3, 5, 1, 3, 0, 1, 3, 0, 11, 3, 17, 5, 3, 7, 1,
  3, 5, 1, 3, 11, 7, 3, 0, 1, 3, 0, 5, 3, 0, 19, 3, 5, 1, 3, 7, 1, 3, 13, 1, 3, 0, 5, 3,
  0, 17, 3, 5, 1, 3, 0, 13, 3, 11, 1, 3, 7, 5, 3, 0, 1, 3, 5, 7, 3, 0, 1, 3, 19, 1, 3, 0,
  5, 3, 0, 11, 3, 5, 1, 3, 0, 1, 3, 0, 7, 3, 11, 5, 3, 0, 13, 3, 5, 1, 3, 0, 17, 3, 7, 1,
  3, 0, 5, 3, 0, 7, 3, 5, 11, 3, 0, 1, 3, 17, 23, 3, 13
]

private def gp3 : List ℕ :=
[
  151, 181, 211, 241, 271, 331, 421
]

private def wits3 : List ℕ :=
[
  1, 3, 1, 5, 3, 7, 11, 3, 5, 1, 3, 1, 7, 3, 1, 1, 3, 11, 5, 3, 1, 0, 3, 5, 1, 3, 7, 1,
  3, 1, 13, 3, 1, 5, 3, 1, 0, 3, 5, 11, 3, 1, 1, 3, 1, 1, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3,
  13, 1, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 5, 13, 3, 1, 11, 3, 1, 7, 3, 1, 5, 3, 1, 0, 3, 5,
  1, 3, 1, 1, 3, 7, 17, 3, 1, 5, 3, 13, 7, 3, 5, 1, 3, 1, 1, 3, 1, 11, 3, 17, 5, 3, 7, 0,
  3, 5, 1, 3, 11, 7, 3, 1, 1, 3, 1, 5, 3, 1, 19, 3, 5, 1, 3, 7, 1, 3, 13, 1, 3, 1, 5, 3,
  1, 17, 3, 5, 1, 3, 1, 13, 3, 11, 1, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 1, 1, 3, 19, 1, 3, 1,
  5, 3, 1, 11, 3, 5, 1, 3, 1, 1, 3, 1, 7, 3, 11, 5, 3, 1, 13, 3, 5, 1, 3, 1, 17, 3, 7, 1,
  3, 1, 5, 3, 1, 7, 3, 5, 11, 3, 1, 1, 3, 17, 23, 3, 13
]

private lemma gp1_cover : checkFiltPrimeCover (goodF 1) 109 wits1 gp1 = true := by decide +kernel
private lemma gp2_cover : checkFiltPrimeCover (goodF 2) 109 wits2 gp2 = true := by decide +kernel
private lemma gp3_cover : checkFiltPrimeCover (goodF 3) 109 wits3 gp3 = true := by decide +kernel
private lemma wits1_len : wits1.length = 213 := by decide +kernel
private lemma wits2_len : wits2.length = 213 := by decide +kernel
private lemma wits3_len : wits3.length = 213 := by decide +kernel

private lemma mem_gp1 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : goodF 1 p = true) (hlo : 109 ≤ p) (hhi : p ≤ 533) : p ∈ gp1 :=
  checkFiltPrimeCover_sound gp1_cover hp hp_odd hf rfl hlo (by rw [wits1_len]; omega)

private lemma mem_gp2 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : goodF 2 p = true) (hlo : 109 ≤ p) (hhi : p ≤ 533) : p ∈ gp2 :=
  checkFiltPrimeCover_sound gp2_cover hp hp_odd hf rfl hlo (by rw [wits2_len]; omega)

private lemma mem_gp3 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : goodF 3 p = true) (hlo : 109 ≤ p) (hhi : p ≤ 533) : p ∈ gp3 :=
  checkFiltPrimeCover_sound gp3_cover hp hp_odd hf rfl hlo (by rw [wits3_len]; omega)

private lemma close_c1_gen {sm mv r E : ℕ} (hsmE : E ≤ sm) (hdef : sm < mv)
    (heq : sm * (r + 1) = mv * r + E) (hndiv : (sm - E) % (mv - sm) ≠ 0) : False := by
  have h1 : (mv - sm) * r = sm - E := by
    zify [le_of_lt hdef, hsmE] at heq ⊢; linarith
  exact hndiv (Nat.mod_eq_zero_of_dvd ⟨r, h1.symm⟩)

private lemma close_c2_gen {sm mv r E : ℕ} (hE : 1 ≤ E) (hsmE : E < sm) (hdef : sm < mv)
    (heq : sm * (r * r + r + 1) = mv * (r * r) + E)
    (hneq : let D := mv - sm; let r1 := sm / D + 1;
            sm * (r1 * r1 + r1 + 1) ≠ mv * (r1 * r1) + E) : False := by
  dsimp only at hneq
  set D := mv - sm
  have hD_pos : 0 < D := by omega
  have hDeq : D * (r * r) + E = sm * (r + 1) := by
    dsimp only [D]; zify [le_of_lt hdef] at heq ⊢; linarith
  set r0 := sm / D
  have hr0_le : D * r0 ≤ sm := Nat.mul_div_le sm D
  have hr0_gt : sm < D * (r0 + 1) := Nat.lt_mul_div_succ sm hD_pos
  have hgt : r0 < r := by
    by_contra hle
    have h1 : D * r ≤ sm := le_trans (Nat.mul_le_mul_left D (by omega)) hr0_le
    have h2 : D * (r * r) ≤ sm * r := by have := Nat.mul_le_mul_right r h1; linarith
    nlinarith
  have hlt : r < r0 + 2 := by
    by_contra hge
    have hge' : r0 + 2 ≤ r := by omega
    have hDr : sm + 1 + D ≤ D * r := by
      have : D * (r0 + 2) ≤ D * r := Nat.mul_le_mul_left D hge'
      nlinarith
    have hdiff : D + 1 ≤ D * r - sm := by omega
    have hmul : (r0 + 2) * (D + 1) ≤ r * (D * r - sm) := Nat.mul_le_mul hge' hdiff
    have hbig : sm < (r0 + 2) * (D + 1) := by nlinarith
    have hsub : D * (r * r) = sm * r + r * (D * r - sm) := by
      zify [show sm ≤ D * r by omega]; ring
    nlinarith
  have hr_eq : r = r0 + 1 := by omega
  rw [hr_eq] at heq
  exact hneq heq

private lemma close_c3_gen {sm mv r E : ℕ} (hE : 1 ≤ E) (hsmE : E < sm) (hdef : sm < mv)
    (heq : sm * (r * r * r + r * r + r + 1) = mv * (r * r * r) + E)
    (hneq : let D := mv - sm; let r1 := sm / D + 1;
            sm * (r1 * r1 * r1 + r1 * r1 + r1 + 1) ≠ mv * (r1 * r1 * r1) + E) : False := by
  dsimp only at hneq
  set D := mv - sm
  have hD_pos : 0 < D := by omega
  have hDeq : D * (r * r * r) + E = sm * (r * r + r + 1) := by
    dsimp only [D]; zify [le_of_lt hdef] at heq ⊢; linarith
  set r0 := sm / D
  have hr0_le : D * r0 ≤ sm := Nat.mul_div_le sm D
  have hr0_gt : sm < D * (r0 + 1) := Nat.lt_mul_div_succ sm hD_pos
  have hgt : r0 < r := by
    by_contra hle
    have h1 : D * r ≤ sm := le_trans (Nat.mul_le_mul_left D (by omega)) hr0_le
    have h2 : D * (r * r * r) ≤ sm * (r * r) := by have := Nat.mul_le_mul_right (r * r) h1; linarith
    have h3 : sm * (r * r) + E < sm * (r * r + r + 1) := by nlinarith
    omega
  have hlt : r < r0 + 2 := by
    by_contra hge
    have hge' : r0 + 2 ≤ r := by omega
    have hDr : sm + 1 + D ≤ D * r := by
      have : D * (r0 + 2) ≤ D * r := Nat.mul_le_mul_left D hge'
      nlinarith
    have hdiff : D + 1 ≤ D * r - sm := by omega
    have hr1 : sm + 1 + D + r ≤ r * (D * r - sm) := by
      have h1 : r * (D + 1) ≤ r * (D * r - sm) := Nat.mul_le_mul_left r hdiff
      nlinarith
    have hr2 : sm * r + r * (1 + D + r) ≤ r * (r * (D * r - sm)) := by
      have h1 := Nat.mul_le_mul_left r hr1
      nlinarith
    have hbig : sm < r * (1 + D + r) := by nlinarith
    have hsub : D * (r * r * r) = sm * (r * r) + r * (r * (D * r - sm)) := by
      zify [show sm ≤ D * r by omega]; ring
    nlinarith
  have hr_eq : r = r0 + 1 := by omega
  rw [hr_eq] at heq
  exact hneq heq

private lemma dp_q_bounds {mvp sp q b r c : ℕ} (hq2 : 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hb : 1 ≤ b) (hsp_lt : sp < mvp)
    (hdef : sp * sigmaPE q b < mvp * q ^ b)
    (hab : mvp * q ^ b * r ^ c < sp * sigmaPE q b * sigmaPE r c) :
    sp / (mvp - sp) + 1 ≤ q ∧ q ≤ 2 * sp / (mvp - sp) + 1 := by
  set dp := mvp - sp
  have hdp_pos : 0 < dp := by omega
  have hsum : dp + sp = mvp := by omega
  -- Lower bound: sp < dp * q
  have hlo : sp / dp + 1 ≤ q := by
    have hqb := sigmaPE_ge_mul_add_one q b hb
    have hqb_eq : q ^ b = q ^ (b - 1) * q := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    have h1 : sp * (q + 1) * q ^ (b - 1) < mvp * q * q ^ (b - 1) := by
      have hL : sp * (q + 1) * q ^ (b - 1) = sp * (q ^ (b - 1) * (q + 1)) := by ring
      have hR : mvp * q * q ^ (b - 1) = mvp * q ^ b := by rw [hqb_eq]; ring
      rw [hL, hR]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left sp hqb) hdef
    have h2 : sp * (q + 1) < mvp * q := Nat.lt_of_mul_lt_mul_right h1
    have h3 : sp < dp * q := by rw [← hsum] at h2; nlinarith
    have h4 : sp / dp < q := (Nat.div_lt_iff_lt_mul hdp_pos).mpr (by linarith)
    omega
  -- Upper bound: dp * (q - 1) < 2 * sp
  have hhi : q ≤ 2 * sp / dp + 1 := by
    have hqm1 : 0 < q - 1 := by omega
    have hr_pos : 0 < r := by omega
    have hq1 : sigmaPE q b * (q - 1) < q * q ^ b := sigmaPE_mul_sub_lt hq2 b
    have hr1 : sigmaPE r c * (q + 1) < (q + 2) * r ^ c :=
      sigmaPE_lt_frac (x := q + 2) (by omega) hrlt (by omega) c
    have hmul : mvp * (q - 1) * (q + 1) * (q ^ b * r ^ c) < sp * q * (q + 2) * (q ^ b * r ^ c) := by
      have hL : mvp * (q - 1) * (q + 1) * (q ^ b * r ^ c) =
          (mvp * q ^ b * r ^ c) * ((q - 1) * (q + 1)) := by ring
      have h1 : (mvp * q ^ b * r ^ c) * ((q - 1) * (q + 1)) <
          (sp * sigmaPE q b * sigmaPE r c) * ((q - 1) * (q + 1)) :=
        Nat.mul_lt_mul_of_pos_right hab (by positivity)
      have h2 : (sp * sigmaPE q b * sigmaPE r c) * ((q - 1) * (q + 1)) =
          sp * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) := by ring
      have h3 : sp * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) <
          sp * (q * q ^ b) * ((q + 2) * r ^ c) := by
        have hsp_pos : 0 < sp := by
          by_contra h0; simp [show sp = 0 by omega] at hab
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq1 hsp_pos) (le_of_lt hr1) (by positivity)
      have hR : sp * (q * q ^ b) * ((q + 2) * r ^ c) = sp * q * (q + 2) * (q ^ b * r ^ c) := by ring
      linarith
    have hineq : mvp * (q - 1) * (q + 1) < sp * q * (q + 2) := Nat.lt_of_mul_lt_mul_right hmul
    have hstep : dp * (q - 1) * (q + 1) < 2 * sp * (q + 1) := by
      rw [← hsum] at hineq
      zify [show 1 ≤ q by omega] at hineq ⊢; nlinarith
    have hdp_lt : dp * (q - 1) < 2 * sp := Nat.lt_of_mul_lt_mul_right hstep
    have hdiv : q - 1 ≤ 2 * sp / dp := (Nat.le_div_iff_mul_le hdp_pos).mpr (by linarith)
    omega
  exact ⟨hlo, hhi⟩

private lemma sp_p_ub {mvp sp p q b r c : ℕ} (hp2 : 2 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hab : mvp * q ^ b * r ^ c < sp * sigmaPE q b * sigmaPE r c) :
    mvp * (p + 1) * (p + 3) < sp * (p + 2) * (p + 4) := by
  have hr_pos : 0 < r := by omega
  have hq1 : sigmaPE q b * (p + 1) < (p + 2) * q ^ b :=
    sigmaPE_lt_frac (x := p + 2) (by omega) hqlt (by omega) b
  have hr1 : sigmaPE r c * (p + 3) < (p + 4) * r ^ c :=
    sigmaPE_lt_frac (x := p + 4) (by omega) (by omega) (by omega) c
  have hmul : mvp * (p + 1) * (p + 3) * (q ^ b * r ^ c) < sp * (p + 2) * (p + 4) * (q ^ b * r ^ c) := by
    have hL : mvp * (p + 1) * (p + 3) * (q ^ b * r ^ c) =
        (mvp * q ^ b * r ^ c) * ((p + 1) * (p + 3)) := by ring
    have h1 : (mvp * q ^ b * r ^ c) * ((p + 1) * (p + 3)) <
        (sp * sigmaPE q b * sigmaPE r c) * ((p + 1) * (p + 3)) :=
      Nat.mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : (sp * sigmaPE q b * sigmaPE r c) * ((p + 1) * (p + 3)) =
        sp * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) := by ring
    have h3 : sp * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) <
        sp * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) := by
      have hsp_pos : 0 < sp := by
        by_contra h0; simp [show sp = 0 by omega] at hab
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq1 hsp_pos) (le_of_lt hr1) (by positivity)
    have hR : sp * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) = sp * (p + 2) * (p + 4) * (q ^ b * r ^ c) := by ring
    linarith
  exact Nat.lt_of_mul_lt_mul_right hmul

private def checkOneQ (b c sp mvp q : ℕ) : Bool :=
  if q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0 then true
  else if !(goodF b q) then true
  else
    let sm := sp * sigmaPE q b
    let mv := mvp * q ^ b
    if mv ≤ sm then true
    else
      let D := mv - sm
      if c == 1 then
        (sm - 2) % D != 0 && (sm - 22) % D != 0
      else if c == 2 then
        let r1 := sm / D + 1
        sm * (r1 * r1 + r1 + 1) != mv * (r1 * r1) + 2 &&
        sm * (r1 * r1 + r1 + 1) != mv * (r1 * r1) + 22
      else
        let r1 := sm / D + 1
        sm * (r1 * r1 * r1 + r1 * r1 + r1 + 1) != mv * (r1 * r1 * r1) + 2 &&
        sm * (r1 * r1 * r1 + r1 * r1 + r1 + 1) != mv * (r1 * r1 * r1) + 22

private lemma checkOneQ_sound {b c sp mvp q r : ℕ}
    (hchk : checkOneQ b c sp mvp q = true)
    (hq : q.Prime) (hq113 : 113 ≤ q) (hgq : goodF b q = true)
    (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hsm23 : 23 ≤ sp * sigmaPE q b)
    (hdef : sp * sigmaPE q b < mvp * q ^ b)
    (heq : sp * sigmaPE q b * sigmaPE r c = mvp * q ^ b * r ^ c + 2 ∨
           sp * sigmaPE q b * sigmaPE r c = mvp * q ^ b * r ^ c + 22) : False := by
  have hsmall : (q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0) = false := by
    by_contra h
    have htrue : (q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0) = true := by
      cases hval : (q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0)
      · exact absurd hval h
      · rfl
    simp only [Bool.or_eq_true, beq_iff_eq] at htrue
    rcases htrue with ((h3 | h5) | h7) | h11
    · rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h1 | hself <;> omega
    · rcases hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5) with h1 | hself <;> omega
    · rcases hq.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h7) with h1 | hself <;> omega
    · rcases hq.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h11) with h1 | hself <;> omega
  unfold checkOneQ at hchk
  rw [hsmall, if_neg (by decide), hgq, Bool.not_true, if_neg (by decide)] at hchk
  dsimp only at hchk
  rw [if_neg (not_le_of_gt hdef)] at hchk
  by_cases hc1 : (c == 1) = true
  · rw [if_pos hc1] at hchk
    simp only [beq_iff_eq] at hc1; subst hc1
    rw [sigmaPE_one, pow_one] at heq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    rcases heq with h2 | h22
    · exact close_c1_gen (by omega) hdef h2 hchk.1
    · exact close_c1_gen (by omega) hdef h22 hchk.2
  · rw [if_neg hc1] at hchk
    by_cases hc2 : (c == 2) = true
    · rw [if_pos hc2] at hchk
      simp only [beq_iff_eq] at hc2; subst hc2
      rw [sigmaPE_two, show r ^ 2 = r * r by ring] at heq
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      rcases heq with h2 | h22
      · exact close_c2_gen (by norm_num) (by omega) hdef h2 hchk.1
      · exact close_c2_gen (by norm_num) (by omega) hdef h22 hchk.2
    · rw [if_neg hc2] at hchk
      have hc3 : c = 3 := by
        simp only [beq_iff_eq] at hc1 hc2
        rcases hc with rfl | rfl | rfl
        · exact absurd rfl hc1
        · exact absurd rfl hc2
        · rfl
      subst hc3
      rw [sigmaPE_three, show r ^ 3 = r * r * r by ring] at heq
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      rcases heq with h2 | h22
      · exact close_c3_gen (by norm_num) (by omega) hdef h2 hchk.1
      · exact close_c3_gen (by norm_num) (by omega) hdef h22 hchk.2

private def checkQRange (Mpa b c sp mvp : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q =>
    if 10 ^ 21 ≤ Mpa * q ^ b * (q + 2) ^ c then true
    else checkOneQ b c sp mvp q && checkQRange Mpa b c sp mvp n (q + 2)

private lemma checkQRange_sound {Mpa b c sp mvp n q0 : ℕ}
    (hchk : checkQRange Mpa b c sp mvp n q0 = true)
    (hq0_odd : q0 % 2 = 1)
    {q r : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hq113 : 113 ≤ q) (hgq : goodF b q = true)
    (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hq_lo : q0 ≤ q) (hq_hi : q < q0 + 2 * n)
    (hsize : Mpa * q ^ b * (q + 2) ^ c < 10 ^ 21)
    (hsm23 : 23 ≤ sp * sigmaPE q b)
    (hdef : sp * sigmaPE q b < mvp * q ^ b)
    (heq : sp * sigmaPE q b * sigmaPE r c = mvp * q ^ b * r ^ c + 2 ∨
           sp * sigmaPE q b * sigmaPE r c = mvp * q ^ b * r ^ c + 22) : False := by
  induction n generalizing q0 with
  | zero => omega
  | succ n ih =>
    unfold checkQRange at hchk
    by_cases hsz : 10 ^ 21 ≤ Mpa * q0 ^ b * (q0 + 2) ^ c
    · have hmono : Mpa * q0 ^ b * (q0 + 2) ^ c ≤ Mpa * q ^ b * (q + 2) ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Mpa (Nat.pow_le_pow_left hq_lo b))
          (Nat.pow_le_pow_left (by omega) c)
      omega
    · rw [if_neg hsz] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hq_eq : q = q0
      · subst hq_eq
        exact checkOneQ_sound hchk.1 hq hq113 hgq hc hsm23 hdef heq
      · have hq_lo' : q0 + 2 ≤ q := by rcases hq_odd with ⟨m, rfl⟩; omega
        exact ih hchk.2 (by omega) hq_lo' (by omega)

private def oddCeil (x : ℕ) : ℕ :=
  if x % 2 == 1 then x else x + 1

private def checkPList (M S a b c skipP : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    let ok :=
      if p == skipP then true
      else
        let pa := p ^ a
        let sp := S * sigmaPE p a
        let mvp := 2 * M * pa
        if mvp ≤ sp then true
        else if sp * (p + 2) * (p + 4) ≤ mvp * (p + 1) * (p + 3) then true
        else
          let dp := mvp - sp
          let qStart := oddCeil (max (p + 2) (sp / dp + 1))
          let qEnd := 2 * sp / dp + 1
          if qEnd < qStart then true
          else
            let steps := (qEnd - qStart) / 2 + 1
            checkQRange (M * pa) b c sp mvp steps qStart
    ok && checkPList M S a b c skipP rest

private lemma checkPList_sound {M S a b c skipP : ℕ} {ps : List ℕ}
    (hchk : checkPList M S a b c skipP ps = true)
    {p q r : ℕ} (hp_mem : p ∈ ps) (hne_skip : p ≠ skipP)
    (hq : q.Prime) (hq_odd : Odd q) (hgq : goodF b q = true)
    (hp109 : 109 ≤ p) (hqlt : p + 2 ≤ q) (hq113 : 113 ≤ q) (hrlt : q + 2 ≤ r)
    (hb : 1 ≤ b) (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hS23 : 23 ≤ S)
    (hlt : M * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : S * sigmaPE p a * sigmaPE q b < 2 * (M * p ^ a * q ^ b))
    (heq : S * sigmaPE p a * sigmaPE q b * sigmaPE r c = 2 * (M * p ^ a * q ^ b * r ^ c) + 2 ∨
           S * sigmaPE p a * sigmaPE q b * sigmaPE r c = 2 * (M * p ^ a * q ^ b * r ^ c) + 22) : False := by
  induction ps with
  | nil => cases hp_mem
  | cons p0 rest ih =>
    unfold checkPList at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hp_mem with rfl | hrest
    · have hok := hchk.1
      have hne' : (p == skipP) = false := beq_false_of_ne hne_skip
      rw [hne', if_neg (by decide)] at hok
      have hqb_le : q ^ b ≤ sigmaPE q b := sigmaPE_ge_pow q b
      have hq_pos : 0 < q := by omega
      have hdef' : (S * sigmaPE p a) * sigmaPE q b < (2 * M * p ^ a) * q ^ b := by linarith
      have heq' : (S * sigmaPE p a) * sigmaPE q b * sigmaPE r c = (2 * M * p ^ a) * q ^ b * r ^ c + 2 ∨
          (S * sigmaPE p a) * sigmaPE q b * sigmaPE r c = (2 * M * p ^ a) * q ^ b * r ^ c + 22 := by
        rcases heq with h2 | h22 <;> [left; right] <;> linarith
      have hsp_lt : S * sigmaPE p a < 2 * M * p ^ a := by
        have h1 : (S * sigmaPE p a) * q ^ b < (2 * M * p ^ a) * q ^ b :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hqb_le) hdef'
        exact Nat.lt_of_mul_lt_mul_right h1
      have hab : (2 * M * p ^ a) * q ^ b * r ^ c < (S * sigmaPE p a) * sigmaPE q b * sigmaPE r c := by
        rcases heq' with h2 | h22 <;> linarith
      have hsp_p := sp_p_ub (by omega) hqlt hrlt hab
      rw [if_neg (not_le_of_gt hsp_lt), if_neg (not_le_of_gt hsp_p)] at hok
      rcases dp_q_bounds (by omega) hrlt hb hsp_lt hdef' hab with ⟨hq_lo1, hq_hi1⟩
      set qStart := oddCeil (max (p + 2) (S * sigmaPE p a / (2 * M * p ^ a - S * sigmaPE p a) + 1))
      set qEnd := 2 * (S * sigmaPE p a) / (2 * M * p ^ a - S * sigmaPE p a) + 1
      have hqStart_odd : qStart % 2 = 1 := by
        dsimp only [qStart, oddCeil]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
      have hqStart_le : qStart ≤ q := by
        have hmax : max (p + 2) (S * sigmaPE p a / (2 * M * p ^ a - S * sigmaPE p a) + 1) ≤ q :=
          max_le hqlt hq_lo1
        dsimp only [qStart, oddCeil]
        split_ifs with h
        · exact hmax
        · rcases hq_odd with ⟨m, rfl⟩; simp only [beq_iff_eq] at h; omega
      have hq_le_end : q ≤ qEnd := hq_hi1
      have hnot_lt : ¬ qEnd < qStart := by omega
      rw [if_neg hnot_lt] at hok
      have hsize : M * p ^ a * q ^ b * (q + 2) ^ c < 10 ^ 21 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrlt c)) hlt
      have hsm23 : 23 ≤ S * sigmaPE p a * sigmaPE q b := by
        have h1' : 1 ≤ sigmaPE p a := le_trans (Nat.one_le_pow a p (by omega)) (sigmaPE_ge_pow p a)
        have h2' : 1 ≤ sigmaPE q b := le_trans (Nat.one_le_pow b q (by omega)) (sigmaPE_ge_pow q b)
        have h3' : 1 ≤ sigmaPE p a * sigmaPE q b := Nat.mul_pos h1' h2'
        have := Nat.mul_le_mul hS23 h3'
        linarith
      exact checkQRange_sound hok hqStart_odd hq hq_odd hq113 hgq hc hqStart_le (by omega)
        hsize hsm23 hdef' heq'
    · exact ih hchk.2 hrest

-- Sharded kernel checks for the 3 surviving prefixes (2,2,2), (2,2,4), (2,6,2)!
private def M222 : ℕ := 311699025
private def S222 : ℕ := 619443643
private def M224 : ℕ := 3568642137225
private def S224 : ℕ := 7092016057399
private def M262 : ℕ := 4563585425025
private def S262 : ℕ := 9076092914707

-- Special p = 157 in (2,2,2) (1,1,1): q ∈ [69997, 139992], split into 4 shards of 9000 odd steps!
private lemma chk_222_157_a :
    checkQRange (M222 * 157) 1 1 (S222 * 158) (2 * M222 * 157) 9000 69997 = true := by decide +kernel
private lemma chk_222_157_b :
    checkQRange (M222 * 157) 1 1 (S222 * 158) (2 * M222 * 157) 9000 87997 = true := by decide +kernel
private lemma chk_222_157_c :
    checkQRange (M222 * 157) 1 1 (S222 * 158) (2 * M222 * 157) 9000 105997 = true := by decide +kernel
private lemma chk_222_157_d :
    checkQRange (M222 * 157) 1 1 (S222 * 158) (2 * M222 * 157) 9000 123997 = true := by decide +kernel

private lemma chk_222_111_rest : checkPList M222 S222 1 1 1 157 gp1 = true := by decide +kernel
private lemma chk_222_112 : checkPList M222 S222 1 1 2 0 gp1 = true := by decide +kernel
private lemma chk_222_121 : checkPList M222 S222 1 2 1 0 gp1 = true := by decide +kernel
private lemma chk_222_211 : checkPList M222 S222 2 1 1 0 gp2 = true := by decide +kernel
private lemma chk_222_113 : checkPList M222 S222 1 1 3 0 gp1 = true := by decide +kernel
private lemma chk_222_122 : checkPList M222 S222 1 2 2 0 gp1 = true := by decide +kernel
private lemma chk_222_131 : checkPList M222 S222 1 3 1 0 gp1 = true := by decide +kernel
private lemma chk_222_212 : checkPList M222 S222 2 1 2 0 gp2 = true := by decide +kernel
private lemma chk_222_221 : checkPList M222 S222 2 2 1 0 gp2 = true := by decide +kernel
private lemma chk_222_311 : checkPList M222 S222 3 1 1 0 gp3 = true := by decide +kernel
private lemma chk_224_111 : checkPList M224 S224 1 1 1 0 gp1 = true := by decide +kernel
private lemma chk_262_111 : checkPList M262 S262 1 1 1 0 gp1 = true := by decide +kernel

private lemma close_222_157 {q r : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hq113 : 113 ≤ q) (hgq : goodF 1 q = true)
    (hqlt : 157 + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hlt : M222 * 157 ^ 1 * q ^ 1 * r ^ 1 < 10 ^ 21)
    (hdef : S222 * sigmaPE 157 1 * sigmaPE q 1 < 2 * (M222 * 157 ^ 1 * q ^ 1))
    (heq : S222 * sigmaPE 157 1 * sigmaPE q 1 * sigmaPE r 1 = 2 * (M222 * 157 ^ 1 * q ^ 1 * r ^ 1) + 2 ∨
           S222 * sigmaPE 157 1 * sigmaPE q 1 * sigmaPE r 1 = 2 * (M222 * 157 ^ 1 * q ^ 1 * r ^ 1) + 22) : False := by
  have hs157 : sigmaPE 157 1 = 158 := by decide
  rw [hs157] at hdef heq
  rw [pow_one] at hdef heq hlt
  have hdef' : (S222 * 158) * sigmaPE q 1 < (2 * M222 * 157) * q ^ 1 := by linarith
  have heq' : (S222 * 158) * sigmaPE q 1 * sigmaPE r 1 = (2 * M222 * 157) * q ^ 1 * r ^ 1 + 2 ∨
      (S222 * 158) * sigmaPE q 1 * sigmaPE r 1 = (2 * M222 * 157) * q ^ 1 * r ^ 1 + 22 := by
    rcases heq with h2 | h22 <;> [left; right] <;> linarith
  have hab : (2 * M222 * 157) * q ^ 1 * r ^ 1 < (S222 * 158) * sigmaPE q 1 * sigmaPE r 1 := by
    rcases heq' with h2 | h22 <;> linarith
  rcases dp_q_bounds (by omega) hrlt (le_refl 1) (by decide) hdef' hab with ⟨hq_lo, hq_hi⟩
  have hlo_num : 69996 ≤ q := le_trans (by decide) hq_lo
  have hhi_num : q ≤ 139992 := le_trans hq_hi (by decide)
  have hq_ge : 69997 ≤ q := by rcases hq_odd with ⟨m, rfl⟩; omega
  have hsize : M222 * 157 * q ^ 1 * (q + 2) ^ 1 < 10 ^ 21 := by
    have : M222 * 157 * q ^ 1 * (q + 2) ^ 1 ≤ M222 * 157 * q ^ 1 * r ^ 1 :=
      Nat.mul_le_mul_left _ (by simpa using hrlt)
    exact lt_of_le_of_lt this hlt
  have hsm23 : 23 ≤ S222 * 158 * sigmaPE q 1 := by
    have : 1 ≤ sigmaPE q 1 := le_trans (Nat.one_le_pow 1 q (by omega)) (sigmaPE_ge_pow q 1)
    have : S222 * 158 * 1 ≤ S222 * 158 * sigmaPE q 1 := Nat.mul_le_mul_left _ this
    have : 23 ≤ S222 * 158 * 1 := by decide
    omega
  by_cases h1 : q < 87997
  · exact checkQRange_sound chk_222_157_a rfl hq hq_odd hq113 hgq (Or.inl rfl) hq_ge (by omega) hsize hsm23 hdef' heq'
  · by_cases h2 : q < 105997
    · exact checkQRange_sound chk_222_157_b rfl hq hq_odd hq113 hgq (Or.inl rfl) (by omega) (by omega) hsize hsm23 hdef' heq'
    · by_cases h3 : q < 123997
      · exact checkQRange_sound chk_222_157_c rfl hq hq_odd hq113 hgq (Or.inl rfl) (by omega) (by omega) hsize hsm23 hdef' heq'
      · exact checkQRange_sound chk_222_157_d rfl hq hq_odd hq113 hgq (Or.inl rfl) (by omega) (by omega) hsize hsm23 hdef' heq'

/- ### 6. Collapse to `(2,2,2)`, `(2,2,4)`, `(2,6,2)` and assemble `OMA.solution` -/

private lemma close_excess_2_or_22 {e5 e11 e107 p a q b r c : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he107 : 1 ≤ e107)
    (hor : e5 = 2 ∨ e11 = 1)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hp109 : 109 ≤ p) (hp533 : p ≤ 533) (hqlt : p + 2 ≤ q) (hq113 : 113 ≤ q)
    (hrlt : q + 2 ≤ r) (hr127 : 127 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : ∀ d ∈ (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient)
    (hsigE :
      let n := 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c
      ∑ d ∈ n.divisors, d = 2 * n + 2 ∨ ∑ d ∈ n.divisors, d = 2 * n + 22) : False := by
  have hsig_form := sig_n_formula (e5 := e5) (e11 := e11) (e107 := e107)
    (a := a) (b := b) (c := c) hp hq hr hp109 hqlt hrlt
  have heq_main :
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        2 * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c) + 2 ∨
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 * sigmaPE p a * sigmaPE q b * sigmaPE r c =
        2 * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c) + 22 := by
    dsimp only at hsigE; rw [hsig_form] at hsigE; exact hsigE
  -- 3, 5, 107 divide B = 2*n and do not divide 2 or 22, so none divides σ(n)!
  set B := 2 * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c)
  have h3B : 3 ∣ B :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : (3 : ℕ) ∣ 9) _) _) _) _) _) _) _
  have h5B : 5 ∣ B :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _) _) _) _) _
  have h107B : 107 ∣ B :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 107 (by omega)) _) _) _) _) _
  have hnd3 : ¬ 3 ∣ 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 * sigmaPE p a * sigmaPE q b * sigmaPE r c := by
    intro hd
    rcases heq_main with h2 | h22
    · rw [h2] at hd; exact (by decide : ¬ (3 : ℕ) ∣ 2) ((Nat.dvd_add_right h3B).mp hd)
    · rw [h22] at hd; exact (by decide : ¬ (3 : ℕ) ∣ 22) ((Nat.dvd_add_right h3B).mp hd)
  have hnd5 : ¬ 5 ∣ 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 * sigmaPE p a * sigmaPE q b * sigmaPE r c := by
    intro hd
    rcases heq_main with h2 | h22
    · rw [h2] at hd; exact (by decide : ¬ (5 : ℕ) ∣ 2) ((Nat.dvd_add_right h5B).mp hd)
    · rw [h22] at hd; exact (by decide : ¬ (5 : ℕ) ∣ 22) ((Nat.dvd_add_right h5B).mp hd)
  -- Since 5, 11, 107 ≡ 2 (mod 3), e5, e11, e107 are ALL even!
  have heven3 : ∀ x e, x % 3 = 2 → (¬ 3 ∣ sigmaPE x e) → 2 ∣ e := by
    intro x e hx hnd
    by_contra hodd
    have : Odd e := ⟨e / 2, by omega⟩
    rcases this with ⟨j, rfl⟩
    exact hnd (three_dvd_sigmaPE_of_mod3 hx j)
  have he11_ev : 2 ∣ e11 := heven3 11 e11 (by norm_num) fun hd =>
    hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _)
  have he107_ev : 2 ∣ e107 := heven3 107 e107 (by norm_num) fun hd =>
    hnd3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _)
  have he11_ge2 : 2 ≤ e11 := by rcases he11_ev with ⟨j, hj⟩; omega
  have he107_ge2 : 2 ≤ e107 := by rcases he107_ev with ⟨j, hj⟩; omega
  have he5_eq2 : e5 = 2 := by omega
  subst he5_eq2
  -- Deficiency of m = n / r^c
  have hm_def_gen :
      13 * sigmaPE 5 2 * sigmaPE 11 e11 * sigmaPE 107 e107 * sigmaPE p a * sigmaPE q b <
      2 * (9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b) := by
    set m := 9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b
    have hp_pos : 0 < p := by omega
    have hq_pos : 0 < q := by omega
    have hm_pos : 0 < m := by positivity
    have hm_lt : m < m * r ^ c := by
      have : 1 < r ^ c := by
        have : 127 ≤ r ^ c := le_trans hr127 (by calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
        omega
      nlinarith
    have hd := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
    rw [sig_m_formula hp hq hp109 hqlt] at hd; exact hd
  -- Size bounds on e11 and e107
  have hpa_ge : 109 ≤ p ^ a := le_trans hp109 (by calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha)
  have hqb_ge : 113 ≤ q ^ b := le_trans hq113 (by calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb)
  have hrc_ge : 127 ≤ r ^ c := le_trans hr127 (by calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
  have hM_lt : 9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107 * 109 * 113 * 127 < 10 ^ 21 := by
    have h1 := Nat.mul_le_mul_left (9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107) hpa_ge
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul h1 hqb_ge) hrc_ge
    exact lt_of_le_of_lt h2 hlt
  have he11_le8 : e11 ≤ 8 := by
    by_contra h
    have h1 : 9 * 5 ^ 2 * 11 ^ 9 * 107 ^ 2 * 109 * 113 * 127 ≤
        9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107 * 109 * 113 * 127 :=
      Nat.mul_le_mul_right 127 (Nat.mul_le_mul_right 113 (Nat.mul_le_mul_right 109
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
          (Nat.pow_le_pow_right (by norm_num) he107_ge2))))
    have hbig : 10 ^ 21 ≤ 9 * 5 ^ 2 * 11 ^ 9 * 107 ^ 2 * 109 * 113 * 127 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hM_lt)
  have he107_le4 : e107 ≤ 4 := by
    by_contra h
    have he107_6 : 6 ≤ e107 := by rcases he107_ev with ⟨j, hj⟩; clear * - h hj; omega
    have h1 : 9 * 5 ^ 2 * 11 ^ 2 * 107 ^ 6 * 109 * 113 * 127 ≤
        9 * 5 ^ 2 * 11 ^ e11 * 107 ^ e107 * 109 * 113 * 127 :=
      Nat.mul_le_mul_right 127 (Nat.mul_le_mul_right 113 (Nat.mul_le_mul_right 109
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) he11_ge2))
          (Nat.pow_le_pow_right (by norm_num) he107_6))))
    have hbig : 10 ^ 21 ≤ 9 * 5 ^ 2 * 11 ^ 2 * 107 ^ 6 * 109 * 113 * 127 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hM_lt)
  have he11_ne4 : e11 ≠ 4 := by
    intro h; subst h
    have h5s : 5 ∣ sigmaPE 11 4 := by decide
    exact hnd5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h5s _) _) _) _) _)
  have he11_cases : e11 = 2 ∨ e11 = 6 ∨ e11 = 8 := by
    rcases he11_ev with ⟨j, hj⟩; clear * - he11_ge2 he11_le8 he11_ne4 hj; omega
  have he107_cases : e107 = 2 ∨ e107 = 4 := by
    rcases he107_ev with ⟨j, hj⟩; clear * - he107_ge2 he107_le4 hj; omega
  have hgp : goodF a p = true :=
    goodF_of_eq h3B h5B h107B heq_main
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hgq : goodF b q = true :=
    goodF_of_eq h3B h5B h107B heq_main
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  -- Dispatch the 6 pairs in {2, 6, 8} × {2, 4}:
  dsimp only [B] at heq_main
  rcases he11_cases with rfl | rfl | rfl <;> rcases he107_cases with rfl | rfl
  · -- 1. (2, 2, 2): M222, S222, sum ≤ 5
    have hM : 9 * 5 ^ 2 * 11 ^ 2 * 107 ^ 2 = M222 := by norm_num [M222]
    have hS : 13 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 107 2 = S222 := by decide
    rw [hM] at hlt hm_def_gen heq_main
    rw [hS] at hm_def_gen heq_main
    have hs5 : a + b + c ≤ 5 := by
      by_contra hgt
      have hamgm := amgm_sum_bound hp109 hqlt hrlt ha hb hc (by decide) hm_def_gen hlt
      have hge : M222 ^ 2 * (4 * S222 ^ 2) ^ 3 * 109 ^ 6 ≤
          M222 ^ 2 * (4 * S222 ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by clear * - hgt; omega))
      have hbig : (2 * M222 - S222) ^ 6 * (10 ^ 21) ^ 2 ≤ M222 ^ 2 * (4 * S222 ^ 2) ^ 3 * 109 ^ 6 := by
        norm_num [M222, S222]
      exact absurd (le_trans hbig hge) (not_le_of_gt hamgm)
    have hcases :
        (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
        (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
        (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨
        (a = 3 ∧ b = 1 ∧ c = 1) := by clear * - ha hb hc hs5; omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · by_cases hp157 : p = 157
      · subst hp157; exact close_222_157 hq hq_odd hq113 hgq hqlt hrlt hlt hm_def_gen heq_main
      · exact checkPList_sound chk_222_111_rest (mem_gp1 hp hp_odd hgp hp109 hp533) hp157
          hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_112 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inr (Or.inl rfl)) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_113 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inr (Or.inr rfl)) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_121 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_122 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inr (Or.inl rfl)) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_131 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_211 (mem_gp2 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_212 (mem_gp2 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inr (Or.inl rfl)) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_221 (mem_gp2 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
    · exact checkPList_sound chk_222_311 (mem_gp3 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
        hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
  · -- 2. (2, 2, 4): M224, S224, sum = 3
    have hM : 9 * 5 ^ 2 * 11 ^ 2 * 107 ^ 4 = M224 := by norm_num [M224]
    have hS : 13 * sigmaPE 5 2 * sigmaPE 11 2 * sigmaPE 107 4 = S224 := by decide
    rw [hM] at hlt hm_def_gen heq_main
    rw [hS] at hm_def_gen heq_main
    have hs3 : a + b + c = 3 := by
      by_contra hne
      have hamgm := amgm_sum_bound hp109 hqlt hrlt ha hb hc (by decide) hm_def_gen hlt
      have hge : M224 ^ 2 * (4 * S224 ^ 2) ^ 3 * 109 ^ 2 ≤
          M224 ^ 2 * (4 * S224 ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by clear * - ha hb hc hne; omega))
      have hbig : (2 * M224 - S224) ^ 6 * (10 ^ 21) ^ 2 ≤ M224 ^ 2 * (4 * S224 ^ 2) ^ 3 * 109 ^ 2 := by
        norm_num [M224, S224]
      exact absurd (le_trans hbig hge) (not_le_of_gt hamgm)
    have ha1 : a = 1 := by clear * - ha hb hc hs3; omega
    have hb1 : b = 1 := by clear * - ha hb hc hs3; omega
    have hc1 : c = 1 := by clear * - ha hb hc hs3; omega
    subst ha1; subst hb1; subst hc1
    exact checkPList_sound chk_224_111 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
      hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
  · -- 3. (2, 6, 2): M262, S262, sum = 3
    have hM : 9 * 5 ^ 2 * 11 ^ 6 * 107 ^ 2 = M262 := by norm_num [M262]
    have hS : 13 * sigmaPE 5 2 * sigmaPE 11 6 * sigmaPE 107 2 = S262 := by decide
    rw [hM] at hlt hm_def_gen heq_main
    rw [hS] at hm_def_gen heq_main
    have hs3 : a + b + c = 3 := by
      by_contra hne
      have hamgm := amgm_sum_bound hp109 hqlt hrlt ha hb hc (by decide) hm_def_gen hlt
      have hge : M262 ^ 2 * (4 * S262 ^ 2) ^ 3 * 109 ^ 2 ≤
          M262 ^ 2 * (4 * S262 ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by clear * - ha hb hc hne; omega))
      have hbig : (2 * M262 - S262) ^ 6 * (10 ^ 21) ^ 2 ≤ M262 ^ 2 * (4 * S262 ^ 2) ^ 3 * 109 ^ 2 := by
        norm_num [M262, S262]
      exact absurd (le_trans hbig hge) (not_le_of_gt hamgm)
    have ha1 : a = 1 := by clear * - ha hb hc hs3; omega
    have hb1 : b = 1 := by clear * - ha hb hc hs3; omega
    have hc1 : c = 1 := by clear * - ha hb hc hs3; omega
    subst ha1; subst hb1; subst hc1
    exact checkPList_sound chk_262_111 (mem_gp1 hp hp_odd hgp hp109 hp533) (by clear * - hp109; omega)
      hq hq_odd hgq hp109 hqlt hq113 hrlt hb (Or.inl rfl) (by decide) hlt hm_def_gen heq_main
  · -- 4. (2, 6, 4): size violation
    norm_num at hM_lt
  · -- 5. (2, 8, 2): AM-GM kill
    have hM : 9 * 5 ^ 2 * 11 ^ 8 * 107 ^ 2 = 552193836428025 := by norm_num
    have hS : 13 * sigmaPE 5 2 * sigmaPE 11 8 * sigmaPE 107 2 = 1098207298569199 := by decide
    rw [hM] at hlt hm_def_gen
    rw [hS] at hm_def_gen
    have hamgm := amgm_sum_bound hp109 hqlt hrlt ha hb hc (by norm_num) hm_def_gen hlt
    have hge : 552193836428025 ^ 2 * (4 * 1098207298569199 ^ 2) ^ 3 ≤
        552193836428025 ^ 2 * (4 * 1098207298569199 ^ 2) ^ 3 * 109 ^ (2 * (a + b + c - 3)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hbig : (2 * 552193836428025 - 1098207298569199) ^ 6 * (10 ^ 21) ^ 2 ≤
        552193836428025 ^ 2 * (4 * 1098207298569199 ^ 2) ^ 3 := by norm_num
    exact absurd (le_trans hbig hge) (not_le_of_gt hamgm)
  · -- 6. (2, 8, 4): size violation
    norm_num at hM_lt

private lemma h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro xs ys hspec _hp n hlt hw hdef
  rcases hspec with ⟨hfor, hfold, hlen⟩
  rcases xs with _ | ⟨⟨r0, f0⟩, xs1⟩; · cases hfor
  rcases xs1 with _ | ⟨⟨r1, e5⟩, xs2⟩; · cases hfor with | cons _ h => cases h
  rcases xs2 with _ | ⟨⟨r2, e11⟩, xs3⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h
  rcases xs3 with _ | ⟨⟨r3, e107⟩, xs4⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs4 with _ | ⟨_, _⟩
  swap
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases List.forall₂_cons.mp hfor with ⟨⟨_, hr0, _, hf0⟩, hfor1⟩
  rcases List.forall₂_cons.mp hfor1 with ⟨⟨_, hr1, he5, _⟩, hfor2⟩
  rcases List.forall₂_cons.mp hfor2 with ⟨⟨_, hr2, he11, _⟩, hfor3⟩
  rcases List.forall₂_cons.mp hfor3 with ⟨⟨_, hr3, he107, _⟩, _⟩
  dsimp only at hr0 hf0 hr1 he5 hr2 he11 hr3 he107
  have hf0_eq : f0 = 2 := (hf0 rfl).symm
  subst hr0; subst hf0_eq; subst hr1; subst hr2; subst hr3
  rcases ys with _ | ⟨⟨p, a⟩, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨⟨q, b⟩, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨⟨r, c⟩, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp109, _, hp, hp_odd, ha, hqlt, _, hq, hq_odd, hb, hrlt, _, hr, hr_odd, hc, _⟩
  have hq113 : 113 ≤ q := prime_ge_113 hq (by omega)
  have hr127 : 127 ≤ r := prime_ge_127 hr (by omega)
  have hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hlt hw hdef
  have hor := force_e5_2_or_e11_1 he5 he11 he107 hp hq hp109 hqlt hrlt ha hb hc hlt hdef
  have hab : 2 * (9 * 5 ^ e5 * 11 ^ e11 * 107 ^ e107 * p ^ a * q ^ b * r ^ c) <
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 107 e107 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c := by
    rw [← sig_n_formula hp hq hr hp109 hqlt hrlt]
    exact abundant_lt_sigma hw.1
  have hp533 := univ_p_le_533 hor hp_odd hp109 hqlt hrlt hab
  have hsigE := force_excess_2_or_22 he5 he11 he107 hor hp hq hr hp_odd hq_odd hr_odd
    hp109 hp533 hqlt hq113 hrlt hr127 ha hb hc hlt hw hdef
  exact close_excess_2_or_22 he5 he11 he107 hor hp hq hr hp_odd hq_odd
    hp109 hp533 hqlt hq113 hrlt hr127 ha hb hc hlt hdef hsigE

end Erdos470Cutoff109H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1.H1 :=
  Erdos470Cutoff109H1.h1_proof
