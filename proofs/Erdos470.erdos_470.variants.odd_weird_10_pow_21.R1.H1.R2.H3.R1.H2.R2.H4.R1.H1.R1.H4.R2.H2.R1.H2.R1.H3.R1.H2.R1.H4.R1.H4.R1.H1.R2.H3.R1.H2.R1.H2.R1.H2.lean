import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-!
# Cutoff-103 Closure for `[(3,2,true),(5,2,false),(11,1,false),(101,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1.H2`:
`closes [(3,2,true),(5,2,false),(11,1,false),(101,1,false)] 103 3 (10 ^ 21)`.

## Proof structure
We split on `e11 = 1` vs `2 ≤ e11`:

1. **Branch 1 (`e11 = 1`, 100% symbolic — zero DFS):**
   - `103 ≤ p1`, `105 = 3 * 35` composite, and `Odd p2` give `107 ≤ p2`, `109 ≤ p3`;
     abundancy gives `p1 ≤ 562`.
   - `base2475_goodCov` certifies `GoodCov (2475).divisors 2338`, and `seed8_small_cov_2475`
     certifies `[3, 21] \ {7}` and `1` in `(2475).divisors`.
   - Lifting across `5^(e5 - 2)` (via `win5_cov` on `[9, 13]` in `(99).divisors`),
     `101^e101` (one `goodCov_mul_prime_one_fast` step then `goodCov_mul_div_prime_pow`
     with `2475`), `p1^a1`, and `p2^a2` (`goodCov_mul_prime_one_fast` at `a2 = 1`, `p2 ≤ 6233000`;
     `goodCov_mul_prime_pow` at `a2 ≥ 2`, `p2 ≤ 34000`) yields `GoodCov A2.divisors U4` with
     `2475 * U4 = 2338 * A2`.
   - For `a3 ≥ 2`, `p3 ≤ 603000` lifts directly to `GoodCov n.divisors (U4 * p3^a3)`.
   - For `a3 = 1`, `12 ∣ σ(11) ∣ σ(A2)`, `3 ∣ A2`, and `Odd A2` force `D2 = 2 * A2 - σ(A2) ≡ 6 (mod 12)`,
     so `6 ≤ D2`. If `3 * p3 + 22 ≤ U4`, `goodCov_mul_prime_one_fast` lifts across `p3`;
     otherwise `U4 < 3 * p3 + 22` implies `Δ = σ(A2) - D2 * p3 ≤ 2 * A2 - 6 * p3 < U4`,
     so `GoodCov A2.divisors U4` already covers `Δ` without lifting across `p3`!
   - Thus `Δ < 23`. Finally, `12 ∣ σ(n)`, `3 ∣ n`, `Odd n` force `Δ ∈ {6, 18}`, both covered by
     `seed8_small_cov_2475`, contradicting `n.Weird`.

2. **Branch 2 (`2 ≤ e11`):**
   - If `3 ≤ e5`, the proper divisor `d = 3^2 * 5^3 * 11^2 * 101 = 13748625` has
     `σ(d) = 13 * 156 * 133 * 102 = 27511848 > 2 * d`, contradicting proper-divisor deficiency; hence `e5 = 2`.
   - Proper-divisor deficiency of `2749725 * p1` (`σ(2749725) = 5467098`) forces `169 ≤ p1`, `171 ≤ p2`, `173 ≤ p3`;
     multiplicative abundancy gives `p1 ≤ 592`.
   - Lifting `GoodCov (27225).divisors 26351` across `11^(e11 - 2)`, `101^e101`, `p1^a1`, `p2^a2`, `p3^a3`
     (`p2 ≤ 1470000`; `p3 ≤ 12600000000` at `a3 = 1`, `p3 ≤ 113000` at `a3 ≥ 2`) plus `86 * Δ < n`
     and all-even `n ≥ 10^21` forces `Δ ∈ {2, 22}`, so `3, 5 ∤ σ(n)`.
   - Since `3 ∣ σ(101^1)`, `3 ∣ σ(101^3)`, `5 ∣ σ(101^4)`, and `e101 ≤ 4`, `e101 = 2` is forced;
     together with `e11 ∈ {2, 6, 8}` and `225 * 11^8 * 101^2 * 169 * 171 * 173 ≥ 10^21`, only
     `(e11, e101) ∈ {(2, 2), (6, 2)}` survive.
   - Five compact `decide +kernel` shards over `checkP1List` with two-level blocked odd iteration
     `checkP2Blocks` (`40 × 64` odd steps, `notDiv23`) and `checkA3Loop` eliminate both remaining pairs.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction `parent 5afdaa402046f06e5dfe9ab9560592d8bfb373fe` (revision `e59f90cfb6d10401c59f8869901645ca89b2ee4e`).
- Adapts the pure-`ℕ` `sigmaPE`, `GoodCov` interval-lifting, and `checkP2Blocks` / `checkA3Loop` machinery
  from `@bdolan02`'s accepted cutoff-127 `H2`, cutoff-129 `H3`, and prior Erdős #470 closures.
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff103H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, multiplicative divisor sum, parity, and pseudoperfect helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE, add_comm]

private lemma add_one_mul_pow_le_sigmaPE {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [sigmaPE, add_comm]
    | succ m =>
      have h1 : sigmaPE p (m + 2) = sigmaPE p m + p ^ (m + 1) + p ^ (m + 2) := by
        simp only [sigmaPE]
      have h2 : (p + 1) * p ^ (m + 1) = p ^ (m + 1) + p ^ (m + 2) := by
        rw [pow_succ']; ring
      have h3 : 0 < sigmaPE p m := sigmaPE_pos p m
      change (p + 1) * p ^ (m + 1) ≤ sigmaPE p (m + 2)
      omega

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      rw [sigmaPE, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h2]; omega
  omega

private lemma sigmaPE_ratio_lt_of_ge {p c : ℕ} (hc : 1 < c) (hcp : c ≤ p) (a : ℕ) :
    sigmaPE p a * (c - 1) < c * p ^ a := by
  have hp1 : 1 < p := lt_of_lt_of_le hc hcp
  have h1 : sigmaPE p a * (p - 1) < p * p ^ a := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp1 a
  have h2 : sigmaPE p a * (p - 1) * (c - 1) < p * p ^ a * (c - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (c - 1) ≤ c * (p - 1) := by
    have hpc : p * (c - 1) + p = p * c := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have hcp' : c * (p - 1) + c = c * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hcomm : p * c = c * p := mul_comm p c
    omega
  have h4 : p * p ^ a * (c - 1) ≤ c * p ^ a * (p - 1) := by
    calc p * p ^ a * (c - 1) = p ^ a * (p * (c - 1)) := by ring
      _ ≤ p ^ a * (c * (p - 1)) := Nat.mul_le_mul_left _ h3
      _ = c * p ^ a * (p - 1) := by ring
  have h5 : sigmaPE p a * (c - 1) * (p - 1) < c * p ^ a * (p - 1) := by
    have heq : sigmaPE p a * (c - 1) * (p - 1) = sigmaPE p a * (p - 1) * (c - 1) := by ring
    rw [heq]; exact lt_of_lt_of_le h2 h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma two_dvd_sigmaPE_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by rfl, sigmaPE_one]
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have hstep : sigmaPE p (2 * (k + 1) + 1) =
        sigmaPE p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, sigmaPE, sigmaPE]
    rw [hstep]
    have hodd1 : Odd (p ^ (2 * k + 2)) := hp.pow
    have hodd2 : Odd (p ^ (2 * k + 3)) := hp.pow
    rcases ih with ⟨a, ha⟩
    rcases hodd1 with ⟨b, hb⟩
    rcases hodd2 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by omega⟩

private lemma pseudoperfect_of_sub_eq {n : ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hprop : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma subset_properDivisors_of_sum_lt {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.divisors) (hsum : ∑ d ∈ S, d < n) :
    S ⊆ n.properDivisors := by
  intro d hd
  have hmem := Nat.mem_divisors.mp (hS hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hmem.1, ?_⟩
  have hle : d ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  omega

private lemma coprime_of_prime_gt {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

/- ### Part 2: `GoodCov` over `[23, U]`, base 2475 & 27225 certificates, and prime-power lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 23 ≤ s → s ≤ U → HasSum D s

private def canMake : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => if d ≤ t then canMake ds (t - d) || canMake ds t else canMake ds t

private lemma canMake_sound {l : List ℕ} {t : ℕ} (hnd : l.Nodup) (h : canMake l t = true) :
    HasSum l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp only [canMake, beq_iff_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hds_nd⟩
    unfold canMake at h
    split_ifs at h with hle
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d hSsub
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩

private def seed8List : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]
private def extra9List2475 : List ℕ := [45, 55, 75, 99, 165, 225, 275, 495, 825]
private def extra18List27225 : List ℕ :=
  [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]
private def win5List : List ℕ := [1, 3, 9, 11]
private def win11List : List ℕ := [1, 3, 5, 9, 15, 25]

private lemma seed8_sub_2475 : seed8List.toFinset ⊆ (2475 : ℕ).divisors := by
  have hall : seed8List.all (fun d => decide (2475 % d = 0 ∧ d ≠ 0)) = true := by decide
  intro d hd
  have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
  simp only [decide_eq_true_eq] at h1
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩

private lemma seed8_goodCov : GoodCov seed8List.toFinset 79 := by
  have hchk : (List.range 80).all (fun s => decide (s < 23) || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hlo hhi
  have hmem : s ∈ List.range 80 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · exact canMake_sound hnd hmk

private lemma seed8_small_cov_2475 :
    ∀ s, (s = 1 ∨ (3 ≤ s ∧ s < 23 ∧ s ≠ 7 ∧ s ≠ 22)) → HasSum (2475 : ℕ).divisors s := by
  have hchk :
      (List.range 23).all (fun s => decide (s = 0 ∨ s = 2 ∨ s = 7 ∨ s = 22) || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs
  have hlt23 : s < 23 := by omega
  have h1 := List.all_eq_true.mp hchk s (List.mem_range.mpr hlt23)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hbad | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub seed8_sub_2475, hSsum⟩

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 22) :
    GoodCov (insert d D) (U + d) := by
  intro s hlo hhi
  by_cases hsU : s ≤ U
  · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · rcases hcov (s - d) (by omega) (by omega) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 22) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hnd : ds.Nodup)
    (hdisj : ∀ d ∈ ds, d ∉ D) (hchk : checkInsertChain U ds = true) :
    GoodCov (D ∪ ds.toFinset) (U + ds.sum) := by
  induction ds generalizing D U with
  | nil => simpa using hcov
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not_rest, hrest_nd⟩
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hrest_chk⟩
    have hd_notD : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base2475_goodCov : GoodCov (2475 : ℕ).divisors 2338 := by
  have hchk : checkInsertChain 79 extra9List2475 = true := by decide
  have hnd : extra9List2475.Nodup := by decide
  have hdisj : ∀ d ∈ extra9List2475, d ∉ seed8List.toFinset := by decide
  have hsum : 79 + extra9List2475.sum = 2338 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra9List2475.toFinset ⊆ (2475 : ℕ).divisors := by
    have hall : (seed8List ++ extra9List2475).all (fun d => decide (2475 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra9List2475 := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hlo hhi
  rcases hcov s hlo hhi with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma base27225_goodCov : GoodCov (27225 : ℕ).divisors 26351 := by
  have hchk : checkInsertChain 79 extra18List27225 = true := by decide
  have hnd : extra18List27225.Nodup := by decide
  have hdisj : ∀ d ∈ extra18List27225, d ∉ seed8List.toFinset := by decide
  have hsum : 79 + extra18List27225.sum = 26351 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra18List27225.toFinset ⊆ (27225 : ℕ).divisors := by
    have hall : (seed8List ++ extra18List27225).all (fun d => decide (27225 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra18List27225 := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hlo hhi
  rcases hcov s hlo hhi with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win5_cov : ∀ t, 9 ≤ t → t < 9 + 5 → HasSum (99 : ℕ).divisors t := by
  have hchk : (List.range 14).all (fun s => decide (s < 9) || canMake win5List s) = true := by
    decide +kernel
  have hnd : win5List.Nodup := by decide
  have hsub : win5List.toFinset ⊆ (99 : ℕ).divisors := by
    have hall : win5List.all (fun d => decide (99 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t hlo hhi
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win11_cov : ∀ t, 23 ≤ t → t < 23 + 11 → HasSum (225 : ℕ).divisors t := by
  have hchk : (List.range 34).all (fun s => decide (s < 23) || canMake win11List s) = true := by
    decide +kernel
  have hnd : win11List.Nodup := by decide
  have hsub : win11List.toFinset ⊆ (225 : ℕ).divisors := by
    have hall : win11List.all (fun d => decide (225 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t hlo hhi
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma hasSum_disjoint_union {D1 D2 : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint D1 D2) (h1 : HasSum D1 a) (h2 : HasSum D2 b) :
    HasSum (D1 ∪ D2) (a + b) := by
  rcases h1 with ⟨S1, hS1, hs1⟩
  rcases h2 with ⟨S2, hS2, hs2⟩
  refine ⟨S1 ∪ S2, Finset.union_subset_union hS1 hS2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hS1 hS2 hdisj), hs1, hs2]

private lemma hasSum_image_mul {D : Finset ℕ} {p a : ℕ} (hp : 0 < p) (h : HasSum D a) :
    HasSum (D.image (p * ·)) (p * a) := by
  rcases h with ⟨S, hS, hs⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne' hxy), ← Finset.mul_sum, hs]

private lemma hasSum_mono_dvd {a b s : ℕ} (hb : 0 < b) (hdvd : a ∣ b) (h : HasSum a.divisors s) :
    HasSum b.divisors s := by
  rcases h with ⟨S, hSsub, hSsum⟩
  refine ⟨S, ?_, hSsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (hSsub hd)) hdvd, hb.ne'⟩

private lemma goodCov_mul_div_prime_pow {m m_cop U p c : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hsub : m_cop ∣ m) (hnd : ¬ p ∣ m_cop)
    (hcov : GoodCov m.divisors U)
    (hwin : ∀ t, c ≤ t → t < c + p → HasSum m_cop.divisors t)
    (hstep : 23 * p + c + p ≤ U + 1)
    (k : ℕ) :
    GoodCov (m * p ^ k).divisors (U * p ^ k) := by
  have hppos : 0 < p := hp.pos
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hppos
    have hUk_ge : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U hpk_pos
    have hmp_pos : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (Nat.pow_pos hppos)
    have hcop_sub : m_cop.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans hxd hsub) _, hmp_pos.ne'⟩
    have hprev_sub : (m * p ^ k).divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = (m * p ^ k) * p by rw [pow_succ]; ring]
      exact dvd_mul_of_dvd_left hxd p
    have himg_sub : (m * p ^ k).divisors.image (p * ·) ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = p * (m * p ^ k) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m_cop.divisors ((m * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U * p ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set r := (s - c) % p
      set q := (s - c) / p
      set t := c + r
      have hr_lt : r < p := Nat.mod_lt _ hppos
      have hdm : p * q + r = s - c := Nat.div_add_mod (s - c) p
      have hs_eq : t + p * q = s := by omega
      have hq_lo : 23 ≤ q := by
        have h1 : p * 23 ≤ p * q := by omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have hq_hi : q ≤ U * p ^ k := by
        have h1 : p * q ≤ p * (U * p ^ k) := by
          have : p * (U * p ^ k) = U * p ^ (k + 1) := by rw [pow_succ]; ring
          omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have h1 : HasSum m_cop.divisors t := hwin t (by omega) (by omega)
      have h2 : HasSum ((m * p ^ k).divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_lo hq_hi)
      rcases hasSum_disjoint_union hdisj h1 h2 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hcop_sub himg_sub), by omega⟩

private lemma goodCov_mul_prime_pow {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U)
    (hstep : 24 * p + 22 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) :=
  goodCov_mul_div_prime_pow hm hp dvd_rfl hnd hcov (fun t ht1 ht2 => hcov t ht1 (by omega))
    (by omega) e

private lemma goodCov_mul_prime_one_fast {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (h2475 : 2475 ∣ m)
    (hcov : GoodCov m.divisors U) (hstep : 3 * p + 22 ≤ U) :
    GoodCov (m * p).divisors (U * p) := by
  have hppos : 0 < p := hp.pos
  have hmp_pos : 0 < m * p := Nat.mul_pos hm hppos
  have hm_sub : m.divisors ⊆ (m * p).divisors := by
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) p, hmp_pos.ne'⟩
  have himg_sub : m.divisors.image (p * ·) ⊆ (m * p).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
    rw [mul_comm m p]
    exact mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
  have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
    exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
  intro s hlo hhi
  by_cases hsU : s ≤ U
  · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hm_sub, hSsum⟩
  · set r := (s - 23) % p
    set q := (s - 23) / p
    set t := 23 + r
    have hr_lt : r < p := Nat.mod_lt _ hppos
    have hdm : p * q + r = s - 23 := Nat.div_add_mod (s - 23) p
    have hq_lo : 2 ≤ q := by
      have h1 : p * 2 ≤ p * q := by omega
      exact Nat.le_of_mul_le_mul_left h1 hppos
    have hq_hi : q ≤ U := by
      have h1 : p * q ≤ p * U := by
        have : p * U = U * p := mul_comm p U
        omega
      exact Nat.le_of_mul_le_mul_left h1 hppos
    by_cases hbad : q = 2 ∨ q = 7 ∨ q = 22
    · set q' := q - 1
      set t' := t + p
      have ht'_sum : HasSum m.divisors t' := hcov t' (by omega) (by omega)
      have hq'_sum : HasSum m.divisors q' :=
        hasSum_mono_dvd hm h2475 (seed8_small_cov_2475 q' (by omega))
      have h2 := hasSum_image_mul hppos hq'_sum
      rcases hasSum_disjoint_union hdisj ht'_sum h2 with ⟨S, hSsub, hSsum⟩
      have heq_s : t' + p * q' = s := by
        have hqq : q' + 1 = q := by omega
        calc t' + p * q' = t + p * (q' + 1) := by dsimp only [t']; ring
          _ = t + p * q := by rw [hqq]
          _ = s := by omega
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hm_sub himg_sub), by omega⟩
    · have ht_sum : HasSum m.divisors t := hcov t (by omega) (by omega)
      have hq_sum : HasSum m.divisors q := by
        by_cases hq23 : 23 ≤ q
        · exact hcov q hq23 hq_hi
        · exact hasSum_mono_dvd hm h2475 (seed8_small_cov_2475 q (by omega))
      have h2 := hasSum_image_mul hppos hq_sum
      rcases hasSum_disjoint_union hdisj ht_sum h2 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hm_sub himg_sub), by omega⟩

/- ### Part 3: Branch 1 (`e11 = 1`) — Complete symbolic closure -/

private lemma p2_ge_107 {p1 p2 : ℕ} (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_103 : 103 ≤ p1) (hp12 : p1 + 2 ≤ p2) :
    107 ≤ p2 := by
  have hne105 : p2 ≠ 105 := by
    intro h
    rw [h] at hp2
    have h3 : 3 ∣ 105 := ⟨35, by norm_num⟩
    rcases hp2.eq_one_or_self_of_dvd 3 h3 with h1 | h2 <;> omega
  rcases hodd2 with ⟨k, hk⟩
  omega

private lemma not_dvd_prefix_9 {p e5 e11 e101 : ℕ} (hp : p.Prime) (hlo : 103 ≤ p) :
    ¬ p ∣ 9 * 5 ^ e5 * 11 ^ e11 * 101 ^ e101 := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h101
  · rcases hp.dvd_mul.mp h1 with h2 | h11
    · rcases hp.dvd_mul.mp h2 with h9 | h5
      · have h9' : p ∣ 3 ^ 2 := by simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using h9
        have := hp.dvd_of_dvd_pow h9'; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h101; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma p1_le_562_e11_1
    {e5 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * 12 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 562 := by
  by_contra hgt
  have hp1_ge : 563 ≤ p1 := by omega
  have hr5 := sigmaPE_ratio_lt_of_ge (p := 5) (c := 5) (by omega) (le_refl 5) e5
  have hr101 := sigmaPE_ratio_lt_of_ge (p := 101) (c := 101) (by omega) (le_refl 101) e101
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 563) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 565) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 567) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hr5 hr101
  have hm2 := Nat.mul_lt_mul'' hm1 hrp1
  have hm3 := Nat.mul_lt_mul'' hm2 hrp2
  have hm4 := Nat.mul_lt_mul'' hm3 hrp3
  have hconst : 13 * 12 * (5 * 101 * 563 * 565 * 567) ≤
      2 * 9 * 11 * (4 * 100 * 562 * 564 * 566) := by norm_num
  set Q := 5 ^ e5 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (4 * 100 * 562 * 564 * 566) <
      2 * n * (4 * 100 * 562 * 564 * 566) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (4 * 100 * 562 * 564 * 566) =
        (13 * 12) * (sigmaPE 5 e5 * 4 * (sigmaPE 101 e101 * 100) * (sigmaPE p1 a1 * 562) *
          (sigmaPE p2 a2 * 564) * (sigmaPE p3 a3 * 566)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 5 * 5 ^ e5 * (101 * 101 ^ e101) * (563 * p1 ^ a1) *
        (565 * p2 ^ a2) * (567 * p3 ^ a3) =
        (5 * 101 * 563 * 565 * 567) * Q := by
      dsimp only [Q]; ring
    have hlt1 : (13 * 12) * (sigmaPE 5 e5 * 4 * (sigmaPE 101 e101 * 100) * (sigmaPE p1 a1 * 562) *
        (sigmaPE p2 a2 * 564) * (sigmaPE p3 a3 * 566)) <
        (13 * 12) * ((5 * 101 * 563 * 565 * 567) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm4 (by omega)
    have hle2 : (13 * 12) * ((5 * 101 * 563 * 565 * 567) * Q) ≤
        2 * n * (4 * 100 * 562 * 564 * 566) := by
      have hne : 2 * n * (4 * 100 * 562 * 564 * 566) =
          (2 * 9 * 11 * (4 * 100 * 562 * 564 * 566)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 4 * 100 * 562 * 564 * 566 by norm_num)
  omega

private lemma def_ge_six_of_dvd {A S : ℕ}
    (hdef : S < 2 * A) (h12 : 12 ∣ S) (h3 : 3 ∣ A) (hodd : Odd A) :
    6 ≤ 2 * A - S := by
  rcases h12 with ⟨a, ha⟩
  rcases h3 with ⟨b, hb⟩
  rcases hodd with ⟨c, hc⟩
  omega

private lemma delta_6_or_18_of_dvd {n S : ℕ}
    (hab : 2 * n < S) (hlt : S - 2 * n < 23) (h12 : 12 ∣ S) (h3 : 3 ∣ n) (hodd : Odd n) :
    S - 2 * n = 6 ∨ S - 2 * n = 18 := by
  rcases h12 with ⟨a, ha⟩
  rcases h3 with ⟨b, hb⟩
  rcases hodd with ⟨c, hc⟩
  omega

private lemma e11_one_goodCov_A2
    {e5 e101 a1 a2 a3 p1 p2 p3 A2 n : ℕ}
    (he5 : 2 ≤ e5) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1_103 : 103 ≤ p1) (hp1_hi : p1 ≤ 562) (hp2_107 : 107 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hnd101 : ¬ 101 ∣ 9 * 5 ^ e5 * 11)
    (hnd_p1 : ¬ p1 ∣ 9 * 5 ^ e5 * 11 * 101 ^ e101)
    (hnd_p2 : ¬ p2 ∣ 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1)
    (hA2_eq : A2 = 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2)
    (hn_eq : n = A2 * p3 ^ a3) (hn_lt : n < LIMIT) :
    ∃ U4, GoodCov A2.divisors U4 ∧ 2338 * 101 * 103 * 107 ≤ U4 ∧ 2475 * U4 = 2338 * A2 := by
  have h5p : Nat.Prime 5 := by norm_num
  have h101p : Nat.Prime 101 := by norm_num
  set k5 := e5 - 2
  set k101 := e101 - 1
  have hk5_eq : 9 * 5 ^ e5 * 11 = 2475 * 5 ^ k5 := by
    have : e5 = 2 + k5 := by omega
    rw [this, pow_add]; ring
  have hk101_eq : 101 ^ e101 = 101 * 101 ^ k101 := by
    have : e101 = 1 + k101 := by omega
    rw [this, pow_add, pow_one]
  have hA2_eq' : A2 = 2475 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 * p2 ^ a2 := by
    rw [hA2_eq, hk5_eq, hk101_eq]; ring
  have hn_eq' : n = 2475 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hA2_eq']
  have hpow5 : 1 ≤ 5 ^ k5 := Nat.one_le_pow k5 5 (by norm_num)
  have hpow101 : 1 ≤ 101 ^ k101 := Nat.one_le_pow k101 101 (by norm_num)
  have hpow1 : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hpow2 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hc1 := goodCov_mul_div_prime_pow (by norm_num) h5p (by norm_num : 99 ∣ 2475)
    (by norm_num : ¬ 5 ∣ 99) base2475_goodCov win5_cov (by norm_num) k5
  have hU1_ge : 2338 ≤ 2338 * 5 ^ k5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  have hm1_pos : 0 < 2475 * 5 ^ k5 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hnd101_m1 : ¬ 101 ∣ 2475 * 5 ^ k5 := by rw [← hk5_eq]; exact hnd101
  have h2475_m1 : 2475 ∣ 2475 * 5 ^ k5 := ⟨5 ^ k5, rfl⟩
  have hc2a := goodCov_mul_prime_one_fast hm1_pos h101p hnd101_m1 h2475_m1 hc1 (by omega)
  have hm2a_pos : 0 < 2475 * 5 ^ k5 * 101 := Nat.mul_pos hm1_pos (by norm_num)
  have hU2a_ge : 2338 * 101 ≤ 2338 * 5 ^ k5 * 101 := Nat.mul_le_mul_right 101 hU1_ge
  have hc2 := goodCov_mul_div_prime_pow hm2a_pos h101p
    ⟨5 ^ k5 * 101, by ring⟩ (by norm_num : ¬ 101 ∣ 2475) hc2a
    (fun t ht1 ht2 => base2475_goodCov t ht1 (by omega)) (by omega) k101
  have hm2_pos : 0 < 2475 * 5 ^ k5 * 101 * 101 ^ k101 :=
    Nat.mul_pos hm2a_pos (Nat.pow_pos (by norm_num))
  have hU2_ge : 2338 * 101 ≤ 2338 * 5 ^ k5 * 101 * 101 ^ k101 :=
    le_trans hU2a_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have hnd_p1' : ¬ p1 ∣ 2475 * 5 ^ k5 * 101 * 101 ^ k101 := by
    have heq : 2475 * 5 ^ k5 * 101 * 101 ^ k101 = 9 * 5 ^ e5 * 11 * 101 ^ e101 := by
      rw [hk5_eq, hk101_eq]; ring
    rw [heq]; exact hnd_p1
  have hc3 := goodCov_mul_prime_pow hm2_pos hp1 hnd_p1' hc2 (by omega) a1
  have hm3_pos : 0 < 2475 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos hp1.pos)
  have hU3_ge : 2338 * 101 * 103 ≤ 2338 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 :=
    Nat.mul_le_mul hU2_ge (le_trans hp1_103 hpow1)
  have hnd_p2' : ¬ p2 ∣ 2475 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 := by
    have heq : 2475 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 =
        9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 := by
      rw [hk5_eq, hk101_eq]; ring
    rw [heq]; exact hnd_p2
  refine ⟨2338 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 * p2 ^ a2, ?_, ?_, ?_⟩
  · rw [hA2_eq']
    by_cases ha2_one : a2 = 1
    · have hp2_hi : p2 ≤ 6233000 := by
        by_contra hgt
        have h1 : 6233001 ≤ p2 := by omega
        have h2 : 6233001 ≤ p3 := by omega
        have hmul : 2475 * 1 * 101 * 1 * 103 * 6233001 * 6233001 ≤ n := by
          rw [hn_eq']
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow5) (le_refl 101)) hpow101)
            (le_trans hp1_103 hpow1)) (le_trans h1 hpow2)) (le_trans h2 hpow3)
        have hbig : LIMIT ≤ 2475 * 1 * 101 * 1 * 103 * 6233001 * 6233001 := by norm_num [LIMIT]
        omega
      have h2475_m3 : 2475 ∣ 2475 * 5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1 :=
        ⟨5 ^ k5 * 101 * 101 ^ k101 * p1 ^ a1, by ring⟩
      have h := goodCov_mul_prime_one_fast hm3_pos hp2 hnd_p2' h2475_m3 hc3 (by omega)
      simpa [ha2_one, pow_one] using h
    · have hp2_hi : p2 ≤ 34000 := by
        by_contra hgt
        have h1 : 34001 ^ 2 ≤ p2 ^ a2 :=
          le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : 34001 ≤ p3 ^ a3 := le_trans (by omega) hpow3
        have hmul : 2475 * 1 * 101 * 1 * 103 * 34001 ^ 2 * 34001 ≤ n := by
          rw [hn_eq']
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow5) (le_refl 101)) hpow101)
            (le_trans hp1_103 hpow1)) h1) h2
        have hbig : LIMIT ≤ 2475 * 1 * 101 * 1 * 103 * 34001 ^ 2 * 34001 := by norm_num [LIMIT]
        omega
      exact goodCov_mul_prime_pow hm3_pos hp2 hnd_p2' hc3 (by omega) a2
  · exact Nat.mul_le_mul hU3_ge (le_trans hp2_107 hpow2)
  · rw [hA2_eq']; ring

private lemma e11_one_delta_lt_23
    {A2 U4 p3 a3 n : ℕ}
    (hA2_pos : 0 < A2) (hn_pos : 0 < n) (ha3 : 1 ≤ a3)
    (hp3 : p3.Prime) (hp3_109 : 109 ≤ p3)
    (hnd_p3 : ¬ p3 ∣ A2) (h2475_A2 : 2475 ∣ A2)
    (hA2_ge : 2475 * 101 * 103 * 107 ≤ A2)
    (hc4 : GoodCov A2.divisors U4)
    (hU4_ge : 2338 * 101 * 103 * 107 ≤ U4)
    (hU4_eq : 2475 * U4 = 2338 * A2)
    (hn_eq : n = A2 * p3 ^ a3) (hn_lt : n < LIMIT)
    (hsig_eq : ∑ d ∈ n.divisors, d = (∑ d ∈ A2.divisors, d) * sigmaPE p3 a3)
    (hdefA2 : ∑ d ∈ A2.divisors, d < 2 * A2)
    (h12_sigA2 : 12 ∣ ∑ d ∈ A2.divisors, d) (h3_A2 : 3 ∣ A2) (hA2_odd : Odd A2)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) (hnp : ¬ n.Pseudoperfect) :
    (∑ d ∈ n.divisors, d) - 2 * n < 23 := by
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have h54_Δ : 54 * Δ < n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 109) (by omega) hp3_109 a3
    have hmul : (∑ d ∈ n.divisors, d) * 108 < 2 * 109 * n := by
      have hlhs : (∑ d ∈ n.divisors, d) * 108 = (∑ d ∈ A2.divisors, d) * (sigmaPE p3 a3 * 108) := by
        rw [hsig_eq]; ring
      have hrhs : 2 * 109 * n = (2 * A2) * (109 * p3 ^ a3) := by
        rw [hn_eq]; ring
      rw [hlhs, hrhs]
      exact Nat.mul_lt_mul'' hdefA2 hr3
    omega
  by_contra hge
  have hlo : 23 ≤ Δ := by omega
  by_cases ha3_one : a3 = 1
  · by_cases hfast : 3 * p3 + 22 ≤ U4
    · have hc5 := goodCov_mul_prime_one_fast hA2_pos hp3 hnd_p3 h2475_A2 hc4 hfast
      have hnA2p3 : A2 * p3 = n := by rw [hn_eq, ha3_one, pow_one]
      rw [hnA2p3] at hc5
      have hDelta_le : Δ ≤ U4 * p3 := by
        have h1 : 2475 * (U4 * p3) = 2338 * n := by
          rw [← hnA2p3]; calc 2475 * (U4 * p3) = (2475 * U4) * p3 := by ring
            _ = (2338 * A2) * p3 := by rw [hU4_eq]
            _ = 2338 * (A2 * p3) := by ring
        omega
      rcases hc5 Δ hlo hDelta_le with ⟨S, hSsub, hSsum⟩
      have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
      exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)
    · have hD2_ge6 : 6 ≤ 2 * A2 - ∑ d ∈ A2.divisors, d :=
        def_ge_six_of_dvd hdefA2 h12_sigA2 h3_A2 hA2_odd
      set D2 := 2 * A2 - ∑ d ∈ A2.divisors, d
      have hsig_n1 : ∑ d ∈ n.divisors, d = (∑ d ∈ A2.divisors, d) * (p3 + 1) := by
        rw [hsig_eq, ha3_one, sigmaPE_one]
      have hn_n1 : n = A2 * p3 := by rw [hn_eq, ha3_one, pow_one]
      have hDelta_eq : Δ + D2 * p3 = ∑ d ∈ A2.divisors, d := by
        have h1 : (D2 + ∑ d ∈ A2.divisors, d) * p3 = 2 * A2 * p3 := by
          rw [show D2 + ∑ d ∈ A2.divisors, d = 2 * A2 by omega]
        have h2 : Δ + 2 * n = ∑ d ∈ n.divisors, d := by omega
        rw [hsig_n1, hn_n1] at h2
        have h3 : (∑ d ∈ A2.divisors, d) * (p3 + 1) =
            (∑ d ∈ A2.divisors, d) * p3 + ∑ d ∈ A2.divisors, d := by ring
        have h4 : (D2 + ∑ d ∈ A2.divisors, d) * p3 =
            D2 * p3 + (∑ d ∈ A2.divisors, d) * p3 := by ring
        have h5 : 2 * (A2 * p3) = 2 * A2 * p3 := by ring
        omega
      have h6p3 : 6 * p3 ≤ D2 * p3 := Nat.mul_le_mul_right p3 hD2_ge6
      have hDelta_le_U4 : Δ ≤ U4 := by omega
      rcases hasSum_mono_dvd hn_pos ⟨p3 ^ a3, hn_eq⟩ (hc4 Δ hlo hDelta_le_U4) with ⟨S, hSsub, hSsum⟩
      have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
      exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)
  · have hp3_hi : p3 ≤ 603000 := by
      by_contra hgt
      have h1 : 603001 ^ 2 ≤ p3 ^ a3 :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : 2475 * 101 * 103 * 107 * 603001 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul hA2_ge h1
      have hbig : LIMIT ≤ 2475 * 101 * 103 * 107 * 603001 ^ 2 := by norm_num [LIMIT]
      omega
    have hc5 := goodCov_mul_prime_pow hA2_pos hp3 hnd_p3 hc4 (by omega) a3
    rw [← hn_eq] at hc5
    have hDelta_le : Δ ≤ U4 * p3 ^ a3 := by
      have h1 : 2475 * (U4 * p3 ^ a3) = 2338 * n := by
        rw [hn_eq]; calc 2475 * (U4 * p3 ^ a3) = (2475 * U4) * p3 ^ a3 := by ring
          _ = (2338 * A2) * p3 ^ a3 := by rw [hU4_eq]
          _ = 2338 * (A2 * p3 ^ a3) := by ring
      omega
    rcases hc5 Δ hlo hDelta_le with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
    exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)

private lemma close_e11_one
    {e5 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_103 : 103 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq0 : n = 9 * 5 ^ e5 * 11 ^ 1 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp2_107 : 107 ≤ p2 := p2_ge_107 hp2 hodd2 hp1_103 hp12
  have hp3_109 : 109 ≤ p3 := by omega
  have hn_eq : n = 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    simpa [pow_one] using hn_eq0
  have h5p : Nat.Prime 5 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  have h101p : Nat.Prime 101 := by norm_num
  have hcop5 : Nat.Coprime 9 (5 ^ e5) := (coprime_of_prime_gt h5p (by norm_num)).pow_right e5
  have hnd11 : ¬ 11 ∣ 9 * 5 ^ e5 := by
    intro hd
    rcases h11p.dvd_mul.mp hd with h1 | h2
    · have : 9 % 11 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h11p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop11 : Nat.Coprime (9 * 5 ^ e5) 11 := coprime_of_prime_gt h11p hnd11
  have hnd101 : ¬ 101 ∣ 9 * 5 ^ e5 * 11 := by
    intro hd
    rcases h101p.dvd_mul.mp hd with h1 | h2
    · rcases h101p.dvd_mul.mp h1 with h9 | h5
      · have : 9 % 101 ≠ 0 := by norm_num
        exact this (Nat.mod_eq_zero_of_dvd h9)
      · have := h101p.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  have hcop101 : Nat.Coprime (9 * 5 ^ e5 * 11) (101 ^ e101) :=
    (coprime_of_prime_gt h101p hnd101).pow_right e101
  have hnd_p1 : ¬ p1 ∣ 9 * 5 ^ e5 * 11 * 101 ^ e101 := by
    simpa [pow_one] using not_dvd_prefix_9 (e5 := e5) (e11 := 1) (e101 := e101) hp1 hp1_103
  have hcop1 : Nat.Coprime (9 * 5 ^ e5 * 11 * 101 ^ e101) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 hnd_p1).pow_right a1
  have hnd_p2 : ¬ p2 ∣ 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_prefix_9 (e5 := e5) (e11 := 1) (e101 := e101) hp2 (by omega) (by simpa [pow_one] using h1)
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime (9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 hnd_p2).pow_right a2
  have hnd_p3 : ¬ p3 ∣ 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_prefix_9 (e5 := e5) (e11 := 1) (e101 := e101) hp3 (by omega) (by simpa [pow_one] using h1')
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime (9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hnd_p3).pow_right a3
  have hsig9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide
  have hsig11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by decide
  set A2 := 9 * 5 ^ e5 * 11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2
  have hsigA2 : ∑ d ∈ A2.divisors, d =
      13 * sigmaPE 5 e5 * 12 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]
    rw [sum_divisors_mul_coprime hcop2, sum_divisors_mul_coprime hcop1,
      sum_divisors_mul_coprime hcop101, sum_divisors_mul_coprime hcop11,
      sum_divisors_mul_coprime hcop5, hsig9, hsig11,
      sum_divisors_prime_pow_eq_sigmaPE h5p e5,
      sum_divisors_prime_pow_eq_sigmaPE h101p e101,
      sum_divisors_prime_pow_eq_sigmaPE hp1 a1,
      sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_split : ∑ d ∈ n.divisors, d = (∑ d ∈ A2.divisors, d) * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * 12 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hsig_split, hsigA2]
  have hA2_pos : 0 < A2 := by
    dsimp only [A2]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
      (Nat.pow_pos (by norm_num))) (by norm_num)) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos hp1.pos)) (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hA2_prop : A2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
    rw [hn_eq]
    exact lt_mul_of_one_lt_right hA2_pos hgt1
  have hdefA2 : ∑ d ∈ A2.divisors, d < 2 * A2 := by
    have h1 : ∑ d ∈ A2.properDivisors, d < A2 := hdef A2 hA2_prop
    have h2 : ∑ d ∈ A2.properDivisors, d + A2 = ∑ d ∈ A2.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A2)).symm
    omega
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  have hp1_hi : p1 ≤ 562 := p1_le_562_e11_1 hp12 hp23 hn_eq hsig_eq hab
  rcases e11_one_goodCov_A2 he5 he101 ha1 ha2 ha3 hp1 hp2 hp1_103 hp1_hi hp2_107 hp23
      hnd101 hnd_p1 hnd_p2 rfl hn_eq hn_lt with ⟨U4, hc4, hU4_ge, hU4_eq⟩
  have h2475_A2 : 2475 ∣ A2 := by
    have h5d : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5
    rcases h5d with ⟨q, hq⟩
    refine ⟨q * 101 ^ e101 * p1 ^ a1 * p2 ^ a2, ?_⟩
    dsimp only [A2]; rw [hq]; ring
  have hA2_ge : 2475 * 101 * 103 * 107 ≤ A2 := by
    have h5le : 25 ≤ 5 ^ e5 := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
    have h101le : 101 ≤ 101 ^ e101 := base_le_pow (by norm_num) he101
    have hp1le : 103 ≤ p1 ^ a1 := le_trans hp1_103 (base_le_pow (by omega) ha1)
    have hp2le : 107 ≤ p2 ^ a2 := le_trans hp2_107 (base_le_pow (by omega) ha2)
    have h1 : 9 * 25 * 11 * 101 * 103 * 107 ≤ A2 := by
      dsimp only [A2]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 11
        (Nat.mul_le_mul_left 9 h5le)) h101le) hp1le) hp2le
    simpa [show 9 * 25 * 11 * 101 * 103 * 107 = 2475 * 101 * 103 * 107 by norm_num] using h1
  have h12_sigA2 : 12 ∣ ∑ d ∈ A2.divisors, d := by
    rw [hsigA2]
    exact ⟨13 * sigmaPE 5 e5 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have h3_A2 : 3 ∣ A2 := dvd_trans (by norm_num : 3 ∣ 2475) h2475_A2
  have hA2_odd : Odd A2 := by
    dsimp only [A2]
    exact ((((((by decide : Odd 9).mul (Odd.pow (by decide : Odd 5))).mul
      (by decide : Odd 11)).mul (Odd.pow (by decide : Odd 101))).mul
      (Odd.pow hodd1)).mul (Odd.pow hodd2))
  have hDelta_lt : (∑ d ∈ n.divisors, d) - 2 * n < 23 :=
    e11_one_delta_lt_23 hA2_pos hn_pos ha3 hp3 hp3_109 hnd_p3 h2475_A2 hA2_ge
      hc4 hU4_ge hU4_eq hn_eq hn_lt hsig_split hdefA2 h12_sigA2 h3_A2 hA2_odd hab hw.2
  have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_split]; exact dvd_mul_of_dvd_left h12_sigA2 _
  have hdvd2475 : 2475 ∣ n := dvd_trans h2475_A2 ⟨p3 ^ a3, hn_eq⟩
  have h3_n : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 2475) hdvd2475
  have hn_odd : Odd n := by
    rw [hn_eq]; exact hA2_odd.mul (Odd.pow hodd3)
  have hDelta_6_18 : (∑ d ∈ n.divisors, d) - 2 * n = 6 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 18 :=
    delta_6_or_18_of_dvd hab hDelta_lt h12_sig h3_n hn_odd
  have h2475_le : 2475 ≤ n := Nat.le_of_dvd hn_pos hdvd2475
  rcases hasSum_mono_dvd hn_pos hdvd2475 (seed8_small_cov_2475 ((∑ d ∈ n.divisors, d) - 2 * n) (by omega)) with
    ⟨S, hSsub, hSsum⟩
  have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
  exact hw.2 (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)

/- ### Part 4: Branch 2 (`2 ≤ e11`) — Symbolic reduction to `e5 = 2`, `169 ≤ p1 ≤ 592`, `Δ ∈ {2, 22}`, `(e11, e101) ∈ {(2,2), (6,2)}` -/

private lemma e5_eq_two
    {e5 e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (_ha2 : 1 ≤ a2) (_ha3 : 1 ≤ a3)
    (hp1_lo : 103 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    e5 = 2 := by
  by_contra hne
  have he5_3 : 3 ≤ e5 := by omega
  set d : ℕ := 13748625
  have hd_eq : d = 3 ^ 2 * 5 ^ 3 * 11 ^ 2 * 101 ^ 1 := by norm_num [d]
  have hd_dvd : d ∣ n := by
    have h5d : 5 ^ 3 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_3
    have h11d : 11 ^ 2 ∣ 11 ^ e11 := Nat.pow_dvd_pow 11 he11
    have h101d : 101 ^ 1 ∣ 101 ^ e101 := Nat.pow_dvd_pow 101 he101
    rcases h5d with ⟨q5, hq5⟩
    rcases h11d with ⟨q11, hq11⟩
    rcases h101d with ⟨q101, hq101⟩
    refine ⟨q5 * q11 * q101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, ?_⟩
    rw [hn_eq, hq5, hq11, hq101, hd_eq]
    ring
  have hd_lt : d < n := by
    have h5le : 5 ^ 3 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5_3
    have h11le : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
    have h101le : 101 ≤ 101 ^ e101 := base_le_pow (by norm_num) he101
    have hp1le : 103 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
    have hp2le : 1 ≤ p2 ^ a2 := Nat.one_le_pow a2 p2 (by omega)
    have hp3le : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
    have hmul : 9 * 5 ^ 3 * 11 ^ 2 * 101 * 103 * 1 * 1 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5le) h11le) h101le) hp1le) hp2le) hp3le
    have hbig : d < 9 * 5 ^ 3 * 11 ^ 2 * 101 * 103 * 1 * 1 := by norm_num [d]
    omega
  have hd_prop : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have hsig_d : ∑ x ∈ d.divisors, x = 27511848 := by
    rw [hd_eq,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2 * 5 ^ 3 * 11 ^ 2) (101 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2 * 5 ^ 3) (11 ^ 2)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2) (5 ^ 3)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 3,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1]
    decide
  have h1 : ∑ x ∈ d.properDivisors, x < d := hdef d hd_prop
  have h2 : ∑ x ∈ d.properDivisors, x + d = ∑ x ∈ d.divisors, x :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)).symm
  rw [hsig_d] at h2
  dsimp only [d] at h1 h2
  omega

private lemma p1_ge_169
    {e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (_ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp1_103 : 103 ≤ p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    169 ≤ p1 := by
  set d : ℕ := 2749725 * p1
  have h2749_eq : (2749725 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 101 ^ 1 := by norm_num
  have hd_dvd : d ∣ n := by
    have h11d : 11 ^ 2 ∣ 11 ^ e11 := Nat.pow_dvd_pow 11 he11
    have h101d : 101 ^ 1 ∣ 101 ^ e101 := Nat.pow_dvd_pow 101 he101
    have hp1d : p1 ^ 1 ∣ p1 ^ a1 := Nat.pow_dvd_pow p1 ha1
    rcases h11d with ⟨q11, hq11⟩
    rcases h101d with ⟨q101, hq101⟩
    rcases hp1d with ⟨qp1, hqp1⟩
    refine ⟨q11 * q101 * qp1 * p2 ^ a2 * p3 ^ a3, ?_⟩
    rw [hn_eq, hq11, hq101, hqp1]
    dsimp only [d]; ring
  have hd_lt : d < n := by
    have h11le : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
    have h101le : 101 ≤ 101 ^ e101 := base_le_pow (by norm_num) he101
    have hp1le : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
    have hp2le : 105 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have hp3le : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
    have hmul : 225 * 11 ^ 2 * 101 * p1 * 105 * 1 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 225 h11le) h101le) hp1le) hp2le) hp3le
    have hrew : 225 * 11 ^ 2 * 101 * p1 * 105 * 1 = d * 105 := by dsimp only [d]; ring
    have hd_pos : 0 < d := by dsimp only [d]; omega
    omega
  have hd_prop : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have hcop : Nat.Coprime 2749725 p1 := by
    refine (hp1.coprime_iff_not_dvd.mpr ?_).symm
    intro hdv
    rw [h2749_eq] at hdv
    rcases hp1.dvd_mul.mp hdv with h1 | h101
    · rcases hp1.dvd_mul.mp h1 with h2 | h11
      · rcases hp1.dvd_mul.mp h2 with h3 | h5
        · have := hp1.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp1.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp1.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp1.dvd_of_dvd_pow h101; have := Nat.le_of_dvd (by norm_num) this; omega
  have hsig_2749 : ∑ x ∈ (2749725 : ℕ).divisors, x = 5467098 := by
    rw [h2749_eq,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ 2) (101 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2 * 5 ^ 2) (11 ^ 2)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1]
    decide
  have hsig_p1 : ∑ x ∈ p1.divisors, x = p1 + 1 := by
    simpa [pow_one, sigmaPE_one] using sum_divisors_prime_pow_eq_sigmaPE hp1 1
  have hsig_d : ∑ x ∈ d.divisors, x = 5467098 * (p1 + 1) := by
    dsimp only [d]
    rw [sum_divisors_mul_coprime hcop, hsig_2749, hsig_p1]
  have h1 : ∑ x ∈ d.properDivisors, x < d := hdef d hd_prop
  have h2 : ∑ x ∈ d.properDivisors, x + d = ∑ x ∈ d.divisors, x :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)).symm
  rw [hsig_d] at h2
  dsimp only [d] at h1 h2
  omega

private lemma p1_le_592
    {e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 592 := by
  by_contra hgt
  have hp1_ge : 593 ≤ p1 := by omega
  have hr11 := sigmaPE_ratio_lt_of_ge (p := 11) (c := 11) (by omega) (le_refl 11) e11
  have hr101 := sigmaPE_ratio_lt_of_ge (p := 101) (c := 101) (by omega) (le_refl 101) e101
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 593) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 595) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 597) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hr11 hr101
  have hm2 := Nat.mul_lt_mul'' hm1 hrp1
  have hm3 := Nat.mul_lt_mul'' hm2 hrp2
  have hm4 := Nat.mul_lt_mul'' hm3 hrp3
  have hconst : 403 * (11 * 101 * 593 * 595 * 597) ≤
      2 * 225 * (10 * 100 * 592 * 594 * 596) := by norm_num
  set Q := 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (10 * 100 * 592 * 594 * 596) <
      2 * n * (10 * 100 * 592 * 594 * 596) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (10 * 100 * 592 * 594 * 596) =
        403 * (sigmaPE 11 e11 * 10 * (sigmaPE 101 e101 * 100) * (sigmaPE p1 a1 * 592) *
          (sigmaPE p2 a2 * 594) * (sigmaPE p3 a3 * 596)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 11 * 11 ^ e11 * (101 * 101 ^ e101) * (593 * p1 ^ a1) *
        (595 * p2 ^ a2) * (597 * p3 ^ a3) =
        (11 * 101 * 593 * 595 * 597) * Q := by
      dsimp only [Q]; ring
    have hlt1 : 403 * (sigmaPE 11 e11 * 10 * (sigmaPE 101 e101 * 100) * (sigmaPE p1 a1 * 592) *
        (sigmaPE p2 a2 * 594) * (sigmaPE p3 a3 * 596)) <
        403 * ((11 * 101 * 593 * 595 * 597) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm4 (by omega)
    have hle2 : 403 * ((11 * 101 * 593 * 595 * 597) * Q) ≤
        2 * n * (10 * 100 * 592 * 594 * 596) := by
      have hne : 2 * n * (10 * 100 * 592 * 594 * 596) =
          (2 * 225 * (10 * 100 * 592 * 594 * 596)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 10 * 100 * 592 * 594 * 596 by norm_num)
  omega

private lemma not_dvd_prefix_225 {p e11 e101 : ℕ} (hp : p.Prime) (hlo : 103 ≤ p) :
    ¬ p ∣ 225 * 11 ^ e11 * 101 ^ e101 := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h101
  · rcases hp.dvd_mul.mp h1 with h225 | h11
    · have h225' : p ∣ 3 ^ 2 * 5 ^ 2 := by simpa [show 225 = 3 ^ 2 * 5 ^ 2 by norm_num] using h225
      rcases hp.dvd_mul.mp h225' with h3 | h5
      · have := hp.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h101; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma partA_goodCov
    {e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 169 ≤ p1) (hp1_hi : p1 ≤ 592)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 27225 * U = 26351 * n := by
  set k11 := e11 - 2
  have hk11_eq : 225 * 11 ^ e11 = 27225 * 11 ^ k11 := by
    have : e11 = 2 + k11 := by omega
    rw [this, pow_add]
    ring
  have h11p : Nat.Prime 11 := by norm_num
  have h101p : Nat.Prime 101 := by norm_num
  have hpow11 : 1 ≤ 11 ^ k11 := Nat.one_le_pow k11 11 (by norm_num)
  have hpow101 : 101 ≤ 101 ^ e101 := base_le_pow (by omega) he101
  have hpow1 : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hpow2 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hn_eq' : n = 27225 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk11_eq]
  have hp2_hi : p2 ≤ 1470000 := by
    by_contra hgt
    have h1 : 1470001 ≤ p2 := by omega
    have h2 : 1470001 ≤ p3 := by omega
    have hmul : 27225 * 1 * 101 * 169 * 1470001 * 1470001 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow11) hpow101) (le_trans hp1_lo hpow1))
        (le_trans h1 hpow2)) (le_trans h2 hpow3)
    have hbig : LIMIT ≤ 27225 * 1 * 101 * 169 * 1470001 * 1470001 := by norm_num [LIMIT]
    omega
  have hc1 := goodCov_mul_div_prime_pow (by norm_num) h11p (by norm_num : 225 ∣ 27225)
    (by norm_num : ¬ 11 ∣ 225) base27225_goodCov win11_cov (by norm_num) k11
  have hU1_ge : 26351 ≤ 26351 * 11 ^ k11 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  have hnd101 : ¬ 101 ∣ 27225 * 11 ^ k11 := by
    intro hd
    rcases h101p.dvd_mul.mp hd with h1 | h2
    · have : 27225 % 101 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h101p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hm1_pos : 0 < 27225 * 11 ^ k11 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hc2 := goodCov_mul_prime_pow hm1_pos h101p hnd101 hc1 (by omega) e101
  have hU2_ge : 26351 * 101 ≤ 26351 * 11 ^ k11 * 101 ^ e101 :=
    Nat.mul_le_mul hU1_ge hpow101
  have hnd_p1 : ¬ p1 ∣ 27225 * 11 ^ k11 * 101 ^ e101 := by
    rw [← hk11_eq]; exact not_dvd_prefix_225 hp1 (by omega)
  have hm2_pos : 0 < 27225 * 11 ^ k11 * 101 ^ e101 :=
    Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hc3 := goodCov_mul_prime_pow hm2_pos hp1 hnd_p1 hc2 (by omega) a1
  have hU3_ge : 26351 * 101 * 169 ≤ 26351 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 :=
    Nat.mul_le_mul hU2_ge (le_trans hp1_lo hpow1)
  have hnd_p2 : ¬ p2 ∣ 27225 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · rw [← hk11_eq] at h1; exact not_dvd_prefix_225 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hm3_pos : 0 < 27225 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos hp1.pos)
  have hc4 := goodCov_mul_prime_pow hm3_pos hp2 hnd_p2 hc3 (by omega) a2
  have hU4_ge : 26351 * 101 * 169 * 171 ≤ 26351 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU3_ge (le_trans (by omega) hpow2)
  have hnd_p3 : ¬ p3 ∣ 27225 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · rw [← hk11_eq] at h1'; exact not_dvd_prefix_225 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hm4_pos : 0 < 27225 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos hp2.pos)
  by_cases ha3_one : a3 = 1
  · have hp3_hi : p3 ≤ 12600000000 := by
      by_contra hgt
      have h1 : 12600000001 ≤ p3 := by omega
      have hmul : 27225 * 1 * 101 * 169 * 171 * 12600000001 ≤ n := by
        rw [hn_eq']
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ hpow11) hpow101) (le_trans hp1_lo hpow1))
          (le_trans (by omega) hpow2)) (le_trans h1 hpow3)
      have hbig : LIMIT ≤ 27225 * 1 * 101 * 169 * 171 * 12600000001 := by norm_num [LIMIT]
      omega
    have h2475_dvd : 2475 ∣ 27225 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 :=
      ⟨11 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2, by ring⟩
    have hc5 := goodCov_mul_prime_one_fast hm4_pos hp3 hnd_p3 h2475_dvd hc4 (by omega)
    refine ⟨26351 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3, ?_, ?_⟩
    · simpa [hn_eq', ha3_one, pow_one] using hc5
    · rw [hn_eq', ha3_one, pow_one]; ring
  · have hp3_hi : p3 ≤ 113000 := by
      by_contra hgt
      have h1 : 113001 ^ 2 ≤ p3 ^ a3 :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : 27225 * 1 * 101 * 169 * 171 * 113001 ^ 2 ≤ n := by
        rw [hn_eq']
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ hpow11) hpow101) (le_trans hp1_lo hpow1))
          (le_trans (by omega) hpow2)) h1
      have hbig : LIMIT ≤ 27225 * 1 * 101 * 169 * 171 * 113001 ^ 2 := by norm_num [LIMIT]
      omega
    have hc5 := goodCov_mul_prime_pow hm4_pos hp3 hnd_p3 hc4 (by omega) a3
    refine ⟨26351 * 11 ^ k11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, ?_, ?_⟩
    · simpa [hn_eq'] using hc5
    · rw [hn_eq']; ring

private lemma partA_delta_lt_23
    {e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 169 ≤ p1) (hp1_hi : p1 ≤ 592) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hnp : ¬ n.Pseudoperfect)
    (hdefA : 403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2)) :
    (∑ d ∈ n.divisors, d) - 2 * n < 23 := by
  rcases partA_goodCov he11 he101 ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp1_hi hp12 hp23 hn_eq hn_lt with
    ⟨U, hUcov, hUeq⟩
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hge
  have hlo : 23 ≤ Δ := by omega
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 173) (by omega) (by omega) a3
  have hmul : (∑ d ∈ n.divisors, d) * 172 < 2 * 173 * n := by
    have hlhs : (∑ d ∈ n.divisors, d) * 172 =
        (403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2) *
        (sigmaPE p3 a3 * 172) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 173 * n =
        (2 * (225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2)) * (173 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le_U : Δ ≤ U := by
    have h1 : 86 * Δ < n := by omega
    have h2 : 27225 * Δ ≤ 26351 * n := by omega
    omega
  have hDelta_lt_n : Δ < n := by omega
  rcases hUcov Δ hlo hDelta_le_U with ⟨S, hSsub, hSsum⟩
  have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
  exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)

private lemma partA_two_dvd_sig
    {e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 169 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) :
    2 ∣ ∑ d ∈ n.divisors, d := by
  have hsome_odd : Odd e11 ∨ Odd e101 ∨ Odd a1 ∨ Odd a2 ∨ Odd a3 := by
    by_contra hnone
    have he101_2 : 2 ≤ e101 := by
      have : e101 % 2 = 0 := by
        by_contra hmod
        exact hnone (Or.inr (Or.inl ⟨e101 / 2, by omega⟩))
      omega
    have ha1_2 : 2 ≤ a1 := by
      have : a1 % 2 = 0 := by
        by_contra hmod
        exact hnone (Or.inr (Or.inr (Or.inl ⟨a1 / 2, by omega⟩)))
      omega
    have ha2_2 : 2 ≤ a2 := by
      have : a2 % 2 = 0 := by
        by_contra hmod
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inl ⟨a2 / 2, by omega⟩))))
      omega
    have ha3_2 : 2 ≤ a3 := by
      have : a3 % 2 = 0 := by
        by_contra hmod
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨a3 / 2, by omega⟩))))
      omega
    have h11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
    have h101 : 101 ^ 2 ≤ 101 ^ e101 := Nat.pow_le_pow_right (by norm_num) he101_2
    have h1 : 169 ^ 2 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) ha1_2)
    have h2 : 171 ^ 2 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) ha2_2)
    have h3 : 173 ^ 2 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) ha3_2)
    have hmul : 225 * 11 ^ 2 * 101 ^ 2 * 169 ^ 2 * 171 ^ 2 * 173 ^ 2 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h11) h101) h1) h2) h3
    have hbig : LIMIT ≤ 225 * 11 ^ 2 * 101 ^ 2 * 169 ^ 2 * 171 ^ 2 * 173 ^ 2 := by norm_num [LIMIT]
    omega
  rw [hsig_eq]
  rcases hsome_odd with h | h | h | h | h
  · rcases two_dvd_sigmaPE_of_odd (⟨5, by norm_num⟩ : Odd 11) h with ⟨q, hq⟩
    exact ⟨403 * q * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hq]; ring⟩
  · rcases two_dvd_sigmaPE_of_odd (⟨50, by norm_num⟩ : Odd 101) h with ⟨q, hq⟩
    exact ⟨403 * sigmaPE 11 e11 * q * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hq]; ring⟩
  · rcases two_dvd_sigmaPE_of_odd hodd1 h with ⟨q, hq⟩
    exact ⟨403 * sigmaPE 11 e11 * sigmaPE 101 e101 * q * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hq]; ring⟩
  · rcases two_dvd_sigmaPE_of_odd hodd2 h with ⟨q, hq⟩
    exact ⟨403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * q * sigmaPE p3 a3, by rw [hq]; ring⟩
  · rcases two_dvd_sigmaPE_of_odd hodd3 h with ⟨q, hq⟩
    exact ⟨403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * q, by rw [hq]; ring⟩

private lemma partA_delta_2_22
    {n : ℕ} (hn_pos : 0 < n) (hdvd2475 : 2475 ∣ n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) (hnp : ¬ n.Pseudoperfect)
    (hDelta_lt : (∑ d ∈ n.divisors, d) - 2 * n < 23)
    (h2_dvd : 2 ∣ ∑ d ∈ n.divisors, d) :
    (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 22 := by
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have h2475_le : 2475 ≤ n := Nat.le_of_dvd hn_pos hdvd2475
  have hDelta_even : Δ % 2 = 0 := by
    rcases h2_dvd with ⟨q, hq⟩
    omega
  by_contra hneither
  rcases hasSum_mono_dvd hn_pos hdvd2475 (seed8_small_cov_2475 Δ (by omega)) with
    ⟨S, hSsub, hSsum⟩
  have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
  exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)

private lemma partA_e11_e101
    {e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_lo : 169 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d) (hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d) :
    (e11 = 2 ∧ e101 = 2) ∨ (e11 = 6 ∧ e101 = 2) := by
  have hpow11_2 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
  have hpow101 : 101 ≤ 101 ^ e101 := base_le_pow (by omega) he101
  have hpow1 : 169 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 171 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
  have hpow3 : 173 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
  have he11_le : e11 ≤ 9 := by
    by_contra hgt
    have h10 : 11 ^ 10 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 225 * 11 ^ 10 * 101 * 169 * 171 * 173 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h10) hpow101) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 225 * 11 ^ 10 * 101 * 169 * 171 * 173 := by norm_num [LIMIT]
    omega
  have he101_le : e101 ≤ 4 := by
    by_contra hgt
    have h5 : 101 ^ 5 ≤ 101 ^ e101 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 225 * 11 ^ 2 * 101 ^ 5 * 169 * 171 * 173 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow11_2) h5) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 225 * 11 ^ 2 * 101 ^ 5 * 169 * 171 * 173 := by norm_num [LIMIT]
    omega
  have he101_eq : e101 = 2 := by
    have hall : e101 = 1 ∨ e101 = 2 ∨ e101 = 3 ∨ e101 = 4 := by omega
    rcases hall with h | h | h | h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 101 1 = 3 * 34 := by decide
      rw [hd]; exact ⟨403 * sigmaPE 11 e11 * 34 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 101 3 = 3 * 346868 := by decide
      rw [hd]; exact ⟨403 * sigmaPE 11 e11 * 346868 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 101 4 = 5 * 21020201 := by decide
      rw [hd]; exact ⟨403 * sigmaPE 11 e11 * 21020201 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have he11_cases : e11 = 2 ∨ e11 = 6 ∨ e11 = 8 := by
    have hall : e11 = 2 ∨ e11 = 3 ∨ e11 = 4 ∨ e11 = 5 ∨ e11 = 6 ∨ e11 = 7 ∨ e11 = 8 ∨ e11 = 9 := by omega
    rcases hall with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 3 = 3 * 488 := by decide
      rw [hd]; exact ⟨403 * 488 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 11 4 = 5 * 3221 := by decide
      rw [hd]; exact ⟨403 * 3221 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 5 = 3 * 59052 := by decide
      rw [hd]; exact ⟨403 * 59052 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr (Or.inl h)
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 7 = 3 * 7145296 := by decide
      rw [hd]; exact ⟨403 * 7145296 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr (Or.inr h)
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 9 = 3 * 864580820 := by decide
      rw [hd]; exact ⟨403 * 864580820 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  rcases he11_cases with h11 | h11 | h11
  · exact Or.inl ⟨h11, he101_eq⟩
  · exact Or.inr ⟨h11, he101_eq⟩
  · exfalso
    have hmul : 225 * 11 ^ 8 * 101 ^ 2 * 169 * 171 * 173 ≤ n := by
      rw [hn_eq, h11, he101_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 225 * 11 ^ 8 * 101 ^ 2 * 169 * 171 * 173 := by norm_num [LIMIT]
    omega

/- ### Part 5: Part B — Blocked odd `p2` iteration, general `a3 ≥ 2` solver, and 5 compact `decide +kernel` shards -/

private lemma p2_ge_of_deficient
    {A1 S1 p2 a2 : ℕ}
    (hp2_pos : 0 < p2) (ha2 : 1 ≤ a2) (hdef1 : S1 < 2 * A1)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2)) :
    S1 / (2 * A1 - S1) + 1 ≤ p2 := by
  set D1 := 2 * A1 - S1
  have hD1_pos : 0 < D1 := by omega
  have hpow_pos : 0 < p2 ^ (a2 - 1) := Nat.pow_pos hp2_pos
  have h1 : S1 * ((p2 + 1) * p2 ^ (a2 - 1)) ≤ S1 * sigmaPE p2 a2 :=
    Nat.mul_le_mul_left S1 (add_one_mul_pow_le_sigmaPE ha2)
  have h2 : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by
    have : a2 = (a2 - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3 : (S1 * (p2 + 1)) * p2 ^ (a2 - 1) < (2 * A1 * p2) * p2 ^ (a2 - 1) := by
    have hl : (S1 * (p2 + 1)) * p2 ^ (a2 - 1) = S1 * ((p2 + 1) * p2 ^ (a2 - 1)) := by ring
    have hr : (2 * A1 * p2) * p2 ^ (a2 - 1) = 2 * (A1 * p2 ^ a2) := by rw [h2]; ring
    omega
  have h4 : S1 * (p2 + 1) < 2 * A1 * p2 := Nat.lt_of_mul_lt_mul_right h3
  have h5 : S1 < D1 * p2 := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    rw [hsplit] at h4
    nlinarith
  have hdm : D1 * (S1 / D1) + S1 % D1 = S1 := Nat.div_add_mod S1 D1
  by_contra hlt
  have hmul : D1 * p2 ≤ D1 * (S1 / D1) := Nat.mul_le_mul_left D1 (by omega)
  omega

private lemma p2_le_of_abundant
    {A1 S1 p2 p3 a2 a3 : ℕ}
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : S1 < 2 * A1)
    (hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 ≤ 2 * S1 / (2 * A1 - S1) + 1 := by
  set D1 := 2 * A1 - S1
  have hD1_pos : 0 < D1 := by omega
  have hr2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := p2) (by omega) (le_refl p2) a2
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := p2 + 2) (by omega) hp23 a3
  have hm := Nat.mul_lt_mul'' hr2 hr3
  have hS1_pos : 0 < S1 := by
    by_contra h0
    have : S1 = 0 := by omega
    rw [this] at hab; simp at hab
  have h1 : 2 * (A1 * p2 ^ a2 * p3 ^ a3) * ((p2 - 1) * (p2 + 1)) <
      S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) :=
    Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
  have h2 : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) <
      S1 * (p2 * p2 ^ a2 * ((p2 + 2) * p3 ^ a3)) := by
    have hlhs : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) =
        S1 * (sigmaPE p2 a2 * (p2 - 1) * (sigmaPE p3 a3 * (p2 + 1))) := by ring
    rw [hlhs]
    exact Nat.mul_lt_mul_of_pos_left hm hS1_pos
  have h3 : 2 * A1 * ((p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) <
      S1 * (p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by
    have ha : 2 * (A1 * p2 ^ a2 * p3 ^ a3) * ((p2 - 1) * (p2 + 1)) =
        2 * A1 * ((p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) := by ring
    have hb : S1 * (p2 * p2 ^ a2 * ((p2 + 2) * p3 ^ a3)) =
        S1 * (p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
    omega
  have h4 : 2 * A1 * ((p2 - 1) * (p2 + 1)) < S1 * (p2 * (p2 + 2)) :=
    Nat.lt_of_mul_lt_mul_right h3
  have h5 : D1 * (p2 - 1) * (p2 + 1) < 2 * S1 * (p2 + 1) := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    have hdiff : p2 * (p2 + 2) = (p2 - 1) * (p2 + 1) + (2 * p2 + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p2)
      simp only [add_tsub_cancel_left]
      ring
    rw [hsplit, hdiff] at h4
    nlinarith
  have h6 : D1 * (p2 - 1) < 2 * S1 := Nat.lt_of_mul_lt_mul_right h5
  have hdm : D1 * (2 * S1 / D1) + (2 * S1) % D1 = 2 * S1 := Nat.div_add_mod (2 * S1) D1
  have hrm : (2 * S1) % D1 < D1 := Nat.mod_lt (2 * S1) hD1_pos
  by_contra hgt
  have hmul : D1 * (2 * S1 / D1 + 1) ≤ D1 * (p2 - 1) := Nat.mul_le_mul_left D1 (by omega)
  have hmul' : D1 * (2 * S1 / D1 + 1) = D1 * (2 * S1 / D1) + D1 := by ring
  omega

private lemma p3_eq_div_add_one {D S2 p3 a3 Δ : ℕ}
    (hD : 0 < D) (hp3 : 2 ≤ p3) (ha3 : 2 ≤ a3) (hΔ : Δ < S2)
    (heq : D * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1)) :
    p3 = S2 / D + 1 := by
  have hp3_pos : 0 < p3 := by omega
  have h1 : S2 < D * p3 := by
    set k := a3 - 2
    have ha3_eq : a3 = k + 2 := by omega
    have ha3_sub : a3 - 1 = k + 1 := by omega
    rw [ha3_sub, ha3_eq] at heq
    have hsig_ge : 1 + p3 ^ (k + 1) ≤ sigmaPE p3 (k + 1) := by
      rw [sigmaPE]
      have := sigmaPE_pos p3 k
      omega
    have hmul : S2 * (1 + p3 ^ (k + 1)) ≤ S2 * sigmaPE p3 (k + 1) :=
      Nat.mul_le_mul_left S2 hsig_ge
    have hgt : S2 * p3 ^ (k + 1) < D * p3 ^ (k + 2) := by
      have : S2 * (1 + p3 ^ (k + 1)) = S2 + S2 * p3 ^ (k + 1) := by ring
      omega
    have hgt' : S2 * p3 ^ (k + 1) < (D * p3) * p3 ^ (k + 1) := by
      have : D * p3 ^ (k + 2) = (D * p3) * p3 ^ (k + 1) := by rw [pow_succ']; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hgt'
  have h2 : D * p3 < S2 + D := by
    have hlt_sig : sigmaPE p3 (a3 - 1) * (p3 - 1) < p3 ^ a3 := by
      have : (a3 - 1) + 1 = a3 := by omega
      simpa [this] using sigmaPE_mul_pred_lt (by omega : 1 < p3) (a3 - 1)
    have hS2_pos : 0 < S2 := by omega
    have hmul1 : D * p3 ^ a3 * (p3 - 1) ≤ S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) := by
      rw [← heq]
      exact Nat.mul_le_mul_right _ (by omega)
    have hmul2 : S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) < S2 * p3 ^ a3 := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hlt_sig hS2_pos
    have hmul3 : D * (p3 - 1) * p3 ^ a3 < S2 * p3 ^ a3 := by
      have hcomm : D * (p3 - 1) * p3 ^ a3 = D * p3 ^ a3 * (p3 - 1) := by ring
      rw [hcomm]
      exact lt_of_le_of_lt hmul1 hmul2
    have hlt_d : D * (p3 - 1) < S2 := Nat.lt_of_mul_lt_mul_right hmul3
    have : D * (p3 - 1) + D = D * p3 := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p3)]
    omega
  have hdm : D * (S2 / D) + S2 % D = S2 := Nat.div_add_mod S2 D
  have hrm : S2 % D < D := Nat.mod_lt S2 hD
  have hgt : S2 / D < p3 := by
    by_contra hle
    have hmul : D * p3 ≤ D * (S2 / D) := Nat.mul_le_mul_left D (by omega)
    omega
  have hle : p3 ≤ S2 / D + 1 := by
    by_contra hgt'
    have hmul : D * (S2 / D + 2) ≤ D * p3 := Nat.mul_le_mul_left D (by omega)
    have hmul' : D * (S2 / D + 2) = D * (S2 / D) + 2 * D := by ring
    omega
  omega

private def smallPrimes23 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

private def notDiv23 (p : ℕ) : Bool :=
  smallPrimes23.all (fun q => p % q != 0)

private lemma notDiv23_of_prime {p : ℕ} (hp : p.Prime) (hlo : 169 ≤ p) :
    notDiv23 p = true := by
  unfold notDiv23
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 23 := by
    have hall : smallPrimes23.all (fun x => decide (2 ≤ x ∧ x ≤ 23)) = true := by decide
    have h1 := List.all_eq_true.mp hall q hq
    simpa [decide_eq_true_eq] using h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private def candsStep2 (start : ℕ) (pred : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let p := start + 2 * k
    if pred p then p :: candsStep2 start pred k else candsStep2 start pred k

private lemma mem_candsStep2 {start : ℕ} {pred : ℕ → Bool} {n p : ℕ}
    (hlo : start ≤ p) (hhi : p < start + 2 * n) (hmod : (p - start) % 2 = 0)
    (hpred : pred p = true) :
    p ∈ candsStep2 start pred n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [candsStep2]
    by_cases hlt : p < start + 2 * k
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact ih hlt
    · have heq : p = start + 2 * k := by omega
      subst heq
      simp [hpred]

private def checkDelta1 (A2 S2 D2 p2 delta : ℕ) : Bool :=
  if (S2 - delta) % D2 != 0 then true
  else
    let p3 := (S2 - delta) / D2
    !(p2 < p3 && A2 * p3 < LIMIT)

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta1 A2 S2 D2 p2 2 && checkDelta1 A2 S2 D2 p2 22
        else
          if S2 ≤ D2 * (p2 + 1) then true
          else
            let p3 := S2 / D2 + 1
            let pa := p3 ^ a3
            let rhs := S2 * sigmaPE p3 (a3 - 1)
            !(p2 < p3 && A2 * pa < LIMIT && (D2 * pa + 2 == rhs || D2 * pa + 22 == rhs))
      okThis && checkA3Loop A2 S2 D2 p2 fuel (a3 + 1)

private def checkA2Loop (A1 S1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a2 => decide (LIMIT ≤ A1 * p2 ^ a2 * (p2 + 2))
  | fuel + 1, a2 =>
    let A2 := A1 * p2 ^ a2
    if LIMIT ≤ A2 * (p2 + 2) then true
    else
      let S2 := S1 * sigmaPE p2 a2
      let okThis :=
        if S2 % 3 == 0 || S2 % 5 == 0 || 2 * A2 ≤ S2 then true
        else
          let D2 := 2 * A2 - S2
          checkA3Loop A2 S2 D2 p2 8 1
      okThis && checkA2Loop A1 S1 p2 fuel (a2 + 1)

private def checkP2Block (A1 S1 p2Cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p2 =>
    if p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2) then true
    else
      let okThis := if notDiv23 p2 then checkA2Loop A1 S1 p2 8 1 else true
      okThis && checkP2Block A1 S1 p2Cap fuel (p2 + 2)

private def checkP2Blocks (A1 S1 p2Cap : ℕ) : ℕ → ℕ → Bool
  | 0, p2 => decide (p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2))
  | blocks + 1, p2 =>
    if p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2) then true
    else checkP2Block A1 S1 p2Cap 64 p2 && checkP2Blocks A1 S1 p2Cap blocks (p2 + 128)

private def checkA1Loop (M SM p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (LIMIT ≤ M * p1 ^ a1 * (p1 + 2) * (p1 + 4))
  | fuel + 1, a1 =>
    let A1 := M * p1 ^ a1
    if LIMIT ≤ A1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := SM * sigmaPE p1 a1
      let okThis :=
        if S1 % 3 == 0 || S1 % 5 == 0 || 2 * A1 ≤ S1 then true
        else
          let D1 := 2 * A1 - S1
          let p2Cap := 2 * S1 / D1 + 1
          let lo0 := max (p1 + 2) (S1 / D1 + 1)
          let p2Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
          checkP2Blocks A1 S1 p2Cap 40 p2Lo
      okThis && checkA1Loop M SM p1 fuel (a1 + 1)

private def checkP1List (M SM : ℕ) (c1 : List ℕ) : Bool :=
  c1.all (fun p1 => checkA1Loop M SM p1 8 1)

private lemma checkDelta1_sound
    {A2 S2 D2 p2 p3 delta : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmain : D2 * p3 = S2 - delta) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta1 A2 S2 D2 p2 delta = true) :
    False := by
  unfold checkDelta1 at hchk
  have hmod0 : (S2 - delta) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_mod : ¬ ((S2 - delta) % D2 != 0) = true := by simp [hmod0]
  rw [if_neg hnot_mod] at hchk
  have hdiv : (S2 - delta) / D2 = p3 := by rw [← hmain, Nat.mul_div_right p3 hD2]
  rw [hdiv] at hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  rcases hchk with h1 | h2 <;> omega

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < S2)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 (2 * A2 - S2) p2 fuel a3_lo = true) :
    False := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hpow_ge : ∀ k, k ≤ a3 → A2 * (p2 + 2) ^ k ≤ A2 * p3 ^ a3 := by
    intro k hk
    exact Nat.mul_le_mul_left A2
      (le_trans (Nat.pow_le_pow_left hp23 k) (Nat.pow_le_pow_right (by omega) hk))
  induction fuel generalizing a3_lo with
  | zero =>
    simp only [checkA3Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a3_lo ha3_ge
    omega
  | succ fuel ih =>
    unfold checkA3Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ A2 * (p2 + 2) ^ a3_lo := by have := hpow_ge a3_lo ha3_ge; omega
    rw [if_neg hnot_big] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : a3 = a3_lo
    · subst heq
      by_cases ha3_1 : a3 = 1
      · subst ha3_1
        simp only [beq_self_eq_true, ↓reduceIte] at hok
        have hmain : D2 * p3 = S2 - Δ := by
          have h1 : S2 * (p3 + 1) = 2 * (A2 * p3) + Δ := by
            simpa [sigmaPE_one, pow_one, mul_assoc] using hsig_eq
          have h2 : (D2 + S2) * p3 = 2 * A2 * p3 := by
            rw [show D2 + S2 = 2 * A2 by omega]
          have h3 : D2 * p3 + Δ = S2 := by nlinarith
          omega
        have hnot_small : ¬ S2 ≤ D2 * (p2 + 2) := by
          have h1 : D2 * (p2 + 2) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hp23
          have hΔ_pos : 0 < Δ := by rcases hΔ_2_22 with h | h <;> omega
          omega
        rw [if_neg hnot_small] at hok
        rcases (Bool.and_eq_true _ _).mp hok with ⟨hok1, hok2⟩
        have hlt1 : A2 * p3 < LIMIT := by simpa [pow_one] using hn_lt
        rcases hΔ_2_22 with rfl | rfl
        · exact checkDelta1_sound hD2 hp23 hmain hlt1 hok1
        · exact checkDelta1_sound hD2 hp23 hmain hlt1 hok2
      · have ha3_2 : 2 ≤ a3 := by omega
        have hne1 : (a3 == 1) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hok
        have hnot_small : ¬ S2 ≤ D2 * (p2 + 1) := by
          have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := p2 + 2) (by omega) hp23 a3
          have hS2_pos : 0 < S2 := by omega
          have h1 : 2 * (A2 * p3 ^ a3) * (p2 + 1) < S2 * sigmaPE p3 a3 * (p2 + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have h2 : S2 * sigmaPE p3 a3 * (p2 + 1) < S2 * ((p2 + 2) * p3 ^ a3) := by
            rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hr3 hS2_pos
          have h3 : 2 * A2 * (p2 + 1) * p3 ^ a3 < S2 * (p2 + 2) * p3 ^ a3 := by
            have ha : 2 * (A2 * p3 ^ a3) * (p2 + 1) = 2 * A2 * (p2 + 1) * p3 ^ a3 := by ring
            have hb : S2 * ((p2 + 2) * p3 ^ a3) = S2 * (p2 + 2) * p3 ^ a3 := by ring
            omega
          have h4 : 2 * A2 * (p2 + 1) < S2 * (p2 + 2) := Nat.lt_of_mul_lt_mul_right h3
          have h5 : (D2 + S2) * (p2 + 1) = 2 * A2 * (p2 + 1) := by
            rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        rw [if_neg hnot_small] at hok
        have hmain : D2 * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1) := by
          have hsig_split : sigmaPE p3 a3 = sigmaPE p3 (a3 - 1) + p3 ^ a3 := by
            have : a3 = (a3 - 1) + 1 := by omega
            conv_lhs => rw [this, sigmaPE]
            rw [← this]
          rw [hsig_split] at hsig_eq
          have h2 : (D2 + S2) * p3 ^ a3 = 2 * A2 * p3 ^ a3 := by
            rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        have hp3_eq : p3 = S2 / D2 + 1 :=
          p3_eq_div_add_one hD2 (by omega) ha3_2 hΔ_lt hmain
        rw [← hp3_eq] at hok
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne] at hok
        rcases hok with (h1 | h2) | ⟨h3, h4⟩
        · omega
        · omega
        · rcases hΔ_2_22 with rfl | rfl
          · exact h3 hmain
          · exact h4 hmain
    · exact ih (by omega) hnext

private lemma checkA2_sound
    {A1 S1 p2 p3 a2 a3 Δ fuel a2_lo : ℕ}
    (ha2_ge : a2_lo ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hnd3_2 : ¬ 3 ∣ S1 * sigmaPE p2 a2) (hnd5_2 : ¬ 5 ∣ S1 * sigmaPE p2 a2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < S1 * sigmaPE p2 a2)
    (hsig_eq : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : A1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA2Loop A1 S1 p2 fuel a2_lo = true) :
    False := by
  have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a2 → A1 * p2 ^ k * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 := by
    intro k hk
    exact Nat.mul_le_mul (Nat.mul_le_mul_left A1 (Nat.pow_le_pow_right (by omega) hk)) hp3_ge
  induction fuel generalizing a2_lo with
  | zero =>
    simp only [checkA2Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a2_lo ha2_ge
    omega
  | succ fuel ih =>
    unfold checkA2Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ A1 * p2 ^ a2_lo * (p2 + 2) := by have := hpow_ge a2_lo ha2_ge; omega
    rw [if_neg hnot_big] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : a2 = a2_lo
    · subst heq
      have hnot3 : (S1 * sigmaPE p2 a2) % 3 ≠ 0 := fun h => hnd3_2 (Nat.dvd_of_mod_eq_zero h)
      have hnot5 : (S1 * sigmaPE p2 a2) % 5 ≠ 0 := fun h => hnd5_2 (Nat.dvd_of_mod_eq_zero h)
      have hcond : ¬ ((S1 * sigmaPE p2 a2 % 3 == 0 || S1 * sigmaPE p2 a2 % 5 == 0 ||
          decide (2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      rw [if_neg hcond] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 hΔ_2_22 hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkP2Block_sound
    {A1 S1 p2Cap p2 fuel p2_lo : ℕ}
    (hle : p2_lo ≤ p2) (hlt : p2 < p2_lo + 2 * fuel) (hmod : (p2 - p2_lo) % 2 = 0)
    (hcap : p2 ≤ p2Cap) (hlim : A1 * p2 * (p2 + 2) < LIMIT)
    (hnd : notDiv23 p2 = true)
    (hchk : checkP2Block A1 S1 p2Cap fuel p2_lo = true) :
    checkA2Loop A1 S1 p2 8 1 = true := by
  induction fuel generalizing p2_lo with
  | zero => omega
  | succ fuel ih =>
    unfold checkP2Block at hchk
    dsimp only at hchk
    have hnot_stop : ¬ (decide (p2Cap < p2_lo) || decide (LIMIT ≤ A1 * p2_lo * (p2_lo + 2))) = true := by
      have hm : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [if_neg hnot_stop] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : p2 = p2_lo
    · subst heq
      rw [if_pos hnd] at hok
      exact hok
    · exact ih (by omega) (by omega) (by omega) hnext

private lemma checkP2Blocks_sound
    {A1 S1 p2Cap p2 blocks p2_lo : ℕ}
    (hle : p2_lo ≤ p2) (hmod : (p2 - p2_lo) % 2 = 0)
    (hcap : p2 ≤ p2Cap) (hlim : A1 * p2 * (p2 + 2) < LIMIT)
    (hnd : notDiv23 p2 = true)
    (hchk : checkP2Blocks A1 S1 p2Cap blocks p2_lo = true) :
    checkA2Loop A1 S1 p2 8 1 = true := by
  induction blocks generalizing p2_lo with
  | zero =>
    unfold checkP2Blocks at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hm : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) (by omega)
    omega
  | succ blocks ih =>
    unfold checkP2Blocks at hchk
    have hnot_stop : ¬ (decide (p2Cap < p2_lo) || decide (LIMIT ≤ A1 * p2_lo * (p2_lo + 2))) = true := by
      have hm : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [if_neg hnot_stop] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hblk, hnext⟩
    by_cases hin : p2 < p2_lo + 128
    · exact checkP2Block_sound hle (by omega) hmod hcap hlim hnd hblk
    · exact ih (by omega) (by omega) hnext

private lemma checkA1_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 169 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1) (hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1)
    (hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA1Loop M SM p1 fuel a1_lo = true) :
    False := by
  have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2_pos)
  have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a1 → M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    intro k hk
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hk)) hp2_ge) hp3_ge
  induction fuel generalizing a1_lo with
  | zero =>
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a1_lo ha1_ge
    omega
  | succ fuel ih =>
    unfold checkA1Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ M * p1 ^ a1_lo * (p1 + 2) * (p1 + 4) := by have := hpow_ge a1_lo ha1_ge; omega
    rw [if_neg hnot_big] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : a1 = a1_lo
    · subst heq
      have hnot3 : (SM * sigmaPE p1 a1) % 3 ≠ 0 := fun h => hnd3_1 (Nat.dvd_of_mod_eq_zero h)
      have hnot5 : (SM * sigmaPE p1 a1) % 5 ≠ 0 := fun h => hnd5_1 (Nat.dvd_of_mod_eq_zero h)
      have hcond : ¬ ((SM * sigmaPE p1 a1 % 3 == 0 || SM * sigmaPE p1 a1 % 5 == 0 ||
          decide (2 * (M * p1 ^ a1) ≤ SM * sigmaPE p1 a1)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      rw [if_neg hcond] at hok
      have hΔ_pos : 0 < Δ := by rcases hΔ_2_22 with h | h <;> omega
      have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_le_cap : p2 ≤ 2 * (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 :=
        p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hp2_ge_def : (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 ≤ p2 :=
        p2_ge_of_deficient hp2.pos ha2_pos hdef1 hdef2
      have hlim_p2 : M * p1 ^ a1 * p2 * (p2 + 2) < LIMIT := by
        have h1 : M * p1 ^ a1 * p2 * (p2 + 2) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (base_le_pow (by omega) ha2_pos))
            (le_trans hp23 (base_le_pow (by omega) ha3_pos))
        omega
      have hnds2 : notDiv23 p2 = true := notDiv23_of_prime hp2 (by omega)
      have hp2_odd : p2 % 2 = 1 := by rcases hodd2 with ⟨k, hk⟩; omega
      set lo0 := max (p1 + 2) ((SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1)
      set p2Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
      have hlo0_le : lo0 ≤ p2 := max_le hp12 hp2_ge_def
      have hp2Lo_le : p2Lo ≤ p2 := by
        dsimp only [p2Lo]
        split_ifs with h
        · exact hlo0_le
        · simp only [beq_iff_eq] at h; omega
      have hp2Lo_mod : (p2 - p2Lo) % 2 = 0 := by
        dsimp only [p2Lo]
        split_ifs with h
        · simp only [beq_iff_eq] at h; omega
        · simp only [beq_iff_eq] at h; omega
      have hchk_a2 : checkA2Loop (M * p1 ^ a1) (SM * sigmaPE p1 a1) p2 8 1 = true :=
        checkP2Blocks_sound hp2Lo_le hp2Lo_mod hp2_le_cap hlim_p2 hnds2 hok
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hdef2 hnd3_2 hnd5_2
        hΔ_2_22 hΔ_lt hsig_eq hn_lt hchk_a2
    · exact ih (by omega) hnext

private lemma checkP1List_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ} {c1 : List ℕ}
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_mem : p1 ∈ c1) (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 169 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1) (hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1)
    (hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkP1List M SM c1 = true) :
    False := by
  have h1 := List.all_eq_true.mp hchk p1 hp1_mem
  exact checkA1_sound ha1_pos ha2_pos ha3_pos hp2 hodd2 hp1_lo hp12 hp23
    hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt h1

private def M_2_2 : ℕ := 277722225
private def SM_2_2 : ℕ := 552230497
private def M_6_2 : ℕ := 4066131096225
private def SM_6_2 : ℕ := 8091285394153

private lemma shard_2_2_a : checkP1List M_2_2 SM_2_2 (candsStep2 169 notDiv23 7) = true := by
  decide +kernel
private lemma shard_2_2_b : checkP1List M_2_2 SM_2_2 (candsStep2 183 notDiv23 14) = true := by
  decide +kernel
private lemma shard_2_2_c : checkP1List M_2_2 SM_2_2 (candsStep2 211 notDiv23 30) = true := by
  decide +kernel
private lemma shard_2_2_d : checkP1List M_2_2 SM_2_2 (candsStep2 271 notDiv23 161) = true := by
  decide +kernel

private lemma shard_6_2 : checkP1List M_6_2 SM_6_2 (candsStep2 169 notDiv23 212) = true := by
  decide +kernel

private lemma partB_dispatch
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ}
    (hSM_gt : 22 < SM)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 169 ≤ p1) (hp1_hi : p1 ≤ 592) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd5 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hcase : (M = M_2_2 ∧ SM = SM_2_2) ∨ (M = M_6_2 ∧ SM = SM_6_2)) :
    False := by
  have hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd3 (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd5 (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd3 (dvd_trans h ⟨sigmaPE p3 a3, by ring⟩)
  have hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd5 (dvd_trans h ⟨sigmaPE p3 a3, by ring⟩)
  have hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have h1 : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
    have h2 : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
    have h3 : SM ≤ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      calc SM = SM * 1 * 1 := by ring
        _ ≤ SM * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left SM h1) h2
    rcases hΔ_2_22 with h | h <;> omega
  have hnds1 : notDiv23 p1 = true := notDiv23_of_prime hp1 hp1_lo
  have hodd1_mod : p1 % 2 = 1 := by rcases hodd1 with ⟨k, hk⟩; omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases h1 : p1 < 183
    · exact checkP1List_sound ha1 ha2 ha3
        (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2
        hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_2_a
    · by_cases h2 : p1 < 211
      · exact checkP1List_sound ha1 ha2 ha3
          (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2
          hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_2_b
      · by_cases h3 : p1 < 271
        · exact checkP1List_sound ha1 ha2 ha3
            (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2
            hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_2_c
        · exact checkP1List_sound ha1 ha2 ha3
            (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2
            hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_2_d
  · exact checkP1List_sound ha1 ha2 ha3
      (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_6_2

/- ### Part 6: Final assembly -/

private lemma close_e11_ge2
    {e5 e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he11 : 2 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_103 : 103 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq0 : n = 9 * 5 ^ e5 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have he5_2 : e5 = 2 := e5_eq_two he5 he11 he101 ha1 ha2 ha3 hp1_103 hp12 hp23 hn_eq0 hdef
  have hn_eq : n = 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq0, he5_2]; ring
  have hp1_lo : 169 ≤ p1 :=
    p1_ge_169 he11 he101 ha1 ha2 ha3 hp1 hp1_103 hp12 hp23 hn_eq hdef
  have h11p : Nat.Prime 11 := by norm_num
  have h101p : Nat.Prime 101 := by norm_num
  have hcop11 : Nat.Coprime 225 (11 ^ e11) :=
    (coprime_of_prime_gt h11p (by norm_num)).pow_right e11
  have hnd101 : ¬ 101 ∣ 225 * 11 ^ e11 := by
    intro hd
    rcases h101p.dvd_mul.mp hd with h1 | h2
    · have : 225 % 101 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h101p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop101 : Nat.Coprime (225 * 11 ^ e11) (101 ^ e101) :=
    (coprime_of_prime_gt h101p hnd101).pow_right e101
  have hcop1 : Nat.Coprime (225 * 11 ^ e11 * 101 ^ e101) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_prefix_225 hp1 hp1_103)).pow_right a1
  have hnd_p2 : ¬ p2 ∣ 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_prefix_225 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime (225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 hnd_p2).pow_right a2
  have hnd_p3 : ¬ p3 ∣ 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_prefix_225 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime (225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hnd_p3).pow_right a3
  have hsig225 : ∑ d ∈ (225 : ℕ).divisors, d = 403 := by
    rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2]
    decide
  set A1 := 225 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  have hsigA1 : ∑ d ∈ A1.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 := by
    dsimp only [A1]
    rw [sum_divisors_mul_coprime hcop1, sum_divisors_mul_coprime hcop101,
      sum_divisors_mul_coprime hcop11, hsig225,
      sum_divisors_prime_pow_eq_sigmaPE h11p e11,
      sum_divisors_prime_pow_eq_sigmaPE h101p e101,
      sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ d ∈ A2.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]
    rw [sum_divisors_mul_coprime hcop2, hsigA1,
      sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA2,
      sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA1_pos : 0 < A1 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hA1_prop : A1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [A2, A1]; ring⟩, ?_⟩
    have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
    have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
    have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 := by nlinarith
    have hmul_eq : n = A1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; dsimp only [A2, A1]; ring
    rw [hmul_eq]
    exact lt_mul_of_one_lt_right hA1_pos hgt1
  have hA2_prop : A2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
    rw [hn_eq]
    exact lt_mul_of_one_lt_right hA2_pos hgt1
  have hdef1 : 403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 < 2 * A1 := by
    have h1 : ∑ d ∈ A1.properDivisors, d < A1 := hdef A1 hA1_prop
    have h2 : ∑ d ∈ A1.properDivisors, d + A1 = ∑ d ∈ A1.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A1)).symm
    rw [hsigA1] at h2; omega
  have hdef2 : 403 * sigmaPE 11 e11 * sigmaPE 101 e101 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 := by
    have h1 : ∑ d ∈ A2.properDivisors, d < A2 := hdef A2 hA2_prop
    have h2 : ∑ d ∈ A2.properDivisors, d + A2 = ∑ d ∈ A2.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A2)).symm
    rw [hsigA2] at h2; omega
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  have hp1_hi : p1 ≤ 592 := p1_le_592 hp12 hp23 hn_eq hsig_eq hab
  have hDelta_lt : (∑ d ∈ n.divisors, d) - 2 * n < 23 :=
    partA_delta_lt_23 he11 he101 ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp1_hi hp12 hp23
      hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  have h2_dvd : 2 ∣ ∑ d ∈ n.divisors, d :=
    partA_two_dvd_sig he11 he101 ha1 ha2 ha3 hodd1 hodd2 hodd3 hp1_lo hp12 hp23 hn_eq hsig_eq hn_lt
  have hdvd2475 : 2475 ∣ n := by
    have h11_1 : 11 ^ 1 ∣ 11 ^ e11 := Nat.pow_dvd_pow 11 (by omega)
    rcases h11_1 with ⟨q, hq⟩
    refine ⟨q * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, ?_⟩
    rw [hn_eq]; dsimp only [A2, A1]; rw [hq]; ring
  have hDelta_2_22 : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 22 :=
    partA_delta_2_22 hn_pos hdvd2475 hab hw.2 hDelta_lt h2_dvd
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have h3_dvd_n : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 2475) hdvd2475
  have h5_dvd_n : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ 2475) hdvd2475
  have hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d := by
    rcases h3_dvd_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_22 with h | h <;> omega
  have hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d := by
    rcases h5_dvd_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_22 with h | h <;> omega
  have he_cases := partA_e11_e101 he11 he101 ha1 ha2 ha3 hp1_lo hp12 hp23 hn_eq hsig_eq hn_lt hnd3 hnd5
  have hsig_eq_2n : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  rcases he_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hM : 225 * 11 ^ 2 * 101 ^ 2 = M_2_2 := by decide
    have hSM : 403 * sigmaPE 11 2 * sigmaPE 101 2 = SM_2_2 := by decide
    dsimp only [A2, A1] at hn_eq hdef1 hdef2
    rw [hM] at hn_eq hdef1 hdef2; rw [hSM] at hsig_eq hdef1 hdef2
    rw [hsig_eq] at hnd3 hnd5 hsig_eq_2n; rw [hn_eq] at hn_lt hsig_eq_2n
    exact partB_dispatch (by norm_num [SM_2_2]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
      hdef1 hdef2 hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inl ⟨rfl, rfl⟩)
  · have hM : 225 * 11 ^ 6 * 101 ^ 2 = M_6_2 := by decide
    have hSM : 403 * sigmaPE 11 6 * sigmaPE 101 2 = SM_6_2 := by decide
    dsimp only [A2, A1] at hn_eq hdef1 hdef2
    rw [hM] at hn_eq hdef1 hdef2; rw [hSM] at hsig_eq hdef1 hdef2
    rw [hsig_eq] at hnd3 hnd5 hsig_eq_2n; rw [hn_eq] at hn_lt hsig_eq_2n
    exact partB_dispatch (by norm_num [SM_6_2]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
      hdef1 hdef2 hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inr ⟨rfl, rfl⟩)

private lemma main_contra
    {e5 e11 e101 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he101 : 1 ≤ e101) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_103 : 103 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq0 : n = 9 * 5 ^ e5 * 11 ^ e11 * 101 ^ e101 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  by_cases h11_1 : e11 = 1
  · subst h11_1
    exact close_e11_one he5 he101 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_103 hp12 hp23 hn_eq0 hn_lt hw hdef
  · exact close_e11_ge2 he5 (by omega) he101 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_103 hp12 hp23 hn_eq0 hn_lt hw hdef

end Erdos470Cutoff103H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p11, e11⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p101, e101⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx11 h3 =>
  cases h3 with | cons hx101 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 2 := (h3e rfl).symm; subst h3e'
  rcases hx5 with ⟨_, rfl, h5e, _⟩
  rcases hx11 with ⟨_, rfl, h11e, _⟩
  rcases hx101 with ⟨_, rfl, h101e, _⟩
  dsimp only at h5e h11e h101e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * 101 ^ e101 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff103H2.main_contra h5e h11e h101e ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
