import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- adapts the audited pure-ℕ divisor-sum, GoodCov interval-lifting, and exact-excess
-- refutation framework from @bdolan02's accepted cutoff 243 H2 and prior Erdős #470 proofs.

/-!
# Closure of `[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(151,1,false)]`, Cutoff 153, 3 Tails (`n < 10^21`)

Proves `H3`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`3 · 5² · 7 · 37^a · 61^b · 151^c · q₁^e₁ · q₂^e₂ · q₃^e₃` with
`a, b, c, e₁, e₂, e₃ ≥ 1` and odd primes `153 ≤ q₁ < q₂ < q₃`.

1. **Abundance upper bound:** Deficiency of `n / q₃^e₃` and `157 ≤ q₃` give `78 · Δ < n`,
   where `Δ = σ(n) - 2n`.
2. **Unified `GoodCov` divisor-sum lifting from `525` and `19425 = 525 · 37`:**
   - The 11 proper divisors of `525 = 3 · 5² · 7` cover `[0, 449] \ {2, 14, 17}`, yielding both
     an immediate complete residue cover mod `37` (`B = 54`) and, via 12 greedy divisor insertions,
     `GoodCov (19425).divisors 18253`.
   - Raised powers `37^(a-1)` lift via `goodCov_mul_res_pow` (`18 · 37 + 54 = 720 ≤ 18253`), and
     coprime prime powers `61^b, 151^c, q₁^e₁, q₂^e₂, q₃^e₃` lift via `goodCov_mul_prime_pow` to
     `GoodCov n.divisors Uₙ` with `19425 · Uₙ = 18253 · n > 19425 · Δ`, forcing `isGap Δ = true`.
3. **Modular reduction to `Δ ∈ {2, 14}` and `(a, b, c) ∈ {(1,1,1),(1,1,3),(1,3,1),(4,1,1)}`:**
   - `32 ∣ σ(525) ∣ σ(n)` and `Odd n` give `Δ % 4 = 2`, ruling out `17` and leaving `Δ ∈ {2, 14}`.
   - Hence `3 ∤ σ(n)` and `5 ∤ σ(n)`. Size `< 10^21` caps `a ≤ 4, b ≤ 4, c ≤ 3`, while
     `3 ∣ σ(37²), 5 ∣ σ(37³), 3 ∣ σ(61²), 5 ∣ σ(61⁴), 3 ∣ σ(151²)` restrict
     `a ∈ {1, 4}, b ∈ {1, 3}, c ∈ {1, 3}`; size eliminates two raised exponents simultaneously.
4. **Unified exact refutation of `(1,1,1)`, `(1,1,3)`, `(1,3,1)`, `(4,1,1)`:**
   - `sigmaPE_bound_step` caps `q₁ < 411, 413, 427, 457` respectively.
   - Five compact pure `decide +kernel` shards (`cert_111a`, `cert_111b`, `cert_113`, `cert_131`,
     `cert_411`, using 2-level `checkQ2Blocks` of `12` blocks × `64` inner odd steps,
     `checkExpMod_sound`, and exact `q₃` pinning for both `Δ ∈ {2, 14}` and both `e₃ = 1` /
     `e₃ ≥ 2`) refute all surviving `(q₁, e₁, q₂, e₂)` states.
-/

namespace Erdos470Cutoff153H3

private abbrev LIMIT : ℕ := 10 ^ 21

/- ### 1. Pure-ℕ divisor-sum and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq]
    have h1 : (1 + p * sigmaPE p e) * (p - 1) = (p - 1) + p * (sigmaPE p e * (p - 1)) := by ring
    rw [h1, pow_succ']
    have h2 : p * (sigmaPE p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      simpa [Nat.mul_succ] using this
    omega

private lemma sigmaPE_bound_step {p q e : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) :
    sigmaPE q e * (p - 1) < p * q ^ e := by
  have h0 := sigmaPE_mul_sub_lt (p := q) (by omega) e
  have h1 : q * (p - 1) ≤ p * (q - 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    nlinarith
  have h2 := Nat.mul_lt_mul_of_pos_right h0 (by omega : 0 < p - 1)
  have h3 := Nat.mul_le_mul_right (q ^ e) h1
  have h4 : sigmaPE q e * (p - 1) * (q - 1) < p * q ^ e * (q - 1) := by
    calc sigmaPE q e * (p - 1) * (q - 1)
        = sigmaPE q e * (q - 1) * (p - 1) := by ring
      _ < q * q ^ e * (p - 1) := h2
      _ = q * (p - 1) * q ^ e := by ring
      _ ≤ p * (q - 1) * q ^ e := h3
      _ = p * q ^ e * (q - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h4

private lemma sigmaPE_ratio_step (p k : ℕ) :
    sigmaPE p k * p ^ (k + 1) ≤ sigmaPE p (k + 1) * p ^ k := by
  rw [sigmaPE_succ_eq, pow_succ]
  calc sigmaPE p k * (p ^ k * p)
      = p * sigmaPE p k * p ^ k := by ring
    _ ≤ (1 + p * sigmaPE p k) * p ^ k := Nat.mul_le_mul_right _ (by omega)

private lemma sigmaPE_ratio_mono {p : ℕ} (hp : 0 < p) {k e : ℕ} (hke : k ≤ e) :
    sigmaPE p k * p ^ e ≤ sigmaPE p e * p ^ k := by
  induction e with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact le_refl _
  | succ e ih =>
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact le_refl _
    · have hk_le : k ≤ e := by omega
      have h1 := ih hk_le
      have h2 := sigmaPE_ratio_step p e
      have hpe : 0 < p ^ e := pow_pos hp e
      have h3 : sigmaPE p k * p ^ (e + 1) * p ^ e ≤ sigmaPE p (e + 1) * p ^ k * p ^ e := by
        calc sigmaPE p k * p ^ (e + 1) * p ^ e
            = (sigmaPE p k * p ^ e) * p ^ (e + 1) := by ring
          _ ≤ (sigmaPE p e * p ^ k) * p ^ (e + 1) := Nat.mul_le_mul_right _ h1
          _ = (sigmaPE p e * p ^ (e + 1)) * p ^ k := by ring
          _ ≤ (sigmaPE p (e + 1) * p ^ e) * p ^ k := Nat.mul_le_mul_right _ h2
          _ = sigmaPE p (e + 1) * p ^ k * p ^ e := by ring
      exact Nat.le_of_mul_le_mul_right h3 hpe

private lemma le_pow_of_pos (q : ℕ) {e : ℕ} (he : 0 < e) : q ≤ q ^ e :=
  Nat.le_self_pow he.ne' q

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sig_mul_pow {m q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ m) (e : ℕ) :
    ∑ d ∈ (m * q ^ e).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q e := by
  have hcop : Nat.Coprime m (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hnd).symm).pow_right e
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_pow {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) (e : ℕ) :
    ¬ q ∣ p ^ e := by
  intro h
  have h1 := hq.dvd_of_dvd_pow h
  exact hne ((hp.eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one)

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h => (hq.dvd_mul.mp h).elim ha hb

private lemma def_of_proper {n d : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hdvd : d ∣ n) (hlt : d < n) : ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hd := hdef d hmem
  rw [Nat.Deficient] at hd
  have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
    have hdpos : d ≠ 0 := by
      intro h0; subst h0; simp at hd
    rw [← Nat.insert_self_properDivisors hdpos, Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  omega

private lemma one_lt_mul_of_ge {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) : 1 < a * b := by
  have h1 : 2 * 1 ≤ a * b := Nat.mul_le_mul ha (Nat.succ_le_of_lt hb)
  omega

private lemma def_of_mul_factor {n d k : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hd : 0 < d) (hk : 1 < k) (heq : d * k = n) : ∑ x ∈ d.divisors, x < 2 * d :=
  def_of_proper hdef ⟨k, heq.symm⟩ (heq ▸ lt_mul_of_one_lt_right hd hk)

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma abundant_lt_sigma {n : ℕ} (hAb : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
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

/- ### 2. Subset-sum coverage `GoodCov` from `525` and `19425 = 525 * 37`, plus lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 14 || s == 17

private lemma isGap_false_of_ge18 {s : ℕ} (hs : 18 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s ≤ U, isGap s = false → HasSum D s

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
    simp only [canMake] at h
    split_ifs at h with hle
    · rw [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hxS)))
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        refine ⟨S, fun x hx => List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      refine ⟨S, fun x hx => List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩

private def seed11List : List ℕ := [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175]

private def extra12List : List ℕ := [37, 111, 185, 259, 525, 555, 777, 925, 1295, 2775, 3885, 6475]

private lemma seed11_goodCov : GoodCov seed11List.toFinset 449 := by
  have hchk : (List.range 450).all
      (fun s => isGap s || canMake seed11List s) = true := by
    decide +kernel
  have hnd : seed11List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 450 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma base525_goodCov : GoodCov (525 : ℕ).divisors 449 := by
  have hsub : seed11List.toFinset ⊆ (525 : ℕ).divisors := by
    have hall : seed11List.all (fun d => decide (525 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases seed11_goodCov s hs hgap with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma res37_cover :
    ∀ j < 37, ∃ s ≤ 54, s % 37 = j ∧ HasSum (525 : ℕ).divisors s := by
  intro j hj
  by_cases h18 : j < 18
  · refine ⟨j + 37, by omega, by omega, base525_goodCov (j + 37) (by omega) (isGap_false_of_ge18 (by omega))⟩
  · refine ⟨j, by omega, by omega, base525_goodCov j (by omega) (isGap_false_of_ge18 (by omega))⟩

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 449 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 17) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 18 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge18 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 17) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 449 ≤ U) (hnd : ds.Nodup)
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
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hU hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 (by omega) hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base19425_goodCov : GoodCov (19425 : ℕ).divisors 18253 := by
  have hchk : checkInsertChain 449 extra12List = true := by decide
  have hnd : extra12List.Nodup := by decide
  have hdisj : ∀ d ∈ extra12List, d ∉ seed11List.toFinset := by decide
  have hsum : 449 + extra12List.sum = 18253 := by decide
  have hcov := goodCov_chain seed11_goodCov (le_refl 449) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed11List.toFinset ∪ extra12List.toFinset ⊆ (19425 : ℕ).divisors := by
    have hall : (seed11List ++ extra12List).all (fun d => decide (19425 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed11List ++ extra12List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases hcov s hs hgap with ⟨S, hSsub, hSsum⟩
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

private lemma goodCov_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 19 * p + 17 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · set t := 18 + (s - 18) % p
      have hmod_lt : (s - 18) % p < p := Nat.mod_lt _ hppos
      have ht1 : 18 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 18 * p ≤ s - t := by omega
      have hq_lo : 18 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 18) - (s - 18) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 18) p
          have : (s - 18) - (s - 18) % p = p * ((s - 18) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge18 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge18 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 18 * p + B ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hR_sub : r.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_divisors hx) hr_dvd) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint r.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · rcases hres (s % p) (Nat.mod_lt s hppos) with ⟨t, htB, htmod, htSum⟩
      have hsub_ge : 18 * p ≤ s - t := by omega
      have hq_lo : 18 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have hts : t ≤ s := by omega
        have hdvd : p ∣ s - t := (Nat.modEq_iff_dvd' hts).mp htmod
        rcases hdvd with ⟨k, hk⟩
        have hk' : (s - t) / p = k := by rw [hk, Nat.mul_div_right k hppos]
        rw [hk', ← hk]; omega
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge18 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hR_sub hMe_sub), hSsum⟩


/- ### 3. Prime facts, divisor-sum formula, and reduction to `Δ ∈ {2, 14}` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_5 : (5 : ℕ).Prime := by norm_num
private lemma prime_7 : (7 : ℕ).Prime := by norm_num
private lemma prime_37 : (37 : ℕ).Prime := by norm_num
private lemma prime_61 : (61 : ℕ).Prime := by norm_num
private lemma prime_151 : (151 : ℕ).Prime := by norm_num

private lemma sig_525 : ∑ d ∈ (525 : ℕ).divisors, d = 992 := by decide

private lemma ndvd_525_of_gt7 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : ¬ p ∣ 525 := by
  have h525 : (525 : ℕ) = 3 * 5 ^ 2 * 7 := by norm_num
  rw [h525]
  have h3 : ¬ p ∣ 3 := by simpa using ndvd_pow hp prime_3 (by omega) 1
  have h5 : ¬ p ∣ 5 ^ 2 := ndvd_pow hp prime_5 (by omega) 2
  have h7 : ¬ p ∣ 7 := by simpa using ndvd_pow hp prime_7 (by omega) 1
  exact ndvd_mul2 hp (ndvd_mul2 hp h3 h5) h7

private lemma sig_prefix3 {a b c : ℕ} :
    ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c := by
  have h37 : ¬ 37 ∣ 525 := ndvd_525_of_gt7 prime_37 (by omega)
  have h61 : ¬ 61 ∣ 525 * 37 ^ a :=
    ndvd_mul2 prime_61 (ndvd_525_of_gt7 prime_61 (by omega)) (ndvd_pow prime_61 prime_37 (by omega) a)
  have h151 : ¬ 151 ∣ 525 * 37 ^ a * 61 ^ b :=
    ndvd_mul2 prime_151
      (ndvd_mul2 prime_151 (ndvd_525_of_gt7 prime_151 (by omega)) (ndvd_pow prime_151 prime_37 (by omega) a))
      (ndvd_pow prime_151 prime_61 (by omega) b)
  rw [sig_mul_pow prime_151 h151 c, sig_mul_pow prime_61 h61 b, sig_mul_pow prime_37 h37 a, sig_525]

private lemma ndvd_prefix3_of_gt151 {a b c q : ℕ} (hq : q.Prime) (hgt : 151 < q) :
    ¬ q ∣ 525 * 37 ^ a * 61 ^ b * 151 ^ c :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq (ndvd_525_of_gt7 hq (by omega)) (ndvd_pow hq prime_37 (by omega) a))
      (ndvd_pow hq prime_61 (by omega) b))
    (ndvd_pow hq prime_151 (by omega) c)

private lemma mod4_sub_two_mul_odd {s n : ℕ} (hs : s % 4 = 0) (hn : Odd n) (hlt : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma gap_eq_2_or_14 {Δ : ℕ} (hgap : isGap Δ = true) (h4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 14 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (h | h) | h <;> omega

private lemma goodCov_n_of_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 153 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT) :
    ∃ U, 19425 * U = 18253 * (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∧
      GoodCov (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors U := by
  have ha_eq : 37 ^ a = 37 * 37 ^ (a - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hM1_eq : 525 * 37 ^ a = 19425 * 37 ^ (a - 1) := by rw [ha_eq]; ring
  have h37p : 1 ≤ 37 ^ (a - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h61p : 61 ≤ 61 ^ b := le_pow_of_pos 61 hb
  have h151p : 151 ≤ 151 ^ c := le_pow_of_pos 151 hc
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  -- Lift 37^(a-1) via res37_cover on 525
  have hcov1 : GoodCov (19425 * 37 ^ (a - 1)).divisors (18253 * 37 ^ (a - 1)) :=
    goodCov_mul_res_pow (by norm_num) prime_37 (by norm_num : 525 ∣ 19425)
      (by norm_num : ¬ 37 ∣ 525) res37_cover base19425_goodCov (by norm_num) (a - 1)
  rw [← hM1_eq] at hcov1
  set M1 := 525 * 37 ^ a
  set U1 := 18253 * 37 ^ (a - 1)
  have hU1_ge : 18253 ≤ U1 := Nat.le_mul_of_pos_right _ (by omega)
  -- Lift 61^b
  have hnd61 : ¬ 61 ∣ M1 :=
    ndvd_mul2 prime_61 (ndvd_525_of_gt7 prime_61 (by omega)) (ndvd_pow prime_61 prime_37 (by omega) a)
  have hcov2 : GoodCov (M1 * 61 ^ b).divisors (U1 * 61 ^ b) :=
    goodCov_mul_prime_pow (by positivity) prime_61 hnd61 hcov1 (by omega) b
  have hU2_ge : 1113433 ≤ U1 * 61 ^ b := by
    have := Nat.mul_le_mul hU1_ge h61p; omega
  -- Lift 151^c
  have hnd151 : ¬ 151 ∣ M1 * 61 ^ b :=
    ndvd_mul2 prime_151
      (ndvd_mul2 prime_151 (ndvd_525_of_gt7 prime_151 (by omega)) (ndvd_pow prime_151 prime_37 (by omega) a))
      (ndvd_pow prime_151 prime_61 (by omega) b)
  have hcov3 : GoodCov (M1 * 61 ^ b * 151 ^ c).divisors (U1 * 61 ^ b * 151 ^ c) :=
    goodCov_mul_prime_pow (by positivity) prime_151 hnd151 hcov2 (by omega) c
  set P := M1 * 61 ^ b * 151 ^ c
  set U3 := U1 * 61 ^ b * 151 ^ c
  have hU3_ge : 168128383 ≤ U3 := by
    dsimp only [U3]
    have := Nat.mul_le_mul hU2_ge h151p; omega
  have hP_ge : 178923675 ≤ P := by
    have h1 : 525 * 37 ≤ M1 := Nat.mul_le_mul_left 525 (le_pow_of_pos 37 ha)
    have h2 : 525 * 37 * 61 ≤ M1 * 61 ^ b := Nat.mul_le_mul h1 h61p
    have h3 : 525 * 37 * 61 * 151 ≤ P := Nat.mul_le_mul h2 h151p
    omega
  -- Size bound on q1
  have hq1_le : q1 ≤ 17744 := by
    by_contra h
    have h1 : 17745 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
    have h2 : 17747 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 17749 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hbig : LIMIT ≤ 178923675 * 17745 * 17747 * 17749 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix3_of_gt151 hq1p (by omega)
  have hcov4 : GoodCov (P * q1 ^ e1).divisors (U3 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov3 (by omega) e1
  have hU4_ge : 25723642599 ≤ U3 * q1 ^ e1 := by
    have := Nat.mul_le_mul hU3_ge (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 191125 := by
    by_contra h
    have h1 : 153 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 191126 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 191128 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hbig : LIMIT ≤ 178923675 * 153 * 191126 * 191128 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix3_of_gt151 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hcov5 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U3 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov4 (by omega) e2
  have hU5_ge : 3987164602845 ≤ U3 * q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hU4_ge (le_trans (by omega : 155 ≤ q2) hq2_pow); omega
  -- Size bound on q3
  have hq3_le : q3 ≤ 235672582 := by
    by_contra h
    have h1 : 153 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 155 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 235672583 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hbig : LIMIT ≤ 178923675 * 153 * 155 * 235672583 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q3^e3
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix3_of_gt151 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hcov6 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors (U3 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov5 (by omega) e3
  refine ⟨U3 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, ?_, hcov6⟩
  have hM1U1 : 19425 * U1 = 18253 * M1 := by
    dsimp only [U1, M1]; rw [ha_eq]; ring
  dsimp only [U3, P]
  calc 19425 * (U1 * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
      = (19425 * U1) * (61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
    _ = (18253 * M1) * (61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by rw [hM1U1]
    _ = 18253 * (M1 * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring

private lemma delta_in_2_14_of_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 153 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2) (hq3_odd : Odd q3)
    (hn_lt : 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) :
    let n := 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
    ∑ x ∈ n.divisors, x = 2 * n + 2 ∨ ∑ x ∈ n.divisors, x = 2 * n + 14 := by
  set P := 525 * 37 ^ a * 61 ^ b * 151 ^ c
  set M2 := P * q1 ^ e1 * q2 ^ e2
  set n := M2 * q3 ^ e3
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hM2_pos : 0 < M2 := by positivity
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := abundant_lt_sigma hw.1
  have hndq3 : ¬ q3 ∣ M2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix3_of_gt151 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hsig_n : ∑ x ∈ n.divisors, x = (∑ x ∈ M2.divisors, x) * sigmaPE q3 e3 :=
    sig_mul_pow hq3p hndq3 e3
  have hM2_lt : M2 < n := by
    have hq3g : 1 < q3 ^ e3 := lt_of_lt_of_le (by omega) (le_pow_of_pos q3 he3)
    exact lt_mul_of_one_lt_right hM2_pos hq3g
  have hM2_def : ∑ x ∈ M2.divisors, x < 2 * M2 := def_of_proper hdef (dvd_mul_right M2 _) hM2_lt
  have hsig_bound : (∑ x ∈ n.divisors, x) * (q3 - 1) < 2 * n * q3 := by
    rw [hsig_n]
    have h1 := sigmaPE_mul_sub_lt (p := q3) (by omega) e3
    have h2 : (∑ x ∈ M2.divisors, x) * (sigmaPE q3 e3 * (q3 - 1)) < (2 * M2) * (q3 * q3 ^ e3) :=
      Nat.mul_lt_mul'' hM2_def h1
    calc (∑ x ∈ M2.divisors, x) * sigmaPE q3 e3 * (q3 - 1)
        = (∑ x ∈ M2.divisors, x) * (sigmaPE q3 e3 * (q3 - 1)) := by ring
      _ < 2 * M2 * (q3 * q3 ^ e3) := h2
      _ = 2 * n * q3 := by dsimp only [n]; ring
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_lt : 78 * Δ < n := by
    have hq3_157 : 157 ≤ q3 := by omega
    have h1 : Δ * (q3 - 1) < 2 * n := by
      have hsub : (∑ x ∈ n.divisors, x) = 2 * n + Δ := by omega
      rw [hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q3 - 1) + 2 * n = 2 * n * q3 + Δ * (q3 - 1) := by
        zify [show 1 ≤ q3 by omega]; ring
      omega
    have h2 : 156 * Δ ≤ Δ * (q3 - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  rcases goodCov_n_of_box ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hn_lt with ⟨U, hUeq, hcov⟩
  have hUeq' : 19425 * U = 18253 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have : 19425 * Δ < 19425 * U := by omega
    omega
  have hgap : isGap Δ = true := by
    by_contra hfalse
    have hf' : isGap Δ = false := by cases h : isGap Δ <;> simp_all
    rcases hcov Δ hΔ_le_U hf' with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors := by
      intro x hx
      have hxdiv := hSsub hx
      have hxle : x ≤ Δ := by
        calc x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
          _ = Δ := hSsum
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hxdiv, by omega⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hSprop hSsum)
  have hsig_full : ∑ x ∈ n.divisors, x =
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
      ndvd_mul2 hq2p (ndvd_prefix3_of_gt151 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
    rw [hsig_n, sig_mul_pow hq2p hndq2 e2, sig_mul_pow hq1p (ndvd_prefix3_of_gt151 hq1p (by omega)) e1,
      sig_prefix3]
  have h4_sig : (∑ x ∈ n.divisors, x) % 4 = 0 := by
    have h4 : 4 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_full]
      refine ⟨248 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3, by ring⟩
    exact Nat.mod_eq_zero_of_dvd h4
  have hn_odd : Odd n := by
    dsimp only [n, M2, P]
    have o525 : Odd (525 : ℕ) := by decide
    have o37 : Odd (37 ^ a) := Odd.pow (by decide)
    have o61 : Odd (61 ^ b) := Odd.pow (by decide)
    have o151 : Odd (151 ^ c) := Odd.pow (by decide)
    exact (((((o525.mul o37).mul o61).mul o151).mul (Odd.pow hq1_odd)).mul
      (Odd.pow hq2_odd)).mul (Odd.pow hq3_odd)
  have h4_Δ : Δ % 4 = 2 := mod4_sub_two_mul_odd h4_sig hn_odd hAb
  rcases gap_eq_2_or_14 hgap h4_Δ with h2 | h14
  · left
    have h := (Nat.sub_eq_iff_eq_add (le_of_lt hAb)).mp h2
    rw [Nat.add_comm] at h; exact h
  · right
    have h := (Nat.sub_eq_iff_eq_add (le_of_lt hAb)).mp h14
    rw [Nat.add_comm] at h; exact h

/- ### 4. Generic sound recursive refutation of `Δ ∈ {2, 14}` across all four surviving tuples -/

private def checkQ3Delta (delta q2 M2 S2 : ℕ) : Bool :=
  let D2 := 2 * M2 - S2
  let bad1 :=
    delta < S2 && (S2 - delta) % D2 == 0 &&
    (let q3 := (S2 - delta) / D2
     q2 + 2 ≤ q3 && q3 % 2 == 1 && q3 % 3 != 0 && q3 % 5 != 0 &&
     (q3 + 1) % 3 != 0 && (q3 + 1) % 5 != 0 && M2 * q3 < LIMIT)
  let q3b := S2 / D2 + 1
  let bad2 :=
    q2 + 2 ≤ q3b && q3b % 2 == 1 && q3b % 3 != 0 && q3b % 5 != 0 &&
    M2 * q3b * q3b < LIMIT && delta < S2 && (S2 - delta) % q3b == 0
  !bad1 && !bad2

private def checkQ3 (q2 M2 S2 : ℕ) : Bool :=
  checkQ3Delta 2 q2 M2 S2 && checkQ3Delta 14 q2 M2 S2

private lemma checkQ3Delta_sound {delta q2 M2 S2 q3 e3 : ℕ}
    (hdelta : 0 < delta) (hq2_lo : 153 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq3p : q3.Prime) (hq3_odd : Odd q3) (he3 : 1 ≤ e3)
    (hS2_gt : delta < S2) (hM2_def : S2 < 2 * M2)
    (hsize : M2 * q3 ^ e3 < LIMIT)
    (hM2q3_def : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (M2 * q3))
    (hnd3 : ¬ 3 ∣ sigmaPE q3 e3) (hnd5 : ¬ 5 ∣ sigmaPE q3 e3)
    (heq : S2 * sigmaPE q3 e3 = 2 * (M2 * q3 ^ e3) + delta)
    (hchk : checkQ3Delta delta q2 M2 S2 = true) : False := by
  set D2 := 2 * M2 - S2
  have hD2_pos : 0 < D2 := by omega
  have hq3_odd_mod : q3 % 2 = 1 := by rcases hq3_odd with ⟨k, hk⟩; omega
  have hq3_mod3 : q3 % 3 ≠ 0 := by
    intro h0
    rcases hq3p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq3_mod5 : q3 % 5 ≠ 0 := by
    intro h0
    rcases hq3p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [checkQ3Delta, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hnot1, hnot2⟩
  by_cases he3_1 : e3 = 1
  · subst he3_1
    rw [sigmaPE_one, pow_one] at heq
    rw [sigmaPE_one] at hnd3 hnd5
    have hq3p1_3 : (q3 + 1) % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
    have hq3p1_5 : (q3 + 1) % 5 ≠ 0 := fun h => hnd5 (Nat.dvd_of_mod_eq_zero h)
    have hD2q3 : D2 * q3 = S2 - delta := by
      have hsum : D2 * q3 + delta = S2 := by
        have : 2 * M2 = S2 + D2 := by omega
        nlinarith
      omega
    have hmod : (S2 - delta) % D2 = 0 := by rw [← hD2q3, Nat.mul_mod_right]
    have hdiv : (S2 - delta) / D2 = q3 := by rw [← hD2q3, Nat.mul_div_right q3 hD2_pos]
    have hsize1 : M2 * q3 < LIMIT := by simpa [pow_one] using hsize
    have hbad1_true :
        (delta < S2 && (S2 - delta) % D2 == 0 &&
          (let q3' := (S2 - delta) / D2
           q2 + 2 ≤ q3' && q3' % 2 == 1 && q3' % 3 != 0 && q3' % 5 != 0 &&
           (q3' + 1) % 3 != 0 && (q3' + 1) % 5 != 0 && M2 * q3' < LIMIT)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, hdiv]
      exact ⟨⟨hS2_gt, hmod⟩, ⟨⟨⟨⟨⟨⟨hq23, hq3_odd_mod⟩, hq3_mod3⟩, hq3_mod5⟩, hq3p1_3⟩, hq3p1_5⟩, hsize1⟩⟩
    exact Bool.false_ne_true (hnot1.symm.trans hbad1_true)
  · have he3_ge2 : 2 ≤ e3 := by omega
    have hdef2 : S2 * (q3 + 1) < 2 * (M2 * q3) := hM2q3_def he3_ge2
    have hlo : S2 < D2 * q3 := by
      have : 2 * M2 = S2 + D2 := by omega
      nlinarith
    have hhi : D2 * q3 < S2 + D2 := by
      have h1 := sigmaPE_mul_sub_lt (p := q3) (by omega) e3
      have h2 : 2 * (M2 * q3 ^ e3) * (q3 - 1) < S2 * (q3 * q3 ^ e3) := by
        calc 2 * (M2 * q3 ^ e3) * (q3 - 1)
            < (2 * (M2 * q3 ^ e3) + delta) * (q3 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = S2 * sigmaPE q3 e3 * (q3 - 1) := by rw [heq]
          _ = S2 * (sigmaPE q3 e3 * (q3 - 1)) := by ring
          _ < S2 * (q3 * q3 ^ e3) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3 : 2 * M2 * (q3 - 1) < S2 * q3 := by
        apply Nat.lt_of_mul_lt_mul_right (a := q3 ^ e3)
        calc 2 * M2 * (q3 - 1) * q3 ^ e3 = 2 * (M2 * q3 ^ e3) * (q3 - 1) := by ring
          _ < S2 * (q3 * q3 ^ e3) := h2
          _ = S2 * q3 * q3 ^ e3 := by ring
      have : 2 * M2 = S2 + D2 := by omega
      zify [show 1 ≤ q3 by omega] at h3
      nlinarith
    have hq3_eq : q3 = S2 / D2 + 1 := by
      have hdm := Nat.div_add_mod S2 D2
      have hmlt := Nat.mod_lt S2 hD2_pos
      have h1 : D2 * (S2 / D2) < D2 * q3 := by omega
      have h2 : S2 / D2 < q3 := Nat.lt_of_mul_lt_mul_left h1
      have h3 : D2 * q3 < D2 * (S2 / D2 + 2) := by rw [Nat.mul_add]; omega
      have h4 : q3 < S2 / D2 + 2 := Nat.lt_of_mul_lt_mul_left h3
      omega
    have hsz2 : M2 * q3 * q3 < LIMIT := by
      have hsq : q3 * q3 ≤ q3 ^ e3 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) he3_ge2
      have : M2 * (q3 * q3) ≤ M2 * q3 ^ e3 := Nat.mul_le_mul_left M2 hsq
      nlinarith
    have hq3_dvd : (S2 - delta) % q3 = 0 := by
      have he3_sub : e3 = (e3 - 1) + 1 := by omega
      rw [he3_sub, sigmaPE_succ_eq, pow_succ'] at heq
      have hmul : S2 - delta = q3 * (2 * M2 * q3 ^ (e3 - 1) - S2 * sigmaPE q3 (e3 - 1)) := by
        zify [show delta ≤ S2 by omega]
        have h1 : (S2 : ℤ) * (1 + (q3 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ)) =
            2 * ((M2 : ℤ) * ((q3 : ℤ) * (q3 ^ (e3 - 1) : ℤ))) + (delta : ℤ) := by exact_mod_cast heq
        have h2 : (S2 : ℤ) - (delta : ℤ) =
            (q3 : ℤ) * (2 * (M2 : ℤ) * (q3 ^ (e3 - 1) : ℤ) - (S2 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ)) := by
          linarith
        have hge : S2 * sigmaPE q3 (e3 - 1) ≤ 2 * M2 * q3 ^ (e3 - 1) := by
          have : (0 : ℤ) ≤ (q3 : ℤ) * (2 * (M2 : ℤ) * (q3 ^ (e3 - 1) : ℤ) - (S2 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ)) := by
            linarith
          have hq3z : (0 : ℤ) < (q3 : ℤ) := by omega
          have hnn := nonneg_of_mul_nonneg_right this hq3z
          exact_mod_cast (show (S2 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ) ≤ 2 * (M2 : ℤ) * (q3 ^ (e3 - 1) : ℤ) by linarith)
        zify [hge]
        exact h2
      rw [hmul, Nat.mul_mod_right]
    have hbad2_true :
        (let q3b := S2 / D2 + 1
         q2 + 2 ≤ q3b && q3b % 2 == 1 && q3b % 3 != 0 && q3b % 5 != 0 &&
         M2 * q3b * q3b < LIMIT && delta < S2 && (S2 - delta) % q3b == 0) = true := by
      simp only [← hq3_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨hq23, hq3_odd_mod⟩, hq3_mod3⟩, hq3_mod5⟩, hsz2⟩, hS2_gt⟩, hq3_dvd⟩
    exact Bool.false_ne_true (hnot2.symm.trans hbad2_true)

private def checkExpMod (p rp : ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, S, pe, se => decide (LIMIT ≤ P * pe * rp) || decide (2 * (P * pe) ≤ S * se)
  | fuel + 1, P, S, pe, se =>
      if LIMIT ≤ P * pe * rp then true
      else if 2 * (P * pe) ≤ S * se then true
      else
        ((se % 3 == 0 || se % 5 == 0) || cont (P * pe) (S * se)) &&
        checkExpMod p rp cont fuel P S (pe * p) (se + pe * p)

private lemma checkExpMod_sound {p rp : ℕ} {cont : ℕ → ℕ → Bool} {Bad : ℕ → ℕ → Prop}
    (hp : 2 ≤ p)
    (hcont : ∀ P' S', cont P' S' = true → Bad P' S')
    {fuel P S k : ℕ}
    (hchk : checkExpMod p rp cont fuel P S (p ^ k) (sigmaPE p k) = true) :
    ∀ e, k ≤ e → P * p ^ e * rp < LIMIT → S * sigmaPE p e < 2 * (P * p ^ e) →
      ¬ 3 ∣ sigmaPE p e → ¬ 5 ∣ sigmaPE p e →
      Bad (P * p ^ e) (S * sigmaPE p e) := by
  induction fuel generalizing k with
  | zero =>
    intro e hke hsz hdef _ _
    simp only [checkExpMod, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
      have : P * p ^ k * rp ≤ P * p ^ e * rp :=
        Nat.mul_le_mul_right rp (Nat.mul_le_mul_left P hpow)
      omega
    · have hmono := sigmaPE_ratio_mono (p := p) (by omega) hke
      have h1 : 2 * (P * p ^ e) * p ^ k ≤ S * sigmaPE p e * p ^ k := by
        calc 2 * (P * p ^ e) * p ^ k
            = 2 * (P * p ^ k) * p ^ e := by ring
          _ ≤ (S * sigmaPE p k) * p ^ e := Nat.mul_le_mul_right _ hab
          _ = S * (sigmaPE p k * p ^ e) := by ring
          _ ≤ S * (sigmaPE p e * p ^ k) := Nat.mul_le_mul_left S hmono
          _ = S * sigmaPE p e * p ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega : 0 < p) k)
      omega
  | succ fuel ih =>
    intro e hke hsz hdef hnd3 hnd5
    simp only [checkExpMod] at hchk
    by_cases hlim : LIMIT ≤ P * p ^ k * rp
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
      have : P * p ^ k * rp ≤ P * p ^ e * rp :=
        Nat.mul_le_mul_right rp (Nat.mul_le_mul_left P hpow)
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * (P * p ^ k) ≤ S * sigmaPE p k
      · have hmono := sigmaPE_ratio_mono (p := p) (by omega) hke
        have h1 : 2 * (P * p ^ e) * p ^ k ≤ S * sigmaPE p e * p ^ k := by
          calc 2 * (P * p ^ e) * p ^ k
              = 2 * (P * p ^ k) * p ^ e := by ring
            _ ≤ (S * sigmaPE p k) * p ^ e := Nat.mul_le_mul_right _ hab
            _ = S * (sigmaPE p k * p ^ e) := by ring
            _ ≤ S * (sigmaPE p e * p ^ k) := Nat.mul_le_mul_left S hmono
            _ = S * sigmaPE p e * p ^ k := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega : 0 < p) k)
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hhere, hnext⟩
        rcases eq_or_lt_of_le hke with rfl | hlt
        · simp only [Bool.or_eq_true, beq_iff_eq] at hhere
          rcases hhere with (h3 | h5) | hc
          · exact absurd (Nat.dvd_of_mod_eq_zero h3) hnd3
          · exact absurd (Nat.dvd_of_mod_eq_zero h5) hnd5
          · exact hcont _ _ hc
        · have hpe : p ^ k * p = p ^ (k + 1) := by rw [pow_succ]
          rw [hpe] at hnext
          have hnext' : checkExpMod p rp cont fuel P S (p ^ (k + 1)) (sigmaPE p (k + 1)) = true := by
            simpa [sigmaPE] using hnext
          exact ih hnext' e (by omega) hsz hdef hnd3 hnd5

private lemma q2_abund_ineq {M1 S1 q2 e2 q3 e3 : ℕ}
    (hS_lt : S1 < 2 * M1) (hq2 : 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hab : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3) :
    (2 * M1 - S1) * q2 * q2 < 2 * S1 * q2 + 2 * M1 := by
  have h1 := sigmaPE_mul_sub_lt (p := q2) hq2 e2
  have h2 := sigmaPE_mul_sub_lt (p := q3) (by omega) e3
  have h3 : 2 * M1 * (q2 - 1) * (q3 - 1) < S1 * q2 * q3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := q2 ^ e2 * q3 ^ e3)
    have hprod : sigmaPE q2 e2 * (q2 - 1) * (sigmaPE q3 e3 * (q3 - 1)) <
        (q2 * q2 ^ e2) * (q3 * q3 ^ e3) := Nat.mul_lt_mul'' h1 h2
    have hmul : 2 * (M1 * q2 ^ e2 * q3 ^ e3) * ((q2 - 1) * (q3 - 1)) <
        S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * ((q2 - 1) * (q3 - 1)) :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
    have hSpos : 0 < S1 := by
      by_contra h0; have : S1 = 0 := by omega
      subst this; simp at hab
    have hmul2 : S1 * (sigmaPE q2 e2 * (q2 - 1) * (sigmaPE q3 e3 * (q3 - 1))) <
        S1 * ((q2 * q2 ^ e2) * (q3 * q3 ^ e3)) := Nat.mul_lt_mul_of_pos_left hprod hSpos
    calc 2 * M1 * (q2 - 1) * (q3 - 1) * (q2 ^ e2 * q3 ^ e3)
        = 2 * (M1 * q2 ^ e2 * q3 ^ e3) * ((q2 - 1) * (q3 - 1)) := by ring
      _ < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * ((q2 - 1) * (q3 - 1)) := hmul
      _ = S1 * (sigmaPE q2 e2 * (q2 - 1) * (sigmaPE q3 e3 * (q3 - 1))) := by ring
      _ < S1 * ((q2 * q2 ^ e2) * (q3 * q3 ^ e3)) := hmul2
      _ = S1 * q2 * q3 * (q2 ^ e2 * q3 ^ e3) := by ring
  have hq3_ratio : q3 * (q2 + 1) ≤ (q3 - 1) * (q2 + 2) := by
    zify [show 1 ≤ q3 by omega]; nlinarith
  have h4 : 2 * M1 * (q2 - 1) * (q2 + 1) * (q3 - 1) < S1 * q2 * (q2 + 2) * (q3 - 1) := by
    calc 2 * M1 * (q2 - 1) * (q2 + 1) * (q3 - 1)
        = (2 * M1 * (q2 - 1) * (q3 - 1)) * (q2 + 1) := by ring
      _ < (S1 * q2 * q3) * (q2 + 1) := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      _ = S1 * q2 * (q3 * (q2 + 1)) := by ring
      _ ≤ S1 * q2 * ((q3 - 1) * (q2 + 2)) := Nat.mul_le_mul_left _ hq3_ratio
      _ = S1 * q2 * (q2 + 2) * (q3 - 1) := by ring
  have h5 : 2 * M1 * (q2 - 1) * (q2 + 1) < S1 * q2 * (q2 + 2) :=
    Nat.lt_of_mul_lt_mul_right h4
  set D1 := 2 * M1 - S1
  have h2M1 : 2 * M1 = S1 + D1 := by omega
  zify [show 1 ≤ q2 by omega] at h5
  have h6 : (2 * (M1 : ℤ)) * ((q2 : ℤ) - 1) * ((q2 : ℤ) + 1) < (S1 : ℤ) * (q2 : ℤ) * ((q2 : ℤ) + 2) := h5
  have h2M1z : (2 * (M1 : ℤ)) = (S1 : ℤ) + (D1 : ℤ) := by exact_mod_cast h2M1
  have h7 : (D1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) < 2 * (S1 : ℤ) * (q2 : ℤ) + 2 * (M1 : ℤ) := by
    have hlhs : ((S1 : ℤ) + (D1 : ℤ)) * ((q2 : ℤ) - 1) * ((q2 : ℤ) + 1) =
        (S1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) + (D1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) - ((S1 : ℤ) + (D1 : ℤ)) := by ring
    have hrhs : (S1 : ℤ) * (q2 : ℤ) * ((q2 : ℤ) + 2) =
        (S1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) + 2 * (S1 : ℤ) * (q2 : ℤ) := by ring
    rw [h2M1z, hlhs, hrhs] at h6
    linarith
  exact_mod_cast h7

private lemma q2_stop_mono {M1 S1 q0 q : ℕ}
    (hlo : S1 < (2 * M1 - S1) * q0) (hle : q0 ≤ q)
    (hstop : 2 * S1 * q0 + 2 * M1 ≤ (2 * M1 - S1) * q0 * q0) :
    2 * S1 * q + 2 * M1 ≤ (2 * M1 - S1) * q * q := by
  set D1 := 2 * M1 - S1
  have hdz : (S1 : ℤ) < (D1 : ℤ) * (q0 : ℤ) := by exact_mod_cast hlo
  have hlez : (q0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hle
  have hsz : 2 * (S1 : ℤ) * (q0 : ℤ) + 2 * (M1 : ℤ) ≤ (D1 : ℤ) * (q0 : ℤ) * (q0 : ℤ) := by
    exact_mod_cast hstop
  have hdiff : (0 : ℤ) ≤ ((q : ℤ) - (q0 : ℤ)) *
      ((D1 : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S1 : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (q : ℤ) - (q0 : ℤ) := by linarith
    have h2 : (0 : ℤ) ≤ (D1 : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S1 : ℤ) := by
      have : (D1 : ℤ) * (q0 : ℤ) ≤ (D1 : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left hlez (by omega)
      linarith
    exact mul_nonneg h1 h2
  have hres : 2 * (S1 : ℤ) * (q : ℤ) + 2 * (M1 : ℤ) ≤ (D1 : ℤ) * (q : ℤ) * (q : ℤ) := by nlinarith
  exact_mod_cast hres

private def checkQ2Inner (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q2 =>
      ((q2 % 3 == 0 || q2 % 5 == 0 || q2 % 7 == 0) ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2)) ||
        checkExpMod q2 (q2 + 2) (checkQ3 q2) 4 M1 S1 q2 (1 + q2)) &&
      checkQ2Inner M1 S1 k (q2 + 2)

private lemma checkQ2Inner_sound {M1 S1 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ2Inner M1 S1 k qStart = true) :
    ∀ q2, qStart ≤ q2 → q2 < qStart + 2 * k → q2 % 2 = 1 →
      ((q2 % 3 == 0 || q2 % 5 == 0 || q2 % 7 == 0) ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2)) ||
        checkExpMod q2 (q2 + 2) (checkQ3 q2) 4 M1 S1 q2 (1 + q2)) = true := by
  induction k generalizing qStart with
  | zero => intro q2 h1 h2; omega
  | succ k ih =>
    intro q2 hlo hhi hodd
    simp only [checkQ2Inner, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (by omega) hchk.2 q2 (by omega) (by omega) hodd

private def checkQ2Blocks (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, q2 =>
      let D1 := 2 * M1 - S1
      decide (LIMIT ≤ M1 * q2 * (q2 + 2)) || decide (2 * S1 * q2 + 2 * M1 ≤ D1 * q2 * q2)
  | b + 1, q2 =>
      let D1 := 2 * M1 - S1
      if LIMIT ≤ M1 * q2 * (q2 + 2) then true
      else if 2 * S1 * q2 + 2 * M1 ≤ D1 * q2 * q2 then true
      else checkQ2Inner M1 S1 64 q2 && checkQ2Blocks M1 S1 b (q2 + 128)

private lemma checkQ2Blocks_sound {M1 S1 b qStart : ℕ}
    (hS_gt : 14 < S1) (hS_lt : S1 < 2 * M1)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S1 < (2 * M1 - S1) * qStart)
    (hchk : checkQ2Blocks M1 S1 b qStart = true) :
    ∀ q2 e2 q3 e3, qStart ≤ q2 → 153 ≤ q2 → q2 + 2 ≤ q3 →
      q2.Prime → q3.Prime → Odd q2 → Odd q3 → 1 ≤ e2 → 1 ≤ e3 →
      M1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      (2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3)) →
      ¬ 3 ∣ sigmaPE q2 e2 → ¬ 5 ∣ sigmaPE q2 e2 →
      ¬ 3 ∣ sigmaPE q3 e3 → ¬ 5 ∣ sigmaPE q3 e3 →
      (S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + 2 ∨
       S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + 14) →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q2 e2 q3 e3 hle _ hq23 _ _ _ _ he2 he3 hsz _ _ _ _ _ _ heq
    simp only [checkQ2Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have : M1 * qStart * (qStart + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
      omega
    · have hab_n : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
        rcases heq with h | h <;> omega
      have hab_q2 : (2 * M1 - S1) * q2 * q2 < 2 * S1 * q2 + 2 * M1 :=
        q2_abund_ineq hS_lt (by omega) hq23 hab_n
      have hmono := q2_stop_mono hqS_lo hle hab
      omega
  | succ b ih =>
    intro q2 e2 q3 e3 hle h153 hq23 hq2p hq3p hq2o hq3o he2 he3 hsz hdef2 hdef3
      h2nd3 h2nd5 h3nd3 h3nd5 heq
    simp only [checkQ2Blocks] at hchk
    by_cases hlim : LIMIT ≤ M1 * qStart * (qStart + 2)
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have : M1 * qStart * (qStart + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * S1 * qStart + 2 * M1 ≤ (2 * M1 - S1) * qStart * qStart
      · have hab_n : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
          rcases heq with h | h <;> omega
        have hab_q2 : (2 * M1 - S1) * q2 * q2 < 2 * S1 * q2 + 2 * M1 :=
          q2_abund_ineq hS_lt (by omega) hq23 hab_n
        have hmono := q2_stop_mono hqS_lo hle hab
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q2 < qStart + 128
        · have hq2_odd_mod : q2 % 2 = 1 := by rcases hq2o with ⟨k, hk⟩; omega
          have hstep := checkQ2Inner_sound hqS_odd hblk q2 hle (by omega) hq2_odd_mod
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
          have h3 : q2 % 3 ≠ 0 := by
            intro h0
            rcases hq2p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          have h5 : q2 % 5 ≠ 0 := by
            intro h0
            rcases hq2p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          have h7 : q2 % 7 ≠ 0 := by
            intro h0
            rcases hq2p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          have hsz_q2 : M1 * q2 * (q2 + 2) < LIMIT := by
            have h1 : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have : M1 * q2 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
            omega
          have hce : checkExpMod q2 (q2 + 2) (checkQ3 q2) 4 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
            rcases hstep with (((h | h) | h) | h) | h
            · exact absurd h h3
            · exact absurd h h5
            · exact absurd h h7
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e2 : M1 * q2 ^ e2 * (q2 + 2) < LIMIT := by
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have : M1 * q2 ^ e2 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
              Nat.mul_le_mul_left _ h2
            omega
          have hBad : ∀ M2 S2, checkQ3 q2 M2 S2 = true →
              (M2 = M1 * q2 ^ e2 ∧ S2 = S1 * sigmaPE q2 e2 → False) := by
            intro M2 S2 hcq ⟨hM, hS⟩
            subst hM; subst hS
            simp only [checkQ3, Bool.and_eq_true] at hcq
            have hS2_gt14 : 14 < S1 * sigmaPE q2 e2 := by
              have := sigmaPE_pos q2 e2; nlinarith
            rcases heq with heq2 | heq14
            · exact checkQ3Delta_sound (by norm_num) h153 hq23 hq3p hq3o he3 (by omega)
                hdef2 hsz hdef3 h3nd3 h3nd5 heq2 hcq.1
            · exact checkQ3Delta_sound (by norm_num) h153 hq23 hq3p hq3o he3 hS2_gt14
                hdef2 hsz hdef3 h3nd3 h3nd5 heq14 hcq.2
          exact checkExpMod_sound (p := q2) (rp := q2 + 2) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd3 h2nd5 ⟨rfl, rfl⟩
        · have hlo2 : S1 < (2 * M1 - S1) * (qStart + 128) := by
            have := Nat.mul_le_mul_left (2 * M1 - S1) (by omega : qStart ≤ qStart + 128)
            omega
          exact ih (by omega) hlo2 hnext q2 e2 q3 e3 (by omega) h153 hq23 hq2p hq3p hq2o hq3o
            he2 he3 hsz hdef2 hdef3 h2nd3 h2nd5 h3nd3 h3nd5 heq

private def checkTailQ2 (q1 M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) then true
  else if 2 * M1 ≤ S1 then true
  else
    let D1 := 2 * M1 - S1
    let q0 := max (q1 + 2) (S1 / D1 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ2Blocks M1 S1 12 qStart

private lemma checkTailQ2_sound {q1 M1 S1 q2 e2 q3 e3 : ℕ}
    (hS_gt : 14 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 153 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq2o : Odd q2) (hq3o : Odd q3)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (M1 * q2))
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef3 : 2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (h2nd3 : ¬ 3 ∣ sigmaPE q2 e2) (h2nd5 : ¬ 5 ∣ sigmaPE q2 e2)
    (h3nd3 : ¬ 3 ∣ sigmaPE q3 e3) (h3nd5 : ¬ 5 ∣ sigmaPE q3 e3)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + 2 ∨
           S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + 14)
    (hchk : checkTailQ2 q1 M1 S1 = true) : False := by
  simp only [checkTailQ2] at hchk
  by_cases hlim : LIMIT ≤ M1 * (q1 + 2) * (q1 + 4)
  · have h1 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h2 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have : M1 * (q1 + 2) * (q1 + 4) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
    omega
  · rw [if_neg hlim, if_neg (by omega : ¬ 2 * M1 ≤ S1)] at hchk
    set D1 := 2 * M1 - S1
    have hD1_pos : 0 < D1 := by omega
    set q0 := max (q1 + 2) (S1 / D1 + 1)
    set qStart := if q0 % 2 == 0 then q0 + 1 else q0
    have hq2_gt_SD : S1 / D1 + 1 ≤ q2 := by
      have hSq2 : S1 < D1 * q2 := by
        have : 2 * M1 = S1 + D1 := by omega
        nlinarith
      have hdm := Nat.div_add_mod S1 D1
      have h1 : D1 * (S1 / D1) < D1 * q2 := by omega
      have h2 : S1 / D1 < q2 := Nat.lt_of_mul_lt_mul_left h1
      omega
    have hq0_le : q0 ≤ q2 := max_le hq12 hq2_gt_SD
    have hq2_odd_mod : q2 % 2 = 1 := by rcases hq2o with ⟨k, hk⟩; omega
    have hqStart_le : qStart ≤ q2 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · omega
    have hqStart_odd : qStart % 2 = 1 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · simp only [beq_iff_eq] at h; omega
    have hqStart_lo : S1 < D1 * qStart := by
      have h1 : S1 / D1 + 1 ≤ qStart := by
        have : S1 / D1 + 1 ≤ q0 := le_max_right _ _
        dsimp only [qStart]; split_ifs <;> omega
      have hdm := Nat.div_add_mod S1 D1
      have hmlt := Nat.mod_lt S1 hD1_pos
      have h2 := Nat.mul_le_mul_left D1 h1
      rw [Nat.mul_add, mul_one] at h2
      omega
    exact checkQ2Blocks_sound hS_gt hS_lt hqStart_odd hqStart_lo hchk
      q2 e2 q3 e3 hqStart_le (by omega) hq23 hq2p hq3p hq2o hq3o he2 he3 hsz
      hdef2 hdef3 h2nd3 h2nd5 h3nd3 h3nd5 heq


private def checkQ1Range (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, q1 =>
      ((q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) &&
      checkQ1Range P S cnt (q1 + 2)

private lemma checkQ1Range_sound {P S cnt qLo : ℕ}
    (hqLo_odd : qLo % 2 = 1) (hchk : checkQ1Range P S cnt qLo = true) :
    ∀ q1, qLo ≤ q1 → q1 < qLo + 2 * cnt → q1 % 2 = 1 →
      ((q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) = true := by
  induction cnt generalizing qLo with
  | zero => intro q1 h1 h2; omega
  | succ cnt ih =>
    intro q1 hlo hhi hodd
    simp only [checkQ1Range, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (by omega) hchk.2 q1 (by omega) (by omega) hodd

private abbrev P111 : ℕ := 178923675
private abbrev S111 : ℕ := 355247104
private abbrev P113 : ℕ := 4079638713675
private abbrev S113 : ℕ := 8100344465408
private abbrev P131 : ℕ := 665774994675
private abbrev S131 : ℕ := 1322229721088
private abbrev P411 : ℕ := 9063020909775
private abbrev S411 : ℕ := 18007485050368

private lemma cert_111a : checkQ1Range P111 S111 65 153 = true := by decide +kernel
private lemma cert_111b : checkQ1Range P111 S111 64 283 = true := by decide +kernel
private lemma cert_113 : checkQ1Range P113 S113 130 153 = true := by decide +kernel
private lemma cert_131 : checkQ1Range P131 S131 137 153 = true := by decide +kernel
private lemma cert_411 : checkQ1Range P411 S411 152 153 = true := by decide +kernel

private lemma cert_all_111 {q1 : ℕ} (hlo : 153 ≤ q1) (hhi : q1 < 411) (hodd : q1 % 2 = 1) :
    ((q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0) ||
      checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P111 S111 q1 (1 + q1)) = true := by
  by_cases h1 : q1 < 283
  · exact checkQ1Range_sound (by norm_num) cert_111a q1 hlo (by omega) hodd
  · exact checkQ1Range_sound (by norm_num) cert_111b q1 (by omega) (by omega) hodd

/- ### 5. Unified tuple refutation and full exponent collapse -/

private lemma close_tuple {P S qCap q1 e1 q2 e2 q3 e3 : ℕ}
    (hS_gt14 : 14 < S) (hqCap_lo : 2 ≤ qCap)
    (hcap : S * qCap * (qCap + 2) * (qCap + 4) ≤ 2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3))
    (hcert : ∀ q, 153 ≤ q → q < qCap → q % 2 = 1 →
      ((q % 3 == 0 || q % 5 == 0 || q % 7 == 0) ||
        checkExpMod q ((q + 2) * (q + 4)) (checkTailQ2 q) 4 P S q (1 + q)) = true)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 153 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hsz : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef1 : S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1))
    (hdef_q2 : S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2))
    (hdef2 : S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2))
    (hdef3 : 2 ≤ e3 →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3))
    (h1nd3 : ¬ 3 ∣ sigmaPE q1 e1) (h1nd5 : ¬ 5 ∣ sigmaPE q1 e1)
    (h2nd3 : ¬ 3 ∣ sigmaPE q2 e2) (h2nd5 : ¬ 5 ∣ sigmaPE q2 e2)
    (h3nd3 : ¬ 3 ∣ sigmaPE q3 e3) (h3nd5 : ¬ 5 ∣ sigmaPE q3 e3)
    (heq : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
             2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 2 ∨
           S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
             2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + 14) : False := by
  have hq1_lt : q1 < qCap := by
    by_contra h
    have hq1_ge : qCap ≤ q1 := by omega
    have hb1 := sigmaPE_bound_step (p := qCap) (q := q1) (e := e1) hqCap_lo hq1_ge
    have hb2 := sigmaPE_bound_step (p := qCap + 2) (q := q2) (e := e2) (by omega) (by omega)
    have hb3 := sigmaPE_bound_step (p := qCap + 4) (q := q3) (e := e3) (by omega) (by omega)
    have hsub2 : qCap + 2 - 1 = qCap + 1 := by omega
    have hsub3 : qCap + 4 - 1 = qCap + 3 := by omega
    rw [hsub2] at hb2
    rw [hsub3] at hb3
    have hprod12 := Nat.mul_lt_mul'' hb1 hb2
    have hprod123 := Nat.mul_lt_mul'' hprod12 hb3
    have hmul : S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) * (sigmaPE q3 e3 * (qCap + 3))) <
        S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) * ((qCap + 4) * q3 ^ e3)) :=
      Nat.mul_lt_mul_of_pos_left hprod123 (by omega)
    have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
        S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
      rcases heq with h | h <;> omega
    have hpos_den : 0 < (qCap - 1) * (qCap + 1) * (qCap + 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hlt_rhs : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) <
        (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
      calc 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3))
          < (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) :=
            Nat.mul_lt_mul_of_pos_right hAb hpos_den
        _ = S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) * (sigmaPE q3 e3 * (qCap + 3))) := by ring
        _ < S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) * ((qCap + 4) * q3 ^ e3)) := hmul
        _ = (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
    have hle_rhs : (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ≤
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) := by
      have := Nat.mul_le_mul_right (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) hcap
      calc (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
          ≤ (2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := this
        _ = 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) := by ring
    omega
  have hq1_odd_mod : q1 % 2 = 1 := by rcases hq1o with ⟨k, hk⟩; omega
  have hstep := hcert q1 hq1_lo hq1_lt hq1_odd_mod
  simp only [Bool.or_eq_true, beq_iff_eq] at hstep
  have h3 : q1 % 3 ≠ 0 := by
    intro h0
    rcases hq1p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h5 : q1 % 5 ≠ 0 := by
    intro h0
    rcases hq1p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h7 : q1 % 7 ≠ 0 := by
    intro h0
    rcases hq1p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hce : checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
    rcases hstep with ((h | h) | h) | h
    · exact absurd h h3
    · exact absurd h h5
    · exact absurd h h7
    · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
  have hsz_e1 : P * q1 ^ e1 * ((q1 + 2) * (q1 + 4)) < LIMIT := by
    have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h23 : (q1 + 2) * (q1 + 4) ≤ q2 ^ e2 * q3 ^ e3 := Nat.mul_le_mul h2 h3
    have hmul := Nat.mul_le_mul_left (P * q1 ^ e1) h23
    have hassoc : P * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3) = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
  have hBad : ∀ M1 S1, checkTailQ2 q1 M1 S1 = true →
      (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
    intro M1 S1 hct ⟨hM, hS⟩
    subst hM; subst hS
    have hS1_gt : 14 < S * sigmaPE q1 e1 := by
      have := sigmaPE_pos q1 e1; nlinarith
    exact checkTailQ2_sound hS1_gt hdef1 hq1_lo hq12 hq23 hq2p hq3p hq2o hq3o he2 he3
      hsz hdef_q2 hdef2 hdef3 h2nd3 h2nd5 h3nd3 h3nd5 heq hct
  exact checkExpMod_sound (p := q1) (rp := (q1 + 2) * (q1 + 4)) (by omega) hBad hce e1 he1
    hsz_e1 hdef1 h1nd3 h1nd5 ⟨rfl, rfl⟩

private lemma close_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 153 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) : False := by
  have hdelta := delta_in_2_14_of_box ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23
    hq1o hq2o hq3o hn_lt hw hdef
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hndq1 : ¬ q1 ∣ 525 * 37 ^ a * 61 ^ b * 151 ^ c := ndvd_prefix3_of_gt151 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix3_of_gt151 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix3_of_gt151 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hsig_P : ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c := sig_prefix3
  have hsig_M1 : ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_P]
  have hsig_M2 : ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_n : ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  dsimp only at hdelta
  rw [hsig_n] at hdelta
  -- 3 and 5 cannot divide sigma(n) since 3 | n, 5 | n, and Δ ∈ {2, 14}
  have hnd3_all : ¬ 3 ∣ 992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    intro h3
    have h3n : 3 ∣ 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      ⟨175 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by ring⟩
    rcases hdelta with h | h
    · have : 3 ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3n 2)).mp (h ▸ h3)
      omega
    · have : 3 ∣ 14 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3n 2)).mp (h ▸ h3)
      omega
  have hnd5_all : ¬ 5 ∣ 992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    intro h5
    have h5n : 5 ∣ 525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
      ⟨105 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by ring⟩
    rcases hdelta with h | h
    · have : 5 ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h5n 2)).mp (h ▸ h5)
      omega
    · have : 5 ∣ 14 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h5n 2)).mp (h ▸ h5)
      omega
  -- Size caps: a ≤ 4, b ≤ 4, c ≤ 3
  have htail_ge : 3723255 ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have h1 : 153 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
    have h2 : 155 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : 157 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have hp1 := Nat.mul_le_mul h1 h2
    have hp2 := Nat.mul_le_mul hp1 h3
    omega
  have hP_lt : 525 * 37 ^ a * 61 ^ b * 151 ^ c * 3723255 < LIMIT := by
    have hmul := Nat.mul_le_mul_left (525 * 37 ^ a * 61 ^ b * 151 ^ c) htail_ge
    have hassoc : 525 * 37 ^ a * 61 ^ b * 151 ^ c * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have ha_le : a ≤ 4 := by
    by_contra h
    have h1 : 37 ^ 5 ≤ 37 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 61 ≤ 61 ^ b := le_pow_of_pos 61 hb
    have h3 : 151 ≤ 151 ^ c := le_pow_of_pos 151 hc
    have hp1 := Nat.mul_le_mul_left 525 h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul_right 3723255 hp3
    have hbig : LIMIT ≤ 525 * 37 ^ 5 * 61 * 151 * 3723255 := by norm_num [LIMIT]
    omega
  have hb_le : b ≤ 4 := by
    by_contra h
    have h1 : 37 ≤ 37 ^ a := le_pow_of_pos 37 ha
    have h2 : 61 ^ 5 ≤ 61 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 151 ≤ 151 ^ c := le_pow_of_pos 151 hc
    have hp1 := Nat.mul_le_mul_left 525 h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul_right 3723255 hp3
    have hbig : LIMIT ≤ 525 * 37 * 61 ^ 5 * 151 * 3723255 := by norm_num [LIMIT]
    omega
  have hc_le : c ≤ 3 := by
    by_contra h
    have h1 : 37 ≤ 37 ^ a := le_pow_of_pos 37 ha
    have h2 : 61 ≤ 61 ^ b := le_pow_of_pos 61 hb
    have h3 : 151 ^ 4 ≤ 151 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp1 := Nat.mul_le_mul_left 525 h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul_right 3723255 hp3
    have hbig : LIMIT ≤ 525 * 37 * 61 * 151 ^ 4 * 3723255 := by norm_num [LIMIT]
    omega
  -- Modular elimination of a ∈ {2,3}, b ∈ {2,4}, c = 2
  have ha_ne2 : a ≠ 2 := by
    intro h; subst h
    have h3 : 3 ∣ sigmaPE 37 2 := by decide
    exact hnd3_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _) _) _) _)
  have ha_ne3 : a ≠ 3 := by
    intro h; subst h
    have h5 : 5 ∣ sigmaPE 37 3 := by decide
    exact hnd5_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _) _) _) _) _)
  have hb_ne2 : b ≠ 2 := by
    intro h; subst h
    have h3 : 3 ∣ sigmaPE 61 2 := by decide
    exact hnd3_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _) _) _)
  have hb_ne4 : b ≠ 4 := by
    intro h; subst h
    have h5 : 5 ∣ sigmaPE 61 4 := by decide
    exact hnd5_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _) _) _) _)
  have hc_ne2 : c ≠ 2 := by
    intro h; subst h
    have h3 : 3 ∣ sigmaPE 151 2 := by decide
    exact hnd3_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h3 _) _) _) _)
  -- Extract proper-divisor deficiencies and coprimality once for general (a, b, c)
  have hdef_M1 : 992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 <
      2 * (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge (by have := le_pow_of_pos q3 he3; omega : 2 ≤ q3 ^ e3)
        (by positivity : 0 < q2 ^ e2)) (by ring)
  have hdef_M1q2 : 992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * (q2 + 1) <
      2 * (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2) := by
    have hsig_M1q2 : ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2).divisors, x =
        992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * (q2 + 1) := by
      have := sig_mul_pow hq2p hndq2 1
      rw [hsig_M1, show q2 ^ 1 = q2 from pow_one q2, sigmaPE_one] at this; exact this
    rw [← hsig_M1q2]
    have hp2 : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he2, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge (by have := le_pow_of_pos q3 he3; omega : 2 ≤ q3 ^ e3)
        (by positivity : 0 < q2 ^ (e2 - 1))) (by rw [hp2]; ring)
  have hdef_M2 : 992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q3 he3)) rfl
  have hdef_M2q3 : 2 ≤ e3 →
      992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3) := by
    intro he3_ge2
    have hsig_M2q3 : ∑ x ∈ (525 * 37 ^ a * 61 ^ b * 151 ^ c * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        992 * sigmaPE 37 a * sigmaPE 61 b * sigmaPE 151 c * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have := sig_mul_pow hq3p hndq3 1
      rw [hsig_M2, show q3 ^ 1 = q3 from pow_one q3, sigmaPE_one] at this; exact this
    rw [← hsig_M2q3]
    have hp3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he3, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q3 (show 1 ≤ e3 - 1 by omega))) (by rw [hp3]; ring)
  have h1nd3 : ¬ 3 ∣ sigmaPE q1 e1 := fun h => hnd3_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have h1nd5 : ¬ 5 ∣ sigmaPE q1 e1 := fun h => hnd5_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have h2nd3 : ¬ 3 ∣ sigmaPE q2 e2 := fun h => hnd3_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have h2nd5 : ¬ 5 ∣ sigmaPE q2 e2 := fun h => hnd5_all (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have h3nd3 : ¬ 3 ∣ sigmaPE q3 e3 := fun h => hnd3_all (dvd_mul_of_dvd_right h _)
  have h3nd5 : ¬ 5 ∣ sigmaPE q3 e3 := fun h => hnd5_all (dvd_mul_of_dvd_right h _)
  -- Dispatch on (a, b, c) ∈ {1, 4} × {1, 3} × {1, 3}
  have ha_cases : a = 1 ∨ a = 4 := by omega
  have hb_cases : b = 1 ∨ b = 3 := by omega
  have hc_cases : c = 1 ∨ c = 3 := by omega
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
  · -- (1, 1, 1)
    have hPeq : 525 * 37 ^ 1 * 61 ^ 1 * 151 ^ 1 = P111 := by norm_num [P111]
    have hSeq : 992 * sigmaPE 37 1 * sigmaPE 61 1 * sigmaPE 151 1 = S111 := by decide
    rw [hPeq] at hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    rw [hSeq] at hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    exact close_tuple (P := P111) (S := S111) (qCap := 411) (by norm_num [S111]) (by norm_num)
      (by norm_num [P111, S111]) (fun q h1 h2 h3 => cert_all_111 h1 h2 h3)
      he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o
      hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 h1nd3 h1nd5 h2nd3 h2nd5 h3nd3 h3nd5 hdelta
  · -- (1, 1, 3)
    have hPeq : 525 * 37 ^ 1 * 61 ^ 1 * 151 ^ 3 = P113 := by norm_num [P113]
    have hSeq : 992 * sigmaPE 37 1 * sigmaPE 61 1 * sigmaPE 151 3 = S113 := by decide
    rw [hPeq] at hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    rw [hSeq] at hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    exact close_tuple (P := P113) (S := S113) (qCap := 413) (by norm_num [S113]) (by norm_num)
      (by norm_num [P113, S113]) (fun q h1 h2 h3 => checkQ1Range_sound (by norm_num) cert_113 q h1 (by omega) h3)
      he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o
      hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 h1nd3 h1nd5 h2nd3 h2nd5 h3nd3 h3nd5 hdelta
  · -- (1, 3, 1)
    have hPeq : 525 * 37 ^ 1 * 61 ^ 3 * 151 ^ 1 = P131 := by norm_num [P131]
    have hSeq : 992 * sigmaPE 37 1 * sigmaPE 61 3 * sigmaPE 151 1 = S131 := by decide
    rw [hPeq] at hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    rw [hSeq] at hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    exact close_tuple (P := P131) (S := S131) (qCap := 427) (by norm_num [S131]) (by norm_num)
      (by norm_num [P131, S131]) (fun q h1 h2 h3 => checkQ1Range_sound (by norm_num) cert_131 q h1 (by omega) h3)
      he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o
      hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 h1nd3 h1nd5 h2nd3 h2nd5 h3nd3 h3nd5 hdelta
  · -- (1, 3, 3): size
    have hbig : LIMIT ≤ 525 * 37 ^ 1 * 61 ^ 3 * 151 ^ 3 * 3723255 := by norm_num [LIMIT]
    omega
  · -- (4, 1, 1)
    have hPeq : 525 * 37 ^ 4 * 61 ^ 1 * 151 ^ 1 = P411 := by norm_num [P411]
    have hSeq : 992 * sigmaPE 37 4 * sigmaPE 61 1 * sigmaPE 151 1 = S411 := by decide
    rw [hPeq] at hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    rw [hSeq] at hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdelta
    exact close_tuple (P := P411) (S := S411) (qCap := 457) (by norm_num [S411]) (by norm_num)
      (by norm_num [P411, S411]) (fun q h1 h2 h3 => checkQ1Range_sound (by norm_num) cert_411 q h1 (by omega) h3)
      he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o
      hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 h1nd3 h1nd5 h2nd3 h2nd5 h3nd3 h3nd5 hdelta
  · -- (4, 1, 3): size
    have hbig : LIMIT ≤ 525 * 37 ^ 4 * 61 ^ 1 * 151 ^ 3 * 3723255 := by norm_num [LIMIT]
    omega
  · -- (4, 3, 1): size
    have hbig : LIMIT ≤ 525 * 37 ^ 4 * 61 ^ 3 * 151 ^ 1 * 3723255 := by norm_num [LIMIT]
    omega
  · -- (4, 3, 3): size
    have hbig : LIMIT ≤ 525 * 37 ^ 4 * 61 ^ 3 * 151 ^ 3 * 3723255 := by norm_num [LIMIT]
    omega

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x5, _ | ⟨x7, _ | ⟨x37, _ | ⟨x61, _ | ⟨x151, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, _, h3fix⟩, ⟨_, h5eq, _, h5fix⟩, ⟨_, h7eq, _, h7fix⟩,
    ⟨_, h37eq, ha, _⟩, ⟨_, h61eq, hb, _⟩, ⟨_, h151eq, hc, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2, hq23, _, hq3p, hq3o, he3, _⟩
  have h3e : x3.2 = 1 := (h3fix trivial).symm
  have h5e : x5.2 = 2 := (h5fix trivial).symm
  have h7e : x7.2 = 1 := (h7fix trivial).symm
  have hn_eq :
      (([x3, x5, x7, x37, x61, x151] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
        525 * 37 ^ x37.2 * 61 ^ x61.2 * 151 ^ x151.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h5eq, ← h7eq, ← h37eq,
      ← h61eq, ← h151eq, h3e, h5e, h7e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o hn_lt hw hdef

end Erdos470Cutoff153H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 :=
  Erdos470Cutoff153H3.h3_proof
