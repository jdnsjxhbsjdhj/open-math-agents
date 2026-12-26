import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd Weird Numbers Below `10^21`: Cutoff-75 `H1` Closure

Proves `OMA.R_Erdos470_..._R1_H3_R1_H2_R1.H1`:
`closes [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false), (23, 1, false), (73, 1, false)] 75 2 (10 ^ 21)`.

## Attribution
- Problem: Erdős Problem #470 (`odd_weird_10_pow_21`).
- Prior mathematics: Wenjie Fang, *There is no odd weird number below `10^21`*
  (`arXiv:2207.12906`), Section 3 primitive-abundant / odd-weird branch-and-bound.
- Defining reduction: `reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.lean`
  (parent `8b9d5427fe43eb7b169e180675cb8f6ac2053c54`).
- Proof adaptation: adapted by `@bdolan02` from prior checked Erdős #470 interval-lifting
  and recursive small-excess DFS certificates (including cutoff 69 `H3`, cutoff 721 `H2`,
  and cutoff 741 `H4`).

## Proof Overview
1. Since `75 = 3 * 25`, `77 = 7 * 11`, and `81 = 9 * 9` are composite, any odd primes
   `75 ≤ q1 < q2` satisfy `79 ≤ q1` and `83 ≤ q2`.
2. Every admissible `n < 10^21` satisfies the uniform geometric-series ceiling
   `10 * σ(n) < 21 * n`, i.e., `10 * Δ < n` where `Δ = σ(n) - 2n`.
3. **Large excess (`Δ ≥ 19`):** Base `73,359 = 27 * 11 * 13 * 19` certifies
   `CoversDiv 73359 19 61022` via `seed7 = [1, 3, 9, 11, 13, 19, 27]` (`[19, 64]`) and 24
   greedy divisor insertions (`decide +kernel`). Residue-complete lifting (`coversDiv_mul_res`)
   lifts across `3^(e3-3)`, `11^(e11-1)`, `13^(e13-1)`, `19^(e19-1)` using `R3 = [1, 11]`,
   `R11 = [1, 3, 9, 13, 19]`, `R13 = [1, 3, 9, 11, 19]`, `R19 = [1, 3, 9, 11, 13]`, and
   multiplicative lifting (`coversDiv_mul_pow`) lifts across `23^e23, 73^e73, q1^e1, q2^e2`
   (splitting `152 * 10^9 ≤ P1` vs `P1 < 152 * 10^9` to certify `19 * q2 ≤ U3 + 1`), giving
   `Δ < n / 10 ≤ U4` and contradicting `n.Weird`.
4. **Small excess (`Δ < 19`):** Since `3^4 * 11^2 * 13^2 * 19^2 * 23^2 * 73^2 * 79^2 * 83^2 > 10^21`,
   at least one exponent is odd, so `2 ∣ σ(n)` and `2 ∣ Δ`. Proper two-divisor subsets
   `{1,3}`, `{1,9}`, `{1,11}`, `{1,13}`, `{3,13}` close `Δ ∈ {4, 10, 12, 14, 16}`, leaving
   `Δ ∈ {2, 6, 8, 18}`.
5. **Exact `Δ ∈ {2, 6, 8, 18}` recursive DFS:** A verified recursive checker (`checkExpFor`,
   `checkLeaf`, `checkQ1Loop`, `checkE1Loop`, `checkDelta`, `checkE2Loop`) pruned by `badMod`
   (`27, 11, 13, 19, 23, 73 ∤ σ(n)`), proper-divisor deficiency, abundance upper bounds
   (`q1_lt_of_ab`), `D1 ∣ (S1 - Δ)` at `e2 = 1`, and `unique_q2_of_delta_ge2` at `e2 ≥ 2`
   exhausts all surviving prefixes below `10^21` in four pure `decide +kernel` shards
   (`e3 = 3`, `e3 = 6`, `e3 = 7`, `e3 ≥ 8`, with `e3 = 4, 5` eliminated by `11 ∣ 121` and
   `13 ∣ 364`).
-/

namespace Erdos470S75H1

private abbrev BOUND : ℕ := 10 ^ 21

/- ### Part 1: Arithmetic helpers for `sigmaPE`, divisors, and deficiency -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = p * sigmaPE p e + 1 := by
  induction e with
  | zero => simp [sigmaPE]; ring
  | succ k ih =>
    change sigmaPE p (k + 1) + p ^ (k + 2) = p * sigmaPE p (k + 1) + 1
    have hp : p ^ (k + 2) = p * p ^ (k + 1) := by ring
    calc sigmaPE p (k + 1) + p ^ (k + 2)
        = (p * sigmaPE p k + 1) + p * p ^ (k + 1) := by rw [ih, hp]
      _ = p * (sigmaPE p k + p ^ (k + 1)) + 1 := by ring
      _ = p * sigmaPE p (k + 1) + 1 := rfl

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have hstep : sigmaPE p (k + 1) * (p - 1) + 1 =
        (sigmaPE p k * (p - 1) + 1) + p ^ (k + 1) * (p - 1) := by
      simp only [sigmaPE]; ring
    rw [hstep, ih]
    have hmul : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1)
          = p ^ (k + 1) * ((p - 1) + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [Nat.sub_add_cancel hp]
    have hp2 : p ^ (k + 1 + 1) = p ^ (k + 1) * p := by ring
    omega

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_lt_mul_of_le {q r e : ℕ} (hq : 2 ≤ q) (hle : q ≤ r) :
    (q - 1) * sigmaPE r e < q * r ^ e := by
  have h1 : (r - 1) * sigmaPE r e < r * r ^ e := sigmaPE_lt_mul r e (by omega)
  have h2 : (q - 1) * r ≤ q * (r - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hr1 : r = (r - 1) + 1 := by omega
    nlinarith
  have h3 : (q - 1) * r * sigmaPE r e ≤ q * ((r - 1) * sigmaPE r e) := by
    calc (q - 1) * r * sigmaPE r e = ((q - 1) * r) * sigmaPE r e := rfl
      _ ≤ (q * (r - 1)) * sigmaPE r e := Nat.mul_le_mul_right _ h2
      _ = q * ((r - 1) * sigmaPE r e) := by ring
  have h4 : q * ((r - 1) * sigmaPE r e) < q * (r * r ^ e) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h5 : r * ((q - 1) * sigmaPE r e) < r * (q * r ^ e) := by
    calc r * ((q - 1) * sigmaPE r e) = (q - 1) * r * sigmaPE r e := by ring
      _ < q * (r * r ^ e) := lt_of_le_of_lt h3 h4
      _ = r * (q * r ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma sigmaPE_even_of_odd_exp {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    simp only [Nat.zero_add, sigmaPE, pow_one]
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2]
    change 2 ∣ (sigmaPE p (2 * m + 1) + p ^ (2 * m + 2) + p ^ (2 * m + 3))
    rcases ih with ⟨a, ha⟩
    have ho1 : Odd (p ^ (2 * m + 2)) := hp.pow
    have ho2 : Odd (p ^ (2 * m + 3)) := hp.pow
    rcases ho1 with ⟨b, hb⟩
    rcases ho2 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by omega⟩

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  rcases Nat.exists_eq_add_of_le he with ⟨k, rfl⟩
  induction k with
  | zero => simp [sigmaPE]
  | succ m ih =>
    have h : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h]; simp only [sigmaPE]; omega

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ k => simp only [sigmaPE]; omega

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hmul := h1.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hmul

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma prime_mod_ne_zero {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    q % p ≠ 0 := by
  intro h0
  have hd : p ∣ q := Nat.dvd_of_mod_eq_zero h0
  rcases hq.eq_one_or_self_of_dvd p hd with h1 | h2
  · exact hp.ne_one h1
  · omega

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsum_all : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
    rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT_sub
  omega

private lemma deficient_mul_lt {d n : ℕ} (hd_dvd : d ∣ n) (hd_lt : d < n)
    (hD : ∀ x ∈ n.properDivisors, x.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have hdef : d.Deficient := hD d hmem
  have h1 : ∑ x ∈ d.properDivisors, x < d := by simpa [Nat.Deficient] using hdef
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; rw [zero_dvd_iff] at hd_dvd; omega
  have hdiv : ∑ x ∈ d.divisors, x = d + ∑ x ∈ d.properDivisors, x := by
    rw [← Nat.cons_self_properDivisors hd_pos.ne', Finset.sum_cons]
  have hprop : ∑ x ∈ d.properDivisors, x < d := h1
  omega

private lemma def_of_mul_factor {d n S : ℕ} (k : ℕ) (hd : 0 < d) (hk : 1 < k)
    (hn : n = d * k) (hsig : ∑ x ∈ d.divisors, x = S)
    (hD : ∀ x ∈ n.properDivisors, x.Deficient) : S < 2 * d := by
  rw [← hsig]
  exact deficient_mul_lt ⟨k, hn⟩ (hn ▸ lt_mul_of_one_lt_right hd hk) hD

/- ### Part 2: Certified base-`73359` divisor interval, residue lifting, and multiplicative lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: xs =>
    if iv.2 + 1 < x.1 then iv :: x :: xs
    else if x.2 + 1 < iv.1 then x :: insertIv iv xs
    else insertIv (min iv.1 x.1, max iv.2 x.2) xs

private def unionIvs (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => acc
  | iv :: rest => unionIvs (insertIv iv acc) rest

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs ivs (ivs.map fun (a, b) => (a + d, b + d))

private def inIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv : ∀ {iv : ℕ × ℕ} {xs : List (ℕ × ℕ)} {t : ℕ},
    inIvs (insertIv iv xs) t → (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs xs t
  | iv, [], t, h => by
    rcases h with ⟨x, hx, h1, h2⟩
    simp only [insertIv, List.mem_singleton] at hx
    subst hx
    exact Or.inl ⟨h1, h2⟩
  | iv, x :: xs, t, h => by
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl ⟨hy1, hy2⟩
      · exact Or.inr ⟨y, hy', hy1, hy2⟩
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ⟨y, List.mem_cons_self, hy1, hy2⟩
      · rcases inIvs_insertIv ⟨y, hy', hy1, hy2⟩ with hiv | hxs
        · exact Or.inl hiv
        · rcases hxs with ⟨z, hz, hz1, hz2⟩
          exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩
    · rcases inIvs_insertIv h with ⟨hlo, hhi⟩ | hxs
      · by_cases ht : t ≤ iv.2
        · by_cases ht' : iv.1 ≤ t
          · exact Or.inl ⟨ht', ht⟩
          · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
      · rcases hxs with ⟨z, hz, hz1, hz2⟩
        exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩

private lemma inIvs_unionIvs {acc rest : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (unionIvs acc rest) t) : inIvs rest t ∨ inIvs acc t := by
  induction rest generalizing acc with
  | nil => exact Or.inr h
  | cons iv rest ih =>
    rcases ih h with hR | hA
    · rcases hR with ⟨x, hx, h1, h2⟩
      exact Or.inl ⟨x, List.mem_cons_of_mem iv hx, h1, h2⟩
    · rcases inIvs_insertIv hA with ⟨h1, h2⟩ | hAcc
      · exact Or.inl ⟨iv, List.mem_cons_self, h1, h2⟩
      · exact Or.inr hAcc

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs (subsetSumIvs l) t →
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], _, t, h => by
    rcases h with ⟨iv, hiv, hlo, hhi⟩
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]; omega
  | d :: ds, hnd, t, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_nmem, hds_nd⟩
    unfold subsetSumIvs at h
    rcases inIvs_unionIvs h with hshift | hkeep
    · rcases hshift with ⟨iv, hiv, hlo, hhi⟩
      rcases List.mem_map.mp hiv with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at hlo hhi
      have hge : d ≤ t := by omega
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        subsetSumIvs_sound ds hds_nd (t - d) ⟨(a, b), hab, by omega, by omega⟩
      have hd_nmemT : d ∉ T := fun hdT =>
        hd_nmem (List.mem_toFinset.mp (hT_sub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hxT)))
      · rw [Finset.sum_insert hd_nmemT, hT_sum]; omega
    · obtain ⟨T, hT_sub, hT_sum⟩ := subsetSumIvs_sound ds hds_nd t hkeep
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hx)))

private def CoversFinset (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def CoversDiv (m L U : ℕ) : Prop :=
  CoversFinset m.divisors L U

private lemma coversFinset_insert {S : Finset ℕ} {x L U : ℕ}
    (hcov : CoversFinset S L U) (hx_nmem : x ∉ S) (hx_le : x + L ≤ U + 1) :
    CoversFinset (insert x S) L (U + x) := by
  intro t hlo hhi
  by_cases hle : t ≤ U
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t hlo hle
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x S), hT_sum⟩
  · have hlo' : L ≤ t - x := by omega
    have hhi' : t - x ≤ U := by omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov (t - x) hlo' hhi'
    have hx_nmemT : x ∉ T := fun hxT => hx_nmem (hT_sub hxT)
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert hx_nmemT, hT_sum]; omega

private def checkInsertChain (L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | U, x :: xs => decide (x + L ≤ U + 1) && checkInsertChain L (U + x) xs

private lemma coversFinset_chain {L : ℕ} :
    ∀ (ds : List ℕ) (S : Finset ℕ) (U : ℕ),
      CoversFinset S L U →
      ds.Nodup →
      (∀ x ∈ ds, x ∉ S) →
      checkInsertChain L U ds = true →
      CoversFinset (ds.toFinset ∪ S) L (U + ds.sum)
  | [], S, U, hcov, _, _, _ => by simpa using hcov
  | x :: xs, S, U, hcov, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h1 := coversFinset_insert hcov (hdisj x List.mem_cons_self) hchk.1
    have hdisj' : ∀ y ∈ xs, y ∉ insert x S := by
      intro y hy hmem
      rcases Finset.mem_insert.mp hmem with rfl | hyS
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hyS
    have h2 := coversFinset_chain xs (insert x S) (U + x) h1 hnd.2 hdisj' hchk.2
    have hset : xs.toFinset ∪ insert x S = (x :: xs).toFinset ∪ S := by
      ext z; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
    have hsum : U + x + xs.sum = U + (x :: xs).sum := by simp [add_assoc]
    rwa [hset, hsum] at h2

private def seed7 : List ℕ := [1, 3, 9, 11, 13, 19, 27]

private def rest24 : List ℕ :=
  [33, 39, 57, 99, 117, 143, 171, 209, 247, 297, 351, 429, 513, 627, 741,
   1287, 1881, 2223, 2717, 3861, 5643, 6669, 8151, 24453]

private lemma seed_73359_ok :
    seed7.Nodup ∧ (19, 64) ∈ subsetSumIvs seed7 ∧
    rest24.Nodup ∧ (∀ x ∈ rest24, x ∉ seed7) ∧
    checkInsertChain 19 64 rest24 = true ∧ 64 + rest24.sum = 61022 ∧
    (∀ d ∈ rest24 ++ seed7, d ∣ 73359) := by
  decide +kernel

private lemma coversDiv_73359 : CoversDiv 73359 19 61022 := by
  have hseed : CoversFinset seed7.toFinset 19 64 := by
    intro t hlo hhi
    exact subsetSumIvs_sound seed7 seed_73359_ok.1 t ⟨(19, 64), seed_73359_ok.2.1, hlo, hhi⟩
  have hdisj : ∀ x ∈ rest24, x ∉ seed7.toFinset := fun x hx hmem =>
    seed_73359_ok.2.2.2.1 x hx (List.mem_toFinset.mp hmem)
  have hchain := coversFinset_chain rest24 seed7.toFinset 64 hseed
    seed_73359_ok.2.2.1 hdisj seed_73359_ok.2.2.2.2.1
  rw [seed_73359_ok.2.2.2.2.2.1] at hchain
  have hsub : rest24.toFinset ∪ seed7.toFinset ⊆ (73359 : ℕ).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    have hmem : d ∈ rest24 ++ seed7 := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    exact ⟨seed_73359_ok.2.2.2.2.2.2 d hmem, by decide⟩
  intro t hlo hhi
  obtain ⟨T, hT_sub, hT_sum⟩ := hchain t hlo hhi
  exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

private def subsetSumsMod (q : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | d :: ds =>
    let ss := subsetSumsMod q ds
    ss ++ ss.map (fun r => (r + d) % q)

private lemma subsetSumsMod_sound {q : ℕ} (hq : 0 < q) :
    ∀ (l : List ℕ), l.Nodup → ∀ rem ∈ subsetSumsMod q l,
      ∃ S ⊆ l.toFinset, (∑ d ∈ S, d) % q = rem
  | [], _, rem, hmem => by
    simp only [subsetSumsMod, List.mem_singleton] at hmem
    subst hmem
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, hnd, rem, hmem => by
    rw [List.nodup_cons] at hnd
    unfold subsetSumsMod at hmem
    rcases List.mem_append.mp hmem with hL | hR
    · obtain ⟨S, hS_sub, hS_mod⟩ := subsetSumsMod_sound hq ds hnd.2 rem hL
      refine ⟨S, ?_, hS_mod⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS_sub hx)))
    · rcases List.mem_map.mp hR with ⟨r, hr, rfl⟩
      obtain ⟨S, hS_sub, hS_mod⟩ := subsetSumsMod_sound hq ds hnd.2 r hr
      have hd_nmem : d ∉ S := fun hdS => hnd.1 (List.mem_toFinset.mp (hS_sub hdS))
      refine ⟨insert d S, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hS_sub hxS)))
      · rw [Finset.sum_insert hd_nmem, add_comm d, Nat.add_mod, hS_mod]; simp [Nat.add_mod]

private def R3List  : List ℕ := [1, 11]
private def R11List : List ℕ := [1, 3, 9, 13, 19]
private def R13List : List ℕ := [1, 3, 9, 11, 19]
private def R19List : List ℕ := [1, 3, 9, 11, 13]

private lemma R3_ok :
    R3List.Nodup ∧ (∀ d ∈ R3List, d ∣ 73359 ∧ ¬ 3 ∣ d) ∧
    (∀ rem ∈ List.range 3, rem ∈ subsetSumsMod 3 R3List) ∧ R3List.sum = 12 := by
  decide +kernel

private lemma R11_ok :
    R11List.Nodup ∧ (∀ d ∈ R11List, d ∣ 73359 ∧ ¬ 11 ∣ d) ∧
    (∀ rem ∈ List.range 11, rem ∈ subsetSumsMod 11 R11List) ∧ R11List.sum = 45 := by
  decide +kernel

private lemma R13_ok :
    R13List.Nodup ∧ (∀ d ∈ R13List, d ∣ 73359 ∧ ¬ 13 ∣ d) ∧
    (∀ rem ∈ List.range 13, rem ∈ subsetSumsMod 13 R13List) ∧ R13List.sum = 43 := by
  decide +kernel

private lemma R19_ok :
    R19List.Nodup ∧ (∀ d ∈ R19List, d ∣ 73359 ∧ ¬ 19 ∣ d) ∧
    (∀ rem ∈ List.range 19, rem ∈ subsetSumsMod 19 R19List) ∧ R19List.sum = 37 := by
  decide +kernel

private lemma coversDiv_mul_res {m q L U : ℕ} {R : Finset ℕ} (r : ℕ)
    (hm : 0 < m) (hq : 2 ≤ q) (hcov : CoversDiv m L U)
    (hR_sub : ∀ d ∈ R, d ∣ m ∧ ¬ q ∣ d)
    (hR_res : ∀ rem < q, ∃ S ⊆ R, (∑ d ∈ S, d) % q = rem)
    (hstep : q * L + ∑ d ∈ R, d ≤ U + 1) :
    CoversDiv (m * q ^ r) L (q ^ r * U) := by
  induction r with
  | zero => simpa using hcov
  | succ r ih =>
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
    have hU_le : U ≤ q ^ r * U := Nat.le_mul_of_pos_left U hqpow_pos
    have hmul_eq : m * q ^ (r + 1) = m * q ^ r * q := by ring
    have hU_eq : q ^ (r + 1) * U = q * (q ^ r * U) := by ring
    rw [hmul_eq, hU_eq]
    intro t hlo hhi
    by_cases hle : t ≤ q ^ r * U
    · obtain ⟨T, hT_sub, hT_sum⟩ := ih t hlo hle
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      have hx' := Nat.mem_divisors.mp (hT_sub hx)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hx'.1 q, Nat.mul_ne_zero hx'.2 (by omega)⟩
    · obtain ⟨S, hS_sub, hS_mod⟩ := hR_res (t % q) (Nat.mod_lt t (by omega))
      have hS_le : ∑ d ∈ S, d ≤ ∑ d ∈ R, d := Finset.sum_le_sum_of_subset hS_sub
      have hdiff_ge : q * L ≤ t - ∑ d ∈ S, d := by omega
      have hdiff_le : t - ∑ d ∈ S, d ≤ q * (q ^ r * U) := by omega
      have hS_le_t : ∑ d ∈ S, d ≤ t := by omega
      have hdvd : q ∣ t - ∑ d ∈ S, d := by
        have ht_dm : q * (t / q) + t % q = t := Nat.div_add_mod t q
        have hS_dm : q * ((∑ d ∈ S, d) / q) + (∑ d ∈ S, d) % q = ∑ d ∈ S, d :=
          Nat.div_add_mod (∑ d ∈ S, d) q
        refine ⟨t / q - (∑ d ∈ S, d) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      obtain ⟨k, hk⟩ := hdvd
      have hk_lo : L ≤ k := by
        by_contra hlt
        have : q * k < q * L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hk_hi : k ≤ q ^ r * U := by
        by_contra hgt
        have : q * (q ^ r * U) < q * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      obtain ⟨T, hT_sub, hT_sum⟩ := ih k hk_lo hk_hi
      let Tq : Finset ℕ := T.image (fun x => q * x)
      have hdisj : Disjoint Tq S := by
        rw [Finset.disjoint_left]
        intro x hxTq hxS
        rcases Finset.mem_image.mp hxTq with ⟨y, _, rfl⟩
        exact (hR_sub (q * y) (hS_sub hxS)).2 ⟨y, rfl⟩
      have hTq_sum : ∑ x ∈ Tq, x = q * k := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
          ← Finset.mul_sum, hT_sum]
      refine ⟨Tq ∪ S, ?_, ?_⟩
      · intro x hx
        rw [Nat.mem_divisors]
        rcases Finset.mem_union.mp hx with hxTq | hxS
        · rcases Finset.mem_image.mp hxTq with ⟨y, hyT, rfl⟩
          have hy := Nat.mem_divisors.mp (hT_sub hyT)
          exact ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul hy.1 (dvd_refl q),
            Nat.mul_ne_zero hy.2 (by omega)⟩
        · have hxR := (hR_sub x (hS_sub hxS)).1
          exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hxR (q ^ r)) q,
            Nat.mul_ne_zero (Nat.mul_ne_zero hm.ne' hqpow_pos.ne') (by omega)⟩
      · rw [Finset.sum_union hdisj, hTq_sum]; omega

private lemma coversFinset_mul_add {A B : Finset ℕ} {p L UA UB : ℕ}
    (hp : 2 ≤ p) (hL : 1 ≤ L) (hLA : L ≤ UA)
    (hA : CoversFinset A L UA) (hB : CoversFinset B L UB)
    (hdisj : Disjoint (A.image (p * ·)) B)
    (hstep : p * L + L ≤ UB + 1) :
    CoversFinset (A.image (p * ·) ∪ B) L (p * UA + UB) := by
  intro t hlo hhi
  by_cases hle : t ≤ UB
  · obtain ⟨TB, hTB_sub, hTB_sum⟩ := hB t hlo hle
    exact ⟨TB, Finset.Subset.trans hTB_sub Finset.subset_union_right, hTB_sum⟩
  · have hpl_le : p * L ≤ t - L := by omega
    set q := (t - L) / p
    set k := min UA q
    have hq_ge : L ≤ q := by
      have : p * L / p ≤ (t - L) / p := Nat.div_le_div_right hpl_le
      rwa [Nat.mul_div_cancel_left L (by omega : 0 < p)] at this
    have hk_lo : L ≤ k := le_min hLA hq_ge
    have hk_hi : k ≤ UA := min_le_left UA q
    have hpk_le : p * k ≤ t - L := by
      calc p * k ≤ p * q := Nat.mul_le_mul_left p (min_le_right UA q)
        _ ≤ t - L := Nat.mul_div_le (t - L) p
    have hr_lo : L ≤ t - p * k := by omega
    have hr_hi : t - p * k ≤ UB := by
      by_cases hmin : UA ≤ q
      · have hk_eq : k = UA := min_eq_left hmin
        rw [hk_eq]; omega
      · have hk_eq : k = q := min_eq_right (le_of_not_ge hmin)
        rw [hk_eq]
        have hdm : p * q + (t - L) % p = t - L := Nat.div_add_mod (t - L) p
        have hmod : (t - L) % p < p := Nat.mod_lt (t - L) (by omega)
        have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
        omega
    obtain ⟨TA, hTA_sub, hTA_sum⟩ := hA k hk_lo hk_hi
    obtain ⟨TB, hTB_sub, hTB_sum⟩ := hB (t - p * k) hr_lo hr_hi
    have hdisjT : Disjoint (TA.image (p * ·)) TB :=
      Disjoint.mono (Finset.image_subset_image hTA_sub) hTB_sub hdisj
    refine ⟨TA.image (p * ·) ∪ TB,
      Finset.union_subset_union (Finset.image_subset_image hTA_sub) hTB_sub, ?_⟩
    rw [Finset.sum_union hdisjT]
    have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hTA_sum, hTB_sum]
    omega

private lemma coversDiv_mul_pow {m p L U : ℕ} (e : ℕ)
    (hm : 0 < m) (hp : 2 ≤ p) (hcop : m.Coprime p)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hcov : CoversDiv m L U)
    (hstep : p * L + L ≤ U + 1) :
    CoversDiv (m * p ^ e) L (sigmaPE p e * U) := by
  induction e with
  | zero => simpa [sigmaPE] using hcov
  | succ k ih =>
    have hLA : L ≤ sigmaPE p k * U :=
      le_trans hLU (Nat.le_mul_of_pos_left U (sigmaPE_pos p k))
    have hdisj : Disjoint ((m * p ^ k).divisors.image (p * ·)) m.divisors := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
      have hdm : p * d ∣ m := (Nat.mem_divisors.mp hx2).1
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p d) hdm
      have hp1 : p ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hpm (dvd_refl p)
      have := Nat.le_of_dvd (by decide) hp1
      omega
    have hcomb := coversFinset_mul_add hp hL hLA ih hcov hdisj hstep
    have hsub : (m * p ^ k).divisors.image (p * ·) ∪ m.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rw [Nat.mem_divisors]
      have hne : m * p ^ (k + 1) ≠ 0 :=
        Nat.mul_ne_zero hm.ne' (pow_ne_zero (k + 1) (by omega))
      refine ⟨?_, hne⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ m * p ^ k := (Nat.mem_divisors.mp hd).1
        have hmul : m * p ^ (k + 1) = p * (m * p ^ k) := by ring
        rw [hmul]
        exact Nat.mul_dvd_mul_left p hd_dvd
      · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx2).1 (p ^ (k + 1))
    have hU_eq : p * (sigmaPE p k * U) + U = sigmaPE p (k + 1) * U := by
      rw [sigmaPE_succ_eq]; ring
    intro t hlo hhi
    rw [← hU_eq] at hhi
    obtain ⟨T, hT_sub, hT_sum⟩ := hcomb t hlo hhi
    exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

private lemma q1_abundance_bound {P S q1 q2 e1 e2 : ℕ}
    (hS : 0 < S) (hq1 : 2 ≤ q1) (hq2 : q1 + 2 ≤ q2)
    (hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2) :
    2 * P * (q1 - 1) * (q1 + 1) < S * q1 * (q1 + 2) := by
  have h1 : (q1 - 1) * sigmaPE q1 e1 < q1 * q1 ^ e1 := sigmaPE_lt_mul q1 e1 hq1
  have h2 : (q1 + 1) * sigmaPE q2 e2 < (q1 + 2) * q2 ^ e2 := by
    have := sigmaPE_lt_mul_of_le (q := q1 + 2) (r := q2) (e := e2) (by omega) hq2
    simpa [show q1 + 2 - 1 = q1 + 1 by omega] using this
  have hmul : ((q1 - 1) * (q1 + 1)) * (2 * (P * q1 ^ e1 * q2 ^ e2)) <
      ((q1 - 1) * (q1 + 1)) * (S * sigmaPE q1 e1 * sigmaPE q2 e2) :=
    Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by omega) (by omega))
  have hprod : ((q1 - 1) * sigmaPE q1 e1) * ((q1 + 1) * sigmaPE q2 e2) <
      (q1 * q1 ^ e1) * ((q1 + 2) * q2 ^ e2) :=
    Nat.mul_lt_mul'' h1 h2
  have hstep : (2 * P * (q1 - 1) * (q1 + 1)) * (q1 ^ e1 * q2 ^ e2) <
      (S * q1 * (q1 + 2)) * (q1 ^ e1 * q2 ^ e2) := by
    calc (2 * P * (q1 - 1) * (q1 + 1)) * (q1 ^ e1 * q2 ^ e2)
        = ((q1 - 1) * (q1 + 1)) * (2 * (P * q1 ^ e1 * q2 ^ e2)) := by ring
      _ < ((q1 - 1) * (q1 + 1)) * (S * sigmaPE q1 e1 * sigmaPE q2 e2) := hmul
      _ = S * (((q1 - 1) * sigmaPE q1 e1) * ((q1 + 1) * sigmaPE q2 e2)) := by ring
      _ < S * ((q1 * q1 ^ e1) * ((q1 + 2) * q2 ^ e2)) := Nat.mul_lt_mul_of_pos_left hprod hS
      _ = (S * q1 * (q1 + 2)) * (q1 ^ e1 * q2 ^ e2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hstep

private lemma q1_leaf_ab_bound {P S q1 q2 e1 e2 : ℕ}
    (hS : 0 < S) (hq1 : 79 ≤ q1) (hq2 : 83 ≤ q2)
    (hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2) :
    2 * P * 78 * 82 < S * 79 * 83 := by
  have h1 : 78 * sigmaPE q1 e1 < 79 * q1 ^ e1 :=
    sigmaPE_lt_mul_of_le (q := 79) (r := q1) (e := e1) (by decide) hq1
  have h2 : 82 * sigmaPE q2 e2 < 83 * q2 ^ e2 :=
    sigmaPE_lt_mul_of_le (q := 83) (r := q2) (e := e2) (by decide) hq2
  have hmul : (78 * 82) * (2 * (P * q1 ^ e1 * q2 ^ e2)) <
      (78 * 82) * (S * sigmaPE q1 e1 * sigmaPE q2 e2) :=
    Nat.mul_lt_mul_of_pos_left hab (by decide)
  have hprod : (78 * sigmaPE q1 e1) * (82 * sigmaPE q2 e2) <
      (79 * q1 ^ e1) * (83 * q2 ^ e2) :=
    Nat.mul_lt_mul'' h1 h2
  have hstep : (2 * P * 78 * 82) * (q1 ^ e1 * q2 ^ e2) <
      (S * 79 * 83) * (q1 ^ e1 * q2 ^ e2) := by
    calc (2 * P * 78 * 82) * (q1 ^ e1 * q2 ^ e2)
        = (78 * 82) * (2 * (P * q1 ^ e1 * q2 ^ e2)) := by ring
      _ < (78 * 82) * (S * sigmaPE q1 e1 * sigmaPE q2 e2) := hmul
      _ = S * ((78 * sigmaPE q1 e1) * (82 * sigmaPE q2 e2)) := by ring
      _ < S * ((79 * q1 ^ e1) * (83 * q2 ^ e2)) := Nat.mul_lt_mul_of_pos_left hprod hS
      _ = (S * 79 * 83) * (q1 ^ e1 * q2 ^ e2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hstep

private lemma q1_lt_of_ab {P S B q1 : ℕ}
    (hB : 2 ≤ B)
    (hquad : S * B * (B + 2) ≤ 2 * P * (B - 1) * (B + 1))
    (hqab : 2 * P * (q1 - 1) * (q1 + 1) < S * q1 * (q1 + 2)) : q1 < B := by
  have hmono : S * (B + 1) ≤ 2 * P * B := by
    have h1 : S * (B + 1) * B ≤ 2 * P * B * B := by
      have hl : S * (B + 1) * B ≤ S * B * (B + 2) := by
        have hbb : (B + 1) * B ≤ B * (B + 2) := by
          have : B * (B + 2) = (B + 1) * B + B := by ring
          omega
        calc S * (B + 1) * B = S * ((B + 1) * B) := by ring
          _ ≤ S * (B * (B + 2)) := Nat.mul_le_mul_left S hbb
          _ = S * B * (B + 2) := by ring
      have hr : 2 * P * (B - 1) * (B + 1) ≤ 2 * P * B * B := by
        have hsub : (B - 1) * (B + 1) ≤ B * B := by
          set u := B - 1
          have hBeq : B = u + 1 := by omega
          rw [hBeq]
          have : (u + 1) * (u + 1) = u * (u + 1 + 1) + 1 := by ring
          omega
        calc 2 * P * (B - 1) * (B + 1) = 2 * P * ((B - 1) * (B + 1)) := by ring
          _ ≤ 2 * P * (B * B) := Nat.mul_le_mul_left (2 * P) hsub
          _ = 2 * P * B * B := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  by_contra hge
  set d := q1 - B
  set u := B - 1
  have hB_eq : B = u + 1 := by omega
  have hq1_eq : q1 = u + 1 + d := by omega
  have hq1_m1 : q1 - 1 = u + d := by omega
  rw [hB_eq] at hmono hquad
  rw [hq1_m1, hq1_eq] at hqab
  have hS_le_2P : S ≤ 2 * P := by
    have h1 : S * (u + 1) ≤ 2 * P * (u + 1) := by
      calc S * (u + 1) ≤ S * (u + 1 + 1) := Nat.mul_le_mul_left S (by omega)
        _ ≤ 2 * P * (u + 1) := hmono
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hterm1 : d * (S * (2 * u + 4)) ≤ d * (2 * P * (2 * u + 2)) := by
    have h1 : S * (2 * u + 4) ≤ 2 * P * (2 * u + 2) := by
      have hl : S * (2 * u + 4) = 2 * (S * (u + 1 + 1)) := by ring
      have hr : 2 * P * (2 * u + 2) = 2 * (2 * P * (u + 1)) := by ring
      omega
    exact Nat.mul_le_mul_left d h1
  have hterm2 : S * (d * d) ≤ (2 * P) * (d * d) := Nat.mul_le_mul_right (d * d) hS_le_2P
  have hlhs : 2 * P * (u + d) * (u + 1 + d + 1) =
      2 * P * u * (u + 1 + 1) + d * (2 * P * (2 * u + 2)) + (2 * P) * (d * d) := by ring
  have hrhs : S * (u + 1 + d) * (u + 1 + d + 2) =
      S * (u + 1) * (u + 1 + 2) + d * (S * (2 * u + 4)) + S * (d * d) := by ring
  omega

/- ### Part 3: Large-excess closure (`Δ ≥ 19`) -/

private lemma q2_lt_200_of_small_P1 {e3 e11 e13 e19 e23 e73 q1 e1 q2 e2 : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he23 : 1 ≤ e23) (he73 : 1 ≤ e73) (he1 : 1 ≤ e1)
    (hq1_79 : 79 ≤ q1) (hq2_83 : 83 ≤ q2)
    (hP1_lt : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 <
      155000000000)
    (hab : 2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) <
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 *
        sigmaPE 73 e73 * sigmaPE q1 e1 * sigmaPE q2 e2) :
    q2 < 200 := by
  set P1 := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1
  set S1 := sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 *
    sigmaPE 73 e73 * sigmaPE q1 e1
  have hpow3 : 3 ^ e3 = 27 * 3 ^ (e3 - 3) := by
    have : e3 = 3 + (e3 - 3) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hpow11 : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
    have : e11 = 1 + (e11 - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hpow13 : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
    have : e13 = 1 + (e13 - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hpow19 : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
    have : e19 = 1 + (e19 - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hpow23 : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
    have : e23 = 1 + (e23 - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hpow73 : 73 ^ e73 = 73 * 73 ^ (e73 - 1) := by
    have : e73 = 1 + (e73 - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hq1_ge : 79 ≤ q1 ^ e1 := by
    calc 79 ≤ q1 := hq1_79
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
  have hP1_fac :
      9730411119 * (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
        19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1)) ≤ P1 := by
    have h1 : 123169761 * (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
        19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1)) * 79 ≤ P1 := by
      have heq : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 =
          123169761 * (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
            19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1)) := by
        rw [hpow3, hpow11, hpow13, hpow19, hpow23, hpow73]; ring
      dsimp only [P1]; rw [heq]
      exact Nat.mul_le_mul_left _ hq1_ge
    linarith
  have hmult_le :
      3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
        19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) ≤ 15 := by
    omega
  have he19_1 : e19 = 1 := by
    by_contra hne
    have h19 : 19 ≤ 19 ^ (e19 - 1) := by
      calc 19 = 19 ^ 1 := (pow_one 19).symm
        _ ≤ 19 ^ (e19 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) :=
      Nat.succ_le_of_lt (by positivity)
    have hprod : 19 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
        19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) := by
      calc 19 = 1 * 19 := by ring
        _ ≤ (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1)) *
            19 ^ (e19 - 1) := Nat.mul_le_mul hpos h19
        _ = 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
            19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) := by ring
    omega
  have he23_1 : e23 = 1 := by
    by_contra hne
    have h23 : 23 ≤ 23 ^ (e23 - 1) := by
      calc 23 = 23 ^ 1 := (pow_one 23).symm
        _ ≤ 23 ^ (e23 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 73 ^ (e73 - 1) :=
      Nat.succ_le_of_lt (by positivity)
    have hprod : 23 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
        19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) := by
      calc 23 = 1 * 23 := by ring
        _ ≤ (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 73 ^ (e73 - 1)) *
            23 ^ (e23 - 1) := Nat.mul_le_mul hpos h23
        _ = 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
            19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) := by ring
    omega
  have he73_1 : e73 = 1 := by
    by_contra hne
    have h73 : 73 ≤ 73 ^ (e73 - 1) := by
      calc 73 = 73 ^ 1 := (pow_one 73).symm
        _ ≤ 73 ^ (e73 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) :=
      Nat.succ_le_of_lt (by positivity)
    have hprod : 73 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
        19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) := by
      calc 73 = 1 * 73 := by ring
        _ ≤ (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1)) *
            73 ^ (e73 - 1) := Nat.mul_le_mul hpos h73
        _ = 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) *
            19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 73 ^ (e73 - 1) := by ring
    omega
  have he1_1 : e1 = 1 := by
    by_contra hne
    have hq1_sq : 79 * 79 ≤ q1 ^ e1 := by
      calc 79 * 79 = 79 ^ 2 := by ring
        _ ≤ q1 ^ 2 := Nat.pow_le_pow_left hq1_79 2
        _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) (by omega)
    have hbase : 123169761 ≤ 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 := by
      have h1 : 27 ≤ 3 ^ e3 := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
      have h2 : 11 ≤ 11 ^ e11 := by
        calc 11 = 11 ^ 1 := by norm_num
          _ ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11
      have h3 : 13 ≤ 13 ^ e13 := by
        calc 13 = 13 ^ 1 := by norm_num
          _ ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) he13
      have h4 : 19 ≤ 19 ^ e19 := by rw [he19_1]; norm_num
      have h5 : 23 ≤ 23 ^ e23 := by rw [he23_1]; norm_num
      have h6 : 73 ≤ 73 ^ e73 := by rw [he73_1]; norm_num
      have h12 := Nat.mul_le_mul h1 h2
      have h123 := Nat.mul_le_mul h12 h3
      have h1234 := Nat.mul_le_mul h123 h4
      have h12345 := Nat.mul_le_mul h1234 h5
      have h123456 := Nat.mul_le_mul h12345 h6
      omega
    have := Nat.mul_le_mul hbase hq1_sq
    omega
  have h100_S1 : 100 * S1 < 199 * P1 := by
    have htri : 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) ≤ 15 := by
      rw [he19_1, he23_1, he73_1] at hmult_le
      simpa using hmult_le
    have he3_le : e3 ≤ 5 := by
      by_contra hgt
      have h3 : 27 ≤ 3 ^ (e3 - 3) := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ (e3 - 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 11 ^ (e11 - 1) * 13 ^ (e13 - 1) := Nat.succ_le_of_lt (by positivity)
      have := Nat.mul_le_mul h3 hpos
      have : 3 ^ (e3 - 3) * (11 ^ (e11 - 1) * 13 ^ (e13 - 1)) =
          3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) := by ring
      omega
    have he11_le : e11 ≤ 2 := by
      by_contra hgt
      have h11 : 121 ≤ 11 ^ (e11 - 1) := by
        calc 121 = 11 ^ 2 := by norm_num
          _ ≤ 11 ^ (e11 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 3 ^ (e3 - 3) * 13 ^ (e13 - 1) := Nat.succ_le_of_lt (by positivity)
      have := Nat.mul_le_mul h11 hpos
      have : 11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 13 ^ (e13 - 1)) =
          3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) := by ring
      omega
    have he13_le : e13 ≤ 2 := by
      by_contra hgt
      have h13 : 169 ≤ 13 ^ (e13 - 1) := by
        calc 169 = 13 ^ 2 := by norm_num
          _ ≤ 13 ^ (e13 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) := Nat.succ_le_of_lt (by positivity)
      have := Nat.mul_le_mul h13 hpos
      have : 13 ^ (e13 - 1) * (3 ^ (e3 - 3) * 11 ^ (e11 - 1)) =
          3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) := by ring
      omega
    have hcore :
        100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74 * 80) <
        199 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 * 23 * 73 * 79) := by
      interval_cases e3 <;> interval_cases e11 <;> interval_cases e13 <;>
        first | decide | (exfalso; norm_num at htri)
    have hq1_fac : 79 * sigmaPE q1 1 ≤ 80 * q1 := by
      have : sigmaPE q1 1 = 1 + q1 := by simp [sigmaPE]
      omega
    have hmul : 79 * (100 * S1) < 79 * (199 * P1) := by
      dsimp only [S1, P1]
      rw [he19_1, he23_1, he73_1, he1_1]
      have hs19 : sigmaPE 19 1 = 20 := by decide
      have hs23 : sigmaPE 23 1 = 24 := by decide
      have hs73 : sigmaPE 73 1 = 74 := by decide
      rw [hs19, hs23, hs73, pow_one, pow_one, pow_one, pow_one]
      have h1 : 79 * (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74 *
          sigmaPE q1 1)) ≤
          (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74 * 80)) * q1 := by
        calc 79 * (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74 *
              sigmaPE q1 1))
            = (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74)) *
              (79 * sigmaPE q1 1) := by ring
          _ ≤ (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74)) *
              (80 * q1) := Nat.mul_le_mul_left _ hq1_fac
          _ = (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74 * 80)) *
              q1 := by ring
      have h2 : (100 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * 20 * 24 * 74 * 80)) * q1 <
          (199 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 * 23 * 73 * 79)) * q1 :=
        Nat.mul_lt_mul_of_pos_right hcore (by omega)
      have h3 : (199 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 * 23 * 73 * 79)) * q1 =
          79 * (199 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 * 23 * 73 * q1)) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hsig_q2 : (q2 - 1) * sigmaPE q2 e2 < q2 * q2 ^ e2 := sigmaPE_lt_mul q2 e2 (by omega)
  have hS1_pos : 0 < S1 := by
    have := sigmaPE_pos 3 e3; have := sigmaPE_pos 11 e11; have := sigmaPE_pos 13 e13
    have := sigmaPE_pos 19 e19; have := sigmaPE_pos 23 e23; have := sigmaPE_pos 73 e73
    have := sigmaPE_pos q1 e1
    positivity
  have hP1_pos : 0 < P1 := by
    have hq1_pos : 0 < q1 := by omega
    dsimp only [P1]
    positivity
  have hq2_pow_pos : 0 < q2 ^ e2 := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hstep1 : 200 * (q2 - 1) * P1 * q2 ^ e2 < 199 * q2 * P1 * q2 ^ e2 := by
    have ha : (100 * (q2 - 1)) * (2 * (P1 * q2 ^ e2)) <
        (100 * (q2 - 1)) * (S1 * sigmaPE q2 e2) :=
      Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos (by decide) (by omega))
    have hb : (100 * S1) * ((q2 - 1) * sigmaPE q2 e2) < (199 * P1) * (q2 * q2 ^ e2) :=
      Nat.mul_lt_mul'' h100_S1 hsig_q2
    calc 200 * (q2 - 1) * P1 * q2 ^ e2
        = (100 * (q2 - 1)) * (2 * (P1 * q2 ^ e2)) := by ring
      _ < (100 * (q2 - 1)) * (S1 * sigmaPE q2 e2) := ha
      _ = (100 * S1) * ((q2 - 1) * sigmaPE q2 e2) := by ring
      _ < (199 * P1) * (q2 * q2 ^ e2) := hb
      _ = 199 * q2 * P1 * q2 ^ e2 := by ring
  have hstep2 : (200 * (q2 - 1)) * (P1 * q2 ^ e2) < (199 * q2) * (P1 * q2 ^ e2) := by
    calc (200 * (q2 - 1)) * (P1 * q2 ^ e2) = 200 * (q2 - 1) * P1 * q2 ^ e2 := by ring
      _ < 199 * q2 * P1 * q2 ^ e2 := hstep1
      _ = (199 * q2) * (P1 * q2 ^ e2) := by ring
  have hstep3 : 200 * (q2 - 1) < 199 * q2 := Nat.lt_of_mul_lt_mul_right hstep2
  omega

private lemma close_large_excess {e3 e11 e13 e19 e23 e73 q1 e1 q2 e2 n SN : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he23 : 1 ≤ e23) (he73 : 1 ≤ e73) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1_79 : 79 ≤ q1) (hq2_83 : 83 ≤ q2) (hq1_lt_q2 : q1 < q2)
    (hq1P : q1.Prime) (hq2P : q2.Prime)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
      q1 ^ e1 * q2 ^ e2)
    (hSN_eq : SN = sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23 * sigmaPE 73 e73 * sigmaPE q1 e1 * sigmaPE q2 e2)
    (hSN_def : SN = ∑ d ∈ n.divisors, d)
    (hn_pos : 0 < n) (hn_lt : n < BOUND) (hab : 2 * n < SN)
    (h10_SN : 10 * SN < 21 * n) (hDelta19 : 19 ≤ SN - 2 * n)
    (hW : n.Weird) : False := by
  have hP3  : Nat.Prime 3  := by decide
  have hP11 : Nat.Prime 11 := by decide
  have hP13 : Nat.Prime 13 := by decide
  have hP19 : Nat.Prime 19 := by decide
  have hP23 : Nat.Prime 23 := by decide
  have hP73 : Nat.Prime 73 := by decide
  -- Lift CoversDiv 73359 19 61022 across 3^(e3-3), 11^(e11-1), 13^(e13-1), 19^(e19-1)
  have hR3_sub : ∀ d ∈ R3List.toFinset, d ∣ 73359 ∧ ¬ 3 ∣ d := fun d hd =>
    R3_ok.2.1 d (List.mem_toFinset.mp hd)
  have hR3_res : ∀ rem < 3, ∃ S ⊆ R3List.toFinset, (∑ d ∈ S, d) % 3 = rem := fun rem hrem =>
    subsetSumsMod_sound (by decide) R3List R3_ok.1 rem
      (R3_ok.2.2.1 rem (List.mem_range.mpr hrem))
  have hR3_sum : ∑ d ∈ R3List.toFinset, d = 12 := by
    rw [List.sum_toFinset _ R3_ok.1]; exact R3_ok.2.2.2
  have hc3 : CoversDiv (73359 * 3 ^ (e3 - 3)) 19 (3 ^ (e3 - 3) * 61022) :=
    coversDiv_mul_res (e3 - 3) (by decide) (by decide) coversDiv_73359
      hR3_sub hR3_res (by rw [hR3_sum]; decide)
  have hR11_sub : ∀ d ∈ R11List.toFinset, d ∣ 73359 * 3 ^ (e3 - 3) ∧ ¬ 11 ∣ d := fun d hd =>
    let h := R11_ok.2.1 d (List.mem_toFinset.mp hd)
    ⟨dvd_mul_of_dvd_left h.1 _, h.2⟩
  have hR11_res : ∀ rem < 11, ∃ S ⊆ R11List.toFinset, (∑ d ∈ S, d) % 11 = rem := fun rem hrem =>
    subsetSumsMod_sound (by decide) R11List R11_ok.1 rem
      (R11_ok.2.2.1 rem (List.mem_range.mpr hrem))
  have hR11_sum : ∑ d ∈ R11List.toFinset, d = 45 := by
    rw [List.sum_toFinset _ R11_ok.1]; exact R11_ok.2.2.2
  have h3_pos : 0 < 3 ^ (e3 - 3) := by positivity
  have h11_pos : 0 < 11 ^ (e11 - 1) := by positivity
  have h13_pos : 0 < 13 ^ (e13 - 1) := by positivity
  have h19_pos : 0 < 19 ^ (e19 - 1) := by positivity
  have hc11 : CoversDiv (73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1)) 19
      (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022)) :=
    coversDiv_mul_res (e11 - 1) (by positivity) (by decide) hc3
      hR11_sub hR11_res (by
        rw [hR11_sum]
        have : 61022 ≤ 3 ^ (e3 - 3) * 61022 := Nat.le_mul_of_pos_left _ h3_pos
        omega)
  have hR13_sub : ∀ d ∈ R13List.toFinset,
      d ∣ 73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) ∧ ¬ 13 ∣ d := fun d hd =>
    let h := R13_ok.2.1 d (List.mem_toFinset.mp hd)
    ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h.1 _) _, h.2⟩
  have hR13_res : ∀ rem < 13, ∃ S ⊆ R13List.toFinset, (∑ d ∈ S, d) % 13 = rem := fun rem hrem =>
    subsetSumsMod_sound (by decide) R13List R13_ok.1 rem
      (R13_ok.2.2.1 rem (List.mem_range.mpr hrem))
  have hR13_sum : ∑ d ∈ R13List.toFinset, d = 43 := by
    rw [List.sum_toFinset _ R13_ok.1]; exact R13_ok.2.2.2
  have hc13 : CoversDiv (73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1)) 19
      (13 ^ (e13 - 1) * (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022))) :=
    coversDiv_mul_res (e13 - 1) (by positivity) (by decide) hc11
      hR13_sub hR13_res (by
        rw [hR13_sum]
        have h1 : 61022 ≤ 3 ^ (e3 - 3) * 61022 := Nat.le_mul_of_pos_left _ h3_pos
        have h2 : 3 ^ (e3 - 3) * 61022 ≤ 11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022) :=
          Nat.le_mul_of_pos_left _ h11_pos
        omega)
  have hR19_sub : ∀ d ∈ R19List.toFinset,
      d ∣ 73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) ∧ ¬ 19 ∣ d := fun d hd =>
    let h := R19_ok.2.1 d (List.mem_toFinset.mp hd)
    ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h.1 _) _) _, h.2⟩
  have hR19_res : ∀ rem < 19, ∃ S ⊆ R19List.toFinset, (∑ d ∈ S, d) % 19 = rem := fun rem hrem =>
    subsetSumsMod_sound (by decide) R19List R19_ok.1 rem
      (R19_ok.2.2.1 rem (List.mem_range.mpr hrem))
  have hR19_sum : ∑ d ∈ R19List.toFinset, d = 37 := by
    rw [List.sum_toFinset _ R19_ok.1]; exact R19_ok.2.2.2
  have hc19_raw :
      CoversDiv (73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)) 19
        (19 ^ (e19 - 1) * (13 ^ (e13 - 1) * (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022)))) :=
    coversDiv_mul_res (e19 - 1) (by positivity) (by decide) hc13
      hR19_sub hR19_res (by
        rw [hR19_sum]
        have h1 : 61022 ≤ 3 ^ (e3 - 3) * 61022 := Nat.le_mul_of_pos_left _ h3_pos
        have h2 : 3 ^ (e3 - 3) * 61022 ≤ 11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022) :=
          Nat.le_mul_of_pos_left _ h11_pos
        have h3 : 11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022) ≤
            13 ^ (e13 - 1) * (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022)) :=
          Nat.le_mul_of_pos_left _ h13_pos
        omega)
  set M0 := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19
  set U0 := 19 ^ (e19 - 1) * (13 ^ (e13 - 1) * (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022)))
  have hM0_eq : 73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) = M0 := by
    have h3 : 27 * 3 ^ (e3 - 3) = 3 ^ e3 := by
      have : e3 = 3 + (e3 - 3) := by omega
      conv_rhs => rw [this, pow_add]; norm_num
    have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by
      have : e11 = 1 + (e11 - 1) := by omega
      conv_rhs => rw [this, pow_add, pow_one]
    have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      have : e13 = 1 + (e13 - 1) := by omega
      conv_rhs => rw [this, pow_add, pow_one]
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      have : e19 = 1 + (e19 - 1) := by omega
      conv_rhs => rw [this, pow_add, pow_one]
    calc 73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)
        = (27 * 3 ^ (e3 - 3)) * (11 * 11 ^ (e11 - 1)) * (13 * 13 ^ (e13 - 1)) *
          (19 * 19 ^ (e19 - 1)) := by ring
      _ = M0 := by rw [h3, h11, h13, h19]
  have hc0 : CoversDiv M0 19 U0 := hM0_eq ▸ hc19_raw
  have hU0_ge : 61022 ≤ U0 := by
    have h1 : 61022 ≤ 3 ^ (e3 - 3) * 61022 := Nat.le_mul_of_pos_left _ h3_pos
    have h2 : 3 ^ (e3 - 3) * 61022 ≤ 11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022) :=
      Nat.le_mul_of_pos_left _ h11_pos
    have h3 : 11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022) ≤
        13 ^ (e13 - 1) * (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022)) :=
      Nat.le_mul_of_pos_left _ h13_pos
    have h4 : 13 ^ (e13 - 1) * (11 ^ (e11 - 1) * (3 ^ (e3 - 3) * 61022)) ≤ U0 :=
      Nat.le_mul_of_pos_left _ h19_pos
    omega
  have hcop_M0 : ∀ {q : ℕ}, q.Prime → 19 < q → M0.Coprime q := by
    intro q hq hgt
    dsimp only [M0]
    exact ((((prime_coprime_of_lt hP3 hq (by omega)).pow_left e3).mul_left
      ((prime_coprime_of_lt hP11 hq (by omega)).pow_left e11)).mul_left
      ((prime_coprime_of_lt hP13 hq (by omega)).pow_left e13)).mul_left
      ((prime_coprime_of_lt hP19 hq (by omega)).pow_left e19)
  -- Lift across 23^e23, 73^e73, q1^e1, q2^e2
  have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
  set U1 := sigmaPE 23 e23 * U0
  have hc1 : CoversDiv (M0 * 23 ^ e23) 19 U1 :=
    coversDiv_mul_pow e23 hM0_pos (by decide) (hcop_M0 hP23 (by decide))
      (by decide) (by omega) hc0 (by omega)
  have h23_sig : 24 ≤ sigmaPE 23 e23 := sigmaPE_ge_add_one (p := 23) he23
  have hU1_ge : 24 * 61022 ≤ U1 := Nat.mul_le_mul h23_sig hU0_ge
  set U2 := sigmaPE 73 e73 * U1
  have hc2 : CoversDiv (M0 * 23 ^ e23 * 73 ^ e73) 19 U2 :=
    coversDiv_mul_pow e73 (by positivity) (by decide)
      ((hcop_M0 hP73 (by decide)).mul_left
        ((prime_coprime_of_lt hP23 hP73 (by decide)).pow_left e23))
      (by decide) (by omega) hc1 (by omega)
  have h73_sig : 74 ≤ sigmaPE 73 e73 := sigmaPE_ge_add_one (p := 73) he73
  have hU2_ge : 108375072 ≤ U2 := by
    have h2 : 74 * (24 * 61022) ≤ U2 := Nat.mul_le_mul h73_sig hU1_ge
    omega
  have hq1_bound : q1 * 19 + 19 ≤ U2 + 1 := by
    have hP_ge : 123169761 ≤ M0 * 23 ^ e23 * 73 ^ e73 := by
      have h1 : 73359 ≤ M0 := by
        rw [← hM0_eq]
        have hpos : 1 ≤ 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) :=
          Nat.succ_le_of_lt (by positivity)
        calc 73359 = 73359 * 1 := by ring
          _ ≤ 73359 * (3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)) :=
              Nat.mul_le_mul_left 73359 hpos
          _ = 73359 * 3 ^ (e3 - 3) * 11 ^ (e11 - 1) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) := by ring
      have h2 : 23 ≤ 23 ^ e23 := by
        calc 23 = 23 ^ 1 := by norm_num
          _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23
      have h3 : 73 ≤ 73 ^ e73 := by
        calc 73 = 73 ^ 1 := by norm_num
          _ ≤ 73 ^ e73 := Nat.pow_le_pow_right (by decide) he73
      have h12 : 73359 * 23 ≤ M0 * 23 ^ e23 := Nat.mul_le_mul h1 h2
      have h123 : 73359 * 23 * 73 ≤ M0 * 23 ^ e23 * 73 ^ e73 := Nat.mul_le_mul h12 h3
      omega
    have hq1_pow : q1 ≤ q1 ^ e1 := by
      calc q1 = q1 ^ 1 := (pow_one q1).symm
        _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
    have hq2_pow : q1 ≤ q2 ^ e2 := by
      calc q1 ≤ q2 := le_of_lt hq1_lt_q2
        _ = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
    have hq1_sq : 123169761 * (q1 * q1) < BOUND := by
      have h1 : q1 * q1 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul hq1_pow hq2_pow
      have h2 : 123169761 * (q1 * q1) ≤ (M0 * 23 ^ e23 * 73 ^ e73) * (q1 ^ e1 * q2 ^ e2) :=
        Nat.mul_le_mul hP_ge h1
      have h3 : (M0 * 23 ^ e23 * 73 ^ e73) * (q1 ^ e1 * q2 ^ e2) = n := by
        rw [hn_eq]; dsimp only [M0]; ring
      omega
    have hq1_le : q1 ≤ 2849386 := by
      by_contra hgt
      have h1 : 2849387 ≤ q1 := by omega
      have h2 : 2849387 * 2849387 ≤ q1 * q1 := Nat.mul_le_mul h1 h1
      have h3 : 123169761 * (2849387 * 2849387) ≤ 123169761 * (q1 * q1) :=
        Nat.mul_le_mul_left _ h2
      have hbd : BOUND < 123169761 * (2849387 * 2849387) := by norm_num [BOUND]
      linarith
    omega
  set U3 := sigmaPE q1 e1 * U2
  have hc3_q1 : CoversDiv (M0 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1) 19 U3 :=
    coversDiv_mul_pow e1 (by positivity) (by omega)
      (((hcop_M0 hq1P (by omega)).mul_left
        ((prime_coprime_of_lt hP23 hq1P (by omega)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP73 hq1P (by omega)).pow_left e73))
      (by decide) (by omega) hc2 hq1_bound
  -- Ratio bound: 61022 * P1 ≤ 73359 * U3
  set P1 := M0 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1
  have hP1_pos_c : 0 < P1 := by
    have hq1_pos : 0 < q1 := by omega
    dsimp only [P1]; positivity
  have hU3_ge : 108375072 ≤ U3 := by
    have h1 : 1 ≤ sigmaPE q1 e1 := sigmaPE_pos q1 e1
    have h2 : U2 ≤ sigmaPE q1 e1 * U2 := Nat.le_mul_of_pos_left U2 h1
    omega
  have hU0_rel : 61022 * M0 = 73359 * U0 := by
    rw [← hM0_eq]; dsimp only [U0]; ring
  have hU3_rel : 61022 * P1 ≤ 73359 * U3 := by
    have h1 : 23 ^ e23 * 73 ^ e73 * q1 ^ e1 ≤ sigmaPE 23 e23 * sigmaPE 73 e73 * sigmaPE q1 e1 :=
      Nat.mul_le_mul (Nat.mul_le_mul (sigmaPE_ge_pow 23 e23) (sigmaPE_ge_pow 73 e73))
        (sigmaPE_ge_pow q1 e1)
    calc 61022 * P1
        = (61022 * M0) * (23 ^ e23 * 73 ^ e73 * q1 ^ e1) := by dsimp only [P1]; ring
      _ = (73359 * U0) * (23 ^ e23 * 73 ^ e73 * q1 ^ e1) := by rw [hU0_rel]
      _ ≤ (73359 * U0) * (sigmaPE 23 e23 * sigmaPE 73 e73 * sigmaPE q1 e1) :=
          Nat.mul_le_mul_left _ h1
      _ = 73359 * U3 := by dsimp only [U3, U2, U1]; ring
  have hq2_bound : q2 * 19 + 19 ≤ U3 + 1 := by
    by_cases hP1_big : 155000000000 ≤ P1
    · have hq2_pow : q2 ≤ q2 ^ e2 := by
        calc q2 = q2 ^ 1 := (pow_one q2).symm
          _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
      have hP1q2_lt : P1 * q2 < BOUND := by
        have h1 : P1 * q2 ≤ P1 * q2 ^ e2 := Nat.mul_le_mul_left P1 hq2_pow
        have h2 : P1 * q2 ^ e2 = n := by rw [hn_eq]
        omega
      have hP1_sq : 155000000000 * 155000000000 ≤ P1 * P1 := Nat.mul_le_mul hP1_big hP1_big
      have hq2_83_step : 83 * (q2 * 19 + 19) ≤ 1596 * q2 := by omega
      have hmul : (83 * 73359 * P1) * (q2 * 19 + 19) < (83 * 73359 * P1) * U3 := by
        have h0 : (83 * 73359 * P1) * (q2 * 19 + 19) ≤ (73359 * 1596) * (P1 * q2) := by
          calc (83 * 73359 * P1) * (q2 * 19 + 19)
              = (73359 * P1) * (83 * (q2 * 19 + 19)) := by ring
            _ ≤ (73359 * P1) * (1596 * q2) := Nat.mul_le_mul_left _ hq2_83_step
            _ = (73359 * 1596) * (P1 * q2) := by ring
        have h1 : (73359 * 1596) * (P1 * q2) < (73359 * 1596) * BOUND :=
          Nat.mul_lt_mul_of_pos_left hP1q2_lt (by decide)
        have h2 : (73359 * 1596) * BOUND < 83 * 61022 * (155000000000 * 155000000000) := by
          norm_num [BOUND]
        have h3 : 83 * 61022 * (155000000000 * 155000000000) ≤ 83 * 61022 * (P1 * P1) :=
          Nat.mul_le_mul_left _ hP1_sq
        have h4 : 83 * 61022 * (P1 * P1) ≤ (83 * 73359 * P1) * U3 := by
          calc 83 * 61022 * (P1 * P1) = (83 * P1) * (61022 * P1) := by ring
            _ ≤ (83 * P1) * (73359 * U3) := Nat.mul_le_mul_left _ hU3_rel
            _ = (83 * 73359 * P1) * U3 := by ring
        omega
      have hlt : q2 * 19 + 19 < U3 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    · have hP1_lt : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 <
          155000000000 := by
        have : P1 = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 := rfl
        omega
      have hab' : 2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
            q1 ^ e1 * q2 ^ e2) <
          sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 *
            sigmaPE 73 e73 * sigmaPE q1 e1 * sigmaPE q2 e2 := by
        rw [← hn_eq, ← hSN_eq]; exact hab
      have hq2_lt : q2 < 200 :=
        q2_lt_200_of_small_P1 he3 he11 he13 he19 he23 he73 he1 hq1_79 hq2_83 hP1_lt hab'
      omega
  set U4 := sigmaPE q2 e2 * U3
  have hc4_raw : CoversDiv (P1 * q2 ^ e2) 19 U4 :=
    coversDiv_mul_pow e2 hP1_pos_c (by omega)
      ((((hcop_M0 hq2P (by omega)).mul_left
        ((prime_coprime_of_lt hP23 hq2P (by omega)).pow_left e23)).mul_left
        ((prime_coprime_of_lt hP73 hq2P (by omega)).pow_left e73)).mul_left
        ((prime_coprime_of_lt hq1P hq2P hq1_lt_q2).pow_left e1))
      (by decide) (by omega) hc3_q1 hq2_bound
  have hn_P1 : P1 * q2 ^ e2 = n := by rw [hn_eq]
  have hc4 : CoversDiv n 19 U4 := hn_P1 ▸ hc4_raw
  have hU4_rel : 61022 * n ≤ 73359 * U4 := by
    calc 61022 * n = (61022 * P1) * q2 ^ e2 := by rw [← hn_P1]; ring
      _ ≤ (73359 * U3) * sigmaPE q2 e2 := Nat.mul_le_mul hU3_rel (sigmaPE_ge_pow q2 e2)
      _ = 73359 * U4 := by dsimp only [U4]; ring
  have hDelta_le_U4 : SN - 2 * n ≤ U4 := by omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hc4 (SN - 2 * n) hDelta19 hDelta_le_U4
  have hT_prop : T ⊆ n.properDivisors := by
    intro x hx
    have hx_div := Nat.mem_divisors.mp (hT_sub hx)
    rw [Nat.mem_properDivisors]
    refine ⟨hx_div.1, ?_⟩
    have hx_le_sum : x ≤ ∑ d ∈ T, d := by
      simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    omega
  subst hSN_def
  exact hW.2 (pseudoperfect_of_excess_sum hn_pos hab T hT_prop hT_sum)

/- ### Part 4: Exact `Δ ∈ {2, 6, 8, 18}` recursive DFS certificate -/

private def badMod (S : ℕ) : Bool :=
  S % 27 == 0 || S % 11 == 0 || S % 13 == 0 || S % 19 == 0 || S % 23 == 0 || S % 73 == 0

private lemma not_mod_zero_of_dvd {m n SN Δ S : ℕ}
    (hm_n : m ∣ n) (hS_dvd : S ∣ SN) (hSN : SN = 2 * n + Δ) (hnd : ¬ m ∣ Δ) : S % m ≠ 0 := by
  intro h0
  have hm_Δ : m ∣ Δ := by
    have : Δ = SN - 2 * n := by omega
    rw [this]
    exact Nat.dvd_sub (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hS_dvd) (dvd_mul_of_dvd_right hm_n 2)
  exact hnd hm_Δ

private lemma badMod_false {n SN Δ S : ℕ}
    (h27 : 27 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) (h19 : 19 ∣ n) (h23 : 23 ∣ n) (h73 : 73 ∣ n)
    (hS_dvd : S ∣ SN) (hSN : SN = 2 * n + Δ)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18) : badMod S = false := by
  have h1 : S % 27 ≠ 0 :=
    not_mod_zero_of_dvd h27 hS_dvd hSN (by rcases hΔ with rfl | rfl | rfl | rfl <;> decide)
  have h2 : S % 11 ≠ 0 :=
    not_mod_zero_of_dvd h11 hS_dvd hSN (by rcases hΔ with rfl | rfl | rfl | rfl <;> decide)
  have h3 : S % 13 ≠ 0 :=
    not_mod_zero_of_dvd h13 hS_dvd hSN (by rcases hΔ with rfl | rfl | rfl | rfl <;> decide)
  have h4 : S % 19 ≠ 0 :=
    not_mod_zero_of_dvd h19 hS_dvd hSN (by rcases hΔ with rfl | rfl | rfl | rfl <;> decide)
  have h5 : S % 23 ≠ 0 :=
    not_mod_zero_of_dvd h23 hS_dvd hSN (by rcases hΔ with rfl | rfl | rfl | rfl <;> decide)
  have h6 : S % 73 ≠ 0 :=
    not_mod_zero_of_dvd h73 hS_dvd hSN (by rcases hΔ with rfl | rfl | rfl | rfl <;> decide)
  simp [badMod, h1, h2, h3, h4, h5, h6]

private def checkE2Loop (P1 S1 q2 d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p2, s2 =>
    if BOUND ≤ P1 * p2 then true
    else decide (S1 * s2 ≠ 2 * (P1 * p2) + d) &&
         checkE2Loop P1 S1 q2 d fuel (p2 * q2) (s2 + p2 * q2)

private lemma checkE2Loop_sound {P1 S1 q2 d e2 : ℕ}
    (hq2 : 2 ≤ q2) (hlt : P1 * q2 ^ e2 < BOUND)
    (hSN : S1 * sigmaPE q2 e2 = 2 * (P1 * q2 ^ e2) + d) :
    ∀ (fuel e : ℕ), e ≤ e2 →
      checkE2Loop P1 S1 q2 d fuel (q2 ^ e) (sigmaPE q2 e) = true → False
  | 0, _, _, hchk => by simp [checkE2Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE2Loop at hchk
    by_cases hbig : BOUND ≤ P1 * q2 ^ e
    · have hpow : q2 ^ e ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he
      have hle : P1 * q2 ^ e ≤ P1 * q2 ^ e2 := Nat.mul_le_mul_left P1 hpow
      omega
    · rw [if_neg hbig] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hEq : e = e2
      · subst hEq; exact hchk.1 hSN
      · have hnext := hchk.2
        have hpow : q2 ^ e * q2 = q2 ^ (e + 1) := by ring
        have hsig : sigmaPE q2 e + q2 ^ (e + 1) = sigmaPE q2 (e + 1) := rfl
        rw [hpow, hsig] at hnext
        exact checkE2Loop_sound hq2 hlt hSN fuel (e + 1) (by omega) hnext

private lemma unique_q2_of_delta_ge2 {P1 S1 q2 d e2 : ℕ}
    (hq2 : 2 ≤ q2) (he2 : 2 ≤ e2) (hdef1 : S1 < 2 * P1) (hS1_gt : d < S1)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (P1 * q2))
    (hSN : S1 * sigmaPE q2 e2 = 2 * (P1 * q2 ^ e2) + d) :
    q2 = S1 / (2 * P1 - S1) + 1 ∧ (S1 - d) % q2 = 0 := by
  set D1 := 2 * P1 - S1
  have h2P1 : 2 * P1 = S1 + D1 := by omega
  have hD1_pos : 0 < D1 := by omega
  have hpred : sigmaPE q2 e2 * (q2 - 1) + 1 = q2 * q2 ^ e2 := by
    have h := sigmaPE_mul_pred q2 e2 (by omega)
    have hp : q2 ^ (e2 + 1) = q2 * q2 ^ e2 := by ring
    omega
  have hid : S1 * q2 ^ e2 = D1 * (q2 - 1) * q2 ^ e2 + d * (q2 - 1) + S1 := by
    have hmul : S1 * (q2 * q2 ^ e2) = (2 * (P1 * q2 ^ e2) + d) * (q2 - 1) + S1 := by
      calc S1 * (q2 * q2 ^ e2)
          = S1 * (sigmaPE q2 e2 * (q2 - 1) + 1) := by rw [hpred]
        _ = (S1 * sigmaPE q2 e2) * (q2 - 1) + S1 := by ring
        _ = (2 * (P1 * q2 ^ e2) + d) * (q2 - 1) + S1 := by rw [hSN]
    have hq2_split : q2 = (q2 - 1) + 1 := by omega
    have hS1q2 : S1 * q2 = S1 * ((q2 - 1) + 1) := by rw [← hq2_split]
    have hlhs : S1 * (q2 * q2 ^ e2) = S1 * (q2 - 1) * q2 ^ e2 + S1 * q2 ^ e2 := by
      calc S1 * (q2 * q2 ^ e2) = (S1 * q2) * q2 ^ e2 := by ring
        _ = (S1 * ((q2 - 1) + 1)) * q2 ^ e2 := by rw [hS1q2]
        _ = S1 * (q2 - 1) * q2 ^ e2 + S1 * q2 ^ e2 := by ring
    have hrhs : (2 * (P1 * q2 ^ e2) + d) * (q2 - 1) + S1 =
        S1 * (q2 - 1) * q2 ^ e2 + D1 * (q2 - 1) * q2 ^ e2 + d * (q2 - 1) + S1 := by
      have h2p : 2 * (P1 * q2 ^ e2) = (S1 + D1) * q2 ^ e2 := by
        calc 2 * (P1 * q2 ^ e2) = (2 * P1) * q2 ^ e2 := by ring
          _ = (S1 + D1) * q2 ^ e2 := by rw [h2P1]
      rw [h2p]; ring
    omega
  have hlt1 : D1 * (q2 - 1) < S1 := by
    have h1 : D1 * (q2 - 1) * q2 ^ e2 < S1 * q2 ^ e2 := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hlt2 : S1 < D1 * q2 := by
    have h1 : S1 * q2 + S1 < S1 * q2 + D1 * q2 := by
      calc S1 * q2 + S1 = S1 * (q2 + 1) := by ring
        _ < 2 * (P1 * q2) := hdef_q2
        _ = (2 * P1) * q2 := by ring
        _ = (S1 + D1) * q2 := by rw [h2P1]
        _ = S1 * q2 + D1 * q2 := by ring
    omega
  have hq2_eq : q2 = S1 / D1 + 1 := by
    have hdm : D1 * (S1 / D1) + S1 % D1 = S1 := Nat.div_add_mod S1 D1
    have hmod_lt : S1 % D1 < D1 := Nat.mod_lt S1 hD1_pos
    have hle_div : q2 - 1 ≤ S1 / D1 := by
      by_contra hlt_d
      have hle_m : S1 / D1 + 1 ≤ q2 - 1 := by omega
      have hmul := Nat.mul_le_mul_left D1 hle_m
      have hexp : D1 * (S1 / D1 + 1) = D1 * (S1 / D1) + D1 := by ring
      omega
    have hlt_div : S1 / D1 < q2 := by
      by_contra hge_d
      have := Nat.mul_le_mul_left D1 (by omega : q2 ≤ S1 / D1)
      omega
    omega
  have hdvd : q2 ∣ S1 - d := by
    obtain ⟨k, rfl⟩ : ∃ k, e2 = k + 1 := ⟨e2 - 1, by omega⟩
    have hsig : sigmaPE q2 (k + 1) = q2 * sigmaPE q2 k + 1 := sigmaPE_succ_eq q2 k
    have hpow : q2 ^ (k + 1) = q2 * q2 ^ k := by ring
    rw [hsig, hpow] at hSN
    refine ⟨2 * P1 * q2 ^ k - S1 * sigmaPE q2 k, ?_⟩
    have hle_sub : S1 * sigmaPE q2 k ≤ 2 * P1 * q2 ^ k := by
      have h1 : q2 * (S1 * sigmaPE q2 k) ≤ q2 * (2 * P1 * q2 ^ k) := by
        have h2 : S1 * (q2 * sigmaPE q2 k + 1) = q2 * (S1 * sigmaPE q2 k) + S1 := by ring
        have h3 : 2 * (P1 * (q2 * q2 ^ k)) + d = q2 * (2 * P1 * q2 ^ k) + d := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    rw [Nat.mul_sub_left_distrib]
    have h2 : S1 * (q2 * sigmaPE q2 k + 1) = q2 * (S1 * sigmaPE q2 k) + S1 := by ring
    have h3 : 2 * (P1 * (q2 * q2 ^ k)) + d = q2 * (2 * P1 * q2 ^ k) + d := by ring
    omega
  exact ⟨hq2_eq, Nat.mod_eq_zero_of_dvd hdvd⟩

private def checkDelta (P1 S1 D1 q1 d : ℕ) : Bool :=
  if (S1 % 9 == 0 && d % 9 != 0) || (S1 % 3 == 0 && d % 3 != 0) || (S1 % 4 == 0 && d % 4 != 2) then
    true
  else if d < S1 then
    let ok1 :=
      if (S1 - d) % D1 == 0 then
        let q2 := (S1 - d) / D1
        decide (q2 < q1 + 2 ∨ BOUND ≤ P1 * q2)
      else true
    let ok2 :=
      if BOUND ≤ P1 * (q1 + 2) * (q1 + 2) then true
      else
        let q2 := S1 / D1 + 1
        if (S1 - d) % q2 == 0 && decide (q1 + 2 ≤ q2) && decide (P1 * q2 * q2 < BOUND) then
          checkE2Loop P1 S1 q2 d 4 (q2 * q2) (1 + q2 + q2 * q2)
        else true
    ok1 && ok2
  else false

private lemma checkDelta_sound {P1 S1 q1 q2 e2 d : ℕ}
    (h9_P1 : 9 ∣ P1) (hOdd_n : Odd (P1 * q2 ^ e2))
    (hq2_lo : q1 + 2 ≤ q2) (he2_pos : 1 ≤ e2)
    (hdef1 : S1 < 2 * P1)
    (hlt : P1 * q2 ^ e2 < BOUND)
    (hSN : S1 * sigmaPE q2 e2 = 2 * (P1 * q2 ^ e2) + d)
    (hdef_q2 : 2 ≤ e2 → S1 * (q2 + 1) < 2 * (P1 * q2))
    (hchk : checkDelta P1 S1 (2 * P1 - S1) q1 d = true) : False := by
  set D1 := 2 * P1 - S1
  unfold checkDelta at hchk
  dsimp only at hchk
  have hmod_kill :
      ¬ ((S1 % 9 == 0 && d % 9 != 0) || (S1 % 3 == 0 && d % 3 != 0) ||
         (S1 % 4 == 0 && d % 4 != 2)) = true := by
    intro hbad
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
    rcases hbad with (⟨h9, hd9⟩ | ⟨h3, hd3⟩) | ⟨h4, hd4⟩
    · have h9_SN : 9 ∣ S1 * sigmaPE q2 e2 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h9) _
      have h9_2n : 9 ∣ 2 * (P1 * q2 ^ e2) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h9_P1 _) 2
      have h9_d : 9 ∣ d := by
        have : d = S1 * sigmaPE q2 e2 - 2 * (P1 * q2 ^ e2) := by omega
        rw [this]; exact Nat.dvd_sub h9_SN h9_2n
      exact hd9 (Nat.mod_eq_zero_of_dvd h9_d)
    · have h3_SN : 3 ∣ S1 * sigmaPE q2 e2 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _
      have h3_P1 : 3 ∣ P1 := dvd_trans (by decide : 3 ∣ 9) h9_P1
      have h3_2n : 3 ∣ 2 * (P1 * q2 ^ e2) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_P1 _) 2
      have h3_d : 3 ∣ d := by
        have : d = S1 * sigmaPE q2 e2 - 2 * (P1 * q2 ^ e2) := by omega
        rw [this]; exact Nat.dvd_sub h3_SN h3_2n
      exact hd3 (Nat.mod_eq_zero_of_dvd h3_d)
    · have h4_SN : 4 ∣ S1 * sigmaPE q2 e2 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h4) _
      rcases h4_SN with ⟨a, ha⟩
      rcases hOdd_n with ⟨b, hb⟩
      omega
  rw [if_neg hmod_kill] at hchk
  by_cases hd_lt : d < S1
  · rw [if_pos hd_lt] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok1, hok2⟩
    by_cases he2_1 : e2 = 1
    · subst he2_1
      have hsig2 : sigmaPE q2 1 = q2 + 1 := by simp [sigmaPE]; ring
      rw [hsig2, pow_one] at hSN
      rw [pow_one] at hlt
      have hmul : D1 * q2 = S1 - d := by
        have h1 : 2 * P1 = S1 + D1 := by omega
        have h2 : S1 * q2 + S1 = (S1 + D1) * q2 + d := by
          calc S1 * q2 + S1 = S1 * (q2 + 1) := by ring
            _ = 2 * (P1 * q2) + d := hSN
            _ = (2 * P1) * q2 + d := by ring
            _ = (S1 + D1) * q2 + d := by rw [h1]
        have h3 : S1 * q2 + S1 = S1 * q2 + D1 * q2 + d := by
          calc S1 * q2 + S1 = (S1 + D1) * q2 + d := h2
            _ = S1 * q2 + D1 * q2 + d := by ring
        omega
      have hmod0 : (S1 - d) % D1 = 0 := Nat.mod_eq_zero_of_dvd ⟨q2, hmul.symm⟩
      have hdiv : (S1 - d) / D1 = q2 := by
        rw [← hmul, Nat.mul_div_cancel_left q2 (by omega)]
      simp only [hmod0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, hdiv] at hok1
      omega
    · have he2_ge2 : 2 ≤ e2 := by omega
      have hq2_sq : q2 * q2 ≤ q2 ^ e2 := by
        calc q2 * q2 = q2 ^ 2 := by ring
          _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_ge2
      have hnotbig : ¬ BOUND ≤ P1 * (q1 + 2) * (q1 + 2) := by
        have h1 : (q1 + 2) * (q1 + 2) ≤ q2 * q2 := Nat.mul_le_mul hq2_lo hq2_lo
        have h2 : P1 * (q1 + 2) * (q1 + 2) ≤ P1 * q2 ^ e2 := by
          calc P1 * (q1 + 2) * (q1 + 2) = P1 * ((q1 + 2) * (q1 + 2)) := by ring
            _ ≤ P1 * (q2 ^ e2) := Nat.mul_le_mul_left P1 (le_trans h1 hq2_sq)
        omega
      rw [if_neg hnotbig] at hok2
      obtain ⟨hq2_eq, hmod0⟩ :=
        unique_q2_of_delta_ge2 (by omega) he2_ge2 hdef1 hd_lt (hdef_q2 he2_ge2) hSN
      have hP1q2sq : P1 * q2 * q2 < BOUND := by
        have h1 : P1 * q2 * q2 ≤ P1 * q2 ^ e2 := by
          calc P1 * q2 * q2 = P1 * (q2 * q2) := by ring
            _ ≤ P1 * q2 ^ e2 := Nat.mul_le_mul_left P1 hq2_sq
        omega
      have hcond : ((S1 - d) % (S1 / D1 + 1) == 0 &&
          decide (q1 + 2 ≤ S1 / D1 + 1) &&
          decide (P1 * (S1 / D1 + 1) * (S1 / D1 + 1) < BOUND)) = true := by
        rw [← hq2_eq]
        simp [hmod0, hq2_lo, hP1q2sq]
      rw [if_pos hcond, ← hq2_eq] at hok2
      have hok2' : checkE2Loop P1 S1 q2 d 4 (q2 ^ 2) (sigmaPE q2 2) = true := by
        have h1 : q2 ^ 2 = q2 * q2 := by ring
        have h2 : sigmaPE q2 2 = 1 + q2 + q2 * q2 := by simp [sigmaPE]; ring
        simpa only [h1, h2] using hok2
      exact checkE2Loop_sound (by omega) hlt hSN 4 2 he2_ge2 hok2'
  · rw [if_neg hd_lt] at hchk; exact Bool.false_ne_true hchk

private def checkE1Loop (P S q1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p1, s1 =>
    let P1 := P * p1
    let S1 := S * s1
    if BOUND ≤ P1 * (q1 + 2) then true
    else if 2 * P1 ≤ S1 then true
    else
      let ok :=
        if badMod S1 then true
        else
          let D1 := 2 * P1 - S1
          checkDelta P1 S1 D1 q1 2 && checkDelta P1 S1 D1 q1 6 &&
          checkDelta P1 S1 D1 q1 8 && checkDelta P1 S1 D1 q1 18
      ok && checkE1Loop P S q1 fuel (p1 * q1) (s1 + p1 * q1)

private lemma checkE1Loop_sound {P S q1 q2 e1 e2 Δ : ℕ}
    (hq1 : 2 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (he2_pos : 1 ≤ e2)
    (h9_P : 9 ∣ P) (hOdd_n : Odd (P * q1 ^ e1 * q2 ^ e2))
    (hbad_S1 : badMod (S * sigmaPE q1 e1) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (hlt : P * q1 ^ e1 * q2 ^ e2 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + Δ)
    (hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2)) :
    ∀ (fuel e : ℕ), e ≤ e1 →
      checkE1Loop P S q1 fuel (q1 ^ e) (sigmaPE q1 e) = true → False
  | 0, _, _, hchk => by simp [checkE1Loop] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkE1Loop at hchk
    dsimp only at hchk
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    by_cases hbig : BOUND ≤ P * q1 ^ e * (q1 + 2)
    · have h1 : q1 ^ e * (q1 + 2) ≤ q1 ^ e1 * q2 ^ e2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (by omega)
      have h2 : P * q1 ^ e * (q1 + 2) ≤ P * q1 ^ e1 * q2 ^ e2 := by
        calc P * q1 ^ e * (q1 + 2) = P * (q1 ^ e * (q1 + 2)) := by ring
          _ ≤ P * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_left P h1
          _ = P * q1 ^ e1 * q2 ^ e2 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hab_p : 2 * (P * q1 ^ e) ≤ S * sigmaPE q1 e
      · have := hdef_e e he; omega
      · rw [if_neg hab_p] at hchk
        rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
        by_cases hEq : e = e1
        · subst hEq
          have hnb : ¬ badMod (S * sigmaPE q1 e) = true := by rw [hbad_S1]; decide
          rw [if_neg hnb] at hok
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hc2, hc6⟩, hc8⟩, hc18⟩
          have h9_P1 : 9 ∣ P * q1 ^ e := dvd_mul_of_dvd_left h9_P _
          have hdef1 : S * sigmaPE q1 e < 2 * (P * q1 ^ e) := hdef_e e (le_refl e)
          rcases hΔ with rfl | rfl | rfl | rfl
          · exact checkDelta_sound h9_P1 hOdd_n hq2_lo he2_pos hdef1 hlt hSN hdef_q2 hc2
          · exact checkDelta_sound h9_P1 hOdd_n hq2_lo he2_pos hdef1 hlt hSN hdef_q2 hc6
          · exact checkDelta_sound h9_P1 hOdd_n hq2_lo he2_pos hdef1 hlt hSN hdef_q2 hc8
          · exact checkDelta_sound h9_P1 hOdd_n hq2_lo he2_pos hdef1 hlt hSN hdef_q2 hc18
        · have hpow : q1 ^ e * q1 = q1 ^ (e + 1) := by ring
          have hsig : sigmaPE q1 e + q1 ^ (e + 1) = sigmaPE q1 (e + 1) := rfl
          rw [hpow, hsig] at hnext
          exact checkE1Loop_sound hq1 hq2_lo he2_pos h9_P hOdd_n hbad_S1 hΔ hlt hSN
            hdef_e hdef_q2 fuel (e + 1) (by omega) hnext

private def checkQ1Loop (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q1 =>
    if BOUND ≤ P * q1 * (q1 + 2) then true
    else if S * q1 * (q1 + 2) ≤ 2 * P * (q1 - 1) * (q1 + 1) then true
    else
      let ok :=
        if q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0 || q1 % 11 == 0 || q1 % 13 == 0 ||
            2 * (P * q1) ≤ S * (q1 + 1) then true
        else checkE1Loop P S q1 7 q1 (q1 + 1)
      ok && checkQ1Loop P S fuel (q1 + 2)

private lemma checkQ1Loop_sound {P S q1 q2 e1 e2 Δ : ℕ}
    (hS_pos : 0 < S) (hq1P : q1.Prime) (hq1Odd : Odd q1)
    (hq2_lo : q1 + 2 ≤ q2) (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2)
    (h9_P : 9 ∣ P) (hOdd_n : Odd (P * q1 ^ e1 * q2 ^ e2))
    (hbad_S1 : badMod (S * sigmaPE q1 e1) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (hlt : P * q1 ^ e1 * q2 ^ e2 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + Δ)
    (hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2)) :
    ∀ (fuel qlo : ℕ), Odd qlo → 79 ≤ qlo → qlo ≤ q1 →
      checkQ1Loop P S fuel qlo = true → False
  | 0, _, _, _, _, hchk => by simp [checkQ1Loop] at hchk
  | fuel + 1, qlo, hqlo_odd, hqlo_79, hqlo_le, hchk => by
    unfold checkQ1Loop at hchk
    dsimp only at hchk
    have hq1_pow_ge : q1 ≤ q1 ^ e1 := by
      calc q1 = q1 ^ 1 := (pow_one q1).symm
        _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
    have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
      calc q2 = q2 ^ 1 := (pow_one q2).symm
        _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
    by_cases hbig : BOUND ≤ P * qlo * (qlo + 2)
    · have h1 : qlo * (qlo + 2) ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : P * qlo * (qlo + 2) ≤ P * q1 ^ e1 * q2 ^ e2 := by
        calc P * qlo * (qlo + 2) = P * (qlo * (qlo + 2)) := by ring
          _ ≤ P * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_left P h1
          _ = P * q1 ^ e1 * q2 ^ e2 := by ring
      omega
    · rw [if_neg hbig] at hchk
      by_cases hquad : S * qlo * (qlo + 2) ≤ 2 * P * (qlo - 1) * (qlo + 1)
      · have hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2 := by
          rcases hΔ with rfl | rfl | rfl | rfl <;> omega
        have hqab := q1_abundance_bound hS_pos (by omega) hq2_lo hab
        have hlt_q := q1_lt_of_ab (by omega) hquad hqab
        omega
      · rw [if_neg hquad] at hchk
        simp only [Bool.and_eq_true] at hchk
        by_cases hEq : q1 = qlo
        · subst hEq
          have hm3  : q1 % 3  ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm5  : q1 % 5  ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm7  : q1 % 7  ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm11 : q1 % 11 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hm13 : q1 % 13 ≠ 0 := prime_mod_ne_zero hq1P (by decide) (by omega)
          have hdef1 := hdef_e 1 he1_pos
          have hsig1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
          rw [hsig1, pow_one] at hdef1
          have hskip : ¬ (q1 % 3 == 0 || q1 % 5 == 0 || q1 % 7 == 0 ||
              q1 % 11 == 0 || q1 % 13 == 0 ||
              decide (2 * (P * q1) ≤ S * (q1 + 1))) = true := by
            simp [hm3, hm5, hm7, hm11, hm13, not_le.mpr hdef1]
          have hok := hchk.1
          rw [if_neg hskip] at hok
          have hok' : checkE1Loop P S q1 7 (q1 ^ 1) (sigmaPE q1 1) = true := by
            simpa only [pow_one, hsig1] using hok
          exact checkE1Loop_sound (by omega) hq2_lo he2_pos h9_P hOdd_n hbad_S1 hΔ
            hlt hSN hdef_e hdef_q2 7 1 he1_pos hok'
        · have hqlo2_odd : Odd (qlo + 2) := by
            rcases hqlo_odd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
          have hqlo2_le : qlo + 2 ≤ q1 := by
            rcases hqlo_odd with ⟨a, rfl⟩
            rcases hq1Odd with ⟨b, rfl⟩
            omega
          exact checkQ1Loop_sound hS_pos hq1P hq1Odd hq2_lo he1_pos he2_pos h9_P hOdd_n
            hbad_S1 hΔ hlt hSN hdef_e hdef_q2 fuel (qlo + 2) hqlo2_odd (by omega) hqlo2_le hchk.2

private def checkLeaf (P S : ℕ) : Bool :=
  if badMod S then true
  else if BOUND ≤ P * 79 * 83 then true
  else if 2 * P ≤ S then true
  else if S * 79 * 83 ≤ 2 * P * 78 * 82 then true
  else checkQ1Loop P S 250 79

private lemma checkLeaf_sound {P S q1 q2 e1 e2 Δ : ℕ}
    (hS_pos : 0 < S) (hq1P : q1.Prime) (hq1Odd : Odd q1)
    (hq1_79 : 79 ≤ q1) (hq2_83 : 83 ≤ q2) (hq2_lo : q1 + 2 ≤ q2)
    (he1_pos : 1 ≤ e1) (he2_pos : 1 ≤ e2)
    (h9_P : 9 ∣ P) (hOdd_n : Odd (P * q1 ^ e1 * q2 ^ e2))
    (hbad_P : badMod S = false) (hbad_S1 : badMod (S * sigmaPE q1 e1) = false)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (hlt : P * q1 ^ e1 * q2 ^ e2 < BOUND)
    (hSN : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + Δ)
    (hdef_P : S < 2 * P)
    (hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k))
    (hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2))
    (hchk : checkLeaf P S = true) : False := by
  unfold checkLeaf at hchk
  have hnb : ¬ badMod S = true := by rw [hbad_P]; decide
  rw [if_neg hnb] at hchk
  have hq1_pow_ge : q1 ≤ q1 ^ e1 := by
    calc q1 = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
  have hq2_pow_ge : q2 ≤ q2 ^ e2 := by
    calc q2 = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
  by_cases hbig : BOUND ≤ P * 79 * 83
  · have h1 : 79 * 83 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : P * 79 * 83 ≤ P * q1 ^ e1 * q2 ^ e2 := by
      calc P * 79 * 83 = P * (79 * 83) := by ring
        _ ≤ P * (q1 ^ e1 * q2 ^ e2) := Nat.mul_le_mul_left P h1
        _ = P * q1 ^ e1 * q2 ^ e2 := by ring
    omega
  · rw [if_neg hbig] at hchk
    by_cases hab_P : 2 * P ≤ S
    · omega
    · rw [if_neg hab_P] at hchk
      by_cases hceil : S * 79 * 83 ≤ 2 * P * 78 * 82
      · have hab : 2 * (P * q1 ^ e1 * q2 ^ e2) < S * sigmaPE q1 e1 * sigmaPE q2 e2 := by
          rcases hΔ with rfl | rfl | rfl | rfl <;> omega
        have hqab := q1_leaf_ab_bound hS_pos hq1_79 hq2_83 hab
        omega
      · rw [if_neg hceil] at hchk
        exact checkQ1Loop_sound hS_pos hq1P hq1Odd hq2_lo he1_pos he2_pos h9_P hOdd_n
          hbad_S1 hΔ hlt hSN hdef_e hdef_q2 250 79 (by decide) (le_refl 79) hq1_79 hchk

private def checkExpFor (p remMin : ℕ) (cont : ℕ → ℕ → Bool) (P S : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pp, sp =>
    if BOUND ≤ P * pp * remMin then true
    else
      let ok := if badMod (S * sp) then true else cont (P * pp) (S * sp)
      ok && checkExpFor p remMin cont P S fuel (pp * p) (sp + pp * p)

private lemma checkExpFor_sound {p remMin : ℕ} {cont : ℕ → ℕ → Bool} {P S remProd e_target : ℕ}
    (hp : 2 ≤ p) (hrem : remMin ≤ remProd)
    (hlt : P * p ^ e_target * remProd < BOUND)
    (hbad : badMod (S * sigmaPE p e_target) = false) :
    ∀ (fuel e : ℕ), e ≤ e_target →
      checkExpFor p remMin cont P S fuel (p ^ e) (sigmaPE p e) = true →
      cont (P * p ^ e_target) (S * sigmaPE p e_target) = true
  | 0, _, _, hchk => by simp [checkExpFor] at hchk
  | fuel + 1, e, he, hchk => by
    unfold checkExpFor at hchk
    dsimp only at hchk
    by_cases hbig : BOUND ≤ P * p ^ e * remMin
    · have h1 : p ^ e * remMin ≤ p ^ e_target * remProd :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) hrem
      have h2 : P * p ^ e * remMin ≤ P * p ^ e_target * remProd := by
        calc P * p ^ e * remMin = P * (p ^ e * remMin) := by ring
          _ ≤ P * (p ^ e_target * remProd) := Nat.mul_le_mul_left P h1
          _ = P * p ^ e_target * remProd := by ring
      omega
    · rw [if_neg hbig] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hEq : e = e_target
      · subst hEq
        have hok := hchk.1
        have hnb : ¬ badMod (S * sigmaPE p e) = true := by rw [hbad]; decide
        rw [if_neg hnb] at hok
        exact hok
      · have hnext := hchk.2
        have hpow : p ^ e * p = p ^ (e + 1) := by ring
        have hsig : sigmaPE p e + p ^ (e + 1) = sigmaPE p (e + 1) := rfl
        rw [hpow, hsig] at hnext
        exact checkExpFor_sound hp hrem hlt hbad fuel (e + 1) (by omega) hnext

private def check73 (P S : ℕ) : Bool := checkExpFor 73 (79 * 83) checkLeaf P S 8 73 74
private def check23 (P S : ℕ) : Bool := checkExpFor 23 (73 * 79 * 83) check73 P S 10 23 24
private def check19 (P S : ℕ) : Bool := checkExpFor 19 (23 * 73 * 79 * 83) check23 P S 10 19 20
private def check13 (P S : ℕ) : Bool := checkExpFor 13 (19 * 23 * 73 * 79 * 83) check19 P S 12 13 14
private def check11 (P S : ℕ) : Bool := checkExpFor 11 (13 * 19 * 23 * 73 * 79 * 83) check13 P S 12 11 12

private lemma chk_e3_3 : check11 (3 ^ 3) (sigmaPE 3 3) = true := by
  decide +kernel

private lemma chk_e3_6 : check11 (3 ^ 6) (sigmaPE 3 6) = true := by
  decide +kernel

private lemma chk_e3_7 : check11 (3 ^ 7) (sigmaPE 3 7) = true := by
  decide +kernel

private lemma chk_e3_ge8 :
    checkExpFor 3 (11 * 13 * 19 * 23 * 73 * 79 * 83) check11 1 1 20 (3 ^ 8) (sigmaPE 3 8) = true := by
  decide +kernel

private lemma checkLeaf_of_exps {e3 e11 e13 e19 e23 e73 q1 e1 q2 e2 : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he23 : 1 ≤ e23) (he73 : 1 ≤ e73) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1 : 79 ≤ q1) (hq2 : 83 ≤ q2)
    (hlt : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2 <
      BOUND)
    (hb3  : badMod (sigmaPE 3 e3) = false)
    (hb11 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11) = false)
    (hb13 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13) = false)
    (hb19 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19) = false)
    (hb23 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23) = false)
    (hb73 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23 * sigmaPE 73 e73) = false) :
    checkLeaf (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
        sigmaPE 23 e23 * sigmaPE 73 e73) = true := by
  have h11_ge : 11 ≤ 11 ^ e11 := by
    calc 11 = 11 ^ 1 := by norm_num
      _ ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11
  have h13_ge : 13 ≤ 13 ^ e13 := by
    calc 13 = 13 ^ 1 := by norm_num
      _ ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) he13
  have h19_ge : 19 ≤ 19 ^ e19 := by
    calc 19 = 19 ^ 1 := by norm_num
      _ ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19
  have h23_ge : 23 ≤ 23 ^ e23 := by
    calc 23 = 23 ^ 1 := by norm_num
      _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23
  have h73_ge : 73 ≤ 73 ^ e73 := by
    calc 73 = 73 ^ 1 := by norm_num
      _ ≤ 73 ^ e73 := Nat.pow_le_pow_right (by decide) he73
  have hq1_ge : 79 ≤ q1 ^ e1 := by
    calc 79 ≤ q1 := hq1
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1
  have hq2_ge : 83 ≤ q2 ^ e2 := by
    calc 83 ≤ q2 := hq2
      _ = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
  have h11 : check11 (3 ^ e3) (sigmaPE 3 e3) = true := by
    by_cases h3 : e3 = 3
    · subst h3; exact chk_e3_3
    · by_cases h4 : e3 = 4
      · subst h4; simp [badMod, sigmaPE] at hb3
      · by_cases h5 : e3 = 5
        · subst h5; simp [badMod, sigmaPE] at hb3
        · by_cases h6 : e3 = 6
          · subst h6; exact chk_e3_6
          · by_cases h7 : e3 = 7
            · subst h7; exact chk_e3_7
            · have hrem : 11 * 13 * 19 * 23 * 73 * 79 * 83 ≤
                  11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul h11_ge h13_ge) h19_ge) h23_ge) h73_ge)
                  hq1_ge) hq2_ge
              have hlt' : 1 * 3 ^ e3 *
                  (11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) <
                  BOUND := by
                have : 1 * 3 ^ e3 *
                    (11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) =
                    3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
                    q1 ^ e1 * q2 ^ e2 := by ring
                omega
              have hb3' : badMod (1 * sigmaPE 3 e3) = false := by simpa using hb3
              have hres := checkExpFor_sound (p := 3) (by decide) hrem hlt' hb3' 20 8
                (by omega) chk_e3_ge8
              simpa using hres
  have h13 : check13 (3 ^ e3 * 11 ^ e11) (sigmaPE 3 e3 * sigmaPE 11 e11) = true := by
    have hrem : 13 * 19 * 23 * 73 * 79 * 83 ≤
        13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h13_ge h19_ge) h23_ge) h73_ge) hq1_ge) hq2_ge
    have hlt' : 3 ^ e3 * 11 ^ e11 *
        (13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) < BOUND := by
      have : 3 ^ e3 * 11 ^ e11 *
          (13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) =
          3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
          q1 ^ e1 * q2 ^ e2 := by ring
      omega
    exact checkExpFor_sound (p := 11) (by decide) hrem hlt' hb11 12 1 he11 h11
  have h19 : check19 (3 ^ e3 * 11 ^ e11 * 13 ^ e13)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13) = true := by
    have hrem : 19 * 23 * 73 * 79 * 83 ≤
        19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        h19_ge h23_ge) h73_ge) hq1_ge) hq2_ge
    have hlt' : (3 ^ e3 * 11 ^ e11) * 13 ^ e13 *
        (19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) < BOUND := by
      have : (3 ^ e3 * 11 ^ e11) * 13 ^ e13 *
          (19 ^ e19 * 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) =
          3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
          q1 ^ e1 * q2 ^ e2 := by ring
      omega
    exact checkExpFor_sound (p := 13) (by decide) hrem hlt' hb13 12 1 he13 h13
  have h23 : check23 (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19) = true := by
    have hrem : 23 * 73 * 79 * 83 ≤ 23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_ge h73_ge) hq1_ge) hq2_ge
    have hlt' : (3 ^ e3 * 11 ^ e11 * 13 ^ e13) * 19 ^ e19 *
        (23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) < BOUND := by
      have : (3 ^ e3 * 11 ^ e11 * 13 ^ e13) * 19 ^ e19 *
          (23 ^ e23 * 73 ^ e73 * q1 ^ e1 * q2 ^ e2) =
          3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
          q1 ^ e1 * q2 ^ e2 := by ring
      omega
    exact checkExpFor_sound (p := 19) (by decide) hrem hlt' hb19 10 1 he19 h19
  have h73 : check73 (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23) = true := by
    have hrem : 73 * 79 * 83 ≤ 73 ^ e73 * q1 ^ e1 * q2 ^ e2 :=
      Nat.mul_le_mul (Nat.mul_le_mul h73_ge hq1_ge) hq2_ge
    have hlt' : (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19) * 23 ^ e23 *
        (73 ^ e73 * q1 ^ e1 * q2 ^ e2) < BOUND := by
      have : (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19) * 23 ^ e23 *
          (73 ^ e73 * q1 ^ e1 * q2 ^ e2) =
          3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
          q1 ^ e1 * q2 ^ e2 := by ring
      omega
    exact checkExpFor_sound (p := 23) (by decide) hrem hlt' hb23 10 1 he23 h23
  have hrem : 79 * 83 ≤ q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul hq1_ge hq2_ge
  have hlt' : (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23) * 73 ^ e73 *
      (q1 ^ e1 * q2 ^ e2) < BOUND := by
    have : (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23) * 73 ^ e73 *
        (q1 ^ e1 * q2 ^ e2) =
        3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
        q1 ^ e1 * q2 ^ e2 := by ring
    omega
  exact checkExpFor_sound (p := 73) (by decide) hrem hlt' hb73 8 1 he73 h73

/- ### Part 5: Modular small-excess closure and main theorem -/

private lemma pair_close_weird {n u v : ℕ} (hn_pos : 0 < n) (hW : n.Weird)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hne : u ≠ v) (hu : u ∣ n) (hv : v ∣ n) (hu_lt : u < n) (hv_lt : v < n)
    (hsum : (∑ d ∈ n.divisors, d) - 2 * n = u + v) : False := by
  have hsub : ({u, v} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨hu, hu_lt⟩
    · rw [Finset.mem_singleton] at hx'; subst hx'
      exact ⟨hv, hv_lt⟩
  have hT_sum : ∑ x ∈ ({u, v} : Finset ℕ), x = (∑ d ∈ n.divisors, d) - 2 * n := by
    rw [Finset.sum_pair hne, hsum]
  exact hW.2 (pseudoperfect_of_excess_sum hn_pos hab {u, v} hsub hT_sum)

private lemma two_dvd_SN_of_lt {e3 e11 e13 e19 e23 e73 q1 e1 q2 e2 n SN : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he23 : 1 ≤ e23) (he73 : 1 ≤ e73) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1_79 : 79 ≤ q1) (hq2_83 : 83 ≤ q2) (hq1Odd : Odd q1) (hq2Odd : Odd q2)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
      q1 ^ e1 * q2 ^ e2)
    (hSN_eq : SN = sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23 * sigmaPE 73 e73 * sigmaPE q1 e1 * sigmaPE q2 e2)
    (hn_lt : n < BOUND) : 2 ∣ SN := by
  by_cases ho3 : Odd e3
  · rw [hSN_eq]
    have h := sigmaPE_even_of_odd_exp (by decide : Odd 3) ho3
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h _) _) _) _) _) _) _
  · by_cases ho11 : Odd e11
    · rw [hSN_eq]
      have h := sigmaPE_even_of_odd_exp (by decide : Odd 11) ho11
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h _) _) _) _) _) _) _
    · by_cases ho13 : Odd e13
      · rw [hSN_eq]
        have h := sigmaPE_even_of_odd_exp (by decide : Odd 13) ho13
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right h _) _) _) _) _) _
      · by_cases ho19 : Odd e19
        · rw [hSN_eq]
          have h := sigmaPE_even_of_odd_exp (by decide : Odd 19) ho19
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _
        · by_cases ho23 : Odd e23
          · rw [hSN_eq]
            have h := sigmaPE_even_of_odd_exp (by decide : Odd 23) ho23
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right h _) _) _) _
          · by_cases ho73 : Odd e73
            · rw [hSN_eq]
              have h := sigmaPE_even_of_odd_exp (by decide : Odd 73) ho73
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right h _) _) _
            · by_cases ho1 : Odd e1
              · rw [hSN_eq]
                have h := sigmaPE_even_of_odd_exp hq1Odd ho1
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
              · by_cases ho2 : Odd e2
                · rw [hSN_eq]
                  have h := sigmaPE_even_of_odd_exp hq2Odd ho2
                  exact dvd_mul_of_dvd_right h _
                · exfalso
                  have he3_4 : 4 ≤ e3 := by
                    rcases Nat.even_or_odd e3 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho3
                  have he11_2 : 2 ≤ e11 := by
                    rcases Nat.even_or_odd e11 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho11
                  have he13_2 : 2 ≤ e13 := by
                    rcases Nat.even_or_odd e13 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho13
                  have he19_2 : 2 ≤ e19 := by
                    rcases Nat.even_or_odd e19 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho19
                  have he23_2 : 2 ≤ e23 := by
                    rcases Nat.even_or_odd e23 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho23
                  have he73_2 : 2 ≤ e73 := by
                    rcases Nat.even_or_odd e73 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho73
                  have he1_2 : 2 ≤ e1 := by
                    rcases Nat.even_or_odd e1 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho1
                  have he2_2 : 2 ≤ e2 := by
                    rcases Nat.even_or_odd e2 with ⟨k, hk⟩ | ho
                    · omega
                    · exact absurd ho ho2
                  have p3  : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_4
                  have p11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11_2
                  have p13 : 13 ^ 2 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) he13_2
                  have p19 : 19 ^ 2 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19_2
                  have p23 : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_2
                  have p73 : 73 ^ 2 ≤ 73 ^ e73 := Nat.pow_le_pow_right (by decide) he73_2
                  have pq1 : 79 ^ 2 ≤ q1 ^ e1 :=
                    le_trans (Nat.pow_le_pow_left hq1_79 2) (Nat.pow_le_pow_right (by omega) he1_2)
                  have pq2 : 83 ^ 2 ≤ q2 ^ e2 :=
                    le_trans (Nat.pow_le_pow_left hq2_83 2) (Nat.pow_le_pow_right (by omega) he2_2)
                  have hall : 3 ^ 4 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 23 ^ 2 * 73 ^ 2 *
                      79 ^ 2 * 83 ^ 2 ≤ n := by
                    rw [hn_eq]
                    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul p3 p11) p13) p19)
                      p23) p73) pq1) pq2
                  have hbound : BOUND < 3 ^ 4 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 23 ^ 2 * 73 ^ 2 *
                      79 ^ 2 * 83 ^ 2 := by norm_num [BOUND]
                  linarith

private lemma close_small_delta {e3 e11 e13 e19 e23 e73 q1 e1 q2 e2 n SN Δ : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19)
    (he23 : 1 ≤ e23) (he73 : 1 ≤ e73) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hq1_79 : 79 ≤ q1) (hq2_83 : 83 ≤ q2) (hq2_lo : q1 + 2 ≤ q2)
    (hq1P : q1.Prime) (hq2P : q2.Prime) (hq1Odd : Odd q1) (hn_odd : Odd n)
    (hP_pos : 0 < 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73)
    (hS_pos : 0 < sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23 * sigmaPE 73 e73)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73 *
      q1 ^ e1 * q2 ^ e2)
    (hSN_eq : SN = sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23 * sigmaPE 73 e73 * sigmaPE q1 e1 * sigmaPE q2 e2)
    (hsig_P : ∑ d ∈ (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73).divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23 * sigmaPE 73 e73)
    (hcop_P_q : ∀ {q : ℕ}, q.Prime → 73 < q →
      (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73).Coprime q)
    (hn_lt : n < BOUND) (hab : 2 * n < SN)
    (hΔ_eq : SN - 2 * n = Δ) (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (hD : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  set P := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73
  set S := sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
    sigmaPE 23 e23 * sigmaPE 73 e73
  have hSN_Δ_n : SN = 2 * n + Δ :=
    calc SN = Δ + 2 * n := (Nat.sub_eq_iff_eq_add (le_of_lt hab)).mp hΔ_eq
      _ = 2 * n + Δ := Nat.add_comm _ _
  have hSN_Δ : S * sigmaPE q1 e1 * sigmaPE q2 e2 = 2 * (P * q1 ^ e1 * q2 ^ e2) + Δ := by
    calc S * sigmaPE q1 e1 * sigmaPE q2 e2 = SN := hSN_eq.symm
      _ = 2 * n + Δ := hSN_Δ_n
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2) + Δ := by rw [hn_eq]
  have h27_P : 27 ∣ P := by
    dsimp only [P]
    have h3s : 27 ∣ 3 ^ e3 := by
      have : 3 ^ 3 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 he3
      simpa using this
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3s _) _) _) _) _
  have h9_P : 9 ∣ P := dvd_trans (by decide : 9 ∣ 27) h27_P
  have h27_n : 27 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27_P _) _
  have h11_n : 11 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow_self 11 (Nat.ne_of_gt he11)) _) _) _) _) _) _) _
  have h13_n : 13 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 13 (Nat.ne_of_gt he13)) _) _) _) _) _) _
  have h19_n : 19 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 19 (Nat.ne_of_gt he19)) _) _) _) _) _
  have h23_n : 23 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23)) _) _) _) _
  have h73_n : 73 ∣ n := by
    rw [hn_eq]; dsimp only [P]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 73 (Nat.ne_of_gt he73)) _) _) _
  have hq1_pow_ge : 79 ≤ q1 ^ e1 := by
    calc 79 ≤ q1 := hq1_79
      _ = q1 ^ 1 := (pow_one q1).symm
      _ ≤ q1 ^ e1 := Nat.pow_le_pow_right hq1P.pos he1
  have hq2_pow_ge : 83 ≤ q2 ^ e2 := by
    calc 83 ≤ q2 := hq2_83
      _ = q2 ^ 1 := (pow_one q2).symm
      _ ≤ q2 ^ e2 := Nat.pow_le_pow_right hq2P.pos he2
  have h73_lt_q1 : 73 < q1 := lt_of_lt_of_le (by decide : 73 < 79) hq1_79
  have h73_lt_q2 : 73 < q2 := lt_of_lt_of_le (by decide : 73 < 83) hq2_83
  have hq1_lt_q2 : q1 < q2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hq2_lo
  have hdef_P : S < 2 * P := by
    have hsplit : n = P * (q1 ^ e1 * q2 ^ e2) := by rw [hn_eq]; ring
    have hk_gt1 : 1 < q1 ^ e1 * q2 ^ e2 :=
      lt_of_lt_of_le (by decide : 1 < 79 * 83) (Nat.mul_le_mul hq1_pow_ge hq2_pow_ge)
    exact def_of_mul_factor _ hP_pos hk_gt1 hsplit hsig_P hD
  have hdef_e : ∀ k ≤ e1, S * sigmaPE q1 k < 2 * (P * q1 ^ k) := by
    intro k hk
    have hsplit : n = (P * q1 ^ k) * (q1 ^ (e1 - k) * q2 ^ e2) := by
      rw [hn_eq]
      have hq1s : q1 ^ e1 = q1 ^ k * q1 ^ (e1 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hq1s]; ring
    have hd_pos : 0 < P * q1 ^ k :=
      Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero))
    have hk_gt1 : 1 < q1 ^ (e1 - k) * q2 ^ e2 :=
      lt_of_lt_of_le (by decide : 1 < 1 * 83)
        (Nat.mul_le_mul (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero)) hq2_pow_ge)
    have hsig_k : ∑ x ∈ (P * q1 ^ k).divisors, x = S * sigmaPE q1 k := by
      rw [sum_divisors_mul_coprime ((hcop_P_q hq1P h73_lt_q1).pow_right k), hsig_P,
        sum_divisors_prime_pow hq1P]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_k hD
  have hdef_q2 : 2 ≤ e2 → S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2) := by
    intro he2_ge2
    have hsplit : n = (P * q1 ^ e1 * q2) * q2 ^ (e2 - 1) := by
      rw [hn_eq]
      have hq2s : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by
        conv_lhs => rw [(Nat.add_sub_of_le he2).symm, pow_add, pow_one]
      rw [hq2s]; ring
    have hd_pos : 0 < P * q1 ^ e1 * q2 :=
      Nat.mul_pos (Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hq1P.ne_zero)))
        hq2P.pos
    have hk_gt1 : 1 < q2 ^ (e2 - 1) := by
      have hge1 : 1 ≤ e2 - 1 := Nat.le_sub_of_add_le he2_ge2
      exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 83) hq2_83)
        (calc q2 = q2 ^ 1 := (pow_one q2).symm
          _ ≤ q2 ^ (e2 - 1) := Nat.pow_le_pow_right hq2P.pos hge1)
    have hsig_q2 : ∑ x ∈ (P * q1 ^ e1 * q2).divisors, x = S * sigmaPE q1 e1 * (q2 + 1) := by
      have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P h73_lt_q1).pow_right e1
      have hc2 : (P * q1 ^ e1).Coprime q2 :=
        (hcop_P_q hq2P h73_lt_q2).mul_left
          ((prime_coprime_of_lt hq1P hq2P hq1_lt_q2).pow_left e1)
      rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1, hsig_P,
        sum_divisors_prime_pow hq1P]
      have hsq2 : ∑ d ∈ q2.divisors, d = q2 + 1 := by
        have h := sum_divisors_prime_pow hq2P 1
        simpa [sigmaPE, add_comm] using h
      rw [hsq2]
    exact def_of_mul_factor _ hd_pos hk_gt1 hsplit hsig_q2 hD
  have hb3 : badMod (sigmaPE 3 e3) = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _) _)
      hSN_Δ_n hΔ
  have hb11 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11) = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
      hSN_Δ_n hΔ
  have hb13 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13) = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
      hSN_Δ_n hΔ
  have hb19 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19) = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
      hSN_Δ_n hΔ
  have hb23 : badMod (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
      sigmaPE 23 e23) = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_refl _) _) _) _)
      hSN_Δ_n hΔ
  have hb73 : badMod S = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; dsimp only [S]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
      hSN_Δ_n hΔ
  have hbS1 : badMod (S * sigmaPE q1 e1) = false :=
    badMod_false h27_n h11_n h13_n h19_n h23_n h73_n
      (by rw [hSN_eq]; dsimp only [S]; exact dvd_mul_of_dvd_left (dvd_refl _) _)
      hSN_Δ_n hΔ
  have hleaf := checkLeaf_of_exps he3 he11 he13 he19 he23 he73 he1 he2 hq1_79 hq2_83
    (hn_eq ▸ hn_lt) hb3 hb11 hb13 hb19 hb23 hb73
  exact checkLeaf_sound hS_pos hq1P hq1Odd hq1_79 hq2_83 hq2_lo he1 he2 h9_P
    (hn_eq ▸ hn_odd) hb73 hbS1 hΔ (hn_eq ▸ hn_lt) hSN_Δ hdef_P hdef_e hdef_q2 hleaf

private lemma h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _
  dsimp only
  intro hn_lt_pow hW hD
  -- Unpack 6 fixed slots: (3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false),
  -- (23, 1, false), (73, 1, false)
  rcases xs with _ | ⟨⟨p3, e3⟩, xs1⟩; · simp at hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hp3_eq, he3_ge, _⟩, hxs1⟩
  dsimp only at hp3_eq he3_ge; subst hp3_eq
  rcases xs1 with _ | ⟨⟨p11, e11⟩, xs2⟩; · simp at hxs1
  rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hp11_eq, he11_ge, _⟩, hxs2⟩
  dsimp only at hp11_eq he11_ge; subst hp11_eq
  rcases xs2 with _ | ⟨⟨p13, e13⟩, xs3⟩; · simp at hxs2
  rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hp13_eq, he13_ge, _⟩, hxs3⟩
  dsimp only at hp13_eq he13_ge; subst hp13_eq
  rcases xs3 with _ | ⟨⟨p19, e19⟩, xs4⟩; · simp at hxs3
  rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hp19_eq, he19_ge, _⟩, hxs4⟩
  dsimp only at hp19_eq he19_ge; subst hp19_eq
  rcases xs4 with _ | ⟨⟨p23, e23⟩, xs5⟩; · simp at hxs4
  rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hp23_eq, he23_ge, _⟩, hxs5⟩
  dsimp only at hp23_eq he23_ge; subst hp23_eq
  rcases xs5 with _ | ⟨⟨p73, e73⟩, xs6⟩; · simp at hxs5
  rcases List.forall₂_cons.mp hxs5 with ⟨⟨_, hp73_eq, he73_ge, _⟩, hxs6⟩
  dsimp only at hp73_eq he73_ge; subst hp73_eq
  rcases xs6 with _ | ⟨_, _⟩; swap; · simp at hxs6
  -- Unpack 2 tail primes
  rcases ys with _ | ⟨⟨q1, e1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨q2, e2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hq1_75, _, hq1P, hq1Odd, he1_pos, hq2_lo, _, hq2P, hq2Odd, he2_pos, _⟩
  -- Composite cutoff exclusions: 75 = 3*25, 77 = 7*11, 81 = 9*9
  have hq1_79 : 79 ≤ q1 := by
    by_contra hlt
    have : q1 = 75 ∨ q1 = 76 ∨ q1 = 77 ∨ q1 = 78 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hq1P (by decide)
  have hq2_83 : 83 ≤ q2 := by
    by_contra hlt
    have : q2 = 81 ∨ q2 = 82 := by omega
    rcases this with rfl | rfl <;> exact absurd hq2P (by decide)
  -- Express n and σ(n)
  set n := (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
    ([(3, e3), (11, e11), (13, e13), (19, e19), (23, e23), (73, e73)] ++
     [(q1, e1), (q2, e2)])).prod
  have hn_lt : n < BOUND := hn_lt_pow
  have hP3  : Nat.Prime 3  := by decide
  have hP11 : Nat.Prime 11 := by decide
  have hP13 : Nat.Prime 13 := by decide
  have hP19 : Nat.Prime 19 := by decide
  have hP23 : Nat.Prime 23 := by decide
  have hP73 : Nat.Prime 73 := by decide
  set P := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 73 ^ e73
  have hn_eq : n = P * q1 ^ e1 * q2 ^ e2 := by
    dsimp only [n, P]; simp [List.prod_cons, mul_assoc]
  set S := sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 *
    sigmaPE 23 e23 * sigmaPE 73 e73
  have hsig_P : ∑ d ∈ P.divisors, d = S := by
    dsimp only [P, S]
    have c1 : (3 ^ e3).Coprime (11 ^ e11) :=
      ((prime_coprime_of_lt hP3 hP11 (by decide)).pow_left e3).pow_right e11
    have c2 : (3 ^ e3 * 11 ^ e11).Coprime (13 ^ e13) :=
      (((prime_coprime_of_lt hP3 hP13 (by decide)).pow_left e3).mul_left
        ((prime_coprime_of_lt hP11 hP13 (by decide)).pow_left e11)).pow_right e13
    have c3 : (3 ^ e3 * 11 ^ e11 * 13 ^ e13).Coprime (19 ^ e19) :=
      ((((prime_coprime_of_lt hP3 hP19 (by decide)).pow_left e3).mul_left
        ((prime_coprime_of_lt hP11 hP19 (by decide)).pow_left e11)).mul_left
        ((prime_coprime_of_lt hP13 hP19 (by decide)).pow_left e13)).pow_right e19
    have c4 : (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19).Coprime (23 ^ e23) :=
      (((((prime_coprime_of_lt hP3 hP23 (by decide)).pow_left e3).mul_left
        ((prime_coprime_of_lt hP11 hP23 (by decide)).pow_left e11)).mul_left
        ((prime_coprime_of_lt hP13 hP23 (by decide)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hP23 (by decide)).pow_left e19)).pow_right e23
    have c5 : (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23).Coprime (73 ^ e73) :=
      ((((((prime_coprime_of_lt hP3 hP73 (by decide)).pow_left e3).mul_left
        ((prime_coprime_of_lt hP11 hP73 (by decide)).pow_left e11)).mul_left
        ((prime_coprime_of_lt hP13 hP73 (by decide)).pow_left e13)).mul_left
        ((prime_coprime_of_lt hP19 hP73 (by decide)).pow_left e19)).mul_left
        ((prime_coprime_of_lt hP23 hP73 (by decide)).pow_left e23)).pow_right e73
    rw [sum_divisors_mul_coprime c5, sum_divisors_mul_coprime c4,
      sum_divisors_mul_coprime c3, sum_divisors_mul_coprime c2,
      sum_divisors_mul_coprime c1,
      sum_divisors_prime_pow hP3, sum_divisors_prime_pow hP11,
      sum_divisors_prime_pow hP13, sum_divisors_prime_pow hP19,
      sum_divisors_prime_pow hP23, sum_divisors_prime_pow hP73]
  have hcop_P_q : ∀ {q : ℕ}, q.Prime → 73 < q → P.Coprime q := by
    intro q hq hgt
    dsimp only [P]
    exact ((((((prime_coprime_of_lt hP3 hq (by omega)).pow_left e3).mul_left
      ((prime_coprime_of_lt hP11 hq (by omega)).pow_left e11)).mul_left
      ((prime_coprime_of_lt hP13 hq (by omega)).pow_left e13)).mul_left
      ((prime_coprime_of_lt hP19 hq (by omega)).pow_left e19)).mul_left
      ((prime_coprime_of_lt hP23 hq (by omega)).pow_left e23)).mul_left
      ((prime_coprime_of_lt hP73 hq (by omega)).pow_left e73)
  set SN := ∑ d ∈ n.divisors, d
  have hSN_P : SN = S * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    dsimp only [SN]
    rw [hn_eq]
    have hc1 : P.Coprime (q1 ^ e1) := (hcop_P_q hq1P (by omega)).pow_right e1
    have hc2 : (P * q1 ^ e1).Coprime (q2 ^ e2) :=
      ((hcop_P_q hq2P (by omega)).mul_left
        ((prime_coprime_of_lt hq1P hq2P (by omega)).pow_left e1)).pow_right e2
    rw [sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1, hsig_P,
      sum_divisors_prime_pow hq1P, sum_divisors_prime_pow hq2P]
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hS_pos : 0 < S := by
    dsimp only [S]
    have := sigmaPE_pos 3 e3; have := sigmaPE_pos 11 e11; have := sigmaPE_pos 13 e13
    have := sigmaPE_pos 19 e19; have := sigmaPE_pos 23 e23; have := sigmaPE_pos 73 e73
    positivity
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hab : 2 * n < SN := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hW.1
    have h2 : SN = n + ∑ d ∈ n.properDivisors, d := by
      dsimp only [SN]
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    omega
  -- Uniform abundancy ceiling: 10 * SN < 21 * n
  have h10_SN : 10 * SN < 21 * n := by
    have b3  : 2  * sigmaPE 3  e3  < 3  * 3  ^ e3  := sigmaPE_lt_mul 3  e3  (by decide)
    have b11 : 10 * sigmaPE 11 e11 < 11 * 11 ^ e11 := sigmaPE_lt_mul 11 e11 (by decide)
    have b13 : 12 * sigmaPE 13 e13 < 13 * 13 ^ e13 := sigmaPE_lt_mul 13 e13 (by decide)
    have b19 : 18 * sigmaPE 19 e19 < 19 * 19 ^ e19 := sigmaPE_lt_mul 19 e19 (by decide)
    have b23 : 22 * sigmaPE 23 e23 < 23 * 23 ^ e23 := sigmaPE_lt_mul 23 e23 (by decide)
    have b73 : 72 * sigmaPE 73 e73 < 73 * 73 ^ e73 := sigmaPE_lt_mul 73 e73 (by decide)
    have bq1 : 78 * sigmaPE q1 e1  < 79 * q1 ^ e1  :=
      sigmaPE_lt_mul_of_le (q := 79) (r := q1) (e := e1) (by decide) hq1_79
    have bq2 : 82 * sigmaPE q2 e2  < 83 * q2 ^ e2  :=
      sigmaPE_lt_mul_of_le (q := 83) (r := q2) (e := e2) (by decide) hq2_83
    have bAll := Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' b3 b11) (Nat.mul_lt_mul'' b13 b19))
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' b23 b73) (Nat.mul_lt_mul'' bq1 bq2))
    have hmul : (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * (10 * SN) <
        (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * (21 * n) := by
      have h1 : (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * (10 * SN) <
          (3 * 11 * 13 * 19 * 23 * 73 * 79 * 83 * 10) * n := by
        calc (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * (10 * SN)
            = 10 * (((2 * sigmaPE 3 e3 * (10 * sigmaPE 11 e11)) *
                (12 * sigmaPE 13 e13 * (18 * sigmaPE 19 e19))) *
                ((22 * sigmaPE 23 e23 * (72 * sigmaPE 73 e73)) *
                (78 * sigmaPE q1 e1 * (82 * sigmaPE q2 e2)))) := by
                rw [hSN_P]; dsimp only [S]; ring
          _ < 10 * (((3 * 3 ^ e3 * (11 * 11 ^ e11)) * (13 * 13 ^ e13 * (19 * 19 ^ e19))) *
                ((23 * 23 ^ e23 * (73 * 73 ^ e73)) * (79 * q1 ^ e1 * (83 * q2 ^ e2)))) :=
                Nat.mul_lt_mul_of_pos_left bAll (by decide)
          _ = (3 * 11 * 13 * 19 * 23 * 73 * 79 * 83 * 10) * n := by
                rw [hn_eq]; dsimp only [P]; ring
      have hconst : 3 * 11 * 13 * 19 * 23 * 73 * 79 * 83 * 10 ≤
          (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * 21 := by decide
      calc (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * (10 * SN)
          < (3 * 11 * 13 * 19 * 23 * 73 * 79 * 83 * 10) * n := h1
        _ ≤ ((2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * 21) * n := Nat.mul_le_mul_right n hconst
        _ = (2 * 10 * 12 * 18 * 22 * 72 * 78 * 82) * (21 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Case split: Δ ≥ 19 vs Δ < 19
  by_cases hDelta19 : 19 ≤ SN - 2 * n
  · exact close_large_excess he3_ge he11_ge he13_ge he19_ge he23_ge he73_ge he1_pos he2_pos
      hq1_79 hq2_83 (by omega) hq1P hq2P hn_eq hSN_P rfl hn_pos hn_lt hab h10_SN hDelta19 hW
  · have h2_SN : 2 ∣ SN :=
      two_dvd_SN_of_lt he3_ge he11_ge he13_ge he19_ge he23_ge he73_ge he1_pos he2_pos
        hq1_79 hq2_83 hq1Odd hq2Odd hn_eq hSN_P hn_lt
    have hn_odd : Odd n := by
      rw [hn_eq]; dsimp only [P]
      exact (((((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 11))).mul
        (Odd.pow (by decide : Odd 13))).mul (Odd.pow (by decide : Odd 19))).mul
        (Odd.pow (by decide : Odd 23))).mul (Odd.pow (by decide : Odd 73))).mul
        (Odd.pow hq1Odd)).mul (Odd.pow hq2Odd)
    have hDelta_even :
        SN - 2 * n = 2 ∨ SN - 2 * n = 4 ∨ SN - 2 * n = 6 ∨ SN - 2 * n = 8 ∨
        SN - 2 * n = 10 ∨ SN - 2 * n = 12 ∨ SN - 2 * n = 14 ∨ SN - 2 * n = 16 ∨
        SN - 2 * n = 18 := by
      rcases h2_SN with ⟨a, ha⟩; omega
    have h1_dvd : (1 : ℕ) ∣ n := one_dvd n
    have h9_dvd : (9 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      have h9s : 9 ∣ 3 ^ e3 := by
        have : 3 ^ 2 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 (by omega)
        simpa using this
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left h9s _) _) _) _) _) _) _
    have h3_dvd : (3 : ℕ) ∣ n := dvd_trans (by decide : 3 ∣ 9) h9_dvd
    have h11_dvd : (11 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self 11 (by omega)) _) _) _) _) _) _) _
    have h13_dvd : (13 : ℕ) ∣ n := by
      rw [hn_eq]; dsimp only [P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _) _) _) _
    have hn_gt13 : 13 < n := by
      have hq1_ge : 79 ≤ q1 ^ e1 := by
        calc 79 ≤ q1 := hq1_79
          _ = q1 ^ 1 := (pow_one q1).symm
          _ ≤ q1 ^ e1 := Nat.pow_le_pow_right (by omega) he1_pos
      have hq2_ge : 83 ≤ q2 ^ e2 := by
        calc 83 ≤ q2 := hq2_83
          _ = q2 ^ 1 := (pow_one q2).symm
          _ ≤ q2 ^ e2 := Nat.pow_le_pow_right (by omega) he2_pos
      have h1 : 1 * 79 ≤ P * q1 ^ e1 := Nat.mul_le_mul hP_pos hq1_ge
      have h2 : 1 * 79 * 83 ≤ P * q1 ^ e1 * q2 ^ e2 := Nat.mul_le_mul h1 hq2_ge
      calc 13 < 1 * 79 * 83 := by decide
        _ ≤ P * q1 ^ e1 * q2 ^ e2 := h2
        _ = n := hn_eq.symm
    rcases hDelta_even with h2 | h4 | h6 | h8 | h10 | h12 | h14 | h16 | h18
    · exact close_small_delta he3_ge he11_ge he13_ge he19_ge he23_ge he73_ge he1_pos he2_pos
        hq1_79 hq2_83 hq2_lo hq1P hq2P hq1Odd hn_odd hP_pos hS_pos hn_eq hSN_P hsig_P hcop_P_q
        hn_lt hab h2 (Or.inl rfl) hD
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h3_dvd
        (lt_trans (by decide : 1 < 13) hn_gt13) (lt_trans (by decide : 3 < 13) hn_gt13) h4
    · exact close_small_delta he3_ge he11_ge he13_ge he19_ge he23_ge he73_ge he1_pos he2_pos
        hq1_79 hq2_83 hq2_lo hq1P hq2P hq1Odd hn_odd hP_pos hS_pos hn_eq hSN_P hsig_P hcop_P_q
        hn_lt hab h6 (Or.inr (Or.inl rfl)) hD
    · exact close_small_delta he3_ge he11_ge he13_ge he19_ge he23_ge he73_ge he1_pos he2_pos
        hq1_79 hq2_83 hq2_lo hq1P hq2P hq1Odd hn_odd hP_pos hS_pos hn_eq hSN_P hsig_P hcop_P_q
        hn_lt hab h8 (Or.inr (Or.inr (Or.inl rfl))) hD
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h9_dvd
        (lt_trans (by decide : 1 < 13) hn_gt13) (lt_trans (by decide : 9 < 13) hn_gt13) h10
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h11_dvd
        (lt_trans (by decide : 1 < 13) hn_gt13) (lt_trans (by decide : 11 < 13) hn_gt13) h12
    · exact pair_close_weird hn_pos hW hab (by decide) h1_dvd h13_dvd
        (lt_trans (by decide : 1 < 13) hn_gt13) hn_gt13 h14
    · exact pair_close_weird hn_pos hW hab (by decide) h3_dvd h13_dvd
        (lt_trans (by decide : 3 < 13) hn_gt13) hn_gt13 h16
    · exact close_small_delta he3_ge he11_ge he13_ge he19_ge he23_ge he73_ge he1_pos he2_pos
        hq1_79 hq2_83 hq2_lo hq1P hq2P hq1Odd hn_odd hP_pos hS_pos hn_eq hSN_P hsig_P hcop_P_q
        hn_lt hab h18 (Or.inr (Or.inr (Or.inr rfl))) hD

end Erdos470S75H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  Erdos470S75H1.h1_proof
