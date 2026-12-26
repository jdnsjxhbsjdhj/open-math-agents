import OMAReductions.R_oeis_a234530_R1_H2_R1
import Mathlib

-- Step oeis-a234530.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a234530.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ N : ℕ, N ≤ 300 → ∃ p : ℕ, N < p ∧ p.Prime ∧     ∀ r : ℕ, r.Prime → Odd r → r * r ≤ OMA.S_oeis_a234530.q p + 1 →       ¬ r ∣ OMA.S_oeis_a234530.q p + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/208838 (via LTS Wiki)
-- Credit: @thread3d
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357993
-- Reuse the Pocklington verifier, with new certificates for the large primes here.
namespace PartitionPrimes331

open Finset

private def pm (k b e m : ℕ) : ℕ :=
  match k with
  | 0 => 1 % m
  | d+1 =>
    let r := pm d b (e/128) m
    (r^128 % m * (b^(e%128) % m)) % m

private theorem pm_eq (k : ℕ) (b e m : ℕ) (he : e < 128^k) :
    pm k b e m = b^e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pm]
  | succ k ih =>
    have hdiv : e / 128 < 128^k := by rw [pow_succ] at he; omega
    rw [pm,ih _ hdiv,← Nat.pow_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_mul,← pow_add]
    rw [show e / 128 * 128 + e % 128 = e by omega]

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 128 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (128 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

private theorem apEmpty : AllPrime [] := by simp [AllPrime]
private theorem apCons {q e : ℕ} {fs : List (ℕ × ℕ)} (hq : q.Prime) (ht : AllPrime fs) :
    AllPrime ((q,e)::fs) := ⟨hq,ht⟩

private theorem pc0 : Nat.Prime 163 := by decide +kernel
private theorem pc1 : Nat.Prime 919 := by decide +kernel

private theorem pc2 : Nat.Prime 541665953 :=
  pock_of _ 3616 2 5 [(919, 1), (163, 1)]
    (apCons pc1 (apCons pc0 apEmpty)) (by decide +kernel)

private theorem pc3 : Nat.Prime 3249995719 :=
  pock_of _ 6 2 5 [(541665953, 1)]
    (apCons pc2 apEmpty) (by decide +kernel)

private theorem pc4 : Nat.Prime 519999315041 :=
  pock_of _ 160 2 6 [(3249995719, 1)]
    (apCons pc3 apEmpty) (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190615 (via LTS Wiki)
-- Credit: @irreg, proof of A239214.R1.H1, for the strict-partition coefficient formula.
-- The original acknowledges the Kronecker substitution in
-- proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean.
namespace Distinct
open PowerSeries PowerSeries.WithPiTopology

/-! ## Coefficients of convergent products stabilise -/

lemma dvd_prod_sub_one (f : ℕ → ℤ⟦X⟧) (M : ℕ) :
    ∀ s : Finset ℕ, (∀ i ∈ s, X ^ M ∣ f i - 1) → X ^ M ∣ (∏ i ∈ s, f i) - 1 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : f a * ∏ i ∈ s, f i - 1 = f a * (∏ i ∈ s, f i - 1) + (f a - 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

lemma coeff_tprod (f : ℕ → ℤ⟦X⟧) (hf : Multipliable f) (N : ℕ)
    (h : ∀ i, N ≤ i → X ^ (N + 1) ∣ f i - 1) (d : ℕ) (hd : d ≤ N) :
    coeff d (∏' i, f i) = coeff d (∏ i ∈ Finset.range N, f i) := by
  classical
  have ht : Filter.Tendsto (fun s : Finset ℕ => coeff d (∏ i ∈ s, f i)) Filter.atTop
      (nhds (coeff d (∏' i, f i))) :=
    ((continuous_coeff (R := ℤ) d).tendsto _).comp hf.hasProd
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      coeff d (∏ i ∈ Finset.range N, f i) = coeff d (∏ i ∈ s, f i) := by
    filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with s hs
    rw [← Finset.prod_sdiff hs]
    obtain ⟨g, hg⟩ := dvd_prod_sub_one f (N + 1) (s \ Finset.range N)
      (fun i hi => h i (by simp only [Finset.mem_sdiff, Finset.mem_range] at hi; omega))
    have e : ∏ i ∈ s \ Finset.range N, f i = 1 + X ^ (N + 1) * g := by
      rw [← hg]; ring
    rw [e, add_mul, one_mul, map_add, mul_assoc, coeff_X_pow_mul', if_neg (by omega), add_zero]
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr' hev) ht).symm
lemma gf_q : PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ℤ)) =
    ∏' i, (1 + X ^ (i + 1) : ℤ⟦X⟧) := by
  simp_rw [← Nat.Partition.countRestricted_two]
  rw [Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod ℤ (by norm_num : 0 < 2)]
  congr 1
  ext1 i
  simp [Finset.sum_range_succ]

lemma mult_q : Multipliable (fun i => (1 + X ^ (i + 1) : ℤ⟦X⟧)) := by
  have := Nat.Partition.multipliable_powerSeriesMk_card_countRestricted ℤ 2
  simpa [Finset.sum_range_succ] using this

/-! ## Truncation and substitution -/

lemma X_pow_dvd_term (N i : ℕ) (hi : N ≤ i) : (X : ℤ⟦X⟧) ^ (N + 1) ∣ X ^ (i + 1) :=
  pow_dvd_pow _ (by omega)

/-- Coefficients up to `N` of `F` and of the polynomial `P` agree: then the truncated `F`
evaluated at `b` is congruent to `P(b)` modulo `b ^ (N + 1)`. -/
lemma kron (F : ℤ⟦X⟧) (P : Polynomial ℤ) (N : ℕ) (h : ∀ d ≤ N, coeff d F = P.coeff d) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), coeff i F * b ^ i) - P.eval b := by
  have hc : ∀ d < N + 1, (P - trunc (N + 1) F).coeff d = 0 := by
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, h d (by omega), sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hc)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at hdvd
  have he : (trunc (N + 1) F).eval b = ∑ i ∈ Finset.range (N + 1), coeff i F * b ^ i := by
    rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]
  rw [he] at hdvd
  have := dvd_neg.mpr hdvd
  simpa using this

lemma kron_q (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), ((Nat.Partition.distincts i).card : ℤ) * b ^ i) -
      ∏ i ∈ Finset.range N, (1 + b ^ (i + 1)) := by
  have h := kron (PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ℤ)))
    (∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1))) N ?_ b
  · simpa [Polynomial.eval_prod] using h
  · intro d hd
    rw [gf_q, coeff_tprod _ mult_q N (fun i hi => by simpa using X_pow_dvd_term N i hi) d hd]
    have : (∏ i ∈ Finset.range N, (1 + X ^ (i + 1) : ℤ⟦X⟧)) =
        ((∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1)) : Polynomial ℤ) : ℤ⟦X⟧) := by
      rw [show ((∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1)) : Polynomial ℤ) : ℤ⟦X⟧) =
        Polynomial.coeToPowerSeries.ringHom (∏ i ∈ Finset.range N, (1 + Polynomial.X ^ (i + 1)))
        from rfl, map_prod]
      simp
    rw [this, Polynomial.coeff_coe]
/-! ## Digits -/

lemma card_le (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  have h := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := n))
  rw [composition_card] at h
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma card_distincts_le (n : ℕ) : (Nat.Partition.distincts n).card ≤ 2 ^ n :=
  (Finset.card_le_univ _).trans (card_le n)

lemma digits (b : ℕ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℕ), (∀ i < L, d i < b) →
    ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hd0 := hd 0 (by omega)
    rw [hsum]
    refine ⟨?_, ?_⟩
    · have : S + 1 ≤ b ^ L := h1
      calc d 0 + b * S < b + b * S := by omega
        _ = b * (S + 1) := by ring
        _ ≤ b * b ^ L := Nat.mul_le_mul_left _ this
        _ = b ^ (L + 1) := by ring
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd0, zero_add]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact h2 m (by omega)

/-! ## The tables -/

/-- Product of `(1 + b ^ (i + 1))` for `i < k`, reduced modulo `M`. -/
def qprod (b M : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | k + 1 => qprod b M k * (1 + b ^ (k + 1)) % M
lemma qprod_modEq (b M : ℕ) : ∀ k, (qprod b M k : ℤ) ≡ ∏ i ∈ Finset.range k, (1 + (b : ℤ) ^ (i + 1)) [ZMOD M]
  | 0 => by simp [qprod, Int.ModEq, Int.emod_emod_of_dvd]
  | k + 1 => by
    rw [Finset.prod_range_succ, qprod]
    push_cast
    exact (Int.mod_modEq _ _).trans ((qprod_modEq b M k).mul_right _)
/-! ## The tables, for a general degree `N` and base `b = 2 ^ (N + 1)` -/

lemma small_lt (N b i : ℕ) (hb : b = 2 ^ (N + 1)) (hi : i < N + 1) (v : ℕ)
    (hv : v ≤ 2 ^ i) : v < b := by
  subst hb
  calc v ≤ 2 ^ i := hv
    _ < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem qval (N b m : ℕ) (hb : b = 2 ^ (N + 1)) (hm : m ≤ N) :
    (Nat.Partition.distincts m).card = qprod b (b ^ (N + 1)) N / b ^ m % b := by
  have bpos : 0 < b := by rw [hb]; positivity
  obtain ⟨h1, h2⟩ := digits b bpos (N + 1) (fun i => (Nat.Partition.distincts i).card)
    (fun i hi => small_lt N b i hb hi _ (card_distincts_le i))
  set S := ∑ i ∈ Finset.range (N + 1), (Nat.Partition.distincts i).card * b ^ i
  have hk := kron_q N (b : ℤ)
  have hq := qprod_modEq b (b ^ (N + 1)) N
  have e1 : (S : ℤ) ≡ qprod b (b ^ (N + 1)) N [ZMOD (b ^ (N + 1) : ℕ)] := by
    have : (S : ℤ) ≡ ∏ i ∈ Finset.range N, (1 + (b : ℤ) ^ (i + 1)) [ZMOD (b ^ (N + 1) : ℕ)] := by
      apply Int.modEq_of_dvd
      have h3 := dvd_neg.mpr hk
      rw [neg_sub] at h3
      push_cast [S]
      exact h3
    exact this.trans hq.symm
  have hlt : qprod b (b ^ (N + 1)) N < b ^ (N + 1) := by
    cases N with
    | zero => simp only [qprod]; exact Nat.mod_lt _ (pow_pos bpos _)
    | succ N => simp only [qprod]; exact Nat.mod_lt _ (pow_pos bpos _)
  have e2 : S = qprod b (b ^ (N + 1)) N := (Int.natCast_modEq_iff.mp e1).eq_of_lt_of_lt h1 hlt
  rw [← e2, h2 m (by omega)]

end Distinct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem partition_count : OMA.S_oeis_a234530.q 331 = 519999315040 := by
  unfold OMA.S_oeis_a234530.q
  rw [Distinct.qval 331 (2^(331+1)) 331 rfl le_rfl]
  decide +kernel

set_option maxRecDepth 6000 in
theorem bound (N : ℕ) (h : N ≤ 300) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧
      ∀ r : ℕ, r.Prime → Odd r → r*r ≤ OMA.S_oeis_a234530.q p + 1 →
        ¬ r ∣ OMA.S_oeis_a234530.q p + 1 := by
  refine ⟨331, by omega, by decide +kernel, ?_⟩
  rw [partition_count]
  intro r hr _ hle hd
  have heq := (Nat.prime_dvd_prime_iff_eq hr pc4).mp hd
  subst r
  norm_num at hle

end PartitionPrimes331

theorem OMA.solution : OMA.R_oeis_a234530_R1_H2_R1.H1 := by
  exact PartitionPrimes331.bound
