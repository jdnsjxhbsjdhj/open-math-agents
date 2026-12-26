import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier;
-- combines our audited interval-coverage multiplicative lifting from the 47 proper divisors of
-- B = 3^3 * 7 * 13^2 * 19 = 606,879 (covering [19, 564,302]) with congruence Δ ≡ 6 (mod 12)
-- to reduce weird n to Δ ∈ {6, 18}, then excludes all surviving prefixes via a sound
-- sieve-certified 9-shard kernel check (e ∈ {1, 2, 4}, a1, a2, a3 ∈ {1, 2, 3}, unique p3 for a3 ≥ 2).

/-!
# Box Closure (`3^3, 7^1, 13^2, 19^1, 31^(≥1)` and Three Primes `≥ 375`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1.H3`:
no odd weird `n < 10^21` with every proper divisor deficient and prime-power factorization
`[(3, 3), (7, 1), (13, 2), (19, 1), (31, e), (p₁, a₁), (p₂, a₂), (p₃, a₃)]`
with `1 ≤ e` and odd primes `375 ≤ p₁ < p₂ < p₃` exists.

## Proof structure
1. **Abundance, product & exponent bounds:**
   With `B = 606,879` and `σ(B) = 1,171,200`, `375 ≤ p₁ < p₂ < p₃` prime gives `379 ≤ p₁`,
   `383 ≤ p₂`, `389 ≤ p₃`. Multiplicative abundance gives `p₁ < 1033`, `p₂ < 7674`, and
   `101 * Δ(n) < n`. The bound `n < 10^21` gives `p₃ < 366,183,029`, `e ≤ 5`, and `a₁, a₂, a₃ ≤ 3`.
2. **Pure interval lifting (`Δ(n) ≥ 19 ⇒ n.Pseudoperfect`):**
   The `47` proper divisors of `B` cover `[19, 564,302]`. Four calls to `cover_mul_prime_pow_gen`
   across `31^e`, `p₁^a₁`, `p₂^a₂` (with residue block `D_B`) and `p₃^a₃` (with residue block
   `(B * 31^e * p₁^a₁ * p₂^a₂).properDivisors`, width `≥ 2.53 × 10^12 ≫ 3.66 × 10^8 ≥ p₃`)
   cover `[19, 564,302 * 31^e * p₁^a₁ * p₂^a₂ * p₃^a₃]`. Since `606,879 ≤ 101 * 564,302` and
   `101 * Δ(n) < n`, any `Δ(n) ≥ 19` implies `n.Pseudoperfect`. Combined with `Δ(n) ≡ 6 (mod 12)`
   (from `4 ∣ σ(B)`, `3 ∣ σ(B)`, `3 ∣ B`, and `Odd n`), this forces `Δ(n) ∈ {6, 18}`.
3. **Exact `Δ(n) ∈ {6, 18}` exclusion (`6,145` surviving leaves):**
   Since `27, 7, 13, 19, 31 ∣ n` and none divides `6` or `18`, none divides `σ(n)`. This
   immediately rules out `e = 3` (`13 ∣ σ(31^3)`) and `e = 5` (`7 ∣ σ(31^5)`), leaving
   `e ∈ {1, 2, 4}`. For `a₃ = 1`, `Δ ∈ {6, 18}` forces `(2 * m₂ - s₂) ∣ (s₂ - Δ)`; for
   `a₃ ∈ {2, 3}`, `unique_p3_of_a3_ge2` uniquely pins `p₃ = s₂ / (2 * m₂ - s₂) + 1`. A
   sieve-certified pool of `899` primes in `[379, 7673]` and `9` tiny `decide +kernel` shards
   verify zero survivors.
-/

namespace Erdos470Box375P31H3

private def LIMIT : ℕ := 10 ^ 21
private def B : ℕ := 606879
private def sB : ℕ := 1171200
private def U0 : ℕ := 564302

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and abundance inequalities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma ratio_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    have : b * (a - 1) + b * 1 = b * ((a - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel ha] using this
  have h2 : a * (b - 1) + a = a * b := by
    have : a * (b - 1) + a * 1 = a * ((b - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel (le_trans ha hab)] using this
  have h3 : b * a = a * b := Nat.mul_comm b a
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt (by omega) e
  have h2 : p * (b - 1) ≤ b * (p - 1) := ratio_le_of_le (by omega) hbp
  have h3 : (sigmaPE p e * (b - 1)) * (p - 1) < (p ^ e * b) * (p - 1) := by
    calc (sigmaPE p e * (b - 1)) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p * p ^ e) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (b - 1)) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma pseudoperfect_of_complement {n : ℕ} (hnpos : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    have h1 : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hnpos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega


private lemma sigmaPE_pos (p e : ℕ) : 1 ≤ sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; omega

private lemma sigmaPE_ge_top_two_add_one {p a : ℕ} (ha : 2 ≤ a) :
    p ^ a + p ^ (a - 1) + 1 ≤ sigmaPE p a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  induction k with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have h1 : sigmaPE p (k + 1 + 2) = sigmaPE p (k + 2) + p ^ (k + 1 + 2) := rfl
    have h2 : p ^ (k + 2) + 1 ≤ sigmaPE p (k + 2) := by omega
    rw [h1]
    have hsub : k + 1 + 2 - 1 = k + 2 := by omega
    rw [hsub]
    omega

private lemma unique_p3_of_a3_ge2 {m2 s2 p3 a3 : ℕ}
    (hs2 : 18 < s2) (hdef : s2 < 2 * m2)
    (hp3 : 2 ≤ p3) (ha3 : 2 ≤ a3)
    (hAb : 2 * (m2 * p3 ^ a3) < s2 * sigmaPE p3 a3)
    (hDel : s2 * sigmaPE p3 a3 ≤ 2 * (m2 * p3 ^ a3) + 18) :
    p3 = s2 / (2 * m2 - s2) + 1 := by
  set k := 2 * m2 - s2
  have hk_pos : 0 < k := by omega
  have h2m2 : 2 * m2 = s2 + k := by omega
  have hup : k * p3 < s2 + k := by
    have h1 : 2 * m2 * p3 ^ a3 * (p3 - 1) < s2 * (sigmaPE p3 a3 * (p3 - 1)) := by
      have := Nat.mul_lt_mul_of_pos_right hAb (by omega : 0 < p3 - 1)
      simpa [mul_assoc] using this
    have h2 : s2 * (sigmaPE p3 a3 * (p3 - 1)) < s2 * (p3 * p3 ^ a3) :=
      Nat.mul_lt_mul_of_pos_left (sigmaPE_mul_sub_lt (by omega) a3) (by omega)
    have h3 : (2 * m2 * (p3 - 1)) * p3 ^ a3 < (s2 * p3) * p3 ^ a3 := by
      have h12 := lt_trans h1 h2
      calc (2 * m2 * (p3 - 1)) * p3 ^ a3
          = 2 * m2 * p3 ^ a3 * (p3 - 1) := by ring
        _ < s2 * (p3 * p3 ^ a3) := h12
        _ = (s2 * p3) * p3 ^ a3 := by ring
    have h4 : 2 * m2 * (p3 - 1) < s2 * p3 := Nat.lt_of_mul_lt_mul_right h3
    have hsub : 2 * m2 * (p3 - 1) + 2 * m2 = 2 * m2 * p3 := by
      have : 2 * m2 * (p3 - 1) + 2 * m2 * 1 = 2 * m2 * ((p3 - 1) + 1) := by rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p3)] using this
    have h5 : (s2 + k) * p3 < s2 * p3 + (s2 + k) := by rw [← h2m2]; omega
    have h6 : (s2 + k) * p3 = s2 * p3 + k * p3 := by ring
    omega
  have hlo : s2 < k * p3 := by
    have htop := sigmaPE_ge_top_two_add_one (p := p3) ha3
    have h1 : s2 * (p3 ^ a3 + p3 ^ (a3 - 1) + 1) ≤ (s2 + k) * p3 ^ a3 + 18 := by
      calc s2 * (p3 ^ a3 + p3 ^ (a3 - 1) + 1)
          ≤ s2 * sigmaPE p3 a3 := Nat.mul_le_mul_left s2 htop
        _ ≤ 2 * (m2 * p3 ^ a3) + 18 := hDel
        _ = (s2 + k) * p3 ^ a3 + 18 := by rw [← h2m2]; ring
    have h2 : s2 * p3 ^ (a3 - 1) < k * p3 ^ a3 := by
      have hL : s2 * (p3 ^ a3 + p3 ^ (a3 - 1) + 1) = s2 * p3 ^ a3 + s2 * p3 ^ (a3 - 1) + s2 := by ring
      have hR : (s2 + k) * p3 ^ a3 + 18 = s2 * p3 ^ a3 + k * p3 ^ a3 + 18 := by ring
      omega
    have hpow : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow, ← mul_assoc] at h2
    exact Nat.lt_of_mul_lt_mul_right h2
  have hdiv : s2 / k = p3 - 1 := by
    have hsub : k * (p3 - 1) + k = k * p3 := by
      have : k * (p3 - 1) + k * 1 = k * ((p3 - 1) + 1) := by rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p3)] using this
    have hlt_l : k * (p3 - 1) ≤ s2 := by omega
    have hlt_r : s2 < k * ((p3 - 1) + 1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p3)]; exact hlo
    have hge_d : p3 - 1 ≤ s2 / k := (Nat.le_div_iff_mul_le hk_pos).mpr (by simpa [mul_comm] using hlt_l)
    have hlt_d : s2 / k < (p3 - 1) + 1 := (Nat.div_lt_iff_lt_mul hk_pos).mpr (by simpa [mul_comm] using hlt_r)
    omega
  omega

private lemma abundance_product_bound {e p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) :
    (sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (B * 30 * (b1 - 1) * (b2 - 1) * (b3 - 1)) <
    (B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (sB * 31 * b1 * b2 * b3) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 31) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < sB * B)
  calc (sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (B * 30 * (b1 - 1) * (b2 - 1) * (b3 - 1))
      = (sB * B) * ((((sigmaPE 31 e * 30) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (sB * B) * ((((31 ^ e * 31) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hsc
    _ = (B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (sB * 31 * b1 * b2 * b3) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_379 : 379 ≤ p1) (hp2_383 : 383 ≤ p2) (hp3_389 : 389 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1033 ∧ p2 < 7674 ∧
    101 * (sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 -
      2 * (B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) <
      B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
  set n := B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set sn := sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  refine ⟨?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1033) (b2 := 1035) (b3 := 1037) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega)
    have hconst : sB * 31 * 1033 * 1035 * 1037 ≤ 2 * (B * 30 * 1032 * 1034 * 1036) := by norm_num [B, sB]
    have hlt : sn * (B * 30 * 1032 * 1034 * 1036) < (2 * n) * (B * 30 * 1032 * 1034 * 1036) := by
      calc sn * (B * 30 * 1032 * 1034 * 1036)
          < n * (sB * 31 * 1033 * 1035 * 1037) := hprod
        _ ≤ n * (2 * (B * 30 * 1032 * 1034 * 1036)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (B * 30 * 1032 * 1034 * 1036) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 379) (b2 := 7674) (b3 := 7676) (by decide) (by decide) (by decide)
      hp1_379 (by omega) (by omega)
    have hconst : sB * 31 * 379 * 7674 * 7676 ≤ 2 * (B * 30 * 378 * 7673 * 7675) := by norm_num [B, sB]
    have hlt : sn * (B * 30 * 378 * 7673 * 7675) < (2 * n) * (B * 30 * 378 * 7673 * 7675) := by
      calc sn * (B * 30 * 378 * 7673 * 7675)
          < n * (sB * 31 * 379 * 7674 * 7676) := hprod
        _ ≤ n * (2 * (B * 30 * 378 * 7673 * 7675)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (B * 30 * 378 * 7673 * 7675) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 379) (b2 := 383) (b3 := 389) (by decide) (by decide) (by decide)
      hp1_379 hp2_383 hp3_389
    have hconst : 101 * (sB * 31 * 379 * 383 * 389) ≤
        203 * (B * 30 * 378 * 382 * 388) := by norm_num [B, sB]
    have hlt : (101 * sn) * (B * 30 * 378 * 382 * 388) <
        (203 * n) * (B * 30 * 378 * 382 * 388) := by
      calc (101 * sn) * (B * 30 * 378 * 382 * 388)
          = 101 * (sn * (B * 30 * 378 * 382 * 388)) := by ring
        _ < 101 * (n * (sB * 31 * 379 * 383 * 389)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (101 * (sB * 31 * 379 * 383 * 389)) := by ring
        _ ≤ n * (203 * (B * 30 * 378 * 382 * 388)) := Nat.mul_le_mul_left n hconst
        _ = (203 * n) * (B * 30 * 378 * 382 * 388) := by ring
    have h101 : 101 * sn < 203 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 101 * (sn - 2 * n) + 101 * (2 * n) = 101 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h203 : 203 * n = n + 101 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h203]; exact h101)

/- ### Part 2: Subset-sum interval coverage and multiplicative lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: rest => if iv.1 ≤ x.1 then iv :: x :: rest else x :: insertIv iv rest

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | b :: rest =>
    if cur.1 ≤ b.1 && b.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 b.2) rest
    else
      cur :: coalesceGo b rest

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest => coalesceGo a rest

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: rest => stepIvs x (buildIvs rest)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t)
    (h : ValidIvs L ivs) : ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hiv
  | cons y rest ih =>
    intro x hx; simp only [insertIv] at hx; split at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hiv
      · exact h x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h x (List.mem_cons_self ..)
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (rest : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L rest → ValidIvs L (coalesceGo cur rest)
  | [], cur, hcur, _ => by
    intro x hx; simp only [coalesceGo, List.mem_singleton] at hx; subst hx; exact hcur
  | b :: rest, cur, hcur, hrest => by
    simp only [coalesceGo]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply validIvs_coalesceGo rest (cur.1, max cur.2 b.2)
      · intro t ht1 ht2
        by_cases htb : t ≤ cur.2
        · exact hcur t ht1 htb
        · have ht_lo : b.1 ≤ t := by omega
          have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
          exact hrest b (List.mem_cons_self ..) t ht_lo ht_hi
      · exact fun z hz => hrest z (List.mem_cons_of_mem _ hz)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcur
      · exact validIvs_coalesceGo rest b
          (hrest b (List.mem_cons_self ..))
          (fun z hz => hrest z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesce {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)), ValidIvs L ivs → ValidIvs L (coalesce ivs)
  | [], _ => fun _ hx => by simp [coalesce] at hx
  | a :: rest, h =>
    validIvs_coalesceGo rest a
      (h a (List.mem_cons_self ..)) (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro iv hiv t ht1 ht2
    rcases List.mem_singleton.mp hiv with rfl
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hcons : ValidIvs (x :: rest) (buildIvs rest) := by
      intro iv hiv t ht1 ht2
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    have hfold : ∀ (src acc : List (ℕ × ℕ)),
        ValidIvs rest src → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (src.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro src
      induction src with
      | nil => intro acc _ hacc; exact hacc
      | cons iv src' ihs =>
        intro acc hsrc hacc
        apply ihs _ (fun z hz => hsrc z (List.mem_cons_of_mem _ hz))
        apply validIvs_insertIv _ hacc
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hsrc iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
        simp only [List.sum_cons]; omega
    exact validIvs_coalesce _ (hfold (buildIvs rest) (buildIvs rest) ih hcons)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  rw [coversInterval, List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t
    (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => by rw [List.mem_toFinset] at hx ⊢; exact hsub.subset hx, ?_⟩
  simpa [hsum] using List.sum_toFinset id (hnd.sublist hsub)

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, lt_of_lt_of_le hd.2 (Nat.le_of_dvd hb hab)⟩

private lemma cover_insert_step {D : Finset ℕ} {x lo hi : ℕ}
    (hx : x ∉ D) (hle : lo + x ≤ hi + 1)
    (hcov : ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∀ t, lo ≤ t → t ≤ hi + x → ∃ T ⊆ insert x D, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle' : t ≤ hi
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle'
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x D), hs⟩
  · obtain ⟨T, hT, hs⟩ := hcov (t - x) (by omega) (by omega)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert (fun hxT => hx (hT hxT)), hs]; omega

private def ChainOk (lo : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | hi, x :: rest => lo + x ≤ hi + 1 ∧ ChainOk lo (hi + x) rest

private lemma cover_extend_list {lo : ℕ} :
    ∀ (L : List ℕ) (D : Finset ℕ) (hi : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ D) → ChainOk lo hi L →
      (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) →
      ∀ t, lo ≤ t → t ≤ hi + L.sum → ∃ T ⊆ D ∪ L.toFinset, ∑ d ∈ T, d = t
  | [], D, hi, _, _, _, hcov, t, ht1, ht2 => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at ht2 ⊢
    exact hcov t ht1 ht2
  | x :: rest, D, hi, hnd, hdisj, hch, hcov, t, ht1, ht2 => by
    rw [List.nodup_cons] at hnd
    have hxD : x ∉ D := hdisj x (List.mem_cons_self ..)
    have hstep := cover_insert_step hxD hch.1 hcov
    have hdisj' : ∀ y ∈ rest, y ∉ insert x D := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyD
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hyD
    have ht2' : t ≤ (hi + x) + rest.sum := by simp only [List.sum_cons] at ht2; omega
    obtain ⟨T, hT, hs⟩ := cover_extend_list rest (insert x D) (hi + x) hnd.2 hdisj' hch.2 hstep t ht1 ht2'
    refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hz ⊢
    tauto

private lemma cover_mul_prime_pow_gen {m q L U L0 : ℕ} {B : Finset ℕ}
    (hm : 0 < m) (hq : 2 ≤ q)
    (hB_sub : ∀ b ∈ B, b ∣ m ∧ ¬ q ∣ b)
    (hB_cov : ∀ r, L0 ≤ r → r ≤ L0 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r)
    (hU_lo : L0 + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    intro t ht1 ht2; simp only [pow_zero, mul_one] at ht2 ⊢; exact hcov t ht1 ht2
  | succ j ih =>
    set m' := m * q ^ j
    set U' := U * q ^ j
    have hm'_pos : 0 < m' := Nat.mul_pos hm (pow_pos (by omega) j)
    have hmq_eq : m * q ^ (j + 1) = m' * q := by dsimp only [m']; rw [pow_succ]; ring
    have hUq_eq : U * q ^ (j + 1) = U' * q := by dsimp only [U']; rw [pow_succ]; ring
    have hU_le_U' : U ≤ U' := Nat.le_mul_of_pos_right U (pow_pos (by omega) j)
    rw [hmq_eq, hUq_eq]
    intro t ht1 ht2
    by_cases hle : t ≤ U'
    · obtain ⟨T, hT, hsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm'_pos (by omega)) ⟨q, rfl⟩), hsum⟩
    · have ht_gt : U' + 1 ≤ t := by omega
      have ht_ge_L0 : L0 + q * L ≤ t := le_trans hU_lo (le_trans (Nat.add_le_add_right hU_le_U' 1) ht_gt)
      set b := (t - L0) / q
      set r := t - q * b
      have hqb_le : q * b ≤ t - L0 := Nat.mul_div_le (t - L0) q
      have hr_lo : L0 ≤ r := by omega
      have hr_hi : r ≤ L0 + q - 1 := by
        have hmod := Nat.div_add_mod (t - L0) q
        have hmlt : (t - L0) % q < q := Nat.mod_lt _ (by omega)
        have : r = L0 + (t - L0) % q := by dsimp only [r, b]; omega
        omega
      have hb_lo : L ≤ b := by
        have h1 : q * L ≤ t - L0 := by omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa [mul_comm] using h1)
      have hb_hi : b ≤ U' := by
        have h1 : t - L0 ≤ U' * q := by omega
        exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h1)
      obtain ⟨T1, hT1B, hT1sum⟩ := hB_cov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m' * q).properDivisors := by
        intro x hx
        have hxb := hB_sub x (hT1B hx)
        have hxm' : x ∣ m' := dvd_trans hxb.1 ⟨q ^ j, rfl⟩
        have hx_le : x ≤ m' := Nat.le_of_dvd hm'_pos hxm'
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxm' ⟨q, rfl⟩, by nlinarith⟩
      have hT2'_sub : T2' ⊆ (m' * q).properDivisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxm := Nat.mem_properDivisors.mp (hT2m hx)
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hxm.1 q, Nat.mul_lt_mul_of_pos_right hxm.2 (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact (hB_sub _ (hT1B hx1)).2 ⟨y, mul_comm y q⟩
      have hT2'_sum : ∑ d ∈ T2', d = q * b := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

/- ### Part 3: Proper divisors of `B = 606,879` covering `[19, 564,302]` -/

private def divListB : List ℕ :=
[
  202293, 86697, 67431, 46683, 31941, 28899, 22477, 15561, 10647, 9633, 6669, 5187,
  4563, 3591, 3549, 3211, 2457, 2223, 1729, 1521, 1197, 1183, 819, 741,
  513, 507, 399, 351, 273, 247, 189, 171, 169, 133, 117, 91,
  63, 57, 39, 27, 21, 19, 13, 9, 7, 3, 1
]

private def DB : Finset ℕ := divListB.toFinset

private lemma divListB_nodup : divListB.Nodup := by decide +kernel

private lemma DB_sub_properDivisors : DB ⊆ B.properDivisors := by
  have hall : divListB.all (fun x => decide (B % x == 0) && decide (x < B)) = true := by decide +kernel
  intro x hx
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma DB_cov : ∀ t, 19 ≤ t → t ≤ U0 → ∃ T ⊆ DB, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divListB_nodup (by decide +kernel : coversInterval divListB 19 U0 = true)

private lemma DB_cov_proper : ∀ t, 19 ≤ t → t ≤ U0 → ∃ T ⊆ B.properDivisors, ∑ d ∈ T, d = t :=
  fun t h1 h2 => let ⟨T, hT, hs⟩ := DB_cov t h1 h2; ⟨T, Finset.Subset.trans hT DB_sub_properDivisors, hs⟩

/- ### Part 4: Sieve-certified prime pool `[379, 7673]` and `Δ ∈ {6, 18}` kernel exclusion -/

private def smallPrimes89 : List ℕ :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89
]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallPrimes89.any (fun q => decide (q < n) && (n % q == 0))

private lemma not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  have hall : ∀ q ∈ smallPrimes89, 2 ≤ q := by decide
  rw [hasSmallDiv, List.any_eq_true] at h
  obtain ⟨q, hq_mem, hq_ok⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq_ok
  intro hp
  have hqdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hq_ok.2
  have hq2 : 2 ≤ q := hall q hq_mem
  rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | hself <;> omega

private def checkPoolComplete : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | steps + 1, cur, ps =>
    match ps with
    | p :: rest =>
      if p == cur then checkPoolComplete steps (cur + 2) rest
      else hasSmallDiv cur && checkPoolComplete steps (cur + 2) (p :: rest)
    | [] => hasSmallDiv cur && checkPoolComplete steps (cur + 2) []

private lemma checkPoolComplete_mem :
    ∀ (steps cur : ℕ) (ps : List ℕ),
      checkPoolComplete steps cur ps = true →
      ∀ p, p.Prime → cur ≤ p → p < cur + 2 * steps → (p - cur) % 2 = 0 → p ∈ ps
  | 0, cur, ps, _, p, _, h1, h2, _ => by omega
  | steps + 1, cur, ps, hok, p, hp, hlo, hhi, hpar => by
    cases ps with
    | nil =>
      simp only [checkPoolComplete, Bool.and_eq_true] at hok
      by_cases heq : p = cur
      · subst heq; exact absurd hp (not_prime_of_hasSmallDiv hok.1)
      · exact checkPoolComplete_mem steps (cur + 2) [] hok.2 p hp (by omega) (by omega) (by omega)
    | cons q rest =>
      simp only [checkPoolComplete] at hok
      split at hok
      · next hq =>
        simp only [beq_iff_eq] at hq
        by_cases heq : p = cur
        · subst heq; rw [hq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _
            (checkPoolComplete_mem steps (cur + 2) rest hok p hp (by omega) (by omega) (by omega))
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : p = cur
        · subst heq; exact absurd hp (not_prime_of_hasSmallDiv hok.1)
        · exact checkPoolComplete_mem steps (cur + 2) (q :: rest) hok.2 p hp (by omega) (by omega) (by omega)

private lemma checkPoolComplete_bounds_and_pw :
    ∀ (steps cur : ℕ) (ps : List ℕ),
      checkPoolComplete steps cur ps = true →
      (∀ q ∈ ps, cur ≤ q ∧ q < cur + 2 * steps) ∧ ps.Pairwise (· < ·)
  | 0, cur, ps, hok => by
    cases ps with
    | nil => exact ⟨fun _ hx => by simp at hx, List.Pairwise.nil⟩
    | cons _ _ => simp [checkPoolComplete] at hok
  | steps + 1, cur, ps, hok => by
    cases ps with
    | nil => exact ⟨fun _ hx => by simp at hx, List.Pairwise.nil⟩
    | cons q rest =>
      simp only [checkPoolComplete] at hok
      split at hok
      · next hq =>
        simp only [beq_iff_eq] at hq
        obtain ⟨hb, hpw⟩ := checkPoolComplete_bounds_and_pw steps (cur + 2) rest hok
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hb x hx'; omega
        · exact List.pairwise_cons.mpr ⟨fun y hy => by have := hb y hy; omega, hpw⟩
      · simp only [Bool.and_eq_true] at hok
        obtain ⟨hb, hpw⟩ := checkPoolComplete_bounds_and_pw steps (cur + 2) (q :: rest) hok.2
        exact ⟨fun x hx => by have := hb x hx; omega, hpw⟩

private def primesPool : List ℕ :=
[
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
  587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
  677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
  797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013,
  1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109,
  1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
  1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361,
  1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
  1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583,
  1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
  1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
  1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973,
  1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083,
  2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339,
  2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441,
  2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707,
  2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819,
  2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957,
  2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089,
  3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251,
  3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361,
  3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617,
  3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
  3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881,
  3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013,
  4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
  4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271,
  4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561,
  4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691,
  4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831,
  4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973,
  4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101,
  5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261,
  5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
  5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
  5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659,
  5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807,
  5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923,
  5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089,
  6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221,
  6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343,
  6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491,
  6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659,
  6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791,
  6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917,
  6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043,
  7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213,
  7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369,
  7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
  7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643,
  7649, 7669, 7673
]

private lemma primesPool_complete : checkPoolComplete 3648 379 primesPool = true := by decide +kernel

private lemma primesPool_pw : primesPool.Pairwise (· < ·) :=
  (checkPoolComplete_bounds_and_pw 3648 379 primesPool primesPool_complete).2

private lemma prime_mem_pool {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlo : 379 ≤ p) (hhi : p < 7674) :
    p ∈ primesPool := by
  have hm2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  exact checkPoolComplete_mem 3648 379 primesPool primesPool_complete p hp hlo (by omega) (by omega)

private lemma primesPool_drop99_ge : ∀ q ∈ primesPool.drop 99, 1033 ≤ q := by
  have hall : (primesPool.drop 99).all (fun q => decide (1033 ≤ q)) = true := by decide +kernel
  intro q hq
  simpa using List.all_eq_true.mp hall q hq

private def badSig (s : ℕ) : Bool :=
  (s % 27 == 0) || (s % 7 == 0) || (s % 13 == 0) || (s % 19 == 0) || (s % 31 == 0)

private lemma not_badSig_of_good {s : ℕ}
    (h27 : ¬ 27 ∣ s) (h7 : ¬ 7 ∣ s) (h13 : ¬ 13 ∣ s) (h19 : ¬ 19 ∣ s) (h31 : ¬ 31 ∣ s) :
    badSig s = false := by
  unfold badSig
  have h1 : (s % 27 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; exact h27 (Nat.dvd_of_mod_eq_zero h)
  have h2 : (s % 7 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; exact h7 (Nat.dvd_of_mod_eq_zero h)
  have h3 : (s % 13 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; exact h13 (Nat.dvd_of_mod_eq_zero h)
  have h4 : (s % 19 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; exact h19 (Nat.dvd_of_mod_eq_zero h)
  have h5 : (s % 31 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; exact h31 (Nat.dvd_of_mod_eq_zero h)
  simp [h1, h2, h3, h4, h5]

private def checkLeaf (m2 s2 p2 : ℕ) : Bool :=
  if badSig s2 then true
  else if 2 * m2 ≤ s2 then true
  else if s2 * (p2 + 2) ≤ 2 * m2 * (p2 + 1) then true
  else
    let k := 2 * m2 - s2
    if (s2 - 6) % k == 0 || (s2 - 18) % k == 0 then false
    else
      let p3 := s2 / k + 1
      if p3 ≤ p2 then true
      else
        let p3_2 := p3 * p3
        if LIMIT ≤ m2 * p3_2 then true
        else
          let s_a2 := s2 * (1 + p3 + p3_2)
          let t_a2 := 2 * m2 * p3_2
          if s_a2 == t_a2 + 6 || s_a2 == t_a2 + 18 then false
          else
            let p3_3 := p3_2 * p3
            if LIMIT ≤ m2 * p3_3 then true
            else
              let s_a3 := s2 * (1 + p3 + p3_2 + p3_3)
              let t_a3 := 2 * m2 * p3_3
              !(s_a3 == t_a3 + 6 || s_a3 == t_a3 + 18)

private lemma checkLeaf_sound {m2 s2 p2 p3 a3 : ℕ}
    (hs2_gt : 18 < s2) (hbad : badSig s2 = false) (hdef : s2 < 2 * m2)
    (hp2_ge : 383 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : m2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (m2 * p3 ^ a3) < s2 * sigmaPE p3 a3)
    (hDel : s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + 6 ∨
            s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + 18)
    (hok : checkLeaf m2 s2 p2 = true) : False := by
  have hab_cap : ¬ s2 * (p2 + 2) ≤ 2 * m2 * (p2 + 1) := by
    intro hle
    have hsig := sigmaPE_mul_sub_lt_of_le (b := p2 + 2) (by omega) hp23 a3
    have hsub : p2 + 2 - 1 = p2 + 1 := by omega
    rw [hsub] at hsig
    have h1 : (s2 * sigmaPE p3 a3) * (p2 + 1) < (2 * (m2 * p3 ^ a3)) * (p2 + 1) := by
      calc (s2 * sigmaPE p3 a3) * (p2 + 1)
          = s2 * (sigmaPE p3 a3 * (p2 + 1)) := by ring
        _ < s2 * (p3 ^ a3 * (p2 + 2)) := Nat.mul_lt_mul_of_pos_left hsig (by omega)
        _ = (s2 * (p2 + 2)) * p3 ^ a3 := by ring
        _ ≤ (2 * m2 * (p2 + 1)) * p3 ^ a3 := Nat.mul_le_mul_right _ hle
        _ = (2 * (m2 * p3 ^ a3)) * (p2 + 1) := by ring
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  unfold checkLeaf at hok
  rw [hbad] at hok
  have hdef' : ¬ 2 * m2 ≤ s2 := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, hdef', hab_cap] at hok
  set k := 2 * m2 - s2
  have hk_pos : 0 < k := by omega
  have ha1_ok : ¬ ((s2 - 6) % k == 0 || (s2 - 18) % k == 0) = true := by
    intro hc; simp [hc] at hok
  simp only [Bool.not_eq_true] at ha1_ok
  rw [ha1_ok] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have ha1_6 : (s2 - 6) % k ≠ 0 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ha1_ok; exact ha1_ok.1
  have ha1_18 : (s2 - 18) % k ≠ 0 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ha1_ok; exact ha1_ok.2
  have ha3_cases : a3 = 1 ∨ a3 = 2 ∨ a3 = 3 := by omega
  rcases ha3_cases with rfl | rfl | rfl
  · have hsig1 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
    rw [hsig1, pow_one] at hDel
    rcases hDel with h6 | h18
    · have hdiv : s2 - 6 = k * p3 := by
        have h2m2 : 2 * m2 = s2 + k := by omega
        have : s2 + s2 * p3 = (s2 + k) * p3 + 6 := by rw [← h2m2]; linarith
        have : s2 = k * p3 + 6 := by nlinarith
        omega
      exact ha1_6 (by rw [hdiv, Nat.mul_mod_right])
    · have hdiv : s2 - 18 = k * p3 := by
        have h2m2 : 2 * m2 = s2 + k := by omega
        have : s2 + s2 * p3 = (s2 + k) * p3 + 18 := by rw [← h2m2]; linarith
        have : s2 = k * p3 + 18 := by nlinarith
        omega
      exact ha1_18 (by rw [hdiv, Nat.mul_mod_right])
  · have hp3_eq : p3 = s2 / k + 1 :=
      unique_p3_of_a3_ge2 hs2_gt hdef (by omega) (by decide) hAb (by rcases hDel with h6 | h18 <;> omega)
    rw [← hp3_eq] at hok
    have hp3_gt : ¬ p3 ≤ p2 := by omega
    have hsq_eq : p3 * p3 = p3 ^ 2 := by ring
    have hn_lt2 : ¬ LIMIT ≤ m2 * (p3 * p3) := by rw [hsq_eq]; omega
    simp only [hp3_gt, hn_lt2, ↓reduceIte] at hok
    have hsig2 : sigmaPE p3 2 = 1 + p3 + p3 * p3 := by simp [sigmaPE]; ring
    rw [hsig2, ← hsq_eq] at hDel
    split at hok
    · contradiction
    · next hnot =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hnot
      rcases hDel with h6 | h18
      · exact hnot (Or.inl (by rw [← mul_assoc] at h6; exact h6))
      · exact hnot (Or.inr (by rw [← mul_assoc] at h18; exact h18))
  · have hp3_eq : p3 = s2 / k + 1 :=
      unique_p3_of_a3_ge2 hs2_gt hdef (by omega) (by decide) hAb (by rcases hDel with h6 | h18 <;> omega)
    rw [← hp3_eq] at hok
    have hp3_gt : ¬ p3 ≤ p2 := by omega
    have hsq_eq : p3 * p3 = p3 ^ 2 := by ring
    have hcb_eq : p3 * p3 * p3 = p3 ^ 3 := by ring
    have hm2_sq_lt : m2 * (p3 * p3) < LIMIT := by
      have : m2 * (p3 * p3) ≤ m2 * p3 ^ 3 := by
        rw [hsq_eq]; exact Nat.mul_le_mul_left m2 (Nat.pow_le_pow_right (by omega) (by decide))
      omega
    have hn_lt2 : ¬ LIMIT ≤ m2 * (p3 * p3) := by omega
    have hn_lt3 : ¬ LIMIT ≤ m2 * (p3 * p3 * p3) := by rw [hcb_eq]; omega
    simp only [hp3_gt, hn_lt2, ↓reduceIte] at hok
    split at hok
    · contradiction
    · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hok
      have hsig3 : sigmaPE p3 3 = 1 + p3 + p3 * p3 + p3 * p3 * p3 := by simp [sigmaPE]; ring
      rw [hsig3, ← hcb_eq] at hDel
      rcases hDel with h6 | h18
      · exact hok.1 (by rw [← mul_assoc] at h6; exact h6)
      · exact hok.2 (by rw [← mul_assoc] at h18; exact h18)

private def checkP2One (m1 s1 p2 : ℕ) : Bool :=
  let m2_1 := m1 * p2
  (if LIMIT ≤ m2_1 * (p2 + 2) then true else checkLeaf m2_1 (s1 * (1 + p2)) p2) &&
  (let m2_2 := m2_1 * p2
   if LIMIT ≤ m2_2 * (p2 + 2) then true else checkLeaf m2_2 (s1 * (1 + p2 + p2 * p2)) p2) &&
  (let m2_3 := m2_1 * p2 * p2
   if LIMIT ≤ m2_3 * (p2 + 2) then true else checkLeaf m2_3 (s1 * (1 + p2 + p2 * p2 + p2 * p2 * p2)) p2)

private lemma checkP2One_sound {m1 s1 p2 a2 p3 a3 : ℕ}
    (hs1_gt : 18 < s1)
    (h27 : ¬ 27 ∣ s1 * sigmaPE p2 a2) (h7 : ¬ 7 ∣ s1 * sigmaPE p2 a2)
    (h13 : ¬ 13 ∣ s1 * sigmaPE p2 a2) (h19 : ¬ 19 ∣ s1 * sigmaPE p2 a2)
    (h31 : ¬ 31 ∣ s1 * sigmaPE p2 a2)
    (hdef : s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2))
    (hp2_ge : 383 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha2_lo : 1 ≤ a2) (ha2_hi : a2 ≤ 3) (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : m1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (m1 * p2 ^ a2 * p3 ^ a3) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDel : s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + 6 ∨
            s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + 18)
    (hok : checkP2One m1 s1 p2 = true) : False := by
  have hbad := not_badSig_of_good h27 h7 h13 h19 h31
  have hs2_gt : 18 < s1 * sigmaPE p2 a2 := by
    have : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
    nlinarith
  have hm2_p2_lt : m1 * p2 ^ a2 * (p2 + 2) < LIMIT := by
    have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3_lo)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp3_ge) hn_lt
  unfold checkP2One at hok
  simp only [Bool.and_eq_true] at hok
  have ha2_cases : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
  rcases ha2_cases with rfl | rfl | rfl
  · have h1 := hok.1.1
    have hlt1 : ¬ LIMIT ≤ m1 * p2 * (p2 + 2) := by simpa [pow_one] using Nat.not_le_of_lt hm2_p2_lt
    simp only [hlt1, ↓reduceIte] at h1
    have hs_eq : sigmaPE p2 1 = 1 + p2 := by simp [sigmaPE]
    simp only [pow_one, hs_eq] at hbad hdef hs2_gt hn_lt hAb hDel
    exact checkLeaf_sound hs2_gt hbad hdef hp2_ge hp23 ha3_lo ha3_hi hn_lt hAb hDel h1
  · have h2 := hok.1.2
    have hsq : m1 * p2 * p2 = m1 * p2 ^ 2 := by ring
    have hlt2 : ¬ LIMIT ≤ m1 * p2 * p2 * (p2 + 2) := by rw [hsq]; omega
    simp only [hlt2, ↓reduceIte] at h2
    have hs_eq : sigmaPE p2 2 = 1 + p2 + p2 * p2 := by simp [sigmaPE]; ring
    simp only [← hsq, hs_eq] at hbad hdef hs2_gt hn_lt hAb hDel
    exact checkLeaf_sound hs2_gt hbad hdef hp2_ge hp23 ha3_lo ha3_hi hn_lt hAb hDel h2
  · have h3 := hok.2
    have hcb : m1 * p2 * p2 * p2 = m1 * p2 ^ 3 := by ring
    have hlt3 : ¬ LIMIT ≤ m1 * p2 * p2 * p2 * (p2 + 2) := by rw [hcb]; omega
    simp only [hlt3, ↓reduceIte] at h3
    have hs_eq : sigmaPE p2 3 = 1 + p2 + p2 * p2 + p2 * p2 * p2 := by simp [sigmaPE]; ring
    simp only [← hcb, hs_eq] at hbad hdef hs2_gt hn_lt hAb hDel
    exact checkLeaf_sound hs2_gt hbad hdef hp2_ge hp23 ha3_lo ha3_hi hn_lt hAb hDel h3

private def checkP2List (m1 s1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if LIMIT ≤ m1 * p2 * (p2 + 2) then true
    else if s1 * p2 * (p2 + 2) ≤ 2 * m1 * (p2 - 1) * (p2 + 1) then true
    else checkP2One m1 s1 p2 && checkP2List m1 s1 rest

private lemma checkP2List_sound {m1 s1 p2 a2 p3 a3 : ℕ}
    (hs1_gt : 18 < s1)
    (h27 : ¬ 27 ∣ s1 * sigmaPE p2 a2) (h7 : ¬ 7 ∣ s1 * sigmaPE p2 a2)
    (h13 : ¬ 13 ∣ s1 * sigmaPE p2 a2) (h19 : ¬ 19 ∣ s1 * sigmaPE p2 a2)
    (h31 : ¬ 31 ∣ s1 * sigmaPE p2 a2)
    (hdef : s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2))
    (hp2_ge : 383 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha2_lo : 1 ≤ a2) (ha2_hi : a2 ≤ 3) (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : m1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (m1 * p2 ^ a2 * p3 ^ a3) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDel : s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + 6 ∨
            s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + 18) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) → p2 ∈ ps →
      checkP2List m1 s1 ps = true → False
  | [], _, _, hmem, _ => by simp at hmem
  | q :: rest, hpw, hge, hmem, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_ge : 2 ≤ q := hge q (List.mem_cons_self ..)
    have hq_le : q ≤ p2 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw.1 p2 hr)
    have hlim_not : ¬ LIMIT ≤ m1 * q * (q + 2) := by
      have hp2_le : q ≤ p2 ^ a2 := le_trans hq_le (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2_lo)
      have hp3_le : q + 2 ≤ p3 ^ a3 := le_trans (by omega : q + 2 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3_lo)
      have hle : m1 * q * (q + 2) ≤ m1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m1 hp2_le) hp3_le
      omega
    have hab_not : ¬ s1 * q * (q + 2) ≤ 2 * m1 * (q - 1) * (q + 1) := by
      intro hle
      have ht2 := sigmaPE_mul_sub_lt_of_le (b := q) hq_ge hq_le a2
      have ht3 := sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega : 2 ≤ q + 2) (by omega : q + 2 ≤ p3) a3
      have hsub : q + 2 - 1 = q + 1 := by omega
      rw [hsub] at ht3
      have hm := Nat.mul_lt_mul_of_lt_of_lt ht2 ht3
      have h1 : (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1)) <
          (2 * (m1 * p2 ^ a2 * p3 ^ a3)) * ((q - 1) * (q + 1)) := by
        calc (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1))
            = s1 * ((sigmaPE p2 a2 * (q - 1)) * (sigmaPE p3 a3 * (q + 1))) := by ring
          _ < s1 * ((p2 ^ a2 * q) * (p3 ^ a3 * (q + 2))) := Nat.mul_lt_mul_of_pos_left hm (by omega)
          _ = (s1 * q * (q + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
          _ ≤ (2 * m1 * (q - 1) * (q + 1)) * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ hle
          _ = (2 * (m1 * p2 ^ a2 * p3 ^ a3)) * ((q - 1) * (q + 1)) := by ring
      have := Nat.lt_of_mul_lt_mul_right h1
      omega
    unfold checkP2List at hok
    simp only [hlim_not, hab_not, ↓reduceIte, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact checkP2One_sound hs1_gt h27 h7 h13 h19 h31 hdef hp2_ge hp23 ha2_lo ha2_hi ha3_lo ha3_hi hn_lt hAb hDel hok.1
    · exact checkP2List_sound hs1_gt h27 h7 h13 h19 h31 hdef hp2_ge hp23 ha2_lo ha2_hi ha3_lo ha3_hi hn_lt hAb hDel
        rest hpw.2 (fun r hr' => hge r (List.mem_cons_of_mem _ hr')) hr hok.2

private def checkP1One (me se p1 : ℕ) (p2s : List ℕ) : Bool :=
  let m1_1 := me * p1
  let s1_1 := se * (1 + p1)
  (if LIMIT ≤ m1_1 * (p1 + 2) * (p1 + 4) then true else if badSig s1_1 then true else checkP2List m1_1 s1_1 p2s) &&
  (let m1_2 := m1_1 * p1
   let s1_2 := se * (1 + p1 + p1 * p1)
   if LIMIT ≤ m1_2 * (p1 + 2) * (p1 + 4) then true else if badSig s1_2 then true else checkP2List m1_2 s1_2 p2s) &&
  (let m1_3 := m1_1 * p1 * p1
   let s1_3 := se * (1 + p1 + p1 * p1 + p1 * p1 * p1)
   if LIMIT ≤ m1_3 * (p1 + 2) * (p1 + 4) then true else if badSig s1_3 then true else checkP2List m1_3 s1_3 p2s)

private lemma checkP1One_sound {me se p1 a1 p2 a2 p3 a3 : ℕ}
    (hse_gt : 18 < se)
    (h27 : ¬ 27 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h7 : ¬ 7 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h13 : ¬ 13 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h19 : ¬ 19 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h31 : ¬ 31 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hdef : se * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (me * p1 ^ a1 * p2 ^ a2))
    (_hp1_ge : 379 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp2_ge : 383 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1_lo : 1 ≤ a1) (ha1_hi : a1 ≤ 3) (ha2_lo : 1 ≤ a2) (ha2_hi : a2 ≤ 3)
    (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < se * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDel : se * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 6 ∨
            se * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 18)
    (p2s : List ℕ) (hpw : p2s.Pairwise (· < ·)) (hge : ∀ q ∈ p2s, 2 ≤ q) (hmem2 : p2 ∈ p2s)
    (hok : checkP1One me se p1 p2s = true) : False := by
  have hs1_gt : 18 < se * sigmaPE p1 a1 := by
    have : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
    nlinarith
  have hbad1 : badSig (se * sigmaPE p1 a1) = false :=
    not_badSig_of_good
      (fun h => h27 (dvd_mul_of_dvd_left h _))
      (fun h => h7 (dvd_mul_of_dvd_left h _))
      (fun h => h13 (dvd_mul_of_dvd_left h _))
      (fun h => h19 (dvd_mul_of_dvd_left h _))
      (fun h => h31 (dvd_mul_of_dvd_left h _))
  have hm1_lt : me * p1 ^ a1 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have hp2_le : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2_lo)
    have hp3_le : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3_lo)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2_le) hp3_le) hn_lt
  unfold checkP1One at hok
  simp only [Bool.and_eq_true] at hok
  have ha1_cases : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
  rcases ha1_cases with rfl | rfl | rfl
  · have h1 := hok.1.1
    have hs_eq : sigmaPE p1 1 = 1 + p1 := by simp [sigmaPE]
    simp only [pow_one, hs_eq] at hs1_gt hbad1 hm1_lt h27 h7 h13 h19 h31 hdef hn_lt hAb hDel
    have hlt1 : ¬ LIMIT ≤ me * p1 * (p1 + 2) * (p1 + 4) := by omega
    simp only [hlt1, hbad1, Bool.false_eq_true, ↓reduceIte] at h1
    exact checkP2List_sound hs1_gt h27 h7 h13 h19 h31 hdef hp2_ge hp23 ha2_lo ha2_hi ha3_lo ha3_hi hn_lt hAb hDel p2s hpw hge hmem2 h1
  · have h2 := hok.1.2
    have hsq : me * p1 * p1 = me * p1 ^ 2 := by ring
    have hs_eq : sigmaPE p1 2 = 1 + p1 + p1 * p1 := by simp [sigmaPE]; ring
    simp only [← hsq, hs_eq] at hs1_gt hbad1 hm1_lt h27 h7 h13 h19 h31 hdef hn_lt hAb hDel
    have hlt2 : ¬ LIMIT ≤ me * p1 * p1 * (p1 + 2) * (p1 + 4) := by omega
    simp only [hlt2, hbad1, Bool.false_eq_true, ↓reduceIte] at h2
    exact checkP2List_sound hs1_gt h27 h7 h13 h19 h31 hdef hp2_ge hp23 ha2_lo ha2_hi ha3_lo ha3_hi hn_lt hAb hDel p2s hpw hge hmem2 h2
  · have h3 := hok.2
    have hcb : me * p1 * p1 * p1 = me * p1 ^ 3 := by ring
    have hs_eq : sigmaPE p1 3 = 1 + p1 + p1 * p1 + p1 * p1 * p1 := by simp [sigmaPE]; ring
    simp only [← hcb, hs_eq] at hs1_gt hbad1 hm1_lt h27 h7 h13 h19 h31 hdef hn_lt hAb hDel
    have hlt3 : ¬ LIMIT ≤ me * p1 * p1 * p1 * (p1 + 2) * (p1 + 4) := by omega
    simp only [hlt3, hbad1, Bool.false_eq_true, ↓reduceIte] at h3
    exact checkP2List_sound hs1_gt h27 h7 h13 h19 h31 hdef hp2_ge hp23 ha2_lo ha2_hi ha3_lo ha3_hi hn_lt hAb hDel p2s hpw hge hmem2 h3

private def checkP1Fuel (me se : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, p1 :: rest => checkP1One me se p1 rest && checkP1Fuel me se k rest

private lemma checkP1Fuel_add (me se : ℕ) :
    ∀ (a b : ℕ) (ps : List ℕ),
      checkP1Fuel me se a ps = true →
      checkP1Fuel me se b (ps.drop a) = true →
      checkP1Fuel me se (a + b) ps = true
  | 0, b, ps, _, hb => by simpa using hb
  | a + 1, b, [], _, _ => by simp [checkP1Fuel]
  | a + 1, b, p :: rest, ha, hb => by
    simp only [checkP1Fuel, Bool.and_eq_true] at ha
    have hdrop : (p :: rest).drop (a + 1) = rest.drop a := rfl
    rw [hdrop] at hb
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd]
    simp only [checkP1Fuel, Bool.and_eq_true]
    exact ⟨ha.1, checkP1Fuel_add me se a b rest ha.2 hb⟩

private lemma checkP1Fuel_sound {me se p1 a1 p2 a2 p3 a3 : ℕ}
    (hse_gt : 18 < se)
    (h27 : ¬ 27 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h7 : ¬ 7 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h13 : ¬ 13 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h19 : ¬ 19 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (h31 : ¬ 31 ∣ se * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hdef : se * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (me * p1 ^ a1 * p2 ^ a2))
    (hp1_ge : 379 ≤ p1) (hp1_lt : p1 < 1033) (hp12 : p1 + 2 ≤ p2) (hp2_ge : 383 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1_lo : 1 ≤ a1) (ha1_hi : a1 ≤ 3) (ha2_lo : 1 ≤ a2) (ha2_hi : a2 ≤ 3)
    (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (hn_lt : me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < se * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDel : se * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 6 ∨
            se * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (me * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 18) :
    ∀ (k : ℕ) (ps : List ℕ), ps.Pairwise (· < ·) →
      (∀ q ∈ ps.drop k, 1033 ≤ q) → p1 ∈ ps → p2 ∈ ps →
      checkP1Fuel me se k ps = true → False
  | 0, ps, _, hdrop, hmem1, _, _ => by
    have := hdrop p1 (by simpa using hmem1); omega
  | k + 1, [], _, _, hmem1, _, _ => by simp at hmem1
  | k + 1, q :: rest, hpw, hdrop, hmem1, hmem2, hok => by
    rw [List.pairwise_cons] at hpw
    simp only [checkP1Fuel, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hmem1 with rfl | hmem1'
    · have hmem2' : p2 ∈ rest := by
        rcases List.mem_cons.mp hmem2 with hEq | hr
        · omega
        · exact hr
      have hge_rest : ∀ r ∈ rest, 2 ≤ r := fun r hr => by
        have := hpw.1 r hr; omega
      exact checkP1One_sound hse_gt h27 h7 h13 h19 h31 hdef hp1_ge hp12 hp2_ge hp23 ha1_lo ha1_hi ha2_lo ha2_hi ha3_lo ha3_hi
        hn_lt hAb hDel rest hpw.2 hge_rest hmem2' hok.1
    · have hmem2' : p2 ∈ rest := by
        rcases List.mem_cons.mp hmem2 with hEq | hr
        · have := hpw.1 p1 hmem1'; omega
        · exact hr
      exact checkP1Fuel_sound hse_gt h27 h7 h13 h19 h31 hdef hp1_ge hp1_lt hp12 hp2_ge hp23
        ha1_lo ha1_hi ha2_lo ha2_hi ha3_lo ha3_hi hn_lt hAb hDel
        k rest hpw.2 (by simpa using hdrop) hmem1' hmem2' hok.2

-- 9 balanced kernel shards (33 primes per shard across e ∈ {1, 2, 4})
private lemma shard_e1_0 : checkP1Fuel (B * 31) (sB * 32) 33 primesPool = true := by decide +kernel
private lemma shard_e1_1 : checkP1Fuel (B * 31) (sB * 32) 33 (primesPool.drop 33) = true := by decide +kernel
private lemma shard_e1_2 : checkP1Fuel (B * 31) (sB * 32) 33 (primesPool.drop 66) = true := by decide +kernel

private lemma shard_e2_0 : checkP1Fuel (B * 31 ^ 2) (sB * 993) 33 primesPool = true := by decide +kernel
private lemma shard_e2_1 : checkP1Fuel (B * 31 ^ 2) (sB * 993) 33 (primesPool.drop 33) = true := by decide +kernel
private lemma shard_e2_2 : checkP1Fuel (B * 31 ^ 2) (sB * 993) 33 (primesPool.drop 66) = true := by decide +kernel

private lemma shard_e4_0 : checkP1Fuel (B * 31 ^ 4) (sB * 954305) 33 primesPool = true := by decide +kernel
private lemma shard_e4_1 : checkP1Fuel (B * 31 ^ 4) (sB * 954305) 33 (primesPool.drop 33) = true := by decide +kernel
private lemma shard_e4_2 : checkP1Fuel (B * 31 ^ 4) (sB * 954305) 33 (primesPool.drop 66) = true := by decide +kernel

private lemma all_e1 : checkP1Fuel (B * 31) (sB * 32) 99 primesPool = true :=
  checkP1Fuel_add _ _ 66 33 primesPool
    (checkP1Fuel_add _ _ 33 33 primesPool shard_e1_0 shard_e1_1) shard_e1_2

private lemma all_e2 : checkP1Fuel (B * 31 ^ 2) (sB * 993) 99 primesPool = true :=
  checkP1Fuel_add _ _ 66 33 primesPool
    (checkP1Fuel_add _ _ 33 33 primesPool shard_e2_0 shard_e2_1) shard_e2_2

private lemma all_e4 : checkP1Fuel (B * 31 ^ 4) (sB * 954305) 99 primesPool = true :=
  checkP1Fuel_add _ _ 66 33 primesPool
    (checkP1Fuel_add _ _ 33 33 primesPool shard_e4_0 shard_e4_1) shard_e4_2

/- ### Part 5: Main theorem -/

private lemma prime_ge_379 {p : ℕ} (hp : p.Prime) (h : 375 ≤ p) : 379 ≤ p := by
  by_contra hlt
  have : p < 379 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_383 {p : ℕ} (hp : p.Prime) (h : 381 ≤ p) : 383 ≤ p := by
  by_contra hlt
  have : p < 383 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_389 {p : ℕ} (hp : p.Prime) (h : 385 ≤ p) : 389 ≤ p := by
  by_contra hlt
  have : p < 389 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma delta_lt_19_of_weird {e p1 a1 p2 a2 p3 a3 n : ℕ}
    (he_lo : 1 ≤ e) (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (_ha3_pos : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_379 : 379 ≤ p1) (hp1_hi : p1 < 1033)
    (hp2_383 : 383 ≤ p2) (hp2_hi : p2 < 7674)
    (hp3_389 : 389 ≤ p3) (hp3_hi : p3 < 366183029)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_pos : 0 < n) (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hDel_lt : 101 * ((∑ d ∈ n.divisors, d) - 2 * n) < n)
    (hweird : n.Weird) :
    (∑ d ∈ n.divisors, d) - 2 * n < 19 := by
  by_contra hge19
  have h19_le : 19 ≤ (∑ d ∈ n.divisors, d) - 2 * n := by omega
  set m1 := B * 31 ^ e
  set m2 := m1 * p1 ^ a1
  set m3 := m2 * p2 ^ a2
  have hB_pos : 0 < B := by decide
  have hm1_pos : 0 < m1 := Nat.mul_pos hB_pos (pow_pos (by decide) _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hp1_p.pos _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp2_p.pos _)
  have h31_ge : 31 ≤ 31 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he_lo
  have hp1_ge : 379 ≤ p1 ^ a1 := le_trans hp1_379 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2_ge : 383 ≤ p2 ^ a2 := le_trans hp2_383 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hndvd_B : ∀ q : ℕ, q.Prime → 31 ≤ q → ¬ q ∣ B := by
    intro q hq h31 hd
    have hB_fac : B = 3 ^ 3 * 7 * 13 ^ 2 * 19 := by norm_num [B]
    rw [hB_fac] at hd
    rcases hq.dvd_mul.mp hd with hd1 | h19
    · rcases hq.dvd_mul.mp hd1 with hd2 | h13
      · rcases hq.dvd_mul.mp hd2 with h3 | h7
        · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
        · have := Nat.le_of_dvd (by decide) h7; omega
      · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h13); omega
    · have := Nat.le_of_dvd (by decide) h19; omega
  have h31_p : Nat.Prime 31 := by norm_num
  have hp1_2 : 2 ≤ p1 := by omega
  have hp2_2 : 2 ≤ p2 := by omega
  have hp3_2 : 2 ≤ p3 := by omega
  have hp1_31 : 31 ≤ p1 := by omega
  have hp2_31 : 31 ≤ p2 := by omega
  have hp3_31 : 31 ≤ p3 := by omega
  have hp3_ne_31 : p3 ≠ 31 := by omega
  have hp3_ne_p1 : p3 ≠ p1 := by omega
  have hp3_ne_p2 : p3 ≠ p2 := by omega
  have hrem1 : 19 + 31 - 1 ≤ U0 := by norm_num [U0]
  have hrem2 : 19 + p1 - 1 ≤ U0 := le_trans (Nat.sub_le_sub_right (Nat.add_le_add_left (le_of_lt hp1_hi) 19) 1) (by norm_num [U0])
  have hrem3 : 19 + p2 - 1 ≤ U0 := le_trans (Nat.sub_le_sub_right (Nat.add_le_add_left (le_of_lt hp2_hi) 19) 1) (by norm_num [U0])
  have hstep2 : 19 + p1 * 19 ≤ U0 * 31 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 19 (le_of_lt hp1_hi)) 19) (by norm_num [U0])
  have hstep3 : 19 + p2 * 19 ≤ U0 * 31 * 379 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 19 (le_of_lt hp2_hi)) 19) (by norm_num [U0])
  have hrem4 : 19 + p3 - 1 ≤ U0 * 31 * 379 * 383 :=
    le_trans (Nat.sub_le_sub_right (Nat.add_le_add_left (le_of_lt hp3_hi) 19) 1) (by norm_num [U0])
  have hstep4 : 19 + p3 * 19 ≤ U0 * 31 * 379 * 383 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 19 (le_of_lt hp3_hi)) 19) (by norm_num [U0])
  -- Lift 1: 31^e
  have hcov1 : ∀ t, 19 ≤ t → t ≤ U0 * 31 ^ e → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := DB) (L0 := 19) hB_pos (by decide)
      (fun x hx => let hpd := Nat.mem_properDivisors.mp (DB_sub_properDivisors hx);
        ⟨hpd.1, fun hd => hndvd_B 31 h31_p le_rfl (dvd_trans hd hpd.1)⟩)
      (fun r hr1 hr2 => DB_cov r hr1 (le_trans hr2 hrem1))
      (by norm_num [U0]) DB_cov_proper e
  have hU1_ge : U0 * 31 ≤ U0 * 31 ^ e := Nat.mul_le_mul_left U0 h31_ge
  -- Lift 2: p1^a1
  have hcov2 : ∀ t, 19 ≤ t → t ≤ U0 * 31 ^ e * p1 ^ a1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := DB) (L0 := 19) hm1_pos hp1_2
      (fun x hx => let hpd := Nat.mem_properDivisors.mp (DB_sub_properDivisors hx);
        ⟨dvd_trans hpd.1 ⟨31 ^ e, rfl⟩, fun hd => hndvd_B p1 hp1_p hp1_31 (dvd_trans hd hpd.1)⟩)
      (fun r hr1 hr2 => DB_cov r hr1 (le_trans hr2 hrem2))
      (le_trans hstep2 (Nat.add_le_add_right hU1_ge 1))
      hcov1 a1
  have hU2_ge : U0 * 31 * 379 ≤ U0 * 31 ^ e * p1 ^ a1 := Nat.mul_le_mul hU1_ge hp1_ge
  -- Lift 3: p2^a2
  have hcov3 : ∀ t, 19 ≤ t → t ≤ U0 * 31 ^ e * p1 ^ a1 * p2 ^ a2 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := DB) (L0 := 19) hm2_pos hp2_2
      (fun x hx => let hpd := Nat.mem_properDivisors.mp (DB_sub_properDivisors hx);
        ⟨dvd_trans hpd.1 ⟨31 ^ e * p1 ^ a1, by dsimp only [m2, m1]; ring⟩,
          fun hd => hndvd_B p2 hp2_p hp2_31 (dvd_trans hd hpd.1)⟩)
      (fun r hr1 hr2 => DB_cov r hr1 (le_trans hr2 hrem3))
      (le_trans hstep3 (Nat.add_le_add_right hU2_ge 1))
      hcov2 a2
  have hU3_ge : U0 * 31 * 379 * 383 ≤ U0 * 31 ^ e * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hU2_ge hp2_ge
  have hp3_ndvd_m3 : ¬ p3 ∣ m3 := by
    intro hd
    rcases hp3_p.dvd_mul.mp hd with hd1 | hp2d
    · rcases hp3_p.dvd_mul.mp hd1 with hd2 | hp1d
      · rcases hp3_p.dvd_mul.mp hd2 with hBd | h31d
        · exact hndvd_B p3 hp3_p hp3_31 hBd
        · exact hp3_ne_31 ((Nat.prime_dvd_prime_iff_eq hp3_p h31_p).mp (hp3_p.dvd_of_dvd_pow h31d))
      · exact hp3_ne_p1 ((Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d))
    · exact hp3_ne_p2 ((Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d))
  -- Lift 4: p3^a3 using m3.properDivisors as the residue block!
  have hcov4 : ∀ t, 19 ≤ t → t ≤ U0 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 →
      ∃ T ⊆ (m3 * p3 ^ a3).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m3.properDivisors) (L0 := 19) hm3_pos hp3_2
      (fun x hx => let hpd := Nat.mem_properDivisors.mp hx; ⟨hpd.1, fun hd => hp3_ndvd_m3 (dvd_trans hd hpd.1)⟩)
      (fun r hr1 hr2 => hcov3 r hr1 (le_trans hr2 (le_trans hrem4 hU3_ge)))
      (le_trans hstep4 (Nat.add_le_add_right hU3_ge 1))
      hcov3 a3
  have hm3_eq : m3 * p3 ^ a3 = n := by rw [hn_eq]
  have hΔ_le_U : (∑ d ∈ n.divisors, d) - 2 * n ≤ U0 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have hB_le : B ≤ 101 * U0 := by norm_num [B, U0]
    have hn_le : n ≤ 101 * (U0 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      rw [hn_eq]
      have hmul := Nat.mul_le_mul_right (31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) hB_le
      calc B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
          = B * (31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (101 * U0) * (31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := hmul
        _ = 101 * (U0 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hDel_lt hn_le))
  obtain ⟨T, hT, hs⟩ := hcov4 ((∑ d ∈ n.divisors, d) - 2 * n) h19_le hΔ_le_U
  rw [hm3_eq] at hT
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

private lemma sum_divisors_m2 {e p1 a1 p2 a2 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp1_379 : 379 ≤ p1) (hp12 : p1 + 2 ≤ p2) :
    ∑ d ∈ (B * 31 ^ e * p1 ^ a1 * p2 ^ a2).divisors, d =
      sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 := by
  have hm2_list : B * 31 ^ e * p1 ^ a1 * p2 ^ a2 =
      (([(3, 3), (7, 1), (13, 2), (19, 1), (31, e), (p1, a1), (p2, a2)] : List (ℕ × ℕ)).map
        fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
    dsimp only [B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hpw_m2 : ([(3, 3), (7, 1), (13, 2), (19, 1), (31, e), (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Pairwise
      (fun a b => a.1 < b.1) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨by decide, by decide, by decide, by decide, by omega, by omega⟩,
      ⟨by decide, by decide, by decide, by omega, by omega⟩,
      ⟨by decide, by decide, by omega, by omega⟩,
      ⟨by decide, by omega, by omega⟩,
      ⟨by omega, by omega⟩, by omega⟩
  have hpr_m2 : ∀ x ∈ ([(3, 3), (7, 1), (13, 2), (19, 1), (31, e), (p1, a1), (p2, a2)] : List (ℕ × ℕ)), x.1.Prime := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact hp1_p
    · exact hp2_p
  rw [hm2_list, sum_divisors_pair_list _ hpw_m2 hpr_m2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  have h3s : sigmaPE 3 3 = 40 := by decide
  have h7s : sigmaPE 7 1 = 8 := by decide
  have h13s : sigmaPE 13 2 = 183 := by decide
  have h19s : sigmaPE 19 1 = 20 := by decide
  rw [h3s, h7s, h13s, h19s]; dsimp only [sB]; ring

private theorem h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hproper
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e7⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e13⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e19⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h5 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 3 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 7 := hx2.2.1.symm
  have he7_eq : e7 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 13 := hx3.2.1.symm
  have he13_eq : e13 = 2 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 19 := hx4.2.1.symm
  have he19_eq : e19 = 1 := (hx4.2.2.2 rfl).symm
  have hx5_eq : x5 = 31 := hx5.2.1.symm
  have he_lo : 1 ≤ e := hx5.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he7_eq; subst hx3_eq; subst he13_eq
  subst hx4_eq; subst he19_eq; subst hx5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_375, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩ := htail
  have hp1_379 : 379 ≤ p1 := prime_ge_379 hp1_p hp1_375
  have hp2_383 : 383 ≤ p2 := prime_ge_383 hp2_p (by omega)
  have hp3_389 : 389 ≤ p3 := prime_ge_389 hp3_p (by omega)
  have hn_eq : n = B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n, B]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 3 = 40 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h13s : sigmaPE 13 2 = 183 := by decide
    have h19s : sigmaPE 19 1 = 20 := by decide
    rw [h3s, h7s, h13s, h19s]; dsimp only [sB]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have : 0 < B := by decide
    have : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
    have : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
    have : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  obtain ⟨hp1_hi, hp2_hi, hDel_lt⟩ :=
    tail_bounds_of_abundant hp1_379 hp2_383 hp3_389 hp12 hp23 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨292800 * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [sB]; ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨390400 * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [sB]; ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨202293 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by dsimp only [B]; ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact ((((by decide : Odd B).mul (Odd.pow (by decide : Odd 31))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  -- Product bounds on p3, e, a1, a2, a3 from n < 10^21
  have h31_ge : 31 ≤ 31 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he_lo
  have hp1_ge : 379 ≤ p1 ^ a1 := le_trans hp1_379 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2_ge : 383 ≤ p2 ^ a2 := le_trans hp2_383 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3_ge : 389 ≤ p3 ^ a3 := le_trans hp3_389 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp3_hi : p3 < 366183029 := by
    by_contra hge
    have h1 : B * 31 * 379 * 383 * 366183029 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h31_ge) hp1_ge) hp2_ge) (le_trans (by omega) hp3_le_pow)
    have h2 : 10 ^ 21 ≤ B * 31 * 379 * 383 * 366183029 := by norm_num [B]
    omega
  have he_hi : e ≤ 5 := by
    by_contra hge
    have h1 : B * 31 ^ 6 * 379 * 383 * 389 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (by omega))) hp1_ge) hp2_ge) hp3_ge
    have h2 : 10 ^ 21 ≤ B * 31 ^ 6 * 379 * 383 * 389 := by norm_num [B]
    omega
  have ha1_hi : a1 ≤ 3 := by
    by_contra hge
    have h1 : B * 31 * 379 ^ 4 * 383 * 389 ≤ n := by
      rw [hn_eq]
      have hp1_4 : 379 ^ 4 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_379 4) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h31_ge) hp1_4) hp2_ge) hp3_ge
    have h2 : 10 ^ 21 ≤ B * 31 * 379 ^ 4 * 383 * 389 := by norm_num [B]
    omega
  have ha2_hi : a2 ≤ 3 := by
    by_contra hge
    have h1 : B * 31 * 379 * 383 ^ 4 * 389 ≤ n := by
      rw [hn_eq]
      have hp2_4 : 383 ^ 4 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_383 4) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h31_ge) hp1_ge) hp2_4) hp3_ge
    have h2 : 10 ^ 21 ≤ B * 31 * 379 * 383 ^ 4 * 389 := by norm_num [B]
    omega
  have ha3_hi : a3 ≤ 3 := by
    by_contra hge
    have h1 : B * 31 * 379 * 383 * 389 ^ 4 ≤ n := by
      rw [hn_eq]
      have hp3_4 : 389 ^ 4 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left hp3_389 4) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h31_ge) hp1_ge) hp2_ge) hp3_4
    have h2 : 10 ^ 21 ≤ B * 31 * 379 * 383 * 389 ^ 4 := by norm_num [B]
    omega
  -- Prove Δ < 19 via 4 clean multiplicative lifts from DB covering [19, U0]
  have hΔ_lt19 : Δ < 19 :=
    delta_lt_19_of_weird he_lo ha1_pos ha2_pos ha3_pos hp1_p hp2_p hp3_p
      hp1_379 hp1_hi hp2_383 hp2_hi hp3_389 hp3_hi hp12 hp23 hn_eq hn_pos hAb_div hDel_lt hweird
  -- Therefore Δ = 6 ∨ Δ = 18
  have hΔ_6_18 : Δ = 6 ∨ Δ = 18 := by omega
  have hDel_eq : sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 6 ∨
      sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (B * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 18 := by
    rw [← hn_eq, ← hsig_eq]
    rcases hΔ_6_18 with h6 | h18
    · left; dsimp only [Δ] at h6; omega
    · right; dsimp only [Δ] at h18; omega
  -- Divisibility exclusions from Δ ∈ {6, 18} and 27, 7, 13, 19, 31 ∣ n
  have hndvd_sig : ∀ d : ℕ, d ∣ n → ¬ d ∣ 6 → ¬ d ∣ 18 → ¬ d ∣ ∑ x ∈ n.divisors, x := by
    intro d hdn hd6 hd18 hdsig
    have hdΔ : d ∣ Δ := by
      dsimp only [Δ]
      exact Nat.dvd_sub hdsig (dvd_mul_of_dvd_right hdn 2)
    rcases hΔ_6_18 with h6 | h18
    · rw [h6] at hdΔ; exact hd6 hdΔ
    · rw [h18] at hdΔ; exact hd18 hdΔ
  have h27_n : 27 ∣ n := by rw [hn_eq]; exact ⟨22477 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by dsimp only [B]; ring⟩
  have h7_n : 7 ∣ n := by rw [hn_eq]; exact ⟨86697 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by dsimp only [B]; ring⟩
  have h13_n : 13 ∣ n := by rw [hn_eq]; exact ⟨46683 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by dsimp only [B]; ring⟩
  have h19_n : 19 ∣ n := by rw [hn_eq]; exact ⟨31941 * 31 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by dsimp only [B]; ring⟩
  have h31_n : 31 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega)) B) _) _) _
  have h27_nsig : ¬ 27 ∣ sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hndvd_sig 27 h27_n (by decide) (by decide) (by rw [hsig_eq]; exact dvd_mul_of_dvd_left h _)
  have h7_nsig : ¬ 7 ∣ sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hndvd_sig 7 h7_n (by decide) (by decide) (by rw [hsig_eq]; exact dvd_mul_of_dvd_left h _)
  have h13_nsig : ¬ 13 ∣ sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hndvd_sig 13 h13_n (by decide) (by decide) (by rw [hsig_eq]; exact dvd_mul_of_dvd_left h _)
  have h19_nsig : ¬ 19 ∣ sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hndvd_sig 19 h19_n (by decide) (by decide) (by rw [hsig_eq]; exact dvd_mul_of_dvd_left h _)
  have h31_nsig : ¬ 31 ∣ sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hndvd_sig 31 h31_n (by decide) (by decide) (by rw [hsig_eq]; exact dvd_mul_of_dvd_left h _)
  -- Deficiency of proper divisor m2 = B * 31^e * p1^a1 * p2^a2
  have hm2_def : sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * 31 ^ e * p1 ^ a1 * p2 ^ a2) := by
    set m2 := B * 31 ^ e * p1 ^ a1 * p2 ^ a2
    have hm2_pos : 0 < m2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < B) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _))
        (pow_pos hp2_p.pos _)
    have hm2_pd : m2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨p3 ^ a3, hn_eq⟩, by rw [hn_eq]; exact lt_mul_of_one_lt_right hm2_pos (by omega)⟩
    have hm2_d : m2.Deficient := hproper m2 hm2_pd
    have hm2_sum : ∑ d ∈ m2.divisors, d = sB * sigmaPE 31 e * sigmaPE p1 a1 * sigmaPE p2 a2 :=
      sum_divisors_m2 hp1_p hp2_p hp1_379 hp12
    have hsplit : ∑ d ∈ m2.divisors, d = (∑ d ∈ m2.properDivisors, d) + m2 := by
      rw [← Nat.insert_self_properDivisors hm2_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hlt : ∑ d ∈ m2.properDivisors, d < m2 := hm2_d
    linarith
  -- Pool membership for p1 and p2
  have hp1_mem : p1 ∈ primesPool := prime_mem_pool hp1_p hp1_odd hp1_379 (by omega)
  have hp2_mem : p2 ∈ primesPool := prime_mem_pool hp2_p hp2_odd (by omega) hp2_hi
  -- Case split on e ∈ {1, 2, 3, 4, 5}; e = 3 and e = 5 fail divisibility, e ∈ {1, 2, 4} closed by shards!
  have he_cases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
  rcases he_cases with rfl | rfl | rfl | rfl | rfl
  · have hsig31 : sigmaPE 31 1 = 32 := by decide
    simp only [pow_one, hsig31] at hn_eq hsig_eq h27_nsig h7_nsig h13_nsig h19_nsig h31_nsig hm2_def hDel_eq
    rw [hsig_eq] at hAb_div; rw [hn_eq] at hn_lt hAb_div
    exact checkP1Fuel_sound (by norm_num [sB] : 18 < sB * 32) h27_nsig h7_nsig h13_nsig h19_nsig h31_nsig
      hm2_def hp1_379 hp1_hi hp12 hp2_383 hp23 ha1_pos ha1_hi ha2_pos ha2_hi ha3_pos ha3_hi
      hn_lt hAb_div hDel_eq 99 primesPool primesPool_pw primesPool_drop99_ge hp1_mem hp2_mem all_e1
  · have hsig31 : sigmaPE 31 2 = 993 := by decide
    simp only [hsig31] at hsig_eq h27_nsig h7_nsig h13_nsig h19_nsig h31_nsig hm2_def hDel_eq
    rw [hsig_eq] at hAb_div; rw [hn_eq] at hn_lt hAb_div
    exact checkP1Fuel_sound (by norm_num [sB] : 18 < sB * 993) h27_nsig h7_nsig h13_nsig h19_nsig h31_nsig
      hm2_def hp1_379 hp1_hi hp12 hp2_383 hp23 ha1_pos ha1_hi ha2_pos ha2_hi ha3_pos ha3_hi
      hn_lt hAb_div hDel_eq 99 primesPool primesPool_pw primesPool_drop99_ge hp1_mem hp2_mem all_e2
  · have h13_31 : 13 ∣ sigmaPE 31 3 := by decide
    exact h13_nsig (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h13_31 sB) _) _)
  · have hsig31 : sigmaPE 31 4 = 954305 := by decide
    simp only [hsig31] at hsig_eq h27_nsig h7_nsig h13_nsig h19_nsig h31_nsig hm2_def hDel_eq
    rw [hsig_eq] at hAb_div; rw [hn_eq] at hn_lt hAb_div
    exact checkP1Fuel_sound (by norm_num [sB] : 18 < sB * 954305) h27_nsig h7_nsig h13_nsig h19_nsig h31_nsig
      hm2_def hp1_379 hp1_hi hp12 hp2_383 hp23 ha1_pos ha1_hi ha2_pos ha2_hi ha3_pos ha3_hi
      hn_lt hAb_div hDel_eq 99 primesPool primesPool_pw primesPool_drop99_ge hp1_mem hp2_mem all_e4
  · have h7_31 : 7 ∣ sigmaPE 31 5 := by decide
    exact h7_nsig (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h7_31 sB) _) _)

end Erdos470Box375P31H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1.H3 :=
  Erdos470Box375P31H3.h3_proof
