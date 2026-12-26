import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
Proof of H3 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 1, true), (5, 2, false), (13, 1, false), (19, 1, false), (53, 1, false)] 55 4 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  greedy seed extension, variable-exponent residue-lifting, and kernel-certified four-tail sieve
  framework from earlier checked Erdos 470 proofs.

Proof outline:
1. Cutoff 55 and composite exclusions (55, 57, 63, 65, 69) yield
   59 <= p1, 61 <= p2, 67 <= p3, 71 <= p4.
2. On B = 18525 = 3 * 5^2 * 13 * 19, an 8-divisor seed covers [13, 107] and greedy extension
   across the remaining 15 proper divisors covers [13, 16182]. Residue lifts across 5^(e5 - 2),
   13^(e13 - 1), and 19^(e19 - 1) followed by prime-power lifts across 53^e53, p1^a1, p2^a2,
   p3^a3, and p4^a4 cover [13, U9] with 18525 * U9 = 16182 * n.
   Since M8 >= M8_min = 236750407725, 18525 * 13 * 10^21 <= 16137 * M8^2 closes the p4^a4 lift
   directly from M8 * p4 < 10^21. Deficiency of M8 and 71 <= p4 give 35 * Delta < n, so
   Delta <= U9, eliminating all Delta >= 13.
3. Since 4 | sigma(3) | S and Odd n, Delta = 2 (mod 4). The proper-divisor pair {1, 5} of 18525
   eliminates Delta = 6, leaving only Delta in {2, 10}.
4. For Delta in {2, 10}, 3 does not divide S = 2*n + Delta; since sigma(53) = 54 = 3 * 18,
   this forces 2 <= e53. Also 25, 13, 19, 53, p1, p2, p3 do not divide S (and 5 does not divide S
   for Delta = 2). Size bounds give e5 <= 10, e13 <= 6, e19 <= 5, e53 <= 5, a1 <= 4, a2 <= 4,
   a3 <= 4, a4 <= 4.
5. A monotone early-exit kernel sieve over all admissible (e5, e13, e19, e53, p1, a1, p2, a2, p3, a3)
   using the 75-prime table on [59, 467] (blocked completeness 3 x 70 odd steps, sentinel 479)
   eliminates a4 = 1 and a4 in {2, 3, 4} (where deficiency of M8 * p4 and abundance of n force
   p4 = S8 / (2*M8 - S8) + 1).
-/

namespace Erdos470NinePrimeCut55H3

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Prime-power divisor sums and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e * p + 1

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [sigmaPE, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [pow_succ]

private lemma sigmaPE_mul_pred {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, (p - 1) * sigmaPE p e + 1 = p ^ (e + 1)
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_pred hp e
    rw [sigmaPE]
    have hmul : (p - 1) * (sigmaPE p e * p + 1) + 1 =
        ((p - 1) * sigmaPE p e + 1) * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc (p - 1) * (sigmaPE p e * p + 1) + 1
          = (p - 1) * sigmaPE p e * p + ((p - 1) + 1) := by ring
        _ = (p - 1) * sigmaPE p e * p + p := by rw [← hp1]
        _ = ((p - 1) * sigmaPE p e + 1) * p := by ring
    rw [hmul, ih, ← pow_succ]

private lemma sigmaPE_lt_inf {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  have h := sigmaPE_mul_pred (by omega : 1 ≤ p) e
  have h1 : sigmaPE p e * (p - 1) + 1 = p ^ e * p := by
    calc sigmaPE p e * (p - 1) + 1 = (p - 1) * sigmaPE p e + 1 := by ring
      _ = p ^ (e + 1) := h
      _ = p ^ e * p := pow_succ p e
  omega

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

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

private lemma sum_divisors_lt_of_deficient {m : ℕ} (hm : 0 < m) (hdef : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [Nat.Deficient] at hdef
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    have h1 : ∑ d ∈ m.divisors, d = ∑ d ∈ insert m m.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hm.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma two_mul_lt_sum_divisors_of_abundant {m : ℕ} (hm : 0 < m) (hab : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  rw [Nat.Abundant] at hab
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    have h1 : ∑ d ∈ m.divisors, d = ∑ d ∈ insert m m.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hm.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

private lemma prime_not_dvd_pow_of_lt {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    ¬ q ∣ p ^ e := by
  intro h
  have hd : q ∣ p := hq.dvd_of_dvd_pow h
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
  · exact hq.ne_one h1
  · omega

private lemma prime_not_dvd_mul {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h =>
  (hq.dvd_mul.mp h).elim ha hb

private lemma not_dvd_S_of_eq {q n S D : ℕ} (hqn : q ∣ n) (hS : S = 2 * n + D) (hqD : ¬ q ∣ D) :
    ¬ q ∣ S := by
  intro hqS
  apply hqD
  have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  have : D = S - 2 * n := by omega
  rw [this]
  exact Nat.dvd_sub hqS hq2n




private lemma p1_ge_59 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h55 : 55 ≤ p) : 59 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 27 ∨ k = 28 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 27 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 28 + 1)) hp

private lemma p3_ge_67 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h63 : 63 ≤ p) : 67 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 31 ∨ k = 32 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 31 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 32 + 1)) hp

private lemma p4_ge_71 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h69 : 69 ≤ p) : 71 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 34 := by omega
  subst hk; exact (by norm_num : ¬ Nat.Prime (2 * 34 + 1)) hp

private lemma mem_2_10 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 10) :
    e ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_6 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 6) :
    e ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_5 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 5) :
    e ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_2_5 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 5) :
    e ∈ ([2, 3, 4, 5] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_4 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([1, 2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_2_4 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mul_pred_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : 1 ≤ a := by omega
  have h2 : 1 ≤ b := by omega
  zify [h1, h2]
  nlinarith only [hab]

private lemma ab2_mono {M S a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hle : S * a * (a + 2) ≤ 2 * M * (a - 1) * (a + 1)) :
    S * b * (b + 2) ≤ 2 * M * (b - 1) * (b + 1) := by
  have h1 : b * (a - 1) ≤ a * (b - 1) := mul_pred_mono ha hab
  have h2 : (b + 2) * (a + 1) ≤ (a + 2) * (b + 1) := by nlinarith only [hab]
  have hmul : b * (b + 2) * ((a - 1) * (a + 1)) ≤ a * (a + 2) * ((b - 1) * (b + 1)) := by
    calc b * (b + 2) * ((a - 1) * (a + 1))
        = (b * (a - 1)) * ((b + 2) * (a + 1)) := by ring
      _ ≤ (a * (b - 1)) * ((a + 2) * (b + 1)) := Nat.mul_le_mul h1 h2
      _ = a * (a + 2) * ((b - 1) * (b + 1)) := by ring
  have hstep : S * b * (b + 2) * ((a - 1) * (a + 1)) ≤
      2 * M * (b - 1) * (b + 1) * ((a - 1) * (a + 1)) := by
    calc S * b * (b + 2) * ((a - 1) * (a + 1))
        = S * (b * (b + 2) * ((a - 1) * (a + 1))) := by ring
      _ ≤ S * (a * (a + 2) * ((b - 1) * (b + 1))) := Nat.mul_le_mul_left S hmul
      _ = (S * a * (a + 2)) * ((b - 1) * (b + 1)) := by ring
      _ ≤ (2 * M * (a - 1) * (a + 1)) * ((b - 1) * (b + 1)) := Nat.mul_le_mul_right _ hle
      _ = 2 * M * (b - 1) * (b + 1) * ((a - 1) * (a + 1)) := by ring
  have hpos : 0 < (a - 1) * (a + 1) := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_mul_le_mul_right hstep hpos

private lemma ab3_mono {M S a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hle : S * a * (a + 2) * (a + 4) ≤ 2 * M * (a - 1) * (a + 1) * (a + 3)) :
    S * b * (b + 2) * (b + 4) ≤ 2 * M * (b - 1) * (b + 1) * (b + 3) := by
  have h1 : b * (a - 1) ≤ a * (b - 1) := mul_pred_mono ha hab
  have h2 : (b + 2) * (a + 1) ≤ (a + 2) * (b + 1) := by nlinarith only [hab]
  have h3 : (b + 4) * (a + 3) ≤ (a + 4) * (b + 3) := by nlinarith only [hab]
  have hmul : b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3)) ≤
      a * (a + 2) * (a + 4) * ((b - 1) * (b + 1) * (b + 3)) := by
    calc b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3))
        = (b * (a - 1)) * ((b + 2) * (a + 1)) * ((b + 4) * (a + 3)) := by ring
      _ ≤ (a * (b - 1)) * ((a + 2) * (b + 1)) * ((a + 4) * (b + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = a * (a + 2) * (a + 4) * ((b - 1) * (b + 1) * (b + 3)) := by ring
  have hstep : S * b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3)) ≤
      2 * M * (b - 1) * (b + 1) * (b + 3) * ((a - 1) * (a + 1) * (a + 3)) := by
    calc S * b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3))
        = S * (b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3))) := by ring
      _ ≤ S * (a * (a + 2) * (a + 4) * ((b - 1) * (b + 1) * (b + 3))) :=
          Nat.mul_le_mul_left S hmul
      _ = (S * a * (a + 2) * (a + 4)) * ((b - 1) * (b + 1) * (b + 3)) := by ring
      _ ≤ (2 * M * (a - 1) * (a + 1) * (a + 3)) * ((b - 1) * (b + 1) * (b + 3)) :=
          Nat.mul_le_mul_right _ hle
      _ = 2 * M * (b - 1) * (b + 1) * (b + 3) * ((a - 1) * (a + 1) * (a + 3)) := by ring
  have hpos : 0 < (a - 1) * (a + 1) * (a + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  exact Nat.le_of_mul_le_mul_right hstep hpos

private lemma pairwise_cons_of_lt {x y : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hxy : x.1 < y.1) (hpw : (y :: rest).Pairwise (fun a b => a.1 < b.1)) :
    (x :: y :: rest).Pairwise (fun a b => a.1 < b.1) := by
  rw [List.pairwise_cons] at hpw ⊢
  refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
  rcases List.mem_cons.mp hz with rfl | hrest
  · exact hxy
  · exact lt_trans hxy (hpw.1 z hrest)

private lemma pairwise_9 {a b c d e f g h i : ℕ × ℕ}
    (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1) (h4 : d.1 < e.1)
    (h5 : e.1 < f.1) (h6 : f.1 < g.1) (h7 : g.1 < h.1) (h8 : h.1 < i.1) :
    [a, b, c, d, e, f, g, h, i].Pairwise (fun x y => x.1 < y.1) :=
  pairwise_cons_of_lt h1 (pairwise_cons_of_lt h2 (pairwise_cons_of_lt h3
    (pairwise_cons_of_lt h4 (pairwise_cons_of_lt h5 (pairwise_cons_of_lt h6
      (pairwise_cons_of_lt h7 (pairwise_cons_of_lt h8 (List.pairwise_singleton _ _))))))))

/- ### Part 2: Proper-divisor interval coverage on 18525 = 3 * 5^2 * 13 * 19 and lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertIv iv t

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | h :: t =>
    if h.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 h.2) t
    else
      cur :: coalesceGo h t

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | h :: t => coalesceGo h t

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs x (buildIvs xs)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo ∧ hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t)
    (hvalid : ValidIvs L ivs) :
    ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro a ha t ht1 ht2
    simp only [insertIv, List.mem_singleton] at ha
    subst ha; exact hiv t ht1 ht2
  | cons h tl ih =>
    intro a ha t ht1 ht2
    unfold insertIv at ha
    split_ifs at ha with hle
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hiv t ht1 ht2
      · exact hvalid a ha' t ht1 ht2
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hvalid a (by simp) t ht1 ht2
      · exact ih (fun b hb => hvalid b (by simp [hb])) a ha' t ht1 ht2

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t) →
      ValidIvs L ivs →
      ValidIvs L (coalesceGo cur ivs)
  | [], cur, hcur, _ => by
    intro a ha t ht1 ht2
    simp only [coalesceGo, List.mem_singleton] at ha
    subst ha; exact hcur t ht1 ht2
  | b :: tl, cur, hcur, hvalid => by
    unfold coalesceGo
    split_ifs with hov
    · refine validIvs_coalesceGo tl (cur.1, max cur.2 b.2) ?_ (fun c hc => hvalid c (by simp [hc]))
      intro t ht1 ht2
      by_cases h1 : t ≤ cur.2
      · exact hcur t ht1 h1
      · have ht_lo : b.1 ≤ t := by omega
        have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
        exact hvalid b (by simp) t ht_lo ht_hi
    · intro a ha t ht1 ht2
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcur t ht1 ht2
      · exact validIvs_coalesceGo tl b (hvalid b (by simp))
          (fun c hc => hvalid c (by simp [hc])) a ha' t ht1 ht2

private lemma validIvs_coalesce {L : List ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs L ivs) :
    ValidIvs L (coalesce ivs) := by
  cases ivs with
  | nil => intro a ha; simp [coalesce] at ha
  | cons hd tl =>
    exact validIvs_coalesceGo tl hd (h hd (by simp)) (fun c hc => h c (by simp [hc]))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro a ha t ht1 ht2
    simp only [buildIvs, List.mem_singleton] at ha
    subst ha; exact ⟨[], List.Sublist.slnil, by simp; omega⟩
  | x :: xs => by
    have ih := validIvs_buildIvs xs
    have hlift : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
        ValidIvs xs l → ValidIvs (x :: xs) acc →
        ValidIvs (x :: xs) (l.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons iv tl ihl =>
        intro acc hl hacc
        refine ihl _ (fun c hc => hl c (by simp [hc])) (validIvs_insertIv ?_ hacc)
        intro t ht1 ht2
        obtain ⟨S, hSsub, hSsum⟩ := hl iv (by simp) (t - x) (by omega) (by omega)
        exact ⟨x :: S, List.Sublist.cons_cons x hSsub, by simp only [List.sum_cons]; omega⟩
    have hacc0 : ValidIvs (x :: xs) (buildIvs xs) := by
      intro iv hiv t ht1 ht2
      obtain ⟨S, hSsub, hSsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨S, List.Sublist.cons x hSsub, hSsum⟩
    exact validIvs_coalesce (hlift (buildIvs xs) (buildIvs xs) ih hacc0)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T : Finset ℕ, T ⊆ L.toFinset ∧ ∑ d ∈ T, d = t := by
  unfold coversInterval at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  rw [decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨S, hSsub, hSsum⟩ := validIvs_buildIvs L iv hiv_mem t (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨S.toFinset, fun x hx => List.mem_toFinset.mpr (hSsub.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.sum_toFinset _ (hnd.sublist hSsub)]; simpa using hSsum

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hda, hda_lt⟩
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, lt_of_lt_of_le hda_lt (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_prime_pow_succ {m q L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ (k + 1) →
      ∃ T ⊆ (m * q ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by
    have hmq_pos : 0 < m * q := Nat.mul_pos hm (by omega)
    have hsub_m : m.properDivisors ⊆ (m * q).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, rfl⟩
    by_cases hle : t ≤ U
    · obtain ⟨T, hTm, hTsum⟩ := hcov t ht1 hle
      exact ⟨T, by simpa [pow_one] using Finset.Subset.trans hTm hsub_m, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have : q * L ≤ q * b := by
          have : q * L ≤ t - L := by omega
          have h1 : t - L = q * b + (t - L) % q := by omega
          have h2 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
          have h3 : q * L < q * (b + 1) := by
            calc q * L ≤ t - L := this
              _ = q * b + (t - L) % q := h1
              _ < q * b + q := by omega
              _ = q * (b + 1) := by ring
          have hlt : L < b + 1 := Nat.lt_of_mul_lt_mul_left h3
          exact Nat.mul_le_mul_left q (by omega)
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hb_hi : b ≤ U := by
        have hlt : q * b ≤ q * U := by
          have ht2' : t ≤ U * q := by simpa [pow_one] using ht2
          calc q * b ≤ t := by omega
            _ ≤ U * q := ht2'
            _ = q * U := mul_comm U q
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', by simpa [pow_one] using Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov k
    have hqpow_pos : 0 < q ^ (k + 1) := pow_pos (by omega) (k + 1)
    have hmq_pos : 0 < m * q ^ (k + 2) := Nat.mul_pos hm (pow_pos (by omega) (k + 2))
    have hsub_m : m.properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q ^ (k + 2), rfl⟩
    have hsub_prev : (m * q ^ (k + 1)).properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, by rw [pow_succ]; ring⟩
    by_cases hle : t ≤ U * q ^ (k + 1)
    · obtain ⟨T, hTm, hTsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hTm hsub_prev, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have hUq_ge : U ≤ U * q ^ (k + 1) := Nat.le_mul_of_pos_right U hqpow_pos
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4
        omega
      have hb_hi : b ≤ U * q ^ (k + 1) := by
        have hlt : q * b ≤ q * (U * q ^ (k + 1)) := by
          calc q * b ≤ t := by omega
            _ ≤ U * q ^ (k + 2) := ht2
            _ = q * (U * q ^ (k + 1)) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q ^ (k + 2)).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q ^ (k + 2)).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        have hmul_eq : m * q ^ (k + 1) * q = m * q ^ (k + 2) := by rw [pow_succ]; ring
        rw [← hmul_eq]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

private lemma cover_mul_prime_pow {m q e L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (he : 1 ≤ e) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q ^ e → ∃ T ⊆ (m * q ^ e).properDivisors, ∑ d ∈ T, d = t := by
  have heq : e = (e - 1) + 1 := by omega
  rw [heq]
  exact cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov (e - 1)

private lemma cover_mul_res {q B_base Rmax L m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm hq) ⟨q, rfl⟩), hsum⟩
  · set T1 := f (t % q)
    set u := ∑ d ∈ T1, d
    have hs := hspec (t % q) (Nat.mod_lt t hq)
    have hu_le : u ≤ Rmax := hs.2.1
    have hu_mod : u % q = t % q := hs.2.2
    have htu_dvd : q ∣ t - u := by
      have : (t - u) % q = 0 := by
        have h1 : (t - u) + u = t := by omega
        have h2 : ((t - u) % q + t % q) % q = t % q := by
          calc ((t - u) % q + t % q) % q = ((t - u) % q + u % q) % q := by rw [hu_mod]
            _ = ((t - u) + u) % q := (Nat.add_mod _ _ _).symm
            _ = t % q := by rw [h1]
        have ha : (t - u) % q < q := Nat.mod_lt _ hq
        have hb : t % q < q := Nat.mod_lt _ hq
        by_cases hge : q ≤ (t - u) % q + t % q
        · have hlt' : (t - u) % q + t % q - q < q := by omega
          have heq' : ((t - u) % q + t % q) % q = (t - u) % q + t % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
          rw [heq'] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero this
    set b := (t - u) / q
    have hqb : q * b = t - u := Nat.mul_div_cancel' htu_dvd
    have hb_lo : L ≤ b := by
      have : q * L ≤ q * b := by
        have hmul : q * L = L * q := mul_comm q L
        omega
      exact Nat.le_of_mul_le_mul_left this hq
    have hb_hi : b ≤ U := by
      have : q * b ≤ q * U := by rw [hqb, mul_comm]; exact le_trans (Nat.sub_le t u) ht2
      exact Nat.le_of_mul_le_mul_left this hq
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors := by
      intro d hd
      have hspec_d := hs.1 d hd
      have hdm : d ∣ m := dvd_trans hspec_d.1 hB
      have hB_le_m : B_base ≤ m := Nat.le_of_dvd hm hB
      have hdm_lt : d < m * q := lt_of_lt_of_le (lt_of_lt_of_le hspec_d.2.1 hB_le_m)
        (Nat.le_mul_of_pos_right m hq)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm q, hdm_lt⟩
    have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt hq⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
      exact (hs.1 (d * q) hy1).2.2 ⟨d, mul_comm d q⟩
    have hT2'_sum : ∑ y ∈ T2', y = q * b := by
      dsimp only [T2']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hq h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT2'_sum]; omega

private lemma cover_mul_res_pow {q B_base Rmax L m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k → ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cover_mul_res_pow f hq hm hB hU hspec hcov k
    have hmk_pos : 0 < m * q ^ k := Nat.mul_pos hm (pow_pos hq k)
    have hB_mk : B_base ∣ m * q ^ k := dvd_mul_of_dvd_left hB _
    have hUk : L * q + Rmax ≤ U * q ^ k :=
      le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hq k))
    have hstep := cover_mul_res f hq hmk_pos hB_mk hUk hspec ih
    intro t ht1 ht2
    have hmul_m : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hmul_U : U * q ^ k * q = U * q ^ (k + 1) := by rw [pow_succ]; ring
    rw [← hmul_m]
    exact hstep t ht1 (by rw [hmul_U]; exact ht2)



/- ### Part 2b: Base interval [13, 16182] on 18525 = 3 * 5^2 * 13 * 19 and residue lifts -/

private def seed18525 : List ℕ := [39, 25, 19, 15, 13, 5, 3, 1]

private def rem18525 : List ℕ := [57, 65, 75, 95, 195, 247, 285, 325, 475, 741, 975, 1235, 1425, 3705, 6175]

private def checkGreedyExtend (seen : List ℕ) (L U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest =>
    !seen.elem d && decide (d ≤ U - L + 1) && checkGreedyExtend (d :: seen) L (U + d) rest

private lemma seed18525_nodup : seed18525.Nodup := by decide
private lemma seed18525_cov : coversInterval seed18525 13 107 = true := by decide +kernel
private lemma rem18525_greedy : checkGreedyExtend seed18525 13 107 rem18525 = true := by decide +kernel
private lemma all18525_prop :
    (rem18525 ++ seed18525).all (fun d => decide (18525 % d = 0 ∧ d < 18525)) = true := by
  decide +kernel
private lemma rem18525_sum : rem18525.sum = 16075 := by decide

private lemma coverList_seed :
    ∀ t, 13 ≤ t → t ≤ 107 → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seed18525) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval seed18525_nodup seed18525_cov t hL hU
  exact ⟨T, fun x hx => List.mem_toFinset.mp (hT hx), hsum⟩

private lemma coverList_cons {xs : List ℕ} {d L U : ℕ}
    (hnd : d ∉ xs) (hd : d ≤ U - L + 1) (hLU : L ≤ U)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ xs) ∧ ∑ x ∈ T, x = t) :
    ∀ t, L ≤ t → t ≤ U + d → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ d :: xs) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t hL hle
    exact ⟨T, fun x hx => List.mem_cons_of_mem d (hT x hx), hsum⟩
  · obtain ⟨T, hT, hsum⟩ := hcov (t - d) (by omega) (by omega)
    have hd_not : d ∉ T := fun hdT => hnd (hT d hdT)
    refine ⟨insert d T, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem d (hT x hx')
    · rw [Finset.sum_insert hd_not, hsum]; omega

private lemma coverList_greedy {L : ℕ} :
    ∀ (rem seen : List ℕ) (U : ℕ), L ≤ U →
      checkGreedyExtend seen L U rem = true →
      (∀ t, L ≤ t → t ≤ U → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seen) ∧ ∑ x ∈ T, x = t) →
      ∀ t, L ≤ t → t ≤ U + rem.sum →
        ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ rem ++ seen) ∧ ∑ x ∈ T, x = t
  | [], seen, U, _, _, hcov => by
    simpa [List.sum_nil, List.nil_append] using hcov
  | d :: rest, seen, U, hLU, hchk, hcov => by
    unfold checkGreedyExtend at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hnot_elem, hd_le⟩, hrest⟩
    have hd_not : d ∉ seen := fun hmem => by
      have he : seen.elem d = true := List.elem_eq_true_of_mem hmem
      rw [he] at hnot_elem; exact Bool.noConfusion hnot_elem
    have hcov' := coverList_cons hd_not hd_le hLU hcov
    have ih := coverList_greedy rest (d :: seen) (U + d) (by omega) hrest hcov'
    intro t hL hU
    have hU' : t ≤ U + d + rest.sum := by simpa [List.sum_cons, Nat.add_assoc] using hU
    obtain ⟨T, hT, hsum⟩ := ih t hL hU'
    refine ⟨T, fun x hx => ?_, hsum⟩
    have hx' := hT x hx
    rw [List.mem_append] at hx' ⊢
    rcases hx' with hr | hs
    · exact Or.inl (List.mem_cons_of_mem d hr)
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hs'

private lemma cover_18525_13_16182 :
    ∀ t, 13 ≤ t → t ≤ 16182 →
      ∃ T : Finset ℕ, T ⊆ (18525 : ℕ).properDivisors ∧ ∑ d ∈ T, d = t := by
  have h0 := coverList_seed
  have h1 := coverList_greedy rem18525 seed18525 107 (by decide) rem18525_greedy h0
  rw [rem18525_sum] at h1
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := h1 t hL (by omega)
  refine ⟨T, fun x hx => ?_, hsum⟩
  have hmem := hT x hx
  have hall := List.all_eq_true.mp all18525_prop x hmem
  rw [decide_eq_true_eq] at hall
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hall.1, hall.2⟩

private def res5F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {57}
  | 3 => {3}
  | 4 => {19}
  | _ => ∅

private lemma res5F_spec : ∀ r < 5,
    (∀ d ∈ res5F r, d ∣ 741 ∧ d < 741 ∧ ¬ 5 ∣ d) ∧
    (∑ d ∈ res5F r, d) ≤ 57 ∧ (∑ d ∈ res5F r, d) % 5 = r := by decide

private def res13F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {15}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {5}
  | 6 => {1, 5}
  | 7 => {1, 19}
  | 8 => {3, 5}
  | 9 => {3, 19}
  | 10 => {5, 57}
  | 11 => {5, 19}
  | 12 => {25}
  | _ => ∅

private lemma res13F_spec : ∀ r < 13,
    (∀ d ∈ res13F r, d ∣ 1425 ∧ d < 1425 ∧ ¬ 13 ∣ d) ∧
    (∑ d ∈ res13F r, d) ≤ 62 ∧ (∑ d ∈ res13F r, d) % 13 = r := by decide

private def res19F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 5, 15}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {5}
  | 6 => {1, 5}
  | 7 => {1, 25}
  | 8 => {3, 5}
  | 9 => {1, 3, 5}
  | 10 => {1, 3, 25}
  | 11 => {5, 25}
  | 12 => {1, 5, 25}
  | 13 => {13}
  | 14 => {1, 13}
  | 15 => {15}
  | 16 => {1, 15}
  | 17 => {1, 3, 13}
  | 18 => {3, 15}
  | _ => ∅

private lemma res19F_spec : ∀ r < 19,
    (∀ d ∈ res19F r, d ∣ 975 ∧ d < 975 ∧ ¬ 19 ∣ d) ∧
    (∑ d ∈ res19F r, d) ≤ 31 ∧ (∑ d ∈ res19F r, d) % 19 = r := by decide

private lemma cover_M4 (e5 e13 e19 : ℕ) (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) :
    ∀ t, 13 ≤ t → t ≤ 16182 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) →
      ∃ T ⊆ (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19).properDivisors, ∑ d ∈ T, d = t := by
  have h1 := cover_mul_res_pow res5F (by decide : 0 < 5) (by decide : 0 < 18525)
    (by decide : 741 ∣ 18525) (by decide : 13 * 5 + 57 ≤ 16182)
    res5F_spec cover_18525_13_16182 (e5 - 2)
  have hm1_pos : 0 < 18525 * 5 ^ (e5 - 2) :=
    Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hB13 : 1425 ∣ 18525 * 5 ^ (e5 - 2) :=
    dvd_mul_of_dvd_left (by decide : 1425 ∣ 18525) _
  have hU13 : 13 * 13 + 62 ≤ 16182 * 5 ^ (e5 - 2) :=
    le_trans (by decide : 13 * 13 + 62 ≤ 16182) (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have h2 := cover_mul_res_pow res13F (by decide : 0 < 13) hm1_pos hB13 hU13 res13F_spec h1 (e13 - 1)
  have hm2_pos : 0 < 18525 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) :=
    Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hB19 : 975 ∣ 18525 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 975 ∣ 18525) _) _
  have hU19 : 13 * 19 + 31 ≤ 16182 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) :=
    le_trans (le_trans (by decide : 13 * 19 + 31 ≤ 16182)
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 5) _)))
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 13) _))
  have h3 := cover_mul_res_pow res19F (by decide : 0 < 19) hm2_pos hB19 hU19 res19F_spec h2 (e19 - 1)
  have heq : 18525 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) =
      3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 := by
    have h5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      conv_rhs => rw [show e13 = (e13 - 1) + 1 by omega, pow_succ, mul_comm]
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      conv_rhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ, mul_comm]
    calc 18525 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)
        = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e13 - 1)) * (19 * 19 ^ (e19 - 1)) := by ring
      _ = 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 := by rw [h5, h13, h19]
  rw [← heq]
  exact h3

private lemma ab4_mono {M S a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hle : S * a * (a + 2) * (a + 4) * (a + 6) ≤ 2 * M * (a - 1) * (a + 1) * (a + 3) * (a + 5)) :
    S * b * (b + 2) * (b + 4) * (b + 6) ≤ 2 * M * (b - 1) * (b + 1) * (b + 3) * (b + 5) := by
  have h1 : b * (a - 1) ≤ a * (b - 1) := mul_pred_mono ha hab
  have h2 : (b + 2) * (a + 1) ≤ (a + 2) * (b + 1) := by nlinarith only [hab]
  have h3 : (b + 4) * (a + 3) ≤ (a + 4) * (b + 3) := by nlinarith only [hab]
  have h4 : (b + 6) * (a + 5) ≤ (a + 6) * (b + 5) := by nlinarith only [hab]
  have hmul : b * (b + 2) * (b + 4) * (b + 6) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) ≤
      a * (a + 2) * (a + 4) * (a + 6) * ((b - 1) * (b + 1) * (b + 3) * (b + 5)) := by
    calc b * (b + 2) * (b + 4) * (b + 6) * ((a - 1) * (a + 1) * (a + 3) * (a + 5))
        = (b * (a - 1)) * ((b + 2) * (a + 1)) * ((b + 4) * (a + 3)) * ((b + 6) * (a + 5)) := by ring
      _ ≤ (a * (b - 1)) * ((a + 2) * (b + 1)) * ((a + 4) * (b + 3)) * ((a + 6) * (b + 5)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = a * (a + 2) * (a + 4) * (a + 6) * ((b - 1) * (b + 1) * (b + 3) * (b + 5)) := by ring
  have hstep : S * b * (b + 2) * (b + 4) * (b + 6) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) ≤
      2 * M * (b - 1) * (b + 1) * (b + 3) * (b + 5) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by
    calc S * b * (b + 2) * (b + 4) * (b + 6) * ((a - 1) * (a + 1) * (a + 3) * (a + 5))
        = S * (b * (b + 2) * (b + 4) * (b + 6) * ((a - 1) * (a + 1) * (a + 3) * (a + 5))) := by ring
      _ ≤ S * (a * (a + 2) * (a + 4) * (a + 6) * ((b - 1) * (b + 1) * (b + 3) * (b + 5))) :=
          Nat.mul_le_mul_left S hmul
      _ = (S * a * (a + 2) * (a + 4) * (a + 6)) * ((b - 1) * (b + 1) * (b + 3) * (b + 5)) := by ring
      _ ≤ (2 * M * (a - 1) * (a + 1) * (a + 3) * (a + 5)) * ((b - 1) * (b + 1) * (b + 3) * (b + 5)) :=
          Nat.mul_le_mul_right _ hle
      _ = 2 * M * (b - 1) * (b + 1) * (b + 3) * (b + 5) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by ring
  have hpos : 0 < (a - 1) * (a + 1) * (a + 3) * (a + 5) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  exact Nat.le_of_mul_le_mul_right hstep hpos

/- ### Part 3: Certified 75-prime table on [59, 467] -/

private def primes59_467 : List ℕ := [
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467
]

private def oddSmallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19]

private lemma oddSmallPrimes_gt1 : ∀ d ∈ oddSmallPrimes, 1 < d := by decide

private def hasOddSmallDiv (n : ℕ) : Bool :=
  oddSmallPrimes.any (fun d => decide (d < n ∧ n % d = 0))

private lemma not_prime_of_hasOddSmallDiv {n : ℕ} (h : hasOddSmallDiv n = true) : ¬ n.Prime := by
  intro hp
  unfold hasOddSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd_mem, hd_ok⟩ := h
  rw [decide_eq_true_eq] at hd_ok
  exact prime_mod_ne_zero_of_lt hp (oddSmallPrimes_gt1 d hd_mem) hd_ok.1 hd_ok.2

private def checkPrimesOddStep : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ps => some ps
  | k + 1, n, [] =>
    if hasOddSmallDiv n then checkPrimesOddStep k (n + 2) [] else none
  | k + 1, n, p :: ps =>
    if n == p then checkPrimesOddStep k (n + 2) ps
    else if hasOddSmallDiv n then checkPrimesOddStep k (n + 2) (p :: ps)
    else none

private def checkPrimesOddBlocks : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | b + 1, n, ps =>
    match checkPrimesOddStep 70 n ps with
    | none => false
    | some ps' => checkPrimesOddBlocks b (n + 140) ps'

private lemma checkPrimesOddStep_sound :
    ∀ (k n : ℕ) (ps ps' : List ℕ),
      checkPrimesOddStep k n ps = some ps' →
      (∀ x ∈ ps', x ∈ ps) ∧
      (∀ q : ℕ, q.Prime → Odd q → Odd n → n ≤ q → q < n + 2 * k → q ∈ ps)
  | 0, _, ps, ps', h => by
    simp only [checkPrimesOddStep, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hx => hx, fun _ _ _ _ _ hlt => by omega⟩
  | k + 1, n, [], ps', h => by
    unfold checkPrimesOddStep at h
    by_cases hsd : hasOddSmallDiv n = true
    · rw [if_pos hsd] at h
      obtain ⟨hsub, hcov⟩ := checkPrimesOddStep_sound k (n + 2) [] ps' h
      refine ⟨hsub, fun q hq hqo hno hle hlt => ?_⟩
      by_cases hqn : q = n
      · subst hqn; exact absurd hq (not_prime_of_hasOddSmallDiv hsd)
      · have hle2 : n + 2 ≤ q := by rcases hqo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩; omega
        have hno2 : Odd (n + 2) := by rcases hno with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
        exact hcov q hq hqo hno2 hle2 (by omega)
    · rw [if_neg hsd] at h; cases h
  | k + 1, n, p :: ps, ps', h => by
    unfold checkPrimesOddStep at h
    by_cases hnp : n = p
    · subst hnp
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨hsub, hcov⟩ := checkPrimesOddStep_sound k (n + 2) ps ps' h
      refine ⟨fun x hx => List.mem_cons_of_mem n (hsub x hx), fun q hq hqo hno hle hlt => ?_⟩
      by_cases hqn : q = n
      · subst hqn; exact List.mem_cons_self ..
      · have hle2 : n + 2 ≤ q := by rcases hqo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩; omega
        have hno2 : Odd (n + 2) := by rcases hno with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
        exact List.mem_cons_of_mem n (hcov q hq hqo hno2 hle2 (by omega))
    · have hbeq : (n == p) = false := beq_false_of_ne hnp
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsd : hasOddSmallDiv n = true
      · rw [if_pos hsd] at h
        obtain ⟨hsub, hcov⟩ := checkPrimesOddStep_sound k (n + 2) (p :: ps) ps' h
        refine ⟨hsub, fun q hq hqo hno hle hlt => ?_⟩
        by_cases hqn : q = n
        · subst hqn; exact absurd hq (not_prime_of_hasOddSmallDiv hsd)
        · have hle2 : n + 2 ≤ q := by rcases hqo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩; omega
          have hno2 : Odd (n + 2) := by rcases hno with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
          exact hcov q hq hqo hno2 hle2 (by omega)
      · rw [if_neg hsd] at h; cases h

private lemma checkPrimesOddBlocks_sound :
    ∀ (b n : ℕ) (ps : List ℕ),
      checkPrimesOddBlocks b n ps = true →
      ∀ q : ℕ, q.Prime → Odd q → Odd n → n ≤ q → q < n + b * 140 → q ∈ ps
  | 0, _, _, _, _, _, _, _, _, hlt => by omega
  | b + 1, n, ps, hchk, q, hq, hqo, hno, hle, hlt => by
    unfold checkPrimesOddBlocks at hchk
    cases hst : checkPrimesOddStep 70 n ps with
    | none => rw [hst] at hchk; exact Bool.noConfusion hchk
    | some ps' =>
      rw [hst] at hchk
      obtain ⟨hsub, hcov⟩ := checkPrimesOddStep_sound 70 n ps ps' hst
      by_cases hq_in : q < n + 140
      · exact hcov q hq hqo hno hle (by omega)
      · have hno2 : Odd (n + 140) := by rcases hno with ⟨c, rfl⟩; exact ⟨c + 70, by omega⟩
        exact hsub q (checkPrimesOddBlocks_sound b (n + 140) ps' hchk q hq hqo hno2 (by omega) (by omega))

private def checkSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkSorted (b :: rest)

private lemma checkSorted_sound : ∀ L : List ℕ, checkSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold checkSorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := checkSorted_sound (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hx')

private lemma primes59_467_complete_chk :
    checkPrimesOddBlocks 3 59 primes59_467 = true := by decide +kernel

private lemma primes59_467_sorted_chk :
    checkSorted primes59_467 = true := by decide +kernel

private lemma primes59_467_bounds_chk :
    primes59_467.all (fun q => decide (59 ≤ q ∧ q ≤ 478)) = true := by decide +kernel

private lemma primes59_467_mem_or_big {q : ℕ} (hq : q.Prime) (hqo : Odd q) (hq59 : 59 ≤ q) :
    q ∈ primes59_467 ∨ 479 ≤ q := by
  by_cases hlt : q < 479
  · exact Or.inl (checkPrimesOddBlocks_sound 3 59 primes59_467
      primes59_467_complete_chk q hq hqo ⟨29, by omega⟩ hq59 (by omega))
  · exact Or.inr (by omega)

/- ### Part 4: Four-tail kernel sieve eliminating Delta in {2, 10} -/

private def checkM8 (M8 S8 p3 : ℕ) : Bool :=
  let den := 2 * M8 - S8
  let okA1_2 :=
    S8 % 5 == 0 || S8 ≤ 2 || (S8 - 2) % den != 0 ||
    let p4 := (S8 - 2) / den
    p4 < p3 + 2 || M8 * p4 ≥ LIMIT
  let okA1_10 :=
    S8 ≤ 10 || (S8 - 10) % den != 0 ||
    let p4 := (S8 - 10) / den
    p4 < p3 + 2 || M8 * p4 ≥ LIMIT
  let p4 := S8 / den + 1
  let okA24 :=
    p4 < p3 + 2 ||
    ([2, 3, 4] : List ℕ).all fun a4 =>
      M8 * p4 ^ a4 ≥ LIMIT ||
      (let n := M8 * p4 ^ a4
       let sn := S8 * sigmaPE p4 a4
       sn != 2 * n + 2 && sn != 2 * n + 10)
  okA1_2 && okA1_10 && okA24

private lemma checkM8_sound {M8 S8 p3 p4 a4 : ℕ}
    (hchk : checkM8 M8 S8 p3 = true)
    (hdef : S8 < 2 * M8)
    (hp3_p4 : p3 + 2 ≤ p4)
    (ha4_1 : 1 ≤ a4) (ha4_4 : a4 ≤ 4)
    (hn_lt : M8 * p4 ^ a4 < LIMIT)
    (hdelta : (S8 * sigmaPE p4 a4 = 2 * (M8 * p4 ^ a4) + 2 ∧ S8 % 5 ≠ 0) ∨
              S8 * sigmaPE p4 a4 = 2 * (M8 * p4 ^ a4) + 10)
    (hdef_p4 : 2 ≤ a4 → S8 * (p4 + 1) < 2 * (M8 * p4)) : False := by
  unfold checkM8 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hok2, hok10⟩, hokA24⟩
  set den := 2 * M8 - S8
  have hden_pos : 0 < den := by omega
  by_cases ha4_eq1 : a4 = 1
  · subst ha4_eq1
    have hsp4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]
    rw [pow_one] at hn_lt; rw [pow_one, hsp4] at hdelta
    rcases hdelta with ⟨h2, h5⟩ | h10
    · have hS8_eq : S8 = den * p4 + 2 := by
        have h1 : S8 * p4 + S8 = 2 * M8 * p4 + 2 := by linarith only [h2]
        have h2m : 2 * M8 = S8 + den := by omega
        nlinarith only [h1, h2m]
      have hS8_gt2 : 2 < S8 := by
        have : 1 ≤ den * p4 := Nat.mul_pos hden_pos (by omega)
        omega
      have hdiv : S8 - 2 = den * p4 := by omega
      have hmod0 : (S8 - 2) % den = 0 := by rw [hdiv, mul_comm]; exact Nat.mul_mod_left p4 den
      have hquot : (S8 - 2) / den = p4 := by rw [hdiv]; exact Nat.mul_div_right p4 hden_pos
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok2
      rcases hok2 with ((h5' | hle2) | hne0) | (hlt | hge)
      · exact h5 h5'
      · omega
      · exact hne0 hmod0
      · rw [hquot] at hlt; omega
      · rw [hquot] at hge; omega
    · have hS8_eq : S8 = den * p4 + 10 := by
        have h1 : S8 * p4 + S8 = 2 * M8 * p4 + 10 := by linarith only [h10]
        have h2m : 2 * M8 = S8 + den := by omega
        nlinarith only [h1, h2m]
      have hS8_gt10 : 10 < S8 := by
        have : 1 ≤ den * p4 := Nat.mul_pos hden_pos (by omega)
        omega
      have hdiv : S8 - 10 = den * p4 := by omega
      have hmod0 : (S8 - 10) % den = 0 := by rw [hdiv, mul_comm]; exact Nat.mul_mod_left p4 den
      have hquot : (S8 - 10) / den = p4 := by rw [hdiv]; exact Nat.mul_div_right p4 hden_pos
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hok10
      rcases hok10 with (hle10 | hne0) | (hlt | hge)
      · omega
      · exact hne0 hmod0
      · rw [hquot] at hlt; omega
      · rw [hquot] at hge; omega
  · have ha4_ge2 : 2 ≤ a4 := by omega
    have hdef1 := hdef_p4 ha4_ge2
    have hS8_lt_den_p4 : S8 < den * p4 := by
      have : 2 * M8 = S8 + den := by omega
      nlinarith only [hdef1, this]
    have hq_lo : S8 / den + 1 ≤ p4 := by
      have hdm : den * (S8 / den) ≤ S8 := Nat.mul_div_le S8 den
      have : den * (S8 / den) < den * p4 := lt_of_le_of_lt hdm hS8_lt_den_p4
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hAb : 2 * (M8 * p4 ^ a4) < S8 * sigmaPE p4 a4 := by
      rcases hdelta with ⟨h2, _⟩ | h10 <;> omega
    have hsig_lt : sigmaPE p4 a4 * (p4 - 1) < p4 ^ a4 * p4 :=
      sigmaPE_lt_inf (by omega) a4
    have hmul_ab : 2 * M8 * (p4 - 1) * p4 ^ a4 < S8 * p4 * p4 ^ a4 := by
      calc 2 * M8 * (p4 - 1) * p4 ^ a4
          = 2 * (M8 * p4 ^ a4) * (p4 - 1) := by ring
        _ < (S8 * sigmaPE p4 a4) * (p4 - 1) := Nat.mul_lt_mul_of_pos_right hAb (by omega)
        _ = S8 * (sigmaPE p4 a4 * (p4 - 1)) := by ring
        _ ≤ S8 * (p4 ^ a4 * p4) := Nat.mul_le_mul_left S8 (le_of_lt hsig_lt)
        _ = S8 * p4 * p4 ^ a4 := by ring
    have hab1 : 2 * M8 * (p4 - 1) < S8 * p4 := Nat.lt_of_mul_lt_mul_right hmul_ab
    have hden_pred_lt : den * (p4 - 1) < S8 := by
      have h2m : 2 * M8 = S8 + den := by omega
      have hp4_1 : 1 ≤ p4 := by omega
      zify [hp4_1] at hab1 ⊢
      nlinarith only [hab1, h2m]
    have hq_hi : p4 ≤ S8 / den + 1 := by
      have hdm : S8 < den * (S8 / den + 1) := by
        have h1 := Nat.div_add_mod S8 den
        have h2 := Nat.mod_lt S8 hden_pos
        nlinarith only [h1, h2]
      have : den * (p4 - 1) < den * (S8 / den + 1) := lt_trans hden_pred_lt hdm
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hp4_eq : p4 = S8 / den + 1 := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hokA24
    rcases hokA24 with hlt | hall
    · rw [← hp4_eq] at hlt; omega
    · have hcase := hall a4 (mem_2_4 ha4_ge2 ha4_4)
      simp only [Bool.and_eq_true, bne_iff_ne] at hcase
      rcases hcase with hge | ⟨hne2, hne10⟩
      · rw [← hp4_eq] at hge; omega
      · rw [← hp4_eq] at hne2 hne10
        rcases hdelta with ⟨h2, _⟩ | h10
        · exact hne2 h2
        · exact hne10 h10

private def checkM8Step (M8 S8 p1 p2 p3 : ℕ) : Bool :=
  if M8 * (p3 + 2) ≥ LIMIT then true
  else if S8 ≥ 2 * M8 then true
  else if S8 % 3 == 0 || S8 % 25 == 0 || S8 % 13 == 0 || S8 % 19 == 0 ||
          S8 % 53 == 0 || S8 % p1 == 0 || S8 % p2 == 0 || S8 % p3 == 0 then true
  else checkM8 M8 S8 p3

private def checkA3 (M7 S7 p1 p2 p3 : ℕ) : Bool :=
  ([1, 2, 3, 4] : List ℕ).all fun a3 =>
    checkM8Step (M7 * p3 ^ a3) (S7 * sigmaPE p3 a3) p1 p2 p3

private def checkP3List (M7 S7 p1 p2 : ℕ) : List ℕ → Bool
  | [] =>
    decide (M7 * 479 * 481 ≥ LIMIT) ||
    decide (S7 * 479 * 481 ≤ 2 * M7 * 478 * 480)
  | p3 :: rest =>
    if M7 * p3 * (p3 + 2) ≥ LIMIT then true
    else if S7 * p3 * (p3 + 2) ≤ 2 * M7 * (p3 - 1) * (p3 + 1) then true
    else checkA3 M7 S7 p1 p2 p3 && checkP3List M7 S7 p1 p2 rest

private lemma checkP3List_sound (M7 S7 p1 p2 : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ q ∈ L, 59 ≤ q) → (∀ q ∈ L, q ≤ 478) →
      checkP3List M7 S7 p1 p2 L = true →
      ∀ p3 : ℕ, (p3 ∈ L ∨ 479 ≤ p3) →
        M7 * p3 * (p3 + 2) < LIMIT →
        2 * M7 * (p3 - 1) * (p3 + 1) < S7 * p3 * (p3 + 2) →
        checkA3 M7 S7 p1 p2 p3 = true
  | [], _, _, _, hchk, p3, hp3_mb, hsz, hab => by
    have hp3_big : 479 ≤ p3 := by
      rcases hp3_mb with hmem | hbig
      · simp at hmem
      · exact hbig
    unfold checkP3List at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsz_ge | hab_le
    · have : M7 * 479 * 481 ≤ M7 * p3 * (p3 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M7 hp3_big) (by omega)
      omega
    · have := ab2_mono (M := M7) (S := S7) (by decide : 2 ≤ 479) hp3_big hab_le
      omega
  | q :: rest, hS, hGe, hLe, hchk, p3, hp3_mb, hsz, hab => by
    rw [List.pairwise_cons] at hS
    have hq_ge : 59 ≤ q := hGe q (List.mem_cons_self ..)
    have hq_le : q ≤ 478 := hLe q (List.mem_cons_self ..)
    have hq_le_p3 : q ≤ p3 := by
      rcases hp3_mb with hmem | hbig
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (hS.1 p3 hrest)
      · omega
    unfold checkP3List at hchk
    split_ifs at hchk with hsz_q hab_q
    · have : M7 * q * (q + 2) ≤ M7 * p3 * (p3 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M7 hq_le_p3) (by omega)
      omega
    · have := ab2_mono (M := M7) (S := S7) (by omega : 2 ≤ q) hq_le_p3 hab_q
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hqp3 : p3 = q
      · subst hqp3; exact hchk.1
      · have hp3_mb' : p3 ∈ rest ∨ 479 ≤ p3 := by
          rcases hp3_mb with hmem | hbig
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hqp3
            · exact Or.inl hrest
          · exact Or.inr hbig
        exact checkP3List_sound M7 S7 p1 p2 rest hS.2
          (fun x hx => hGe x (List.mem_cons_of_mem q hx))
          (fun x hx => hLe x (List.mem_cons_of_mem q hx))
          hchk.2 p3 hp3_mb' hsz hab

private def checkM7Step (M7 S7 p1 p2 : ℕ) (rest : List ℕ) : Bool :=
  if M7 * (p2 + 2) * (p2 + 4) ≥ LIMIT then true
  else if S7 ≥ 2 * M7 then true
  else if S7 % 3 == 0 || S7 % 25 == 0 || S7 % 13 == 0 || S7 % 19 == 0 ||
          S7 % 53 == 0 || S7 % p1 == 0 || S7 % p2 == 0 then true
  else checkP3List M7 S7 p1 p2 rest

private def checkA2 (M6 S6 p1 p2 : ℕ) (rest : List ℕ) : Bool :=
  ([1, 2, 3, 4] : List ℕ).all fun a2 =>
    checkM7Step (M6 * p2 ^ a2) (S6 * sigmaPE p2 a2) p1 p2 rest

private def checkP2List (M6 S6 p1 : ℕ) : List ℕ → Bool
  | [] =>
    decide (M6 * 479 * 481 * 483 ≥ LIMIT) ||
    decide (S6 * 479 * 481 * 483 ≤ 2 * M6 * 478 * 480 * 482)
  | p2 :: rest =>
    if M6 * p2 * (p2 + 2) * (p2 + 4) ≥ LIMIT then true
    else if S6 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * M6 * (p2 - 1) * (p2 + 1) * (p2 + 3) then true
    else checkA2 M6 S6 p1 p2 rest && checkP2List M6 S6 p1 rest

private lemma checkP2List_sound (M6 S6 p1 : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ q ∈ L, 59 ≤ q) → (∀ q ∈ L, q ≤ 478) →
      checkP2List M6 S6 p1 L = true →
      ∀ p2 p3 : ℕ, p2 < p3 →
        (p2 ∈ L ∨ 479 ≤ p2) → (p3 ∈ L ∨ 479 ≤ p3) →
        M6 * p2 * (p2 + 2) * (p2 + 4) < LIMIT →
        2 * M6 * (p2 - 1) * (p2 + 1) * (p2 + 3) < S6 * p2 * (p2 + 2) * (p2 + 4) →
        ∃ rest, rest.Pairwise (· < ·) ∧ (∀ q ∈ rest, 59 ≤ q) ∧ (∀ q ∈ rest, q ≤ 478) ∧
          (p3 ∈ rest ∨ 479 ≤ p3) ∧ checkA2 M6 S6 p1 p2 rest = true
  | [], _, _, _, hchk, p2, _, _, hp2_mb, _, hsz, hab => by
    have hp2_big : 479 ≤ p2 := by
      rcases hp2_mb with hmem | hbig
      · simp at hmem
      · exact hbig
    unfold checkP2List at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsz_ge | hab_le
    · have : M6 * 479 * 481 * 483 ≤ M6 * p2 * (p2 + 2) * (p2 + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hp2_big) (by omega)) (by omega)
      omega
    · have := ab3_mono (M := M6) (S := S6) (by decide : 2 ≤ 479) hp2_big hab_le
      omega
  | q :: rest, hS, hGe, hLe, hchk, p2, p3, hp23, hp2_mb, hp3_mb, hsz, hab => by
    rw [List.pairwise_cons] at hS
    have hq_ge : 59 ≤ q := hGe q (List.mem_cons_self ..)
    have hq_le : q ≤ 478 := hLe q (List.mem_cons_self ..)
    have hq_le_p2 : q ≤ p2 := by
      rcases hp2_mb with hmem | hbig
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (hS.1 p2 hrest)
      · omega
    unfold checkP2List at hchk
    split_ifs at hchk with hsz_q hab_q
    · have : M6 * q * (q + 2) * (q + 4) ≤ M6 * p2 * (p2 + 2) * (p2 + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hq_le_p2) (by omega)) (by omega)
      omega
    · have := ab3_mono (M := M6) (S := S6) (by omega : 2 ≤ q) hq_le_p2 hab_q
      omega
    · simp only [Bool.and_eq_true] at hchk
      have hGe_r : ∀ x ∈ rest, 59 ≤ x := fun x hx => hGe x (List.mem_cons_of_mem q hx)
      have hLe_r : ∀ x ∈ rest, x ≤ 478 := fun x hx => hLe x (List.mem_cons_of_mem q hx)
      have hp3_mb' : p3 ∈ rest ∨ 479 ≤ p3 := by
        rcases hp3_mb with hmem | hbig
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hbig
      by_cases hqp2 : p2 = q
      · subst hqp2
        exact ⟨rest, hS.2, hGe_r, hLe_r, hp3_mb', hchk.1⟩
      · have hp2_mb' : p2 ∈ rest ∨ 479 ≤ p2 := by
          rcases hp2_mb with hmem | hbig
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hqp2
            · exact Or.inl hrest
          · exact Or.inr hbig
        exact checkP2List_sound M6 S6 p1 rest hS.2 hGe_r hLe_r hchk.2 p2 p3 hp23 hp2_mb' hp3_mb' hsz hab

private def checkM6Step (M6 S6 p1 : ℕ) (rest : List ℕ) : Bool :=
  if M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≥ LIMIT then true
  else if S6 ≥ 2 * M6 then true
  else if S6 % 3 == 0 || S6 % 25 == 0 || S6 % 13 == 0 || S6 % 19 == 0 ||
          S6 % 53 == 0 || S6 % p1 == 0 then true
  else checkP2List M6 S6 p1 rest

private def checkA1 (M5 S5 p1 : ℕ) (rest : List ℕ) : Bool :=
  ([1, 2, 3, 4] : List ℕ).all fun a1 =>
    checkM6Step (M5 * p1 ^ a1) (S5 * sigmaPE p1 a1) p1 rest

private def checkP1List (M5 S5 : ℕ) : List ℕ → Bool
  | [] =>
    decide (M5 * 479 * 481 * 483 * 485 ≥ LIMIT) ||
    decide (S5 * 479 * 481 * 483 * 485 ≤ 2 * M5 * 478 * 480 * 482 * 484)
  | p1 :: rest =>
    if M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≥ LIMIT then true
    else if S5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M5 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else checkA1 M5 S5 p1 rest && checkP1List M5 S5 rest

private lemma checkP1List_sound (M5 S5 : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ q ∈ L, 59 ≤ q) → (∀ q ∈ L, q ≤ 478) →
      checkP1List M5 S5 L = true →
      ∀ p1 p2 p3 : ℕ, p1 < p2 → p2 < p3 →
        (p1 ∈ L ∨ 479 ≤ p1) → (p2 ∈ L ∨ 479 ≤ p2) → (p3 ∈ L ∨ 479 ≤ p3) →
        M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT →
        2 * M5 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) < S5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) →
        ∃ rest, rest.Pairwise (· < ·) ∧ (∀ q ∈ rest, 59 ≤ q) ∧ (∀ q ∈ rest, q ≤ 478) ∧
          (p2 ∈ rest ∨ 479 ≤ p2) ∧ (p3 ∈ rest ∨ 479 ≤ p3) ∧ checkA1 M5 S5 p1 rest = true
  | [], _, _, _, hchk, p1, _, _, _, _, hp1_mb, _, _, hsz, hab => by
    have hp1_big : 479 ≤ p1 := by
      rcases hp1_mb with hmem | hbig
      · simp at hmem
      · exact hbig
    unfold checkP1List at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsz_ge | hab_le
    · have : M5 * 479 * 481 * 483 * 485 ≤ M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hp1_big) (by omega)) (by omega)) (by omega)
      omega
    · have := ab4_mono (M := M5) (S := S5) (by decide : 2 ≤ 479) hp1_big hab_le
      omega
  | q :: rest, hS, hGe, hLe, hchk, p1, p2, p3, hp12, hp23, hp1_mb, hp2_mb, hp3_mb, hsz, hab => by
    rw [List.pairwise_cons] at hS
    have hq_ge : 59 ≤ q := hGe q (List.mem_cons_self ..)
    have hq_le : q ≤ 478 := hLe q (List.mem_cons_self ..)
    have hq_le_p1 : q ≤ p1 := by
      rcases hp1_mb with hmem | hbig
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (hS.1 p1 hrest)
      · omega
    unfold checkP1List at hchk
    split_ifs at hchk with hsz_q hab_q
    · have : M5 * q * (q + 2) * (q + 4) * (q + 6) ≤ M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hq_le_p1) (by omega)) (by omega)) (by omega)
      omega
    · have := ab4_mono (M := M5) (S := S5) (by omega : 2 ≤ q) hq_le_p1 hab_q
      omega
    · simp only [Bool.and_eq_true] at hchk
      have hGe_r : ∀ x ∈ rest, 59 ≤ x := fun x hx => hGe x (List.mem_cons_of_mem q hx)
      have hLe_r : ∀ x ∈ rest, x ≤ 478 := fun x hx => hLe x (List.mem_cons_of_mem q hx)
      have hp2_mb' : p2 ∈ rest ∨ 479 ≤ p2 := by
        rcases hp2_mb with hmem | hbig
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hbig
      have hp3_mb' : p3 ∈ rest ∨ 479 ≤ p3 := by
        rcases hp3_mb with hmem | hbig
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hbig
      by_cases hqp1 : p1 = q
      · subst hqp1
        exact ⟨rest, hS.2, hGe_r, hLe_r, hp2_mb', hp3_mb', hchk.1⟩
      · have hp1_mb' : p1 ∈ rest ∨ 479 ≤ p1 := by
          rcases hp1_mb with hmem | hbig
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hqp1
            · exact Or.inl hrest
          · exact Or.inr hbig
        exact checkP1List_sound M5 S5 rest hS.2 hGe_r hLe_r hchk.2 p1 p2 p3 hp12 hp23 hp1_mb' hp2_mb' hp3_mb' hsz hab

private def checkM5Step (M5 S5 : ℕ) : Bool :=
  if M5 * 59 * 61 * 67 * 71 ≥ LIMIT then true
  else if S5 ≥ 2 * M5 then true
  else if S5 % 3 == 0 || S5 % 25 == 0 || S5 % 13 == 0 ||
          S5 % 19 == 0 || S5 % 53 == 0 then true
  else checkP1List M5 S5 primes59_467

private def checkAllM5 : Bool :=
  ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).all fun e5 =>
  ([1, 2, 3, 4, 5, 6] : List ℕ).all fun e13 =>
  ([1, 2, 3, 4, 5] : List ℕ).all fun e19 =>
  ([2, 3, 4, 5] : List ℕ).all fun e53 =>
    checkM5Step (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53)
      (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53)

private lemma ok_all_m5 : checkAllM5 = true := by decide +kernel

/- ### Part 5: Modular lemmas and main proof of H3 -/

private lemma cover_M8_aux {e5 e13 e19 e53 p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he19_lo : 1 ≤ e19) (he53_lo : 1 ≤ e53)
    (hp1_59 : 59 ≤ p1) (hp2_61 : 61 ≤ p2) (hp3_67 : 67 ≤ p3)
    (hp1_lt_p2 : p1 < p2) (hp2_lt_p3 : p2 < p3) (hp3_lt_p4 : p3 < p4)
    (hp1_pr : p1.Prime) (hp2_pr : p2.Prime) (hp3_pr : p3.Prime)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3) (ha4_pos : 0 < a4)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT) :
    let M8 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    ∃ U8 : ℕ, 18525 * U8 = 16182 * M8 ∧ 236750407725 ≤ M8 ∧
      (∀ t, 13 ≤ t → t ≤ U8 → ∃ T ⊆ M8.properDivisors, ∑ d ∈ T, d = t) := by
  set M4 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19
  set M5 := M4 * 53 ^ e53
  set M6 := M5 * p1 ^ a1
  set M7 := M6 * p2 ^ a2
  set M8 := M7 * p3 ^ a3
  have hn_M8 : n = M8 * p4 ^ a4 := by rw [hn_eq]
  have hM4_ge : 18525 ≤ M4 := by
    dsimp only [M4]
    have h5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_lo
    have h13 : 13 ≤ 13 ^ e13 := le_self_pow₀ (by decide) (by omega)
    have h19 : 19 ≤ 19 ^ e19 := le_self_pow₀ (by decide) (by omega)
    calc 18525 = 3 * 5 ^ 2 * 13 * 19 := by norm_num
      _ ≤ 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h13) h19
  have hM5_ge : 981825 ≤ M5 := by
    dsimp only [M5]
    have h53 : 53 ≤ 53 ^ e53 := le_self_pow₀ (by decide) (by omega)
    calc 981825 = 18525 * 53 := by norm_num
      _ ≤ M4 * 53 ^ e53 := Nat.mul_le_mul hM4_ge h53
  have hM6_ge : 57927675 ≤ M6 := by
    dsimp only [M6]
    have hp1 : 59 ≤ p1 ^ a1 := le_trans hp1_59 (le_self_pow₀ (by omega) ha1_pos.ne')
    calc 57927675 = 981825 * 59 := by norm_num
      _ ≤ M5 * p1 ^ a1 := Nat.mul_le_mul hM5_ge hp1
  have hM7_ge : 3533588175 ≤ M7 := by
    dsimp only [M7]
    have hp2 : 61 ≤ p2 ^ a2 := le_trans hp2_61 (le_self_pow₀ (by omega) ha2_pos.ne')
    calc 3533588175 = 57927675 * 61 := by norm_num
      _ ≤ M6 * p2 ^ a2 := Nat.mul_le_mul hM6_ge hp2
  have hM8_ge : 236750407725 ≤ M8 := by
    dsimp only [M8]
    have hp3 : 67 ≤ p3 ^ a3 := le_trans hp3_67 (le_self_pow₀ (by omega) ha3_pos.ne')
    calc 236750407725 = 3533588175 * 67 := by norm_num
      _ ≤ M7 * p3 ^ a3 := Nat.mul_le_mul hM7_ge hp3
  set U4 := 16182 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1)
  have hU4_eq : 18525 * U4 = 16182 * M4 := by
    dsimp only [U4, M4]
    have h5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      conv_rhs => rw [show e13 = (e13 - 1) + 1 by omega, pow_succ, mul_comm]
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      conv_rhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ, mul_comm]
    calc 18525 * (16182 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 19 ^ (e19 - 1))
        = 16182 * (3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e13 - 1)) * (19 * 19 ^ (e19 - 1))) := by ring
      _ = 16182 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19) := by rw [h5, h13, h19]
  have hU4_ge : 16182 ≤ U4 := by nlinarith only [hU4_eq, hM4_ge]
  have hcov4 : ∀ t, 13 ≤ t → t ≤ U4 → ∃ T ⊆ M4.properDivisors, ∑ d ∈ T, d = t :=
    cover_M4 e5 e13 e19 he5_lo he13_lo he19_lo
  -- Lift 53^e53
  set U5 := U4 * 53 ^ e53
  have hU5_eq : 18525 * U5 = 16182 * M5 := by
    dsimp only [U5, M5]; linarith only [congrArg (· * 53 ^ e53) hU4_eq]
  have hU5_ge : 857646 ≤ U5 := by nlinarith only [hU5_eq, hM5_ge]
  have hcov5 : ∀ t, 13 ≤ t → t ≤ U5 → ∃ T ⊆ M5.properDivisors, ∑ d ∈ T, d = t := by
    have h53_ndvd : ¬ 53 ∣ M4 := by
      dsimp only [M4]
      have hpr : Nat.Prime 53 := by decide
      refine prime_not_dvd_mul hpr (prime_not_dvd_mul hpr
        (prime_not_dvd_mul hpr (by decide) (prime_not_dvd_pow_of_lt hpr (by decide) (by decide)))
        (prime_not_dvd_pow_of_lt hpr (by decide) (by decide)))
        (prime_not_dvd_pow_of_lt hpr (by decide) (by decide))
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM4_ge) (by decide) he53_lo (by decide)
      h53_ndvd (by linarith only [hU4_ge]) hcov4
  -- Lift p1^a1
  have hp1_le_cap : p1 ≤ 5649 := by
    by_contra hgt; push Not at hgt
    have hp1_pow : p1 ≤ p1 ^ a1 := le_self_pow₀ (by linarith only [hp1_59]) ha1_pos.ne'
    have hp2_pow : p1 ≤ p2 ^ a2 := le_trans (le_of_lt hp1_lt_p2) (le_self_pow₀ (by linarith only [hp2_61]) ha2_pos.ne')
    have hp3_pow : p1 ≤ p3 ^ a3 := le_trans (le_of_lt (lt_trans hp1_lt_p2 hp2_lt_p3)) (le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne')
    have hp4_pow : p1 ≤ p4 ^ a4 := le_trans (le_of_lt (lt_trans (lt_trans hp1_lt_p2 hp2_lt_p3) hp3_lt_p4)) (le_self_pow₀ (by linarith only [hp3_67, hp3_lt_p4]) ha4_pos.ne')
    have hlb : 981825 * 5650 ^ 4 ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7, M6]
      have h1 : 5650 ≤ p1 ^ a1 := le_trans hgt hp1_pow
      have h2 : 5650 ≤ p2 ^ a2 := le_trans hgt hp2_pow
      have h3 : 5650 ≤ p3 ^ a3 := le_trans hgt hp3_pow
      have h4 : 5650 ≤ p4 ^ a4 := le_trans hgt hp4_pow
      calc 981825 * 5650 ^ 4 = 981825 * 5650 * 5650 * 5650 * 5650 := by ring
        _ ≤ M5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) h3) h4
    have : LIMIT ≤ 981825 * 5650 ^ 4 := by norm_num [LIMIT]
    linarith only [hn_lt, hlb, this]
  set U6 := U5 * p1 ^ a1
  have hU6_eq : 18525 * U6 = 16182 * M6 := by
    dsimp only [U6, M6]; linarith only [congrArg (· * p1 ^ a1) hU5_eq]
  have hU6_ge : 50601114 ≤ U6 := by nlinarith only [hU6_eq, hM6_ge]
  have hcov6 : ∀ t, 13 ≤ t → t ≤ U6 → ∃ T ⊆ M6.properDivisors, ∑ d ∈ T, d = t := by
    have hp1_ndvd : ¬ p1 ∣ M5 := by
      dsimp only [M5, M4]
      refine prime_not_dvd_mul hp1_pr (prime_not_dvd_mul hp1_pr (prime_not_dvd_mul hp1_pr
        (prime_not_dvd_mul hp1_pr
          (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp1_59, this])
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_59])))
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_59])))
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_59])))
        (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_59]))
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM5_ge) (by linarith only [hp1_59]) ha1_pos
      (by decide) hp1_ndvd (by linarith only [hp1_le_cap, hU5_ge]) hcov5
  -- Lift p2^a2
  have hp2_le_cap : p2 ≤ 25844 := by
    by_contra hgt; push Not at hgt
    have hp2_pow : p2 ≤ p2 ^ a2 := le_self_pow₀ (by linarith only [hp2_61]) ha2_pos.ne'
    have hp3_pow : p2 ≤ p3 ^ a3 := le_trans (le_of_lt hp2_lt_p3) (le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne')
    have hp4_pow : p2 ≤ p4 ^ a4 := le_trans (le_of_lt (lt_trans hp2_lt_p3 hp3_lt_p4)) (le_self_pow₀ (by linarith only [hp3_67, hp3_lt_p4]) ha4_pos.ne')
    have hlb : 57927675 * 25845 ^ 3 ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7]
      have h2 : 25845 ≤ p2 ^ a2 := le_trans hgt hp2_pow
      have h3 : 25845 ≤ p3 ^ a3 := le_trans hgt hp3_pow
      have h4 : 25845 ≤ p4 ^ a4 := le_trans hgt hp4_pow
      calc 57927675 * 25845 ^ 3 = 57927675 * 25845 * 25845 * 25845 := by ring
        _ ≤ M6 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM6_ge h2) h3) h4
    have : LIMIT ≤ 57927675 * 25845 ^ 3 := by norm_num [LIMIT]
    linarith only [hn_lt, hlb, this]
  set U7 := U6 * p2 ^ a2
  have hU7_eq : 18525 * U7 = 16182 * M7 := by
    dsimp only [U7, M7]; linarith only [congrArg (· * p2 ^ a2) hU6_eq]
  have hU7_ge : 3086667954 ≤ U7 := by nlinarith only [hU7_eq, hM7_ge]
  have hcov7 : ∀ t, 13 ≤ t → t ≤ U7 → ∃ T ⊆ M7.properDivisors, ∑ d ∈ T, d = t := by
    have hp2_ndvd : ¬ p2 ∣ M6 := by
      dsimp only [M6, M5, M4]
      refine prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr
        (prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr
          (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp2_61, this])
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_61])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_61])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_61])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_61])))
        (prime_not_dvd_pow_of_lt hp2_pr hp1_pr hp1_lt_p2)
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM6_ge) (by linarith only [hp2_61]) ha2_pos
      (by decide) hp2_ndvd (by linarith only [hp2_le_cap, hU6_ge]) hcov6
  -- Lift p3^a3
  have hp3_le_cap : p3 ≤ 531975 := by
    by_contra hgt; push Not at hgt
    have hp3_pow : p3 ≤ p3 ^ a3 := le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne'
    have hp4_pow : p3 ≤ p4 ^ a4 := le_trans (le_of_lt hp3_lt_p4) (le_self_pow₀ (by linarith only [hp3_67, hp3_lt_p4]) ha4_pos.ne')
    have hlb : 3533588175 * 531976 ^ 2 ≤ n := by
      rw [hn_M8]; dsimp only [M8]
      have h3 : 531976 ≤ p3 ^ a3 := le_trans hgt hp3_pow
      have h4 : 531976 ≤ p4 ^ a4 := le_trans hgt hp4_pow
      calc 3533588175 * 531976 ^ 2 = 3533588175 * 531976 * 531976 := by ring
        _ ≤ M7 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul hM7_ge h3) h4
    have : LIMIT ≤ 3533588175 * 531976 ^ 2 := by norm_num [LIMIT]
    linarith only [hn_lt, hlb, this]
  set U8 := U7 * p3 ^ a3
  have hU8_eq : 18525 * U8 = 16182 * M8 := by
    dsimp only [U8, M8]; linarith only [congrArg (· * p3 ^ a3) hU7_eq]
  have hcov8 : ∀ t, 13 ≤ t → t ≤ U8 → ∃ T ⊆ M8.properDivisors, ∑ d ∈ T, d = t := by
    have hp3_ndvd : ¬ p3 ∣ M7 := by
      dsimp only [M7, M6, M5, M4]
      refine prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr
        (prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr
          (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp3_67, this])
          (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_67])))
          (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_67])))
          (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_67])))
          (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_67])))
          (prime_not_dvd_pow_of_lt hp3_pr hp1_pr (lt_trans hp1_lt_p2 hp2_lt_p3)))
        (prime_not_dvd_pow_of_lt hp3_pr hp2_pr hp2_lt_p3)
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM7_ge) (by linarith only [hp3_67]) ha3_pos
      (by decide) hp3_ndvd (by linarith only [hp3_le_cap, hU7_ge]) hcov7
  exact ⟨U8, hU8_eq, hM8_ge, hcov8⟩

private lemma delta_lt_13 {e5 e13 e19 e53 p1 a1 p2 a2 p3 a3 p4 a4 n S : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he19_lo : 1 ≤ e19) (he53_lo : 1 ≤ e53)
    (hp1_59 : 59 ≤ p1) (hp2_61 : 61 ≤ p2) (hp3_67 : 67 ≤ p3) (hp4_71 : 71 ≤ p4)
    (hp1_lt_p2 : p1 < p2) (hp2_lt_p3 : p2 < p3) (hp3_lt_p4 : p3 < p4)
    (hp1_pr : p1.Prime) (hp2_pr : p2.Prime) (hp3_pr : p3.Prime) (hp4_pr : p4.Prime)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3) (ha4_pos : 0 < a4)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hS_eq : S = ∑ d ∈ n.divisors, d)
    (hS_prod : S = 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hn_lt : n < LIMIT) (hAb : 2 * n < S) (hNotPseudo : ¬ n.Pseudoperfect)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    S - 2 * n < 13 := by
  set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set S8 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hn_M8 : n = M8 * p4 ^ a4 := by rw [hn_eq]
  have hS_S8 : S = S8 * sigmaPE p4 a4 := by rw [hS_prod]
  obtain ⟨U8, hU8_eq, hM8_ge, hcov8⟩ :=
    cover_M8_aux he5_lo he13_lo he19_lo he53_lo hp1_59 hp2_61 hp3_67 hp1_lt_p2 hp2_lt_p3 hp3_lt_p4
      hp1_pr hp2_pr hp3_pr ha1_pos ha2_pos ha3_pos ha4_pos hn_eq hn_lt
  change 18525 * U8 = 16182 * M8 at hU8_eq
  change 236750407725 ≤ M8 at hM8_ge
  change ∀ t, 13 ≤ t → t ≤ U8 → ∃ T ⊆ M8.properDivisors, ∑ d ∈ T, d = t at hcov8
  have hM8_pos : 0 < M8 := lt_of_lt_of_le (by norm_num) hM8_ge
  have hp4_pos : 0 < p4 := lt_of_lt_of_le (by decide) hp4_71
  have hp4_ge2 : 2 ≤ p4 := le_trans (by decide) hp4_71
  have hp4_eq : p4 = (p4 - 1) + 1 := by omega
  have hp4_sub : 70 ≤ p4 - 1 := by omega
  have hn_pos : 0 < n := by rw [hn_M8]; exact Nat.mul_pos hM8_pos (pow_pos hp4_pos a4)
  have hU8_lift : 13 + p4 * 13 ≤ U8 + 1 := by
    have hM8_p4_lt : M8 * p4 < 10 ^ 21 := by
      have : M8 * p4 ≤ n := by
        rw [hn_M8]; exact Nat.mul_le_mul_left M8 (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
      exact lt_of_le_of_lt this hn_lt
    have hmul : 18525 * (13 + p4 * 13) * M8 ≤ 18525 * (U8 + 1) * M8 := by
      have h1 : 18525 * (13 + p4 * 13) * M8 = 18525 * 13 * M8 + 18525 * 13 * (M8 * p4) := by ring
      have h2 : 18525 * (U8 + 1) * M8 = 16182 * M8 * M8 + 18525 * M8 := by
        calc 18525 * (U8 + 1) * M8 = (18525 * U8) * M8 + 18525 * M8 := by ring
          _ = (16182 * M8) * M8 + 18525 * M8 := by rw [hU8_eq]
          _ = 16182 * M8 * M8 + 18525 * M8 := by ring
      rw [h1, h2]
      have hpart1 : 18525 * 13 * M8 ≤ 45 * M8 * M8 := by
        calc 18525 * 13 * M8 = 240825 * M8 := by ring
          _ ≤ (45 * 236750407725) * M8 := Nat.mul_le_mul_right M8 (by norm_num)
          _ ≤ (45 * M8) * M8 := Nat.mul_le_mul_right M8 (Nat.mul_le_mul_left 45 hM8_ge)
          _ = 45 * M8 * M8 := by ring
      have hpart2 : 18525 * 13 * (M8 * p4) ≤ 16137 * M8 * M8 := by
        calc 18525 * 13 * (M8 * p4) ≤ 18525 * 13 * 10 ^ 21 :=
              Nat.mul_le_mul_left _ (le_of_lt hM8_p4_lt)
          _ ≤ 16137 * 236750407725 * 236750407725 := by norm_num
          _ ≤ 16137 * M8 * M8 := Nat.mul_le_mul (Nat.mul_le_mul_left 16137 hM8_ge) hM8_ge
      have hsum : 16137 * M8 * M8 + 45 * M8 * M8 = 16182 * M8 * M8 := by ring
      linarith only [hpart1, hpart2, hsum]
    have h2 : 18525 * (13 + p4 * 13) ≤ 18525 * (U8 + 1) :=
      Nat.le_of_mul_le_mul_right hmul hM8_pos
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  set U9 := U8 * p4 ^ a4
  have hU9_eq : 18525 * U9 = 16182 * n := by
    dsimp only [U9]; rw [hn_M8]; linarith only [congrArg (· * p4 ^ a4) hU8_eq]
  have hcov9 : ∀ t, 13 ≤ t → t ≤ U9 → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
    have hp4_ndvd : ¬ p4 ∣ M8 := by
      dsimp only [M8]
      refine prime_not_dvd_mul hp4_pr (prime_not_dvd_mul hp4_pr (prime_not_dvd_mul hp4_pr
        (prime_not_dvd_mul hp4_pr (prime_not_dvd_mul hp4_pr (prime_not_dvd_mul hp4_pr
          (prime_not_dvd_mul hp4_pr
            (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp4_71, this])
            (prime_not_dvd_pow_of_lt hp4_pr (by decide) (by linarith only [hp4_71])))
            (prime_not_dvd_pow_of_lt hp4_pr (by decide) (by linarith only [hp4_71])))
            (prime_not_dvd_pow_of_lt hp4_pr (by decide) (by linarith only [hp4_71])))
            (prime_not_dvd_pow_of_lt hp4_pr (by decide) (by linarith only [hp4_71])))
          (prime_not_dvd_pow_of_lt hp4_pr hp1_pr (lt_trans (lt_trans hp1_lt_p2 hp2_lt_p3) hp3_lt_p4)))
          (prime_not_dvd_pow_of_lt hp4_pr hp2_pr (lt_trans hp2_lt_p3 hp3_lt_p4)))
        (prime_not_dvd_pow_of_lt hp4_pr hp3_pr hp3_lt_p4)
    rw [hn_M8]
    exact cover_mul_prime_pow hM8_pos hp4_ge2 ha4_pos (by decide) hp4_ndvd hU8_lift hcov8
  have hDelta_le_U9 : S - 2 * n ≤ U9 := by
    have hsig_lt : sigmaPE p4 a4 * (p4 - 1) < p4 ^ a4 * p4 := sigmaPE_lt_inf hp4_ge2 a4
    have hS_bd : S * (p4 - 1) < 2 * n * p4 := by
      rw [hS_S8, hn_M8]
      calc S8 * sigmaPE p4 a4 * (p4 - 1)
          = S8 * (sigmaPE p4 a4 * (p4 - 1)) := by ring
        _ ≤ S8 * (p4 ^ a4 * p4) := Nat.mul_le_mul_left S8 (le_of_lt hsig_lt)
        _ < (2 * M8) * (p4 ^ a4 * p4) :=
            Nat.mul_lt_mul_of_pos_right hM8_def (Nat.mul_pos (pow_pos hp4_pos a4) hp4_pos)
        _ = 2 * (M8 * p4 ^ a4) * p4 := by ring
    have hD_bd : (S - 2 * n) * (p4 - 1) < 2 * n := by
      have hS_add : S = 2 * n + (S - 2 * n) := (Nat.add_sub_of_le (le_of_lt hAb)).symm
      have h1 : (2 * n + (S - 2 * n)) * (p4 - 1) < 2 * n * ((p4 - 1) + 1) := by
        rw [← hS_add, ← hp4_eq]; exact hS_bd
      nlinarith only [h1]
    have h35 : 35 * (S - 2 * n) < n := by nlinarith only [hD_bd, hp4_sub]
    nlinarith only [h35, hU9_eq]
  by_contra hge; push Not at hge
  obtain ⟨T, hTsub, hTsum⟩ := hcov9 (S - 2 * n) hge hDelta_le_U9
  rw [hS_eq] at hAb hTsum
  exact hNotPseudo (pseudoperfect_of_complement hn_pos hAb hTsub hTsum)

private lemma size_bounds_8 {e5 e13 e19 e53 p1 a1 p2 a2 p3 a3 p4 a4 n : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he19_lo : 1 ≤ e19) (he53_ge2 : 2 ≤ e53)
    (hp1_59 : 59 ≤ p1) (hp2_61 : 61 ≤ p2) (hp3_67 : 67 ≤ p3) (hp4_71 : 71 ≤ p4)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3) (ha4_pos : 0 < a4)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT) :
    (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53) * 59 * 61 * 67 * 71 < LIMIT ∧
    e5 ≤ 10 ∧ e13 ≤ 6 ∧ e19 ≤ 5 ∧ e53 ≤ 5 ∧ a1 ≤ 4 ∧ a2 ≤ 4 ∧ a3 ≤ 4 ∧ a4 ≤ 4 := by
  set M5 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53
  have h5_lb : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_lo
  have h13_lb : 13 ≤ 13 ^ e13 := le_self_pow₀ (by decide) (by omega)
  have h19_lb : 19 ≤ 19 ^ e19 := le_self_pow₀ (by decide) (by omega)
  have h53_lb : 53 ^ 2 ≤ 53 ^ e53 := Nat.pow_le_pow_right (by decide) he53_ge2
  have hp1_lb : 59 ≤ p1 ^ a1 := le_trans hp1_59 (le_self_pow₀ (by omega) ha1_pos.ne')
  have hp2_lb : 61 ≤ p2 ^ a2 := le_trans hp2_61 (le_self_pow₀ (by omega) ha2_pos.ne')
  have hp3_lb : 67 ≤ p3 ^ a3 := le_trans hp3_67 (le_self_pow₀ (by omega) ha3_pos.ne')
  have hp4_lb : 71 ≤ p4 ^ a4 := le_trans hp4_71 (le_self_pow₀ (by omega) ha4_pos.ne')
  have hM5_tail_lt : M5 * 59 * 61 * 67 * 71 < LIMIT := by
    have : M5 * 59 * 61 * 67 * 71 ≤ n := by
      rw [hn_eq]; dsimp only [M5]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_lb) hp2_lb) hp3_lb) hp4_lb
    exact lt_of_le_of_lt this hn_lt
  have hM5_ge : 52036725 ≤ M5 := by
    dsimp only [M5]
    calc 52036725 = 3 * 5 ^ 2 * 13 * 19 * 53 ^ 2 := by norm_num
      _ ≤ 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h19_lb) h53_lb
  have he5_le10 : e5 ≤ 10 := by
    by_contra hgt; push Not at hgt
    have h5 : 5 ^ 11 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 11 * 13 * 19 * 53 ^ 2 * 59 * 61 * 67 * 71 ≤ M5 * 59 * 61 * 67 * 71 := by
      dsimp only [M5]
      exact Nat.mul_le_mul_right 71 (Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5) h13_lb) h19_lb) h53_lb))))
    have : LIMIT ≤ 3 * 5 ^ 11 * 13 * 19 * 53 ^ 2 * 59 * 61 * 67 * 71 := by norm_num [LIMIT]
    omega
  have he13_le6 : e13 ≤ 6 := by
    by_contra hgt; push Not at hgt
    have h13 : 13 ^ 7 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 ^ 7 * 19 * 53 ^ 2 * 59 * 61 * 67 * 71 ≤ M5 * 59 * 61 * 67 * 71 := by
      dsimp only [M5]
      exact Nat.mul_le_mul_right 71 (Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13) h19_lb) h53_lb))))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 ^ 7 * 19 * 53 ^ 2 * 59 * 61 * 67 * 71 := by norm_num [LIMIT]
    omega
  have he19_le5 : e19 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h19 : 19 ^ 6 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 * 19 ^ 6 * 53 ^ 2 * 59 * 61 * 67 * 71 ≤ M5 * 59 * 61 * 67 * 71 := by
      dsimp only [M5]
      exact Nat.mul_le_mul_right 71 (Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h19) h53_lb))))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 * 19 ^ 6 * 53 ^ 2 * 59 * 61 * 67 * 71 := by norm_num [LIMIT]
    omega
  have he53_le5 : e53 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h53 : 53 ^ 6 ≤ 53 ^ e53 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 * 19 * 53 ^ 6 * 59 * 61 * 67 * 71 ≤ M5 * 59 * 61 * 67 * 71 := by
      dsimp only [M5]
      exact Nat.mul_le_mul_right 71 (Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h19_lb) h53))))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 * 19 * 53 ^ 6 * 59 * 61 * 67 * 71 := by norm_num [LIMIT]
    omega
  have ha1_le4 : a1 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hp1 : 59 ^ 5 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp1_59 a1)
    have hlb : 52036725 * 59 ^ 5 * 61 * 67 * 71 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge hp1) hp2_lb) hp3_lb) hp4_lb
    have : LIMIT ≤ 52036725 * 59 ^ 5 * 61 * 67 * 71 := by norm_num [LIMIT]
    omega
  have ha2_le4 : a2 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hp2 : 61 ^ 5 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp2_61 a2)
    have hlb : 52036725 * 59 * 61 ^ 5 * 67 * 71 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge hp1_lb) hp2) hp3_lb) hp4_lb
    have : LIMIT ≤ 52036725 * 59 * 61 ^ 5 * 67 * 71 := by norm_num [LIMIT]
    omega
  have ha3_le4 : a3 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hp3 : 67 ^ 5 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp3_67 a3)
    have hlb : 52036725 * 59 * 61 * 67 ^ 5 * 71 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge hp1_lb) hp2_lb) hp3) hp4_lb
    have : LIMIT ≤ 52036725 * 59 * 61 * 67 ^ 5 * 71 := by norm_num [LIMIT]
    omega
  have ha4_le4 : a4 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hp4 : 71 ^ 5 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp4_71 a4)
    have hlb : 52036725 * 59 * 61 * 67 * 71 ^ 5 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge hp1_lb) hp2_lb) hp3_lb) hp4
    have : LIMIT ≤ 52036725 * 59 * 61 * 67 * 71 ^ 5 := by norm_num [LIMIT]
    omega
  exact ⟨hM5_tail_lt, he5_le10, he13_le6, he19_le5, he53_le5, ha1_le4, ha2_le4, ha3_le4, ha4_le4⟩

private lemma elim_delta_small {e5 e13 e19 e53 p1 a1 p2 a2 p3 a3 p4 a4 n S : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he19_lo : 1 ≤ e19) (he53_ge2 : 2 ≤ e53)
    (hp1_59 : 59 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp2_61 : 61 ≤ p2) (hp3_67 : 67 ≤ p3) (hp4_71 : 71 ≤ p4)
    (hp1_pr : p1.Prime) (hp1_odd : Odd p1) (hp2_pr : p2.Prime) (hp2_odd : Odd p2)
    (hp3_pr : p3.Prime) (hp3_odd : Odd p3)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3) (ha4_pos : 0 < a4)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hS_prod : S = 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hn_lt : n < LIMIT)
    (hDelta : S = 2 * n + 2 ∨ S = 2 * n + 10)
    (hM5_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53))
    (hM6_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 * sigmaPE p1 a1 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1))
    (hM7_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2))
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_p4 : 2 ≤ a4 →
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) : False := by
  set M5 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53
  set M6 := M5 * p1 ^ a1
  set M7 := M6 * p2 ^ a2
  set M8 := M7 * p3 ^ a3
  set S5 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53
  set S6 := S5 * sigmaPE p1 a1
  set S7 := S6 * sigmaPE p2 a2
  set S8 := S7 * sigmaPE p3 a3
  have hn_M8 : n = M8 * p4 ^ a4 := by rw [hn_eq]
  have hS_S8 : S = S8 * sigmaPE p4 a4 := by rw [hS_prod]
  have hAb : 2 * n < S := by rcases hDelta with h | h <;> omega
  obtain ⟨hM5_tail_lt, he5_le10, he13_le6, he19_le5, he53_le5, ha1_le4, ha2_le4, ha3_le4, ha4_le4⟩ :=
    size_bounds_8 he5_lo he13_lo he19_lo he53_ge2 hp1_59 hp2_61 hp3_67 hp4_71
      ha1_pos ha2_pos ha3_pos ha4_pos hn_eq hn_lt
  have hndvd_S_of : ∀ {q : ℕ}, q ∣ n → (¬ q ∣ 2) → (¬ q ∣ 10) → ¬ q ∣ S :=
    fun hqn h2 h10 => by
      rcases hDelta with h | h
      · exact not_dvd_S_of_eq hqn h h2
      · exact not_dvd_S_of_eq hqn h h10
  have hM5_dvd_n : M5 ∣ n :=
    dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ (dvd_trans ⟨p3 ^ a3, rfl⟩ ⟨p4 ^ a4, hn_M8⟩))
  have h3_ndvd_S : ¬ 3 ∣ S := by
    have hq : 3 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right 3 (5 ^ e5)) _) _) _) hM5_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h25_ndvd_S : ¬ 25 ∣ S := by
    have hq : 25 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (by omega : 2 ≤ e5)) 3) _) _) _) hM5_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h13_ndvd_S : ¬ 13 ∣ S := by
    have hq : 13 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (Nat.pos_iff_ne_zero.mp he13_lo)) _) _) _) hM5_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h19_ndvd_S : ¬ 19 ∣ S := by
    have hq : 19 ∣ n := dvd_trans (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 19 (Nat.pos_iff_ne_zero.mp he19_lo)) _) _) hM5_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h53_ndvd_S : ¬ 53 ∣ S := by
    have hq : 53 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self 53 (Nat.pos_iff_ne_zero.mp (by omega : 0 < e53))) _) hM5_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have hp1_ndvd_S : ¬ p1 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p2 ^ a2, rfl⟩ (dvd_trans ⟨p3 ^ a3, rfl⟩ ⟨p4 ^ a4, hn_M8⟩)
    have hq : p1 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self p1 ha1_pos.ne') M5) hM6_dvd_n
    exact hndvd_S_of hq
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp1_59, this])
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp1_59, this])
  have hp2_ndvd_S : ¬ p2 ∣ S := by
    have hM7_dvd_n : M7 ∣ n := dvd_trans ⟨p3 ^ a3, rfl⟩ ⟨p4 ^ a4, hn_M8⟩
    have hq : p2 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self p2 ha2_pos.ne') M6) hM7_dvd_n
    exact hndvd_S_of hq
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp2_61, this])
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp2_61, this])
  have hp3_ndvd_S : ¬ p3 ∣ S := by
    have hM8_dvd_n : M8 ∣ n := ⟨p4 ^ a4, hn_M8⟩
    have hq : p3 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self p3 ha3_pos.ne') M7) hM8_dvd_n
    exact hndvd_S_of hq
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp3_67, this])
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp3_67, this])
  have hS8_dvd_S : S8 ∣ S := ⟨sigmaPE p4 a4, hS_S8⟩
  have hS7_dvd_S : S7 ∣ S := dvd_trans ⟨sigmaPE p3 a3, rfl⟩ hS8_dvd_S
  have hS6_dvd_S : S6 ∣ S := dvd_trans ⟨sigmaPE p2 a2, rfl⟩ hS7_dvd_S
  have hS5_dvd_S : S5 ∣ S := dvd_trans ⟨sigmaPE p1 a1, rfl⟩ hS6_dvd_S
  have hndvd_mod : ∀ {q X : ℕ}, X ∣ S → ¬ q ∣ S → X % q ≠ 0 := fun hXS hqS hmod =>
    hqS (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hXS)
  -- Unpack kernel sieve ok_all_m5
  have hP1_chk : checkP1List M5 S5 primes59_467 = true := by
    have hall := ok_all_m5
    unfold checkAllM5 at hall
    simp only [List.all_eq_true] at hall
    have h1 := hall e5 (mem_2_10 he5_lo he5_le10) e13 (mem_1_6 he13_lo he13_le6)
      e19 (mem_1_5 he19_lo he19_le5) e53 (mem_2_5 he53_ge2 he53_le5)
    unfold checkM5Step at h1
    dsimp only [M5, S5] at hM5_tail_lt hM5_def hS5_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM5_tail_lt (not_lt.mpr hsz_ge)
    · exact absurd hM5_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with ((((h | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS5_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS5_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS5_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS5_dvd_S h19_ndvd_S)
      · exact absurd h (hndvd_mod hS5_dvd_S h53_ndvd_S)
    · exact h1
  have hM5_p1_sz : M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT := by
    have h1 : p1 ≤ p1 ^ a1 := le_self_pow₀ (by linarith only [hp1_59]) ha1_pos.ne'
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp2_ge (le_self_pow₀ (by linarith only [hp2_61]) ha2_pos.ne')
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by linarith only [hp2_ge, hp3_ge]) (le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne')
    have h4 : p1 + 6 ≤ p4 ^ a4 := le_trans (by linarith only [hp2_ge, hp3_ge, hp4_ge]) (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
    have hle : M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7, M6]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 h1) h2) h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hM5_p1_ab : 2 * M5 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) <
      S5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) := by
    have hs1 := sigmaPE_lt_inf (by linarith only [hp1_59] : 2 ≤ p1) a1
    have hs2 := sigmaPE_lt_inf (by linarith only [hp2_61] : 2 ≤ p2) a2
    have hs3 := sigmaPE_lt_inf (by linarith only [hp3_67] : 2 ≤ p3) a3
    have hs4 := sigmaPE_lt_inf (by linarith only [hp4_71] : 2 ≤ p4) a4
    have hmul_ab : 2 * M5 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        S5 * p1 * p2 * p3 * p4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      have hpos_p : 0 < (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (by linarith only [hp1_59]))
          (Nat.sub_pos_of_lt (by linarith only [hp2_61])))
          (Nat.sub_pos_of_lt (by linarith only [hp3_67])))
          (Nat.sub_pos_of_lt (by linarith only [hp4_71]))
      have h1 : 2 * n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) < S * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) :=
        Nat.mul_lt_mul_of_pos_right hAb hpos_p
      have h2 : S * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) ≤
          S5 * (p1 ^ a1 * p1) * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) := by
        rw [hS_S8]; dsimp only [S8, S7, S6]
        calc S5 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))
            = S5 * (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p2 - 1)) *
              (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p4 - 1)) := by ring
          _ ≤ S5 * (p1 ^ a1 * p1) * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S5 (le_of_lt hs1))
                (le_of_lt hs2)) (le_of_lt hs3)) (le_of_lt hs4)
      have hlt := lt_of_lt_of_le h1 h2
      rw [hn_M8] at hlt; dsimp only [M8, M7, M6] at hlt
      linarith only [hlt]
    have hab_exact : 2 * M5 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < S5 * p1 * p2 * p3 * p4 :=
      Nat.lt_of_mul_lt_mul_right hmul_ab
    have hm2 : p2 * (p1 + 1) ≤ (p1 + 2) * (p2 - 1) := by
      have hp2_1 : 1 ≤ p2 := by linarith only [hp2_61]
      zify [hp2_1]; nlinarith only [hp2_ge]
    have hm3 : p3 * (p1 + 3) ≤ (p1 + 4) * (p3 - 1) := by
      have h14 : p1 + 4 ≤ p3 := by linarith only [hp2_ge, hp3_ge]
      have hp3_1 : 1 ≤ p3 := by linarith only [hp3_67]
      zify [hp3_1]; nlinarith only [h14]
    have hm4 : p4 * (p1 + 5) ≤ (p1 + 6) * (p4 - 1) := by
      have h16 : p1 + 6 ≤ p4 := by linarith only [hp2_ge, hp3_ge, hp4_ge]
      have hp4_1 : 1 ≤ p4 := by linarith only [hp4_71]
      zify [hp4_1]; nlinarith only [h16]
    have hstep : 2 * M5 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) <
        S5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
      calc 2 * M5 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) * ((p2 - 1) * (p3 - 1) * (p4 - 1))
          = (2 * M5 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) := by ring
        _ < (S5 * p1 * p2 * p3 * p4) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) :=
            Nat.mul_lt_mul_of_pos_right hab_exact
              (Nat.mul_pos (Nat.mul_pos (by linarith only [hp1_59]) (by linarith only [hp1_59])) (by linarith only [hp1_59]))
        _ = S5 * p1 * (p2 * (p1 + 1)) * (p3 * (p1 + 3)) * (p4 * (p1 + 5)) := by ring
        _ ≤ S5 * p1 * ((p1 + 2) * (p2 - 1)) * ((p1 + 4) * (p3 - 1)) * ((p1 + 6) * (p4 - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (S5 * p1) hm2) hm3) hm4
        _ = S5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hP_sorted := checkSorted_sound primes59_467 primes59_467_sorted_chk
  have hP_ge : ∀ q ∈ primes59_467, 59 ≤ q := fun q hq =>
    ((decide_eq_true_eq.mp (List.all_eq_true.mp primes59_467_bounds_chk q hq))).1
  have hP_le : ∀ q ∈ primes59_467, q ≤ 478 := fun q hq =>
    ((decide_eq_true_eq.mp (List.all_eq_true.mp primes59_467_bounds_chk q hq))).2
  obtain ⟨rest1, hrest1_sorted, hrest1_ge, hrest1_le, hp2_rest1, hp3_rest1, hA1_chk⟩ :=
    checkP1List_sound M5 S5 primes59_467 hP_sorted hP_ge hP_le hP1_chk p1 p2 p3
      (by linarith only [hp2_ge]) (by linarith only [hp3_ge])
      (primes59_467_mem_or_big hp1_pr hp1_odd hp1_59)
      (primes59_467_mem_or_big hp2_pr hp2_odd (by linarith only [hp2_61]))
      (primes59_467_mem_or_big hp3_pr hp3_odd (by linarith only [hp3_67]))
      hM5_p1_sz hM5_p1_ab
  have hM6_sz : M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT := by
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp2_ge (le_self_pow₀ (by linarith only [hp2_61]) ha2_pos.ne')
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by linarith only [hp2_ge, hp3_ge]) (le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne')
    have h4 : p1 + 6 ≤ p4 ^ a4 := le_trans (by linarith only [hp2_ge, hp3_ge, hp4_ge]) (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
    have hle : M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 h2) h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hP2_chk : checkP2List M6 S6 p1 rest1 = true := by
    unfold checkA1 at hA1_chk
    rw [List.all_eq_true] at hA1_chk
    have h1 := hA1_chk a1 (mem_1_4 ha1_pos ha1_le4)
    unfold checkM6Step at h1
    dsimp only [M6, S6] at hM6_sz hM6_def hS6_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM6_sz (not_lt.mpr hsz_ge)
    · exact absurd hM6_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with (((((h | h) | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS6_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h19_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h53_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S hp1_ndvd_S)
    · exact h1
  have hM6_p2_sz : M6 * p2 * (p2 + 2) * (p2 + 4) < LIMIT := by
    have h2 : p2 ≤ p2 ^ a2 := le_self_pow₀ (by linarith only [hp2_61]) ha2_pos.ne'
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne')
    have h4 : p2 + 4 ≤ p4 ^ a4 := le_trans (by linarith only [hp3_ge, hp4_ge]) (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
    have hle : M6 * p2 * (p2 + 2) * (p2 + 4) ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 h2) h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hM6_p2_ab : 2 * M6 * (p2 - 1) * (p2 + 1) * (p2 + 3) < S6 * p2 * (p2 + 2) * (p2 + 4) := by
    have hs2 := sigmaPE_lt_inf (by linarith only [hp2_61] : 2 ≤ p2) a2
    have hs3 := sigmaPE_lt_inf (by linarith only [hp3_67] : 2 ≤ p3) a3
    have hs4 := sigmaPE_lt_inf (by linarith only [hp4_71] : 2 ≤ p4) a4
    have hmul_ab : 2 * M6 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        S6 * p2 * p3 * p4 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      have hpos_p : 0 < (p2 - 1) * (p3 - 1) * (p4 - 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (by linarith only [hp2_61]))
          (Nat.sub_pos_of_lt (by linarith only [hp3_67])))
          (Nat.sub_pos_of_lt (by linarith only [hp4_71]))
      have h1 : 2 * n * ((p2 - 1) * (p3 - 1) * (p4 - 1)) < S * ((p2 - 1) * (p3 - 1) * (p4 - 1)) :=
        Nat.mul_lt_mul_of_pos_right hAb hpos_p
      have h2 : S * ((p2 - 1) * (p3 - 1) * (p4 - 1)) ≤
          S6 * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) := by
        rw [hS_S8]; dsimp only [S8, S7]
        calc S6 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * ((p2 - 1) * (p3 - 1) * (p4 - 1))
            = S6 * (sigmaPE p2 a2 * (p2 - 1)) * (sigmaPE p3 a3 * (p3 - 1)) *
              (sigmaPE p4 a4 * (p4 - 1)) := by ring
          _ ≤ S6 * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S6 (le_of_lt hs2))
                (le_of_lt hs3)) (le_of_lt hs4)
      have hlt := lt_of_lt_of_le h1 h2
      rw [hn_M8] at hlt; dsimp only [M8, M7] at hlt
      linarith only [hlt]
    have hab_exact : 2 * M6 * (p2 - 1) * (p3 - 1) * (p4 - 1) < S6 * p2 * p3 * p4 :=
      Nat.lt_of_mul_lt_mul_right hmul_ab
    have hm3 : p3 * (p2 + 1) ≤ (p2 + 2) * (p3 - 1) := by
      have hp3_1 : 1 ≤ p3 := by linarith only [hp3_67]
      zify [hp3_1]; nlinarith only [hp3_ge]
    have hm4 : p4 * (p2 + 3) ≤ (p2 + 4) * (p4 - 1) := by
      have h24 : p2 + 4 ≤ p4 := by linarith only [hp3_ge, hp4_ge]
      have hp4_1 : 1 ≤ p4 := by linarith only [hp4_71]
      zify [hp4_1]; nlinarith only [h24]
    have hstep : 2 * M6 * (p2 - 1) * (p2 + 1) * (p2 + 3) * ((p3 - 1) * (p4 - 1)) <
        S6 * p2 * (p2 + 2) * (p2 + 4) * ((p3 - 1) * (p4 - 1)) := by
      calc 2 * M6 * (p2 - 1) * (p2 + 1) * (p2 + 3) * ((p3 - 1) * (p4 - 1))
          = (2 * M6 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * ((p2 + 1) * (p2 + 3)) := by ring
        _ < (S6 * p2 * p3 * p4) * ((p2 + 1) * (p2 + 3)) :=
            Nat.mul_lt_mul_of_pos_right hab_exact (Nat.mul_pos (by linarith only [hp2_61]) (by linarith only [hp2_61]))
        _ = S6 * p2 * (p3 * (p2 + 1)) * (p4 * (p2 + 3)) := by ring
        _ ≤ S6 * p2 * ((p2 + 2) * (p3 - 1)) * ((p2 + 4) * (p4 - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (S6 * p2) hm3) hm4
        _ = S6 * p2 * (p2 + 2) * (p2 + 4) * ((p3 - 1) * (p4 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  obtain ⟨rest2, hrest2_sorted, hrest2_ge, hrest2_le, hp3_rest2, hA2_chk⟩ :=
    checkP2List_sound M6 S6 p1 rest1 hrest1_sorted hrest1_ge hrest1_le hP2_chk p2 p3
      (by linarith only [hp3_ge]) hp2_rest1 hp3_rest1 hM6_p2_sz hM6_p2_ab
  have hM7_sz : M7 * (p2 + 2) * (p2 + 4) < LIMIT := by
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne')
    have h4 : p2 + 4 ≤ p4 ^ a4 := le_trans (by linarith only [hp3_ge, hp4_ge]) (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
    have hle : M7 * (p2 + 2) * (p2 + 4) ≤ n := by
      rw [hn_M8]; dsimp only [M8]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hP3_chk : checkP3List M7 S7 p1 p2 rest2 = true := by
    unfold checkA2 at hA2_chk
    rw [List.all_eq_true] at hA2_chk
    have h1 := hA2_chk a2 (mem_1_4 ha2_pos ha2_le4)
    unfold checkM7Step at h1
    dsimp only [M7, S7] at hM7_sz hM7_def hS7_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM7_sz (not_lt.mpr hsz_ge)
    · exact absurd hM7_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with ((((((h | h) | h) | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS7_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h19_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h53_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S hp1_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S hp2_ndvd_S)
    · exact h1
  have hM7_p3_sz : M7 * p3 * (p3 + 2) < LIMIT := by
    have h3 : p3 ≤ p3 ^ a3 := le_self_pow₀ (by linarith only [hp3_67]) ha3_pos.ne'
    have h4 : p3 + 2 ≤ p4 ^ a4 := le_trans hp4_ge (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
    have hle : M7 * p3 * (p3 + 2) ≤ n := by
      rw [hn_M8]; dsimp only [M8]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hM7_p3_ab : 2 * M7 * (p3 - 1) * (p3 + 1) < S7 * p3 * (p3 + 2) := by
    have hs3 := sigmaPE_lt_inf (by linarith only [hp3_67] : 2 ≤ p3) a3
    have hs4 := sigmaPE_lt_inf (by linarith only [hp4_71] : 2 ≤ p4) a4
    have hmul_ab : 2 * M7 * (p3 - 1) * (p4 - 1) * (p3 ^ a3 * p4 ^ a4) <
        S7 * p3 * p4 * (p3 ^ a3 * p4 ^ a4) := by
      have hpos_p : 0 < (p3 - 1) * (p4 - 1) :=
        Nat.mul_pos (Nat.sub_pos_of_lt (by linarith only [hp3_67]))
          (Nat.sub_pos_of_lt (by linarith only [hp4_71]))
      have h1 : 2 * n * ((p3 - 1) * (p4 - 1)) < S * ((p3 - 1) * (p4 - 1)) :=
        Nat.mul_lt_mul_of_pos_right hAb hpos_p
      have h2 : S * ((p3 - 1) * (p4 - 1)) ≤ S7 * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) := by
        rw [hS_S8]; dsimp only [S8]
        calc S7 * sigmaPE p3 a3 * sigmaPE p4 a4 * ((p3 - 1) * (p4 - 1))
            = S7 * (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p4 - 1)) := by ring
          _ ≤ S7 * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left S7 (le_of_lt hs3)) (le_of_lt hs4)
      have hlt := lt_of_lt_of_le h1 h2
      rw [hn_M8] at hlt; dsimp only [M8] at hlt
      linarith only [hlt]
    have hab_exact : 2 * M7 * (p3 - 1) * (p4 - 1) < S7 * p3 * p4 :=
      Nat.lt_of_mul_lt_mul_right hmul_ab
    have hm4 : p4 * (p3 + 1) ≤ (p3 + 2) * (p4 - 1) := by
      have hp4_1 : 1 ≤ p4 := by linarith only [hp4_71]
      zify [hp4_1]; nlinarith only [hp4_ge]
    have hstep : 2 * M7 * (p3 - 1) * (p3 + 1) * (p4 - 1) <
        S7 * p3 * (p3 + 2) * (p4 - 1) := by
      calc 2 * M7 * (p3 - 1) * (p3 + 1) * (p4 - 1)
          = (2 * M7 * (p3 - 1) * (p4 - 1)) * (p3 + 1) := by ring
        _ < (S7 * p3 * p4) * (p3 + 1) := Nat.mul_lt_mul_of_pos_right hab_exact (by linarith only [hp3_67])
        _ = S7 * p3 * (p4 * (p3 + 1)) := by ring
        _ ≤ S7 * p3 * ((p3 + 2) * (p4 - 1)) := Nat.mul_le_mul_left (S7 * p3) hm4
        _ = S7 * p3 * (p3 + 2) * (p4 - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hA3_chk : checkA3 M7 S7 p1 p2 p3 = true :=
    checkP3List_sound M7 S7 p1 p2 rest2 hrest2_sorted hrest2_ge hrest2_le hP3_chk p3 hp3_rest2 hM7_p3_sz hM7_p3_ab
  have hM8_sz : M8 * (p3 + 2) < LIMIT := by
    have h4 : p3 + 2 ≤ p4 ^ a4 := le_trans hp4_ge (le_self_pow₀ (by linarith only [hp4_71]) ha4_pos.ne')
    have hle : M8 * (p3 + 2) ≤ n := by rw [hn_M8]; exact Nat.mul_le_mul_left M8 h4
    exact lt_of_le_of_lt hle hn_lt
  have hM8_chk : checkM8 M8 S8 p3 = true := by
    unfold checkA3 at hA3_chk
    rw [List.all_eq_true] at hA3_chk
    have h1 := hA3_chk a3 (mem_1_4 ha3_pos ha3_le4)
    unfold checkM8Step at h1
    dsimp only [M8, S8] at hM8_sz hM8_def hS8_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM8_sz (not_lt.mpr hsz_ge)
    · exact absurd hM8_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS8_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h19_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h53_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S hp1_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S hp2_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S hp3_ndvd_S)
    · exact h1
  have hdelta_for_chk :
      (S8 * sigmaPE p4 a4 = 2 * (M8 * p4 ^ a4) + 2 ∧ S8 % 5 ≠ 0) ∨
      S8 * sigmaPE p4 a4 = 2 * (M8 * p4 ^ a4) + 10 := by
    have h5_dvd_n : 5 ∣ n :=
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 5
          (Nat.pos_iff_ne_zero.mp (by omega : 0 < e5))) 3) _) _) _) hM5_dvd_n
    rcases hDelta with h2 | h10
    · left
      refine ⟨by rw [← hS_S8, ← hn_M8]; exact h2, ?_⟩
      exact hndvd_mod hS8_dvd_S (not_dvd_S_of_eq h5_dvd_n h2 (by decide))
    · right
      rw [← hS_S8, ← hn_M8]; exact h10
  exact checkM8_sound hM8_chk hM8_def hp4_ge ha4_pos ha4_le4 (by rw [← hn_M8]; exact hn_lt)
    hdelta_for_chk hdef_p4

private lemma main_H3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hproper
  -- Unpack fixed 5-element prefix xs
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨q3, e3⟩, xs1, ⟨_, hq3, he3_lo, he3_eq⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨q5, e5⟩, xs2, ⟨_, hq5, he5_lo, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨q13, e13⟩, xs3, ⟨_, hq13, he13_lo, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨q19, e19⟩, xs4, ⟨_, hq19, he19_lo, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨q53, e53⟩, xs5, ⟨_, hq53, he53_lo, _⟩, hxs5, rfl⟩
  have hxs5_nil : xs5 = [] := List.forall₂_nil_left_iff.mp hxs5
  subst hxs5_nil
  dsimp only at hq3 he3_lo he3_eq hq5 he5_lo hq13 he13_lo hq19 he19_lo hq53 he53_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  subst hq3 he3 hq5 hq13 hq19 hq53
  -- Unpack 4-element tail ys
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp1_55, _, hp1_pr, hp1_odd, ha1_pos, hp2_ge, _, hp2_pr, hp2_odd, ha2_pos,
    hp3_ge, _, hp3_pr, hp3_odd, ha3_pos, hp4_ge, _, hp4_pr, hp4_odd, ha4_pos, _⟩
  have hp1_59 : 59 ≤ p1 := p1_ge_59 hp1_pr hp1_odd hp1_55
  have hp2_61 : 61 ≤ p2 := by omega
  have hp3_67 : 67 ≤ p3 := p3_ge_67 hp3_pr hp3_odd (by omega)
  have hp4_71 : 71 ≤ p4 := p4_ge_71 hp4_pr hp4_odd (by omega)
  have hp1_lt_p2 : p1 < p2 := by omega
  have hp2_lt_p3 : p2 < p3 := by omega
  have hp3_lt_p4 : p3 < p4 := by omega
  have hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]
    ring
  set S := ∑ d ∈ n.divisors, d
  have hS_prod : S =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsum := sum_divisors_pair_list
      ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] ++
       [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) hpw hprimes
    change S = _ at hsum
    rw [hsum]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, sigmaPE]
    ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 := by positivity
    have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
    have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
    have h4 : 0 < p3 ^ a3 := pow_pos (by omega) a3
    have h5 : 0 < p4 ^ a4 := pow_pos (by omega) a4
    positivity
  have hAb : 2 * n < S := two_mul_lt_sum_divisors_of_abundant hn_pos hweird.1
  -- Deficiency of M5, M6, M7, M8 and M8 * p4
  have hM5_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53) := by
    set M5 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53
    have hM5_pos : 0 < M5 := by dsimp only [M5]; positivity
    have hdvd : M5 ∣ n := ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [M5]; ring⟩
    have hlt : M5 < n := by
      have htail : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have h1 : 1 < p1 ^ a1 := one_lt_pow₀ (by omega) (by omega)
        have h2 : 1 ≤ p2 ^ a2 := Nat.one_le_pow a2 p2 (by omega)
        have h3 : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
        have h4 : 1 ≤ p4 ^ a4 := Nat.one_le_pow a4 p4 (by omega)
        have h12 : 1 < p1 ^ a1 * p2 ^ a2 := by nlinarith only [h1, h2]
        have h123 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by nlinarith only [h12, h3]
        nlinarith only [h123, h4]
      rw [show n = M5 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by rw [hn_eq]; dsimp only [M5]; ring]
      nlinarith only [hM5_pos, htail]
    have hdef : ∑ d ∈ M5.divisors, d < 2 * M5 :=
      sum_divisors_lt_of_deficient hM5_pos (hproper M5 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] ++
         [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) := List.sublist_append_left _ _
    have hprod5 : (([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] : List (ℕ × ℕ)).map
        fun x => x.1 ^ x.2).prod = M5 := by
      dsimp only [M5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum5 : ∑ d ∈ M5.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 := by
      rw [← hprod5, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  have hM6_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 * sigmaPE p1 a1 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1) := by
    set M6 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1
    have hM6_pos : 0 < M6 := by
      dsimp only [M6]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      positivity
    have hdvd : M6 ∣ n := ⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [M6]; ring⟩
    have hlt : M6 < n := by
      have htail : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have h2 : 1 < p2 ^ a2 := one_lt_pow₀ (by omega) (by omega)
        have h3 : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
        have h4 : 1 ≤ p4 ^ a4 := Nat.one_le_pow a4 p4 (by omega)
        have h23 : 1 < p2 ^ a2 * p3 ^ a3 := by nlinarith only [h2, h3]
        nlinarith only [h23, h4]
      rw [show n = M6 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by rw [hn_eq]; dsimp only [M6]; ring]
      nlinarith only [hM6_pos, htail]
    have hdef : ∑ d ∈ M6.divisors, d < 2 * M6 :=
      sum_divisors_lt_of_deficient hM6_pos (hproper M6 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53), (p1, a1)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] ++
         [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) := by
      simp only [List.cons_append, List.nil_append]
      repeat apply List.Sublist.cons_cons
      exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil))
    have hprod6 : (([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53), (p1, a1)] : List (ℕ × ℕ)).map
        fun x => x.1 ^ x.2).prod = M6 := by
      dsimp only [M6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum6 : ∑ d ∈ M6.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 * sigmaPE p1 a1 := by
      rw [← hprod6, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  have hM7_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2) := by
    set M7 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2
    have hM7_pos : 0 < M7 := by
      dsimp only [M7]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
      positivity
    have hdvd : M7 ∣ n := ⟨p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [M7]; ring⟩
    have hlt : M7 < n := by
      have h34 : 1 < p3 ^ a3 * p4 ^ a4 := by
        have h3 : 1 < p3 ^ a3 := one_lt_pow₀ (by omega) (by omega)
        have h4 : 1 ≤ p4 ^ a4 := Nat.one_le_pow a4 p4 (by omega)
        nlinarith only [h3, h4]
      rw [show n = M7 * (p3 ^ a3 * p4 ^ a4) by rw [hn_eq]; dsimp only [M7]; ring]
      nlinarith only [hM7_pos, h34]
    have hdef : ∑ d ∈ M7.divisors, d < 2 * M7 :=
      sum_divisors_lt_of_deficient hM7_pos (hproper M7 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] ++
         [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) := by
      simp only [List.cons_append, List.nil_append]
      repeat apply List.Sublist.cons_cons
      exact List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil)
    have hprod7 : (([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = M7 := by
      dsimp only [M7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum7 : ∑ d ∈ M7.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
      rw [← hprod7, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  have hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have hM8_pos : 0 < M8 := by
      dsimp only [M8]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
      have h4 : 0 < p3 ^ a3 := pow_pos (by omega) a3
      positivity
    have hdvd : M8 ∣ n := ⟨p4 ^ a4, hn_eq⟩
    have hlt : M8 < n := by
      rw [hn_eq]
      have : 1 < p4 ^ a4 := one_lt_pow₀ (by omega) (by omega)
      nlinarith only [hM8_pos, this]
    have hdef : ∑ d ∈ M8.divisors, d < 2 * M8 :=
      sum_divisors_lt_of_deficient hM8_pos (hproper M8 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2), (p3, a3)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53)] ++
         [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) := by
      simp only [List.cons_append, List.nil_append]
      repeat apply List.Sublist.cons_cons
      exact List.Sublist.cons _ List.Sublist.slnil
    have hprod8 : (([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2), (p3, a3)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = M8 := by
      dsimp only [M8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum8 : ∑ d ∈ M8.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [← hprod8, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  -- Step 1: Delta < 13 via symbolic interval lifting
  have hDelta_lt_13 : S - 2 * n < 13 :=
    delta_lt_13 he5_lo he13_lo he19_lo he53_lo hp1_59 hp2_61 hp3_67 hp4_71
      hp1_lt_p2 hp2_lt_p3 hp3_lt_p4 hp1_pr hp2_pr hp3_pr hp4_pr
      ha1_pos ha2_pos ha3_pos ha4_pos hn_eq rfl hS_prod hn_lt hAb hweird.2 hM8_def
  -- Step 2: Eliminate Delta = 6 via {1, 5} <= 18525.properDivisors
  have hDelta_ne_6 : S - 2 * n ≠ 6 := by
    intro h6
    have h18525_dvd_n : 18525 ∣ n := by
      have h5 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_lo
      have h13 : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (Nat.pos_iff_ne_zero.mp he13_lo)
      have h19 : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (Nat.pos_iff_ne_zero.mp he19_lo)
      have hbase : 18525 ∣ 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 := by
        rw [show (18525 : ℕ) = 3 * 5 ^ 2 * 13 * 19 by norm_num]
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 3 h5) h13) h19
      have hrew : n = (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19) * (53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
        rw [hn_eq]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hbase _
    have hTsub : ({1, 5} : Finset ℕ) ⊆ n.properDivisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 1 ∣ 18525) h18525_dvd_n,
          lt_of_lt_of_le (by decide : 1 < 18525) (Nat.le_of_dvd hn_pos h18525_dvd_n)⟩
      · exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 5 ∣ 18525) h18525_dvd_n,
          lt_of_lt_of_le (by decide : 5 < 18525) (Nat.le_of_dvd hn_pos h18525_dvd_n)⟩
    have hTsum : ∑ d ∈ ({1, 5} : Finset ℕ), d = S - 2 * n := by
      rw [h6]; decide
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb hTsub hTsum)
  have hDelta_small : S = 2 * n + 2 ∨ S = 2 * n + 10 := by
    have h4_S : 4 ∣ S := by
      rw [show S = 4 * (sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) by rw [hS_prod]; ring]
      exact dvd_mul_right 4 _
    have hn_odd : Odd n := by
      rw [hn_eq]
      have h3 : Odd 3 := ⟨1, rfl⟩
      have h5 : Odd (5 ^ e5) := Odd.pow ⟨2, rfl⟩
      have h13 : Odd (13 ^ e13) := Odd.pow ⟨6, rfl⟩
      have h19 : Odd (19 ^ e19) := Odd.pow ⟨9, rfl⟩
      have h53 : Odd (53 ^ e53) := Odd.pow ⟨26, rfl⟩
      exact (((((((h3.mul h5).mul h13).mul h19).mul h53).mul
        (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
    rcases h4_S with ⟨k4, hk4⟩
    rcases hn_odd with ⟨kn, hkn⟩
    omega
  -- Step 3: Force 2 <= e53 from 3 not dividing S (sigma(53) = 54 = 3 * 18)
  have h3_ndvd_S : ¬ 3 ∣ S := by
    have h3_dvd_n : 3 ∣ n :=
      ⟨5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
    rcases hDelta_small with h | h
    · exact not_dvd_S_of_eq h3_dvd_n h (by decide)
    · exact not_dvd_S_of_eq h3_dvd_n h (by decide)
  have he53_ge2 : 2 ≤ e53 := by
    by_contra hlt; push Not at hlt
    have he53_1 : e53 = 1 := by omega
    apply h3_ndvd_S
    have h54 : 3 ∣ sigmaPE 53 e53 := by rw [he53_1]; decide
    have hd : sigmaPE 53 e53 ∣ S := by
      rw [show S = sigmaPE 53 e53 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) by rw [hS_prod]; ring]
      exact dvd_mul_right _ _
    exact dvd_trans h54 hd
  -- Deficiency of M8 * p4 for a4 >= 2
  have hdef_p4 : 2 ≤ a4 →
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4) := by
    intro ha4_ge2
    set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have hM8_pos : 0 < M8 := by
      dsimp only [M8]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 19 ^ e19 * 53 ^ e53 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
      have h4 : 0 < p3 ^ a3 := pow_pos (by omega) a3
      positivity
    have hdvd : M8 * p4 ∣ n := by
      rw [hn_eq]; exact Nat.mul_dvd_mul_left M8 (dvd_pow_self p4 (by omega))
    have hlt : M8 * p4 < n := by
      rw [hn_eq]
      have hpow : p4 < p4 ^ a4 := by
        calc p4 = p4 ^ 1 := (pow_one p4).symm
          _ < p4 ^ a4 := Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.mul_lt_mul_of_pos_left hpow hM8_pos
    have hdef : ∑ d ∈ (M8 * p4).divisors, d < 2 * (M8 * p4) :=
      sum_divisors_lt_of_deficient (Nat.mul_pos hM8_pos (by omega))
        (hproper (M8 * p4) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hpw8p : ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2), (p3, a3), (p4, 1)] : List (ℕ × ℕ)).Pairwise (fun a b => a.1 < b.1) :=
      pairwise_9 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) hp1_lt_p2 hp2_lt_p3 hp3_lt_p4
    have hpr8p : ∀ x ∈ ([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2), (p3, a3), (p4, 1)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by decide : Nat.Prime 3)
      · exact (by decide : Nat.Prime 5)
      · exact (by decide : Nat.Prime 13)
      · exact (by decide : Nat.Prime 19)
      · exact (by decide : Nat.Prime 53)
      · exact hp1_pr
      · exact hp2_pr
      · exact hp3_pr
      · exact hp4_pr
    have hprod8p : (([(3, 1), (5, e5), (13, e13), (19, e19), (53, e53),
        (p1, a1), (p2, a2), (p3, a3), (p4, 1)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = M8 * p4 := by
      dsimp only [M8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum8p : ∑ d ∈ (M8 * p4).divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 53 e53 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) := by
      rw [← hprod8p, sum_divisors_pair_list _ hpw8p hpr8p]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  exact elim_delta_small he5_lo he13_lo he19_lo he53_ge2 hp1_59 hp2_ge hp3_ge hp4_ge
    hp2_61 hp3_67 hp4_71 hp1_pr hp1_odd hp2_pr hp2_odd hp3_pr hp3_odd
    ha1_pos ha2_pos ha3_pos ha4_pos hn_eq hS_prod hn_lt hDelta_small
    hM5_def hM6_def hM7_def hM8_def hdef_p4

end Erdos470NinePrimeCut55H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 :=
  Erdos470NinePrimeCut55H3.main_H3
