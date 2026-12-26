import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (main 846246ddaf9d, blob f81545d3dcb05777c95de50eda5c503cd8a934c1);
-- adapted from prior checked interval-lifting, residue-lifting, and unique-final-prime certificates
-- (directly reusing our accepted cutoff-75 H1 seed-14025 framework):
-- 1. Cutoff 73 and composite exclusions give 73 ≤ p1, 79 ≤ p2, 83 ≤ p3, 89 ≤ p4;
--    prefix ratio 13277/6720 < 2 uniformly forces p1 < 326 and 12 * Δ < n;
--    size bound n < 10^21 forces p2 < 23961, p3 < 417296, p4 < 2098025380.
-- 2. The 23 proper divisors of 14025 = 3*5^2*11*17 cover [14, 12745]; residue lifts across
--    5^(e5-2), 11^(e11-1), 17^(e17-1) and coprime prime-power lifts across 71^e71, p1^a1, p2^a2,
--    p3^a3, p4^a4 hold UNCONDITIONALLY in a single regime (14 + 2098025380 * 14 ≤ 433137945596 = U7_min + 1),
--    closing ALL Δ ≥ 14 directly via 12 * Δ < n.
-- 3. Since 4 ∣ σ(3) ∣ σ(n) and Odd n, Δ ≡ 2 (mod 4). For Δ < 14, {1, 5} closes Δ = 6,
--    leaving ONLY Δ ∈ {2, 10}.
-- 4. For Δ ∈ {2, 10}, 3, 11, 17, 71, 25 ∤ σ(n) forces e11, e17, e71 all even and leaves only
--    4 M5 tuples with p1 < 187, p2 < 394; p3 < 403 is checked over primesP3 and 403 ≤ p3 < 3475
--    (where size forces a3 = a4 = 1 and 3 ∤ p3+1 forces p3 ≡ 1 mod 6) is checked via a depth-9
--    binary tree checkMod6Pow2, leaving 0 survivors.

/-!
# Box Closure (`3^1, 5^(≥2), 11^(≥1), 17^(≥1), 71^(≥1)` and Four Primes `≥ 73`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3`.
-/

namespace Erdos470Box73P11P17P71H3

private abbrev lim21 : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and uniform abundance bounds -/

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
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega




private lemma prefix_ratio_bound (e5 e11 e17 e71 : ℕ) :
    6720 * (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71) <
      13277 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71) := by
  have h5  := sigmaPE_mul_sub_lt (p := 5)  (by decide) e5
  have h11 := sigmaPE_mul_sub_lt (p := 11) (by decide) e11
  have h17 := sigmaPE_mul_sub_lt (p := 17) (by decide) e17
  have h71 := sigmaPE_mul_sub_lt (p := 71) (by decide) e71
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h5 h11) h17) h71
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 6720 * 4)
  have hlt : 6720 * (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71) * (4 * 10 * 16 * 70) <
      13277 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71) * (4 * 10 * 16 * 70) := by
    calc 6720 * (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71) * (4 * 10 * 16 * 70)
        = (6720 * 4) * ((((sigmaPE 5 e5 * 4) * (sigmaPE 11 e11 * 10)) * (sigmaPE 17 e17 * 16)) * (sigmaPE 71 e71 * 70)) := by ring
      _ < (6720 * 4) * ((((5 * 5 ^ e5) * (11 * 11 ^ e11)) * (17 * 17 ^ e17)) * (71 * 71 ^ e71)) := hsc
      _ = 13277 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71) * (4 * 10 * 16 * 70) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma abundance_product_bound {e5 e11 e17 e71 p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (6720 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (13277 * b1 * b2 * b3 * b4) := by
  have hp := prefix_ratio_bound e5 e11 e17 e71
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp ht1) ht2) ht3) ht4
  calc (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (6720 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = ((((6720 * (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71)) *
          (sigmaPE p1 a1 * (b1 - 1))) * (sigmaPE p2 a2 * (b2 - 1))) *
          (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1)) := by ring
    _ < ((((13277 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71)) *
          (p1 ^ a1 * b1)) * (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4) := hm
    _ = (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (13277 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_general {e5 e11 e17 e71 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_73 : 73 ≤ p1) (hp2_79 : 79 ≤ p2) (hp3_83 : 83 ≤ p3) (hp4_89 : 89 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 326 ∧
    12 * (4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e5 := e5) (e11 := e11) (e17 := e17) (e71 := e71)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 326) (b2 := 328) (b3 := 330) (b4 := 332)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    have hconst : 13277 * 326 * 328 * 330 * 332 ≤ 2 * (6720 * 325 * 327 * 329 * 331) := by decide
    have hlt : sn * (6720 * 325 * 327 * 329 * 331) < (2 * n) * (6720 * 325 * 327 * 329 * 331) := by
      calc sn * (6720 * 325 * 327 * 329 * 331)
          < n * (13277 * 326 * 328 * 330 * 332) := hprod
        _ ≤ n * (2 * (6720 * 325 * 327 * 329 * 331)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (6720 * 325 * 327 * 329 * 331) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e5 := e5) (e11 := e11) (e17 := e17) (e71 := e71)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 73) (b2 := 79) (b3 := 83) (b4 := 89)
      (by decide) (by decide) (by decide) (by decide) hp1_73 hp2_79 hp3_83 hp4_89
    have hconst : 12 * (13277 * 73 * 79 * 83 * 89) ≤ 25 * (6720 * 72 * 78 * 82 * 88) := by decide
    have hlt : (12 * sn) * (6720 * 72 * 78 * 82 * 88) < (25 * n) * (6720 * 72 * 78 * 82 * 88) := by
      calc (12 * sn) * (6720 * 72 * 78 * 82 * 88)
          = 12 * (sn * (6720 * 72 * 78 * 82 * 88)) := by ring
        _ < 12 * (n * (13277 * 73 * 79 * 83 * 89)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (12 * (13277 * 73 * 79 * 83 * 89)) := by ring
        _ ≤ n * (25 * (6720 * 72 * 78 * 82 * 88)) := Nat.mul_le_mul_left n hconst
        _ = (25 * n) * (6720 * 72 * 78 * 82 * 88) := by ring
    have h12 : 12 * sn < 25 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 12 * (sn - 2 * n) + 12 * (2 * n) = 12 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h25 : 25 * n = n + 12 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h25]; exact h12)

/- ### Part 2: Proper-divisor interval coverage on `14025 = 3 * 5^2 * 11 * 17` and purely analytic lifting -/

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
    (hvalid : ValidIvs L ivs) :
    ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro a ha t ht1 ht2
    simp only [insertIv, List.mem_singleton] at ha
    subst ha; exact hiv t ht1 ht2
  | cons x rest ih =>
    intro a ha t ht1 ht2
    simp only [insertIv] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hiv t ht1 ht2
      · exact hvalid a ha' t ht1 ht2
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hvalid a (List.mem_cons_self ..) t ht1 ht2
      · exact ih (fun b hb => hvalid b (List.mem_cons_of_mem _ hb)) a ha' t ht1 ht2

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L ivs →
      ValidIvs L (coalesceGo cur ivs)
  | [], cur, hcur, _ => by
    intro a ha t ht1 ht2
    simp only [coalesceGo, List.mem_singleton] at ha
    subst ha; exact hcur t ht1 ht2
  | b :: rest, cur, hcur, hvalid => by
    simp only [coalesceGo]
    split
    · next hov =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hov
      refine validIvs_coalesceGo rest (cur.1, max cur.2 b.2) ?_
        (fun c hc => hvalid c (List.mem_cons_of_mem _ hc))
      intro t ht1 ht2
      by_cases h1 : t ≤ cur.2
      · exact hcur t ht1 h1
      · exact hvalid b (List.mem_cons_self ..) t (by omega) (by have := max_def cur.2 b.2; omega)
    · intro a ha t ht1 ht2
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcur t ht1 ht2
      · exact validIvs_coalesceGo rest b (hvalid b (List.mem_cons_self ..))
          (fun c hc => hvalid c (List.mem_cons_of_mem _ hc)) a ha' t ht1 ht2

private lemma validIvs_coalesce {L : List ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs L ivs) :
    ValidIvs L (coalesce ivs) := by
  cases ivs with
  | nil => intro a ha; simp [coalesce] at ha
  | cons a rest =>
    exact validIvs_coalesceGo rest a (h a (List.mem_cons_self ..))
      (fun c hc => h c (List.mem_cons_of_mem _ hc))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro a ha t ht1 ht2
    simp only [buildIvs, List.mem_singleton] at ha
    subst ha; exact ⟨[], List.Sublist.slnil, by simp; omega⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hlift : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
        ValidIvs rest l → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (l.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons iv tl ihl =>
        intro acc hl hacc
        refine ihl _ (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (validIvs_insertIv ?_ hacc)
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hl iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        exact ⟨x :: sub, List.Sublist.cons_cons x hsub, by simp only [List.sum_cons]; omega⟩
    have hacc0 : ValidIvs (x :: rest) (buildIvs rest) := fun iv hiv t ht1 ht2 => by
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    exact validIvs_coalesce (hlift (buildIvs rest) (buildIvs rest) ih hacc0)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T : Finset ℕ, T ⊆ L.toFinset ∧ ∑ d ∈ T, d = t := by
  unfold coversInterval at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.sum_toFinset _ (hnd.sublist hsub)]; simpa using hsum



private def div14025Prop : List ℕ :=
  [4675, 2805, 1275, 935, 825, 561, 425, 275, 255, 187, 165, 85, 75, 55, 51, 33, 25, 17, 15, 11, 5, 3, 1]

private lemma div14025Prop_nd : div14025Prop.Nodup := by decide
private lemma div14025Prop_sub : ∀ d ∈ div14025Prop, d ∣ 14025 ∧ d < 14025 := by decide
private lemma div14025Prop_cov : coversInterval div14025Prop 14 12745 = true := by decide

private lemma cover_14025 :
    ∀ t, 14 ≤ t → t ≤ 12745 → ∃ T ⊆ (14025 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval div14025Prop_nd div14025Prop_cov t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT (fun x hx => Nat.mem_properDivisors.mpr (div14025Prop_sub x (List.mem_toFinset.mp hx))), hs⟩

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hda, hda_lt⟩
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, lt_of_lt_of_le hda_lt (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_res {q B_base Rmax L m U : ℕ} (tbl : List (List ℕ))
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hlen : tbl.length = q)
    (hspec : ∀ (i : ℕ) (hi : i < tbl.length),
      let row := tbl[i]
      row.Nodup ∧ (∀ d ∈ row, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      row.sum ≤ Rmax ∧ row.sum % q = i)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm hq) ⟨q, rfl⟩), hsum⟩
  · have hidx : t % q < tbl.length := by rw [hlen]; exact Nat.mod_lt t hq
    set row := tbl[t % q]
    have hs := hspec (t % q) hidx
    set T1 := row.toFinset
    have hT1_sum : ∑ d ∈ T1, d = row.sum := by
      dsimp only [T1]; rw [List.sum_toFinset _ hs.1]; exact congrArg List.sum (List.map_id' _)
    set u := row.sum
    have hu_le : u ≤ Rmax := hs.2.2.1
    have hu_mod : u % q = t % q := hs.2.2.2
    have htu_dvd : q ∣ t - u := by
      have hmod0 : (t - u) % q = 0 := by
        have h1 : (t - u) + u = t := by omega
        have h2 : ((t - u) % q + t % q) % q = t % q := by
          calc ((t - u) % q + t % q) % q = ((t - u) % q + u % q) % q := by rw [hu_mod]
            _ = ((t - u) + u) % q := (Nat.add_mod _ _ _).symm
            _ = t % q := by rw [h1]
        have ha : (t - u) % q < q := Nat.mod_lt _ hq
        have hb : t % q < q := Nat.mod_lt _ hq
        by_cases hge : q ≤ (t - u) % q + t % q
        · have heq' : ((t - u) % q + t % q) % q = (t - u) % q + t % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [heq'] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    set b := (t - u) / q
    have hqb : q * b = t - u := Nat.mul_div_cancel' htu_dvd
    have hb_lo : L ≤ b := by
      have : q * L ≤ q * b := by have hmul : q * L = L * q := mul_comm q L; omega
      exact Nat.le_of_mul_le_mul_left this hq
    have hb_hi : b ≤ U := by
      have : q * b ≤ q * U := by rw [hqb, mul_comm]; exact le_trans (Nat.sub_le t u) ht2
      exact Nat.le_of_mul_le_mul_left this hq
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors := by
      intro d hd
      have hspec_d := hs.2.1 d (List.mem_toFinset.mp hd)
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
      exact (hs.2.1 (d * q) (List.mem_toFinset.mp hy1)).2.2 ⟨d, mul_comm d q⟩
    have hT2'_sum : ∑ y ∈ T2', y = q * b := by
      dsimp only [T2']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hq h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1_sum, hT2'_sum]; omega

private lemma cover_mul_res_pow {q B_base Rmax L m U : ℕ} (tbl : List (List ℕ))
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hlen : tbl.length = q)
    (hspec : ∀ (i : ℕ) (hi : i < tbl.length),
      let row := tbl[i]
      row.Nodup ∧ (∀ d ∈ row, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      row.sum ≤ Rmax ∧ row.sum % q = i)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by simpa using hcov t ht1 (by simpa using ht2)
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_res_pow tbl hq hm hB hU hlen hspec hcov k
    have hqpow_pos : 0 < q ^ k := pow_pos hq k
    have hstep := cover_mul_res tbl hq (Nat.mul_pos hm hqpow_pos) (dvd_mul_of_dvd_left hB _)
      (le_trans hU (Nat.le_mul_of_pos_right U hqpow_pos)) hlen hspec ih t ht1
      (by rwa [pow_succ, ← mul_assoc] at ht2)
    rwa [mul_assoc, ← pow_succ] at hstep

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
      have hqb_add : q * b + r = t := by have := Nat.div_add_mod (t - L) q; dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by have : q ≤ q * L := Nat.le_mul_of_pos_right q hL; omega
      have hb_lo : L ≤ b := by
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4; omega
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
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ (Nat.mem_properDivisors.mp (hT1m hy1)).1)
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
      have hqb_add : q * b + r = t := by have := Nat.div_add_mod (t - L) q; dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by have : q ≤ q * L := Nat.le_mul_of_pos_right q hL; omega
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
        have := Nat.lt_of_mul_lt_mul_left h4; omega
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
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ (Nat.mem_properDivisors.mp (hT1m hy1)).1)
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

private lemma prime_not_dvd_pow_list {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime ∧ x.1 ≠ q) →
      ¬ q ∣ (L.map fun x => x.1 ^ x.2).prod
  | [], _ => by simp [hq.not_dvd_one]
  | (p, e) :: rest, h => by
    rw [List.map_cons, List.prod_cons]
    have h0 := h (p, e) (List.mem_cons_self ..)
    have h1 : ¬ q ∣ p ^ e := fun hd => h0.2 ((Nat.prime_dvd_prime_iff_eq hq h0.1).mp (hq.dvd_of_dvd_pow hd)).symm
    have h2 := prime_not_dvd_pow_list hq (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact fun hd => (hq.dvd_mul.mp hd).elim h1 h2


private def resTbl5 : List (List ℕ) :=
  [[], [1], [1, 11], [3], [1, 3]]

private def resTbl11 : List (List ℕ) :=
  [[], [1], [1, 3, 5, 15], [3], [1, 3], [5], [1, 5], [3, 15], [3, 5], [1, 3, 5], [1, 5, 15]]

private def resTbl17 : List (List ℕ) :=
  [[], [1], [3, 5, 11], [3], [1, 3], [5], [1, 5], [1, 3, 5, 15], [3, 5], [1, 3, 5],
   [1, 11, 15], [11], [1, 11], [1, 3, 11, 15], [3, 11], [1, 3, 11], [5, 11]]

private def checkResTbl (q B Rmax : ℕ) (tbl : List (List ℕ)) : Bool :=
  (tbl.length == q) &&
  (List.range q).all (fun i =>
    match tbl[i]? with
    | none => false
    | some row =>
      decide row.Nodup &&
      row.all (fun d => B % d == 0 && decide (d < B) && d % q != 0) &&
      decide (row.sum ≤ Rmax) &&
      (row.sum % q == i))

private lemma checkResTbl_sound {q B Rmax : ℕ} {tbl : List (List ℕ)}
    (h : checkResTbl q B Rmax tbl = true) :
    tbl.length = q ∧
    ∀ (i : ℕ) (hi : i < tbl.length),
      let row := tbl[i]
      row.Nodup ∧ (∀ d ∈ row, d ∣ B ∧ d < B ∧ ¬ q ∣ d) ∧
      row.sum ≤ Rmax ∧ row.sum % q = i := by
  unfold checkResTbl at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h1 := h.2 i (by omega)
  have hget : tbl[i]? = some tbl[i] := List.getElem?_eq_getElem hi
  rw [hget] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true] at h1
  refine ⟨h1.1.1.1, fun d hd => ?_, h1.1.2, h1.2⟩
  have h2 := h1.1.1.2 d hd
  exact ⟨Nat.dvd_of_mod_eq_zero h2.1.1, h2.1.2, fun hdq => h2.2 (Nat.mod_eq_zero_of_dvd hdq)⟩



private lemma resTbl5_ok  : checkResTbl 5  14025 12 resTbl5  = true := by decide
private lemma resTbl11_ok : checkResTbl 11 14025 24 resTbl11 = true := by decide
private lemma resTbl17_ok : checkResTbl 17 14025 30 resTbl17 = true := by decide


private lemma del_le_U9 {n U9 Δ : ℕ} (hU : 14025 * U9 = 12745 * n) (hD : 12 * Δ < n) :
    Δ ≤ U9 := by omega

private lemma case_large_delta {e5 e11 e17 e71 p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he71 : 1 ≤ e71)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_73 : 73 ≤ p1) (hp1_hi : p1 < 326)
    (hp2_79 : 79 ≤ p2) (hp2_hi : p2 < 23961)
    (hp3_83 : 83 ≤ p3) (hp3_hi : p3 < 417296)
    (hp4_89 : 89 ≤ p4) (hp4_hi : p4 < 2098025380)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hDel_lt : 12 * Δ < n) (hDel_ge : 14 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  have h5_s  := checkResTbl_sound resTbl5_ok
  have h11_s := checkResTbl_sound resTbl11_ok
  have h17_s := checkResTbl_sound resTbl17_ok
  have hcov1 := cover_mul_res_pow resTbl5 (by decide) (by decide) (dvd_refl 14025) (by decide)
    h5_s.1 h5_s.2 cover_14025 (e5 - 2)
  set M1 := 14025 * 5 ^ (e5 - 2)
  set U1 := 12745 * 5 ^ (e5 - 2)
  have hM1_pos : 0 < M1 := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 12745 ≤ U1 := Nat.le_mul_of_pos_right 12745 (pow_pos (by decide) _)
  have hcov2 := cover_mul_res_pow resTbl11 (by decide) hM1_pos ⟨5 ^ (e5 - 2), rfl⟩
    (le_trans (by decide) hU1_ge) h11_s.1 h11_s.2 hcov1 (e11 - 1)
  set M2 := M1 * 11 ^ (e11 - 1)
  set U2 := U1 * 11 ^ (e11 - 1)
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (pow_pos (by decide) _)
  have hU2_ge : 12745 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (pow_pos (by decide) _))
  have hcov3 := cover_mul_res_pow resTbl17 (by decide) hM2_pos
    ⟨5 ^ (e5 - 2) * 11 ^ (e11 - 1), by dsimp only [M2, M1]; ring⟩
    (le_trans (by decide) hU2_ge) h17_s.1 h17_s.2 hcov2 (e17 - 1)
  set M3 := M2 * 17 ^ (e17 - 1)
  set U3 := U2 * 17 ^ (e17 - 1)
  have hM3_pos : 0 < M3 := Nat.mul_pos hM2_pos (pow_pos (by decide) _)
  have hU3_ge : 12745 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_right U2 (pow_pos (by decide) _))
  have he5_eq  : e5 - 2 + 2 = e5 := Nat.sub_add_cancel he5
  have he11_eq : e11 - 1 + 1 = e11 := Nat.sub_add_cancel he11
  have he17_eq : e17 - 1 + 1 = e17 := Nat.sub_add_cancel he17
  have hM3_eq : M3 = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 := by
    have h1 : 5 ^ e5 = 5 ^ (e5 - 2) * 25 := by (conv_lhs => rw [← he5_eq, pow_add]); ring
    have h2 : 11 ^ e11 = 11 ^ (e11 - 1) * 11 := by conv_lhs => rw [← he11_eq]; rw [pow_succ]
    have h3 : 17 ^ e17 = 17 ^ (e17 - 1) * 17 := by conv_lhs => rw [← he17_eq]; rw [pow_succ]
    dsimp only [M3, M2, M1]; rw [h1, h2, h3]; ring
  have h71_nd : ¬ 71 ∣ M3 := by
    have hL := prime_not_dvd_pow_list (q := 71) (by decide)
      (L := [(3, 1), (5, e5), (11, e11), (17, e17)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩))
    convert hL using 2; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov4 := cover_mul_prime_pow hM3_pos (by decide : 2 ≤ 71) he71 (by decide : 1 ≤ 14) h71_nd
    (le_trans (by decide) (Nat.le_succ_of_le hU3_ge)) hcov3
  set M4 := M3 * 71 ^ e71
  set U4 := U3 * 71 ^ e71
  have hM4_pos : 0 < M4 := Nat.mul_pos hM3_pos (pow_pos (by decide) _)
  have h71_ge : 71 ≤ 71 ^ e71 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 71) he71
  have hU4_ge : 904895 ≤ U4 := le_trans (by norm_num) (Nat.mul_le_mul hU3_ge h71_ge)
  have hp1_nd : ¬ p1 ∣ M4 := by
    have hL := prime_not_dvd_pow_list hp1_p
      (L := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp1_73)⟩))
    convert hL using 2; dsimp only [M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hU4_p1 : 14 + p1 * 14 ≤ U4 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 14 (le_of_lt hp1_hi)) 14)
      (le_trans (by decide) (Nat.le_succ_of_le hU4_ge))
  have hcov5 := cover_mul_prime_pow hM4_pos (le_trans (by decide) hp1_73) ha1 (by decide : 1 ≤ 14) hp1_nd hU4_p1 hcov4
  set M5 := M4 * p1 ^ a1
  set U5 := U4 * p1 ^ a1
  have hM5_pos : 0 < M5 := Nat.mul_pos hM4_pos (pow_pos hp1_p.pos _)
  have hp1a_ge : 73 ≤ p1 ^ a1 := le_trans hp1_73 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have hU5_ge : 66057335 ≤ U5 := le_trans (by norm_num) (Nat.mul_le_mul hU4_ge hp1a_ge)
  have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
  have hp2_nd : ¬ p2 ∣ M5 := by
    have hL := prime_not_dvd_pow_list hp2_p
      (L := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_79)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_79)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_79)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_79)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_79)⟩
        · exact ⟨hp1_p, Nat.ne_of_lt hp1_lt_p2⟩)
    convert hL using 2; dsimp only [M5, M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hU5_p2 : 14 + p2 * 14 ≤ U5 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 14 (le_of_lt hp2_hi)) 14)
      (le_trans (by decide) (Nat.le_succ_of_le hU5_ge))
  have hcov6 := cover_mul_prime_pow hM5_pos (le_trans (by decide) hp2_79) ha2 (by decide : 1 ≤ 14) hp2_nd hU5_p2 hcov5
  set M6 := M5 * p2 ^ a2
  set U6 := U5 * p2 ^ a2
  have hM6_pos : 0 < M6 := Nat.mul_pos hM5_pos (pow_pos hp2_p.pos _)
  have hp2a_ge : 79 ≤ p2 ^ a2 := le_trans hp2_79 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have hU6_ge : 5218529465 ≤ U6 := le_trans (by norm_num) (Nat.mul_le_mul hU5_ge hp2a_ge)
  have hp2_lt_p3 : p2 < p3 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
  have hp1_lt_p3 : p1 < p3 := lt_trans hp1_lt_p2 hp2_lt_p3
  have hp3_nd : ¬ p3 ∣ M6 := by
    have hL := prime_not_dvd_pow_list hp3_p
      (L := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1), (p2, a2)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_83)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_83)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_83)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_83)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_83)⟩
        · exact ⟨hp1_p, Nat.ne_of_lt hp1_lt_p3⟩
        · exact ⟨hp2_p, Nat.ne_of_lt hp2_lt_p3⟩)
    convert hL using 2; dsimp only [M6, M5, M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hU6_p3 : 14 + p3 * 14 ≤ U6 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 14 (le_of_lt hp3_hi)) 14)
      (le_trans (by decide) (Nat.le_succ_of_le hU6_ge))
  have hcov7 := cover_mul_prime_pow hM6_pos (le_trans (by decide) hp3_83) ha3 (by decide : 1 ≤ 14) hp3_nd hU6_p3 hcov6
  set M7 := M6 * p3 ^ a3
  set U7 := U6 * p3 ^ a3
  have hM7_pos : 0 < M7 := Nat.mul_pos hM6_pos (pow_pos hp3_p.pos _)
  have hp3a_ge : 83 ≤ p3 ^ a3 := le_trans hp3_83 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have hU7_ge : 433137945595 ≤ U7 := le_trans (by norm_num) (Nat.mul_le_mul hU6_ge hp3a_ge)
  have hp3_lt_p4 : p3 < p4 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp34
  have hp2_lt_p4 : p2 < p4 := lt_trans hp2_lt_p3 hp3_lt_p4
  have hp1_lt_p4 : p1 < p4 := lt_trans hp1_lt_p3 hp3_lt_p4
  have hp4_nd : ¬ p4 ∣ M7 := by
    have hL := prime_not_dvd_pow_list hp4_p
      (L := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1), (p2, a2), (p3, a3)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp4_89)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp4_89)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp4_89)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp4_89)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp4_89)⟩
        · exact ⟨hp1_p, Nat.ne_of_lt hp1_lt_p4⟩
        · exact ⟨hp2_p, Nat.ne_of_lt hp2_lt_p4⟩
        · exact ⟨hp3_p, Nat.ne_of_lt hp3_lt_p4⟩)
    convert hL using 2; dsimp only [M7, M6, M5, M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hU7_p4 : 14 + p4 * 14 ≤ U7 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 14 (le_of_lt hp4_hi)) 14)
      (le_trans (by decide) (Nat.le_succ_of_le hU7_ge))
  have hcov8 := cover_mul_prime_pow hM7_pos (le_trans (by decide) hp4_89) ha4 (by decide : 1 ≤ 14) hp4_nd hU7_p4 hcov7
  have hMn : M7 * p4 ^ a4 = n := by
    rw [hn_eq]; dsimp only [M7, M6, M5, M4]; rw [hM3_eq]
  have hU8_eq : 14025 * (U7 * p4 ^ a4) = 12745 * n := by
    rw [← hMn]; dsimp only [U7, U6, U5, U4, U3, U2, U1, M7, M6, M5, M4, M3, M2, M1]; ring
  have hDel_le : Δ ≤ U7 * p4 ^ a4 := del_le_U9 hU8_eq hDel_lt
  rw [hMn] at hcov8
  exact hcov8 Δ hDel_ge hDel_le


/- ### Part 3: Compact kernel certificate for `Δ ∈ {2, 10}` with depth-9 mod-6 binary tree -/

private def primesP1 : List ℕ :=
  [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

private def primesP2 : List ℕ :=
  [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389]

private def primesP3 : List ℕ :=
  [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401]

private def checkPrimeOrDiv1 (k : ℕ) : Bool :=
  primesP1.any (fun q => q == k) ||
    ([2, 3, 5, 7, 11, 13] : List ℕ).any (fun d => decide (d < k) && (k % d == 0))

private lemma checkPrimesP1a : (List.range 57).all (fun i => checkPrimeOrDiv1 (73 + i)) = true := by decide
private lemma checkPrimesP1b : (List.range 57).all (fun i => checkPrimeOrDiv1 (130 + i)) = true := by decide

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (h73 : 73 ≤ p) (hhi : p < 187) :
    p ∈ primesP1 := by
  have h : checkPrimeOrDiv1 p = true := by
    by_cases h1 : p < 130
    · simpa [show 73 + (p - 73) = p by omega] using List.all_eq_true.mp checkPrimesP1a (p - 73) (List.mem_range.mpr (by omega))
    · simpa [show 130 + (p - 130) = p by omega] using List.all_eq_true.mp checkPrimesP1b (p - 130) (List.mem_range.mpr (by omega))
  unfold checkPrimeOrDiv1 at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨q, hq, rfl⟩ | ⟨d, hd, hdk, hmod⟩
  · exact hq
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def checkPrimeOrDiv2 (k : ℕ) : Bool :=
  primesP2.any (fun q => q == k) ||
    ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).any (fun d => decide (d < k) && (k % d == 0))

private lemma checkPrimesP2_1 : (List.range 79).all (fun i => checkPrimeOrDiv2 (79 + i)) = true := by decide
private lemma checkPrimesP2_2 : (List.range 79).all (fun i => checkPrimeOrDiv2 (158 + i)) = true := by decide
private lemma checkPrimesP2_3 : (List.range 79).all (fun i => checkPrimeOrDiv2 (237 + i)) = true := by decide
private lemma checkPrimesP2_4 : (List.range 78).all (fun i => checkPrimeOrDiv2 (316 + i)) = true := by decide

private lemma mem_primesP2 {p : ℕ} (hp : p.Prime) (h79 : 79 ≤ p) (hhi : p < 394) :
    p ∈ primesP2 := by
  have h : checkPrimeOrDiv2 p = true := by
    by_cases h1 : p < 158
    · simpa [show 79 + (p - 79) = p by omega] using List.all_eq_true.mp checkPrimesP2_1 (p - 79) (List.mem_range.mpr (by omega))
    · by_cases h2 : p < 237
      · simpa [show 158 + (p - 158) = p by omega] using List.all_eq_true.mp checkPrimesP2_2 (p - 158) (List.mem_range.mpr (by omega))
      · by_cases h3 : p < 316
        · simpa [show 237 + (p - 237) = p by omega] using List.all_eq_true.mp checkPrimesP2_3 (p - 237) (List.mem_range.mpr (by omega))
        · simpa [show 316 + (p - 316) = p by omega] using List.all_eq_true.mp checkPrimesP2_4 (p - 316) (List.mem_range.mpr (by omega))
  unfold checkPrimeOrDiv2 at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨q, hq, rfl⟩ | ⟨d, hd, hdk, hmod⟩
  · exact hq
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def checkPrimeOrDiv3 (k : ℕ) : Bool :=
  primesP3.any (fun q => q == k) ||
    ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).any (fun d => decide (d < k) && (k % d == 0))

private lemma checkPrimesP3_1 : (List.range 80).all (fun i => checkPrimeOrDiv3 (83 + i)) = true := by decide
private lemma checkPrimesP3_2 : (List.range 80).all (fun i => checkPrimeOrDiv3 (163 + i)) = true := by decide
private lemma checkPrimesP3_3 : (List.range 80).all (fun i => checkPrimeOrDiv3 (243 + i)) = true := by decide
private lemma checkPrimesP3_4 : (List.range 80).all (fun i => checkPrimeOrDiv3 (323 + i)) = true := by decide

private lemma mem_primesP3 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) (hhi : p < 403) :
    p ∈ primesP3 := by
  have h : checkPrimeOrDiv3 p = true := by
    by_cases h1 : p < 163
    · simpa [show 83 + (p - 83) = p by omega] using List.all_eq_true.mp checkPrimesP3_1 (p - 83) (List.mem_range.mpr (by omega))
    · by_cases h2 : p < 243
      · simpa [show 163 + (p - 163) = p by omega] using List.all_eq_true.mp checkPrimesP3_2 (p - 163) (List.mem_range.mpr (by omega))
      · by_cases h3 : p < 323
        · simpa [show 243 + (p - 243) = p by omega] using List.all_eq_true.mp checkPrimesP3_3 (p - 243) (List.mem_range.mpr (by omega))
        · simpa [show 323 + (p - 323) = p by omega] using List.all_eq_true.mp checkPrimesP3_4 (p - 323) (List.mem_range.mpr (by omega))
  unfold checkPrimeOrDiv3 at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨q, hq, rfl⟩ | ⟨d, hd, hdk, hmod⟩
  · exact hq
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def badSmall (x : ℕ) : Bool :=
  x % 3 == 0 || x % 11 == 0 || x % 17 == 0 || x % 71 == 0 || x % 25 == 0

private def checkOneD (M8 S8 p3 d : ℕ) : Bool :=
  let D := 2 * M8 - S8
  if (S8 - d) % D == 0 then false
  else
    let q := S8 / D + 1
    if q < p3 + 2 then true
    else ([2, 3, 4] : List ℕ).all (fun a4 =>
      if lim21 ≤ M8 * q ^ a4 then true
      else S8 * sigmaPE q a4 != 2 * M8 * q ^ a4 + d)

private def checkM8 (M7 S7 p3 a3 : ℕ) : Bool :=
  let M8 := M7 * p3 ^ a3
  if lim21 ≤ M8 * (p3 + 2) then true
  else
    let sp3 := sigmaPE p3 a3
    if badSmall sp3 then true
    else
      let S8 := S7 * sp3
      if 2 * M8 ≤ S8 then true
      else if badSmall S8 then true
      else if S8 * (p3 + 2) ≤ 2 * M8 * (p3 + 1) then true
      else checkOneD M8 S8 p3 2 && checkOneD M8 S8 p3 10

private def checkM8_a1 (M7 S7 p3 : ℕ) : Bool :=
  if p3 % 5 == 0 || p3 % 7 == 0 || p3 % 11 == 0 || p3 % 13 == 0 || p3 % 17 == 0 || p3 % 19 == 0 || p3 % 23 == 0 then true
  else if (p3 + 1) % 11 == 0 || (p3 + 1) % 17 == 0 || (p3 + 1) % 71 == 0 || (p3 + 1) % 25 == 0 then true
  else
    let M8 := M7 * p3
    if lim21 ≤ M8 * (p3 + 2) then true
    else
      let S8 := S7 * (p3 + 1)
      if 2 * M8 ≤ S8 then true
      else if S8 * (p3 + 2) ≤ 2 * M8 * (p3 + 1) then true
      else
        let D8 := 2 * M8 - S8
        (S8 - 2) % D8 != 0 && (S8 - 10) % D8 != 0

private def checkMod6Pow2 (M7 S7 : ℕ) : ℕ → ℕ → Bool
  | 0, p3 =>
    if lim21 ≤ M7 * p3 * (p3 + 2) then true
    else if S7 * p3 * (p3 + 2) ≤ 2 * M7 * (p3 - 1) * (p3 + 1) then true
    else checkM8_a1 M7 S7 p3
  | k + 1, p3 =>
    if lim21 ≤ M7 * p3 * (p3 + 2) then true
    else if S7 * p3 * (p3 + 2) ≤ 2 * M7 * (p3 - 1) * (p3 + 1) then true
    else checkMod6Pow2 M7 S7 k p3 && checkMod6Pow2 M7 S7 k (p3 + 6 * 2 ^ k)

private def checkM7 (M6 S6 p2 a2 : ℕ) : Bool :=
  let M7 := M6 * p2 ^ a2
  if lim21 ≤ M7 * (p2 + 2) * (p2 + 4) then true
  else
    let sp2 := sigmaPE p2 a2
    if badSmall sp2 then true
    else
      let S7 := S6 * sp2
      if 2 * M7 ≤ S7 then true
      else if badSmall S7 then true
      else if S7 * (p2 + 2) * (p2 + 4) ≤ 2 * M7 * (p2 + 1) * (p2 + 3) then true
      else
        ((decide (lim21 ≤ M7 * 403 * 405) || decide (S7 * 403 * 405 ≤ 2 * M7 * 402 * 404)) ||
         (decide (lim21 ≤ M7 * 403 * 403 * 405) &&
          (decide (lim21 ≤ M7 * 3475 * 3477) || decide (S7 * 3475 * 3477 ≤ 2 * M7 * 3474 * 3476)) &&
          checkMod6Pow2 M7 S7 9 403)) &&
        primesP3.all (fun p3 =>
          if p3 ≤ p2 then true
          else ([1, 2, 3, 4] : List ℕ).all (fun a3 => checkM8 M7 S7 p3 a3))

private def checkM6 (M5 S5 p1 a1 : ℕ) : Bool :=
  let M6 := M5 * p1 ^ a1
  if lim21 ≤ M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
  else
    let sp1 := sigmaPE p1 a1
    if badSmall sp1 then true
    else
      let S6 := S5 * sp1
      if 2 * M6 ≤ S6 then true
      else if badSmall S6 then true
      else if S6 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M6 * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
      else
        (decide (lim21 ≤ M6 * 394 * 396 * 398) || decide (S6 * 394 * 396 * 398 ≤ 2 * M6 * 393 * 395 * 397)) &&
        primesP2.all (fun p2 =>
          if p2 ≤ p1 then true
          else ([1, 2, 3, 4] : List ℕ).all (fun a2 => checkM7 M6 S6 p2 a2))

private def checkM5 (e5 e11 e17 e71 : ℕ) : Bool :=
  let M5 := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71
  if lim21 ≤ M5 * 42600829 then true
  else
    let S5 := 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71
    if 2 * M5 ≤ S5 then true
    else if badSmall S5 then true
    else
      (decide (lim21 ≤ M5 * 187 * 189 * 191 * 193) || decide (S5 * 187 * 189 * 191 * 193 ≤ 2 * M5 * 186 * 188 * 190 * 192)) &&
      primesP1.all (fun p1 => ([1, 2, 3, 4] : List ℕ).all (fun a1 => checkM6 M5 S5 p1 a1))

private def checkSliceE5 (e5s : List ℕ) : Bool :=
  e5s.all (fun e5 =>
    if badSmall (sigmaPE 5 e5) then true else
  ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).all (fun e11 =>
    if badSmall (sigmaPE 11 e11) then true else
  ([1, 2, 3, 4, 5, 6] : List ℕ).all (fun e17 =>
    if badSmall (sigmaPE 17 e17) then true else
  ([1, 2, 3, 4] : List ℕ).all (fun e71 =>
    if badSmall (sigmaPE 71 e71) then true else
    checkM5 e5 e11 e17 e71))))

private lemma checkSmall_e5_2  : checkSliceE5 [2] = true := by decide
private lemma checkSmall_e5_hi : checkSliceE5 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = true := by decide

private lemma extract_checkSliceE5 {e5s : List ℕ} {e5 e11 e17 e71 : ℕ}
    (h : checkSliceE5 e5s = true)
    (h5  : e5  ∈ e5s)
    (h11 : e11 ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ))
    (h17 : e17 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ))
    (h71 : e71 ∈ ([1, 2, 3, 4] : List ℕ))
    (hb5  : badSmall (sigmaPE 5 e5)   = false)
    (hb11 : badSmall (sigmaPE 11 e11) = false)
    (hb17 : badSmall (sigmaPE 17 e17) = false)
    (hb71 : badSmall (sigmaPE 71 e71) = false) :
    checkM5 e5 e11 e17 e71 = true := by
  unfold checkSliceE5 at h
  have c0 := List.all_eq_true.mp h e5 h5
  simp only [hb5, Bool.false_eq_true, ↓reduceIte] at c0
  have c1 := List.all_eq_true.mp c0 e11 h11
  simp only [hb11, Bool.false_eq_true, ↓reduceIte] at c1
  have c2 := List.all_eq_true.mp c1 e17 h17
  simp only [hb17, Bool.false_eq_true, ↓reduceIte] at c2
  have c3 := List.all_eq_true.mp c2 e71 h71
  simp only [hb71, Bool.false_eq_true, ↓reduceIte] at c3
  exact c3

private lemma ab_mono_pair {M7 S7 q p3 : ℕ} (hq2 : 2 ≤ q) (hqp : q ≤ p3)
    (hab : 2 * M7 * (p3 - 1) * (p3 + 1) < S7 * p3 * (p3 + 2)) :
    2 * M7 * (q - 1) * (q + 1) < S7 * q * (q + 2) := by
  have h1 : p3 * (q - 1) ≤ q * (p3 - 1) := ratio_le_of_le (by omega) hqp
  have h2 : (p3 + 2) * (q + 1) ≤ (q + 2) * (p3 + 1) := by
    simpa [show q + 2 - 1 = q + 1 by rfl, show p3 + 2 - 1 = p3 + 1 by rfl] using
      ratio_le_of_le (a := q + 2) (b := p3 + 2) (by omega) (by omega)
  have hq_pos : 0 < q * (q + 2) := Nat.mul_pos (by omega) (by omega)
  have hlt : (2 * M7 * (q - 1) * (q + 1)) * (p3 * (p3 + 2)) < (S7 * q * (q + 2)) * (p3 * (p3 + 2)) := by
    calc (2 * M7 * (q - 1) * (q + 1)) * (p3 * (p3 + 2))
        = (2 * M7) * ((p3 * (q - 1)) * ((p3 + 2) * (q + 1))) := by ring
      _ ≤ (2 * M7) * ((q * (p3 - 1)) * ((q + 2) * (p3 + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (2 * M7 * (p3 - 1) * (p3 + 1)) * (q * (q + 2)) := by ring
      _ < (S7 * p3 * (p3 + 2)) * (q * (q + 2)) := Nat.mul_lt_mul_of_pos_right hab hq_pos
      _ = (S7 * q * (q + 2)) * (p3 * (p3 + 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma mod6_eq_one {p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) (h3' : (p + 1) % 3 ≠ 0) :
    p % 6 = 1 := by
  have hdiv : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  have hlt : p % 6 < 6 := Nat.mod_lt p (by decide)
  generalize p % 6 = r at hdiv hlt ⊢
  interval_cases r <;> omega

private lemma checkMod6Pow2_sound {M7 S7 p3 : ℕ}
    (hp3_mod6 : p3 % 6 = 1)
    (hlim : M7 * p3 * (p3 + 2) < lim21)
    (hab : 2 * M7 * (p3 - 1) * (p3 + 1) < S7 * p3 * (p3 + 2)) :
    ∀ (k start : ℕ), 2 ≤ start → start % 6 = 1 → start ≤ p3 → p3 < start + 6 * 2 ^ k →
      checkMod6Pow2 M7 S7 k start = true → checkM8_a1 M7 S7 p3 = true := by
  intro k
  induction k with
  | zero =>
    intro start _ hst_mod hlo hhi hck
    have heq : start = p3 := by
      have : 6 * 2 ^ 0 = 6 := by decide
      omega
    subst heq
    have hnl : ¬ lim21 ≤ M7 * start * (start + 2) := not_le_of_gt hlim
    have hna : ¬ S7 * start * (start + 2) ≤ 2 * M7 * (start - 1) * (start + 1) := not_le_of_gt hab
    unfold checkMod6Pow2 at hck
    simp only [hnl, hna, ↓reduceIte] at hck
    exact hck
  | succ k ih =>
    intro start hst2 hst_mod hlo hhi hck
    have hlim_st : M7 * start * (start + 2) < lim21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hlo) (Nat.add_le_add_right hlo 2)) hlim
    have hab_st : 2 * M7 * (start - 1) * (start + 1) < S7 * start * (start + 2) :=
      ab_mono_pair hst2 hlo hab
    have hnl : ¬ lim21 ≤ M7 * start * (start + 2) := not_le_of_gt hlim_st
    have hna : ¬ S7 * start * (start + 2) ≤ 2 * M7 * (start - 1) * (start + 1) := not_le_of_gt hab_st
    unfold checkMod6Pow2 at hck
    simp only [hnl, hna, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases hlt : p3 < start + 6 * 2 ^ k
    · exact ih start hst2 hst_mod hlo hlt hck.1
    · have hmid_le : start + 6 * 2 ^ k ≤ p3 := Nat.le_of_not_lt hlt
      have hmid_mod : (start + 6 * 2 ^ k) % 6 = 1 := by omega
      have hhi' : p3 < (start + 6 * 2 ^ k) + 6 * 2 ^ k := by
        have : 6 * 2 ^ (k + 1) = 6 * 2 ^ k + 6 * 2 ^ k := by rw [pow_succ]; ring
        omega
      exact ih (start + 6 * 2 ^ k) (by omega) hmid_mod hmid_le hhi' hck.2

private lemma mod_of_two_mul_add {q n s Δ : ℕ} (hqn : q ∣ n) (hs : s = 2 * n + Δ) :
    s % q = Δ % q := by
  rcases hqn with ⟨k, rfl⟩
  rw [hs, show 2 * (q * k) + Δ = Δ + q * (2 * k) by ring, Nat.add_mul_mod_self_left]

private lemma dvd_sub_d_of_a1 {M8 S8 p3 d : ℕ} (hM8_def : S8 < 2 * M8)
    (hlin : S8 * (p3 + 1) = 2 * M8 * p3 + d) : (S8 - d) % (2 * M8 - S8) = 0 := by
  have h1 : (2 * M8 - S8) * p3 + S8 * p3 = 2 * M8 * p3 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM8_def)]
  have h2 : S8 * (p3 + 1) = S8 * p3 + S8 := by ring
  have hDp3 : (2 * M8 - S8) * p3 = S8 - d := by omega
  exact Nat.mod_eq_zero_of_dvd ⟨p3, hDp3.symm⟩

private lemma eq_div_add_one_of_def_ab {M8 S8 p3 a3 : ℕ} (hp3 : 2 ≤ p3)
    (hM8_def : S8 < 2 * M8) (hM8p3_def : S8 * (p3 + 1) < 2 * (M8 * p3))
    (hAb : 2 * M8 * p3 ^ a3 < S8 * sigmaPE p3 a3) :
    p3 = S8 / (2 * M8 - S8) + 1 := by
  set D := 2 * M8 - S8
  have hD_pos : 0 < D := by omega
  have hS8_lt_Dp3 : S8 < D * p3 := by
    have h1 : D * p3 + S8 * p3 = 2 * M8 * p3 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM8_def)]
    have h2 : S8 * (p3 + 1) = S8 * p3 + S8 := by ring
    have h3 : 2 * (M8 * p3) = 2 * M8 * p3 := by ring
    omega
  have hDp3_lt_S8 : D * (p3 - 1) < S8 := by
    have hsig_lt : sigmaPE p3 a3 * (p3 - 1) < p3 * p3 ^ a3 := sigmaPE_mul_sub_lt (by omega) a3
    have hS8_pos : 0 < S8 := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hAb)
    have hmul : (2 * M8 * (p3 - 1)) * p3 ^ a3 < (S8 * p3) * p3 ^ a3 := by
      calc (2 * M8 * (p3 - 1)) * p3 ^ a3
          = (2 * M8 * p3 ^ a3) * (p3 - 1) := by ring
        _ < (S8 * sigmaPE p3 a3) * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hAb (by omega)
        _ = S8 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ < S8 * (p3 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hsig_lt hS8_pos
        _ = (S8 * p3) * p3 ^ a3 := by ring
    have h2m : 2 * M8 * (p3 - 1) < S8 * p3 := Nat.lt_of_mul_lt_mul_right hmul
    have h1 : D * (p3 - 1) + S8 * (p3 - 1) = 2 * M8 * (p3 - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM8_def)]
    have h2 : S8 * p3 = S8 * (p3 - 1) + S8 := by
      have : p3 = (p3 - 1) + 1 := by omega
      conv_lhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdm : D * (S8 / D) + S8 % D = S8 := Nat.div_add_mod S8 D
  have hml : S8 % D < D := Nat.mod_lt S8 hD_pos
  have hlt1 : D * (p3 - 1) < D * (S8 / D + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hlt2 : D * (S8 / D) < D * p3 := by omega
  have h1 : p3 - 1 < S8 / D + 1 := Nat.lt_of_mul_lt_mul_left hlt1
  have h2 : S8 / D < p3 := Nat.lt_of_mul_lt_mul_left hlt2
  omega

private lemma checkOneD_sound {M8 S8 p2 p3 a3 d : ℕ}
    (hp3_ge : 2 ≤ p3) (hp23 : p2 + 2 ≤ p3) (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 4)
    (hM8_def : S8 < 2 * M8)
    (hM8p3_def : 2 ≤ a3 → S8 * (p3 + 1) < 2 * (M8 * p3))
    (hlim : M8 * p3 ^ a3 < lim21)
    (hlin : S8 * sigmaPE p3 a3 = 2 * M8 * p3 ^ a3 + d)
    (hd_pos : 0 < d)
    (hck : checkOneD M8 S8 p2 d = true) : False := by
  set D := 2 * M8 - S8
  unfold checkOneD at hck
  change (if (S8 - d) % D == 0 then false
    else if S8 / D + 1 < p2 + 2 then true
    else ([2, 3, 4] : List ℕ).all (fun a3 =>
      if lim21 ≤ M8 * (S8 / D + 1) ^ a3 then true
      else S8 * sigmaPE (S8 / D + 1) a3 != 2 * M8 * (S8 / D + 1) ^ a3 + d)) = true at hck
  have hmod : (S8 - d) % D ≠ 0 := by
    intro h0; simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hck
  by_cases ha3_1 : a3 = 1
  · subst ha3_1
    have hsp1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    rw [hsp1, pow_one] at hlin
    exact hmod (dvd_sub_d_of_a1 hM8_def hlin)
  · have ha3_ge2 : 2 ≤ a3 := by omega
    have hAb : 2 * M8 * p3 ^ a3 < S8 * sigmaPE p3 a3 := by rw [hlin]; omega
    have hp3_eq : p3 = S8 / D + 1 := eq_div_add_one_of_def_ab hp3_ge hM8_def (hM8p3_def ha3_ge2) hAb
    have hmodb : ((S8 - d) % D == 0) = false := beq_false_of_ne hmod
    have hnot_lt : ¬ S8 / D + 1 < p2 + 2 := not_lt_of_ge (by rw [← hp3_eq]; exact hp23)
    simp only [hmodb, Bool.false_eq_true, hnot_lt, ↓reduceIte] at hck
    have hmem : a3 ∈ ([2, 3, 4] : List ℕ) := by interval_cases a3 <;> decide
    have hall := List.all_eq_true.mp hck a3 hmem
    have hnot_lim : ¬ lim21 ≤ M8 * (S8 / D + 1) ^ a3 := not_le_of_gt (by rw [← hp3_eq]; exact hlim)
    simp only [hnot_lim, ↓reduceIte, bne_iff_ne, ne_eq] at hall
    exact hall (by rw [← hp3_eq]; exact hlin)




/- ### Part 4: Isolated `Δ ∈ {2, 10}` refutation and main box-closure proof (`H3`) -/

private lemma case_small_2_10 {e5 e11 e17 e71 p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he5_lo : 2 ≤ e5) (he11_lo : 1 ≤ e11) (he17_lo : 1 ≤ e17) (he71_lo : 1 ≤ e71)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3) (ha4_pos : 0 < a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp4_p : p4.Prime)
    (hp1_73 : 73 ≤ p1) (hp2_79 : 79 ≤ p2) (hp3_83 : 83 ≤ p3) (hp4_89 : 89 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hn_lt : n < lim21)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hsig_d : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hDel_val : Δ = 2 ∨ Δ = 10)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (h140_dvd : 14025 ∣ n)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    False := by
  have h5e  : 25 ≤ 5 ^ e5   := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo)
  have h11e : 11 ≤ 11 ^ e11 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) he11_lo
  have h17e : 17 ≤ 17 ^ e17 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) he17_lo
  have h71e : 71 ≤ 71 ^ e71 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 71) he71_lo
  have hp1a : 73 ^ a1 ≤ p1 ^ a1 := Nat.pow_le_pow_left hp1_73 a1
  have hp2a : 79 ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left hp2_79 a2
  have hp3a : 83 ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left hp3_83 a3
  have hp4a : 89 ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left hp4_89 a4
  have hp1a1 : 73 ≤ p1 ^ a1 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 73) ha1_pos) hp1a
  have hp2a1 : 79 ≤ p2 ^ a2 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 79) ha2_pos) hp2a
  have hp3a1 : 83 ≤ p3 ^ a3 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 83) ha3_pos) hp3a
  have hp4a1 : 89 ≤ p4 ^ a4 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 89) ha4_pos) hp4a
  have hnd_dvd : ∀ q : ℕ, q ∣ n → Δ % q ≠ 0 → ¬ q ∣ ∑ d ∈ n.divisors, d := fun q hqn hmod hqs => by
    have h0 := Nat.mod_eq_zero_of_dvd hqs
    rw [mod_of_two_mul_add hqn hsig_d] at h0; exact hmod h0
  have h3_n  : 3 ∣ n  := dvd_trans (by decide : 3 ∣ 14025) h140_dvd
  have h25_n : 25 ∣ n := dvd_trans (by decide : 25 ∣ 14025) h140_dvd
  have h11_n : 11 ∣ n := dvd_trans (by decide : 11 ∣ 14025) h140_dvd
  have h17_n : 17 ∣ n := dvd_trans (by decide : 17 ∣ 14025) h140_dvd
  have h71_n : 71 ∣ n := by
    rcases dvd_pow_self 71 (Nat.ne_of_gt he71_lo) with ⟨k, hk⟩
    exact ⟨3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hk]; ring⟩
  have h3_nd  : ¬ 3 ∣ ∑ d ∈ n.divisors, d  := hnd_dvd 3  h3_n  (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h11_nd : ¬ 11 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 11 h11_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h17_nd : ¬ 17 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 17 h17_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h71_nd : ¬ 71 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 71 h71_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h25_nd : ¬ 25 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 25 h25_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have hbad : ∀ x : ℕ, x ∣ ∑ d ∈ n.divisors, d → badSmall x = false := fun x hxd => by
    simp only [badSmall, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨fun h => h3_nd  (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd),
              fun h => h11_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
             fun h => h17_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
            fun h => h71_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
           fun h => h25_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩
  have he5_hi : e5 ≤ 12 := by
    by_contra hgt
    have f : 5 ^ 13 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 f) h11e) h17e) h71e) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have he11_hi : e11 ≤ 8 := by
    by_contra hgt
    have f : 11 ^ 9 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) f) h17e) h71e) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have he17_hi : e17 ≤ 6 := by
    by_contra hgt
    have f : 17 ^ 7 ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) f) h71e) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have he71_hi : e71 ≤ 4 := by
    by_contra hgt
    have f : 71 ^ 5 ≤ 71 ^ e71 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) f) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha1_hi : a1 ≤ 4 := by
    by_contra hgt
    have f : 73 ^ 5 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp1a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) f) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha2_hi : a2 ≤ 4 := by
    by_contra hgt
    have f : 79 ^ 5 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp2a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) hp1a1) f) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha3_hi : a3 ≤ 4 := by
    by_contra hgt
    have f : 83 ^ 5 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp3a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) hp1a1) hp2a1) f) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha4_hi : a4 ≤ 4 := by
    by_contra hgt
    have f : 89 ^ 5 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp4a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) hp1a1) hp2a1) hp3a1) f)
    exact not_lt_of_ge hbig hn_lt
  have hm11 : e11 ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) := by interval_cases e11 <;> decide
  have hm17 : e17 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by interval_cases e17 <;> decide
  have hm71 : e71 ∈ ([1, 2, 3, 4] : List ℕ) := by interval_cases e71 <;> decide
  have hma1 : a1  ∈ ([1, 2, 3, 4] : List ℕ) := by interval_cases a1 <;> decide
  have hma2 : a2  ∈ ([1, 2, 3, 4] : List ℕ) := by interval_cases a2 <;> decide
  have hma3 : a3  ∈ ([1, 2, 3, 4] : List ℕ) := by interval_cases a3 <;> decide
  have hbs5  : badSmall (sigmaPE 5 e5)   = false := hbad _ ⟨4 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; ring⟩
  have hbs11 : badSmall (sigmaPE 11 e11) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 17 e17 * sigmaPE 71 e71 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; ring⟩
  have hbs17 : badSmall (sigmaPE 17 e17) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 71 e71 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; ring⟩
  have hbs71 : badSmall (sigmaPE 71 e71) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; ring⟩
  have hck5 : checkM5 e5 e11 e17 e71 = true := by
    by_cases he5_2 : e5 = 2
    · exact extract_checkSliceE5 checkSmall_e5_2 (by rw [he5_2]; decide) hm11 hm17 hm71 hbs5 hbs11 hbs17 hbs71
    · have hm5_hi : e5 ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ) := by
        interval_cases e5 <;> first | exact absurd rfl he5_2 | decide
      exact extract_checkSliceE5 checkSmall_e5_hi hm5_hi hm11 hm17 hm71 hbs5 hbs11 hbs17 hbs71
  set M5 := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71
  set S5 := 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71
  set M6 := M5 * p1 ^ a1
  set S6 := S5 * sigmaPE p1 a1
  set M7 := M6 * p2 ^ a2
  set S7 := S6 * sigmaPE p2 a2
  set M8 := M7 * p3 ^ a3
  set S8 := S7 * sigmaPE p3 a3
  have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
  have hp2_lt_p3 : p2 < p3 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
  have hp3_lt_p4 : p3 < p4 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp34
  have hp1_lt_p3 : p1 < p3 := lt_trans hp1_lt_p2 hp2_lt_p3
  have hp1_lt_p4 : p1 < p4 := lt_trans hp1_lt_p3 hp3_lt_p4
  have hp2_lt_p4 : p2 < p4 := lt_trans hp2_lt_p3 hp3_lt_p4
  have hM5_def : S5 < 2 * M5 := by
    set L5 : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71)]
    set m5 := (L5.map fun (p, k) => p ^ k).prod
    have hm5_eq : m5 = M5 := by dsimp only [m5, L5, M5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm5_pos : 0 < m5 := by
      rw [hm5_eq]; dsimp only [M5]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)
    have hm5_mem : m5 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hm5_eq]; dsimp only [M5]; ring⟩, ?_⟩
      rw [hn_eq, show M8 * p4 ^ a4 = m5 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by rw [hm5_eq]; dsimp only [M8, M7, M6]; ring]
      exact lt_mul_of_one_lt_right hm5_pos (Nat.lt_of_lt_of_le (by decide : 1 < 73 * 79 * 83 * 89)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1a1 hp2a1) hp3a1) hp4a1))
    have hm5_d := hdef m5 hm5_mem
    have hm5_split : ∑ d ∈ m5.divisors, d = (∑ d ∈ m5.properDivisors, d) + m5 := by
      rw [← Nat.insert_self_properDivisors hm5_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm5_sig : ∑ d ∈ m5.divisors, d = S5 := by
      have hpw5 : L5.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L5]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> (dsimp only; decide)
        · intro x hx; rcases hx with rfl|rfl|rfl <;> (dsimp only; decide)
        · intro x hx; rcases hx with rfl|rfl <;> (dsimp only; decide)
        · intro x hx; subst hx; dsimp only; decide
        · intro _ hx; exact False.elim hx
      have hpr5 : ∀ x ∈ L5, x.1.Prime := by
        intro x hx; simp only [L5, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num
      have h := sum_divisors_pair_list L5 hpw5 hpr5
      change ∑ d ∈ m5.divisors, d = _ at h
      rw [h]; dsimp only [L5, S5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; ring
    rw [← hm5_sig, ← hm5_eq, hm5_split, two_mul]; exact Nat.add_lt_add_right hm5_d m5
  have hM6_def : S6 < 2 * M6 := by
    set L6 : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1)]
    set m6 := (L6.map fun (p, k) => p ^ k).prod
    have hm6_eq : m6 = M6 := by dsimp only [m6, L6, M6, M5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm6_pos : 0 < m6 := by
      rw [hm6_eq]; dsimp only [M6, M5]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)
    have hm6_mem : m6 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hm6_eq]; dsimp only [M6, M5]; ring⟩, ?_⟩
      rw [hn_eq, show M8 * p4 ^ a4 = m6 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by rw [hm6_eq]; dsimp only [M8, M7]; ring]
      exact lt_mul_of_one_lt_right hm6_pos (Nat.lt_of_lt_of_le (by decide : 1 < 79 * 83 * 89) (Nat.mul_le_mul (Nat.mul_le_mul hp2a1 hp3a1) hp4a1))
    have hm6_d := hdef m6 hm6_mem
    have hm6_split : ∑ d ∈ m6.divisors, d = (∑ d ∈ m6.properDivisors, d) + m6 := by
      rw [← Nat.insert_self_properDivisors hm6_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm6_sig : ∑ d ∈ m6.divisors, d = S6 := by
      have hpw6 : L6.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L6]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
        · intro x hx; rcases hx with rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
        · intro x hx; rcases hx with rfl|rfl
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
        · intro x hx; subst hx; exact Nat.lt_of_lt_of_le (by decide) hp1_73
        · intro _ hx; exact False.elim hx
      have hpr6 : ∀ x ∈ L6, x.1.Prime := by
        intro x hx; simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
      have h := sum_divisors_pair_list L6 hpw6 hpr6
      change ∑ d ∈ m6.divisors, d = _ at h
      rw [h]; dsimp only [L6, S6, S5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; ring
    rw [← hm6_sig, ← hm6_eq, hm6_split, two_mul]; exact Nat.add_lt_add_right hm6_d m6
  have hM7_def : S7 < 2 * M7 := by
    set L7 : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1), (p2, a2)]
    set m7 := (L7.map fun (p, k) => p ^ k).prod
    have hm7_eq : m7 = M7 := by dsimp only [m7, L7, M7, M6, M5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm7_pos : 0 < m7 := by
      rw [hm7_eq]; dsimp only [M7, M6, M5]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)
    have hm7_mem : m7 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hm7_eq]; dsimp only [M7, M6, M5]; ring⟩, ?_⟩
      rw [hn_eq, show M8 * p4 ^ a4 = m7 * (p3 ^ a3 * p4 ^ a4) by rw [hm7_eq]; dsimp only [M8]; ring]
      exact lt_mul_of_one_lt_right hm7_pos (Nat.lt_of_lt_of_le (by decide : 1 < 83 * 89) (Nat.mul_le_mul hp3a1 hp4a1))
    have hm7_d := hdef m7 hm7_mem
    have hm7_split : ∑ d ∈ m7.divisors, d = (∑ d ∈ m7.properDivisors, d) + m7 := by
      rw [← Nat.insert_self_properDivisors hm7_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm7_sig : ∑ d ∈ m7.divisors, d = S7 := by
      have hpw7 : L7.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L7]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
          · exact Nat.lt_of_lt_of_le (by decide) hp2_79
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
          · exact Nat.lt_of_lt_of_le (by decide) hp2_79
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
          · exact Nat.lt_of_lt_of_le (by decide) hp2_79
        · intro x hx; rcases hx with rfl|rfl|rfl
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
          · exact Nat.lt_of_lt_of_le (by decide) hp2_79
        · intro x hx; rcases hx with rfl|rfl
          · exact Nat.lt_of_lt_of_le (by decide) hp1_73
          · exact Nat.lt_of_lt_of_le (by decide) hp2_79
        · intro x hx; subst hx; exact hp1_lt_p2
        · intro _ hx; exact False.elim hx
      have hpr7 : ∀ x ∈ L7, x.1.Prime := by
        intro x hx; simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
        · exact hp2_p
      have h := sum_divisors_pair_list L7 hpw7 hpr7
      change ∑ d ∈ m7.divisors, d = _ at h
      rw [h]; dsimp only [L7, S7, S6, S5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; ring
    rw [← hm7_sig, ← hm7_eq, hm7_split, two_mul]; exact Nat.add_lt_add_right hm7_d m7
  -- Step checkM5 -> (p1 < 187) -> checkM6 -> (p2 < 394) -> checkM7 -> (p3 < 403 or checkMod6Pow2)
  have hM5_lim : M5 * 42600829 < lim21 := by
    have hle : M5 * 42600829 ≤ n := by
      rw [hn_eq]; dsimp only [M8, M7, M6]
      calc M5 * 42600829 = M5 * (73 * 79 * 83 * 89) := by norm_num
        _ ≤ M5 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1a1 hp2a1) hp3a1) hp4a1)
        _ = M5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    exact lt_of_le_of_lt hle hn_lt
  have hbs5_all : badSmall S5 = false := hbad S5 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [S8, S7, S6]; ring⟩
  have hck5_unpacked : (lim21 ≤ M5 * 187 * 189 * 191 * 193 ∨ S5 * 187 * 189 * 191 * 193 ≤ 2 * M5 * 186 * 188 * 190 * 192) ∧
      primesP1.all (fun p1 => ([1, 2, 3, 4] : List ℕ).all (fun a1 => checkM6 M5 S5 p1 a1)) = true := by
    unfold checkM5 at hck5
    change (if lim21 ≤ M5 * 42600829 then true
      else if 2 * M5 ≤ S5 then true
      else if badSmall S5 then true
      else (decide (lim21 ≤ M5 * 187 * 189 * 191 * 193) || decide (S5 * 187 * 189 * 191 * 193 ≤ 2 * M5 * 186 * 188 * 190 * 192)) &&
        primesP1.all (fun p1 => ([1, 2, 3, 4] : List ℕ).all (fun a1 => checkM6 M5 S5 p1 a1))) = true at hck5
    have hnl : ¬ lim21 ≤ M5 * 42600829 := not_le_of_gt hM5_lim
    have hnd : ¬ 2 * M5 ≤ S5 := not_le_of_gt hM5_def
    simp only [hnl, hnd, hbs5_all, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck5
    exact hck5
  have hp1_hi : p1 < 187 := by
    by_contra hge
    have hp1_187 : 187 ≤ p1 := Nat.le_of_not_lt hge
    have hp2_189 : 189 ≤ p2 := le_trans (Nat.add_le_add_right hp1_187 2) hp12
    have hp3_191 : 191 ≤ p3 := le_trans (Nat.add_le_add_right hp2_189 2) hp23
    have hp4_193 : 193 ≤ p4 := le_trans (Nat.add_le_add_right hp3_191 2) hp34
    rcases hck5_unpacked.1 with hsz | hab
    · have h1 : 187 ≤ p1 ^ a1 := le_trans hp1_187 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
      have h2 : 189 ≤ p2 ^ a2 := le_trans hp2_189 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
      have h3 : 191 ≤ p3 ^ a3 := le_trans hp3_191 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
      have h4 : 193 ≤ p4 ^ a4 := le_trans hp4_193 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
      have hle : M5 * 187 * 189 * 191 * 193 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 h1) h2) h3) h4
      exact not_lt_of_ge (le_trans hsz hle) hn_lt
    · have ht1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 187) hp1_187 a1
      have ht2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 189) hp2_189 a2
      have ht3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 191) hp3_191 a3
      have ht4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 193) hp4_193 a4
      have hS5_pos : 0 < S5 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
        (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div)))))
      have hlt : (2 * M5 * 186 * 188 * 190 * 192) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
          (S5 * 187 * 189 * 191 * 193) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
        calc (2 * M5 * 186 * 188 * 190 * 192) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
            = (2 * (M5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (186 * 188 * 190 * 192) := by ring
          _ < (S5 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (186 * 188 * 190 * 192) :=
              Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (by decide)
          _ = S5 * ((((sigmaPE p1 a1 * (187 - 1)) * (sigmaPE p2 a2 * (189 - 1))) *
              (sigmaPE p3 a3 * (191 - 1))) * (sigmaPE p4 a4 * (193 - 1))) := by ring
          _ < S5 * ((((p1 ^ a1 * 187) * (p2 ^ a2 * 189)) * (p3 ^ a3 * 191)) * (p4 ^ a4 * 193)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht1 ht2) ht3) ht4) hS5_pos
          _ = (S5 * 187 * 189 * 191 * 193) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      exact not_lt_of_ge hab (Nat.lt_of_mul_lt_mul_right hlt)
  have hck6 : checkM6 M5 S5 p1 a1 = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hck5_unpacked.2 p1 (mem_primesP1 hp1_p hp1_73 hp1_hi)) a1 hma1
  have hp13 : p1 + 4 ≤ p3 := Nat.le_trans (Nat.add_le_add_right hp12 2) hp23
  have hp14 : p1 + 6 ≤ p4 := Nat.le_trans (Nat.add_le_add_right hp13 2) hp34
  have hM6_lim : M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) < lim21 := by
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans hp13 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have h4 : p1 + 6 ≤ p4 ^ a4 := le_trans hp14 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hle : M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 h2) h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hM6_ab : 2 * M6 * (p1 + 1) * (p1 + 3) * (p1 + 5) < S6 * (p1 + 2) * (p1 + 4) * (p1 + 6) := by
    have ht2 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp1_73 2)) hp12 a2
    have ht3 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp1_73 4)) hp13 a3
    have ht4 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp1_73 6)) hp14 a4
    have hS6_pos : 0 < S6 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
      (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div))))
    have hlt : (2 * M6 * (p1 + 1) * (p1 + 3) * (p1 + 5)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        (S6 * (p1 + 2) * (p1 + 4) * (p1 + 6)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      calc (2 * M6 * (p1 + 1) * (p1 + 3) * (p1 + 5)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
          = (2 * (M6 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) := by ring
        _ < (S6 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p1 + 1) * (p1 + 3) * (p1 + 5)) :=
            Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
              (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
        _ = S6 * (((sigmaPE p2 a2 * (p1 + 2 - 1)) * (sigmaPE p3 a3 * (p1 + 4 - 1))) * (sigmaPE p4 a4 * (p1 + 6 - 1))) := by
            rw [show p1 + 2 - 1 = p1 + 1 by rfl, show p1 + 4 - 1 = p1 + 3 by rfl, show p1 + 6 - 1 = p1 + 5 by rfl]; ring
        _ < S6 * (((p2 ^ a2 * (p1 + 2)) * (p3 ^ a3 * (p1 + 4))) * (p4 ^ a4 * (p1 + 6))) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht2 ht3) ht4) hS6_pos
        _ = (S6 * (p1 + 2) * (p1 + 4) * (p1 + 6)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hbsp1 : badSmall (sigmaPE p1 a1) = false := hbad _ ⟨S5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [S8, S7, S6]; ring⟩
  have hbs6  : badSmall S6 = false := hbad S6 ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [S8, S7]; ring⟩
  have hck6_unpacked : (lim21 ≤ M6 * 394 * 396 * 398 ∨ S6 * 394 * 396 * 398 ≤ 2 * M6 * 393 * 395 * 397) ∧
      primesP2.all (fun p2 => if p2 ≤ p1 then true else ([1, 2, 3, 4] : List ℕ).all (fun a2 => checkM7 M6 S6 p2 a2)) = true := by
    unfold checkM6 at hck6
    change (if lim21 ≤ M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
      else if badSmall (sigmaPE p1 a1) then true
      else if 2 * M6 ≤ S6 then true
      else if badSmall S6 then true
      else if S6 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M6 * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
      else (decide (lim21 ≤ M6 * 394 * 396 * 398) || decide (S6 * 394 * 396 * 398 ≤ 2 * M6 * 393 * 395 * 397)) &&
        primesP2.all (fun p2 => if p2 ≤ p1 then true else ([1, 2, 3, 4] : List ℕ).all (fun a2 => checkM7 M6 S6 p2 a2))) = true at hck6
    have hnl : ¬ lim21 ≤ M6 * (p1 + 2) * (p1 + 4) * (p1 + 6) := not_le_of_gt hM6_lim
    have hnd : ¬ 2 * M6 ≤ S6 := not_le_of_gt hM6_def
    have hna : ¬ S6 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M6 * (p1 + 1) * (p1 + 3) * (p1 + 5) := not_le_of_gt hM6_ab
    simp only [hnl, hbsp1, hnd, hbs6, hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck6
    exact hck6
  have hp2_hi : p2 < 394 := by
    by_contra hge
    have hp2_394 : 394 ≤ p2 := Nat.le_of_not_lt hge
    have hp3_396 : 396 ≤ p3 := le_trans (Nat.add_le_add_right hp2_394 2) hp23
    have hp4_398 : 398 ≤ p4 := le_trans (Nat.add_le_add_right hp3_396 2) hp34
    rcases hck6_unpacked.1 with hsz | hab
    · have h2 : 394 ≤ p2 ^ a2 := le_trans hp2_394 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
      have h3 : 396 ≤ p3 ^ a3 := le_trans hp3_396 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
      have h4 : 398 ≤ p4 ^ a4 := le_trans hp4_398 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
      have hle : M6 * 394 * 396 * 398 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 h2) h3) h4
      exact not_lt_of_ge (le_trans hsz hle) hn_lt
    · have ht2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 394) hp2_394 a2
      have ht3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 396) hp3_396 a3
      have ht4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 398) hp4_398 a4
      have hS6_pos : 0 < S6 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
        (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div))))
      have hlt : (2 * M6 * 393 * 395 * 397) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
          (S6 * 394 * 396 * 398) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
        calc (2 * M6 * 393 * 395 * 397) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
            = (2 * (M6 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (393 * 395 * 397) := by ring
          _ < (S6 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (393 * 395 * 397) :=
              Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (by decide)
          _ = S6 * (((sigmaPE p2 a2 * (394 - 1)) * (sigmaPE p3 a3 * (396 - 1))) * (sigmaPE p4 a4 * (398 - 1))) := by ring
          _ < S6 * (((p2 ^ a2 * 394) * (p3 ^ a3 * 396)) * (p4 ^ a4 * 398)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht2 ht3) ht4) hS6_pos
          _ = (S6 * 394 * 396 * 398) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      exact not_lt_of_ge hab (Nat.lt_of_mul_lt_mul_right hlt)
  have hck7 : checkM7 M6 S6 p2 a2 = true := by
    have hp2m := List.all_eq_true.mp hck6_unpacked.2 p2 (mem_primesP2 hp2_p hp2_79 hp2_hi)
    have hnot_le : ¬ p2 ≤ p1 := not_le_of_gt hp1_lt_p2
    simp only [hnot_le, ↓reduceIte] at hp2m
    exact List.all_eq_true.mp hp2m a2 hma2
  have hp24 : p2 + 4 ≤ p4 := Nat.le_trans (Nat.add_le_add_right hp23 2) hp34
  have hM7_lim : M7 * (p2 + 2) * (p2 + 4) < lim21 := by
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have h4 : p2 + 4 ≤ p4 ^ a4 := le_trans hp24 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hle : M7 * (p2 + 2) * (p2 + 4) ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
    exact lt_of_le_of_lt hle hn_lt
  have hM7_ab : 2 * M7 * (p2 + 1) * (p2 + 3) < S7 * (p2 + 2) * (p2 + 4) := by
    have ht3 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp2_79 2)) hp23 a3
    have ht4 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp2_79 4)) hp24 a4
    have hS7_pos : 0 < S7 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div)))
    have hlt : (2 * M7 * (p2 + 1) * (p2 + 3)) * (p3 ^ a3 * p4 ^ a4) < (S7 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by
      calc (2 * M7 * (p2 + 1) * (p2 + 3)) * (p3 ^ a3 * p4 ^ a4)
          = (2 * (M7 * p3 ^ a3 * p4 ^ a4)) * ((p2 + 1) * (p2 + 3)) := by ring
        _ < (S7 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p2 + 1) * (p2 + 3)) :=
            Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        _ = S7 * ((sigmaPE p3 a3 * (p2 + 2 - 1)) * (sigmaPE p4 a4 * (p2 + 4 - 1))) := by
            rw [show p2 + 2 - 1 = p2 + 1 by rfl, show p2 + 4 - 1 = p2 + 3 by rfl]; ring
        _ < S7 * ((p3 ^ a3 * (p2 + 2)) * (p4 ^ a4 * (p2 + 4))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht3 ht4) hS7_pos
        _ = (S7 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hbsp2 : badSmall (sigmaPE p2 a2) = false := hbad _ ⟨S6 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [S8, S7]; ring⟩
  have hbs7  : badSmall S7 = false := hbad S7 ⟨sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [S8]; ring⟩
  have hck7_unpacked :
      ((lim21 ≤ M7 * 403 * 405 ∨ S7 * 403 * 405 ≤ 2 * M7 * 402 * 404) ∨
       ((lim21 ≤ M7 * 403 * 403 * 405 ∧
         (lim21 ≤ M7 * 3475 * 3477 ∨ S7 * 3475 * 3477 ≤ 2 * M7 * 3474 * 3476)) ∧
        checkMod6Pow2 M7 S7 9 403 = true)) ∧
      primesP3.all (fun p3 => if p3 ≤ p2 then true else ([1, 2, 3, 4] : List ℕ).all (fun a3 => checkM8 M7 S7 p3 a3)) = true := by
    unfold checkM7 at hck7
    change (if lim21 ≤ M7 * (p2 + 2) * (p2 + 4) then true
      else if badSmall (sigmaPE p2 a2) then true
      else if 2 * M7 ≤ S7 then true
      else if badSmall S7 then true
      else if S7 * (p2 + 2) * (p2 + 4) ≤ 2 * M7 * (p2 + 1) * (p2 + 3) then true
      else ((decide (lim21 ≤ M7 * 403 * 405) || decide (S7 * 403 * 405 ≤ 2 * M7 * 402 * 404)) ||
            (decide (lim21 ≤ M7 * 403 * 403 * 405) &&
             (decide (lim21 ≤ M7 * 3475 * 3477) || decide (S7 * 3475 * 3477 ≤ 2 * M7 * 3474 * 3476)) &&
             checkMod6Pow2 M7 S7 9 403)) &&
        primesP3.all (fun p3 => if p3 ≤ p2 then true else ([1, 2, 3, 4] : List ℕ).all (fun a3 => checkM8 M7 S7 p3 a3))) = true at hck7
    have hnl : ¬ lim21 ≤ M7 * (p2 + 2) * (p2 + 4) := not_le_of_gt hM7_lim
    have hnd : ¬ 2 * M7 ≤ S7 := not_le_of_gt hM7_def
    have hna : ¬ S7 * (p2 + 2) * (p2 + 4) ≤ 2 * M7 * (p2 + 1) * (p2 + 3) := not_le_of_gt hM7_ab
    simp only [hnl, hbsp2, hnd, hbs7, hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck7
    exact hck7
  have hM8_lim : M8 * (p3 + 2) < lim21 := by
    have h4 : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    exact lt_of_le_of_lt (by rw [hn_eq]; exact Nat.mul_le_mul_left M8 h4) hn_lt
  have hM8_ab : 2 * M8 * (p3 + 1) < S8 * (p3 + 2) := by
    have ht4 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp3_83 2)) hp34 a4
    have hS8_pos : 0 < S8 := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div))
    have hlt : (2 * M8 * (p3 + 1)) * p4 ^ a4 < (S8 * (p3 + 2)) * p4 ^ a4 := by
      calc (2 * M8 * (p3 + 1)) * p4 ^ a4
          = (2 * (M8 * p4 ^ a4)) * (p3 + 1) := by ring
        _ < (S8 * sigmaPE p4 a4) * (p3 + 1) := Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (Nat.succ_pos _)
        _ = S8 * (sigmaPE p4 a4 * (p3 + 2 - 1)) := by rw [show p3 + 2 - 1 = p3 + 1 by rfl]; ring
        _ < S8 * (p4 ^ a4 * (p3 + 2)) := Nat.mul_lt_mul_of_pos_left ht4 hS8_pos
        _ = (S8 * (p3 + 2)) * p4 ^ a4 := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hbsp3 : badSmall (sigmaPE p3 a3) = false := hbad _ ⟨S7 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [S8]; ring⟩
  have hbs8  : badSmall S8 = false := hbad S8 ⟨sigmaPE p4 a4, hsig_eq⟩
  have hlin : S8 * sigmaPE p4 a4 = 2 * M8 * p4 ^ a4 + Δ := by
    rw [← hsig_eq, hsig_d, hn_eq]; ring
  by_cases hp3_lt : p3 < 403
  · have hck8 : checkM8 M7 S7 p3 a3 = true := by
      have hp3m := List.all_eq_true.mp hck7_unpacked.2 p3 (mem_primesP3 hp3_p hp3_83 hp3_lt)
      have hnot_le : ¬ p3 ≤ p2 := not_le_of_gt hp2_lt_p3
      simp only [hnot_le, ↓reduceIte] at hp3m
      exact List.all_eq_true.mp hp3m a3 hma3
    have hckD : checkOneD M8 S8 p3 2 = true ∧ checkOneD M8 S8 p3 10 = true := by
      unfold checkM8 at hck8
      change (if lim21 ≤ M8 * (p3 + 2) then true
        else if badSmall (sigmaPE p3 a3) then true
        else if 2 * M8 ≤ S8 then true
        else if badSmall S8 then true
        else if S8 * (p3 + 2) ≤ 2 * M8 * (p3 + 1) then true
        else checkOneD M8 S8 p3 2 && checkOneD M8 S8 p3 10) = true at hck8
      have hnl : ¬ lim21 ≤ M8 * (p3 + 2) := not_le_of_gt hM8_lim
      have hnd : ¬ 2 * M8 ≤ S8 := not_le_of_gt hM8_def
      have hna : ¬ S8 * (p3 + 2) ≤ 2 * M8 * (p3 + 1) := not_le_of_gt hM8_ab
      simp only [hnl, hbsp3, hnd, hbs8, hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck8
      exact hck8
    have hM8p4_def : 2 ≤ a4 → S8 * (p4 + 1) < 2 * (M8 * p4) := fun ha4_ge2 => by
      set L9 : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1), (p2, a2), (p3, a3), (p4, 1)]
      set m9 := (L9.map fun (p, k) => p ^ k).prod
      have hm9_eq : m9 = M8 * p4 := by dsimp only [m9, L9, M8, M7, M6, M5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9_pos : 0 < m9 := by
        rw [hm9_eq]; dsimp only [M8, M7, M6, M5]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)) hp4_p.pos
      have ha4_eq : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
        have hsub1 : a4 = (a4 - 1) + 1 := (Nat.sub_add_cancel ha4_pos).symm
        conv_lhs => rw [hsub1, pow_succ']
      have hp4_sub_gt1 : 1 < p4 ^ (a4 - 1) := by
        have h1 : 1 ≤ a4 - 1 := Nat.le_sub_of_add_le ha4_ge2
        exact Nat.lt_of_lt_of_le (by decide) (le_trans hp4_89 (by simpa using Nat.pow_le_pow_right hp4_p.pos h1))
      have hm9_mem : m9 ∈ n.properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ (a4 - 1), by rw [hn_eq, hm9_eq, ha4_eq]; ring⟩, ?_⟩
        rw [hn_eq, show M8 * p4 ^ a4 = m9 * p4 ^ (a4 - 1) by rw [hm9_eq, ha4_eq]; ring]
        exact lt_mul_of_one_lt_right hm9_pos hp4_sub_gt1
      have hm9_d := hdef m9 hm9_mem
      have hm9_split : ∑ d ∈ m9.divisors, d = (∑ d ∈ m9.properDivisors, d) + m9 := by
        rw [← Nat.insert_self_properDivisors hm9_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
      have hm9_sig : ∑ d ∈ m9.divisors, d = S8 * (p4 + 1) := by
        have hpw9 : L9.Pairwise (fun a b => a.1 < b.1) := by
          dsimp only [L9]
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
            · exact Nat.lt_of_lt_of_le (by decide) hp4_89
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
            · exact Nat.lt_of_lt_of_le (by decide) hp4_89
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
            · exact Nat.lt_of_lt_of_le (by decide) hp4_89
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
            · exact Nat.lt_of_lt_of_le (by decide) hp4_89
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
            · exact Nat.lt_of_lt_of_le (by decide) hp4_89
          · intro x hx; rcases hx with rfl|rfl|rfl
            · exact hp1_lt_p2
            · exact hp1_lt_p3
            · exact hp1_lt_p4
          · intro x hx; rcases hx with rfl|rfl
            · exact hp2_lt_p3
            · exact hp2_lt_p4
          · intro x hx; subst hx; exact hp3_lt_p4
          · intro _ hx; exact False.elim hx
        have hpr9 : ∀ x ∈ L9, x.1.Prime := by
          intro x hx; simp only [L9, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact hp1_p
          · exact hp2_p
          · exact hp3_p
          · exact hp4_p
        have h := sum_divisors_pair_list L9 hpw9 hpr9
        change ∑ d ∈ m9.divisors, d = _ at h
        rw [h]; dsimp only [L9, S8, S7, S6, S5]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        have h3s : sigmaPE 3 1 = 4 := by decide
        have hp4s : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
        rw [h3s, hp4s]; ring
      rw [← hm9_sig, ← hm9_eq, hm9_split, two_mul]; exact Nat.add_lt_add_right hm9_d m9
    rcases hDel_val with hd | hd
    · rw [hd] at hlin
      exact checkOneD_sound (le_trans (by decide) hp4_89) hp34 ha4_pos ha4_hi hM8_def hM8p4_def
        (by rw [← hn_eq]; exact hn_lt) hlin (by decide) hckD.1
    · rw [hd] at hlin
      exact checkOneD_sound (le_trans (by decide) hp4_89) hp34 ha4_pos ha4_hi hM8_def hM8p4_def
        (by rw [← hn_eq]; exact hn_lt) hlin (by decide) hckD.2
  · have hp3_403 : 403 ≤ p3 := Nat.le_of_not_lt hp3_lt
    have hp4_405 : 405 ≤ p4 := le_trans (Nat.add_le_add_right hp3_403 2) hp34
    have hS7_pos : 0 < S7 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div)))
    rcases hck7_unpacked.1 with (hsz | hab) | ⟨⟨hsq, h3475⟩, hmod6⟩
    · have h3 : 403 ≤ p3 ^ a3 := le_trans hp3_403 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
      have h4 : 405 ≤ p4 ^ a4 := le_trans hp4_405 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
      have hle : M7 * 403 * 405 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
      exact not_lt_of_ge (le_trans hsz hle) hn_lt
    · have ht3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 403) hp3_403 a3
      have ht4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 405) hp4_405 a4
      have hlt : (2 * M7 * 402 * 404) * (p3 ^ a3 * p4 ^ a4) < (S7 * 403 * 405) * (p3 ^ a3 * p4 ^ a4) := by
        calc (2 * M7 * 402 * 404) * (p3 ^ a3 * p4 ^ a4)
            = (2 * (M7 * p3 ^ a3 * p4 ^ a4)) * (402 * 404) := by ring
          _ < (S7 * sigmaPE p3 a3 * sigmaPE p4 a4) * (402 * 404) :=
              Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (by decide)
          _ = S7 * ((sigmaPE p3 a3 * (403 - 1)) * (sigmaPE p4 a4 * (405 - 1))) := by ring
          _ < S7 * ((p3 ^ a3 * 403) * (p4 ^ a4 * 405)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht3 ht4) hS7_pos
          _ = (S7 * 403 * 405) * (p3 ^ a3 * p4 ^ a4) := by ring
      exact not_lt_of_ge hab (Nat.lt_of_mul_lt_mul_right hlt)
    · have ha3_eq1 : a3 = 1 := by
        by_contra hne
        have ha3_ge2 : 2 ≤ a3 := by omega
        have h3 : 403 * 403 ≤ p3 ^ a3 := by
          have := le_trans (Nat.pow_le_pow_left hp3_403 2) (Nat.pow_le_pow_right hp3_p.pos ha3_ge2)
          simpa [pow_two] using this
        have h4 : 405 ≤ p4 ^ a4 := le_trans hp4_405 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
        have hle : M7 * 403 * 403 * 405 ≤ n := by
          rw [hn_eq]; dsimp only [M8]
          calc M7 * 403 * 403 * 405 = M7 * (403 * 403) * 405 := by ring
            _ ≤ M7 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
        exact not_lt_of_ge (le_trans hsq hle) hn_lt
      have ha4_eq1 : a4 = 1 := by
        by_contra hne
        have ha4_ge2 : 2 ≤ a4 := by omega
        have h3 : 403 ≤ p3 ^ a3 := le_trans hp3_403 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
        have h4 : 403 * 405 ≤ p4 ^ a4 := by
          have hsq4 := le_trans (Nat.pow_le_pow_left hp4_405 2) (Nat.pow_le_pow_right hp4_p.pos ha4_ge2)
          exact le_trans (by decide : 403 * 405 ≤ 405 ^ 2) hsq4
        have hle : M7 * 403 * 403 * 405 ≤ n := by
          rw [hn_eq]; dsimp only [M8]
          calc M7 * 403 * 403 * 405 = M7 * 403 * (403 * 405) := by ring
            _ ≤ M7 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
        exact not_lt_of_ge (le_trans hsq hle) hn_lt
      have hp3_lt_3475 : p3 < 3475 := by
        by_contra hge
        have hp3_3475 : 3475 ≤ p3 := Nat.le_of_not_lt hge
        have hp4_3477 : 3477 ≤ p4 := le_trans (Nat.add_le_add_right hp3_3475 2) hp34
        rcases h3475 with hsz2 | hab2
        · have h3 : 3475 ≤ p3 ^ a3 := le_trans hp3_3475 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
          have h4 : 3477 ≤ p4 ^ a4 := le_trans hp4_3477 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
          have hle : M7 * 3475 * 3477 ≤ n := by
            rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4
          exact not_lt_of_ge (le_trans hsz2 hle) hn_lt
        · have ht3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 3475) hp3_3475 a3
          have ht4 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 3477) hp4_3477 a4
          have hlt : (2 * M7 * 3474 * 3476) * (p3 ^ a3 * p4 ^ a4) < (S7 * 3475 * 3477) * (p3 ^ a3 * p4 ^ a4) := by
            calc (2 * M7 * 3474 * 3476) * (p3 ^ a3 * p4 ^ a4)
                = (2 * (M7 * p3 ^ a3 * p4 ^ a4)) * (3474 * 3476) := by ring
              _ < (S7 * sigmaPE p3 a3 * sigmaPE p4 a4) * (3474 * 3476) :=
                  Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (by decide)
              _ = S7 * ((sigmaPE p3 a3 * (3475 - 1)) * (sigmaPE p4 a4 * (3477 - 1))) := by ring
              _ < S7 * ((p3 ^ a3 * 3475) * (p4 ^ a4 * 3477)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht3 ht4) hS7_pos
              _ = (S7 * 3475 * 3477) * (p3 ^ a3 * p4 ^ a4) := by ring
          exact not_lt_of_ge hab2 (Nat.lt_of_mul_lt_mul_right hlt)
      have hsp3_eq : sigmaPE p3 a3 = p3 + 1 := by rw [ha3_eq1]; simp [sigmaPE]; ring
      have hbad_p3p1 : badSmall (p3 + 1) = false := by rw [← hsp3_eq]; exact hbsp3
      simp only [badSmall, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hbad_p3p1
      have hp3_mod6 : p3 % 6 = 1 := by
        have hnd3 : p3 % 3 ≠ 0 := fun h => by
          rcases hp3_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
        have hodd : p3 % 2 = 1 := by rcases hp3_odd with ⟨k, rfl⟩; omega
        have hnp1 : (p3 + 1) % 3 ≠ 0 := hbad_p3p1.1.1.1.1
        exact mod6_eq_one hodd hnd3 hnp1
      have hlim_p3 : M7 * p3 * (p3 + 2) < lim21 := by
        have h3 : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
        have h4 : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
        exact lt_of_le_of_lt (by rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h3) h4) hn_lt
      have hab_p3 : 2 * M7 * (p3 - 1) * (p3 + 1) < S7 * p3 * (p3 + 2) := by
        have ht3 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) hp3_403) (le_refl p3) a3
        have ht4 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp3_403 2)) hp34 a4
        have hlt : (2 * M7 * (p3 - 1) * (p3 + 1)) * (p3 ^ a3 * p4 ^ a4) < (S7 * p3 * (p3 + 2)) * (p3 ^ a3 * p4 ^ a4) := by
          calc (2 * M7 * (p3 - 1) * (p3 + 1)) * (p3 ^ a3 * p4 ^ a4)
              = (2 * (M7 * p3 ^ a3 * p4 ^ a4)) * ((p3 - 1) * (p3 + 1)) := by ring
            _ < (S7 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p3 - 1) * (p3 + 1)) :=
                Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (Nat.mul_pos (by omega) (Nat.succ_pos _))
            _ = S7 * ((sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p3 + 2 - 1))) := by
                rw [show p3 + 2 - 1 = p3 + 1 by rfl]; ring
            _ < S7 * ((p3 ^ a3 * p3) * (p4 ^ a4 * (p3 + 2))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht3 ht4) hS7_pos
            _ = (S7 * p3 * (p3 + 2)) * (p3 ^ a3 * p4 ^ a4) := by ring
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hck_a1 : checkM8_a1 M7 S7 p3 = true :=
        checkMod6Pow2_sound hp3_mod6 hlim_p3 hab_p3 9 403 (by decide) (by decide) hp3_403
          (by simpa [show 403 + 6 * 2 ^ 9 = 3475 by decide] using hp3_lt_3475) hmod6
      have hnd_p : ∀ q : ℕ, 2 ≤ q → q < 403 → p3 % q ≠ 0 := fun q hq2 hqlt h => by
        rcases hp3_p.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
      have hf1 : (p3 % 5 == 0 || p3 % 7 == 0 || p3 % 11 == 0 || p3 % 13 == 0 || p3 % 17 == 0 || p3 % 19 == 0 || p3 % 23 == 0) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact ⟨⟨⟨⟨⟨⟨hnd_p 5 (by decide) (by decide), hnd_p 7 (by decide) (by decide)⟩,
          hnd_p 11 (by decide) (by decide)⟩, hnd_p 13 (by decide) (by decide)⟩,
          hnd_p 17 (by decide) (by decide)⟩, hnd_p 19 (by decide) (by decide)⟩,
          hnd_p 23 (by decide) (by decide)⟩
      have hf2 : ((p3 + 1) % 11 == 0 || (p3 + 1) % 17 == 0 || (p3 + 1) % 71 == 0 || (p3 + 1) % 25 == 0) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact ⟨⟨⟨hbad_p3p1.1.1.1.2, hbad_p3p1.1.1.2⟩, hbad_p3p1.1.2⟩, hbad_p3p1.2⟩
      have hM8_eq1 : M7 * p3 = M8 := by dsimp only [M8]; rw [ha3_eq1, pow_one]
      have hS8_eq1 : S7 * (p3 + 1) = S8 := by dsimp only [S8]; rw [hsp3_eq]
      unfold checkM8_a1 at hck_a1
      rw [hM8_eq1, hS8_eq1] at hck_a1
      have hnl : ¬ lim21 ≤ M8 * (p3 + 2) := not_le_of_gt hM8_lim
      have hnd : ¬ 2 * M8 ≤ S8 := not_le_of_gt hM8_def
      have hna : ¬ S8 * (p3 + 2) ≤ 2 * M8 * (p3 + 1) := not_le_of_gt hM8_ab
      simp only [hf1, hf2, hnl, hnd, hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck_a1
      have hsp4_eq : sigmaPE p4 a4 = p4 + 1 := by rw [ha4_eq1]; simp [sigmaPE]; ring
      have hlin1 : S8 * (p4 + 1) = 2 * M8 * p4 + Δ := by
        have h := hlin; rw [hsp4_eq, ha4_eq1, pow_one] at h; exact h
      rcases hDel_val with hd | hd
      · rw [hd] at hlin1
        exact hck_a1.1 (dvd_sub_d_of_a1 hM8_def hlin1)
      · rw [hd] at hlin1
        exact hck_a1.2 (dvd_sub_d_of_a1 hM8_def hlin1)

private lemma prime_ge_79 {p : ℕ} (hp : p.Prime) (h : 75 ≤ p) : 79 ≤ p := by
  by_contra hlt; have : p < 79 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_83 {p : ℕ} (hp : p.Prime) (h : 81 ≤ p) : 83 ≤ p := by
  by_contra hlt; have : p < 83 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_89 {p : ℕ} (hp : p.Prime) (h : 85 ≤ p) : 89 ≤ p := by
  by_contra hlt; have : p < 89 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hdef
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e11⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e17⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e71⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h5 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 1 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_lo : 2 ≤ e5 := hx2.2.2.1
  have hx3_eq : x3 = 11 := hx3.2.1.symm
  have he11_lo : 1 ≤ e11 := hx3.2.2.1
  have hx4_eq : x4 = 17 := hx4.2.1.symm
  have he17_lo : 1 ≤ e17 := hx4.2.2.1
  have hx5_eq : x5 = 71 := hx5.2.1.symm
  have he71_lo : 1 ≤ e71 := hx5.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst hx3_eq; subst hx4_eq; subst hx5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_73, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp2_79 : 79 ≤ p2 := prime_ge_79 hp2_p (le_trans (Nat.add_le_add_right hp1_73 2) hp12)
  have hp3_83 : 83 ≤ p3 := prime_ge_83 hp3_p (le_trans (Nat.add_le_add_right hp2_79 2) hp23)
  have hp4_89 : 89 ≤ p4 := prime_ge_89 hp4_p (le_trans (Nat.add_le_add_right hp3_83 2) hp34)
  have hn_eq : n = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 1 = 4 := by decide
    rw [h3s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by decide) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    rw [hsplit, two_mul]
    exact Nat.add_lt_add_right hAb n
  obtain ⟨hp1_hi, hDel_lt⟩ :=
    tail_bounds_general hp1_73 hp2_79 hp3_83 hp4_89 hp12 hp23 hp34 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  have h5e  : 25 ≤ 5 ^ e5   := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo)
  have h11e : 11 ≤ 11 ^ e11 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 11) he11_lo
  have h17e : 17 ≤ 17 ^ e17 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) he17_lo
  have h71e : 71 ≤ 71 ^ e71 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 71) he71_lo
  have hp1a1 : 73 ≤ p1 ^ a1 := le_trans hp1_73 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2a1 : 79 ≤ p2 ^ a2 := le_trans hp2_79 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3a1 : 83 ≤ p3 ^ a3 := le_trans hp3_83 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hp4a1 : 89 ≤ p4 ^ a4 := le_trans hp4_89 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
  have hp2_size_hi : p2 < 23961 := by
    by_contra hge
    have hp2' : 23961 ≤ p2 ^ a2 := le_trans (Nat.le_of_not_lt hge) (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have hp3' : 23963 ≤ p3 ^ a3 := le_trans (le_trans (Nat.add_le_add_right (Nat.le_of_not_lt hge) 2) hp23)
      (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4' : 23965 ≤ p4 ^ a4 := le_trans (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right (Nat.le_of_not_lt hge) 2) hp23) 2) hp34)
      (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) hp1a1) hp2') hp3') hp4')
    exact not_lt_of_ge hbig hn_lt
  have hp3_size_hi : p3 < 417296 := by
    by_contra hge
    have hp3' : 417296 ≤ p3 ^ a3 := le_trans (Nat.le_of_not_lt hge) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4' : 417298 ≤ p4 ^ a4 := le_trans (le_trans (Nat.add_le_add_right (Nat.le_of_not_lt hge) 2) hp34)
      (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) hp1a1) hp2a1) hp3') hp4')
    exact not_lt_of_ge hbig hn_lt
  have hp4_size_hi : p4 < 2098025380 := by
    by_contra hge
    have hp4' : 2098025380 ≤ p4 ^ a4 := le_trans (Nat.le_of_not_lt hge) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h11e) h17e) h71e) hp1a1) hp2a1) hp3a1) hp4')
    exact not_lt_of_ge hbig hn_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsig_d : ∑ d ∈ n.divisors, d = 2 * n + Δ := by
    have hsub := Nat.sub_add_cancel (Nat.le_of_lt hAb_div)
    change Δ + 2 * n = _ at hsub; rw [add_comm] at hsub; exact hsub.symm
  by_cases h14 : 14 ≤ Δ
  · obtain ⟨T, hT, hs⟩ := case_large_delta he5_lo he11_lo he17_lo he71_lo ha1_pos ha2_pos ha3_pos ha4_pos
      hp1_p hp2_p hp3_p hp4_p hp1_73 hp1_hi hp2_79 hp2_size_hi hp3_83 hp3_size_hi hp4_89 hp4_size_hi
      hp12 hp23 hp34 hn_eq hDel_lt h14
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  · have hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
        2 * (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      let L8 : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (17, e17), (71, e71), (p1, a1), (p2, a2), (p3, a3)]
      let m8 := (L8.map fun (p, k) => p ^ k).prod
      have hm8_eq : m8 = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        dsimp only [m8, L8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm8_pos : 0 < m8 := by
        rw [hm8_eq]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)
      have hm8_mem : m8 ∈ n.properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ a4, by rw [hn_eq, hm8_eq]⟩, ?_⟩
        rw [hn_eq, ← hm8_eq]
        exact lt_mul_of_one_lt_right hm8_pos (Nat.lt_of_lt_of_le (by decide) hp4a1)
      have hm8_d := hdef m8 hm8_mem
      have hm8_split : ∑ d ∈ m8.divisors, d = (∑ d ∈ m8.properDivisors, d) + m8 := by
        rw [← Nat.insert_self_properDivisors hm8_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
      have hm8_sig : ∑ d ∈ m8.divisors, d =
          4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
        have hp2_lt_p3 : p2 < p3 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
        have hp1_lt_p3 : p1 < p3 := lt_trans hp1_lt_p2 hp2_lt_p3
        have hpw8 : L8.Pairwise (fun a b => a.1 < b.1) := by
          dsimp only [L8]
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · dsimp only; decide
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
            · dsimp only; decide
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
          · intro x hx; rcases hx with rfl|rfl|rfl|rfl
            · dsimp only; decide
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
          · intro x hx; rcases hx with rfl|rfl|rfl
            · exact Nat.lt_of_lt_of_le (by decide) hp1_73
            · exact Nat.lt_of_lt_of_le (by decide) hp2_79
            · exact Nat.lt_of_lt_of_le (by decide) hp3_83
          · intro x hx; rcases hx with rfl|rfl
            · exact hp1_lt_p2
            · exact hp1_lt_p3
          · intro x hx; subst hx; exact hp2_lt_p3
          · intro _ hx; exact False.elim hx
        have hpr8 : ∀ x ∈ L8, x.1.Prime := by
          intro x hx; simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact hp1_p
          · exact hp2_p
          · exact hp3_p
        have h := sum_divisors_pair_list L8 hpw8 hpr8
        change ∑ d ∈ m8.divisors, d = _ at h
        rw [h]; dsimp only [L8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        have h3s : sigmaPE 3 1 = 4 := by decide
        rw [h3s]; ring
      rw [← hm8_sig, ← hm8_eq, hm8_split, two_mul]; exact Nat.add_lt_add_right hm8_d m8
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((((((by decide : Odd 3).mul ((by decide : Odd 5).pow)).mul
        ((by decide : Odd 11).pow)).mul ((by decide : Odd 17).pow)).mul
        ((by decide : Odd 71).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact ⟨sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 71 e71 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
    have hΔ_pos : 0 < Δ := Nat.sub_pos_of_lt hAb_div
    have hΔ_mod4 : Δ % 4 = 2 := by
      rcases hn_odd with ⟨kn, hkn⟩; rcases h4_sig with ⟨ks, hks⟩
      have heq : 4 * ks = 2 * (2 * kn + 1) + Δ := by rw [← hks, ← hkn]; exact hsig_d
      omega
    have h140_dvd : 14025 ∣ n := by
      have h5d : 25 ∣ 5 ^ e5 := by
        have : e5 = (e5 - 2) + 2 := (Nat.sub_add_cancel he5_lo).symm
        exact ⟨5 ^ (e5 - 2), by (conv_lhs => rw [this, pow_add]); ring⟩
      rcases h5d with ⟨k5, hk5⟩
      rcases dvd_pow_self 11 (Nat.ne_of_gt he11_lo) with ⟨k11, hk11⟩
      rcases dvd_pow_self 17 (Nat.ne_of_gt he17_lo) with ⟨k17, hk17⟩
      exact ⟨k5 * k11 * k17 * 71 ^ e71 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4,
        by rw [hn_eq, hk5, hk11, hk17]; ring⟩
    have hΔ_cases : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 := by omega
    rcases hΔ_cases with h2 | h6 | h10
    · exact case_small_2_10 he5_lo he11_lo he17_lo he71_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp3_odd hp4_p hp1_73 hp2_79 hp3_83 hp4_89 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hsig_d (Or.inl h2) hdef h140_dvd hM8_def
    · -- Δ = 6 = 1 + 5
      have h5_n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 14025) h140_dvd
      have hn_gt5 : 5 < n := lt_of_lt_of_le (by decide : 5 < 14025) (Nat.le_of_dvd hn_pos h140_dvd)
      have hT : ({1, 5} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, lt_trans (by decide) hn_gt5⟩
        · exact Nat.mem_properDivisors.mpr ⟨h5_n, hn_gt5⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT
        (by change ∑ d ∈ ({1, 5} : Finset ℕ), d = Δ; rw [h6]; decide))
    · exact case_small_2_10 he5_lo he11_lo he17_lo he71_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp3_odd hp4_p hp1_73 hp2_79 hp3_83 hp4_89 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hsig_d (Or.inr h10) hdef h140_dvd hM8_def

end Erdos470Box73P11P17P71H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 :=
  Erdos470Box73P11P17P71H3.h3_proof
