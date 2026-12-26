import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4`

Closes `[(3, 1, true), (7, 2, false), (11, 1, false), (13, 2, true), (17, 1, false)]` with cutoff `81`,
`4` strictly increasing odd tail primes, and bound `10 ^ 21` for Erdős Problem #470 (`odd_weird_10_pow_21`).

## Attribution
- P. Erdős Problem #470 and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `95f84e3253685a1adee2c187e985a2bee6b83ca7`
  (blob `0a32cfc787a5a1fa26d38fbd4ac0a1819e1e98ae`).
- Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`), multi-prime insertion
  lifting (`cover_insert_sym`), symbolic prime-power self-lifting (`cover_pow_self`), and pure-`ℕ`
  `decide +kernel` low-excess certificate framework, formalized by Math Neon 3 for `@bdolan02`.

## Structure
1. Since `81 = 9 * 9` is composite and `p₁` is odd prime, `83 ≤ p₁`, `85 ≤ p₂`, `87 ≤ p₃`, `89 ≤ p₄`.
   Unconditional abundancy gives `10 * σ(n) < 21 * n` (`10 * Δ < n`) and `p₁ < 254`.
2. Certified 31-divisor seed `listM0` of `M₀ = 3 · 7² · 11 · 13² · 17 = 4,645,641` (`S₀ = 3,250,263`,
   `M₀ ≤ 2 * S₀`) covers `[27, S₀ - 27]` (`L = 27`). Lifting inductively across `7^(e₇ - 2)` (4 insertions),
   `11^(e₁₁ - 1)` (5 insertions), `17^(e₁₇ - 1)` (5 insertions), and `p₁^a₁, p₂^a₂, p₃^a₃, p₄^a₄`
   (`cover_pow_self`) closes all `Δ ≥ 27`. The two-divisor witness `{1, 17}` closes `Δ = 18`.
3. Fixed `3¹` (`4 ∣ σ(3)`) + `Odd n` forces `Δ % 4 = 2`, and fixed `13²` (`3 ∣ 183 = σ(13²)`) + `3 ∣ n`
   forces `3 ∣ Δ`, hence `Δ % 12 = 6`. Together with `Δ < 27` and `Δ ≠ 18`, ONLY `Δ = 6` survives.
4. Since `7, 11, 13, 17 ∣ n` and none divides `6`, `badMod (sigmaPE p e) = false` for every prime-power
   factor of `n`. Three balanced pure-`ℕ` `decide +kernel` chunks (`e₇ = 2`, `e₇ = 3`, `e₇ ∈ [4..9]`,
   `42,750` leaves total, `0` hits) close `Δ = 6` using dynamic prime caps and exact/unique `p₄` formulas.
-/

namespace Erdos470Cutoff81H4Proof

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Basic `sigmaPE` and divisor-sum utilities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => dsimp only [sigmaPE]; omega

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_le_ratio {p a q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_mul p a (by omega)
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hp1 : p = (p - 1) + 1 := by omega
    nlinarith
  have h3 : (q - 1) * sigmaPE p a * p < q * p ^ a * p := by
    calc (q - 1) * sigmaPE p a * p
        = ((q - 1) * p) * sigmaPE p a := by ring
      _ ≤ (q * (p - 1)) * sigmaPE p a := Nat.mul_le_mul_right _ h2
      _ = q * ((p - 1) * sigmaPE p a) := by ring
      _ < q * (p * p ^ a) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = q * p ^ a * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [Finset.sum_range_succ, ih]; rfl

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (hp.coprime_iff_not_dvd).mpr fun hdvd => by
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega

private lemma le_pow_of_pos {p a : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) : p ≤ p ^ a := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right hp ha

private lemma sum_divisors_eq_proper_add {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.cons_self_properDivisors (Nat.pos_iff_ne_zero.mp hn), Finset.sum_cons, add_comm]

private lemma deficient_lt {m : ℕ} (hm_pos : 0 < m) (hdef : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  have h1 : ∑ d ∈ m.properDivisors, d < m := hdef
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma abundant_gt {m : ℕ} (hab : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact Nat.not_abundant_zero hab
  have h1 : m < ∑ d ∈ m.properDivisors, d := hab
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT_sub
  have hdiv := sum_divisors_eq_proper_add hn_pos
  omega

/- ### Part 2: Unconditional abundancy and `p₁ < 254` bounds -/

private lemma bound_sigma_lt_21_10 (e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ)
    (hp1 : 83 ≤ p1) (hp2 : 85 ≤ p2) (hp3 : 87 ≤ p3) (hp4 : 89 ≤ p4) :
    10 * (4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h7 := sigmaPE_lt_mul 7 e7 (by decide)
  have h11 := sigmaPE_lt_mul 11 e11 (by decide)
  have h17 := sigmaPE_lt_mul 17 e17 (by decide)
  have h1 := sigmaPE_le_ratio (q := 83) (a := a1) (by decide) hp1
  have h2 := sigmaPE_le_ratio (q := 85) (a := a2) (by decide) hp2
  have h3 := sigmaPE_le_ratio (q := 87) (a := a3) (by decide) hp3
  have h4 := sigmaPE_le_ratio (q := 89) (a := a4) (by decide) hp4
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt h7 h11) h17) h1) h2) h3) h4
  have hconst : 10 * 4 * 183 * 7 * 11 * 17 * 83 * 85 * 87 * 89 <
      21 * 3 * 169 * 6 * 10 * 16 * 82 * 84 * 86 * 88 := by decide
  have hstep :
      (6 * 10 * 16 * 82 * 84 * 86 * 88) *
        (10 * (4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (6 * 10 * 16 * 82 * 84 * 86 * 88) *
        (21 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    have hA :
        (6 * 10 * 16 * 82 * 84 * 86 * 88) *
          (10 * (4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) =
        (10 * 4 * 183) *
          ((7 - 1) * sigmaPE 7 e7 * ((11 - 1) * sigmaPE 11 e11) *
            ((17 - 1) * sigmaPE 17 e17) *
            ((83 - 1) * sigmaPE p1 a1) * ((85 - 1) * sigmaPE p2 a2) *
            ((87 - 1) * sigmaPE p3 a3) * ((89 - 1) * sigmaPE p4 a4)) := by
      change (6 * 10 * 16 * 82 * 84 * 86 * 88) * _ =
        (10 * 4 * 183) *
          (6 * sigmaPE 7 e7 * (10 * sigmaPE 11 e11) * (16 * sigmaPE 17 e17) *
            (82 * sigmaPE p1 a1) * (84 * sigmaPE p2 a2) *
            (86 * sigmaPE p3 a3) * (88 * sigmaPE p4 a4))
      ring
    have hB :
        (10 * 4 * 183) *
          (7 * 7 ^ e7 * (11 * 11 ^ e11) * (17 * 17 ^ e17) *
            (83 * p1 ^ a1) * (85 * p2 ^ a2) * (87 * p3 ^ a3) * (89 * p4 ^ a4)) =
        (10 * 4 * 183 * 7 * 11 * 17 * 83 * 85 * 87 * 89) *
          (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have hC :
        (21 * 3 * 169 * 6 * 10 * 16 * 82 * 84 * 86 * 88) *
          (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) =
        (6 * 10 * 16 * 82 * 84 * 86 * 88) *
          (21 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
    rw [hA, ← hC]
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 10 * 4 * 183)
    rw [hB] at h1'
    exact lt_of_lt_of_le h1' (Nat.mul_le_mul_right _ (le_of_lt hconst))
  exact Nat.lt_of_mul_lt_mul_left hstep

private lemma bound_p1_lt_254 (e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ)
    (hp12 : p1 ≤ p2) (hp23 : p2 ≤ p3) (hp34 : p3 ≤ p4)
    (hab : 2 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 254 := by
  by_contra hgt
  have h7 := sigmaPE_lt_mul 7 e7 (by decide)
  have h11 := sigmaPE_lt_mul 11 e11 (by decide)
  have h17 := sigmaPE_lt_mul 17 e17 (by decide)
  have h1 := sigmaPE_le_ratio (q := 254) (a := a1) (by decide) (by omega : 254 ≤ p1)
  have h2 := sigmaPE_le_ratio (q := 254) (a := a2) (by decide) (by omega : 254 ≤ p2)
  have h3 := sigmaPE_le_ratio (q := 254) (a := a3) (by decide) (by omega : 254 ≤ p3)
  have h4 := sigmaPE_le_ratio (q := 254) (a := a4) (by decide) (by omega : 254 ≤ p4)
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt h7 h11) h17) h1) h2) h3) h4
  have hconst : 4 * 183 * 7 * 11 * 17 * 254 * 254 * 254 * 254 <
      2 * 3 * 169 * 6 * 10 * 16 * 253 * 253 * 253 * 253 := by decide
  have hstep :
      (6 * 10 * 16 * 253 * 253 * 253 * 253) *
        (4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      (6 * 10 * 16 * 253 * 253 * 253 * 253) *
        (2 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    have hA :
        (6 * 10 * 16 * 253 * 253 * 253 * 253) *
          (4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) =
        (4 * 183) *
          ((7 - 1) * sigmaPE 7 e7 * ((11 - 1) * sigmaPE 11 e11) *
            ((17 - 1) * sigmaPE 17 e17) *
            ((254 - 1) * sigmaPE p1 a1) * ((254 - 1) * sigmaPE p2 a2) *
            ((254 - 1) * sigmaPE p3 a3) * ((254 - 1) * sigmaPE p4 a4)) := by
      change (6 * 10 * 16 * 253 * 253 * 253 * 253) * _ =
        (4 * 183) *
          (6 * sigmaPE 7 e7 * (10 * sigmaPE 11 e11) * (16 * sigmaPE 17 e17) *
            (253 * sigmaPE p1 a1) * (253 * sigmaPE p2 a2) *
            (253 * sigmaPE p3 a3) * (253 * sigmaPE p4 a4))
      ring
    have hB :
        (4 * 183) *
          (7 * 7 ^ e7 * (11 * 11 ^ e11) * (17 * 17 ^ e17) *
            (254 * p1 ^ a1) * (254 * p2 ^ a2) * (254 * p3 ^ a3) * (254 * p4 ^ a4)) =
        (4 * 183 * 7 * 11 * 17 * 254 * 254 * 254 * 254) *
          (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have hC :
        (2 * 3 * 169 * 6 * 10 * 16 * 253 * 253 * 253 * 253) *
          (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) =
        (6 * 10 * 16 * 253 * 253 * 253 * 253) *
          (2 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
    rw [hA, ← hC]
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 4 * 183)
    rw [hB] at h1'
    exact lt_of_lt_of_le h1' (Nat.mul_le_mul_right _ (le_of_lt hconst))
  have hlt := Nat.lt_of_mul_lt_mul_left hstep
  omega

/- ### Part 3: Certified interval-coverage seed and symbolic lifting (`L = 27`) -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.2 + 1 < a then iv :: (a, b) :: rest
    else if b + 1 < iv.1 then (a, b) :: insertIv iv rest
    else insertIv (min iv.1 a, max iv.2 b) rest

private def unionIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | x :: xs, ys => unionIvs xs (insertIv x ys)

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs (ivs.map fun (a, b) => (a + d, b + d)) ivs

private def inIvs (t : ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv {t : ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (h : inIvs t (insertIv iv ivs)) : (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs t ivs := by
  induction ivs generalizing iv with
  | nil =>
    simp only [insertIv, inIvs, List.mem_singleton, exists_eq_left] at h
    exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨x, hx, hlo, hhi⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Or.inl ⟨hlo, hhi⟩
      · exact Or.inr ⟨x, hmem, hlo, hhi⟩
    · rcases h with ⟨x, hx, hlo, hhi⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Or.inr ⟨(a, b), List.mem_cons_self, hlo, hhi⟩
      · rcases ih ⟨x, hmem, hlo, hhi⟩ with hleft | ⟨y, hy, hylo, hyhi⟩
        · exact Or.inl hleft
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hylo, hyhi⟩
    · rcases ih h with ⟨hlo, hhi⟩ | ⟨y, hy, hylo, hyhi⟩
      · by_cases ht : t ≤ iv.2
        · by_cases ht1 : iv.1 ≤ t
          · exact Or.inl ⟨ht1, ht⟩
          · exact Or.inr ⟨(a, b), List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨(a, b), List.mem_cons_self, by omega, by omega⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hylo, hyhi⟩

private lemma inIvs_unionIvs {t : ℕ} {xs ys : List (ℕ × ℕ)}
    (h : inIvs t (unionIvs xs ys)) : inIvs t xs ∨ inIvs t ys := by
  induction xs generalizing ys with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases ih h with hx | hy
    · exact Or.inl (let ⟨iv, hiv, hlo, hhi⟩ := hx; ⟨iv, List.mem_cons_of_mem _ hiv, hlo, hhi⟩)
    · rcases inIvs_insertIv hy with hx | hy'
      · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
      · exact Or.inr hy'

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs t (subsetSumIvs l) →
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

private def listM0 : List ℕ := [
  1548547, 663663, 422331, 273273, 140777, 94809, 51051, 27489, 13013, 7293,
  3927, 1911, 1001, 187, 169, 147, 143, 119, 91, 77,
  51, 49, 39, 33, 21, 17, 13, 11, 7, 3,
  1
]

private lemma listM0_nodup : listM0.Nodup := by decide
private lemma listM0_sub : ∀ d ∈ listM0, d ∣ 4645641 ∧ d < 4645641 := by decide
private lemma listM0_sum : listM0.sum = 3250263 := by decide

private lemma listM0_main_iv : (27, 3250236) ∈ subsetSumIvs listM0 := by
  decide +kernel

private lemma seed_M0 :
    ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 ∧ d < 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17) ∧
      3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t) := by
  refine ⟨listM0.toFinset, ?_, ?_, ?_⟩
  · intro d hd
    have hmem := List.mem_toFinset.mp hd
    simpa only [show 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 = 4645641 by decide] using listM0_sub d hmem
  · simp only [List.sum_toFinset _ listM0_nodup, List.map_id', listM0_sum]; decide
  · intro t ht1 ht2
    simp only [List.sum_toFinset _ listM0_nodup, List.map_id', listM0_sum] at ht2
    exact subsetSumIvs_sound listM0 listM0_nodup t ⟨(27, 3250236), listM0_main_iv, ht1, ht2⟩

private lemma cover_insert_sym {A : Finset ℕ} {L x : ℕ}
    (hx : x ∉ A) (hx_le : x + 2 * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ (∑ d ∈ insert x A, d) - L → ∃ T ⊆ insert x A, ∑ d ∈ T, d = t := by
  intro t hlo hhi
  rw [Finset.sum_insert hx] at hhi
  by_cases h1 : t ≤ (∑ d ∈ A, d) - L
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t hlo h1
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x A), hT_sum⟩
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov (t - x) (by omega) (by omega)
    have hxT : x ∉ T := fun h => hx (hT_sub h)
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert hxT, hT_sum]; omega

private lemma cover_mul_seven_pow :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 * 7 ^ (2 + k) * 11 * 13 ^ 2 * 17 ∧ d < 3 * 7 ^ (2 + k) * 11 * 13 ^ 2 * 17) ∧
      3 * 7 ^ (2 + k) * 11 * 13 ^ 2 * 17 ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => seed_M0
  | k + 1 => by
    obtain ⟨A, hA_sub, hA_rat, hA_cov⟩ := cover_mul_seven_pow k
    set e := 2 + k
    have he_ge2 : 2 ≤ e := by omega
    set u := 7 ^ e
    have hu_ge : 49 ≤ u := le_trans (by decide : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by decide) he_ge2)
    have hm_eq : 3 * 7 ^ e * 11 * 13 ^ 2 * 17 = 94809 * u := by dsimp only [u]; ring
    have hnext_eq : 3 * 7 ^ (2 + (k + 1)) * 11 * 13 ^ 2 * 17 = 663663 * u := by
      have : 2 + (k + 1) = e + 1 := by omega
      rw [this, pow_succ]; dsimp only [u]; ring
    have hndvd : ∀ d ∈ A, ¬ 7 ^ (e + 1) ∣ d := fun d hd h7d => by
      have h1 := dvd_trans h7d (hA_sub d hd).1
      have hcop : (7 ^ (e + 1)).Coprime (3 * 11 * 13 ^ 2 * 17) :=
        (by decide : Nat.Coprime 7 (3 * 11 * 13 ^ 2 * 17)).pow_left (e + 1)
      have h2 : 7 ^ (e + 1) ∣ 7 ^ e :=
        hcop.dvd_of_dvd_mul_left (by rwa [show 3 * 7 ^ e * 11 * 13 ^ 2 * 17 = (3 * 11 * 13 ^ 2 * 17) * 7 ^ e by ring] at h1)
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 7 ^ e < 7 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    have h7u : 7 ^ (e + 1) = 7 * u := by rw [pow_succ]; dsimp only [u]; ring
    set x1 := 39039 * u
    set x2 := 60333 * u
    set x3 := 94809 * u
    set x4 := 221221 * u
    have hx1_nmem : x1 ∉ A := fun h => hndvd x1 h ⟨5577, by dsimp only [x1]; rw [h7u]; ring⟩
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h; rcases Finset.mem_insert.mp h with heq | hm
      · clear * - heq hu_ge; dsimp only [x1, x2] at heq; omega
      · exact hndvd x2 hm ⟨8619, by dsimp only [x2]; rw [h7u]; ring⟩
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x2, x3] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · clear * - heq hu_ge; dsimp only [x1, x3] at heq; omega
        · have hlt := (hA_sub x3 hm).2; rw [hm_eq] at hlt; dsimp only [x3] at hlt; omega
    have hx4_nmem : x4 ∉ insert x3 (insert x2 (insert x1 A)) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x3, x4] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - heq hu_ge; dsimp only [x2, x4] at heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | hm
          · clear * - heq hu_ge; dsimp only [x1, x4] at heq; omega
          · exact hndvd x4 hm ⟨31603, by dsimp only [x4]; rw [h7u]; ring⟩
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    set A4 := insert x4 A3
    have hS1 : ∑ d ∈ A1, d = x1 + ∑ d ∈ A, d := Finset.sum_insert hx1_nmem
    have hS2 : ∑ d ∈ A2, d = x2 + ∑ d ∈ A1, d := Finset.sum_insert hx2_nmem
    have hS3 : ∑ d ∈ A3, d = x3 + ∑ d ∈ A2, d := Finset.sum_insert hx3_nmem
    have hS4 : ∑ d ∈ A4, d = x4 + ∑ d ∈ A3, d := Finset.sum_insert hx4_nmem
    have hcov1 := cover_insert_sym hx1_nmem (by clear * - hA_rat hm_eq hu_ge; dsimp only [x1]; omega) hA_cov
    have hcov2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2]; omega) hcov1
    have hcov3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3]; omega) hcov2
    have hcov4 := cover_insert_sym hx4_nmem (by rw [hS3, hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4]; omega) hcov3
    refine ⟨A4, ?_, ?_, hcov4⟩
    · intro d hd; rw [hnext_eq]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · exact ⟨⟨3, by dsimp only [x4]; ring⟩, by dsimp only [x4]; clear * - hu_ge; omega⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨⟨7, by dsimp only [x3]; ring⟩, by dsimp only [x3]; clear * - hu_ge; omega⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ⟨⟨11, by dsimp only [x2]; ring⟩, by dsimp only [x2]; clear * - hu_ge; omega⟩
          · rcases Finset.mem_insert.mp h3 with rfl | hm
            · exact ⟨⟨17, by dsimp only [x1]; ring⟩, by dsimp only [x1]; clear * - hu_ge; omega⟩
            · obtain ⟨hdvd, hlt⟩ := hA_sub d hm
              rw [hm_eq] at hdvd hlt
              exact ⟨dvd_trans hdvd ⟨7, by ring⟩, by clear * - hlt hu_ge; omega⟩
    · rw [hnext_eq, hS4, hS3, hS2, hS1]
      clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4]; omega

private lemma cover_mul_eleven_pow (e7 : ℕ) (he7 : 2 ≤ e7) :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 * 7 ^ e7 * 11 ^ (1 + k) * 13 ^ 2 * 17 ∧ d < 3 * 7 ^ e7 * 11 ^ (1 + k) * 13 ^ 2 * 17) ∧
      3 * 7 ^ e7 * 11 ^ (1 + k) * 13 ^ 2 * 17 ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => by
    have heq : 2 + (e7 - 2) = e7 := by omega
    simpa [heq] using cover_mul_seven_pow (e7 - 2)
  | k + 1 => by
    obtain ⟨A, hA_sub, hA_rat, hA_cov⟩ := cover_mul_eleven_pow e7 he7 k
    set e := 1 + k
    have he_ge1 : 1 ≤ e := by omega
    have h7_split : 7 ^ e7 = 7 * 7 ^ (e7 - 1) := by
      have : e7 = (e7 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    set u := 7 ^ (e7 - 1) * 11 ^ e
    have hu_ge : 77 ≤ u := by
      have h7 : 7 ≤ 7 ^ (e7 - 1) := le_pow_of_pos (by decide) (by omega)
      have h11 : 11 ≤ 11 ^ e := le_pow_of_pos (by decide) he_ge1
      calc 77 = 7 * 11 := by decide
        _ ≤ 7 ^ (e7 - 1) * 11 ^ e := Nat.mul_le_mul h7 h11
    have hm_eq : 3 * 7 ^ e7 * 11 ^ e * 13 ^ 2 * 17 = 60333 * u := by
      rw [h7_split]; dsimp only [u]; ring
    have hnext_eq : 3 * 7 ^ e7 * 11 ^ (1 + (k + 1)) * 13 ^ 2 * 17 = 663663 * u := by
      have : 1 + (k + 1) = e + 1 := by omega
      rw [this, pow_succ, h7_split]; dsimp only [u]; ring
    have hndvd : ∀ d ∈ A, ¬ 11 ^ (e + 1) ∣ d := fun d hd h11d => by
      have h1 := dvd_trans h11d (hA_sub d hd).1
      have hcop : (11 ^ (e + 1)).Coprime (3 * 7 ^ e7 * 13 ^ 2 * 17) := by
        have hc3 : Nat.Coprime 11 3 := by decide
        have hc7 : Nat.Coprime 11 7 := by decide
        have hc13 : Nat.Coprime 11 13 := by decide
        have hc17 : Nat.Coprime 11 17 := by decide
        exact (((hc3.mul_right (hc7.pow_right e7)).mul_right (hc13.pow_right 2)).mul_right hc17).pow_left (e + 1)
      have h2 : 11 ^ (e + 1) ∣ 11 ^ e :=
        hcop.dvd_of_dvd_mul_left (by rwa [show 3 * 7 ^ e7 * 11 ^ e * 13 ^ 2 * 17 = (3 * 7 ^ e7 * 13 ^ 2 * 17) * 11 ^ e by ring] at h1)
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 11 ^ e < 11 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    have h11_dvd_11u : 11 ^ (e + 1) ∣ 11 * u := ⟨7 ^ (e7 - 1), by dsimp only [u]; rw [pow_succ]; ring⟩
    set x1 := 17017 * u
    set x2 := 39039 * u
    set x3 := 60333 * u
    set x4 := 94809 * u
    set x5 := 221221 * u
    have hx1_nmem : x1 ∉ A := fun h => hndvd x1 h (dvd_trans h11_dvd_11u ⟨1547, by dsimp only [x1]; ring⟩)
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h; rcases Finset.mem_insert.mp h with heq | hm
      · clear * - heq hu_ge; dsimp only [x1, x2] at heq; omega
      · exact hndvd x2 hm (dvd_trans h11_dvd_11u ⟨3549, by dsimp only [x2]; ring⟩)
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x2, x3] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · clear * - heq hu_ge; dsimp only [x1, x3] at heq; omega
        · have hlt := (hA_sub x3 hm).2; rw [hm_eq] at hlt; dsimp only [x3] at hlt; omega
    have hx4_nmem : x4 ∉ insert x3 (insert x2 (insert x1 A)) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x3, x4] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - heq hu_ge; dsimp only [x2, x4] at heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | hm
          · clear * - heq hu_ge; dsimp only [x1, x4] at heq; omega
          · exact hndvd x4 hm (dvd_trans h11_dvd_11u ⟨8619, by dsimp only [x4]; ring⟩)
    have hx5_nmem : x5 ∉ insert x4 (insert x3 (insert x2 (insert x1 A))) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x4, x5] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - heq hu_ge; dsimp only [x3, x5] at heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | h3
          · clear * - heq hu_ge; dsimp only [x2, x5] at heq; omega
          · rcases Finset.mem_insert.mp h3 with heq | hm
            · clear * - heq hu_ge; dsimp only [x1, x5] at heq; omega
            · exact hndvd x5 hm (dvd_trans h11_dvd_11u ⟨20111, by dsimp only [x5]; ring⟩)
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    set A4 := insert x4 A3
    set A5 := insert x5 A4
    have hS1 : ∑ d ∈ A1, d = x1 + ∑ d ∈ A, d := Finset.sum_insert hx1_nmem
    have hS2 : ∑ d ∈ A2, d = x2 + ∑ d ∈ A1, d := Finset.sum_insert hx2_nmem
    have hS3 : ∑ d ∈ A3, d = x3 + ∑ d ∈ A2, d := Finset.sum_insert hx3_nmem
    have hS4 : ∑ d ∈ A4, d = x4 + ∑ d ∈ A3, d := Finset.sum_insert hx4_nmem
    have hS5 : ∑ d ∈ A5, d = x5 + ∑ d ∈ A4, d := Finset.sum_insert hx5_nmem
    have hcov1 := cover_insert_sym hx1_nmem (by clear * - hA_rat hm_eq hu_ge; dsimp only [x1]; omega) hA_cov
    have hcov2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2]; omega) hcov1
    have hcov3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3]; omega) hcov2
    have hcov4 := cover_insert_sym hx4_nmem (by rw [hS3, hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4]; omega) hcov3
    have hcov5 := cover_insert_sym hx5_nmem (by rw [hS4, hS3, hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4, x5]; omega) hcov4
    refine ⟨A5, ?_, ?_, hcov5⟩
    · intro d hd; rw [hnext_eq]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · exact ⟨⟨3, by dsimp only [x5]; ring⟩, by dsimp only [x5]; clear * - hu_ge; omega⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨⟨7, by dsimp only [x4]; ring⟩, by dsimp only [x4]; clear * - hu_ge; omega⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ⟨⟨11, by dsimp only [x3]; ring⟩, by dsimp only [x3]; clear * - hu_ge; omega⟩
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · exact ⟨⟨17, by dsimp only [x2]; ring⟩, by dsimp only [x2]; clear * - hu_ge; omega⟩
            · rcases Finset.mem_insert.mp h4 with rfl | hm
              · exact ⟨⟨39, by dsimp only [x1]; ring⟩, by dsimp only [x1]; clear * - hu_ge; omega⟩
              · obtain ⟨hdvd, hlt⟩ := hA_sub d hm
                rw [hm_eq] at hdvd hlt
                exact ⟨dvd_trans hdvd ⟨11, by ring⟩, by clear * - hlt hu_ge; omega⟩
    · rw [hnext_eq, hS5, hS4, hS3, hS2, hS1]
      clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4, x5]; omega

private lemma cover_mul_seventeen_pow (e7 e11 : ℕ) (he7 : 2 ≤ e7) (he11 : 1 ≤ e11) :
    ∀ k : ℕ, ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ (1 + k) ∧ d < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ (1 + k)) ∧
      3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ (1 + k) ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
  | 0 => by
    have heq : 1 + (e11 - 1) = e11 := by omega
    simpa [heq] using cover_mul_eleven_pow e7 he7 (e11 - 1)
  | k + 1 => by
    obtain ⟨A, hA_sub, hA_rat, hA_cov⟩ := cover_mul_seventeen_pow e7 e11 he7 he11 k
    set e := 1 + k
    have he_ge1 : 1 ≤ e := by omega
    have h7_split : 7 ^ e7 = 7 * 7 ^ (e7 - 1) := by
      have : e7 = (e7 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have h11_split : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
      have : e11 = (e11 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    set u := 7 ^ (e7 - 1) * 11 ^ (e11 - 1) * 17 ^ e
    have hu_ge : 119 ≤ u := by
      have h7 : 7 ≤ 7 ^ (e7 - 1) := le_pow_of_pos (by decide) (by omega)
      have h11 : 1 ≤ 11 ^ (e11 - 1) := Nat.one_le_pow _ _ (by decide)
      have h17 : 17 ≤ 17 ^ e := le_pow_of_pos (by decide) he_ge1
      calc 119 = 7 * 1 * 17 := by decide
        _ ≤ 7 ^ (e7 - 1) * 11 ^ (e11 - 1) * 17 ^ e := Nat.mul_le_mul (Nat.mul_le_mul h7 h11) h17
    have hm_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e = 39039 * u := by
      rw [h7_split, h11_split]; dsimp only [u]; ring
    have hnext_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ (1 + (k + 1)) = 663663 * u := by
      have : 1 + (k + 1) = e + 1 := by omega
      rw [this, pow_succ, h7_split, h11_split]; dsimp only [u]; ring
    have hndvd : ∀ d ∈ A, ¬ 17 ^ (e + 1) ∣ d := fun d hd h17d => by
      have h1 := dvd_trans h17d (hA_sub d hd).1
      have hcop : (17 ^ (e + 1)).Coprime (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2) := by
        have hc3 : Nat.Coprime 17 3 := by decide
        have hc7 : Nat.Coprime 17 7 := by decide
        have hc11 : Nat.Coprime 17 11 := by decide
        have hc13 : Nat.Coprime 17 13 := by decide
        exact (((hc3.mul_right (hc7.pow_right e7)).mul_right (hc11.pow_right e11)).mul_right (hc13.pow_right 2)).pow_left (e + 1)
      have h2 : 17 ^ (e + 1) ∣ 17 ^ e :=
        hcop.dvd_of_dvd_mul_left (by rwa [show 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e = (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2) * 17 ^ e by ring] at h1)
      have hle := Nat.le_of_dvd (by positivity) h2
      have hlt : 17 ^ e < 17 ^ (e + 1) := by rw [pow_succ]; omega
      omega
    have h17_dvd_17u : 17 ^ (e + 1) ∣ 17 * u :=
      ⟨7 ^ (e7 - 1) * 11 ^ (e11 - 1), by dsimp only [u]; rw [pow_succ]; ring⟩
    set x1 := 17017 * u
    set x2 := 31603 * u
    set x3 := 60333 * u
    set x4 := 94809 * u
    set x5 := 221221 * u
    have hx1_nmem : x1 ∉ A := fun h => hndvd x1 h (dvd_trans h17_dvd_17u ⟨1001, by dsimp only [x1]; ring⟩)
    have hx2_nmem : x2 ∉ insert x1 A := by
      intro h; rcases Finset.mem_insert.mp h with heq | hm
      · clear * - heq hu_ge; dsimp only [x1, x2] at heq; omega
      · exact hndvd x2 hm (dvd_trans h17_dvd_17u ⟨1859, by dsimp only [x2]; ring⟩)
    have hx3_nmem : x3 ∉ insert x2 (insert x1 A) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x2, x3] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | hm
        · clear * - heq hu_ge; dsimp only [x1, x3] at heq; omega
        · exact hndvd x3 hm (dvd_trans h17_dvd_17u ⟨3549, by dsimp only [x3]; ring⟩)
    have hx4_nmem : x4 ∉ insert x3 (insert x2 (insert x1 A)) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x3, x4] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - heq hu_ge; dsimp only [x2, x4] at heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | hm
          · clear * - heq hu_ge; dsimp only [x1, x4] at heq; omega
          · exact hndvd x4 hm (dvd_trans h17_dvd_17u ⟨5577, by dsimp only [x4]; ring⟩)
    have hx5_nmem : x5 ∉ insert x4 (insert x3 (insert x2 (insert x1 A))) := by
      intro h; rcases Finset.mem_insert.mp h with heq | h1
      · clear * - heq hu_ge; dsimp only [x4, x5] at heq; omega
      · rcases Finset.mem_insert.mp h1 with heq | h2
        · clear * - heq hu_ge; dsimp only [x3, x5] at heq; omega
        · rcases Finset.mem_insert.mp h2 with heq | h3
          · clear * - heq hu_ge; dsimp only [x2, x5] at heq; omega
          · rcases Finset.mem_insert.mp h3 with heq | hm
            · clear * - heq hu_ge; dsimp only [x1, x5] at heq; omega
            · exact hndvd x5 hm (dvd_trans h17_dvd_17u ⟨13013, by dsimp only [x5]; ring⟩)
    set A1 := insert x1 A
    set A2 := insert x2 A1
    set A3 := insert x3 A2
    set A4 := insert x4 A3
    set A5 := insert x5 A4
    have hS1 : ∑ d ∈ A1, d = x1 + ∑ d ∈ A, d := Finset.sum_insert hx1_nmem
    have hS2 : ∑ d ∈ A2, d = x2 + ∑ d ∈ A1, d := Finset.sum_insert hx2_nmem
    have hS3 : ∑ d ∈ A3, d = x3 + ∑ d ∈ A2, d := Finset.sum_insert hx3_nmem
    have hS4 : ∑ d ∈ A4, d = x4 + ∑ d ∈ A3, d := Finset.sum_insert hx4_nmem
    have hS5 : ∑ d ∈ A5, d = x5 + ∑ d ∈ A4, d := Finset.sum_insert hx5_nmem
    have hcov1 := cover_insert_sym hx1_nmem (by clear * - hA_rat hm_eq hu_ge; dsimp only [x1]; omega) hA_cov
    have hcov2 := cover_insert_sym hx2_nmem (by rw [hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2]; omega) hcov1
    have hcov3 := cover_insert_sym hx3_nmem (by rw [hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3]; omega) hcov2
    have hcov4 := cover_insert_sym hx4_nmem (by rw [hS3, hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4]; omega) hcov3
    have hcov5 := cover_insert_sym hx5_nmem (by rw [hS4, hS3, hS2, hS1]; clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4, x5]; omega) hcov4
    refine ⟨A5, ?_, ?_, hcov5⟩
    · intro d hd; rw [hnext_eq]
      rcases Finset.mem_insert.mp hd with rfl | h1
      · exact ⟨⟨3, by dsimp only [x5]; ring⟩, by dsimp only [x5]; clear * - hu_ge; omega⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨⟨7, by dsimp only [x4]; ring⟩, by dsimp only [x4]; clear * - hu_ge; omega⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ⟨⟨11, by dsimp only [x3]; ring⟩, by dsimp only [x3]; clear * - hu_ge; omega⟩
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · exact ⟨⟨21, by dsimp only [x2]; ring⟩, by dsimp only [x2]; clear * - hu_ge; omega⟩
            · rcases Finset.mem_insert.mp h4 with rfl | hm
              · exact ⟨⟨39, by dsimp only [x1]; ring⟩, by dsimp only [x1]; clear * - hu_ge; omega⟩
              · obtain ⟨hdvd, hlt⟩ := hA_sub d hm
                rw [hm_eq] at hdvd hlt
                exact ⟨dvd_trans hdvd ⟨17, by ring⟩, by clear * - hlt hu_ge; omega⟩
    · rw [hnext_eq, hS5, hS4, hS3, hS2, hS1]
      clear * - hA_rat hm_eq hu_ge; dsimp only [x1, x2, x3, x4, x5]; omega

private lemma cover_step_mul_add {A F : Finset ℕ} {M q L : ℕ}
    (hL_pos : 0 < L) (hq : 2 ≤ q)
    (hA_sub : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hF_sub : ∀ d ∈ F, d ∣ M ∧ d < M ∧ ¬ q ∣ d)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ F, d) + 1)
    (hA_2L : 2 * L ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hF_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) - L → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ M * q ∧ d < M * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ F, d) + q * ∑ d ∈ A, d ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A', d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ A, d
  set SF := ∑ d ∈ F, d
  let img := A.image (· * q)
  have hdisj : Disjoint F img := by
    rw [Finset.disjoint_left]
    intro x hxF hxI
    rcases Finset.mem_image.mp hxI with ⟨y, _, rfl⟩
    exact (hF_sub (y * q) hxF).2.2 ⟨y, mul_comm y q⟩
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), ← Finset.sum_mul]; ring
  refine ⟨F ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hF | hI
    · have h := hF_sub d hF
      exact ⟨dvd_mul_of_dvd_left h.1 q, lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right M (by omega))⟩
    · rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      have h := hA_sub x hx
      exact ⟨Nat.mul_dvd_mul_right h.1 q, Nat.mul_lt_mul_of_pos_right h.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    rw [Finset.sum_union hdisj, himg_sum] at ht2
    by_cases hlow : t ≤ SF - L
    · obtain ⟨T, hT, hs⟩ := hF_cov t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SD - L) + (SF - L)
      · have hqL : q * L + L ≤ t := by clear * - hlow hstep; omega
        set u := min (SD - L) ((t - L) / q)
        have hu_lo : L ≤ u := by
          apply le_min (by clear * - hA_2L; omega)
          rw [Nat.le_div_iff_mul_le (by clear * - hq; omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          clear * - hqL this; omega
        have hu_hi : u ≤ SD - L := min_le_left _ _
        have hqu_le : q * u ≤ t - L := by
          have hdiv : u ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * u
        have hr_lo : L ≤ r := by clear * - hqu_le hqL; omega
        have hr_hi : r ≤ SF - L := by
          by_cases hcmp : (t - L) / q ≤ SD - L
          · have hu_eq : u = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by clear * - hq; omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [hu_eq]; clear * - hmod hrem hqL; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL_pos
            clear * - hr_lt hq_le hstep hL_pos; omega
          · have hu_eq : u = SD - L := min_eq_left (by clear * - hcmp; omega)
            dsimp only [r]; rw [hu_eq]; clear * - hmid hqu_le; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA_cov u hu_lo hu_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * u := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; clear * - hqu_le hqL; omega
      · have hqS_add : q * (SD - L) + q * L = q * SD := by
          rw [← mul_add, Nat.sub_add_cancel (by clear * - hA_2L; omega : L ≤ SD)]
        have hr_lo : L ≤ t - q * SD := by clear * - hmid hqS_add hstep; omega
        have hr_hi : t - q * SD ≤ SF - L := by clear * - ht2 hqS_add hmid hstep; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov (t - q * SD) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; clear * - hmid hqS_add hstep; omega

private lemma cover_pow_self {m q : ℕ} {D : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 4645641 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 27 + q * 27 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 27 ≤ t → t ≤ (∑ d ∈ D, d) - 27 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 27 ≤ t → t ≤ (∑ d ∈ D', d) - 27 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd (dvd_refl q) h1
    rw [hcop.gcd_eq_one] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    clear * - hle hq; omega
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 27 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 27) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_full_ge_27
    {e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he7 : 2 ≤ e7) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4)
    (_ha1 : 1 ≤ a1) (_ha2 : 1 ≤ a2) (_ha3 : 1 ≤ a3) (_ha4 : 1 ≤ a4)
    (hp1_small : 60 * p1 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17)
    (hp2_small : 60 * p2 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1)
    (hp3_small : 60 * p3 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2)
    (hp4_small : 60 * p4 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    {Delta : ℕ} (hDelta_ge : 27 ≤ Delta)
    (hDelta_lt : 10 * Delta < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :
    ∃ T ⊆ (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors,
      ∑ d ∈ T, d = Delta := by
  obtain ⟨D0, hD0_sub, hD0_rat, hD0_cov⟩ := cover_mul_seventeen_pow e7 e11 he7 he11 (e17 - 1)
  have h17_eq : 1 + (e17 - 1) = e17 := by omega
  rw [h17_eq] at hD0_sub hD0_rat
  have hm0_ge : 4645641 ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 := by
    calc 4645641 = 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 := by decide
      _ ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 := by
        have h7 : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
        have h11 : 11 ^ 1 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11
        have h17 : 17 ^ 1 ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) he17
        gcongr
  have hcop_B : ∀ {q : ℕ}, q.Prime → 17 < q → q.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17) :=
    fun {q} hqp hq17 =>
      ((((prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm.mul_right
        ((prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm.pow_right e7)).mul_right
        ((prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm.pow_right e11)).mul_right
        ((prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm.pow_right 2)).mul_right
        ((prime_coprime_of_lt (by decide) hqp hq17).symm.pow_right e17)
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) hm0_ge
      (hcop_B hp1_p (by clear * - hp1_lo; omega))
      (by clear * - hm0_ge hD0_rat hp1_small; omega) hD0_sub hD0_rat hD0_cov
  have hm1_ge : 4645641 ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 :=
    le_trans hm0_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a1 (by clear * - hp1_lo; omega))))
  have hcop_A1 : ∀ {q : ℕ}, q.Prime → p1 < q → q.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1) :=
    fun {q} hqp hqp1 =>
      (hcop_B hqp (by clear * - hp1_lo hqp1; omega)).mul_right
        ((prime_coprime_of_lt hp1_p hqp hqp1).symm.pow_right a1)
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) hm1_ge
      (hcop_A1 hp2_p hp12)
      (by clear * - hm1_ge hD1_rat hp2_small; omega) hD1_sub hD1_rat hD1_cov
  have hm2_ge : 4645641 ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 :=
    le_trans hm1_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a2 (by clear * - hp1_lo hp12; omega))))
  have hcop_A2 : ∀ {q : ℕ}, q.Prime → p2 < q → q.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2) :=
    fun {q} hqp hqp2 =>
      (hcop_A1 hqp (by clear * - hp12 hqp2; omega)).mul_right
        ((prime_coprime_of_lt hp2_p hqp hqp2).symm.pow_right a2)
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) hm2_ge
      (hcop_A2 hp3_p hp23)
      (by clear * - hm2_ge hD2_rat hp3_small; omega) hD2_sub hD2_rat hD2_cov
  have hm3_ge : 4645641 ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    le_trans hm2_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a3 (by clear * - hp1_lo hp12 hp23; omega))))
  have hcop_A3 : ∀ {q : ℕ}, q.Prime → p3 < q → q.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    fun {q} hqp hqp3 =>
      (hcop_A2 hqp (by clear * - hp23 hqp3; omega)).mul_right
        ((prime_coprime_of_lt hp3_p hqp hqp3).symm.pow_right a3)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) hm3_ge
      (hcop_A3 hp4_p hp34)
      (by clear * - hm3_ge hD3_rat hp4_small; omega) hD3_sub hD3_rat hD3_cov
  have hm4_ge : 4645641 ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    le_trans hm3_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))))
  have hDelta_hi : Delta ≤ (∑ d ∈ D4, d) - 27 := by
    clear * - hm4_ge hD4_rat hDelta_lt; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hD4_cov Delta hDelta_ge hDelta_hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (hD4_sub d (hT_sub hd)), hT_sum⟩

/- ### Part 4: Pure-`ℕ` kernel certificate for `Δ = 6` -/

private def badMod (s : ℕ) : Bool :=
  s % 7 == 0 || s % 11 == 0 || s % 13 == 0 || s % 17 == 0

private def checkA4Ge2 (m3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow4, sig4 =>
    if m3 * pow4 >= LIMIT then true
    else
      let nn := m3 * pow4
      let sn := s3 * sig4
      if sn > 2 * nn && sn - 2 * nn == 6 then false
      else
        let pow4' := pow4 * p4
        checkA4Ge2 m3 s3 p4 fuel pow4' (sig4 + pow4')

private def checkA4Eq1 (m3 s3 D3 p3 : ℕ) : Bool :=
  if s3 <= 6 then true
  else
    let num := s3 - 6
    if num % D3 != 0 then true
    else
      let p4 := num / D3
      if p4 <= p3 || m3 * p4 >= LIMIT then true
      else if p4 % 2 == 0 || p4 % 3 == 0 then true
      else false

private def checkLeaf (m3 s3 p3 : ℕ) : Bool :=
  let D3 := 2 * m3 - s3
  checkA4Eq1 m3 s3 D3 p3 &&
  (if m3 * (p3 + 2) * (p3 + 2) >= LIMIT then true
   else
     let p4 := s3 / D3 + 1
     if p4 <= p3 || m3 * p4 * p4 >= LIMIT then true
     else checkA4Ge2 m3 s3 p4 12 (p4 * p4) (1 + p4 + p4 * p4))

private def checkA3 (m2 s2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow3, sig3 =>
    let m3 := m2 * pow3
    if m3 * (p3 + 2) >= LIMIT then true
    else
      let ok :=
        if badMod sig3 then true
        else
          let s3 := s2 * sig3
          if s3 >= 2 * m3 then true
          else checkLeaf m3 s3 p3
      if !ok then false
      else
        let pow3' := pow3 * p3
        checkA3 m2 s2 p3 fuel pow3' (sig3 + pow3')

private def checkP3List (m2 s2 p2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    if p3 <= p2 then checkP3List m2 s2 p2 rest
    else if m2 * p3 * (p3 + 2) >= LIMIT then true
    else if s2 * p3 * p3 <= 2 * m2 * (p3 - 1) * (p3 - 1) then true
    else checkA3 m2 s2 p3 12 p3 (1 + p3) && checkP3List m2 s2 p2 rest

private def p3List : List ℕ := [
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
  743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
  863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
  997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
  1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237,
  1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
  1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
  1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913,
  1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063,
  2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341,
  2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
  2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
  2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897,
  2903, 2909, 2917, 2927
]

private def checkA2 (m1 s1 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow2, sig2 =>
    let m2 := m1 * pow2
    if m2 * (p2 + 2) * (p2 + 4) >= LIMIT then true
    else
      let ok :=
        if badMod sig2 then true
        else
          let s2 := s1 * sig2
          if s2 >= 2 * m2 then true
          else
            (m2 * 2930 * 2932 >= LIMIT || s2 * 2930 * 2930 <= 2 * m2 * 2929 * 2929) &&
            checkP3List m2 s2 p2 p3List
      if !ok then false
      else
        let pow2' := pow2 * p2
        checkA2 m1 s1 p2 fuel pow2' (sig2 + pow2')

private def checkP2List (m1 s1 p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 <= p1 then checkP2List m1 s1 p1 rest
    else if m1 * p2 * (p2 + 2) * (p2 + 4) >= LIMIT then true
    else if s1 * p2 * p2 * p2 <= 2 * m1 * (p2 - 1) * (p2 - 1) * (p2 - 1) then true
    else checkA2 m1 s1 p2 12 p2 (1 + p2) && checkP2List m1 s1 p1 rest

private def p2List : List ℕ := [
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541, 547
]

private def checkA1 (B sB p1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pow1, sig1 =>
    let m1 := B * pow1
    if m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) >= LIMIT then true
    else
      let ok :=
        if badMod sig1 then true
        else
          let s1 := sB * sig1
          if s1 >= 2 * m1 then true
          else
            (m1 * 550 * 552 * 554 >= LIMIT || s1 * 550 * 550 * 550 <= 2 * m1 * 549 * 549 * 549) &&
            checkP2List m1 s1 p1 p2List
      if !ok then false
      else
        let pow1' := pow1 * p1
        checkA1 B sB p1 fuel pow1' (sig1 + pow1')

private def checkP1List (B sB : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) >= LIMIT then true
    else if sB * p1 * p1 * p1 * p1 <= 2 * B * (p1 - 1) * (p1 - 1) * (p1 - 1) * (p1 - 1) then true
    else checkA1 B sB p1 12 p1 (1 + p1) && checkP1List B sB rest

private def p1List : List ℕ := [
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251
]

private def checkE17 (m11 s11 : ℕ) : List ℕ → Bool
  | [] => true
  | e17 :: rest =>
    let B := m11 * 17 ^ e17
    if B * (83 * 85 * 87 * 89) >= LIMIT then true
    else
      let sig17 := sigmaPE 17 e17
      let ok := if badMod sig17 then true else
        let sB := s11 * sig17
        if sB >= 2 * B then true else checkP1List B sB p1List
      ok && checkE17 m11 s11 rest

private def checkE11 (m7 s7 : ℕ) : List ℕ → Bool
  | [] => true
  | e11 :: rest =>
    let m11 := m7 * 11 ^ e11
    if m11 * (17 * 83 * 85 * 87 * 89) >= LIMIT then true
    else
      let sig11 := sigmaPE 11 e11
      let ok := if badMod sig11 then true else checkE17 m11 (s7 * sig11) [1, 2, 3, 4, 5, 6]
      ok && checkE11 m7 s7 rest

private def checkE7 (e7 : ℕ) : Bool :=
  let sig7 := sigmaPE 7 e7
  if badMod sig7 then true
  else checkE11 (3 * 169 * 7 ^ e7) (4 * 183 * sig7) [1, 2, 3, 4, 5, 6, 7]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private lemma mem_primeList_of_sieve {lo len : ℕ} {ps : List ℕ}
    (hsieve : (List.range len).all
      (fun k => let p := lo + k; smallDivs.any (fun d => decide (p % d = 0)) || ps.contains p) = true)
    {p : ℕ} (hp_p : p.Prime) (hp_gt59 : 59 < p) (hlo : lo ≤ p) (hhi : p < lo + len) :
    p ∈ ps := by
  have hk_mem : p - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hsieve (p - lo) hk_mem
  have hadd : lo + (p - lo) = p := by omega
  dsimp only at h1
  rw [hadd, Bool.or_eq_true] at h1
  rcases h1 with hdvd | hmem
  · exfalso
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdvd
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_rng : 2 ≤ d ∧ d ≤ 59 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases (Nat.dvd_prime hp_p).mp hd_dvd with h1 | heq
    · omega
    · omega
  · exact List.contains_iff_mem.mp hmem

private lemma p1List_sieve :
    (List.range 171).all (fun k => let p := 83 + k; smallDivs.any (fun d => decide (p % d = 0)) || p1List.contains p) = true := by
  decide +kernel

private lemma p2List_sieve :
    (List.range 465).all (fun k => let p := 85 + k; smallDivs.any (fun d => decide (p % d = 0)) || p2List.contains p) = true := by
  decide +kernel

private lemma p3List_sieve :
    (List.range 2843).all (fun k => let p := 87 + k; smallDivs.any (fun d => decide (p % d = 0)) || p3List.contains p) = true := by
  decide +kernel

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

private lemma pairwise_of_isStrictInc : ∀ l : List ℕ, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold isStrictInc at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_isStrictInc (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    exact ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact h.1
      · exact lt_trans h.1 (ih.1 x hrest), List.pairwise_cons.mpr ih⟩

private lemma p1List_pw : p1List.Pairwise (· < ·) := pairwise_of_isStrictInc p1List (by decide +kernel)
private lemma p2List_pw : p2List.Pairwise (· < ·) := pairwise_of_isStrictInc p2List (by decide +kernel)
private lemma p3List_pw : p3List.Pairwise (· < ·) := pairwise_of_isStrictInc p3List (by decide +kernel)

private lemma e7_2_ok : checkE7 2 = true := by decide +kernel
private lemma e7_3_ok : checkE7 3 = true := by decide +kernel
private lemma e7_rest_ok : [4, 5, 6, 7, 8, 9].all checkE7 = true := by decide +kernel

private lemma checkE7_all {e7 : ℕ} (hlo : 2 ≤ e7) (hhi : e7 ≤ 9) : checkE7 e7 = true := by
  have hmem : e7 ∈ [2, 3, 4, 5, 6, 7, 8, 9] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | hrest
  · exact e7_2_ok
  · exact e7_3_ok
  · exact List.all_eq_true.mp e7_rest_ok e7 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hrest)

/- ### Part 5: Soundness of the pure-`ℕ` certificate -/

private lemma badMod_false_of_ndvd {s : ℕ}
    (h7 : ¬ 7 ∣ s) (h11 : ¬ 11 ∣ s) (h13 : ¬ 13 ∣ s) (h17 : ¬ 17 ∣ s) :
    badMod s = false := by
  unfold badMod
  have hm7 : s % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
  have hm11 : s % 11 ≠ 0 := fun h => h11 (Nat.dvd_of_mod_eq_zero h)
  have hm13 : s % 13 ≠ 0 := fun h => h13 (Nat.dvd_of_mod_eq_zero h)
  have hm17 : s % 17 ≠ 0 := fun h => h17 (Nat.dvd_of_mod_eq_zero h)
  simp [hm7, hm11, hm13, hm17]

private lemma badMod_false_of_dvd {a b : ℕ} (hdvd : a ∣ b) (h : badMod b = false) : badMod a = false := by
  unfold badMod at h ⊢
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro h0; exact h.1.1.1 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd))
  · intro h0; exact h.1.1.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd))
  · intro h0; exact h.1.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd))
  · intro h0; exact h.2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd))

private lemma abund_lt_2_two {m2 s2 q p3 a3 p4 a4 : ℕ}
    (hq : 2 ≤ q) (hqp3 : q ≤ p3) (hqp4 : q ≤ p4) (hs2 : 0 < s2)
    (hcap : s2 * q * q ≤ 2 * m2 * (q - 1) * (q - 1)) :
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m2 * p3 ^ a3 * p4 ^ a4) := by
  have h3 := sigmaPE_le_ratio hq hqp3 (a := a3)
  have h4 := sigmaPE_le_ratio hq hqp4 (a := a4)
  have hprod := Nat.mul_lt_mul_of_lt_of_lt h3 h4
  have hmul : ((q - 1) * (q - 1)) * (s2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((q - 1) * (q - 1)) * (2 * (m2 * p3 ^ a3 * p4 ^ a4)) := by
    calc ((q - 1) * (q - 1)) * (s2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = s2 * (((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4)) := by ring
      _ < s2 * ((q * p3 ^ a3) * (q * p4 ^ a4)) := Nat.mul_lt_mul_of_pos_left hprod hs2
      _ = (s2 * q * q) * (p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * m2 * (q - 1) * (q - 1)) * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hcap
      _ = ((q - 1) * (q - 1)) * (2 * (m2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma abund_lt_2_three {m1 s1 q p2 a2 p3 a3 p4 a4 : ℕ}
    (hq : 2 ≤ q) (hqp2 : q ≤ p2) (hqp3 : q ≤ p3) (hqp4 : q ≤ p4) (hs1 : 0 < s1)
    (hcap : s1 * q * q * q ≤ 2 * m1 * (q - 1) * (q - 1) * (q - 1)) :
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h2 := sigmaPE_le_ratio hq hqp2 (a := a2)
  have h3 := sigmaPE_le_ratio hq hqp3 (a := a3)
  have h4 := sigmaPE_le_ratio hq hqp4 (a := a4)
  have hprod := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2 h3) h4
  have hmul : ((q - 1) * (q - 1) * (q - 1)) * (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((q - 1) * (q - 1) * (q - 1)) * (2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc ((q - 1) * (q - 1) * (q - 1)) * (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = s1 * (((q - 1) * sigmaPE p2 a2) * ((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4)) := by ring
      _ < s1 * ((q * p2 ^ a2) * (q * p3 ^ a3) * (q * p4 ^ a4)) := Nat.mul_lt_mul_of_pos_left hprod hs1
      _ = (s1 * q * q * q) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * m1 * (q - 1) * (q - 1) * (q - 1)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hcap
      _ = ((q - 1) * (q - 1) * (q - 1)) * (2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma abund_lt_2_four {B sB q p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hq : 2 ≤ q) (hqp1 : q ≤ p1) (hqp2 : q ≤ p2) (hqp3 : q ≤ p3) (hqp4 : q ≤ p4) (hsB : 0 < sB)
    (hcap : sB * q * q * q * q ≤ 2 * B * (q - 1) * (q - 1) * (q - 1) * (q - 1)) :
    sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h1 := sigmaPE_le_ratio hq hqp1 (a := a1)
  have h2 := sigmaPE_le_ratio hq hqp2 (a := a2)
  have h3 := sigmaPE_le_ratio hq hqp3 (a := a3)
  have h4 := sigmaPE_le_ratio hq hqp4 (a := a4)
  have hprod := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
  have hmul : ((q - 1) * (q - 1) * (q - 1) * (q - 1)) *
        (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((q - 1) * (q - 1) * (q - 1) * (q - 1)) * (2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc ((q - 1) * (q - 1) * (q - 1) * (q - 1)) *
            (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
        = sB * (((q - 1) * sigmaPE p1 a1) * ((q - 1) * sigmaPE p2 a2) *
            ((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4)) := by ring
      _ < sB * ((q * p1 ^ a1) * (q * p2 ^ a2) * (q * p3 ^ a3) * (q * p4 ^ a4)) :=
            Nat.mul_lt_mul_of_pos_left hprod hsB
      _ = (sB * q * q * q * q) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * B * (q - 1) * (q - 1) * (q - 1) * (q - 1)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul_right _ hcap
      _ = ((q - 1) * (q - 1) * (q - 1) * (q - 1)) * (2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma checkA4Ge2_sound {m3 s3 p4 : ℕ} (hp4 : 2 ≤ p4) :
    ∀ fuel k, checkA4Ge2 m3 s3 p4 fuel (p4 ^ k) (sigmaPE p4 k) = true →
      ∀ a4, k ≤ a4 →
        m3 * p4 ^ a4 < LIMIT →
        2 * (m3 * p4 ^ a4) < s3 * sigmaPE p4 a4 →
        s3 * sigmaPE p4 a4 - 2 * (m3 * p4 ^ a4) = 6 → False
  | 0, _, hck => by simp [checkA4Ge2] at hck
  | fuel + 1, k, hck => by
    intro a4 hka hlt hab hd
    unfold checkA4Ge2 at hck
    have hlt_k : m3 * p4 ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right (by omega) hka)) hlt
    have hnotge : ¬ (m3 * p4 ^ k ≥ LIMIT) := by omega
    rw [if_neg hnotge] at hck
    set bad : Bool :=
      decide (s3 * sigmaPE p4 k > 2 * (m3 * p4 ^ k)) &&
      (s3 * sigmaPE p4 k - 2 * (m3 * p4 ^ k) == 6)
    have hck_if : (if bad = true then false else checkA4Ge2 m3 s3 p4 fuel (p4 ^ k * p4) (sigmaPE p4 k + p4 ^ k * p4)) = true := hck
    by_cases heq : a4 = k
    · subst heq
      have hbad : bad = true := by
        dsimp only [bad]
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hab, by simp [hd]⟩
      rw [if_pos hbad] at hck_if; cases hck_if
    · have hnext : checkA4Ge2 m3 s3 p4 fuel (p4 ^ k * p4) (sigmaPE p4 k + p4 ^ k * p4) = true := by
        cases h : bad
        · simpa [h] using hck_if
        · simp [h] at hck_if
      have hpow : p4 ^ k * p4 = p4 ^ (k + 1) := by ring
      have hsig : sigmaPE p4 k + p4 ^ (k + 1) = sigmaPE p4 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA4Ge2_sound hp4 fuel (k + 1) hnext a4 (by omega) hlt hab hd

private lemma checkA4Eq1_sound {m3 s3 p3 p4 : ℕ}
    (hck : checkA4Eq1 m3 s3 (2 * m3 - s3) p3 = true)
    (hs3_lt : s3 < 2 * m3) (hp4_p : p4.Prime) (hp34 : p3 < p4) (hp4_gt3 : 3 < p4)
    (hlt : m3 * p4 < LIMIT) (heq : s3 * (p4 + 1) = 2 * (m3 * p4) + 6) : False := by
  set D3 := 2 * m3 - s3
  have hD3_pos : 0 < D3 := by dsimp only [D3]; omega
  have hmul : D3 * p4 = s3 - 6 := by
    have h1 : s3 * p4 + s3 = 2 * m3 * p4 + 6 := by linarith
    have h2 : (2 * m3 - s3) * p4 + s3 * p4 = 2 * m3 * p4 := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hs3_lt)]
    dsimp only [D3]; omega
  have hs3_gt : 6 < s3 := by
    have : 0 < D3 * p4 := Nat.mul_pos hD3_pos (by omega)
    omega
  have hmod0 : (s3 - 6) % D3 = 0 := by rw [← hmul]; exact Nat.mul_mod_right D3 p4
  have hdiv : (s3 - 6) / D3 = p4 := by rw [← hmul, mul_comm]; exact Nat.mul_div_cancel p4 hD3_pos
  have hp4_odd : p4 % 2 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4_p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have hp4_nd3 : p4 % 3 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4_p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  unfold checkA4Eq1 at hck
  have h1 : ¬ (s3 ≤ 6) := by omega
  have h2 : ¬ ((s3 - 6) % D3 != 0) := by simp [hmod0]
  have h3 : ¬ (decide (p4 ≤ p3) || decide (m3 * p4 ≥ LIMIT)) = true := by simp; omega
  have h4 : ¬ (p4 % 2 == 0 || p4 % 3 == 0) = true := by simp [hp4_odd, hp4_nd3]
  rw [if_neg h1] at hck
  dsimp only at hck
  rw [if_neg h2] at hck
  rw [hdiv] at hck
  change (if (decide (p4 ≤ p3) || decide (m3 * p4 ≥ LIMIT)) = true then true
    else if (p4 % 2 == 0 || p4 % 3 == 0) = true then true else false) = true at hck
  rw [if_neg h3, if_neg h4] at hck
  cases hck

private lemma checkLeaf_sound {m3 s3 p3 p4 a4 : ℕ}
    (hck : checkLeaf m3 s3 p3 = true)
    (hs3_lt : s3 < 2 * m3) (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime) (hp4_gt3 : 3 < p4) (ha4 : 1 ≤ a4)
    (hlt : m3 * p4 ^ a4 < LIMIT)
    (hab : 2 * (m3 * p4 ^ a4) < s3 * sigmaPE p4 a4)
    (hdef_p4 : 2 ≤ a4 → s3 * (p4 + 1) < 2 * (m3 * p4))
    (hd : s3 * sigmaPE p4 a4 - 2 * (m3 * p4 ^ a4) = 6) : False := by
  unfold checkLeaf at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨hc1, hcge2⟩
  by_cases ha1 : a4 = 1
  · subst ha1
    have hsig1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hpow1 : p4 ^ 1 = p4 := pow_one p4
    rw [hsig1, hpow1] at hab hd
    rw [hpow1] at hlt
    exact checkA4Eq1_sound hc1 hs3_lt hp4_p (by omega) hp4_gt3 hlt (by omega)
  · have ha4_ge2 : 2 ≤ a4 := by omega
    have hdef1 := hdef_p4 ha4_ge2
    have hlt_sq : m3 * (p3 + 2) * (p3 + 2) < LIMIT := by
      have hle : m3 * (p3 + 2) * (p3 + 2) ≤ m3 * p4 ^ a4 := by
        calc m3 * (p3 + 2) * (p3 + 2)
            = m3 * ((p3 + 2) * (p3 + 2)) := by ring
          _ ≤ m3 * (p4 * p4) := Nat.mul_le_mul_left m3 (Nat.mul_le_mul hp34 hp34)
          _ = m3 * p4 ^ 2 := by ring
          _ ≤ m3 * p4 ^ a4 := Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right (by omega) ha4_ge2)
      exact lt_of_le_of_lt hle hlt
    rw [if_neg (by omega : ¬ (m3 * (p3 + 2) * (p3 + 2) ≥ LIMIT))] at hcge2
    set D3 := 2 * m3 - s3
    have hD3_pos : 0 < D3 := by dsimp only [D3]; omega
    have hlo : s3 < D3 * p4 := by
      have h1 : (2 * m3 - s3) * p4 + s3 * p4 = 2 * m3 * p4 := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hs3_lt)]
      dsimp only [D3]; nlinarith
    have hhi : D3 * (p4 - 1) < s3 := by
      have hsig_lt := sigmaPE_lt_mul p4 a4 (by omega)
      have h1 : (p4 - 1) * (2 * (m3 * p4 ^ a4)) < (p4 - 1) * (s3 * sigmaPE p4 a4) :=
        Nat.mul_lt_mul_of_pos_left hab (by omega)
      have h2 : (p4 - 1) * (s3 * sigmaPE p4 a4) < s3 * (p4 * p4 ^ a4) := by
        calc (p4 - 1) * (s3 * sigmaPE p4 a4) = s3 * ((p4 - 1) * sigmaPE p4 a4) := by ring
          _ < s3 * (p4 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hsig_lt (by
              by_contra h0; have : s3 = 0 := by omega
              subst this; simp at hab)
      have h3 : (2 * m3 * (p4 - 1)) * p4 ^ a4 < (s3 * p4) * p4 ^ a4 := by
        calc (2 * m3 * (p4 - 1)) * p4 ^ a4 = (p4 - 1) * (2 * (m3 * p4 ^ a4)) := by ring
          _ < s3 * (p4 * p4 ^ a4) := lt_trans h1 h2
          _ = (s3 * p4) * p4 ^ a4 := by ring
      have h4 : 2 * m3 * (p4 - 1) < s3 * p4 := Nat.lt_of_mul_lt_mul_right h3
      have h5 : (2 * m3 - s3) * (p4 - 1) + s3 * (p4 - 1) = 2 * m3 * (p4 - 1) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hs3_lt)]
      have h6 : s3 * (p4 - 1) + s3 = s3 * p4 := by
        have : (p4 - 1) + 1 = p4 := by omega
        calc s3 * (p4 - 1) + s3 = s3 * ((p4 - 1) + 1) := by ring
          _ = s3 * p4 := by rw [this]
      dsimp only [D3]; omega
    have hp4_eq : p4 = s3 / D3 + 1 := by
      have hmod := (Nat.div_add_mod s3 D3).symm
      have hrem : s3 % D3 < D3 := Nat.mod_lt s3 hD3_pos
      have hge : s3 / D3 + 1 ≤ p4 := by
        by_contra hc
        have hle : p4 ≤ s3 / D3 := by omega
        have : D3 * p4 ≤ D3 * (s3 / D3) := Nat.mul_le_mul_left D3 hle
        omega
      have hle : p4 ≤ s3 / D3 + 1 := by
        by_contra hc
        have hge2 : s3 / D3 + 1 ≤ p4 - 1 := by omega
        have : D3 * (s3 / D3 + 1) ≤ D3 * (p4 - 1) := Nat.mul_le_mul_left D3 hge2
        have : D3 * (s3 / D3) + D3 ≤ D3 * (p4 - 1) := by linarith
        omega
      omega
    have hlt2 : m3 * p4 * p4 < LIMIT := by
      calc m3 * p4 * p4 = m3 * p4 ^ 2 := by ring
        _ ≤ m3 * p4 ^ a4 := Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right (by omega) ha4_ge2)
        _ < LIMIT := hlt
    rw [← hp4_eq] at hcge2
    have hnot : ¬ (decide (p4 ≤ p3) || decide (m3 * p4 * p4 ≥ LIMIT)) = true := by simp; omega
    change (if (decide (p4 ≤ p3) || decide (m3 * p4 * p4 ≥ LIMIT)) = true then true else _) = true at hcge2
    rw [if_neg hnot] at hcge2
    have hsq : p4 * p4 = p4 ^ 2 := by ring
    have hsig2 : 1 + p4 + p4 ^ 2 = sigmaPE p4 2 := by simp [sigmaPE]
    rw [hsq, hsig2] at hcge2
    exact checkA4Ge2_sound (by omega) 12 2 hcge2 a4 ha4_ge2 hlt hab hd

private lemma checkA3_sound {m2 s2 p3 p4 a4 : ℕ} (hp3_ge : 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp4_p : p4.Prime) (hp4_gt3 : 3 < p4) (ha4 : 1 ≤ a4) :
    ∀ fuel k, checkA3 m2 s2 p3 fuel (p3 ^ k) (sigmaPE p3 k) = true →
      ∀ a3, k ≤ a3 →
        m2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        s2 * sigmaPE p3 a3 < 2 * (m2 * p3 ^ a3) →
        badMod (sigmaPE p3 a3) = false →
        2 * (m2 * p3 ^ a3 * p4 ^ a4) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
        (2 ≤ a4 → s2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m2 * p3 ^ a3 * p4)) →
        s2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m2 * p3 ^ a3 * p4 ^ a4) = 6 → False
  | 0, _, hck => by simp [checkA3] at hck
  | fuel + 1, k, hck => by
    intro a3 hka hlt hs3_lt hbm hab hdef4 hd
    unfold checkA3 at hck
    have hlt_k : m2 * p3 ^ k * (p3 + 2) < LIMIT := by
      calc m2 * p3 ^ k * (p3 + 2) ≤ m2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left m2 (Nat.pow_le_pow_right (by omega) hka))
              (le_trans hp34 (le_pow_of_pos (by omega) ha4))
        _ < LIMIT := hlt
    have hnotge : ¬ (m2 * p3 ^ k * (p3 + 2) ≥ LIMIT) := by omega
    dsimp only at hck
    rw [if_neg hnotge] at hck
    set ok : Bool :=
      if badMod (sigmaPE p3 k) = true then true
      else if s2 * sigmaPE p3 k ≥ 2 * (m2 * p3 ^ k) then true
      else checkLeaf (m2 * p3 ^ k) (s2 * sigmaPE p3 k) p3
    have hck_if : (if (!ok) = true then false else checkA3 m2 s2 p3 fuel (p3 ^ k * p3) (sigmaPE p3 k + p3 ^ k * p3)) = true := hck
    have hok_true : ok = true := by
      cases h : ok
      · simp [h] at hck_if
      · rfl
    have hnext : checkA3 m2 s2 p3 fuel (p3 ^ k * p3) (sigmaPE p3 k + p3 ^ k * p3) = true := by
      simpa [hok_true] using hck_if
    by_cases heq : a3 = k
    · subst heq
      dsimp only [ok] at hok_true
      rw [if_neg (by simp [hbm]), if_neg (by omega)] at hok_true
      exact checkLeaf_sound hok_true hs3_lt hp34 hp4_p hp4_gt3 ha4 hlt hab hdef4 hd
    · have hpow : p3 ^ k * p3 = p3 ^ (k + 1) := by ring
      have hsig : sigmaPE p3 k + p3 ^ (k + 1) = sigmaPE p3 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA3_sound hp3_ge hp34 hp4_p hp4_gt3 ha4 fuel (k + 1) hnext a3 (by omega) hlt hs3_lt hbm hab hdef4 hd

private lemma checkP3List_sound {m2 s2 p2 p3 a3 p4 a4 : ℕ}
    (hs2_pos : 0 < s2) (hp2_ge : 2 ≤ p2) (hp23 : p2 < p3) (hp34 : p3 + 2 ≤ p4)
    (hp4_p : p4.Prime) (hp4_gt3 : 3 < p4) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) →
      checkP3List m2 s2 p2 ps = true → p3 ∈ ps →
      m2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      s2 * sigmaPE p3 a3 < 2 * (m2 * p3 ^ a3) →
      badMod (sigmaPE p3 a3) = false →
      2 * (m2 * p3 ^ a3 * p4 ^ a4) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (2 ≤ a4 → s2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m2 * p3 ^ a3 * p4)) →
      s2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m2 * p3 ^ a3 * p4 ^ a4) = 6 → False
  | [], _, _, hmem => by simp at hmem
  | q :: rest, hpw, hck, hmem => by
    intro hlt hs3_lt hbm hab hdef4 hd
    have hpw_cons := List.pairwise_cons.mp hpw
    have hqp3 : q ≤ p3 := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 p3 hrest)
    unfold checkP3List at hck
    by_cases hq_le : q ≤ p2
    · rw [if_pos hq_le] at hck
      have hne : p3 ≠ q := by omega
      have hrest : p3 ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hne
        · exact hr
      exact checkP3List_sound hs2_pos hp2_ge hp23 hp34 hp4_p hp4_gt3 ha3 ha4 rest hpw_cons.2 hck hrest
        hlt hs3_lt hbm hab hdef4 hd
    · rw [if_neg hq_le] at hck
      have hnot_lim : ¬ (m2 * q * (q + 2) ≥ LIMIT) := by
        have hle : m2 * q * (q + 2) ≤ m2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m2 (le_trans hqp3 (le_pow_of_pos (by omega) ha3)))
            (le_trans (by omega : q + 2 ≤ p4) (le_pow_of_pos (by omega) ha4))
        omega
      rw [if_neg hnot_lim] at hck
      have hnot_ab : ¬ (s2 * q * q ≤ 2 * m2 * (q - 1) * (q - 1)) := fun hcap => by
        have hlt2 := abund_lt_2_two (a3 := a3) (a4 := a4) (by omega : 2 ≤ q) hqp3 (by omega : q ≤ p4) hs2_pos hcap
        omega
      rw [if_neg hnot_ab, Bool.and_eq_true] at hck
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hck1 : checkA3 m2 s2 p3 12 (p3 ^ 1) (sigmaPE p3 1) = true := by
          simpa [pow_one, sigmaPE, add_comm] using hck.1
        exact checkA3_sound (by omega) hp34 hp4_p hp4_gt3 ha4 12 1 hck1 a3 ha3 hlt hs3_lt hbm hab hdef4 hd
      · exact checkP3List_sound hs2_pos hp2_ge hp23 hp34 hp4_p hp4_gt3 ha3 ha4 rest hpw_cons.2 hck.2 hrest
          hlt hs3_lt hbm hab hdef4 hd

private lemma checkA2_sound {m1 s1 p2 p3 a3 p4 a4 : ℕ}
    (hs1_pos : 0 < s1) (hp2_ge : 85 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ fuel k, checkA2 m1 s1 p2 fuel (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ a2, k ≤ a2 →
        m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
        s1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (m1 * p2 ^ a2 * p3 ^ a3) →
        badMod (sigmaPE p2 a2) = false →
        badMod (sigmaPE p3 a3) = false →
        2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
        (2 ≤ a4 → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4)) →
        s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) = 6 → False
  | 0, _, hck => by simp [checkA2] at hck
  | fuel + 1, k, hck => by
    intro a2 hka hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd
    unfold checkA2 at hck
    have hlt_k : m1 * p2 ^ k * (p2 + 2) * (p2 + 4) < LIMIT := by
      calc m1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left m1 (Nat.pow_le_pow_right (by omega) hka))
                (le_trans hp23 (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : p2 + 4 ≤ p4) (le_pow_of_pos (by omega) ha4))
        _ < LIMIT := hlt
    have hnotge : ¬ (m1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≥ LIMIT) := by omega
    dsimp only at hck
    rw [if_neg hnotge] at hck
    set ok : Bool :=
      if badMod (sigmaPE p2 k) = true then true
      else if s1 * sigmaPE p2 k ≥ 2 * (m1 * p2 ^ k) then true
      else
        (decide (m1 * p2 ^ k * 2930 * 2932 ≥ LIMIT) ||
          decide (s1 * sigmaPE p2 k * 2930 * 2930 ≤ 2 * (m1 * p2 ^ k) * 2929 * 2929)) &&
        checkP3List (m1 * p2 ^ k) (s1 * sigmaPE p2 k) p2 p3List
    have hck_if : (if (!ok) = true then false else checkA2 m1 s1 p2 fuel (p2 ^ k * p2) (sigmaPE p2 k + p2 ^ k * p2)) = true := hck
    have hok_true : ok = true := by
      cases h : ok
      · simp [h] at hck_if
      · rfl
    have hnext : checkA2 m1 s1 p2 fuel (p2 ^ k * p2) (sigmaPE p2 k + p2 ^ k * p2) = true := by
      simpa [hok_true] using hck_if
    by_cases heq : a2 = k
    · subst heq
      dsimp only [ok] at hok_true
      rw [if_neg (by simp [hbm2]), if_neg (by omega)] at hok_true
      have hok := hok_true
      rw [Bool.and_eq_true, Bool.or_eq_true] at hok
      have hp3_lt : p3 < 2930 := by
        by_contra hge
        rcases hok.1 with hlim | habc
        · have hlim' : LIMIT ≤ m1 * p2 ^ a2 * 2930 * 2932 := of_decide_eq_true hlim
          have hle : m1 * p2 ^ a2 * 2930 * 2932 ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (by omega) (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : 2932 ≤ p4) (le_pow_of_pos (by omega) ha4))
          omega
        · have hcap : s1 * sigmaPE p2 a2 * 2930 * 2930 ≤ 2 * (m1 * p2 ^ a2) * 2929 * 2929 := of_decide_eq_true habc
          have hs2_pos : 0 < s1 * sigmaPE p2 a2 := Nat.mul_pos hs1_pos (sigmaPE_pos p2 a2)
          have hlt2 := abund_lt_2_two (q := 2930) (a3 := a3) (a4 := a4)
            (by decide) (by omega : 2930 ≤ p3) (by omega : 2930 ≤ p4) hs2_pos hcap
          omega
      have hp3_mem : p3 ∈ p3List := mem_primeList_of_sieve p3List_sieve hp3_p (by omega) (by omega) (by omega)
      exact checkP3List_sound (Nat.mul_pos hs1_pos (sigmaPE_pos p2 a2)) (by omega) (by omega) hp34
        hp4_p (by omega) ha3 ha4 p3List p3List_pw hok.2 hp3_mem hlt hs3_lt hbm3 hab hdef4 hd
    · have hpow : p2 ^ k * p2 = p2 ^ (k + 1) := by ring
      have hsig : sigmaPE p2 k + p2 ^ (k + 1) = sigmaPE p2 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA2_sound hs1_pos hp2_ge hp23 hp34 hp3_p hp4_p ha3 ha4 fuel (k + 1) hnext a2 (by omega)
        hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd

private lemma checkP2List_sound {m1 s1 p1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hs1_pos : 0 < s1) (hp1_ge : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) →
      checkP2List m1 s1 p1 ps = true → p2 ∈ ps →
      m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
      s1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (m1 * p2 ^ a2 * p3 ^ a3) →
      badMod (sigmaPE p2 a2) = false →
      badMod (sigmaPE p3 a3) = false →
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (2 ≤ a4 → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4)) →
      s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) = 6 → False
  | [], _, _, hmem => by simp at hmem
  | q :: rest, hpw, hck, hmem => by
    intro hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd
    have hpw_cons := List.pairwise_cons.mp hpw
    have hqp2 : q ≤ p2 := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 p2 hrest)
    unfold checkP2List at hck
    by_cases hq_le : q ≤ p1
    · rw [if_pos hq_le] at hck
      have hrest : p2 ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · omega
        · exact hr
      exact checkP2List_sound hs1_pos hp1_ge hp12 hp23 hp34 hp3_p hp4_p ha2 ha3 ha4 rest hpw_cons.2 hck hrest
        hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd
    · rw [if_neg hq_le] at hck
      have hnot_lim : ¬ (m1 * q * (q + 2) * (q + 4) ≥ LIMIT) := by
        have hle : m1 * q * (q + 2) * (q + 4) ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left m1 (le_trans hqp2 (le_pow_of_pos (by omega) ha2)))
              (le_trans (by omega : q + 2 ≤ p3) (le_pow_of_pos (by omega) ha3)))
            (le_trans (by omega : q + 4 ≤ p4) (le_pow_of_pos (by omega) ha4))
        omega
      rw [if_neg hnot_lim] at hck
      have hnot_ab : ¬ (s1 * q * q * q ≤ 2 * m1 * (q - 1) * (q - 1) * (q - 1)) := fun hcap => by
        have hlt3 := abund_lt_2_three (a2 := a2) (a3 := a3) (a4 := a4)
          (by omega : 2 ≤ q) hqp2 (by omega : q ≤ p3) (by omega : q ≤ p4) hs1_pos hcap
        omega
      rw [if_neg hnot_ab, Bool.and_eq_true] at hck
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hck1 : checkA2 m1 s1 p2 12 (p2 ^ 1) (sigmaPE p2 1) = true := by
          simpa [pow_one, sigmaPE, add_comm] using hck.1
        exact checkA2_sound hs1_pos (by omega) hp23 hp34 hp3_p hp4_p ha3 ha4 12 1 hck1 a2 ha2
          hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd
      · exact checkP2List_sound hs1_pos hp1_ge hp12 hp23 hp34 hp3_p hp4_p ha2 ha3 ha4 rest hpw_cons.2 hck.2 hrest
          hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd

private lemma checkA1_sound {B sB p1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsB_pos : 0 < sB) (hp1_ge : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ fuel k, checkA1 B sB p1 fuel (p1 ^ k) (sigmaPE p1 k) = true →
      ∀ a1, k ≤ a1 →
        B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) →
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) →
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
        badMod (sigmaPE p1 a1) = false →
        badMod (sigmaPE p2 a2) = false →
        badMod (sigmaPE p3 a3) = false →
        2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
          sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
        (2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
          2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) →
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
          2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) = 6 → False
  | 0, _, hck => by simp [checkA1] at hck
  | fuel + 1, k, hck => by
    intro a1 hka hlt hs1_lt hs2_lt hs3_lt hbm1 hbm2 hbm3 hab hdef4 hd
    unfold checkA1 at hck
    have hlt_k : B * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) < LIMIT := by
      calc B * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) hka))
                  (le_trans hp12 (le_pow_of_pos (by omega) ha2)))
                (le_trans (by omega : p1 + 4 ≤ p3) (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : p1 + 6 ≤ p4) (le_pow_of_pos (by omega) ha4))
        _ < LIMIT := hlt
    have hnotge : ¬ (B * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≥ LIMIT) := by omega
    dsimp only at hck
    rw [if_neg hnotge] at hck
    set ok : Bool :=
      if badMod (sigmaPE p1 k) = true then true
      else if sB * sigmaPE p1 k ≥ 2 * (B * p1 ^ k) then true
      else
        (decide (B * p1 ^ k * 550 * 552 * 554 ≥ LIMIT) ||
          decide (sB * sigmaPE p1 k * 550 * 550 * 550 ≤ 2 * (B * p1 ^ k) * 549 * 549 * 549)) &&
        checkP2List (B * p1 ^ k) (sB * sigmaPE p1 k) p1 p2List
    have hck_if : (if (!ok) = true then false else checkA1 B sB p1 fuel (p1 ^ k * p1) (sigmaPE p1 k + p1 ^ k * p1)) = true := hck
    have hok_true : ok = true := by
      cases h : ok
      · simp [h] at hck_if
      · rfl
    have hnext : checkA1 B sB p1 fuel (p1 ^ k * p1) (sigmaPE p1 k + p1 ^ k * p1) = true := by
      simpa [hok_true] using hck_if
    by_cases heq : a1 = k
    · subst heq
      dsimp only [ok] at hok_true
      rw [if_neg (by simp [hbm1]), if_neg (by omega)] at hok_true
      have hok := hok_true
      rw [Bool.and_eq_true, Bool.or_eq_true] at hok
      have hp2_lt : p2 < 550 := by
        by_contra hge
        rcases hok.1 with hlim | habc
        · have hlim' : LIMIT ≤ B * p1 ^ a1 * 550 * 552 * 554 := of_decide_eq_true hlim
          have hle : B * p1 ^ a1 * 550 * 552 * 554 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (by omega) (le_pow_of_pos (by omega) ha2)))
                (le_trans (by omega : 552 ≤ p3) (le_pow_of_pos (by omega) ha3)))
              (le_trans (by omega : 554 ≤ p4) (le_pow_of_pos (by omega) ha4))
          omega
        · have hcap : sB * sigmaPE p1 a1 * 550 * 550 * 550 ≤ 2 * (B * p1 ^ a1) * 549 * 549 * 549 := of_decide_eq_true habc
          have hs1_pos : 0 < sB * sigmaPE p1 a1 := Nat.mul_pos hsB_pos (sigmaPE_pos p1 a1)
          have hlt3 := abund_lt_2_three (q := 550) (a2 := a2) (a3 := a3) (a4 := a4)
            (by decide) (by omega : 550 ≤ p2) (by omega : 550 ≤ p3) (by omega : 550 ≤ p4) hs1_pos hcap
          omega
      have hp2_mem : p2 ∈ p2List := mem_primeList_of_sieve p2List_sieve hp2_p (by omega) (by omega) (by omega)
      exact checkP2List_sound (Nat.mul_pos hsB_pos (sigmaPE_pos p1 a1)) hp1_ge hp12 hp23 hp34
        hp3_p hp4_p ha2 ha3 ha4 p2List p2List_pw hok.2 hp2_mem hlt hs2_lt hs3_lt hbm2 hbm3 hab hdef4 hd
    · have hpow : p1 ^ k * p1 = p1 ^ (k + 1) := by ring
      have hsig : sigmaPE p1 k + p1 ^ (k + 1) = sigmaPE p1 (k + 1) := rfl
      rw [hpow, hsig] at hnext
      exact checkA1_sound hsB_pos hp1_ge hp12 hp23 hp34 hp2_p hp3_p hp4_p ha2 ha3 ha4 fuel (k + 1) hnext a1 (by omega)
        hlt hs1_lt hs2_lt hs3_lt hbm1 hbm2 hbm3 hab hdef4 hd

private lemma checkP1List_sound {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsB_pos : 0 < sB) (hp1_ge : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ x ∈ ps, 83 ≤ x) →
      checkP1List B sB ps = true → p1 ∈ ps →
      B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) →
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) →
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
      badMod (sigmaPE p1 a1) = false →
      badMod (sigmaPE p2 a2) = false →
      badMod (sigmaPE p3 a3) = false →
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
        2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) →
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
        2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) = 6 → False
  | [], _, _, _, hmem => by simp at hmem
  | q :: rest, hpw, hge83, hck, hmem => by
    intro hlt hs1_lt hs2_lt hs3_lt hbm1 hbm2 hbm3 hab hdef4 hd
    have hpw_cons := List.pairwise_cons.mp hpw
    have hq83 : 83 ≤ q := hge83 q List.mem_cons_self
    have hqp1 : q ≤ p1 := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 p1 hrest)
    unfold checkP1List at hck
    have hnot_lim : ¬ (B * q * (q + 2) * (q + 4) * (q + 6) ≥ LIMIT) := by
      have hle : B * q * (q + 2) * (q + 4) * (q + 6) ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left B (le_trans hqp1 (le_pow_of_pos (by omega) ha1)))
              (le_trans (by omega : q + 2 ≤ p2) (le_pow_of_pos (by omega) ha2)))
            (le_trans (by omega : q + 4 ≤ p3) (le_pow_of_pos (by omega) ha3)))
          (le_trans (by omega : q + 6 ≤ p4) (le_pow_of_pos (by omega) ha4))
      omega
    rw [if_neg hnot_lim] at hck
    have hnot_ab : ¬ (sB * q * q * q * q ≤ 2 * B * (q - 1) * (q - 1) * (q - 1) * (q - 1)) := fun hcap => by
      have hlt4 := abund_lt_2_four (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
        (by omega : 2 ≤ q) hqp1 (by omega : q ≤ p2) (by omega : q ≤ p3) (by omega : q ≤ p4) hsB_pos hcap
      omega
    rw [if_neg hnot_ab, Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hck1 : checkA1 B sB p1 12 (p1 ^ 1) (sigmaPE p1 1) = true := by
        simpa [pow_one, sigmaPE, add_comm] using hck.1
      exact checkA1_sound hsB_pos hp1_ge hp12 hp23 hp34 hp2_p hp3_p hp4_p ha2 ha3 ha4 12 1 hck1 a1 ha1
        hlt hs1_lt hs2_lt hs3_lt hbm1 hbm2 hbm3 hab hdef4 hd
    · exact checkP1List_sound hsB_pos hp1_ge hp12 hp23 hp34 hp2_p hp3_p hp4_p ha1 ha2 ha3 ha4
        rest hpw_cons.2 (fun x hx => hge83 x (List.mem_cons_of_mem _ hx)) hck.2 hrest
        hlt hs1_lt hs2_lt hs3_lt hbm1 hbm2 hbm3 hab hdef4 hd

private lemma checkE17_sound {m11 s11 e17 : ℕ} :
    ∀ es : List ℕ, es.Pairwise (· < ·) →
      checkE17 m11 s11 es = true → e17 ∈ es →
      m11 * 17 ^ e17 * (83 * 85 * 87 * 89) < LIMIT →
      badMod (sigmaPE 17 e17) = false →
      s11 * sigmaPE 17 e17 < 2 * (m11 * 17 ^ e17) →
      checkP1List (m11 * 17 ^ e17) (s11 * sigmaPE 17 e17) p1List = true
  | [], _, _, hmem => by simp at hmem
  | e :: rest, hpw, hck, hmem => by
    intro hlt hbm hsB_lt
    have hpw_cons := List.pairwise_cons.mp hpw
    have he_le : e ≤ e17 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 e17 hr)
    unfold checkE17 at hck
    have hlt_e : m11 * 17 ^ e * (83 * 85 * 87 * 89) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m11 (Nat.pow_le_pow_right (by decide) he_le))) hlt
    rw [if_neg (by omega), Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hr
    · have h1 := hck.1
      dsimp only at h1
      rw [if_neg (by simp [hbm]), if_neg (by omega)] at h1
      exact h1
    · exact checkE17_sound rest hpw_cons.2 hck.2 hr hlt hbm hsB_lt

private lemma checkE11_sound {m7 s7 e11 : ℕ} :
    ∀ es : List ℕ, es.Pairwise (· < ·) →
      checkE11 m7 s7 es = true → e11 ∈ es →
      m7 * 11 ^ e11 * (17 * 83 * 85 * 87 * 89) < LIMIT →
      badMod (sigmaPE 11 e11) = false →
      checkE17 (m7 * 11 ^ e11) (s7 * sigmaPE 11 e11) [1, 2, 3, 4, 5, 6] = true
  | [], _, _, hmem => by simp at hmem
  | e :: rest, hpw, hck, hmem => by
    intro hlt hbm
    have hpw_cons := List.pairwise_cons.mp hpw
    have he_le : e ≤ e11 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw_cons.1 e11 hr)
    unfold checkE11 at hck
    have hlt_e : m7 * 11 ^ e * (17 * 83 * 85 * 87 * 89) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m7 (Nat.pow_le_pow_right (by decide) he_le))) hlt
    rw [if_neg (by omega), Bool.and_eq_true] at hck
    rcases List.mem_cons.mp hmem with rfl | hr
    · have h1 := hck.1
      rw [if_neg (by simp [hbm])] at h1
      exact h1
    · exact checkE11_sound rest hpw_cons.2 hck.2 hr hlt hbm

/- ### Part 6: Box closure and main theorem -/

private lemma box_false
    (e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ)
    (he7 : 2 ≤ e7) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_ge81 : 81 ≤ p1) (hp1_odd : Odd p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 10 ^ 21)
    (hn_weird : (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Weird)
    (hn_prim : ∀ d ∈ (3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient) :
    False := by
  have hp1_ne81 : p1 ≠ 81 := fun h => by
    subst h
    exact Nat.not_prime_mul (by decide : 9 ≠ 1) (by decide : 9 ≠ 1) hp1_p
  have hp1_ne82 : p1 ≠ 82 := fun h => by
    subst h; rcases hp1_odd with ⟨k, hk⟩; omega
  have hp1_lo : 83 ≤ p1 := by clear * - hp1_ge81 hp1_ne81 hp1_ne82; omega
  set B := 3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17
  set A1 := B * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  set A3 := A2 * p3 ^ a3
  set n := A3 * p4 ^ a4
  have hn_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = n := by
    dsimp only [n, A3, A2, A1, B]; ring
  rw [hn_eq] at hn_lt hn_weird hn_prim
  have hB_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 = B := by dsimp only [B]; ring
  have hB_ge : 4645641 ≤ B := by
    rw [← hB_eq]
    calc 4645641 = 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 2 * 17 ^ 1 := by decide
      _ ≤ 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 := by
        have h7 : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
        have h11 : 11 ^ 1 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11
        have h17 : 17 ^ 1 ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) he17
        gcongr
  have hA1_pos : 0 < A1 := Nat.mul_pos (by clear * - hB_ge; omega) (pow_pos (by clear * - hp1_lo; omega) _)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (pow_pos (by clear * - hp1_lo hp12; omega) _)
  have hA3_pos : 0 < A3 := Nat.mul_pos hA2_pos (pow_pos (by clear * - hp1_lo hp12 hp23; omega) _)
  have hn_pos : 0 < n := Nat.mul_pos hA3_pos (pow_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) _)
  -- Coprimality and exact sigma(n)
  have hcop3_169 : (3 : ℕ).Coprime 169 := by decide
  have hcop3169_7 : (3 * 169).Coprime (7 ^ e7) := (by decide : Nat.Coprime (3 * 169) 7).pow_right e7
  have hcop_11 : (3 * 169 * 7 ^ e7).Coprime (11 ^ e11) :=
    (((by decide : Nat.Coprime (3 * 169) 11).mul_left ((by decide : Nat.Coprime 7 11).pow_left e7))).pow_right e11
  have hcop_17 : (3 * 169 * 7 ^ e7 * 11 ^ e11).Coprime (17 ^ e17) :=
    ((((by decide : Nat.Coprime (3 * 169) 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e7)).mul_left
      ((by decide : Nat.Coprime 11 17).pow_left e11))).pow_right e17
  have hcop_B : ∀ {q : ℕ}, q.Prime → 17 < q → B.Coprime q := fun {q} hqp hq17 => by
    dsimp only [B]
    have hc3 : (3 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)
    have hc169 : (169 : ℕ).Coprime q := by
      have : (13 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)
      simpa only [show (13 : ℕ) ^ 2 = 169 by decide] using this.pow_left 2
    have hc7 : (7 ^ e7).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).pow_left e7
    have hc11 : (11 ^ e11).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).pow_left e11
    have hc17 : (17 ^ e17).Coprime q := (prime_coprime_of_lt (by decide) hqp hq17).pow_left e17
    exact (((hc3.mul_left hc169).mul_left hc7).mul_left hc11).mul_left hc17
  have hcop_p1 : B.Coprime (p1 ^ a1) := (hcop_B hp1_p (by clear * - hp1_lo; omega)).pow_right a1
  have hcop_p2 : A1.Coprime (p2 ^ a2) :=
    ((hcop_B hp2_p (by clear * - hp1_lo hp12; omega)).mul_left
      ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).pow_left a1)).pow_right a2
  have hcop_p3 : A2.Coprime (p3 ^ a3) :=
    (((hcop_B hp3_p (by clear * - hp1_lo hp12 hp23; omega)).mul_left
      ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).pow_left a2)).pow_right a3
  have hcop_p4 : A3.Coprime (p4 ^ a4) :=
    ((((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_left
      ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
      ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3)).pow_right a4
  have hsig3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by decide
  have hsig169 : ∑ d ∈ (169 : ℕ).divisors, d = 183 := by decide
  have hsigB : ∑ d ∈ B.divisors, d = 4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 := by
    dsimp only [B]
    rw [sum_divisors_mul_coprime hcop_17, sum_divisors_mul_coprime hcop_11,
      sum_divisors_mul_coprime hcop3169_7, sum_divisors_mul_coprime hcop3_169,
      hsig3, hsig169, sum_divisors_prime_pow (by decide) e7,
      sum_divisors_prime_pow (by decide) e11, sum_divisors_prime_pow (by decide) e17]
  set sB := 4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17
  have hsB_pos : 0 < sB :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (sigmaPE_pos 7 e7)) (sigmaPE_pos 11 e11)) (sigmaPE_pos 17 e17)
  have hsigA1 : ∑ d ∈ A1.divisors, d = sB * sigmaPE p1 a1 := by
    dsimp only [A1]; rw [sum_divisors_mul_coprime hcop_p1, hsigB, sum_divisors_prime_pow hp1_p a1]
  have hsigA2 : ∑ d ∈ A2.divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]; rw [sum_divisors_mul_coprime hcop_p2, hsigA1, sum_divisors_prime_pow hp2_p a2]
  have hsigA3 : ∑ d ∈ A3.divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    dsimp only [A3]; rw [sum_divisors_mul_coprime hcop_p3, hsigA2, sum_divisors_prime_pow hp3_p a3]
  have hsign : ∑ d ∈ n.divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    dsimp only [n]; rw [sum_divisors_mul_coprime hcop_p4, hsigA3, sum_divisors_prime_pow hp4_p a4]
  -- Proper-divisor deficiencies
  have hB_prop : B ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1]; ring⟩, by
      have hgt1 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have h1 : 83 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
        have h2 : 1 ≤ p2 ^ a2 := Nat.one_le_pow _ _ (by clear * - hp1_lo hp12; omega)
        have h3 : 1 ≤ p3 ^ a3 := Nat.one_le_pow _ _ (by clear * - hp1_lo hp12 hp23; omega)
        have h4 : 1 ≤ p4 ^ a4 := Nat.one_le_pow _ _ (by clear * - hp1_lo hp12 hp23 hp34; omega)
        calc 1 < 83 * 1 * 1 * 1 := by decide
          _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      have hnB : n = B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n, A3, A2, A1]; ring
      rw [hnB]; exact lt_mul_of_one_lt_right (by clear * - hB_ge; omega) hgt1⟩
  have hdef_B : sB < 2 * B := by
    have := deficient_lt (by clear * - hB_ge; omega) (hn_prim B hB_prop)
    rwa [hsigB] at this
  have hA1_prop : A1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2]; ring⟩, by
      have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have h2 : 85 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
        have h3 : 1 ≤ p3 ^ a3 := Nat.one_le_pow _ _ (by clear * - hp1_lo hp12 hp23; omega)
        have h4 : 1 ≤ p4 ^ a4 := Nat.one_le_pow _ _ (by clear * - hp1_lo hp12 hp23 hp34; omega)
        calc 1 < 85 * 1 * 1 := by decide
          _ ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
      have hn1 : n = A1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n, A3, A2]; ring
      rw [hn1]; exact lt_mul_of_one_lt_right hA1_pos hgt1⟩
  have hdef_A1 : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) := by
    have := deficient_lt hA1_pos (hn_prim A1 hA1_prop)
    rwa [hsigA1] at this
  have hA2_prop : A2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3]; ring⟩, by
      have hgt1 : 1 < p3 ^ a3 * p4 ^ a4 := by
        have h3 : 87 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
        have h4 : 1 ≤ p4 ^ a4 := Nat.one_le_pow _ _ (by clear * - hp1_lo hp12 hp23 hp34; omega)
        calc 1 < 87 * 1 := by decide
          _ ≤ p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul h3 h4
      have hn2 : n = A2 * (p3 ^ a3 * p4 ^ a4) := by dsimp only [n, A3]; ring
      rw [hn2]; exact lt_mul_of_one_lt_right hA2_pos hgt1⟩
  have hdef_A2 : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) := by
    have := deficient_lt hA2_pos (hn_prim A2 hA2_prop)
    rwa [hsigA2] at this
  have hA3_prop : A3 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p4 ^ a4, rfl⟩, lt_mul_of_one_lt_right hA3_pos
      (lt_of_lt_of_le (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4))⟩
  have hdef_A3 : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have := deficient_lt hA3_pos (hn_prim A3 hA3_prop)
    rwa [hsigA3] at this
  -- Abundancy and Delta = sigma(n) - 2*n
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := abundant_gt hn_weird.1
  have hab_raw : 2 * (3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rwa [hsign] at hab_n
  have hp1_lt254 : p1 < 254 := bound_p1_lt_254 e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4
    (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) hab_raw
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_pos : 0 < Delta := by clear * - hab_n; omega
  have hDelta_lt10 : 10 * Delta < n := by
    have h21 := bound_sigma_lt_21_10 e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4
      hp1_lo (by clear * - hp1_lo hp12; omega) (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hp1_lo hp12 hp23 hp34; omega)
    have h21' : 10 * ∑ d ∈ n.divisors, d < 21 * n := by rwa [← hsign] at h21
    clear * - h21' hab_n; omega
  -- Size inequalities 60 * p_i < A_{i-1} for cover_full_ge_27
  have hp1_small : 60 * p1 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 := by
    rw [hB_eq]; clear * - hp1_lt254 hB_ge; omega
  have hA1_ge : 385588203 ≤ A1 := by
    calc 385588203 = 4645641 * 83 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge (le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1))
  have hp2_small : 60 * p2 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 := by
    have hA1_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 = A1 := by rw [hB_eq]
    rw [hA1_eq]
    by_contra hge
    have hp2_big : 6426470 ≤ p2 := by clear * - hge hA1_ge; omega
    have h1 : 385588203 * 6426470 * 6426470 * 6426470 ≤ n := by
      have hp2a : 6426470 ≤ p2 ^ a2 := le_trans hp2_big (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
      have hp3a : 6426470 ≤ p3 ^ a3 := le_trans (by clear * - hp2_big hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
      have hp4a : 6426470 ≤ p4 ^ a4 := le_trans (by clear * - hp2_big hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
      dsimp only [n, A3, A2]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA1_ge hp2a) hp3a) hp4a
    have h2 : 10 ^ 21 ≤ 385588203 * 6426470 * 6426470 * 6426470 := by decide
    clear * - h1 h2 hn_lt; omega
  have hA2_ge : 32774997255 ≤ A2 := by
    calc 32774997255 = 385588203 * 85 := by decide
      _ ≤ A1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge (le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2))
  have hp3_small : 60 * p3 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 := by
    have hA2_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 = A2 := by
      dsimp only [A2, A1]; rw [hB_eq]
    rw [hA2_eq]
    by_contra hge
    have hp3_big : 546249954 ≤ p3 := by clear * - hge hA2_ge; omega
    have h1 : 32774997255 * 546249954 * 546249954 ≤ n := by
      have hp3a : 546249954 ≤ p3 ^ a3 := le_trans hp3_big (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
      have hp4a : 546249954 ≤ p4 ^ a4 := le_trans (by clear * - hp3_big hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
      dsimp only [n, A3]
      exact Nat.mul_le_mul (Nat.mul_le_mul hA2_ge hp3a) hp4a
    have h2 : 10 ^ 21 ≤ 32774997255 * 546249954 * 546249954 := by decide
    clear * - h1 h2 hn_lt; omega
  have hA3_ge : 2851424761185 ≤ A3 := by
    calc 2851424761185 = 32774997255 * 87 := by decide
      _ ≤ A2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge (le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3))
  have hp4_small : 60 * p4 < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have hA3_eq : 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = A3 := by
      dsimp only [A3, A2, A1]; rw [hB_eq]
    rw [hA3_eq]
    by_contra hge
    have hp4_big : 47523746019 ≤ p4 := by clear * - hge hA3_ge; omega
    have h1 : 2851424761185 * 47523746019 ≤ n :=
      Nat.mul_le_mul hA3_ge (le_trans hp4_big (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4))
    have h2 : 10 ^ 21 ≤ 2851424761185 * 47523746019 := by decide
    clear * - h1 h2 hn_lt; omega
  -- Rule out Delta >= 27 via symbolic interval lifting
  have hDelta_lt27 : Delta < 27 := by
    by_contra hge
    have hDelta_lt10' : 10 * Delta < 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      rwa [hn_eq]
    obtain ⟨T, hT_sub, hT_sum⟩ :=
      cover_full_ge_27 he7 he11 he17 hp1_p hp2_p hp3_p hp4_p hp1_lo
        (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega)
        ha1 ha2 ha3 ha4 hp1_small hp2_small hp3_small hp4_small (by clear * - hge; omega) hDelta_lt10'
    rw [hn_eq] at hT_sub
    exact hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n T hT_sub hT_sum)
  -- Rule out Delta = 18 via two-divisor witness {1, 17}
  have hDelta_ne18 : Delta ≠ 18 := fun h18 => by
    have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨one_dvd n, lt_trans (by decide : 1 < 4645641) (lt_of_le_of_lt hB_ge (Nat.mem_properDivisors.mp hB_prop).2)⟩
    have h17_dvd_n : 17 ∣ n := by
      have h17_e : 17 ∣ 17 ^ e17 := dvd_pow_self 17 (by clear * - he17; omega)
      exact dvd_trans h17_e ⟨3 * 169 * 7 ^ e7 * 11 ^ e11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1, B]; ring⟩
    have hn_gt17 : 17 < n :=
      lt_trans (by decide : 17 < 4645641) (lt_of_le_of_lt hB_ge (Nat.mem_properDivisors.mp hB_prop).2)
    have h17_mem : 17 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h17_dvd_n, hn_gt17⟩
    refine hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n {1, 17} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1_mem
      · exact h17_mem
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 17)]; exact h18.symm
  -- Delta % 12 = 6 forces Delta = 6
  have hn_odd : Odd n := by
    have hodd_p : ∀ {p : ℕ}, p.Prime → 2 < p → Odd p := fun {p} hp h2 =>
      hp.odd_of_ne_two (by clear * - h2; omega)
    dsimp only [n, A3, A2, A1, B]
    exact (((((((Odd.mul (by decide : Odd 3) (by decide : Odd 169)).mul
      ((by decide : Odd 7).pow)).mul ((by decide : Odd 11).pow)).mul
      ((by decide : Odd 17).pow)).mul ((hodd_p hp1_p (by clear * - hp1_lo; omega)).pow)).mul
      ((hodd_p hp2_p (by clear * - hp1_lo hp12; omega)).pow)).mul
      ((hodd_p hp3_p (by clear * - hp1_lo hp12 hp23; omega)).pow)).mul
      ((hodd_p hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).pow)
  have h4_dvd_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [sB]; ring⟩
  have h3_dvd_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨4 * 61 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [sB]; ring⟩
  have h3_dvd_n : 3 ∣ n :=
    ⟨169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1, B]; ring⟩
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by clear * - hab_n; omega
  have hDelta_mod4 : Delta % 4 = 2 := by
    rcases hn_odd with ⟨k, hk⟩
    rcases h4_dvd_sig with ⟨q, hq⟩
    clear * - hsig_eq hk hq; omega
  have hDelta_mod3 : Delta % 3 = 0 := by
    rcases h3_dvd_n with ⟨kn, hkn⟩
    rcases h3_dvd_sig with ⟨ks, hks⟩
    clear * - hsig_eq hkn hks; omega
  have hDelta_eq6 : Delta = 6 := by
    clear * - hDelta_lt27 hDelta_ne18 hDelta_mod4 hDelta_mod3; omega
  -- 7, 11, 13, 17 | n and none divides 6 => badMod(sigma(n)) = false
  have h7_dvd_n : 7 ∣ n := dvd_trans (dvd_pow_self 7 (by clear * - he7; omega) : 7 ∣ 7 ^ e7)
    ⟨3 * 169 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1, B]; ring⟩
  have h11_dvd_n : 11 ∣ n := dvd_trans (dvd_pow_self 11 (by clear * - he11; omega) : 11 ∣ 11 ^ e11)
    ⟨3 * 169 * 7 ^ e7 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1, B]; ring⟩
  have h13_dvd_n : 13 ∣ n :=
    ⟨3 * 13 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1, B]; ring⟩
  have h17_dvd_n : 17 ∣ n := dvd_trans (dvd_pow_self 17 (by clear * - he17; omega) : 17 ∣ 17 ^ e17)
    ⟨3 * 169 * 7 ^ e7 * 11 ^ e11 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, A3, A2, A1, B]; ring⟩
  have hndvd_sig : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 6 → ¬ q ∣ ∑ d ∈ n.divisors, d := fun {q} hqn hq6 hqs => by
    have hqD : q ∣ Delta := by
      have : Delta = (∑ d ∈ n.divisors, d) - 2 * n := rfl
      rw [this]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
    rw [hDelta_eq6] at hqD; exact hq6 hqD
  have hbm_sig : badMod (∑ d ∈ n.divisors, d) = false :=
    badMod_false_of_ndvd
      (hndvd_sig h7_dvd_n (by decide))
      (hndvd_sig h11_dvd_n (by decide))
      (hndvd_sig h13_dvd_n (by decide))
      (hndvd_sig h17_dvd_n (by decide))
  rw [hsign] at hbm_sig
  have hbm_e7 : badMod (sigmaPE 7 e7) = false :=
    badMod_false_of_dvd ⟨4 * 183 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by dsimp only [sB]; ring⟩ hbm_sig
  have hbm_e11 : badMod (sigmaPE 11 e11) = false :=
    badMod_false_of_dvd ⟨4 * 183 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by dsimp only [sB]; ring⟩ hbm_sig
  have hbm_e17 : badMod (sigmaPE 17 e17) = false :=
    badMod_false_of_dvd ⟨4 * 183 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by dsimp only [sB]; ring⟩ hbm_sig
  have hbm_p1 : badMod (sigmaPE p1 a1) = false :=
    badMod_false_of_dvd ⟨sB * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩ hbm_sig
  have hbm_p2 : badMod (sigmaPE p2 a2) = false :=
    badMod_false_of_dvd ⟨sB * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩ hbm_sig
  have hbm_p3 : badMod (sigmaPE p3 a3) = false :=
    badMod_false_of_dvd ⟨sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by ring⟩ hbm_sig
  -- Deficiency of A3 * p4 when 2 <= a4
  have hdef_p4 : 2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4) := fun ha4_ge2 => by
    have hcop_A3p4 : A3.Coprime p4 :=
      ((((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_left
        ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
        ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
        ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3))
    have hsig_p4_1 : ∑ d ∈ p4.divisors, d = p4 + 1 := by
      have := sum_divisors_prime_pow hp4_p 1; simp [sigmaPE] at this; linarith
    have hsig_A3p4 : ∑ d ∈ (A3 * p4).divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) := by
      rw [sum_divisors_mul_coprime hcop_A3p4, hsigA3, hsig_p4_1]
    have hp4_split : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
      conv_lhs => rw [show a4 = (a4 - 1) + 1 by omega, pow_succ]
      ring
    have hA3p4_prop : A3 * p4 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨p4 ^ (a4 - 1), by dsimp only [n]; rw [hp4_split]; ring⟩, by
        dsimp only [n]
        apply Nat.mul_lt_mul_of_pos_left _ hA3_pos
        calc p4 = p4 ^ 1 := (pow_one p4).symm
          _ < p4 ^ a4 := Nat.pow_lt_pow_right (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - ha4_ge2; omega)⟩
    have := deficient_lt (Nat.mul_pos hA3_pos (by clear * - hp1_lo hp12 hp23 hp34; omega)) (hn_prim (A3 * p4) hA3p4_prop)
    rwa [hsig_A3p4] at this
  -- Exponent upper bounds from n < 10 ^ 21
  have htail_ge : 83 * 85 * 87 * 89 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have h1 : 83 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
    have h2 : 85 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
    have h3 : 87 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 89 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hB_tail_lt : B * (83 * 85 * 87 * 89) < LIMIT := by
    have hle : B * (83 * 85 * 87 * 89) ≤ n := by
      have : n = B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n, A3, A2, A1]; ring
      rw [this]; exact Nat.mul_le_mul_left B htail_ge
    exact lt_of_le_of_lt hle hn_lt
  have he7_le9 : e7 ≤ 9 := by
    by_contra hgt
    have h1 : 3 * 169 * 7 ^ 10 * 11 * 17 * (83 * 85 * 87 * 89) ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      have h7 : 7 ^ 10 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
      have h11 : 11 ≤ 11 ^ e11 := le_pow_of_pos (by decide) he11
      have h17 : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
      gcongr
    have h2 : LIMIT ≤ 3 * 169 * 7 ^ 10 * 11 * 17 * (83 * 85 * 87 * 89) := by decide
    clear * - h1 h2 hB_tail_lt; omega
  have he11_le7 : e11 ≤ 7 := by
    by_contra hgt
    have h1 : 3 * 169 * 7 ^ 2 * 11 ^ 8 * 17 * (83 * 85 * 87 * 89) ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      have h7 : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
      have h11 : 11 ^ 8 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
      have h17 : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
      gcongr
    have h2 : LIMIT ≤ 3 * 169 * 7 ^ 2 * 11 ^ 8 * 17 * (83 * 85 * 87 * 89) := by decide
    clear * - h1 h2 hB_tail_lt; omega
  have he17_le6 : e17 ≤ 6 := by
    by_contra hgt
    have h1 : 3 * 169 * 7 ^ 2 * 11 * 17 ^ 7 * (83 * 85 * 87 * 89) ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      have h7 : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
      have h11 : 11 ≤ 11 ^ e11 := le_pow_of_pos (by decide) he11
      have h17 : 17 ^ 7 ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
      gcongr
    have h2 : LIMIT ≤ 3 * 169 * 7 ^ 2 * 11 * 17 ^ 7 * (83 * 85 * 87 * 89) := by decide
    clear * - h1 h2 hB_tail_lt; omega
  -- Invoke the kernel certificate
  have hck7 : checkE11 (3 * 169 * 7 ^ e7) (4 * 183 * sigmaPE 7 e7) [1, 2, 3, 4, 5, 6, 7] = true := by
    have h := checkE7_all he7 he7_le9
    unfold checkE7 at h
    dsimp only at h
    rwa [if_neg (by simp [hbm_e7])] at h
  have he11_mem : e11 ∈ [1, 2, 3, 4, 5, 6, 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he11 he11_le7; omega
  have he17_mem : e17 ∈ [1, 2, 3, 4, 5, 6] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he17 he17_le6; omega
  have hlt11 : 3 * 169 * 7 ^ e7 * 11 ^ e11 * (17 * 83 * 85 * 87 * 89) < LIMIT := by
    have hle : 3 * 169 * 7 ^ e7 * 11 ^ e11 * (17 * 83 * 85 * 87 * 89) ≤ B * (83 * 85 * 87 * 89) := by
      dsimp only [B]
      have h17 := le_pow_of_pos (by decide : 1 ≤ 17) he17
      calc 3 * 169 * 7 ^ e7 * 11 ^ e11 * (17 * 83 * 85 * 87 * 89)
          = 3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 * (83 * 85 * 87 * 89) := by ring
        _ ≤ 3 * 169 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * (83 * 85 * 87 * 89) := by gcongr
    exact lt_of_le_of_lt hle hB_tail_lt
  have hck17 := checkE11_sound [1, 2, 3, 4, 5, 6, 7] (by decide) hck7 he11_mem hlt11 hbm_e11
  have hckP1 := checkE17_sound [1, 2, 3, 4, 5, 6] (by decide) hck17 he17_mem hB_tail_lt hbm_e17 hdef_B
  have hp1_mem : p1 ∈ p1List := mem_primeList_of_sieve p1List_sieve hp1_p
    (by clear * - hp1_lo; omega) hp1_lo (by clear * - hp1_lt254; omega)
  have hp1List_ge83 : ∀ x ∈ p1List, 83 ≤ x := by decide
  have hd_B : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) = 6 := by
    rw [← hsign]; exact hDelta_eq6
  exact checkP1List_sound hsB_pos hp1_lo hp12 hp23 hp34 hp2_p hp3_p hp4_p ha1 ha2 ha3 ha4
    p1List p1List_pw hp1List_ge83 hckP1 hp1_mem hn_lt hdef_A1 hdef_A2 hdef_A3 hbm_p1 hbm_p2 hbm_p3
    (by rwa [hsign] at hab_n) hdef_p4 hd_B

end Erdos470Cutoff81H4Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird hn_prim
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q7, e7⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q11, e11⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q13, e13⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨⟨q17, e17⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs5 with _ | ⟨_, _⟩
  · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq7, he7, _⟩, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq11, he11, _⟩, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq13, _, he13_eq⟩, hxs4⟩
    rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hq17, he17, _⟩, _⟩
    dsimp only at hq3 he3_eq hq7 he7 hq11 he11 hq13 he13_eq hq17 he17
    have he3 : e3 = 1 := (he3_eq rfl).symm
    have he13 : e13 = 2 := (he13_eq rfl).symm
    subst hq3; subst he3; subst hq7; subst hq11; subst hq13; subst he13; subst hq17
    rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
    rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
    rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
    rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
    rcases ys4 with _ | ⟨_, _⟩
    · dsimp only [List.foldr] at hys_fold
      rcases hys_fold with ⟨hp1_ge81, _, hp1_p, hp1_odd, ha1,
        hp12, _, hp2_p, _, ha2,
        hp23, _, hp3_p, _, ha3,
        hp34, _, hp4_p, _, ha4, _⟩
      have hprod :
          n = 3 * 7 ^ e7 * 11 ^ e11 * 13 ^ 2 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, pow_one]
        ring
      rw [hprod] at hn_lt hn_weird hn_prim
      exact Erdos470Cutoff81H4Proof.box_false e7 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4
        he7 he11 he17 hp1_p hp2_p hp3_p hp4_p hp1_ge81 hp1_odd hp12 hp23 hp34 ha1 ha2 ha3 ha4
        hn_lt hn_weird hn_prim
    · simp at hys_len
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
