import OMAReductions.R_oeis_a151800_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a151800_R1_H1_R1.H1`.

The only strict prime gap records in `[5, 305]` are `p ∈ {5, 7, 23, 89, 113}`,
with next primes `7, 11, 29, 97, 127` and gaps `2, 4, 6, 8, 14`.
Non-record primes are ruled out by explicit prime chains bounding each gap by
the preceding record gap. Each record prime `p` satisfies `a p < p ^ (p ^ (1/p))`
via an explicit rational exponent `m / k` with `(a p) ^ k < p ^ m` and
`(m / k) ^ p ≤ p`, verified using small-chunk integer inequalities.
-/

open OMA.S_oeis_a151800

private lemma a_le_of_prime {n q : ℕ} (h : n < q) (hq : q.Prime) : a n ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨h, hq⟩

private lemma a_eq_of_next {n q : ℕ} (h : n < q) (hq : q.Prime)
    (hmin : ∀ m : ℕ, n < m → m < q → ¬ m.Prime) : a n = q := by
  have hspec := Nat.find_spec (Nat.exists_infinite_primes (n + 1))
  have hle : a n ≤ q := a_le_of_prime h hq
  by_contra hne
  exact hmin (a n) (Nat.lt_of_succ_le hspec.1) (lt_of_le_of_ne hle hne) hspec.2

private lemma bound_of_rat {p ap m k : ℕ} (hp : 1 < p) (hk : 0 < k)
    (hap_eq : a p = ap)
    (h1 : ap ^ k < p ^ m)
    (h2 : m ^ p ≤ p * k ^ p) :
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / (p : ℝ))) - (p : ℝ) := by
  have hspec := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hp_le : p ≤ a p := Nat.le_of_succ_le hspec.1
  rw [Nat.cast_sub hp_le, hap_eq]
  suffices h : (ap : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / (p : ℝ))) by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmk_nonneg : (0 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by positivity
  have h2r : ((m : ℝ) / (k : ℝ)) ^ p ≤ (p : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ p)]
    exact_mod_cast h2
  have hmk_le : (m : ℝ) / (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity) h2r (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ))
    rwa [← Real.rpow_natCast ((m : ℝ) / (k : ℝ)) p, ← Real.rpow_mul hmk_nonneg,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  have h1r : (ap : ℝ) ^ k < (p : ℝ) ^ m := by exact_mod_cast h1
  have hap_lt : (ap : ℝ) < (p : ℝ) ^ ((m : ℝ) / (k : ℝ)) := by
    have hpow := Real.rpow_lt_rpow (by positivity) h1r (by positivity : (0 : ℝ) < (1 : ℝ) / (k : ℝ))
    rw [← Real.rpow_natCast (ap : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg ap),
      mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hpow
    rw [← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul hp_pos.le, mul_one_div] at hpow
    exact hpow
  exact hap_lt.trans_le (Real.rpow_le_rpow_of_exponent_le hp_one hmk_le)

private lemma pow_lt_pow_succ_of_four {ap p t : ℕ} (hp : 0 < p) (ht : 0 < t)
    (h4 : ap ^ 4 < 2 * p ^ 4) (h2t : 2 ^ t < p) :
    ap ^ (4 * t) < p ^ (4 * t + 1) := by
  have hstep : (ap ^ 4) ^ t < (2 * p ^ 4) ^ t := Nat.pow_lt_pow_left h4 ht.ne'
  calc ap ^ (4 * t)
      = (ap ^ 4) ^ t := by rw [pow_mul]
    _ < (2 * p ^ 4) ^ t := hstep
    _ = 2 ^ t * p ^ (4 * t) := by rw [mul_pow, ← pow_mul]
    _ < p * p ^ (4 * t) := Nat.mul_lt_mul_of_pos_right h2t (Nat.pow_pos hp)
    _ = p ^ (4 * t + 1) := by rw [pow_succ]; ring

private lemma pow_le_of_chunk {m k a b c q r p : ℕ}
    (hb : 0 < b) (hp : p = c * q + r)
    (hchunk : b * m ^ c ≤ a * k ^ c)
    (hrem : a ^ q * m ^ r ≤ p * b ^ q * k ^ r) :
    m ^ p ≤ p * k ^ p := by
  have h1 : (b * m ^ c) ^ q ≤ (a * k ^ c) ^ q := Nat.pow_le_pow_left hchunk q
  have h2 : b ^ q * m ^ (c * q) ≤ a ^ q * k ^ (c * q) := by
    simpa [mul_pow, ← pow_mul] using h1
  have h3 : b ^ q * m ^ (c * q + r) ≤ (a ^ q * m ^ r) * k ^ (c * q) := by
    calc b ^ q * m ^ (c * q + r)
        = (b ^ q * m ^ (c * q)) * m ^ r := by rw [pow_add]; ring
      _ ≤ (a ^ q * k ^ (c * q)) * m ^ r := Nat.mul_le_mul_right (m ^ r) h2
      _ = (a ^ q * m ^ r) * k ^ (c * q) := by ring
  have h4 : b ^ q * m ^ (c * q + r) ≤ b ^ q * (p * k ^ (c * q + r)) := by
    calc b ^ q * m ^ (c * q + r)
        ≤ (a ^ q * m ^ r) * k ^ (c * q) := h3
      _ ≤ (p * b ^ q * k ^ r) * k ^ (c * q) := Nat.mul_le_mul_right _ hrem
      _ = b ^ q * (p * k ^ (c * q + r)) := by rw [pow_add]; ring
  have h5 := Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos hb)
  rwa [← hp] at h5

private def GapChain (g b : ℕ) : List ℕ → Prop
  | [] => False
  | [x] => x = b ∧ x.Prime
  | x :: y :: rest => x.Prime ∧ x < y ∧ y ≤ x + g ∧ GapChain g b (y :: rest)

private lemma gapChain_cons {g b x y : ℕ} {rest : List ℕ}
    (hx : x.Prime) (hlt : x < y) (hle : y ≤ x + g) (h : GapChain g b (y :: rest)) :
    GapChain g b (x :: y :: rest) := ⟨hx, hlt, hle, h⟩

private lemma exists_prime_gap {g b p : ℕ} :
    ∀ (l : List ℕ) (a : ℕ),
      GapChain g b (a :: l) →
      a ≤ p → p < b →
      ∃ r : ℕ, r.Prime ∧ p < r ∧ r ≤ p + g
  | [], a, h, hap, hpb => by
      obtain ⟨rfl, _⟩ := h
      omega
  | y :: rest, a, h, hap, hpb => by
      obtain ⟨_, _, hya, hrest⟩ := h
      by_cases hpy : p < y
      · have hy_prime : y.Prime := by
          cases rest with
          | nil => exact hrest.2
          | cons _ _ => exact hrest.1
        exact ⟨y, hy_prime, hpy, by omega⟩
      · exact exists_prime_gap rest y hrest (by omega) hpb

private lemma not_record_of_gap {p q aq g : ℕ}
    (hq5 : 5 ≤ q) (hqp : q < p) (hqp_prime : q.Prime)
    (haq : a q = aq) (hg : aq - q = g)
    (hex : ∃ r : ℕ, r.Prime ∧ p < r ∧ r ≤ p + g)
    (hrec : ∀ q' : ℕ, 5 ≤ q' → q' < p → q'.Prime → a q' - q' < a p - p) : False := by
  obtain ⟨r, hr_prime, hpr, hrg⟩ := hex
  have hle : a p ≤ r := a_le_of_prime hpr hr_prime
  have hlt := hrec q hq5 hqp hqp_prime
  rw [haq, hg] at hlt
  omega

private lemma gap_chain_7_23 :
    GapChain 4 23 [7, 11, 13, 17, 19, 23] := by
  repeat (first
    | (apply gapChain_cons; norm_num; norm_num; norm_num)
    | exact ⟨rfl, by norm_num⟩)

private lemma gap_chain_23_89 :
    GapChain 6 89 [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] := by
  repeat (first
    | (apply gapChain_cons; norm_num; norm_num; norm_num)
    | exact ⟨rfl, by norm_num⟩)

private lemma gap_chain_89_113 :
    GapChain 8 113 [89, 97, 101, 103, 107, 109, 113] := by
  repeat (first
    | (apply gapChain_cons; norm_num; norm_num; norm_num)
    | exact ⟨rfl, by norm_num⟩)

private lemma gap_chain_113_307 :
    GapChain 14 307
      [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
       191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
       263, 269, 271, 277, 281, 283, 293, 307] := by
  repeat (first
    | (apply gapChain_cons; norm_num; norm_num; norm_num)
    | exact ⟨rfl, by norm_num⟩)

private lemma a_5 : a 5 = 7 :=
  a_eq_of_next (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m; norm_num)

private lemma a_7 : a 7 = 11 :=
  a_eq_of_next (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

private lemma a_23 : a 23 = 29 :=
  a_eq_of_next (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

private lemma a_89 : a 89 = 97 :=
  a_eq_of_next (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

private lemma a_113 : a 113 = 127 :=
  a_eq_of_next (by norm_num) (by norm_num) (by intro m h1 h2; interval_cases m <;> norm_num)

theorem OMA.solution : OMA.R_oeis_a151800_R1_H1_R1.H1 := by
  intro p hp5 hp305 hp_prime hrec
  by_cases h5 : p = 5
  · subst h5
    exact bound_of_rat (m := 4) (k := 3) (by norm_num) (by norm_num) a_5 (by norm_num) (by norm_num)
  by_cases h6 : p = 6
  · subst h6
    norm_num at hp_prime
  by_cases h7 : p = 7
  · subst h7
    exact bound_of_rat (m := 5) (k := 4) (by norm_num) (by norm_num) a_7 (by norm_num) (by norm_num)
  by_cases hlt23 : p < 23
  · exfalso
    exact not_record_of_gap (q := 7) (aq := 11) (g := 4)
      (by norm_num) (by omega) (by norm_num) a_7 (by norm_num)
      (exists_prime_gap _ 7 gap_chain_7_23 (by omega) hlt23) hrec
  by_cases h23 : p = 23
  · subst h23
    refine bound_of_rat (m := 8) (k := 7) (by norm_num) (by norm_num) a_23 (by norm_num) ?_
    exact pow_le_of_chunk (a := 3) (b := 2) (c := 3) (q := 7) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hlt89 : p < 89
  · exfalso
    exact not_record_of_gap (q := 23) (aq := 29) (g := 6)
      (by norm_num) (by omega) (by norm_num) a_23 (by norm_num)
      (exists_prime_gap _ 23 gap_chain_23_89 (by omega) hlt89) hrec
  by_cases h89 : p = 89
  · subst h89
    refine bound_of_rat (m := 21) (k := 20) (by norm_num) (by norm_num) a_89 ?_ ?_
    · exact pow_lt_pow_succ_of_four (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pow_le_of_chunk (a := 9) (b := 7) (c := 5) (q := 17) (r := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hlt113 : p < 113
  · exfalso
    exact not_record_of_gap (q := 89) (aq := 97) (g := 8)
      (by norm_num) (by omega) (by norm_num) a_89 (by norm_num)
      (exists_prime_gap _ 89 gap_chain_89_113 (by omega) hlt113) hrec
  by_cases h113 : p = 113
  · subst h113
    refine bound_of_rat (m := 25) (k := 24) (by norm_num) (by norm_num) a_113 ?_ ?_
    · exact pow_lt_pow_succ_of_four (t := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact pow_le_of_chunk (a := 4) (b := 3) (c := 7) (q := 16) (r := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exfalso
    exact not_record_of_gap (q := 113) (aq := 127) (g := 14)
      (by norm_num) (by omega) (by norm_num) a_113 (by norm_num)
      (exists_prime_gap _ 113 gap_chain_113_307 (by omega) (by omega)) hrec
