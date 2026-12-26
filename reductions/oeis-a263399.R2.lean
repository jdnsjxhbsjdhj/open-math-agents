import OMAStatements.S_oeis_a263399

-- Reduction oeis-a263399.R2 of Sun’s uniqueness conjecture on prime-square ratios.
-- Credit: @Ethant35
-- Source: OEIS A263399, conjecture in the comments.
-- Source: i-qedaudit, Left to Solve note 1393319, on the determinant and divisor method.
-- Source: Oliveira e Silva, Herzog and Pardi, Math. Comp. 83 (2014), Table 8.
/-
A collision forces 110q < H⁶, where q is the later prime and H its gap.
For odd starting primes, use half-gaps a,b and d = bp−aq. Retaining the
denominator correction in the determinant estimate gives b|d| < 2(b²−a²),
which sharpens the previous 64q < H⁶ test. We handle p=2 separately.

H1 is a finite test of one integer divisibility per prime pair, without a
search over shifts. H2 records three finite prime-gap envelopes. H3 is a
sufficient, conjectural prime-gap estimate beyond the computed range.
-/

namespace OMA.R_oeis_a263399_R2

open OMA.S_oeis_a263399

def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n →
    let p := pr m
    let P := pr (m + 1)
    let q := pr n
    let Q := pr (n + 1)
    let D := (Q ^ 2 - q ^ 2) - (P ^ 2 - p ^ 2)
    let U := (P * q) ^ 2 - (Q * p) ^ 2
    Q - q ≤ 1132 → 110 * q < (Q - q) ^ 6 →
    0 < D → D ∣ U → -2 * p * D < U → U ≤ 2 * p * D →
    U = -9 * D ∧ m = 5 ∧ n = 11

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → pr n ≤ 4000000000000000000 →
    let H := pr (n + 1) - pr n
    (pr n ≤ 40000000000000000 → H ≤ 1132) ∧
    (pr n ≤ 100000000000000000 → H ≤ 1220) ∧ H ≤ 1476

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → 4000000000000000000 < pr n →
    (pr (n + 1) - pr n) ^ 6 ≤ 110 * pr n

/-- Optimize the homogeneous gap expression by majorizing 1−x² with
the tangent 5/4−x. The cubic on the right has an explicit maximum. -/
lemma optimize {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    110 * (2 * a * b * (b ^ 2 - a ^ 2) ^ 2) ≤ (2 * b) ^ 6 := by
  have hb : 0 < b := ha.trans hab
  have hC : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have htan : 4 * (b ^ 2 - a ^ 2) ≤ b * (5 * b - 4 * a) := by
    nlinarith [sq_nonneg (b - 2*a)]
  have hsq := pow_le_pow_left₀ (by positivity) htan 2
  have hc : 108 * a * (5*b - 4*a)^2 ≤ 500 * b^3 := by
    have h := mul_nonneg (sq_nonneg (5*b - 12*a)) (show 0 ≤ 20*b - 12*a by omega)
    linarith only [h]
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ a*b by positivity)
  have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ b^3 by positivity)
  linarith only [h1, h2, show 0 ≤ b^6 by positivity]

/-- For the two half-gaps the determinant is small relative to their
difference of squares. This retains the factor 1−(a/b)². -/
lemma determinant {p q a b k : ℤ} (hp : 2 ≤ p) (hpq : p < q)
    (ha : 0 < a) (hab : a < b) (hl : -2 * p < k) (hu : k ≤ 2 * p)
    (hd : b*p - a*q ≠ 0)
    (he : (b * (q+b) - a * (p+a)) * k + (b*p - a*q) * (p*q + a*q + b*p) = 0) :
    |b*p - a*q| * b < 2 * (b ^ 2 - a ^ 2) := by
  let d := b*p - a*q
  let C := b^2 - a^2
  let W := p*q + a*q + b*p
  have hd0 : 0 < |d| := abs_pos.mpr hd
  have hp0 : 0 < p := by omega
  have hq : 0 < q := by omega
  have hb : 2 ≤ b := by omega
  have hC : 0 < C := by dsimp [C]; nlinarith
  have hW : b*p*(q+b) < b*W-a*k := by
    have hbk : k < b*q := by nlinarith
    dsimp [W]
    linarith only [mul_pos ha (sub_pos.mpr hbk)]
  have hW0 : 0 < b*W-a*k := lt_trans (by positivity) hW
  have het : d * (b*W-a*k) = -k * C * (q+b) := by
    dsimp [d, C, W]
    linear_combination b * he
  have hnorm := congrArg abs het
  rw [abs_mul, abs_of_pos hW0, abs_mul, abs_mul, abs_neg, abs_of_pos hC,
    abs_of_pos (by positivity : 0 < q+b)] at hnorm
  have hk : |k| ≤ 2*p := abs_le.mpr ⟨by omega, hu⟩
  have hlt := mul_lt_mul_of_pos_left hW hd0
  rw [hnorm] at hlt
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hC.le)
    (by positivity : 0 ≤ q + b)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ p * (q + b))
  change |d| * b * (p * (q + b)) < 2 * C * (p * (q + b))
  linarith only [hlt, hle]

/-- The divisor bound together with the sharper determinant estimate. -/
lemma divisor_bound {p q a b k : ℤ} (hp : 2 ≤ p) (hpq : p < q)
    (ha : 0 < a) (hab : a < b) (hl : -2 * p < k) (hu : k ≤ 2 * p)
    (hd : b*p - a*q ≠ 0)
    (he : (b * (q+b) - a * (p+a)) * k + (b*p - a*q) * (p*q + a*q + b*p) = 0) :
    110 * q < (2 * b) ^ 6 := by
  let s := b * (q+b) - a * (p+a)
  let d := b*p - a*q
  let C := b^2 - a^2
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hb : 2 ≤ b := by omega
  have hs : 0 < s := by
    dsimp [s]
    apply sub_pos.mpr
    exact mul_lt_mul_of_pos_of_nonneg' hab (by omega) (by positivity) (by positivity)
  have hC : 0 < C := by dsimp [C]; nlinarith
  have hx : 0 < |d| := abs_pos.mpr hd
  have hdet : |d| * b < 2*C := determinant hp hpq ha hab hl hu hd he
  have hcd : 0 < C ^ 2 - d ^ 2 := by
    have hh : |d| < C := by nlinarith
    have hsq := pow_lt_pow_left₀ hh hx.le (by decide : 2 ≠ 0)
    rw [sq_abs] at hsq
    exact sub_pos.mpr hsq
  have hdiv : s ∣ a * b * d * (C ^ 2 - d ^ 2) := by
    refine ⟨a * b * d * s + (a^2 + b^2) * d^2 + C^2 * k, ?_⟩
    dsimp [s, d, C]
    linear_combination -(b^2 - a^2)^2 * he
  have hdiv' : s ∣ a * b * |d| * (C ^ 2 - d ^ 2) := by
    rcases le_total 0 d with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, mul_neg, neg_mul, dvd_neg]
  have hupper := Int.le_of_dvd (by positivity) hdiv'
  have hlin : C * (q+b) = b*s + a*d := by dsimp [C, s, d]; ring
  have hsmall : C * (q+b) < a*b^2*|d| *C^2 := by
    have haux : 1 < b ^ 2 * d ^ 2 := by
      have hd1 : 1 ≤ d ^ 2 := by have : 0 < d ^ 2 := sq_pos_of_ne_zero hd; omega
      nlinarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg b)]
    have hstrict := mul_lt_mul_of_pos_left haux (show 0 < a * |d| by positivity)
    linarith only [hlin, hstrict, mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ b),
      mul_le_mul_of_nonneg_left (le_abs_self d) ha.le]
  have hlast : q + b < 2 * a * b * C ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith only [hsmall, mul_lt_mul_of_pos_left hdet (show 0 < a * b * C^2 by positivity)]
  have hopt : 110 * (2 * a * b * C ^ 2) ≤ (2 * b) ^ 6 := optimize ha hab
  linarith only [hlast, hopt, hb]

lemma half_gap_order {p q a b k : ℤ} (hp : 2 ≤ p) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hl : -2 * p < k) (hu : k ≤ 2 * p)
    (he : a * (p+a) * (q^2+k) = b * (q+b) * (p^2+k)) :
    a < b := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpos : 0 < p^2+k := by nlinarith
  have hdiff : (q + a) * (p ^ 2 + k) < (p + a) * (q ^ 2 + k) := by
    have hs : 0 < p*q + a*(p+q) - k := by nlinarith
    linarith only [mul_pos (sub_pos.mpr hpq) hs]
  by_contra! h
  have hle : b * (q+b) ≤ a * (q+a) := by gcongr
  have hstrict := mul_lt_mul_of_pos_left hdiff ha
  linarith only [hstrict, he, mul_le_mul_of_nonneg_right hle hpos.le]

/-- The sole odd earlier gap occurs at 2. Clearing denominators gives
q < 5H. For H < 4, the only possible integer pairs force q = 2H. -/
lemma first_gap {q H k : ℤ} (hq : 2 < q) (hH : 0 < H)
    (hl : -4 < k) (hu : k ≤ 4) (hneq : 3*q ≠ (q+H)*2)
    (he : (k + 3 ^ 2) * (k + q ^ 2) = (k + (q + H) ^ 2) * (k + 2 ^ 2)) :
    110*q < H ^ 6 := by
  have he' : 5 * (q^2 + k) = (4 + k)*H*(2*q+H) := by linear_combination he
  have hqH : q < 5*H := by
    by_contra! h
    have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*q+9*H by omega)
    have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ H*(2*q+H) by positivity)
    have h3 : 1 ≤ H^2 := by nlinarith only [hH]
    linarith only [he', h1, h2, h3, hl]
  by_cases hb : H < 4
  · have hq' : q < 15 + 1 := by omega
    interval_cases H <;> interval_cases q <;> norm_num at he' hneq <;> omega
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 4) (le_of_not_gt hb) 5
  have hz := mul_le_mul_of_nonneg_right hp hH.le
  linarith only [hqH, hz, hH]

lemma pr_least (i : ℕ) : 2 ≤ pr i := by
  unfold pr
  exact_mod_cast (Nat.prime_nth_prime (i - 1)).two_le

lemma pr_strict {m n : ℕ} (hm : 0 < m) (hmn : m < n) : pr m < pr n := by
  unfold pr
  exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show m - 1 < n - 1 by omega))

lemma gap_even {i : ℕ} (hi : 1 < i) :
    ∃ a : ℤ, 0 < a ∧ pr (i + 1) = pr i + 2*a := by
  have odd (j : ℕ) (hj : 1 < j) : Odd (pr j) := by
    have h := pr_strict (by decide : 0 < 1) hj
    have h1 : pr 1 = 2 := by simp [pr]
    have hne : Nat.nth Nat.Prime (j - 1) ≠ 2 := by
      intro h'
      have : pr j = 2 := by simp [pr, h']
      omega
    obtain ⟨r, hr⟩ := (Nat.prime_nth_prime _).odd_of_ne_two hne
    exact ⟨(r : ℤ), by unfold pr; exact_mod_cast hr⟩
  obtain ⟨a, ha⟩ := (odd (i+1) (by omega)).sub_odd (odd i hi)
  have h : pr i < pr (i+1) := pr_strict (by omega : 0 < i) i.lt_succ_self
  exact ⟨a, by omega, by omega⟩

/-- Distinct successive prime pairs cannot have equal unshifted ratios. -/
lemma cross_ne {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    pr (m + 1) * pr n ≠ pr (n + 1) * pr m := by
  intro e
  have h :
      Nat.nth Nat.Prime (m + 1 - 1) * Nat.nth Nat.Prime (n - 1) =
        Nat.nth Nat.Prime (n + 1 - 1) * Nat.nth Nat.Prime (m - 1) := by
    unfold pr at e
    exact_mod_cast e
  have hdiv : Nat.nth Nat.Prime (n - 1) ∣
      Nat.nth Nat.Prime (n + 1 - 1) * Nat.nth Nat.Prime (m - 1) := by
    rw [← h]
    exact dvd_mul_left _ _
  rcases (Nat.prime_nth_prime _).dvd_mul.mp hdiv with hq | hq
  · have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mp hq
    exact (pr_strict (by omega : 0 < n) n.lt_succ_self).ne (by unfold pr; exact_mod_cast eq)
  · have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mp hq
    exact (pr_strict hm hmn).ne (by unfold pr; exact_mod_cast eq.symm)

theorem gap_obstruction {m n : ℕ} {k : ℤ} (hm : 0 < m) (hmn : m < n)
    (hl : -2 * pr m < k) (hu : k ≤ 2 * pr m)
    (he : (k + pr (m+1) ^ 2) * (k + pr n ^ 2) =
          (k + pr (n+1) ^ 2) * (k + pr m ^ 2)) :
    110 * pr n < (pr (n+1) - pr n) ^ 6 := by
  have hp := pr_least m
  have hpq := pr_strict hm hmn
  have hQ : pr n < pr (n+1) := pr_strict (by omega : 0 < n) n.lt_succ_self
  have hne := cross_ne hm hmn
  by_cases h1 : m = 1
  · subst m
    have h12 : pr 1 = 2 := by simp [pr]
    have h23 : pr (1+1) = 3 := by norm_num [pr]
    rw [h12] at hl hu
    rw [h12, h23] at he hne
    exact first_gap (k := k) (by omega) (by omega) (by omega) (by omega)
      (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
  obtain ⟨a, ha, ha'⟩ := gap_even (by omega : 1 < m)
  obtain ⟨b, hb, hb'⟩ := gap_even (by omega : 1 < n)
  rw [ha', hb'] at he hne
  rw [hb', add_sub_cancel_left]
  have hcross : a * (pr m+a) * (pr n ^ 2+k) = b * (pr n+b) * (pr m ^ 2+k) := by
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination he
  have hab := half_gap_order hp hpq ha hb hl hu hcross
  have hdet : b * pr m - a * pr n ≠ 0 := by
    intro h
    apply hne
    linear_combination -2 * h
  apply divisor_bound hp hpq ha hab hl hu hdet
  linear_combination -hcross

lemma short_gap (hrec : H2) (htail : H3) {n : ℕ} (hn : 1 < n)
    (h : 110 * pr n < (pr (n+1) - pr n) ^ 6) :
    pr (n+1) - pr n ≤ 1132 := by
  have hpos : 0 < pr (n+1) - pr n := sub_pos.mpr (pr_strict (by omega : 0 < n) n.lt_succ_self)
  by_cases hlim : pr n ≤ 4000000000000000000
  · obtain ⟨h₁, h₂, h₃⟩ := hrec n hn hlim
    by_cases hx : pr n ≤ 40000000000000000
    · exact h₁ hx
    by_cases hy : pr n ≤ 100000000000000000
    · have hb := pow_le_pow_left₀ hpos.le (h₂ hy) 6
      linarith only [h, hx, hb]
    · have hb := pow_le_pow_left₀ hpos.le h₃ 6
      linarith only [h, hy, hb]
  · exact (h.not_ge (htail n hn (by omega))).elim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263399.main := by
  intro hfin hrec htail k m n hm hmn hl hu hrat
  have hp := pr_least m
  have hpq := pr_strict hm hmn
  have hpP : pr m < pr (m+1) := pr_strict hm m.lt_succ_self
  have h₁ : 0 < k + pr m ^ 2 := by nlinarith only [hp, hl]
  have h₂ : 0 < k + pr n ^ 2 := by nlinarith only [hp, hpq, h₁]
  have hcross := (div_eq_div_iff (by exact_mod_cast h₁.ne') (by exact_mod_cast h₂.ne')).mp hrat
  have he : (k + pr (m+1) ^ 2) * (k + pr n ^ 2) =
      (k + pr (n+1) ^ 2) * (k + pr m ^ 2) := by exact_mod_cast hcross
  have hg := gap_obstruction hm hmn hl hu he
  have hsmall := short_gap hrec htail (by omega : 1 < n) hg
  let D := (pr (n+1) ^ 2 - pr n ^ 2) - (pr (m+1) ^ 2 - pr m ^ 2)
  let U := (pr (m+1) * pr n) ^ 2 - (pr (n+1) * pr m) ^ 2
  have hD : 0 < D := by
    have haux : D * (k + pr m ^ 2) =
        (pr (m+1) ^ 2 - pr m ^ 2) * (pr n ^ 2 - pr m ^ 2) := by
      dsimp [D]
      linear_combination -he
    have hdiff₁ : 0 < pr (m+1) ^ 2 - pr m ^ 2 := by nlinarith only [hp, hpP]
    have hdiff₂ : 0 < pr n ^ 2 - pr m ^ 2 := by nlinarith only [hp, hpq]
    exact pos_of_mul_pos_left (haux.symm ▸ mul_pos hdiff₁ hdiff₂) h₁.le
  have hU : U = k * D := by
    dsimp [D, U]
    linear_combination he
  obtain ⟨heq, h5, h11⟩ := hfin m n hm hmn hsmall hg hD
    (show D ∣ U by rw [hU]; exact dvd_mul_left _ _)
    (show -2 * pr m * D < U by rw [hU]; exact mul_lt_mul_of_pos_right hl hD)
    (show U ≤ 2 * pr m * D by rw [hU]; exact mul_le_mul_of_nonneg_right hu hD.le)
  exact ⟨mul_right_cancel₀ hD.ne' (hU.symm.trans heq), h5, h11⟩

end OMA.R_oeis_a263399_R2
