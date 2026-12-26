import OMAReductions.R_oeis_a377879_R1

/-!
# Even almost-perfect squares: effective bounds and a one-variable search

Credit: @para1lel. Parent by @cgaray (#126388). See @Tyler's desk note
#2406422 on removing prime powers. The two-prime exclusion comes from
@rterzini (#233688), with further credits below. We adapt the last-factor
recovery from our A072868 (#270506), and sharpen the reciprocal-product
method of #270769 by maintaining a product threshold.

Put A = 2^(2a+1), q = A−1, n = m², and k = ω(n). Then qσ(n)+1 = A*n.
For each prime power p^e in n give the two weights p and σ(p^e) separate
labels. Starting at U = A*k+2, repeatedly multiply U by any unused weight
at most U. Each step at most squares U. When this stops, approximate
p^e/σ(p^e) by the exact factor if its divisor sum was admitted, by (p−1)/p
if only p was admitted, and by 1 otherwise. The product X/Y has odd
denominator, (A*k+2)Y ≤ U and error at most k/U. If n ≥ U, then
|A*X−q*Y| < 1, impossible by parity. Thus n < (A*k+2)^(2^(2*k)).

Remove the largest prime power r^b from m², leaving t². The remainder
t alone determines the dyadic exponent, r and r^b, all by integer division
and logarithms. Every divisor of σ(m²) must be ±1 modulo 8 since 2 is a
square at all its prime divisors. The residual tests for b = 2 and b ≥ 4
remain open. Each is finite for fixed dyadic exponent and support size.
-/

namespace OMA.R_oeis_a377879_R1_H2_R1
open Finset ArithmeticFunction

/- The two-prime argument is adapted from @rterzini's checked proof (#233688) in
   proofs/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H2.R1.H1.lean.
   The geometric sum and prime-power reductions follow @josephabickel in
   reductions/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H2.R1.lean
   and @MBimrose (crediting BigBastid) in
   reductions/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3.lean. -/

-- With x and y the reduced ratio (p + 1) / (q + 1), k = (u + g) / x is integral.
-- The quadratic forces kV ≥ 3. Its expansion then gives a strict inequality in reverse.
private lemma support_quad {x y g u d k l : ℤ}
    (hx : 1 ≤ x) (hy : x + 2 ≤ y) (hg : 1 ≤ g) (hu : 2 ≤ u) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hd : g * (x + y) = u * d) (hxy : y + d = x * l)
    (hku : u + g = x * k) (ht : 1 < x * u - g * y)
    (he : (x ^ 2 - y * d) * u ^ 2 = 3 * (x * u - g * y) + l - 3) : False := by
  set V := x ^ 2 - y * d with hV
  have hV1 : 1 ≤ V := by
    by_contra! hn
    have h0 := mul_nonpos_of_nonpos_of_nonneg (show V ≤ 0 by omega) (sq_nonneg u)
    omega
  have hKV : 3 ≤ k * V := by
    rcases eq_or_lt_of_le hl with h2 | h3
    · rw [← h2] at hxy
      have hsq : V = (y - x) ^ 2 := by linear_combination hV - y * hxy
      have h4 : 4 ≤ V := by nlinarith only [hsq, hy]
      nlinarith only [h4, hk]
    · by_contra! hn
      have hVu : V * u < 2 * x := by
        have hle := mul_le_mul_of_nonneg_left (show k * V ≤ 2 by omega) (show 0 ≤ x by omega)
        have hp := mul_pos (show 0 < g by omega) (show 0 < V by omega)
        linarith only [hle, hp, congrArg (· * V) hku]
      have hxu : x * u < 3 * g * y := by
        linarith only [he, h3, mul_lt_mul_of_pos_right hVu (show 0 < u by omega)]
      have hy2 : 2 * x < y := by
        have hxl := mul_le_mul_of_nonneg_left (show 3 ≤ l by omega) (show 0 ≤ x by omega)
        have hdlt : d < x := by
          by_contra! he'
          nlinarith only [he', hx, hy, hV1, hV]
        omega
      have hlt := mul_lt_mul_of_pos_right hxu (show 0 < x + y by omega)
      have hgt := mul_lt_mul_of_pos_right hy2 (show 0 < x * u by exact mul_pos (by omega) (by omega))
      have hpos := mul_pos (show 0 < V by omega) (show 0 < u by omega)
      linarith only [hlt, hgt, hpos, congrArg (· * u) hV, congrArg (· * y) hd]
  have hkd : k * d = g * (l + 1) := by
    apply mul_left_cancel₀ (show x ≠ 0 by omega)
    linear_combination -d * hku - hd + g * hxy
  have hid : u * (x + y) = k * (V + x * y) + g * (l * y - x) := by
    linear_combination (x + y) * hku - k * hV + y * hkd
  have hmain : (k * V - 3) * (V + x * y) * u + g * V * u * (l * y - x) = (l - 3) * (x + y) := by
    linear_combination (x + y) * he - V * u * hid - 3 * u * hV - 3 * y * hd
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hKV)
    (show 0 ≤ V + x * y by nlinarith only [hx, hy, hV1])) (show 0 ≤ u by omega)
  have hgv : 2 ≤ g * V * u := by
    have : 1 ≤ g * V := by nlinarith only [hg, hV1]
    nlinarith only [this, hu]
  have hlt : (l - 3) * (x + y) < 2 * (l * y - x) := by nlinarith only [hx, hy, hl]
  have hly : 0 ≤ l * y - x := by nlinarith only [hx, hy, hl]
  linarith only [hmain, h0, hlt, mul_le_mul_of_nonneg_right hgv hly]

private lemma support_divisibilities {x y g u : ℤ}
    (hx : 1 ≤ x) (hy : x + 2 ≤ y) (hg : 1 ≤ g) (hu : 2 ≤ u)
    (hc : IsCoprime x y) (ht : 1 < x * u - g * y)
    (he : (x * u - 1 - g * y) * (x * u - 1) ^ 2 =
      g * x * ((y * u - 1) ^ 2 + (y * u - 1) + 1) + (y * u - 1)) : False := by
  have hdu : u ∣ g * (x + y) := by
    refine ⟨x ^ 3 * u ^ 2 - (3 * x ^ 2 + g * x * y * (x + y)) * u +
      3 * x - y + 3 * g * x * y, ?_⟩
    linear_combination -he
  obtain ⟨d, hd⟩ := hdu
  have hd1 : 0 < d := by
    have hp := mul_pos (show 0 < g by omega) (show 0 < x + y by omega)
    rw [hd] at hp
    exact pos_of_mul_pos_right hp (by omega)
  have hdiv : y + d = x * ((x ^ 2 - y * d) * u ^ 2 - 3 * (x * u - g * y) + 3) := by
    apply mul_left_cancel₀ (show u ≠ 0 by omega)
    linear_combination -he - (x * y * u ^ 2 + 1) * hd
  obtain ⟨l, hl⟩ := (show x ∣ y + d from ⟨_, hdiv⟩)
  have hl2 : 2 ≤ l := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show l ≤ 1 by omega) (show 0 ≤ x by omega)
    omega
  have hdk : x ∣ y * (u + g) := by
    refine ⟨u * l - g, ?_⟩
    linear_combination u * hl + hd
  obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hdk
  have hk1 : 0 < k := pos_of_mul_pos_right (show 0 < x * k by omega) (by omega)
  apply support_quad hx hy hg hu hk1 hl2 hd hl hk ht
  apply mul_left_cancel₀ (show x ≠ 0 by omega)
  linear_combination hl - hdiv

private lemma support_squares {t p q c M : ℕ} (ht : 1 ≤ t) (het : Even t)
    (hop : Odd p) (hoq : Odd q) (hpq : p < q) (hpt : p = t + c)
    (hM : 1 ≤ M) (h1 : M * (q + 1) = c * (p + 1))
    (h2 : M * (q ^ 2 + q + 1) + q = t * p ^ 2) : False := by
  have hoc : Odd c := by
    rw [← Nat.not_even_iff_odd]
    exact fun h => (Nat.not_even_iff_odd.mpr hop) (hpt.symm ▸ het.add h)
  have hoM : Odd M := by
    have hsum : Even (M * (q ^ 2 + q + 1) + q) := h2.symm ▸ het.mul_right _
    have ho := Nat.not_even_iff_odd.mp (fun h =>
      (Nat.not_even_iff_odd.mpr hoq) ((Nat.even_add.mp hsum).mp h))
    exact (Nat.odd_mul.mp ho).1
  have hMc : M < c := by
    have hc : 0 < c := hoc.pos
    exact Nat.lt_of_mul_lt_mul_right (show M * (q + 1) < c * (q + 1) by
      rw [h1]; exact Nat.mul_lt_mul_of_pos_left (by omega) hc)
  set g := Nat.gcd M c
  set x := M / g
  set y := c / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hM
  have hx : 0 < x := Nat.div_gcd_pos_of_pos_left c hM
  have hMx : M = g * x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left M c)).symm
  have hcy : c = g * y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right M c)).symm
  have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg
  have hox : Odd x := (Nat.odd_mul.mp (hMx ▸ hoM)).2
  have hoy : Odd y := (Nat.odd_mul.mp (hcy ▸ hoc)).2
  have hxy : x + 2 ≤ y := by
    have hlt : x < y := Nat.lt_of_mul_lt_mul_left (show g * x < g * y by omega)
    rw [Nat.odd_iff] at hox hoy
    omega
  have hrat : x * (q + 1) = y * (p + 1) := by
    apply Nat.mul_left_cancel hg
    rw [← mul_assoc, ← mul_assoc, ← hMx, ← hcy, h1]
  obtain ⟨u, hpu⟩ := hcop.dvd_of_dvd_mul_left (show x ∣ y * (p + 1) from ⟨_, hrat.symm⟩)
  have hqu : q + 1 = y * u := by
    apply Nat.mul_left_cancel hx
    rw [hrat, hpu]; ring
  have hu : 2 ≤ u := by
    have he : Even (x * u) := hpu ▸ hop.add_one
    have hue := (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr hox)
    obtain ⟨j, hj⟩ := hue
    by_contra! hn
    rw [show u = 0 by omega, mul_zero] at hpu
    omega
  have hpZ : (x : ℤ) * u - 1 = p := by omega
  have hqZ : (y : ℤ) * u - 1 = q := by omega
  have htZ : (x : ℤ) * u - 1 - (g : ℤ) * y = t := by omega
  apply support_divisibilities (by exact_mod_cast hx : (1 : ℤ) ≤ x)
    (by exact_mod_cast hxy : (x : ℤ) + 2 ≤ y) (by exact_mod_cast hg : (1 : ℤ) ≤ g)
    (by exact_mod_cast hu : (2 : ℤ) ≤ u) hcop.isCoprime (by omega)
  rw [htZ, hpZ, hqZ, ← Nat.cast_mul, ← hMx]
  exact_mod_cast h2.symm

-- Cross multiplication gives D ≥ 1 and q < p². If A ≥ p⁴, the two summands
-- on the right are bounded by (p - 1)AB/p and AB/p, respectively.
private lemma support_first_power {t p q A B S T : ℤ}
    (ht : 2 ≤ t) (htp : t < p) (hpq : p < q)
    (hA : p ^ 2 ≤ A) (hB : q ^ 2 ≤ B)
    (hS : (p - 1) * S = p * A - 1) (hT : (q - 1) * T = q * B - 1)
    (he : (t - 1) * (S * T) + 1 = t * (A * B)) : A < p ^ 4 := by
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have ha : 0 < A := by nlinarith only [hA, hp]
  have hb : 0 < B := by nlinarith only [hB, hq]
  set D := t * (t - 1) - (p - t) * (q - t)
  have hcross : D * (A * B) + (p - 1) * (q - 1) + (t - 1) = (t - 1) * (p * A + q * B) := by
    unfold D
    linear_combination (p - 1) * (q - 1) * he - (t - 1) * (q * B - 1) * hS - (t - 1) * (p - 1) * S * hT
  have hD : 1 ≤ D := by
    have h1 : (p - 1) * (q - 1) < q * B := by
      have hpb : p < B := by nlinarith only [hpq, hB, hq]
      nlinarith only [hpb, hp, hq]
    have h2 : 1 ≤ p * A := mul_pos hp ha
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ t - 1 by omega)
      (show 0 ≤ p * A + q * B - 1 by have := mul_pos hq hb; omega)
    have hpos : 0 < D * (A * B) := by linarith only [h1, h2, h3, hcross]
    exact pos_of_mul_pos_left hpos (mul_pos ha hb).le
  have hq2 : q < p ^ 2 := by
    unfold D at hD
    nlinarith only [hD, ht, htp, hpq, show 1 ≤ p - t by omega]
  by_contra! h4
  have hbp : p ^ 2 ≤ B := by nlinarith only [hB, hpq, hp]
  have hlt : (t - 1) * (p * A + q * B) > A * B := by
    have hpos := mul_pos (show 0 < p - 1 by omega) (show 0 < q - 1 by omega)
    linarith only [hcross, ht, hpos, mul_le_mul_of_nonneg_right hD (mul_pos ha hb).le]
  have h1 : (t - 1) * p ^ 2 ≤ (p - 1) * B :=
    mul_le_mul (by omega) hbp (sq_nonneg p) (by omega)
  have h2 : p * (t - 1) * q ≤ A := by
    have h3 : p * (t - 1) ≤ p ^ 2 := by nlinarith only [hp, htp]
    have h4' := mul_le_mul h3 hq2.le hq.le (sq_nonneg p)
    linarith only [h4', h4]
  linarith only [mul_lt_mul_of_pos_left hlt hp, mul_le_mul_of_nonneg_right h1 ha.le,
    mul_le_mul_of_nonneg_right h2 hb.le]

private lemma support_second_power {t p q B S T : ℤ}
    (ht : 2 ≤ t) (htp : t < p) (hpq : p < q) (hB : q ^ 2 ≤ B)
    (hS : (p - 1) * S = p * p ^ 2 - 1) (hT : (q - 1) * T = q * B - 1)
    (he : (t - 1) * (S * T) + 1 = t * (p ^ 2 * B)) :
    B < q ^ 4 ∧ (B = q ^ 2 → ∃ M : ℤ, 1 ≤ M ∧ M * (q + 1) = (p - t) * (p + 1) ∧
      M * (q ^ 2 + q + 1) + q = t * p ^ 2) := by
  have hq : 2 ≤ q := by omega
  have hb : 1 < B := by nlinarith only [hB, hq]
  have hS' : S = p ^ 2 + p + 1 := by
    apply mul_left_cancel₀ (show p - 1 ≠ 0 by omega)
    linear_combination hS
  rw [hS'] at he
  set M := t * p ^ 2 - ((p - t) * (p + 1) + 1) * q with hM
  have hid : M * (B - 1) = (p - t) * (p + 1) * (q - 1) := by
    unfold M
    linear_combination (q - 1) * he - (t - 1) * (p ^ 2 + p + 1) * hT
  have hm : 1 ≤ M := by
    have hpos : 0 < M * (B - 1) := by
      rw [hid]; exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
    exact pos_of_mul_pos_left hpos (by omega)
  constructor
  · have hle : (p - t) * (p + 1) ≤ q ^ 2 := by nlinarith only [ht, htp, hpq]
    have hgt : q ^ 2 * (q - 1) < q ^ 4 - 1 := by
      have hs : q ≤ q ^ 2 := by nlinarith only [hq]
      nlinarith only [hq, hs, mul_le_mul_of_nonneg_left hs (sq_nonneg q)]
    linarith only [hid, hgt, mul_le_mul_of_nonneg_right hm (show 0 ≤ B - 1 by omega),
      mul_le_mul_of_nonneg_right hle (show 0 ≤ q - 1 by omega)]
  · intro hB2
    have h1 : M * (q + 1) = (p - t) * (p + 1) := by
      apply mul_right_cancel₀ (show q - 1 ≠ 0 by omega)
      linear_combination hid - M * hB2
    refine ⟨M, hm, h1, ?_⟩
    linear_combination hM + q * h1

private lemma support_geom {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ((p : ℤ) - 1) * (sigma 1 (p ^ k) : ℤ) = (p : ℤ) * ↑(p ^ k) - 1 ∧
    (↑(p ^ k) : ℤ) < sigma 1 (p ^ k) := by
  have h : ((p : ℤ) - 1) * (sigma 1 (p ^ k) : ℤ) = (p : ℤ) * ↑(p ^ k) - 1 := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    rw [mul_geom_sum, pow_succ']
  refine ⟨h, ?_⟩
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hA : (1 : ℤ) < ↑(p ^ k) := by exact_mod_cast one_lt_pow' hp.one_lt hk.ne'
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (p : ℤ) - 1 by omega)
  linarith only [h, hA]

private lemma support_two {t p q r s : ℕ} (ht : 2 ≤ t) (het : Even t)
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hpq : p < q)
    (hr : 0 < r) (hs : 0 < s)
    (he : (t - 1) * sigma 1 (p ^ (r * 2) * q ^ (s * 2)) + 1 =
        t * (p ^ (r * 2) * q ^ (s * 2))) : False := by
  set A := p ^ (r * 2)
  set B := q ^ (s * 2)
  have hcop : Nat.Coprime A B := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow _ _
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at he
  have hZ : ((t : ℤ) - 1) * ((sigma 1 A : ℤ) * (sigma 1 B : ℤ)) + 1 =
      (t : ℤ) * ((A : ℤ) * (B : ℤ)) := by
    rw [show (t : ℤ) - 1 = ↑(t - 1) from (Nat.cast_sub (by omega : 1 ≤ t)).symm]
    exact_mod_cast he
  obtain ⟨hS, hSA⟩ := support_geom (k := r * 2) hp (by omega)
  obtain ⟨hT, hTB⟩ := support_geom (k := s * 2) hq (by omega)
  change ((p : ℤ) - 1) * (sigma 1 A : ℤ) = (p : ℤ) * A - 1 at hS
  change ((q : ℤ) - 1) * (sigma 1 B : ℤ) = (q : ℤ) * B - 1 at hT
  change (A : ℤ) < (sigma 1 A : ℤ) at hSA
  change (B : ℤ) < (sigma 1 B : ℤ) at hTB
  have htZ : (2 : ℤ) ≤ t := by omega
  have hpqZ : (p : ℤ) < q := by omega
  have htp : (t : ℤ) < p := by
    have hpt : p ≠ t := fun h => (Nat.not_even_iff_odd.mpr hop) (h.symm ▸ het)
    have hlt : ((t : ℤ) - 1) * (sigma 1 A : ℤ) < (t : ℤ) * A := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (B : ℤ) by positivity)
      have hnn : 0 ≤ ((t : ℤ) - 1) * (sigma 1 A : ℤ) := mul_nonneg (by omega) (by positivity)
      linarith only [hZ, mul_le_mul_of_nonneg_left hTB.le hnn]
    by_contra! hn
    have hle : (p : ℤ) ≤ (t : ℤ) - 1 := by omega
    have hge : (1 : ℤ) ≤ (sigma 1 A : ℤ) - A := by omega
    linarith only [hS, hlt, hge, mul_le_mul_of_nonneg_right hle (le_trans (by decide : (0 : ℤ) ≤ 1) hge)]
  have hA : (p : ℤ) ^ 2 ≤ (A : ℤ) := by
    exact_mod_cast (show p ^ 2 ≤ A from Nat.pow_le_pow_right hp.pos (by omega))
  have hB : (q : ℤ) ^ 2 ≤ (B : ℤ) := by
    exact_mod_cast (show q ^ 2 ≤ B from Nat.pow_le_pow_right hq.pos (by omega))
  have hlt := support_first_power htZ htp hpqZ hA hB hS hT hZ
  have hA2 : (A : ℤ) = (p : ℤ) ^ 2 := by
    have hr1 : r = 1 := by
      by_contra hn
      have h4 : p ^ 4 ≤ A := Nat.pow_le_pow_right hp.pos (by omega)
      exact hlt.not_ge (by exact_mod_cast h4)
    rw [show A = p ^ 2 by simp [A, hr1], Nat.cast_pow]
  rw [hA2] at hS hZ
  obtain ⟨hltB, hfinal⟩ := support_second_power htZ htp hpqZ hB hS hT hZ
  have hB2 : (B : ℤ) = (q : ℤ) ^ 2 := by
    have hs1 : s = 1 := by
      by_contra hn
      have h4 : q ^ 4 ≤ B := Nat.pow_le_pow_right hq.pos (by omega)
      exact hltB.not_ge (by exact_mod_cast h4)
    rw [show B = q ^ 2 by simp [B, hs1], Nat.cast_pow]
  obtain ⟨M, hm, h1, h2⟩ := hfinal hB2
  have hM : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
  rw [← hM, ← Nat.cast_sub (show t ≤ p by omega)] at h1
  rw [← hM] at h2
  exact support_squares (M := M.toNat) (c := p - t) (by omega) het hop hoq hpq (by omega)
    (by omega) (by exact_mod_cast h1) (by exact_mod_cast h2)

private lemma support_three {a m : ℕ} (ha : 1 ≤ a) (hm : 3 ≤ m) (ho : Odd m)
    (he : (2 ^ (2 * a + 1) - 1) * sigma 1 (m ^ 2) + 1 = 2 ^ (2 * a + 1) * m ^ 2) :
    3 ≤ m.primeFactors.card := by
  set t := 2 ^ (2 * a + 1)
  have ht : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ 2 * a + 1 by omega)
  have het : Even t := ⟨2 ^ (2 * a), by rw [show t = 2 ^ (2 * a) * 2 by rw [← pow_succ], mul_two]⟩
  have hnp : ¬IsPrimePow m := by
    intro hpp
    obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff _).mp hpp
    have hop : Odd p := Odd.of_dvd_nat ho (by rw [← hpr]; exact dvd_pow_self p hr.ne')
    rw [← hpr, ← pow_mul] at he
    obtain ⟨hS, hlt⟩ := support_geom (k := r * 2) hp (by omega)
    have hZ : ((t : ℤ) - 1) * (sigma 1 (p ^ (r * 2)) : ℤ) + 1 =
        (t : ℤ) * ↑(p ^ (r * 2)) := by
      rw [show (t : ℤ) - 1 = ↑(t - 1) from (Nat.cast_sub (by omega : 1 ≤ t)).symm]
      exact_mod_cast he
    have hpt : (p : ℤ) = t := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hlt.ne')
      linear_combination hS - hZ
    exact Nat.not_even_iff_odd.mpr hop ((show p = t by omega).symm ▸ het)
  have hcard : 1 < m.primeFactors.card := one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hnp)
  by_contra! hn
  obtain ⟨p₀, q₀, hne, hpair⟩ := card_eq_two.mp (show m.primeFactors.card = 2 by omega)
  have hordered : ∃ p q : ℕ, p < q ∧ m.primeFactors = {p, q} := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, hpair⟩
    · exact ⟨_, _, h, hpair.trans (pair_comm _ _)⟩
  obtain ⟨p, q, hpq, hf⟩ := hordered
  have hpm : p ∈ m.primeFactors := by simp [hf]
  have hqm : q ∈ m.primeFactors := by simp [hf]
  have hpos : ∀ i ∈ m.primeFactors, 0 < m.factorization i := by
    intro i hi
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hi))
  have hprod := Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
  rw [Finsupp.prod, Nat.support_factorization, hf, prod_pair hpq.ne] at hprod
  rw [← hprod, mul_pow, ← pow_mul, ← pow_mul] at he
  exact support_two (by omega) het (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hqm)
    (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hpm)) (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hqm))
    hpq (hpos p hpm) (hpos q hqm) he

/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


private lemma local_approx {p e U : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : Odd (sigma 1 (p^e))) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ Odd y ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,hs,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,ho,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,hs,by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,odd_one,by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

private lemma joint_approx {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hs : Odd (sigma 1 m))
    (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ Odd Y ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Odd Y ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (sigma 1 (p^m.factorization p)) := by
        apply hs.of_dvd_nat
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^m.factorization q)) hp
      obtain ⟨x,y,hy,hxy,hy',hdy,he⟩ := local_approx hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hodd hu
      obtain ⟨X,Y,hY,hXY,hY',hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,hy'.mul hY',?_,?_⟩
      · rw [prod_insert hps]; exact Nat.mul_le_mul hdy hdY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) he hE
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  obtain ⟨X,Y,hy,_,hyo,hd,he⟩ := h
  exact ⟨X,Y,hy,hyo,hd,he⟩

private lemma separate_odd {q X Y s m S U : ℕ} (ho : Odd q) (hyo : Odd Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ S) (he : q*S+1=(q+1)*m)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U) (hden : ((q+1)*s+1)*Y < U) : False := by
  have hs' := hu.trans_le hs
  have he' : (q:ℚ)*S+1=(q+1:ℚ)*m := by exact_mod_cast he
  have hsmall : |((q:ℚ)+1)*X-q*Y| < 1 := by
    rw [show ((q:ℚ)+1)*X-q*Y = (((q:ℚ)+1)*((X:ℚ)/Y-(m:ℚ)/S)+1/S)*Y by
      field_simp;linear_combination -Y*he', abs_mul, abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_pos (show (0:ℚ)<q+1 by positivity),abs_of_pos (by positivity : (0:ℚ)<1/S)]
    have hi : (1:ℚ)/S ≤ 1/U := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hs)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hi) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hden
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : (q+1)*X < q*Y+1 := by exact_mod_cast (show ((q:ℚ)+1)*X < q*Y+1 by linarith)
  have h₂ : q*Y < (q+1)*X+1 := by exact_mod_cast (show (q:ℚ)*Y < (q+1)*X+1 by linarith)
  have heq : (q+1)*X=q*Y := by omega
  exact (Nat.not_even_iff_odd.mpr (ho.mul hyo)) (heq ▸ ho.add_one.mul_right X)

private lemma finite_support {q m : ℕ} (hq : Odd q) (hm : 0 < m) (ho : Odd m)
    (he : q*sigma 1 m+1=(q+1)*m) :
    m < ((q+1)*m.primeFactors.card+2)^(2^(m.primeFactors.card*2)) := by
  let A := (q+1)*m.primeFactors.card+2
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card = 2 by decide] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  have hs : Odd (sigma 1 m) := by
    have ht : Even (q*sigma 1 m+1) := he.symm ▸ hq.add_one.mul_right m
    rw [Nat.even_iff] at ht
    rw [Nat.odd_iff] at hq ⊢
    rw [Nat.add_mod,Nat.mul_mod,hq,one_mul] at ht
    omega
  obtain ⟨X,Y,hy,hyo,hd,herr⟩ := joint_approx hm ho hs hu
  have hden : ((q+1)*m.primeFactors.card+1)*Y < U := by
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    apply lt_of_lt_of_le _ hprod
    rw [show A = (q+1)*m.primeFactors.card+1+1 by unfold A;omega]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    exact le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact separate_odd hq hyo hy hu (h.trans hms) he herr hden

private lemma take_last {x : ℕ} (hx : 1 < x) (ho : Odd x) :
    ∃ t r b : ℕ, 0 < t ∧ Odd t ∧ r.Prime ∧ Odd r ∧ 2 ≤ b ∧ Even b ∧
      (t^2).Coprime (r^b) ∧ x^2=t^2*r^b ∧ (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) := by
  have hs := Nat.nonempty_primeFactors.mpr hx
  let r := x.primeFactors.max' hs
  have hr : r ∈ x.primeFactors := Finset.max'_mem _ hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hrOdd := ho.of_dvd_nat hd
  let t := ordCompl[r] x
  let j := x.factorization r
  have ht : 0 < t := Nat.ordCompl_pos r (by omega)
  have hxt : t ∣ x := Nat.ordCompl_dvd x r
  have hco : t.Coprime r := (Nat.coprime_ordCompl hp hx.ne_zero).symm
  have hj : 0 < j := by
    by_contra! h
    have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [show j=0 by omega,pow_zero,one_mul] at he
    exact hp.coprime_iff_not_dvd.mp hco.symm (he.symm ▸ hd)
  refine ⟨t,r,j*2,ht,ho.of_dvd_nat hxt,hp,hrOdd,by omega,by rw [Nat.even_iff];omega,
    (hco.pow_left _).pow_right _,?_,?_⟩
  · have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [pow_mul,← mul_pow,mul_comm t,he]
  · intro p hpp hpt
    have hpt' := hpp.dvd_of_dvd_pow hpt
    have hpx := hpt'.trans hxt
    have hle : p ≤ r := le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hpp,hpx,by omega⟩)
    have hne : p ≠ r := by rintro rfl;exact hp.coprime_iff_not_dvd.mp hco.symm hpt'
    have hop := ho.of_dvd_nat hpx
    exact (show ∀ a b : ℕ, Odd a → Odd b → a ≤ b → a ≠ b → a+2 ≤ b from by
      intro a b oa ob hab hne; rw [Nat.odd_iff] at oa ob;omega) _ _ hop hrOdd hle hne

private lemma select_power {m M r : ℕ} (hm : 1 < m)
    (hr : ∀ p : ℕ, p.Prime → p ∣ m → p+2 ≤ r)
    (hAB : M*sigma 1 m < (M+1)*m)
    (hh : 0 < (M+1)*m - ((M+1)*m-M*sigma 1 m)*r)
    {a : ℕ} (ha : M+1=2^a) : Nat.log 2 (sigma 1 m / (sigma 1 m-m)) = a := by
  let S := sigma 1 m
  let s := S-m
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have hd : p ∣ m := Nat.minFac_dvd m
  have hpr := hr p hp hd
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos (show u ∣ m from ⟨p,by rw [mul_comm,← hu]⟩) (by omega)
  have hus : u ≤ s := by
    have hlt : u < m := by rw [hu]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu0
    have hmem := Nat.mem_properDivisors.mpr ⟨show u ∣ m from ⟨p,by rw [mul_comm,← hu]⟩,hlt⟩
    unfold s S
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.add_sub_cancel]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
  have hs : S = m+s := by unfold s at *;omega
  have sml : M*s < m := by change M*S < _ at hAB; nlinarith only [hAB,congrArg (M*·) hs]
  have hsr : m+2*s ≤ r*s := by
    nlinarith only [Nat.mul_le_mul_right s hpr, Nat.mul_le_mul_left p hus,hu]
  let D := (M+1)*m-M*S
  have hD : D+M*s = m := by
    have := Nat.sub_add_cancel hAB.le
    change ((M+1)*m-M*S)+M*S = _ at this
    unfold D
    nlinarith only [this,congrArg (M*·) hs]
  have hlarge : D < M*s := by
    by_contra! h
    have hlt : D*r < (M+1)*m := Nat.lt_of_sub_pos hh
    have hstep : M*s*r+D ≤ D*r+M*s := by
      have := hp.two_le
      nlinarith only [Nat.mul_le_mul_right (r-1) h, Nat.sub_add_cancel (show 1 ≤ r by omega),
        congrArg (D*·) (Nat.sub_add_cancel (show 1 ≤ r by omega)),
        congrArg (M*s*·) (Nat.sub_add_cancel (show 1 ≤ r by omega))]
    nlinarith only [hstep, Nat.mul_le_mul_left M hsr, hlt,hD]
  have hs0 : 0 < s := by omega
  change Nat.log 2 (S/s) = _
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← ha,Nat.le_div_iff_mul_le hs0]; nlinarith only [hs,sml]
  · rw [pow_succ, ← ha,Nat.div_lt_iff_lt_mul hs0]; nlinarith only [hs,hD,hlarge,hs0]

/-- Recover the last prime by Euclidean division. The remainder is small enough
that the exponent is determined by a second division. -/
private lemma recover_largest {M m S r b : ℕ} (hM : Odd M) (hr : 2 ≤ r) (ho : Odd r) (hb : 2 ≤ b)
    (he : M*S*(∑ i ∈ range (b+1), r^i)+1 = (M+1)*m*r^b) :
    let D := (M+1)*m-M*S
    let h := (M+1)*m-D*r
    M*S < (M+1)*m ∧ 1 < D ∧ 0 < h ∧ h < D ∧
    (M+1)*m/D = r ∧ D-1 = h*(∑ i ∈ range b, r^i) ∧
    r^b = (D-1)/h*(r-1)+1 := by
  let B := (M+1)*m
  let A := M*S
  let T := ∑ i ∈ range b, r^i
  have hT : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [sum_range_succ,T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub, mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  change A*_+1 = B*r^b at he
  rw [sum_range_succ] at he
  have hAB : A < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    rw [mul_add] at he
    omega
  let D := B-A
  have eD : D+A=B := by unfold D;omega
  have eT : D*r*T+1+D = B*T+2 := by
    change A*(T+r^b)+1 = B*r^b at he
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  have hD : 1 < D := by
    by_contra! hd
    have eq : D = 1 := by omega
    rw [eq,one_mul] at eT
    have hbr : r=B := Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) (by omega)
    have heven : Even r := hbr.symm ▸ (hM.add_one.mul_right m)
    exact Nat.not_even_iff_odd.mpr ho heven
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := by unfold H;omega
  have hx : D-1=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := by omega
  have hsmall : H < D := by nlinarith only [hx, show 1 ≤ T by omega, hp, Nat.sub_add_cancel (show 1 ≤ D by omega)]
  refine ⟨hAB,hD,hp,hsmall,?_,hx,?_⟩
  · change B/D = r
    exact Nat.div_eq_of_lt_le (by nlinarith only [hlt]) (by nlinarith only [hH,hsmall])
  · change r^b = (D-1)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]

private lemma normalize_target {a m : ℕ} (hm : 3 ≤ m)
    (he : (2^(2*a+1)-1)*((∑ d ∈ (m^2).divisors, d)-m^2) = m^2-1) :
    (2^(2*a+1)-1)*sigma 1 (m^2)+1 = 2^(2*a+1)*m^2 := by
  have h1 : 1 ≤ m^2 := by nlinarith
  have h2 : 1 ≤ 2^(2*a+1) := Nat.one_le_pow _ _ (by decide)
  have hle : m^2 ≤ ∑ d ∈ (m^2).divisors, d :=
    single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)
  rw [sigma_one_apply]
  apply_fun (·+1) at he
  rw [Nat.sub_add_cancel h1] at he
  have he' := congrArg ((2^(2*a+1)-1)*·) (Nat.sub_add_cancel hle)
  rw [mul_add] at he'
  rw [← he']
  nlinarith only [he,congrArg (·*m^2) (Nat.sub_add_cancel h2)]

private lemma unpack {t r b m : ℕ} (hr : r.Prime) (hb : 2 ≤ b) (hc : (t^2).Coprime (r^b))
    (ht : 0 < t) (he : m^2=t^2*r^b) :
    m.primeFactors = insert r t.primeFactors ∧ r ∉ t.primeFactors ∧
      m.primeFactors.card=t.primeFactors.card+1 ∧ (m^2).primeFactors=m.primeFactors := by
  have hnot : r ∉ t.primeFactors := by
    intro h
    have h₁ := dvd_pow (Nat.dvd_of_mem_primeFactors h) (show 2 ≠ 0 by decide)
    have h₂ := dvd_pow_self r (show b ≠ 0 by omega)
    exact hr.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd h₁ h₂)
  have hh : (m^2).primeFactors=m.primeFactors := Nat.primeFactors_pow m (by decide)
  have h : m.primeFactors=insert r t.primeFactors := by
    rw [← hh,he,Nat.primeFactors_mul (by positivity) (pow_ne_zero _ hr.ne_zero),
      Nat.primeFactors_pow t (by decide),Nat.primeFactors_pow r (by omega),Nat.Prime.primeFactors hr,
      union_comm,singleton_union]
  exact ⟨h,hnot,by rw [h,card_insert_of_notMem hnot],hh⟩

private lemma global_filter {a m q : ℕ}
    (he : (2^(2*a+1)-1)*sigma 1 (m^2)+1 = 2^(2*a+1)*m^2)
    (hq : q.Prime) (hd : q ∣ sigma 1 (m^2)) : q % 8 = 1 ∨ q % 8 = 7 := by
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h := congrArg (Nat.cast : ℕ → ZMod q) he
  rw [Nat.cast_add, Nat.cast_mul, hs, mul_zero, zero_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, pow_succ, mul_comm 2 a, pow_mul] at h
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [show (2 : ZMod 2) = 0 by decide, mul_zero, zero_mul] at h
    exact one_ne_zero h
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  exact ⟨2^a * 2 * m, by linear_combination 2 * h⟩

private lemma sigma_divisor_filter {a m d : ℕ}
    (he : (2^(2*a+1)-1)*sigma 1 (m^2)+1 = 2^(2*a+1)*m^2)
    (hd : d ∣ sigma 1 (m^2)) : d % 8 = 1 ∨ d % 8 = 7 := by
  induction d using Nat.recOnMul with
  | zero =>
    have h := global_filter he Nat.prime_two ((dvd_zero _).trans hd)
    norm_num at h
  | one => exact .inl rfl
  | prime q hq => exact global_filter he hq hd
  | mul x y hx hy =>
    rw [Nat.mul_mod]
    rcases hx ((dvd_mul_right _ _).trans hd) with h | h <;>
      rcases hy ((dvd_mul_left _ _).trans hd) with h' | h' <;> norm_num [h, h']


/-- Exclude the recovered prime square. -/
def H1 : Prop := ∀ t : ℕ, 1 < t → Odd t → 2 ≤ t.primeFactors.card →
  let k := t.primeFactors.card+1
  let S := sigma 1 (t^2)
  let j := Nat.log 2 (S/(S-t^2))
  let A := 2^j
  let B := A*t^2
  let D := B-(A-1)*S
  let r := B/D
  let h := B-D*r
  let V := (D-1)/h*(r-1)+1
  3 ≤ j → Odd j → 1 < D → 0 < h → h ∣ D-1 → r.Prime → Odd r →
    (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) →
    t^2*V < (A*k+2)^(2^(k*2)) →
    (∀ d, d ∣ sigma 1 (t^2*V) → d%8=1 ∨ d%8=7) → V ≠ r^2

/-- Exclude the recovered fourth and higher even powers. -/
def H2 : Prop := ∀ t : ℕ, 1 < t → Odd t → 2 ≤ t.primeFactors.card →
  let k := t.primeFactors.card+1
  let S := sigma 1 (t^2)
  let j := Nat.log 2 (S/(S-t^2))
  let A := 2^j
  let B := A*t^2
  let D := B-(A-1)*S
  let r := B/D
  let h := B-D*r
  let V := (D-1)/h*(r-1)+1
  let b := Nat.log r V
  3 ≤ j → Odd j → 1 < D → 0 < h → h ∣ D-1 → r.Prime → Odd r →
    (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) →
    t^2*V < (A*k+2)^(2^(k*2)) →
    (∀ d, d ∣ sigma 1 (t^2*V) → d%8=1 ∨ d%8=7) → 4 ≤ b → Even b → V ≠ r^b

theorem main : H1 → H2 → OMA.R_oeis_a377879_R1.H2 := by
  intro h1 h2 a m ha ho hm _ h
  have he := normalize_target hm h
  have hcard := support_three ha hm ho he
  let q := 2^(2*a+1)-1
  have hq : q+1 = 2^(2*a+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hqo : Odd q := by rw [Nat.odd_iff];rw [pow_succ] at hq;omega
  have eq : q*sigma 1 (m^2)+1 = (q+1)*m^2 := by rw [hq];exact he
  have hbnd := finite_support hqo (by positivity : 0 < m^2) ho.pow eq
  obtain ⟨t,r,b,ht,hto,hr,hro,hb,hbe,hco,hx,hpr⟩ := take_last (by omega : 1 < m) ho
  obtain ⟨_,_,hct,hcm⟩ := unpack hr hb hco ht hx
  rw [hcm,hct,hx] at hbnd
  have hf : ∀ d, d ∣ sigma 1 (t^2*r^b) → d%8=1 ∨ d%8=7 := by
    rw [← hx]; exact fun _ hd => sigma_divisor_filter he hd
  rw [hx,isMultiplicative_sigma.map_mul_of_coprime hco,sigma_one_apply_prime_pow hr,
    ← mul_assoc,← mul_assoc] at eq
  obtain ⟨hAB,hD,hh,_,hquo,hdiv,hv⟩ := recover_largest hqo hr.two_le hro hb eq
  have ht1 : 1 < t := by
    by_contra! h'
    simp [show t=1 by omega] at hD
  have hl := select_power (one_lt_pow₀ ht1 (by decide : 2 ≠ 0)) hpr hAB hh hq
  have hj : Odd (2*a+1) := ⟨a,rfl⟩
  by_cases hb2 : b=2
  · have test := h1 t ht1 hto (by omega)
    dsimp only at test
    rw [hl,← hq,Nat.add_sub_cancel,hquo,← hv] at test
    exact test (by omega) hj hD hh ⟨_,hdiv⟩ hr hro hpr hbnd hf (by rw [hb2])
  · have test := h2 t ht1 hto (by omega)
    dsimp only at test
    rw [hl,← hq,Nat.add_sub_cancel,hquo,← hv,Nat.log_pow hr.one_lt] at test
    exact test (by omega) hj hD hh ⟨_,hdiv⟩ hr hro hpr hbnd hf
      (by rw [Nat.even_iff] at hbe;omega) hbe rfl

end OMA.R_oeis_a377879_R1_H2_R1

