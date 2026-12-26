import OMAStatements.S_oeis_a394263

-- Credit: @StarrySky123123
/-
# Decimal prefixes of π. An equal-pair bound and two moment tests

Source: Pontus von Brömssen, https://oeis.org/A394263, March 14, 2026.
The statement by Sudharsan Rajendiran includes the leading digit 3.

The first hypothesis counts matching ordered pairs within disjoint blocks.
Cauchy-Schwarz bounds the squared distance for the concatenated prefix by
1/h. This gives a sufficient condition for arbitrarily close proportions.
It need only hold at arbitrarily large block lengths, with at least h
blocks of length h in the run.

Uniformity would force a length 10*q, a prefix divisible by nine, a
digit sum of 45*q and a sum of squared digits of 285*q. Once these
moments are known, the counts of digits 0 through 6 determine the last
three by a nonsingular system. Thus the second hypothesis tests just
seven counts and only on prefixes that survive all the preliminary tests.

Unconditionally, the required second moment fails at every multiple
of ten through 163840. Four kernel certificates compute the relevant
decimal digits from π and verify all 16384 comparisons. A binary tree
of bit masks records all possible prefix scores at once. The shift for
each subtree accounts for the other subtree’s contribution.

Previous work by @i-qedaudit verified the exact minimum through 131072
digits. We use that work's paired Taylor sums, binary splitting and digit
extraction, with the new square-moment mask in place of a frequency scan.
Source: https://github.com/i-qedaudit/open-math-agents/blob/d301232c03ce80f8d3ac805aa58fa3ac04473887/research/PiPrefixCertificate.lean
The alternating-series estimate is credited separately below.
-/

namespace OMA.R_oeis_a394263_R2

open OMA.S_oeis_a394263 Finset Real Filter
open scoped Topology BigOperators

/-- For arbitrarily large block lengths h, some initial run of at least h blocks has
at most h*(h+10)/10 ordered equal-digit pairs per block on average.
The pairs include the diagonal. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ h b : ℕ, L < h ∧ h ≤ b ∧
    10 * (∑ r ∈ range b, ∑ d ∈ range 10,
      ((range h).filter fun i => piDigit (r*h+i) = d).card ^ 2) ≤ b*h*(h+10)

/-- Among long prefixes that pass the congruence and both moment tests,
at least one of the digits 0 through 6 has the wrong count. -/
def H2 : Prop :=
  ∀ q : ℕ, 163840 < 10*q →
    9 ∣ (⌊Real.pi * (10:ℝ)^(10*q-1)⌋).toNat →
    (∑ i ∈ range (10*q), piDigit i) = 45*q →
    (∑ i ∈ range (10*q), piDigit i ^ 2) = 285*q →
      ∃ d ∈ range 7, freq (10*q) d ≠ q


theorem digit_limit (i : ℕ) : piDigit i < 10 := Nat.mod_lt _ (by decide)

private theorem weighted_counts (k : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range k, f (piDigit j)) = ∑ d ∈ range 10, freq k d * f d := by
  have term (d : ℕ) : freq k d * f d =
      ∑ j ∈ range k, if piDigit j = d then f d else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    rfl
  simp_rw [term]
  rw [sum_comm]
  simp [digit_limit]

private theorem total_counts (k : ℕ) : ∑ d ∈ range 10, freq k d = k := by
  simpa using (weighted_counts k (fun _ => 1)).symm

private theorem uniform_moments {k q : ℕ} (h : ∀ d ∈ range 10, freq k d = q) :
    (∑ i ∈ range k, piDigit i) = 45*q ∧
    (∑ i ∈ range k, piDigit i ^ 2) = 285*q := by
  have moment (f : ℕ → ℕ) :
      (∑ i ∈ range k, f (piDigit i)) = (∑ d ∈ range 10, f d) * q := by
    rw [weighted_counts, sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [h d hd, mul_comm]
  have h₁ := moment (fun d => d)
  have h₂ := moment (fun d => d^2)
  rw [show (∑ d ∈ range 10, d) = 45 by decide] at h₁
  rw [show (∑ d ∈ range 10, d^2) = 285 by decide] at h₂
  exact ⟨h₁, h₂⟩

-- Digit extraction via natural floors follows @i-qedaudit.
-- Source: https://github.com/i-qedaudit/open-math-agents/blob/d301232c03ce80f8d3ac805aa58fa3ac04473887/research/PiPrefixCertificate.lean
private theorem digit_formula {j i : ℕ} (h : i ≤ j) :
    piDigit i = ⌊π * (10:ℝ)^j⌋₊ / 10^(j-i) % 10 := by
  have split : (10:ℝ)^j = (10:ℝ)^i * 10^(j-i) := by rw [← pow_add, Nat.add_sub_of_le h]
  have scale : π * (10:ℝ)^j / ((10^(j-i):ℕ):ℝ) = π * (10:ℝ)^i := by
    push_cast
    rw [split]
    field_simp
  rw [piDigit, Int.floor_toNat, ← Nat.floor_div_natCast, scale]

private theorem prefix_mod (k : ℕ) :
    (⌊π * (10:ℝ)^k⌋).toNat % 9 = (∑ j ∈ range (k+1), piDigit j) % 9 := by
  induction k with
  | zero =>
    have floor : ⌊π⌋ = 3 := Int.floor_eq_iff.mpr ⟨by norm_num; exact pi_gt_three.le,
      by norm_num; exact pi_lt_four⟩
    norm_num [piDigit, floor]
    decide
  | succ k ih =>
    rw [sum_range_succ, piDigit]
    have div : (⌊π * (10:ℝ)^(k+1)⌋).toNat / 10 = (⌊π * (10:ℝ)^k⌋).toNat := by
      rw [Int.floor_toNat, Int.floor_toNat, ← Nat.floor_div_natCast]
      push_cast
      rw [pow_succ]
      congr 1
      field_simp
    have := Nat.div_add_mod (⌊π * (10:ℝ)^(k+1)⌋).toNat 10
    omega

private theorem block_count (b h d : ℕ) :
    freq (b*h) d = ∑ r ∈ range b,
      ((range h).filter fun i => piDigit (r*h+i) = d).card := by
  simp only [freq, Finset.card_filter]
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem distance_identity (k : ℕ) (hk : 0 < k) :
    10 * (k:ℝ)^2 * dist2 k + (k:ℝ)^2 =
      10 * ∑ d ∈ range 10, (freq k d : ℝ)^2 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have term (x : ℝ) : 10 * (k:ℝ)^2 * (x/k - 1/10)^2 =
      10*x^2 - 2*k*x + (k:ℝ)^2/10 := by
    field_simp
    ring
  have total : ∑ d ∈ range 10, (freq k d : ℝ) = k := by
    exact_mod_cast total_counts k
  rw [dist2, mul_sum]
  simp_rw [term]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, total, sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-- The within-block pair count gives a quantitative bound for the
concatenation even if the blocks themselves have different digit biases. -/
theorem block_distance {b h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b)
    (pairs : 10 * (∑ r ∈ range b, ∑ d ∈ range 10,
      ((range h).filter fun i => piDigit (r*h+i) = d).card ^ 2) ≤ b*h*(h+10)) :
    dist2 (b*h) ≤ 1 / (h:ℝ) := by
  let c (r d : ℕ) := ((range h).filter fun i => piDigit (r*h+i) = d).card
  have cs (d : ℕ) : freq (b*h) d ^ 2 ≤ b * ∑ r ∈ range b, c r d ^ 2 := by
    rw [block_count]
    simpa [c] using sum_mul_sq_le_sq_mul_sq (range b) (fun _ => (1:ℕ)) (fun r => c r d)
  have full : (∑ d ∈ range 10, freq (b*h) d ^ 2) ≤
      b * ∑ r ∈ range b, ∑ d ∈ range 10, c r d ^ 2 := by
    rw [sum_comm (s := range b), mul_sum]
    exact sum_le_sum (fun d _ => cs d)
  have upper : 10 * (∑ d ∈ range 10, freq (b*h) d ^ 2) ≤ b * (b*h*(h+10)) := by
    apply (Nat.mul_le_mul_left 10 full).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left b pairs
  have ur : 10 * (∑ d ∈ range 10, (freq (b*h) d : ℝ)^2) ≤
      (b:ℝ) * (b*h*(h+10)) := by exact_mod_cast upper
  have eq := distance_identity (b*h) (by exact Nat.mul_pos (by omega) (by omega))
  push_cast at eq
  have bh : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  apply (le_div_iff₀ hp).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < 10*(b:ℝ)^2*h by positivity)).mp
  linarith only [eq, ur]

private theorem arbitrarily_close (h₁ : H1) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ dist2 k < ε := by
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hε
  obtain ⟨h, b, hl, hb, hp⟩ := h₁ a
  refine ⟨b*h, Nat.mul_pos (by omega) (by omega), (block_distance (by omega) hb hp).trans_lt ?_⟩
  have hs : (a:ℝ)+1 ≤ h := by exact_mod_cast (show a+1 ≤ h by omega)
  exact (one_div_le_one_div_of_le (by positivity) hs).trans_lt ha

-- The nonnegative-summand argument also appears in @josephabickel's reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/658df74eb65c70aee5e6642e572fda0a43019d40/reductions/oeis-a394263.R1.H2.R1.lean (via LTS Wiki)
private theorem uniform_of_zero {k : ℕ} (hk : 1 ≤ k) (hz : dist2 k = 0) :
    ∀ d ∈ range 10, 10 * freq k d = k := by
  have nonneg : ∀ d ∈ range 10, 0 ≤ ((freq k d : ℝ) / k - 1 / 10) ^ 2 :=
    fun _ _ => sq_nonneg _
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  intro d hd
  have term := (sum_eq_zero_iff_of_nonneg nonneg).mp hz d hd
  have h : (freq k d : ℝ) * 10 = (k:ℝ) := by
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp term)
    rw [div_eq_div_iff pos.ne' (by norm_num : (10:ℝ) ≠ 0)] at e
    simpa using e
  rw [mul_comm]
  exact_mod_cast h

/-- Once the first seven frequencies and the first two moments are fixed,
the total, first and second moment equations determine the remaining three. -/
private theorem last_three {q : ℕ}
    (a : (∑ i ∈ range (10*q), piDigit i) = 45*q)
    (b : (∑ i ∈ range (10*q), piDigit i ^ 2) = 285*q)
    (seven : ∀ d ∈ range 7, freq (10*q) d = q) :
    ∀ d ∈ range 10, freq (10*q) d = q := by
  let k := 10*q
  have total := total_counts k
  have first : (∑ d ∈ range 10, freq k d * d) = 45*q :=
    (weighted_counts k (fun d => d)).symm.trans a
  have second : (∑ d ∈ range 10, freq k d * d^2) = 285*q :=
    (weighted_counts k (fun d => d^2)).symm.trans b
  have h₀ : freq k 0 = q := seven 0 (by decide)
  have h₁ : freq k 1 = q := seven 1 (by decide)
  have h₂ : freq k 2 = q := seven 2 (by decide)
  have h₃ : freq k 3 = q := seven 3 (by decide)
  have h₄ : freq k 4 = q := seven 4 (by decide)
  have h₅ : freq k 5 = q := seven 5 (by decide)
  have h₆ : freq k 6 = q := seven 6 (by decide)
  norm_num [sum_range_succ, h₀, h₁, h₂, h₃, h₄, h₅, h₆] at total first second
  intro d hd
  rw [mem_range] at hd
  rcases (show d < 7 ∨ d = 7 ∨ d = 8 ∨ d = 9 by omega) with h | rfl | rfl | rfl
  · exact seven _ (mem_range.mpr h)
  · change freq k 7 = q
    omega
  · change freq k 8 = q
    omega
  · change freq k 9 = q
    omega

theorem h2_of_nonuniform (h : ∀ k, 1 ≤ k → dist2 k ≠ 0) : H2 := by
  intro q hq _ a b
  by_contra! seven
  have counts := last_three a b seven
  apply h (10*q) (by omega)
  unfold dist2
  refine sum_eq_zero fun d hd => ?_
  rw [counts d hd]
  have pos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  push_cast
  have eq : (q:ℝ) / (10 * q) = 1/10 := by field_simp
  rw [eq, sub_self]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dcb1630b43f967be659e5d3fef12f8a9bd9820f4/reductions/OeisA11545.conjecture2.R1.lean (via LTS Wiki)
-- The following alternating-series estimate is from @Deldor14's first reduction.
private theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1))) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2*k+1), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1)) := by
  let f (i : ℕ) := x^(2*i+1) / (2*i+1 : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1.le (by omega)) (by positivity)
      (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hsum := (Real.hasSum_arctan (x:=x) (by simp [Real.norm_eq_abs,abs_of_nonneg hx,hx1])).tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 (arctan x)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc] using hsum
  exact ⟨hanti.alternating_series_le_tendsto hlim k, hanti.tendsto_le_alternating_series hlim k⟩

-- Block numerators follow the paired arctangent expansion of @i-qedaudit.
-- Source: https://github.com/i-qedaudit/open-math-agents/blob/d301232c03ce80f8d3ac805aa58fa3ac04473887/research/PiPrefixCertificate.lean
private theorem paired_bounds {b : ℕ} (hb : 2 ≤ b)
    (block : ℕ → ℕ → ℕ × ℕ)
    (leaf : ∀ j, block 0 j = (b^2 * ((4*j+3)*b^2-(4*j+1)), (4*j+1)*(4*j+3)))
    (merge : ∀ h j, block (h+1) j =
      ((block h j).1 * b^(4*2^h) * (block h (j+2^h)).2 +
          (block h (j+2^h)).1 * (block h j).2, (block h j).2 * (block h (j+2^h)).2))
    (h B : ℕ) (small : B < b^(4*2^h + 1)) :
    let v := block h 0
    let z := B * v.1 / (b*b^(4*2^h)*v.2)
    (z:ℝ) ≤ B * Real.arctan (b:ℝ)⁻¹ ∧ B * Real.arctan (b:ℝ)⁻¹ < (z:ℝ) + 2 := by
  have bp : 0 < b := by omega
  have br : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have denPos (t j : ℕ) : 0 < (block t j).2 := by
    induction t generalizing j with
    | zero => rw [leaf]; exact Nat.mul_pos (by omega) (by omega)
    | succ t ih =>
      rw [merge]
      exact Nat.mul_pos (ih j) (ih (j+2^t))
  let s := fun (m : ℕ) => ∑ i ∈ range (2*m),
    (-1:ℝ)^i * ((1 / (b:ℝ))^(2*i+1) / (2*i+1))
  have step (j : ℕ) : s (j+1) - s j =
      (1 / (b:ℝ))^(4*j+1) / (4*j+1) - (1 / (b:ℝ))^(4*j+3) / (4*j+3) := by
    dsimp only [s]
    rw [show 2*(j+1)=2*j+1+1 by omega, sum_range_succ, sum_range_succ,
      show 2*(2*j)+1=4*j+1 by omega, show 2*(2*j+1)+1=4*j+3 by omega]
    simp only [pow_succ (-1:ℝ) (2*j), pow_mul (-1:ℝ), neg_one_sq, one_pow]
    push_cast
    ring
  have value (t j : ℕ) : s (j + 2^t) - s j =
      ((block t j).1:ℝ) / ((b:ℝ)^(4*j+1) * b^(4*2^t) * ((block t j).2:ℝ)) := by
    induction t generalizing j with
    | zero =>
      rw [pow_zero, step, leaf]
      have le : 4*j+1 ≤ (4*j+3)*b^2 :=
        (show 4*j+1 ≤ 4*j+3 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos bp))
      simp only [Nat.cast_mul, Nat.cast_sub le, div_pow, one_pow]
      rw [show 4*j+3=(4*j+1)+2 by omega, pow_add]
      push_cast
      field_simp
      ring
    | succ t ih =>
      let n := 2^t
      have hl := ih j
      have hr := ih (j+n)
      have scale : (b:ℝ)^(4*(j+n)+1)=(b:ℝ)^(4*j+1)*b^(4*n) := by
        rw [← pow_add]; congr 1; omega
      have dbl : (b:ℝ)^(4*2^(t+1))=(b:ℝ)^(4*n)*b^(4*n) := by
        rw [← pow_add, pow_succ]; dsimp [n]; congr 1; omega
      rw [scale] at hr
      have split : j+2^(t+1)=j+n+2^t := by dsimp [n]; rw [pow_succ]; omega
      rw [split, show s (j+n+2^t)-s j = (s (j+n+2^t)-s (j+n))+(s (j+2^t)-s j) by
        dsimp [n]; ring, hr, hl, merge, dbl]
      have p : 0 < ((block t j).2:ℝ) := by exact_mod_cast denPos t j
      have r : 0 < ((block t (j+n)).2:ℝ) := by exact_mod_cast denPos t (j+n)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      dsimp only [n] at r ⊢
      field_simp
      ring

  let v := block h 0
  let den := b*b^(4*2^h)*v.2
  let z := B * v.1 / den
  have den_pos : 0 < den := Nat.mul_pos (Nat.mul_pos bp (pow_pos bp _)) (denPos h 0)
  have den_real : (0:ℝ) < den := by exact_mod_cast den_pos
  have low : (z:ℝ) ≤ ((B*v.1:ℕ):ℝ)/den :=
    (le_div_iff₀ den_real).mpr (by exact_mod_cast Nat.div_mul_le_self (B*v.1) den)
  have high : ((B*v.1:ℕ):ℝ)/den < (z:ℝ)+1 :=
    (div_lt_iff₀ den_real).mpr (by rw [mul_comm ((z:ℝ)+1)]; exact_mod_cast Nat.lt_mul_div_succ (B*v.1) den_pos)
  have base := value h 0
  have zero : s 0 = 0 := by simp [s]
  rw [zero, sub_zero, zero_add] at base
  have ratio : ((B*v.1:ℕ):ℝ)/den = (B:ℝ)*s (2^h) := by
    rw [base]
    dsimp only [den, v]
    push_cast
    norm_num
    ring
  rw [ratio] at low high
  obtain ⟨a₁,a₂⟩ := atan_bounds (x := 1/(b:ℝ)) (by positivity)
    ((div_lt_one (by positivity)).mpr br) (2^h)
  change s (2^h) ≤ _ at a₁
  rw [sum_range_succ, show (-1:ℝ)^(2*2^h) = 1 by simp [pow_mul], one_mul] at a₂
  have e : (1 / (b:ℝ))^(2*(2*2^h)+1) / (2*(((2*2^h):ℕ):ℝ)+1) ≤
      1/(b:ℝ)^(4*2^h+1) := by
    rw [show 2*(2*2^h)+1 = 4*2^h+1 by omega, div_pow, one_pow]
    apply div_le_self (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  have a₃ : Real.arctan (1/(b:ℝ)) ≤ s (2^h)+1/(b:ℝ)^(4*2^h+1) :=
    a₂.trans (add_le_add_right e _)
  have err : (B:ℝ) * (1 / (b:ℝ)^(4*2^h+1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast small.le
  rw [one_div] at a₁ a₃
  refine ⟨low.trans (mul_le_mul_of_nonneg_left a₁ (Nat.cast_nonneg _)), ?_⟩
  change (B:ℝ) * Real.arctan (b:ℝ)⁻¹ < (z:ℝ) + 2
  linarith only [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (α := ℝ) B), high, err]

private theorem floor_from_bounds {D B x y d : ℕ} (s : B = 10^(D+16))
    (hx : (x:ℝ) ≤ B*Real.arctan 5⁻¹ ∧ B*Real.arctan 5⁻¹ < (x:ℝ)+2)
    (hy : (y:ℝ) ≤ B*Real.arctan 239⁻¹ ∧ B*Real.arctan 239⁻¹ < (y:ℝ)+2)
    (lo : 4*y+8+10^16*d ≤ 16*x) (hi : 16*x+32 < 4*y+10^16*(d+1)) :
    ⌊π * (10:ℝ)^D⌋₊ = d := by
  have mach := congrArg (fun w : ℝ => (B:ℝ)*w) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have l : 4*(y:ℝ)+8+10^16*d ≤ 16*x := by exact_mod_cast lo
  have u : 16*(x:ℝ)+32 < 4*y+10^16*(d+1) := by exact_mod_cast hi
  have lower : (10:ℝ)^16*d ≤ π*B := by linarith only [mach, l, hx.1, hy.2]
  have upper : π*B < (10:ℝ)^16*(d+1) := by linarith only [mach, u, hx.2, hy.1]
  have exact_scale : π*B = (10:ℝ)^16*(π*10^D) := by
    rw [s]
    push_cast
    rw [pow_add]
    ring
  rw [exact_scale] at lower upper
  have pos : (0:ℝ) < 10^16 := by positivity
  exact (Nat.floor_eq_iff (by positivity)).mpr
    ⟨(mul_le_mul_iff_right₀ pos).mp lower, (mul_lt_mul_iff_right₀ pos).mp upper⟩

/-- The leaf reads exactly ten low digits, including any leading zeros. -/
private theorem squares_at {a p w : ℕ}
    (ok : ∀ i < w, piDigit (a+i) = p / 10^(w-1-i) % 10) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ recSum z => (z % 10)^2 + recSum (z/10)) w p =
    ∑ i ∈ range w, piDigit (a+i)^2 := by
  induction w generalizing p with
  | zero => exact (sum_range_zero _).symm
  | succ w ih =>
    have tail (i : ℕ) (hi : i < w) :
        piDigit (a+i) = p/10 / 10^(w-1-i) % 10 := by
      rw [ok i (by omega), Nat.div_div_eq_div_mul, ← pow_succ',
        show w-1-i+1=w+1-1-i by omega]
    have last : piDigit (a+w) = p % 10 := by simpa using ok w (by omega)
    rw [sum_range_succ, last, Nat.add_comm _ ((p%10)^2)]
    exact congrArg ((p%10)^2 + ·) (ih tail)

-- Source: https://github.com/i-qedaudit/open-math-agents/blob/d301232c03ce80f8d3ac805aa58fa3ac04473887/research/PiPrefixCertificate.lean
/-- Both halves inherit the appropriate digit indices. These floor identities
adapt the left and right slice calculations of @i-qedaudit. -/
private theorem halve {p a w : ℕ}
    (ok : ∀ i < w+w, piDigit (a+i) = p / 10^(w+w-1-i) % 10) :
    (∀ i < w, piDigit (a+i) = p / 10^w / 10^(w-1-i) % 10) ∧
    ∀ i < w, piDigit (a+w+i) = p % 10^w / 10^(w-1-i) % 10 := by
  constructor
  · intro i hi
    rw [Nat.div_div_eq_div_mul, ← pow_add, show w+(w-1-i)=w+w-1-i by omega]
    exact ok i (by omega)
  · intro i hi
    have dvd : 10^(w-1-i)*10 ∣ (10:ℕ)^w := by
      rw [← pow_succ]
      exact pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,
      Nat.mod_mul_right_div_self, Nat.add_assoc]
    have r := ok (w+i) (by omega)
    rwa [show w+w-1-(w+i)=w-1-i by omega] at r

private theorem shift_mark {x i : ℕ} (h : x.testBit i = true) (s : ℕ) :
    (x <<< s).testBit (i+s) = true := by
  rw [Nat.testBit_shiftLeft]
  simp [h]

/-- A node stores a sum of squares and a mask. For a prefix ending after
j ten-digit groups it marks the prefix score plus 285 for each unused group.
Concatenation only shifts both masks and takes their bitwise union. -/
private theorem masks_sound (mask : ℕ → ℕ → ℕ × ℕ)
    (leaf : ∀ p, let s := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ f z => (z % 10)^2 + f (z/10)) 10 p
      mask 0 p = (s, 1 <<< s))
    (merge : ∀ h p, let l := mask h (p / 10^(10*2^h))
      let r := mask h (p % 10^(10*2^h))
      mask (h+1) p = (l.1+r.1, (l.2 <<< (285*2^h)) ||| (r.2 <<< l.1)))
    (h a p : ℕ)
    (ok : ∀ i < 10*2^h, piDigit (a+i) = p / 10^(10*2^h-1-i) % 10) :
    (mask h p).1 = (∑ i ∈ range (10*2^h), piDigit (a+i)^2) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2^h →
        (mask h p).2.testBit
          ((∑ i ∈ range (10*j), piDigit (a+i)^2) + 285*(2^h-j)) = true := by
  induction h generalizing a p with
  | zero =>
    rw [leaf, pow_zero, mul_one]
    have e := squares_at (a := a) (p := p) (w := 10) (by simpa using ok)
    constructor
    · exact e
    · intro j h₁ h₂
      have : j = 1 := by omega
      subst j
      simp only [e, mul_one, Nat.sub_self, mul_zero, add_zero]
      rw [Nat.testBit_shiftLeft]
      simp
  | succ h ih =>
    let w := 10*2^h
    let l := mask h (p / 10^w)
    let r := mask h (p % 10^w)
    have len : 10*2^(h+1) = w+w := by dsimp [w]; rw [pow_succ]; omega
    rw [len] at ok
    obtain ⟨left, right⟩ := halve ok
    obtain ⟨le, lm⟩ := ih a (p/10^w) left
    obtain ⟨re, rm⟩ := ih (a+w) (p%10^w) right
    have concat (n : ℕ) : (∑ i ∈ range (w+n), piDigit (a+i)^2) =
        l.1 + ∑ i ∈ range n, piDigit (a+w+i)^2 := by
      rw [sum_range_add]
      change l.1 = _ at le
      rw [le]
      simp_rw [Nat.add_assoc]
      rfl
    rw [merge, len]
    constructor
    · change l.1 + r.1 = _
      rw [concat]
      exact congrArg (l.1 + ·) re
    · intro j h₁ h₂
      change ((l.2 <<< (285*2^h)) ||| (r.2 <<< l.1)).testBit _ = true
      rw [Nat.testBit_or]
      by_cases hj : j ≤ 2^h
      · have mark := shift_mark (lm j h₁ hj) (285*2^h)
        have shift : 285*(2^(h+1)-j) = 285*(2^h-j)+285*2^h := by rw [pow_succ]; omega
        rw [shift, ← Nat.add_assoc, mark]
        rfl
      · let t := j - 2^h
        rw [pow_succ] at h₂
        have mark := shift_mark (rm t (by dsimp [t]; omega) (by dsimp [t]; omega)) l.1
        have shift : 2^(h+1)-j = 2^h-t := by dsimp [t]; rw [pow_succ]; omega
        have cut : 10*j = w+10*t := by dsimp [w, t]; omega
        rw [cut, concat, shift, Nat.add_assoc, Nat.add_comm l.1, mark, Bool.or_true]

/- Each segment starts after 10*a digits. Its two self-checks determine
the new sum of digit squares and exclude every intervening balanced
second moment. No decimal digits or frequency tables are inputs. -/
set_option maxHeartbeats 1600000 in
private theorem extend_segment (a h h₅ h₂₃₉ start stop : ℕ)
    (initial : (∑ i ∈ range (10*a), piDigit i ^ 2) = start)
    (certificate :
      let block := fun (b : ℕ) =>
        Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
          (fun j => (b^2 * ((4*j+3)*b^2-(4*j+1)), (4*j+1)*(4*j+3)))
          (fun h prev j =>
            let l := prev j
            let r := prev (j + 2^h)
            (l.1 * b^(4*2^h) * r.2 + r.1*l.2, l.2*r.2))
      let scale := 10^(10*(a+2^h)+15)
      let eval := fun (b h : ℕ) =>
        let t := block b h 0
        scale * t.1 / (b*b^(4*2^h)*t.2)
      let p := 16 * eval 5 h₅
      let q := 4 * eval 239 h₂₃₉
      let d := (p-q)/10^16
      let squares := Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 0) (fun _ recSum p => (p % 10)^2 + recSum (p/10)) 10
      let masks := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
        (fun p => (squares p, 1 <<< squares p))
        (fun h prev p =>
          let u := prev (p / 10^(10*2^h))
          let v := prev (p % 10^(10*2^h))
          (u.1+v.1, (u.2 <<< (285*2^h)) ||| (v.2 <<< u.1)))
      scale < 5^(4*2^h₅+1) ∧ scale < 239^(4*2^h₂₃₉+1) ∧
        q+8+10^16*d ≤ p ∧ p+32 < q+10^16*(d+1) ∧
        (masks h d).1 + start = stop ∧
        (masks h d).2.testBit (285*(a+2^h)-start) = false) :
    (∑ i ∈ range (10*(a+2^h)), piDigit i ^ 2) = stop ∧
    ∀ n : ℕ, a < n → n ≤ a+2^h → (∑ i ∈ range (10*n), piDigit i ^ 2) ≠ 285*n := by
  let block := fun (b : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
      (fun j => (b^2 * ((4*j+3)*b^2-(4*j+1)), (4*j+1)*(4*j+3)))
      (fun h prev j =>
        let l := prev j
        let r := prev (j + 2^h)
        (l.1 * b^(4*2^h) * r.2 + r.1*l.2, l.2*r.2))
  let scale := 10^(10*(a+2^h)+15)
  let eval := fun (b h : ℕ) =>
    let t := block b h 0
    scale * t.1 / (b*b^(4*2^h)*t.2)
  let p := 16 * eval 5 h₅
  let q := 4 * eval 239 h₂₃₉
  let d := (p-q)/10^16
  let squares := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 0) (fun _ recSum p => (p % 10)^2 + recSum (p/10)) 10
  let masks := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun p => (squares p, 1 <<< squares p))
    (fun h prev p =>
      let u := prev (p / 10^(10*2^h))
      let v := prev (p % 10^(10*2^h))
      (u.1+v.1, (u.2 <<< (285*2^h)) ||| (v.2 <<< u.1)))
  change scale < 5^(4*2^h₅+1) ∧ scale < 239^(4*2^h₂₃₉+1) ∧
    q+8+10^16*d ≤ p ∧ p+32 < q+10^16*(d+1) ∧
    (masks h d).1 + start = stop ∧
    (masks h d).2.testBit (285*(a+2^h)-start) = false at certificate
  obtain ⟨small5, small239, lo, hi, total, missing⟩ := certificate
  have b5 := paired_bounds (b := 5) (by decide) (block 5)
    (fun j => rfl) (fun t j => rfl) h₅ scale small5
  have b239 := paired_bounds (b := 239) (by decide) (block 239)
    (fun j => rfl) (fun t j => rfl) h₂₃₉ scale small239
  have hp : 0 < 2^h := Nat.pow_pos (by decide)
  have size : scale = 10^((10*(a+2^h)-1)+16) := by
    dsimp only [scale]
    congr 1
    omega
  have whole : ⌊π * (10:ℝ)^(10*(a+2^h)-1)⌋₊ = d :=
    floor_from_bounds (x := eval 5 h₅) (y := eval 239 h₂₃₉) size b5 b239 lo hi
  have agree (i : ℕ) (hᵢ : i < 10*2^h) :
      piDigit (10*a+i) = d / 10^(10*2^h-1-i) % 10 := by
    rw [digit_formula (j := 10*(a+2^h)-1) (by omega), whole,
      show 10*(a+2^h)-1-(10*a+i)=10*2^h-1-i by omega]
  obtain ⟨sum_eq, marked⟩ := masks_sound masks (fun z => rfl) (fun t z => rfl) h (10*a) d agree
  have append (j : ℕ) :
      (∑ i ∈ range (10*(a+j)), piDigit i^2) =
        start + ∑ i ∈ range (10*j), piDigit (10*a+i)^2 := by
    rw [Nat.mul_add, sum_range_add, initial]
  constructor
  · rw [append, ← sum_eq, Nat.add_comm]
    exact total
  · intro n hn hn' e
    let j := n-a
    have pos : 1 ≤ j := by dsimp [j]; omega
    have le : j ≤ 2^h := by dsimp [j]; omega
    have eq : a+j=n := by dsimp [j]; omega
    have count := append j
    rw [eq, e] at count
    have bit := marked j pos le
    have index : (∑ i ∈ range (10*j), piDigit (10*a+i)^2) + 285*(2^h-j) =
        285*(a+2^h)-start := by omega
    rw [index, missing] at bit
    contradiction

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 100000 in
private theorem interval0 :
    (∑ i ∈ range 40960, piDigit i ^ 2) = 1171530 ∧
    ∀ n : ℕ, 0 < n → n ≤ 4096 → (∑ i ∈ range (10*n), piDigit i ^ 2) ≠ 285*n :=
  extend_segment 0 12 14 13 0 1171530 (by simp) (by decide +kernel)

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 100000 in
private theorem interval1 :
    (∑ i ∈ range 81920, piDigit i ^ 2) = 2330235 ∧
    ∀ n : ℕ, 4096 < n → n ≤ 8192 → (∑ i ∈ range (10*n), piDigit i ^ 2) ≠ 285*n :=
  extend_segment 4096 12 15 14 1171530 2330235 interval0.1 (by decide +kernel)

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 100000 in
private theorem interval2 :
    (∑ i ∈ range 122880, piDigit i ^ 2) = 3493938 ∧
    ∀ n : ℕ, 8192 < n → n ≤ 12288 → (∑ i ∈ range (10*n), piDigit i ^ 2) ≠ 285*n :=
  extend_segment 8192 12 16 14 2330235 3493938 interval1.1 (by decide +kernel)

set_option maxHeartbeats 160000000 in
set_option maxRecDepth 100000 in
private theorem interval3 :
    (∑ i ∈ range 163840, piDigit i ^ 2) = 4654654 ∧
    ∀ n : ℕ, 12288 < n → n ≤ 16384 → (∑ i ∈ range (10*n), piDigit i ^ 2) ≠ 285*n :=
  extend_segment 12288 12 16 15 3493938 4654654 interval2.1 (by decide +kernel)

theorem square_sum_prefix {q : ℕ} (pos : 0 < q) (bound : q ≤ 16384) :
    (∑ i ∈ range (10*q), piDigit i ^ 2) ≠ 285*q := by
  by_cases ha : q ≤ 4096
  · exact interval0.2 q pos ha
  by_cases hb : q ≤ 8192
  · exact interval1.2 q (by omega) hb
  by_cases hc : q ≤ 12288
  · exact interval2.2 q (by omega) hc
  exact interval3.2 q (by omega) bound

private theorem zero_tests {k : ℕ} (hk : 1 ≤ k) (h : dist2 k = 0) :
    ∃ q : ℕ, k = 10*q ∧ (∀ i ∈ range 10, freq k i = q) ∧
      9 ∣ (⌊π * (10:ℝ)^(k-1)⌋).toNat ∧
      (∑ i ∈ range k, piDigit i) = 45*q ∧ (∑ i ∈ range k, piDigit i^2) = 285*q := by
  have hu := uniform_of_zero hk h
  let q := freq k 0
  have eq : 10*q = k := hu 0 (by decide)
  have exact_counts (d : ℕ) (hd : d ∈ range 10) : freq k d = q := by
    have hd' := hu d hd
    omega
  have moments := uniform_moments exact_counts
  refine ⟨q, eq.symm, exact_counts, ?_, moments⟩
  rw [Nat.dvd_iff_mod_eq_zero, prefix_mod, Nat.sub_add_cancel hk, moments.1]
  omega

theorem finite_nonuniform {k : ℕ} (hk : 1 ≤ k) (hl : k ≤ 163840) : dist2 k ≠ 0 := by
  intro hz
  obtain ⟨q, eq, _, _, _, sq⟩ := zero_tests hk hz
  rw [eq] at sq
  exact square_sum_prefix (by omega) (by omega) sq

private theorem never_equal (h₂ : H2) (k : ℕ) (hk : 1 ≤ k) : dist2 k ≠ 0 := by
  by_cases early : k ≤ 163840
  · exact finite_nonuniform hk early
  intro hz
  obtain ⟨q, rfl, uniform, div, mean, moment⟩ := zero_tests hk hz
  obtain ⟨d, hd, ne⟩ := h₂ q (by omega) div mean moment
  exact ne (uniform d (mem_range.mpr ((mem_range.mp hd).trans (by decide))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394263.main := by
  intro h₁ h₂
  exact ⟨arbitrarily_close h₁, never_equal h₂⟩

end OMA.R_oeis_a394263_R2
