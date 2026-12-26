import FormalConjectures.OEIS.«219023»

-- Reduction OeisA219023.conjecture_4.R3 of Primes $p < n$ with $n^2 - n + p$ and $n^2 + n - p$ prime — conjecture 4
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_OeisA219023_conjecture_4_R3

open Finset ArithmeticFunction

/-
Use the squared normalized von Mangoldt weight w(m) = (Λ(m) / log m)².
This equals 1 on a prime, 1/k² on a kth power of a prime, and zero otherwise.

The marginal estimate below counts the two shifts separately, without asking
that they succeed for the same p. The correlation estimate asks for at least
one fourteenth of the mass predicted by independence. It gives no positive
lower bound by itself if either marginal is zero.

Why the square? For p > n+1 the two shifts lie strictly between consecutive
squares. Each spurious contribution can be charged to an odd exponent k ≥ 3.
Across both intervals combined, at most one kth power occurs for each such k.
Thus the entire loss is at most 1/4, by a telescoping estimate. The excluded
endpoint p = n+1 has upper shift (n+1)² and cannot be a solution.
-/

/-- A lower bound on the product of two separate shifted-prime sums. -/
def H1 : Prop :=
  ∀ n : ℕ, 4517 < n →
    let P := (Ioo (n+1) (2*n)).filter Nat.Prime
    let w (m : ℕ) := (Λ m / Real.log m) ^ 2
    4 * (P.card : ℝ) < (∑ p ∈ P, w (n^2-n-p)) * (∑ p ∈ P, w (n^2+n+p))

/-- A one-sided relative correlation bound on the two shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 4517 < n →
    let P := (Ioo (n+1) (2*n)).filter Nat.Prime
    let w (m : ℕ) := (Λ m / Real.log m) ^ 2
    (∑ p ∈ P, w (n^2-n-p)) * (∑ p ∈ P, w (n^2+n+p)) ≤
      14 * (P.card : ℝ) * ∑ p ∈ P, w (n^2-n-p) * w (n^2+n+p)

theorem interval {n p m : ℕ} (hn : 515 < n) (hp : n + 1 < p ∧ p < 2*n)
    (hm : m = n^2-n-p ∨ m = n^2+n+p) :
    n^2 < m + 3*n ∧ m < n^2 + 3*n ∧ ∀ t : ℕ, m ≠ t^2 := by
  have hn2 : 3*n < n^2 := by nlinarith
  rcases hm with rfl | rfl
  · refine ⟨by omega, by omega, ?_⟩
    intro t ht
    have hx : t^2 + n + p = n^2 := by omega
    have hlt : t < n := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    by_cases he : t + 1 = n
    · subst n
      linarith only [hx, hp.1]
    have ht' : t ≤ n-2 := by omega
    have hsub : n-2+2 = n := by omega
    have hsq : (n-2+2)^2 = n^2 := by rw [hsub]
    linarith only [hx, hp.2, hn, hsub, hsq, Nat.pow_le_pow_left ht' 2]
  · refine ⟨by omega, by omega, ?_⟩
    intro t ht
    by_cases h : t ≤ n+1
    · linarith only [ht, hp.1, Nat.pow_le_pow_left h 2]
    · linarith only [ht, hp.2, Nat.pow_le_pow_left (show n+2 ≤ t by omega) 2]

/-- Distinct kth powers, k ≥ 3, cannot both be within 3n of n². -/
private theorem separated {n k x y : ℕ} (hn : 515 < n) (hk : 3 ≤ k)
    (hx : 0 < x) (hxy : x < y) (lo : n^2 < x^k + 3*n) (hi : y^k < n^2 + 3*n) :
    False := by
  have hx3 : x^3 < n^2 + 3*n :=
    lt_of_le_of_lt ((Nat.pow_le_pow_right hx hk).trans (Nat.pow_le_pow_left hxy.le k)) hi
  have h8 : 8*x < n := by
    by_contra! h
    linarith only [Nat.pow_le_pow_left h 3, hx3, hn,
      Nat.mul_le_mul_left n hn.le, Nat.mul_le_mul_left (n^2) hn.le]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [pow_succ x r] at lo
  rw [pow_succ y r] at hi
  have hr : 6*n < x^r := by
    by_contra! h
    linarith only [lo, Nat.mul_le_mul h h8.le, Nat.mul_le_mul_left n hn.le, hn]
  have hstep : x^r * (x+1) ≤ y^r * y :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le r) hxy
  linarith only [lo, hi, hstep, hr]

private theorem one_position {n k x y p q : ℕ} (hn : 515 < n) (hk : 3 ≤ k)
    (hp : n+1 < p ∧ p < 2*n) (hq : n+1 < q ∧ q < 2*n) (hx : 0 < x) (hy : 0 < y)
    (hx' : x^k = n^2-n-p ∨ x^k = n^2+n+p)
    (hy' : y^k = n^2-n-q ∨ y^k = n^2+n+q) : p = q := by
  obtain ⟨xl, xu, _⟩ := interval hn hp hx'
  obtain ⟨yl, yu, _⟩ := interval hn hq hy'
  rcases lt_trichotomy x y with h | rfl | h
  · exact (separated hn hk hx h xl yu).elim
  · have : 3*n < n^2 := by nlinarith
    omega
  · exact (separated hn hk hy h yl xu).elim

private theorem weight_le_one (m : ℕ) : (Λ m / Real.log m)^2 ≤ 1 := by
  have hl : 0 ≤ Real.log m := vonMangoldt_nonneg.trans vonMangoldt_le_log
  exact (sq_le_one_iff₀ (div_nonneg vonMangoldt_nonneg hl)).mpr
    (div_le_one_of_le₀ vonMangoldt_le_log hl)

private theorem charge {m : ℕ} (hs : ∀ t : ℕ, m ≠ t^2) (hc : ¬ m.Prime)
    (hw : (Λ m / Real.log m)^2 ≠ 0) :
    ∃ r q : ℕ, 0 < q ∧ q^(2*r+3) = m ∧ (Λ m / Real.log m)^2 = 1 / (2*(r:ℝ)+3)^2 := by
  have hne : Λ m ≠ 0 := by
    intro he
    exact hw (by simp [he])
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hne)
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hc (by simpa using hq)
  have hk2 : ¬ 2 ∣ k := by
    rintro ⟨b, hb⟩
    apply hs (q^b)
    rw [hb, Nat.mul_comm 2 b, pow_mul]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k = 2*r+3 := ⟨(k-3)/2, by omega⟩
  refine ⟨r, q, hq.pos, by rw [hr], ?_⟩
  rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hq,
    Nat.cast_pow, Real.log_pow, hr]
  have hqlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  push_cast
  field_simp

private theorem loss (S : Finset ℕ) : (∑ r ∈ S, 1 / (2*(r:ℝ)+3)^2) ≤ 1/4 := by
  let f (r : ℕ) : ℝ := 1 / (4 * ((r:ℝ) + 1))
  have hs : S ⊆ range (S.sup id + 1) := by
    intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le (show id r ≤ S.sup id from le_sup hr))
  calc
    _ ≤ ∑ r ∈ range (S.sup id + 1), 1 / (2*(r:ℝ)+3)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ ∑ r ∈ range (S.sup id + 1), (f r - f (r+1)) := by
      apply sum_le_sum
      intro i _
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith
    _ ≤ 1/4 := by
      rw [sum_range_sub']
      have h : 0 ≤ f (S.sup id + 1) := by unfold f; positivity
      have h0 : f 0 = 1 / 4 := by norm_num [f]
      linarith

/-- The total weight of the spurious terms is at most 1/4, uniformly in n
and even for an arbitrary subset of candidate positions. -/
theorem prime_power_error {n : ℕ} (hn : 515 < n) (P : Finset ℕ)
    (hP : ∀ p ∈ P, n+1 < p ∧ p < 2*n) :
    let w (m : ℕ) := (Λ m / Real.log m) ^ 2
    (∑ p ∈ P, w (n^2-n-p) * w (n^2+n+p)) ≤
      ((P.filter fun p => (n^2-n-p).Prime ∧ (n^2+n+p).Prime).card : ℝ) + 1/4 := by
  intro w
  let good (p : ℕ) := (n^2-n-p).Prime ∧ (n^2+n+p).Prime
  let F (p : ℕ) := w (n^2-n-p) * w (n^2+n+p)
  let B := P.filter fun p => ¬ good p
  let T := B.filter fun p => F p ≠ 0
  have hT (p : ℕ) (hp : p ∈ T) : n+1 < p ∧ p < 2*n :=
    hP p (mem_filter.mp (mem_filter.mp hp).1).1
  have tag (p : ℕ) (hp : p ∈ T) :
      ∃ r : ℕ, (∃ q : ℕ, 0 < q ∧ (q^(2*r+3) = n^2-n-p ∨ q^(2*r+3) = n^2+n+p)) ∧
        F p ≤ 1 / (2*(r:ℝ)+3)^2 := by
    obtain ⟨hpb, hne⟩ := mem_filter.mp hp
    have hbad := (mem_filter.mp hpb).2
    have ha : F p ≤ w (n^2-n-p) :=
      mul_le_of_le_one_right (sq_nonneg _) (weight_le_one _)
    have hb : F p ≤ w (n^2+n+p) :=
      mul_le_of_le_one_left (sq_nonneg _) (weight_le_one _)
    have hp0 : 0 < F p :=
      lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
    have hfail : ∃ m : ℕ, (m = n^2-n-p ∨ m = n^2+n+p) ∧ ¬ m.Prime ∧ F p ≤ w m := by
      by_cases hl : (n^2-n-p).Prime
      · exact ⟨_, Or.inr rfl, fun hr => hbad ⟨hl, hr⟩, hb⟩
      · exact ⟨_, Or.inl rfl, hl, ha⟩
    obtain ⟨m, hm, hc, hle⟩ := hfail
    obtain ⟨r, q, hq, heq, hweight⟩ :=
      charge (interval hn (hT p hp) hm).2.2 hc (hp0.trans_le hle).ne'
    refine ⟨r, ⟨q, hq, by rw [heq]; exact hm⟩, ?_⟩
    exact hle.trans_eq hweight
  choose! r hr cap using tag
  have hinj : Set.InjOn r T := by
    intro p hp q hq he
    obtain ⟨x, hx, hx'⟩ := hr p hp
    obtain ⟨y, hy, hy'⟩ := hr q hq
    rw [he] at hx'
    exact one_position hn (by omega) (hT p hp) (hT q hq) hx hy hx' hy'
  have err : (∑ p ∈ B, F p) ≤ 1/4 := by
    have hsum : (∑ p ∈ T, F p) = ∑ p ∈ B, F p := by
      refine sum_subset (filter_subset _ _) ?_
      intro p hp hpt
      by_contra h
      exact hpt (mem_filter.mpr ⟨hp, h⟩)
    rw [← hsum]
    have hh := loss (T.image r)
    rw [sum_image hinj] at hh
    exact (sum_le_sum cap).trans hh
  have hgood : (∑ p ∈ P.filter good, F p) ≤ ((P.filter good).card : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ P.filter good, (1:ℝ) := by
        refine sum_le_sum fun p _ => ?_
        exact le_trans (mul_le_of_le_one_right (sq_nonneg _) (weight_le_one _))
          (weight_le_one _)
      _ = _ := by simp
  change (∑ p ∈ P, F p) ≤ ((P.filter good).card : ℝ) + 1/4
  rw [← sum_filter_add_sum_filter_not P good F]
  exact add_le_add hgood err

/-- The ordinary integral count can be recovered exactly by rounding down.
This identity and the preceding error estimate are unconditional. -/
theorem prime_pair_count {n : ℕ} (hn : 515 < n) (P : Finset ℕ)
    (hP : ∀ p ∈ P, n+1 < p ∧ p < 2*n) :
    let w (m : ℕ) := (Λ m / Real.log m) ^ 2
    ⌊∑ p ∈ P, w (n^2-n-p) * w (n^2+n+p)⌋₊ =
      (P.filter fun p => (n^2-n-p).Prime ∧ (n^2+n+p).Prime).card := by
  intro w
  let F (p : ℕ) := w (n^2-n-p) * w (n^2+n+p)
  let W := P.filter fun p => (n^2-n-p).Prime ∧ (n^2+n+p).Prime
  have hprime (m : ℕ) (hm : m.Prime) : w m = 1 := by
    have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm.one_lt)
    simp [w, vonMangoldt_apply_prime hm, hl.ne']
  have hnonneg (p : ℕ) : 0 ≤ F p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (Nat.floor_eq_iff (sum_nonneg fun p _ => hnonneg p)).mpr ⟨?_, ?_⟩
  · calc
      (W.card : ℝ) = ∑ _p ∈ W, (1:ℝ) := by simp
      _ = ∑ p ∈ W, F p := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨hl, hr⟩ := (mem_filter.mp hp).2
        rw [show F p = w (n^2-n-p) * w (n^2+n+p) by rfl, hprime _ hl, hprime _ hr, one_mul]
      _ ≤ ∑ p ∈ P, F p := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun p _ _ => hnonneg p
  · exact lt_of_le_of_lt (prime_power_error hn P hP) (by linarith)

theorem main : H1 → H2 → type_of% @OeisA219023.conjecture_4 := by
  intro h1 h2 n hn
  let P := (Ioo (n+1) (2*n)).filter Nat.Prime
  let w (m : ℕ) := (Λ m / Real.log m) ^ 2
  let Z := ∑ p ∈ P, w (n^2-n-p) * w (n^2+n+p)
  have h : 4 * (P.card : ℝ) < 14 * (P.card : ℝ) * Z :=
    (h1 n hn).trans_le (h2 n hn)
  have hZ : 1 / 4 < Z := by
    by_contra! h'
    have hP : 0 ≤ (P.card : ℝ) := by positivity
    linarith only [h, hP, mul_le_mul_of_nonneg_left h' hP]
  let W := P.filter fun p => (n^2-n-p).Prime ∧ (n^2+n+p).Prime
  have hcount : Z ≤ (W.card : ℝ) + 1/4 :=
    prime_power_error (by omega : 515 < n) P (fun p hp => mem_Ioo.mp (mem_filter.mp hp).1)
  have hw : 0 < (W.card : ℝ) := by linarith
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < W.card by exact_mod_cast hw)
  obtain ⟨hmem, hab⟩ := mem_filter.mp hp
  obtain ⟨hi, hprime⟩ := mem_filter.mp hmem
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  exact ⟨p, hprime, by omega, hu, hab⟩

end OMA.R_OeisA219023_conjecture_4_R3
