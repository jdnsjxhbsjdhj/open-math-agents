import OMAReductions.R_oeis_a020665_R1_H1_R1

-- Reduction oeis-a020665.R1.H1.R1.H4.R1 of step oeis-a020665.R1.H1.R1.H4
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A020665

/-!
It suffices to study bases which are not proper powers, and only the
least significant 1 + floor(sqrt k) digits of their powers. The two
estimates below are open. They concern the distribution modulo five
and the imbalance within each residue class, respectively.

Neither statistic singles out a digit. Equal counts on {1,2,3,4,5} can
meet the first bound while omitting zero, and equal counts on {1,6}
can meet the second. Together they force EACH decimal digit to occupy
at least 1/200 of the window, by the sum of squares identity and
Cauchy-Schwarz on the other nine counts.

Suffix survival here does not need a bound on the witnessing exponent,
so that a witness r for b^q transfers directly to q*r for b.
-/

namespace OMA.R_oeis_a020665_R1_H1_R1_H4_R1

open Finset

/-- Bound the number of ordered pairs whose digits agree modulo five. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → (∀ c d : ℕ, 1 < d → b ≠ c ^ d) →
  b % 2 = 1 → b % 5 ≠ 0 → b % 100 ≠ 1 →
  (∀ d : ℕ, ∃ r : ℕ, ∀ j < d+2, 10^j ≤ b^r % (10^(j+1))) →
  ∃ K : ℕ, ∀ k ≥ K, 10 ≤ b^k % 100 →
    let w := (Nat.digits 10 (b^k)).take (Nat.sqrt k + 1)
    let c := fun i => (w.count i : ℤ)
    100 * (∑ i ∈ range 5, (c i + c (i+5))^2) ≤ 21 * (w.length : ℤ)^2

/-- Bound the squared differences in counts of digits five apart. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → (∀ c d : ℕ, 1 < d → b ≠ c ^ d) →
  b % 2 = 1 → b % 5 ≠ 0 → b % 100 ≠ 1 →
  (∀ d : ℕ, ∃ r : ℕ, ∀ j < d+2, 10^j ≤ b^r % (10^(j+1))) →
  ∃ K : ℕ, ∀ k ≥ K, 10 ≤ b^k % 100 →
    let w := (Nat.digits 10 (b^k)).take (Nat.sqrt k + 1)
    let c := fun i => (w.count i : ℤ)
    100 * (∑ i ∈ range 5, (c i - c (i+5))^2) ≤ (w.length : ℤ)^2

/-- A pair of quadratic tests forces all ten frequencies to be positive. -/
lemma frequency (c : ℕ → ℤ) (L : ℤ) (pos : 0 < L)
    (total : ∑ i ∈ range 10, c i = L)
    (hp : 100 * (∑ i ∈ range 5, (c i + c (i+5))^2) ≤ 21 * L^2)
    (hm : 100 * (∑ i ∈ range 5, (c i - c (i+5))^2) ≤ L^2)
    (a : ℕ) (ha : a < 10) : L ≤ 200 * c a := by
  have split : (∑ i ∈ range 5, (c i + c (i+5))^2) +
      (∑ i ∈ range 5, (c i - c (i+5))^2) =
      2 * (∑ i ∈ range 10, c i ^ 2) := by
    rw [show 10 = 5 + 5 from rfl, sum_range_add, ← sum_add_distrib,
      ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm 5 i]; ring
  have collision : 100 * (∑ i ∈ range 10, c i ^ 2) ≤ 11 * L ^ 2 := by
    linarith
  have hmem : a ∈ range 10 := mem_range.mpr ha
  have cs := sq_sum_le_card_mul_sum_sq (s := (range 10).erase a) (f := c)
  rw [sum_erase_eq_sub hmem, total, card_erase_of_mem hmem, card_range,
    sum_erase_eq_sub hmem] at cs
  norm_num at cs
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h pos
  nlinarith only [hh, cs, collision, sq_nonneg (c a)]

lemma total_counts (w : List ℕ) (hw : ∀ i ∈ w, i < 10) :
    ∑ i ∈ range 10, (w.count i : ℤ) = (w.length : ℤ) := by
  have sub : w.toFinset ⊆ range 10 := fun i hi =>
    mem_range.mpr (hw i (List.mem_toFinset.mp hi))
  have hs : ∑ i ∈ range 10, w.count i = w.length := by
    rw [← sum_subset sub, List.sum_toFinset_count_eq_length]
    intro i _ hi
    exact List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h))
  exact_mod_cast hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/mo-409244.R1.lean#L41-L54 (via LTS Wiki)
theorem exists_primitive_power (a : ℕ) (ha : 1 < a) :
    ∃ b j : ℕ, (1 < b ∧ ∀ c d : ℕ, 1 < d → b ≠ c ^ d) ∧ 0 < j ∧ a = b ^ j := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hp : (1 < a ∧ ∀ c d : ℕ, 1 < d → a ≠ c ^ d)
    · exact ⟨a, 1, hp, by decide, (pow_one a).symm⟩
    obtain ⟨c, d, hd, hcd⟩ : ∃ c d : ℕ, 1 < d ∧ a = c ^ d := by
      simpa [ha] using hp
    have hc : 1 < c := by
      by_contra! h
      have := pow_le_one₀ (Nat.zero_le c) h (n := d)
      omega
    obtain ⟨b, j, hb, hj, hcb⟩ := ih c (hcd ▸ lt_self_pow₀ hc hd) hc
    exact ⟨b, j * d, hb, Nat.mul_pos hj (by omega), by rw [hcd, hcb, pow_mul]⟩

/-- A zeroless number of at least two digits has a nonzero tens digit. -/
lemma tens (x : ℕ) (hx : 10 ≤ x) (safe : ∀ a ∈ Nat.digits 10 x, a ≠ 0) :
    10 ≤ x % 100 := by
  have h : x / 10 % 10 ≠ 0 := by
    apply safe
    rw [Nat.digits_def' (by decide) (by omega : 0 < x),
      Nat.digits_def' (by decide) (by omega : 0 < x / 10)]
    simp
  omega

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1_H1_R1.H4 := by
  intro hp hm n hn h2 h5 h100 surv
  obtain ⟨b, q, ⟨hb, primitive⟩, hq, eq⟩ := exists_primitive_power n hn
  have b2 : b % 2 = 1 := by
    by_contra h
    rw [eq, Nat.pow_mod, show b % 2 = 0 by omega, zero_pow (by omega)] at h2
    omega
  have b5 : b % 5 ≠ 0 := by
    intro h
    rw [eq, Nat.pow_mod, h, zero_pow (by omega)] at h5
    exact h5 rfl
  have b100 : b % 100 ≠ 1 := by
    intro h
    rw [eq, Nat.pow_mod, h, one_pow] at h100
    exact h100 rfl
  have lift : ∀ d : ℕ, ∃ r : ℕ, ∀ j < d+2, 10^j ≤ b^r % (10^(j+1)) := by
    intro d
    obtain ⟨r, _, hr⟩ := surv d
    exact ⟨q*r, by rw [pow_mul, ← eq]; exact hr⟩
  obtain ⟨P, hP⟩ := hp b hb primitive b2 b5 b100 lift
  obtain ⟨M, hM⟩ := hm b hb primitive b2 b5 b100 lift
  apply (Set.finite_lt_nat (P + M + 10)).subset
  intro k hk
  change k < P + M + 10
  by_contra! hk'
  have safe : ∀ a ∈ Nat.digits 10 (n^k), a ≠ 0 := hk.2
  have big : 10 ≤ n^k := by have := Nat.lt_pow_self hn (n := k); omega
  rw [eq, ← pow_mul] at safe big
  have tt := tens _ big safe
  have hkq : k ≤ q*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ q from hq)
  let w := (Nat.digits 10 (b^(q*k))).take (Nat.sqrt (q*k) + 1)
  have hw : 0 < (w.length : ℤ) := by
    have hd : (Nat.digits 10 (b^(q*k))).length > 0 :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    have hlen : 0 < w.length := by
      dsimp only [w]
      rw [List.length_take]
      omega
    exact_mod_cast hlen
  have mem (i : ℕ) (hi : i ∈ w) : i ∈ Nat.digits 10 (b^(q*k)) :=
    List.take_subset _ _ hi
  have total := total_counts w (fun i hi => Nat.digits_lt_base (by decide) (mem i hi))
  have bound := frequency (fun i => (w.count i : ℤ)) _ hw total
    (hP (q*k) (by omega) tt) (hM (q*k) (by omega) tt) 0 (by decide)
  have none : 0 ∉ w := fun h => safe 0 (mem 0 h) rfl
  simp only [List.count_eq_zero_of_not_mem none, Nat.cast_zero, mul_zero] at bound
  exact (not_lt_of_ge bound) hw

end OMA.R_oeis_a020665_R1_H1_R1_H4_R1
