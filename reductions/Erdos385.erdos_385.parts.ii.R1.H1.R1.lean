import OMAReductions.R_Erdos385_erdos_385_parts_ii_R1

/-!
# Dyadic averages at semiprime endpoints

Put x = p(q+1) and a = floor(log₂(x)/64). Count offsets i between
2^a and 2^k for which x-i has no prime divisor up to 2^k. Average the
counts with weights 2^(-k) over 2a ≤ k < 4a. No estimate at an individual
scale is required. A prime x-i contributes at most 2/i across all scales.
Thus an upper bound for a single harmonic sum over primes separates
their contribution from a lower bound for the averaged sieve.
-/

namespace OMA.R_Erdos385_erdos_385_parts_ii_R1_H1_R1

open Finset Filter

/-- Dyadic prefix counts are controlled by harmonic mass. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ), (∀ i ∈ S, 0 < i) →
    ∑ k ∈ range b, (#{i ∈ S | i ≤ 2 ^ k} : ℝ) / 2 ^ k ≤
      2 * ∑ i ∈ S, (1 : ℝ) / i

/-- Lower bound for the average of short interval sieve counts.
Prime values are included in this count. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop, (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x = p * (q + 1)) →
    let a := Nat.log 2 x / 64
    (1 : ℝ) / 3 ≤ ∑ k ∈ Ico (2 * a) (4 * a),
      (#{i ∈ Icc (2 ^ a) (2 ^ k) | 2 ^ k < (x - i).minFac} : ℝ) / 2 ^ k

/-- Upper bound for the harmonic sum over backward distances to primes.
Only one interval of distances is involved. -/
def H3 : Prop :=
  ∀ᶠ x : ℕ in atTop, (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x = p * (q + 1)) →
    let a := Nat.log 2 x / 64
    (∑ i ∈ Icc (2 ^ a) (2 ^ (4 * a)) with (x - i).Prime, (1 : ℝ) / i) ≤ 1 / 8

theorem weight (i b : ℕ) (hi : 0 < i) :
    ∑ k ∈ range b, (if i ≤ 2 ^ k then (1 : ℝ) else 0) / 2 ^ k ≤ 2 * (1 / i : ℝ) := by
  let f := fun k : ℕ => (2 : ℝ) / max (i : ℝ) (2 ^ k)
  have step (k : ℕ) :
      (if i ≤ 2 ^ k then (1 : ℝ) else 0) / 2 ^ k ≤ f k - f (k + 1) := by
    have hpow : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold f
    split_ifs with h
    · have h' : (i : ℝ) ≤ 2 ^ k := by exact_mod_cast h
      rw [max_eq_right h', max_eq_right (h'.trans hpow), pow_succ]
      apply le_of_eq
      field_simp
      <;> ring
    · rw [zero_div, sub_nonneg]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (max_le_max le_rfl hpow)
  calc
    _ ≤ ∑ k ∈ range b, (f k - f (k + 1)) := sum_le_sum fun k _ => step k
    _ = f 0 - f b := by rw [sum_range_sub']
    _ ≤ f 0 := sub_le_self _ (by unfold f; positivity)
    _ = _ := by
      have h : (1 : ℝ) ≤ i := by exact_mod_cast hi
      simp [f, max_eq_left h, div_eq_mul_inv]

theorem dyadic_bound : H1 := by
  intro S b hS
  simp_rw [← sum_boole, sum_div]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i hi => weight i b (hS i hi)

theorem main : H1 → H2 → H3 → OMA.R_Erdos385_erdos_385_parts_ii_R1.H1 := by
  intro bound rough primes T
  obtain ⟨N, hN⟩ := eventually_atTop.1 (rough.and primes)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 ^ (64 * (T + 1)) : ℕ)]
    with n hn hn'
  intro _screen p q hp hq hpq _hpT he
  let x := n + T
  let a := Nat.log 2 x / 64
  have hx : 2 ^ (64 * (T + 1)) ≤ x := hn'.trans (Nat.le_add_right _ _)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hx
  have ha : T < a := by unfold a; omega
  have hTa : T < 2 ^ a := ha.trans Nat.lt_two_pow_self
  have hlarge : 2 ^ (4 * a) + 1 < x := by
    have hlt : 4 * a + 1 ≤ Nat.log 2 x := by unfold a; omega
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) hlt).trans
      (Nat.pow_log_le_self 2 (show x ≠ 0 from ne_of_gt (lt_of_lt_of_le (by positivity) hx)))
    rw [pow_succ] at hpow
    have : 4 * a < 2 ^ (4 * a) := Nat.lt_two_pow_self
    omega
  have hend : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x = p * (q + 1) :=
    ⟨p, q, hp, hq, hpq, he⟩
  obtain ⟨hr, hu⟩ := hN x (hn.trans (Nat.le_add_right _ _))
  specialize hr hend
  specialize hu hend
  let S := (Icc (2 ^ a) (2 ^ (4 * a))).filter fun i => (x - i).Prime
  have hS : ∀ i ∈ S, 0 < i := fun i hi =>
    lt_of_lt_of_le (by positivity) (mem_Icc.mp (mem_filter.mp hi).1).1
  by_contra fail
  have sub (k : ℕ) (hk : k ∈ Ico (2 * a) (4 * a)) :
      (Icc (2 ^ a) (2 ^ k)).filter (fun i => 2 ^ k < (x - i).minFac) ⊆
        S.filter (fun i => i ≤ 2 ^ k) := by
    intro i hi
    obtain ⟨hi', hs⟩ := mem_filter.mp hi
    obtain ⟨hl, hk'⟩ := mem_Icc.mp hi'
    have hiu := hk'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Ico.mp hk).2.le)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hiu⟩, ?_⟩, hk'⟩
    by_contra hcomp
    apply fail
    refine ⟨i, hTa.trans_le hl, show i + 1 < x by omega, hcomp, ?_⟩
    intro r hprime hri hd
    exact (not_le_of_gt hs) ((Nat.minFac_le_of_dvd hprime.two_le hd).trans (hri.trans hk'))
  have hbad : (1 : ℝ) / 3 ≤ 2 * (1 / 8) := by
    calc
      _ ≤ ∑ k ∈ Ico (2 * a) (4 * a),
          (#{i ∈ Icc (2 ^ a) (2 ^ k) | 2 ^ k < (x - i).minFac} : ℝ) / 2 ^ k := hr
      _ ≤ ∑ k ∈ Ico (2 * a) (4 * a), (#{i ∈ S | i ≤ 2 ^ k} : ℝ) / 2 ^ k := by
        refine sum_le_sum fun k hk => div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_le_card (sub k hk)
      _ ≤ ∑ k ∈ range (4 * a), (#{i ∈ S | i ≤ 2 ^ k} : ℝ) / 2 ^ k :=
        sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) (fun _ _ _ => by positivity)
      _ ≤ 2 * ∑ i ∈ S, (1 : ℝ) / i := bound S _ hS
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by norm_num)
  norm_num at hbad

end OMA.R_Erdos385_erdos_385_parts_ii_R1_H1_R1
