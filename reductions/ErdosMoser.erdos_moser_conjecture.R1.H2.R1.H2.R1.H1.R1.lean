import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# An integer window for the Erdős–Moser equation

Credit: @huynd2210
Source: https://arxiv.org/abs/1003.1646 (equation and notation).

For k > 0 and m > 6, equality forces
  2 (m-3)^k < (m-2)^k    and    m^k < 2 (m-1)^k.
The first strict crossing n^k < 2 (n-1)^k must therefore be at m-1 or m.
In particular at most one odd m > 6 can work, even without the congruence
and squarefreeness assumptions. The two remaining cases ask about the two
possible locations of that crossing.

The second inequality follows by bounding each power sum inductively.
For the first we sum affine lower bounds for the power function, with
the slope changing geometrically. The proof uses no logarithm estimates.
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1_H1_R1
open Finset


lemma propagate (k n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (h : n^k < 2*(n-1)^k) : m^k < 2*(m-1)^k := by
  have hn' : n - 1 + 1 = n := by omega
  have hm' : m - 1 + 1 = m := by omega
  have hleft : m * (n - 1) + m = m * n := calc
    _ = m * (n - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [hn']
  have hright : n * (m - 1) + n = n * m := calc
    _ = n * (m - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [hm']
  have hcross : m * (n - 1) ≤ n * (m - 1) := by
    rw [Nat.mul_comm m n] at hleft
    omega
  have hp : (m * (n - 1))^k ≤ (n * (m - 1))^k := by
    gcongr
  rw [mul_pow, mul_pow] at hp
  have hkpos : 0 < m^k := pow_pos (hn.trans_le hnm) _
  have hh : n^k * m^k < n^k * (2 * (m - 1)^k) := calc
    n^k * m^k < (2 * (n - 1)^k) * m^k := mul_lt_mul_of_pos_right h hkpos
    _ = 2 * (m^k * (n - 1)^k) := by ring
    _ ≤ 2 * (n^k * (m - 1)^k) := Nat.mul_le_mul_left 2 hp
    _ = n^k * (2 * (m - 1)^k) := by ring
  by_contra! hbad
  exact (not_lt_of_ge (Nat.mul_le_mul_left (n^k) hbad)) hh

lemma upper (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (h : 2 * (m-1)^k ≤ m^k) : (∑ i ∈ Finset.range m, i^k) < m^k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      simp [zero_pow (Nat.ne_of_gt hk)]
    · have hpos : 0 < m := Nat.pos_of_ne_zero hz
      have hprev : 2 * (m - 1)^k ≤ m^k := by
        by_contra! hbad
        exact (not_lt_of_ge h) (propagate k m (m + 1) hpos (by omega) hbad)
      have hsum := ih hpos hprev
      have hnext : 2 * m^k ≤ (m+1)^k := by simpa using h
      rw [Finset.sum_range_succ]
      change (∑ i ∈ Finset.range m, i^k) + m^k < (m + 1)^k
      omega


/-- Bernoulli's inequality supplies a lower support even when the
coefficient A * B^k is smaller than one. -/
lemma support (k : ℕ) (A B x : ℝ) (ha : 0 ≤ A) (hx : 0 ≤ x)
    (hb : 0 ≤ B) (hab : A * B^k ≤ 1) :
    A * (1 - (k : ℝ) + k * B * x) ≤ x^k := by
  have h := one_add_mul_le_pow (show -2 ≤ B*x - 1 by nlinarith) k
  rw [show 1 + (B*x-1) = B*x by ring, mul_pow] at h
  calc
    _ = A * (1 + k * (B*x - 1)) := by ring
    _ ≤ A * (B^k * x^k) := mul_le_mul_of_nonneg_left h ha
    _ = A * B^k * x^k := by ring
    _ ≤ x^k := mul_le_of_le_one_left (by positivity) hab

/-- At each step back from the right endpoint, halve A and multiply B by T.
The relation T(C+1)=2C sums the affine supports exactly. -/
lemma geometric_lower (k : ℕ) (hk : 1 ≤ k) (T C : ℝ)
    (ht : 0 ≤ T) (hc : 0 ≤ C) (htc : T*(C+1) = 2*C) (hp : T^k ≤ 2)
    (n : ℕ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : A*B^k ≤ 1) :
    A * (1 - (k : ℝ) + k*B*C*(n-C-1)) ≤ ∑ i ∈ range n, (i : ℝ)^k := by
  induction n generalizing A B with
  | zero =>
    rw [sum_range_zero, Nat.cast_zero]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    apply mul_nonpos_of_nonneg_of_nonpos ha
    exact add_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  | succ n ih =>
    have hstep : A/2*(B*T)^k ≤ 1 := by
      rw [mul_pow]
      have h := mul_le_mul hab hp (by positivity) (by norm_num)
      linarith
    have hprev := ih (A/2) (B*T) (by positivity) (by positivity) hstep
    have hlast := support k (A/2) (B*T) n (by positivity) (by positivity) (by positivity) hstep
    rw [sum_range_succ, Nat.cast_succ]
    refine le_trans (le_of_eq ?_) (add_le_add hprev hlast)
    linear_combination -(A*k*B*((n : ℝ)-C)/2) * htc



/-- The extra two integers in this converse to the elementary ratio
bound suffice uniformly in the exponent. -/
lemma lower (k m : ℕ) (hk : 1 ≤ k) (hm : 6 < m)
    (h : (m-2)^k ≤ 2*(m-3)^k) :
    m^k < ∑ i ∈ range m, i^k := by
  have hm' : (6 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have d3 : (0 : ℝ) < m-3 := by linarith
  have d4 : (0 : ℝ) < m-4 := by linarith
  let T : ℝ := (m-2)/(m-3 : ℝ)
  let C : ℝ := (m-2)/(m-4 : ℝ)
  have hc : 0 ≤ C := div_nonneg (by linarith) d4.le
  have ht : 0 ≤ T := div_nonneg (by linarith) d3.le
  have htc : T*(C+1) = 2*C := by
    unfold T C
    field_simp
    ring
  have hp : T^k ≤ 2 := by
    unfold T
    rw [div_pow, div_le_iff₀ (pow_pos d3 k)]
    have h' : ((↑(m-2) : ℝ))^k ≤ 2*((↑(m-3) : ℝ))^k := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 3 ≤ m)] at h'
    norm_num at h'
    exact h'
  have gap : (m : ℝ) < C*(m-C-1) := by
    have eq : C*(m-C-1) - m = (2*m-12)/(m-4 : ℝ)^2 := by
      unfold C
      field_simp
      ring
    apply sub_pos.mp
    rw [eq]
    exact div_pos (by linarith) (pow_pos d4 2)
  have hs : (m : ℝ)^k * (1/(m : ℝ))^k ≤ 1 := by
    rw [← mul_pow, mul_one_div, div_self hm0.ne', one_pow]
  have hsum := geometric_lower k hk T C ht hc htc hp m (m^k) (1/m)
    (by positivity) (by positivity) hs
  have hbig : 1 < 1 - (k : ℝ) + k*(1/(m : ℝ))*C*(m-C-1) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
    have hpos := mul_lt_mul_of_pos_left gap hk'
    field_simp
    linarith
  have hfinal : (m : ℝ)^k < ∑ i ∈ range m, (i : ℝ)^k :=
    lt_of_lt_of_le (lt_mul_of_one_lt_right (pow_pos hm0 k) hbig) hsum
  simp only [← Nat.cast_pow, ← Nat.cast_sum] at hfinal
  exact_mod_cast hfinal




lemma as_range (k m : ℕ) (hk : 0 < k) :
    ErdosMoser.powerSum k m = ∑ i ∈ range m, i^k := by
  apply sum_subset
  · intro i hi
    exact mem_range.mpr (mem_Ico.mp hi).2
  · intro i hi hout
    rw [mem_Ico] at hout
    have := mem_range.mp hi
    rw [show i = 0 by omega, zero_pow hk.ne']

theorem window (k m : ℕ) (hk : 0 < k) (hm : 6 < m)
    (eq : ErdosMoser.powerSum k m = m^k) :
    2*(m-3)^k < (m-2)^k ∧ m^k < 2*(m-1)^k := by
  rw [as_range k m hk] at eq
  constructor
  · by_contra! h
    exact (lower k m hk hm h).ne eq.symm
  · by_contra! h
    exact (upper k m hk (by omega) h).ne eq

theorem close_solutions (k m n : ℕ) (hk : 0 < k) (hm : 6 < m) (hn : 6 < n)
    (em : ErdosMoser.powerSum k m = m^k) (en : ErdosMoser.powerSum k n = n^k) :
    n < m+2 := by
  by_contra! h
  have ha := propagate k m (n-2) (by omega) (by omega) (window k m hk hm em).2
  rw [show n-2-1 = n-3 by omega] at ha
  exact (window k n hk hn en).1.not_ge ha.le

theorem unique_odd (k m n : ℕ) (hk : 0 < k) (hm : 6 < m) (hn : 6 < n)
    (om : Odd m) (on' : Odd n)
    (em : ErdosMoser.powerSum k m = m^k) (en : ErdosMoser.powerSum k n = n^k) :
    m = n := by
  have := close_solutions k m n hk hm hn em en
  have := close_solutions k n m hk hn hm en em
  obtain ⟨a,ha⟩ := om
  obtain ⟨b,hb⟩ := on'
  omega


/-- The first strict crossing of the ratio two is at m-1. -/
def H1 : Prop := ∀ k m : ℕ, Even k → 2 ≤ k → 4 ≤ m → k + 2 ≤ m → m ≤ 2 * k + 1 →
  m % 8 = 3 → m % 9 = 2 →
  Squarefree (m - 1) → Squarefree ((m + 1) / 4) → Squarefree (2 * m - 1) →
  Squarefree (2 * m + 1) →
  (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) →
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m + 1 → (p - 1) ∣ k ∧ p ∣ (m + 1) / p + 2) →
  (∀ p : ℕ, p.Prime → p ∣ 2 * m - 1 → (p - 1) ∣ k ∧ p ∣ (2 * m - 1) / p + 2) →
  (∀ p : ℕ, p.Prime → p ∣ 2 * m + 1 → (p - 1) ∣ k ∧ p ∣ (2 * m + 1) / p + 4) →
  (∀ p : ℕ, p.Prime → p ∣ m → ¬ (p - 1) ∣ k) →
  36 * k < 25 * m → 2 * m < 3 * (k + 1) →
  2*(m-3)^k < (m-2)^k → (m-1)^k < 2*(m-2)^k →
  ErdosMoser.powerSum k m ≠ m ^ k

/-- The first strict crossing of the ratio two is at m. -/
def H2 : Prop := ∀ k m : ℕ, Even k → 2 ≤ k → 4 ≤ m → k + 2 ≤ m → m ≤ 2 * k + 1 →
  m % 8 = 3 → m % 9 = 2 →
  Squarefree (m - 1) → Squarefree ((m + 1) / 4) → Squarefree (2 * m - 1) →
  Squarefree (2 * m + 1) →
  (∀ p : ℕ, p.Prime → p ∣ m - 1 → (p - 1) ∣ k ∧ p ∣ (m - 1) / p + 1) →
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m + 1 → (p - 1) ∣ k ∧ p ∣ (m + 1) / p + 2) →
  (∀ p : ℕ, p.Prime → p ∣ 2 * m - 1 → (p - 1) ∣ k ∧ p ∣ (2 * m - 1) / p + 2) →
  (∀ p : ℕ, p.Prime → p ∣ 2 * m + 1 → (p - 1) ∣ k ∧ p ∣ (2 * m + 1) / p + 4) →
  (∀ p : ℕ, p.Prime → p ∣ m → ¬ (p - 1) ∣ k) →
  36 * k < 25 * m → 2 * m < 3 * (k + 1) →
  2*(m-2)^k ≤ (m-1)^k → m^k < 2*(m-1)^k →
  ErdosMoser.powerSum k m ≠ m ^ k

theorem main : H1 → H2 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro left right k m e hk hm a b u v c d f g h i j l q s t eq
  obtain ⟨hlo,hhi⟩ := window k m (by omega) (by omega) eq
  rcases lt_or_ge ((m-1)^k) (2*(m-2)^k) with x|x
  · exact left k m e hk hm a b u v c d f g h i j l q s t hlo x eq
  · exact right k m e hk hm a b u v c d f g h i j l q s t x hhi eq



end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1_H1_R1
