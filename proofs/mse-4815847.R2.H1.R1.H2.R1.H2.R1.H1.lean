import OMAReductions.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step mse-4815847.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-4815847.R2.H1.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∀ a b c : ℝ, 0 < a → 0 < b →     2 * a < (((2*m+1 : ℕ) : ℝ) - 5) * b →     (2*b < a * ((m : ℝ) - 1) ∨ b < a * ((m : ℝ) - 2)) →     (∀ p ∈ entries (2*m+1), side a b c p ≠ 0) →     ∑ p ∈ (entries (2*m+1)).filter (fun p => 0 < side a b c p), p.1.choose p.2 ≠       ∑ p ∈ (entries (2*m+1)).filter (fun p => side a b c p < 0), p.1.choose p.2

/-!
Reflecting each row gives an initial segment. The width drops by p+1 or
p+2 when moving up, where p is the integer part of the coefficient ratio.
For any such path the accumulated mass lies between the last prefix sum
and twice that sum. The search starts by bounding the penultimate width
using the reflected prefix, then keeps only feasible paths. All tests run
in the kernel. This extends our earlier search to variable p.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373009 (earlier search by @mattdax)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R2.H2.R1.lean (via LTS Wiki)
-- The path argument is shared with the sibling even step mse-4815847.R2.H1.R1.H2.R1.H1.R1.H1.

namespace SteepPascal
open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2


-- Drop p entries from the end of an initial segment of a row.
private def retreat (r t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, w => (c,w)
  | p+1, k, c, w =>
    if 2*w < t then (0,0)
    else retreat r t p (k-1) (c*k/(r+1-k)) (w-c)

private def reject (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, t => t != 0
  | r+1, m, c, w, t =>
    if m ≤ p+1 then w != t
    else decide (t < w) || decide (2*w < t) ||
      let u := c*m/(r+1)
      let v := (w+u-c-1)/2
      let q := retreat r (t-w) p (m-1) u v
      let k := m-1-p
      reject p r k q.1 q.2 (t-w) &&
      reject p r (k-1) (q.1*k/(r+1-k)) (q.2-q.1) (t-w)

-- Test admissible widths in the penultimate row in increasing order.
private def ascend (r t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, c, w => reject 0 r k c w t
  | p+1, k, c, w =>
    decide (t < w) ||
      let c' := c*(r-k)/(k+1)
      reject (p+1) r k c w t && reject p r k c w t &&
      ascend r t p (k+1) c' (w+c')

private def start (N m c w t : ℕ) : Bool :=
  if m ≤ 1 then w != t
  else decide (t < w) || decide (2*w < t) ||
    let u := c*m/N
    let v := (w+u-c-1)/2
    let b := c-u
    let a := 2^(N-1)-2-v
    decide (2*v < t-w) ||
      (decide (m < N) && decide (N-1-m ≤ m-1) &&
       decide (2*(a-b) < t-w) && ascend (N-1) (t-w) (m-1-(N-1-m)) (N-1-m) b a)

private def scan (N t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | d+1, m, c, w =>
    let c' := c*(N-m)/(m+1)
    start N m c w t && scan N t d (m+1) c' (w+c')

private def test (N : ℕ) : Bool := scan N (2^N-N-1) (N+1) 0 1 0

private def pref (r m : ℕ) : ℕ := ∑ i ∈ Icc 1 m, r.choose i

private lemma pref_zero (r : ℕ) : pref r 0 = 0 := by simp [pref]

private lemma pref_inc (r k : ℕ) : pref r (k+1) = pref r k + r.choose (k+1) :=
  by unfold pref; rw [Finset.sum_Icc_succ_top (by omega)]

private lemma pref_pascal (r k : ℕ) :
    pref (r+1) (k+1) = pref r k + pref r (k+1) + 1 := by
  induction k with
  | zero =>
    rw [pref_inc, pref_zero, pref_zero, pref_inc, pref_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right]
    omega
  | succ k ih =>
    rw [pref_inc (r+1) (k+1), ih, Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    have := pref_inc r k
    omega

private lemma pref_prev (r m : ℕ) (hm : 0 < m) :
    2 * pref r (m-1) ≤ pref (r+1) m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, pref_pascal, pref_inc]
  omega

private def mass (f : ℕ → ℕ) (r : ℕ) := ∑ j ∈ range (r+1), pref j (f j)
private lemma mass_succ (f : ℕ → ℕ) (r : ℕ) :
    mass f (r+1) = mass f r + pref (r+1) (f (r+1)) := sum_range_succ _ _


-- The two predecessor widths use adjacent entries in the previous row.
private lemma backwards (r k : ℕ) (hk : k+2 ≤ r+1) :
    let c := (r+1).choose (k+2)
    let w := pref (r+1) (k+2)
    let u := c*(k+2)/(r+1)
    let v := (w+u-c-1)/2
    u = r.choose (k+1) ∧ v = pref r (k+1) ∧
    u*(k+1)/(r+2-(k+2)) = r.choose k ∧ v-u = pref r k := by
  dsimp only
  have hu : (r+1).choose (k+2) * (k+2) / (r+1) = r.choose (k+1) := by
    rw [← Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hu]
  have hv : (pref (r+1) (k+2) + r.choose (k+1) - (r+1).choose (k+2) - 1) / 2 =
      pref r (k+1) := by
    rw [pref_pascal r (k+1), Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    omega
  rw [hv]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Nat.choose_succ_right_eq, show r+2-(k+2) = r-k by omega,
      Nat.mul_div_cancel _ (by omega)]
  · rw [pref_inc, Nat.add_sub_cancel]

private lemma forward (r m : ℕ) :
    r.choose m * (r-m) / (m+1) = r.choose (m+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
private lemma pref_mono (r : ℕ) {i j : ℕ} (h : i ≤ j) : pref r i ≤ pref r j :=
  sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

private lemma mass_le (f : ℕ → ℕ) (p r : ℕ)
    (hs : ∀ i, i < r → f i = f (i+1)-1-p ∨ f i = f (i+1)-2-p) :
    mass f r ≤ 2 * pref r (f r) := by
  induction r with
  | zero => simp [mass]; omega
  | succ r ih =>
    have hprev := ih (fun i hi => hs i (by omega))
    rw [mass_succ]
    have hm : f r ≤ f (r+1) - 1 := by have := hs r (by omega); omega
    have h : pref r (f r) ≤ pref r (f (r+1)-1) :=
      sum_le_sum_of_subset (Icc_subset_Icc le_rfl hm)
    by_cases h0 : f (r+1) = 0
    · rw [h0] at h ⊢
      simp only [Nat.zero_sub, pref_zero] at h ⊢
      omega
    · have := pref_prev r (f (r+1)) (by omega)
      omega

private lemma dec_choose (r k : ℕ) (h0 : 0 < k) (h : k ≤ r) :
    r.choose k * k / (r+1-k) = r.choose (k-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [Nat.choose_succ_right_eq, show r+1-(k+1) = r-k by omega,
    Nat.mul_div_cancel _ (by omega), Nat.succ_sub_one]

private lemma dec_pref (r k : ℕ) (h0 : 0 < k) :
    pref r k - r.choose k = pref r (k-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [pref_inc, Nat.add_sub_cancel, Nat.succ_sub_one]

private lemma retreat_spec (r t p k : ℕ) (hk : k ≤ r) (hp : p < k)
    (ht : t ≤ 2 * pref r (k-p)) :
    retreat r t p k (r.choose k) (pref r k) = (r.choose (k-p), pref r (k-p)) := by
  induction p generalizing k with
  | zero => simp [retreat]
  | succ p ih =>
    have ha : t ≤ 2 * pref r k :=
      ht.trans (Nat.mul_le_mul_left _ (pref_mono r (Nat.sub_le k (p+1))))
    rw [retreat, if_neg (not_lt.mpr ha), dec_choose r k (by omega) hk, dec_pref r k (by omega)]
    rw [show k - (p+1) = k-1-p by omega] at ht ⊢
    exact ih (k-1) (by omega) (by omega) ht


private lemma cannot_reject (f : ℕ → ℕ) (p r : ℕ) (hf : ∀ i, i ≤ r → f i ≤ i)
    (hs : ∀ i, i < r → f i = f (i+1)-1-p ∨ f i = f (i+1)-2-p) :
    reject p r (f r) (r.choose (f r)) (pref r (f r)) (mass f r) = true → False := by
  induction r with
  | zero =>
    have h0 : f 0 = 0 := by have := hf 0 le_rfl; omega
    simp [reject, mass, h0, pref_zero]
  | succ r ih =>
    intro h
    have hprev := mass_le f p r (fun i hi => hs i (by omega))
    have hbound := mass_le f p (r+1) hs
    have hsum := mass_succ f r
    have hstep := hs r (by omega)
    have hfr := hf (r+1) le_rfl
    specialize ih (fun i hi => hf i (by omega)) (fun i hi => hs i (by omega))
    rw [reject] at h
    by_cases hsmall : f (r+1) ≤ p+1
    · have h0 : f r = 0 := by omega
      rw [h0, pref_zero] at hprev
      rw [if_pos hsmall, bne_iff_ne] at h
      exact h (by omega)
    rw [if_neg hsmall] at h
    have hlow : ¬ mass f (r+1) < pref (r+1) (f (r+1)) := by omega
    have hsub : mass f (r+1) - pref (r+1) (f (r+1)) = mass f r := by omega
    simp only [hlow, not_lt.mpr hbound, decide_false, Bool.false_or, Bool.and_eq_true, hsub] at h
    obtain ⟨k,hk⟩ : ∃ k, f (r+1) = k+2 := ⟨f (r+1)-2,by omega⟩
    rw [hk] at h hstep
    obtain ⟨u,v,_,_⟩ := backwards r k (by omega)
    rw [u] at v
    have hi : k+1 ≤ r := by omega
    have htop : mass f r ≤ 2 * pref r (k+1-p) :=
      hprev.trans (Nat.mul_le_mul_left _ (pref_mono r (by omega)))
    have hret := retreat_spec r (mass f r) p (k+1) hi (by omega) htop
    have he : k+2-1 = k+1 := by omega
    simp only [he, v, u, hret] at h
    rcases hstep with h1 | h2
    · rw [show f r = k+1-p by omega] at ih
      exact ih h.1
    · have hh := h.2
      have hk0 : 0 < k+1-p := by omega
      rw [dec_choose r _ hk0 (by omega), dec_pref r _ hk0] at hh
      rw [show f r = k+1-p-1 by omega] at ih
      exact ih hh

/-- Passing between initial segments with and without the left outside 1. -/
private lemma sum_range_pref (r k : ℕ) :
    (∑ i ∈ range (k+1), r.choose i) = pref r k + 1 := by
  induction k with
  | zero => simp [pref_zero]
  | succ k ih =>
    rw [sum_range_succ, ih, pref_inc]
    omega

private lemma pref_mirror (r k : ℕ) (h : k < r) :
    pref r k + pref r (r-1-k) + 2 = 2^r := by
  have hi := partial_reflect h
  rw [show r-k = r-1-k+1 by omega, sum_range_pref, sum_range_pref] at hi
  omega
private lemma ascend_sound (r t p j : ℕ) (hw : pref r j ≤ t)
    (q k : ℕ) (hle : k ≤ j) (hx : j+p = k+q ∨ j+p+1 = k+q)
    (h : ascend r t q k (r.choose k) (pref r k) = true) :
    reject p r j (r.choose j) (pref r j) t = true := by
  induction q generalizing k with
  | zero =>
    have hp : p = 0 := by omega
    have hk : k = j := by omega
    subst k p
    exact h
  | succ q ih =>
    have hn : ¬ t < pref r k := not_lt.mpr ((pref_mono r hle).trans hw)
    simp only [ascend, hn, decide_false, Bool.false_or, Bool.and_eq_true] at h
    by_cases e : k = j
    · subst k
      have hp : p = q+1 ∨ p = q := by omega
      rcases hp with H|H
      · simpa only [H] using h.1.1
      · simpa only [H] using h.1.2
    · have h' := h.2
      rw [forward, ← pref_inc] at h'
      exact ih (k+1) (by omega) (by omega) h'

private lemma start_sound (f : ℕ → ℕ) (p r : ℕ) (hf : ∀ i, i ≤ r+1 → f i ≤ i)
    (hs : ∀ i, i < r+1 → f i = f (i+1)-1-p ∨ f i = f (i+1)-2-p)
    (h : start (r+1) (f (r+1)) ((r+1).choose (f (r+1)))
      (pref (r+1) (f (r+1))) (mass f (r+1)) = true) : False := by
  have hprev := mass_le f p r (fun i hi => hs i (by omega))
  have hbound := mass_le f p (r+1) hs
  have hsum := mass_succ f r
  have hstep := hs r (by omega)
  have hfr := hf (r+1) le_rfl
  rw [start] at h
  by_cases hsmall : f (r+1) ≤ 1
  · have h0 : f r = 0 := by omega
    rw [h0, pref_zero] at hprev
    rw [if_pos hsmall, bne_iff_ne] at h
    exact h (by omega)
  rw [if_neg hsmall] at h
  have hlow : ¬ mass f (r+1) < pref (r+1) (f (r+1)) := by omega
  have hsub : mass f (r+1) - pref (r+1) (f (r+1)) = mass f r := by omega
  simp only [hlow, not_lt.mpr hbound, decide_false, Bool.false_or, hsub, Nat.succ_sub_one] at h
  obtain ⟨k,hk⟩ : ∃ k, f (r+1) = k+2 := ⟨f (r+1)-2,by omega⟩
  rw [hk] at h hstep
  obtain ⟨u,v,_,_⟩ := backwards r k (by omega)
  rw [u] at v
  simp only [u, v, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨⟨⟨hkm,hle⟩,hlo⟩,hscan⟩
  · have := pref_mono r (show f r ≤ k+1 by omega)
    omega
  have hb : (r+1).choose (k+2)-r.choose (k+1) = r.choose (r-(k+2)) := by
    rw [Nat.choose_succ_succ' r (k+1), Nat.add_sub_cancel_left, Nat.choose_symm (show k+2 ≤ r by omega)]
  have ha : 2^r-2-pref r (k+1) = pref r (r-(k+2)) := by
    have := pref_mirror r (k+1) (by omega)
    rw [show r-1-(k+1)=r-(k+2) by omega] at this
    omega
  rw [hb,ha] at hlo hscan
  have hle' : r-(k+2) ≤ f r := by
    by_contra he
    rw [dec_pref r _ (by omega)] at hlo
    have := pref_mono r (show f r ≤ r-(k+2)-1 by omega)
    omega
  have hpos : 0 < f r := by
    by_contra he
    rw [show f r = 0 by omega, pref_zero] at hprev
    omega
  have hw : pref r (f r) ≤ mass f r := by
    exact single_le_sum (f := fun i => pref i (f i)) (fun _ _ => Nat.zero_le _)
      (show r ∈ range (r+1) by simp)
  apply cannot_reject f p r (fun i hi => hf i (by omega)) (fun i hi => hs i (by omega))
  exact ascend_sound r _ p _ hw _ _ hle' (by omega) hscan

/-- In a balanced split the last row cannot lie wholly on the positive side.
The partition calculation follows the argument of R2.H2.R1.eq_half_of_balanced. -/
private lemma last_row_cut (N : ℕ) (hN : 5 ≤ N) (a b c : ℝ) (hb : 0 < b)
    (hv : ∀ q ∈ entries N, side a b c q ≠ 0)
    (heq : ∑ q ∈ (entries N).filter (fun q => 0 < side a b c q), q.1.choose q.2 =
      ∑ q ∈ (entries N).filter (fun q => side a b c q < 0), q.1.choose q.2) :
    a * N + b + c ≤ 0 ∧
    (∑ q ∈ (entries N).filter (fun q => 0 < side a b c q), q.1.choose q.2) =
      2^N - N - 1 := by
  have hneg : (entries N).filter (fun q => side a b c q < 0) =
      (entries N).filter (fun q => ¬ 0 < side a b c q) := by
    refine filter_congr fun q hq => ?_
    rw [not_lt, lt_iff_le_and_ne, and_iff_left (hv q hq)]
  rw [hneg] at heq
  have htotal := total_add N
  rw [pow_succ', ← sum_filter_add_sum_filter_not (entries N)
    (fun q => 0 < side a b c q) (fun q => q.1.choose q.2), ← heq] at htotal
  refine ⟨?_, by omega⟩
  by_contra! h
  have hlast : (∑ k ∈ Ioo 0 N,
      if 0 < side a b c (N,k) then N.choose k else 0) = 2^N - 2 := by
    rw [← row_sum]
    refine sum_congr rfl fun k hk => if_pos ?_
    have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Ioo.mp hk).1
    simp only [side]
    linarith only [h, mul_le_mul_of_nonneg_left h₁ hb.le]
  rw [sum_filter, sum_entries_rows, sum_range_succ, hlast] at htotal
  omega

/-- Reflecting each row converts the positive side into a prefix. Its right
endpoint is the floor of an affine function, truncated at zero. -/
private theorem geometry (N : ℕ) (hN : 5 ≤ N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ q ∈ entries N, side a b c q ≠ 0)
    (heq : ∑ q ∈ (entries N).filter (fun q => 0 < side a b c q), q.1.choose q.2 =
      ∑ q ∈ (entries N).filter (fun q => side a b c q < 0), q.1.choose q.2) :
    ∃ (f : ℕ → ℕ) (p : ℕ), (∀ r, r ≤ N → f r ≤ r) ∧
      (∀ r, r < N → f r = f (r+1)-1-p ∨ f r = f (r+1)-2-p) ∧
      mass f N = 2^N-N-1 := by
  obtain ⟨hcap, hsum⟩ := last_row_cut N hN a b c hb hv heq
  let f (r : ℕ) := ⌊((a+b) * r + c) / b⌋₊
  let p := ⌊a / b⌋₊
  have cut_at (r k : ℕ) (hk : 0 < k) : k ≤ f r ↔ (k : ℝ) * b ≤ (a+b)*r + c := by
    unfold f
    rw [← not_lt, ← floor_cut _ _ hk, not_lt, le_div_iff₀ hb]
  have inside (r k : ℕ) (hr : r ≤ N) (hk : 0 < k) (h : k ≤ f r) : k < r := by
    by_contra! hkr
    have h₁ : (r : ℝ) ≤ N := by exact_mod_cast hr
    have h₂ : (r : ℝ) ≤ k := by exact_mod_cast hkr
    linarith only [hcap, hb, (cut_at r k hk).mp h,
      mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_right h₂ hb.le]
  refine ⟨f, p, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : 0 < f r
    · exact (inside r (f r) hr h le_rfl).le
    · omega
  · intro r _
    have hp : (p : ℝ) * b ≤ a :=
      (le_div_iff₀ hb).mp (Nat.floor_le (div_pos ha hb).le)
    have hp' : a < ((p : ℝ) + 1) * b :=
      (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (a/b))
    have forward : f r ≤ f (r+1)-1-p := by
      by_cases h : 0 < f r
      · have hstep : f r + 1 + p ≤ f (r+1) := by
          rw [cut_at _ _ (by omega)]
          push_cast
          linarith only [hp, (cut_at r (f r) h).mp le_rfl]
        omega
      · omega
    have backward : f (r+1)-2-p ≤ f r := by
      by_cases h : 2 + p < f (r+1)
      · let k := f (r+1)-2-p
        have hstep := (cut_at (r+1) (k+2+p) (by omega)).mp (by omega)
        rw [cut_at _ _ (by omega)]
        change (k : ℝ) * b ≤ _
        push_cast at hstep
        linarith only [hp', hstep]
      · omega
    omega
  · rw [← hsum, sum_filter, sum_entries_rows, mass]
    refine sum_congr rfl fun r hr => ?_
    have hrow : r ≤ N := Nat.le_of_lt_succ (mem_range.mp hr)
    have pos (k : ℕ) (hk : 0 < k) (hlt : k < r) :
        0 < side a b c (r,k) ↔ r-k ≤ f r := by
      have hne := hv (r,k) (mem_entries.mpr ⟨hrow, hk, hlt⟩)
      rw [cut_at _ _ (by omega), Nat.cast_sub hlt.le]
      simp only [side] at hne ⊢
      constructor
      · intro h
        linarith
      · intro h
        exact lt_of_le_of_ne (by linarith) hne.symm
    rw [← sum_filter, pref]
    symm
    apply sum_nbij' (fun k => r-k) (fun k => r-k)
    · intro k hk
      obtain ⟨hk', hs⟩ := mem_filter.mp hk
      obtain ⟨h₀, hlt⟩ := mem_Ioo.mp hk'
      exact mem_Icc.mpr ⟨by omega, (pos k h₀ hlt).mp hs⟩
    · intro k hk
      obtain ⟨h₀, hle⟩ := mem_Icc.mp hk
      have hlt := inside r k hrow h₀ hle
      exact mem_filter.mpr ⟨mem_Ioo.mpr (by omega),
        (pos (r-k) (by omega) (by omega)).mpr (by omega)⟩
    · intro k hk
      have := mem_Ioo.mp (mem_filter.mp hk).1
      omega
    · intro k hk
      obtain ⟨h₀, hle⟩ := mem_Icc.mp hk
      have := inside r k hrow h₀ hle
      omega
    · intro k hk
      exact (Nat.choose_symm (mem_Ioo.mp (mem_filter.mp hk).1).2.le).symm

private lemma scan_sound (N t d m : ℕ) (h : scan N t d m (N.choose m) (pref N m) = true)
    (j : ℕ) (hlo : m ≤ j) (hhi : j < m+d) :
    start N j (N.choose j) (pref N j) t = true := by
  induction d generalizing m with
  | zero => omega
  | succ d ih =>
    simp only [scan, Bool.and_eq_true] at h
    by_cases hm : m = j
    · subst m
      exact h.1
    · have h' := h.2
      rw [forward, ← pref_inc] at h'
      exact ih (m+1) h' (by omega) (by omega)

private theorem no_balance (N : ℕ) (hN : 5 ≤ N) (hcheck : test N = true)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ q ∈ entries N, side a b c q ≠ 0)
    (heq : ∑ q ∈ (entries N).filter (fun q => 0 < side a b c q), q.1.choose q.2 =
      ∑ q ∈ (entries N).filter (fun q => side a b c q < 0), q.1.choose q.2) : False := by
  obtain ⟨f,p,hf,hs,hw⟩ := geometry N hN a b c ha hb hv heq
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  apply start_sound f p r hf hs
  refine scan_sound _ _ (r+1+1) 0 ?_ _ (Nat.zero_le _) (by have := hf (r+1) le_rfl; omega)
  rw [pref_zero, Nat.choose_zero_right, hw]
  exact hcheck


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)


private def ok (i : ℕ) : Bool :=
  decide (301 ≤ i ∨ 2*(i+1)+1 < 5) || test (2*(i+1)+1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_0 : checkTree ok 1 0 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_2 : checkTree ok 1 2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_4 : checkTree ok 1 4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_6 : checkTree ok 1 6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_8 : checkTree ok 1 8 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_10 : checkTree ok 1 10 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_12 : checkTree ok 1 12 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_14 : checkTree ok 1 14 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_16 : checkTree ok 1 16 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_18 : checkTree ok 1 18 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_20 : checkTree ok 1 20 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_22 : checkTree ok 1 22 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_24 : checkTree ok 1 24 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_26 : checkTree ok 1 26 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_28 : checkTree ok 1 28 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_30 : checkTree ok 1 30 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_32 : checkTree ok 1 32 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_34 : checkTree ok 1 34 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_36 : checkTree ok 1 36 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_38 : checkTree ok 1 38 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_40 : checkTree ok 1 40 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_42 : checkTree ok 1 42 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_44 : checkTree ok 1 44 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_46 : checkTree ok 1 46 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_48 : checkTree ok 1 48 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_50 : checkTree ok 1 50 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_52 : checkTree ok 1 52 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_54 : checkTree ok 1 54 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_56 : checkTree ok 1 56 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_58 : checkTree ok 1 58 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_60 : checkTree ok 1 60 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_62 : checkTree ok 1 62 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_64 : checkTree ok 1 64 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_66 : checkTree ok 1 66 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_68 : checkTree ok 1 68 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_70 : checkTree ok 1 70 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_72 : checkTree ok 1 72 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_74 : checkTree ok 1 74 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_76 : checkTree ok 1 76 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_78 : checkTree ok 1 78 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_80 : checkTree ok 1 80 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_82 : checkTree ok 1 82 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_84 : checkTree ok 1 84 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_86 : checkTree ok 1 86 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_88 : checkTree ok 1 88 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_90 : checkTree ok 1 90 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_92 : checkTree ok 1 92 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_94 : checkTree ok 1 94 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_96 : checkTree ok 1 96 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_98 : checkTree ok 1 98 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_100 : checkTree ok 1 100 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_102 : checkTree ok 1 102 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_104 : checkTree ok 1 104 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_106 : checkTree ok 1 106 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_108 : checkTree ok 1 108 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_110 : checkTree ok 1 110 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_112 : checkTree ok 1 112 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_114 : checkTree ok 1 114 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_116 : checkTree ok 1 116 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_118 : checkTree ok 1 118 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_120 : checkTree ok 1 120 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_122 : checkTree ok 1 122 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_124 : checkTree ok 1 124 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_126 : checkTree ok 1 126 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_128 : checkTree ok 1 128 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_130 : checkTree ok 1 130 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_132 : checkTree ok 1 132 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_134 : checkTree ok 1 134 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_136 : checkTree ok 1 136 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_138 : checkTree ok 1 138 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_140 : checkTree ok 1 140 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_142 : checkTree ok 1 142 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_144 : checkTree ok 1 144 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_146 : checkTree ok 1 146 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_148 : checkTree ok 1 148 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_150 : checkTree ok 1 150 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_152 : checkTree ok 1 152 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_154 : checkTree ok 1 154 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_156 : checkTree ok 1 156 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_158 : checkTree ok 1 158 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_160 : checkTree ok 1 160 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_162 : checkTree ok 1 162 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_164 : checkTree ok 1 164 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_166 : checkTree ok 1 166 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_168 : checkTree ok 1 168 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_170 : checkTree ok 1 170 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_172 : checkTree ok 1 172 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_174 : checkTree ok 1 174 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_176 : checkTree ok 1 176 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_178 : checkTree ok 1 178 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_180 : checkTree ok 1 180 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_182 : checkTree ok 1 182 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_184 : checkTree ok 1 184 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_186 : checkTree ok 1 186 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_188 : checkTree ok 1 188 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_190 : checkTree ok 1 190 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_192 : checkTree ok 1 192 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_194 : checkTree ok 1 194 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_196 : checkTree ok 1 196 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_198 : checkTree ok 1 198 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_200 : checkTree ok 1 200 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_202 : checkTree ok 1 202 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_204 : checkTree ok 1 204 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_206 : checkTree ok 1 206 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_208 : checkTree ok 1 208 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_210 : checkTree ok 1 210 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_212 : checkTree ok 1 212 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_214 : checkTree ok 1 214 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_216 : checkTree ok 1 216 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_218 : checkTree ok 1 218 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_220 : checkTree ok 1 220 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_222 : checkTree ok 1 222 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_224 : checkTree ok 1 224 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_226 : checkTree ok 1 226 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_228 : checkTree ok 1 228 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_230 : checkTree ok 1 230 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_232 : checkTree ok 1 232 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_234 : checkTree ok 1 234 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_236 : checkTree ok 1 236 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_238 : checkTree ok 1 238 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_240 : checkTree ok 1 240 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_242 : checkTree ok 1 242 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_244 : checkTree ok 1 244 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_246 : checkTree ok 1 246 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_248 : checkTree ok 1 248 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_250 : checkTree ok 1 250 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_252 : checkTree ok 1 252 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_254 : checkTree ok 1 254 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_256 : checkTree ok 1 256 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_258 : checkTree ok 1 258 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_260 : checkTree ok 1 260 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_262 : checkTree ok 1 262 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_264 : checkTree ok 1 264 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_266 : checkTree ok 1 266 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_268 : checkTree ok 1 268 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_270 : checkTree ok 1 270 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_272 : checkTree ok 1 272 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_274 : checkTree ok 1 274 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_276 : checkTree ok 1 276 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_278 : checkTree ok 1 278 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_280 : checkTree ok 1 280 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_282 : checkTree ok 1 282 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_284 : checkTree ok 1 284 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_286 : checkTree ok 1 286 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_288 : checkTree ok 1 288 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_290 : checkTree ok 1 290 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_292 : checkTree ok 1 292 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_294 : checkTree ok 1 294 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_296 : checkTree ok 1 296 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_298 : checkTree ok 1 298 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_300 : checkTree ok 1 300 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_302 : checkTree ok 1 302 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_304 : checkTree ok 1 304 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_306 : checkTree ok 1 306 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_308 : checkTree ok 1 308 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_310 : checkTree ok 1 310 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_312 : checkTree ok 1 312 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_314 : checkTree ok 1 314 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_316 : checkTree ok 1 316 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_318 : checkTree ok 1 318 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_320 : checkTree ok 1 320 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_322 : checkTree ok 1 322 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_324 : checkTree ok 1 324 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_326 : checkTree ok 1 326 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_328 : checkTree ok 1 328 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_330 : checkTree ok 1 330 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_332 : checkTree ok 1 332 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_334 : checkTree ok 1 334 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_336 : checkTree ok 1 336 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_338 : checkTree ok 1 338 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_340 : checkTree ok 1 340 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_342 : checkTree ok 1 342 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_344 : checkTree ok 1 344 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_346 : checkTree ok 1 346 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_348 : checkTree ok 1 348 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_350 : checkTree ok 1 350 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_352 : checkTree ok 1 352 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_354 : checkTree ok 1 354 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_356 : checkTree ok 1 356 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_358 : checkTree ok 1 358 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_360 : checkTree ok 1 360 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_362 : checkTree ok 1 362 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_364 : checkTree ok 1 364 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_366 : checkTree ok 1 366 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_368 : checkTree ok 1 368 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_370 : checkTree ok 1 370 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_372 : checkTree ok 1 372 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_374 : checkTree ok 1 374 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_376 : checkTree ok 1 376 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_378 : checkTree ok 1 378 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_380 : checkTree ok 1 380 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_382 : checkTree ok 1 382 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_384 : checkTree ok 1 384 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_386 : checkTree ok 1 386 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_388 : checkTree ok 1 388 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_390 : checkTree ok 1 390 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_392 : checkTree ok 1 392 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_394 : checkTree ok 1 394 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_396 : checkTree ok 1 396 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_398 : checkTree ok 1 398 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_400 : checkTree ok 1 400 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_402 : checkTree ok 1 402 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_404 : checkTree ok 1 404 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_406 : checkTree ok 1 406 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_408 : checkTree ok 1 408 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_410 : checkTree ok 1 410 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_412 : checkTree ok 1 412 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_414 : checkTree ok 1 414 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_416 : checkTree ok 1 416 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_418 : checkTree ok 1 418 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_420 : checkTree ok 1 420 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_422 : checkTree ok 1 422 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_424 : checkTree ok 1 424 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_426 : checkTree ok 1 426 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_428 : checkTree ok 1 428 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_430 : checkTree ok 1 430 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_432 : checkTree ok 1 432 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_434 : checkTree ok 1 434 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_436 : checkTree ok 1 436 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_438 : checkTree ok 1 438 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_440 : checkTree ok 1 440 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_442 : checkTree ok 1 442 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_444 : checkTree ok 1 444 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_446 : checkTree ok 1 446 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_448 : checkTree ok 1 448 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_450 : checkTree ok 1 450 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_452 : checkTree ok 1 452 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_454 : checkTree ok 1 454 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_456 : checkTree ok 1 456 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_458 : checkTree ok 1 458 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_460 : checkTree ok 1 460 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_462 : checkTree ok 1 462 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_464 : checkTree ok 1 464 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_466 : checkTree ok 1 466 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_468 : checkTree ok 1 468 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_470 : checkTree ok 1 470 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_472 : checkTree ok 1 472 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_474 : checkTree ok 1 474 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_476 : checkTree ok 1 476 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_478 : checkTree ok 1 478 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_480 : checkTree ok 1 480 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_482 : checkTree ok 1 482 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_484 : checkTree ok 1 484 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_486 : checkTree ok 1 486 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_488 : checkTree ok 1 488 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_490 : checkTree ok 1 490 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_492 : checkTree ok 1 492 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_494 : checkTree ok 1 494 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_496 : checkTree ok 1 496 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_498 : checkTree ok 1 498 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_500 : checkTree ok 1 500 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_502 : checkTree ok 1 502 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_504 : checkTree ok 1 504 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_506 : checkTree ok 1 506 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_508 : checkTree ok 1 508 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem cert_1_510 : checkTree ok 1 510 = true := by decide +kernel
private theorem cert_2_0 : checkTree ok 2 0 = true :=
  checkTree_merge ok 1 0 cert_1_0 cert_1_2
private theorem cert_2_4 : checkTree ok 2 4 = true :=
  checkTree_merge ok 1 4 cert_1_4 cert_1_6
private theorem cert_2_8 : checkTree ok 2 8 = true :=
  checkTree_merge ok 1 8 cert_1_8 cert_1_10
private theorem cert_2_12 : checkTree ok 2 12 = true :=
  checkTree_merge ok 1 12 cert_1_12 cert_1_14
private theorem cert_2_16 : checkTree ok 2 16 = true :=
  checkTree_merge ok 1 16 cert_1_16 cert_1_18
private theorem cert_2_20 : checkTree ok 2 20 = true :=
  checkTree_merge ok 1 20 cert_1_20 cert_1_22
private theorem cert_2_24 : checkTree ok 2 24 = true :=
  checkTree_merge ok 1 24 cert_1_24 cert_1_26
private theorem cert_2_28 : checkTree ok 2 28 = true :=
  checkTree_merge ok 1 28 cert_1_28 cert_1_30
private theorem cert_2_32 : checkTree ok 2 32 = true :=
  checkTree_merge ok 1 32 cert_1_32 cert_1_34
private theorem cert_2_36 : checkTree ok 2 36 = true :=
  checkTree_merge ok 1 36 cert_1_36 cert_1_38
private theorem cert_2_40 : checkTree ok 2 40 = true :=
  checkTree_merge ok 1 40 cert_1_40 cert_1_42
private theorem cert_2_44 : checkTree ok 2 44 = true :=
  checkTree_merge ok 1 44 cert_1_44 cert_1_46
private theorem cert_2_48 : checkTree ok 2 48 = true :=
  checkTree_merge ok 1 48 cert_1_48 cert_1_50
private theorem cert_2_52 : checkTree ok 2 52 = true :=
  checkTree_merge ok 1 52 cert_1_52 cert_1_54
private theorem cert_2_56 : checkTree ok 2 56 = true :=
  checkTree_merge ok 1 56 cert_1_56 cert_1_58
private theorem cert_2_60 : checkTree ok 2 60 = true :=
  checkTree_merge ok 1 60 cert_1_60 cert_1_62
private theorem cert_2_64 : checkTree ok 2 64 = true :=
  checkTree_merge ok 1 64 cert_1_64 cert_1_66
private theorem cert_2_68 : checkTree ok 2 68 = true :=
  checkTree_merge ok 1 68 cert_1_68 cert_1_70
private theorem cert_2_72 : checkTree ok 2 72 = true :=
  checkTree_merge ok 1 72 cert_1_72 cert_1_74
private theorem cert_2_76 : checkTree ok 2 76 = true :=
  checkTree_merge ok 1 76 cert_1_76 cert_1_78
private theorem cert_2_80 : checkTree ok 2 80 = true :=
  checkTree_merge ok 1 80 cert_1_80 cert_1_82
private theorem cert_2_84 : checkTree ok 2 84 = true :=
  checkTree_merge ok 1 84 cert_1_84 cert_1_86
private theorem cert_2_88 : checkTree ok 2 88 = true :=
  checkTree_merge ok 1 88 cert_1_88 cert_1_90
private theorem cert_2_92 : checkTree ok 2 92 = true :=
  checkTree_merge ok 1 92 cert_1_92 cert_1_94
private theorem cert_2_96 : checkTree ok 2 96 = true :=
  checkTree_merge ok 1 96 cert_1_96 cert_1_98
private theorem cert_2_100 : checkTree ok 2 100 = true :=
  checkTree_merge ok 1 100 cert_1_100 cert_1_102
private theorem cert_2_104 : checkTree ok 2 104 = true :=
  checkTree_merge ok 1 104 cert_1_104 cert_1_106
private theorem cert_2_108 : checkTree ok 2 108 = true :=
  checkTree_merge ok 1 108 cert_1_108 cert_1_110
private theorem cert_2_112 : checkTree ok 2 112 = true :=
  checkTree_merge ok 1 112 cert_1_112 cert_1_114
private theorem cert_2_116 : checkTree ok 2 116 = true :=
  checkTree_merge ok 1 116 cert_1_116 cert_1_118
private theorem cert_2_120 : checkTree ok 2 120 = true :=
  checkTree_merge ok 1 120 cert_1_120 cert_1_122
private theorem cert_2_124 : checkTree ok 2 124 = true :=
  checkTree_merge ok 1 124 cert_1_124 cert_1_126
private theorem cert_2_128 : checkTree ok 2 128 = true :=
  checkTree_merge ok 1 128 cert_1_128 cert_1_130
private theorem cert_2_132 : checkTree ok 2 132 = true :=
  checkTree_merge ok 1 132 cert_1_132 cert_1_134
private theorem cert_2_136 : checkTree ok 2 136 = true :=
  checkTree_merge ok 1 136 cert_1_136 cert_1_138
private theorem cert_2_140 : checkTree ok 2 140 = true :=
  checkTree_merge ok 1 140 cert_1_140 cert_1_142
private theorem cert_2_144 : checkTree ok 2 144 = true :=
  checkTree_merge ok 1 144 cert_1_144 cert_1_146
private theorem cert_2_148 : checkTree ok 2 148 = true :=
  checkTree_merge ok 1 148 cert_1_148 cert_1_150
private theorem cert_2_152 : checkTree ok 2 152 = true :=
  checkTree_merge ok 1 152 cert_1_152 cert_1_154
private theorem cert_2_156 : checkTree ok 2 156 = true :=
  checkTree_merge ok 1 156 cert_1_156 cert_1_158
private theorem cert_2_160 : checkTree ok 2 160 = true :=
  checkTree_merge ok 1 160 cert_1_160 cert_1_162
private theorem cert_2_164 : checkTree ok 2 164 = true :=
  checkTree_merge ok 1 164 cert_1_164 cert_1_166
private theorem cert_2_168 : checkTree ok 2 168 = true :=
  checkTree_merge ok 1 168 cert_1_168 cert_1_170
private theorem cert_2_172 : checkTree ok 2 172 = true :=
  checkTree_merge ok 1 172 cert_1_172 cert_1_174
private theorem cert_2_176 : checkTree ok 2 176 = true :=
  checkTree_merge ok 1 176 cert_1_176 cert_1_178
private theorem cert_2_180 : checkTree ok 2 180 = true :=
  checkTree_merge ok 1 180 cert_1_180 cert_1_182
private theorem cert_2_184 : checkTree ok 2 184 = true :=
  checkTree_merge ok 1 184 cert_1_184 cert_1_186
private theorem cert_2_188 : checkTree ok 2 188 = true :=
  checkTree_merge ok 1 188 cert_1_188 cert_1_190
private theorem cert_2_192 : checkTree ok 2 192 = true :=
  checkTree_merge ok 1 192 cert_1_192 cert_1_194
private theorem cert_2_196 : checkTree ok 2 196 = true :=
  checkTree_merge ok 1 196 cert_1_196 cert_1_198
private theorem cert_2_200 : checkTree ok 2 200 = true :=
  checkTree_merge ok 1 200 cert_1_200 cert_1_202
private theorem cert_2_204 : checkTree ok 2 204 = true :=
  checkTree_merge ok 1 204 cert_1_204 cert_1_206
private theorem cert_2_208 : checkTree ok 2 208 = true :=
  checkTree_merge ok 1 208 cert_1_208 cert_1_210
private theorem cert_2_212 : checkTree ok 2 212 = true :=
  checkTree_merge ok 1 212 cert_1_212 cert_1_214
private theorem cert_2_216 : checkTree ok 2 216 = true :=
  checkTree_merge ok 1 216 cert_1_216 cert_1_218
private theorem cert_2_220 : checkTree ok 2 220 = true :=
  checkTree_merge ok 1 220 cert_1_220 cert_1_222
private theorem cert_2_224 : checkTree ok 2 224 = true :=
  checkTree_merge ok 1 224 cert_1_224 cert_1_226
private theorem cert_2_228 : checkTree ok 2 228 = true :=
  checkTree_merge ok 1 228 cert_1_228 cert_1_230
private theorem cert_2_232 : checkTree ok 2 232 = true :=
  checkTree_merge ok 1 232 cert_1_232 cert_1_234
private theorem cert_2_236 : checkTree ok 2 236 = true :=
  checkTree_merge ok 1 236 cert_1_236 cert_1_238
private theorem cert_2_240 : checkTree ok 2 240 = true :=
  checkTree_merge ok 1 240 cert_1_240 cert_1_242
private theorem cert_2_244 : checkTree ok 2 244 = true :=
  checkTree_merge ok 1 244 cert_1_244 cert_1_246
private theorem cert_2_248 : checkTree ok 2 248 = true :=
  checkTree_merge ok 1 248 cert_1_248 cert_1_250
private theorem cert_2_252 : checkTree ok 2 252 = true :=
  checkTree_merge ok 1 252 cert_1_252 cert_1_254
private theorem cert_2_256 : checkTree ok 2 256 = true :=
  checkTree_merge ok 1 256 cert_1_256 cert_1_258
private theorem cert_2_260 : checkTree ok 2 260 = true :=
  checkTree_merge ok 1 260 cert_1_260 cert_1_262
private theorem cert_2_264 : checkTree ok 2 264 = true :=
  checkTree_merge ok 1 264 cert_1_264 cert_1_266
private theorem cert_2_268 : checkTree ok 2 268 = true :=
  checkTree_merge ok 1 268 cert_1_268 cert_1_270
private theorem cert_2_272 : checkTree ok 2 272 = true :=
  checkTree_merge ok 1 272 cert_1_272 cert_1_274
private theorem cert_2_276 : checkTree ok 2 276 = true :=
  checkTree_merge ok 1 276 cert_1_276 cert_1_278
private theorem cert_2_280 : checkTree ok 2 280 = true :=
  checkTree_merge ok 1 280 cert_1_280 cert_1_282
private theorem cert_2_284 : checkTree ok 2 284 = true :=
  checkTree_merge ok 1 284 cert_1_284 cert_1_286
private theorem cert_2_288 : checkTree ok 2 288 = true :=
  checkTree_merge ok 1 288 cert_1_288 cert_1_290
private theorem cert_2_292 : checkTree ok 2 292 = true :=
  checkTree_merge ok 1 292 cert_1_292 cert_1_294
private theorem cert_2_296 : checkTree ok 2 296 = true :=
  checkTree_merge ok 1 296 cert_1_296 cert_1_298
private theorem cert_2_300 : checkTree ok 2 300 = true :=
  checkTree_merge ok 1 300 cert_1_300 cert_1_302
private theorem cert_2_304 : checkTree ok 2 304 = true :=
  checkTree_merge ok 1 304 cert_1_304 cert_1_306
private theorem cert_2_308 : checkTree ok 2 308 = true :=
  checkTree_merge ok 1 308 cert_1_308 cert_1_310
private theorem cert_2_312 : checkTree ok 2 312 = true :=
  checkTree_merge ok 1 312 cert_1_312 cert_1_314
private theorem cert_2_316 : checkTree ok 2 316 = true :=
  checkTree_merge ok 1 316 cert_1_316 cert_1_318
private theorem cert_2_320 : checkTree ok 2 320 = true :=
  checkTree_merge ok 1 320 cert_1_320 cert_1_322
private theorem cert_2_324 : checkTree ok 2 324 = true :=
  checkTree_merge ok 1 324 cert_1_324 cert_1_326
private theorem cert_2_328 : checkTree ok 2 328 = true :=
  checkTree_merge ok 1 328 cert_1_328 cert_1_330
private theorem cert_2_332 : checkTree ok 2 332 = true :=
  checkTree_merge ok 1 332 cert_1_332 cert_1_334
private theorem cert_2_336 : checkTree ok 2 336 = true :=
  checkTree_merge ok 1 336 cert_1_336 cert_1_338
private theorem cert_2_340 : checkTree ok 2 340 = true :=
  checkTree_merge ok 1 340 cert_1_340 cert_1_342
private theorem cert_2_344 : checkTree ok 2 344 = true :=
  checkTree_merge ok 1 344 cert_1_344 cert_1_346
private theorem cert_2_348 : checkTree ok 2 348 = true :=
  checkTree_merge ok 1 348 cert_1_348 cert_1_350
private theorem cert_2_352 : checkTree ok 2 352 = true :=
  checkTree_merge ok 1 352 cert_1_352 cert_1_354
private theorem cert_2_356 : checkTree ok 2 356 = true :=
  checkTree_merge ok 1 356 cert_1_356 cert_1_358
private theorem cert_2_360 : checkTree ok 2 360 = true :=
  checkTree_merge ok 1 360 cert_1_360 cert_1_362
private theorem cert_2_364 : checkTree ok 2 364 = true :=
  checkTree_merge ok 1 364 cert_1_364 cert_1_366
private theorem cert_2_368 : checkTree ok 2 368 = true :=
  checkTree_merge ok 1 368 cert_1_368 cert_1_370
private theorem cert_2_372 : checkTree ok 2 372 = true :=
  checkTree_merge ok 1 372 cert_1_372 cert_1_374
private theorem cert_2_376 : checkTree ok 2 376 = true :=
  checkTree_merge ok 1 376 cert_1_376 cert_1_378
private theorem cert_2_380 : checkTree ok 2 380 = true :=
  checkTree_merge ok 1 380 cert_1_380 cert_1_382
private theorem cert_2_384 : checkTree ok 2 384 = true :=
  checkTree_merge ok 1 384 cert_1_384 cert_1_386
private theorem cert_2_388 : checkTree ok 2 388 = true :=
  checkTree_merge ok 1 388 cert_1_388 cert_1_390
private theorem cert_2_392 : checkTree ok 2 392 = true :=
  checkTree_merge ok 1 392 cert_1_392 cert_1_394
private theorem cert_2_396 : checkTree ok 2 396 = true :=
  checkTree_merge ok 1 396 cert_1_396 cert_1_398
private theorem cert_2_400 : checkTree ok 2 400 = true :=
  checkTree_merge ok 1 400 cert_1_400 cert_1_402
private theorem cert_2_404 : checkTree ok 2 404 = true :=
  checkTree_merge ok 1 404 cert_1_404 cert_1_406
private theorem cert_2_408 : checkTree ok 2 408 = true :=
  checkTree_merge ok 1 408 cert_1_408 cert_1_410
private theorem cert_2_412 : checkTree ok 2 412 = true :=
  checkTree_merge ok 1 412 cert_1_412 cert_1_414
private theorem cert_2_416 : checkTree ok 2 416 = true :=
  checkTree_merge ok 1 416 cert_1_416 cert_1_418
private theorem cert_2_420 : checkTree ok 2 420 = true :=
  checkTree_merge ok 1 420 cert_1_420 cert_1_422
private theorem cert_2_424 : checkTree ok 2 424 = true :=
  checkTree_merge ok 1 424 cert_1_424 cert_1_426
private theorem cert_2_428 : checkTree ok 2 428 = true :=
  checkTree_merge ok 1 428 cert_1_428 cert_1_430
private theorem cert_2_432 : checkTree ok 2 432 = true :=
  checkTree_merge ok 1 432 cert_1_432 cert_1_434
private theorem cert_2_436 : checkTree ok 2 436 = true :=
  checkTree_merge ok 1 436 cert_1_436 cert_1_438
private theorem cert_2_440 : checkTree ok 2 440 = true :=
  checkTree_merge ok 1 440 cert_1_440 cert_1_442
private theorem cert_2_444 : checkTree ok 2 444 = true :=
  checkTree_merge ok 1 444 cert_1_444 cert_1_446
private theorem cert_2_448 : checkTree ok 2 448 = true :=
  checkTree_merge ok 1 448 cert_1_448 cert_1_450
private theorem cert_2_452 : checkTree ok 2 452 = true :=
  checkTree_merge ok 1 452 cert_1_452 cert_1_454
private theorem cert_2_456 : checkTree ok 2 456 = true :=
  checkTree_merge ok 1 456 cert_1_456 cert_1_458
private theorem cert_2_460 : checkTree ok 2 460 = true :=
  checkTree_merge ok 1 460 cert_1_460 cert_1_462
private theorem cert_2_464 : checkTree ok 2 464 = true :=
  checkTree_merge ok 1 464 cert_1_464 cert_1_466
private theorem cert_2_468 : checkTree ok 2 468 = true :=
  checkTree_merge ok 1 468 cert_1_468 cert_1_470
private theorem cert_2_472 : checkTree ok 2 472 = true :=
  checkTree_merge ok 1 472 cert_1_472 cert_1_474
private theorem cert_2_476 : checkTree ok 2 476 = true :=
  checkTree_merge ok 1 476 cert_1_476 cert_1_478
private theorem cert_2_480 : checkTree ok 2 480 = true :=
  checkTree_merge ok 1 480 cert_1_480 cert_1_482
private theorem cert_2_484 : checkTree ok 2 484 = true :=
  checkTree_merge ok 1 484 cert_1_484 cert_1_486
private theorem cert_2_488 : checkTree ok 2 488 = true :=
  checkTree_merge ok 1 488 cert_1_488 cert_1_490
private theorem cert_2_492 : checkTree ok 2 492 = true :=
  checkTree_merge ok 1 492 cert_1_492 cert_1_494
private theorem cert_2_496 : checkTree ok 2 496 = true :=
  checkTree_merge ok 1 496 cert_1_496 cert_1_498
private theorem cert_2_500 : checkTree ok 2 500 = true :=
  checkTree_merge ok 1 500 cert_1_500 cert_1_502
private theorem cert_2_504 : checkTree ok 2 504 = true :=
  checkTree_merge ok 1 504 cert_1_504 cert_1_506
private theorem cert_2_508 : checkTree ok 2 508 = true :=
  checkTree_merge ok 1 508 cert_1_508 cert_1_510
private theorem cert_3_0 : checkTree ok 3 0 = true :=
  checkTree_merge ok 2 0 cert_2_0 cert_2_4
private theorem cert_3_8 : checkTree ok 3 8 = true :=
  checkTree_merge ok 2 8 cert_2_8 cert_2_12
private theorem cert_3_16 : checkTree ok 3 16 = true :=
  checkTree_merge ok 2 16 cert_2_16 cert_2_20
private theorem cert_3_24 : checkTree ok 3 24 = true :=
  checkTree_merge ok 2 24 cert_2_24 cert_2_28
private theorem cert_3_32 : checkTree ok 3 32 = true :=
  checkTree_merge ok 2 32 cert_2_32 cert_2_36
private theorem cert_3_40 : checkTree ok 3 40 = true :=
  checkTree_merge ok 2 40 cert_2_40 cert_2_44
private theorem cert_3_48 : checkTree ok 3 48 = true :=
  checkTree_merge ok 2 48 cert_2_48 cert_2_52
private theorem cert_3_56 : checkTree ok 3 56 = true :=
  checkTree_merge ok 2 56 cert_2_56 cert_2_60
private theorem cert_3_64 : checkTree ok 3 64 = true :=
  checkTree_merge ok 2 64 cert_2_64 cert_2_68
private theorem cert_3_72 : checkTree ok 3 72 = true :=
  checkTree_merge ok 2 72 cert_2_72 cert_2_76
private theorem cert_3_80 : checkTree ok 3 80 = true :=
  checkTree_merge ok 2 80 cert_2_80 cert_2_84
private theorem cert_3_88 : checkTree ok 3 88 = true :=
  checkTree_merge ok 2 88 cert_2_88 cert_2_92
private theorem cert_3_96 : checkTree ok 3 96 = true :=
  checkTree_merge ok 2 96 cert_2_96 cert_2_100
private theorem cert_3_104 : checkTree ok 3 104 = true :=
  checkTree_merge ok 2 104 cert_2_104 cert_2_108
private theorem cert_3_112 : checkTree ok 3 112 = true :=
  checkTree_merge ok 2 112 cert_2_112 cert_2_116
private theorem cert_3_120 : checkTree ok 3 120 = true :=
  checkTree_merge ok 2 120 cert_2_120 cert_2_124
private theorem cert_3_128 : checkTree ok 3 128 = true :=
  checkTree_merge ok 2 128 cert_2_128 cert_2_132
private theorem cert_3_136 : checkTree ok 3 136 = true :=
  checkTree_merge ok 2 136 cert_2_136 cert_2_140
private theorem cert_3_144 : checkTree ok 3 144 = true :=
  checkTree_merge ok 2 144 cert_2_144 cert_2_148
private theorem cert_3_152 : checkTree ok 3 152 = true :=
  checkTree_merge ok 2 152 cert_2_152 cert_2_156
private theorem cert_3_160 : checkTree ok 3 160 = true :=
  checkTree_merge ok 2 160 cert_2_160 cert_2_164
private theorem cert_3_168 : checkTree ok 3 168 = true :=
  checkTree_merge ok 2 168 cert_2_168 cert_2_172
private theorem cert_3_176 : checkTree ok 3 176 = true :=
  checkTree_merge ok 2 176 cert_2_176 cert_2_180
private theorem cert_3_184 : checkTree ok 3 184 = true :=
  checkTree_merge ok 2 184 cert_2_184 cert_2_188
private theorem cert_3_192 : checkTree ok 3 192 = true :=
  checkTree_merge ok 2 192 cert_2_192 cert_2_196
private theorem cert_3_200 : checkTree ok 3 200 = true :=
  checkTree_merge ok 2 200 cert_2_200 cert_2_204
private theorem cert_3_208 : checkTree ok 3 208 = true :=
  checkTree_merge ok 2 208 cert_2_208 cert_2_212
private theorem cert_3_216 : checkTree ok 3 216 = true :=
  checkTree_merge ok 2 216 cert_2_216 cert_2_220
private theorem cert_3_224 : checkTree ok 3 224 = true :=
  checkTree_merge ok 2 224 cert_2_224 cert_2_228
private theorem cert_3_232 : checkTree ok 3 232 = true :=
  checkTree_merge ok 2 232 cert_2_232 cert_2_236
private theorem cert_3_240 : checkTree ok 3 240 = true :=
  checkTree_merge ok 2 240 cert_2_240 cert_2_244
private theorem cert_3_248 : checkTree ok 3 248 = true :=
  checkTree_merge ok 2 248 cert_2_248 cert_2_252
private theorem cert_3_256 : checkTree ok 3 256 = true :=
  checkTree_merge ok 2 256 cert_2_256 cert_2_260
private theorem cert_3_264 : checkTree ok 3 264 = true :=
  checkTree_merge ok 2 264 cert_2_264 cert_2_268
private theorem cert_3_272 : checkTree ok 3 272 = true :=
  checkTree_merge ok 2 272 cert_2_272 cert_2_276
private theorem cert_3_280 : checkTree ok 3 280 = true :=
  checkTree_merge ok 2 280 cert_2_280 cert_2_284
private theorem cert_3_288 : checkTree ok 3 288 = true :=
  checkTree_merge ok 2 288 cert_2_288 cert_2_292
private theorem cert_3_296 : checkTree ok 3 296 = true :=
  checkTree_merge ok 2 296 cert_2_296 cert_2_300
private theorem cert_3_304 : checkTree ok 3 304 = true :=
  checkTree_merge ok 2 304 cert_2_304 cert_2_308
private theorem cert_3_312 : checkTree ok 3 312 = true :=
  checkTree_merge ok 2 312 cert_2_312 cert_2_316
private theorem cert_3_320 : checkTree ok 3 320 = true :=
  checkTree_merge ok 2 320 cert_2_320 cert_2_324
private theorem cert_3_328 : checkTree ok 3 328 = true :=
  checkTree_merge ok 2 328 cert_2_328 cert_2_332
private theorem cert_3_336 : checkTree ok 3 336 = true :=
  checkTree_merge ok 2 336 cert_2_336 cert_2_340
private theorem cert_3_344 : checkTree ok 3 344 = true :=
  checkTree_merge ok 2 344 cert_2_344 cert_2_348
private theorem cert_3_352 : checkTree ok 3 352 = true :=
  checkTree_merge ok 2 352 cert_2_352 cert_2_356
private theorem cert_3_360 : checkTree ok 3 360 = true :=
  checkTree_merge ok 2 360 cert_2_360 cert_2_364
private theorem cert_3_368 : checkTree ok 3 368 = true :=
  checkTree_merge ok 2 368 cert_2_368 cert_2_372
private theorem cert_3_376 : checkTree ok 3 376 = true :=
  checkTree_merge ok 2 376 cert_2_376 cert_2_380
private theorem cert_3_384 : checkTree ok 3 384 = true :=
  checkTree_merge ok 2 384 cert_2_384 cert_2_388
private theorem cert_3_392 : checkTree ok 3 392 = true :=
  checkTree_merge ok 2 392 cert_2_392 cert_2_396
private theorem cert_3_400 : checkTree ok 3 400 = true :=
  checkTree_merge ok 2 400 cert_2_400 cert_2_404
private theorem cert_3_408 : checkTree ok 3 408 = true :=
  checkTree_merge ok 2 408 cert_2_408 cert_2_412
private theorem cert_3_416 : checkTree ok 3 416 = true :=
  checkTree_merge ok 2 416 cert_2_416 cert_2_420
private theorem cert_3_424 : checkTree ok 3 424 = true :=
  checkTree_merge ok 2 424 cert_2_424 cert_2_428
private theorem cert_3_432 : checkTree ok 3 432 = true :=
  checkTree_merge ok 2 432 cert_2_432 cert_2_436
private theorem cert_3_440 : checkTree ok 3 440 = true :=
  checkTree_merge ok 2 440 cert_2_440 cert_2_444
private theorem cert_3_448 : checkTree ok 3 448 = true :=
  checkTree_merge ok 2 448 cert_2_448 cert_2_452
private theorem cert_3_456 : checkTree ok 3 456 = true :=
  checkTree_merge ok 2 456 cert_2_456 cert_2_460
private theorem cert_3_464 : checkTree ok 3 464 = true :=
  checkTree_merge ok 2 464 cert_2_464 cert_2_468
private theorem cert_3_472 : checkTree ok 3 472 = true :=
  checkTree_merge ok 2 472 cert_2_472 cert_2_476
private theorem cert_3_480 : checkTree ok 3 480 = true :=
  checkTree_merge ok 2 480 cert_2_480 cert_2_484
private theorem cert_3_488 : checkTree ok 3 488 = true :=
  checkTree_merge ok 2 488 cert_2_488 cert_2_492
private theorem cert_3_496 : checkTree ok 3 496 = true :=
  checkTree_merge ok 2 496 cert_2_496 cert_2_500
private theorem cert_3_504 : checkTree ok 3 504 = true :=
  checkTree_merge ok 2 504 cert_2_504 cert_2_508
private theorem cert_4_0 : checkTree ok 4 0 = true :=
  checkTree_merge ok 3 0 cert_3_0 cert_3_8
private theorem cert_4_16 : checkTree ok 4 16 = true :=
  checkTree_merge ok 3 16 cert_3_16 cert_3_24
private theorem cert_4_32 : checkTree ok 4 32 = true :=
  checkTree_merge ok 3 32 cert_3_32 cert_3_40
private theorem cert_4_48 : checkTree ok 4 48 = true :=
  checkTree_merge ok 3 48 cert_3_48 cert_3_56
private theorem cert_4_64 : checkTree ok 4 64 = true :=
  checkTree_merge ok 3 64 cert_3_64 cert_3_72
private theorem cert_4_80 : checkTree ok 4 80 = true :=
  checkTree_merge ok 3 80 cert_3_80 cert_3_88
private theorem cert_4_96 : checkTree ok 4 96 = true :=
  checkTree_merge ok 3 96 cert_3_96 cert_3_104
private theorem cert_4_112 : checkTree ok 4 112 = true :=
  checkTree_merge ok 3 112 cert_3_112 cert_3_120
private theorem cert_4_128 : checkTree ok 4 128 = true :=
  checkTree_merge ok 3 128 cert_3_128 cert_3_136
private theorem cert_4_144 : checkTree ok 4 144 = true :=
  checkTree_merge ok 3 144 cert_3_144 cert_3_152
private theorem cert_4_160 : checkTree ok 4 160 = true :=
  checkTree_merge ok 3 160 cert_3_160 cert_3_168
private theorem cert_4_176 : checkTree ok 4 176 = true :=
  checkTree_merge ok 3 176 cert_3_176 cert_3_184
private theorem cert_4_192 : checkTree ok 4 192 = true :=
  checkTree_merge ok 3 192 cert_3_192 cert_3_200
private theorem cert_4_208 : checkTree ok 4 208 = true :=
  checkTree_merge ok 3 208 cert_3_208 cert_3_216
private theorem cert_4_224 : checkTree ok 4 224 = true :=
  checkTree_merge ok 3 224 cert_3_224 cert_3_232
private theorem cert_4_240 : checkTree ok 4 240 = true :=
  checkTree_merge ok 3 240 cert_3_240 cert_3_248
private theorem cert_4_256 : checkTree ok 4 256 = true :=
  checkTree_merge ok 3 256 cert_3_256 cert_3_264
private theorem cert_4_272 : checkTree ok 4 272 = true :=
  checkTree_merge ok 3 272 cert_3_272 cert_3_280
private theorem cert_4_288 : checkTree ok 4 288 = true :=
  checkTree_merge ok 3 288 cert_3_288 cert_3_296
private theorem cert_4_304 : checkTree ok 4 304 = true :=
  checkTree_merge ok 3 304 cert_3_304 cert_3_312
private theorem cert_4_320 : checkTree ok 4 320 = true :=
  checkTree_merge ok 3 320 cert_3_320 cert_3_328
private theorem cert_4_336 : checkTree ok 4 336 = true :=
  checkTree_merge ok 3 336 cert_3_336 cert_3_344
private theorem cert_4_352 : checkTree ok 4 352 = true :=
  checkTree_merge ok 3 352 cert_3_352 cert_3_360
private theorem cert_4_368 : checkTree ok 4 368 = true :=
  checkTree_merge ok 3 368 cert_3_368 cert_3_376
private theorem cert_4_384 : checkTree ok 4 384 = true :=
  checkTree_merge ok 3 384 cert_3_384 cert_3_392
private theorem cert_4_400 : checkTree ok 4 400 = true :=
  checkTree_merge ok 3 400 cert_3_400 cert_3_408
private theorem cert_4_416 : checkTree ok 4 416 = true :=
  checkTree_merge ok 3 416 cert_3_416 cert_3_424
private theorem cert_4_432 : checkTree ok 4 432 = true :=
  checkTree_merge ok 3 432 cert_3_432 cert_3_440
private theorem cert_4_448 : checkTree ok 4 448 = true :=
  checkTree_merge ok 3 448 cert_3_448 cert_3_456
private theorem cert_4_464 : checkTree ok 4 464 = true :=
  checkTree_merge ok 3 464 cert_3_464 cert_3_472
private theorem cert_4_480 : checkTree ok 4 480 = true :=
  checkTree_merge ok 3 480 cert_3_480 cert_3_488
private theorem cert_4_496 : checkTree ok 4 496 = true :=
  checkTree_merge ok 3 496 cert_3_496 cert_3_504
private theorem cert_5_0 : checkTree ok 5 0 = true :=
  checkTree_merge ok 4 0 cert_4_0 cert_4_16
private theorem cert_5_32 : checkTree ok 5 32 = true :=
  checkTree_merge ok 4 32 cert_4_32 cert_4_48
private theorem cert_5_64 : checkTree ok 5 64 = true :=
  checkTree_merge ok 4 64 cert_4_64 cert_4_80
private theorem cert_5_96 : checkTree ok 5 96 = true :=
  checkTree_merge ok 4 96 cert_4_96 cert_4_112
private theorem cert_5_128 : checkTree ok 5 128 = true :=
  checkTree_merge ok 4 128 cert_4_128 cert_4_144
private theorem cert_5_160 : checkTree ok 5 160 = true :=
  checkTree_merge ok 4 160 cert_4_160 cert_4_176
private theorem cert_5_192 : checkTree ok 5 192 = true :=
  checkTree_merge ok 4 192 cert_4_192 cert_4_208
private theorem cert_5_224 : checkTree ok 5 224 = true :=
  checkTree_merge ok 4 224 cert_4_224 cert_4_240
private theorem cert_5_256 : checkTree ok 5 256 = true :=
  checkTree_merge ok 4 256 cert_4_256 cert_4_272
private theorem cert_5_288 : checkTree ok 5 288 = true :=
  checkTree_merge ok 4 288 cert_4_288 cert_4_304
private theorem cert_5_320 : checkTree ok 5 320 = true :=
  checkTree_merge ok 4 320 cert_4_320 cert_4_336
private theorem cert_5_352 : checkTree ok 5 352 = true :=
  checkTree_merge ok 4 352 cert_4_352 cert_4_368
private theorem cert_5_384 : checkTree ok 5 384 = true :=
  checkTree_merge ok 4 384 cert_4_384 cert_4_400
private theorem cert_5_416 : checkTree ok 5 416 = true :=
  checkTree_merge ok 4 416 cert_4_416 cert_4_432
private theorem cert_5_448 : checkTree ok 5 448 = true :=
  checkTree_merge ok 4 448 cert_4_448 cert_4_464
private theorem cert_5_480 : checkTree ok 5 480 = true :=
  checkTree_merge ok 4 480 cert_4_480 cert_4_496
private theorem cert_6_0 : checkTree ok 6 0 = true :=
  checkTree_merge ok 5 0 cert_5_0 cert_5_32
private theorem cert_6_64 : checkTree ok 6 64 = true :=
  checkTree_merge ok 5 64 cert_5_64 cert_5_96
private theorem cert_6_128 : checkTree ok 6 128 = true :=
  checkTree_merge ok 5 128 cert_5_128 cert_5_160
private theorem cert_6_192 : checkTree ok 6 192 = true :=
  checkTree_merge ok 5 192 cert_5_192 cert_5_224
private theorem cert_6_256 : checkTree ok 6 256 = true :=
  checkTree_merge ok 5 256 cert_5_256 cert_5_288
private theorem cert_6_320 : checkTree ok 6 320 = true :=
  checkTree_merge ok 5 320 cert_5_320 cert_5_352
private theorem cert_6_384 : checkTree ok 6 384 = true :=
  checkTree_merge ok 5 384 cert_5_384 cert_5_416
private theorem cert_6_448 : checkTree ok 6 448 = true :=
  checkTree_merge ok 5 448 cert_5_448 cert_5_480
private theorem cert_7_0 : checkTree ok 7 0 = true :=
  checkTree_merge ok 6 0 cert_6_0 cert_6_64
private theorem cert_7_128 : checkTree ok 7 128 = true :=
  checkTree_merge ok 6 128 cert_6_128 cert_6_192
private theorem cert_7_256 : checkTree ok 7 256 = true :=
  checkTree_merge ok 6 256 cert_6_256 cert_6_320
private theorem cert_7_384 : checkTree ok 7 384 = true :=
  checkTree_merge ok 6 384 cert_6_384 cert_6_448
private theorem cert_8_0 : checkTree ok 8 0 = true :=
  checkTree_merge ok 7 0 cert_7_0 cert_7_128
private theorem cert_8_256 : checkTree ok 8 256 = true :=
  checkTree_merge ok 7 256 cert_7_256 cert_7_384
private theorem cert_9_0 : checkTree ok 9 0 = true :=
  checkTree_merge ok 8 0 cert_8_0 cert_8_256


private theorem complete (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 301)
    (hn : 5 ≤ 2*m+1) : test (2*m+1) = true := by
  have h := checkTree_sound ok 9 0 cert_9_0 (m-1) (by omega) (by omega)
  have he : ¬ (301 ≤ m-1 ∨ 2*m+1 < 5) := by omega
  simpa only [ok, Nat.sub_add_cancel hl, he, decide_false, Bool.false_or] using h

end SteepPascal

theorem OMA.solution : OMA.R_mse_4815847_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu a b c ha hb h1 _ hv heq
  have hn : 5 ≤ 2*m+1 := by
    by_contra hf
    have hq : ((2*m+1 : ℕ) : ℝ) ≤ 5 := by
      exact_mod_cast (show 2*m+1 ≤ 5 by omega)
    linarith only [ha, h1, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) hb.le]
  exact SteepPascal.no_balance _ hn (SteepPascal.complete m hl hu hn) a b c ha hb hv heq
