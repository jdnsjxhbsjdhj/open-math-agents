import OMAReductions.R_oeis_a222761_R1

-- Step oeis-a222761.R1.H3: hypothesis H3 of reduction oeis-a222761.R1
-- Credit: @survexman
-- H3 := ∀ k : ℕ, 0 < k → k ≤ 5040 →   (sigmaNat k : ℝ) ≤ harmonicR k + Real.exp (harmonicR k) * Real.log (harmonicR k)
-- Method: one kernel-checked certificate loop over k = 1..5040 with scaled-integer lower bounds
-- a ≤ 2^30·H_k, e ≤ 2^30·exp(H_k) (Taylor-4 lower bound of exp(1/n) per step) and
-- log H_k ≥ j/1025 whenever (1025/1024)^j ≤ H_k; sigma as a sum over d < t (t = ⌊√k⌋ + 1) of
-- [d < t]·d + [k/d ≥ t]·(k/d), which equals sigma by the d ↔ k/d symmetry of the divisors.

namespace A222

open OMA.S_oeis_a222761

def cS : ℕ := 2 ^ 30

def tP (n : ℕ) : ℕ := 24 * n ^ 4 + 24 * n ^ 3 + 12 * n ^ 2 + 4 * n + 1

def tQ (n : ℕ) : ℕ := 24 * n ^ 4

def gd (k t d : ℕ) : ℕ :=
  if d ∣ k then (if d < t then d else 0) + (if k / d < t then 0 else k / d) else 0

def sloop (k t n : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + gd k t i) n

def nx (t k : ℕ) : ℕ := if t * t ≤ k + 1 then t + 1 else t

def go (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ _ _ => false)
    (fun _ ih k t a e j U =>
      if U + U / 1024 + 1 ≤ a then ih k t a e (j + 1) (U + U / 1024 + 1)
      else if sloop k t t * cS * 1025 ≤ a * 1025 + e * j then
        (if 5040 ≤ k then true else
          ih (k + 1) (nx t k) (a + cS / (k + 1)) (e * tP (k + 1) / tQ (k + 1)) j U)
      else false) f

variable {k t a e j U : ℕ}

theorem sloop_eq (hk : 0 < k) (h1 : t ≤ k + 1) (h2 : k < t * t) : sloop k t t = sigmaNat k := by
  rw [← Finset.sum_range_induction (gd k t) (sloop k t) rfl t fun _ _ => rfl,
    Finset.sum_subset (Finset.range_subset_range.2 h1) fun d _ hd => ?_]
  · simp only [gd, ← Finset.sum_filter, Nat.filter_dvd_eq_divisors hk.ne']
    rw [Finset.sum_add_distrib, Nat.sum_div_divisors k fun y => if y < t then 0 else y]
    simp [← Finset.sum_add_distrib, ite_add_ite, sigmaNat]
  · simp at hd
    simp [gd, not_lt.2 hd, Nat.div_lt_of_lt_mul (h2.trans_le (Nat.mul_le_mul_right _ hd))]

noncomputable def FF (k : ℕ) : ℝ :=
  harmonicR k + Real.exp (harmonicR k) * Real.log (harmonicR k)

theorem harm_succ (k : ℕ) : harmonicR (k + 1) = harmonicR k + 1 / ((k : ℝ) + 1) :=
  Finset.sum_range_succ _ _

def Inv (k t a e j U : ℕ) : Prop :=
  (cS : ℝ) * (1025 / 1024) ^ j ≤ U ∧ U ≤ a ∧ 0 < k ∧ (a : ℝ) ≤ cS * harmonicR k ∧
    (e : ℝ) ≤ cS * Real.exp (harmonicR k) ∧ t ≤ k + 1 ∧ k < t * t

theorem key (hI : Inv k t a e j U) (hc : sloop k t t * cS * 1025 ≤ a * 1025 + e * j) :
    (sigmaNat k : ℝ) ≤ FF k := by
  obtain ⟨hU, hUa, hk, ha, he, h1, h2⟩ := hI
  rw [sloop_eq hk h1 h2] at hc
  have h3 : (j : ℝ) ≤ 1025 * Real.log (harmonicR k) := by
    have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1025 / 1024 by norm_num)
    have := Real.log_le_log (by positivity)
      (le_of_mul_le_mul_left (hU.trans ((Nat.cast_le.2 hUa).trans ha)) (by norm_num [cS]))
    rw [Real.log_pow] at this
    norm_num at h4
    nlinarith
  have hc' : (_ : ℝ) ≤ _ := Nat.cast_le.2 hc
  push_cast [cS] at hc' ha he
  unfold FF
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left h3 (Real.exp_pos (harmonicR k)).le]

theorem inv_adv (hI : Inv k t a e j U) (h : U + U / 1024 + 1 ≤ a) :
    Inv k t a e (j + 1) (U + U / 1024 + 1) := by
  have := (Nat.cast_le (α := ℝ)).2 (by omega : U * 1025 ≤ (U + U / 1024 + 1) * 1024)
  refine ⟨?_, h, hI.2.2⟩
  push_cast at this ⊢
  rw [pow_succ]
  linarith [hI.1]

theorem inv_next (hI : Inv k t a e j U) :
    Inv (k + 1) (nx t k) (a + cS / (k + 1)) (e * tP (k + 1) / tQ (k + 1)) j U := by
  obtain ⟨hU, hUa, -, ha, he, h1, h2⟩ := hI
  refine ⟨hU, hUa.trans (Nat.le_add_right _ _), k.succ_pos, ?_, ?_, ?_⟩
  · rw [harm_succ, mul_add, mul_one_div]
    push_cast
    gcongr
    exact_mod_cast Nat.cast_div_le
  · rw [harm_succ, Real.exp_add, ← mul_assoc]
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [mul_div_assoc]
    gcongr
    refine Eq.trans_le ?_ (Real.sum_le_exp_of_nonneg (by positivity) 5)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, tP, tQ]
    push_cast
    field_simp
    ring
  · unfold nx
    split_ifs <;> constructor <;> nlinarith

theorem go_sound (f) : ∀ k t a e j U, Inv k t a e j U → go f k t a e j U = true →
    ∀ k', k ≤ k' → k' ≤ 5040 → (sigmaNat k' : ℝ) ≤ FF k' := by
  induction f with
  | zero => simp [go]
  | succ f ih =>
    intro k t a e j U hI h k' hk1 hk2
    simp only [go] at h
    split_ifs at h with h1 h2 h3
    · exact ih _ _ _ _ _ _ (inv_adv hI h1) h k' hk1 hk2
    all_goals (rcases hk1.eq_or_lt with rfl | h4; exact key hI h2)
    · omega
    exact ih _ _ _ _ _ _ (inv_next hI) h k' h4 hk2

theorem go_run : go 8000 1 2 cS (cS * tP 1 / tQ 1) 0 cS = true := by decide +kernel

theorem inv_init : Inv 1 2 cS (cS * tP 1 / tQ 1) 0 cS := by
  norm_num [Inv, harmonicR, cS, tP, tQ]
  linarith [Real.exp_one_gt_d9]

end A222

theorem OMA.solution : OMA.R_oeis_a222761_R1.H3 := by
  exact A222.go_sound _ _ _ _ _ _ _ A222.inv_init A222.go_run
