import OMAReductions.R_oeis_a219960_R1
import Mathlib

/-!
# Reduction oeis-a219960.R1.H2.R1: eliminate descent and 2- and 3-step zero families

For every natural number `n > 100`, write `m = csqrt n` (so `10 < m`) and
`r = m ^ 2 - n` (so `0 ≤ r ≤ 2 * m - 2`), whence `g n = m * r`.

We prove unconditionally:
1. Every `n ≤ 100` reaches `0` in at most `10` iterations (via a verified structural
   evaluator `gFast`), so its orbit is bounded.
2. If `r < m`, then `g n = m * r < n` (1-step strict descent, closed by strong induction).
3. If `r = m`, then `g n = m ^ 2` and `g^[2] n = 0` (2-step absorption).
4. If `r = m + 1`, then `g n = m ^ 2 + m`, `g^[2] n = (m + 1) ^ 2`, and `g^[3] n = 0`
   (3-step absorption).
5. If `r = m + 2`, then `g n = (m + 1) ^ 2 - 1` and `g^[2] n = m + 1 < n`
   (2-step strict descent, closed by strong induction).

Hence `OMA.R_oeis_a219960_R1.H2` reduces to bounding orbits solely on the strictly
ascending core `m + 3 ≤ r ≤ 2 * m - 2` for `10 < m`.
-/

namespace OMA.R_oeis_a219960_R1_H2_R1

open OMA.S_oeis_a219960

private lemma g_zero : g 0 = 0 := by decide

private lemma g_iter_zero (k : ℕ) : g^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, g_zero]

private lemma bound_of_hits_zero (n t : ℕ) (h : g^[t] n = 0) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  have prefix_bound : ∀ u : ℕ, ∃ C : ℕ, ∀ i < u, g^[i] n ≤ C := by
    intro u
    induction u with
    | zero => exact ⟨0, by intro i hi; omega⟩
    | succ u ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C (g^[u] n), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact le_trans (hC i hlt) (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨C, hC⟩ := prefix_bound t
  refine ⟨C, fun k => ?_⟩
  by_cases hk : k < t
  · exact hC k hk
  · have hzero : g^[k] n = 0 := by
      have hk' : k = (k - t) + t := by omega
      rw [hk', Function.iterate_add_apply, h, g_iter_zero]
    rw [hzero]
    exact Nat.zero_le C

private lemma bound_of_step_bound (n : ℕ)
    (h : ∃ B : ℕ, ∀ k : ℕ, g^[k] (g n) ≤ B) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max n B, fun k => ?_⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact le_trans (hB k) (le_max_right _ _)

private lemma csqrt_sq (m : ℕ) : csqrt (m ^ 2) = m := by
  have hsq : Nat.sqrt (m ^ 2) = m := by
    rw [sq]
    exact Nat.sqrt_eq m
  unfold csqrt
  rw [hsq]
  simp [sq]

private lemma g_sq (m : ℕ) : g (m ^ 2) = 0 := by
  unfold g
  rw [csqrt_sq]
  simp

private lemma csqrt_bounds (n : ℕ) :
    n ≤ csqrt n ^ 2 ∧ (0 < n → (csqrt n - 1) ^ 2 < n) := by
  set s := Nat.sqrt n
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  unfold csqrt
  by_cases hs : s * s = n
  · rw [if_pos hs]
    refine ⟨by nlinarith [sq s], fun hn => ?_⟩
    have hspos : 0 < s := by
      by_contra h0
      have : s = 0 := by omega
      rw [this] at hs
      omega
    have hsub : s - 1 + 1 = s := Nat.sub_add_cancel hspos
    nlinarith [sq (s - 1), sq s]
  · rw [if_neg hs]
    refine ⟨by nlinarith [sq (s + 1)], fun _ => ?_⟩
    have hlt : s * s < n := lt_of_le_of_ne h1 hs
    simpa [sq] using hlt

private lemma csqrt_eq_of_between {x m : ℕ} (hlo : (m - 1) ^ 2 < x)
    (hhi : x ≤ m ^ 2) (hm : 0 < m) : csqrt x = m := by
  rcases hhi.eq_or_lt with rfl | hlt
  · exact csqrt_sq m
  · have hs : Nat.sqrt x = m - 1 := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        have hlt2 : Nat.sqrt x * Nat.sqrt x < m * m :=
          lt_of_le_of_lt (Nat.sqrt_le x) (by simpa [sq] using hlt)
        by_contra hc
        have hmle : m ≤ Nat.sqrt x := by omega
        nlinarith
      · exact Nat.le_sqrt.mpr (by simpa [sq] using le_of_lt hlo)
    unfold csqrt
    rw [hs]
    have hne : (m - 1) * (m - 1) ≠ x := by
      nlinarith [sq (m - 1)]
    simp [hne, Nat.sub_add_cancel hm]

private def csqrtLoop : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, n => if n ≤ k * k then k else csqrtLoop fuel (k + 1) n

private lemma csqrtLoop_eq : ∀ (fuel k n : ℕ),
    (k = 0 ∨ (k - 1) ^ 2 < n) → n ≤ (k + fuel) ^ 2 → csqrtLoop fuel k n = csqrt n
  | 0, k, n, hlo, hhi => by
    simp only [csqrtLoop]
    rcases hlo with rfl | hlo
    · have hn0 : n = 0 := by simpa using hhi
      subst hn0
      decide
    · have hkpos : 0 < k := by
        by_contra hc
        have hk0 : k = 0 := by omega
        subst hk0
        have hn0 : n = 0 := by simpa using hhi
        omega
      exact (csqrt_eq_of_between hlo (by simpa using hhi) hkpos).symm
  | fuel + 1, k, n, hlo, hhi => by
    simp only [csqrtLoop]
    split_ifs with hle
    · rcases hlo with rfl | hlo
      · have hn0 : n = 0 := by simpa using hle
        subst hn0
        decide
      · have hkpos : 0 < k := by
          by_contra hc
          have hk0 : k = 0 := by omega
          subst hk0
          have hn0 : n = 0 := by simpa using hle
          omega
        exact (csqrt_eq_of_between hlo (by simpa [sq] using hle) hkpos).symm
    · apply csqrtLoop_eq fuel (k + 1) n
      · right
        simp only [Nat.add_sub_cancel]
        have : k * k < n := Nat.lt_of_not_ge hle
        simpa [sq] using this
      · have hkf : k + 1 + fuel = k + (fuel + 1) := by omega
        simpa [hkf] using hhi

private def gFast (n : ℕ) : ℕ :=
  let m := csqrtLoop 28 0 n
  m * (m ^ 2 - n)

private lemma gFast_eq (n : ℕ) (hn : n ≤ 784) : gFast n = g n := by
  have hc : csqrtLoop 28 0 n = csqrt n :=
    csqrtLoop_eq 28 0 n (Or.inl rfl) (by omega)
  unfold gFast g
  dsimp only
  rw [hc]

private def ok10 : ℕ → ℕ → Bool
  | 0, x => decide (x = 0)
  | fuel + 1, x => decide (x ≤ 784) && ok10 fuel (gFast x)

private lemma ok10_sound : ∀ (fuel x : ℕ), ok10 fuel x = true → g^[fuel] x = 0
  | 0, x, h => by simpa [ok10] using h
  | fuel + 1, x, h => by
    simp only [ok10, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, ← gFast_eq x h.1]
    exact ok10_sound fuel (gFast x) h.2

private lemma ok10_le_100 : ∀ n : Fin 101, ok10 10 n.val = true := by
  decide

private lemma bound_le_100 (n : ℕ) (hn : n ≤ 100) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B :=
  bound_of_hits_zero n 10 (ok10_sound 10 n (ok10_le_100 ⟨n, Nat.lt_succ_of_le hn⟩))

private lemma all_bounded
    (h1 : ∀ m r : ℕ, 10 < m → m + 3 ≤ r → 2 * r ≤ 3 * m → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m ^ 2 - r) ≤ B)
    (h2 : ∀ m r : ℕ, 10 < m → 3 * m < 2 * r → r ≤ 2 * m - 2 → ∃ B : ℕ, ∀ k : ℕ, g^[k] (m ^ 2 - r) ≤ B) :
    ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ 100
    · exact bound_le_100 n hle
    · have hgt : 100 < n := by omega
      have hpos : 0 < n := by omega
      set m := csqrt n
      set r := m ^ 2 - n
      obtain ⟨h_le_sq, h_gt_prev⟩ := csqrt_bounds n
      have h_le_sq' : n ≤ m ^ 2 := h_le_sq
      have hprev : (m - 1) ^ 2 < n := h_gt_prev hpos
      have hm_gt : 10 < m := by
        by_contra hc
        have : m ^ 2 ≤ 100 := by nlinarith
        omega
      have hm_sub : m - 1 + 1 = m := by omega
      have hr_le : r ≤ 2 * m - 2 := by
        have hm2' : 2 * m - 1 + 1 = 2 * m := by omega
        have hm2 : m ^ 2 = (m - 1) ^ 2 + (2 * m - 1) := by
          nlinarith [sq m, sq (m - 1)]
        omega
      have hn_eq : n = m ^ 2 - r := by omega
      have hgn : g n = m * r := by
        unfold g
        rfl
      by_cases h1r : r < m
      · apply bound_of_step_bound n
        apply ih (g n)
        rw [hgn]
        have hmul : m * r ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
        have hsq : m * (m - 1) + m = m ^ 2 := by
          nlinarith [sq m]
        omega
      · by_cases h2r : r = m
        · apply bound_of_hits_zero n 2
          change g (g n) = 0
          rw [hgn, h2r, ← sq, g_sq]
        · by_cases h3r : r = m + 1
          · apply bound_of_hits_zero n 3
            change g (g (g n)) = 0
            have h1' : g n = m ^ 2 + m := by
              rw [hgn, h3r]
              ring
            have hc1 : csqrt (m ^ 2 + m) = m + 1 := by
              apply csqrt_eq_of_between (by simp; omega) (by nlinarith) (by omega)
            have h2' : g (g n) = (m + 1) ^ 2 := by
              rw [h1']
              unfold g
              rw [hc1]
              have hsub : (m + 1) ^ 2 - (m ^ 2 + m) = m + 1 :=
                Nat.sub_eq_of_eq_add (by ring)
              rw [hsub]
              ring
            rw [h2', g_sq]
          · by_cases h4r : r = m + 2
            · apply bound_of_step_bound n
              apply bound_of_step_bound (g n)
              have h1' : g n = m ^ 2 + 2 * m := by
                rw [hgn, h4r]
                ring
              have hc1 : csqrt (m ^ 2 + 2 * m) = m + 1 := by
                apply csqrt_eq_of_between (by simp; omega) (by nlinarith) (by omega)
              have h2' : g (g n) = m + 1 := by
                rw [h1']
                unfold g
                rw [hc1]
                have hsub : (m + 1) ^ 2 - (m ^ 2 + 2 * m) = 1 :=
                  Nat.sub_eq_of_eq_add (by ring)
                rw [hsub]
                ring
              rw [h2']
              have hlt_m1 : m + 1 < n := by
                nlinarith [sq (m - 1)]
              exact ih (m + 1) hlt_m1
            · rw [hn_eq]
              by_cases hmid : 2 * r ≤ 3 * m
              · exact h1 m r hm_gt (by omega) hmid
              · exact h2 m r hm_gt (by omega) hr_le

/-- Lower strictly ascending core `m + 3 ≤ r` with `2 * r ≤ 3 * m`. -/
def H1 : Prop :=
  ∀ m r : ℕ, 10 < m → m + 3 ≤ r → 2 * r ≤ 3 * m →
    ∃ B : ℕ, ∀ k : ℕ, g^[k] (m ^ 2 - r) ≤ B

/-- Upper strictly ascending core `3 * m < 2 * r` with `r ≤ 2 * m - 2`. -/
def H2 : Prop :=
  ∀ m r : ℕ, 10 < m → 3 * m < 2 * r → r ≤ 2 * m - 2 →
    ∃ B : ℕ, ∀ k : ℕ, g^[k] (m ^ 2 - r) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a219960_R1.H2 := fun h1 h2 n _ => all_bounded h1 h2 n

end OMA.R_oeis_a219960_R1_H2_R1
