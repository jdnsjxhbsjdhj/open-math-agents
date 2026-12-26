import OMAReductions.R_mo_212985_R1_H1_R1

private noncomputable def pref (n : ℕ) : ℤ :=
  ∑ i ∈ (Finset.Icc 1 (n : ℤ)).filter (fun i => i.toNat.Prime), i

private abbrev isP (n : ℕ) := 2 ≤ n ∧ n.minFac = n

private theorem update (n : ℕ) :
    pref (n+1) = if isP (n+1) then (↑(n+1 : ℕ) : ℤ) + pref n else pref n := by
  have hi : Finset.Icc (1 : ℤ) (↑(n+1 : ℕ) : ℤ) =
      insert (↑(n+1 : ℕ) : ℤ) (Finset.Icc 1 (n : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hne : (↑(n+1 : ℕ) : ℤ) ∉ (Finset.Icc 1 (n : ℤ)).filter (fun i => i.toNat.Prime) :=
    fun h => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega
  unfold pref
  rw [hi, Finset.filter_insert, Int.toNat_natCast]
  by_cases h : (n+1).Prime
  · rw [if_pos h, if_pos (Nat.prime_def_minFac.mp h), Finset.sum_insert hne]
  · rw [if_neg h, if_neg (mt Nat.prime_def_minFac.mpr h)]

private abbrev test (b s : ℤ) :=
  s ∣ 2 * b * (b + 1) →
    let d := (2 * b + 1)^2 - 8 * s
    d = 41 ∨ d = 1233 ∨ d = 1601 ∨ d = 1801

private def scan : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | k+1, n, s =>
    if isP (n+1) then scan k (n+1) ((↑(n+1 : ℕ) : ℤ) + s)
    else decide (test (↑(n+1 : ℕ) : ℤ) s) && scan k (n+1) s

private theorem sound (k n : ℕ) (h : scan k n (pref n) = true) (b : ℕ)
    (lo : n < b) (hi : b ≤ n+k) (hc : ¬b.Prime) : test b (pref b) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i hp
      have hn : n+1 ≠ b := fun e => hc (e ▸ Nat.prime_def_minFac.mpr hp)
      apply ih (n+1) _ (by omega) (by omega)
      rwa [update, if_pos hp]
    · rename_i hp
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : b = n+1
      · subst b
        rw [update, if_neg hp]
        exact of_decide_eq_true ha
      · apply ih (n+1) _ (by omega) (by omega)
        rwa [update, if_neg hp]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked : scan 999 1 0 = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_212985_R1_H1_R1.H1 := by
  intro b lo hi hc
  have hu : pref 1 = 0 := by norm_num [pref, Finset.Icc_self, Finset.filter_singleton]
  have hs := sound 999 1 (by rw [hu]; exact checked) b.toNat (by omega) (by omega) hc
  unfold pref at hs
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ b)] at hs
  exact hs
