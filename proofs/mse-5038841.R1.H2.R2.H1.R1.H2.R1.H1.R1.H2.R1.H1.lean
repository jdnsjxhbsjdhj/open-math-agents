import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1

-- Step mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou

-- Adapted from Furanmai's proof for 327680 ≤ a 0 < 655360 (Apache-2.0):
-- https://github.com/lefttosolve2/open-math-agents/blob/4ae20ba1fbe8f15f73de47f0f90bef1d2c282a5d/proofs/mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1.lean
-- Modified to check the 64 quotients from 64 to 127 and use 90 suffix terms.

-- The first eleven halvings have the same parity pattern for all 64 starts in each residue.
-- On odd inputs we include the halving immediately after the odd step.
private def halfStep (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def prefixPair : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, u, v => (u, v)
  | t+1, u, v =>
    if v % 2 = 0 then prefixPair t (u/2) (v/2)
    else prefixPair t (3*u/2) ((3*v+1)/2)

private lemma prefixPair_spec (a : ℕ → ℕ)
    (step : ∀ x, x ∈ Set.range a → halfStep x ∈ Set.range a)
    (q t u v : ℕ) (hu : 2^t ∣ u) (h : u*q+v ∈ Set.range a) :
    (prefixPair t u v).1*q + (prefixPair t u v).2 ∈ Set.range a := by
  induction t generalizing u v with
  | zero => exact h
  | succ t ih =>
    obtain ⟨w, rfl⟩ := hu
    rw [pow_succ]
    rw [pow_succ] at h
    have hx := step _ h
    let b := 2^t*w
    rw [show 2^t*2*w = b*2 by dsimp [b]; ring] at hx ⊢
    rw [prefixPair]
    unfold halfStep at hx
    rw [show b*2*q = b*q*2 by ring] at hx
    split
    next hv =>
      rw [if_pos (by omega), show (b*q*2 + v)/2 = b*q + v/2 by omega] at hx
      rw [show b*2/2 = b by omega]
      exact ih b _ ⟨w, rfl⟩ hx
    next hv =>
      rw [if_neg (by omega), show (3*(b*q*2+v)+1)/2 = 3*b*q + (3*v+1)/2 by
        rw [show 3*b*q = 3*(b*q) by ring]; omega] at hx
      rw [show 3*(b*2)/2 = 3*b by omega]
      exact ih (3*b) _ ⟨3*w, by dsimp [b]; ring⟩ hx

private def suffixCheck (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, x => decide (x < n) || decide (x % 5 = 0) || suffixCheck n t (halfStep x)

private lemma suffixCheck_false (a : ℕ → ℕ)
    (step : ∀ x, x ∈ Set.range a → halfStep x ∈ Set.range a)
    (hm : ∀ j, a 0 ≤ a j) (hf : ∀ j, a j % 5 ≠ 0)
    (t x : ℕ) (h : x ∈ Set.range a) : suffixCheck (a 0) t x = false := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨j, rfl⟩ := h
    simp only [suffixCheck, decide_eq_false (not_lt.mpr (hm j)), decide_eq_false (hf j),
      Bool.false_or, ih _ (step _ ⟨j, rfl⟩)]

private def survivorResidues : List ℕ := [27, 31, 159, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 719, 767, 799, 831, 871, 959,
   1087, 1151, 1179, 1231, 1247, 1279, 1327, 1351, 1407, 1439, 1627, 1727, 1819, 1919, 1951,
   1959, 2047, 2111, 2159, 2239, 2287, 2299, 2431, 2511, 2527, 2559, 2587, 2591, 2607, 2719,
   2791, 2799, 2879, 2907, 2919, 2927, 3071, 3231, 3239, 3279, 3391, 3431, 3519, 3559, 3567,
   3711, 3739, 3791, 3839, 3867, 3911, 3967, 4079, 4187, 4199, 4287, 4319, 4351, 4379, 4479,
   4507, 4711, 4719, 4859, 5087, 5119, 5147, 5151, 5167, 5279, 5351, 5359, 5439, 5567, 5599,
   5631, 5659, 5759, 5791, 5799, 5839, 5887, 5919, 5951, 5991, 6079, 6127, 6207, 6271, 6299,
   6351, 6367, 6399, 6427, 6447, 6471, 6527, 6559, 6759, 6847, 6939, 7039, 7071, 7079, 7167,
   7231, 7279, 7359, 7407, 7419, 7551, 7631, 7647, 7679, 7711, 7727, 7911, 7919, 7999, 8027,
   8039, 8047, 8127, 8159, 8191, 8319, 8351, 8359, 8399, 8447, 8511, 8551, 8639, 8679, 8687,
   8831, 8859, 8911, 8959, 8987, 9031, 9087, 9119, 9199, 9307, 9319, 9439, 9471, 9499, 9627,
   9727, 9831, 9839, 9967, 9979, 10207, 10239]

private def testBlock (i : ℕ) : Bool :=
  survivorResidues.all fun r =>
    let p := prefixPair 11 10240 r
    (List.range' (64 + 8*i) 8).all fun q =>
      suffixCheck (10240*q+r) 90 (p.1*q+p.2)

private lemma checkedBlock0 : testBlock 0 = true := by decide +kernel
private lemma checkedBlock1 : testBlock 1 = true := by decide +kernel
private lemma checkedBlock2 : testBlock 2 = true := by decide +kernel
private lemma checkedBlock3 : testBlock 3 = true := by decide +kernel
private lemma checkedBlock4 : testBlock 4 = true := by decide +kernel
private lemma checkedBlock5 : testBlock 5 = true := by decide +kernel
private lemma checkedBlock6 : testBlock 6 = true := by decide +kernel
private lemma checkedBlock7 : testBlock 7 = true := by decide +kernel

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a hlo hhi hr hm hrec hf
  have step : ∀ x, x ∈ Set.range a → halfStep x ∈ Set.range a := by
    rintro _ ⟨j, rfl⟩
    unfold halfStep
    split
    next hj => exact ⟨j+1, (hrec j).trans (if_pos hj)⟩
    next hj =>
      refine ⟨j+1+1, ?_⟩
      rw [hrec (j+1), hrec j, if_neg hj, if_pos (by omega)]
  let q := a 0 / 10240
  let r := a 0 % 10240
  have eq : 10240*q+r = a 0 := Nat.div_add_mod _ _
  have hq : 64 ≤ q ∧ q < 128 := by dsimp [q]; omega
  let i := (q-64)/8
  have hi : i < 8 := by dsimp [i]; omega
  have ok : testBlock i = true := by
    interval_cases i
    · exact checkedBlock0
    · exact checkedBlock1
    · exact checkedBlock2
    · exact checkedBlock3
    · exact checkedBlock4
    · exact checkedBlock5
    · exact checkedBlock6
    · exact checkedBlock7
  unfold testBlock at ok
  have hrow := List.all_eq_true.mp ok r (show r ∈ survivorResidues from hr)
  have mem : q ∈ List.range' (64 + 8*i) 8 :=
    List.mem_range'_1.mpr (by dsimp [i]; omega)
  have done := List.all_eq_true.mp hrow q mem
  have reach := prefixPair_spec a step q 11 10240 r (by decide) ⟨0, eq.symm⟩

  rw [eq, suffixCheck_false a step hm hf 90 _ reach] at done
  contradiction
