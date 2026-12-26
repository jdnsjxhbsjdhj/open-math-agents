import OMAReductions.R_oeis_a356037_R1_H1_R1_H2_R1

-- Credit: @StarrySky123123
/-!
Bound the number of four-tetrahedral exceptions below choose(559,3) by 241.
Each row of the computation uses separate bounds on the four indices. They
restrict only the search for witnesses. No completeness of the search is needed.
The low interval is counted by clearing one set bit of its exception mask at
a time. Every other interval has an empty exception mask.

The shift-and-union method was used by Natalia L. Skirrow in OEIS A356037
and by @Genbox for PollocksConjecture.pollock_tetrahedral.ncard_exceptions.
The interval approach and summand formula build on @xor2k's A356037.R2.H1.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a356037.R2.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/PollocksConjecture.pollock_tetrahedral.ncard_exceptions.lean (via LTS Wiki)

namespace TetraMasks

/-- If a lower bit of x is set then decrementing x preserves the bit at j. -/
private theorem keep_high {x i j : ℕ} (hij : i < j) (hi : x.testBit i = true) :
    (x - 1).testBit j = x.testBit j := by
  have hm : x % 2^j ≠ 0 := by
    intro h
    have hb := Nat.testBit_mod_two_pow x j i
    simp [h, hij, hi] at hb
  have hd : (x - 1)/2^j = x/2^j := by
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.sub_le x 1))
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr
    rw [Nat.mul_comm]
    have := Nat.div_add_mod x (2^j)
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd]

private def sweep : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => sweep n (x &&& (x - 1))

/-- Each step can remove at most one of the bits carrying elements of S. -/
private theorem card_bound {k x : ℕ} {S : Finset ℕ}
    (finish : sweep k x = 0) (bits : ∀ i ∈ S, x.testBit i = true) : S.card ≤ k := by
  induction k generalizing x S with
  | zero =>
    change x = 0 at finish
    subst x
    suffices S = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    simpa using bits i hi
  | succ k ih =>
    by_cases hs : S.Nonempty
    · let i := S.min' hs
      have hi : i ∈ S := S.min'_mem hs
      have h := ih (S := S.erase i) (x := x &&& (x - 1)) finish (by
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        have hij : i < j := lt_of_le_of_ne (S.min'_le j hj) hne.symm
        rw [Nat.testBit_and, keep_high hij (bits i hi), bits j hj]
        rfl)
      rw [Finset.card_erase_of_mem hi] at h
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private def tet (k : ℕ) := (k * (k - 1) / 2) * (k - 2) / 3

private theorem tet_spec (k : ℕ) : tet k = k.choose 3 := by
  have ht : k.choose 3 * 3 = k.choose 2 * (k - 2) := Nat.choose_succ_right_eq k 2
  rw [tet, ← Nat.choose_two_right, ← ht, Nat.mul_div_cancel _ (by decide : 0 < 3)]

private def ones (n : ℕ) := (1 <<< n) - 1

/-- Add one summand. The output origin is lo, while the input starts at 0. -/
private def advance (mask lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let t := tet (k + 2)
    advance mask lo k ||| (if t ≤ lo then mask >>> (lo - t) else mask <<< (t - lo))

private def Covered (d mask lo : ℕ) : Prop :=
  ∀ i : ℕ, mask.testBit i = true → ∃ v : Fin d → ℕ, ∑ j, (v j).choose 3 = lo + i

private theorem advance_spec {d mask : ℕ} (h : Covered d mask 0) (lo count : ℕ) :
    Covered (d + 1) (advance mask lo count) lo := by
  intro i hi
  induction count with
  | zero => simp [advance] at hi
  | succ k ih =>
    simp only [advance, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact ih hi
    have step : ∃ u, mask.testBit u = true ∧ (k + 2).choose 3 + u = lo + i := by
      rw [← tet_spec]
      split at hi
      · rw [Nat.testBit_shiftRight] at hi
        exact ⟨_, hi, by omega⟩
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
        exact ⟨_, hi.2, by omega⟩
    obtain ⟨u, hu, hu'⟩ := step
    obtain ⟨v, hv⟩ := h u hu
    refine ⟨Fin.cons (k + 2) v, ?_⟩
    rw [Fin.sum_univ_succ]
    change (k + 2).choose 3 + ∑ j, (v j).choose 3 = lo + i
    omega

private def triples (a b c : ℕ) := advance (advance (advance 1 0 a) 0 b) 0 c

/-- The i-th bit is set exactly when the restricted search missed lo+i in this window. -/
private def missing (lo width a b c d : ℕ) : ℕ :=
  let m := advance (triples a b c) lo d
  ones width ^^^ (m &&& ones width)

private theorem miss_bit {r lo width : ℕ} (a b c d : ℕ)
    (hl : lo ≤ r) (hr : r < lo + width)
    (hn : ¬ ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r) :
    (missing lo width a b c d).testBit (r - lo) = true := by
  have h0 : Covered 0 1 0 := by
    intro i hi
    have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi
    exact ⟨Fin.elim0, by simp [hz]⟩
  have h1 := advance_spec h0 0 a
  have h2 := advance_spec h1 0 b
  have h3 := advance_spec h2 0 c
  have hs : (advance (triples a b c) lo d).testBit (r - lo) = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨v, hv⟩ := advance_spec h3 lo d (r - lo) hb
    exact hn ⟨v, hv.trans (Nat.add_sub_of_le hl)⟩
  have ht : (ones width).testBit (r - lo) = true := by
    rw [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  dsimp only [missing]
  rw [Nat.testBit_xor, Nat.testBit_and, ht, hs]
  rfl

private theorem of_window {r lo width a b c d : ℕ}
    (empty : missing lo width a b c d = 0)
    (hl : lo ≤ r) (hr : r < lo + width) :
    ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r := by
  by_contra hn
  have hg := miss_bit a b c d hl hr hn
  simp [empty] at hg

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window0 : sweep 241 (missing 0 343868 99 129 129 127) = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window1 : missing 343868 2656132 110 158 194 262 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window2 : missing 3000000 3000000 120 177 220 330 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window3 : missing 6000000 4000000 130 195 255 391 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window4 : missing 10000000 5000000 130 203 300 448 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window5 : missing 15000000 5000000 140 223 330 493 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window6 : missing 20000000 5000000 140 223 330 531 = 0 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem window7 : missing 25000000 3956759 149 238 358 557 = 0 := by
  decide +kernel

end

/-- The seven upper windows have no gaps. -/
private theorem band (r : ℕ) (hl : 343868 ≤ r) (hu : r < 28956759) :
    ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r := by
  by_cases h₁ : r < 3000000
  · exact of_window window1 hl h₁
  by_cases h₂ : r < 6000000
  · exact of_window window2 (by omega) h₂
  by_cases h₃ : r < 10000000
  · exact of_window window3 (by omega) h₃
  by_cases h₄ : r < 15000000
  · exact of_window window4 (by omega) h₄
  by_cases h₅ : r < 20000000
  · exact of_window window5 (by omega) h₅
  by_cases h₆ : r < 25000000
  · exact of_window window6 (by omega) h₆
  exact of_window window7 (by omega) hu

/-- Every exception in the full range is a set bit of the first mask. -/
private theorem exception_bound {S : Finset ℕ}
    (small : ∀ r ∈ S, r < 28956759)
    (fails : ∀ r ∈ S, ¬ ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r) :
    S.card ≤ 241 := by
  apply card_bound window0
  intro r hr
  have h := fails r hr
  have low : r < 343868 := lt_of_not_ge fun hl => h (band r hl (small r hr))
  simpa only [Nat.sub_zero] using
    miss_bit (lo := 0) (width := 343868) 99 129 129 127 (Nat.zero_le r) low h

end TetraMasks

theorem OMA.solution : OMA.R_oeis_a356037_R1_H1_R1_H2_R1.H1 := by
  classical
  intro k hk hu
  apply Nat.le_trans (TetraMasks.exception_bound ?_ ?_) (show 241 ≤ k by omega)
  · intro r hr
    have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have cap := Nat.choose_le_choose 3 (show k + 3 ≤ 559 by omega)
    have endpt : Nat.choose 559 3 = 28956759 := by
      rw [← TetraMasks.tet_spec]
      decide
    exact hr'.trans_le (cap.trans endpt.le)
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
