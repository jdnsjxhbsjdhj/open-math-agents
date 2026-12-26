import OMAReductions.R_oeis_a263267_R1_H2_R1_H4_R1

/-!
Leaf `oeis-a263267.R1.H2.R1.H4.R1.H1`.  The hypothesis is not needed: for `z ≤ 300` we take
`z' = 358` and `B' = 399`.  Every `m ≥ 400` descends to `358` under `n ↦ n - d(n)`:
* the window `[400, 441) = [20², 21²)` is checked case by case (at most 22 steps each);
* for `m ≥ 441 = 21²` one has `m - d(m) ≥ 400` (divisor bound `d(m) ≤ 20 + m / 21`), so strong
  induction lifts the window to the whole tail.
-/

open OMA.S_oeis_a263267

/-- Each divisor is at most `r`, or its cofactor is at most `m / (r + 1)`. -/
theorem OMA.a263267_H4R1H1_card_divisors_le (r m : ℕ) (hm : 0 < m) :
    (Nat.divisors m).card ≤ r + m / (r + 1) := by
  classical
  have hsplit : Nat.divisors m ⊆
      Finset.Icc 1 r ∪ (Finset.Icc 1 (m / (r + 1))).image (fun e => m / e) := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rcases le_or_gt d r with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd0, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Nat.div_div_self hdm hm.ne'⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
      · exact Nat.div_le_div_left (by omega) (by omega)
  calc (Nat.divisors m).card
      ≤ (Finset.Icc 1 r ∪ (Finset.Icc 1 (m / (r + 1))).image (fun e => m / e)).card :=
        Finset.card_le_card hsplit
    _ ≤ (Finset.Icc 1 r).card + ((Finset.Icc 1 (m / (r + 1))).image (fun e => m / e)).card :=
        Finset.card_union_le _ _
    _ ≤ r + m / (r + 1) := by
        apply Nat.add_le_add
        · simp
        · exact Finset.card_image_le.trans (by simp)

/-- `m - d(m) ≥ 400` for `m ≥ 441`. -/
theorem OMA.a263267_H4R1H1_bound (m : ℕ) (hm : 441 ≤ m) : 400 ≤ A049820 m := by
  have hc : (Nat.divisors m).card ≤ 20 + m / 21 :=
    OMA.a263267_H4R1H1_card_divisors_le 20 m (by omega)
  unfold A049820
  omega

/-- Finite window: every `x ∈ [400, 441)` reaches `358` (in at most 22 steps). -/
theorem OMA.a263267_H4R1H1_window :
    ∀ x : ℕ, 400 ≤ x → x < 441 → ∃ j ≤ x, A049820^[j] x = 358 := by
  intro x h1 h2
  interval_cases x
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · exact ⟨12, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨14, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · exact ⟨14, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨15, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by decide +kernel⟩
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · exact ⟨16, by norm_num, by decide +kernel⟩
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by decide +kernel⟩
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩
  · exact ⟨18, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩
  · exact ⟨19, by norm_num, by decide +kernel⟩
  · exact ⟨8, by norm_num, by decide +kernel⟩
  · exact ⟨20, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩
  · exact ⟨18, by norm_num, by decide +kernel⟩
  · exact ⟨10, by norm_num, by decide +kernel⟩
  · exact ⟨21, by norm_num, by decide +kernel⟩
  · exact ⟨10, by norm_num, by decide +kernel⟩
  · exact ⟨22, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩

/-- Tail: every `m ≥ 400` reaches `358`. -/
theorem OMA.a263267_H4R1H1_tail :
    ∀ m : ℕ, 400 ≤ m → ∃ j ≤ m, A049820^[j] m = 358 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hlt : m < 441
    · exact OMA.a263267_H4R1H1_window m hm hlt
    · push_neg at hlt
      have hb := OMA.a263267_H4R1H1_bound m hlt
      have hcard : 0 < (Nat.divisors m).card :=
        Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
      have hlt' : A049820 m < m := by unfold A049820; omega
      obtain ⟨j, hj, hjz⟩ := ih (A049820 m) hlt' hb
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hjz

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1_H4_R1.H1 := by
  intro z B hz _
  refine ⟨358, 399, by omega, ?_⟩
  intro m hm
  exact OMA.a263267_H4R1H1_tail m (by omega)
