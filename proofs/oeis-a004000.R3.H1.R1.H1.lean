import OMAReductions.R_oeis_a004000_R3_H1_R1

/-!
Check monotone lists of nonzero decimal digits recursively, without constructing
the intervening natural numbers. The accepted orbits reach one of four checked
periodic points. Insertion sort supplies a kernel-computable RATS step.
-/

namespace A004000Cycles

open OMA.S_oeis_a004000

private def step (m : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 (m + rev m)).insertionSort (· ≤ ·)).reverse

private theorem step_eq : step = rats := by
  funext m
  unfold step rats sortDigits
  rw [List.mergeSort_eq_insertionSort]

private def anchor (m : ℕ) : Bool := decide (m = 0 ∨ m = 117 ∨ m = 111177 ∨ m = 1111113)

private theorem anchor_period {m : ℕ} (h : anchor m = true) :
    ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m := by
  have ho : m = 0 ∨ m = 117 ∨ m = 111177 ∨ m = 1111113 := of_decide_eq_true h
  rw [← step_eq]
  rcases ho with rfl | rfl | rfl | rfl
  · exact ⟨0, 1, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide⟩
  · exact ⟨0, 3, by decide, by decide⟩

private def hit : ℕ → ℕ → Bool
  | 0, m => anchor m
  | fuel + 1, m => anchor m || hit fuel (step m)

private theorem hit_sound {fuel m : ℕ} (h : hit fuel m = true) :
    ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m := by
  induction fuel generalizing m with
  | zero => exact anchor_period h
  | succ fuel ih =>
    simp only [hit, Bool.or_eq_true] at h
    rcases h with ha | hs
    · exact anchor_period ha
    · obtain ⟨i, p, hp, he⟩ := ih hs
      exact OMA.R_oeis_a004000_R3.lift_repeat m 1 1 i p (by decide) hp
        (by simpa only [Function.iterate_one, step_eq] using he)

private def wordsCheck (test : List ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => test []
  | n + 1, hi => (List.range hi).all fun d =>
    wordsCheck (fun tail => test ((d + 1) :: tail)) n (d + 1)

private theorem wordsCheck_sound {l : List ℕ} {hi : ℕ} {test : List ℕ → Bool}
    (hs : l.SortedGE) (hd : ∀ x ∈ l, 0 < x ∧ x ≤ hi)
    (hc : wordsCheck test l.length hi = true) : test l = true := by
  induction l generalizing hi test with
  | nil => exact hc
  | cons d l ih =>
    have hpair := List.pairwise_cons.mp hs.pairwise
    have hdi := hd d (by simp)
    have he : d - 1 + 1 = d := by omega
    simp only [List.length_cons, wordsCheck, List.all_eq_true] at hc
    have hn := hc (d - 1) (List.mem_range.mpr (by omega))
    rw [he] at hn
    exact ih hpair.2.sortedGE
      (fun x hx => ⟨(hd x (List.mem_cons_of_mem _ hx)).1, hpair.1 x hx⟩) hn

private def checkWord (l : List ℕ) : Bool :=
  if l.sum % 9 = 0 then hit 24 (Nat.ofDigits 10 l) else true



set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_1 : wordsCheck (fun l => checkWord (1 :: l)) 0 1 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_2 : wordsCheck (fun l => checkWord (2 :: l)) 0 2 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_3 : wordsCheck (fun l => checkWord (3 :: l)) 0 3 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_4 : wordsCheck (fun l => checkWord (4 :: l)) 0 4 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_5 : wordsCheck (fun l => checkWord (5 :: l)) 0 5 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_6 : wordsCheck (fun l => checkWord (6 :: l)) 0 6 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_7 : wordsCheck (fun l => checkWord (7 :: l)) 0 7 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_8 : wordsCheck (fun l => checkWord (8 :: l)) 0 8 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_9 : wordsCheck (fun l => checkWord (9 :: l)) 0 9 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_1 : wordsCheck (fun l => checkWord (1 :: l)) 1 1 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_2 : wordsCheck (fun l => checkWord (2 :: l)) 1 2 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_3 : wordsCheck (fun l => checkWord (3 :: l)) 1 3 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_4 : wordsCheck (fun l => checkWord (4 :: l)) 1 4 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_5 : wordsCheck (fun l => checkWord (5 :: l)) 1 5 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_6 : wordsCheck (fun l => checkWord (6 :: l)) 1 6 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_7 : wordsCheck (fun l => checkWord (7 :: l)) 1 7 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_8 : wordsCheck (fun l => checkWord (8 :: l)) 1 8 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_9 : wordsCheck (fun l => checkWord (9 :: l)) 1 9 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_1 : wordsCheck (fun l => checkWord (1 :: l)) 2 1 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_2 : wordsCheck (fun l => checkWord (2 :: l)) 2 2 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_3 : wordsCheck (fun l => checkWord (3 :: l)) 2 3 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_4 : wordsCheck (fun l => checkWord (4 :: l)) 2 4 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_5 : wordsCheck (fun l => checkWord (5 :: l)) 2 5 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_6 : wordsCheck (fun l => checkWord (6 :: l)) 2 6 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_7 : wordsCheck (fun l => checkWord (7 :: l)) 2 7 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_8 : wordsCheck (fun l => checkWord (8 :: l)) 2 8 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_9 : wordsCheck (fun l => checkWord (9 :: l)) 2 9 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_1 : wordsCheck (fun l => checkWord (1 :: l)) 3 1 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_2 : wordsCheck (fun l => checkWord (2 :: l)) 3 2 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_3 : wordsCheck (fun l => checkWord (3 :: l)) 3 3 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_4 : wordsCheck (fun l => checkWord (4 :: l)) 3 4 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_5 : wordsCheck (fun l => checkWord (5 :: l)) 3 5 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_6 : wordsCheck (fun l => checkWord (6 :: l)) 3 6 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_7 : wordsCheck (fun l => checkWord (7 :: l)) 3 7 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_8 : wordsCheck (fun l => checkWord (8 :: l)) 3 8 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_9 : wordsCheck (fun l => checkWord (9 :: l)) 3 9 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_1 : wordsCheck (fun l => checkWord (1 :: l)) 4 1 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_2 : wordsCheck (fun l => checkWord (2 :: l)) 4 2 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_3 : wordsCheck (fun l => checkWord (3 :: l)) 4 3 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_4 : wordsCheck (fun l => checkWord (4 :: l)) 4 4 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_5 : wordsCheck (fun l => checkWord (5 :: l)) 4 5 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_6 : wordsCheck (fun l => checkWord (6 :: l)) 4 6 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_7 : wordsCheck (fun l => checkWord (7 :: l)) 4 7 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_8 : wordsCheck (fun l => checkWord (8 :: l)) 4 8 = true := by decide +kernel


set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_9 : wordsCheck (fun l => checkWord (9 :: l)) 4 9 = true := by decide +kernel


private theorem blocks {n d : ℕ} (hn : n ≤ 4) (hd : 0 < d) (hd9 : d ≤ 9) :
    wordsCheck (fun l => checkWord (d :: l)) n d = true := by
  interval_cases n <;> interval_cases d
  · exact block_0_1
  · exact block_0_2
  · exact block_0_3
  · exact block_0_4
  · exact block_0_5
  · exact block_0_6
  · exact block_0_7
  · exact block_0_8
  · exact block_0_9
  · exact block_1_1
  · exact block_1_2
  · exact block_1_3
  · exact block_1_4
  · exact block_1_5
  · exact block_1_6
  · exact block_1_7
  · exact block_1_8
  · exact block_1_9
  · exact block_2_1
  · exact block_2_2
  · exact block_2_3
  · exact block_2_4
  · exact block_2_5
  · exact block_2_6
  · exact block_2_7
  · exact block_2_8
  · exact block_2_9
  · exact block_3_1
  · exact block_3_2
  · exact block_3_3
  · exact block_3_4
  · exact block_3_5
  · exact block_3_6
  · exact block_3_7
  · exact block_3_8
  · exact block_3_9
  · exact block_4_1
  · exact block_4_2
  · exact block_4_3
  · exact block_4_4
  · exact block_4_5
  · exact block_4_6
  · exact block_4_7
  · exact block_4_8
  · exact block_4_9


theorem finite : OMA.R_oeis_a004000_R3_H1_R1.H1 := by
  intro m hsort hmod hlen
  by_cases hm : m = 0
  · subst m
    exact anchor_period (m := 0) (by decide)
  have hnonempty : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hpos (d : ℕ) (hd : d ∈ Nat.digits 10 m) : 0 < d :=
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hm)).trans_le
      (hsort.pairwise.rel_getLast hd)
  obtain ⟨d, l, he⟩ := List.exists_cons_of_ne_nil hnonempty
  have hd : d ∈ Nat.digits 10 m := by rw [he]; simp
  have hmax : d ≤ 9 := Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd)
  have hsize : l.length ≤ 4 := by rw [he] at hlen; simp only [List.length_cons] at hlen; omega
  have hpair := List.pairwise_cons.mp ((he ▸ hsort : (d :: l).SortedGE).pairwise)
  have hbound (x : ℕ) (hx : x ∈ l) : 0 < x ∧ x ≤ d :=
    ⟨hpos x (by rw [he]; exact List.mem_cons_of_mem d hx), hpair.1 x hx⟩
  have hc : checkWord (d :: l) = true :=
    wordsCheck_sound (l := l) (hi := d) (test := fun tail => checkWord (d :: tail))
      hpair.2.sortedGE hbound (blocks hsize (hpos d hd) hmax)
  have hm' : Nat.ofDigits 10 (d :: l) = m := by rw [← he, Nat.ofDigits_digits]
  have hsum : (d :: l).sum % 9 = 0 := by
    have hnine := Nat.modEq_nine_digits_sum m
    change m % 9 = (Nat.digits 10 m).sum % 9 at hnine
    rw [← he, ← hnine, hmod]
  unfold checkWord at hc
  rw [if_pos hsum, hm'] at hc
  exact hit_sound hc

end A004000Cycles

theorem OMA.solution : OMA.R_oeis_a004000_R3_H1_R1.H1 := A004000Cycles.finite
