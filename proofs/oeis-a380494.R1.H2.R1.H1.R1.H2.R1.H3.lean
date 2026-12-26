import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo
open OMA.S_oeis_a380494 OMA.T81Permutation OMA.A380494

private def row (i : ℕ) : ℕ :=
  [1,2,3,4,5,6,7,8,9,10,12,16,24,14,18,20,15,21,28,11,27,30,32,
   36,40,25,48,13,35,45,50,42,49,56,60,63,70,64,22,55,33,77,75,26,
   54,80,72,90,100,34,88,17,81,110,39,52,96,112,65,84,78,128,108,
   120,44,99,19].getD i 0

private def ds (n : ℕ) := (Nat.digits 10 n).sum

private lemma splitDigit (n : ℕ) : ds n = n % 10 + ds (n / 10) := by
  by_cases h : n = 0
  · subst n; simp [ds]
  · unfold ds
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h)]
    rfl

private def driver (n : ℕ) := n % 10 + (n / 10 % 10 + n / 10 / 10) + 1

private lemma drive (n : ℕ) (hn : n < 1000) :
    (Nat.digits 10 n).sum + 1 = driver n := by
  change ds n + 1 = _
  rw [splitDigit n, splitDigit (n / 10), splitDigit (n / 10 / 10),
    Nat.mod_eq_of_lt (show n / 10 / 10 < 10 by omega),
    show n / 10 / 10 / 10 = 0 by omega]
  simp [driver, ds]

set_option maxHeartbeats 2000000 in
private lemma rows : ∀ i : Fin 66,
    row i < 1000 ∧ driver (row i) ≤ 19 ∧
    0 < row (i.val+1) ∧ driver (row i) ∣ row (i.val+1) ∧
    (∀ j : Fin (i.val+1), row j ≠ row (i.val+1)) ∧
    (∀ m : Fin (row (i.val+1)), 0 < m.val → driver (row i) ∣ m.val →
      ∃ j : Fin (i.val+1), row j = m.val) := by
  decide +kernel

private lemma earlyTerm (i : ℕ) (hi : i ≤ 66) : a (i+1) = row i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact x0
    | succ k =>
      obtain ⟨hbound, _, pos, div, fresh, small⟩ := rows ⟨k, by omega⟩
      have eq : (Nat.digits 10 (a (k+1))).sum + 1 = driver (row k) := by
        rw [ih k (by omega) (by omega), drive _ hbound]
      apply le_antisymm
      · apply greedyLe (k := k)
        refine ⟨pos, ?_, ?_⟩
        · intro j hj
          rw [ih j (by omega) (by omega)]
          exact fresh ⟨j, Nat.lt_succ_of_le hj⟩
        · rw [eq]; exact div
      · by_contra! lt
        obtain ⟨hp,hn,hd⟩ := step k
        change (Nat.digits 10 (a (k+1))).sum + 1 ∣ a (k+1+1) at hd
        rw [eq] at hd
        obtain ⟨j,hj⟩ := small ⟨_,lt⟩ hp hd
        exact hn j.val (Nat.le_of_lt_succ j.isLt) ((ih j.val j.isLt (le_trans (show j.val ≤ k + 1 from j.isLt.le) hi)).trans hj)

theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro p i big _ prime trigger first
  constructor
  · by_contra! hi
    obtain ⟨h, b, _⟩ := rows ⟨i,hi⟩
    rw [earlyTerm i (by omega), drive _ h] at trigger
    exact big.not_ge (trigger ▸ b)
  · have unused : ∀ j ≤ i, a (j+1) ≠ p := by
      rintro (_ | j) hj e
      · have one : a (0+1) = 1 := x0
        omega
      · exact first j hj ((driver_of_prime (i := j) (e.symm ▸ prime)).trans e)
    apply le_antisymm
    · exact greedyLe (k := i) (m := p) ⟨prime.pos, unused, by rw [trigger]⟩
    · exact Nat.le_of_dvd (step i).1 (trigger ▸ (step i).2.2)
