import OMAReductions.R_oeis_a354727_R1

-- Step oeis-a354727.R1.H2: hypothesis H2 of reduction oeis-a354727.R1
-- Credit: @derek1403
-- With newest term h >= 2, the number m = h (B + 1) for B larger than the sum of the earlier
-- terms and of the absolute differences is admissible: it is new, shares the factor h, and
-- m - h = h B exceeds every earlier difference. So the infimum is admissible, each new term
-- is not among the earlier ones (and is again >= 2), every list of terms has no duplicates,
-- and a m, a n sit at positions m - 1, n - 1 of the list terms (max m n).

open OMA.S_oeis_a354727 in
theorem OMA.solution : OMA.R_oeis_a354727_R1.H2 := by
  unfold OMA.R_oeis_a354727_R1.H2
  let Adm : List ℕ → Set ℕ := fun l => {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    (m : ℤ) - (l.headD 0 : ℤ) ∉ diffs l}
  have nonempty : ∀ l : List ℕ, 2 ≤ l.headD 0 → (Adm l).Nonempty := by
    intro l hh
    set h := l.headD 0
    set s := l.sum
    set S := ((diffs l).map Int.natAbs).sum
    refine ⟨h * (s + S + 1 + 1), by positivity, ?_, ?_, ?_⟩
    · intro hm
      have := List.le_sum_of_mem hm
      change h * (s + S + 1 + 1) ≤ s at this
      nlinarith
    · rw [Nat.gcd_eq_right ⟨s + S + 1 + 1, rfl⟩]; omega
    · intro hin
      have hd : ((h * (s + S + 1 + 1) : ℕ) : ℤ) - (h : ℤ) = ((h * (s + S + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hd] at hin
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := Int.natAbs) hin)
      rw [Int.natAbs_natCast] at this
      change h * (s + S + 1) ≤ S at this
      nlinarith
  have hnext : ∀ l : List ℕ, 2 ≤ l.headD 0 → next l ∈ Adm l := fun l hl => Nat.sInf_mem (nonempty l hl)
  have step : ∀ l : List ℕ, 2 ≤ l.headD 0 → 2 ≤ (next l :: l).headD 0 := by
    intro l hl
    obtain ⟨hpos, _, hg, _⟩ := hnext l hl
    change 2 ≤ next l
    have : next l ≠ 1 := fun h1 => by rw [h1, Nat.gcd_one_left] at hg; omega
    omega
  have hP : ∀ k, 2 ≤ (terms k).headD 0 ∧ (terms k).length = k + 2 ∧ (terms k).Nodup := by
    intro k
    induction k with
    | zero => exact ⟨by decide, rfl, by decide⟩
    | succ k ih =>
      change 2 ≤ (next (terms k) :: terms k).headD 0 ∧ (next (terms k) :: terms k).length = k + 1 + 2 ∧
        (next (terms k) :: terms k).Nodup
      refine ⟨step _ ih.1, by rw [List.length_cons, ih.2.1], ?_⟩
      exact List.nodup_cons.mpr ⟨(hnext _ ih.1).2.1, ih.2.2⟩
  have hpre : ∀ k d, ∃ t, (terms (k + d)).reverse = (terms k).reverse ++ t := by
    intro k d
    induction d with
    | zero => exact ⟨[], by simp⟩
    | succ d ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t ++ [next (terms (k + d))], ?_⟩
      change (next (terms (k + d)) :: terms (k + d)).reverse = _
      rw [List.reverse_cons, ht, List.append_assoc]
  have hval : ∀ m n, 1 ≤ m → m ≤ n → a m = (terms n).reverse.getD (m - 1) 0 := by
    intro m n hm hmn
    obtain ⟨t, ht⟩ := hpre m (n - m)
    rw [show m + (n - m) = n by omega] at ht
    unfold a
    rw [if_neg (by omega), ht, List.getD_append _ _ _ _ (by rw [List.length_reverse, (hP m).2.1]; omega)]
  have key : ∀ m n, 1 ≤ m → m ≤ n → a m = a n → m = n := by
    intro m n hm hmn he
    rw [hval m n hm hmn, hval n n (by omega) le_rfl] at he
    have h1 : m - 1 < (terms n).reverse.length := by rw [List.length_reverse, (hP n).2.1]; omega
    have h2 : n - 1 < (terms n).reverse.length := by rw [List.length_reverse, (hP n).2.1]; omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at he
    have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (hP n).2.2)).mp he
    omega
  intro m hm n hn he
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  rcases le_total m n with h | h
  · exact key m n hm h he
  · exact (key n m hn h he.symm).symm
