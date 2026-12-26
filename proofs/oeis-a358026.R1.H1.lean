import OMAReductions.R_oeis_a358026_R1

-- Step oeis-a358026.R1.H1: hypothesis H1 of reduction oeis-a358026.R1
-- Credit: @derek1403
-- Invariant on the list of earlier terms: it contains 1, all entries are positive and the two
-- newest are at least 2. Then each rule case has a large admissible candidate (a big multiple
-- of i j, a big prime, or a big multiple of a prime of j not dividing i), so the infimum is an
-- admissible m, positive and not 1. Hence every a n with n >= 1 is an entry of the list.

open OMA.S_oeis_a358026 in
theorem OMA.solution : OMA.R_oeis_a358026_R1.H1 := by
  unfold OMA.R_oeis_a358026_R1.H1
  let P : List ℕ → Prop := fun l =>
    1 ∈ l ∧ (∀ x ∈ l, 0 < x) ∧ 2 ≤ l.getD 0 0 ∧ 2 ≤ l.getD 1 0
  have big : ∀ l : List ℕ, ∀ m, l.sum < m → m ∉ l := by
    intro l m hm hml
    have := List.le_sum_of_mem hml
    omega
  have nonempty : ∀ l : List ℕ, P l →
      {m : ℕ | 0 < m ∧ m ∉ l ∧ Rule (l.getD 1 0) (l.getD 0 0) m}.Nonempty := by
    intro l ⟨_, _, hj, hi⟩
    set i := l.getD 1 0
    set j := l.getD 0 0
    set s := l.sum
    by_cases g : Nat.gcd i j = 1
    · refine ⟨i * j * (s + 1), by positivity, big l _ (show s < _ from Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_mul_of_pos_left _ (by positivity))), Or.inl ⟨g, ?_, ?_⟩⟩
      · rw [Nat.gcd_eq_right ⟨j * (s + 1), by ring⟩]; omega
      · rw [Nat.gcd_eq_right ⟨i * (s + 1), by ring⟩]; omega
    · have g1 : 1 < Nat.gcd i j := by
        have : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left _ (by omega)
        omega
      by_cases hall : ∀ p : ℕ, p.Prime → p ∣ j → p ∣ i
      · obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (i + j + s + 1)
        have hqi : ¬ q ∣ i := fun h => by have := Nat.le_of_dvd (by omega) h; omega
        have hqj : ¬ q ∣ j := fun h => by have := Nat.le_of_dvd (by omega) h; omega
        refine ⟨q, hq.pos, big l _ (show s < q by omega), Or.inr (Or.inl ⟨g1, hall, ?_, ?_⟩)⟩
        · exact (Nat.Prime.coprime_iff_not_dvd hq).mpr hqi
        · exact (Nat.Prime.coprime_iff_not_dvd hq).mpr hqj
      · push_neg at hall
        obtain ⟨p, hp, hpj, hpi⟩ := hall
        refine ⟨p * (s + 1), Nat.mul_pos hp.pos (by omega),
          big l _ (show s < _ from Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_mul_of_pos_left _ hp.pos)),
          Or.inr (Or.inr ⟨g1, ⟨p, hp, hpj, hpi⟩, p, hp, hpj, hpi, dvd_mul_right p _⟩)⟩
  have step : ∀ l : List ℕ, P l → P (next l :: l) := by
    intro l hl
    have hmem := Nat.sInf_mem (nonempty l hl)
    obtain ⟨hpos, hnot, _⟩ := hmem
    change 0 < next l at hpos
    change next l ∉ l at hnot
    obtain ⟨h1, hall, hj, _⟩ := hl
    refine ⟨List.mem_cons_of_mem _ h1, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpos
      · exact hall x hx
    · change 2 ≤ next l
      have : next l ≠ 1 := fun h => hnot (h ▸ h1)
      omega
    · exact hj
  have hP : ∀ k, P (terms k) ∧ (terms k).length = k + 3 := by
    intro k
    induction k with
    | zero => exact ⟨⟨by decide, by decide, by decide, by decide⟩, rfl⟩
    | succ k ih =>
      refine ⟨step _ ih.1, ?_⟩
      change (next (terms k) :: terms k).length = k + 1 + 3
      rw [List.length_cons, ih.2]
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ (terms n).reverse.getD (n - 1) 0
  have hlen : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, (hP n).2]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact (hP n).1.2.1 _ (List.mem_reverse.mp (List.getElem_mem hlen))
