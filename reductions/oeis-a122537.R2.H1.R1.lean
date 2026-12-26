import OMAReductions.R_oeis_a122537_R2

-- Credit: @MonMothma1ABY

/-!
# First-test obstructions in A122537

Count unordered representations of the first multiple, including diagonal
pairs, by their smaller summand. Distinct representations with the same
sum have distinct smaller summands. An upper bound for the first moment
alone can overcount. A third-order Bonferroni bound corrects for collisions
and is exact for multiplicities at most three.

The prefix certificate below checks both the greedy choices and the strict
inequality at every endpoint through 90. Above 90 the two moment estimates
are open sufficient conditions. Neither follows just from prefix testing.
-/

namespace OMA.R_oeis_a122537_R2_H1_R1

open OMA.S_oeis_a122537 Finset
open scoped Classical

/-- Verify a proposed term by checking only the skipped multiples. -/
lemma certify {t v : ℕ} {l : List ℕ} (ht : 1 ≤ t) (hist : terms (t-1) = l)
    (hv : l.headD 0 < v ∧ t+1 ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x+y)
    (skip : ∀ i : Fin (v / (t+1) - (l.headD 0 / (t+1) + 1)),
      ∃ x ∈ l, ∃ y ∈ l, (t+1) * (l.headD 0 / (t+1) + 1 + i.val) = x+y) :
    terms t = v :: l := by
  have hstep : terms t = OMA.S_oeis_a122537.next (t+1) (terms (t-1)) :: terms (t-1) := by
    cases t with
    | zero => omega
    | succ n => rfl
  rw [hstep, hist]
  congr 1
  let S := {u : ℕ | l.headD 0 < u ∧ t+1 ∣ u ∧ ∀ x ∈ l, ∀ y ∈ l, u ≠ x+y}
  change sInf S = v
  have hm : v ∈ S := hv
  apply le_antisymm (Nat.sInf_le hm)
  by_contra! h
  obtain ⟨hlo, ⟨q, he⟩, hbad⟩ := (show sInf S ∈ S from Nat.sInf_mem ⟨v, hm⟩)
  have hq : l.headD 0 / (t+1) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]
    exact he ▸ hlo
  have hu : q < v / (t+1) := by
    have aux : (t+1)*q < (t+1)*(v / (t+1)) := by
      rw [Nat.mul_div_cancel' hv.2.1, ← he]
      exact h
    exact Nat.lt_of_mul_lt_mul_left aux
  obtain ⟨x, hx, y, hy, heq⟩ :=
    skip ⟨q - (l.headD 0 / (t+1) + 1), by omega⟩
  apply hbad x hx y hy
  rw [he, ← heq]
  congr 1
  dsimp
  omega

/- The running budget b bounds every prefix so far. At the next index
a new hit can increase that budget only when the first multiple was skipped. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma early {N : ℕ} (hN : 10 < N) (hn : N ≤ 90)
    (s : Finset ℕ) (hs : s ⊆ Ico 10 N)
    (hh : ∀ t ∈ s, ∃ x ∈ terms (t-1), ∃ y ∈ terms (t-1),
      (t+1) * (a t / (t+1) + 1) = x+y) :
    2 * s.card < N-10 := by
  let P := fun (t b : ℕ) (l : List ℕ) => terms (t-1) = l ∧
    ∀ n : ℕ, 10 < n → n ≤ t → ∀ u : Finset ℕ, u ⊆ Ico 10 n →
      (∀ i ∈ u, ∃ x ∈ terms (i-1), ∃ y ∈ terms (i-1),
        (i+1) * (a i / (i+1) + 1) = x+y) →
      u.card ≤ b ∧ 2 * u.card < n-10
  have advance (t v b c : ℕ) {l : List ℕ} (hp : P t b l)
      (h : 1 ≤ t ∧ b ≤ c ∧ (t < 10 ∨ 2*c < t+1-10) ∧
        (t < 10 ∨ b < c ∨ v = (t+1)*(l.headD 0 / (t+1)+1)))
      (hv : l.headD 0 < v ∧ t+1 ∣ v ∧ ∀ x ∈ l, ∀ y ∈ l, v ≠ x+y)
      (skip : ∀ i : Fin (v / (t+1) - (l.headD 0 / (t+1) + 1)),
        ∃ x ∈ l, ∃ y ∈ l, (t+1) * (l.headD 0 / (t+1) + 1 + i.val) = x+y) :
      P (t+1) c (v :: l) := by
    refine ⟨certify h.1 hp.1 hv skip, ?_⟩
    intro n hn' hn'' u hu hits
    by_cases hnt : n ≤ t
    · obtain ⟨hb, hi⟩ := hp.2 n hn' hnt u hu hits
      exact ⟨hb.trans h.2.1, hi⟩
    have eq : n = t+1 := by omega
    subst n
    have old : u.erase t ⊆ Ico 10 t := by
      intro i hi
      obtain ⟨hne, hu'⟩ := mem_erase.mp hi
      have := mem_Ico.mp (hu hu')
      exact mem_Ico.mpr (by omega)
    have ho : (u.erase t).card ≤ b := by
      by_cases ht : 10 < t
      · exact (hp.2 t ht le_rfl _ old (fun i hi => hits i (mem_erase.mp hi).2)).1
      have := card_le_card old
      rw [Nat.card_Ico] at this
      omega
    have step := h.2.2
    have hc : u.card ≤ c := by
      by_cases ht : t ∈ u
      · have hm := card_erase_add_one ht
        obtain ⟨x, hx, y, hy, he⟩ := hits t ht
        unfold a at he
        rw [hp.1] at hx hy he
        have hnxt : v ≠ (t+1)*(l.headD 0 / (t+1)+1) :=
          fun hEq => hv.2.2 x hx y hy (hEq.trans he)
        omega
      rw [erase_eq_of_notMem ht] at ho
      exact ho.trans h.2.1
    exact ⟨hc, by omega⟩
  have s1 : P 1 0 [1] := ⟨rfl, by intro n h₁ h₂; omega⟩
  have s2 := advance 1 4 0 0 s1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 := advance 2 6 0 0 s2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s4 := advance 3 16 0 0 s3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s5 := advance 4 25 0 0 s4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s6 := advance 5 30 0 0 s5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s7 := advance 6 35 0 0 s6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s8 := advance 7 40 0 0 s7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s9 := advance 8 45 0 0 s8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s10 := advance 9 100 0 0 s9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s11 := advance 10 110 0 0 s10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s12 := advance 11 120 0 0 s11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s13 := advance 12 143 0 1 s12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s14 := advance 13 154 1 1 s13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s15 := advance 14 180 1 2 s14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s16 := advance 15 192 2 2 s15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s17 := advance 16 204 2 2 s16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s18 := advance 17 216 2 2 s17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s19 := advance 18 228 2 2 s18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s20 := advance 19 260 2 3 s19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s21 := advance 20 294 3 4 s20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s22 := advance 21 330 4 5 s21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s23 := advance 22 345 5 5 s22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s24 := advance 23 480 5 6 s23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s25 := advance 24 500 6 6 s24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s26 := advance 25 572 6 7 s25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s27 := advance 26 594 7 7 s26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s28 := advance 27 616 7 7 s27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s29 := advance 28 638 7 7 s28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s30 := advance 29 720 7 8 s29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s31 := advance 30 744 8 8 s30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s32 := advance 31 768 8 8 s31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s33 := advance 32 858 8 9 s32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s34 := advance 33 884 9 9 s33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s35 := advance 34 945 9 10 s34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s36 := advance 35 1008 10 11 s35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s37 := advance 36 1036 11 11 s36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s38 := advance 37 1102 11 12 s37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s39 := advance 38 1131 12 12 s38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s40 := advance 39 1160 12 12 s39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s41 := advance 40 1189 12 12 s40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s42 := advance 41 1218 12 12 s41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s43 := advance 42 1247 12 12 s42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s44 := advance 43 1320 12 13 s43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s45 := advance 44 1395 13 14 s44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s46 := advance 45 1426 14 14 s45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s47 := advance 46 1457 14 14 s46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s48 := advance 47 1584 14 15 s47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s49 := advance 48 1617 15 15 s48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s50 := advance 49 1700 15 16 s49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s51 := advance 50 1734 16 16 s50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s52 := advance 51 1872 16 17 s51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s53 := advance 52 1908 17 17 s52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s54 := advance 53 1944 17 17 s53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s55 := advance 54 1980 17 17 s54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s56 := advance 55 2128 17 18 s55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s57 := advance 56 2223 18 19 s56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s58 := advance 57 2610 19 20 s57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s59 := advance 58 2714 20 21 s58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s60 := advance 59 2760 21 21 s59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s61 := advance 60 2867 21 22 s60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s62 := advance 61 3038 22 23 s61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s63 := advance 62 3087 23 23 s62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s64 := advance 63 3200 23 24 s63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s65 := advance 64 3250 24 24 s64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s66 := advance 65 3366 24 25 s65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s67 := advance 66 3484 25 26 s66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s68 := advance 67 3536 26 26 s67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s69 := advance 68 3588 26 26 s68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s70 := advance 69 3640 26 26 s69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s71 := advance 70 3692 26 26 s70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s72 := advance 71 4104 26 27 s71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s73 := advance 72 4161 27 27 s72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s74 := advance 73 4292 27 28 s73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s75 := advance 74 4350 28 28 s74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s76 := advance 75 4560 28 29 s75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s77 := advance 76 4620 29 29 s76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s78 := advance 77 4758 29 30 s77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s79 := advance 78 4819 30 30 s78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s80 := advance 79 5200 30 31 s79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s81 := advance 80 5265 31 31 s80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s82 := advance 81 5412 31 32 s81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s83 := advance 82 5644 32 33 s82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s84 := advance 83 5712 33 33 s83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s85 := advance 84 5865 33 34 s84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s86 := advance 85 6020 34 35 s85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s87 := advance 86 6090 35 35 s86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s88 := advance 87 6160 35 35 s87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s89 := advance 88 6230 35 35 s88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s90 := advance 89 6300 35 35 s89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (s90.2 N hN hn s hs hh).2

/-- Third-order inclusion-exclusion applied separately at each index. -/
lemma countHits (N : ℕ) (r : ℕ → ℕ) (s : Finset ℕ)
    (hs : s ⊆ Ico 10 N) (h : ∀ t ∈ s, 0 < r t)
    (h₁ : 5 * (∑ t ∈ Ico 10 N, r t) < 3 * (N - 10))
    (h₂ : 3 * (N - 10) + 5 * (∑ t ∈ Ico 10 N, r t * (r t - 1) * (r t - 2)) ≤
      15 * (∑ t ∈ Ico 10 N, r t * (r t - 1))) : 2 * s.card < N - 10 := by
  have hf : (Ico 10 N).filter (fun t => t ∈ s) = s := by
    ext t
    rw [mem_filter]
    exact ⟨fun ht => ht.2, fun ht => ⟨hs ht, ht⟩⟩
  have hb : (∑ t ∈ Ico 10 N, ((if t ∈ s then 6 else 0) + 3 * (r t * (r t - 1)))) ≤
      ∑ t ∈ Ico 10 N, (6 * r t + r t * (r t - 1) * (r t - 2)) := by
    apply sum_le_sum
    intro t _
    have hp : t ∈ s → 0 < r t := h t
    generalize r t = k at hp ⊢
    by_cases hk : k ≤ 4
    · by_cases hi : t ∈ s
      · rw [if_pos hi]
        have hpos := hp hi
        interval_cases k <;> norm_num
      · rw [if_neg hi]
        interval_cases k <;> norm_num
    have hc := Nat.mul_le_mul_left (k * (k - 1)) (show 3 ≤ k - 2 by omega)
    rw [mul_comm 3]
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, hf, sum_const,
    nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← mul_sum] at hb
  omega

/-- The average number of unordered representations is below 3/5. -/
def H1 : Prop :=
  ∀ N : ℕ, 90 < N →
    let r := fun t : ℕ =>
      ((terms (t-1)).toFinset.filter fun x =>
        ∃ y : ℕ, x ≤ y ∧ y ∈ terms (t-1) ∧ (t+1) * (a t / (t+1) + 1) = x+y).card
    5 * (∑ t ∈ Ico 10 N, r t) < 3 * (N - 10)

/-- The sum of second binomial moments minus the third saves at least
one tenth of the interval length, with denominators cleared. -/
def H2 : Prop :=
  ∀ N : ℕ, 90 < N →
    let r := fun t : ℕ =>
      ((terms (t-1)).toFinset.filter fun x =>
        ∃ y : ℕ, x ≤ y ∧ y ∈ terms (t-1) ∧ (t+1) * (a t / (t+1) + 1) = x+y).card
    3 * (N - 10) + 5 * (∑ t ∈ Ico 10 N, r t * (r t - 1) * (r t - 2)) ≤
      15 * (∑ t ∈ Ico 10 N, r t * (r t - 1))

theorem main : H1 → H2 → OMA.R_oeis_a122537_R2.H1 := by
  intro h1 h2 N hN s hs hh
  by_cases hsmall : N ≤ 90
  · exact early hN hsmall s hs hh
  have hlarge : 90 < N := by omega
  let r := fun t : ℕ =>
    ((terms (t-1)).toFinset.filter fun x =>
      ∃ y : ℕ, x ≤ y ∧ y ∈ terms (t-1) ∧ (t+1) * (a t / (t+1) + 1) = x+y).card
  apply countHits N r s hs _ (h1 N hlarge) (h2 N hlarge)
  intro t ht
  obtain ⟨x, hx, y, hy, he⟩ := hh t ht
  apply card_pos.mpr
  rcases le_total x y with hxy | hyx
  · exact ⟨x, mem_filter.mpr ⟨List.mem_toFinset.mpr hx, y, hxy, hy, he⟩⟩
  · exact ⟨y, mem_filter.mpr ⟨List.mem_toFinset.mpr hy, x, hyx, hx, he.trans (add_comm _ _)⟩⟩

end OMA.R_oeis_a122537_R2_H1_R1
