import OMAReductions.R_oeis_a236417_R1_H3_R1_H2_R1

open OMA.S_oeis_a236417 OMA.R_oeis_a236417_R1_H3_R1

-- Extend the partition recurrence from @lennyRug’s R1.H1 and @Sovexe’s R1.H3.R1.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma prime53 : (r 53).Prime := by
  -- Case analysis evaluates the remaining weight before the next call.
  let canon (f : ℕ → ℕ) (n : ℕ) := match n with
    | 0 => f 0
    | i+1 => f (i+1)
  have canon_eq (f : ℕ → ℕ) (n : ℕ) : canon f n = f n := by cases n <;> rfl
  let c (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ prev k n =>
      match k with
      | 0 => if n = 0 then 1 else 0
      | j+1 => prev j n + if P (j+1) && decide (j+1 ≤ n) then canon (prev (j+1)) (n-(j+1)) else 0)
  have c_zero (P : ℕ → Bool) (f n : ℕ) :
      c P (f+1) 0 n = if n = 0 then 1 else 0 := by rfl
  have c_succ (P : ℕ → Bool) (f k n : ℕ) :
      c P (f+1) (k+1) n = c P f k n + if P (k+1) && decide (k+1 ≤ n) then
        c P f (k+1) (n-(k+1)) else 0 := by
    rw [← canon_eq (c P f (k+1)) (n-(k+1))]
  let S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
    Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

  have S_zero (P : ℕ → Bool) (n : ℕ) : (S P 0 n).card = if n = 0 then 1 else 0 := by
    split_ifs with h
    · subst h
      have : S P 0 0 = Finset.univ := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i hi
        have h1 := x.parts_pos hi
        have h2 := Nat.Partition.le_of_mem_parts hi
        omega
      rw [this, Finset.card_univ, Fintype.card_unique]
    · dsimp only [S]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have hne : x.parts ≠ 0 := by
        intro h0
        have := x.parts_sum
        rw [h0] at this
        simp at this
        exact h this.symm
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := x.parts_pos hi
      have h2 := (hx i hi).1
      omega

  have S_succ (P : ℕ → Bool) (k n : ℕ) :
      (S P (k + 1) n).card = (S P k n).card +
        if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
    rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
      (fun x => (k + 1) ∉ x.parts)]
    congr 1
    · congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hk⟩ i hi
        have h3 := h i hi
        refine ⟨?_, h3.2⟩
        have : i ≠ k + 1 := fun e => hk (e ▸ hi)
        omega
      · intro h
        refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
        have := (h _ hk).1
        omega
    · split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hP, hle⟩ := hc
        refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
          ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro i hi
          rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
          exact hx.1 i (Multiset.mem_of_mem_erase hi)
        · intro x hx y hy h
          have := (Equiv.injective _) h
          exact congrArg Subtype.val this
        · intro y hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
              = (k + 1) ::ₘ y.parts :=
            Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
          refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro i hi
              rw [hp, Multiset.mem_cons] at hi
              rcases hi with rfl | hi
              · exact ⟨le_rfl, hP⟩
              · exact hy i hi
            · rw [not_not, hp]
              exact Multiset.mem_cons_self _ _
          · exact Equiv.apply_symm_apply _ y
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [not_not] at hk
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

  have c_eq (P : ℕ → Bool) : ∀ f k n : ℕ, k + n < f → c P f k n = (S P k n).card := by
    intro f
    induction f with
    | zero => intro k n h; omega
    | succ f ih =>
      intro k n h
      cases k with
      | zero => rw [c_zero P f n, S_zero P n]
      | succ k =>
        rw [c_succ P f k n, S_succ P k n, ih k n (by omega)]
        congr 1
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ih (k + 1) (n - (k + 1)) (by omega)
        · rfl

  have pt_eq (n : ℕ) : pt n = c (fun _ => true) (2 * n + 1) n n := by
    rw [c_eq (fun _ => true) (2*n+1) n n (by omega), pt, ← Finset.card_univ]
    congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
    intro i hi
    exact Nat.Partition.le_of_mem_parts hi

  have q_eq (n : ℕ) : q n = c (fun i => i % 2 == 1) (2 * n + 1) n n := by
    rw [c_eq (fun i => i % 2 == 1) (2*n+1) n n (by omega), q, ← Nat.Partition.card_odds_eq_card_distincts]
    congr 1
    ext x
    simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
    constructor
    · intro h i hi
      exact ⟨Nat.Partition.le_of_mem_parts hi, h i hi⟩
    · intro h i hi
      exact (h i hi).2
  have r53 : r 53 = 324811 := by
    rw [r, pt_eq, q_eq]
    unfold c canon
    decide +kernel
  rw [r53]
  norm_num

-- Row i holds x, y, e, p for n = 455 + 4*i.
private def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5, 225, 0, 13), (433, 13, 0, 43), (21, 221, 0, 23), (5, 231, 0, 13),
   (33, 219, 0, 23), (465, 5, 0, 23), (427, 13, 1, 43), (427, 7, 2, 43),
   (5, 241, 0, 23), (407, 21, 1, 43), (45, 225, 0, 23), (61, 219, 0, 43),
   (495, 1, 2, 23), (495, 3, 1, 23), (427, 21, 1, 43), (77, 219, 0, 43),
   (351, 21, 2, 43), (481, 21, 0, 43), (475, 13, 1, 43), (475, 7, 2, 43),
   (525, 5, 0, 23), (17, 261, 0, 23), (533, 5, 0, 43), (15, 133, 1, 23),
   (485, 33, 0, 43), (515, 5, 2, 43), (65, 247, 0, 43), (515, 3, 3, 43),
   (471, 3, 4, 43), (25, 273, 0, 23), (515, 15, 1, 43), (5, 287, 0, 23),
   (65, 259, 0, 43), (545, 21, 0, 43), (55, 67, 2, 43), (13, 291, 0, 23),
   (543, 7, 2, 43), (21, 291, 0, 23), (61, 273, 0, 43), (75, 67, 2, 43),
   (5, 305, 0, 23), (549, 35, 0, 43), (579, 11, 1, 43), (549, 39, 0, 43),
   (61, 285, 0, 43), (53, 291, 0, 43), (41, 299, 0, 43), (69, 287, 0, 43),
   (63, 73, 2, 43), (91, 35, 3, 53), (5, 325, 0, 23), (585, 37, 0, 43),
   (15, 81, 2, 23), (609, 29, 0, 43), (63, 19, 4, 43), (87, 147, 1, 43),
   (51, 157, 1, 43), (657, 13, 0, 43), (637, 25, 0, 53), (665, 13, 0, 43),
   (679, 1, 3, 53), (15, 171, 1, 23), (687, 1, 3, 43), (687, 5, 1, 43),
   (687, 3, 2, 43), (707, 1, 2, 53), (65, 327, 0, 43), (715, 1, 2, 43),
   (13, 357, 0, 23), (723, 1, 2, 43), (21, 357, 0, 23), (65, 337, 0, 53),
   (5, 369, 0, 23), (675, 9, 2, 43), (663, 11, 2, 53)]

private def valid (i : ℕ) : Bool :=
  let (x,y,e,p) := rows.getD i (0,0,0,0)
  decide (x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = 455 + 4*i ∧
    p.Prime ∧ (p = 13 ∨ p = 23 ∨ p = 43 ∨ p = 53) ∧
    ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
      12*p = 6*x.totient + 2^e*y.totient + 12) ∨
     (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
      12*p = 6*(2^e*y.totient) + x.totient + 12)))

set_option maxRecDepth 6000 in
private theorem checked : (List.range 75).all valid = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a236417_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 75 ∧ n = 455 + 4*i := by
    exact ⟨(n-455)/4, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  rcases hrow : rows.getD i (0,0,0,0) with ⟨x,y,e,p⟩
  unfold valid at h
  rw [hrow] at h
  obtain ⟨hx,hy,hn,hp,hcases,heq⟩ := of_decide_eq_true h
  refine ⟨x,y,e,p,hx,hy,hn,hp,?_,heq⟩
  obtain ⟨h13,h23,h43⟩ := small_primes
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h13
  · exact h23
  · exact h43
  · exact prime53
