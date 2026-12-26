import OMAReductions.R_oeis_a236417_R1_H3_R1_H1_R1

/-!
Two partition primes suffice on 453, 457, ..., 777. The recurrence below
counts unrestricted partitions and odd-part partitions. Euler's identity
converts the latter to the distinct-part count.
-/

-- Credit: @kumagi
-- Adapted from @Sovexe's proof of small_primes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/oeis-a236417.R1.H3.R1.lean#L66-L222 (via LTS Wiki)
namespace PartitionCover236417

open OMA.S_oeis_a236417

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/proofs/oeis-a236417.R1.H1.lean#L8-L138 (via LTS Wiki)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem partition53 : r 53 = 324811 := by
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

  rw [r, pt_eq, q_eq]
  unfold c canon
  decide +kernel

theorem companion53 : (r 53).Prime := by
  rw [partition53]
  norm_num

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem cover (i : ℕ) (hi : i ≤ 81) :
    ∃ x y e p : ℕ, x % 2 = 1 ∧ y % 2 = 1 ∧ x + 2^(e+1)*y = 453 + 4*i ∧
      p.Prime ∧ (r p).Prime ∧
      ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
        12*p = 6*x.totient + 2^e*y.totient + 12) ∨
       (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
        12*p = 6*(2^e*y.totient) + x.totient + 12)) := by
  have h43 := OMA.R_oeis_a236417_R1_H3_R1.small_primes.2.2
  have h53 := companion53
  interval_cases i
  · exact ⟨299,77,0,53,by decide,by decide,rfl,by decide,h53,Or.inr (by decide)⟩
  · exact ⟨77,95,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨369,23,1,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨225,15,3,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨53,13,4,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨93,95,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨333,9,3,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨85,99,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨335,75,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨333,39,1,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨61,27,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨395,51,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨53,7,5,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨61,111,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨77,27,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨315,99,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨61,57,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨77,111,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨93,27,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨53,119,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨77,57,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨93,111,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨105,109,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨77,117,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨93,57,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨475,39,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨69,61,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨93,117,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨61,63,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨455,57,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨53,65,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨41,67,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨77,63,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨405,45,1,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨385,51,1,53,by decide,by decide,rfl,by decide,h53,Or.inr (by decide)⟩
  · exact ⟨483,55,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨65,133,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨61,135,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨549,7,2,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨87,261,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨53,35,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨77,135,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨37,73,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨385,15,3,53,by decide,by decide,rfl,by decide,h53,Or.inr (by decide)⟩
  · exact ⟨37,37,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨93,135,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨105,133,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨57,73,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨37,19,4,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨57,37,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨55,299,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨85,143,1,53,by decide,by decide,rfl,by decide,h53,Or.inl (by decide)⟩
  · exact ⟨585,19,1,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨53,153,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨99,285,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨75,299,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨51,313,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨555,63,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨41,161,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨69,155,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨585,27,1,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨627,35,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨665,9,1,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨627,39,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨63,323,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨65,81,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨29,43,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨651,35,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨53,21,4,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨99,315,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨723,5,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨93,161,1,53,by decide,by decide,rfl,by decide,h53,Or.inl (by decide)⟩
  · exact ⟨651,45,0,43,by decide,by decide,rfl,by decide,h43,Or.inr (by decide)⟩
  · exact ⟨75,335,0,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨65,171,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨105,81,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨645,7,3,53,by decide,by decide,rfl,by decide,h53,Or.inr (by decide)⟩
  · exact ⟨665,3,4,53,by decide,by decide,rfl,by decide,h53,Or.inr (by decide)⟩
  · exact ⟨37,91,2,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨45,181,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨53,45,3,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩
  · exact ⟨37,185,1,43,by decide,by decide,rfl,by decide,h43,Or.inl (by decide)⟩

end PartitionCover236417

theorem OMA.solution : OMA.R_oeis_a236417_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ 81 ∧ n = 453 + 4*i :=
    ⟨(n - 453) / 4, by omega, by omega⟩
  exact PartitionCover236417.cover i hi
