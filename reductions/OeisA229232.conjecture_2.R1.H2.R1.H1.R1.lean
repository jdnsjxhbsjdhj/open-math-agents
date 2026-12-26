import OMAReductions.R_OeisA229232_conjecture_2_R1_H2_R1

/-!
# Filling alternate positions of a prime circle

Fix the labels at even positions. Each gap can take any remaining label
passing the two adjacent prime tests. A smallest deficient family on either
side has deficit one, and deleting any one member preserves its whole
neighborhood. Passing to the complementary family on the opposite side
bounds the size needed for this test by half the number of gaps, rounded up.
-/

namespace OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Arrange the anchors so that each gap has a choice and any pair has
at least two choices in total, with the same tests for the unused labels. -/
def H1 : Prop := ∀ m : ℕ, 9 ≤ m →
  let neighbors (r : Fin m → Fin m → Prop) (A : Finset (Fin m)) : Finset (Fin m) :=
    univ.filter fun j => ∃ i ∈ A, r i j
  let localTest (r : Fin m → Fin m → Prop) : Prop :=
    ∀ A : Finset (Fin m), A.card ≤ 2 → A.card ≤ (neighbors r A).card
  let anchor (i : Fin m) : Fin (m + m) := ⟨2 * i.val, by omega⟩
  let gap (i : Fin m) : Fin (m + m) := ⟨2 * i.val + 1, by omega⟩
  let nextSlot {n : ℕ} (i : Fin n) : Fin n :=
    ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let linked {n : ℕ} (x y : Fin n) : Prop :=
    (2 * (x.val + 1) * (y.val + 1) - 1).Prime
  let fits (p : Equiv.Perm (Fin (m + m))) (i j : Fin m) : Prop :=
    linked (p (anchor i)) (p (gap j)) ∧ linked (p (gap j)) (p (anchor (nextSlot i)))
  let viable : Finset (Equiv.Perm (Fin (m + m))) :=
    univ.filter fun p => localTest (fits p) ∧ localTest (flip (fits p))
  viable.Nonempty

/-- Among orders passing the singleton and pair tests, at most a fraction
(m - 1) / m have a tight obstruction of size three through half rounded up. -/
def H2 : Prop := ∀ m : ℕ, 9 ≤ m →
  let neighbors (r : Fin m → Fin m → Prop) (A : Finset (Fin m)) : Finset (Fin m) :=
    univ.filter fun j => ∃ i ∈ A, r i j
  let tight (r : Fin m → Fin m → Prop) (A : Finset (Fin m)) : Prop :=
    (neighbors r A).card + 1 = A.card ∧
      ∀ i ∈ A, neighbors r (A.erase i) = neighbors r A
  let obstruction (r : Fin m → Fin m → Prop) : Prop :=
    ∃ A : Finset (Fin m), 3 ≤ A.card ∧ 2 * A.card ≤ m + 1 ∧ tight r A
  let localTest (r : Fin m → Fin m → Prop) : Prop :=
    ∀ A : Finset (Fin m), A.card ≤ 2 → A.card ≤ (neighbors r A).card
  let anchor (i : Fin m) : Fin (m + m) := ⟨2 * i.val, by omega⟩
  let gap (i : Fin m) : Fin (m + m) := ⟨2 * i.val + 1, by omega⟩
  let nextSlot {n : ℕ} (i : Fin n) : Fin n :=
    ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let linked {n : ℕ} (x y : Fin n) : Prop :=
    (2 * (x.val + 1) * (y.val + 1) - 1).Prime
  let fits (p : Equiv.Perm (Fin (m + m))) (i j : Fin m) : Prop :=
    linked (p (anchor i)) (p (gap j)) ∧ linked (p (gap j)) (p (anchor (nextSlot i)))
  let viable : Finset (Equiv.Perm (Fin (m + m))) :=
    univ.filter fun p => localTest (fits p) ∧ localTest (flip (fits p))
  let blocked : Finset (Equiv.Perm (Fin (m + m))) :=
    viable.filter fun p => obstruction (fits p) ∨ obstruction (flip (fits p))
  m * blocked.card ≤ (m - 1) * viable.card

theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_2_R1_H2_R1.H1 := by
  intro localOrders estimate n _ hn he
  obtain ⟨m, rfl⟩ := he
  have hm : 9 ≤ m := by omega
  let neighbors (r : Fin m → Fin m → Prop) (A : Finset (Fin m)) : Finset (Fin m) :=
    univ.filter fun j => ∃ i ∈ A, r i j
  let tight (r : Fin m → Fin m → Prop) (A : Finset (Fin m)) : Prop :=
    (neighbors r A).card + 1 = A.card ∧
      ∀ i ∈ A, neighbors r (A.erase i) = neighbors r A
  let obstruction (r : Fin m → Fin m → Prop) : Prop :=
    ∃ A : Finset (Fin m), 3 ≤ A.card ∧ 2 * A.card ≤ m + 1 ∧ tight r A
  let localTest (r : Fin m → Fin m → Prop) : Prop :=
    ∀ A : Finset (Fin m), A.card ≤ 2 → A.card ≤ (neighbors r A).card
  let anchor (i : Fin m) : Fin (m + m) := ⟨2 * i.val, by omega⟩
  let gap (i : Fin m) : Fin (m + m) := ⟨2 * i.val + 1, by omega⟩
  let nextSlot {n : ℕ} (i : Fin n) : Fin n :=
    ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let linked {n : ℕ} (x y : Fin n) : Prop :=
    (2 * (x.val + 1) * (y.val + 1) - 1).Prime
  let fits (p : Equiv.Perm (Fin (m + m))) (i j : Fin m) : Prop :=
    linked (p (anchor i)) (p (gap j)) ∧ linked (p (gap j)) (p (anchor (nextSlot i)))
  let viable : Finset (Equiv.Perm (Fin (m + m))) :=
    univ.filter fun p => localTest (fits p) ∧ localTest (flip (fits p))
  let blocked : Finset (Equiv.Perm (Fin (m + m))) :=
    viable.filter fun p => obstruction (fits p) ∨ obstruction (flip (fits p))

  have extract (r : Fin m → Fin m → Prop) (S : Finset (Fin m))
      (hS : (neighbors r S).card < S.card) :
      ∃ A : Finset (Fin m), A.card ≤ S.card ∧ tight r A := by
    let bad := univ.filter fun A : Finset (Fin m) => (neighbors r A).card < A.card
    have hs : S ∈ bad := mem_filter.mpr ⟨mem_univ _, hS⟩
    obtain ⟨A, ha, least⟩ := exists_min_image bad Finset.card ⟨S, hs⟩
    have hlt := (mem_filter.mp ha).2
    have keep (i : Fin m) (hi : i ∈ A) :
        (A.erase i).card ≤ (neighbors r (A.erase i)).card := by
      by_contra! h
      have hmin := least (A.erase i) (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (card_erase_lt_of_mem hi).not_ge hmin
    have sub (i : Fin m) : neighbors r (A.erase i) ⊆ neighbors r A := by
      intro j hj
      obtain ⟨k, hk, hkj⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _, k, (mem_erase.mp hk).2, hkj⟩
    refine ⟨A, least S hs, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
      have h := (keep i hi).trans (card_le_card (sub i))
      rw [card_erase_of_mem hi] at h
      omega
    · intro i hi
      apply eq_of_subset_of_card_le (sub i)
      apply le_trans _ (keep i hi)
      rw [card_erase_of_mem hi]
      omega

  have small (r : Fin m → Fin m → Prop) (h : localTest r)
      {A : Finset (Fin m)} (ha : tight r A) (hb : 2 * A.card ≤ m + 1) :
      obstruction r := by
    refine ⟨A, ?_, hb, ha⟩
    by_contra! hlt
    have := h A (by omega)
    have := ha.1
    omega

  have matching (r : Fin m → Fin m → Prop)
      (hl : localTest r) (hr : localTest (flip r))
      (good : ¬ (obstruction r ∨ obstruction (flip r))) :
      ∃ f : Equiv.Perm (Fin m), ∀ i, r i (f i) := by
    have bound (S : Finset (Fin m)) : S.card ≤ (neighbors r S).card := by
      by_contra! hS
      obtain ⟨A, _, ha⟩ := extract r S hS
      apply good
      by_cases h : 2 * A.card ≤ m + 1
      · exact Or.inl (small r hl ha h)
      let B := (neighbors r A)ᶜ
      have hB : B.card = m - (neighbors r A).card := by
        simp only [B, card_compl, Fintype.card_fin]
      have hsub : neighbors (flip r) B ⊆ Aᶜ := by
        intro i hi
        obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2
        exact mem_compl.mpr fun hiA => (mem_compl.mp hj)
          (mem_filter.mpr ⟨mem_univ _, i, hiA, hji⟩)
      have hc := card_le_card hsub
      rw [card_compl, Fintype.card_fin] at hc
      have hm := card_le_univ A
      rw [Fintype.card_fin] at hm
      have := ha.1
      obtain ⟨C, hC, ht⟩ := extract (flip r) B (by omega)
      exact Or.inr (small (flip r) hr ht (by omega))
    obtain ⟨f, hf, hrf⟩ :=
      (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp (by
        intro A
        refine (bound A).trans (card_le_card ?_)
        intro j hj
        simp only [neighbors, mem_filter] at hj ⊢
        exact hj)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩), hrf⟩

  have positions (x : Fin (m + m)) : ∃ i : Fin m, x = anchor i ∨ x = gap i := by
    refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
    simp only [anchor, gap, Fin.ext_iff]
    omega

  have assemble (p : Equiv.Perm (Fin (m + m))) (f : Equiv.Perm (Fin m))
      (hf : ∀ i, fits p i (f i)) :
      ∃ q : Equiv.Perm (Fin (m + m)), ∀ x, linked (q x) (q (nextSlot x)) := by
    let g (x : Fin (m + m)) : Fin (m + m) :=
      if x.val % 2 = 0 then x else gap (f ⟨x.val / 2, by omega⟩)
    have ga (i : Fin m) : g (anchor i) = anchor i := by
      simp [g, anchor]
    have gb (i : Fin m) : g (gap i) = gap (f i) := by
      dsimp only [g, gap]
      rw [if_neg (by omega)]
      have hi : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hi]
    have ginj : Function.Injective g := by
      intro x y h
      obtain ⟨i, rfl | rfl⟩ := positions x <;> obtain ⟨j, rfl | rfl⟩ := positions y
      · rwa [ga, ga] at h
      · rw [ga, gb, Fin.ext_iff] at h
        simp only [anchor, gap] at h
        omega
      · rw [gb, ga, Fin.ext_iff] at h
        simp only [anchor, gap] at h
        omega
      · rw [gb, gb, Fin.ext_iff] at h
        simp only [gap] at h
        exact congrArg gap (f.injective (Fin.ext (by omega)))
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, rfl⟩)
    refine ⟨e.trans p, ?_⟩
    intro x
    change linked (p (g x)) (p (g (nextSlot x)))
    obtain ⟨i, rfl | rfl⟩ := positions x
    · have step : nextSlot (anchor i) = gap i := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt (show 2 * i.val + 1 < m + m by omega)
      rw [step, ga, gb]
      exact (hf i).1
    · have step : nextSlot (gap i) = anchor (nextSlot i) := by
        apply Fin.ext
        simp only [nextSlot, gap, anchor]
        by_cases h : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 + 1 < m + m), Nat.mod_eq_of_lt h]
          omega
        · rw [show 2 * i.val + 1 + 1 = m + m by omega, show i.val + 1 = m by omega]
          simp
      rw [step, gb, ga]
      exact (hf i).2

  have pos : 0 < viable.card := card_pos.mpr (localOrders m hm)
  have lt : blocked.card < viable.card := by
    have bound : m * blocked.card ≤ (m - 1) * viable.card := estimate m hm
    have h := bound.trans_lt
      (Nat.mul_lt_mul_of_pos_right (show m - 1 < m by omega) pos)
    exact lt_of_mul_lt_mul_left h (Nat.zero_le m)
  obtain ⟨p, hp, hb⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hl, hr⟩ := (mem_filter.mp hp).2
  obtain ⟨f, hf⟩ := matching (fits p) hl hr (fun h => hb (mem_filter.mpr ⟨hp, h⟩))
  exact assemble p f hf

end OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H1_R1

