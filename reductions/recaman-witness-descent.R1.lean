import OMAStatements.S_recaman_witness_descent

-- Credit: @Hiphex
-- Uses: #3129679 (vavo, balanced record and suffix keys).
-- Source: https://github.com/vavo/open-math-agents-submissions/tree/a4abb25b1d1b3a02d3bce8585bae6d032b6a2ca5/research/recaman-2765
-- Independent derivation. H1 concerns two signed areas before a single dip.
-- H2 concerns a first return to a tied record with every rise witnessed.
namespace OMA.R_recaman_witness_descent_R1
open OMA.S_recaman_witness_descent

def H1 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ s : ℕ,
    (∀ i ≤ s, W u i ≤ D u i) →
    (∀ i ≤ s, u i ≤ u s + 1) →
    let A := ∃ j < s, u j = u s - 2 ∧ ∑ i ∈ Finset.Ico j s, (u i - u j) = -3
    let B := ∃ j < s, u j = u s - 1 ∧ ∑ i ∈ Finset.Ico j s, (u i - u j) = -2
    (D u s = W u s → ¬ (A ∨ B)) ∧ (D u s = W u s + 1 → ¬ (A ∧ B))

def H2 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r t : ℕ, r < t →
    (∀ i ≤ r, W u i ≤ D u i) → W u r = D u r →
    (∀ i ≤ r, u i ≤ u r) → u t = u r →
    (∀ i, r < i → i < t → u i < u r) →
    (∀ i, r ≤ i → i < t → u (i+1) = u i + 1 → HasWitness u i) →
    ∀ s < r, u s = u r - 1 →
      (∑ i ∈ Finset.Ico s r, (u i - u s)) +
        (∑ i ∈ Finset.Ico r t, (u i - u s)) ≠ -1

lemma step (u : ℕ → ℤ) (i : ℕ) :
    W u (i+1) = W u i + (if u (i+1) = u i + 1 ∧ HasWitness u i then 1 else 0) ∧
    D u (i+1) = D u i + (if u (i+1) = u i - 1 then 1 else 0) := by
  classical
  simp only [W, D, Finset.range_add_one, Finset.filter_insert]
  constructor <;> split <;> simp [Finset.mem_filter]

lemma mono (u : ℕ → ℤ) (hu : IsWalk u) :
    Monotone (fun i => u i + (D u i : ℤ) - W u i) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := step u i
  have := hu i
  split_ifs at h <;> omega

lemma dip (u : ℕ → ℤ) (hu : IsWalk u) (s t : ℕ) (hst : s < t)
    (ht : u t = u s + 1) (ha : ∑ i ∈ Finset.Ico s t, (u i - u s) = -1)
    (low : ∀ i, s ≤ i → i < t → u i ≤ u s) :
    t = s+3 ∧ u (s+1) = u s - 1 ∧ u (s+2) = u s := by
  have e : s+1 < t := by
    by_contra h
    have : t = s+1 := by omega
    simp [this] at ha
  have h1 := hu s
  have l1 := low (s+1) (by omega) e
  have unique : ∀ i, s ≤ i → i < t → i ≠ s+1 → u i = u s := by
    intro i hi hit hne
    have hz : ∑ j ∈ (Finset.Ico s t).erase (s+1), (u j - u s) = 0 := by
      have hsum := Finset.add_sum_erase (Finset.Ico s t) (fun j => u j - u s)
        (show s+1 ∈ Finset.Ico s t by simp; omega)
      omega
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos (fun j hj => sub_nonpos.mpr
      (low j (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).1
        (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)).2))).mp hz
    exact sub_eq_zero.mp (hzero i (Finset.mem_erase.mpr ⟨hne, Finset.mem_Ico.mpr ⟨hi,hit⟩⟩))
  have h2 : u (s+2) = u (s+1)+1 ∨ u (s+2) = u (s+1)-1 := hu (s+1)
  have e2 : s+2 < t := by
    by_contra h
    have : t = s+2 := by omega
    rw [this] at ht
    omega
  have l2 := unique (s+2) (by omega) e2 (by omega)
  have h3 : u (s+3) = u (s+2)+1 ∨ u (s+3) = u (s+2)-1 := hu (s+2)
  by_cases h : s+3 < t
  · have := unique (s+3) (by omega) h (by omega)
    omega
  · omega

lemma shortCase (h : H1) (u : ℕ → ℤ) (hu : IsWalk u) (s : ℕ)
    (safe : ∀ i ≤ s, W u i ≤ D u i)
    (low : ∀ i ≤ s, u i ≤ u s + 1)
    (d : u (s+1) = u s - 1) (e : u (s+2) = u s)
    (f : u (s+3) = u s + 1) (tie : W u (s+3) = D u (s+3)) : False := by
  obtain ⟨h0,h1⟩ := h u hu s safe low
  have a : HasWitness u (s+1) → ∃ j < s, u j = u s - 2 ∧
      ∑ i ∈ Finset.Ico j s, (u i - u j) = -3 := by
    rintro ⟨j,hj,hj1,hj2⟩
    have lt : j < s := by
      by_contra hn
      have : j = s := by omega
      rw [this] at hj1
      omega
    rw [Finset.sum_Ico_succ_top (by omega : j ≤ s)] at hj2
    exact ⟨j,lt,by omega,by omega⟩
  have b : HasWitness u (s+2) → ∃ j < s, u j = u s - 1 ∧
      ∑ i ∈ Finset.Ico j s, (u i - u j) = -2 := by
    rintro ⟨j,hj,hj1,hj2⟩
    have lt : j < s := by
      by_contra hn
      rcases (show j = s ∨ j = s+1 by omega) with hjj | hjj
      · rw [hjj] at hj1; omega
      · rw [hjj] at hj2; simp at hj2
    rw [Finset.sum_Ico_succ_top (by omega : j ≤ s+1),
        Finset.sum_Ico_succ_top (by omega : j ≤ s)] at hj2
    exact ⟨j,lt,by omega,by omega⟩
  have base := safe s le_rfl
  have z := step u s
  have y := step u (s+1)
  have x := step u (s+2)
  have n1 : u (s+2) = u (s+1)+1 := by omega
  have n2 : u (s+3) = u (s+2)+1 := by omega
  have wz : W u (s+1) = W u s ∧ D u (s+1) = D u s + 1 := by
    split_ifs at z <;> omega
  have wy : W u (s+2) = W u (s+1) + (if HasWitness u (s+1) then 1 else 0) ∧
      D u (s+2) = D u (s+1) := by
    rw [y.1, y.2, if_neg (show u (s+2) ≠ u (s+1)-1 by omega)]
    simp [n1]
  have wx : W u (s+3) = W u (s+2) + (if HasWitness u (s+2) then 1 else 0) ∧
      D u (s+3) = D u (s+2) := by
    rw [x.1, x.2, if_neg (show u (s+3) ≠ u (s+2)-1 by omega)]
    simp [n2]
  clear x y z
  split_ifs at wy wx with ha hb hb
  · exact h1 (by omega) ⟨a ha,b hb⟩
  · exact h0 (by omega) (Or.inl (a ha))
  · exact h0 (by omega) (Or.inr (b hb))
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_recaman_witness_descent.main := by
  intro one two u hu N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero => simp [W, D]
    | succ t =>
      by_contra bad
      have safe : ∀ i ≤ t, W u i ≤ D u i := fun i hi => ih i (by omega)
      have ht := safe t le_rfl
      have last : W u t = D u t ∧ HasWitness u t := by
        have st := step u t
        by_cases e : u (t+1) = u t + 1 ∧ HasWitness u t
        · exact ⟨by split_ifs at st <;> omega,e.2⟩
        · rw [if_neg e] at st
          split_ifs at st <;> omega
      have hm := mono u hu
      have top : ∀ i ≤ t, u i ≤ u t := by
        intro i hi
        have m : u i + (D u i : ℤ) - W u i ≤ u t + (D u t : ℤ) - W u t := hm hi
        have := safe i hi
        omega
      obtain ⟨s,hst,hs,ha⟩ := last.2
      by_cases seen : ∃ j, s ≤ j ∧ j < t ∧ u j = u t
      · let S := (Finset.Ico s t).filter fun j => u j = u t
        have ne : S.Nonempty := by
          obtain ⟨j,hj,hjt,eq⟩ := seen
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj,hjt⟩,eq⟩⟩
        let r := S.max' ne
        obtain ⟨mem,eq⟩ := Finset.mem_filter.mp (show r ∈ S from S.max'_mem ne)
        obtain ⟨sr,rt⟩ := Finset.mem_Ico.mp mem
        have tie : W u r = D u r := by
          have m : u r + (D u r : ℤ) - W u r ≤ u t + (D u t : ℤ) - W u t := hm rt.le
          have := safe r rt.le
          omega
        have inside : ∀ i, r < i → i < t → u i < u r := by
          intro i ri it
          have := top i it.le
          by_contra hn
          have hi : i ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega,it⟩,by omega⟩
          exact (not_le.mpr ri) (Finset.le_max' S i hi)
        have forced : ∀ i, r ≤ i → i < t → u (i+1) = u i + 1 → HasWitness u i := by
          intro i ri it up
          by_contra no
          have m : u r + (D u r : ℤ) - W u r ≤ u i + (D u i : ℤ) - W u i := hm ri
          have m' : u (i+1) + (D u (i+1) : ℤ) - W u (i+1) ≤
              u t + (D u t : ℤ) - W u t := hm it
          have st := step u i
          simp only [no, and_false, if_false] at st
          omega
        have strict : s < r := by
          apply lt_of_le_of_ne sr
          intro same
          have sameHeight := congrArg u same
          omega
        apply two u hu r t rt (fun i hi => safe i (by omega)) tie
          (fun i hi => (top i (by omega)).trans_eq eq.symm) eq.symm inside forced s
          strict (by omega)
        rw [Finset.sum_Ico_consecutive _ sr rt.le]
        exact ha
      · have low : ∀ i, s ≤ i → i < t → u i ≤ u s := by
          intro i si it
          have := top i it.le
          by_contra hn
          exact seen ⟨i,si,it,by omega⟩
        obtain ⟨et,d,e⟩ := dip u hu s t hst hs ha low
        have bound : ∀ i ≤ s, u i ≤ u s + 1 := by
          intro i hi
          have := top i (by omega)
          omega
        exact shortCase one u hu s (fun i hi => safe i (by omega)) bound d e
          (et ▸ hs) (et ▸ last.1)

end OMA.R_recaman_witness_descent_R1
