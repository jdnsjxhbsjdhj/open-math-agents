import OMAReductions.R_oeis_a113703_R1

/-!
# The triangular matching is greedy in either order

Credit: @saphitv for the forward prefix lemmas and the 2d−1 deadline below,
from the A113703 desk notes 960881, 961018 and 961020.
Source: https://lefttosolve.com/api/desk/board?problem=oeis-a113703

We combine them with the exchange argument in the last three lemmas to
obtain the greedy matching in the reverse direction.
-/

namespace OMA.S_oeis_a113703

private theorem growth (n : ℕ) :
    (n + 1) * (n + 2) / 2 = (n * (n + 1)) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- The greedy list has the stated length, and every chosen term is bounded
by the triangular number at the last index. -/
theorem prefix_length_and_bound (n : ℕ) :
    (L n).length = n ∧ ∀ d ∈ L n, d ≤ n * (n + 1) / 2 := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have hs : L (n + 1) = step (L n) := by
      simp [L, Function.iterate_succ_apply']
    rw [hs]
    let T := (n + 1) * (n + 2) / 2
    let S : Set ℕ := {d | 0 < d ∧ d ∣ T ∧ d ∉ L n}
    have hT : T = n * (n + 1) / 2 + (n + 1) := growth n
    have hpos : 0 < T := by omega
    have hnot : T ∉ L n := fun h => by have hb := ih.2 T h; omega
    have hS : S.Nonempty := ⟨T, hpos, dvd_refl _, hnot⟩
    have hchosen : sInf S ∈ S := Nat.sInf_mem hS
    have hb : sInf S ≤ T := Nat.le_of_dvd hpos hchosen.2.1
    have hstep : step (L n) = L n ++ [sInf S] := by
      unfold step S T
      rw [ih.1]
    rw [hstep]
    constructor
    · simp [ih.1]
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · have hle := ih.2 d h
        change d ≤ T
        omega
      · have hEq : d = sInf S := List.mem_singleton.mp h
        exact hEq ▸ hb

private theorem unused_divisor_mem (n : ℕ) :
    let S : Set ℕ := {d | 0 < d ∧ d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ L n}
    sInf S ∈ S := by
  refine Nat.sInf_mem (s := {d | 0 < d ∧ d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ L n}) ?_
  refine ⟨(n + 1) * (n + 2) / 2, ?_, dvd_refl _, ?_⟩
  · rw [growth]
    omega
  · intro h
    have hb := (prefix_length_and_bound n).2 _ h
    rw [growth] at hb
    omega

theorem mem_prefix_of_le {m n d : ℕ} (hmn : m ≤ n) (h : d ∈ L m) : d ∈ L n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have hs : L (n + 1) = step (L n) := by simp [L, Function.iterate_succ_apply']
    rw [hs]
    exact List.mem_append.mpr (Or.inl ih)

theorem greedy_value_mem_prefix {m : ℕ} (hm : 0 < m) : A m ∈ L m := by
  have hn : m - 1 < (L m).length := by
    rw [(prefix_length_and_bound m).1]
    omega
  unfold A
  rw [List.getD_eq_getElem (L m) 0 hn]
  exact List.getElem_mem _


private def inverseCandidates (n : ℕ) : Set ℕ :=
  {d | 0 < d ∧ d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ L n}

private theorem inversePrefixStep (hlen : ∀ n, (L n).length = n) (n : ℕ) :
    L (n + 1) = L n ++ [sInf (inverseCandidates n)] := by
  have hs : L (n + 1) = step (L n) := by
    simp [L, Function.iterate_succ_apply']
  rw [hs]
  unfold step inverseCandidates
  rw [hlen]

private theorem inverseTerm (hlen : ∀ n, (L n).length = n) (n : ℕ) :
    A (n + 1) = sInf (inverseCandidates n) := by
  unfold A
  rw [inversePrefixStep hlen n, Nat.add_sub_cancel]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  simp [hlen, List.getD_eq_getElem?_getD]

private theorem inversePrefixMono (hlen : ∀ n, (L n).length = n)
    {d a b : ℕ} (hab : a ≤ b) (ha : d ∈ L a) : d ∈ L b := by
  induction hab with
  | refl => exact ha
  | step _ ih =>
    rw [inversePrefixStep hlen]
    exact List.mem_append_left _ ih

private theorem inverseIndexOfMem (hlen : ∀ n, (L n).length = n)
    {d b : ℕ} (hd : d ∈ L b) : ∃ m, 0 < m ∧ m ≤ b ∧ A m = d := by
  induction b with
  | zero => simp [L] at hd
  | succ b ih =>
    rw [inversePrefixStep hlen] at hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨m, hm, hmb, heq⟩ := ih h
      exact ⟨m, hm, hmb.trans (Nat.le_succ b), heq⟩
    · exact ⟨b + 1, Nat.succ_pos b, le_rfl,
        (inverseTerm hlen b).trans (List.mem_singleton.mp h).symm⟩

/-- Every positive value occurs by the triangular index twice the value minus one. -/
theorem appears_by_twice_sub_one
    (hlen : ∀ n, (L n).length = n)
    (k : ℕ) (hk : 0 < k) : ∃ m, 0 < m ∧ m ≤ 2 * k - 1 ∧ A m = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    have hdeadline : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hdeadline]
    by_cases hseen : j + 1 ∈ L (2 * j)
    · obtain ⟨m, hm, hmb, heq⟩ := inverseIndexOfMem hlen hseen
      exact ⟨m, hm, hmb.trans (Nat.le_succ (2 * j)), heq⟩
    · have hdiv : j + 1 ∣ (2 * j + 1) * (2 * j + 2) / 2 := by
        have hnum : (2 * j + 1) * (2 * j + 2) = ((j + 1) * (2 * j + 1)) * 2 := by ring
        rw [hnum, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        exact dvd_mul_right _ _
      have hcand : j + 1 ∈ inverseCandidates (2 * j) := ⟨Nat.succ_pos j, hdiv, hseen⟩
      have hmin := Nat.sInf_le hcand
      have hchosen := Nat.sInf_mem ⟨j + 1, hcand⟩
      change 0 < sInf (inverseCandidates (2 * j)) ∧
        sInf (inverseCandidates (2 * j)) ∣ (2 * j + 1) * (2 * j + 2) / 2 ∧
        sInf (inverseCandidates (2 * j)) ∉ L (2 * j) at hchosen
      have heq : sInf (inverseCandidates (2 * j)) = j + 1 := by
        by_contra hne
        have hlt : sInf (inverseCandidates (2 * j)) < j + 1 :=
          lt_of_le_of_ne hmin hne
        obtain ⟨m, hm, hmb, heq⟩ := ih _ hlt hchosen.1
        have hmem : A m ∈ L m := by
          obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = i + 1 := ⟨m - 1, by omega⟩
          rw [inverseTerm hlen, inversePrefixStep hlen]
          simp
        rw [heq] at hmem
        exact hchosen.2.2 (inversePrefixMono hlen (by omega) hmem)
      exact ⟨2 * j + 1, Nat.succ_pos _, le_rfl, (inverseTerm hlen _).trans heq⟩

end OMA.S_oeis_a113703

theorem OMA.S_oeis_a113703.appears_by_twice_value_minus_one
    (k : ℕ) (hk : 0 < k) : ∃ m, 0 < m ∧ m ≤ 2 * k - 1 ∧ OMA.S_oeis_a113703.A m = k :=
  OMA.S_oeis_a113703.appears_by_twice_sub_one
    (fun n => (OMA.S_oeis_a113703.prefix_length_and_bound n).1) k hk

namespace OMA.S_oeis_a113703
open OMA.R_oeis_a113703_R1

noncomputable def pos (d : ℕ) := sInf {j : ℕ | 0 < j ∧ A j = d}

/-- The available rows for divisor d given the rows g selected earlier. -/
def rows (g : ℕ → ℕ) (d : ℕ) : Set ℕ :=
  {j | 0 < j ∧ j < 2*d ∧ d ∣ j*(j+1)/2 ∧ ∀ e, 0 < e → e < d → g e ≠ j}

private theorem lengths (n : ℕ) : (L n).length = n := (prefix_length_and_bound n).1

private theorem choice_at (j : ℕ) (hj : 0 < j) :
    0 < A j ∧ A j ∣ j*(j+1)/2 ∧ A j ∉ L (j-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [inverseTerm lengths, Nat.succ_sub_one]
  exact unused_divisor_mem m

private theorem first (d : ℕ) (hd : 0 < d) :
    0 < pos d ∧ pos d < 2*d ∧ A (pos d) = d := by
  obtain ⟨i,hi,b,e⟩ := appears_by_twice_value_minus_one d hd
  have mem : i ∈ {j : ℕ | 0 < j ∧ A j = d} := ⟨hi,e⟩
  have sol := Nat.sInf_mem ⟨i,mem⟩
  exact ⟨sol.1, lt_of_le_of_lt (Nat.sInf_le mem) (by omega), sol.2⟩

private theorem row_unique (j : ℕ) (hj : 0 < j) : pos (A j) = j := by
  have h := choice_at j hj
  obtain ⟨positive,_,eq⟩ := first _ h.1
  have le : pos (A j) ≤ j := Nat.sInf_le (s := {i : ℕ | 0 < i ∧ A i = A j}) ⟨hj,rfl⟩
  by_contra ne
  have seen := greedy_value_mem_prefix positive
  rw [eq] at seen
  exact h.2.2 (mem_prefix_of_le (by omega) seen)

/-- Every row that could be chosen earlier must already be occupied by a
smaller divisor. Otherwise d itself was available in the forward scan. -/
theorem reverse_least (d : ℕ) (hd : 0 < d) : IsLeast (rows pos d) (pos d) := by
  obtain ⟨hp,lt,eq⟩ := first d hd
  constructor
  · refine ⟨hp, lt, by have q := (choice_at _ hp).2.1; rwa [eq] at q, ?_⟩
    intro e he ed same
    have h := (first e he).2.2
    rw [same, eq] at h
    omega
  · rintro j ⟨hj, _, divides, free⟩
    by_contra! early
    have unseen : d ∉ L (j-1) := by
      intro seen
      obtain ⟨i,hi,b,e⟩ := inverseIndexOfMem lengths seen
      have le : pos d ≤ i := Nat.sInf_le (s := {m : ℕ | 0 < m ∧ A m = d}) ⟨hi,e⟩
      omega
    have le : A j ≤ d := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [inverseTerm lengths]
      exact Nat.sInf_le (s := inverseCandidates m) ⟨hd,divides,unseen⟩
    have strict : A j < d := by
      apply lt_of_le_of_ne le
      intro h
      have e := row_unique j hj
      rw [h] at e
      omega
    exact free (A j) (choice_at _ hj).1 strict (row_unique j hj)

end OMA.S_oeis_a113703

theorem OMA.solution : OMA.R_oeis_a113703_R1.H1 := by
  exact OMA.S_oeis_a113703.reverse_least
