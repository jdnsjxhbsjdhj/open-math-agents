import OMAStatements.S_perfect_partition_derangements_reduced_latin_squares_every_n

-- Reduction perfect-partition-derangements-reduced-latin-squares-every-n.R1 (Brualdi-Chiang-Li: the derangements of [n] split into perfect sets for every n >= 2).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the cases 2 <= n <= 5, each by an explicit partition of the
-- derangements of Fin n into perfect sets (found by an exact-cover search, checked by `decide`).
-- The general lemma `exists_of_lists` turns lists of derangements that pass finite checks (each list
-- is a perfect set, the concatenation has no repeats and numDerangements n entries) into a
-- Finpartition of D n (a cardinality argument, so the n! permutations are never enumerated).
-- What is left:
-- H1: n = 6 and n = 7 (both known: Li, Soosiah and Yu for n = 6, arXiv:2611.07118 for n = 7).
-- H2: every n >= 8 (open, conjectured in arXiv:2611.07118, Conjecture 5.1).

namespace OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1

open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

/-- The cases left below 8 that are known in the literature but not proved here. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 7 → ∃ Q : Finpartition (D n), ∀ P ∈ Q.parts, IsPerfectSet n P

/-- Every n ≥ 8 (open). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∃ Q : Finpartition (D n), ∀ P ∈ Q.parts, IsPerfectSet n P

theorem mem_D_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} : σ ∈ D n ↔ ∀ x, σ x ≠ x := by
  unfold D
  rw [Set.mem_toFinset]
  exact Iff.rfl

theorem card_D (n : ℕ) : (D n).card = numDerangements n := by
  unfold D
  rw [Set.toFinset_card, card_derangements_eq_numDerangements, Fintype.card_fin]

/-- A list relation that is pairwise and symmetric holds between any two distinct members. -/
theorem pairwise_forall_ne {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b := by
  intro L
  induction L with
  | nil => intro _ a ha; simp at ha
  | cons x xs ih =>
    intro hp a ha b hb hab
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hs _ _ (hp.1 a ha')
      · exact ih hp.2 a ha' b hb' hab

/-- From a list of lists of permutations that passes finite checks, a partition of `D n` into
perfect sets. The checks: every entry is a derangement; every list has `n - 1` entries; in every
list, each ordered pair `(i, j)` with `i ≠ j` is hit, and two entries that agree at one point are
equal; the concatenation has no repeats and has `numDerangements n` entries. -/
theorem exists_of_lists (n : ℕ) (hn : 2 ≤ n) (L : List (List (Equiv.Perm (Fin n))))
    (h1 : ∀ l ∈ L, ∀ σ ∈ l, ∀ x, σ x ≠ x)
    (h2 : ∀ l ∈ L, l.length = n - 1)
    (h3 : ∀ l ∈ L, ∀ i j : Fin n, i ≠ j → ∃ σ ∈ l, σ i = j)
    (h4 : ∀ l ∈ L, ∀ σ ∈ l, ∀ τ ∈ l, ∀ i, σ i = τ i → σ = τ)
    (h5 : L.flatten.Nodup)
    (h6 : L.flatten.length = numDerangements n) :
    ∃ Q : Finpartition (D n), ∀ P ∈ Q.parts, IsPerfectSet n P := by
  classical
  obtain ⟨hnd, hpw⟩ := List.nodup_flatten.mp h5
  set parts : Finset (Finset (Equiv.Perm (Fin n))) := (L.map List.toFinset).toFinset with hparts
  have hmemparts : ∀ P, P ∈ parts ↔ ∃ l ∈ L, l.toFinset = P := by
    intro P
    rw [hparts, List.mem_toFinset, List.mem_map]
  have hP : ∀ P ∈ parts, IsPerfectSet n P := by
    intro P hP'
    obtain ⟨l, hl, rfl⟩ := (hmemparts P).mp hP'
    refine ⟨fun σ hσ => mem_D_iff.mpr (h1 l hl σ (List.mem_toFinset.mp hσ)), ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup (hnd l hl), h2 l hl]
    · intro i j hij
      obtain ⟨σ, hσ, hσij⟩ := h3 l hl i j hij
      refine ⟨σ, ⟨List.mem_toFinset.mpr hσ, hσij⟩, ?_⟩
      rintro τ ⟨hτ, hτij⟩
      exact h4 l hl τ (List.mem_toFinset.mp hτ) σ hσ i (hτij.trans hσij.symm)
  have hpd : (parts : Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint id := by
    intro P hP' Q hQ' hPQ
    obtain ⟨l, hl, rfl⟩ := (hmemparts P).mp hP'
    obtain ⟨m, hm, rfl⟩ := (hmemparts Q).mp hQ'
    have hlm : l ≠ m := fun h => hPQ (by rw [h])
    have hd := pairwise_forall_ne (fun a b h => List.disjoint_comm.mp h) hpw l hl m hm hlm
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro σ hσl hσm
    exact hd (List.mem_toFinset.mp hσl) (List.mem_toFinset.mp hσm)
  have hsub : parts.sup id ⊆ D n := Finset.sup_le (fun P hP' => (hP P hP').1)
  have hflat : L.flatten.toFinset ⊆ parts.sup id := by
    intro σ hσ
    obtain ⟨l, hl, hσl⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hσ)
    exact Finset.mem_sup.mpr ⟨l.toFinset, (hmemparts _).mpr ⟨l, hl, rfl⟩, List.mem_toFinset.mpr hσl⟩
  have hsup : parts.sup id = D n := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_D, ← h6, ← List.toFinset_card_of_nodup h5]
    exact Finset.card_le_card hflat
  have hbot : (⊥ : Finset (Equiv.Perm (Fin n))) ∉ parts := by
    intro h
    have h2' := (hP ⊥ h).2.1
    rw [Finset.bot_eq_empty, Finset.card_empty] at h2'
    omega
  exact ⟨⟨parts, Finset.supIndep_iff_pairwiseDisjoint.mpr hpd, hsup, hbot⟩, hP⟩

/-- An explicit partition of the derangements of `Fin 2` into 1 perfect sets; each
permutation is given by its table of values and the table of its inverse. -/
theorem case2 : ∃ Q : Finpartition (D 2), ∀ P ∈ Q.parts, IsPerfectSet 2 P := by
  apply exists_of_lists 2 (by norm_num)
    [[⟨![1, 0], ![1, 0], by decide, by decide⟩]]
  all_goals decide +kernel

/-- An explicit partition of the derangements of `Fin 3` into 1 perfect sets; each
permutation is given by its table of values and the table of its inverse. -/
theorem case3 : ∃ Q : Finpartition (D 3), ∀ P ∈ Q.parts, IsPerfectSet 3 P := by
  apply exists_of_lists 3 (by norm_num)
    [[⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩]]
  all_goals decide +kernel

/-- An explicit partition of the derangements of `Fin 4` into 3 perfect sets; each
permutation is given by its table of values and the table of its inverse. -/
theorem case4 : ∃ Q : Finpartition (D 4), ∀ P ∈ Q.parts, IsPerfectSet 4 P := by
  apply exists_of_lists 4 (by norm_num)
    [[⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩, ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩],
     [⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩, ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩],
     [⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩, ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩]]
  all_goals decide +kernel

/-- An explicit partition of the derangements of `Fin 5` into 11 perfect sets; each
permutation is given by its table of values and the table of its inverse. -/
theorem case5 : ∃ Q : Finpartition (D 5), ∀ P ∈ Q.parts, IsPerfectSet 5 P := by
  apply exists_of_lists 5 (by norm_num)
    [[⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3], by decide, by decide⟩, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, ⟨![3, 4, 1, 2, 0], ![4, 2, 3, 0, 1], by decide, by decide⟩, ⟨![4, 2, 0, 1, 3], ![2, 3, 1, 4, 0], by decide, by decide⟩],
     [⟨![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], by decide, by decide⟩, ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2], by decide, by decide⟩, ⟨![3, 4, 1, 0, 2], ![3, 2, 4, 0, 1], by decide, by decide⟩, ⟨![4, 0, 3, 2, 1], ![1, 4, 3, 2, 0], by decide, by decide⟩],
     [⟨![1, 3, 4, 0, 2], ![3, 0, 4, 1, 2], by decide, by decide⟩, ⟨![2, 4, 3, 1, 0], ![4, 3, 0, 2, 1], by decide, by decide⟩, ⟨![3, 2, 0, 4, 1], ![2, 4, 1, 0, 3], by decide, by decide⟩, ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩],
     [⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩, ⟨![2, 4, 1, 0, 3], ![3, 2, 0, 4, 1], by decide, by decide⟩, ⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩, ⟨![4, 2, 3, 1, 0], ![4, 3, 1, 2, 0], by decide, by decide⟩],
     [⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩, ⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩, ⟨![3, 4, 0, 2, 1], ![2, 4, 3, 0, 1], by decide, by decide⟩, ⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩],
     [⟨![1, 2, 4, 0, 3], ![3, 0, 1, 4, 2], by decide, by decide⟩, ⟨![2, 0, 3, 4, 1], ![1, 4, 0, 2, 3], by decide, by decide⟩, ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩, ⟨![4, 3, 1, 2, 0], ![4, 2, 3, 1, 0], by decide, by decide⟩],
     [⟨![1, 0, 4, 2, 3], ![1, 0, 3, 4, 2], by decide, by decide⟩, ⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩, ⟨![3, 2, 1, 4, 0], ![4, 2, 1, 0, 3], by decide, by decide⟩, ⟨![4, 3, 0, 1, 2], ![2, 3, 4, 1, 0], by decide, by decide⟩],
     [⟨![1, 3, 4, 2, 0], ![4, 0, 3, 1, 2], by decide, by decide⟩, ⟨![2, 4, 0, 1, 3], ![2, 3, 0, 4, 1], by decide, by decide⟩, ⟨![3, 0, 1, 4, 2], ![1, 2, 4, 0, 3], by decide, by decide⟩, ⟨![4, 2, 3, 0, 1], ![3, 4, 1, 2, 0], by decide, by decide⟩],
     [⟨![1, 4, 0, 2, 3], ![2, 0, 3, 4, 1], by decide, by decide⟩, ⟨![2, 3, 1, 4, 0], ![4, 2, 0, 1, 3], by decide, by decide⟩, ⟨![3, 2, 4, 0, 1], ![3, 4, 1, 0, 2], by decide, by decide⟩, ⟨![4, 0, 3, 1, 2], ![1, 3, 4, 2, 0], by decide, by decide⟩],
     [⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩, ⟨![2, 0, 1, 4, 3], ![1, 2, 0, 4, 3], by decide, by decide⟩, ⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩, ⟨![4, 3, 0, 2, 1], ![2, 4, 3, 1, 0], by decide, by decide⟩],
     [⟨![1, 4, 3, 2, 0], ![4, 0, 3, 2, 1], by decide, by decide⟩, ⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩, ⟨![3, 0, 4, 1, 2], ![1, 3, 4, 0, 2], by decide, by decide⟩, ⟨![4, 2, 1, 0, 3], ![3, 2, 1, 4, 0], by decide, by decide⟩]]
  all_goals decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n.main := by
  intro h1 h2 n hn
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ (6 ≤ n ∧ n ≤ 7) ∨ 8 ≤ n by omega) with rfl | rfl | rfl | rfl | h | h
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact h1 n h.1 h.2
  · exact h2 n h

end OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1
