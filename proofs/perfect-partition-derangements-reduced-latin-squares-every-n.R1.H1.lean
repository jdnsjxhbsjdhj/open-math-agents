import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1

-- Step perfect-partition-derangements-reduced-latin-squares-every-n.R1.H1: hypothesis H1 of reduction perfect-partition-derangements-reduced-latin-squares-every-n.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 6 ≤ n → n ≤ 7 → ∃ Q : Finpartition (D n), ∀ P ∈ Q.parts, IsPerfectSet n P

namespace OMA.H1_perfect_partition

open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
open OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1

private def conjPerm {n : ℕ} (g σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (g.symm.trans σ).trans g

private def conjList {n : ℕ} (g : Equiv.Perm (Fin n))
    (l : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  l.map (conjPerm g)

private lemma conjList_derang {n : ℕ} (g : Equiv.Perm (Fin n))
    {l : List (Equiv.Perm (Fin n))} (h : ∀ σ ∈ l, ∀ x, σ x ≠ x) :
    ∀ σ ∈ conjList g l, ∀ x, σ x ≠ x := by
  intro σ hσ x hx
  rcases List.mem_map.mp hσ with ⟨τ, hτ, rfl⟩
  have htx : τ (g.symm x) = g.symm x := by
    apply g.injective
    simpa [conjPerm] using hx
  exact h τ hτ (g.symm x) htx

private lemma conjList_length {n : ℕ} (g : Equiv.Perm (Fin n))
    (l : List (Equiv.Perm (Fin n))) : (conjList g l).length = l.length :=
  List.length_map _

private lemma conjList_hit {n : ℕ} (g : Equiv.Perm (Fin n))
    {l : List (Equiv.Perm (Fin n))} (h : ∀ i j : Fin n, i ≠ j → ∃ σ ∈ l, σ i = j) :
    ∀ i j : Fin n, i ≠ j → ∃ σ ∈ conjList g l, σ i = j := by
  intro i j hij
  have hij' : g.symm i ≠ g.symm j := fun heq => hij (g.symm.injective heq)
  obtain ⟨τ, hτ, hτij⟩ := h (g.symm i) (g.symm j) hij'
  refine ⟨conjPerm g τ, List.mem_map_of_mem hτ, ?_⟩
  simp [conjPerm, hτij]

private lemma conjList_uniq {n : ℕ} (g : Equiv.Perm (Fin n))
    {l : List (Equiv.Perm (Fin n))}
    (h : ∀ σ ∈ l, ∀ τ ∈ l, ∀ i, σ i = τ i → σ = τ) :
    ∀ σ ∈ conjList g l, ∀ τ ∈ conjList g l, ∀ i, σ i = τ i → σ = τ := by
  intro σ hσ τ hτ i hi
  rcases List.mem_map.mp hσ with ⟨σ', hσ', rfl⟩
  rcases List.mem_map.mp hτ with ⟨τ', hτ', rfl⟩
  have h' : σ' (g.symm i) = τ' (g.symm i) := by
    apply g.injective
    simpa [conjPerm] using hi
  rw [h σ' hσ' τ' hτ' (g.symm i) h']

private inductive BitTrie
  | empty : BitTrie
  | leaf : BitTrie
  | branch (l r : BitTrie) : BitTrie

private def memTrie : ℕ → ℕ → BitTrie → Bool
  | 0, _, BitTrie.leaf => true
  | k + 1, x, BitTrie.branch l r =>
    if x % 2 == 0 then memTrie k (x / 2) l else memTrie k (x / 2) r
  | _, _, _ => false

private def insertTrie : ℕ → ℕ → BitTrie → Option BitTrie
  | 0, _, BitTrie.empty => some BitTrie.leaf
  | 0, _, _ => none
  | k + 1, x, BitTrie.empty =>
    if x % 2 == 0 then
      (insertTrie k (x / 2) BitTrie.empty).map (fun l => BitTrie.branch l BitTrie.empty)
    else
      (insertTrie k (x / 2) BitTrie.empty).map (fun r => BitTrie.branch BitTrie.empty r)
  | k + 1, x, BitTrie.branch l r =>
    if x % 2 == 0 then
      (insertTrie k (x / 2) l).map (fun l' => BitTrie.branch l' r)
    else
      (insertTrie k (x / 2) r).map (fun r' => BitTrie.branch l r')
  | _ + 1, _, BitTrie.leaf => none

private def insertAll (k : ℕ) : List ℕ → BitTrie → Option BitTrie
  | [], t => some t
  | x :: xs, t =>
    match insertTrie k x t with
    | none => none
    | some t' => insertAll k xs t'

private lemma insertTrie_not_mem :
    ∀ k x t t', insertTrie k x t = some t' → memTrie k x t = false
  | 0, _, BitTrie.empty, _, _ => rfl
  | 0, _, BitTrie.leaf, _, h => by simp [insertTrie] at h
  | 0, _, BitTrie.branch _ _, _, h => by simp [insertTrie] at h
  | _ + 1, _, BitTrie.empty, _, _ => rfl
  | _ + 1, _, BitTrie.leaf, _, h => by simp [insertTrie] at h
  | k + 1, x, BitTrie.branch l r, t', h => by
    simp only [insertTrie, memTrie] at h ⊢
    by_cases hx : (x % 2 == 0) = true
    · simp only [if_pos hx, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨l', hl', _⟩
      exact insertTrie_not_mem k (x / 2) l l' hl'
    · simp only [if_neg hx, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨r', hr', _⟩
      exact insertTrie_not_mem k (x / 2) r r' hr'

private lemma insertTrie_mem_self :
    ∀ k x t t', insertTrie k x t = some t' → memTrie k x t' = true
  | 0, _, BitTrie.empty, _, h => by simp [insertTrie] at h; subst h; rfl
  | 0, _, BitTrie.leaf, _, h => by simp [insertTrie] at h
  | 0, _, BitTrie.branch _ _, _, h => by simp [insertTrie] at h
  | _ + 1, _, BitTrie.leaf, _, h => by simp [insertTrie] at h
  | k + 1, x, BitTrie.empty, t', h => by
    simp only [insertTrie] at h
    split at h <;> rename_i hx
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      simp only [memTrie, hx]
      exact insertTrie_mem_self k (x / 2) BitTrie.empty l' hl'
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      simp only [memTrie, hx]
      exact insertTrie_mem_self k (x / 2) BitTrie.empty r' hr'
  | k + 1, x, BitTrie.branch l r, t', h => by
    simp only [insertTrie] at h
    split at h <;> rename_i hx
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      simp only [memTrie, hx]
      exact insertTrie_mem_self k (x / 2) l l' hl'
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      simp only [memTrie, hx]
      exact insertTrie_mem_self k (x / 2) r r' hr'

private lemma insertTrie_mem_mono :
    ∀ k x y t t', insertTrie k x t = some t' → memTrie k y t = true → memTrie k y t' = true
  | 0, _, _, BitTrie.empty, _, _, hy => by simp [memTrie] at hy
  | 0, _, _, BitTrie.leaf, _, h, _ => by simp [insertTrie] at h
  | 0, _, _, BitTrie.branch _ _, _, h, _ => by simp [insertTrie] at h
  | _ + 1, _, _, BitTrie.empty, _, _, hy => by simp [memTrie] at hy
  | _ + 1, _, _, BitTrie.leaf, _, h, _ => by simp [insertTrie] at h
  | k + 1, x, y, BitTrie.branch l r, t', h, hy => by
    simp only [insertTrie] at h
    simp only [memTrie] at hy
    split at h
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      simp only [memTrie]
      by_cases hyb : (y % 2 == 0) = true <;> simp only [hyb, ↓reduceIte] at hy ⊢
      · exact insertTrie_mem_mono k (x / 2) (y / 2) l l' hl' hy
      · exact hy
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      simp only [memTrie]
      by_cases hyb : (y % 2 == 0) = true <;> simp only [hyb, ↓reduceIte] at hy ⊢
      · exact hy
      · exact insertTrie_mem_mono k (x / 2) (y / 2) r r' hr' hy

private lemma insertAll_spec (k : ℕ) :
    ∀ l t t', insertAll k l t = some t' → (∀ x ∈ l, memTrie k x t = false) ∧ l.Nodup
  | [], _, _, _ => ⟨fun _ h => by simp at h, List.nodup_nil⟩
  | x :: xs, t, t', h => by
    simp only [insertAll] at h
    cases ht : insertTrie k x t with
    | none => simp [ht] at h
    | some t1 =>
      simp only [ht] at h
      obtain ⟨hxs_mem, hxs_nd⟩ := insertAll_spec k xs t1 t' h
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, hxs_nd⟩⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact insertTrie_not_mem k y t t1 ht
        · cases hm : memTrie k y t
          · rfl
          · exfalso
            have h1 := insertTrie_mem_mono k x y t t1 ht hm
            rw [hxs_mem y hy'] at h1
            exact Bool.false_ne_true h1
      · intro hx
        have h1 := insertTrie_mem_self k x t t1 ht
        rw [hxs_mem x hx] at h1
        exact Bool.false_ne_true h1

private lemma nodup_of_trie {α : Type*} (k : ℕ) (f : α → ℕ)
    (l : List α) (h : (insertAll k (l.map f) BitTrie.empty).isSome = true) :
    l.Nodup := by
  apply List.Nodup.of_map f
  cases ht : insertAll k (l.map f) BitTrie.empty with
  | none => simp [ht] at h
  | some t' => exact (insertAll_spec k (l.map f) BitTrie.empty t' ht).2

private def isGoodSquare {n : ℕ} (l : List (Equiv.Perm (Fin n))) : Bool :=
  l.length == n - 1 &&
  l.all (fun σ => (List.finRange n).all (fun x => σ x != x)) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      i == j || l.any (fun σ => σ i == j))) &&
  l.all (fun σ => l.all (fun τ =>
    (List.finRange n).all (fun i =>
      !(σ i == τ i) || (List.finRange n).all (fun x => σ x == τ x))))

private lemma goodSquare_spec {n : ℕ} {l : List (Equiv.Perm (Fin n))}
    (h : isGoodSquare l = true) :
    (∀ σ ∈ l, ∀ x, σ x ≠ x) ∧
    (l.length = n - 1) ∧
    (∀ i j : Fin n, i ≠ j → ∃ σ ∈ l, σ i = j) ∧
    (∀ σ ∈ l, ∀ τ ∈ l, ∀ i, σ i = τ i → σ = τ) := by
  simp only [isGoodSquare, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true,
    List.mem_finRange, true_implies, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨hlen, hder⟩, hhit⟩, huniq⟩ := h
  refine ⟨hder, hlen, ?_, ?_⟩
  · intro i j hij
    rcases hhit i j with rfl | ⟨σ, hσ, hσij⟩
    · exact absurd rfl hij
    · exact ⟨σ, hσ, hσij⟩
  · intro σ hσ τ hτ i hi
    rcases huniq σ hσ τ hτ i with hne | hall
    · exact absurd hi hne
    · exact Equiv.ext hall

/-! ### Case n = 6 (C₅ conjugation, 3 fixed + 10 orbits of 5 = 53 perfect sets) -/

private def permCode6 (σ : Equiv.Perm (Fin 6)) : ℕ :=
  (σ 0).val + 6 * ((σ 1).val + 6 * ((σ 2).val + 6 * ((σ 3).val + 6 * ((σ 4).val + 6 * (σ 5).val))))

private def c5Elems : List (Equiv.Perm (Fin 6)) :=
  [ ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩,
    ⟨![0, 2, 3, 4, 5, 1], ![0, 5, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![0, 3, 4, 5, 1, 2], ![0, 4, 5, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 4, 5, 1, 2, 3], ![0, 3, 4, 5, 1, 2], by decide, by decide⟩,
    ⟨![0, 5, 1, 2, 3, 4], ![0, 2, 3, 4, 5, 1], by decide, by decide⟩ ]

private def fixed6 : List (List (Equiv.Perm (Fin 6))) :=
  [ [⟨![1, 0, 3, 5, 2, 4], ![1, 0, 4, 2, 5, 3], by decide, by decide⟩,
    ⟨![2, 5, 0, 4, 1, 3], ![2, 4, 0, 5, 3, 1], by decide, by decide⟩,
    ⟨![3, 4, 1, 0, 5, 2], ![3, 2, 5, 0, 1, 4], by decide, by decide⟩,
    ⟨![4, 3, 5, 2, 0, 1], ![4, 5, 3, 1, 0, 2], by decide, by decide⟩,
    ⟨![5, 2, 4, 1, 3, 0], ![5, 3, 1, 4, 2, 0], by decide, by decide⟩],
    [⟨![1, 0, 4, 2, 5, 3], ![1, 0, 3, 5, 2, 4], by decide, by decide⟩,
    ⟨![2, 4, 0, 5, 3, 1], ![2, 5, 0, 4, 1, 3], by decide, by decide⟩,
    ⟨![3, 2, 5, 0, 1, 4], ![3, 4, 1, 0, 5, 2], by decide, by decide⟩,
    ⟨![4, 5, 3, 1, 0, 2], ![4, 3, 5, 2, 0, 1], by decide, by decide⟩,
    ⟨![5, 3, 1, 4, 2, 0], ![5, 2, 4, 1, 3, 0], by decide, by decide⟩],
    [⟨![1, 0, 5, 4, 3, 2], ![1, 0, 5, 4, 3, 2], by decide, by decide⟩,
    ⟨![2, 3, 0, 1, 5, 4], ![2, 3, 0, 1, 5, 4], by decide, by decide⟩,
    ⟨![3, 5, 4, 0, 2, 1], ![3, 5, 4, 0, 2, 1], by decide, by decide⟩,
    ⟨![4, 2, 1, 5, 0, 3], ![4, 2, 1, 5, 0, 3], by decide, by decide⟩,
    ⟨![5, 4, 3, 2, 1, 0], ![5, 4, 3, 2, 1, 0], by decide, by decide⟩] ]

private def orbGens6 : List (List (Equiv.Perm (Fin 6))) :=
  [ [⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩,
    ⟨![2, 4, 5, 1, 3, 0], ![5, 3, 0, 4, 1, 2], by decide, by decide⟩,
    ⟨![3, 5, 4, 0, 1, 2], ![3, 4, 5, 0, 2, 1], by decide, by decide⟩,
    ⟨![4, 3, 0, 5, 2, 1], ![2, 5, 4, 1, 0, 3], by decide, by decide⟩,
    ⟨![5, 2, 1, 4, 0, 3], ![4, 2, 1, 5, 3, 0], by decide, by decide⟩],
    [⟨![1, 0, 3, 4, 5, 2], ![1, 0, 5, 2, 3, 4], by decide, by decide⟩,
    ⟨![2, 5, 0, 1, 3, 4], ![2, 3, 0, 4, 5, 1], by decide, by decide⟩,
    ⟨![3, 2, 4, 5, 1, 0], ![5, 4, 1, 0, 2, 3], by decide, by decide⟩,
    ⟨![4, 3, 5, 0, 2, 1], ![3, 5, 4, 1, 0, 2], by decide, by decide⟩,
    ⟨![5, 4, 1, 2, 0, 3], ![4, 2, 3, 5, 1, 0], by decide, by decide⟩],
    [⟨![1, 0, 4, 5, 2, 3], ![1, 0, 4, 5, 2, 3], by decide, by decide⟩,
    ⟨![2, 4, 3, 0, 5, 1], ![3, 5, 0, 2, 1, 4], by decide, by decide⟩,
    ⟨![3, 2, 5, 4, 1, 0], ![5, 4, 1, 0, 3, 2], by decide, by decide⟩,
    ⟨![4, 5, 0, 1, 3, 2], ![2, 3, 5, 4, 0, 1], by decide, by decide⟩,
    ⟨![5, 3, 1, 2, 0, 4], ![4, 2, 3, 1, 5, 0], by decide, by decide⟩],
    [⟨![1, 0, 5, 4, 2, 3], ![1, 0, 4, 5, 3, 2], by decide, by decide⟩,
    ⟨![2, 5, 4, 1, 3, 0], ![5, 3, 0, 4, 2, 1], by decide, by decide⟩,
    ⟨![3, 4, 1, 5, 0, 2], ![4, 2, 5, 0, 1, 3], by decide, by decide⟩,
    ⟨![4, 2, 3, 0, 5, 1], ![3, 5, 1, 2, 0, 4], by decide, by decide⟩,
    ⟨![5, 3, 0, 2, 1, 4], ![2, 4, 3, 1, 5, 0], by decide, by decide⟩],
    [⟨![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3], by decide, by decide⟩,
    ⟨![2, 4, 5, 1, 0, 3], ![4, 3, 0, 5, 1, 2], by decide, by decide⟩,
    ⟨![3, 0, 1, 4, 5, 2], ![1, 2, 5, 0, 3, 4], by decide, by decide⟩,
    ⟨![4, 5, 3, 2, 1, 0], ![5, 4, 3, 2, 0, 1], by decide, by decide⟩,
    ⟨![5, 3, 4, 0, 2, 1], ![3, 5, 4, 1, 2, 0], by decide, by decide⟩],
    [⟨![1, 2, 3, 0, 5, 4], ![3, 0, 1, 2, 5, 4], by decide, by decide⟩,
    ⟨![2, 5, 1, 4, 0, 3], ![4, 2, 0, 5, 3, 1], by decide, by decide⟩,
    ⟨![3, 0, 4, 5, 1, 2], ![1, 4, 5, 0, 2, 3], by decide, by decide⟩,
    ⟨![4, 3, 5, 1, 2, 0], ![5, 3, 4, 1, 0, 2], by decide, by decide⟩,
    ⟨![5, 4, 0, 2, 3, 1], ![2, 5, 3, 4, 1, 0], by decide, by decide⟩],
    [⟨![1, 2, 4, 5, 3, 0], ![5, 0, 1, 4, 2, 3], by decide, by decide⟩,
    ⟨![2, 0, 1, 4, 5, 3], ![1, 2, 0, 5, 3, 4], by decide, by decide⟩,
    ⟨![3, 4, 5, 2, 0, 1], ![4, 5, 3, 0, 1, 2], by decide, by decide⟩,
    ⟨![4, 5, 3, 0, 1, 2], ![3, 4, 5, 2, 0, 1], by decide, by decide⟩,
    ⟨![5, 3, 0, 1, 2, 4], ![2, 3, 4, 1, 5, 0], by decide, by decide⟩],
    [⟨![1, 2, 5, 4, 0, 3], ![4, 0, 1, 5, 3, 2], by decide, by decide⟩,
    ⟨![2, 3, 4, 0, 5, 1], ![3, 5, 0, 1, 2, 4], by decide, by decide⟩,
    ⟨![3, 4, 0, 5, 1, 2], ![2, 4, 5, 0, 1, 3], by decide, by decide⟩,
    ⟨![4, 5, 3, 1, 2, 0], ![5, 3, 4, 2, 0, 1], by decide, by decide⟩,
    ⟨![5, 0, 1, 2, 3, 4], ![1, 2, 3, 4, 5, 0], by decide, by decide⟩],
    [⟨![1, 2, 5, 4, 3, 0], ![5, 0, 1, 4, 3, 2], by decide, by decide⟩,
    ⟨![2, 3, 1, 0, 5, 4], ![3, 2, 0, 1, 5, 4], by decide, by decide⟩,
    ⟨![3, 5, 4, 1, 0, 2], ![4, 3, 5, 0, 2, 1], by decide, by decide⟩,
    ⟨![4, 0, 3, 5, 2, 1], ![1, 5, 4, 2, 0, 3], by decide, by decide⟩,
    ⟨![5, 4, 0, 2, 1, 3], ![2, 4, 3, 5, 1, 0], by decide, by decide⟩],
    [⟨![1, 3, 5, 0, 2, 4], ![3, 0, 4, 1, 5, 2], by decide, by decide⟩,
    ⟨![2, 5, 1, 4, 3, 0], ![5, 2, 0, 4, 3, 1], by decide, by decide⟩,
    ⟨![3, 0, 4, 2, 5, 1], ![1, 5, 3, 0, 2, 4], by decide, by decide⟩,
    ⟨![4, 2, 0, 5, 1, 3], ![2, 4, 1, 5, 0, 3], by decide, by decide⟩,
    ⟨![5, 4, 3, 1, 0, 2], ![4, 3, 5, 2, 1, 0], by decide, by decide⟩] ]

private def L6 : List (List (Equiv.Perm (Fin 6))) :=
  fixed6 ++ orbGens6.flatMap (fun l => c5Elems.map (fun g => conjList g l))

private lemma base6_ok : (fixed6 ++ orbGens6).all isGoodSquare = true := by
  decide +kernel

private lemma L6_nodup : L6.flatten.Nodup :=
  nodup_of_trie 16 permCode6 L6.flatten (by decide +kernel)

private lemma L6_len : L6.flatten.length = numDerangements 6 := by
  decide +kernel

private lemma case6 : ∃ Q : Finpartition (D 6), ∀ P ∈ Q.parts, IsPerfectSet 6 P := by
  have hb : ∀ l ∈ fixed6 ++ orbGens6, isGoodSquare l = true := List.all_eq_true.mp base6_ok
  refine exists_of_lists 6 (by decide) L6 ?_ ?_ ?_ ?_ L6_nodup L6_len
  · intro l hl
    rcases List.mem_append.mp hl with hf | ho
    · exact (goodSquare_spec (hb l (List.mem_append_left _ hf))).1
    · rcases List.mem_flatMap.mp ho with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      exact conjList_derang g (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).1
  · intro l hl
    rcases List.mem_append.mp hl with hf | ho
    · exact (goodSquare_spec (hb l (List.mem_append_left _ hf))).2.1
    · rcases List.mem_flatMap.mp ho with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      rw [conjList_length]
      exact (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).2.1
  · intro l hl
    rcases List.mem_append.mp hl with hf | ho
    · exact (goodSquare_spec (hb l (List.mem_append_left _ hf))).2.2.1
    · rcases List.mem_flatMap.mp ho with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      exact conjList_hit g (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).2.2.1
  · intro l hl
    rcases List.mem_append.mp hl with hf | ho
    · exact (goodSquare_spec (hb l (List.mem_append_left _ hf))).2.2.2
    · rcases List.mem_flatMap.mp ho with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      exact conjList_uniq g (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).2.2.2

/-! ### Case n = 7 (AGL(1, 7) conjugation, 1 cyclic + 1 orbit of 14 + 7 orbits of 42 = 309 perfect sets) -/

private def permCode7 (σ : Equiv.Perm (Fin 7)) : ℕ :=
  (σ 0).val + 7 * ((σ 1).val + 7 * ((σ 2).val + 7 * ((σ 3).val + 7 * ((σ 4).val + 7 * ((σ 5).val + 7 * (σ 6).val)))))

private def agl7Elem (a : Fin 7) (ainv : Fin 7) (b : Fin 7)
    (ha : a * ainv = 1) : Equiv.Perm (Fin 7) where
  toFun x := a * x + b
  invFun x := ainv * (x - b)
  left_inv x := by
    change ainv * (a * x + b - b) = x
    rw [add_sub_cancel_right, ← mul_assoc, mul_comm ainv a, ha, one_mul]
  right_inv x := by
    change a * (ainv * (x - b)) + b = x
    rw [← mul_assoc, ha, one_mul, sub_add_cancel]

private def agl7_14 : List (Equiv.Perm (Fin 7)) :=
  (List.finRange 7).flatMap fun b =>
    [agl7Elem 1 1 b (by decide), agl7Elem 6 6 b (by decide)]

private def agl7_42 : List (Equiv.Perm (Fin 7)) :=
  (List.finRange 7).flatMap fun b =>
    [ agl7Elem 1 1 b (by decide),
      agl7Elem 2 4 b (by decide),
      agl7Elem 3 5 b (by decide),
      agl7Elem 4 2 b (by decide),
      agl7Elem 5 3 b (by decide),
      agl7Elem 6 6 b (by decide) ]

private def cyc7 : List (Equiv.Perm (Fin 7)) :=
  [⟨![1, 2, 3, 4, 5, 6, 0], ![6, 0, 1, 2, 3, 4, 5], by decide, by decide⟩,
    ⟨![2, 3, 4, 5, 6, 0, 1], ![5, 6, 0, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![3, 4, 5, 6, 0, 1, 2], ![4, 5, 6, 0, 1, 2, 3], by decide, by decide⟩,
    ⟨![4, 5, 6, 0, 1, 2, 3], ![3, 4, 5, 6, 0, 1, 2], by decide, by decide⟩,
    ⟨![5, 6, 0, 1, 2, 3, 4], ![2, 3, 4, 5, 6, 0, 1], by decide, by decide⟩,
    ⟨![6, 0, 1, 2, 3, 4, 5], ![1, 2, 3, 4, 5, 6, 0], by decide, by decide⟩]

private def gen7_14 : List (Equiv.Perm (Fin 7)) :=
  [⟨![1, 2, 5, 4, 6, 3, 0], ![6, 0, 1, 5, 3, 2, 4], by decide, by decide⟩,
    ⟨![2, 5, 4, 6, 3, 0, 1], ![5, 6, 0, 4, 2, 1, 3], by decide, by decide⟩,
    ⟨![4, 6, 3, 0, 1, 2, 5], ![3, 4, 5, 2, 0, 6, 1], by decide, by decide⟩,
    ⟨![3, 4, 6, 5, 0, 1, 2], ![4, 5, 6, 0, 1, 3, 2], by decide, by decide⟩,
    ⟨![6, 0, 1, 2, 5, 4, 3], ![1, 2, 3, 6, 5, 4, 0], by decide, by decide⟩,
    ⟨![5, 3, 0, 1, 2, 6, 4], ![2, 3, 4, 1, 6, 0, 5], by decide, by decide⟩]

private def gens7_42 : List (List (Equiv.Perm (Fin 7))) :=
  [ [⟨![1, 0, 3, 4, 2, 6, 5], ![1, 0, 4, 2, 3, 6, 5], by decide, by decide⟩,
    ⟨![2, 6, 1, 5, 0, 4, 3], ![4, 2, 0, 6, 5, 3, 1], by decide, by decide⟩,
    ⟨![3, 4, 5, 1, 6, 2, 0], ![6, 3, 5, 0, 1, 2, 4], by decide, by decide⟩,
    ⟨![4, 2, 6, 0, 5, 3, 1], ![3, 6, 1, 5, 0, 4, 2], by decide, by decide⟩,
    ⟨![5, 3, 4, 6, 1, 0, 2], ![5, 4, 6, 1, 2, 0, 3], by decide, by decide⟩,
    ⟨![6, 5, 0, 2, 3, 1, 4], ![2, 5, 3, 4, 6, 1, 0], by decide, by decide⟩],
    [⟨![1, 0, 3, 6, 5, 4, 2], ![1, 0, 6, 2, 5, 4, 3], by decide, by decide⟩,
    ⟨![2, 5, 1, 4, 6, 3, 0], ![6, 2, 0, 5, 3, 1, 4], by decide, by decide⟩,
    ⟨![3, 4, 6, 1, 0, 2, 5], ![4, 3, 5, 0, 1, 6, 2], by decide, by decide⟩,
    ⟨![4, 2, 0, 5, 3, 6, 1], ![2, 6, 1, 4, 0, 3, 5], by decide, by decide⟩,
    ⟨![5, 6, 4, 2, 1, 0, 3], ![5, 4, 3, 6, 2, 0, 1], by decide, by decide⟩,
    ⟨![6, 3, 5, 0, 2, 1, 4], ![3, 5, 4, 1, 6, 2, 0], by decide, by decide⟩],
    [⟨![1, 0, 4, 5, 3, 6, 2], ![1, 0, 6, 4, 2, 3, 5], by decide, by decide⟩,
    ⟨![2, 6, 5, 1, 0, 3, 4], ![4, 3, 0, 5, 6, 2, 1], by decide, by decide⟩,
    ⟨![3, 4, 6, 2, 5, 0, 1], ![5, 6, 3, 0, 1, 4, 2], by decide, by decide⟩,
    ⟨![4, 5, 1, 0, 6, 2, 3], ![3, 2, 5, 6, 0, 1, 4], by decide, by decide⟩,
    ⟨![5, 2, 3, 6, 1, 4, 0], ![6, 4, 1, 2, 5, 0, 3], by decide, by decide⟩,
    ⟨![6, 3, 0, 4, 2, 1, 5], ![2, 5, 4, 1, 3, 6, 0], by decide, by decide⟩],
    [⟨![1, 0, 5, 2, 3, 6, 4], ![1, 0, 3, 4, 6, 2, 5], by decide, by decide⟩,
    ⟨![2, 3, 6, 0, 1, 4, 5], ![3, 4, 0, 1, 5, 6, 2], by decide, by decide⟩,
    ⟨![3, 6, 1, 4, 5, 0, 2], ![5, 2, 6, 0, 3, 4, 1], by decide, by decide⟩,
    ⟨![4, 5, 0, 1, 6, 2, 3], ![2, 3, 5, 6, 0, 1, 4], by decide, by decide⟩,
    ⟨![5, 2, 4, 6, 0, 3, 1], ![4, 6, 1, 5, 2, 0, 3], by decide, by decide⟩,
    ⟨![6, 4, 3, 5, 2, 1, 0], ![6, 5, 4, 2, 1, 3, 0], by decide, by decide⟩],
    [⟨![1, 0, 5, 2, 6, 3, 4], ![1, 0, 3, 5, 6, 2, 4], by decide, by decide⟩,
    ⟨![2, 3, 4, 6, 0, 1, 5], ![4, 5, 0, 1, 2, 6, 3], by decide, by decide⟩,
    ⟨![3, 4, 1, 5, 2, 6, 0], ![6, 2, 4, 0, 1, 3, 5], by decide, by decide⟩,
    ⟨![4, 2, 6, 1, 5, 0, 3], ![5, 3, 1, 6, 0, 4, 2], by decide, by decide⟩,
    ⟨![5, 6, 0, 4, 3, 2, 1], ![2, 6, 5, 4, 3, 0, 1], by decide, by decide⟩,
    ⟨![6, 5, 3, 0, 1, 4, 2], ![3, 4, 6, 2, 5, 1, 0], by decide, by decide⟩],
    [⟨![1, 0, 5, 2, 6, 4, 3], ![1, 0, 3, 6, 5, 2, 4], by decide, by decide⟩,
    ⟨![2, 3, 4, 6, 5, 1, 0], ![6, 5, 0, 1, 2, 4, 3], by decide, by decide⟩,
    ⟨![3, 2, 6, 5, 1, 0, 4], ![5, 4, 1, 0, 6, 3, 2], by decide, by decide⟩,
    ⟨![4, 5, 1, 0, 3, 6, 2], ![3, 2, 6, 4, 0, 1, 5], by decide, by decide⟩,
    ⟨![5, 6, 3, 4, 0, 2, 1], ![4, 6, 5, 2, 3, 0, 1], by decide, by decide⟩,
    ⟨![6, 4, 0, 1, 2, 3, 5], ![2, 3, 4, 5, 1, 6, 0], by decide, by decide⟩],
    [⟨![1, 0, 5, 4, 6, 2, 3], ![1, 0, 5, 6, 3, 2, 4], by decide, by decide⟩,
    ⟨![2, 3, 4, 6, 1, 0, 5], ![5, 4, 0, 1, 2, 6, 3], by decide, by decide⟩,
    ⟨![3, 6, 0, 5, 2, 4, 1], ![2, 6, 4, 0, 5, 3, 1], by decide, by decide⟩,
    ⟨![4, 5, 1, 2, 3, 6, 0], ![6, 2, 3, 4, 0, 1, 5], by decide, by decide⟩,
    ⟨![5, 4, 6, 1, 0, 3, 2], ![4, 3, 6, 5, 1, 0, 2], by decide, by decide⟩,
    ⟨![6, 2, 3, 0, 5, 1, 4], ![3, 5, 1, 2, 6, 4, 0], by decide, by decide⟩] ]

private def L7 : List (List (Equiv.Perm (Fin 7))) :=
  [cyc7] ++
  agl7_14.map (fun g => conjList g gen7_14) ++
  gens7_42.flatMap (fun l => agl7_42.map (fun g => conjList g l))

private lemma base7_ok : ([cyc7, gen7_14] ++ gens7_42).all isGoodSquare = true := by
  decide +kernel

private lemma L7_nodup : L7.flatten.Nodup :=
  nodup_of_trie 20 permCode7 L7.flatten (by decide +kernel)

private lemma L7_len : L7.flatten.length = numDerangements 7 := by
  decide +kernel

private lemma case7 : ∃ Q : Finpartition (D 7), ∀ P ∈ Q.parts, IsPerfectSet 7 P := by
  have hb : ∀ l ∈ [cyc7, gen7_14] ++ gens7_42, isGoodSquare l = true := List.all_eq_true.mp base7_ok
  refine exists_of_lists 7 (by decide) L7 ?_ ?_ ?_ ?_ L7_nodup L7_len
  · intro l hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl
        exact (goodSquare_spec (hb cyc7 (by simp))).1
      · rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
        exact conjList_derang g (goodSquare_spec (hb gen7_14 (by simp))).1
    · rcases List.mem_flatMap.mp h3 with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      exact conjList_derang g (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).1
  · intro l hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl
        exact (goodSquare_spec (hb cyc7 (by simp))).2.1
      · rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
        rw [conjList_length]
        exact (goodSquare_spec (hb gen7_14 (by simp))).2.1
    · rcases List.mem_flatMap.mp h3 with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      rw [conjList_length]
      exact (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).2.1
  · intro l hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl
        exact (goodSquare_spec (hb cyc7 (by simp))).2.2.1
      · rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
        exact conjList_hit g (goodSquare_spec (hb gen7_14 (by simp))).2.2.1
    · rcases List.mem_flatMap.mp h3 with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      exact conjList_hit g (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).2.2.1
  · intro l hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_singleton.mp h1 with rfl
        exact (goodSquare_spec (hb cyc7 (by simp))).2.2.2
      · rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
        exact conjList_uniq g (goodSquare_spec (hb gen7_14 (by simp))).2.2.2
    · rcases List.mem_flatMap.mp h3 with ⟨l0, hl0, hg⟩
      rcases List.mem_map.mp hg with ⟨g, _, rfl⟩
      exact conjList_uniq g (goodSquare_spec (hb l0 (List.mem_append_right _ hl0))).2.2.2

end OMA.H1_perfect_partition

theorem OMA.solution : OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1.H1 := by
  intro n h6 h7
  have h67 : n = 6 ∨ n = 7 := by omega
  rcases h67 with rfl | rfl
  · exact OMA.H1_perfect_partition.case6
  · exact OMA.H1_perfect_partition.case7
