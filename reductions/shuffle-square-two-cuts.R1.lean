import OMAStatements.S_shuffle_square_two_cuts

-- Credit: @Qwert-ly
-- Credit: @vavo for the queue join and run split, @Harry-Jing for prior work.
namespace OMA.R_shuffle_square_two_cuts_R1

open OMA.S_shuffle_square_two_cuts

-- Each tag assigns a letter to one of two copies. Shift both index sets
-- together so that indices outside the word never enter the complement.
lemma pick_step (x : Fin 2) (w : List (Fin 2)) (S T : Finset ℕ)
    (h : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T) :
    pick (x :: w) S = if 0 ∈ S then x :: pick w T else pick w T := by
  have hf : (((List.range w.length).map Nat.succ).filter (· ∈ S)) =
      ((List.range w.length).filter (· ∈ T)).map Nat.succ := by
    rw [List.filter_map]
    simp only [Function.comp_def, h]
  unfold pick
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, hf]
  by_cases h0 : 0 ∈ S <;> simp [h0, List.filterMap_map]

lemma other_step (x : Fin 2) (w : List (Fin 2)) (S T : Finset ℕ)
    (h : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T) :
    pick (x :: w) (Finset.range (x :: w).length \ S) =
      if 0 ∈ S then pick w (Finset.range w.length \ T)
      else x :: pick w (Finset.range w.length \ T) := by
  have hc : ∀ i : ℕ, i.succ ∈ (Finset.range (x :: w).length \ S) ↔
      i ∈ (Finset.range w.length \ T) := by
    intro i
    simp only [Finset.mem_sdiff, Finset.mem_range, List.length_cons,
      Nat.succ_lt_succ_iff, h]
  rw [pick_step x w _ _ hc]
  by_cases h0 : 0 ∈ S <;> simp [h0]

lemma indices_of_tags (z : List (Fin 2 × Bool)) :
    ∃ S : Finset ℕ,
      pick (z.map Prod.fst) S = (z.filter Prod.snd).map Prod.fst ∧
      pick (z.map Prod.fst) (Finset.range (z.map Prod.fst).length \ S) =
        (z.filter (fun p => !p.2)).map Prod.fst := by
  induction z with
  | nil => exact ⟨∅, by simp [pick], by simp [pick]⟩
  | cons p z ih =>
    obtain ⟨x, b⟩ := p
    obtain ⟨T, ht, hf⟩ := ih
    let S := if b = true then insert 0 (T.image Nat.succ) else T.image Nat.succ
    have hs : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T := by
      intro i
      unfold S
      split <;> simp
    have hz : 0 ∈ S ↔ b = true := by
      unfold S
      cases b <;> simp
    refine ⟨S, ?_, ?_⟩
    · rw [List.map_cons, pick_step x _ S T hs, ht]
      simp only [hz]
      cases b <;> simp
    · rw [List.map_cons, other_step x _ S T hs, hf]
      simp only [hz]
      cases b <;> simp

lemma tags_of_indices (w : List (Fin 2)) (S : Finset ℕ) :
    ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
      (z.filter Prod.snd).map Prod.fst = pick w S ∧
      (z.filter (fun p => !p.2)).map Prod.fst = pick w (Finset.range w.length \ S) := by
  induction w generalizing S with
  | nil => exact ⟨[], by simp [pick]⟩
  | cons x w ih =>
    let T := S.preimage Nat.succ (fun _ _ _ _ e => Nat.succ.inj e)
    have hs : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T := by
      intro i
      dsimp only [T]
      exact Finset.mem_preimage.symm
    obtain ⟨z, hw, ht, hf⟩ := ih T
    refine ⟨(x, decide (0 ∈ S)) :: z, by simp [hw], ?_, ?_⟩
    · rw [pick_step x w S T hs]
      by_cases h : 0 ∈ S <;> simp [h, ht]
    · rw [other_step x w S T hs]
      by_cases h : 0 ∈ S <;> simp [h, hf]

lemma tagged_iff (w : List (Fin 2)) :
    IsShuffleSquare w ↔ ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨z, hw, ht, hf⟩ := tags_of_indices w S
    exact ⟨z, hw, ht.trans (h.trans hf.symm)⟩
  · rintro ⟨z, rfl, h⟩
    obtain ⟨S, ht, hf⟩ := indices_of_tags z
    exact ⟨S, ht.trans (h.trans hf.symm)⟩

lemma exchange_tags (z : List (Fin 2 × Bool)) :
    ∃ y : List (Fin 2 × Bool), y.map Prod.fst = z.map Prod.fst ∧
      (y.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst ∧
      (y.filter (fun p => !p.2)).map Prod.fst = (z.filter Prod.snd).map Prod.fst := by
  induction z with
  | nil => exact ⟨[], by simp⟩
  | cons p z ih =>
    obtain ⟨y, hw, ht, hf⟩ := ih
    obtain ⟨x, b⟩ := p
    refine ⟨(x, !b) :: y, ?_⟩
    cases b <;> simp [hw, ht, hf]

-- At any prescribed boundary the two left traces are comparable prefixes.
-- Exchange both colors if necessary to put the longer trace first.
lemma join_iff (l s : List (Fin 2)) :
    IsShuffleSquare (l ++ s) ↔
    ∃ u v : List (Fin 2 × Bool), u.map Prod.fst = l ∧ v.map Prod.fst = s ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r := by
  rw [tagged_iff]
  constructor
  · rintro ⟨z, hw, he⟩
    obtain ⟨u, v, rfl, hu, hv⟩ := List.map_eq_append_iff.mp hw
    simp only [List.filter_append, List.map_append] at he
    rcases List.append_eq_append_iff.mp he with ⟨q, h₁, h₂⟩ | ⟨q, h₁, h₂⟩
    · obtain ⟨u', eu, tu, fu⟩ := exchange_tags u
      obtain ⟨v', ev, tv, fv⟩ := exchange_tags v
      exact ⟨u', v', eu.trans hu, ev.trans hv, _, q, _,
        tu.trans h₁, fu, tv, fv.trans h₂⟩
    · exact ⟨u, v, hu, hv, _, q, _, h₁, rfl, rfl, h₂⟩
  · rintro ⟨u, v, hu, hv, t, q, r, h₁, h₂, h₃, h₄⟩
    refine ⟨u ++ v, by rw [List.map_append, hu, hv], ?_⟩
    simp only [List.filter_append, List.map_append, h₁, h₂, h₃, h₄, List.append_assoc]

-- The three transpositions include all rotations by allowing an empty part.
lemma realize (a b c : List (Fin 2))
    (h : ∃ u v : List (Fin 2 × Bool),
      ((u.map Prod.fst = b ++ a ∧ v.map Prod.fst = c) ∨
       (u.map Prod.fst = a ∧ v.map Prod.fst = c ++ b) ∨
       (u.map Prod.fst = c ∧ v.map Prod.fst = b ++ a)) ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r) :
    ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten := by
  obtain ⟨u, v, ho, hj⟩ := h
  rcases ho with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · refine ⟨Equiv.swap 0 1, ?_⟩
    have hs := (join_iff (b ++ a) c).mpr ⟨u, v, hu, hv, hj⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    change IsShuffleSquare [b, a, c].flatten
    simpa [List.append_assoc] using hs
  · refine ⟨Equiv.swap 1 2, ?_⟩
    have hs := (join_iff a (c ++ b)).mpr ⟨u, v, hu, hv, hj⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    change IsShuffleSquare [a, c, b].flatten
    simpa [List.append_assoc] using hs
  · refine ⟨Equiv.swap 0 2, ?_⟩
    have hs := (join_iff c (b ++ a)).mpr ⟨u, v, hu, hv, hj⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    change IsShuffleSquare [c, b, a].flatten
    simpa [List.append_assoc] using hs

def H1 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) →
    ((∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) ∨
      (∃ l r : List (Fin 2), ∃ d : Fin 2, ∃ k : ℕ,
        w = l ++ List.replicate k d ++ r ∧ 0 < k ∧ w.count d ≤ 2 * k)) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    ∃ u v : List (Fin 2 × Bool),
      ((u.map Prod.fst = b ++ a ∧ v.map Prod.fst = c) ∨
       (u.map Prod.fst = a ∧ v.map Prod.fst = c ++ b) ∨
       (u.map Prod.fst = c ∧ v.map Prod.fst = b ++ a)) ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r

def H2 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) →
    ¬ ((∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) ∨
      (∃ l r : List (Fin 2), ∃ d : Fin 2, ∃ k : ℕ,
        w = l ++ List.replicate k d ++ r ∧ 0 < k ∧ w.count d ≤ 2 * k)) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    ∃ u v : List (Fin 2 × Bool),
      ((u.map Prod.fst = b ++ a ∧ v.map Prod.fst = c) ∨
       (u.map Prod.fst = a ∧ v.map Prod.fst = c ++ b) ∨
       (u.map Prod.fst = c ∧ v.map Prod.fst = b ++ a)) ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r

theorem main : H1 → H2 → type_of% @OMA.S_shuffle_square_two_cuts.main := by
  intro h₁ h₂ w he
  by_cases hs : ((∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) ∨
      (∃ l r : List (Fin 2), ∃ d : Fin 2, ∃ k : ℕ,
        w = l ++ List.replicate k d ++ r ∧ 0 < k ∧ w.count d ≤ 2 * k))
  · obtain ⟨a, b, c, hw, hj⟩ := h₁ w he hs
    exact ⟨a, b, c, hw, realize a b c hj⟩
  · obtain ⟨a, b, c, hw, hj⟩ := h₂ w he hs
    exact ⟨a, b, c, hw, realize a b c hj⟩

end OMA.R_shuffle_square_two_cuts_R1
