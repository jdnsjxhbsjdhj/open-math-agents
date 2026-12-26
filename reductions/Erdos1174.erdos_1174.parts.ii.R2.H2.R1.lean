import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R2

/-!
Replace label agreement by a covering problem. At one finite stage of
any exhaustion, it suffices to hit a single edge in each infinite
subset of a suitable infinite set. The set need not be a clique.
-/
namespace OMA.R_Erdos1174_erdos_1174_parts_ii_R2_H2_R1

open Cardinal SimpleGraph

/-- Binary infinite Ramsey thinning. -/
def H1 : Prop :=
  ∀ (V : Type) (S : Set V), S.Infinite → ∀ P : Sym2 V → Prop,
    ∃ T ⊆ S, T.Infinite ∧
      (T.Pairwise (fun x y ↦ P s(x,y)) ∨ T.Pairwise (fun x y ↦ ¬ P s(x,y)))

/-- No increasing exhaustion by edge sets admitting infinite independent
subsets inside every infinite set. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    (∀ S : Set V, G.IsClique S → S.Countable) ∧
    ∀ E : ℕ → Set (Sym2 V), Monotone E →
      (∀ x y : V, G.Adj x y → ∃ n, s(x,y) ∈ E n) →
      ∃ n : ℕ, ∃ S : Set V, S.Infinite ∧
        ∀ T ⊆ S, T.Infinite → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x,y) ∈ E n

/-- Repeatedly restrict to an infinite neighborhood. -/
lemma nested (V : Type) (S : Set V) (hi : S.Infinite) (P : Sym2 V → Prop)
    (h : ∀ T ⊆ S, T.Infinite → ∃ x ∈ T, {y ∈ T | x ≠ y ∧ P s(x,y)}.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ T.Pairwise (fun x y ↦ P s(x,y)) := by
  classical
  let A := {T : Set V // T ⊆ S ∧ T.Infinite}
  have aux (a : A) := h a.val a.property.1 a.property.2
  choose x hx hn using aux
  let step : A → A := fun a ↦ ⟨{y ∈ a.val | x a ≠ y ∧ P s(x a,y)},
    fun _ hy ↦ a.property.1 hy.1, hn a⟩
  let a : ℕ → A := Nat.rec ⟨S, Set.Subset.rfl, hi⟩ (fun _ b ↦ step b)
  have ha : Antitone (fun i ↦ (a i).val) :=
    antitone_nat_of_succ_le (fun _ _ hy ↦ hy.1)
  let f : ℕ → V := fun i ↦ x (a i)
  have hp (i j : ℕ) (hij : i < j) : f i ≠ f j ∧ P s(f i,f j) := by
    have hm : f j ∈ (a (i+1)).val := ha hij (hx (a j))
    exact hm.2
  have hf : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji ↦ (hp j i hji).1 he.symm)
      (le_of_not_gt fun hij ↦ (hp i j hij).1 he)
  refine ⟨Set.range f, Set.range_subset_iff.mpr (fun i ↦ (a i).property.1 (hx (a i))),
    Set.infinite_range_of_injective hf, ?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
  rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ hne (congrArg f e)) with hlt|hlt
  · exact (hp i j hlt).2
  · rw [Sym2.eq_swap]
    exact (hp j i hlt).2

theorem binary : H1 := by
  classical
  intro V S hi P
  by_cases h : ∀ T ⊆ S, T.Infinite → ∃ x ∈ T, {y ∈ T | x ≠ y ∧ P s(x,y)}.Infinite
  · obtain ⟨T, ht, hi', hp⟩ := nested V S hi P h
    exact ⟨T, ht, hi', Or.inl hp⟩
  push_neg at h
  obtain ⟨T, ht, hi', hf⟩ := h
  suffices hn : ∀ U ⊆ T, U.Infinite →
      ∃ x ∈ U, {y ∈ U | x ≠ y ∧ ¬ P s(x,y)}.Infinite by
    obtain ⟨U, hu, hui, hp⟩ := nested V T hi' (fun e ↦ ¬ P e) hn
    exact ⟨U, hu.trans ht, hui, Or.inr hp⟩
  intro U hu hui
  obtain ⟨x, hx⟩ := hui.nonempty
  refine ⟨x, hx, (hui.diff ((hf x (hu hx)).insert x)).mono ?_⟩
  intro y hy
  have he : x ≠ y := fun e ↦ hy.2 (Set.mem_insert_iff.mpr (Or.inl e.symm))
  exact ⟨hy.1, he, fun hp ↦ hy.2 (Set.mem_insert_iff.mpr (Or.inr ⟨hu hy.1, he, hp⟩))⟩

theorem main : H1 → H2 → OMA.R_Erdos1174_erdos_1174_parts_ii_R2.H2 := by
  intro thin h
  obtain ⟨V, G, hc, cover⟩ := h
  apply OMA.R_Erdos1174_erdos_1174_parts_ii_R2.blocks_of_graph
  refine ⟨V, G, fun S hs ↦ le_aleph0_iff_set_countable.mpr (hc S hs), ?_⟩
  intro c
  let E : ℕ → Set (Sym2 V) := fun n ↦ {e | e ∈ G.edgeSet ∧ c e ≤ n}
  have hm : Monotone E := fun _ _ hle _ he ↦ ⟨he.1, he.2.trans hle⟩
  obtain ⟨n, S, hi, hit⟩ := cover E hm (fun x y hxy ↦ ⟨c s(x,y), hxy, le_rfl⟩)
  induction n generalizing S with
  | zero =>
    obtain ⟨T, ht, hti, hp|hp⟩ := thin V S hi (fun e ↦ e ∈ E 0)
    · exact ⟨T, fun {_} hx {_} hy hne ↦ (hp hx hy hne).1, hti, 0,
        fun _ hx _ hy hne ↦ Nat.eq_zero_of_le_zero (hp hx hy hne).2⟩
    · obtain ⟨x,hx,y,hy,hne,he⟩ := hit T ht hti
      exact (hp hx hy hne he).elim
  | succ n ih =>
    obtain ⟨T, ht, hti, hp|hp⟩ := thin V S hi (fun e ↦ e ∈ G.edgeSet ∧ c e = n+1)
    · exact ⟨T, fun {_} hx {_} hy hne ↦ (hp hx hy hne).1, hti, n+1,
        fun _ hx _ hy hne ↦ (hp hx hy hne).2⟩
    · apply ih T hti
      intro U hu hui
      obtain ⟨x,hx,y,hy,hne,he⟩ := hit U (hu.trans ht) hui
      exact ⟨x,hx,y,hy,hne,he.1, Nat.le_of_lt_succ (lt_of_le_of_ne he.2
        (fun heq ↦ hp (hu hx) (hu hy) hne ⟨he.1, heq⟩))⟩

end OMA.R_Erdos1174_erdos_1174_parts_ii_R2_H2_R1
