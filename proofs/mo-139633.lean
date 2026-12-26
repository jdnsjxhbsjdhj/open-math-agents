import OMAStatements.S_mo_139633

open OMA.S_mo_139633 Cardinal

namespace OMA.P139633

variable {Λ : Type} {I : Set (Set (Set Λ))}

lemma empty_mem (h : NormalFine I) : (∅ : Set (Set Λ)) ∈ I :=
  h.down _ _ (Set.empty_subset _) h.countable

lemma union_mem (h : NormalFine I) {X Y : Set (Set Λ)} (hX : X ∈ I) (hY : Y ∈ I) : X ∪ Y ∈ I := by
  refine h.down _ _ ?_ (h.iUnion (fun n => if n = 0 then X else Y) fun n => ?_)
  · rintro z (hz | hz)
    · exact Set.mem_iUnion.2 ⟨0, by simpa using hz⟩
    · exact Set.mem_iUnion.2 ⟨1, by simpa using hz⟩
  · by_cases hn : n = 0
    · simpa [hn] using hX
    · simpa [hn] using hY

lemma part_one {n : ℕ} (hn : 1 ≤ n) (hΛ : #Λ = ℵ_ n) (h : NormalFine I) :
    ∃ (A : Set Λ) (X : Λ → Set (Set Λ)), #A = ℵ_ n ∧ (∀ a ∈ A, X a ∉ I) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (X a) (X b) := by
  classical
  have hne : Nonempty Λ := by
    rw [← mk_ne_zero_iff, hΛ]
    exact (aleph_pos _).ne'
  have hen : ∀ z : Set Λ, ∃ f : ℕ → Λ, z.Countable → z ⊆ Set.range f := by
    intro z
    by_cases hz : z.Countable
    · obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hz
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => hne.some, fun h => absurd h hz⟩
  choose e he using hen
  let B : ℕ → Λ → Set (Set Λ) := fun k a => {z | e z k = a}
  have key : (⋃ k, {a | B k a ∉ I}) = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hc
    refine h.proper (h.down _ _ ?_ (union_mem h (union_mem h h.countable (h.fine a))
      (h.iUnion (fun k => B k a) hc)))
    intro z _
    by_cases hz : z.Countable
    · by_cases ha : a ∈ z
      · obtain ⟨k, hk⟩ := he z hz ha
        exact Or.inr (Set.mem_iUnion.2 ⟨k, hk⟩)
      · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl hz)
  have hreg : (ℵ_ (n : Ordinal.{0}) : Cardinal.{0}).IsRegular := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := isRegular_aleph_add_one (m : Ordinal.{0})
    simpa using this
  have hlt : #ℕ < (ℵ_ (n : Ordinal.{0}) : Cardinal.{0}) := by
    rw [mk_nat, ← aleph_zero, aleph_lt_aleph]
    exact_mod_cast hn
  have hex : ∃ k, ¬ #{a | B k a ∉ I} < (ℵ_ (n : Ordinal.{0}) : Cardinal.{0}) := by
    by_contra hc
    push Not at hc
    have h1 := (card_iUnion_lt_iff_forall_of_isRegular hreg hlt).2 hc
    rw [key, mk_univ, hΛ] at h1
    exact lt_irrefl _ h1
  obtain ⟨k, hk⟩ := hex
  refine ⟨{a | B k a ∉ I}, B k, le_antisymm (hΛ ▸ mk_set_le _) (not_lt.1 hk), fun a ha => ha, ?_⟩
  intro a _ b _ hab
  rw [Set.disjoint_left]
  intro z hz hz'
  exact hab (Eq.trans (Eq.symm hz) hz')

lemma part_two [Infinite Λ] (h : NormalFine I) (hs : Saturated I) : Precipitous I := by
  classical
  intro S hS W hW href
  -- index the partitions by `Λ`
  have hen : ∀ n, ∃ e : Λ → Set (Set Λ), (∀ a, e a ∈ W n) ∧ ∀ X ∈ W n, ∃ a, e a = X := by
    intro n
    obtain ⟨X₀, hX₀, -⟩ := (hW n).max S hS subset_rfl
    obtain ⟨g⟩ := Cardinal.le_def _ _ |>.1 (hs (W n) (fun X hX => ((hW n).pos X hX).1) (hW n).disj)
    have : Nonempty (W n) := ⟨⟨X₀, hX₀⟩⟩
    refine ⟨fun a => (Function.invFun g a : W n).1, fun a => (Function.invFun g a : W n).2, ?_⟩
    intro X hX
    refine ⟨g ⟨X, hX⟩, ?_⟩
    show (Function.invFun g (g ⟨X, hX⟩) : W n).1 = X
    rw [Function.leftInverse_invFun g.injective]
  choose e heW hes using hen
  have hg : ∀ n a, ∃ b, e (n + 1) a ⊆ e n b := by
    intro n a
    obtain ⟨Y, hY, hYs⟩ := href n _ (heW (n + 1) a)
    obtain ⟨b, rfl⟩ := hes n Y hY
    exact ⟨b, hYs⟩
  choose g hg using hg
  -- three small sets
  let N₁ : ℕ → Set (Set Λ) := fun n => {z | ∃ a ∈ z, z ∈ {z : Set Λ | ∃ b ∈ z,
    z ∈ if e n a = e n b then (∅ : Set (Set Λ)) else e n a ∩ e n b}}
  let N₂ : ℕ → Set (Set Λ) := fun n => {z | z ∈ S ∧ ∀ a ∈ z, z ∉ e n a}
  let N₃ : ℕ → Set (Set Λ) := fun n => {z | ∃ a ∈ z, z ∈ {z : Set Λ | g n a ∉ z}}
  have h1 : ∀ n, N₁ n ∈ I := by
    intro n
    refine h.normal _ fun a => h.normal _ fun b => ?_
    split_ifs with hab
    · exact empty_mem h
    · exact (hW n).disj _ (heW n a) _ (heW n b) hab
  have h2 : ∀ n, N₂ n ∈ I := by
    intro n
    by_contra hc
    obtain ⟨X, hX, hX'⟩ := (hW n).max _ hc fun z hz => hz.1
    obtain ⟨a, rfl⟩ := hes n X hX
    refine hX' (h.down _ _ ?_ (h.fine a))
    rintro z ⟨⟨_, hz⟩, hz'⟩ ha
    exact hz a ha hz'
  have h3 : ∀ n, N₃ n ∈ I := fun n => h.normal _ fun a => h.fine _
  have h4 : ∃ z ∈ S, ∀ n, z ∉ N₁ n ∧ z ∉ N₂ n ∧ z ∉ N₃ n := by
    by_contra hc
    push Not at hc
    refine hS (h.down _ _ ?_ (h.iUnion (fun n => N₁ n ∪ N₂ n ∪ N₃ n)
      fun n => union_mem h (union_mem h (h1 n) (h2 n)) (h3 n)))
    intro z hz
    obtain ⟨n, hn⟩ := hc z hz
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    by_cases k1 : z ∈ N₁ n
    · exact Or.inl (Or.inl k1)
    · by_cases k2 : z ∈ N₂ n
      · exact Or.inl (Or.inr k2)
      · exact Or.inr (hn k1 k2)
  obtain ⟨z, hzS, hz⟩ := h4
  have h5 : ∀ n, ∃ a ∈ z, z ∈ e n a := by
    intro n
    by_contra hc
    push Not at hc
    exact (hz n).2.1 ⟨hzS, hc⟩
  choose a haz ha using h5
  refine ⟨fun n => e n (a n), fun n => heW n _, fun n => ?_, z, Set.mem_iInter.2 ha⟩
  have h6 : g n (a (n + 1)) ∈ z := by
    by_contra hc
    exact (hz n).2.2 ⟨a (n + 1), haz _, hc⟩
  have h7 : e n (g n (a (n + 1))) = e n (a n) := by
    by_contra hc
    refine (hz n).1 ⟨g n (a (n + 1)), h6, a n, haz n, ?_⟩
    rw [if_neg hc]
    exact ⟨hg n _ (ha (n + 1)), ha n⟩
  show e (n + 1) (a (n + 1)) ⊆ e n (a n)
  rw [← h7]
  exact hg n (a (n + 1))

end OMA.P139633

open OMA.P139633

theorem OMA.solution : type_of% @OMA.S_mo_139633.main :=
  ⟨fun _ hn _ hΛ _ hI => part_one hn hΛ hI, fun _ _ _ hI hs => part_two hI hs⟩
