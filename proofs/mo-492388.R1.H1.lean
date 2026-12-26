import OMAReductions.R_mo_492388_R1

/-! Coherent finite-to-one ranks from a cofinal Kurepa family. -/

-- Credit: @bigdegenenergy
-- The patch uses the least index of an earlier domain containing a point.
open Set OMA.R_mo_492388_R1

namespace OMA.P_mo_492388_R1_H1

variable {X : Type}
abbrev Entry (X : Type) := Set X × (X → ℕ)

def Small (p : Entry X) : Prop :=
  ∀ n : ℕ, {x | x ∈ p.1 ∧ p.2 x ≤ n}.Finite

def Agrees (p q : Entry X) : Prop :=
  {x | x ∈ p.1 ∧ x ∈ q.1 ∧ p.2 x ≠ q.2 x}.Finite

/-- A cofinal Kurepa family of countable sets. -/
def TraceFamily (K : Set (Set X)) : Prop :=
  (∀ A ∈ K, Set.Countable A) ∧
  (∀ A : Set X, A.Countable → ∃ B ∈ K, A ⊆ B) ∧
  ∀ A : Set X, A.Countable → ((fun B => A ∩ B) '' K).Countable

def Numbered (X : Type) : Prop :=
  ∃ f : Set X → X → ℕ,
    (∀ A, Set.Countable A → Small (A, f A)) ∧
    ∀ A B, Set.Countable A → Set.Countable B → Agrees (A, f A) (B, f B)



theorem agrees_comm {p q : Entry X} : Agrees p q ↔ Agrees q p := by
  unfold Agrees
  have he : {x | x ∈ p.1 ∧ x ∈ q.1 ∧ p.2 x ≠ q.2 x} =
      {x | x ∈ q.1 ∧ x ∈ p.1 ∧ q.2 x ≠ p.2 x} := by
    ext x
    simp only [mem_ofPred_eq, ne_comm, and_left_comm]
  rw [he]

theorem small_of_injOn {A : Set X} {e : X → ℕ} (he : InjOn e A) :
    Small (A, e) := by
  intro n
  refine (((finite_Iic n).subset ?_).of_finite_image (he.mono fun x hx => hx.1))
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

/-- Use the first domain that contains a point. The domain index bounds the rank below. -/
theorem patch (A : Set X) (hA : A.Countable) (B : ℕ → Entry X)
    (hB : ∀ i, Small (B i)) (hpair : ∀ i j, Agrees (B i) (B j)) :
    ∃ f : X → ℕ, Small (A, f) ∧ ∀ i, Agrees (A, f) (B i) := by
  classical
  obtain ⟨e, he⟩ := countable_iff_exists_injOn.mp hA
  let f (x : X) : ℕ :=
    if h : ∃ i, x ∈ (B i).1 then max (Nat.find h) ((B (Nat.find h)).2 x) else e x
  refine ⟨f, ?_, ?_⟩
  · intro n
    refine ((small_of_injOn he n).union
      ((finite_Iic n).biUnion fun i _ => hB i n)).subset ?_
    intro x hx
    change x ∈ A ∧ f x ≤ n at hx
    by_cases h : ∃ i, x ∈ (B i).1
    · have hh : max (Nat.find h) ((B (Nat.find h)).2 x) ≤ n := by
        simpa only [f, dif_pos h] using hx.2
      exact Or.inr (mem_iUnion₂.mpr ⟨Nat.find h, (max_le_iff.mp hh).1,
        Nat.find_spec h, (max_le_iff.mp hh).2⟩)
    · exact Or.inl ⟨hx.1, by simpa only [f, dif_neg h] using hx.2⟩
  · intro j
    refine ((finite_Iic j).biUnion
      (fun i _ => (hB i j).union (hpair i j))).subset ?_
    intro x hx
    change x ∈ A ∧ x ∈ (B j).1 ∧ f x ≠ (B j).2 x at hx
    let h : ∃ i, x ∈ (B i).1 := ⟨j, hx.2.1⟩
    have hj : Nat.find h ≤ j := Nat.find_min' h hx.2.1
    refine mem_iUnion₂.mpr ⟨Nat.find h, hj, ?_⟩
    by_cases hval : (B (Nat.find h)).2 x ≤ j
    · exact Or.inl ⟨Nat.find_spec h, hval⟩
    · refine Or.inr ⟨Nat.find_spec h, hx.2.1, ?_⟩
      have hf : f x = (B (Nat.find h)).2 x := by
        simp only [f, dif_pos h]
        exact max_eq_right (hj.trans (Nat.le_of_lt (lt_of_not_ge hval)))
      simpa only [hf] using hx.2.2


theorem number_family (K : Set (Set X)) (hK : TraceFamily K) :
    ∃ f : Set X → X → ℕ,
      (∀ A ∈ K, Small (A, f A)) ∧ ∀ A ∈ K, ∀ B ∈ K, Agrees (A, f A) (B, f B) := by
  classical
  let Good (M : Set (Entry X)) : Prop :=
    (∀ p ∈ M, p.1 ∈ K ∧ Small p) ∧ ∀ p ∈ M, ∀ q ∈ M, Agrees p q
  obtain ⟨M, hM⟩ := zorn_subset {M | Good M} (by
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro p hp
      obtain ⟨s, hs, hp⟩ := mem_sUnion.mp hp
      exact (show Good s from hc hs).1 p hp
    · intro p hp q hq
      obtain ⟨s, hs, hp⟩ := mem_sUnion.mp hp
      obtain ⟨t, ht, hq⟩ := mem_sUnion.mp hq
      rcases chain.total hs ht with h | h
      · exact (show Good t from hc ht).2 p (h hp) q hq
      · exact (show Good s from hc hs).2 p hp q (h hq))
  have gm : Good M := hM.prop
  have exists_entry : ∀ A ∈ K, ∃ f : X → ℕ, (A, f) ∈ M := by
    intro A hA
    -- One representative is enough for each trace on the new domain.
    let T : Set (Set X) := (fun p : Entry X => A ∩ p.1) '' M
    have ht : T.Countable := (hK.2.2 A (hK.1 A hA)).mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.1, (gm.1 p hp).1, rfl⟩)
    have reps : ∀ t : T, ∃ p ∈ M, A ∩ p.1 = t.1 := fun t => t.2
    choose pick hpick htrace using reps
    let empty : Entry X := (∅, fun _ => 0)
    let R : Set (Entry X) := insert empty (range pick)
    have hr : R.Countable := ((@countable_range _ _ ht pick)).insert _
    obtain ⟨B, hB⟩ := hr.exists_eq_range ⟨empty, mem_insert _ _⟩
    have hBm : ∀ i, B i = empty ∨ B i ∈ M := by
      intro i
      have hi : B i ∈ R := hB.symm ▸ mem_range_self i
      rcases mem_insert_iff.mp hi with h | ⟨t, h⟩
      · exact Or.inl h
      · exact Or.inr (h ▸ hpick t)
    have hBs : ∀ i, Small (B i) := by
      intro i
      rcases hBm i with h | h
      · rw [h]
        simp [Small, empty]
      · exact (gm.1 _ h).2
    have hBa : ∀ i j, Agrees (B i) (B j) := by
      intro i j
      rcases hBm i with h | hi
      · rw [h]
        simp [Agrees, empty]
      rcases hBm j with h | hj
      · rw [h]
        simp [Agrees, empty]
      · exact gm.2 _ hi _ hj
    obtain ⟨f, hf, hfB⟩ := patch A (hK.1 A hA) B hBs hBa
    have hfM : ∀ p ∈ M, Agrees (A, f) p := by
      intro p hp
      let t : T := ⟨A ∩ p.1, ⟨p, hp, rfl⟩⟩
      have hmem : pick t ∈ R := mem_insert_of_mem _ (mem_range_self t)
      obtain ⟨i, hi⟩ := hB ▸ hmem
      have hEq : A ∩ (pick t).1 = A ∩ p.1 := htrace t
      refine ((hfB i).union (gm.2 _ (hpick t) p hp)).subset ?_
      intro x hx
      change x ∈ A ∧ x ∈ p.1 ∧ f x ≠ p.2 x at hx
      have hx' : x ∈ (pick t).1 := (show x ∈ A ∩ (pick t).1 from
        hEq.symm ▸ ⟨hx.1, hx.2.1⟩).2
      by_cases he : f x = (pick t).2 x
      · exact Or.inr ⟨hx', hx.2.1, fun h => hx.2.2 (he.trans h)⟩
      · exact Or.inl (by simpa only [hi] using
          (show x ∈ {y | y ∈ A ∧ y ∈ (pick t).1 ∧ f y ≠ (pick t).2 y} from
            ⟨hx.1, hx', he⟩))
    have extend : Good (insert (A, f) M) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases mem_insert_iff.mp hp with rfl | hp
        · exact ⟨hA, hf⟩
        · exact gm.1 p hp
      · intro p hp q hq
        rcases mem_insert_iff.mp hp with rfl | hp
        · rcases mem_insert_iff.mp hq with rfl | hq
          · simp [Agrees]
          · exact hfM q hq
        · rcases mem_insert_iff.mp hq with rfl | hq
          · exact agrees_comm.mp (hfM p hp)
          · exact gm.2 p hp q hq
    have eq := hM.eq_of_subset extend (subset_insert (A, f) M)
    exact ⟨f, eq.symm ▸ mem_insert _ _⟩
  choose f hf using exists_entry
  let g (A : Set X) : X → ℕ := if h : A ∈ K then f A h else fun _ => 0
  refine ⟨g, ?_, ?_⟩
  · intro A hA
    simpa [g, hA] using (gm.1 _ (hf A hA)).2
  · intro A hA B hB
    simpa [g, hA, hB] using gm.2 _ (hf A hA) _ (hf B hB)

theorem numbering (K : Set (Set X)) (hK : TraceFamily K) : Numbered X := by
  classical
  obtain ⟨f, hf, ha⟩ := number_family K hK
  choose B hB hs using hK.2.1
  let g (A : Set X) : X → ℕ := if h : A.Countable then f (B A h) else fun _ => 0
  refine ⟨g, ?_, ?_⟩
  · intro A hA n
    refine (hf _ (hB A hA) n).subset ?_
    intro x hx
    exact ⟨hs A hA hx.1, by simpa [g, hA] using hx.2⟩
  · intro A C hA hC
    refine (ha _ (hB A hA) _ (hB C hC)).subset ?_
    intro x hx
    exact ⟨hs A hA hx.1, hs C hC hx.2.1, by simpa [g, hA, hC] using hx.2.2⟩

end OMA.P_mo_492388_R1_H1

theorem OMA.solution : OMA.R_mo_492388_R1.H1 := by
  change (∃ K : Set (Set ℝ), OMA.P_mo_492388_R1_H1.TraceFamily K) →
    OMA.P_mo_492388_R1_H1.Numbered ℝ
  rintro ⟨K, hK⟩
  exact OMA.P_mo_492388_R1_H1.numbering K hK
