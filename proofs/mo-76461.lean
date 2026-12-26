import OMAStatements.S_mo_76461
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_76461 Cardinal

variable {Λ : Type}

theorem tail_symm {z w : ℕ → Λ} (h : Tail z w) : Tail w z :=
  Set.Finite.subset h fun _ hn e => hn e.symm

theorem tail_trans {z w v : ℕ → Λ} (h : Tail z w) (h' : Tail w v) : Tail z v := by
  refine Set.Finite.subset (Set.Finite.union h h') fun n hn => ?_
  by_cases e : z n = w n
  · exact Or.inr fun e' => hn (e.trans e')
  · exact Or.inl e

theorem yields_congr {Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop} {z z' : ℕ → Λ} (h : Tail z z')
    (k : Key Λ) (w : ℕ → Λ) : Yields Dec z k w ↔ Yields Dec z' k w :=
  ⟨fun ⟨u, a, b⟩ => ⟨u, tail_trans (tail_symm h) a, b⟩, fun ⟨u, a, b⟩ => ⟨u, tail_trans h a, b⟩⟩

theorem yields_unique {Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop} (hD : IsName Dec) {z : ℕ → Λ}
    {k : Key Λ} {w w' : ℕ → Λ} (h : Yields Dec z k w) (h' : Yields Dec z k w') : w = w' := by
  obtain ⟨u, tu, mu, du⟩ := h
  obtain ⟨v, tv, mv, dv⟩ := h'
  have huv : Tail u v := tail_trans (tail_symm tu) tv
  have hag : ∀ n ∈ k.1.pos, u n = v n := by
    intro n hn
    have h1 : (n, u n) ∈ k.1.pos.val.map fun n => (n, u n) :=
      Multiset.mem_map_of_mem (fun n => (n, u n)) hn
    unfold Matches at mu mv
    rw [← mu, mv, Multiset.mem_map] at h1
    obtain ⟨m, _, hm⟩ := h1
    simp only [Prod.mk.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    exact hm.symm
  let D : Finset ℕ := Set.Finite.toFinset huv
  have hDm : ∀ n, n ∈ D ↔ u n ≠ v n := fun n => Set.Finite.mem_toFinset huv
  let q : Cond := ⟨k.1.pos, k.1.neg ∪ D, by
    rw [Finset.disjoint_union_right]
    refine ⟨k.1.disj, Finset.disjoint_left.2 fun n hn hd => (hDm n).1 hd (hag n hn)⟩⟩
  have hq : Stronger q k.1 := ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
  have ha : Agree q u v := by
    intro n hn
    by_contra hne
    exact hn (Finset.mem_union_right _ ((hDm n).2 hne))
  exact hD.unique q v w w' (hD.congr q u v w ha (hD.mono _ _ _ _ hq du)) (hD.mono _ _ _ _ hq dv)

theorem part1 (Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop) (lt : Key Λ → Key Λ → Prop)
    (hD : IsName Dec) (hw : IsWellOrder (Key Λ) lt) :
    (∀ z, ∃! w, Sel Dec lt z w) ∧ (∀ z w, Sel Dec lt z w → Tail z w) ∧
      ∀ z z' w, Tail z z' → (Sel Dec lt z w ↔ Sel Dec lt z' w) := by
  refine ⟨fun z => ?_, ?_, ?_⟩
  · obtain ⟨q, _, w, hqw⟩ := hD.dense ⟨∅, ∅, by simp⟩ z
    have hne : {k : Key Λ | ∃ w, Yields Dec z k w}.Nonempty :=
      ⟨(q, q.pos.val.map fun n => (n, z n)), w, z, by simp [Tail], rfl, hqw⟩
    have wf : WellFounded lt := hw.wf
    obtain ⟨k, ⟨w, hk⟩, hmin⟩ := wf.has_min _ hne
    refine ⟨w, ⟨k, hk, fun k' w' h => hmin k' ⟨w', h⟩⟩, ?_⟩
    rintro w' ⟨k', hk', hmin'⟩
    have e : k' = k := by
      rcases trichotomous_of lt k' k with h | h | h
      · exact absurd h (hmin k' ⟨w', hk'⟩)
      · exact h
      · exact absurd h (hmin' k w hk)
    subst e
    exact yields_unique hD hk' hk
  · rintro z w ⟨k, ⟨u, tu, _, du⟩, _⟩
    refine tail_trans tu (Set.Finite.subset k.1.neg.finite_toSet fun n hn => ?_)
    by_contra h
    exact hn (hD.uniformizes _ _ _ du n h)
  · intro z z' w h
    simp only [Sel, yields_congr h]

theorem jonsson_eq (S : (ℕ → Λ) → ℕ → Λ) (z : ℕ → Λ) (N : ℕ) (h : z N ≠ S z N)
    (h' : ∀ m, N < m → z m = S z m) : jonsson S z = S z N := by
  have hex : ∃ n, z n ≠ S z n ∧ ∀ m, n < m → z m = S z m := ⟨N, h, h'⟩
  unfold jonsson
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  congr 1
  rcases lt_trichotomy hex.choose N with hl | hl | hl
  · exact absurd (h2 _ hl) h
  · exact hl
  · exact absurd (h' _ hl) h1

theorem part2 [Infinite Λ] (S : (ℕ → Λ) → ℕ → Λ) (hS : ∀ z, Tail z (S z))
    (hS' : ∀ z z', Tail z z' → S z = S z') :
    ∃ A : Set Λ, #A = #Λ ∧ ∀ Y ⊆ A, #Y = #Λ →
      ∀ a ∈ A, ∃ z : ℕ → Λ, (∀ n, z n ∈ Y) ∧ jonsson S z = a := by
  by_contra hcon
  have key : ∀ A : {A : Set Λ // #A = #Λ}, ∃ Y : {A : Set Λ // #A = #Λ}, Y.1 ⊆ A.1 ∧
      ∃ a ∈ A.1, ∀ z : ℕ → Λ, (∀ n, z n ∈ Y.1) → jonsson S z ≠ a := by
    rintro ⟨A, hA⟩
    by_contra h
    refine hcon ⟨A, hA, fun Y hY hc a ha => ?_⟩
    by_contra h2
    exact h ⟨⟨Y, hc⟩, hY, a, ha, fun z hz e => h2 ⟨z, hz, e⟩⟩
  choose Y hY a ha hne using key
  let B : ℕ → {A : Set Λ // #A = #Λ} := fun n => Nat.rec ⟨Set.univ, mk_univ⟩ (fun _ A => Y A) n
  have hB : Antitone fun n => (B n).1 := antitone_nat_of_succ_le fun n => hY (B n)
  let z : ℕ → Λ := fun n => a (B n)
  obtain ⟨N, hN⟩ := (hS z).bddAbove
  have hz : ∀ m, N < m → z m = S z m := fun m hm => by
    by_contra h
    exact absurd (hN h) (not_le.2 hm)
  have hinf : (B (N + 2)).1.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, (B (N + 2)).2]
    exact aleph0_le_mk Λ
  obtain ⟨b, hb, hbne⟩ := hinf.exists_notMem_finset {z (N + 1)}
  have hbne : b ≠ z (N + 1) := by simpa using hbne
  let u : ℕ → Λ := fun m => if m ≤ N + 1 then b else z m
  have hu : ∀ m, N + 1 < m → u m = z m := fun m hm => if_neg (not_le.2 hm)
  have hu' : u (N + 1) = b := if_pos le_rfl
  have ht : Tail u z := by
    refine Set.Finite.subset (Set.finite_Iic (N + 1)) fun m hm => ?_
    by_contra h
    exact hm (hu m (not_le.1 h))
  have hSu : S u = S z := hS' _ _ ht
  refine hne (B (N + 1)) u (fun m => ?_) ?_
  · change u m ∈ (B (N + 2)).1
    by_cases hm : m ≤ N + 1
    · have : u m = b := if_pos hm
      rw [this]; exact hb
    · rw [hu m (not_le.1 hm)]
      exact hB (show N + 2 ≤ m by omega) (ha (B m))
  · have e := hz (N + 1) (Nat.lt_succ_self N)
    rw [jonsson_eq S u (N + 1) (by rw [hu', hSu, ← e]; exact hbne)
      (fun m hm => by rw [hu m hm, hSu]; exact hz m (by omega)), hSu, ← e]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_76461.main := by
  intro Λ _
  refine ⟨OMA_Helpers.part1, OMA_Helpers.part2, ?_⟩
  intro F F' j hj hF h a
  obtain ⟨z, hz, e⟩ := h (Set.range j) (Cardinal.mk_range_eq j hj) a
  choose y hy using hz
  have : j ∘ y = z := funext hy
  exact ⟨F y, by rw [← hF, this, e]⟩
