import OMAStatements.S_mo_404791
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_404791

lemma least {d : ℕ} (δ : ℕ → ℕ → Fin (d + 1)) (T : Set ℕ) (n : ℕ) :
    ∃ c : Fin (d + 1), T.Infinite →
      {s | s ∈ T ∧ δ s n = c}.Infinite ∧ ∀ c' < c, {s | s ∈ T ∧ δ s n = c'}.Finite := by
  by_cases hT : T.Infinite
  · have hne : {c : Fin (d + 1) | {s | s ∈ T ∧ δ s n = c}.Infinite}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hT
      have h2 : ∀ c : Fin (d + 1), {s | s ∈ T ∧ δ s n = c}.Finite := by
        intro c
        by_contra hc
        have : c ∈ {c : Fin (d + 1) | {s | s ∈ T ∧ δ s n = c}.Infinite} := hc
        rw [h] at this
        exact this
      refine (Set.finite_iUnion h2).subset ?_
      intro s hs
      exact Set.mem_iUnion.2 ⟨δ s n, hs, rfl⟩
    obtain ⟨c, hc, hmin⟩ := wellFounded_lt.has_min _ hne
    refine ⟨c, fun _ => ⟨hc, fun c' hc' => ?_⟩⟩
    by_contra h
    exact hmin c' h hc'
  · exact ⟨0, fun h => absurd h hT⟩

lemma exists_path {d : ℕ} (δ : ℕ → ℕ → Fin (d + 1)) : ∃ f, IsTruePath δ f := by
  choose c hc using least δ
  let T : ℕ → Set ℕ := fun n => Nat.rec Set.univ (fun n T => {s | s ∈ T ∧ δ s n = c T n}) n
  have hTs : ∀ n, T (n + 1) = {s | s ∈ T n ∧ δ s n = c (T n) n} := fun n => rfl
  have hinf : ∀ n, (T n).Infinite := by
    intro n
    induction n with
    | zero => exact Set.infinite_univ
    | succ n ih => rw [hTs]; exact (hc _ n ih).1
  have hmem : ∀ n s, s ∈ T n ↔ ∀ i < n, δ s i = c (T i) i := by
    intro n s
    induction n with
    | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => Set.mem_univ s⟩
    | succ n ih =>
      rw [hTs, Set.mem_setOf_eq, ih, Nat.forall_lt_succ_right]
  refine ⟨fun n => c (T n) n, ?_, ?_⟩
  · intro n S
    obtain ⟨s, hs, hS⟩ := (hinf n).exists_gt S
    exact ⟨s, hS.le, (hmem n s).1 hs⟩
  · have hb : ∀ j, ∃ b, ∀ s ≥ b, s ∈ T j → c (T j) j ≤ δ s j := by
      intro j
      have hf : (⋃ c' ∈ Set.Iio (c (T j) j), {s | s ∈ T j ∧ δ s j = c'}).Finite :=
        (Set.toFinite _).biUnion (fun c' h => (hc _ j (hinf j)).2 c' h)
      obtain ⟨b, hb⟩ := hf.bddAbove
      refine ⟨b + 1, fun s hs hsT => ?_⟩
      by_contra h
      have : s ≤ b := hb (Set.mem_biUnion (Set.mem_Iio.2 (not_le.1 h)) ⟨hsT, rfl⟩)
      omega
    choose b hb using hb
    intro n
    refine ⟨(Finset.range n).sup b, fun s hs j hj h => ?_⟩
    exact hb j s (le_trans (Finset.le_sup (Finset.mem_range.2 hj)) hs) ((hmem j s).2 h)

lemma path_le {d : ℕ} (δ : ℕ → ℕ → Fin (d + 1)) {f g} (hf : IsTruePath δ f)
    (hg : IsTruePath δ g) (j : ℕ) (h : ∀ i < j, f i = g i) : g j ≤ f j := by
  obtain ⟨s0, h0⟩ := hg.2 (j + 1)
  obtain ⟨s, hs, h1⟩ := hf.1 (j + 1) s0
  rw [← h1 j (by omega)]
  exact h0 s hs j (by omega) (fun i hi => (h1 i (by omega)).trans (h i hi))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_404791.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d δ
    obtain ⟨f, hf⟩ := exists_path δ
    refine ⟨f, hf, fun g hg => ?_⟩
    funext j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      exact le_antisymm (path_le δ hf hg j (fun i hi => (ih i hi).symm)) (path_le δ hg hf j ih)
  · intro A acted r hA hfin hresp hstab
    have key : ∀ n, (∀ e < n, Set.Finite {s | acted s = some e}) →
        ∃ S, ∀ s ≥ S, ∀ e < n, acted s ≠ some e := by
      intro n h
      have hf : (⋃ e ∈ Set.Iio n, {s | acted s = some e}).Finite :=
        (Set.finite_Iio n).biUnion h
      obtain ⟨b, hb⟩ := hf.bddAbove
      refine ⟨b + 1, fun s hs e he h => ?_⟩
      have : s ≤ b := hb (Set.mem_biUnion (Set.mem_Iio.2 he) h)
      omega
    have hall : ∀ e, Set.Finite {s | acted s = some e} := by
      intro e
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        obtain ⟨S, hS⟩ := key e ih
        exact hfin e S hS
    refine ⟨hall, fun i => ?_⟩
    obtain ⟨S, hS⟩ := key (i + 1) (fun e _ => hall e)
    have hS' : ∀ s ≥ S, ∀ e ≤ i, acted s ≠ some e := fun s hs e he => hS s hs e (by omega)
    have hr : ∀ s ≥ S, r i s = r i S := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ s hs ih => rw [hstab i s (hS' s hs), ih]
    refine ⟨S, hS', hr, ?_⟩
    intro s hs x hx
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rw [← ih]
      refine ⟨fun h => ?_, fun h => hA s h⟩
      by_contra hn
      obtain ⟨e, he, h2⟩ := hresp s x h hn
      have hie : i < e := by
        by_contra hc
        exact hS' s hs e (by omega) he
      have := h2 i hie
      rw [hr s hs] at this
      omega
  · intro W hW
    have hx : ∀ e, ∃ x, 2 * e ≤ x ∧
        (Set.Infinite (⋃ s, (W e s : Set ℕ)) → ∃ s, x ∈ W e s) := by
      intro e
      by_cases h : Set.Infinite (⋃ s, (W e s : Set ℕ))
      · obtain ⟨x, hx, h2⟩ := h.exists_gt (2 * e)
        obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
        exact ⟨x, h2.le, fun _ => ⟨s, hs⟩⟩
      · exact ⟨2 * e, le_rfl, fun h' => absurd h' h⟩
    choose x hx hxW using hx
    refine ⟨fun s => (Finset.range s).image x, ?_, ?_, ?_, ?_⟩
    · intro s
      exact Finset.image_subset_image (Finset.range_mono (Nat.le_succ s))
    · intro e he
      obtain ⟨t, ht⟩ := hxW e he
      refine ⟨max t (e + 1), x e, ?_, ?_⟩
      · exact (monotone_nat_of_le_succ (f := W e) (hW e)) (le_max_left _ _) ht
      · exact Finset.mem_image_of_mem x (Finset.mem_range.2 (by omega))
    · intro n s
      have : (Finset.range s).image x ∩ Finset.range (2 * n) ⊆ (Finset.range n).image x := by
        intro y hy
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range] at hy ⊢
        obtain ⟨⟨e, _, rfl⟩, h⟩ := hy
        have := hx e
        exact ⟨e, by omega, rfl⟩
      exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
    · intro hC
      set k := hC.toFinset.card with hk
      have : Finset.range (2 * (k + 1)) ⊆ (Finset.range (k + 1)).image x ∪ hC.toFinset := by
        intro y hy
        rw [Finset.mem_union]
        by_cases h : y ∈ (⋃ s, (((Finset.range s).image x : Finset ℕ) : Set ℕ))
        · left
          obtain ⟨s, hs⟩ := Set.mem_iUnion.1 h
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
          have h1 := hx e
          have h2 := Finset.mem_range.1 hy
          exact Finset.mem_image_of_mem x (Finset.mem_range.2 (by omega))
        · right
          exact hC.mem_toFinset.2 h
      have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have h2 : ((Finset.range (k + 1)).image x).card ≤ k + 1 :=
        Finset.card_image_le.trans (by simp)
      rw [Finset.card_range] at h1
      omega
