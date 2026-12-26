import OMAStatements.S_mo_76280
import Mathlib

namespace OMA_Helpers
open Filter Classical

noncomputable def tr (Y : Set ℕ) (n : ℕ) : Finset ℕ := (Finset.range n).filter (· ∈ Y)

lemma mem_tr {Y : Set ℕ} {n k : ℕ} : k ∈ tr Y n ↔ k < n ∧ k ∈ Y := by simp [tr]

def D (F : Ultrafilter ℕ) (U : Set (Set ℕ)) (t : Finset ℕ) : Prop :=
  ∃ g : Finset ℕ → Set ℕ, (∀ u, g u ∈ F) ∧ ∀ Y : Set ℕ, Y.Infinite → (t : Set ℕ) ⊆ Y →
    (∀ n ∈ Y, n ∉ t → (∀ a ∈ t, a < n) ∧ n ∈ g (tr Y n)) → Y ∈ U

lemma step (F : Ultrafilter ℕ) (U : Set (Set ℕ)) (t : Finset ℕ)
    (h : {n | D F U (insert n t)} ∈ F) : D F U t := by
  have h1 : ∀ n, ∃ g : Finset ℕ → Set ℕ, (∀ u, g u ∈ F) ∧ (D F U (insert n t) →
      ∀ Y : Set ℕ, Y.Infinite → ((insert n t : Finset ℕ) : Set ℕ) ⊆ Y →
      (∀ m ∈ Y, m ∉ insert n t → (∀ a ∈ insert n t, a < m) ∧ m ∈ g (tr Y m)) → Y ∈ U) := by
    intro n
    by_cases hd : D F U (insert n t)
    · obtain ⟨g, h1, h2⟩ := hd
      exact ⟨g, h1, fun _ => h2⟩
    · exact ⟨fun _ => Set.univ, fun _ => univ_mem, fun h => absurd h hd⟩
  choose G hG1 hG2 using h1
  refine ⟨fun u => {n | D F U (insert n t)} ∩ ⋂ k ∈ u, G k u, fun u => ?_, ?_⟩
  · exact inter_mem h ((biInter_finset_mem u).2 fun k _ => hG1 k u)
  · intro Y hY htY hc
    have hne : ∃ k, k ∈ Y ∧ k ∉ t := by
      obtain ⟨k, h1, h2⟩ := hY.exists_notMem_finset t
      exact ⟨k, h1, h2⟩
    obtain ⟨hk1, hk2⟩ := Nat.find_spec hne
    have hmin : ∀ m, m ∈ Y → m ∉ t → Nat.find hne ≤ m := fun m a b => Nat.find_min' hne ⟨a, b⟩
    generalize Nat.find hne = k at *
    refine hG2 k (hc k hk1 hk2).2.1 Y hY ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
      · exact hk1
      · exact htY hx
    · intro m hm hmt
      rw [Finset.mem_insert, not_or] at hmt
      have hkm : k < m := lt_of_le_of_ne (hmin m hm hmt.2) (Ne.symm hmt.1)
      obtain ⟨h3, h4⟩ := hc m hm hmt.2
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hkm
        · exact h3 a ha
      · exact Set.mem_iInter₂.1 h4.2 k (mem_tr.2 ⟨hkm, hk1⟩)

lemma diag (F : Ultrafilter ℕ) (hF : ∀ N, {n | N ≤ n} ∈ F) (s : Finset ℕ) (A : Set ℕ)
    (hA : A ∈ F) (hs : ∀ a ∈ s, ∀ b ∈ A, a < b) (g : Finset ℕ → Set ℕ) (hg : ∀ u, g u ∈ F) :
    ∃ B : Set ℕ, B.Infinite ∧ B ⊆ A ∧ ∀ Y : Set ℕ, (s : Set ℕ) ⊆ Y → Y ⊆ (s : Set ℕ) ∪ B →
      ∀ n ∈ Y, n ∉ s → (∀ a ∈ s, a < n) ∧ n ∈ g (tr Y n) := by
  obtain ⟨f, hP, hr⟩ := exists_seq_of_forall_finset_exists (fun y => y ∈ A ∧ y ∈ g s)
    (fun x y => x < y ∧ ∀ u ∈ (Finset.range (x+1)).powerset, y ∈ g u) (by
      intro S _
      have h1 : (A ∩ g s) ∩ ⋂ x ∈ S, ({n | x + 1 ≤ n} ∩
          ⋂ u ∈ (Finset.range (x+1)).powerset, g u) ∈ F :=
        inter_mem (inter_mem hA (hg s)) ((biInter_finset_mem S).2 fun x _ =>
          inter_mem (hF _) ((biInter_finset_mem _).2 fun u _ => hg u))
      obtain ⟨y, hy1, hy2⟩ := F.nonempty_of_mem h1
      refine ⟨y, hy1, fun x hx => ?_⟩
      have h2 := Set.mem_iInter₂.1 hy2 x hx
      exact ⟨h2.1, fun u hu => Set.mem_iInter₂.1 h2.2 u hu⟩)
  have hm : StrictMono f := fun a b h => (hr a b h).1
  refine ⟨Set.range f, Set.infinite_range_of_injective hm.injective, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hP i).1
  · intro Y hsY hYB n hn hns
    obtain ⟨j, rfl⟩ := (hYB hn).resolve_left hns
    have hsn : ∀ a ∈ s, a < f j := fun a ha => hs a ha _ (hP j).1
    refine ⟨hsn, ?_⟩
    have hst : s ⊆ tr Y (f j) := fun a ha => mem_tr.2 ⟨hsn a ha, hsY ha⟩
    by_cases he : (tr Y (f j) \ s).Nonempty
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ id he
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨hx3, hx4⟩ := mem_tr.1 hx1
      obtain ⟨i, rfl⟩ := (hYB hx4).resolve_left hx2
      refine (hr i j (hm.lt_iff_lt.1 hx3)).2 _ (Finset.mem_powerset.2 fun y hy => ?_)
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_cases hys : y ∈ s
      · exact (hs y hys _ (hP i).1).le
      · exact hmax y (Finset.mem_sdiff.2 ⟨hy, hys⟩)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
      rw [Finset.Subset.antisymm he hst]
      exact (hP j).2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_76280.main := by
  classical
  intro U hU s A hA hs
  have hne : (Filter.cofinite ⊓ Filter.principal A).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.2 hA
  let F : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal A)
  have hle : (F : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal A := Ultrafilter.of_le _
  have hAF : A ∈ F := hle (Filter.mem_inf_of_right (Filter.mem_principal_self A))
  have hF : ∀ N, {n | N ≤ n} ∈ F := fun N => hle (Filter.mem_inf_of_left (by
    rw [Nat.cofinite_eq_atTop]; exact Filter.mem_atTop N))
  by_cases hD : D F U s
  · obtain ⟨g, hg, h⟩ := hD
    obtain ⟨B, hB, hBA, hd⟩ := diag F hF s A hAF hs g hg
    exact ⟨B, hB, hBA, Or.inl fun Y hY => h Y hY.1 hY.2.1 (hd Y hY.2.1 hY.2.2)⟩
  · obtain ⟨B, hB, hBA, hd⟩ := diag F hF s A hAF hs
      (fun u => {n | ¬ D F U u → ¬ D F U (insert n u)}) (by
        intro u
        by_cases hu : D F U u
        · exact Filter.mem_of_superset Filter.univ_mem fun n _ h => absurd hu h
        · have h1 : {n | D F U (insert n u)} ∉ F := fun h => hu (step F U u h)
          have h2 := Ultrafilter.compl_mem_iff_notMem.2 h1
          exact Filter.mem_of_superset h2 fun n hn _ => hn)
    refine ⟨B, hB, hBA, Or.inr fun Y hY hYU => ?_⟩
    obtain ⟨hY1, hsY, hYB⟩ := hY
    have key : ∀ n, ¬ D F U (s ∪ tr Y n) := by
      intro n
      induction n with
      | zero => simpa [tr] using hD
      | succ n ih =>
        by_cases hn : n ∈ Y ∧ n ∉ s
        · obtain ⟨h1, h2⟩ := hd Y hsY hYB n hn.1 hn.2
          have e1 : s ∪ tr Y n = tr Y n :=
            Finset.union_eq_right.2 fun a ha => mem_tr.2 ⟨h1 a ha, hsY ha⟩
          have e2 : s ∪ tr Y (n+1) = insert n (tr Y n) := by
            rw [← e1]
            ext a
            simp only [Finset.mem_union, Finset.mem_insert, mem_tr, Nat.lt_succ_iff_lt_or_eq]
            constructor
            · rintro (h | ⟨h | h, h'⟩) <;> tauto
            · rintro (rfl | h | h)
              · exact Or.inr ⟨Or.inr rfl, hn.1⟩
              · exact Or.inl h
              · exact Or.inr ⟨Or.inl h.1, h.2⟩
          rw [e2]
          rw [e1] at ih
          exact h2 ih
        · have e : s ∪ tr Y (n+1) = s ∪ tr Y n := by
            ext a
            simp only [Finset.mem_union, mem_tr, Nat.lt_succ_iff_lt_or_eq]
            constructor
            · rintro (h | ⟨h | rfl, h'⟩)
              · exact Or.inl h
              · exact Or.inr ⟨h, h'⟩
              · exact Or.inl (by tauto)
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨Or.inl h.1, h.2⟩
          rw [e]
          exact ih
    obtain ⟨N, hN⟩ := hU Y hY1 hYU
    refine key N ⟨fun _ => {n | N ≤ n}, fun _ => hF N, fun Z hZ htZ hc => hN Z hZ ?_⟩
    intro n hn
    constructor
    · intro hnZ
      by_cases ht : n ∈ s ∪ tr Y N
      · rcases Finset.mem_union.1 ht with h | h
        · exact hsY h
        · exact (mem_tr.1 h).2
      · exact absurd (hc n hnZ ht).2 (not_le.2 hn)
    · intro hnY
      exact htZ (Finset.mem_coe.2 (Finset.mem_union_right _ (mem_tr.2 ⟨hn, hnY⟩)))
