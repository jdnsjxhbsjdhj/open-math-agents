import OMAStatements.S_mo_356597
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_356597
universe u
variable {X : Type u} {c l : Cardinal.{u}} {B I : Set (Set X)}

lemma two_lt (hc : c.IsRegular) (hcl : c < l) (A C : Set X) : #({A, C} : Set (Set X)) < l :=
  lt_of_lt_of_le (Cardinal.lt_aleph0_iff_set_finite.2 (Set.toFinite _)) (hc.aleph0_le.trans hcl.le)

lemma inter_mem (hc : c.IsRegular) (hcl : c < l) (hB : IsField l B) {A C : Set X}
    (hA : A ∈ B) (hC : C ∈ B) : A ∩ C ∈ B := by
  have h := hB.compl _ (hB.union {Aᶜ, Cᶜ} (by
    rintro S (rfl | rfl)
    · exact hB.compl _ hA
    · exact hB.compl _ hC) (two_lt hc hcl _ _))
  rwa [Set.sUnion_pair, Set.compl_union, compl_compl, compl_compl] at h

lemma maxAnti (hcc : ChainCond c B I) {D : Set (Set X)} (hD : D ⊆ B \ I) :
    ∃ W ⊆ D, #W < c ∧ ∀ C ∈ D, (∀ A ∈ W, A ∩ C ∈ I) → C ∈ W := by
  obtain ⟨W, hW⟩ := zorn_subset
    {W : Set (Set X) | W ⊆ D ∧ ∀ A ∈ W, ∀ C ∈ W, A ≠ C → A ∩ C ∈ I} (by
      intro K hK hch
      refine ⟨⋃₀ K, ⟨Set.sUnion_subset fun S hS => (hK hS).1, ?_⟩,
        fun S hS => Set.subset_sUnion_of_mem hS⟩
      rintro A ⟨S, hS, hA⟩ C ⟨T, hT, hC⟩ hne
      rcases hch.total hS hT with h | h
      · exact (hK hT).2 A (h hA) C hC hne
      · exact (hK hS).2 A hA C (h hC) hne)
  refine ⟨W, hW.prop.1, hcc W (hW.prop.1.trans hD) hW.prop.2, fun C hC h => ?_⟩
  refine hW.le_of_ge (y := insert C W) ⟨Set.insert_subset hC hW.prop.1, ?_⟩
    (Set.subset_insert _ _) (Set.mem_insert _ _)
  rintro A (rfl | hA) E (rfl | hE) hne
  · exact absurd rfl hne
  · rw [Set.inter_comm]; exact h E hE
  · exact h A hA
  · exact hW.prop.2 A hA E hE hne

lemma part1 (hc : c.IsRegular) (hcl : c < l) (hB : IsField l B) (hI : IsIdeal l B I)
    (hcc : ChainCond c B I) (x : X) : IsGeneric B I x ↔ ∀ A ∈ I, x ∉ A := by
  constructor
  · intro h A hA hx
    exact h.1 A (hI.sub hA) hx hA
  · intro h
    refine ⟨fun A _ hx hA => h A hA hx, fun A _ C _ hx hAC => ?_,
      fun A hA C hC hx hx' => ⟨inter_mem hc hcl hB hA hC, fun hi => h _ hi ⟨hx, hx'⟩⟩, ?_⟩
    · by_contra hn
      exact h _ hAC ⟨hx, hn⟩
    · intro D hD
      obtain ⟨W, hWD, hWc, hmax⟩ := maxAnti hcc hD.1
      have hU : ⋃₀ W ∈ B := hB.union W (fun S hS => (hD.1 (hWD hS)).1) (hWc.trans hcl)
      have hE : (⋃₀ W)ᶜ ∈ I := by
        by_contra hn
        obtain ⟨C, hC, hCI⟩ := hD.2 _ ⟨hB.compl _ hU, hn⟩
        have hCW : C ∈ W := hmax C hC fun A hA =>
          hI.down _ hCI _ (inter_mem hc hcl hB (hD.1 (hWD hA)).1 (hD.1 hC).1)
            fun y hy => ⟨hy.2, fun h' => h' ⟨A, hA, hy.1⟩⟩
        exact (hD.1 hC).2 (hI.down _ hCI _ (hD.1 hC).1
          fun y hy => ⟨hy, fun h' => h' ⟨C, hCW, hy⟩⟩)
      have hx : x ∈ ⋃₀ W := by
        by_contra hn
        exact h _ hE hn
      obtain ⟨A, hA, hxA⟩ := hx
      exact ⟨A, hWD hA, hxA⟩

lemma cover (hc : c.IsRegular) (hcl : c < l) (hB : IsField l B) (hI : IsIdeal l B I)
    (hcc : ChainCond c B I) (W : Set (Set X)) (hW : W ⊆ B) (_hWl : #W < l) :
    ∃ V ⊆ W, #V < c ∧ ∀ x, (∀ A ∈ I, x ∉ A) → x ∈ ⋃₀ W → x ∈ ⋃₀ V := by
  obtain ⟨M, hMD, hMc, hmax⟩ := maxAnti hcc (D := {C | C ∈ B \ I ∧ ∃ A ∈ W, C ⊆ A})
    (fun C hC => hC.1)
  choose! f hf hf' using fun C (hC : C ∈ M) => (hMD hC).2
  have hVW : f '' M ⊆ W := by rintro _ ⟨C, hC, rfl⟩; exact hf C hC
  have hVc : #(f '' M) < c := Cardinal.mk_image_le.trans_lt hMc
  have hE : (⋃₀ (f '' M))ᶜ ∈ B := hB.compl _ (hB.union _ (hVW.trans hW) (hVc.trans hcl))
  have h0 : (∅ : Set X) ∈ I := by
    have := hI.union ∅ (Set.empty_subset _) (by
      rw [Cardinal.mk_emptyCollection]; exact hc.pos.trans hcl)
    rwa [Set.sUnion_empty] at this
  refine ⟨f '' M, hVW, hVc, fun x hx hxW => ?_⟩
  by_contra hn
  obtain ⟨A, hA, hxA⟩ := hxW
  have hAE := inter_mem hc hcl hB (hW hA) hE
  have hpos : A ∩ (⋃₀ (f '' M))ᶜ ∉ I := fun h => hx _ h ⟨hxA, hn⟩
  have hM := hmax _ ⟨⟨hAE, hpos⟩, A, hA, Set.inter_subset_left⟩ (fun C hC => by
    convert h0
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, h2⟩
    exact h2 ⟨_, ⟨C, hC, rfl⟩, hf' C hC h1⟩)
  exact hn ⟨_, ⟨_, hM, rfl⟩, hf' _ hM ⟨hxA, hn⟩⟩

end OMA_Helpers

open Cardinal OMA.S_mo_356597 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_356597.main := by
  intro X c l B hc hcl hB
  refine ⟨fun I hI hcc x => part1 hc hcl hB hI hcc x, fun Y => ⟨?_, ?_⟩⟩
  · rintro ⟨F, hF⟩
    have hI : IsIdeal l B {A | A ∈ B ∧ ∀ y ∈ Y, y ∉ A} := by
      refine ⟨fun A hA => hA.1, fun A hA C hC hCA => ⟨hC, fun y hy h => hA.2 y hy (hCA h)⟩,
        fun W hW hl => ⟨hB.union W (fun A hA => (hW hA).1) hl, ?_⟩⟩
      rintro y hy ⟨A, hA, hyA⟩
      exact (hW hA).2 y hy hyA
    have hcc : ChainCond c B {A | A ∈ B ∧ ∀ y ∈ Y, y ∉ A} := by
      intro W hW hanti
      by_contra hn
      obtain ⟨V, hVW, hV⟩ := Cardinal.le_mk_iff_exists_subset.1 (not_lt.1 hn)
      obtain ⟨h1, h2, h3⟩ := hF V (fun A hA => (hW (hVW hA)).1) (hV ▸ hcl)
      have : ∃ A ∈ V, A ∉ F V := by
        by_contra hh
        push Not at hh
        exact absurd (Cardinal.mk_le_mk_of_subset hh) (by rw [hV]; exact not_le.2 h2)
      obtain ⟨A, hA, hAF⟩ := this
      have hAp := hW (hVW hA)
      apply hAp.2
      refine ⟨hAp.1, fun y hy hyA => ?_⟩
      obtain ⟨C, hC, hyC⟩ := h3 y hy ⟨A, hA, hyA⟩
      exact (hanti A (hVW hA) C (hVW (h1 hC)) (fun h => hAF (h ▸ hC))).2 y hy ⟨hyA, hyC⟩
    exact ⟨_, hI, hcc, fun x hx => (part1 hc hcl hB hI hcc x).2 fun A hA => hA.2 x hx⟩
  · rintro ⟨I, hI, hcc, hY⟩
    choose! F h1 h2 h3 using cover hc hcl hB hI hcc
    exact ⟨F, fun W hW hl => ⟨h1 W hW hl, h2 W hW hl, fun x hx =>
      h3 W hW hl x ((part1 hc hcl hB hI hcc x).1 (hY x hx))⟩⟩
