import OMAReductions.R_mo_361723_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4.R1.H3 (homotopy invariance of the identity attaching model, n >= 2).

This reduction proves the complete combinatorial coordinate-by-coordinate reduction in Lean:
1. General Mapping Cone Collapse Theorem (k-sweep batch collapses): any elementary simplicial
   collapse T -> T' induces a sequence of elementary collapses MC(L, T, F) -> MC(L, T', F).
2. Coordinate-by-coordinate simple-homotopy walk from K(n+2, S0, f0) to K(m, S, f), replacing
   one attaching sphere (S j, f j) at a time using face-poset isomorphisms with MC(KWithout j, ...).
3. Compact-to-T2 inversion of the rectilinear bijection hPsi_j : |S_j| -> B to extract the
   continuous attaching map g_j = |f_j| o hPsi_j^{-1} : B -> |W| and verify its pinched degrees.

The remaining two hypotheses are standard single-sphere topology facts:
- H1: Hurewicz homotopy classification for maps B -> |W| (wedge of n-spheres, n >= 2).
- H2: Simplicial homotopy approximation into W via order-preserving embeddings and elementary collapses.
-/

open CategoryTheory AlgebraicTopology Finset Sum Function

namespace OMA.R_mo_361723_R1_H4_R1_H3_R1

open Classical

/-! ### Part 1: Batch-collapse and General Mapping Cone Collapse Theorem -/

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma batch_collapse {Z : Type} [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → IsSimpComplex C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (P C ↔ P (C \ (S ∪ S.image (insert x)))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : σ.card = τ.card + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          have ha' := hτρ.1 ha
          rcases Finset.mem_insert.mp ha' with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτC hτσ hfree
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ
      subst hsσ
      exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h
        dsimp only [σ] at h
        apply ht'.1
        ext a
        constructor
        · intro ha
          have : a ∈ insert x τ := h ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          have : a ∈ insert x t := h.symm ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · left; exact Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩
      · right
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩
        intro huτ
        subst huτ
        exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

private noncomputable def cylFace {VL : Type} [DecidableEq VL] {N : ℕ} (F : Fin N → VL)
    (ρ : Finset (Fin N)) (k : Fin N) : Finset (VL ⊕ Option (Fin N)) :=
  (ρ.filter (· ≤ k)).image (fun u => inr (some u)) ∪ (ρ.filter (k ≤ ·)).image (inl ∘ F)

private noncomputable def MC {VL : Type} [Fintype VL] [DecidableEq VL]
    (L : Finset (Finset VL)) {N : ℕ} (T : Finset (Finset (Fin N))) (F : Fin N → VL) :
    Finset (Finset (VL ⊕ Option (Fin N))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ L.image (image inl) ∨ ∃ ρ ∈ T,
      s ⊆ insert (inr none) (ρ.image fun u => inr (some u)) ∨
      ∃ k : Fin N, s ⊆ cylFace F ρ k)

private lemma mem_MC {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    {N : ℕ} {T : Finset (Finset (Fin N))} {F : Fin N → VL}
    {s : Finset (VL ⊕ Option (Fin N))} :
    s ∈ MC L T F ↔ s.Nonempty ∧
      (s ∈ L.image (image inl) ∨ ∃ ρ ∈ T,
        s ⊆ insert (inr none) (ρ.image fun u => inr (some u)) ∨
        ∃ k : Fin N, s ⊆ cylFace F ρ k) := by
  simp [MC]

private lemma image_inl_of_subset_image {VL W : Type} [DecidableEq VL] [DecidableEq W] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {w : Finset VL} (hw : w ∈ L)
    {s : Finset (VL ⊕ W)} (hs : s.Nonempty) (hsub : s ⊆ w.image inl) :
    s ∈ L.image (image inl) := by
  let w' := w.filter fun v => inl v ∈ s
  have hw'img : w'.image inl = s := by
    ext x
    simp only [Finset.mem_image, w', Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hsub hx)
      exact ⟨v, ⟨hv, hx⟩, rfl⟩
  refine Finset.mem_image.mpr ⟨w', (hL w hw).2 w' (Finset.filter_subset _ _) ?_, hw'img⟩
  obtain ⟨x, hx⟩ := hs
  rw [← hw'img] at hx
  obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
  exact ⟨v, hv⟩

private lemma isSimpComplex_MC {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {N : ℕ} (T : Finset (Finset (Fin N))) (F : Fin N → VL) :
    IsSimpComplex (MC L T F) := by
  intro s hs
  rw [mem_MC] at hs
  refine ⟨hs.1, fun t hts ht => ?_⟩
  rw [mem_MC]
  refine ⟨ht, ?_⟩
  rcases hs.2 with hLin | ⟨ρ, hρT, hcone | ⟨k, hcyl⟩⟩
  · left
    obtain ⟨w, hwL, rfl⟩ := Finset.mem_image.mp hLin
    exact image_inl_of_subset_image hL hwL ht hts
  · exact Or.inr ⟨ρ, hρT, Or.inl (hts.trans hcone)⟩
  · exact Or.inr ⟨ρ, hρT, Or.inr ⟨k, hts.trans hcyl⟩⟩

private lemma cylFace_mono {VL : Type} [DecidableEq VL] {N : ℕ} (F : Fin N → VL)
    {τ σ : Finset (Fin N)} (hτσ : τ ⊆ σ) (k : Fin N) :
    cylFace F τ k ⊆ cylFace F σ k := by
  intro x hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hτσ hu'.1, hu'.2⟩, rfl⟩)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hτσ hu'.1, hu'.2⟩, rfl⟩)

private lemma mc_collapse_step {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {N : ℕ} {T : Finset (Finset (Fin N))} {F : Fin N → VL}
    (hT : IsSimpComplex T) (hF : ∀ ρ ∈ T, ρ.image F ∈ L)
    {σ τ : Finset (Fin N)} (hσ : σ ∈ T) (hτ : τ ∈ T) (hτσ : τ ⊂ σ)
    (hcard : σ.card = τ.card + 1) (hfree : ∀ ρ ∈ T, τ ⊂ ρ → ρ = σ)
    (P : Finset (Finset (VL ⊕ Option (Fin N))) → Prop)
    (hcol : ∀ {C : Finset (Finset (VL ⊕ Option (Fin N)))} (a b), IsSimpComplex C →
      a ∈ C → b ∈ C → b ⊂ a → a.card = b.card + 1 → (∀ ρ ∈ C, b ⊂ ρ → ρ = a) →
      (P C ↔ P ((C.erase a).erase b))) :
    P (MC L T F) ↔ P (MC L ((T.erase σ).erase τ) F) := by
  let T' := (T.erase σ).erase τ
  let g : Fin N → VL ⊕ Option (Fin N) := fun u => inr (some u)
  have hg_inj : Function.Injective g := fun _ _ h => Option.some.inj (inr.inj h)
  have hT'_ne : T'.Nonempty := by
    obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_of_ssubset hτσ
    have hτne := (hT τ hτ).1
    have hσge2 : 2 ≤ σ.card := by
      have : 1 ≤ τ.card := Finset.Nonempty.card_pos hτne
      omega
    refine ⟨{v}, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
      (hT σ hσ).2 {v} (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v)⟩⟩⟩
    · intro h; exact hvτ (h ▸ Finset.mem_singleton_self v)
    · intro h; rw [← h, Finset.card_singleton] at hσge2; omega
  let stage (lim : ℕ) : Finset (Finset (VL ⊕ Option (Fin N))) :=
    univ.filter fun s => s.Nonempty ∧
      (s ∈ MC L T' F ∨ ∃ k : Fin N, k.1 < lim ∧ s ⊆ cylFace F σ k)
  have hstage_mem : ∀ lim s, s ∈ stage lim ↔ s.Nonempty ∧
      (s ∈ MC L T' F ∨ ∃ k : Fin N, k.1 < lim ∧ s ⊆ cylFace F σ k) := fun lim s => by
    simp [stage]
  have hstage_simp : ∀ lim, IsSimpComplex (stage lim) := by
    intro lim s hs
    rw [hstage_mem] at hs
    refine ⟨hs.1, fun t hts ht => ?_⟩
    rw [hstage_mem]
    refine ⟨ht, ?_⟩
    rcases hs.2 with h1 | ⟨k, hk, hsub⟩
    · exact Or.inl ((isSimpComplex_MC hL T' F s h1).2 t hts ht)
    · exact Or.inr ⟨k, hk, hts.trans hsub⟩
  have hstage0 : stage 0 = MC L T' F := by
    ext s
    rw [hstage_mem]
    constructor
    · rintro ⟨_, h1 | ⟨k, hk, _⟩⟩
      · exact h1
      · omega
    · intro hs
      exact ⟨(isSimpComplex_MC hL T' F s hs).1, Or.inl hs⟩
  let cσ : Finset (VL ⊕ Option (Fin N)) := insert (inr none) (σ.image g)
  let cτ : Finset (VL ⊕ Option (Fin N)) := insert (inr none) (τ.image g)
  have hnone_not : ∀ (ρ : Finset (Fin N)), (inr none : VL ⊕ Option (Fin N)) ∉ ρ.image g := by
    intro ρ h
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h
    simp [g] at h
  have hcσ_mem : cσ ∈ MC L T F := by
    rw [mem_MC]; exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ, hσ, Or.inl (subset_refl _)⟩⟩
  have hcτ_mem : cτ ∈ MC L T F := by
    rw [mem_MC]; exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨τ, hτ, Or.inl (subset_refl _)⟩⟩
  have hcτ_lt : cτ ⊂ cσ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.insert_subset_insert _ (Finset.image_subset_image hτσ.1), ?_⟩
    intro heq
    obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_of_ssubset hτσ
    have hv_in : g v ∈ cτ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hvσ)
    rcases Finset.mem_insert.mp hv_in with h | h
    · simp [g] at h
    · obtain ⟨u, huτ, huv⟩ := Finset.mem_image.mp h
      exact hvτ (hg_inj huv ▸ huτ)
  have hc_card : cσ.card = cτ.card + 1 := by
    dsimp only [cσ, cτ]
    rw [Finset.card_insert_of_notMem (hnone_not σ), Finset.card_insert_of_notMem (hnone_not τ),
      Finset.card_image_of_injective _ hg_inj, Finset.card_image_of_injective _ hg_inj, hcard]
  have hc_free : ∀ ρ ∈ MC L T F, cτ ⊂ ρ → ρ = cσ := by
    intro ρ hρ hlt
    rw [mem_MC] at hρ
    have hnone_ρ : inr none ∈ ρ := hlt.1 (Finset.mem_insert_self _ _)
    rcases hρ.2 with hLin | ⟨ρT, hρT, hcone | ⟨k, hcyl⟩⟩
    · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
      rw [← hw] at hnone_ρ
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hnone_ρ; simp at h
    · have hτsub : τ ⊆ ρT := by
        intro u hu
        have huρ : g u ∈ ρ := hlt.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu))
        rcases Finset.mem_insert.mp (hcone huρ) with h | h
        · simp [g] at h
        · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
          exact hg_inj heq ▸ hu'ρ
      have hτne : τ ≠ ρT := by
        intro heq; subst heq; exact hlt.ne (Finset.Subset.antisymm hlt.1 hcone)
      have hρeq : ρT = σ := hfree ρT hρT (Finset.ssubset_iff_subset_ne.mpr ⟨hτsub, hτne⟩)
      subst hρeq
      refine Finset.Subset.antisymm hcone ?_
      have hcard_lt : cτ.card < ρ.card := Finset.card_lt_card hlt
      have hcard_le : ρ.card ≤ cσ.card := Finset.card_le_card hcone
      have hcard_eq : ρ.card = cσ.card := by omega
      exact (Finset.eq_of_subset_of_card_le hcone (le_of_eq hcard_eq.symm)).symm.subset
    · rcases Finset.mem_union.mp (hcyl hnone_ρ) with h1 | h2
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp [g] at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
  have hcone_step : P (MC L T F) ↔ P (((MC L T F).erase cσ).erase cτ) :=
    hcol cσ cτ (isSimpComplex_MC hL T F) hcσ_mem hcτ_mem hcτ_lt hc_card hc_free
  have hcone_eq : ((MC L T F).erase cσ).erase cτ = stage N := by
    ext s
    rw [Finset.mem_erase, Finset.mem_erase, mem_MC, hstage_mem]
    constructor
    · rintro ⟨hncτ, hncσ, hsne, hrest⟩
      refine ⟨hsne, ?_⟩
      rcases hrest with hLin | ⟨ρ, hρT, hcone | ⟨k, hcyl⟩⟩
      · left; rw [mem_MC]; exact ⟨hsne, Or.inl hLin⟩
      · by_cases hρ' : ρ ∈ T'
        · left; rw [mem_MC]; exact ⟨hsne, Or.inr ⟨ρ, hρ', Or.inl hcone⟩⟩
        · have hρeq : ρ = σ ∨ ρ = τ := by
            by_contra hno; push Not at hno
            exact hρ' (Finset.mem_erase.mpr ⟨hno.2, Finset.mem_erase.mpr ⟨hno.1, hρT⟩⟩)
          have hsubσ : s ⊆ insert (inr none) (σ.image g) := by
            rcases hρeq with rfl | rfl
            · exact hcone
            · exact hcone.trans (Finset.insert_subset_insert _ (Finset.image_subset_image hτσ.1))
          by_cases hnone : inr none ∈ s
          · left
            let s0 : Finset (Fin N) := σ.filter fun u => g u ∈ s
            have hs_eq : s = insert (inr none) (s0.image g) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_image, s0, Finset.mem_filter]
              constructor
              · intro hx
                rcases Finset.mem_insert.mp (hsubσ hx) with rfl | hx2
                · exact Or.inl rfl
                · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
                  exact Or.inr ⟨u, ⟨huσ, hx⟩, rfl⟩
              · rintro (rfl | ⟨u, ⟨_, hu⟩, rfl⟩)
                · exact hnone
                · exact hu
            by_cases hs0ne : s0.Nonempty
            · have hs0T : s0 ∈ T := (hT σ hσ).2 s0 (Finset.filter_subset _ _) hs0ne
              have hs0T' : s0 ∈ T' := by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hs0T⟩⟩
                · intro h; apply hncτ; rw [hs_eq, h]
                · intro h; apply hncσ; rw [hs_eq, h]
              rw [mem_MC]; exact ⟨hsne, Or.inr ⟨s0, hs0T', Or.inl (by rw [hs_eq])⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hs0ne
              rw [hs0ne, Finset.image_empty] at hs_eq
              obtain ⟨ρ0, hρ0⟩ := hT'_ne
              rw [mem_MC]; refine ⟨hsne, Or.inr ⟨ρ0, hρ0, Or.inl ?_⟩⟩
              rw [hs_eq]
              exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, Finset.empty_subset _⟩
          · right
            have hσne : σ.Nonempty := (hT σ hσ).1
            let kmax := σ.max' hσne
            refine ⟨kmax, kmax.2, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp (hsubσ hx) with rfl | hx2
            · exact absurd hx hnone
            · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
              exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨u, Finset.mem_filter.mpr ⟨huσ, Finset.le_max' σ u huσ⟩, rfl⟩)
      · by_cases hρ' : ρ ∈ T'
        · left; rw [mem_MC]; exact ⟨hsne, Or.inr ⟨ρ, hρ', Or.inr ⟨k, hcyl⟩⟩⟩
        · have hρeq : ρ = σ ∨ ρ = τ := by
            by_contra hno; push Not at hno
            exact hρ' (Finset.mem_erase.mpr ⟨hno.2, Finset.mem_erase.mpr ⟨hno.1, hρT⟩⟩)
          right
          refine ⟨k, k.2, ?_⟩
          rcases hρeq with rfl | rfl
          · exact hcyl
          · exact hcyl.trans (cylFace_mono F hτσ.1 k)
    · rintro ⟨hsne, h1 | ⟨k, _, hcyl⟩⟩
      · have hnotcσ : s ≠ cσ := by
          intro heq; subst heq; rw [mem_MC] at h1
          rcases h1.2 with hLin | ⟨ρ, hρT', hcone | ⟨k, hcyl⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
            have : (inr none : VL ⊕ Option (Fin N)) ∈ w.image inl := by rw [hw]; exact Finset.mem_insert_self _ _
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp this; simp at h
          · have hσsub : σ ⊆ ρ := by
              intro u hu
              have hu_in : g u ∈ cσ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu)
              rcases Finset.mem_insert.mp (hcone hu_in) with h | h
              · simp [g] at h
              · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
                exact hg_inj heq ▸ hu'ρ
            have hρT : ρ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρT')
            have hρeq : ρ = σ := hfree ρ hρT (lt_of_lt_of_le hτσ hσsub)
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρT').2).1 hρeq
          · have hnone_in : inr none ∈ cylFace F ρ k := hcyl (Finset.mem_insert_self _ _)
            rcases Finset.mem_union.mp hnone_in with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp [g] at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        have hnotcτ : s ≠ cτ := by
          intro heq; subst heq; rw [mem_MC] at h1
          rcases h1.2 with hLin | ⟨ρ, hρT', hcone | ⟨k, hcyl⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
            have : (inr none : VL ⊕ Option (Fin N)) ∈ w.image inl := by rw [hw]; exact Finset.mem_insert_self _ _
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp this; simp at h
          · have hτsub : τ ⊆ ρ := by
              intro u hu
              have hu_in : g u ∈ cτ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu)
              rcases Finset.mem_insert.mp (hcone hu_in) with h | h
              · simp [g] at h
              · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
                exact hg_inj heq ▸ hu'ρ
            have hρT : ρ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρT')
            rcases eq_or_ssubset_of_subset hτsub with rfl | hss
            · exact (Finset.mem_erase.mp hρT').1 rfl
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρT').2).1 (hfree ρ hρT hss)
          · have hnone_in : inr none ∈ cylFace F ρ k := hcyl (Finset.mem_insert_self _ _)
            rcases Finset.mem_union.mp hnone_in with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp [g] at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        refine ⟨hnotcτ, hnotcσ, hsne, ?_⟩
        rw [mem_MC] at h1
        rcases h1.2 with hLin | ⟨ρ, hρT', hrest⟩
        · exact Or.inl hLin
        · exact Or.inr ⟨ρ, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hρT'), hrest⟩
      · have hnone_not_s : inr none ∉ s := by
          intro hnone
          rcases Finset.mem_union.mp (hcyl hnone) with h | h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp [g] at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        refine ⟨fun h => hnone_not_s (h ▸ Finset.mem_insert_self _ _),
          fun h => hnone_not_s (h ▸ Finset.mem_insert_self _ _), hsne,
          Or.inr ⟨σ, hσ, Or.inr ⟨k, hcyl⟩⟩⟩
  rw [hcone_eq] at hcone_step
  have hstep_k : ∀ k : Fin N, P (stage (k.1 + 1)) ↔ P (stage k.1) := by
    intro k
    by_cases hkσ : k ∈ σ
    · let C := stage (k.1 + 1)
      let x : VL ⊕ Option (Fin N) := inl (F k)
      let pS : Finset (VL ⊕ Option (Fin N)) → Prop := fun s => s ∉ stage k.1 ∧ x ∉ s
      let S := C.filter pS
      have hmemS : ∀ s, s ∈ S ↔ s ∈ C ∧ s ∉ stage k.1 ∧ x ∉ s := fun s => by
        dsimp only [S, pS]; exact Finset.mem_filter
      have hSC : S ⊆ C := fun s hs => ((hmemS s).mp hs).1
      have hsub_ck : ∀ s ∈ C, s ∉ stage k.1 → s ⊆ cylFace F σ k := by
        intro s hsC hns
        dsimp only [C] at hsC
        rw [hstage_mem] at hsC
        rcases hsC.2 with h1 | ⟨k', hk', hsub⟩
        · exfalso; exact hns ((hstage_mem k.1 s).mpr ⟨hsC.1, Or.inl h1⟩)
        · by_cases hlt : k'.1 < k.1
          · exfalso; exact hns ((hstage_mem k.1 s).mpr ⟨hsC.1, Or.inr ⟨k', hlt, hsub⟩⟩)
          · have hkeq : k' = k := Fin.ext (by omega)
            subst hkeq; exact hsub
      have hgk_mem : ∀ s ∈ C, s ∉ stage k.1 → g k ∈ s := by
        intro s hsC hns
        have hsub := hsub_ck s hsC hns
        by_contra hngk
        let uSet := σ.filter fun u => g u ∈ s
        by_cases hu_ne : uSet.Nonempty
        · let k' := uSet.max' hu_ne
          have hk'u : k' ∈ uSet := Finset.max'_mem uSet hu_ne
          have hgk's : g k' ∈ s := (Finset.mem_filter.mp hk'u).2
          have hk'_le : k' ≤ k := by
            rcases Finset.mem_union.mp (hsub hgk's) with h1 | h2
            · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
              exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp [g] at h
          have hk'_lt : k'.1 < k.1 := lt_of_le_of_ne hk'_le (fun h => hngk ((Fin.ext h) ▸ hgk's))
          apply hns
          rw [hstage_mem]
          refine ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inr ⟨k', hk'_lt, ?_⟩⟩
          intro y hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            have hu' := Finset.mem_filter.mp hu
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨hu'.1, Finset.le_max' uSet u (Finset.mem_filter.mpr ⟨hu'.1, hy⟩)⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            have hu' := Finset.mem_filter.mp hu
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨hu'.1, le_trans hk'_le hu'.2⟩, rfl⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hu_ne
          have hs_in_L : s ∈ L.image (image inl) := by
            refine image_inl_of_subset_image hL (hF σ hσ) (hstage_simp (k.1 + 1) s hsC).1 ?_
            intro y hy
            rcases Finset.mem_union.mp (hsub hy) with h1 | h2
            · exfalso
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              have : u ∈ uSet := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hy⟩
              rw [hu_ne] at this; simp at this
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              exact Finset.mem_image.mpr ⟨F u, Finset.mem_image_of_mem F (Finset.mem_filter.mp hu).1, rfl⟩
          apply hns
          rw [hstage_mem]
          exact ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl ((mem_MC).mpr
            ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl hs_in_L⟩)⟩
      have hpair : ∀ s ∈ S, x ∉ s ∧ insert x s ∈ C ∧ insert x s ∉ S := by
        intro s hs
        have hs' := (hmemS s).mp hs
        refine ⟨hs'.2.2, ?_, fun h => ((hmemS _).mp h).2.2 (Finset.mem_insert_self x s)⟩
        have hsub := hsub_ck s hs'.1 hs'.2.1
        dsimp only [C]
        rw [hstage_mem]
        refine ⟨Finset.insert_nonempty _ _, Or.inr ⟨k, Nat.lt_succ_self _, Finset.insert_subset ?_ hsub⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkσ, le_rfl⟩, rfl⟩)
      have hclosed : ∀ s ∈ S, ∀ ρ ∈ C, s ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
        intro s hs ρ hρ hlt
        have hs' := (hmemS s).mp hs
        have hρns : ρ ∉ stage k.1 := fun h => hs'.2.1 ((hstage_simp k.1 ρ h).2 s hlt.1
          (hstage_simp (k.1 + 1) s hs'.1).1)
        by_cases hxρ : x ∈ ρ
        · right
          refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
          have hs_sub : s ⊆ ρ.erase x := fun y hy =>
            Finset.mem_erase.mpr ⟨fun h => hs'.2.2 (h ▸ hy), hlt.1 hy⟩
          have her_ne : (ρ.erase x).Nonempty := (hstage_simp (k.1 + 1) s hs'.1).1.mono hs_sub
          have herC : ρ.erase x ∈ C := (hstage_simp (k.1 + 1) ρ hρ).2 _ (Finset.erase_subset _ _) her_ne
          have her_ns : ρ.erase x ∉ stage k.1 := fun h =>
            hs'.2.1 ((hstage_simp k.1 _ h).2 s hs_sub (hstage_simp (k.1 + 1) s hs'.1).1)
          exact (hmemS _).mpr ⟨herC, her_ns, Finset.notMem_erase _ _⟩
        · left
          exact (hmemS ρ).mpr ⟨hρ, hρns, hxρ⟩
      have hbatch := batch_collapse P hcol S.card C S x rfl (hstage_simp (k.1 + 1)) hSC hpair hclosed
      have hset : C \ (S ∪ S.image (insert x)) = stage k.1 := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        constructor
        · rintro ⟨hsC, hnotS, hnotT⟩
          by_contra hns
          by_cases hxs : x ∈ s
          · apply hnotT
            refine Finset.mem_image.mpr ⟨s.erase x, ?_, Finset.insert_erase hxs⟩
            have hgk : g k ∈ s := hgk_mem s hsC hns
            have hgk_er : g k ∈ s.erase x := Finset.mem_erase.mpr ⟨by simp [g, x], hgk⟩
            have herC : s.erase x ∈ C := (hstage_simp (k.1 + 1) s hsC).2 _ (Finset.erase_subset _ _) ⟨g k, hgk_er⟩
            have her_ns : s.erase x ∉ stage k.1 := by
              intro hmem
              rw [hstage_mem] at hmem
              rcases hmem.2 with hT'm | ⟨k', hk', hsub'⟩
              · rw [mem_MC] at hT'm
                rcases hT'm.2 with hLin | ⟨ρ, hρT', hcone | ⟨k2, hcyl2⟩⟩
                · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hLin
                  rw [← hw] at hgk_er
                  obtain ⟨_, _, h⟩ := Finset.mem_image.mp hgk_er; simp [g] at h
                · have hkρ : k ∈ ρ := by
                    rcases Finset.mem_insert.mp (hcone hgk_er) with h | h
                    · simp [g] at h
                    · obtain ⟨u, huρ, hu_eq⟩ := Finset.mem_image.mp h
                      exact hg_inj hu_eq ▸ huρ
                  have hs_ck := hsub_ck s hsC hns
                  apply hns
                  rw [hstage_mem]
                  refine ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl ((mem_MC).mpr
                    ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inr ⟨ρ, hρT', Or.inr ⟨k, ?_⟩⟩⟩)⟩
                  intro y hy
                  by_cases hyx : y = x
                  · subst hyx
                    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkρ, le_rfl⟩, rfl⟩)
                  · have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
                    rcases Finset.mem_insert.mp (hcone hy_er) with h | h
                    · exfalso
                      rcases Finset.mem_union.mp (hs_ck hy) with h1 | h2
                      · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; rw [h] at h1; simp [g] at h1
                      · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; rw [h] at h2; simp at h2
                    · obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp h
                      have huk : u ≤ k := by
                        rcases Finset.mem_union.mp (hs_ck hy) with h1 | h2
                        · obtain ⟨u', hu', hu_eq⟩ := Finset.mem_image.mp h1
                          exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu').2
                        · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [g] at h2
                      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huρ, huk⟩, rfl⟩)
                · have hkρ : k ∈ ρ ∧ k ≤ k2 := by
                    rcases Finset.mem_union.mp (hcyl2 hgk_er) with h1 | h2
                    · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
                      exact hg_inj hu_eq ▸ Finset.mem_filter.mp hu
                    · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [g] at h2
                  have hs_ck := hsub_ck s hsC hns
                  apply hns
                  rw [hstage_mem]
                  refine ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inl ((mem_MC).mpr
                    ⟨(hstage_simp (k.1 + 1) s hsC).1, Or.inr ⟨ρ, hρT', Or.inr ⟨k, ?_⟩⟩⟩)⟩
                  intro y hy
                  by_cases hyx : y = x
                  · subst hyx
                    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkρ.1, le_rfl⟩, rfl⟩)
                  · have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
                    rcases Finset.mem_union.mp (hcyl2 hy_er) with h1 | h2
                    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                      have huρ := (Finset.mem_filter.mp hu).1
                      have huk : u ≤ k := by
                        rcases Finset.mem_union.mp (hs_ck hy) with ha | hb
                        · obtain ⟨u', hu', hu_eq⟩ := Finset.mem_image.mp ha
                          exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu').2
                        · obtain ⟨_, _, hb⟩ := Finset.mem_image.mp hb; simp [g] at hb
                      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huρ, huk⟩, rfl⟩)
                    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                      have hu' := Finset.mem_filter.mp hu
                      exact Finset.mem_union_right _ (Finset.mem_image.mpr
                        ⟨u, Finset.mem_filter.mpr ⟨hu'.1, le_trans hkρ.2 hu'.2⟩, rfl⟩)
              · rcases Finset.mem_union.mp (hsub' hgk_er) with h1 | h2
                · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
                  have hle : k ≤ k' := hg_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
                  omega
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [g] at h2
            exact (hmemS _).mpr ⟨herC, her_ns, Finset.notMem_erase _ _⟩
          · exact hnotS ((hmemS s).mpr ⟨hsC, hns, hxs⟩)
        · intro hs_prev
          have hsC : s ∈ C := by
            dsimp only [C]
            rw [hstage_mem] at hs_prev ⊢
            refine ⟨hs_prev.1, ?_⟩
            rcases hs_prev.2 with h1 | ⟨k', hk', hsub⟩
            · exact Or.inl h1
            · exact Or.inr ⟨k', Nat.lt_succ_of_lt hk', hsub⟩
          refine ⟨hsC, fun h => ((hmemS s).mp h).2.1 hs_prev, fun hT => ?_⟩
          obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hT
          exact ((hmemS t).mp htS).2.1 ((hstage_simp k.1 _ hs_prev).2 t
            (Finset.subset_insert _ _) (hstage_simp (k.1 + 1) t (hSC htS)).1)
      rw [hset] at hbatch
      exact hbatch
    · have heq : stage (k.1 + 1) = stage k.1 := by
        ext s
        rw [hstage_mem, hstage_mem]
        constructor
        · rintro ⟨hsne, h1 | ⟨k', hk', hsub⟩⟩
          · exact ⟨hsne, Or.inl h1⟩
          · by_cases hlt : k'.1 < k.1
            · exact ⟨hsne, Or.inr ⟨k', hlt, hsub⟩⟩
            · have hkeq : k' = k := Fin.ext (by omega)
              subst k'
              let lo := σ.filter (· ≤ k)
              by_cases hlo : lo.Nonempty
              · let k0 := lo.max' hlo
                have hk0lo : k0 ∈ lo := Finset.max'_mem lo hlo
                have hk0σ : k0 ∈ σ := (Finset.mem_filter.mp hk0lo).1
                have hk0le : k0 ≤ k := (Finset.mem_filter.mp hk0lo).2
                have hk0lt : k0.1 < k.1 := lt_of_le_of_ne hk0le (fun h => hkσ ((Fin.ext h) ▸ hk0σ))
                refine ⟨hsne, Or.inr ⟨k0, hk0lt, hsub.trans ?_⟩⟩
                intro y hy
                rcases Finset.mem_union.mp hy with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have hu' := Finset.mem_filter.mp hu
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨u, Finset.mem_filter.mpr ⟨hu'.1, Finset.le_max' lo u hu⟩, rfl⟩)
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have hu' := Finset.mem_filter.mp hu
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨u, Finset.mem_filter.mpr ⟨hu'.1, le_trans hk0le hu'.2⟩, rfl⟩)
              · rw [Finset.not_nonempty_iff_eq_empty] at hlo
                have hs_in_L : s ∈ L.image (image inl) := by
                  refine image_inl_of_subset_image hL (hF σ hσ) hsne ?_
                  intro y hy
                  rcases Finset.mem_union.mp (hsub hy) with h1 | h2
                  · obtain ⟨u, hu, _⟩ := Finset.mem_image.mp h1
                    have hulo : u ∈ lo := hu
                    rw [hlo] at hulo; simp at hulo
                  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                    exact Finset.mem_image.mpr ⟨F u, Finset.mem_image_of_mem F (Finset.mem_filter.mp hu).1, rfl⟩
                exact ⟨hsne, Or.inl ((mem_MC).mpr ⟨hsne, Or.inl hs_in_L⟩)⟩
        · rintro ⟨hsne, h1 | ⟨k', hk', hsub⟩⟩
          · exact ⟨hsne, Or.inl h1⟩
          · exact ⟨hsne, Or.inr ⟨k', Nat.lt_succ_of_lt hk', hsub⟩⟩
      rw [heq]
  have hsweep : ∀ m : ℕ, m ≤ N → (P (stage m) ↔ P (stage 0)) := by
    intro m
    induction m with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      exact (hstep_k ⟨m, hm⟩).trans (ih (by omega))
  rw [hstage0] at hsweep
  exact hcone_step.trans (hsweep N le_rfl)

/-! ### Part 2: Embedding isomorphisms and KModel splitting -/

private lemma facePoset_iso_of_inj {Z Y : Type} [DecidableEq Z] [DecidableEq Y] {C : Finset (Finset Z)} {D : Finset (Finset Y)}
    (φ : Z → Y) (hφ : Function.Injective φ)
    (hmap : ∀ s, s ∈ C → s.image φ ∈ D)
    (hsurj : ∀ t ∈ D, ∃ s ∈ C, s.image φ = t) :
    ∃ e : {s : Finset Z // s ∈ C} ≃ {t : Finset Y // t ∈ D},
      ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := by
  have hinj : Function.Injective (fun a : {s : Finset Z // s ∈ C} => (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    intro a b hab
    apply Subtype.ext
    exact Finset.image_injective hφ (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective (fun a : {s : Finset Z // s ∈ C} => (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  refine ⟨e, fun a b => ?_⟩
  change a.1 ⊆ b.1 ↔ a.1.image φ ⊆ b.1.image φ
  exact (Finset.image_subset_image_iff hφ).symm

private lemma mc_embed_iff {VL : Type} [Fintype VL] [DecidableEq VL] {L : Finset (Finset VL)}
    (hL : IsSimpComplex L) {N1 N2 : ℕ} (ι : Fin N1 ↪o Fin N2)
    (T : Finset (Finset (Fin N1))) (F1 : Fin N1 → VL) (F2 : Fin N2 → VL)
    (hF1 : ∀ ρ ∈ T, ρ.image F1 ∈ L) (hF12 : ∀ u, F2 (ι u) = F1 u)
    (P : ∀ {Z : Type}, Finset (Finset Z) → Prop)
    (hiso : ∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) :
    P (MC L T F1) ↔ P (MC L (T.image (image ι)) F2) := by
  let φ : VL ⊕ Option (Fin N1) → VL ⊕ Option (Fin N2) := fun
    | inl y => inl y
    | inr none => inr none
    | inr (some u) => inr (some (ι u))
  have hφ : Function.Injective φ := by
    intro a b hab
    rcases a with y1 | (_ | u1) <;> rcases b with y2 | (_ | u2) <;> simp [φ] at hab ⊢
    · exact hab
    · exact hab
  have hmap : ∀ s, s ∈ MC L T F1 → s.image φ ∈ MC L (T.image (image ι)) F2 := by
    intro s hs
    rw [mem_MC] at hs ⊢
    refine ⟨hs.1.image φ, ?_⟩
    rcases hs.2 with hLin | ⟨ρ, hρT, hcone | ⟨k, hcyl⟩⟩
    · left
      obtain ⟨w, hwL, rfl⟩ := Finset.mem_image.mp hLin
      refine Finset.mem_image.mpr ⟨w, hwL, ?_⟩
      ext x; simp [Finset.mem_image, φ]
    · right
      refine ⟨ρ.image ι, Finset.mem_image_of_mem _ hρT, Or.inl ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ι u, Finset.mem_image_of_mem ι huρ, rfl⟩)
    · right
      refine ⟨ρ.image ι, Finset.mem_image_of_mem _ hρT, Or.inr ⟨ι k, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, rfl⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        have hu' := Finset.mem_filter.mp hu
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, ?_⟩)
        simp [φ, hF12]
  have hsurj : ∀ t ∈ MC L (T.image (image ι)) F2, ∃ s ∈ MC L T F1, s.image φ = t := by
    intro t ht
    rw [mem_MC] at ht
    have hrange : ∀ y ∈ t, ∃ x, φ x = y := by
      intro y hy
      rcases ht.2 with hLin | ⟨ρ', hρ', hcone | ⟨k', hcyl⟩⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hLin
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨inl v, rfl⟩
      · obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hρ'
        rcases Finset.mem_insert.mp (hcone hy) with rfl | hy2
        · exact ⟨inr none, rfl⟩
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
          exact ⟨inr (some u), rfl⟩
      · obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hρ'
        rcases Finset.mem_union.mp (hcyl hy) with h1 | h2
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          exact ⟨inr (some u), rfl⟩
        · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨inl (F2 u'), rfl⟩
    let s : Finset (VL ⊕ Option (Fin N1)) := univ.filter fun x => φ x ∈ t
    have hs_img : s.image φ = t := by
      ext y
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; obtain ⟨x, rfl⟩ := hrange y hy; exact ⟨x, hy, rfl⟩
    have hsne : s.Nonempty := by
      obtain ⟨y, hy⟩ := ht.1
      obtain ⟨x, rfl⟩ := hrange y hy
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    refine ⟨s, ?_, hs_img⟩
    rw [mem_MC]
    refine ⟨hsne, ?_⟩
    rcases ht.2 with hLin | ⟨ρ', hρ', hcone | ⟨k', hcyl⟩⟩
    · left
      obtain ⟨w, hwL, hw⟩ := Finset.mem_image.mp hLin
      refine Finset.mem_image.mpr ⟨w, hwL, ?_⟩
      ext x
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hvx⟩
        rcases x with y | (_ | u) <;> simp [φ] at hvx
        exact ⟨v, hv, congrArg inl hvx⟩
    · right
      obtain ⟨ρ, hρT, rfl⟩ := Finset.mem_image.mp hρ'
      refine ⟨ρ, hρT, Or.inl ?_⟩
      intro x hx
      have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_insert.mp (hcone hφx) with h | h
      · have : x = inr none := hφ (by simpa [φ] using h)
        rw [this]; exact Finset.mem_insert_self _ _
      · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
        obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu'
        have : x = inr (some u) := hφ (by simpa [φ] using hu'eq.symm)
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huρ)
    · obtain ⟨ρ, hρT, rfl⟩ := Finset.mem_image.mp hρ'
      let lo := ρ.filter fun u => ι u ≤ k'
      by_cases hlo : lo.Nonempty
      · right
        let k := lo.max' hlo
        have hkle : ι k ≤ k' := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
        refine ⟨ρ, hρT, Or.inr ⟨k, ?_⟩⟩
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu''.1
          have hxu : x = inr (some u) := hφ (by simpa [φ] using hu'eq.symm)
          rw [hxu]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huρ, Finset.le_max' lo u (Finset.mem_filter.mpr ⟨huρ, hu''.2⟩)⟩, rfl⟩)
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu''.1
          have hxu : x = inl (F1 u) := hφ (by simpa [φ, hF12] using hu'eq.symm)
          rw [hxu]
          have hku : k ≤ u := ι.map_rel_iff.mp (le_trans hkle hu''.2)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huρ, hku⟩, rfl⟩)
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hlo
        refine image_inl_of_subset_image hL (hF1 ρ hρT) hsne ?_
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · exfalso
          obtain ⟨u', hu', _⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : u ∈ lo := Finset.mem_filter.mpr ⟨huρ, hu''.2⟩
          rw [hlo] at this; simp at this
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          obtain ⟨u, huρ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          have hxu : x = inl (F1 u) := hφ (by simpa [φ, hF12] using hu'eq.symm)
          rw [hxu]
          exact Finset.mem_image.mpr ⟨F1 u, Finset.mem_image_of_mem F1 huρ, rfl⟩
  obtain ⟨e, he⟩ := facePoset_iso_of_inj φ hφ hmap hsurj
  exact ⟨hiso e he, hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)⟩

private abbrev BaseV (n r : ℕ) := Option (Fin r × Fin (n + 1))

private noncomputable def wedgeW (n r : ℕ) : Finset (Finset (BaseV n r)) :=
  univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private lemma isSimpComplex_wedgeW (n r : ℕ) : IsSimpComplex (wedgeW n r) := by
  intro s hs
  simp only [wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine ⟨hs.1, fun t hts ht => ?_⟩
  simp only [wedgeW, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩

private noncomputable def KModel (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) :
    Finset (Finset (BaseV n r ⊕ Fin r × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ (wedgeW n r).image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))

private noncomputable def KWithout (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) (k0 : Fin r) :
    Finset (Finset (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ (wedgeW n r).image (image inl) ∨ ∃ j : {j : Fin r // j ≠ k0}, ∃ σ ∈ S j.1,
      let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f j.1))

private lemma isSimpComplex_KWithout (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) (k0 : Fin r) :
    IsSimpComplex (KWithout n r m S f k0) := by
  intro s hs
  simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine ⟨hs.1, fun t hts ht => ?_⟩
  simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨ht, ?_⟩
  rcases hs.2 with hW | ⟨j, σ, hσ, h1 | ⟨k, h2⟩⟩
  · left
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
    exact image_inl_of_subset_image (isSimpComplex_wedgeW n r) hw ht hts
  · exact Or.inr ⟨j, σ, hσ, Or.inl (hts.trans h1)⟩
  · exact Or.inr ⟨j, σ, hσ, Or.inr ⟨k, hts.trans h2⟩⟩

private lemma KModel_iff_MC_KWithout (n r m : ℕ)
    (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → BaseV n r) (k0 : Fin r)
    (P : ∀ {Z : Type}, Finset (Finset Z) → Prop)
    (hiso : ∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) :
    P (KModel n r m S f) ↔ P (MC (KWithout n r m S f k0) (S k0) (inl ∘ f k0)) := by
  let φ : (BaseV n r ⊕ Fin r × Option (Fin m)) ≃
      ((BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m)) ⊕ Option (Fin m)) :=
    { toFun := fun
        | inl v => inl (inl v)
        | inr (j, o) => if h : j = k0 then inr o else inl (inr (⟨j, h⟩, o))
      invFun := fun
        | inl (inl v) => inl v
        | inl (inr (j, o)) => inr (j.1, o)
        | inr o => inr (k0, o)
      left_inv := by
        rintro (v | ⟨j, o⟩)
        · rfl
        · by_cases h : j = k0
          · subst h; simp
          · simp [h]
      right_inv := by
        rintro ((v | ⟨⟨j, hj⟩, o⟩) | o)
        · rfl
        · simp [hj]
        · simp }
  have hmem : ∀ s, s ∈ KModel n r m S f ↔
      s.image φ ∈ MC (KWithout n r m S f k0) (S k0) (inl ∘ f k0) := by
    intro s
    simp only [KModel, mem_MC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_nonempty]
    constructor
    · rintro ⟨hsne, hW | ⟨j, σ, hσ, hcone | ⟨t, hcyl⟩⟩⟩
      · refine ⟨hsne, Or.inl ?_⟩
        obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
        refine Finset.mem_image.mpr ⟨w.image inl, ?_, ?_⟩
        · simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(isSimpComplex_wedgeW n r w hwW).1.image inl, Or.inl (Finset.mem_image_of_mem _ hwW)⟩
        · ext x; simp [Finset.mem_image, φ]
      · refine ⟨hsne, ?_⟩
        by_cases hjk : j = k0
        · subst hjk
          right
          refine ⟨σ, hσ, Or.inl ?_⟩
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
          · simp [φ]
          · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huσ, by simp [φ]⟩)
        · left
          let s' : Finset (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m)) :=
            univ.filter fun z => inl z ∈ s.image φ
          have hs'_img : s'.image inl = s.image φ := by
            ext y
            simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact hz
            · rintro ⟨x, hx, rfl⟩
              rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
              · exact ⟨inr (⟨j, hjk⟩, none), ⟨_, hx, by simp [φ, hjk]⟩, by simp [φ, hjk]⟩
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx2
                exact ⟨inr (⟨j, hjk⟩, some u), ⟨_, hx, by simp [φ, hjk]⟩, by simp [φ, hjk]⟩
          refine Finset.mem_image.mpr ⟨s', ?_, hs'_img⟩
          simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Or.inr ⟨⟨j, hjk⟩, σ, hσ, Or.inl ?_⟩⟩
          · obtain ⟨x, hx⟩ := hsne
            have hφx : φ x ∈ s'.image inl := hs'_img.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hφx; exact ⟨z, hz⟩
          · intro z hz
            have hz' := (Finset.mem_filter.mp hz).2
            obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz'
            rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
            · simp [φ, hjk] at hxz; rw [← hxz]; exact Finset.mem_insert_self _ _
            · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
              simp [φ, hjk] at hxz; rw [← hxz]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huσ, rfl⟩)
      · refine ⟨hsne, ?_⟩
        by_cases hjk : j = k0
        · subst hjk
          right
          refine ⟨σ, hσ, Or.inr ⟨t, ?_⟩⟩
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, by simp [φ]⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, by simp [φ]⟩)
        · left
          let s' : Finset (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m)) :=
            univ.filter fun z => inl z ∈ s.image φ
          have hs'_img : s'.image inl = s.image φ := by
            ext y
            simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact hz
            · rintro ⟨x, hx, rfl⟩
              rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
                exact ⟨inr (⟨j, hjk⟩, some u), ⟨_, hx, by simp [φ, hjk]⟩, by simp [φ, hjk]⟩
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
                exact ⟨inl (f j u), ⟨_, hx, by simp [φ]⟩, by simp [φ]⟩
          refine Finset.mem_image.mpr ⟨s', ?_, hs'_img⟩
          simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Or.inr ⟨⟨j, hjk⟩, σ, hσ, Or.inr ⟨t, ?_⟩⟩⟩
          · obtain ⟨x, hx⟩ := hsne
            have hφx : φ x ∈ s'.image inl := hs'_img.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hφx; exact ⟨z, hz⟩
          · intro z hz
            have hz' := (Finset.mem_filter.mp hz).2
            obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz'
            rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              simp [φ, hjk] at hxz; rw [← hxz]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              simp [φ] at hxz; rw [← hxz]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    · rintro ⟨hsne, hLin | ⟨σ, hσ, hcone | ⟨t, hcyl⟩⟩⟩
      · refine ⟨hsne, ?_⟩
        obtain ⟨s', hs', hs'img⟩ := Finset.mem_image.mp hLin
        simp only [KWithout, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
        rcases hs'.2 with hW | ⟨⟨j, hjk⟩, σ, hσ, hcone | ⟨t, hcyl⟩⟩
        · left
          obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
          refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
          ext x
          constructor
          · intro hx
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            have hmem : inl (inl v) ∈ s.image φ := hs'img ▸ Finset.mem_image.mpr ⟨inl v, Finset.mem_image_of_mem inl hv, rfl⟩
            obtain ⟨x', hx', hφx'⟩ := Finset.mem_image.mp hmem
            have : x' = inl v := φ.injective (by simpa [φ] using hφx')
            exact this ▸ hx'
          · intro hx
            have hmem : φ x ∈ (w.image inl).image inl := hs'img.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
            have : x = inl v := φ.injective (by simpa [φ] using hzx.symm)
            rw [this]; exact Finset.mem_image_of_mem inl hv
        · right
          refine ⟨j, σ, hσ, Or.inl ?_⟩
          intro x hx
          have hmem : φ x ∈ s'.image inl := hs'img.symm ▸ Finset.mem_image_of_mem φ hx
          obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
          rcases Finset.mem_insert.mp (hcone hz) with rfl | hz2
          · have : x = inr (j, none) := φ.injective (by simpa [φ, hjk] using hzx.symm)
            rw [this]; exact Finset.mem_insert_self _ _
          · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hz2
            have : x = inr (j, some u) := φ.injective (by simpa [φ, hjk] using hzx.symm)
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
        · right
          refine ⟨j, σ, hσ, Or.inr ⟨t, ?_⟩⟩
          intro x hx
          have hmem : φ x ∈ s'.image inl := hs'img.symm ▸ Finset.mem_image_of_mem φ hx
          obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
          rcases Finset.mem_union.mp (hcyl hz) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            have : x = inr (j, some u) := φ.injective (by simpa [φ, hjk] using hzx.symm)
            rw [this]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            have : x = inl (f j u) := φ.injective (by simpa [φ] using hzx.symm)
            rw [this]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
      · refine ⟨hsne, Or.inr ⟨k0, σ, hσ, Or.inl ?_⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hcone (Finset.mem_image_of_mem φ hx)) with h | h
        · have : x = inr (k0, none) := φ.injective (by simpa [φ] using h)
          rw [this]; exact Finset.mem_insert_self _ _
        · obtain ⟨u, huσ, hu_eq⟩ := Finset.mem_image.mp h
          have : x = inr (k0, some u) := φ.injective (by simpa [φ] using hu_eq.symm)
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
      · refine ⟨hsne, Or.inr ⟨k0, σ, hσ, Or.inr ⟨t, ?_⟩⟩⟩
        intro x hx
        rcases Finset.mem_union.mp (hcyl (Finset.mem_image_of_mem φ hx)) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          have : x = inr (k0, some u) := φ.injective (by simpa [φ] using hu_eq.symm)
          rw [this]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          have : x = inl (f k0 u) := φ.injective (by simpa [φ] using hu_eq.symm)
          rw [this]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
  obtain ⟨e, he⟩ := facePoset_iso_of_inj φ φ.injective (fun s hs => (hmem s).mp hs)
    (fun t ht => ⟨t.image φ.symm, (hmem _).mpr (by simpa [Finset.image_image] using ht),
      by simpa [Finset.image_image] using Finset.image_id⟩)
  exact ⟨hiso e he, hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)⟩

private lemma KModel_embed_all_iff (n r m1 m2 : ℕ) (ι : Fin m1 ↪o Fin m2)
    (S1 : Fin r → Finset (Finset (Fin m1))) (f1 : Fin r → Fin m1 → BaseV n r)
    (f2 : Fin r → Fin m2 → BaseV n r)
    (hSf : ∀ j, ∀ σ ∈ S1 j, σ.image (f1 j) ∈ wedgeW n r)
    (hf12 : ∀ j u, f2 j (ι u) = f1 j u)
    (P : ∀ {Z : Type}, Finset (Finset Z) → Prop)
    (hiso : ∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) :
    P (KModel n r m1 S1 f1) ↔ P (KModel n r m2 (fun j => (S1 j).image (image ι)) f2) := by
  let φ : BaseV n r ⊕ Fin r × Option (Fin m1) → BaseV n r ⊕ Fin r × Option (Fin m2) := fun
    | inl v => inl v
    | inr (j, none) => inr (j, none)
    | inr (j, some u) => inr (j, some (ι u))
  have hφ : Function.Injective φ := by
    intro a b hab
    rcases a with v1 | ⟨j1, (_ | u1)⟩ <;> rcases b with v2 | ⟨j2, (_ | u2)⟩ <;> simp [φ] at hab ⊢
    · exact hab
    · exact hab
    · exact ⟨hab.1, hab.2⟩
  have hmap : ∀ s, s ∈ KModel n r m1 S1 f1 →
      s.image φ ∈ KModel n r m2 (fun j => (S1 j).image (image ι)) f2 := by
    intro s hs
    simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨hs.1.image φ, ?_⟩
    rcases hs.2 with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
    · left
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
      refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
      ext x; simp [Finset.mem_image, φ]
    · right
      refine ⟨j, σ.image ι, Finset.mem_image_of_mem _ hσ, Or.inl ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ι u, Finset.mem_image_of_mem ι huσ, rfl⟩)
    · right
      refine ⟨j, σ.image ι, Finset.mem_image_of_mem _ hσ, Or.inr ⟨ι k, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        have hu' := Finset.mem_filter.mp hu
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, rfl⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        have hu' := Finset.mem_filter.mp hu
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨ι u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ι hu'.1, ι.map_rel_iff.mpr hu'.2⟩, ?_⟩)
        simp [φ, hf12]
  have hsurj : ∀ t ∈ KModel n r m2 (fun j => (S1 j).image (image ι)) f2,
      ∃ s ∈ KModel n r m1 S1 f1, s.image φ = t := by
    intro t ht
    simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hrange : ∀ y ∈ t, ∃ x, φ x = y := by
      intro y hy
      rcases ht.2 with hW | ⟨j, σ', hσ', hcone | ⟨k', hcyl⟩⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨inl v, rfl⟩
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
        rcases Finset.mem_insert.mp (hcone hy) with rfl | hy2
        · exact ⟨inr (j, none), rfl⟩
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
          exact ⟨inr (j, some u), rfl⟩
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
        rcases Finset.mem_union.mp (hcyl hy) with h1 | h2
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          exact ⟨inr (j, some u), rfl⟩
        · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨inl (f2 j u'), rfl⟩
    let s := univ.filter fun x => φ x ∈ t
    have hs_img : s.image φ = t := by
      ext y
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; obtain ⟨x, rfl⟩ := hrange y hy; exact ⟨x, hy, rfl⟩
    have hsne : s.Nonempty := by
      obtain ⟨y, hy⟩ := ht.1; obtain ⟨x, rfl⟩ := hrange y hy
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    refine ⟨s, ?_, hs_img⟩
    simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hsne, ?_⟩
    rcases ht.2 with hW | ⟨j, σ', hσ', hcone | ⟨k', hcyl⟩⟩
    · left
      obtain ⟨w, hwW, hw⟩ := Finset.mem_image.mp hW
      refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
      ext x
      simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hvx⟩
        have : x = inl v := hφ (by simpa [φ] using hvx.symm)
        exact ⟨v, hv, this.symm⟩
    · right
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      refine ⟨j, σ, hσ, Or.inl ?_⟩
      intro x hx
      have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_insert.mp (hcone hφx) with h | h
      · have : x = inr (j, none) := hφ (by simpa [φ] using h)
        rw [this]; exact Finset.mem_insert_self _ _
      · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
        obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu'
        have : x = inr (j, some u) := hφ (by simpa [φ] using hu'eq.symm)
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
      let lo := σ.filter fun u => ι u ≤ k'
      by_cases hlo : lo.Nonempty
      · right
        let k := lo.max' hlo
        have hkle : ι k ≤ k' := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
        refine ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : x = inr (j, some u) := hφ (by simpa [φ] using hu'eq.symm)
          rw [this]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huσ, Finset.le_max' lo u (Finset.mem_filter.mpr ⟨huσ, hu''.2⟩)⟩, rfl⟩)
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : x = inl (f1 j u) := hφ (by simpa [φ, hf12] using hu'eq.symm)
          rw [this]
          have hku : k ≤ u := ι.map_rel_iff.mp (le_trans hkle hu''.2)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huσ, hku⟩, rfl⟩)
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hlo
        refine image_inl_of_subset_image (isSimpComplex_wedgeW n r) (hSf j σ hσ) hsne ?_
        intro x hx
        have hφx : φ x ∈ t := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
        · exfalso
          obtain ⟨u', hu', _⟩ := Finset.mem_image.mp h1
          have hu'' := Finset.mem_filter.mp hu'
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
          have : u ∈ lo := Finset.mem_filter.mpr ⟨huσ, hu''.2⟩
          rw [hlo] at this; simp at this
        · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
          obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
          have : x = inl (f1 j u) := hφ (by simpa [φ, hf12] using hu'eq.symm)
          rw [this]
          exact Finset.mem_image.mpr ⟨f1 j u, Finset.mem_image_of_mem _ huσ, rfl⟩
  obtain ⟨e, he⟩ := facePoset_iso_of_inj φ hφ hmap hsurj
  exact ⟨hiso e he, hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)⟩

/-! ### Part 3: Compactness of |S_j| and continuous maps B -> |W| -/

private lemma compactSpace_realization {m : ℕ} (S : Finset (Finset (Fin m))) :
    CompactSpace ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} := by
  have heq : {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ} =
      stdSimplex ℝ (Fin m) ∩ ⋃ σ ∈ S, ⋂ (u : Fin m) (_ : u ∉ σ), {x : Fin m → ℝ | x u = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      have hge := hx.1 u
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne hge (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ (Fin m)) ?_
  refine S.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

/-! ### Part 4: Hypotheses and Main Reduction Theorem -/

/-- H1: Hurewicz homotopy classification for maps from S^n = dDelta^{n+1} to the wedge of r n-spheres (n >= 2). -/
def H1 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → ∀ j : Fin r,
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ _ ∧ ∃ s ∈ W, ∀ v, 0 < y v → v ∈ s}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  ∀ (g g0 : C(↥B, ↥RW)) (pinch : Fin r → C(↥RW, ↥B)),
    (∀ x v, (g0 x).1 v = match v with
      | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0) →
    (∀ i y, (pinch i y).1 = fun
      | none => 1 - ∑ k, y.1 (some (i, k)) | some k => y.1 (some (i, k))) →
    (∀ i, Hn.map (TopCat.ofHom ((pinch i).comp g)) =
      (if i = j then (1 : ℤ) else 0) • 𝟙 (Hn.obj (TopCat.of ↥B))) →
    Nonempty (ContinuousMap.Homotopy g g0)

/-- H2: Simplicial homotopy approximation into W via order-preserving embeddings and elementary collapses. -/
def H2 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → ∀ j : Fin r,
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ _ ∧ ∃ s ∈ W, ∀ v, 0 < y v → v ∈ s}
  let S0 : Finset (Finset (Fin (n + 2))) := univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fin (n + 2) → V := Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  ∀ m (S : Finset (Finset (Fin m))) (f : Fin m → V),
  let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
  (∀ σ ∈ S, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧ σ.image f ∈ W) →
  (∃ (ψ : Fin m → O → ℝ) (hΨ : C(↥R, ↥B)) (g g0 : C(↥B, ↥RW)),
    (∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) ∧
    Bijective hΨ ∧
    (∀ x v, (g (hΨ x)).1 v = ∑ u with f u = v, x.1 u) ∧
    (∀ x v, (g0 x).1 v = match v with
      | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0) ∧
    Nonempty (ContinuousMap.Homotopy g g0)) →
  ∀ Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop,
    (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
      (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
      (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) →
    (∀ {N} T F (σ τ : Finset (Fin N)),
      (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image F ∈ W) →
      σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q N T F ↔ Q N ((T.erase σ).erase τ) F)) →
    Q (n + 2) S0 f0 → Q m S f

theorem main : H1 → H2 → OMA.R_mo_361723_R1_H4_R1.H3 := by
  intro h1 h2
  unfold OMA.R_mo_361723_R1_H4_R1.H3
  intro n r hn2
  dsimp only
  intro m S f hSf hdeg P hiso hcol hPstd
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  let W := wedgeW n r
  let W_raw : Finset (Finset V) := univ.filter fun s : Finset V =>
    s.Nonempty ∧ #s ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  have hW_eq : W = W_raw := by
    ext s; simp only [W, W_raw, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and]
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
  let RW := {y : V → ℝ | y ∈ stdSimplex ℝ V ∧ ∃ s ∈ W_raw, ∀ v, 0 < y v → v ∈ s}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  let S0 : Fin r → Finset (Finset (Fin (n + 2))) :=
    fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fin r → Fin (n + 2) → V :=
    fun j => Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  obtain ⟨ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, hpfeq, hdeg_eq⟩ := hdeg
  have hSf' : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W := by
    intro j σ hσ
    have h := hSf j σ hσ
    refine ⟨h.1, h.2.1, ?_⟩
    simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2
  -- Construct pinch maps RW -> B
  let pinch_val : Fin r → ↥RW → ↥B := fun i y =>
    ⟨fun | none => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k)) | some k => y.1 (some (i, k)), by
      have hy_sum : ∑ v : V, y.1 v = 1 := y.2.1.2
      have hsub_le : ∑ k : Fin (n + 1), y.1 (some (i, k)) ≤ 1 := by
        rw [← hy_sum, ← Finset.sum_image (f := y.1) (g := fun k : Fin (n + 1) => (some (i, k) : V))
          (fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2)]
        exact Finset.sum_le_univ_sum_of_nonneg y.2.1.1
      refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
      · cases a with
        | none => linarith
        | some k => exact y.2.1.1 _
      · dsimp only [O]; rw [Fintype.sum_option]; ring
      · obtain ⟨s, hsW, hsupp⟩ := y.2.2
        simp only [W_raw, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
        by_cases hall : ∀ k : Fin (n + 1), some (i, k) ∈ s
        · refine ⟨none, ?_⟩
          have hcard_ge : n + 1 ≤ s.card := by
            have hsub : (univ.image fun k : Fin (n + 1) => (some (i, k) : V)) ⊆ s := by
              intro v hv
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
              exact hall k
            have hci : (univ.image fun k : Fin (n + 1) => (some (i, k) : V)).card = n + 1 := by
              rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
              simp
            exact hci ▸ Finset.card_le_card hsub
          have hseq : s = univ.image fun k : Fin (n + 1) => (some (i, k) : V) := by
            refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hall k
            · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
              simp; exact hsW.2.1
          have hsum_one : ∑ k : Fin (n + 1), y.1 (some (i, k)) = 1 := by
            rw [← hy_sum, ← Finset.sum_image (f := y.1) (g := fun k : Fin (n + 1) => (some (i, k) : V))
              (fun a _ b _ h => (Prod.mk.inj (Option.some.inj h)).2), ← hseq]
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            by_contra hne
            exact hv (hsupp v (lt_of_le_of_ne (y.2.1.1 v) (Ne.symm hne)))
          linarith
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          refine ⟨some k, ?_⟩
          by_contra hne
          exact hk (hsupp _ (lt_of_le_of_ne (y.2.1.1 _) (Ne.symm hne)))⟩
  let pinch : Fin r → C(↥RW, ↥B) := fun i =>
    ⟨pinch_val i,
      Continuous.subtype_mk
        (f := fun (y : ↥RW) => fun | none => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k)) | some k => y.1 (some (i, k)))
        (continuous_pi fun a => by
          cases a with
          | none =>
            change Continuous fun y : ↥RW => 1 - ∑ k : Fin (n + 1), y.1 (some (i, k))
            exact continuous_const.sub (continuous_finset_sum Finset.univ fun k _ =>
              (continuous_apply (some (i, k))).comp continuous_subtype_val)
          | some k =>
            change Continuous fun y : ↥RW => y.1 (some (i, k))
            exact (continuous_apply (some (i, k))).comp continuous_subtype_val)
        (fun y => (pinch_val i y).2)⟩
  -- For each j : Fin r, obtain the SimpMapEquiv W chain between (n+2, S0 j, f0 j) and (m, S j, f j)
  have hchain_j : ∀ j : Fin r,
      ∀ Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop,
        (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
          (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
          (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) →
        (∀ {N} T F (σ τ : Finset (Fin N)),
          (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image F ∈ W) →
          σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
          (Q N T F ↔ Q N ((T.erase σ).erase τ) F)) →
        Q (n + 2) (S0 j) (f0 j) → Q m (S j) (f j) := by
    intro j
    let Rj := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
    haveI : CompactSpace ↥Rj := compactSpace_realization (S j)
    let eΨ : ↥Rj ≃ₜ ↥B :=
      ((hΨ j).continuous).homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hΨ j) (hΨbij j))
    have heΨ_apply : ∀ x : ↥Rj, eΨ x = hΨ j x := fun _ => rfl
    let realF_val : ↥Rj → ↥RW := fun x => ⟨fun v => ∑ u with f j u = v, x.1 u, by
        refine ⟨⟨fun v => Finset.sum_nonneg fun u _ => x.2.1.1 u, ?_⟩, ?_⟩
        · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f j) (f := x.1) (fun _ _ => Finset.mem_univ _)
          rw [hpart]; exact x.2.1.2
        · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
          refine ⟨σ.image (f j), hW_eq ▸ (hSf' j σ hσ).2.2, fun v hv => ?_⟩
          have hex : ∃ u ∈ univ.filter (fun u => f j u = v), 0 < x.1 u := by
            by_contra hall; push Not at hall
            have hle : ∑ u with f j u = v, x.1 u ≤ 0 :=
              Finset.sum_nonpos fun u hu => hall u hu
            linarith
          obtain ⟨u, hu, hpos⟩ := hex
          exact Finset.mem_image.mpr ⟨u, hsupp u hpos, (Finset.mem_filter.mp hu).2⟩⟩
    let realF : C(↥Rj, ↥RW) :=
      ⟨realF_val,
        Continuous.subtype_mk
          (f := fun (x : ↥Rj) (v : V) => ∑ u with f j u = v, x.1 u)
          (continuous_pi fun v =>
            continuous_finset_sum (Finset.univ.filter fun u => f j u = v)
              fun u _ => (continuous_apply u).comp continuous_subtype_val)
          (fun x => (realF_val x).2)⟩
    let eΨ_inv : C(↥B, ↥Rj) := ⟨eΨ.symm, eΨ.symm.continuous⟩
    let g : C(↥B, ↥RW) := realF.comp eΨ_inv
    let g0_val : ↥B → ↥RW :=
      fun x => ⟨fun | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0, by
        refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
        · cases v with
          | none => exact x.2.1.1 none
          | some ik => rcases ik with ⟨i, k⟩; dsimp only; split_ifs; exact x.2.1.1 _; exact le_rfl
        · dsimp only [V]
          rw [Fintype.sum_option, Fintype.sum_prod_type]
          have hinner : ∀ i : Fin r, (∑ k : Fin (n + 1), if i = j then x.1 (some k) else 0) =
              if i = j then ∑ k : Fin (n + 1), x.1 (some k) else 0 := by
            intro i; by_cases hi : i = j
            · simp [hi]
            · simp [hi]
          simp_rw [hinner]
          rw [Finset.sum_ite_eq' Finset.univ j (fun _ => ∑ k : Fin (n + 1), x.1 (some k))]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hxsum := x.2.1.2
          dsimp only [O] at hxsum
          rw [Fintype.sum_option] at hxsum
          exact hxsum
        · obtain ⟨a, ha⟩ := x.2.2
          let embO : O → V := fun | none => none | some k => some (j, k)
          have hembO : Function.Injective embO := by
            rintro (_ | k1) (_ | k2) h
            · rfl
            · exact absurd h (by simp [embO])
            · exact absurd h (by simp [embO])
            · exact congrArg some (Prod.mk.inj (Option.some.inj h)).2
          let s : Finset V := (Finset.univ.erase a).image embO
          refine ⟨s, ?_, fun v hv => ?_⟩
          · simp only [W_raw, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · have hcard_pos : 0 < (Finset.univ.erase a).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_option, Fintype.card_fin]
                omega
              exact (Finset.card_pos.mp hcard_pos).image embO
            · rw [Finset.card_image_of_injective _ hembO, Finset.card_erase_of_mem (Finset.mem_univ a),
                Finset.card_univ, Fintype.card_option, Fintype.card_fin]
              omega
            · intro p q hp hq
              obtain ⟨a1, _, ha1⟩ := Finset.mem_image.mp hp
              obtain ⟨a2, _, ha2⟩ := Finset.mem_image.mp hq
              cases a1 <;> cases a2 <;> simp [embO] at ha1 ha2
              rw [← ha1, ← ha2]
          · cases v with
            | none =>
              dsimp only at hv
              have hne : none ≠ a := fun h => by rw [← h] at ha; linarith
              exact Finset.mem_image.mpr ⟨none, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
            | some ik =>
              rcases ik with ⟨i, k⟩
              dsimp only at hv
              by_cases hij : i = j
              · rw [if_pos hij] at hv
                have hne : some k ≠ a := fun h => by rw [← h] at ha; linarith
                rw [hij]
                exact Finset.mem_image.mpr ⟨some k, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
              · rw [if_neg hij] at hv; exact absurd hv (lt_irrefl 0)⟩
    let g0 : C(↥B, ↥RW) :=
      ⟨g0_val,
        Continuous.subtype_mk
          (f := fun (x : ↥B) => fun | none => x.1 none | some (i, k) => if i = j then x.1 (some k) else 0)
          (continuous_pi fun v => by
            cases v with
            | none =>
              change Continuous fun x : ↥B => x.1 none
              exact (continuous_apply none).comp continuous_subtype_val
            | some ik =>
              rcases ik with ⟨i, k⟩
              change Continuous fun x : ↥B => if i = j then x.1 (some k) else 0
              by_cases hij : i = j
              · simp only [if_pos hij]; exact (continuous_apply (some k)).comp continuous_subtype_val
              · simp only [if_neg hij]; exact continuous_const)
          (fun x => (g0_val x).2)⟩
    have hpinch_g : ∀ i : Fin r, (pinch i).comp g = (hpf i j).comp eΨ_inv := by
      intro i
      ext y a
      change (pinch i (realF (eΨ.symm y))).1 a = (hpf i j (eΨ.symm y)).1 a
      rw [hpfeq i j (eΨ.symm y)]
      cases a <;> rfl
    have hhom : Nonempty (ContinuousMap.Homotopy g g0) := by
      refine h1 n r hn2 j g g0 pinch (fun _ _ => rfl) (fun _ _ => rfl) (fun i => ?_)
      rw [hpinch_g i]
      have hcomp : TopCat.ofHom ((hpf i j).comp eΨ_inv) =
          TopCat.ofHom eΨ_inv ≫ TopCat.ofHom (hpf i j) := rfl
      rw [hcomp, Functor.map_comp, hdeg_eq i j, Preadditive.comp_zsmul, ← Functor.map_comp]
      have hid : TopCat.ofHom eΨ_inv ≫ TopCat.ofHom (hΨ j) = 𝟙 (TopCat.of ↥B) := by
        ext x a
        exact congrFun (congrArg Subtype.val (eΨ.apply_symm_apply x)) a
      rw [hid, CategoryTheory.Functor.map_id]
    have hres := h2 n r hn2 j m (S j) (f j) (hSf j)
      ⟨ψ j, hΨ j, g, g0, hψ0 j, hΨeq j, hΨbij j,
        fun x v => by
          change (realF (eΨ.symm (eΨ x))).1 v = _
          rw [eΨ.symm_apply_apply x]; rfl,
        fun _ _ => rfl, hhom⟩
    intro Q hQ1 hQ2 hQ0
    exact hres Q
      (fun ι T F1 F2 hF1 hF12 => hQ1 ι T F1 F2 (fun σ hσ => by rw [hW_eq]; exact hF1 σ hσ) hF12)
      (fun T F σ τ hTF hσ hτ hτσ hcard hfree =>
        hQ2 T F σ τ (fun a ha => ⟨(hTF a ha).1, (hTF a ha).2.1, by rw [hW_eq]; exact (hTF a ha).2.2⟩)
          hσ hτ hτσ hcard hfree) hQ0
  -- Now walk coordinate-by-coordinate from (n+2, S0, f0) to (m, S, f) inside Fin (m + (n + 2))
  let m2 := m + (n + 2)
  let ιL : Fin m ↪o Fin m2 :=
    ⟨⟨Fin.castAdd (n + 2), Fin.castAdd_injective m (n + 2)⟩, by intro a b; exact Iff.rfl⟩
  let ιR : Fin (n + 2) ↪o Fin m2 :=
    ⟨⟨Fin.natAdd m, Fin.natAdd_injective (n + 2) m⟩,
      by intro a b; change m + a.1 ≤ m + b.1 ↔ a.1 ≤ b.1; omega⟩
  let St (t : ℕ) : Fin r → Finset (Finset (Fin m2)) := fun j =>
    if j.1 < t then (S j).image (image ιL) else (S0 j).image (image ιR)
  let ft (t : ℕ) : Fin r → Fin m2 → V := fun j u =>
    if j.1 < t then
      if h : u.1 < m then f j ⟨u.1, h⟩ else none
    else
      if h : m ≤ u.1 then f0 j ⟨u.1 - m, by omega⟩ else none
  have hιL_val : ∀ u : Fin m, (ιL u).1 = u.1 := fun _ => rfl
  have hιR_val : ∀ u : Fin (n + 2), (ιR u).1 = m + u.1 := fun _ => rfl
  have hft_L : ∀ t (j : Fin r), j.1 < t → ∀ u : Fin m, ft t j (ιL u) = f j u := by
    intro t j hj u
    dsimp only [ft]
    rw [if_pos hj, dif_pos (by rw [hιL_val]; exact u.2)]
    exact congrArg (f j) (Fin.ext (hιL_val u))
  have hft_R : ∀ t (j : Fin r), ¬ j.1 < t → ∀ u : Fin (n + 2), ft t j (ιR u) = f0 j u := by
    intro t j hj u
    dsimp only [ft]
    rw [if_neg hj, dif_pos (by rw [hιR_val]; exact Nat.le_add_right m u.1)]
    congr 1; apply Fin.ext; dsimp; rw [hιR_val]; omega
  have hS0f : ∀ j : Fin r, ∀ σ ∈ S0 j, σ.image (f0 j) ∈ W := by
    intro j σ hσ
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hσ.1.image _, (Finset.card_image_le).trans hσ.2, fun a b ha hb => ?_⟩
    obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp ha
    obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp hb
    cases u1 using Fin.cases with
    | zero => simp [f0] at hu1
    | succ k1 =>
      cases u2 using Fin.cases with
      | zero => simp [f0] at hu2
      | succ k2 =>
        simp only [f0, Fin.cases_succ, Option.some.injEq] at hu1 hu2
        rw [← hu1, ← hu2]
  have hP0 : P (KModel n r m2 (St 0) (ft 0)) := by
    have hSt0 : St 0 = fun j => (S0 j).image (image ιR) := by
      funext j; simp [St]
    rw [hSt0]
    exact (KModel_embed_all_iff n r (n + 2) m2 ιR S0 f0 (ft 0) hS0f
      (fun j u => hft_R 0 j (Nat.not_lt_zero _) u) P hiso).mp
      (by convert hPstd using 1; ext s; simp only [KModel, wedgeW, S0, f0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image])
  have hwalk : ∀ t : ℕ, t ≤ r → P (KModel n r m2 (St t) (ft t)) := by
    intro t
    induction t with
    | zero => intro _; exact hP0
    | succ t ih =>
      intro ht
      have hPt : P (KModel n r m2 (St t) (ft t)) := ih (by omega)
      let k0 : Fin r := ⟨t, ht⟩
      let Lk := KWithout n r m2 (St t) (ft t) k0
      have hLk_simp : IsSimpComplex Lk := isSimpComplex_KWithout n r m2 (St t) (ft t) k0
      have hLk_eq : KWithout n r m2 (St (t + 1)) (ft (t + 1)) k0 = Lk := by
        ext s
        simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff : ∀ j : {j : Fin r // j ≠ k0},
            St (t + 1) j.1 = St t j.1 ∧ ft (t + 1) j.1 = ft t j.1 := by
          intro j
          have hne : j.1.1 ≠ t := fun h => j.2 (Fin.ext h)
          have hlt_iff : j.1.1 < t + 1 ↔ j.1.1 < t := by omega
          constructor
          · dsimp only [St]; simp [hlt_iff]
          · funext u; dsimp only [ft]; simp [hlt_iff]
        constructor
        · rintro ⟨hsne, hW | ⟨j, σ, hσ, hrest⟩⟩
          · exact ⟨hsne, Or.inl hW⟩
          · rw [(hiff j).1] at hσ; rw [(hiff j).2] at hrest
            exact ⟨hsne, Or.inr ⟨j, σ, hσ, hrest⟩⟩
        · rintro ⟨hsne, hW | ⟨j, σ, hσ, hrest⟩⟩
          · exact ⟨hsne, Or.inl hW⟩
          · rw [← (hiff j).1] at hσ; rw [← (hiff j).2] at hrest
            exact ⟨hsne, Or.inr ⟨j, σ, hσ, hrest⟩⟩
      have hMC_t : P (MC Lk (S0 k0) (inl ∘ f0 k0)) := by
        have h1' := (KModel_iff_MC_KWithout n r m2 (St t) (ft t) k0 P hiso).mp hPt
        have hSt_k : St t k0 = (S0 k0).image (image ιR) := by simp [St, k0]
        rw [hSt_k] at h1'
        exact (mc_embed_iff hLk_simp ιR (S0 k0) (inl ∘ f0 k0) (inl ∘ ft t k0)
          (fun ρ hρ => by
            rw [← Finset.image_image]
            simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(isSimpComplex_wedgeW n r _ (hS0f k0 ρ hρ)).1.image inl,
              Or.inl (Finset.mem_image_of_mem _ (hS0f k0 ρ hρ))⟩)
          (fun u => congrArg inl (hft_R t k0 (by simp [k0]) u)) P hiso).mpr h1'
      have hMC_t1 : P (MC Lk (S k0) (inl ∘ f k0)) := by
        refine hchain_j k0 (fun N T F => P (MC Lk T (inl ∘ F)))
          (fun {N1 N2} ι T F1 F2 hFW hF12 =>
            mc_embed_iff hLk_simp ι T (inl ∘ F1) (inl ∘ F2)
              (fun ρ hρ => by
                rw [← Finset.image_image]
                simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(isSimpComplex_wedgeW n r _ (hFW ρ hρ)).1.image inl,
                  Or.inl (Finset.mem_image_of_mem _ (hFW ρ hρ))⟩)
              (fun u => congrArg inl (hF12 u)) P hiso)
          (fun {N} T F σ τ hTF hσ hτ hτσ hcard hfree =>
            mc_collapse_step hLk_simp
              (fun s hs => ⟨(hTF s hs).1, (hTF s hs).2.1⟩)
              (fun ρ hρ => by
                rw [← Finset.image_image]
                simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨(isSimpComplex_wedgeW n r _ (hTF ρ hρ).2.2).1.image inl,
                  Or.inl (Finset.mem_image_of_mem _ (hTF ρ hρ).2.2)⟩)
              hσ hτ hτσ hcard hfree
              (P (Z := (BaseV n r ⊕ {j : Fin r // j ≠ k0} × Option (Fin m2)) ⊕ Option (Fin N)))
              (fun a b hC ha hb hba hcard' hfree' => by
                convert hcol a b hC ha hb hba hcard' hfree'))
          hMC_t
      have hMC_t1_emb : P (MC Lk (St (t + 1) k0) (inl ∘ ft (t + 1) k0)) := by
        have hSt_k : St (t + 1) k0 = (S k0).image (image ιL) := by simp [St, k0]
        rw [hSt_k]
        exact (mc_embed_iff hLk_simp ιL (S k0) (inl ∘ f k0) (inl ∘ ft (t + 1) k0)
          (fun ρ hρ => by
            rw [← Finset.image_image]
            simp only [Lk, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(isSimpComplex_wedgeW n r _ (hSf' k0 ρ hρ).2.2).1.image inl,
              Or.inl (Finset.mem_image_of_mem _ (hSf' k0 ρ hρ).2.2)⟩)
          (fun u => congrArg inl (hft_L (t + 1) k0 (by simp [k0]) u)) P hiso).mp hMC_t1
      rw [← hLk_eq] at hMC_t1_emb
      exact (KModel_iff_MC_KWithout n r m2 (St (t + 1)) (ft (t + 1)) k0 P hiso).mpr hMC_t1_emb
  have hPr : P (KModel n r m2 (St r) (ft r)) := hwalk r le_rfl
  have hStr : St r = fun j => (S j).image (image ιL) := by
    funext j; simp [St, j.2]
  rw [hStr] at hPr
  convert (KModel_embed_all_iff n r m m2 ιL S f (ft r)
    (fun j σ hσ => (hSf' j σ hσ).2.2) (fun j u => hft_L r j j.2 u) P hiso).mpr hPr using 1
  ext s
  simp only [KModel, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]

end OMA.R_mo_361723_R1_H4_R1_H3_R1
