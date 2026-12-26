import OMAReductions.R_mo_361723_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4.R1.H2 (elementary column operations on 2-stage attaching models).

This reduction proves two core components directly in Lean:
1. Complete reduction of the column sign-flip case E = diagonal (update 1 j (-1)) to the single
   topological reflection lemma H1 (swapping two vertices of the boundary of the (n+1)-simplex
   acts as -1 on H_n), with zero simplicial moves.
2. Complete combinatorial proof of the General Mapping Cone Collapse Theorem via k-sweep
   batch collapses: any elementary simplicial collapse T -> T' induces a sequence of elementary
   simplicial collapses MC(L, T, F) -> MC(L, T', F) on the ordered mapping cone, and hence
   reduces the column transvection (handle slide) case E = transvection j k (+-1) to a single-pair
   simplicial handle slide H2 inside the 1-cell mapping cone MC(W, S_j, f_j).
-/

open CategoryTheory AlgebraicTopology Finset Sum Matrix Function

namespace OMA.R_mo_361723_R1_H4_R1_H2_R1

open Classical

/-! ### Part 1: Batch-collapse infrastructure -/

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

/-! ### Part 2: General ordered mapping cone and k-sweep collapse theorem -/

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
    let w' := w.filter fun v => inl v ∈ t
    have hw'img : w'.image inl = t := by
      ext x
      simp only [Finset.mem_image, w', Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨w', (hL w hwL).2 w' (Finset.filter_subset _ _) ?_, hw'img⟩
    obtain ⟨x, hx⟩ := ht
    rw [← hw'img] at hx
    obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
    exact ⟨v, hv⟩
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
  -- Step 1: Single cone collapse (insert (inr none) (σ.image g), insert (inr none) (τ.image g))
  let cσ : Finset (VL ⊕ Option (Fin N)) := insert (inr none) (σ.image g)
  let cτ : Finset (VL ⊕ Option (Fin N)) := insert (inr none) (τ.image g)
  have hnone_not : ∀ (ρ : Finset (Fin N)), (inr none : VL ⊕ Option (Fin N)) ∉ ρ.image g := by
    intro ρ h
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h
    simp [g] at h
  have hcσ_mem : cσ ∈ MC L T F := by
    rw [mem_MC]
    exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨σ, hσ, Or.inl (subset_refl _)⟩⟩
  have hcτ_mem : cτ ∈ MC L T F := by
    rw [mem_MC]
    exact ⟨Finset.insert_nonempty _ _, Or.inr ⟨τ, hτ, Or.inl (subset_refl _)⟩⟩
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
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hnone_ρ
      simp at h
    · have hτsub : τ ⊆ ρT := by
        intro u hu
        have huρ : g u ∈ ρ := hlt.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu))
        rcases Finset.mem_insert.mp (hcone huρ) with h | h
        · simp [g] at h
        · obtain ⟨u', hu'ρ, heq⟩ := Finset.mem_image.mp h
          exact hg_inj heq ▸ hu'ρ
      have hτne : τ ≠ ρT := by
        intro heq
        subst heq
        exact hlt.ne (Finset.Subset.antisymm hlt.1 hcone)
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
            by_contra hno
            push Not at hno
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
              rw [mem_MC]
              exact ⟨hsne, Or.inr ⟨s0, hs0T', Or.inl (by rw [hs_eq])⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hs0ne
              rw [hs0ne, Finset.image_empty] at hs_eq
              obtain ⟨ρ0, hρ0⟩ := hT'_ne
              rw [mem_MC]
              refine ⟨hsne, Or.inr ⟨ρ0, hρ0, Or.inl ?_⟩⟩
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
            by_contra hno
            push Not at hno
            exact hρ' (Finset.mem_erase.mpr ⟨hno.2, Finset.mem_erase.mpr ⟨hno.1, hρT⟩⟩)
          right
          refine ⟨k, k.2, ?_⟩
          rcases hρeq with rfl | rfl
          · exact hcyl
          · exact hcyl.trans (cylFace_mono F hτσ.1 k)
    · rintro ⟨hsne, h1 | ⟨k, _, hcyl⟩⟩
      · have hnotcσ : s ≠ cσ := by
          intro heq
          subst heq
          rw [mem_MC] at h1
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
          intro heq
          subst heq
          rw [mem_MC] at h1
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
  -- Step 2: k-sweep from N down to 0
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
          have hk'σ : k' ∈ σ := (Finset.mem_filter.mp hk'u).1
          have hgk's : g k' ∈ s := (Finset.mem_filter.mp hk'u).2
          have hk'_le : k' ≤ k := by
            rcases Finset.mem_union.mp (hsub hgk's) with h1 | h2
            · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
              exact hg_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp [g] at h
          have hk'_lt : k'.1 < k.1 := by
            have hne : k' ≠ k := fun h => hngk (h ▸ hgk's)
            exact lt_of_le_of_ne hk'_le (fun h => hne (Fin.ext h))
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
          have ht_sub : t ⊆ insert x t := Finset.subset_insert _ _
          have ht_ne : t.Nonempty := (hstage_simp (k.1 + 1) t (hSC htS)).1
          exact ((hmemS t).mp htS).2.1 ((hstage_simp k.1 _ hs_prev).2 t ht_sub ht_ne)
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

/-! ### Part 3: Order-preserving embedding isomorphism for MC -/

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
        have hklo : k ∈ lo := Finset.max'_mem lo hlo
        have hkle : ι k ≤ k' := (Finset.mem_filter.mp hklo).2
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

/-! ### Part 4: Splitting K(m, S, f) at coordinate k as a mapping cone -/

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
            obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hφx
            exact ⟨z, hz⟩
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
            obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hφx
            exact ⟨z, hz⟩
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

/-! ### Part 5: Matrix and realization helpers -/

private lemma mul_transvection_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (_hjk : j ≠ k) (c : ℤ) (a b : Fin r) :
    (A * transvection j k c) a b = if b = k then A a k + c * A a j else A a b := by
  rw [transvection, Matrix.mul_add, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
  by_cases hbk : b = k
  · subst hbk
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp; ring
    · intro x _ hxj; simp [hxj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [if_neg hbk, Finset.sum_eq_zero]
    · ring
    · intro x _; simp [Ne.symm hbk]

private lemma mul_negCol_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (j a b : Fin r) :
    (A * diagonal (update (1 : Fin r → ℤ) j (-1))) a b = if b = j then -A a j else A a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp only [diagonal_apply_eq, Function.update_apply]
    split_ifs with hbj
    · subst hbj; ring
    · simp
  · intro x _ hxb
    rw [diagonal_apply_ne _ hxb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma R_embed_hom {m1 m2 : ℕ} (ι : Fin m1 ↪o Fin m2)
    (S1 : Finset (Finset (Fin m1))) :
    let R1 := {x : Fin m1 → ℝ | x ∈ stdSimplex ℝ (Fin m1) ∧ ∃ σ ∈ S1, ∀ u, 0 < x u → u ∈ σ}
    let S2 := S1.image (image ι)
    let R2 := {x : Fin m2 → ℝ | x ∈ stdSimplex ℝ (Fin m2) ∧ ∃ σ ∈ S2, ∀ u, 0 < x u → u ∈ σ}
    ∃ (res : C(↥R2, ↥R1)), Bijective res ∧ (∀ x u, (res x).1 u = x.1 (ι u)) ∧
      (∀ (x : ↥R2) (u : Fin m2), (∀ a : Fin m1, ι a ≠ u) → x.1 u = 0) := by
  intro R1 S2 R2
  have hzero : ∀ (x : ↥R2) (u : Fin m2), (∀ a : Fin m1, ι a ≠ u) → x.1 u = 0 := by
    intro x u hnot
    have hge : 0 ≤ x.1 u := x.2.1.1 u
    by_contra hne
    have hpos : 0 < x.1 u := lt_of_le_of_ne hge (Ne.symm hne)
    obtain ⟨σ', hσ'S2, hsupp⟩ := x.2.2
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'S2
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hsupp u hpos)
    exact hnot a ha
  have hsum_eq : ∀ (x : ↥R2), ∑ a : Fin m1, x.1 (ι a) = 1 := by
    intro x
    have htot : ∑ u : Fin m2, x.1 u = 1 := x.2.1.2
    rw [← htot, ← Finset.sum_image (f := x.1) (g := (ι : Fin m1 → Fin m2)) (fun a _ b _ h => ι.injective h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
    refine hzero x u fun a ha => hu (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
  let resFun : ↥R2 → ↥R1 := fun x =>
    ⟨fun a => x.1 (ι a), by
      refine ⟨⟨fun a => x.2.1.1 (ι a), hsum_eq x⟩, ?_⟩
      obtain ⟨σ', hσ'S2, hsupp⟩ := x.2.2
      obtain ⟨σ, hσS1, rfl⟩ := Finset.mem_image.mp hσ'S2
      refine ⟨σ, hσS1, fun a ha => ?_⟩
      obtain ⟨b, hbσ, hba⟩ := Finset.mem_image.mp (hsupp (ι a) ha)
      exact ι.injective hba ▸ hbσ⟩
  let res : C(↥R2, ↥R1) :=
    ⟨resFun, by
      dsimp only [resFun]
      refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
      exact (continuous_apply (ι a)).comp continuous_subtype_val⟩
  refine ⟨res, ⟨?_, ?_⟩, fun _ _ => rfl, hzero⟩
  · intro x1 x2 h
    apply Subtype.ext
    funext u
    by_cases hu : ∃ a : Fin m1, ι a = u
    · obtain ⟨a, rfl⟩ := hu
      exact congrFun (congrArg Subtype.val h) a
    · push Not at hu
      rw [hzero x1 u hu, hzero x2 u hu]
  · intro y
    let xFun : Fin m2 → ℝ := fun u =>
      if h : ∃ a : Fin m1, ι a = u then y.1 (Classical.choose h) else 0
    have hx_at : ∀ a : Fin m1, xFun (ι a) = y.1 a := by
      intro a
      have hex : ∃ b : Fin m1, ι b = ι a := ⟨a, rfl⟩
      simp only [xFun, dif_pos hex]
      exact congrArg y.1 (ι.injective (Classical.choose_spec hex))
    have hx_nonneg : ∀ u : Fin m2, 0 ≤ xFun u := by
      intro u
      dsimp only [xFun]
      split_ifs with h
      · exact y.2.1.1 _
      · exact le_rfl
    have hx_sum : ∑ u : Fin m2, xFun u = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ι : Fin m1 → Fin m2)))]
      · rw [Finset.sum_image (fun a _ b _ h => ι.injective h)]
        simp_rw [hx_at]
        exact y.2.1.2
      · intro u _ hu
        dsimp only [xFun]
        rw [dif_neg]
        rintro ⟨a, rfl⟩
        exact hu (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hx_supp : ∃ σ' ∈ S2, ∀ u, 0 < xFun u → u ∈ σ' := by
      obtain ⟨σ, hσS1, hsupp⟩ := y.2.2
      refine ⟨σ.image ι, Finset.mem_image_of_mem _ hσS1, fun u hu => ?_⟩
      by_cases hex : ∃ a : Fin m1, ι a = u
      · obtain ⟨a, rfl⟩ := hex
        rw [hx_at a] at hu
        exact Finset.mem_image_of_mem ι (hsupp a hu)
      · simp only [xFun, dif_neg hex] at hu
        exact absurd hu (lt_irrefl 0)
    refine ⟨⟨xFun, ⟨hx_nonneg, hx_sum⟩, hx_supp⟩, ?_⟩
    apply Subtype.ext
    funext a
    exact hx_at a

/-! ### Part 6: Hypotheses and Main Reduction Theorem -/

/-- H1: Swapping two vertices of the boundary of the (n+1)-simplex acts as -1 on H_n (n >= 2). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let O := Option (Fin (n + 1))
    let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
    let τ : O ≃ O := Equiv.swap none (some 0)
    let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
    ∀ (rB : C(↥B, ↥B)), (∀ x a, (rB x).1 a = x.1 (τ a)) →
    Hn.map (TopCat.ofHom rB) = (-1 : ℤ) • 𝟙 (Hn.obj (TopCat.of ↥B))

/-- H2: Single-pair simplicial handle slide inside the 1-cell mapping cone MC(W, S_j, f_j). -/
def H2 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ #s ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let F N := Finset (Finset (Fin N))
  let D m0 (S : F m0) (f : Fin m0 → V) (c : Fin r → ℤ) :=
    let R := {x : Fin m0 → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
    (∀ σ ∈ S, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) ∧ σ.image f ∈ W) ∧
    ∃ (ψ : Fin m0 → O → ℝ) (hΨ : C(↥R, ↥B)) (hpf : Fin r → C(↥R, ↥B)),
    (∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective hΨ ∧
    (∀ i x, let q t := ∑ u with f u = some (i, t), x.1 u; (hpf i x).1 = fun | none => 1 - ∑ t, q t | some t => q t) ∧
    ∀ i, Hn.map (TopCat.ofHom (hpf i)) = c i • Hn.map (TopCat.ofHom hΨ)
  ∀ m Sj Sk fj fk cj ck (s : Bool), D m Sj fj cj → D m Sk fk ck →
  let U := V ⊕ Option (Fin m)
  let Lj : Finset (Finset U) := univ.filter fun u => u.Nonempty ∧
    (u ∈ W.image (image inl) ∨ ∃ σ ∈ Sj, u ⊆ insert (inr none) (σ.image fun a => inr (some a)) ∨
    ∃ t, u ⊆ (σ.filter (· ≤ t)).image (fun a => inr (some a)) ∪ (σ.filter (t ≤ ·)).image (inl ∘ fj))
  ∃ m' S' f', D m' S' f' (fun i => ck i + (if s then 1 else -1) * cj i) ∧
  ∀ Q : ∀ N, F N → (Fin N → U) → Prop,
    (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T G1 G2, (∀ σ ∈ T, σ.image G1 ∈ Lj) → (∀ u, G2 (ι u) = G1 u) →
      (Q N1 T G1 ↔ Q N2 (T.image (image ι)) G2)) →
    (∀ {N} T G σ τ, (∀ a ∈ T, a.Nonempty ∧ (∀ b ⊆ a, b.Nonempty → b ∈ T) ∧ a.image G ∈ Lj) →
      σ ∈ T → τ ∈ T → τ ⊂ σ → #σ = #τ + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
      (Q N T G ↔ Q N ((T.erase σ).erase τ) G)) → Q m' S' (inl ∘ f') → Q m Sk (inl ∘ fk)

theorem main : H1 → H2 → OMA.R_mo_361723_R1_H4_R1.H2 := by
  intro h1 h2
  unfold OMA.R_mo_361723_R1_H4_R1.H2
  intro n r hn2
  dsimp only
  intro m A E S f hE hQ
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  let W := wedgeW n r
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  rcases hQ with ⟨hSf0, ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, hpfeq, hdeg⟩
  have hSf : ∀ j', ∀ σ ∈ S j', σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j') ∧ σ.image (f j') ∈ W := by
    intro j' σ hσ
    have h := hSf0 j' σ hσ
    refine ⟨h.1, h.2.1, ?_⟩
    simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2
  rcases hE with ⟨j, k, hjk, s, rfl⟩ | ⟨j, rfl⟩
  · -- Case 1: Handle slide E = transvection j k (±1)
    have hSj : ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W := hSf j
    have hSk : ∀ σ ∈ S k, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S k) ∧ σ.image (f k) ∈ W := hSf k
    obtain ⟨m', S', f', ⟨hS'f0, ψ', hΨ', hpf', hψ'0, hΨ'eq, hΨ'bij, hpf'eq, hdeg'⟩, hchain⟩ :=
      h2 n r hn2 m (S j) (S k) (f j) (f k) (fun i => A i j) (fun i => A i k) s
        ⟨by intro σ hσ; have h := hSj σ hσ; exact ⟨h.1, h.2.1, by simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2⟩,
          ψ j, hΨ j, fun i => hpf i j, hψ0 j, hΨeq j, hΨbij j, fun i => hpfeq i j, fun i => hdeg i j⟩
        ⟨by intro σ hσ; have h := hSk σ hσ; exact ⟨h.1, h.2.1, by simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2⟩,
          ψ k, hΨ k, fun i => hpf i k, hψ0 k, hΨeq k, hΨbij k, fun i => hpfeq i k, fun i => hdeg i k⟩
    have hS'f : ∀ σ ∈ S', σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S') ∧ σ.image f' ∈ W := by
      intro σ hσ; have h := hS'f0 σ hσ
      exact ⟨h.1, h.2.1, by simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2⟩
    let m2 := m + m'
    let ιL : Fin m ↪o Fin m2 :=
      ⟨⟨Fin.castAdd m', Fin.castAdd_injective m m'⟩, by intro a b; exact Iff.rfl⟩
    let ιR : Fin m' ↪o Fin m2 :=
      ⟨⟨Fin.natAdd m, Fin.natAdd_injective m' m⟩,
        by intro a b; change m + a.1 ≤ m + b.1 ↔ a.1 ≤ b.1; omega⟩
    have hιL_val : ∀ u : Fin m, (ιL u).1 = u.1 := fun _ => rfl
    have hιR_val : ∀ u : Fin m', (ιR u).1 = m + u.1 := fun _ => rfl
    let S2 : Fin r → Finset (Finset (Fin m2)) := fun j' =>
      if j' = k then S'.image (image ιR) else (S j').image (image ιL)
    let f2 : Fin r → Fin m2 → V := fun j' u =>
      if j' = k then
        if h : m ≤ u.1 then f' ⟨u.1 - m, by omega⟩ else none
      else
        if h : u.1 < m then f j' ⟨u.1, h⟩ else none
    have hf2_L : ∀ j' : Fin r, j' ≠ k → ∀ u : Fin m, f2 j' (ιL u) = f j' u := by
      intro j' hj' u
      dsimp only [f2]
      rw [if_neg hj', dif_pos (by rw [hιL_val]; exact u.2)]
      exact congrArg (f j') (Fin.ext (hιL_val u))
    have hf2_R : ∀ u : Fin m', f2 k (ιR u) = f' u := by
      intro u
      dsimp only [f2]
      rw [if_pos rfl, dif_pos (by rw [hιR_val]; omega)]
      congr 1; apply Fin.ext; dsimp; rw [hιR_val]; omega
    refine ⟨m2, S2, f2, ⟨?_, ?_⟩, ?_⟩
    · -- S2 and f2 validity
      intro j' σ' hσ'
      by_cases hj' : j' = k
      · subst hj'
        simp only [S2, if_pos rfl] at hσ'
        obtain ⟨σ, hσS', rfl⟩ := Finset.mem_image.mp hσ'
        have hσ := hS'f σ hσS'
        refine ⟨hσ.1.image _, fun τ' hτ' hτ'ne => ?_, ?_⟩
        · simp only [S2, if_pos rfl]
          let τ := σ.filter fun u => ιR u ∈ τ'
          have hτimg : τ.image ιR = τ' := by
            ext x
            simp only [Finset.mem_image, τ, Finset.mem_filter]
            constructor
            · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
            · intro hx
              obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp (hτ' hx)
              exact ⟨u, ⟨huσ, hx⟩, rfl⟩
          have hτne : τ.Nonempty := by
            obtain ⟨x, hx⟩ := hτ'ne
            rw [← hτimg] at hx
            obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx
            exact ⟨u, hu⟩
          exact Finset.mem_image.mpr ⟨τ, hσ.2.1 τ (Finset.filter_subset _ _) hτne, hτimg⟩
        · have himg : (σ.image ιR).image (f2 j') = σ.image f' := by
            ext v
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hf2_R u).symm⟩
            · rintro ⟨u, hu, rfl⟩; exact ⟨ιR u, ⟨u, hu, rfl⟩, hf2_R u⟩
          rw [himg]; simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using hσ.2.2
      · simp only [S2, if_neg hj'] at hσ'
        obtain ⟨σ, hσS, rfl⟩ := Finset.mem_image.mp hσ'
        have hσ := hSf j' σ hσS
        refine ⟨hσ.1.image _, fun τ' hτ' hτ'ne => ?_, ?_⟩
        · simp only [S2, if_neg hj']
          let τ := σ.filter fun u => ιL u ∈ τ'
          have hτimg : τ.image ιL = τ' := by
            ext x
            simp only [Finset.mem_image, τ, Finset.mem_filter]
            constructor
            · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
            · intro hx
              obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp (hτ' hx)
              exact ⟨u, ⟨huσ, hx⟩, rfl⟩
          have hτne : τ.Nonempty := by
            obtain ⟨x, hx⟩ := hτ'ne
            rw [← hτimg] at hx
            obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx
            exact ⟨u, hu⟩
          exact Finset.mem_image.mpr ⟨τ, hσ.2.1 τ (Finset.filter_subset _ _) hτne, hτimg⟩
        · have himg : (σ.image ιL).image (f2 j') = σ.image (f j') := by
            ext v
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hf2_L j' hj' u).symm⟩
            · rintro ⟨u, hu, rfl⟩; exact ⟨ιL u, ⟨u, hu, rfl⟩, hf2_L j' hj' u⟩
          rw [himg]; simpa only [W, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using hσ.2.2
    · -- Homology degree condition for A * transvection j k (±1)
      let R2 (j' : Fin r) :=
        {x : Fin m2 → ℝ | x ∈ stdSimplex ℝ (Fin m2) ∧ ∃ σ ∈ S2 j', ∀ u, 0 < x u → u ∈ σ}
      let Rorig (j' : Fin r) :=
        {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j', ∀ u, 0 < x u → u ∈ σ}
      let R' :=
        {x : Fin m' → ℝ | x ∈ stdSimplex ℝ (Fin m') ∧ ∃ σ ∈ S', ∀ u, 0 < x u → u ∈ σ}
      have hresL : ∀ j' : Fin r, j' ≠ k →
          ∃ (res : C(↥(R2 j'), ↥(Rorig j'))), Bijective res ∧
            (∀ x u, (res x).1 u = x.1 (ιL u)) ∧
            (∀ (x : ↥(R2 j')) (u : Fin m2), (∀ a : Fin m, ιL a ≠ u) → x.1 u = 0) := by
        intro j' hj'
        have hR2eq : R2 j' = {x : Fin m2 → ℝ | x ∈ stdSimplex ℝ (Fin m2) ∧
            ∃ σ ∈ (S j').image (image ιL), ∀ u, 0 < x u → u ∈ σ} := by
          dsimp only [R2, S2]; rw [if_neg hj']
        rw [hR2eq]
        exact R_embed_hom ιL (S j')
      have hresR : ∃ (res : C(↥(R2 k), ↥R')), Bijective res ∧
          (∀ x u, (res x).1 u = x.1 (ιR u)) ∧
          (∀ (x : ↥(R2 k)) (u : Fin m2), (∀ a : Fin m', ιR a ≠ u) → x.1 u = 0) := by
        have hR2eq : R2 k = {x : Fin m2 → ℝ | x ∈ stdSimplex ℝ (Fin m2) ∧
            ∃ σ ∈ S'.image (image ιR), ∀ u, 0 < x u → u ∈ σ} := by
          dsimp only [R2, S2]; rw [if_pos rfl]
        rw [hR2eq]
        exact R_embed_hom ιR S'
      choose resR hresR_bij hresR_eq hresR_zero using hresR
      let resL (j' : Fin r) (hj' : j' ≠ k) : C(↥(R2 j'), ↥(Rorig j')) :=
        Classical.choose (hresL j' hj')
      have hresL_spec : ∀ j' (hj' : j' ≠ k), Bijective (resL j' hj') ∧
          (∀ x u, (resL j' hj' x).1 u = x.1 (ιL u)) ∧
          (∀ (x : ↥(R2 j')) (u : Fin m2), (∀ a : Fin m, ιL a ≠ u) → x.1 u = 0) :=
        fun j' hj' => Classical.choose_spec (hresL j' hj')
      let ψ2 : Fin r → Fin m2 → O → ℝ := fun j' u a =>
        if j' = k then
          if h : m ≤ u.1 then ψ' ⟨u.1 - m, by omega⟩ a else 0
        else
          if h : u.1 < m then ψ j' ⟨u.1, h⟩ a else 0
      let hΨ2 : ∀ j' : Fin r, C(↥(R2 j'), ↥B) := fun j' =>
        if h : j' = k then h ▸ (hΨ'.comp resR) else (hΨ j').comp (resL j' h)
      let hpf2 : ∀ i j' : Fin r, C(↥(R2 j'), ↥B) := fun i j' =>
        if h : j' = k then h ▸ ((hpf' i).comp resR) else (hpf i j').comp (resL j' h)
      refine ⟨ψ2, hΨ2, hpf2, ?_, ?_, ?_, ?_, ?_⟩
      · intro j' σ' hσ'
        by_cases hj' : j' = k
        · subst hj'
          simp only [S2, if_pos rfl] at hσ'
          obtain ⟨σ, hσS', rfl⟩ := Finset.mem_image.mp hσ'
          obtain ⟨a, ha⟩ := hψ'0 σ hσS'
          refine ⟨a, fun u hu => ?_⟩
          obtain ⟨b, hbσ, rfl⟩ := Finset.mem_image.mp hu
          dsimp only [ψ2]
          rw [if_pos rfl, dif_pos (by rw [hιR_val]; omega)]
          have heq : (⟨(ιR b).1 - m, by rw [hιR_val]; omega⟩ : Fin m') = b :=
            Fin.ext (by dsimp; rw [hιR_val]; omega)
          rw [heq]; exact ha b hbσ
        · simp only [S2, if_neg hj'] at hσ'
          obtain ⟨σ, hσS, rfl⟩ := Finset.mem_image.mp hσ'
          obtain ⟨a, ha⟩ := hψ0 j' σ hσS
          refine ⟨a, fun u hu => ?_⟩
          obtain ⟨b, hbσ, rfl⟩ := Finset.mem_image.mp hu
          dsimp only [ψ2]
          rw [if_neg hj', dif_pos (by rw [hιL_val]; exact b.2)]
          have heq : (⟨(ιL b).1, by rw [hιL_val]; exact b.2⟩ : Fin m) = b := Fin.ext (hιL_val b)
          rw [heq]; exact ha b hbσ
      · intro j' x a
        by_cases hj' : j' = k
        · subst hj'
          simp only [hΨ2, dif_pos rfl, ContinuousMap.comp_apply]
          rw [hΨ'eq (resR x) a]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ιR : Fin m' → Fin m2)))]
          · rw [Finset.sum_image (fun u1 _ u2 _ h => ιR.injective h)]
            apply Finset.sum_congr rfl
            intro b _
            rw [hresR_eq x b]
            dsimp only [ψ2]
            rw [if_pos rfl, dif_pos (by rw [hιR_val]; omega)]
            have heq : (⟨(ιR b).1 - m, by rw [hιR_val]; omega⟩ : Fin m') = b :=
              Fin.ext (by dsimp; rw [hιR_val]; omega)
            rw [heq]
          · intro u _ hu
            have hz : x.1 u = 0 := hresR_zero x u fun b hb => hu (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
            rw [hz, zero_mul]
        · simp only [hΨ2, dif_neg hj', ContinuousMap.comp_apply]
          rw [hΨeq j' (resL j' hj' x) a]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ιL : Fin m → Fin m2)))]
          · rw [Finset.sum_image (fun u1 _ u2 _ h => ιL.injective h)]
            apply Finset.sum_congr rfl
            intro b _
            rw [(hresL_spec j' hj').2.1 x b]
            dsimp only [ψ2]
            rw [if_neg hj', dif_pos (by rw [hιL_val]; exact b.2)]
            have heq : (⟨(ιL b).1, by rw [hιL_val]; exact b.2⟩ : Fin m) = b := Fin.ext (hιL_val b)
            rw [heq]
          · intro u _ hu
            have hz : x.1 u = 0 := (hresL_spec j' hj').2.2 x u fun b hb =>
              hu (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
            rw [hz, zero_mul]
      · intro j'
        by_cases hj' : j' = k
        · subst hj'
          simp only [hΨ2, dif_pos rfl]
          exact hΨ'bij.comp hresR_bij
        · simp only [hΨ2, dif_neg hj']
          exact (hΨbij j').comp (hresL_spec j' hj').1
      · intro i j' x
        by_cases hj' : j' = k
        · subst hj'
          simp only [hpf2, dif_pos rfl, ContinuousMap.comp_apply]
          rw [hpf'eq i (resR x)]
          have hqeq : ∀ t : Fin (n + 1),
              (∑ u with f' u = some (i, t), (resR x).1 u) =
              ∑ u with f2 j' u = some (i, t), x.1 u := by
            intro t
            symm
            rw [← Finset.sum_subset (s₁ := (Finset.univ.filter fun u : Fin m' => f' u = some (i, t)).image ιR)]
            · rw [Finset.sum_image (fun u1 _ u2 _ h => ιR.injective h)]
              apply Finset.sum_congr rfl
              intro b _; exact (hresR_eq x b).symm
            · intro u hu
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
              rw [Finset.mem_filter] at hb ⊢
              exact ⟨Finset.mem_univ _, by rw [hf2_R b]; exact hb.2⟩
            · intro u hu hnot
              refine hresR_zero x u fun b hb => ?_
              subst hb
              apply hnot
              refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              rw [← hf2_R b]; exact (Finset.mem_filter.mp hu).2
          funext a
          cases a with
          | none => simp only [hqeq]
          | some t => simp only [hqeq]
        · simp only [hpf2, dif_neg hj', ContinuousMap.comp_apply]
          rw [hpfeq i j' (resL j' hj' x)]
          have hqeq : ∀ t : Fin (n + 1),
              (∑ u with f j' u = some (i, t), (resL j' hj' x).1 u) =
              ∑ u with f2 j' u = some (i, t), x.1 u := by
            intro t
            symm
            rw [← Finset.sum_subset (s₁ := (Finset.univ.filter fun u : Fin m => f j' u = some (i, t)).image ιL)]
            · rw [Finset.sum_image (fun u1 _ u2 _ h => ιL.injective h)]
              apply Finset.sum_congr rfl
              intro b _; exact ((hresL_spec j' hj').2.1 x b).symm
            · intro u hu
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
              rw [Finset.mem_filter] at hb ⊢
              exact ⟨Finset.mem_univ _, by rw [hf2_L j' hj' b]; exact hb.2⟩
            · intro u hu hnot
              refine (hresL_spec j' hj').2.2 x u fun b hb => ?_
              subst hb
              apply hnot
              refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              rw [← hf2_L j' hj' b]; exact (Finset.mem_filter.mp hu).2
          funext a
          cases a with
          | none => simp only [hqeq]
          | some t => simp only [hqeq]
      · intro i j'
        rw [mul_transvection_entry A hjk]
        by_cases hj' : j' = k
        · subst hj'
          rw [if_pos rfl]
          simp only [hpf2, hΨ2, dif_pos rfl]
          have hcomp1 : TopCat.ofHom ((hpf' i).comp resR) =
              TopCat.ofHom resR ≫ TopCat.ofHom (hpf' i) := rfl
          have hcomp2 : TopCat.ofHom (hΨ'.comp resR) =
              TopCat.ofHom resR ≫ TopCat.ofHom hΨ' := rfl
          rw [hcomp1, hcomp2, Functor.map_comp, Functor.map_comp, hdeg' i,
            Preadditive.comp_zsmul]
        · rw [if_neg hj']
          simp only [hpf2, hΨ2, dif_neg hj']
          have hcomp1 : TopCat.ofHom ((hpf i j').comp (resL j' hj')) =
              TopCat.ofHom (resL j' hj') ≫ TopCat.ofHom (hpf i j') := rfl
          have hcomp2 : TopCat.ofHom ((hΨ j').comp (resL j' hj')) =
              TopCat.ofHom (resL j' hj') ≫ TopCat.ofHom (hΨ j') := rfl
          rw [hcomp1, hcomp2, Functor.map_comp, Functor.map_comp, hdeg i j',
            Preadditive.comp_zsmul]
    · -- Simple-homotopy equivalence P (K m2 S2 f2) → P (K m S f)
      intro P hiso hcol hPK2
      let L_k := KWithout n r m S f k
      have hLk_simp : IsSimpComplex L_k := isSimpComplex_KWithout n r m S f k
      let emb_j : V ⊕ Option (Fin m) → BaseV n r ⊕ {j' : Fin r // j' ≠ k} × Option (Fin m) := fun
        | inl v => inl v
        | inr o => inr (⟨j, hjk⟩, o)
      have hemb_map : ∀ u, u ∈ MC (wedgeW n r) (S j) (f j) → u.image emb_j ∈ L_k := by
        intro u hu
        rw [mem_MC] at hu
        simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hu.1.image emb_j, ?_⟩
        rcases hu.2 with hW | ⟨σ, hσ, hcone | ⟨t, hcyl⟩⟩
        · left
          obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
          refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
          ext x; simp [Finset.mem_image, emb_j]
        · right
          refine ⟨⟨j, hjk⟩, σ, hσ, Or.inl ?_⟩
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
          · exact Finset.mem_insert_self _ _
          · obtain ⟨a, haσ, rfl⟩ := Finset.mem_image.mp hx2
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, haσ, rfl⟩)
        · right
          refine ⟨⟨j, hjk⟩, σ, hσ, Or.inr ⟨t, ?_⟩⟩
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      -- First: K m2 S2 f2 is face-poset isomorphic to MC L_k S' (inl ∘ f')
      have hPMC' : P (MC L_k S' (inl ∘ f')) := by
        let φ2 : ((BaseV n r ⊕ {j' : Fin r // j' ≠ k} × Option (Fin m)) ⊕ Option (Fin m')) →
            (BaseV n r ⊕ Fin r × Option (Fin m2)) := fun
          | inl (inl v) => inl v
          | inl (inr (j', none)) => inr (j'.1, none)
          | inl (inr (j', some u)) => inr (j'.1, some (ιL u))
          | inr none => inr (k, none)
          | inr (some u) => inr (k, some (ιR u))
        have hφ2 : Function.Injective φ2 := by
          intro a b hab
          rcases a with (v1 | ⟨⟨j1, hj1⟩, (_ | u1)⟩) | (_ | u1) <;>
            rcases b with (v2 | ⟨⟨j2, hj2⟩, (_ | u2)⟩) | (_ | u2) <;>
            simp [φ2] at hab ⊢ <;>
            first
            | exact hab
            | exact Subtype.ext hab
            | exact ⟨Subtype.ext hab.1, hab.2⟩
            | exact absurd hab hj1
            | exact absurd hab.1 hj1
            | exact absurd hab.symm hj2
            | exact absurd hab.1.symm hj2
        have hmap2 : ∀ s, s ∈ MC L_k S' (inl ∘ f') → s.image φ2 ∈ KModel n r m2 S2 f2 := by
          intro s hs
          rw [mem_MC] at hs
          simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hs.1.image φ2, ?_⟩
          rcases hs.2 with hLin | ⟨σ, hσ, hcone | ⟨t, hcyl⟩⟩
          · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hLin
            simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
            rcases hs'.2 with hW | ⟨⟨j', hj'⟩, σ, hσ, hcone | ⟨t, hcyl⟩⟩
            · left
              obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hW
              refine Finset.mem_image.mpr ⟨w, hwW, ?_⟩
              ext x; simp [Finset.mem_image, φ2]
            · right
              refine ⟨j', σ.image ιL, ?_, Or.inl ?_⟩
              · simp only [S2, if_neg hj']; exact Finset.mem_image_of_mem _ hσ
              · intro y hy
                obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
                rcases Finset.mem_insert.mp (hcone hz) with rfl | hz2
                · exact Finset.mem_insert_self _ _
                · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hz2
                  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ιL u, Finset.mem_image_of_mem ιL huσ, rfl⟩)
            · right
              refine ⟨j', σ.image ιL, ?_, Or.inr ⟨ιL t, ?_⟩⟩
              · simp only [S2, if_neg hj']; exact Finset.mem_image_of_mem _ hσ
              · intro y hy
                obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
                obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
                rcases Finset.mem_union.mp (hcyl hz) with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have hu' := Finset.mem_filter.mp hu
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨ιL u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ιL hu'.1, ιL.map_rel_iff.mpr hu'.2⟩, rfl⟩)
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have hu' := Finset.mem_filter.mp hu
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨ιL u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ιL hu'.1, ιL.map_rel_iff.mpr hu'.2⟩, ?_⟩)
                  simp [φ2, hf2_L j' hj' u]
          · right
            refine ⟨k, σ.image ιR, ?_, Or.inl ?_⟩
            · simp only [S2, if_pos rfl]; exact Finset.mem_image_of_mem _ hσ
            · intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
              · exact Finset.mem_insert_self _ _
              · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hx2
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ιR u, Finset.mem_image_of_mem ιR huσ, rfl⟩)
          · right
            refine ⟨k, σ.image ιR, ?_, Or.inr ⟨ιR t, ?_⟩⟩
            · simp only [S2, if_pos rfl]; exact Finset.mem_image_of_mem _ hσ
            · intro y hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
              · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                have hu' := Finset.mem_filter.mp hu
                exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨ιR u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ιR hu'.1, ιR.map_rel_iff.mpr hu'.2⟩, rfl⟩)
              · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                have hu' := Finset.mem_filter.mp hu
                refine Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨ιR u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ιR hu'.1, ιR.map_rel_iff.mpr hu'.2⟩, ?_⟩)
                simp [φ2, hf2_R u]
        have hsurj2 : ∀ t ∈ KModel n r m2 S2 f2, ∃ s ∈ MC L_k S' (inl ∘ f'), s.image φ2 = t := by
          intro t ht
          simp only [KModel, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hrange : ∀ y ∈ t, ∃ x, φ2 x = y := by
            intro y hy
            rcases ht.2 with hW | ⟨j', σ', hσ', hcone | ⟨t', hcyl⟩⟩
            · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
              exact ⟨inl (inl v), rfl⟩
            · by_cases hj' : j' = k
              · subst hj'
                simp only [S2, if_pos rfl] at hσ'
                obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
                rcases Finset.mem_insert.mp (hcone hy) with rfl | hy2
                · exact ⟨inr none, rfl⟩
                · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy2
                  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
                  exact ⟨inr (some u), rfl⟩
              · simp only [S2, if_neg hj'] at hσ'
                obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
                rcases Finset.mem_insert.mp (hcone hy) with rfl | hy2
                · exact ⟨inl (inr (⟨j', hj'⟩, none)), rfl⟩
                · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy2
                  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
                  exact ⟨inl (inr (⟨j', hj'⟩, some u)), rfl⟩
            · by_cases hj' : j' = k
              · subst hj'
                simp only [S2, if_pos rfl] at hσ'
                obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
                rcases Finset.mem_union.mp (hcyl hy) with h1 | h2
                · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
                  exact ⟨inr (some u), rfl⟩
                · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp h2
                  exact ⟨inl (inl (f2 j' u')), rfl⟩
              · simp only [S2, if_neg hj'] at hσ'
                obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hσ'
                rcases Finset.mem_union.mp (hcyl hy) with h1 | h2
                · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
                  exact ⟨inl (inr (⟨j', hj'⟩, some u)), rfl⟩
                · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp h2
                  exact ⟨inl (inl (f2 j' u')), rfl⟩
          let s := univ.filter fun x => φ2 x ∈ t
          have hs_img : s.image φ2 = t := by
            ext y
            simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hy; obtain ⟨x, rfl⟩ := hrange y hy; exact ⟨x, hy, rfl⟩
          have hsne : s.Nonempty := by
            obtain ⟨y, hy⟩ := ht.1; obtain ⟨x, rfl⟩ := hrange y hy
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
          refine ⟨s, ?_, hs_img⟩
          rw [mem_MC]
          refine ⟨hsne, ?_⟩
          rcases ht.2 with hW | ⟨j', σ', hσ', hcone | ⟨t', hcyl⟩⟩
          · left
            obtain ⟨w, hwW, hw⟩ := Finset.mem_image.mp hW
            refine Finset.mem_image.mpr ⟨w.image inl, ?_, ?_⟩
            · simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(isSimpComplex_wedgeW n r w hwW).1.image inl, Or.inl (Finset.mem_image_of_mem _ hwW)⟩
            · ext x
              simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and, ← hw]
              constructor
              · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
              · rintro ⟨v, hv, hvx⟩
                have : x = inl (inl v) := hφ2 (by simpa [φ2] using hvx.symm)
                rw [this]; exact ⟨inl v, ⟨v, hv, rfl⟩, rfl⟩
          · by_cases hj' : j' = k
            · subst hj'
              simp only [S2, if_pos rfl] at hσ'
              obtain ⟨σ, hσS', rfl⟩ := Finset.mem_image.mp hσ'
              right
              refine ⟨σ, hσS', Or.inl ?_⟩
              intro x hx
              have hφx : φ2 x ∈ t := (Finset.mem_filter.mp hx).2
              rcases Finset.mem_insert.mp (hcone hφx) with h | h
              · have : x = inr none := hφ2 (by simpa [φ2] using h)
                rw [this]; exact Finset.mem_insert_self _ _
              · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
                obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu'
                have : x = inr (some u) := hφ2 (by simpa [φ2] using hu'eq.symm)
                rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
            · simp only [S2, if_neg hj'] at hσ'
              obtain ⟨σ, hσS, rfl⟩ := Finset.mem_image.mp hσ'
              left
              let s' := univ.filter fun z => inl z ∈ s
              have hs'img : s'.image inl = s := by
                ext x
                simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨z, hz, rfl⟩; exact hz
                · intro hx
                  have hφx : φ2 x ∈ t := (Finset.mem_filter.mp hx).2
                  rcases Finset.mem_insert.mp (hcone hφx) with h | h
                  · have : x = inl (inr (⟨j', hj'⟩, none)) := hφ2 (by simpa [φ2] using h)
                    exact ⟨inr (⟨j', hj'⟩, none), this ▸ hx, this.symm⟩
                  · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
                    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu'
                    have : x = inl (inr (⟨j', hj'⟩, some u)) := hφ2 (by simpa [φ2] using hu'eq.symm)
                    exact ⟨inr (⟨j', hj'⟩, some u), this ▸ hx, this.symm⟩
              refine Finset.mem_image.mpr ⟨s', ?_, hs'img⟩
              simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, Or.inr ⟨⟨j', hj'⟩, σ, hσS, Or.inl ?_⟩⟩
              · obtain ⟨x, hx⟩ := hsne; rw [← hs'img] at hx
                obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hx; exact ⟨z, hz⟩
              · intro z hz
                have hφz : φ2 (inl z) ∈ t := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
                rcases Finset.mem_insert.mp (hcone hφz) with h | h
                · have : z = inr (⟨j', hj'⟩, none) := inl.inj (hφ2 (by simpa [φ2] using h))
                  rw [this]; exact Finset.mem_insert_self _ _
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu'
                  have : z = inr (⟨j', hj'⟩, some u) := inl.inj (hφ2 (by simpa [φ2] using hu'eq.symm))
                  rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huσ)
          · by_cases hj' : j' = k
            · subst hj'
              simp only [S2, if_pos rfl] at hσ'
              obtain ⟨σ, hσS', rfl⟩ := Finset.mem_image.mp hσ'
              let lo := σ.filter fun u => ιR u ≤ t'
              by_cases hlo : lo.Nonempty
              · right
                let k' := lo.max' hlo
                have hk'le : ιR k' ≤ t' := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
                refine ⟨σ, hσS', Or.inr ⟨k', ?_⟩⟩
                intro x hx
                have hφx : φ2 x ∈ t := (Finset.mem_filter.mp hx).2
                rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
                  have hu'' := Finset.mem_filter.mp hu'
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
                  have : x = inr (some u) := hφ2 (by simpa [φ2] using hu'eq.symm)
                  rw [this]
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨u, Finset.mem_filter.mpr ⟨huσ, Finset.le_max' lo u (Finset.mem_filter.mpr ⟨huσ, hu''.2⟩)⟩, rfl⟩)
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
                  have hu'' := Finset.mem_filter.mp hu'
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
                  have : x = inl (inl (f' u)) := hφ2 (by simpa [φ2, hf2_R u] using hu'eq.symm)
                  rw [this]
                  have hk'u : k' ≤ u := ιR.map_rel_iff.mp (le_trans hk'le hu''.2)
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huσ, hk'u⟩, rfl⟩)
              · left
                rw [Finset.not_nonempty_iff_eq_empty] at hlo
                have hwL : (σ.image f').image inl ∈ L_k := by
                  simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨((hS'f σ hσS').1.image f').image inl, Or.inl (Finset.mem_image_of_mem _ (hS'f σ hσS').2.2)⟩
                refine image_inl_of_subset_image hLk_simp hwL hsne ?_
                intro x hx
                have hφx : φ2 x ∈ t := (Finset.mem_filter.mp hx).2
                rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
                · exfalso
                  obtain ⟨u', hu', _⟩ := Finset.mem_image.mp h1
                  have hu'' := Finset.mem_filter.mp hu'
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
                  have : u ∈ lo := Finset.mem_filter.mpr ⟨huσ, hu''.2⟩
                  rw [hlo] at this; simp at this
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
                  have : x = inl (inl (f' u)) := hφ2 (by simpa [φ2, hf2_R u] using hu'eq.symm)
                  rw [this]
                  exact Finset.mem_image.mpr ⟨inl (f' u), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f' huσ), rfl⟩
            · simp only [S2, if_neg hj'] at hσ'
              obtain ⟨σ, hσS, rfl⟩ := Finset.mem_image.mp hσ'
              left
              let s' := univ.filter fun z => inl z ∈ s
              have hs'img : s'.image inl = s := by
                ext x
                simp only [Finset.mem_image, s', Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨z, hz, rfl⟩; exact hz
                · intro hx
                  have hφx : φ2 x ∈ t := (Finset.mem_filter.mp hx).2
                  rcases Finset.mem_union.mp (hcyl hφx) with h1 | h2
                  · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
                    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
                    have : x = inl (inr (⟨j', hj'⟩, some u)) := hφ2 (by simpa [φ2] using hu'eq.symm)
                    exact ⟨inr (⟨j', hj'⟩, some u), this ▸ hx, this.symm⟩
                  · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
                    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
                    have : x = inl (inl (f j' u)) := hφ2 (by simpa [φ2, hf2_L j' hj' u] using hu'eq.symm)
                    exact ⟨inl (f j' u), this ▸ hx, this.symm⟩
              refine Finset.mem_image.mpr ⟨s', ?_, hs'img⟩
              have hs'ne : s'.Nonempty := by
                obtain ⟨x, hx⟩ := hsne; rw [← hs'img] at hx
                obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hx; exact ⟨z, hz⟩
              let lo := σ.filter fun u => ιL u ≤ t'
              by_cases hlo : lo.Nonempty
              · let k' := lo.max' hlo
                have hk'le : ιL k' ≤ t' := (Finset.mem_filter.mp (Finset.max'_mem lo hlo)).2
                simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hs'ne, Or.inr ⟨⟨j', hj'⟩, σ, hσS, Or.inr ⟨k', ?_⟩⟩⟩
                intro z hz
                have hφz : φ2 (inl z) ∈ t := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
                rcases Finset.mem_union.mp (hcyl hφz) with h1 | h2
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h1
                  have hu'' := Finset.mem_filter.mp hu'
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
                  have : z = inr (⟨j', hj'⟩, some u) := inl.inj (hφ2 (by simpa [φ2] using hu'eq.symm))
                  rw [this]
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨u, Finset.mem_filter.mpr ⟨huσ, Finset.le_max' lo u (Finset.mem_filter.mpr ⟨huσ, hu''.2⟩)⟩, rfl⟩)
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
                  have hu'' := Finset.mem_filter.mp hu'
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
                  have : z = inl (f j' u) := inl.inj (hφ2 (by simpa [φ2, hf2_L j' hj' u] using hu'eq.symm))
                  rw [this]
                  have hk'u : k' ≤ u := ιL.map_rel_iff.mp (le_trans hk'le hu''.2)
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huσ, hk'u⟩, rfl⟩)
              · rw [Finset.not_nonempty_iff_eq_empty] at hlo
                simp only [L_k, KWithout, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hs'ne, Or.inl (image_inl_of_subset_image (isSimpComplex_wedgeW n r)
                  (hSf j' σ hσS).2.2 hs'ne ?_)⟩
                intro z hz
                have hφz : φ2 (inl z) ∈ t := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
                rcases Finset.mem_union.mp (hcyl hφz) with h1 | h2
                · exfalso
                  obtain ⟨u', hu', _⟩ := Finset.mem_image.mp h1
                  have hu'' := Finset.mem_filter.mp hu'
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hu''.1
                  have : u ∈ lo := Finset.mem_filter.mpr ⟨huσ, hu''.2⟩
                  rw [hlo] at this; simp at this
                · obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp h2
                  obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
                  have : z = inl (f j' u) := inl.inj (hφ2 (by simpa [φ2, hf2_L j' hj' u] using hu'eq.symm))
                  rw [this]
                  exact Finset.mem_image.mpr ⟨f j' u, Finset.mem_image_of_mem _ huσ, rfl⟩
        obtain ⟨e, he⟩ := facePoset_iso_of_inj φ2 hφ2 hmap2 hsurj2
        exact hiso e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)
          (by convert hPK2 using 1; ext s; simp only [KModel, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image])
      -- Apply the handle-slide chain from H2 using Q N T F := P (MC L_k T (emb_j ∘ F))
      have hPMCk : P (MC L_k (S k) (inl ∘ f k)) := by
        have hres := hchain (fun N T F => P (MC L_k T (emb_j ∘ F)))
          (fun {N1 N2} ι T F1 F2 hFL hF12 =>
            mc_embed_iff hLk_simp ι T (emb_j ∘ F1) (emb_j ∘ F2)
              (fun ρ hρ => by
                rw [← Finset.image_image]
                have hmem := hFL ρ hρ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                refine hemb_map _ ((mem_MC).mpr ⟨hmem.1, ?_⟩)
                rcases hmem.2 with hW | ⟨σ', hσ', h1 | ⟨t', h2⟩⟩
                · left; obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hW
                  exact Finset.mem_image.mpr ⟨w, by simpa only [wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using hw, hw_eq⟩
                · exact Or.inr ⟨σ', hσ', Or.inl h1⟩
                · exact Or.inr ⟨σ', hσ', Or.inr ⟨t', h2⟩⟩)
              (fun u => congrArg emb_j (hF12 u)) P hiso)
          (fun {N} T F σ τ hTF hσ hτ hτσ hcard hfree =>
            mc_collapse_step hLk_simp
              (fun s hs => ⟨(hTF s hs).1, (hTF s hs).2.1⟩)
              (fun ρ hρ => by
                rw [← Finset.image_image]
                have hmem := (hTF ρ hρ).2.2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                refine hemb_map _ ((mem_MC).mpr ⟨hmem.1, ?_⟩)
                rcases hmem.2 with hW | ⟨σ', hσ', h1 | ⟨t', h2⟩⟩
                · left; obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hW
                  exact Finset.mem_image.mpr ⟨w, by simpa only [wedgeW, Finset.mem_filter, Finset.mem_univ, true_and] using hw, hw_eq⟩
                · exact Or.inr ⟨σ', hσ', Or.inl h1⟩
                · exact Or.inr ⟨σ', hσ', Or.inr ⟨t', h2⟩⟩)
              hσ hτ hτσ hcard hfree
              (P (Z := (BaseV n r ⊕ {j' : Fin r // j' ≠ k} × Option (Fin m)) ⊕ Option (Fin N)))
              (fun a b hC ha hb hba hcard' hfree' => by
                convert hcol a b hC ha hb hba hcard' hfree'))
        have heq1 : emb_j ∘ (inl ∘ f') = (inl ∘ f' : Fin m' → _) := rfl
        have heq2 : emb_j ∘ (inl ∘ f k) = (inl ∘ f k : Fin m → _) := rfl
        rw [heq1, heq2] at hres
        exact hres hPMC'
      convert (KModel_iff_MC_KWithout n r m S f k P hiso).mpr hPMCk using 1
      ext s
      simp only [KModel, wedgeW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  · -- Case 2: Column sign flip E = diagonal (update 1 j (-1))
    let τ : O ≃ O := Equiv.swap none (some 0)
    let rB : C(↥B, ↥B) :=
      ⟨fun x => ⟨fun a => x.1 (τ a), by
        refine ⟨⟨fun a => x.2.1.1 (τ a), ?_⟩, ?_⟩
        · rw [Equiv.sum_comp τ x.1]; exact x.2.1.2
        · obtain ⟨a, ha⟩ := x.2.2; exact ⟨τ.symm a, by simp [ha]⟩⟩, by
        refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
        exact (continuous_apply (τ a)).comp continuous_subtype_val⟩
    have hrB_hom : Hn.map (TopCat.ofHom rB) = (-1 : ℤ) • 𝟙 (Hn.obj (TopCat.of ↥B)) := h1 n hn2 rB (fun _ _ => rfl)
    have hrB_bij : Bijective rB := by
      refine ⟨fun x y h => ?_, fun y => ⟨rB y, ?_⟩⟩
      · apply Subtype.ext; funext a
        have := congrFun (congrArg Subtype.val h) (τ.symm a)
        simpa [rB] using this
      · apply Subtype.ext; funext a
        simp [rB, τ]
    let ψ2 : Fin r → Fin m → O → ℝ := fun j' u a => if j' = j then ψ j u (τ a) else ψ j' u a
    let hΨ2 : ∀ j' : Fin r, C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j', ∀ u, 0 < x u → u ∈ σ}, ↥B) :=
      fun j' => if h : j' = j then h ▸ (rB.comp (hΨ j)) else hΨ j'
    refine ⟨m, S, f, ⟨hSf0, ψ2, hΨ2, hpf, ?_, ?_, ?_, hpfeq, ?_⟩, fun _ _ _ h => h⟩
    · intro j' σ hσ
      by_cases hj' : j' = j
      · subst hj'
        obtain ⟨a, ha⟩ := hψ0 j' σ hσ
        refine ⟨τ.symm a, fun u hu => ?_⟩
        simp [ψ2, ha u hu]
      · obtain ⟨a, ha⟩ := hψ0 j' σ hσ
        exact ⟨a, fun u hu => by simp [ψ2, hj', ha u hu]⟩
    · intro j' x a
      by_cases hj' : j' = j
      · subst hj'
        simp only [hΨ2, dif_pos rfl, ContinuousMap.comp_apply, rB, ψ2, if_pos rfl]
        exact hΨeq j' x (τ a)
      · simp only [hΨ2, dif_neg hj', ψ2, if_neg hj']
        exact hΨeq j' x a
    · intro j'
      by_cases hj' : j' = j
      · subst hj'
        simp only [hΨ2, dif_pos rfl]
        exact hrB_bij.comp (hΨbij j')
      · simp only [hΨ2, dif_neg hj']
        exact hΨbij j'
    · intro i j'
      rw [mul_negCol_entry A j]
      by_cases hj' : j' = j
      · subst hj'
        rw [if_pos rfl]
        simp only [hΨ2, dif_pos rfl]
        have hcomp : TopCat.ofHom (rB.comp (hΨ j')) =
            TopCat.ofHom (hΨ j') ≫ TopCat.ofHom rB := rfl
        rw [hcomp, Functor.map_comp, hrB_hom, Preadditive.comp_zsmul, Category.comp_id,
          smul_smul]
        have hsign : (-A i j') * (-1 : ℤ) = A i j' := by ring
        rw [hsign]
        exact hdeg i j'
      · rw [if_neg hj']
        simp only [hΨ2, dif_neg hj']
        exact hdeg i j'

end OMA.R_mo_361723_R1_H4_R1_H2_R1
