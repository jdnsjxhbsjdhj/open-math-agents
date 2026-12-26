import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4.R1.H1.R2.H1.R1.H1 (initial conversion of a contractible
finite simplicial complex F to a (1, D)-layered simplicial CW tower with D >= 3).

This reduction proves the complete spanning-tree and quotient-contraction half directly in Lean:
1. Connectedness of the 1-skeleton of F from ContractibleSpace |F| and construction of a rooted
   spanning tree order vTree : Fin k0 ≃ V0 with parent pointers parent i < i.
2. Explicit 3-edge subdivision Sub1 of F_1 placing the subdivided spanning tree T' as the initial
   segment {0, ..., 3*k0 - 3} in BFS order, so that every vertex y > 0 has at most one smaller
   neighbor in T', and quotienting T' to a single basepoint gives W(1, r) exactly.
3. Link-Condition edge contraction theorem via two applications of batch_collapse.
4. For any collar-subdivided tower (M_Sub, SubF) built over Sub1, construction of the quotient
   (1, D)-CW tower X j = SubF j / T' with X 1 ≅ W(1, r), matching Ks(X j, S_j, q_j) at every
   stage 1 <= j < D, and full proof of P (X D) -> P (SubF D) by contracting T' in BFS order.

The remaining two orthogonal hypotheses isolate the construction and simple-homotopy invariance of
the collar-subdivided tower SubF:
- H1: Construction of the collar-subdivided tower (M_Sub, SubF) over any 3-edge 1-skeleton
      subdivision Sub1 together with PL sphere bijections hPsi : |∂Sub(σ)| -> ∂Δ^{j+1}.
- H2: Simple-homotopy equivalence P (SubF D) -> P F for any collar-subdivided tower of F
      (collar contractions to the subdivided barycentric complex Sd'(F) + stellar subdivisions).
-/

open Finset Sum Function

namespace OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1

open Classical

/-! Part 1: Simple-homotopy combinatorial toolkit -/

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private lemma facePoset_iso_of_inj {Z Y : Type} [DecidableEq Z] [DecidableEq Y]
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (φ : Z → Y) (hφ : Function.Injective φ)
    (hmap : ∀ s ∈ C, s.image φ ∈ D) (hsurj : ∀ t ∈ D, ∃ s ∈ C, s.image φ = t) :
    ∃ e : {s : Finset Z // s ∈ C} ≃ {t : Finset Y // t ∈ D},
      ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := by
  have hinj : Function.Injective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    intro a b hab
    apply Subtype.ext
    exact Finset.image_injective hφ (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  refine ⟨e, fun a b => ?_⟩
  change a.1 ⊆ b.1 ↔ a.1.image φ ⊆ b.1.image φ
  exact (Finset.image_subset_image_iff hφ).symm

private lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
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
          rcases Finset.mem_insert.mp (hτρ.1 ha) with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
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
          rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem ha) with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_of_mem ha) with rfl | hat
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

private def mergeVert {Z : Type} [DecidableEq Z] (u v : Z) : Z → Z :=
  fun x => if x = v then u else x

private noncomputable def contractEdge {Z : Type} [DecidableEq Z]
    (K : Finset (Finset Z)) (u v : Z) : Finset (Finset Z) :=
  K.image (Finset.image (mergeVert u v))

private lemma isSimpComplex_contractEdge {Z : Type} [DecidableEq Z] {K : Finset (Finset Z)}
    (hK : IsSimpComplex K) (u v : Z) : IsSimpComplex (contractEdge K u v) := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
  refine ⟨(hK s0 hs0).1.image _, fun t hts ht => ?_⟩
  let t0 := s0.filter fun x => mergeVert u v x ∈ t
  have ht0_img : t0.image (mergeVert u v) = t := by
    ext y
    simp only [Finset.mem_image, t0, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxt⟩, rfl⟩; exact hxt
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have ht0_ne : t0.Nonempty := by
    obtain ⟨y, hy⟩ := ht
    rw [← ht0_img] at hy
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  exact Finset.mem_image.mpr ⟨t0, (hK s0 hs0).2 t0 (Finset.filter_subset _ _) ht0_ne, ht0_img⟩

private lemma P_contractEdge_iff {Z : Type} [Fintype Z] [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    {K : Finset (Finset Z)} (hK : IsSimpComplex K)
    {u v : Z} (huv : u ≠ v)
    (hlink : ∀ ρ : Finset Z, u ∉ ρ → v ∉ ρ → insert u ρ ∈ K → insert v ρ ∈ K →
      insert u (insert v ρ) ∈ K) :
    P K ↔ P (contractEdge K u v) := by
  let M : Finset (Finset Z) := univ.filter fun t =>
    t.Nonempty ∧ (t ∈ K ∨ (u ∈ t ∧ insert v ((t.erase u).erase v) ∈ K))
  have hM : IsSimpComplex M := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    refine ⟨hs'.1, fun t hts ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, ?_⟩⟩
    rcases hs'.2 with hsK | ⟨hus, hρK⟩
    · exact Or.inl ((hK s hsK).2 t hts ht)
    · by_cases hut : u ∈ t
      · right
        refine ⟨hut, (hK _ hρK).2 (insert v ((t.erase u).erase v)) ?_ (Finset.insert_nonempty _ _)⟩
        exact Finset.insert_subset_insert v (Finset.erase_subset_erase v (Finset.erase_subset_erase u hts))
      · left
        refine (hK _ hρK).2 t ?_ ht
        intro a ha
        by_cases hav : a = v
        · subst hav; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hav, Finset.mem_erase.mpr ⟨fun h => hut (h ▸ ha), hts ha⟩⟩)
  let S1 := M.filter fun t => v ∈ t ∧ u ∉ t
  have hMC : P M ↔ P (contractEdge K u v) := by
    have h1 := batch_collapse P hcol S1.card M S1 u rfl hM (Finset.filter_subset _ _) ?_ ?_
    · have heq : M \ (S1 ∪ S1.image (insert u)) = contractEdge K u v := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S1, Finset.mem_filter, contractEdge]
        constructor
        · rintro ⟨hsM, hnot⟩
          have hvs : v ∉ s := by
            intro hvs
            by_cases hus : u ∈ s
            · apply hnot; right
              refine ⟨s.erase u, ⟨?_, Finset.mem_erase.mpr ⟨huv.symm, hvs⟩, Finset.notMem_erase u s⟩,
                Finset.insert_erase hus⟩
              exact (hM s hsM).2 (s.erase u) (Finset.erase_subset u s) ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hvs⟩⟩
            · exact hnot (Or.inl ⟨hsM, hvs, hus⟩)
          have hsM' := (Finset.mem_filter.mp hsM).2
          rcases hsM'.2 with hsK | ⟨hus, hρK⟩
          · refine ⟨s, hsK, ?_⟩
            ext a; simp only [Finset.mem_image, mergeVert]
            constructor
            · rintro ⟨x, hx, rfl⟩; rw [if_neg (by intro h; subst h; exact hvs hx)]; exact hx
            · intro ha; exact ⟨a, ha, if_neg (by intro h; subst h; exact hvs ha)⟩
          · refine ⟨insert v ((s.erase u).erase v), hρK, ?_⟩
            ext a; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, mergeVert]
            constructor
            · rintro ⟨x, rfl | ⟨hxv, hxu, hxs⟩, rfl⟩
              · simp [hus]
              · rw [if_neg hxv]; exact hxs
            · intro ha
              by_cases hau : a = u
              · subst hau; exact ⟨v, Or.inl rfl, by simp⟩
              · exact ⟨a, Or.inr ⟨by intro h; subst h; exact hvs ha, hau, ha⟩, if_neg (by intro h; subst h; exact hvs ha)⟩
        · rintro ⟨s0, hs0K, rfl⟩
          have hvn : v ∉ s0.image (mergeVert u v) := by
            intro hv
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv
            dsimp only [mergeVert] at hx
            split_ifs at hx with hxv
            · exact huv hx
            · exact hxv hx
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hK s0 hs0K).1.image _, ?_⟩, ?_⟩
          · by_cases hvs0 : v ∈ s0
            · right
              have huin : u ∈ s0.image (mergeVert u v) :=
                Finset.mem_image.mpr ⟨v, hvs0, by simp [mergeVert]⟩
              refine ⟨huin, (hK s0 hs0K).2 _ ?_ (Finset.insert_nonempty _ _)⟩
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hvs0
              · have hx1 := Finset.mem_erase.mp hx'
                have hx2 := Finset.mem_erase.mp hx1.2
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx2.2
                dsimp only [mergeVert] at hyx
                split_ifs at hyx with hyv
                · exact absurd hyx.symm hx2.1
                · exact hyx ▸ hy
            · left
              have himg : s0.image (mergeVert u v) = s0 := by
                ext a; simp only [Finset.mem_image, mergeVert]
                constructor
                · rintro ⟨x, hx, rfl⟩; rw [if_neg (by intro h; subst h; exact hvs0 hx)]; exact hx
                · intro ha; exact ⟨a, ha, if_neg (by intro h; subst h; exact hvs0 ha)⟩
              rw [himg]; exact hs0K
          · rintro (⟨_, hv, _⟩ | ⟨t, ⟨_, hv, _⟩, heq⟩)
            · exact hvn hv
            · exact hvn (heq ▸ Finset.mem_insert_of_mem hv)
      rw [heq] at h1; exact h1
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      refine ⟨ht'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self u t)⟩
      have htM := (Finset.mem_filter.mp ht'.1).2
      rcases htM.2 with htK | ⟨hut, _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty u t, Or.inr ⟨Finset.mem_insert_self u t, ?_⟩⟩
        rw [Finset.erase_insert ht'.2.2, Finset.insert_erase ht'.2.1]
        exact htK
      · exact absurd hut ht'.2.2
    · intro t ht ρ hρ htρ
      have hvρ : v ∈ ρ := htρ.1 (Finset.mem_filter.mp ht).2.1
      by_cases huρ : u ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase u, Finset.mem_filter.mpr ⟨?_, Finset.mem_erase.mpr ⟨huv.symm, hvρ⟩, Finset.notMem_erase u ρ⟩,
          Finset.insert_erase huρ⟩
        exact (hM ρ hρ).2 (ρ.erase u) (Finset.erase_subset u ρ) ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hvρ⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨hρ, hvρ, huρ⟩
  let S2 := M.filter fun t => t ∉ K ∧ v ∉ t
  have hMK : P M ↔ P K := by
    have h2 := batch_collapse P hcol S2.card M S2 v rfl hM (Finset.filter_subset _ _) ?_ ?_
    · have heq : M \ (S2 ∪ S2.image (insert v)) = K := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, S2, Finset.mem_filter]
        constructor
        · rintro ⟨hsM, hnot⟩
          by_contra hsK
          have hsM' := (Finset.mem_filter.mp hsM).2
          rcases hsM'.2 with h | ⟨hus, hρK⟩
          · exact hsK h
          · by_cases hvs : v ∈ s
            · apply hnot; right
              have herase_nK : s.erase v ∉ K := by
                intro hmem
                let ρ := (s.erase u).erase v
                have huρ : u ∉ ρ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
                have hvρ : v ∉ ρ := Finset.notMem_erase v _
                have h1 : insert u ρ = s.erase v := by
                  ext a; simp only [ρ, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | ⟨hav, _, has⟩)
                    · exact ⟨huv, hus⟩
                    · exact ⟨hav, has⟩
                  · rintro ⟨hav, has⟩
                    by_cases hau : a = u
                    · exact Or.inl hau
                    · exact Or.inr ⟨hav, hau, has⟩
                have h2 : insert u (insert v ρ) = s := by
                  ext a; simp only [ρ, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | rfl | ⟨_, _, has⟩)
                    · exact hus
                    · exact hvs
                    · exact has
                  · intro has
                    by_cases hau : a = u
                    · exact Or.inl hau
                    · by_cases hav : a = v
                      · exact Or.inr (Or.inl hav)
                      · exact Or.inr (Or.inr ⟨hav, hau, has⟩)
                exact hsK (h2 ▸ hlink ρ huρ hvρ (h1 ▸ hmem) hρK)
              refine ⟨s.erase v, ⟨?_, herase_nK, Finset.notMem_erase v s⟩, Finset.insert_erase hvs⟩
              exact (hM s hsM).2 (s.erase v) (Finset.erase_subset v s) ⟨u, Finset.mem_erase.mpr ⟨huv, hus⟩⟩
            · exact hnot (Or.inl ⟨hsM, hsK, hvs⟩)
        · intro hsK
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, (hK s hsK).1, Or.inl hsK⟩, ?_⟩
          rintro (⟨_, hnK, _⟩ | ⟨t, ⟨htM, hnK, _⟩, rfl⟩)
          · exact hnK hsK
          · exact hnK ((hK _ hsK).2 t (Finset.subset_insert v t) (hM t htM).1)
      rw [heq] at h2; exact h2
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      refine ⟨ht'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self v t)⟩
      have htM := (Finset.mem_filter.mp ht'.1).2
      rcases htM.2 with htK | ⟨hut, hρK⟩
      · exact absurd htK ht'.2.1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty v t, Or.inr ⟨Finset.mem_insert_of_mem hut, ?_⟩⟩
        have herase : ((insert v t).erase u).erase v = (t.erase u).erase v := by
          ext a; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hav, hau, rfl | hat⟩
            · exact absurd rfl hav
            · exact ⟨hav, hau, hat⟩
          · rintro ⟨hav, hau, hat⟩
            exact ⟨hav, hau, Or.inr hat⟩
        rw [herase]; exact hρK
    · intro t ht ρ hρ htρ
      have ht' := Finset.mem_filter.mp ht
      have hρnK : ρ ∉ K := fun h => ht'.2.1 ((hK ρ h).2 t htρ.1 (hM t ht'.1).1)
      by_cases hvρ : v ∈ ρ
      · right
        have hρM := (Finset.mem_filter.mp hρ).2
        rcases hρM.2 with h | ⟨huρ, hbaseK⟩
        · exact absurd h hρnK
        · have herase_nK : ρ.erase v ∉ K := by
            intro hmem
            let τ := (ρ.erase u).erase v
            have huτ : u ∉ τ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
            have hvτ : v ∉ τ := Finset.notMem_erase v _
            have h1 : insert u τ = ρ.erase v := by
              ext a; simp only [τ, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨hav, _, haρ⟩)
                · exact ⟨huv, huρ⟩
                · exact ⟨hav, haρ⟩
              · rintro ⟨hav, haρ⟩
                by_cases hau : a = u
                · exact Or.inl hau
                · exact Or.inr ⟨hav, hau, haρ⟩
            have h2 : insert u (insert v τ) = ρ := by
              ext a; simp only [τ, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | rfl | ⟨_, _, haρ⟩)
                · exact huρ
                · exact hvρ
                · exact haρ
              · intro haρ
                by_cases hau : a = u
                · exact Or.inl hau
                · by_cases hav : a = v
                  · exact Or.inr (Or.inl hav)
                  · exact Or.inr (Or.inr ⟨hav, hau, haρ⟩)
            exact hρnK (h2 ▸ hlink τ huτ hvτ (h1 ▸ hmem) hbaseK)
          refine Finset.mem_image.mpr ⟨ρ.erase v, Finset.mem_filter.mpr ⟨?_, herase_nK, Finset.notMem_erase v ρ⟩,
            Finset.insert_erase hvρ⟩
          exact (hM ρ hρ).2 (ρ.erase v) (Finset.erase_subset v ρ) ⟨u, Finset.mem_erase.mpr ⟨huv, huρ⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨hρ, hρnK, hvρ⟩
  exact hMK.symm.trans hMC

/-! Part 2: Connectedness of 1-skeleton and spanning tree -/

private lemma exists_spanning_order {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : IsSimpComplex F)
    (hcontr : ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ}) :
    let V0 := univ.filter fun v : Fin N => ({v} : Finset (Fin N)) ∈ F
    ∃ (k0 : ℕ) (hk0 : 0 < k0) (vTree : Fin k0 ≃ V0)
      (parent : ∀ i : Fin k0, 0 < i.1 → Fin k0),
      (∀ i hi, (parent i hi).1 < i.1) ∧
      (∀ i hi, ({(vTree (parent i hi)).1, (vTree i).1} : Finset (Fin N)) ∈ F) := by
  intro V0
  let R := {x : Fin N → ℝ | x ∈ stdSimplex ℝ (Fin N) ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ}
  let : ContractibleSpace ↥R := hcontr
  have hneR : Nonempty ↥R := inferInstance
  have hconnR : ConnectedSpace ↥R := inferInstance
  have hV0_ne : V0.Nonempty := by
    obtain ⟨⟨x, hx_simp, σ, hσF, hsupp⟩⟩ := hneR
    have hex : ∃ u : Fin N, 0 < x u := by
      by_contra hno
      push Not at hno
      have hz : ∀ u, x u = 0 := fun u => le_antisymm (hno u) (hx_simp.1 u)
      have hsum : ∑ u : Fin N, x u = 0 := Finset.sum_eq_zero fun u _ => hz u
      linarith [hx_simp.2]
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    exact (hF σ hσF).2 {u} (Finset.singleton_subset_iff.mpr (hsupp u hu)) (Finset.singleton_nonempty u)
  have hcut : ∀ C : Finset (Fin N), C.Nonempty → C ⊂ V0 →
      ∃ u ∈ C, ∃ v ∈ V0 \ C, ({u, v} : Finset (Fin N)) ∈ F := by
    intro C hCne hCsub
    by_contra hno
    push Not at hno
    let g : ↥R → ℝ := fun x => ∑ u ∈ C, x.1 u
    have hg_cont : Continuous g :=
      continuous_finsetSum C fun u _ => (continuous_apply u).comp continuous_subtype_val
    have hg_val : ∀ x : ↥R, g x = 0 ∨ g x = 1 := by
      intro ⟨x, hx_simp, σ, hσF, hsupp⟩
      by_cases hhit : ∃ u ∈ σ, u ∈ C
      · obtain ⟨u0, hu0σ, hu0C⟩ := hhit
        right
        have hσC : σ ⊆ C := by
          intro v hvσ
          by_contra hvC
          have hvV0 : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            (hF σ hσF).2 {v} (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v)⟩
          have hedge : ({u0, v} : Finset (Fin N)) ∈ F := by
            refine (hF σ hσF).2 {u0, v} ?_ (Finset.insert_nonempty _ _)
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hu0σ
            · exact (Finset.mem_singleton.mp ha') ▸ hvσ
          exact hno u0 hu0C v (Finset.mem_sdiff.mpr ⟨hvV0, hvC⟩) hedge
        have hzero : ∀ u : Fin N, u ∉ C → x u = 0 := by
          intro u huC
          by_contra hne
          have hpos : 0 < x u := lt_of_le_of_ne (hx_simp.1 u) (Ne.symm hne)
          exact huC (hσC (hsupp u hpos))
        calc ∑ u ∈ C, x u = ∑ u : Fin N, x u :=
              Finset.sum_subset (Finset.subset_univ C) fun u _ hu => hzero u hu
          _ = 1 := hx_simp.2
      · push Not at hhit
        left
        refine Finset.sum_eq_zero fun u huC => ?_
        by_contra hne
        have hpos : 0 < x u := lt_of_le_of_ne (hx_simp.1 u) (Ne.symm hne)
        exact hhit u (hsupp u hpos) huC
    obtain ⟨u0, hu0C⟩ := hCne
    obtain ⟨v0, hv0V0, hv0C⟩ := Finset.exists_of_ssubset hCsub
    have hpt : ∀ w ∈ V0, (fun a : Fin N => if a = w then (1 : ℝ) else 0) ∈ R := by
      intro w hw
      refine ⟨⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩, {w}, (Finset.mem_filter.mp hw).2, ?_⟩
      intro a ha
      by_cases haw : a = w
      · subst haw; exact Finset.mem_singleton_self a
      · simp [haw] at ha
    let xu : ↥R := ⟨fun a => if a = u0 then 1 else 0, hpt u0 (hCsub.1 hu0C)⟩
    let xv : ↥R := ⟨fun a => if a = v0 then 1 else 0, hpt v0 hv0V0⟩
    have hgu : g xu = 1 := by
      dsimp only [g, xu]
      rw [Finset.sum_eq_single u0]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd hu0C h
    have hgv : g xv = 0 := by
      dsimp only [g, xv]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hav : a ≠ v0 := fun h => hv0C (h ▸ ha)
      simp [hav]
    have hpre : IsClopen (g ⁻¹' {1}) := by
      constructor
      · exact isClosed_singleton.preimage hg_cont
      · have heq : g ⁻¹' {1} = g ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
          rcases hg_val x with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        rw [heq]
        exact isOpen_Ioi.preimage hg_cont
    rcases isClopen_iff.mp hpre with hemp | huniv
    · have : xu ∈ (∅ : Set ↥R) := hemp ▸ (show g xu = 1 from hgu)
      exact this
    · have : g xv = 1 := by
        have hmem : xv ∈ g ⁻¹' {1} := huniv ▸ Set.mem_univ xv
        exact hmem
      linarith
  have hbuild : ∀ m : ℕ, ∀ (k : ℕ) (hk : 0 < k) (C : Finset (Fin N)),
      C ⊆ V0 → C.card = k → V0.card - k = m →
      (∃ (f : Fin k ≃ C) (par : ∀ i : Fin k, 0 < i.1 → Fin k),
        (∀ i hi, (par i hi).1 < i.1) ∧ (∀ i hi, ({(f (par i hi)).1, (f i).1} : Finset (Fin N)) ∈ F)) →
      ∃ (vTree : Fin V0.card ≃ V0) (parent : ∀ i : Fin V0.card, 0 < i.1 → Fin V0.card),
        (∀ i hi, (parent i hi).1 < i.1) ∧
        (∀ i hi, ({(vTree (parent i hi)).1, (vTree i).1} : Finset (Fin N)) ∈ F) := by
    intro m
    induction m with
    | zero =>
      intro k hk C hCV hCcard hsub ⟨f, par, hparlt, hparedge⟩
      have hle : C.card ≤ V0.card := Finset.card_le_card hCV
      have hkeq : k = V0.card := by omega
      have hCeq : C = V0 := Finset.eq_of_subset_of_card_le hCV (by omega)
      subst hkeq; subst hCeq
      exact ⟨f, par, hparlt, hparedge⟩
    | succ m ih =>
      intro k hk C hCV hCcard hsub ⟨f, par, hparlt, hparedge⟩
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      have hCss : C ⊂ V0 := Finset.ssubset_iff_subset_ne.mpr ⟨hCV, fun h => by rw [h] at hCcard; omega⟩
      obtain ⟨u, huC, v, hvDiff, huvF⟩ := hcut C hCne hCss
      have hvV0 : v ∈ V0 := (Finset.mem_sdiff.mp hvDiff).1
      have hvC : v ∉ C := (Finset.mem_sdiff.mp hvDiff).2
      let C' := insert v C
      have hC'V : C' ⊆ V0 := Finset.insert_subset hvV0 hCV
      have hC'card : C'.card = k + 1 := by rw [Finset.card_insert_of_notMem hvC, hCcard]
      let f' : Fin (k + 1) ≃ C' :=
        { toFun := fun i =>
            if hi : i.1 < k then ⟨(f ⟨i.1, hi⟩).1, Finset.mem_insert_of_mem (f ⟨i.1, hi⟩).2⟩
            else ⟨v, Finset.mem_insert_self v C⟩
          invFun := fun x =>
            if hx : x.1 = v then ⟨k, Nat.lt_succ_self k⟩
            else ⟨(f.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1,
              Nat.lt_succ_of_lt (f.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).2⟩
          left_inv := fun i => by
            by_cases hi : i.1 < k
            · have hne : (f ⟨i.1, hi⟩).1 ≠ v := fun h => hvC (h ▸ (f ⟨i.1, hi⟩).2)
              simp only [hi, ↓reduceDIte, hne]
              ext; simp
            · have hik : i.1 = k := by omega
              simp only [hi, ↓reduceDIte]
              ext; exact hik.symm
          right_inv := fun x => by
            by_cases hx : x.1 = v
            · simp [hx]; exact Subtype.ext hx.symm
            · have hlt : (f.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1 < k :=
                (f.symm _).2
              simp [hx, hlt] }
      let uIdx : Fin k := f.symm ⟨u, huC⟩
      let par' : ∀ i : Fin (k + 1), 0 < i.1 → Fin (k + 1) := fun i hi =>
        if hik : i.1 < k then ⟨(par ⟨i.1, hik⟩ hi).1, Nat.lt_succ_of_lt (par ⟨i.1, hik⟩ hi).2⟩
        else ⟨uIdx.1, Nat.lt_succ_of_lt uIdx.2⟩
      refine ih (k + 1) (Nat.succ_pos k) C' hC'V hC'card (by omega) ⟨f', par', ?_, ?_⟩
      · intro i hi
        dsimp only [par']
        split_ifs with hik
        · exact hparlt ⟨i.1, hik⟩ hi
        · dsimp only
          have : i.1 = k := by omega
          have hu := uIdx.2
          omega
      · intro i hi
        by_cases hik : i.1 < k
        · have h1 : (f' (par' i hi)).1 = (f (par ⟨i.1, hik⟩ hi)).1 := by simp [f', par', hik]
          have h2 : (f' i).1 = (f ⟨i.1, hik⟩).1 := by simp [f', hik]
          rw [h1, h2]
          exact hparedge ⟨i.1, hik⟩ hi
        · have hfu : (f uIdx).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huC⟩)
          have h1 : (f' (par' i hi)).1 = u := by rw [← hfu]; simp [f', par', hik]
          have h2 : (f' i).1 = v := by simp [f', hik]
          rw [h1, h2]
          exact huvF
  obtain ⟨v0, hv0⟩ := hV0_ne
  have hk0 : 0 < V0.card := Finset.card_pos.mpr ⟨v0, hv0⟩
  let f0 : Fin 1 ≃ ({v0} : Finset (Fin N)) :=
    { toFun := fun _ => ⟨v0, Finset.mem_singleton_self v0⟩
      invFun := fun _ => 0
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  obtain ⟨vTree, parent, hplt, hpedge⟩ :=
    hbuild (V0.card - 1) 1 (Nat.zero_lt_one) {v0} (Finset.singleton_subset_iff.mpr hv0)
      (Finset.card_singleton v0) rfl
      ⟨f0, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
        fun i hi => absurd hi (by omega)⟩
  exact ⟨V0.card, hk0, vTree, parent, hplt, hpedge⟩

/-! Part 3: Helper equivalences and quotient tower contraction -/

private def baseWEquiv (r : ℕ) : Fin (1 + 2 * r) ≃ Option (Fin r × Fin 2) where
  toFun x :=
    if hx : x.1 = 0 then none
    else some (⟨(x.1 - 1) / 2, by omega⟩, ⟨(x.1 - 1) % 2, by omega⟩)
  invFun
    | none => ⟨0, by omega⟩
    | some (i, b) => ⟨1 + 2 * i.1 + b.1, by omega⟩
  left_inv x := by
    by_cases hx : x.1 = 0
    · simp only [hx, ↓reduceDIte]; ext; exact hx.symm
    · simp only [hx, ↓reduceDIte]; ext; dsimp only; omega
  right_inv y := by
    rcases y with _ | ⟨i, b⟩
    · simp
    · have hne : 1 + 2 * i.1 + b.1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega

private def sumOptEquiv (a r' m : ℕ) : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin (a + r' * (m + 1)) where
  toFun
    | inl x => ⟨x.1, by omega⟩
    | inr (i, none) =>
      ⟨a + i.1 * (m + 1), by
        have hi : i.1 + 1 ≤ r' := i.2
        have : (i.1 + 1) * (m + 1) ≤ r' * (m + 1) := Nat.mul_le_mul_right _ hi
        have h2 : (i.1 + 1) * (m + 1) = i.1 * (m + 1) + (m + 1) := by ring
        omega⟩
    | inr (i, some u) =>
      ⟨a + i.1 * (m + 1) + (u.1 + 1), by
        have hi : i.1 + 1 ≤ r' := i.2
        have : (i.1 + 1) * (m + 1) ≤ r' * (m + 1) := Nat.mul_le_mul_right _ hi
        have hu : u.1 < m := u.2
        nlinarith⟩
  invFun y :=
    if hy : y.1 < a then inl ⟨y.1, hy⟩
    else
      let d := y.1 - a
      let q := d / (m + 1)
      let rem := d % (m + 1)
      have hq : q < r' := by
        have hd : d < r' * (m + 1) := by omega
        exact Nat.div_lt_of_lt_mul (by linarith)
      if hrem : rem = 0 then inr (⟨q, hq⟩, none)
      else inr (⟨q, hq⟩, some ⟨rem - 1, by
        have : rem < m + 1 := Nat.mod_lt d (Nat.succ_pos m)
        omega⟩)
  left_inv x := by
    rcases x with u | ⟨i, none | u⟩
    · simp [u.2]
    · have hge : ¬ (a + i.1 * (m + 1) < a) := by omega
      simp only [hge, ↓reduceDIte]
      have hd : a + i.1 * (m + 1) - a = i.1 * (m + 1) := by omega
      have hdiv : i.1 * (m + 1) / (m + 1) = i.1 := Nat.mul_div_cancel i.1 (Nat.succ_pos m)
      have hmod : i.1 * (m + 1) % (m + 1) = 0 := Nat.mul_mod_left i.1 (m + 1)
      simp [hd, hmod, hdiv]
    · have hge : ¬ (a + i.1 * (m + 1) + (u.1 + 1) < a) := by omega
      simp only [hge, ↓reduceDIte]
      have hd : a + i.1 * (m + 1) + (u.1 + 1) - a = (u.1 + 1) + (m + 1) * i.1 := by ring_nf; omega
      have hu : u.1 + 1 < m + 1 := by omega
      have hdiv : ((u.1 + 1) + (m + 1) * i.1) / (m + 1) = i.1 := by
        rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hu, zero_add]
      have hmod : ((u.1 + 1) + (m + 1) * i.1) % (m + 1) = u.1 + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      have hne : u.1 + 1 ≠ 0 := by omega
      simp [hd, hmod, hne, hdiv]
  right_inv y := by
    by_cases hy : y.1 < a
    · simp only [hy, ↓reduceDIte]
    · simp only [hy, ↓reduceDIte]
      have hdm : (y.1 - a) / (m + 1) * (m + 1) + (y.1 - a) % (m + 1) = y.1 - a := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (y.1 - a) (m + 1)
      split_ifs with hrem
      · ext; dsimp only; omega
      · ext; dsimp only; omega

private noncomputable def ksSimp {mBase r' m : ℕ}
    (Base : Finset (Finset (Fin mBase)))
    (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin mBase) :
    Finset (Finset (Fin mBase ⊕ Fin r' × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ Base.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
      s ⊆ insert (inr (i, none)) (σ.image g) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))

private lemma image_symm_image' {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B) (s : Finset B) :
    (s.image e.symm).image e = s := by
  rw [Finset.image_image]; simp

private lemma mem_ksSimp {mBase r' m : ℕ}
    {Base : Finset (Finset (Fin mBase))}
    {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin mBase} {s : Finset (Fin mBase ⊕ Fin r' × Option (Fin m))} :
    s ∈ ksSimp Base S f ↔ s.Nonempty ∧
      (s ∈ Base.image (image inl) ∨ ∃ i, ∃ σ ∈ S i,
        s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
        ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪
          (σ.filter (t ≤ ·)).image (inl ∘ f i)) := by
  unfold ksSimp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isSimpComplex_ksSimp {mBase r' m : ℕ}
    {Base : Finset (Finset (Fin mBase))} (hBase : IsSimpComplex Base)
    {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin mBase} :
    IsSimpComplex (ksSimp Base S f) := by
  intro s hs
  have hs' := (Finset.mem_filter.mp hs).2
  refine ⟨hs'.1, fun t hts ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, ?_⟩⟩
  rcases hs'.2 with hBin | ⟨i, σ, hσ, hcone | ⟨k, hcyl⟩⟩
  · left
    obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hBin
    let w' := w.filter fun v => inl v ∈ t
    have hw'img : w'.image inl = t := by
      ext x; simp only [Finset.mem_image, w', Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx); exact ⟨v, ⟨hv, hx⟩, rfl⟩
    have hw'ne : w'.Nonempty := by
      obtain ⟨x, hx⟩ := ht; rw [← hw'img] at hx
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx; exact ⟨v, hv⟩
    exact Finset.mem_image.mpr ⟨w', (hBase w hwB).2 w' (Finset.filter_subset _ _) hw'ne, hw'img⟩
  · exact Or.inr ⟨i, σ, hσ, Or.inl (hts.trans hcone)⟩
  · exact Or.inr ⟨i, σ, hσ, Or.inr ⟨k, hts.trans hcyl⟩⟩

/-- Link-condition preservation for contracting initial segment `{x | x.1 < k}` with `k`
    across a ksSimp attachment step with `eSub (inl u) = u.val`. -/
private lemma link_step_ksSimp {tLen mJ mNext r' : ℕ}
    (htLen_le : tLen ≤ mJ) (hmJ_le : mJ ≤ mNext)
    (SubJ : Finset (Finset (Fin mJ)))
    (hSubJ_simp : IsSimpComplex SubJ)
    (SubNext : Finset (Finset (Fin mNext)))
    (S : Fin r' → Finset (Finset (Fin mJ)))
    (eSub : (Fin mJ ⊕ Fin r' × Option (Fin mJ)) ≃ Fin mNext)
    (heSub_inl : ∀ u : Fin mJ, (eSub (inl u)).1 = u.1)
    (hS_sub : ∀ i, ∀ σ ∈ S i, σ ∈ SubJ)
    (hSubNext : ∀ s, s ∈ SubNext ↔ s.image eSub.symm ∈ ksSimp SubJ S (fun _ => id))
    (ih : ∀ (k : ℕ) (hk : k < tLen) (ρ : Finset (Fin mJ)),
      ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
      (∃ U : Finset (Fin mJ), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ SubJ) →
      insert ⟨k, by omega⟩ ρ ∈ SubJ →
      ∃ U : Finset (Fin mJ), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ insert ⟨k, by omega⟩ (ρ ∪ U) ∈ SubJ) :
    ∀ (k : ℕ) (hk : k < tLen) (ρ : Finset (Fin mNext)),
      ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
      (∃ U : Finset (Fin mNext), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ SubNext) →
      insert ⟨k, by omega⟩ ρ ∈ SubNext →
      ∃ U : Finset (Fin mNext), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧
        insert ⟨k, by omega⟩ (ρ ∪ U) ∈ SubNext := by
  intro k hk ρ hρne hρgt ⟨U1, hU1ne, hU1lt, hρU1⟩ hρq
  have heSub_inr_ge : ∀ y : Fin r' × Option (Fin mJ), mJ ≤ (eSub (inr y)).1 := by
    intro y
    by_contra hlt; push Not at hlt
    have h1 : eSub (inl ⟨(eSub (inr y)).1, hlt⟩) = eSub (inr y) :=
      Fin.ext (heSub_inl ⟨(eSub (inr y)).1, hlt⟩)
    have := eSub.injective h1
    simp at this
  have hq_eq : (⟨k, by omega⟩ : Fin mNext) = eSub (inl ⟨k, by omega⟩) :=
    Fin.ext (heSub_inl ⟨k, by omega⟩).symm
  have hU1_inl : ∀ a ∈ U1, ∃ u : Fin mJ, u.1 < k ∧ eSub (inl u) = a := by
    intro a ha
    have halt : a.1 < k := hU1lt a ha
    refine ⟨⟨a.1, by omega⟩, halt, Fin.ext (heSub_inl ⟨a.1, by omega⟩)⟩
  -- Pull back to `Fin mJ ⊕ Fin r' × Option (Fin mJ)`
  have hρU1' : (ρ ∪ U1).image eSub.symm ∈ ksSimp SubJ S (fun _ => id) := (hSubNext _).mp hρU1
  have hρq' : (insert ⟨k, by omega⟩ ρ).image eSub.symm ∈ ksSimp SubJ S (fun _ => id) := (hSubNext _).mp hρq
  by_cases hnew : ∃ x ∈ ρ, ∃ y, eSub.symm x = inr y
  · -- ρ contains at least one new vertex -> both ρ ∪ U1 and ρ ∪ {q} lie in the SAME cylinder!
    obtain ⟨x0, hx0ρ, y0, hy0⟩ := hnew
    have hρq_ks := (mem_ksSimp.mp hρq').2
    have hρU1_ks := (mem_ksSimp.mp hρU1').2
    have hnotBase_q : (insert ⟨k, by omega⟩ ρ).image eSub.symm ∉ SubJ.image (image inl) := by
      intro hB
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hB
      have hmem : inr y0 ∈ w.image inl := hw ▸ Finset.mem_image.mpr ⟨x0, Finset.mem_insert_of_mem hx0ρ, hy0⟩
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hmem; simp at h
    have hnotBase_U1 : (ρ ∪ U1).image eSub.symm ∉ SubJ.image (image inl) := by
      intro hB
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hB
      have hmem : inr y0 ∈ w.image inl := hw ▸ Finset.mem_image.mpr ⟨x0, Finset.mem_union_left _ hx0ρ, hy0⟩
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hmem; simp at h
    rcases hρq_ks with hB | ⟨i2, σ2, hσ2, hcone2 | ⟨t2, hcyl2⟩⟩
    · exact absurd hB hnotBase_q
    · -- Cone impossible because `inl ⟨k, _⟩` is in the image!
      exfalso
      have hinl : inl ⟨k, by omega⟩ ∈ (insert ⟨k, by omega⟩ ρ).image eSub.symm :=
        Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _, by rw [hq_eq, Equiv.symm_apply_apply]⟩
      rcases Finset.mem_insert.mp (hcone2 hinl) with h | h
      · simp at h
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
    · rcases hρU1_ks with hB | ⟨i1, σ1, hσ1, hcone1 | ⟨t1, hcyl1⟩⟩
      · exact absurd hB hnotBase_U1
      · exfalso
        obtain ⟨a1, ha1⟩ := hU1ne
        obtain ⟨u1, _, hu1eq⟩ := hU1_inl a1 ha1
        have hinl : inl u1 ∈ (ρ ∪ U1).image eSub.symm :=
          Finset.mem_image.mpr ⟨a1, Finset.mem_union_right _ ha1, by rw [← hu1eq, Equiv.symm_apply_apply]⟩
        rcases Finset.mem_insert.mp (hcone1 hinl) with h | h
        · simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
      · -- Both are in cylinders (i1, σ1, t1) and (i2, σ2, t2); x0 forces i1 = i2 and y0 = (i2, some u0)!
        have hy0_mem2 : inr y0 ∈ (σ2.filter (· ≤ t2)).image (fun u => inr (i2, some u)) ∪
            (σ2.filter (t2 ≤ ·)).image (inl ∘ id) :=
          hcyl2 (Finset.mem_image.mpr ⟨x0, Finset.mem_insert_of_mem hx0ρ, hy0⟩)
        have hy0_mem1 : inr y0 ∈ (σ1.filter (· ≤ t1)).image (fun u => inr (i1, some u)) ∪
            (σ1.filter (t1 ≤ ·)).image (inl ∘ id) :=
          hcyl1 (Finset.mem_image.mpr ⟨x0, Finset.mem_union_left _ hx0ρ, hy0⟩)
        rcases Finset.mem_union.mp hy0_mem2 with hy2 | hy2
        · obtain ⟨u0, hu0_2, hy0_eq2⟩ := Finset.mem_image.mp hy2
          rcases Finset.mem_union.mp hy0_mem1 with hy1 | hy1
          · obtain ⟨u0', hu0_1, hy0_eq1⟩ := Finset.mem_image.mp hy1
            have hi_eq : i1 = i2 := by
              have h := hy0_eq1.trans hy0_eq2.symm
              exact (Prod.mk.inj (Sum.inr.inj h)).1
            subst hi_eq
            -- Collect A = {u ∈ Fin mJ | eSub (inr (i1, some u)) ∈ ρ}
            let A : Finset (Fin mJ) := univ.filter fun u => eSub (inr (i1, some u)) ∈ ρ
            have hAne : A.Nonempty := by
              refine ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have h1 : y0 = (i1, some u0) := Sum.inr.inj hy0_eq2.symm
              rw [← h1, ← hy0, Equiv.apply_symm_apply]; exact hx0ρ
            let amax : Fin mJ := A.max' hAne
            have hamaxA : amax ∈ A := Finset.max'_mem A hAne
            have hamax_ρ : eSub (inr (i1, some amax)) ∈ ρ := (Finset.mem_filter.mp hamaxA).2
            -- From hcyl1: amax <= t1 <= u1 < k for any a1 ∈ U1!
            obtain ⟨a1, ha1⟩ := hU1ne
            obtain ⟨u1, hu1lt, hu1eq⟩ := hU1_inl a1 ha1
            have hamax_le_t1 : amax ≤ t1 := by
              have hm := hcyl1 (Finset.mem_image.mpr ⟨eSub (inr (i1, some amax)),
                Finset.mem_union_left _ hamax_ρ, Equiv.symm_apply_apply _ _⟩)
              rcases Finset.mem_union.mp hm with h1 | h2
              · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
                have : u = amax := Option.some.inj (Prod.mk.inj (Sum.inr.inj heq)).2
                exact this ▸ (Finset.mem_filter.mp hu).2
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
            have ht1_le_u1 : t1 ≤ u1 := by
              have hm := hcyl1 (Finset.mem_image.mpr ⟨a1, Finset.mem_union_right _ ha1,
                by rw [← hu1eq, Equiv.symm_apply_apply]⟩)
              rcases Finset.mem_union.mp hm with h1 | h2
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
              · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                have : u = u1 := Sum.inl.inj heq
                exact this ▸ (Finset.mem_filter.mp hu).2
            have hamax_lt_k : amax.1 < k := lt_of_le_of_lt (hamax_le_t1.trans ht1_le_u1) hu1lt
            -- From hcyl2: amax ∈ σ2 and amax ≤ t2!
            have hamax_2 : amax ∈ σ2 ∧ amax ≤ t2 := by
              have hm := hcyl2 (Finset.mem_image.mpr ⟨eSub (inr (i1, some amax)),
                Finset.mem_insert_of_mem hamax_ρ, Equiv.symm_apply_apply _ _⟩)
              rcases Finset.mem_union.mp hm with h1 | h2
              · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
                have : u = amax := Option.some.inj (Prod.mk.inj (Sum.inr.inj heq)).2
                exact this ▸ Finset.mem_filter.mp hu
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; simp at h
            -- Take U = {eSub (inl amax)}!
            refine ⟨{eSub (inl amax)}, Finset.singleton_nonempty _, ?_, ?_⟩
            · intro a ha
              rw [Finset.mem_singleton.mp ha, heSub_inl]; exact hamax_lt_k
            · rw [hSubNext]
              refine mem_ksSimp.mpr ⟨(Finset.insert_nonempty _ _).image _,
                Or.inr ⟨i1, σ2, hσ2, Or.inr ⟨amax, ?_⟩⟩⟩
              intro z hz
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · -- x = q = eSub (inl ⟨k, _⟩)
                have hq_in2 := hcyl2 (Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_insert_self _ _,
                  by rw [hq_eq, Equiv.symm_apply_apply]⟩)
                rcases Finset.mem_union.mp hq_in2 with h1 | h2
                · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
                · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                  have huf := Finset.mem_filter.mp hu
                  rw [hq_eq, Equiv.symm_apply_apply]
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huf.1, hamax_2.2.trans huf.2⟩, heq⟩)
              · rcases Finset.mem_union.mp hx' with hxρ | hxU
                · have hxm := hcyl2 (Finset.mem_image.mpr ⟨x, Finset.mem_insert_of_mem hxρ, rfl⟩)
                  rcases Finset.mem_union.mp hxm with h1 | h2
                  · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h1
                    have huf := Finset.mem_filter.mp hu
                    have huA : u ∈ A := by
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                      have : x = eSub (inr (i1, some u)) := by
                        rw [← Equiv.apply_symm_apply eSub x, ← heq]
                      exact this ▸ hxρ
                    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,
                      Finset.mem_filter.mpr ⟨huf.1, Finset.le_max' A u huA⟩, heq⟩)
                  · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
                    have huf := Finset.mem_filter.mp hu
                    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
                      Finset.mem_filter.mpr ⟨huf.1, hamax_2.2.trans huf.2⟩, heq⟩)
                · rw [Finset.mem_singleton.mp hxU, Equiv.symm_apply_apply]
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨amax,
                    Finset.mem_filter.mpr ⟨hamax_2.1, le_rfl⟩, rfl⟩)
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy1; simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy2; simp at h
  · -- ρ contains NO new vertices: pull back completely to SubJ and apply ih!
    push Not at hnew
    have hρ_inl : ∀ x ∈ ρ, ∃ u : Fin mJ, eSub (inl u) = x := by
      intro x hx
      cases h : eSub.symm x with
      | inl u => exact ⟨u, by rw [← h, Equiv.apply_symm_apply]⟩
      | inr y => exact absurd h (hnew x hx y)
    -- Every face of SubNext with all vertices in `inl '' Fin mJ` lies in SubJ!
    have hpull_sub : ∀ s : Finset (Fin mJ), s.Nonempty → s.image (eSub ∘ inl) ∈ SubNext → s ∈ SubJ := by
      intro s hsne hsNext
      have hsKs := (hSubNext _).mp hsNext
      have himg : (s.image (eSub ∘ inl)).image eSub.symm = s.image inl := by
        rw [Finset.image_image]; refine Finset.image_congr fun u _ => by simp
      rw [himg] at hsKs
      rcases (mem_ksSimp.mp hsKs).2 with hB | ⟨i, σ, hσ, hcone | ⟨t, hcyl⟩⟩
      · obtain ⟨w, hwJ, hweq⟩ := Finset.mem_image.mp hB
        have : w = s := Finset.image_injective Sum.inl_injective hweq
        exact this ▸ hwJ
      · exfalso
        obtain ⟨u, hu⟩ := hsne
        rcases Finset.mem_insert.mp (hcone (Finset.mem_image_of_mem inl hu)) with h | h
        · simp at h
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
      · have hs_sub : s ⊆ σ := by
          intro u hu
          rcases Finset.mem_union.mp (hcyl (Finset.mem_image_of_mem inl hu)) with h1 | h2
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; simp at h
          · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp h2
            exact (Sum.inl.inj heq) ▸ (Finset.mem_filter.mp hu').1
        exact (hSubJ_simp σ (hS_sub i σ hσ)).2 s hs_sub hsne
    let ρ0 : Finset (Fin mJ) := univ.filter fun u => eSub (inl u) ∈ ρ
    let U0 : Finset (Fin mJ) := univ.filter fun u => eSub (inl u) ∈ U1
    have hρ0_img : ρ0.image (eSub ∘ inl) = ρ := by
      ext x; simp only [Finset.mem_image, ρ0, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; obtain ⟨u, rfl⟩ := hρ_inl x hx; exact ⟨u, hx, rfl⟩
    have hU0_img : U0.image (eSub ∘ inl) = U1 := by
      ext x; simp only [Finset.mem_image, U0, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; obtain ⟨u, _, rfl⟩ := hU1_inl x hx; exact ⟨u, hx, rfl⟩
    have hρ0_ne : ρ0.Nonempty := by
      obtain ⟨x, hx⟩ := hρne; rw [← hρ0_img] at hx; obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx; exact ⟨u, hu⟩
    have hU0_ne : U0.Nonempty := by
      obtain ⟨x, hx⟩ := hU1ne; rw [← hU0_img] at hx; obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hx; exact ⟨u, hu⟩
    have hρ0_gt : ∀ u ∈ ρ0, k < u.1 := by
      intro u hu
      have := hρgt (eSub (inl u)) (Finset.mem_filter.mp hu).2
      rw [heSub_inl u] at this; exact this
    have hU0_lt : ∀ u ∈ U0, u.1 < k := by
      intro u hu
      have := hU1lt (eSub (inl u)) (Finset.mem_filter.mp hu).2
      rw [heSub_inl u] at this; exact this
    have hρ0U0 : ρ0 ∪ U0 ∈ SubJ := by
      refine hpull_sub (ρ0 ∪ U0) (hρ0_ne.mono Finset.subset_union_left) ?_
      rw [Finset.image_union, hρ0_img, hU0_img]; exact hρU1
    have hρ0q : insert ⟨k, by omega⟩ ρ0 ∈ SubJ := by
      refine hpull_sub (insert ⟨k, by omega⟩ ρ0) (Finset.insert_nonempty _ _) ?_
      rw [Finset.image_insert, hρ0_img]
      change insert (eSub (inl ⟨k, by omega⟩)) ρ ∈ SubNext
      rw [← hq_eq]; exact hρq
    obtain ⟨U', hU'ne, hU'lt, hU'mem⟩ := ih k hk ρ0 hρ0_ne hρ0_gt ⟨U0, hU0_ne, hU0_lt, hρ0U0⟩ hρ0q
    refine ⟨U'.image (eSub ∘ inl), hU'ne.image _, ?_, ?_⟩
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      dsimp only [Function.comp_apply]; rw [heSub_inl u]; exact hU'lt u hu
    · rw [hSubNext]
      have heq : (insert ⟨k, by omega⟩ (ρ ∪ U'.image (eSub ∘ inl))).image eSub.symm =
          (insert ⟨k, by omega⟩ (ρ0 ∪ U')).image inl := by
        have h2 : insert ⟨k, by omega⟩ (ρ ∪ U'.image (eSub ∘ inl)) =
            (insert ⟨k, by omega⟩ (ρ0 ∪ U')).image (eSub ∘ inl) := by
          rw [Finset.image_insert, Finset.image_union, hρ0_img, hq_eq]; rfl
        rw [h2, Finset.image_image]
        exact Finset.image_congr fun u _ => by simp
      rw [heq]
      exact mem_ksSimp.mpr ⟨(Finset.insert_nonempty _ _).image _,
        Or.inl (Finset.mem_image_of_mem _ hU'mem)⟩

/-- Helper: contracting `{0, ..., k - 1}` into `0` step by step for `k = 1, ..., tLen`. -/
private def collapsePrefix {m : ℕ} (k : ℕ) (hm : 0 < m) : Fin m → Fin m :=
  fun x => if x.1 < k then ⟨0, hm⟩ else x

private lemma collapsePrefix_succ {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    ∀ x : Fin m,
      mergeVert ⟨0, by omega⟩ ⟨k, hkm⟩ (collapsePrefix k (by omega) x) =
        collapsePrefix (k + 1) (by omega) x := by
  intro x
  dsimp only [mergeVert, collapsePrefix]
  by_cases hx : x.1 < k
  · have hlt1 : x.1 < k + 1 := by omega
    have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨k, hkm⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [hx, hlt1, hne]
  · by_cases hxk : x.1 = k
    · have hlt1 : x.1 < k + 1 := by omega
      have hxeq : x = ⟨k, hkm⟩ := Fin.ext hxk
      simp [hxeq]
    · have hnot1 : ¬ (x.1 < k + 1) := by omega
      have hne : x ≠ ⟨k, hkm⟩ := fun h => hxk (congrArg Fin.val h)
      simp [hx, hnot1, hne]

private lemma P_contract_prefix {m : ℕ} (tLen : ℕ) (htLen : 1 ≤ tLen) (htLe : tLen ≤ m)
    (K : Finset (Finset (Fin m))) (hK : IsSimpComplex K)
    (htree : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
      ∃ p : Fin m, p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin m)) ∈ K)
    (hlink : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen) (ρ : Finset (Fin m)),
      ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
      (∃ U : Finset (Fin m), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ K) →
      insert ⟨k, by omega⟩ ρ ∈ K →
      ∃ U : Finset (Fin m), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ insert ⟨k, by omega⟩ (ρ ∪ U) ∈ K)
    (P : Finset (Finset (Fin m)) → Prop)
    (hcol : ∀ {C : Finset (Finset (Fin m))} (σ τ : Finset (Fin m)), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    P K ↔ P (K.image (Finset.image (collapsePrefix tLen (by omega)))) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ tLen →
      (P K ↔ P (K.image (Finset.image (collapsePrefix k (by omega))))) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hkle
      by_cases hk0 : k = 0
      · subst hk0
        have hid : collapsePrefix 1 (by omega : 0 < m) = id := by
          funext x; dsimp only [collapsePrefix, id_eq]
          split_ifs with hx
          · ext; dsimp only; omega
          · rfl
        have hKeq : K.image (Finset.image (collapsePrefix 1 (by omega))) = K := by
          rw [hid]; ext s; simp
        rw [hKeq]
      · have hk1 : 1 ≤ k := by omega
        have hkt : k < tLen := by omega
        have hkm : k < m := by omega
        let Kk := K.image (Finset.image (collapsePrefix k (by omega)))
        have hKk_simp : IsSimpComplex Kk := by
          intro s hs
          obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
          refine ⟨(hK s0 hs0).1.image _, fun t hts ht => ?_⟩
          let t0 := s0.filter fun x => collapsePrefix k (by omega) x ∈ t
          have ht0_img : t0.image (collapsePrefix k (by omega)) = t := by
            ext y; simp only [Finset.mem_image, t0, Finset.mem_filter]
            constructor
            · rintro ⟨x, ⟨_, hxt⟩, rfl⟩; exact hxt
            · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
          have ht0_ne : t0.Nonempty := by
            obtain ⟨y, hy⟩ := ht; rw [← ht0_img] at hy
            obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩
          exact Finset.mem_image.mpr ⟨t0, (hK s0 hs0).2 t0 (Finset.filter_subset _ _) ht0_ne, ht0_img⟩
        have hne0k : (⟨0, by omega⟩ : Fin m) ≠ ⟨k, hkm⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hnext : contractEdge Kk ⟨0, by omega⟩ ⟨k, hkm⟩ =
            K.image (Finset.image (collapsePrefix (k + 1) (by omega))) := by
          dsimp only [contractEdge, Kk]
          rw [Finset.image_image]
          refine Finset.image_congr fun s _ => ?_
          dsimp only [Function.comp_apply]
          rw [Finset.image_image]
          exact Finset.image_congr fun x _ => collapsePrefix_succ k hk1 hkm x
        have hP_step : P Kk ↔ P (contractEdge Kk ⟨0, by omega⟩ ⟨k, hkm⟩) := by
          refine P_contractEdge_iff P @hcol hKk_simp hne0k ?_
          intro ρ h0ρ hkρ h0in hkin
          by_cases hρemp : ρ = ∅
          · subst hρemp
            obtain ⟨p, hplt, hpk⟩ := htree k hk1 hkt
            refine Finset.mem_image.mpr ⟨{p, ⟨k, hkm⟩}, hpk, ?_⟩
            ext a; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, collapsePrefix, Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨x, rfl | rfl, rfl⟩
              · left; simp [hplt]
              · right; simp
            · rintro (rfl | rfl)
              · exact ⟨p, Or.inl rfl, by simp [hplt]⟩
              · exact ⟨⟨k, hkm⟩, Or.inr rfl, by simp⟩
          · have hρne : ρ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hρemp
            -- Every element of ρ has val > k (since image of collapsePrefix k avoids {1..k-1}, and 0, k ∉ ρ)!
            obtain ⟨s2, hs2K, hs2eq⟩ := Finset.mem_image.mp hkin
            have hρgt : ∀ x ∈ ρ, k < x.1 := by
              intro x hx
              have hx_in : x ∈ s2.image (collapsePrefix k (by omega)) := hs2eq.symm ▸ Finset.mem_insert_of_mem hx
              obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx_in
              by_cases hy : y.1 < k
              · exact absurd (by simpa [collapsePrefix, hy] using hx) h0ρ
              · have he : collapsePrefix k (by omega) y = y := by simp [collapsePrefix, hy]
                rw [he] at hx ⊢
                have hne : y.1 ≠ k := fun h => hkρ ((Fin.ext h : y = ⟨k, hkm⟩) ▸ hx)
                omega
            have hs2_eq_ρk : s2 = insert ⟨k, hkm⟩ ρ := by
              ext x
              constructor
              · intro hxs2
                have himg : collapsePrefix k (by omega) x ∈ insert ⟨k, hkm⟩ ρ :=
                  hs2eq ▸ Finset.mem_image_of_mem _ hxs2
                dsimp only [collapsePrefix] at himg
                split_ifs at himg with hxlt
                · rcases Finset.mem_insert.mp himg with h | h
                  · exact absurd h hne0k
                  · exact absurd h h0ρ
                · exact himg
              · intro hx
                have himg : x ∈ s2.image (collapsePrefix k (by omega)) := hs2eq.symm ▸ hx
                obtain ⟨y, hys2, hyx⟩ := Finset.mem_image.mp himg
                dsimp only [collapsePrefix] at hyx
                split_ifs at hyx with hylt
                · rcases Finset.mem_insert.mp hx with rfl | hxρ
                  · exact absurd hyx hne0k
                  · exact absurd (hyx ▸ hxρ) h0ρ
                · exact hyx ▸ hys2
            have hρkK : insert ⟨k, hkm⟩ ρ ∈ K := hs2_eq_ρk ▸ hs2K
            obtain ⟨s1, hs1K, hs1eq⟩ := Finset.mem_image.mp h0in
            let U1 := s1.filter fun a : Fin m => a.1 < k
            have hU1_lt : ∀ a ∈ U1, a.1 < k := fun a ha => (Finset.mem_filter.mp ha).2
            have hU1_ne : U1.Nonempty := by
              have h0m : (⟨0, by omega⟩ : Fin m) ∈ s1.image (collapsePrefix k (by omega)) :=
                hs1eq.symm ▸ Finset.mem_insert_self _ _
              obtain ⟨a, has1, ha0⟩ := Finset.mem_image.mp h0m
              dsimp only [collapsePrefix] at ha0
              split_ifs at ha0 with halt
              · exact ⟨a, Finset.mem_filter.mpr ⟨has1, halt⟩⟩
              · exfalso; have := congrArg Fin.val ha0; dsimp only at this; omega
            have hs1_eq : s1 = ρ ∪ U1 := by
              ext a
              constructor
              · intro has1
                by_cases halt : a.1 < k
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨has1, halt⟩)
                · have himg : collapsePrefix k (by omega) a ∈ insert ⟨0, by omega⟩ ρ :=
                    hs1eq ▸ Finset.mem_image_of_mem _ has1
                  dsimp only [collapsePrefix] at himg
                  rw [if_neg halt] at himg
                  rcases Finset.mem_insert.mp himg with h | h
                  · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
                  · exact Finset.mem_union_left _ h
              · intro ha
                rcases Finset.mem_union.mp ha with haρ | haU
                · have himg : a ∈ s1.image (collapsePrefix k (by omega)) :=
                    hs1eq.symm ▸ Finset.mem_insert_of_mem haρ
                  obtain ⟨y, hys1, hya⟩ := Finset.mem_image.mp himg
                  dsimp only [collapsePrefix] at hya
                  split_ifs at hya with hylt
                  · exact absurd (hya ▸ haρ) h0ρ
                  · exact hya ▸ hys1
                · exact (Finset.mem_filter.mp haU).1
            obtain ⟨U, hUne, hUlt, hUmem⟩ := hlink k hk1 hkt ρ hρne hρgt ⟨U1, hU1_ne, hU1_lt, hs1_eq ▸ hs1K⟩ hρkK
            refine Finset.mem_image.mpr ⟨insert ⟨k, hkm⟩ (ρ ∪ U), hUmem, ?_⟩
            ext a
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨x, rfl | hxρ | hxU, rfl⟩
              · right; left; simp [collapsePrefix]
              · right; right
                have hxgt := hρgt x hxρ
                have hnot : ¬ (x.1 < k) := by omega
                simp [collapsePrefix, hnot, hxρ]
              · left; simp [collapsePrefix, hUlt x hxU]
            · rintro (rfl | rfl | haρ)
              · obtain ⟨u, hu⟩ := hUne
                exact ⟨u, Or.inr (Or.inr hu), by simp [collapsePrefix, hUlt u hu]⟩
              · exact ⟨⟨k, hkm⟩, Or.inl rfl, by simp [collapsePrefix]⟩
              · have hagt := hρgt a haρ
                have hnot : ¬ (a.1 < k) := by omega
                exact ⟨a, Or.inr (Or.inl haρ), by simp [collapsePrefix, hnot]⟩
        rw [hnext] at hP_step
        exact (ih hk1 (by omega)).trans hP_step
  exact hstep tLen htLen le_rfl

private structure QState (mj : ℕ) where
  mX : ℕ
  X : Finset (Finset (Fin mX))
  q : Fin mj → Fin mX

private lemma build_quotient_tower
    (tLen r D : ℕ) (htLen1 : 1 ≤ tLen) (hD3 : 3 ≤ D)
    (Sub1 : Finset (Finset (Fin (tLen + 2 * r))))
    (hSub1_simp : IsSimpComplex Sub1)
    (hSub1_dim1 : ∀ s ∈ Sub1, s.card ≤ 2)
    (hSub1_tree_edge : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
      ∃ p : Fin (tLen + 2 * r), p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin (tLen + 2 * r))) ∈ Sub1)
    (hSub1_unique_lt : ∀ (y a b : Fin (tLen + 2 * r)),
      a.1 < y.1 → b.1 < y.1 → a.1 < tLen → b.1 < tLen →
      ({a, y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 →
      ({b, y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 → a = b)
    (q1 : Fin (tLen + 2 * r) → Fin (1 + 2 * r))
    (hq1_def : ∀ x : Fin (tLen + 2 * r), q1 x = if hx : x.1 < tLen then ⟨0, by omega⟩ else ⟨1 + (x.1 - tLen), by omega⟩)
    (hSub1_W : ∀ s : Finset (Fin (1 + 2 * r)),
      s ∈ Sub1.image (Finset.image q1) ↔
        s.image (baseWEquiv r) ∈ univ.filter fun t : Finset (Option (Fin r × Fin 2)) =>
          t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1)
    (M : ℕ → ℕ) (SubF : ∀ j, Finset (Finset (Fin (M j))))
    (e1 : Fin (M 1) ≃ Fin (tLen + 2 * r)) (he1_val : ∀ x, (e1 x).1 = x.1)
    (hSubF1 : ∀ s, s ∈ SubF 1 ↔ s.image e1 ∈ Sub1)
    (rStep : ∀ j, 1 ≤ j ∧ j < D → ℕ)
    (eSubStep : ∀ j (h : 1 ≤ j ∧ j < D), (Fin (M j) ⊕ Fin (rStep j h) × Option (Fin (M j))) ≃ Fin (M (j + 1)))
    (SStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) → Finset (Finset (Fin (M j))))
    (hStepSpec : ∀ j (h : 1 ≤ j ∧ j < D),
      (∀ u : Fin (M j), (eSubStep j h (inl u)).1 = u.1) ∧
      (∀ i, ∀ σ ∈ SStep j h i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ SStep j h i) ∧ σ ∈ SubF j) ∧
      (∀ s, s ∈ SubF (j + 1) ↔ s.image (eSubStep j h).symm ∈ ksSimp (SubF j) (SStep j h) (fun _ => id)) ∧
      (∃ (ψ : Fin (rStep j h) → Fin (M j) → Option (Fin (j + 1)) → ℝ)
        (hΨ : ∀ i, C(↥{x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ SStep j h i, ∀ u, 0 < x u → u ∈ σ},
          ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
        (∀ i, ∀ σ ∈ SStep j h i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧
        (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧
        ∀ i, Bijective (hΨ i))) :
    ∃ (MX : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (MX j)))),
      (∃ e : Fin (MX 1) ≃ Option (Fin r × Fin 2), ∀ s, s ∈ X 1 ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, 1 ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (MX j))
        (e' : (Fin (MX j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (MX (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (MX j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P (SubF D) := by
  let qRec : ∀ j : ℕ, QState (M j) := Nat.rec
    ⟨1, ∅, fun _ => ⟨0, Nat.zero_lt_one⟩⟩
    fun j prev =>
      if hj0 : j = 0 then
        let q1' : Fin (M (j + 1)) → Fin (1 + 2 * r) := fun x => q1 (e1 (Fin.cast (by rw [hj0]) x))
        ⟨1 + 2 * r, (SubF (j + 1)).image (Finset.image q1'), q1'⟩
      else if h : 1 ≤ j ∧ j < D then
        let eX := sumOptEquiv prev.mX (rStep j h) (M j)
        let Xnext := (ksSimp prev.X (SStep j h) (fun _ => prev.q)).image (Finset.image eX)
        let qnext : Fin (M (j + 1)) → Fin (prev.mX + rStep j h * (M j + 1)) :=
          fun x => eX (Sum.map prev.q id ((eSubStep j h).symm x))
        ⟨prev.mX + rStep j h * (M j + 1), Xnext, qnext⟩
      else
        ⟨1, ∅, fun _ => ⟨0, Nat.zero_lt_one⟩⟩
  have hInv : ∀ j : ℕ, 1 ≤ j → j ≤ D →
      ∃ _ : tLen ≤ M j,
      IsSimpComplex (SubF j) ∧
      (qRec j).X = (SubF j).image (Finset.image (qRec j).q) ∧
      (∀ x y : Fin (M j), (qRec j).q x = (qRec j).q y ↔ (x.1 < tLen ∧ y.1 < tLen) ∨ x = y) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
        ∃ p : Fin (M j), p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin (M j))) ∈ SubF j) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen) (ρ : Finset (Fin (M j))),
        ρ.Nonempty → (∀ x ∈ ρ, k < x.1) →
        (∃ U : Finset (Fin (M j)), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧ ρ ∪ U ∈ SubF j) →
        insert ⟨k, by omega⟩ ρ ∈ SubF j →
        ∃ U : Finset (Fin (M j)), U.Nonempty ∧ (∀ a ∈ U, a.1 < k) ∧
          insert ⟨k, by omega⟩ (ρ ∪ U) ∈ SubF j) := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _ hjD
      by_cases hj0 : j = 0
      · subst hj0
        have hM1 : M 1 = tLen + 2 * r := by
          have := Fintype.card_congr e1; simpa using this
        have htLe1 : tLen ≤ M 1 := by omega
        have htLe1' : tLen ≤ M (0 + 1) := htLe1
        have hSubF1_simp : IsSimpComplex (SubF 1) := by
          intro s hs
          have hs1 := (hSubF1 s).mp hs
          refine ⟨by obtain ⟨x, hx⟩ := (hSub1_simp _ hs1).1; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx; exact ⟨y, hy⟩,
            fun t hts ht => (hSubF1 t).mpr ((hSub1_simp _ hs1).2 (t.image e1) (Finset.image_subset_image hts) (ht.image _))⟩
        refine ⟨htLe1, hSubF1_simp, rfl, ?_, ?_, ?_⟩
        · intro x y
          change q1 (e1 x) = q1 (e1 y) ↔ (x.1 < tLen ∧ y.1 < tLen) ∨ x = y
          have hx0 := he1_val x
          have hy0 := he1_val y
          rw [hq1_def (e1 x), hq1_def (e1 y)]
          constructor
          · intro h
            split_ifs at h with hx hy hy
            · exact Or.inl ⟨by omega, by omega⟩
            · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
            · exfalso; have := congrArg Fin.val h; dsimp only at this; omega
            · right; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
          · rintro (⟨hx, hy⟩ | rfl)
            · simp [he1_val, hx, hy]
            · rfl
        · intro k hk1 hkt
          obtain ⟨p, hplt, hpSub1⟩ := hSub1_tree_edge k hk1 hkt
          refine ⟨e1.symm p, ?_, (hSubF1 _).mpr ?_⟩
          · have := he1_val (e1.symm p); rw [Equiv.apply_symm_apply] at this; omega
          · rw [Finset.image_insert, Finset.image_singleton, Equiv.apply_symm_apply]
            have hek : e1 ⟨k, by omega⟩ = ⟨k, by omega⟩ := Fin.ext (he1_val ⟨k, by omega⟩)
            rw [hek]; exact hpSub1
        · intro k hk1 hkt ρ hρne hρgt ⟨U1, hU1ne, hU1lt, hρU1⟩ hρq
          exfalso
          have hρq1 : (insert ⟨k, by omega⟩ ρ).image e1 ∈ Sub1 := (hSubF1 _).mp hρq
          have hcard2 : (insert ⟨k, by omega⟩ ρ).card ≤ 2 := by
            rw [← Finset.card_image_of_injective _ e1.injective]; exact hSub1_dim1 _ hρq1
          have hknρ : (⟨k, by omega⟩ : Fin (M 1)) ∉ ρ := fun h => lt_irrefl k (hρgt _ h)
          rw [Finset.card_insert_of_notMem hknρ] at hcard2
          have hρcard1 : ρ.card = 1 := by
            have := Finset.card_pos.mpr hρne; omega
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hρcard1
          have hygt : k < y.1 := hρgt y (Finset.mem_singleton_self y)
          obtain ⟨a, haU1⟩ := hU1ne
          have halt : a.1 < k := hU1lt a haU1
          have hya_sub : ({a, y} : Finset (Fin (M 1))) ⊆ {y} ∪ U1 := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | h
            · exact Finset.mem_union_right _ haU1
            · exact Finset.mem_union_left _ h
          have hya_mem : ({a, y} : Finset (Fin (M 1))) ∈ SubF 1 :=
            (hSubF1_simp _ hρU1).2 _ hya_sub (Finset.insert_nonempty _ _)
          have hya1 : ({e1 a, e1 y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 := by
            have := (hSubF1 _).mp hya_mem
            rwa [Finset.image_insert, Finset.image_singleton] at this
          have hyk1 : ({e1 ⟨k, by omega⟩, e1 y} : Finset (Fin (tLen + 2 * r))) ∈ Sub1 := by
            rwa [Finset.image_insert, Finset.image_singleton] at hρq1
          have heq := hSub1_unique_lt (e1 y) (e1 a) (e1 ⟨k, by omega⟩)
            (by rw [he1_val, he1_val]; omega) (by rw [he1_val, he1_val]; omega)
            (by rw [he1_val]; omega) (by rw [he1_val]; omega) hya1 hyk1
          have : a = ⟨k, by omega⟩ := e1.injective heq
          rw [this] at halt; exact lt_irrefl k halt
      · have hj1 : 1 ≤ j := by omega
        have hjlt : j < D := by omega
        have hpair : 1 ≤ j ∧ j < D := ⟨hj1, hjlt⟩
        obtain ⟨htLeJ, hSubFJ_simp, hXJ_eq, hqJ_iff, htreeJ, hlinkJ⟩ := ih hj1 (by omega)
        obtain ⟨heSub_inl, hS_spec, hSubFnext, _⟩ := hStepSpec j hpair
        have hM_le : M j ≤ M (j + 1) := by
          by_contra hlt; push Not at hlt
          have h1 : (eSubStep j hpair (inl ⟨M (j + 1), hlt⟩)).1 = M (j + 1) := heSub_inl ⟨M (j + 1), hlt⟩
          have h2 := (eSubStep j hpair (inl ⟨M (j + 1), hlt⟩)).2
          omega
        have htLeNext : tLen ≤ M (j + 1) := le_trans htLeJ hM_le
        have hSubFnext_simp : IsSimpComplex (SubF (j + 1)) := by
          intro s hs
          have hks := isSimpComplex_ksSimp hSubFJ_simp (S := SStep j hpair) (f := fun _ => id)
          have hs' := (hSubFnext s).mp hs
          refine ⟨by obtain ⟨x, hx⟩ := (hks _ hs').1; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx; exact ⟨y, hy⟩,
            fun t hts ht => (hSubFnext t).mpr ((hks _ hs').2 (t.image (eSubStep j hpair).symm)
              (Finset.image_subset_image hts) (ht.image _))⟩
        have hqRec_step : qRec (j + 1) =
            ⟨(qRec j).mX + rStep j hpair * (M j + 1),
             (ksSimp (qRec j).X (SStep j hpair) (fun _ => (qRec j).q)).image
               (Finset.image (sumOptEquiv (qRec j).mX (rStep j hpair) (M j))),
             fun x => sumOptEquiv (qRec j).mX (rStep j hpair) (M j)
               (Sum.map (qRec j).q id ((eSubStep j hpair).symm x))⟩ := by
          change (if hj0' : j = 0 then _ else if h' : 1 ≤ j ∧ j < D then _ else _) = _
          rw [dif_neg hj0, dif_pos hpair]
        refine ⟨htLeNext, hSubFnext_simp, ?_, ?_, ?_, ?_⟩
        · rw [hqRec_step]; dsimp only
          ext t
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨s, hsKs, rfl⟩
            have hs' := mem_ksSimp.mp hsKs
            have hlift : ∃ s0 : Finset (Fin (M j) ⊕ Fin (rStep j hpair) × Option (Fin (M j))),
                s0 ∈ ksSimp (SubF j) (SStep j hpair) (fun _ => id) ∧
                s0.image (Sum.map (qRec j).q id) = s := by
              rcases hs'.2 with hXin | ⟨i, σ, hσ, hcone | ⟨k, hcyl⟩⟩
              · obtain ⟨w, hwX, rfl⟩ := Finset.mem_image.mp hXin
                rw [hXJ_eq] at hwX
                obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hwX
                refine ⟨w0.image inl, mem_ksSimp.mpr ⟨(hSubFJ_simp w0 hw0).1.image _,
                  Or.inl (Finset.mem_image_of_mem _ hw0)⟩, ?_⟩
                rw [Finset.image_image, Finset.image_image]; rfl
              · have h1 : s ⊆ (insert (inr (i, none)) (σ.image fun u => inr (i, some u)) :
                    Finset (Fin (M j) ⊕ Fin (rStep j hpair) × Option (Fin (M j)))).image
                      (Sum.map (qRec j).q id) := by
                  rw [Finset.image_insert, Finset.image_image]; exact hcone
                obtain ⟨s0, hs0sub, hs0img⟩ := Finset.subset_image_iff.mp h1
                have hne : s0.Nonempty := by
                  have := hs'.1; rw [← hs0img] at this; exact Finset.image_nonempty.mp this
                exact ⟨s0, mem_ksSimp.mpr ⟨hne, Or.inr ⟨i, σ, hσ, Or.inl hs0sub⟩⟩, hs0img⟩
              · have h1 : s ⊆ ((σ.filter (· ≤ k)).image (fun u => inr (i, some u)) ∪
                    (σ.filter (k ≤ ·)).image (inl ∘ id) :
                    Finset (Fin (M j) ⊕ Fin (rStep j hpair) × Option (Fin (M j)))).image
                      (Sum.map (qRec j).q id) := by
                  rw [Finset.image_union, Finset.image_image, Finset.image_image]; exact hcyl
                obtain ⟨s0, hs0sub, hs0img⟩ := Finset.subset_image_iff.mp h1
                have hne : s0.Nonempty := by
                  have := hs'.1; rw [← hs0img] at this; exact Finset.image_nonempty.mp this
                exact ⟨s0, mem_ksSimp.mpr ⟨hne, Or.inr ⟨i, σ, hσ, Or.inr ⟨k, hs0sub⟩⟩⟩, hs0img⟩
            obtain ⟨s0, hs0Ks, hs0img⟩ := hlift
            refine ⟨s0.image (eSubStep j hpair), (hSubFnext _).mpr ?_, ?_⟩
            · have himg : (s0.image (eSubStep j hpair)).image (eSubStep j hpair).symm = s0 := by
                rw [Finset.image_image]; simp
              rw [himg]; exact hs0Ks
            · rw [Finset.image_image, ← hs0img, Finset.image_image]
              exact Finset.image_congr fun x _ => by simp
          · rintro ⟨s0, hs0, rfl⟩
            have hs0Ks := (hSubFnext s0).mp hs0
            have hs0' := mem_ksSimp.mp hs0Ks
            refine ⟨(s0.image (eSubStep j hpair).symm).image (Sum.map (qRec j).q id), ?_, ?_⟩
            · refine mem_ksSimp.mpr ⟨hs0'.1.image _, ?_⟩
              rcases hs0'.2 with hBin | ⟨i, σ, hσ, hcone | ⟨k, hcyl⟩⟩
              · left
                obtain ⟨w, hwJ, hwimg⟩ := Finset.mem_image.mp hBin
                rw [← hwimg, Finset.image_image]
                refine Finset.mem_image.mpr ⟨w.image (qRec j).q, ?_, ?_⟩
                · rw [hXJ_eq]; exact Finset.mem_image_of_mem _ hwJ
                · rw [Finset.image_image]; rfl
              · right
                refine ⟨i, σ, hσ, Or.inl ?_⟩
                intro z hz
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
                rcases Finset.mem_insert.mp (hcone hx) with rfl | hx'
                · exact Finset.mem_insert_self _ _
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
                  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
              · right
                refine ⟨i, σ, hσ, Or.inr ⟨k, ?_⟩⟩
                intro z hz
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
                rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
            · rw [Finset.image_image, Finset.image_image]; rfl
        · intro x y
          rw [hqRec_step]; dsimp only
          rw [(sumOptEquiv (qRec j).mX (rStep j hpair) (M j)).injective.eq_iff]
          cases hx : (eSubStep j hpair).symm x with
          | inl ux =>
            have hxv : x.1 = ux.1 := by
              have h1 : x = eSubStep j hpair (inl ux) := by rw [← hx, Equiv.apply_symm_apply]
              rw [h1, heSub_inl]
            cases hy : (eSubStep j hpair).symm y with
            | inl uy =>
              have hyv : y.1 = uy.1 := by
                have h1 : y = eSubStep j hpair (inl uy) := by rw [← hy, Equiv.apply_symm_apply]
                rw [h1, heSub_inl]
              simp only [Sum.map_inl, Sum.inl.injEq, hqJ_iff, hxv, hyv]
              constructor
              · rintro (h | rfl)
                · exact Or.inl h
                · right; exact (eSubStep j hpair).symm.injective (hx.trans hy.symm)
              · rintro (h | rfl)
                · exact Or.inl h
                · right; exact Sum.inl.inj (hx.symm.trans hy)
            | inr ry =>
              have hyv : M j ≤ y.1 := by
                by_contra hlt; push Not at hlt
                have h1 : eSubStep j hpair (inl ⟨y.1, hlt⟩) = y := Fin.ext (heSub_inl ⟨y.1, hlt⟩)
                have := congrArg (eSubStep j hpair).symm h1
                rw [Equiv.symm_apply_apply, hy] at this; simp at this
              simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, false_iff, not_or, not_and, not_lt]
              exact ⟨fun _ => le_trans htLeJ hyv, fun hxy => by subst hxy; exact absurd (hx.symm.trans hy) (by simp)⟩
          | inr rx =>
            have hxv : M j ≤ x.1 := by
              by_contra hlt; push Not at hlt
              have h1 : eSubStep j hpair (inl ⟨x.1, hlt⟩) = x := Fin.ext (heSub_inl ⟨x.1, hlt⟩)
              have := congrArg (eSubStep j hpair).symm h1
              rw [Equiv.symm_apply_apply, hx] at this; simp at this
            cases hy : (eSubStep j hpair).symm y with
            | inl uy =>
              simp only [Sum.map_inr, Sum.map_inl, reduceCtorEq, false_iff, not_or, not_and, not_lt]
              exact ⟨fun hlt => absurd hlt (not_lt_of_ge (le_trans htLeJ hxv)),
                fun hxy => by subst hxy; exact absurd (hx.symm.trans hy) (by simp)⟩
            | inr ry =>
              simp only [Sum.map_inr, id_eq, Sum.inr.injEq]
              constructor
              · intro h; right; exact (eSubStep j hpair).symm.injective (hx.trans (h ▸ hy.symm))
              · rintro (⟨hlt, _⟩ | rfl)
                · exact absurd hlt (not_lt_of_ge (le_trans htLeJ hxv))
                · exact Sum.inr.inj (hx.symm.trans hy)
        · intro k hk1 hkt
          obtain ⟨p, hplt, hpk⟩ := htreeJ k hk1 hkt
          refine ⟨eSubStep j hpair (inl p), by rw [heSub_inl]; exact hplt, (hSubFnext _).mpr ?_⟩
          have hk_eq : (⟨k, by omega⟩ : Fin (M (j + 1))) = eSubStep j hpair (inl ⟨k, by omega⟩) :=
            Fin.ext (heSub_inl ⟨k, by omega⟩).symm
          rw [hk_eq, Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          refine mem_ksSimp.mpr ⟨Finset.insert_nonempty _ _, Or.inl ?_⟩
          refine Finset.mem_image.mpr ⟨{p, ⟨k, by omega⟩}, hpk, ?_⟩
          rw [Finset.image_insert, Finset.image_singleton]
        · intro k hk1 hkt ρ hρne hρgt hU1 hρq
          exact link_step_ksSimp htLeJ hM_le (SubF j) hSubFJ_simp (SubF (j + 1)) (SStep j hpair)
            (eSubStep j hpair) heSub_inl (fun i σ hσ => (hS_spec i σ hσ).2.2) hSubFnext
            (fun k' hk' => by
              by_cases hk'0 : k' = 0
              · intro ρ' _ _ ⟨U', hU'ne, hU'lt, _⟩ _
                obtain ⟨a, ha⟩ := hU'ne; have := hU'lt a ha; omega
              · exact hlinkJ k' (by omega) hk')
            k hkt ρ hρne hρgt hU1 hρq
  refine ⟨fun j => (qRec j).mX, fun j => (qRec j).X, ?_, ?_, ?_⟩
  · have hqRec_one : qRec 1 = ⟨1 + 2 * r, (SubF 1).image (Finset.image fun x => q1 (e1 x)), fun x => q1 (e1 x)⟩ := by
      change (if hj0' : 0 = 0 then _ else if h' : 1 ≤ 0 ∧ 0 < D then _ else _) = _
      rw [dif_pos rfl]
      rfl
    have hX1_eq : (SubF 1).image (Finset.image fun x => q1 (e1 x)) = Sub1.image (Finset.image q1) := by
      ext t; simp only [Finset.mem_image]
      constructor
      · rintro ⟨s0, hs0, rfl⟩
        refine ⟨s0.image e1, (hSubF1 s0).mp hs0, ?_⟩
        rw [Finset.image_image]; rfl
      · rintro ⟨s1, hs1, rfl⟩
        refine ⟨s1.image e1.symm, (hSubF1 _).mpr ?_, ?_⟩
        · have : (s1.image e1.symm).image e1 = s1 := by rw [Finset.image_image]; simp
          rw [this]; exact hs1
        · rw [Finset.image_image]
          exact Finset.image_congr fun x _ => by simp
    have hb : ∃ e : Fin (qRec 1).mX ≃ Option (Fin r × Fin 2), ∀ s : Finset (Fin (qRec 1).mX),
        s ∈ (qRec 1).X ↔ s.image e ∈ univ.filter fun t : Finset (Option (Fin r × Fin 2)) =>
          t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1 := by
      rw [hqRec_one]
      refine ⟨baseWEquiv r, fun s => ?_⟩
      dsimp only
      rw [hX1_eq]
      exact hSub1_W s
    exact hb
  · intro j hj1 hjD
    have hpair : 1 ≤ j ∧ j < D := ⟨hj1, hjD⟩
    have hj0 : j ≠ 0 := by omega
    obtain ⟨_, hS_spec, _, hPL⟩ := hStepSpec j hpair
    obtain ⟨_, _, hXJ_eq, _⟩ := hInv j hj1 (by omega)
    let eX := sumOptEquiv (qRec j).mX (rStep j hpair) (M j)
    have hqRec_step : qRec (j + 1) =
        ⟨(qRec j).mX + rStep j hpair * (M j + 1),
         (ksSimp (qRec j).X (SStep j hpair) (fun _ => (qRec j).q)).image (Finset.image eX),
         fun x => eX (Sum.map (qRec j).q id ((eSubStep j hpair).symm x))⟩ := by
      change (if hj0' : j = 0 then _ else if h' : 1 ≤ j ∧ j < D then _ else _) = _
      rw [dif_neg hj0, dif_pos hpair]
    have hstepEx : ∃ e' : (Fin (qRec j).mX ⊕ Fin (rStep j hpair) × Option (Fin (M j))) ≃ Fin (qRec (j + 1)).mX,
        ∀ s, s ∈ (qRec (j + 1)).X ↔
          s.image e'.symm ∈ ksSimp (qRec j).X (SStep j hpair) (fun _ => (qRec j).q) := by
      rw [hqRec_step]
      refine ⟨eX, fun s => ?_⟩
      dsimp only
      constructor
      · intro hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        have : (t.image eX).image eX.symm = t := by rw [Finset.image_image]; simp
        rw [this]; exact ht
      · intro hs
        refine Finset.mem_image.mpr ⟨s.image eX.symm, hs, ?_⟩
        rw [Finset.image_image]; simp
    obtain ⟨e', he'⟩ := hstepEx
    refine ⟨rStep j hpair, M j, SStep j hpair, fun _ => (qRec j).q, e', ?_, hPL, he'⟩
    intro i σ hσ
    have hs := hS_spec i σ hσ
    refine ⟨hs.1, hs.2.1, ?_⟩
    have h1 := Finset.mem_image_of_mem (Finset.image (qRec j).q) hs.2.2
    rw [← hXJ_eq] at h1
    exact h1
  · intro P hiso hcol hPXD
    obtain ⟨htLeD, hSubFD_simp, hXD_eq, hqD_iff, htreeD, hlinkD⟩ := hInv D (by omega) le_rfl
    have hcolD : ∀ {C : Finset (Finset (Fin (M D)))} (σ τ : Finset (Fin (M D))), IsSimpComplex C →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (P C ↔ P ((C.erase σ).erase τ)) := fun {C} σ τ hC h2 h3 h4 h5 h6 => by
      convert hcol (C := C) σ τ hC h2 h3 h4 h5 h6
    have hP_pref := P_contract_prefix tLen htLen1 htLeD (SubF D) hSubFD_simp htreeD hlinkD (P (Z := Fin (M D))) @hcolD
    let Kcol := (SubF D).image (Finset.image (collapsePrefix tLen (by omega)))
    have hq_comp : ∀ x : Fin (M D), (qRec D).q (collapsePrefix tLen (by omega) x) = (qRec D).q x := by
      intro x
      dsimp only [collapsePrefix]
      split_ifs with hx
      · exact (hqD_iff _ _).mpr (Or.inl ⟨by change 0 < tLen; omega, hx⟩)
      · rfl
    have hq_inj_on : ∀ a b : Fin (M D), (a.1 = 0 ∨ tLen ≤ a.1) → (b.1 = 0 ∨ tLen ≤ b.1) →
        (qRec D).q a = (qRec D).q b → a = b := by
      intro a b ha hb heq
      rcases (hqD_iff a b).mp heq with ⟨halt, hblt⟩ | hab
      · rcases ha with ha0 | hage
        · rcases hb with hb0 | hbge
          · exact Fin.ext (ha0.trans hb0.symm)
          · omega
        · omega
      · exact hab
    have hmap : ∀ s ∈ Kcol, s.image (qRec D).q ∈ (qRec D).X := by
      intro s hs
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      rw [hXD_eq, Finset.image_image]
      refine Finset.mem_image.mpr ⟨s0, hs0, Finset.image_congr fun x _ => (hq_comp x).symm⟩
    have hsurj : ∀ t ∈ (qRec D).X, ∃ s ∈ Kcol, s.image (qRec D).q = t := by
      intro t ht
      rw [hXD_eq] at ht
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨s0.image (collapsePrefix tLen (by omega)), Finset.mem_image_of_mem _ hs0, ?_⟩
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ => hq_comp x
    have hinj_sub : ∀ s1 ∈ Kcol, ∀ s2 ∈ Kcol, s1.image (qRec D).q ⊆ s2.image (qRec D).q → s1 ⊆ s2 := by
      intro s1 hs1 s2 hs2 hsub x hx1
      have hok : ∀ s ∈ Kcol, ∀ z ∈ s, z.1 = 0 ∨ tLen ≤ z.1 := by
        intro s hs z hz
        obtain ⟨s0, _, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
        dsimp only [collapsePrefix]; split_ifs with hw
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      have hx2 := hsub (Finset.mem_image_of_mem (qRec D).q hx1)
      obtain ⟨y, hy2, hyx⟩ := Finset.mem_image.mp hx2
      have : y = x := hq_inj_on y x (hok s2 hs2 y hy2) (hok s1 hs1 x hx1) hyx
      exact this ▸ hy2
    have hbij_face : Function.Bijective (fun a : {s : Finset (Fin (M D)) // s ∈ Kcol} =>
        (⟨a.1.image (qRec D).q, hmap a.1 a.2⟩ : {t : Finset (Fin (qRec D).mX) // t ∈ (qRec D).X})) := by
      constructor
      · intro a b hab
        have heq : a.1.image (qRec D).q = b.1.image (qRec D).q := congrArg Subtype.val hab
        exact Subtype.ext (Finset.Subset.antisymm (hinj_sub a.1 a.2 b.1 b.2 (heq ▸ Finset.Subset.rfl))
          (hinj_sub b.1 b.2 a.1 a.2 (heq.symm ▸ Finset.Subset.rfl)))
      · rintro ⟨t, ht⟩
        obtain ⟨s, hs, rfl⟩ := hsurj t ht
        exact ⟨⟨s, hs⟩, rfl⟩
    let eFace := Equiv.ofBijective _ hbij_face
    have heFace : ∀ a b : {t : Finset (Fin (qRec D).mX) // t ∈ (qRec D).X},
        a.1 ⊆ b.1 ↔ (eFace.symm a).1 ⊆ (eFace.symm b).1 := by
      intro a b
      have ha : (eFace.symm a).1.image (qRec D).q = a.1 := congrArg Subtype.val (eFace.apply_symm_apply a)
      have hb : (eFace.symm b).1.image (qRec D).q = b.1 := congrArg Subtype.val (eFace.apply_symm_apply b)
      constructor
      · intro h; exact hinj_sub _ (eFace.symm a).2 _ (eFace.symm b).2 (ha ▸ hb ▸ h)
      · intro h; rw [← ha, ← hb]; exact Finset.image_subset_image h
    exact hP_pref.mpr (hiso eFace.symm heFace hPXD)

set_option maxHeartbeats 1000000 in
private lemma stepSpec_of_cells
    {N m1 D : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {Sub1 : Finset (Finset (Fin m1))} (hSub1_simp : IsSimpComplex Sub1)
    {M : ℕ → ℕ} {subCell : ∀ j, Finset (Fin N) → Finset (Finset (Fin (M j)))}
    {e1 : Fin (M 1) ≃ Fin m1}
    (SubF : ∀ j, Finset (Finset (Fin (M j))))
    (hSubF_def : ∀ j, SubF j = (F.filter fun σ => σ.card ≤ j + 1).biUnion (subCell j))
    (hSubF1 : ∀ s, s ∈ SubF 1 ↔ s.image e1 ∈ Sub1)
    (hSteps : ∀ j, 1 ≤ j → j < D → ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2))
      (eS : (Fin (M j) ⊕ Fin r' × Option (Fin (M j))) ≃ Fin (M (j + 1))),
      let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (subCell j)
      let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
        (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
          s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
      let B := {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R i := {x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
      (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧
      (∀ σ ∈ F, σ.card ≤ j + 1 → subCell (j + 1) σ = (subCell j σ).image (image (eS ∘ inl))) ∧
      (∀ i, subCell (j + 1) (eC i).1 = (cc i).image (image eS)) ∧
      ∃ (ψ : Fin r' → Fin (M j) → Option (Fin (j + 1)) → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
        (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) :
    let rStep : ∀ j, 1 ≤ j ∧ j < D → ℕ := fun j h => Classical.choose (hSteps j h.1 h.2)
    let eCellStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) ≃ F.filter (fun σ => σ.card = j + 2) :=
      fun j h => Classical.choose (Classical.choose_spec (hSteps j h.1 h.2))
    let eSubStep : ∀ j (h : 1 ≤ j ∧ j < D),
        (Fin (M j) ⊕ Fin (rStep j h) × Option (Fin (M j))) ≃ Fin (M (j + 1)) :=
      fun j h => Classical.choose (Classical.choose_spec (Classical.choose_spec (hSteps j h.1 h.2)))
    let SStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) → Finset (Finset (Fin (M j))) :=
      fun j h i => (((eCellStep j h i).1).powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (subCell j)
    ∀ j (h : 1 ≤ j ∧ j < D),
      (∀ u : Fin (M j), (eSubStep j h (inl u)).1 = u.1) ∧
      (∀ i, ∀ σ ∈ SStep j h i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ SStep j h i) ∧ σ ∈ SubF j) ∧
      (∀ s, s ∈ SubF (j + 1) ↔ s.image (eSubStep j h).symm ∈ ksSimp (SubF j) (SStep j h) (fun _ => id)) ∧
      (∃ (ψ : Fin (rStep j h) → Fin (M j) → Option (Fin (j + 1)) → ℝ)
        (hΨ : ∀ i, C(↥{x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ SStep j h i, ∀ u, 0 < x u → u ∈ σ},
          ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
        (∀ i, ∀ σ ∈ SStep j h i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧
        (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧
        ∀ i, Bijective (hΨ i)) := by
  intro rStep eCellStep eSubStep SStep
  have hSubF_ne : ∀ j : ℕ, 1 ≤ j → j ≤ D → ∀ s ∈ SubF j, s.Nonempty := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _ hjD s hs
      by_cases hj0 : j = 0
      · subst hj0
        have hs1 := (hSubF1 s).mp hs
        obtain ⟨x, hx⟩ := (hSub1_simp _ hs1).1
        obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx
        exact ⟨y, hy⟩
      · have hj1 : 1 ≤ j := by omega
        have hjlt : j < D := by omega
        have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSteps j hj1 hjlt)))
        dsimp only at hsp
        rw [hSubF_def (j + 1)] at hs
        obtain ⟨σ, hσfilt, hsσ⟩ := Finset.mem_biUnion.mp hs
        have hσ' := Finset.mem_filter.mp hσfilt
        by_cases hle : σ.card ≤ j + 1
        · rw [hsp.2.2.1 σ hσ'.1 hle] at hsσ
          obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hsσ
          have hs0_in : s0 ∈ SubF j := by
            rw [hSubF_def j]; exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, hle⟩, hs0⟩
          exact (ih hj1 (by omega) s0 hs0_in).image _
        · have heq : σ.card = j + 2 := by omega
          let i := (eCellStep j ⟨hj1, hjlt⟩).symm ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, heq⟩⟩
          have hi_eq : (eCellStep j ⟨hj1, hjlt⟩ i).1 = σ :=
            congrArg Subtype.val ((eCellStep j ⟨hj1, hjlt⟩).apply_symm_apply _)
          rw [← hi_eq, hsp.2.2.2.1 i] at hsσ
          obtain ⟨t, htcc, rfl⟩ := Finset.mem_image.mp hsσ
          exact (Finset.mem_filter.mp htcc).2.1.image _
  intro j h
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSteps j h.1 h.2)))
  dsimp only at hsp
  have hS_sub : ∀ i, ∀ s ∈ SStep j h i, s ∈ SubF j := by
    intro i s hs
    obtain ⟨τ, hτfilt, hsτ⟩ := Finset.mem_biUnion.mp hs
    have hτ' := Finset.mem_filter.mp hτfilt
    have hσF : (eCellStep j h i).1 ∈ F := (Finset.mem_filter.mp (eCellStep j h i).2).1
    have hτF : τ ∈ F := (hF _ hσF).2 τ (Finset.mem_powerset.mp hτ'.1) hτ'.2.1
    rw [hSubF_def j]
    exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτF, hτ'.2.2⟩, hsτ⟩
  refine ⟨hsp.1, fun i σ hσ => ⟨(hsp.2.1 i σ hσ).1, (hsp.2.1 i σ hσ).2, hS_sub i σ hσ⟩, ?_, hsp.2.2.2.2⟩
  intro s
  have hle_split : ∀ σ ∈ F, σ.card ≤ j + 2 ↔ σ.card ≤ j + 1 ∨ σ.card = j + 2 := fun _ _ => by omega
  constructor
  · intro hs
    rw [hSubF_def (j + 1)] at hs
    obtain ⟨σ, hσfilt, hsσ⟩ := Finset.mem_biUnion.mp hs
    have hσ' := Finset.mem_filter.mp hσfilt
    rcases (hle_split σ hσ'.1).mp hσ'.2 with hle | heq
    · rw [hsp.2.2.1 σ hσ'.1 hle] at hsσ
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hsσ
      have hs0_SubF : s0 ∈ SubF j := by
        rw [hSubF_def j]; exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, hle⟩, hs0⟩
      have himg : (s0.image (eSubStep j h ∘ inl)).image (eSubStep j h).symm = s0.image inl := by
        rw [Finset.image_image]; exact Finset.image_congr fun u _ => by simp
      rw [himg]
      have hs0ne : s0.Nonempty := hSubF_ne j h.1 (by omega) s0 hs0_SubF
      exact mem_ksSimp.mpr ⟨hs0ne.image _, Or.inl (Finset.mem_image_of_mem _ hs0_SubF)⟩
    · let i := (eCellStep j h).symm ⟨σ, Finset.mem_filter.mpr ⟨hσ'.1, heq⟩⟩
      have hi_eq : (eCellStep j h i).1 = σ := congrArg Subtype.val ((eCellStep j h).apply_symm_apply _)
      rw [← hi_eq, hsp.2.2.2.1 i] at hsσ
      obtain ⟨t, htcc, rfl⟩ := Finset.mem_image.mp hsσ
      have himg : (t.image (eSubStep j h)).image (eSubStep j h).symm = t := by rw [Finset.image_image]; simp
      rw [himg]
      have ht' := (Finset.mem_filter.mp htcc).2
      refine mem_ksSimp.mpr ⟨ht'.1, ?_⟩
      rcases ht'.2 with hSin | hrest
      · left
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hSin
        exact Finset.mem_image_of_mem _ (hS_sub i w hwS)
      · exact Or.inr ⟨i, hrest⟩
  · intro hsKs
    have hs' := mem_ksSimp.mp hsKs
    rw [hSubF_def (j + 1)]
    rcases hs'.2 with hSubin | ⟨i, σ, hσS, hrest⟩
    · obtain ⟨w, hwSub, hwimg⟩ := Finset.mem_image.mp hSubin
      rw [hSubF_def j] at hwSub
      obtain ⟨τ, hτfilt, hwτ⟩ := Finset.mem_biUnion.mp hwSub
      have hτ' := Finset.mem_filter.mp hτfilt
      refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ'.1, by omega⟩, ?_⟩
      rw [hsp.2.2.1 τ hτ'.1 hτ'.2]
      refine Finset.mem_image.mpr ⟨w, hwτ, ?_⟩
      have h1 : s = (s.image (eSubStep j h).symm).image (eSubStep j h) := (image_symm_image' _ _).symm
      exact Finset.image_image.symm.trans ((congrArg (Finset.image (eSubStep j h)) hwimg).trans h1.symm)
    · have hσF : (eCellStep j h i).1 ∈ F := (Finset.mem_filter.mp (eCellStep j h i).2).1
      have hσc : (eCellStep j h i).1.card = j + 2 := (Finset.mem_filter.mp (eCellStep j h i).2).2
      refine Finset.mem_biUnion.mpr ⟨(eCellStep j h i).1, Finset.mem_filter.mpr ⟨hσF, by omega⟩, ?_⟩
      rw [hsp.2.2.2.1 i]
      refine Finset.mem_image.mpr ⟨s.image (eSubStep j h).symm, ?_, image_symm_image' _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.1, Or.inr ⟨σ, hσS, hrest⟩⟩

/-! Hypotheses of sub-reduction R1 -/

def H1 : Prop :=
  ∀ N (F : Finset (Finset (Fin N))), (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
  ∀ m1 (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1),
  let dom : Fin N ⊕ Finset (Fin N) × Fin 2 → Prop | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2
  (∀ x y, dom x → dom y → φ x = φ y → x = y) →
  let c1 (σ : Finset (Fin N)) : Finset (Finset (Fin m1)) :=
    if h1 : σ.Nonempty ∧ σ.card = 1 then {{φ (inl (σ.min' h1.1))}}
    else if h2 : σ.Nonempty ∧ σ.card = 2 then
      let a := φ (inl (σ.min' h2.1)); let b := φ (inr (σ, 0)); let c := φ (inr (σ, 1)); let d := φ (inl (σ.max' h2.1))
      {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}} else ∅
  ∃ (M : ℕ → ℕ) (C : ∀ j, Finset (Fin N) → Finset (Finset (Fin (M j)))),
  (∃ e1 : Fin (M 1) ≃ Fin m1, (∀ x, (e1 x).1 = x.1) ∧ ∀ σ s, s ∈ C 1 σ ↔ s.image e1 ∈ c1 σ) ∧
  ∀ j, 1 ≤ j → j < max 3 N → ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2))
    (eS : (Fin (M j) ⊕ Fin r' × Option (Fin (M j))) ≃ Fin (M (j + 1))),
  let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (C j)
  let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
    (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
      s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
  let B := {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let R i := {x : Fin (M j) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
  (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧
  (∀ σ ∈ F, σ.card ≤ j + 1 → C (j + 1) σ = (C j σ).image (image (eS ∘ inl))) ∧
  (∀ i, C (j + 1) (eC i).1 = (cc i).image (image eS)) ∧
  ∃ (ψ : Fin r' → Fin (M j) → Option (Fin (j + 1)) → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
    (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)

def H2 : Prop :=
  let ic {Z : Type} (A : Finset (Finset Z)) := ∀ s ∈ A, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ A
  ∀ N (F : Finset (Finset (Fin N))), ic F →
  ∀ m1 (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1),
  let dom : Fin N ⊕ Finset (Fin N) × Fin 2 → Prop | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2
  (∀ x y, dom x → dom y → φ x = φ y → x = y) →
  let c1 (σ : Finset (Fin N)) : Finset (Finset (Fin m1)) :=
    if h1 : σ.Nonempty ∧ σ.card = 1 then {{φ (inl (σ.min' h1.1))}}
    else if h2 : σ.Nonempty ∧ σ.card = 2 then
      let a := φ (inl (σ.min' h2.1)); let b := φ (inr (σ, 0)); let c := φ (inr (σ, 1)); let d := φ (inl (σ.max' h2.1))
      {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}} else ∅
  ∀ (M : ℕ → ℕ) (C : ∀ j, Finset (Fin N) → Finset (Finset (Fin (M j)))),
  (∃ e1 : Fin (M 1) ≃ Fin m1, (∀ x, (e1 x).1 = x.1) ∧ ∀ σ s, s ∈ C 1 σ ↔ s.image e1 ∈ c1 σ) →
  (∀ j, 1 ≤ j → j < max 3 N → ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2))
    (eS : (Fin (M j) ⊕ Fin r' × Option (Fin (M j))) ≃ Fin (M (j + 1))),
  let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (C j)
  let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
    (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
      s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
  (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ σ ∈ F, σ.card ≤ j + 1 → C (j + 1) σ = (C j σ).image (image (eS ∘ inl))) ∧
  ∀ i, C (j + 1) (eC i).1 = (cc i).image (image eS)) →
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
  (∀ {Z Y : Type} {A : Finset (Finset Z)} {B : Finset (Finset Y)} (e : A ≃ B), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P A → P B) →
  (∀ {Z : Type} {A : Finset (Finset Z)} (σ τ), ic A → σ ∈ A → τ ∈ A → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) → (P A ↔ P ((A.erase σ).erase τ))) →
  P (F.biUnion (C (max 3 N))) → P F

/-! Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1.H1
  intro N F hF hcontr
  -- Step 1: Spanning tree order on V0
  obtain ⟨k0, hk0, vTree, parent, hplt, hpedge⟩ := exists_spanning_order F hF hcontr
  let V0 : Finset (Fin N) := univ.filter fun v : Fin N => ({v} : Finset (Fin N)) ∈ F
  let tLen : ℕ := 3 * k0 - 2
  have htLen1 : 1 ≤ tLen := by omega
  let treeEdge : ∀ i : Fin k0, 0 < i.1 → Finset (Fin N) := fun i hi =>
    {(vTree (parent i hi)).1, (vTree i).1}
  have htreeEdge_ne : ∀ i hi, (vTree (parent i hi)).1 ≠ (vTree i).1 := by
    intro i hi h
    have heq : parent i hi = i := vTree.injective (Subtype.ext h)
    have := hplt i hi
    rw [heq] at this; exact lt_irrefl _ this
  have htreeEdge_card : ∀ i hi, (treeEdge i hi).card = 2 := by
    intro i hi; exact Finset.card_pair (htreeEdge_ne i hi)
  have htreeEdge_uniq : ∀ (i1 i2 : Fin k0) (hi1 : 0 < i1.1) (hi2 : 0 < i2.1),
      treeEdge i1 hi1 = treeEdge i2 hi2 → i1 = i2 := by
    intro i1 i2 hi1 hi2 heq
    have hmem1 : (vTree i1).1 ∈ treeEdge i2 hi2 := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmem2 : (vTree i2).1 ∈ treeEdge i1 hi1 := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · rcases Finset.mem_insert.mp hmem2 with h2 | h2
      · have hp1 : i1 = parent i2 hi2 := vTree.injective (Subtype.ext h1)
        have hp2 : i2 = parent i1 hi1 := vTree.injective (Subtype.ext h2)
        have := hplt i1 hi1; have := hplt i2 hi2
        rw [← hp1] at this; rw [← hp2] at ‹(parent i1 hi1).1 < i1.1›; omega
      · exact (vTree.injective (Subtype.ext (Finset.mem_singleton.mp h2))).symm
    · exact vTree.injective (Subtype.ext (Finset.mem_singleton.mp h1))
  let T_edges : Finset (Finset (Fin N)) :=
    (univ.filter fun i : Fin k0 => 0 < i.1).attach.image fun x =>
      treeEdge x.1 (Finset.mem_filter (p := fun i : Fin k0 => 0 < i.1) |>.mp x.2).2
  have hmem_T_edges : ∀ e, e ∈ T_edges ↔ ∃ (i : Fin k0) (hi : 0 < i.1), treeEdge i hi = e := by
    intro e; simp only [T_edges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]
  let E_non : Finset (Finset (Fin N)) := (F.filter fun s => s.card = 2) \ T_edges
  let r : ℕ := E_non.card
  let eNon : Fin r ≃ E_non := (Fintype.equivFinOfCardEq (Fintype.card_coe E_non)).symm
  let m1 : ℕ := tLen + 2 * r
  have hm1_pos : 0 < m1 := by omega
  -- Define eVerts and eMid
  let eVerts : Fin N → Fin m1 := fun v =>
    if hv : ({v} : Finset (Fin N)) ∈ F then
      ⟨3 * (vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).1, by
        have := (vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).2; omega⟩
    else ⟨0, hm1_pos⟩
  let eMid : Finset (Fin N) → Fin 2 → Fin m1 := fun e b =>
    if hT : ∃ (i : Fin k0) (hi : 0 < i.1), treeEdge i hi = e then
      let i := Classical.choose hT
      let hi := Classical.choose (Classical.choose_spec hT)
      have he_eq : treeEdge i hi = e := Classical.choose_spec (Classical.choose_spec hT)
      have he_ne : e.Nonempty := he_eq ▸ Finset.insert_nonempty _ _
      if e.min' he_ne = (vTree (parent i hi)).1 then
        if b.1 = 0 then ⟨3 * i.1 - 2, by have := i.2; omega⟩
        else ⟨3 * i.1 - 1, by have := i.2; omega⟩
      else
        if b.1 = 0 then ⟨3 * i.1 - 1, by have := i.2; omega⟩
        else ⟨3 * i.1 - 2, by have := i.2; omega⟩
    else if hN : e ∈ E_non then
      ⟨tLen + 2 * (eNon.symm ⟨e, hN⟩).1 + b.1, by
        have := (eNon.symm ⟨e, hN⟩).2; have := b.2; omega⟩
    else ⟨0, hm1_pos⟩
  -- Helper: eVerts on vTree i is 3 * i.1
  have heVerts_tree : ∀ i : Fin k0, eVerts (vTree i).1 = ⟨3 * i.1, by have := i.2; omega⟩ := by
    intro i
    have hv : ({(vTree i).1} : Finset (Fin N)) ∈ F := (Finset.mem_filter.mp (vTree i).2).2
    dsimp only [eVerts]
    rw [dif_pos hv]
    ext; dsimp only
    have hsym : vTree.symm ⟨(vTree i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩ = i :=
      vTree.symm_apply_apply i
    rw [hsym]
  -- Verify the 3 injectivity / disjointness properties of (eVerts, eMid)
  have heVerts_inj : ∀ u v : Fin N, ({u} : Finset (Fin N)) ∈ F → ({v} : Finset (Fin N)) ∈ F →
      eVerts u = eVerts v → u = v := by
    intro u v hu hv heq
    dsimp only [eVerts] at heq
    rw [dif_pos hu, dif_pos hv] at heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hidx : vTree.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
        vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (vTree.symm.injective hidx)
  have heMid_tree_spec : ∀ (i : Fin k0) (hi : 0 < i.1) (b : Fin 2),
      let e := treeEdge i hi
      let he_ne : e.Nonempty := Finset.insert_nonempty _ _
      eMid e b =
        if e.min' he_ne = (vTree (parent i hi)).1 then
          if b.1 = 0 then ⟨3 * i.1 - 2, by have := i.2; omega⟩
          else ⟨3 * i.1 - 1, by have := i.2; omega⟩
        else
          if b.1 = 0 then ⟨3 * i.1 - 1, by have := i.2; omega⟩
          else ⟨3 * i.1 - 2, by have := i.2; omega⟩ := by
    intro i hi b
    have hT : ∃ (i' : Fin k0) (hi' : 0 < i'.1), treeEdge i' hi' = treeEdge i hi := ⟨i, hi, rfl⟩
    dsimp only [eMid]
    rw [dif_pos hT]
    have hi_eq : Classical.choose hT = i :=
      htreeEdge_uniq _ i (Classical.choose (Classical.choose_spec hT)) hi
        (Classical.choose_spec (Classical.choose_spec hT))
    simp only [hi_eq]
  have heMid_non_spec : ∀ (e : Finset (Fin N)) (hN : e ∈ E_non) (b : Fin 2),
      eMid e b = ⟨tLen + 2 * (eNon.symm ⟨e, hN⟩).1 + b.1, by have := (eNon.symm ⟨e, hN⟩).2; have := b.2; omega⟩ := by
    intro e hN b
    have hnT : ¬ ∃ (i : Fin k0) (hi : 0 < i.1), treeEdge i hi = e := by
      rw [← hmem_T_edges]; exact (Finset.mem_sdiff.mp hN).2
    dsimp only [eMid]
    rw [dif_neg hnT, dif_pos hN]
  have heMid_inj : ∀ e1 e2 : Finset (Fin N), ∀ b1 b2 : Fin 2,
      e1 ∈ F → e1.card = 2 → e2 ∈ F → e2.card = 2 →
      eMid e1 b1 = eMid e2 b2 → e1 = e2 ∧ b1 = b2 := by
    intro e1 e2 b1 b2 he1 hc1 he2 hc2 heq
    have hval := congrArg Fin.val heq
    by_cases hT1 : e1 ∈ T_edges <;> by_cases hT2 : e2 ∈ T_edges
    · obtain ⟨i1, hi1, rfl⟩ := (hmem_T_edges e1).mp hT1
      obtain ⟨i2, hi2, rfl⟩ := (hmem_T_edges e2).mp hT2
      rw [heMid_tree_spec i1 hi1 b1, heMid_tree_spec i2 hi2 b2] at hval
      have hi_eq : i1 = i2 := by
        apply Fin.ext
        split_ifs at hval <;> (dsimp only at hval; omega)
      subst hi_eq
      refine ⟨rfl, Fin.ext ?_⟩
      split_ifs at hval <;> (dsimp only at hval; have := b1.2; have := b2.2; omega)
    · obtain ⟨i1, hi1, rfl⟩ := (hmem_T_edges e1).mp hT1
      have hN2 : e2 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he2, hc2⟩, hT2⟩
      rw [heMid_tree_spec i1 hi1 b1, heMid_non_spec e2 hN2 b2] at hval
      exfalso; have := i1.2; split_ifs at hval <;> (dsimp only [tLen] at hval; omega)
    · have hN1 : e1 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he1, hc1⟩, hT1⟩
      obtain ⟨i2, hi2, rfl⟩ := (hmem_T_edges e2).mp hT2
      rw [heMid_non_spec e1 hN1 b1, heMid_tree_spec i2 hi2 b2] at hval
      exfalso; have := i2.2; split_ifs at hval <;> (dsimp only [tLen] at hval; omega)
    · have hN1 : e1 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he1, hc1⟩, hT1⟩
      have hN2 : e2 ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he2, hc2⟩, hT2⟩
      rw [heMid_non_spec e1 hN1 b1, heMid_non_spec e2 hN2 b2] at hval
      dsimp only at hval
      have hj : eNon.symm ⟨e1, hN1⟩ = eNon.symm ⟨e2, hN2⟩ := Fin.ext (by have := b1.2; have := b2.2; omega)
      have he_eq : e1 = e2 := congrArg Subtype.val (eNon.symm.injective hj)
      have hb_eq : b1 = b2 := Fin.ext (by have := b1.2; have := b2.2; omega)
      exact ⟨he_eq, hb_eq⟩
  have heVerts_ne_eMid : ∀ v : Fin N, ({v} : Finset (Fin N)) ∈ F →
      ∀ e ∈ F, e.card = 2 → ∀ b : Fin 2, eVerts v ≠ eMid e b := by
    intro v hv e he hc b heq
    have hval := congrArg Fin.val heq
    dsimp only [eVerts] at hval
    rw [dif_pos hv] at hval
    by_cases hT : e ∈ T_edges
    · obtain ⟨i, hi, rfl⟩ := (hmem_T_edges e).mp hT
      rw [heMid_tree_spec i hi b] at hval
      split_ifs at hval <;> (dsimp only at hval; omega)
    · have hN : e ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he, hc⟩, hT⟩
      rw [heMid_non_spec e hN b] at hval
      dsimp only [tLen] at hval
      have := (vTree.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).2
      omega
  -- Combine (eVerts, eMid) into φ : Fin N ⊕ Finset (Fin N) × Fin 2 -> Fin m1
  let φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1
    | inl v => eVerts v
    | inr (e, b) => eMid e b
  have hφ_inj : ∀ x y : Fin N ⊕ Finset (Fin N) × Fin 2,
      (match x with | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2) →
      (match y with | inl v => ({v} : Finset _) ∈ F | inr (e, _) => e ∈ F ∧ e.card = 2) →
      φ x = φ y → x = y := by
    intro x y hx hy heq
    rcases x with u | ⟨e1, b1⟩ <;> rcases y with v | ⟨e2, b2⟩
    · exact congrArg inl (heVerts_inj u v hx hy heq)
    · exact absurd heq (heVerts_ne_eMid u hx e2 hy.1 hy.2 b2)
    · exact absurd heq.symm (heVerts_ne_eMid v hy e1 hx.1 hx.2 b1)
    · obtain ⟨he, hb⟩ := heMid_inj e1 e2 b1 b2 hx.1 hx.2 hy.1 hy.2 heq
      rw [he, hb]
  -- Define subCell1 and Sub1 matching H1/H2
  let subCell1 : Finset (Fin N) → Finset (Finset (Fin m1)) := fun σ =>
    if h1' : σ.Nonempty ∧ σ.card = 1 then {{eVerts (σ.min' h1'.1)}}
    else if h2' : σ.Nonempty ∧ σ.card = 2 then
      let u := σ.min' h2'.1; let v := σ.max' h2'.1
      {{eVerts u}, {eMid σ 0}, {eMid σ 1}, {eVerts v},
       {eVerts u, eMid σ 0}, {eMid σ 0, eMid σ 1}, {eMid σ 1, eVerts v}}
    else ∅
  let Sub1 : Finset (Finset (Fin m1)) := (F.filter fun σ => σ.card ≤ 2).biUnion subCell1
  let D : ℕ := max 3 N
  have hD3 : 3 ≤ D := le_max_left 3 N
  -- Apply H1 and H2
  obtain ⟨M, subCell, ⟨e1, he1_val, hsubCell1⟩, hSteps⟩ := h1 N F hF m1 φ hφ_inj
  let SubF : ∀ j, Finset (Finset (Fin (M j))) := fun j =>
    (F.filter fun σ => σ.card ≤ j + 1).biUnion (subCell j)
  have hSubF1 : ∀ s, s ∈ SubF 1 ↔ s.image e1 ∈ Sub1 := by
    intro s
    simp only [SubF, Sub1, Finset.mem_biUnion]
    constructor
    · rintro ⟨σ, hσ, hs⟩; exact ⟨σ, hσ, (hsubCell1 σ s).mp hs⟩
    · rintro ⟨σ, hσ, hs⟩; exact ⟨σ, hσ, (hsubCell1 σ s).mpr hs⟩
  have hSubFD_eq : SubF D = F.biUnion (subCell D) := by
    dsimp only [SubF]
    congr 1; ext σ
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    have hcard : σ.card ≤ N := by
      simpa using Finset.card_le_univ σ
    have hND : N ≤ D := le_max_right 3 N
    omega
  have hSubF_to_F : ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
      (∀ {Z Y : Type} {A : Finset (Finset Z)} {B : Finset (Finset Y)} (e : A ≃ B),
        (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P A → P B) →
      (∀ {Z : Type} {A : Finset (Finset Z)} (σ τ),
        (∀ s ∈ A, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ A) →
        σ ∈ A → τ ∈ A → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) →
        (P A ↔ P ((A.erase σ).erase τ))) →
      P (SubF D) → P F := by
    intro P hiso hcol hPD
    rw [hSubFD_eq] at hPD
    unfold H2 at h2
    exact h2 N F hF m1 φ hφ_inj M subCell ⟨e1, he1_val, hsubCell1⟩ (fun j hj1 hjD => by
      obtain ⟨r', eCell, eSub, h1', _, h3', h4', _⟩ := hSteps j hj1 hjD
      exact ⟨r', eCell, eSub, h1', h3', h4'⟩) P hiso hcol hPD
  -- Helper lemmas on Sub1
  have hpair_minmax : ∀ {e : Finset (Fin N)} (hne : e.Nonempty) (hc : e.card = 2) {a b : Fin N},
      a ≠ b → e = {a, b} →
      (e.min' hne = a ∧ e.max' hne = b) ∨ (e.min' hne = b ∧ e.max' hne = a) := by
    intro e hne hc a b hab heq
    have ha : a ∈ e := heq ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ e := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hmin_mem : e.min' hne ∈ ({a, b} : Finset (Fin N)) := heq ▸ Finset.min'_mem e hne
    have hmax_mem : e.max' hne ∈ ({a, b} : Finset (Fin N)) := heq ▸ Finset.max'_mem e hne
    have hlt : e.min' hne < e.max' hne := by
      have hle := Finset.min'_le e (e.max' hne) (Finset.max'_mem e hne)
      refine lt_of_le_of_ne hle fun heq_mm => ?_
      have hall : ∀ x ∈ e, x = e.min' hne := fun x hx =>
        le_antisymm (heq_mm ▸ Finset.le_max' e x hx) (Finset.min'_le e x hx)
      exact hab ((hall a ha).trans (hall b hb).symm)
    rcases Finset.mem_insert.mp hmin_mem with hmin | hmin
    · rcases Finset.mem_insert.mp hmax_mem with hmax | hmax
      · exact absurd (hmin.trans hmax.symm) (ne_of_lt hlt)
      · exact Or.inl ⟨hmin, Finset.mem_singleton.mp hmax⟩
    · rcases Finset.mem_insert.mp hmax_mem with hmax | hmax
      · exact Or.inr ⟨Finset.mem_singleton.mp hmin, hmax⟩
      · exact absurd ((Finset.mem_singleton.mp hmin).trans (Finset.mem_singleton.mp hmax).symm) (ne_of_lt hlt)
  have hSub1_simp : IsSimpComplex Sub1 := by
    intro s hs
    obtain ⟨σ, hσfilt, hsσ⟩ := Finset.mem_biUnion.mp hs
    have hσF := (Finset.mem_filter.mp hσfilt).1
    have hσne := (hF σ hσF).1
    have hσle := (Finset.mem_filter.mp hσfilt).2
    dsimp only [subCell1] at hsσ
    split_ifs at hsσ with h1' h2'
    · rw [Finset.mem_singleton] at hsσ; subst hsσ
      refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_⟩
      have hteq : t = {eVerts (σ.min' h1'.1)} :=
        Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
      rw [hteq]; exact hs
    · refine ⟨?_, fun t hts ht => Finset.mem_biUnion.mpr ⟨σ, hσfilt, ?_⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hsσ
        rcases hsσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · dsimp only [subCell1]; rw [dif_neg h1', dif_pos h2']
        have hsub_pair : ∀ (a b : Fin m1), t ⊆ {a, b} → t = {a} ∨ t = {b} ∨ t = {a, b} := by
          intro a b htab
          by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
          · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; exact Finset.mem_insert.mp (htab hx) |>.imp id Finset.mem_singleton.mp
            · rintro (rfl | rfl) <;> assumption
          · left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => by
              rcases Finset.mem_insert.mp (htab hx) with rfl | h
              · rfl
              · exact absurd ((Finset.mem_singleton.mp h) ▸ hx) hb⟩
          · right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => by
              rcases Finset.mem_insert.mp (htab hx) with rfl | h
              · exact absurd hx ha
              · exact Finset.mem_singleton.mp h⟩
          · exfalso; obtain ⟨x, hx⟩ := ht
            rcases Finset.mem_insert.mp (htab hx) with rfl | h
            · exact ha hx
            · exact hb ((Finset.mem_singleton.mp h) ▸ hx)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsσ ⊢
        rcases hsσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · right; right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · right; right; right; left; exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
        · rcases hsub_pair _ _ hts with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases hsub_pair _ _ hts with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rcases hsub_pair _ _ hts with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · simp at hsσ
  have hSub1_dim1 : ∀ s ∈ Sub1, s.card ≤ 2 := by
    intro s hs
    obtain ⟨σ, _, hsσ⟩ := Finset.mem_biUnion.mp hs
    dsimp only [subCell1] at hsσ
    split_ifs at hsσ with h1' h2'
    · rw [Finset.mem_singleton] at hsσ; subst hsσ; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hsσ
      rcases hsσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp
      · exact Finset.card_le_two
      · exact Finset.card_le_two
      · exact Finset.card_le_two
    · simp at hsσ
  -- Tree edges of T' lie in Sub1: for every 1 <= k < tLen, ∃ p < k, {p, k} ∈ Sub1
  have hSub1_tree_edge : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k < tLen),
      ∃ p : Fin m1, p.1 < k ∧ ({p, ⟨k, by omega⟩} : Finset (Fin m1)) ∈ Sub1 := by
    intro k hk1 hkt
    let iVal := (k + 2) / 3
    have hi_pos : 0 < iVal := by omega
    have hi_lt : iVal < k0 := by omega
    let i : Fin k0 := ⟨iVal, hi_lt⟩
    let e := treeEdge i hi_pos
    have heF : e ∈ F := hpedge i hi_pos
    have hec : e.card = 2 := htreeEdge_card i hi_pos
    have he_ne : e.Nonempty := Finset.insert_nonempty _ _
    have he_in_filt : e ∈ F.filter fun σ => σ.card ≤ 2 := Finset.mem_filter.mpr ⟨heF, by omega⟩
    have hsub_e : subCell1 e ⊆ Sub1 := fun s hs => Finset.mem_biUnion.mpr ⟨e, he_in_filt, hs⟩
    have he1_neg : ¬ (e.Nonempty ∧ e.card = 1) := by omega
    have he2_pos : e.Nonempty ∧ e.card = 2 := ⟨he_ne, hec⟩
    have hmid0 := heMid_tree_spec i hi_pos 0
    have hmid1 := heMid_tree_spec i hi_pos 1
    dsimp only at hmid0 hmid1
    have hpar_eq := heVerts_tree (parent i hi_pos)
    have hi_eq := heVerts_tree i
    have hpar_lt := hplt i hi_pos
    rcases hpair_minmax he_ne hec (htreeEdge_ne i hi_pos) rfl with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
    · -- min = parent, max = i
      rw [if_pos hmin] at hmid0 hmid1
      have hm0 : eMid e 0 = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := by simpa using hmid0
      have hm1 : eMid e 1 = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := by simpa using hmid1
      have hsc : subCell1 e = {{⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩},
          {⟨3 * i.1 - 2, by have := i.2; omega⟩}, {⟨3 * i.1 - 1, by have := i.2; omega⟩},
          {⟨3 * i.1, by have := i.2; omega⟩},
          {⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩, ⟨3 * i.1 - 2, by have := i.2; omega⟩},
          {⟨3 * i.1 - 2, by have := i.2; omega⟩, ⟨3 * i.1 - 1, by have := i.2; omega⟩},
          {⟨3 * i.1 - 1, by have := i.2; omega⟩, ⟨3 * i.1, by have := i.2; omega⟩}} := by
        dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos, hmin, hmax, hpar_eq, hi_eq, hm0, hm1]
      have hmod : k = 3 * i.1 - 2 ∨ k = 3 * i.1 - 1 ∨ k = 3 * i.1 := by dsimp only [i, iVal]; omega
      rcases hmod with hk_eq | hk_eq | hk_eq
      · refine ⟨⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp
      · refine ⟨⟨3 * i.1 - 2, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp
      · refine ⟨⟨3 * i.1 - 1, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp
    · -- min = i, max = parent
      have hne_min : e.min' he_ne ≠ (vTree (parent i hi_pos)).1 := hmin ▸ (htreeEdge_ne i hi_pos).symm
      rw [if_neg hne_min] at hmid0 hmid1
      have hm0 : eMid e 0 = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := by simpa using hmid0
      have hm1 : eMid e 1 = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := by simpa using hmid1
      have hsc : subCell1 e = {{⟨3 * i.1, by have := i.2; omega⟩},
          {⟨3 * i.1 - 1, by have := i.2; omega⟩}, {⟨3 * i.1 - 2, by have := i.2; omega⟩},
          {⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩},
          {⟨3 * i.1, by have := i.2; omega⟩, ⟨3 * i.1 - 1, by have := i.2; omega⟩},
          {⟨3 * i.1 - 1, by have := i.2; omega⟩, ⟨3 * i.1 - 2, by have := i.2; omega⟩},
          {⟨3 * i.1 - 2, by have := i.2; omega⟩, ⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩}} := by
        dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos, hmin, hmax, hpar_eq, hi_eq, hm0, hm1]
      have hmod : k = 3 * i.1 - 2 ∨ k = 3 * i.1 - 1 ∨ k = 3 * i.1 := by dsimp only [i, iVal]; omega
      rcases hmod with hk_eq | hk_eq | hk_eq
      · refine ⟨⟨3 * (parent i hi_pos).1, by have := (parent i hi_pos).2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 2, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton]
        iterate 6 right
        exact Finset.pair_comm _ _
      · refine ⟨⟨3 * i.1 - 2, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1 - 1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton]
        iterate 5 right
        left; exact Finset.pair_comm _ _
      · refine ⟨⟨3 * i.1 - 1, by have := i.2; omega⟩, by dsimp only; omega, ?_⟩
        apply hsub_e; rw [hsc]
        have : (⟨k, by omega⟩ : Fin m1) = ⟨3 * i.1, by have := i.2; omega⟩ := Fin.ext hk_eq
        rw [this, Finset.pair_comm]; simp
  -- Unique smaller neighbor in T' for every vertex y of Sub1!
  have hSub1_unique_lt : ∀ (y a b : Fin m1), a.1 < y.1 → b.1 < y.1 → a.1 < tLen → b.1 < tLen →
      ({a, y} : Finset (Fin m1)) ∈ Sub1 → ({b, y} : Finset (Fin m1)) ∈ Sub1 → a = b := by
    -- Helper: characterize every pair {x, y} ∈ Sub1 with x.1 < y.1 and x.1 < tLen!
    have hpred : ∀ (x y : Fin m1), x.1 < y.1 → x.1 < tLen → ({x, y} : Finset (Fin m1)) ∈ Sub1 →
        (∃ (i : Fin k0) (hi : 0 < i.1),
          (y.1 = 3 * i.1 - 2 ∧ x.1 = 3 * (parent i hi).1) ∨
          (y.1 = 3 * i.1 - 1 ∧ x.1 = 3 * i.1 - 2) ∨
          (y.1 = 3 * i.1 ∧ x.1 = 3 * i.1 - 1)) ∨
        (∃ (j : Fin r),
          (y.1 = tLen + 2 * j.1 ∧ x = eVerts ((eNon j).1.min' (hF _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eNon j).2).1).1).1)) ∨
          (y.1 = tLen + 2 * j.1 + 1 ∧ x = eVerts ((eNon j).1.max' (hF _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eNon j).2).1).1).1))) := by
      intro x y hxy hxt hmem
      have hxy_ne : x ≠ y := fun h => by subst h; exact lt_irrefl _ hxy
      obtain ⟨σ, hσfilt, hσmem⟩ := Finset.mem_biUnion.mp hmem
      have hσF := (Finset.mem_filter.mp hσfilt).1
      dsimp only [subCell1] at hσmem
      split_ifs at hσmem with h1' h2'
      · rw [Finset.mem_singleton] at hσmem
        exfalso; have := congrArg Finset.card hσmem; rw [Finset.card_pair hxy_ne, Finset.card_singleton] at this; omega
      · have hpair_eq : ∀ {p q : Fin m1}, ({x, y} : Finset (Fin m1)) = {p, q} →
            (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
          intro p q hpq
          have hx : x ∈ ({p, q} : Finset (Fin m1)) := hpq ▸ Finset.mem_insert_self x {y}
          have hy : y ∈ ({p, q} : Finset (Fin m1)) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with h | hy'
            · exact absurd h.symm hxy_ne
            · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hy'⟩
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Or.inr ⟨Finset.mem_singleton.mp hx', rfl⟩
            · exact absurd ((Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm) hxy_ne
        have hnot_sing : ∀ p : Fin m1, ({x, y} : Finset (Fin m1)) ≠ {p} := by
          intro p h; have := congrArg Finset.card h; rw [Finset.card_pair hxy_ne, Finset.card_singleton] at this; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσmem
        rcases hσmem with h | h | h | h | h | h | h
        · exact absurd h (hnot_sing _)
        · exact absurd h (hnot_sing _)
        · exact absurd h (hnot_sing _)
        · exact absurd h (hnot_sing _)
        · -- {eVerts u, eMid σ 0}
          by_cases hT : σ ∈ T_edges
          · left
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hmid0 := heMid_tree_spec i hi 0; dsimp only at hmid0
            have hpar_eq := heVerts_tree (parent i hi)
            have hi_eq := heVerts_tree i
            have hpar_lt := hplt i hi
            rcases hpair_minmax h2'.1 h2'.2 (htreeEdge_ne i hi) rfl with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
            · rw [if_pos hmin] at hmid0; replace hmid0 := hmid0.trans (if_pos rfl)
              rw [hmin, hpar_eq, hmid0] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
              · exfalso; dsimp only at hxy; omega
            · have hne_min : (treeEdge i hi).min' h2'.1 ≠ (vTree (parent i hi)).1 :=
                hmin ▸ (htreeEdge_ne i hi).symm
              rw [if_neg hne_min] at hmid0; replace hmid0 := hmid0.trans (if_pos rfl)
              rw [hmin, hi_eq, hmid0] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; dsimp only at hxy; omega
              · exact ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · right
            have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            let j := eNon.symm ⟨σ, hN⟩
            have hj_eq : (eNon j).1 = σ := congrArg Subtype.val (eNon.apply_symm_apply ⟨σ, hN⟩)
            have hmid0 := heMid_non_spec σ hN 0
            rw [hmid0] at h
            rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨j, Or.inl ⟨by dsimp only [j]; omega, ?_⟩⟩
              congr 1; simp [hj_eq]
            · exfalso; dsimp only at hxt; omega
        · -- {eMid σ 0, eMid σ 1}
          by_cases hT : σ ∈ T_edges
          · left
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hmid0 := heMid_tree_spec i hi 0; dsimp only at hmid0
            have hmid1 := heMid_tree_spec i hi 1; dsimp only at hmid1
            rcases hpair_minmax h2'.1 h2'.2 (htreeEdge_ne i hi) rfl with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [if_pos hmin] at hmid0 hmid1; replace hmid0 := hmid0.trans (if_pos rfl); replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmid0, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              · exfalso; dsimp only at hxy; omega
            · have hne_min : (treeEdge i hi).min' h2'.1 ≠ (vTree (parent i hi)).1 :=
                hmin ▸ (htreeEdge_ne i hi).symm
              rw [if_neg hne_min] at hmid0 hmid1; replace hmid0 := hmid0.trans (if_pos rfl); replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmid0, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; dsimp only at hxy; omega
              · exact ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · exfalso
            have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            rw [heMid_non_spec σ hN 0, heMid_non_spec σ hN 1] at h
            rcases hpair_eq h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp only at hxt; omega)
        · -- {eMid σ 1, eVerts v}
          by_cases hT : σ ∈ T_edges
          · left
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hmid1 := heMid_tree_spec i hi 1; dsimp only at hmid1
            have hpar_eq := heVerts_tree (parent i hi)
            have hi_eq := heVerts_tree i
            have hpar_lt := hplt i hi
            rcases hpair_minmax h2'.1 h2'.2 (htreeEdge_ne i hi) rfl with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
            · rw [if_pos hmin] at hmid1; replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmax, hi_eq, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
              · exfalso; dsimp only at hxy; omega
            · have hne_min : (treeEdge i hi).min' h2'.1 ≠ (vTree (parent i hi)).1 :=
                hmin ▸ (htreeEdge_ne i hi).symm
              rw [if_neg hne_min] at hmid1; replace hmid1 := hmid1.trans (if_neg (by decide))
              rw [hmax, hpar_eq, hmid1] at h
              rcases hpair_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exfalso; dsimp only at hxy; omega
              · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
          · right
            have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            let j := eNon.symm ⟨σ, hN⟩
            have hj_eq : (eNon j).1 = σ := congrArg Subtype.val (eNon.apply_symm_apply ⟨σ, hN⟩)
            have hmid1 := heMid_non_spec σ hN 1
            rw [hmid1] at h
            rcases hpair_eq h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exfalso; dsimp only at hxt; omega
            · refine ⟨j, Or.inr ⟨by dsimp only [j]; omega, ?_⟩⟩
              congr 1; simp [hj_eq]
      · simp at hσmem
    intro y a b hay hby hat hbt ha hb
    rcases hpred a y hay hat ha with ⟨i1, hi1, ha1 | ha2 | ha3⟩ | ⟨j1, ha1 | ha2⟩ <;>
    rcases hpred b y hby hbt hb with ⟨i2, hi2, hb1 | hb2 | hb3⟩ | ⟨j2, hb1 | hb2⟩
    · have : i1 = i2 := Fin.ext (by omega); subst this; exact Fin.ext (by omega)
    · omega
    · omega
    · exfalso; have := i1.2; omega
    · exfalso; have := i1.2; omega
    · omega
    · exact Fin.ext (by omega)
    · omega
    · exfalso; have := i1.2; omega
    · exfalso; have := i1.2; omega
    · omega
    · omega
    · exact Fin.ext (by omega)
    · exfalso; have := i1.2; omega
    · exfalso; have := i1.2; omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · have : j1 = j2 := Fin.ext (by omega); subst this; exact ha1.2.trans hb1.2.symm
    · omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · exfalso; have := i2.2; omega
    · omega
    · have : j1 = j2 := Fin.ext (by omega); subst this; exact ha2.2.trans hb2.2.symm
  -- Base quotient map q1 : Fin m1 -> Fin (1 + 2 * r)
  let q1 : Fin m1 → Fin (1 + 2 * r) := fun x =>
    if hx : x.1 < tLen then ⟨0, by omega⟩
    else ⟨1 + (x.1 - tLen), by omega⟩
  have hSub1_W : ∀ s : Finset (Fin (1 + 2 * r)),
      s ∈ Sub1.image (Finset.image q1) ↔
        s.image (baseWEquiv r) ∈ univ.filter fun t : Finset (Option (Fin r × Fin 2)) =>
          t.Nonempty ∧ t.card ≤ 2 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1 := by
    intro s
    constructor
    · intro hs
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨σ, hσfilt, hs0σ⟩ := Finset.mem_biUnion.mp hs0
      have hσF := (Finset.mem_filter.mp hσfilt).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hSub1_simp s0 hs0).1.image _).image _, ?_, ?_⟩
      · exact (Finset.card_image_le).trans ((Finset.card_image_le).trans (hSub1_dim1 s0 hs0))
      · -- Any two `some a, some b` in `(s0.image q1).image (baseWEquiv r)` have the same `a.1 = b.1`!
        intro a b ha hb
        obtain ⟨y1, hy1, hya⟩ := Finset.mem_image.mp ha
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨y2, hy2, hyb⟩ := Finset.mem_image.mp hb
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hy2
        have hx_ge : ∀ x : Fin m1, ∀ c : Fin r × Fin 2, baseWEquiv r (q1 x) = some c →
            tLen ≤ x.1 ∧ c.1.1 = (x.1 - tLen) / 2 := by
          intro x c hc
          dsimp only [q1] at hc
          split_ifs at hc with hlt
          · simp [baseWEquiv] at hc
          · have hne : 1 + (x.1 - tLen) ≠ 0 := by omega
            simp only [baseWEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte] at hc
            have h1 := Option.some.inj hc
            refine ⟨by omega, ?_⟩
            have h2 := congrArg (fun p : Fin r × Fin 2 => p.1.1) h1
            dsimp only at h2
            omega
        obtain ⟨hx1ge, ha1⟩ := hx_ge x1 a hya
        obtain ⟨hx2ge, hb1⟩ := hx_ge x2 b hyb
        -- Both x1, x2 ∈ s0 ∈ subCell1 σ have val >= tLen, so σ ∈ E_non and both are eMid σ _!
        dsimp only [subCell1] at hs0σ
        split_ifs at hs0σ with h1' h2'
        · rw [Finset.mem_singleton] at hs0σ; subst hs0σ
          have hv := (hF σ hσF).2 {σ.min' h1'.1} (Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)) (Finset.singleton_nonempty _)
          have hx1eq := Finset.mem_singleton.mp hx1
          rw [hx1eq] at hx1ge; dsimp only [eVerts] at hx1ge; rw [dif_pos hv] at hx1ge
          dsimp only at hx1ge; have := (vTree.symm ⟨σ.min' h1'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).2; omega
        · have hv_lt : ∀ w ∈ σ, (eVerts w).1 < tLen := by
            intro w hw
            have hwf : ({w} : Finset (Fin N)) ∈ F := (hF σ hσF).2 {w} (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
            dsimp only [eVerts]; rw [dif_pos hwf]; dsimp only
            have := (vTree.symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwf⟩⟩).2; omega
          by_cases hT : σ ∈ T_edges
          · exfalso
            obtain ⟨i, hi, rfl⟩ := (hmem_T_edges σ).mp hT
            have hm0_lt : (eMid (treeEdge i hi) 0).1 < tLen := by
              rw [heMid_tree_spec i hi 0]; have := i.2; split_ifs <;> (dsimp only [tLen]; omega)
            have hm1_lt : (eMid (treeEdge i hi) 1).1 < tLen := by
              rw [heMid_tree_spec i hi 1]; have := i.2; split_ifs <;> (dsimp only [tLen]; omega)
            have hu_lt := hv_lt _ (Finset.min'_mem _ h2'.1)
            have hv_lt' := hv_lt _ (Finset.max'_mem _ h2'.1)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs0σ
            rcases hs0σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rw [Finset.mem_singleton.mp hx1] at hx1ge; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | h
              · omega
              · rw [Finset.mem_singleton.mp h] at hx1ge; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | h
              · omega
              · rw [Finset.mem_singleton.mp h] at hx1ge; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | h
              · omega
              · rw [Finset.mem_singleton.mp h] at hx1ge; omega
          · have hN : σ ∈ E_non := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hσF, h2'.2⟩, hT⟩
            have hm0 := heMid_non_spec σ hN 0
            have hm1 := heMid_non_spec σ hN 1
            have hu_lt := hv_lt _ (Finset.min'_mem _ h2'.1)
            have hv_lt' := hv_lt _ (Finset.max'_mem _ h2'.1)
            have hmid_div : ∀ x ∈ s0, tLen ≤ x.1 → (x.1 - tLen) / 2 = (eNon.symm ⟨σ, hN⟩).1 := by
              intro x hx hxge
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs0σ
              rcases hs0σ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [Finset.mem_singleton.mp hx] at hxge; omega
              · rw [Finset.mem_singleton.mp hx, hm0]; dsimp only; omega
              · rw [Finset.mem_singleton.mp hx, hm1]; dsimp only; omega
              · rw [Finset.mem_singleton.mp hx] at hxge; omega
              · rcases Finset.mem_insert.mp hx with rfl | h
                · omega
                · rw [Finset.mem_singleton.mp h, hm0]; dsimp only; omega
              · rcases Finset.mem_insert.mp hx with rfl | h
                · rw [hm0]; dsimp only; omega
                · rw [Finset.mem_singleton.mp h, hm1]; dsimp only; omega
              · rcases Finset.mem_insert.mp hx with rfl | h
                · rw [hm1]; dsimp only; omega
                · rw [Finset.mem_singleton.mp h] at hxge; omega
            exact Fin.ext (by rw [ha1, hb1, hmid_div x1 hx1 hx1ge, hmid_div x2 hx2 hx2ge])
        · simp at hs0σ
    · intro hs
      have hs' := (Finset.mem_filter.mp hs).2
      -- Any nonempty subset s of Fin (1 + 2*r) of card <= 2 whose nonzero elements share the same i ∈ Fin r
      -- is the image under q1 of a face of Sub1!
      have h0_mem : ({⟨0, by omega⟩} : Finset (Fin (1 + 2 * r))) ∈ Sub1.image (Finset.image q1) := by
        let v0 := (vTree ⟨0, hk0⟩).1
        have hv0F : ({v0} : Finset (Fin N)) ∈ F := (Finset.mem_filter.mp (vTree ⟨0, hk0⟩).2).2
        have hs0 : ({eVerts v0} : Finset (Fin m1)) ∈ Sub1 := by
          refine Finset.mem_biUnion.mpr ⟨{v0}, Finset.mem_filter.mpr ⟨hv0F, by simp⟩, ?_⟩
          dsimp only [subCell1]
          rw [dif_pos ⟨Finset.singleton_nonempty v0, Finset.card_singleton v0⟩]
          simp
        refine Finset.mem_image.mpr ⟨{eVerts v0}, hs0, ?_⟩
        rw [Finset.image_singleton, heVerts_tree ⟨0, hk0⟩]
        simp [q1]; omega
      have hedge_i : ∀ i : Fin r,
          let a0 : Fin (1 + 2 * r) := ⟨0, by omega⟩
          let a1 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1, by have := i.2; omega⟩
          let a2 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1 + 1, by have := i.2; omega⟩
          ({a0, a1} : Finset _) ∈ Sub1.image (Finset.image q1) ∧
          ({a1, a2} : Finset _) ∈ Sub1.image (Finset.image q1) ∧
          ({a2, a0} : Finset _) ∈ Sub1.image (Finset.image q1) := by
        intro i a0 a1 a2
        let e := (eNon i).1
        have heN : e ∈ E_non := (eNon i).2
        have heF : e ∈ F := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heN).1).1
        have hec : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heN).1).2
        have he_ne : e.Nonempty := (hF e heF).1
        have he1_neg : ¬ (e.Nonempty ∧ e.card = 1) := by omega
        have he2_pos : e.Nonempty ∧ e.card = 2 := ⟨he_ne, hec⟩
        have hsub : subCell1 e ⊆ Sub1 := fun t ht =>
          Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, by omega⟩, ht⟩
        have hsym : eNon.symm ⟨e, heN⟩ = i := eNon.symm_apply_apply i
        have hm0 : eMid e 0 = ⟨tLen + 2 * i.1, by have := i.2; omega⟩ := by
          rw [heMid_non_spec e heN 0]; ext; dsimp only; rw [hsym]; omega
        have hm1 : eMid e 1 = ⟨tLen + 2 * i.1 + 1, by have := i.2; omega⟩ := by
          rw [heMid_non_spec e heN 1]; ext; dsimp only; rw [hsym]; omega
        have hq_vert : ∀ w ∈ e, q1 (eVerts w) = a0 := by
          intro w hw
          have hwf : ({w} : Finset (Fin N)) ∈ F := (hF e heF).2 {w} (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
          have hlt : (eVerts w).1 < tLen := by
            dsimp only [eVerts]; rw [dif_pos hwf]; dsimp only
            have := (vTree.symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwf⟩⟩).2; omega
          dsimp only [q1, a0]; rw [dif_pos hlt]
        have hq_m0 : q1 (eMid e 0) = a1 := by
          rw [hm0]; dsimp only [q1, a1]
          have hge : ¬ (tLen + 2 * i.1 < tLen) := by omega
          rw [dif_neg hge]; ext; dsimp only; omega
        have hq_m1 : q1 (eMid e 1) = a2 := by
          rw [hm1]; dsimp only [q1, a2]
          have hge : ¬ (tLen + 2 * i.1 + 1 < tLen) := by omega
          rw [dif_neg hge]; ext; dsimp only; omega
        refine ⟨?_, ?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨{eVerts (e.min' he_ne), eMid e 0}, hsub ?_, ?_⟩
          · dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos]; simp
          · rw [Finset.image_insert, Finset.image_singleton, hq_vert _ (Finset.min'_mem _ _), hq_m0]
        · refine Finset.mem_image.mpr ⟨{eMid e 0, eMid e 1}, hsub ?_, ?_⟩
          · dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos]; simp
          · rw [Finset.image_insert, Finset.image_singleton, hq_m0, hq_m1]
        · refine Finset.mem_image.mpr ⟨{eMid e 1, eVerts (e.max' he_ne)}, hsub ?_, ?_⟩
          · dsimp only [subCell1]; rw [dif_neg he1_neg, dif_pos he2_pos]; simp
          · rw [Finset.image_insert, Finset.image_singleton, hq_m1, hq_vert _ (Finset.max'_mem _ _)]
      have hIm_simp : IsSimpComplex (Sub1.image (Finset.image q1)) := by
        intro t ht
        obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp ht
        refine ⟨(hSub1_simp t0 ht0).1.image _, fun u hut hu => ?_⟩
        let u0 := t0.filter fun x => q1 x ∈ u
        have hu0_img : u0.image q1 = u := by
          ext y; simp only [Finset.mem_image, u0, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hut hy); exact ⟨x, ⟨hx, hy⟩, rfl⟩
        have hu0_ne : u0.Nonempty := by
          obtain ⟨y, hy⟩ := hu; rw [← hu0_img] at hy
          obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩
        exact Finset.mem_image.mpr ⟨u0, (hSub1_simp t0 ht0).2 u0 (Finset.filter_subset _ _) hu0_ne, hu0_img⟩
      have hs_ne : s.Nonempty := by
        obtain ⟨y, hy⟩ := hs'.1; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩
      have hs_card : s.card ≤ 2 := by
        rw [← Finset.card_image_of_injective s (baseWEquiv r).injective]; exact hs'.2.1
      by_cases hex : ∃ x ∈ s, x.1 ≠ 0
      · obtain ⟨x0, hx0s, hx0ne⟩ := hex
        let i : Fin r := ⟨(x0.1 - 1) / 2, by omega⟩
        let a0 : Fin (1 + 2 * r) := ⟨0, by omega⟩
        let a1 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1, by have := i.2; omega⟩
        let a2 : Fin (1 + 2 * r) := ⟨1 + 2 * i.1 + 1, by have := i.2; omega⟩
        have hs_sub : s ⊆ {a0, a1, a2} := by
          intro y hy
          by_cases hy0 : y.1 = 0
          · have hya0 : y = a0 := Fin.ext hy0
            rw [hya0]; exact Finset.mem_insert_self _ _
          · have hbi : baseWEquiv r x0 = some (i, ⟨(x0.1 - 1) % 2, by omega⟩) := by
              simp only [baseWEquiv, Equiv.coe_fn_mk, hx0ne, ↓reduceDIte, i]
            have hby : baseWEquiv r y = some (⟨(y.1 - 1) / 2, by omega⟩, ⟨(y.1 - 1) % 2, by omega⟩) := by
              simp only [baseWEquiv, Equiv.coe_fn_mk, hy0, ↓reduceDIte]
            have hi_eq := hs'.2.2 _ _ (Finset.mem_image.mpr ⟨y, hy, hby⟩) (Finset.mem_image.mpr ⟨x0, hx0s, hbi⟩)
            dsimp only at hi_eq
            have hdiv : (y.1 - 1) / 2 = i.1 := congrArg Fin.val hi_eq
            have hcases : y = a1 ∨ y = a2 := by
              rcases Nat.mod_two_eq_zero_or_one (y.1 - 1) with hm | hm
              · left; exact Fin.ext (by dsimp only [a1]; omega)
              · right; exact Fin.ext (by dsimp only [a2]; omega)
            rcases hcases with rfl | rfl <;> simp
        -- s ⊆ {a0, a1, a2} and s.card <= 2 -> s is a subset of one of {a0, a1}, {a1, a2}, {a2, a0}!
        obtain ⟨he01, he12, he20⟩ := hedge_i i
        by_cases h0 : a0 ∈ s
        · by_cases h1 : a1 ∈ s
          · have hsub01 : s ⊆ {a0, a1} := by
              intro y hy
              by_contra hnot
              have hy2 : y = a2 := by
                rcases Finset.mem_insert.mp (hs_sub hy) with rfl | h
                · exact absurd (Finset.mem_insert_self _ _) hnot
                · rcases Finset.mem_insert.mp h with rfl | h'
                  · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hnot
                  · exact Finset.mem_singleton.mp h'
              have h3 : ({a0, a1, a2} : Finset (Fin (1 + 2 * r))) ⊆ s := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact hy2 ▸ hy
              have hc3 : ({a0, a1, a2} : Finset (Fin (1 + 2 * r))).card = 3 := by
                have h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp only [a0, a1] at this; omega
                have h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp only [a0, a2] at this; omega
                have h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp only [a1, a2] at this; omega
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
              have := Finset.card_le_card h3; omega
            exact (hIm_simp _ he01).2 s hsub01 hs_ne
          · have hsub20 : s ⊆ {a2, a0} := by
              intro y hy
              rcases Finset.mem_insert.mp (hs_sub hy) with rfl | h
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rcases Finset.mem_insert.mp h with rfl | h'
                · exact absurd hy h1
                · exact (Finset.mem_singleton.mp h') ▸ Finset.mem_insert_self _ _
            exact (hIm_simp _ he20).2 s hsub20 hs_ne
        · have hsub12 : s ⊆ {a1, a2} := by
            intro y hy
            rcases Finset.mem_insert.mp (hs_sub hy) with rfl | h
            · exact absurd hy h0
            · exact h
          exact (hIm_simp _ he12).2 s hsub12 hs_ne
      · push Not at hex
        have hseq : s = {⟨0, by omega⟩} :=
          Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hs_ne, fun x hx => Fin.ext (hex x hx)⟩
        rw [hseq]; exact h0_mem
  -- Step 2: Assemble quotient tower via stepSpec_of_cells and build_quotient_tower
  let rStep : ∀ j, 1 ≤ j ∧ j < D → ℕ := fun j h => Classical.choose (hSteps j h.1 h.2)
  let eCellStep : ∀ j (h : 1 ≤ j ∧ j < D),
      Fin (rStep j h) ≃ F.filter (fun σ => σ.card = j + 2) := fun j h =>
    Classical.choose (Classical.choose_spec (hSteps j h.1 h.2))
  let eSubStep : ∀ j (h : 1 ≤ j ∧ j < D),
      (Fin (M j) ⊕ Fin (rStep j h) × Option (Fin (M j))) ≃ Fin (M (j + 1)) := fun j h =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hSteps j h.1 h.2)))
  let SStep : ∀ j (h : 1 ≤ j ∧ j < D), Fin (rStep j h) → Finset (Finset (Fin (M j))) := fun j h i =>
    (((eCellStep j h i).1).powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion (subCell j)
  have hStepSpec := stepSpec_of_cells hF hSub1_simp SubF (fun _ => rfl) hSubF1 hSteps
  obtain ⟨MX, X, hBaseX, hStepsX, hEquivX⟩ := build_quotient_tower tLen r D htLen1 hD3 Sub1
    hSub1_simp hSub1_dim1 hSub1_tree_edge hSub1_unique_lt q1 (fun _ => rfl) hSub1_W
    M SubF e1 he1_val hSubF1 rStep eSubStep SStep hStepSpec
  exact ⟨D, r, hD3, MX, X, hBaseX, hStepsX, fun P hiso hcol hPXD =>
    hSubF_to_F P hiso hcol (hEquivX P hiso hcol hPXD)⟩

end OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1


