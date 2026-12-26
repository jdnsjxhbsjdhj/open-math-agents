import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Base-layer promotion: a wedge of suspended rectilinear spheres is replaced by the standard wedge of simplex boundaries.
Part A (sphere bridge): a rectilinear sphere and the boundary of the simplex are related by simplicial moves over the boundary.
Part B: a comparison complex for two stages of a tower, and its extension over the attached cells.
Part C: the class of simplicial maps with a comparison complex is closed under elementary collapses and expansions.
Part D: suspension, the standard wedge, and the tower.
-/

open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H3

section CombinatorialEngine

variable {V : Type} [DecidableEq V] (W : Finset (Finset V))
variable (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop)

private def IsSimpMap {α : Type*} (W : Finset (Finset V))
    (T : Finset (Finset α)) (F : α → V) : Prop :=
  ∀ σ ∈ T, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ T) ∧ σ.image F ∈ W

private def QClosed (W : Finset (Finset V))
    (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop) : Prop :=
  (∀ {N1 N2} (ι : Fin N1 ↪o Fin N2) T F1 F2,
    (∀ σ ∈ T, σ.image F1 ∈ W) → (∀ u, F2 (ι u) = F1 u) →
    (Q N1 T F1 ↔ Q N2 (T.image (image ι)) F2)) ∧
  (∀ {N} T F (σ τ : Finset (Fin N)),
    IsSimpMap W T F →
    σ ∈ T → τ ∈ T → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) →
    (Q N T F ↔ Q N ((T.erase σ).erase τ) F))

private lemma isSimpMap_collapse {α : Type*} [DecidableEq α] {W : Finset (Finset V)}
    {T : Finset (Finset α)} {F : α → V}
    (hT : IsSimpMap W T F) {σ τ : Finset α}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ T, τ ⊂ ρ → ρ = σ) :
    IsSimpMap W ((T.erase σ).erase τ) F := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hT s hs''.2).1, fun t hts ht => ?_, (hT s hs''.2).2.2⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hT s hs''.2).2.1 t hts ht⟩⟩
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

private lemma batch_collapse_fin {W : Finset (Finset V)}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q) {N : ℕ} (F : Fin N → V) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset (Fin N))) (x : Fin N),
      S.card = k → IsSimpMap W C F → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (Q N C F ↔ Q N (C \ (S ∪ S.image (insert x))) F) := by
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
    have hstep : Q N C F ↔ Q N ((C.erase σ).erase τ) F :=
      hQ.2 C F σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpMap W C' F := isSimpMap_collapse hC hτσ hfree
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
          rcases Finset.mem_insert.mp this with rfl | hmem
          · exact absurd ha hp.1
          · exact hmem
        · intro ha
          have : a ∈ insert x t := h.symm ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · exact Or.inl (Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩)
      · obtain ⟨t', ht'S, rfl⟩ := Finset.mem_image.mp hρT
        refine Or.inr (Finset.mem_image.mpr ⟨t', Finset.mem_erase.mpr ⟨?_, ht'S⟩, rfl⟩)
        intro h
        subst h
        exact hρ''.1 rfl
    have hih := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨t, htS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases htτ : t = τ
          · subst htτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨t, ⟨htτ, htS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        refine ⟨⟨fun h => hnot (Or.inl (h ▸ hτS)), fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩), hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨t, ⟨_, htS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨t, htS, rfl⟩)
    rw [hset] at hih
    exact hstep.trans hih

/-- Generalized prism theorem: given T on Fin N1, an arbitrary injection e : Fin N1 ↪ Fin N2,
    and maps F1 : Fin N1 → V, F2 : Fin N2 → V that are contiguous along e
    (∀ σ ∈ T, σ.image F1 ∪ (σ.image e).image F2 ∈ W), we have
    Q N1 T F1 ↔ Q N2 (T.image (image e)) F2. -/
private lemma prism_gen_fin {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {N1 N2 : ℕ} (e : Fin N1 ↪ Fin N2)
    (T : Finset (Finset (Fin N1))) (F1 : Fin N1 → V) (F2 : Fin N2 → V)
    (hT : IsSimpMap W T F1)
    (hcontig : ∀ σ ∈ T, σ.image F1 ∪ (σ.image e).image F2 ∈ W) :
    Q N1 T F1 ↔ Q N2 (T.image (image e)) F2 := by
  let M := N1 + N2
  let ιL : Fin N1 ↪o Fin M :=
    ⟨⟨Fin.castAdd N2, Fin.castAdd_injective N1 N2⟩, by intro a b; exact Iff.rfl⟩
  let ιR : Fin N2 ↪o Fin M :=
    ⟨⟨Fin.natAdd N1, Fin.natAdd_injective N2 N1⟩, by
      intro a b; change N1 + a.1 ≤ N1 + b.1 ↔ a.1 ≤ b.1; omega⟩
  let gL : Fin N1 → Fin M := fun u => ιL u
  let gR : Fin N1 → Fin M := fun u => ιR (e u)
  have hgL_inj : Injective gL := ιL.injective
  have hgR_inj : Injective gR := ιR.injective.comp e.injective
  have hLR_disj : ∀ u v : Fin N1, gL u ≠ gR v := by
    intro u v h
    have hv : (gL u).1 = (gR v).1 := congrArg Fin.val h
    change u.1 = N1 + (e v).1 at hv
    omega
  let FM : Fin M → V := fun x =>
    if h : x.1 < N1 then F1 ⟨x.1, h⟩ else F2 ⟨x.1 - N1, by omega⟩
  have hFM_L : ∀ u : Fin N1, FM (ιL u) = F1 u := by
    intro u
    have hval : (ιL u).1 = u.1 := rfl
    dsimp only [FM]
    rw [dif_pos (by rw [hval]; exact u.2)]
    rfl
  have hFM_R : ∀ w : Fin N2, FM (ιR w) = F2 w := by
    intro w
    have hval : (ιR w).1 = N1 + w.1 := rfl
    have hnot : ¬ ((ιR w).1 < N1) := by rw [hval]; omega
    dsimp only [FM]
    rw [dif_neg hnot]
    congr 1; apply Fin.ext; dsimp; rw [hval]; omega
  let pface (σ : Finset (Fin N1)) (k : Fin N1) : Finset (Fin M) :=
    (σ.filter (· ≤ k)).image gL ∪ (σ.filter (k ≤ ·)).image gR
  let Prism : Finset (Finset (Fin M)) :=
    univ.filter fun s => s.Nonempty ∧ ∃ σ ∈ T, ∃ k : Fin N1, s ⊆ pface σ k
  have hPrism_simp : IsSimpMap W Prism FM := by
    intro s hs
    simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hsne, σ, hσ, k, hsub⟩ := hs
    refine ⟨hsne, fun t hts ht => ?_, ?_⟩
    · simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, σ, hσ, k, hts.trans hsub⟩
    · refine hW_dc _ (hcontig σ hσ) (s.image FM) ?_ (hsne.image FM)
      intro v hv
      obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hv
      rcases Finset.mem_union.mp (hsub hxs) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        rw [hFM_L u]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem F1 (Finset.mem_filter.mp hu).1)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        rw [hFM_R (e u)]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem F2
          (Finset.mem_image_of_mem e (Finset.mem_filter.mp hu).1))
  -- Collapse 1: Prism -> T_R by removing gL k for k = N1-1 down to 0 using x = gR k
  let stageR (t : ℕ) : Finset (Finset (Fin M)) :=
    Prism.filter fun s => ∀ u : Fin N1, t ≤ u.1 → gL u ∉ s
  have hstageR_simp : ∀ t, IsSimpMap W (stageR t) FM := by
    intro t s hs
    have hs' := Finset.mem_filter.mp hs
    have hsm := hPrism_simp s hs'.1
    refine ⟨hsm.1, fun a has ha => Finset.mem_filter.mpr ⟨hsm.2.1 a has ha, fun u hu hmem => hs'.2 u hu (has hmem)⟩, hsm.2.2⟩
  have hstepR : ∀ k : Fin N1, Q M (stageR (k.1 + 1)) FM ↔ Q M (stageR k.1) FM := by
    intro k
    let C := stageR (k.1 + 1)
    let x := gR k
    let S := C.filter fun s => gL k ∈ s ∧ x ∉ s
    have hSC : S ⊆ C := Finset.filter_subset _ _
    have hpair : ∀ s ∈ S, x ∉ s ∧ insert x s ∈ C ∧ insert x s ∉ S := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hsC := Finset.mem_filter.mp hs'.1
      have hsP := Finset.mem_filter.mp hsC.1
      obtain ⟨_, σ, hσ, k0, hsub⟩ := hsP.2
      have hkσ : k ∈ σ := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          exact hgL_inj hu_eq ▸ (Finset.mem_filter.mp hu).1
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h2
          exact absurd hu_eq.symm (hLR_disj k u)
      have hk_le_k0 : k ≤ k0 := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          exact hgL_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h2
          exact absurd hu_eq.symm (hLR_disj k u)
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self x s)⟩
      refine Finset.mem_filter.mpr ⟨?_, fun u hu hmem => ?_⟩
      · simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, σ, hσ, k, Finset.insert_subset ?_ ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkσ, le_rfl⟩, rfl⟩)
        · intro y hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            have huk : u ≤ k := by
              by_contra hgt; push Not at hgt
              exact hsC.2 u (by change k.1 + 1 ≤ u.1; omega) hy
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, huk⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans hk_le_k0 (Finset.mem_filter.mp hu).2⟩, rfl⟩)
      · rcases Finset.mem_insert.mp hmem with heq | hmem'
        · exact hLR_disj u k heq
        · exact hsC.2 u hu hmem'
    have hclosed : ∀ s ∈ S, ∀ ρ ∈ C, s ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
      intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hgkρ : gL k ∈ ρ := hlt.1 hs'.2.1
      by_cases hxρ : x ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
        have hgk_er : gL k ∈ ρ.erase x := Finset.mem_erase.mpr ⟨hLR_disj k k, hgkρ⟩
        have herC : ρ.erase x ∈ C := (hstageR_simp (k.1 + 1) ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨gL k, hgk_er⟩
        exact Finset.mem_filter.mpr ⟨herC, hgk_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hgkρ, hxρ⟩)
    have hbatch := batch_collapse_fin hQ FM S.card C S x rfl (hstageR_simp (k.1 + 1)) hSC hpair hclosed
    have hset : C \ (S ∪ S.image (insert x)) = stageR k.1 := by
      ext s
      simp only [C, S, stageR, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
      constructor
      · rintro ⟨⟨hsP, hno⟩, hnotS, hnotT⟩
        refine ⟨hsP, fun u hu hmem => ?_⟩
        by_cases huk : u.1 = k.1
        · have hueq : u = k := Fin.ext huk
          subst hueq
          by_cases hxs : x ∈ s
          · apply hnotT
            refine ⟨s.erase x, ⟨⟨?_, ?_⟩, ?_, Finset.notMem_erase _ _⟩, Finset.insert_erase hxs⟩
            · exact (hPrism_simp s hsP).2.1 _ (Finset.erase_subset _ _)
                ⟨gL u, Finset.mem_erase.mpr ⟨hLR_disj u u, hmem⟩⟩
            · intro v hv hvm; exact hno v hv (Finset.mem_of_mem_erase hvm)
            · exact Finset.mem_erase.mpr ⟨hLR_disj u u, hmem⟩
          · exact hnotS ⟨⟨hsP, hno⟩, hmem, hxs⟩
        · exact hno u (by omega) hmem
      · rintro ⟨hsP, hno⟩
        refine ⟨⟨hsP, fun u hu => hno u (by omega)⟩, fun h => hno k le_rfl h.2.1, ?_⟩
        rintro ⟨t, ⟨_, hgt, _⟩, rfl⟩
        exact hno k le_rfl (Finset.mem_insert_of_mem hgt)
    rw [hset] at hbatch
    exact hbatch
  have hcolR : Q M Prism FM ↔ Q M (stageR 0) FM := by
    have hfull : stageR N1 = Prism := by
      ext s; simp only [stageR, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ u hu; omega
    rw [← hfull]
    have hind : ∀ t : ℕ, t ≤ N1 → (Q M (stageR t) FM ↔ Q M (stageR 0) FM) := by
      intro t
      induction t with
      | zero => intro _; exact Iff.rfl
      | succ t ih =>
        intro ht
        exact (hstepR ⟨t, ht⟩).trans (ih (by omega))
    exact hind N1 le_rfl
  -- Collapse 2: Prism -> T_L by removing gR k for k = 0 up to N1-1 using x = gL k
  let stageL (t : ℕ) : Finset (Finset (Fin M)) :=
    Prism.filter fun s => ∀ u : Fin N1, u.1 < t → gR u ∉ s
  have hstageL_simp : ∀ t, IsSimpMap W (stageL t) FM := by
    intro t s hs
    have hs' := Finset.mem_filter.mp hs
    have hsm := hPrism_simp s hs'.1
    refine ⟨hsm.1, fun a has ha => Finset.mem_filter.mpr ⟨hsm.2.1 a has ha, fun u hu hmem => hs'.2 u hu (has hmem)⟩, hsm.2.2⟩
  have hstepL : ∀ k : Fin N1, Q M (stageL k.1) FM ↔ Q M (stageL (k.1 + 1)) FM := by
    intro k
    let C := stageL k.1
    let x := gL k
    let S := C.filter fun s => gR k ∈ s ∧ x ∉ s
    have hSC : S ⊆ C := Finset.filter_subset _ _
    have hpair : ∀ s ∈ S, x ∉ s ∧ insert x s ∈ C ∧ insert x s ∉ S := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hsC := Finset.mem_filter.mp hs'.1
      have hsP := Finset.mem_filter.mp hsC.1
      obtain ⟨_, σ, hσ, k0, hsub⟩ := hsP.2
      have hkσ : k ∈ σ := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h1
          exact absurd hu_eq (hLR_disj u k)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          exact hgR_inj hu_eq ▸ (Finset.mem_filter.mp hu).1
      have hk0_le_k : k0 ≤ k := by
        rcases Finset.mem_union.mp (hsub hs'.2.1) with h1 | h2
        · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h1
          exact absurd hu_eq (hLR_disj u k)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          exact hgR_inj hu_eq ▸ (Finset.mem_filter.mp hu).2
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self x s)⟩
      refine Finset.mem_filter.mpr ⟨?_, fun u hu hmem => ?_⟩
      · simp only [Prism, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, σ, hσ, k, Finset.insert_subset ?_ ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkσ, le_rfl⟩, rfl⟩)
        · intro y hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 hk0_le_k⟩, rfl⟩)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            have hku : k ≤ u := by
              by_contra hlt; push Not at hlt
              exact hsC.2 u hlt hy
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hku⟩, rfl⟩)
      · rcases Finset.mem_insert.mp hmem with heq | hmem'
        · exact hLR_disj k u heq.symm
        · exact hsC.2 u hu hmem'
    have hclosed : ∀ s ∈ S, ∀ ρ ∈ C, s ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
      intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hgkρ : gR k ∈ ρ := hlt.1 hs'.2.1
      by_cases hxρ : x ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
        have hgk_er : gR k ∈ ρ.erase x := Finset.mem_erase.mpr ⟨(hLR_disj k k).symm, hgkρ⟩
        have herC : ρ.erase x ∈ C := (hstageL_simp k.1 ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨gR k, hgk_er⟩
        exact Finset.mem_filter.mpr ⟨herC, hgk_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hgkρ, hxρ⟩)
    have hbatch := batch_collapse_fin hQ FM S.card C S x rfl (hstageL_simp k.1) hSC hpair hclosed
    have hset : C \ (S ∪ S.image (insert x)) = stageL (k.1 + 1) := by
      ext s
      simp only [C, S, stageL, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
      constructor
      · rintro ⟨⟨hsP, hno⟩, hnotS, hnotT⟩
        refine ⟨hsP, fun u hu hmem => ?_⟩
        by_cases huk : u.1 = k.1
        · have hueq : u = k := Fin.ext huk
          subst hueq
          by_cases hxs : x ∈ s
          · apply hnotT
            refine ⟨s.erase x, ⟨⟨?_, ?_⟩, ?_, Finset.notMem_erase _ _⟩, Finset.insert_erase hxs⟩
            · exact (hPrism_simp s hsP).2.1 _ (Finset.erase_subset _ _)
                ⟨gR u, Finset.mem_erase.mpr ⟨(hLR_disj u u).symm, hmem⟩⟩
            · intro v hv hvm; exact hno v hv (Finset.mem_of_mem_erase hvm)
            · exact Finset.mem_erase.mpr ⟨(hLR_disj u u).symm, hmem⟩
          · exact hnotS ⟨⟨hsP, hno⟩, hmem, hxs⟩
        · exact hno u (by omega) hmem
      · rintro ⟨hsP, hno⟩
        refine ⟨⟨hsP, fun u hu => hno u (by omega)⟩, fun h => hno k (Nat.lt_succ_self _) h.2.1, ?_⟩
        rintro ⟨t, ⟨_, hgt, _⟩, rfl⟩
        exact hno k (Nat.lt_succ_self _) (Finset.mem_insert_of_mem hgt)
    rw [hset] at hbatch
    exact hbatch
  have hcolL : Q M Prism FM ↔ Q M (stageL N1) FM := by
    have hzero : stageL 0 = Prism := by
      ext s; simp only [stageL, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ u hu; omega
    rw [← hzero]
    have hind : ∀ t : ℕ, t ≤ N1 → (Q M (stageL 0) FM ↔ Q M (stageL t) FM) := by
      intro t
      induction t with
      | zero => intro _; exact Iff.rfl
      | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hstepL ⟨t, ht⟩)
    exact hind N1 le_rfl
  -- Identify stageL N1 with T.image (image ιL) and stageR 0 with (T.image (image e)).image (image ιR)
  have hL_eq : stageL N1 = T.image (image ιL) := by
    ext s
    simp only [stageL, Prism, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, σ, hσ, k, hsub⟩, hnoR⟩
      let τ := σ.filter fun u => gL u ∈ s
      have hs_eq : τ.image ιL = s := by
        ext y
        simp only [Finset.mem_image, τ, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
        · intro hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact ⟨u, ⟨(Finset.mem_filter.mp hu).1, hy⟩, rfl⟩
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
            exact absurd hy (hnoR u u.2)
      have hτne : τ.Nonempty := by
        obtain ⟨y, hy⟩ := hsne
        rw [← hs_eq] at hy
        obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hy
        exact ⟨u, hu⟩
      exact ⟨τ, (hT σ hσ).2.1 τ (Finset.filter_subset _ _) hτne, hs_eq⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hσne : σ.Nonempty := (hT σ hσ).1
      refine ⟨⟨hσne.image _, σ, hσ, σ.max' hσne, ?_⟩, fun u _ hmem => ?_⟩
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu, Finset.le_max' σ u hu⟩, rfl⟩)
      · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
        exact hLR_disj v u hv
  have hR_eq : stageR 0 = (T.image (image e)).image (image ιR) := by
    ext s
    simp only [stageR, Prism, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, σ, hσ, k, hsub⟩, hnoL⟩
      let τ := σ.filter fun u => gR u ∈ s
      have hs_eq : (τ.image e).image ιR = s := by
        ext y
        simp only [Finset.mem_image, τ, Finset.mem_filter]
        constructor
        · rintro ⟨w, ⟨u, ⟨_, hu⟩, rfl⟩, rfl⟩; exact hu
        · intro hy
          rcases Finset.mem_union.mp (hsub hy) with h1 | h2
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
            exact absurd hy (hnoL u (Nat.zero_le _))
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
            exact ⟨e u, ⟨u, ⟨(Finset.mem_filter.mp hu).1, hy⟩, rfl⟩, rfl⟩
      have hτne : τ.Nonempty := by
        obtain ⟨y, hy⟩ := hsne
        rw [← hs_eq] at hy
        obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hy
        obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hw
        exact ⟨u, hu⟩
      exact ⟨τ.image e, ⟨τ, (hT σ hσ).2.1 τ (Finset.filter_subset _ _) hτne, rfl⟩, hs_eq⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      have hσne : σ.Nonempty := (hT σ hσ).1
      refine ⟨⟨(hσne.image e).image ιR, σ, hσ, σ.min' hσne, ?_⟩, fun u _ hmem => ?_⟩
      · intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu, Finset.min'_le σ u hu⟩, rfl⟩)
      · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hmem
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
        exact hLR_disj u v hw_eq.symm
  have hQ_L : Q N1 T F1 ↔ Q M (stageL N1) FM := by
    rw [hL_eq]
    exact hQ.1 ιL T F1 FM (fun σ hσ => (hT σ hσ).2.2) hFM_L
  have hQ_R : Q N2 (T.image (image e)) F2 ↔ Q M (stageR 0) FM := by
    rw [hR_eq]
    refine hQ.1 ιR (T.image (image e)) F2 FM ?_ hFM_R
    intro t ht
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
    exact hW_dc _ (hcontig σ hσ) _ Finset.subset_union_right (((hT σ hσ).1.image e).image F2)
  exact hQ_L.trans (hcolL.symm.trans (hcolR.trans hQ_R.symm))

/-- Lift Q to arbitrary finite vertex types via Fintype.equivFin. -/
private noncomputable def QType (Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop)
    {α : Type*} [Fintype α] (T : Finset (Finset α)) (F : α → V) : Prop :=
  Q (Fintype.card α) (T.image (image (Fintype.equivFin α))) (F ∘ (Fintype.equivFin α).symm)

private lemma QType_of_inj {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (T : Finset (Finset α)) (F1 : α → V) (F2 : β → V)
    (hT : IsSimpMap W T F1)
    (hF : ∀ a, F2 (e a) = F1 a) :
    QType Q T F1 ↔ QType Q (T.image (image e)) F2 := by
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  let eFin : Fin (Fintype.card α) ↪ Fin (Fintype.card β) :=
    (eA.symm.toEmbedding.trans e).trans eB.toEmbedding
  let T1 := T.image (image eA)
  have hT1 : IsSimpMap W T1 (F1 ∘ eA.symm) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hT σ hσ).1.image _, fun t hts ht => ?_, ?_⟩
    · let τ := t.image eA.symm
      have hτsub : τ ⊆ σ := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
        rw [← hbi, Equiv.symm_apply_apply]; exact hb
      refine Finset.mem_image.mpr ⟨τ, (hT σ hσ).2.1 τ hτsub (ht.image _), ?_⟩
      rw [Finset.image_image]; ext i; simp [Function.comp]
    · have himg : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
        rw [Finset.image_image]; ext v; simp [Function.comp]
      rw [himg]; exact (hT σ hσ).2.2
  have hcontig : ∀ s ∈ T1, s.image (F1 ∘ eA.symm) ∪ (s.image eFin).image (F2 ∘ eB.symm) ∈ W := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    have h1 : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
      rw [Finset.image_image]; ext v; simp [Function.comp]
    have h2 : ((σ.image eA).image eFin).image (F2 ∘ eB.symm) = σ.image F1 := by
      rw [Finset.image_image, Finset.image_image]
      ext v; simp [eFin, hF]
    rw [h1, h2, Finset.union_idempotent]
    exact (hT σ hσ).2.2
  have hEq : T1.image (image eFin) = (T.image (image e)).image (image eB) := by
    ext s
    simp only [T1, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      refine ⟨σ.image e, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      ext x; simp [eFin]
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      refine ⟨σ.image eA, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      ext x; simp [eFin]
  dsimp only [QType]
  rw [← hEq]
  exact prism_gen_fin hW_dc hQ eFin T1 (F1 ∘ eA.symm) (F2 ∘ eB.symm) hT1 hcontig

private lemma QType_iff_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {N : ℕ} (T : Finset (Finset (Fin N))) (F : Fin N → V)
    (hT : IsSimpMap W T F) :
    QType Q T F ↔ Q N T F := by
  let e := Fintype.equivFin (Fin N)
  dsimp only [QType]
  have h1 : Q N T F ↔ Q (Fintype.card (Fin N)) (T.image (image e.toEmbedding)) (F ∘ e.symm) := by
    refine prism_gen_fin hW_dc hQ e.toEmbedding T F (F ∘ e.symm) hT ?_
    intro σ hσ
    have heq : (σ.image e.toEmbedding).image (F ∘ e.symm) = σ.image F := by
      rw [Finset.image_image]; ext v; simp [Function.comp]
    rw [heq, Finset.union_idempotent]
    exact (hT σ hσ).2.2
  exact h1.symm

private lemma QType_contiguity {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) (F1 F2 : α → V)
    (hT : IsSimpMap W T F1)
    (hcontig : ∀ σ ∈ T, σ.image F1 ∪ σ.image F2 ∈ W) :
    QType Q T F1 ↔ QType Q T F2 := by
  let eA := Fintype.equivFin α
  let T1 := T.image (image eA)
  have hT1 : IsSimpMap W T1 (F1 ∘ eA.symm) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hT σ hσ).1.image _, fun t hts ht => ?_, ?_⟩
    · let τ := t.image eA.symm
      have hτsub : τ ⊆ σ := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
        rw [← hbi, Equiv.symm_apply_apply]; exact hb
      refine Finset.mem_image.mpr ⟨τ, (hT σ hσ).2.1 τ hτsub (ht.image _), ?_⟩
      rw [Finset.image_image]; ext i; simp [Function.comp]
    · have himg : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
        rw [Finset.image_image]; ext v; simp [Function.comp]
      rw [himg]; exact (hT σ hσ).2.2
  have hc1 : ∀ s ∈ T1, s.image (F1 ∘ eA.symm) ∪ (s.image (Embedding.refl _)).image (F2 ∘ eA.symm) ∈ W := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    have h1 : (σ.image eA).image (F1 ∘ eA.symm) = σ.image F1 := by
      rw [Finset.image_image]; ext v; simp [Function.comp]
    have h2 : ((σ.image eA).image (Embedding.refl _)).image (F2 ∘ eA.symm) = σ.image F2 := by
      rw [Finset.image_image, Finset.image_image]; ext v; simp [Function.comp]
    rw [h1, h2]; exact hcontig σ hσ
  have h := prism_gen_fin hW_dc hQ (Embedding.refl _) T1 (F1 ∘ eA.symm) (F2 ∘ eA.symm) hT1 hc1
  have hT1_id : T1.image (image (Embedding.refl _)) = T1 := by
    ext s
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      convert ha; ext x; simp
    · intro hs
      refine ⟨s, hs, ?_⟩; ext x; simp
  rw [hT1_id] at h
  exact h

private lemma QType_batch_collapse {W : Finset (Finset V)}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (C S : Finset (Finset α)) (F : α → V) (x : α)
    (hC : IsSimpMap W C F) (hSC : S ⊆ C)
    (hpair : ∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S)
    (hclosed : ∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) :
    QType Q C F ↔ QType Q (C \ (S ∪ S.image (insert x))) F := by
  let e := Fintype.equivFin α
  let C1 := C.image (image e)
  let S1 := S.image (image e)
  have himg_inj : Injective (image e : Finset α → Finset (Fin (Fintype.card α))) := by
    intro a b hab
    ext u
    have := Finset.ext_iff.mp hab (e u)
    simpa using this
  have hC1 : IsSimpMap W C1 (F ∘ e.symm) := by
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hC σ hσ).1.image _, fun t hts ht => ?_, ?_⟩
    · let τ := t.image e.symm
      have hτsub : τ ⊆ σ := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp (hts hi)
        rw [← hbi, Equiv.symm_apply_apply]; exact hb
      refine Finset.mem_image.mpr ⟨τ, (hC σ hσ).2.1 τ hτsub (ht.image _), ?_⟩
      rw [Finset.image_image]; ext i; simp [Function.comp]
    · have himg : (σ.image e).image (F ∘ e.symm) = σ.image F := by
        rw [Finset.image_image]; ext v; simp [Function.comp]
      rw [himg]; exact (hC σ hσ).2.2
  have hS1C1 : S1 ⊆ C1 := Finset.image_subset_image hSC
  have hpair1 : ∀ t ∈ S1, e x ∉ t ∧ insert (e x) t ∈ C1 ∧ insert (e x) t ∉ S1 := by
    intro t ht
    obtain ⟨τ, hτS, rfl⟩ := Finset.mem_image.mp ht
    have hp := hpair τ hτS
    refine ⟨by simpa using hp.1, ?_, ?_⟩
    · rw [← Finset.image_insert]; exact Finset.mem_image_of_mem _ hp.2.1
    · rw [← Finset.image_insert]
      intro hmem
      obtain ⟨τ', hτ'S, heq⟩ := Finset.mem_image.mp hmem
      exact hp.2.2 (himg_inj heq ▸ hτ'S)
  have hclosed1 : ∀ t ∈ S1, ∀ r ∈ C1, t ⊂ r → r ∈ S1 ∨ r ∈ S1.image (insert (e x)) := by
    intro t ht r hr htr
    obtain ⟨τ, hτS, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ρ, hρC, rfl⟩ := Finset.mem_image.mp hr
    have hτρ : τ ⊂ ρ := by
      rw [Finset.ssubset_iff_subset_ne] at htr ⊢
      refine ⟨fun a ha => ?_, fun h => htr.2 (congrArg _ h)⟩
      have := htr.1 (Finset.mem_image_of_mem e ha)
      simpa using this
    rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
    · exact Or.inl (Finset.mem_image_of_mem _ hρS)
    · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
      refine Or.inr (Finset.mem_image.mpr ⟨τ'.image e, Finset.mem_image_of_mem _ hτ'S, ?_⟩)
      rw [Finset.image_insert]
  have hbatch := batch_collapse_fin hQ (F ∘ e.symm) S1.card C1 S1 (e x) rfl hC1 hS1C1 hpair1 hclosed1
  have hset : C1 \ (S1 ∪ S1.image (insert (e x))) = (C \ (S ∪ S.image (insert x))).image (image e) := by
    ext s
    simp only [C1, S1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨σ, hσC, rfl⟩, hnot⟩
      refine ⟨σ, ⟨hσC, ?_⟩, rfl⟩
      rintro (hσS | ⟨τ, hτS, rfl⟩)
      · exact hnot (Or.inl ⟨σ, hσS, rfl⟩)
      · exact hnot (Or.inr ⟨τ.image e, ⟨τ, hτS, rfl⟩, (Finset.image_insert _ _ _).symm⟩)
    · rintro ⟨σ, ⟨hσC, hnot⟩, rfl⟩
      refine ⟨⟨σ, hσC, rfl⟩, ?_⟩
      rintro (⟨τ, hτS, heq⟩ | ⟨_, ⟨τ, hτS, rfl⟩, heq⟩)
      · exact hnot (Or.inl (himg_inj heq ▸ hτS))
      · rw [← Finset.image_insert] at heq
        exact hnot (Or.inr ⟨τ, hτS, himg_inj heq⟩)
  rw [hset] at hbatch
  exact hbatch

/-- Single stellar subdivision of a face σ ∈ T at a new vertex (inr ()), mapping it to F u0. -/
private lemma stellar_subdiv_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) (F : α → V)
    (σ : Finset α) (u0 : α) (hT : IsSimpMap W T F) (hσ : σ ∈ T) (hu0 : u0 ∈ σ) :
    let clStar := T.filter fun ρ => ∃ ρ' ∈ T, σ ⊆ ρ' ∧ ρ ⊆ ρ'
    let T' : Finset (Finset (α ⊕ Unit)) :=
      (T.filter fun ρ => ¬ σ ⊆ ρ).image (image inl) ∪
      {{inr ()}} ∪
      (clStar.filter fun ρ => ¬ σ ⊆ ρ).image (fun ρ => insert (inr ()) (ρ.image inl))
    let F' : α ⊕ Unit → V := Sum.elim F (fun _ => F u0)
    QType Q T F ↔ QType Q T' F' := by
  intro clStar T' F'
  let M : Finset (Finset (α ⊕ Unit)) :=
    T.image (image inl) ∪ {{inr ()}} ∪ clStar.image (fun ρ => insert (inr ()) (ρ.image inl))
  have hM_simp : IsSimpMap W M F' := by
    intro s hs
    simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, clStar, Finset.mem_filter] at hs
    rcases hs with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, ⟨hρ, ρ', hρ', hσρ', hρρ'⟩, rfl⟩
    · refine ⟨(hT ρ hρ).1.image _, fun t hts ht => ?_, ?_⟩
      · let τ := ρ.filter fun a => inl a ∈ t
        have ht_eq : τ.image inl = t := by
          ext x; simp only [Finset.mem_image, τ, Finset.mem_filter]
          constructor
          · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
          · intro hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hts hx); exact ⟨a, ⟨ha, hx⟩, rfl⟩
        have hτne : τ.Nonempty := by
          obtain ⟨x, hx⟩ := ht; rw [← ht_eq] at hx
          obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx; exact ⟨a, ha⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨τ, (hT ρ hρ).2.1 τ (Finset.filter_subset _ _) hτne, ht_eq⟩))
      · rw [Finset.image_image]; simpa [F'] using (hT ρ hρ).2.2
    · refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_, ?_⟩
      · have : t = {inr ()} := (Finset.subset_singleton_iff.mp hts).resolve_left (Finset.nonempty_iff_ne_empty.mp ht)
        rw [this]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · rw [Finset.image_singleton]
        exact hW_dc _ (hT σ hσ).2.2 {F u0} (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem F hu0))
          (Finset.singleton_nonempty _)
    · refine ⟨Finset.insert_nonempty _ _, fun t hts ht => ?_, ?_⟩
      · by_cases hw : inr () ∈ t
        · let τ := ρ.filter fun a => inl a ∈ t
          have ht_eq : insert (inr ()) (τ.image inl) = t := by
            ext x; simp only [Finset.mem_insert, Finset.mem_image, τ, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨a, ⟨_, ha⟩, rfl⟩); exact hw; exact ha
            · intro hx
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx2
              · exact Or.inl rfl
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2; exact Or.inr ⟨a, ⟨ha, hx⟩, rfl⟩
          by_cases hτne : τ.Nonempty
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ, ?_, ht_eq⟩)
            exact Finset.mem_filter.mpr ⟨(hT ρ hρ).2.1 τ (Finset.filter_subset _ _) hτne,
              ρ', hρ', hσρ', (Finset.filter_subset _ _).trans hρρ'⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hτne
            rw [hτne, Finset.image_empty] at ht_eq
            rw [← ht_eq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · let τ := ρ.filter fun a => inl a ∈ t
          have ht_eq : τ.image inl = t := by
            ext x; simp only [Finset.mem_image, τ, Finset.mem_filter]
            constructor
            · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
            · intro hx
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx2
              · exact absurd hx hw
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2; exact ⟨a, ⟨ha, hx⟩, rfl⟩
          have hτne : τ.Nonempty := by
            obtain ⟨x, hx⟩ := ht; rw [← ht_eq] at hx
            obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx; exact ⟨a, ha⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨τ, (hT ρ hρ).2.1 τ (Finset.filter_subset _ _) hτne, ht_eq⟩))
      · refine hW_dc _ (hT ρ' hρ').2.2 _ ?_ ((Finset.insert_nonempty _ _).image F')
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_image_of_mem F (hσρ' hu0)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx2
          exact Finset.mem_image_of_mem F (hρρ' ha)
  -- Collapse 1: M -> T.image (image inl) using x = inl u0
  let S1 := M.filter fun s => inr () ∈ s ∧ inl u0 ∉ s
  have hcol1 : QType Q M F' ↔ QType Q (M \ (S1 ∪ S1.image (insert (inl u0)))) F' := by
    refine QType_batch_collapse hQ M S1 F' (inl u0) hM_simp (Finset.filter_subset _ _) ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
      simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, clStar, Finset.mem_filter] at hs' ⊢
      rcases hs'.1 with (⟨ρ, _, rfl⟩ | rfl) | ⟨ρ, ⟨hρ, ρ', hρ', hσρ', hρρ'⟩, rfl⟩
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hs'.2.1; simp at h
      · right
        refine ⟨{u0}, ⟨(hT σ hσ).2.1 {u0} (Finset.singleton_subset_iff.mpr hu0) (Finset.singleton_nonempty _),
          σ, hσ, le_rfl, Finset.singleton_subset_iff.mpr hu0⟩, ?_⟩
        ext x; simp [or_comm]
      · right
        refine ⟨insert u0 ρ, ⟨(hT ρ' hρ').2.1 (insert u0 ρ) (Finset.insert_subset (hσρ' hu0) hρρ')
          (Finset.insert_nonempty _ _), ρ', hρ', hσρ', Finset.insert_subset (hσρ' hu0) hρρ'⟩, ?_⟩
        rw [Finset.image_insert, Finset.insert_comm]
    · intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hwρ : inr () ∈ ρ := hlt.1 hs'.2.1
      by_cases huρ : inl u0 ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase (inl u0), ?_, Finset.insert_erase huρ⟩
        have hw_er : inr () ∈ ρ.erase (inl u0) := Finset.mem_erase.mpr ⟨by simp, hwρ⟩
        exact Finset.mem_filter.mpr ⟨(hM_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr (), hw_er⟩,
          hw_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hwρ, huρ⟩)
  have hset1 : M \ (S1 ∪ S1.image (insert (inl u0))) = T.image (image inl) := by
    ext s
    simp only [S1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hsM, hnot1, hnot2⟩
      have hnw : inr () ∉ s := by
        intro hw
        by_cases hu : inl u0 ∈ s
        · apply hnot2
          have hw_er : inr () ∈ s.erase (inl u0) := Finset.mem_erase.mpr ⟨by simp, hw⟩
          exact ⟨s.erase (inl u0), ⟨(hM_simp s hsM).2.1 _ (Finset.erase_subset _ _) ⟨inr (), hw_er⟩,
            hw_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hu⟩
        · exact hnot1 ⟨hsM, hw, hu⟩
      simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hsM
      rcases hsM with (hTimg | rfl) | ⟨ρ, _, rfl⟩
      · exact hTimg
      · exact absurd (Finset.mem_singleton_self _) hnw
      · exact absurd (Finset.mem_insert_self _ _) hnw
    · rintro ⟨ρ, hρ, rfl⟩
      have hnw : inr () ∉ ρ.image inl := by simp
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ)),
        fun h => hnw h.2.1, ?_⟩
      rintro ⟨t, ⟨_, hwt, _⟩, heq⟩
      exact hnw (heq ▸ Finset.mem_insert_of_mem hwt)
  rw [hset1] at hcol1
  -- Collapse 2: M -> T' using x = inr ()
  let S2 := M.filter fun s => σ.image inl ⊆ s ∧ inr () ∉ s
  have hcol2 : QType Q M F' ↔ QType Q (M \ (S2 ∪ S2.image (insert (inr ())))) F' := by
    refine QType_batch_collapse hQ M S2 F' (inr ()) hM_simp (Finset.filter_subset _ _) ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
      have hsT : s ∈ T.image (image inl) := by
        simp only [M, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hs'
        rcases hs'.1 with (h1 | rfl) | ⟨_, _, rfl⟩
        · exact Finset.mem_image.mpr h1
        · exact absurd (Finset.mem_singleton_self _) hs'.2.2
        · exact absurd (Finset.mem_insert_self _ _) hs'.2.2
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hsT
      have hσρ : σ ⊆ ρ := fun a ha => by
        have := hs'.2.1 (Finset.mem_image_of_mem inl ha)
        simpa using this
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨ρ, Finset.mem_filter.mpr ⟨hρ, ρ, hρ, hσρ, le_rfl⟩, rfl⟩)
    · intro s hs ρ hρ hlt
      have hs' := Finset.mem_filter.mp hs
      have hsubρ : σ.image inl ⊆ ρ := hs'.2.1.trans hlt.1
      by_cases hwρ : inr () ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase (inr ()), ?_, Finset.insert_erase hwρ⟩
        have hsub_er : σ.image inl ⊆ ρ.erase (inr ()) := fun x hx =>
          Finset.mem_erase.mpr ⟨by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; simp, hsubρ hx⟩
        have her_ne : (ρ.erase (inr ())).Nonempty := ((hT σ hσ).1.image inl).mono hsub_er
        exact Finset.mem_filter.mpr ⟨(hM_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) her_ne,
          hsub_er, Finset.notMem_erase _ _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hsubρ, hwρ⟩)
  have hset2 : M \ (S2 ∪ S2.image (insert (inr ()))) = T' := by
    ext s
    simp only [S2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hsM, hnot1, hnot2⟩
      have hnsub : ¬ σ.image inl ⊆ s := by
        intro hsub
        by_cases hw : inr () ∈ s
        · apply hnot2
          have hsub_er : σ.image inl ⊆ s.erase (inr ()) := fun x hx =>
            Finset.mem_erase.mpr ⟨by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; simp, hsub hx⟩
          have her_ne : (s.erase (inr ())).Nonempty := ((hT σ hσ).1.image inl).mono hsub_er
          exact ⟨s.erase (inr ()), ⟨(hM_simp s hsM).2.1 _ (Finset.erase_subset _ _) her_ne,
            hsub_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hw⟩
        · exact hnot1 ⟨hsM, hsub, hw⟩
      simp only [M, T', Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter] at hsM ⊢
      rcases hsM with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, hρc, rfl⟩
      · left; left
        refine ⟨ρ, ⟨hρ, fun hσρ => hnsub (Finset.image_subset_image hσρ)⟩, rfl⟩
      · left; right; rfl
      · right
        refine ⟨ρ, ⟨hρc, fun hσρ => hnsub ((Finset.image_subset_image hσρ).trans (Finset.subset_insert _ _))⟩, rfl⟩
    · intro hsT'
      have hsM : s ∈ M := by
        simp only [M, T', Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter] at hsT' ⊢
        rcases hsT' with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, hρ, rfl⟩
        · exact Or.inl (Or.inl ⟨ρ, hρ.1, rfl⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨ρ, hρ.1, rfl⟩
      have hnsub : ¬ σ.image inl ⊆ s := by
        simp only [T', Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter] at hsT'
        rcases hsT' with (⟨ρ, hρ, rfl⟩ | rfl) | ⟨ρ, hρ, rfl⟩
        · intro hsub; apply hρ.2; intro a ha; simpa using hsub (Finset.mem_image_of_mem inl ha)
        · intro hsub
          have := hsub (Finset.mem_image_of_mem inl hu0)
          simp at this
        · intro hsub; apply hρ.2; intro a ha
          have := hsub (Finset.mem_image_of_mem inl ha)
          rcases Finset.mem_insert.mp this with h | h
          · simp at h
          · simpa using h
      refine ⟨hsM, fun h => hnsub h.2.1, ?_⟩
      rintro ⟨t, ⟨_, hsubt, _⟩, rfl⟩
      exact hnsub (hsubt.trans (Finset.subset_insert _ _))
  rw [hset2] at hcol2
  have hQ_inl : QType Q T F ↔ QType Q (T.image (image inl)) F' :=
    QType_of_inj hW_dc hQ ⟨inl, Sum.inl_injective⟩ T F F' hT (fun _ => rfl)
  exact hQ_inl.trans (hcol1.symm.trans hcol2)

/-- Barycentric subdivision via Mixed(T, Done) invariant. -/
private noncomputable def orderComplex {α : Type*} [Fintype α] [PartialOrder α] : Finset (Finset α) :=
  @Finset.filter _ (fun s => s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a)
    (fun _ => Classical.propDecidable _) univ

private lemma mem_orderComplex {α : Type*} [Fintype α] [PartialOrder α] {s : Finset α} :
    s ∈ orderComplex (α := α) ↔ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := by
  dsimp only [orderComplex]
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans (and_iff_right (Finset.mem_univ _))

private lemma barycentric_subdiv_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) (F : α → V)
    (hT : IsSimpMap W T F)
    (pick : ∀ σ : {s : Finset α // s ∈ T}, α)
    (hpick : ∀ σ : {s : Finset α // s ∈ T}, pick σ ∈ σ.1) :
    QType Q T F ↔ QType Q (orderComplex (α := {s : Finset α // s ∈ T})) (fun σ => F (pick σ)) := by
  classical
  let Vert := α ⊕ {s : Finset α // s ∈ T}
  let Fmix : Vert → V := Sum.elim F (fun σ => F (pick σ))
  let tauOf (s : Finset Vert) : Finset α := univ.filter fun a => inl a ∈ s
  let chOf (s : Finset Vert) : Finset {s : Finset α // s ∈ T} := univ.filter fun x => inr x ∈ s
  have mem_tauOf : ∀ s a, a ∈ tauOf s ↔ inl a ∈ s := fun s a => by simp [tauOf]
  have mem_chOf : ∀ s x, x ∈ chOf s ↔ inr x ∈ s := fun s x => by simp [chOf]
  let IsChain (D : Finset (Finset α)) (ch : Finset {s : Finset α // s ∈ T}) : Prop :=
    (∀ x ∈ ch, x.1 ∈ D) ∧ ∀ x ∈ ch, ∀ y ∈ ch, x.1 ⊆ y.1 ∨ y.1 ⊆ x.1
  let Mixed (D : Finset (Finset α)) : Finset (Finset Vert) :=
    univ.filter fun s => s.Nonempty ∧
      IsChain D (chOf s) ∧
      ((tauOf s).Nonempty → tauOf s ∉ D) ∧
      (chOf s = ∅ → tauOf s ∈ T) ∧
      (∀ x ∈ chOf s, tauOf s ⊂ x.1)
  have mem_Mixed : ∀ D s, s ∈ Mixed D ↔ s.Nonempty ∧
      IsChain D (chOf s) ∧
      ((tauOf s).Nonempty → tauOf s ∉ D) ∧
      (chOf s = ∅ → tauOf s ∈ T) ∧
      (∀ x ∈ chOf s, tauOf s ⊂ x.1) := fun D s => by
    dsimp only [Mixed]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hMixed_simp : ∀ D : Finset (Finset α),
      (∀ σ ∈ D, σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ D) →
      IsSimpMap W (Mixed D) Fmix := by
    intro D hD s hs
    obtain ⟨hsne, hch, hτnotD, hch0, hssub⟩ := (mem_Mixed D s).mp hs
    refine ⟨hsne, fun t hts ht => ?_, ?_⟩
    · rw [mem_Mixed]
      have hτsub : tauOf t ⊆ tauOf s := fun a ha => (mem_tauOf s a).mpr (hts ((mem_tauOf t a).mp ha))
      have hchsub : chOf t ⊆ chOf s := fun x hx => (mem_chOf s x).mpr (hts ((mem_chOf t x).mp hx))
      refine ⟨ht, ⟨fun x hx => hch.1 x (hchsub hx), fun x hx y hy => hch.2 x (hchsub hx) y (hchsub hy)⟩,
        ?_, ?_, fun x hx => lt_of_le_of_lt hτsub (hssub x (hchsub hx))⟩
      · intro hτ'ne hτ'D
        by_cases hch_emp : chOf s = ∅
        · exact hτnotD (hτ'ne.mono hτsub) ((hD _ hτ'D).2.2 (tauOf s) (hch0 hch_emp) hτsub)
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hch_emp
          exact hτnotD (hτ'ne.mono hτsub)
            ((hD _ hτ'D).2.2 (tauOf s) ((hT x.1 x.2).2.1 _ (hssub x hx).1 (hτ'ne.mono hτsub)) hτsub)
      · intro hch'0
        have hτ'ne : (tauOf t).Nonempty := by
          obtain ⟨v, hv⟩ := ht
          cases v with
          | inl a => exact ⟨a, (mem_tauOf t a).mpr hv⟩
          | inr x =>
            have : x ∈ chOf t := (mem_chOf t x).mpr hv
            rw [hch'0] at this; simp at this
        by_cases hch_emp : chOf s = ∅
        · exact (hT _ (hch0 hch_emp)).2.1 _ hτsub hτ'ne
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hch_emp
          exact (hT x.1 x.2).2.1 _ (hτsub.trans (hssub x hx).1) hτ'ne
    · by_cases hch_emp : chOf s = ∅
      · refine hW_dc _ (hT _ (hch0 hch_emp)).2.2 (s.image Fmix) ?_ (hsne.image _)
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        cases z with
        | inl a => exact Finset.mem_image_of_mem F ((mem_tauOf s a).mpr hz)
        | inr x =>
          have : x ∈ chOf s := (mem_chOf s x).mpr hz
          rw [hch_emp] at this; simp at this
      · have hch_ne : (chOf s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hch_emp
        obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image (chOf s) (fun x => x.1.card) hch_ne
        refine hW_dc _ (hT xmax.1 xmax.2).2.2 (s.image Fmix) ?_ (hsne.image _)
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        cases z with
        | inl a => exact Finset.mem_image_of_mem F ((hssub xmax hxmax).1 ((mem_tauOf s a).mpr hz))
        | inr x =>
          have hx : x ∈ chOf s := (mem_chOf s x).mpr hz
          have hxsub : x.1 ⊆ xmax.1 := by
            rcases hch.2 x hx xmax hxmax with h1 | h2
            · exact h1
            · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
          exact Finset.mem_image_of_mem F (hxsub (hpick x))
  have hstep : ∀ k : ℕ, ∀ D : Finset (Finset α),
      (∀ σ ∈ D, σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ D) →
      (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D).card = k →
      (QType Q (Mixed D) Fmix ↔ QType Q (Mixed (T.filter fun σ => 2 ≤ σ.card)) Fmix) := by
    intro k
    induction k with
    | zero =>
      intro D hD hk
      have heq : D = T.filter fun σ => 2 ≤ σ.card := by
        ext σ; simp only [Finset.mem_filter]
        constructor
        · intro h; exact ⟨(hD σ h).1, (hD σ h).2.1⟩
        · rintro ⟨hσT, h2⟩
          by_contra hnot
          have hpos : 0 < (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D).card :=
            Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσT, h2, hnot⟩⟩
          omega
      rw [heq]
    | succ k ih =>
      intro D hD hk
      let Rem := T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D
      have hRem_ne : Rem.Nonempty := Finset.card_pos.mp (by dsimp only [Rem]; omega)
      obtain ⟨σ0, hσ0Rem, hσ0max⟩ := Finset.exists_max_image Rem Finset.card hRem_ne
      have hσ0' := Finset.mem_filter.mp hσ0Rem
      have hσ0T : σ0 ∈ T := hσ0'.1
      have hσ0_2 : 2 ≤ σ0.card := hσ0'.2.1
      have hσ0_nD : σ0 ∉ D := hσ0'.2.2
      let x0 : {s : Finset α // s ∈ T} := ⟨σ0, hσ0T⟩
      let D' := insert σ0 D
      have hD' : ∀ σ ∈ D', σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ D' := by
        intro σ hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσD
        · refine ⟨hσ0T, hσ0_2, fun ρ hρT hsub => ?_⟩
          rcases eq_or_ssubset_of_subset hsub with rfl | hss
          · exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_contra hnot
            have hle := hσ0max ρ (Finset.mem_filter.mpr ⟨hρT, le_trans hσ0_2 (Finset.card_le_card hsub), hnot⟩)
            have hlt := Finset.card_lt_card hss
            omega
        · exact ⟨(hD σ hσD).1, (hD σ hσD).2.1, fun ρ hρT hsub => Finset.mem_insert_of_mem ((hD σ hσD).2.2 ρ hρT hsub)⟩
      have hσ0_in_MD : σ0.image inl ∈ Mixed D := by
        rw [mem_Mixed]
        have hτeq : tauOf (σ0.image inl) = σ0 := by ext a; simp [mem_tauOf]
        have hcheq : chOf (σ0.image inl) = ∅ := by ext x; simp [mem_chOf]
        rw [hτeq, hcheq]
        exact ⟨(hT σ0 hσ0T).1.image _, ⟨by simp, by simp⟩, fun _ => hσ0_nD, fun _ => hσ0T, by simp⟩
      have hst := stellar_subdiv_Q hW_dc hQ (Mixed D) Fmix (σ0.image inl) (inl (pick x0))
        (hMixed_simp D hD) hσ0_in_MD (Finset.mem_image_of_mem inl (hpick x0))
      have hx0_unused : ∀ s ∈ Mixed D, inr x0 ∉ s := fun s hs hmem =>
        hσ0_nD (((mem_Mixed D s).mp hs).2.1.1 x0 ((mem_chOf s x0).mpr hmem))
      let φ : Vert ↪ Vert ⊕ Unit :=
        ⟨fun z => if z = inr x0 then inr () else inl z, by
          intro a b hab
          by_cases ha : a = inr x0 <;> by_cases hb : b = inr x0
          · rw [ha, hb]
          · simp [ha, hb] at hab
          · simp [ha, hb] at hab
          · simp [ha, hb] at hab; exact hab⟩
      have hφ_apply : ∀ z : Vert, φ z = if z = inr x0 then inr () else inl z := fun _ => rfl
      have hφ_F : ∀ z : Vert, (Sum.elim Fmix (fun _ => Fmix (inl (pick x0)))) (φ z) = Fmix z := by
        intro z; rw [hφ_apply]; by_cases hz : z = inr x0
        · subst hz; simp [Fmix]
        · simp [hz]
      have hφ_eq : (Mixed D').image (image φ) =
          (((Mixed D).filter fun ρ => ¬ σ0.image inl ⊆ ρ).image (image inl) ∪
          {{inr ()}} ∪
          (((Mixed D).filter fun ρ => ∃ ρ' ∈ Mixed D, σ0.image inl ⊆ ρ' ∧ ρ ⊆ ρ').filter
            fun ρ => ¬ σ0.image inl ⊆ ρ).image (fun ρ => insert (inr ()) (ρ.image inl))) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htne, hch, hτnotD', hch0, hssub⟩ := (mem_Mixed D' t).mp ht
          by_cases hx0t : inr x0 ∈ t
          · let t' := t.erase (inr x0)
            have ht'_φ : t.image φ = insert (inr ()) (t'.image inl) := by
              ext y; simp only [Finset.mem_image, Finset.mem_insert, t', Finset.mem_erase]
              constructor
              · rintro ⟨z, hz, rfl⟩
                rw [hφ_apply]
                by_cases hzx : z = inr x0
                · simp [hzx]
                · right; exact ⟨z, ⟨hzx, hz⟩, by simp [hzx]⟩
              · rintro (rfl | ⟨z, ⟨hzx, hz⟩, rfl⟩)
                · exact ⟨inr x0, hx0t, by rw [hφ_apply]; simp⟩
                · exact ⟨z, hz, by rw [hφ_apply]; simp [hzx]⟩
            by_cases ht'ne : t'.Nonempty
            · right
              have hτt' : tauOf t' = tauOf t := by ext a; simp [mem_tauOf, t']
              have hcht' : chOf t' = (chOf t).erase x0 := by ext x; simp [mem_chOf, t']
              refine ⟨t', ⟨⟨?_, ?_⟩, ?_⟩, ht'_φ.symm⟩
              · rw [mem_Mixed, hτt', hcht']
                refine ⟨ht'ne, ⟨fun x hx => ?_, fun x hx y hy =>
                  hch.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩,
                  fun hne hDmem => hτnotD' hne (Finset.mem_insert_of_mem hDmem), ?_,
                  fun x hx => hssub x (Finset.mem_of_mem_erase hx)⟩
                · have hx' := Finset.mem_erase.mp hx
                  rcases Finset.mem_insert.mp (hch.1 x hx'.2) with h | h
                  · exact absurd (Subtype.ext h) hx'.1
                  · exact h
                · intro hch_emp
                  have hτne : (tauOf t).Nonempty := by
                    obtain ⟨z, hz⟩ := ht'ne
                    cases z with
                    | inl a => exact ⟨a, (mem_tauOf t a).mpr (Finset.mem_of_mem_erase hz)⟩
                    | inr x =>
                      have : x ∈ (chOf t).erase x0 := hcht' ▸ (mem_chOf t' x).mpr hz
                      rw [hch_emp] at this; simp at this
                  exact (hT σ0 hσ0T).2.1 _ (hssub x0 ((mem_chOf t x0).mpr hx0t)).1 hτne
              · let ρ' := t' ∪ σ0.image inl
                refine ⟨ρ', ?_, Finset.subset_union_right, Finset.subset_union_left⟩
                have hτ_ρ' : tauOf ρ' = σ0 := by
                  ext a; simp only [mem_tauOf, ρ', Finset.mem_union, Finset.mem_image, t', Finset.mem_erase]
                  constructor
                  · rintro (⟨_, ha⟩ | ⟨b, hb, hab⟩)
                    · exact (hssub x0 ((mem_chOf t x0).mpr hx0t)).1 ((mem_tauOf t a).mpr ha)
                    · exact (Sum.inl.inj hab) ▸ hb
                  · intro ha; exact Or.inr ⟨a, ha, rfl⟩
                have hch_ρ' : chOf ρ' = (chOf t).erase x0 := by ext x; simp [mem_chOf, ρ', t']
                rw [mem_Mixed, hτ_ρ', hch_ρ']
                refine ⟨((hT σ0 hσ0T).1.image inl).mono Finset.subset_union_right,
                  ⟨fun x hx => ?_, fun x hx y hy =>
                    hch.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩,
                  fun _ => hσ0_nD, fun _ => hσ0T, fun x hx => ?_⟩
                · have hx' := Finset.mem_erase.mp hx
                  rcases Finset.mem_insert.mp (hch.1 x hx'.2) with h | h
                  · exact absurd (Subtype.ext h) hx'.1
                  · exact h
                · have hx' := Finset.mem_erase.mp hx
                  have hxD : x.1 ∈ D := by
                    rcases Finset.mem_insert.mp (hch.1 x hx'.2) with h | h
                    · exact absurd (Subtype.ext h) hx'.1
                    · exact h
                  rcases hch.2 x hx'.2 x0 ((mem_chOf t x0).mpr hx0t) with hle | hge
                  · exact absurd ((hD x.1 hxD).2.2 σ0 hσ0T hle) hσ0_nD
                  · exact Finset.ssubset_iff_subset_ne.mpr ⟨hge, fun h => hx'.1 (Subtype.ext h.symm)⟩
              · intro hsub_σ0
                have hss := hssub x0 ((mem_chOf t x0).mpr hx0t)
                have hge : σ0 ⊆ tauOf t := fun a ha =>
                  (mem_tauOf t a).mpr (Finset.mem_of_mem_erase (hsub_σ0 (Finset.mem_image_of_mem inl ha)))
                exact hss.not_subset hge
            · rw [Finset.not_nonempty_iff_eq_empty] at ht'ne
              rw [ht'ne, Finset.image_empty] at ht'_φ
              left; right; exact ht'_φ
          · left; left
            have himg_eq : t.image φ = t.image inl := by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hx0t (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hx0t (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
            refine ⟨t, ⟨?_, ?_⟩, himg_eq.symm⟩
            · rw [mem_Mixed]
              refine ⟨htne, ⟨fun x hx => ?_, hch.2⟩,
                fun hne hDmem => hτnotD' hne (Finset.mem_insert_of_mem hDmem), hch0, hssub⟩
              rcases Finset.mem_insert.mp (hch.1 x hx) with h | h
              · have hxeq : x = x0 := Subtype.ext h
                exact absurd (hxeq ▸ (mem_chOf t x).mp hx) hx0t
              · exact h
            · intro hsub_σ0
              have hσ0τ : σ0 ⊆ tauOf t := fun a ha =>
                (mem_tauOf t a).mpr (hsub_σ0 (Finset.mem_image_of_mem inl ha))
              have hτne : (tauOf t).Nonempty := (hT σ0 hσ0T).1.mono hσ0τ
              by_cases hch_emp : chOf t = ∅
              · exact hτnotD' hτne ((hD' σ0 (Finset.mem_insert_self _ _)).2.2 _ (hch0 hch_emp) hσ0τ)
              · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hch_emp
                exact hτnotD' hτne ((hD' σ0 (Finset.mem_insert_self _ _)).2.2 _
                  ((hT x.1 x.2).2.1 _ (hssub x hx).1 hτne) hσ0τ)
        · rintro ((⟨t, ⟨htMD, hnsub⟩, rfl⟩ | rfl) | ⟨t, ⟨⟨htMD, ρ', hρ'MD, hσ0ρ', htρ'⟩, hnsub⟩, rfl⟩)
          · have hno : inr x0 ∉ t := hx0_unused t htMD
            obtain ⟨htne, hch, hτnotD, hch0, hssub⟩ := (mem_Mixed D t).mp htMD
            refine ⟨t, ?_, ?_⟩
            · rw [mem_Mixed]
              refine ⟨htne, ⟨fun x hx => Finset.mem_insert_of_mem (hch.1 x hx), hch.2⟩,
                ?_, hch0, hssub⟩
              intro hτne hτD'
              rcases Finset.mem_insert.mp hτD' with hτeq | hτD
              · apply hnsub; intro y hy
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
                exact (mem_tauOf t a).mp (hτeq ▸ ha)
              · exact hτnotD hτne hτD
            · ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
              · rintro ⟨z, hz, rfl⟩
                have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
          · refine ⟨{inr x0}, ?_, ?_⟩
            · rw [mem_Mixed]
              have hτ0 : tauOf {inr x0} = ∅ := by ext a; simp [mem_tauOf]
              have hch0' : chOf {inr x0} = {x0} := by ext x; simp [mem_chOf]
              rw [hτ0, hch0']
              refine ⟨Finset.singleton_nonempty _, ⟨by simp [D', x0], by simp⟩, by simp, by simp, ?_⟩
              intro x hx; rw [Finset.mem_singleton.mp hx]
              exact Finset.empty_ssubset.mpr (hT σ0 hσ0T).1
            · rw [Finset.image_singleton, hφ_apply]; simp
          · have hno : inr x0 ∉ t := hx0_unused t htMD
            obtain ⟨htne, hch, hτnotD, _, hssub⟩ := (mem_Mixed D t).mp htMD
            obtain ⟨_, _, hτ'notD, hch0', hssub'⟩ := (mem_Mixed D ρ').mp hρ'MD
            have hσ0_sub_τ' : σ0 ⊆ tauOf ρ' := fun a ha =>
              (mem_tauOf ρ' a).mpr (hσ0ρ' (Finset.mem_image_of_mem inl ha))
            have hτ'_eq : tauOf ρ' = σ0 := by
              by_contra hne
              have hss : σ0 ⊂ tauOf ρ' := Finset.ssubset_iff_subset_ne.mpr ⟨hσ0_sub_τ', Ne.symm hne⟩
              have hτ'ne : (tauOf ρ').Nonempty := (hT σ0 hσ0T).1.mono hσ0_sub_τ'
              have hτ'T : tauOf ρ' ∈ T := by
                by_cases he : chOf ρ' = ∅
                · exact hch0' he
                · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
                  exact (hT x.1 x.2).2.1 _ (hssub' x hx).1 hτ'ne
              have hτ'D : tauOf ρ' ∈ D := by
                by_contra hnot
                have hle := hσ0max _ (Finset.mem_filter.mpr ⟨hτ'T, le_trans hσ0_2 (Finset.card_le_card hσ0_sub_τ'), hnot⟩)
                have hlt := Finset.card_lt_card hss
                omega
              exact hτ'notD hτ'ne hτ'D
            have hτ_sub_σ0 : tauOf t ⊆ σ0 := by
              rw [← hτ'_eq]
              exact fun a ha => (mem_tauOf ρ' a).mpr (htρ' ((mem_tauOf t a).mp ha))
            have hτ_ssub_σ0 : tauOf t ⊂ σ0 := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hτ_sub_σ0, fun heq => hnsub ?_⟩
              intro y hy
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
              exact (mem_tauOf t a).mp (heq.symm ▸ ha)
            refine ⟨insert (inr x0) t, ?_, ?_⟩
            · rw [mem_Mixed]
              have hτ_eq : tauOf (insert (inr x0) t) = tauOf t := by ext a; simp [mem_tauOf]
              have hch_eq : chOf (insert (inr x0) t) = insert x0 (chOf t) := by ext x; simp [mem_chOf]
              rw [hτ_eq, hch_eq]
              refine ⟨Finset.insert_nonempty _ _, ⟨fun x hx => ?_, fun x hx y hy => ?_⟩,
                ?_, fun h => absurd h (Finset.insert_ne_empty _ _), fun x hx => ?_⟩
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hch.1 x hx')
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact Or.inl le_rfl
                  · left
                    have hyρ' : y ∈ chOf ρ' := (mem_chOf ρ' y).mpr (htρ' ((mem_chOf t y).mp hy'))
                    have hsuby := (hssub' y hyρ').1
                    rw [hτ'_eq] at hsuby; exact hsuby
                · rcases Finset.mem_insert.mp hy with rfl | hy'
                  · right
                    have hxρ' : x ∈ chOf ρ' := (mem_chOf ρ' x).mpr (htρ' ((mem_chOf t x).mp hx'))
                    have hsubx := (hssub' x hxρ').1
                    rw [hτ'_eq] at hsubx; exact hsubx
                  · exact hch.2 x hx' y hy'
              · intro hτne hτD'
                rcases Finset.mem_insert.mp hτD' with hτeq | hτD
                · exact hτ_ssub_σ0.ne hτeq
                · exact hτnotD hτne hτD
              · rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hτ_ssub_σ0
                · exact hssub x hx'
            · ext y; simp only [Finset.mem_image, Finset.mem_insert]
              constructor
              · rintro ⟨z, rfl | hz, rfl⟩
                · left; rw [hφ_apply]; simp
                · right
                  have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                  exact ⟨z, hz, by rw [hφ_apply]; simp [hne]⟩
              · rintro (rfl | ⟨z, hz, rfl⟩)
                · exact ⟨inr x0, Or.inl rfl, by rw [hφ_apply]; simp⟩
                · have hne : z ≠ inr x0 := fun h => hno (h ▸ hz)
                  exact ⟨z, Or.inr hz, by rw [hφ_apply]; simp [hne]⟩
      have hQ_φ := QType_of_inj hW_dc hQ φ (Mixed D') Fmix
        (Sum.elim Fmix (fun _ => Fmix (inl (pick x0)))) (hMixed_simp D' hD') hφ_F
      rw [hφ_eq] at hQ_φ
      have hRem' : (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D').card = k := by
        have heq : (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ D') = Rem.erase σ0 := by
          ext σ; simp only [Rem, D', Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [heq, Finset.card_erase_of_mem hσ0Rem, hk]; simp
      exact hst.trans (hQ_φ.symm.trans (ih D' hD' hRem'))
  have hD0 : ∀ σ ∈ (∅ : Finset (Finset α)), σ ∈ T ∧ 2 ≤ σ.card ∧ ∀ ρ ∈ T, σ ⊆ ρ → ρ ∈ (∅ : Finset (Finset α)) := by
    simp
  have hwalk := hstep (T.filter fun σ => 2 ≤ σ.card ∧ σ ∉ (∅ : Finset (Finset α))).card ∅ hD0 rfl
  have hT_to_M0 : QType Q T F ↔ QType Q (Mixed ∅) Fmix := by
    have heq : Mixed ∅ = T.image (image (inl : α → Vert)) := by
      ext s
      rw [mem_Mixed, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨hchD, _⟩, _, hch0, _⟩
        have hch_emp : chOf s = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; exact Finset.notMem_empty _ (hchD x hx)
        refine ⟨tauOf s, hch0 hch_emp, ?_⟩
        ext z; simp only [Finset.mem_image]
        cases z with
        | inl a => simp [mem_tauOf]
        | inr x =>
          constructor
          · rintro ⟨_, _, h⟩; simp at h
          · intro hx; have : x ∈ chOf s := (mem_chOf s x).mpr hx; rw [hch_emp] at this; simp at this
      · rintro ⟨σ, hσ, rfl⟩
        have hτ : tauOf (σ.image inl) = σ := by ext a; simp [mem_tauOf]
        have hch : chOf (σ.image inl) = ∅ := by ext x; simp [mem_chOf]
        rw [hτ, hch]
        exact ⟨(hT σ hσ).1.image _, ⟨by simp, by simp⟩, by simp, fun _ => hσ, by simp⟩
    rw [heq]
    exact QType_of_inj hW_dc hQ ⟨inl, Sum.inl_injective⟩ T F Fmix hT (fun _ => rfl)
  let Dfull := T.filter fun σ => 2 ≤ σ.card
  let ψ : {s : Finset α // s ∈ T} ↪ Vert :=
    ⟨fun x => if x.1.card = 1 then inl (pick x) else inr x, by
      intro x y hxy
      by_cases hx : x.1.card = 1 <;> by_cases hy : y.1.card = 1
      · simp only [if_pos hx, if_pos hy, Sum.inl.injEq] at hxy
        have hxeq : x.1 = {pick x} := (Finset.card_eq_one.mp hx).elim fun a ha => by
          have : pick x = a := Finset.mem_singleton.mp (ha ▸ hpick x)
          rw [ha, this]
        have hyeq : y.1 = {pick y} := (Finset.card_eq_one.mp hy).elim fun a ha => by
          have : pick y = a := Finset.mem_singleton.mp (ha ▸ hpick y)
          rw [ha, this]
        exact Subtype.ext (by rw [hxeq, hyeq, Sum.inl.inj hxy])
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy; exact Sum.inr.inj hxy⟩
  have hψ_apply : ∀ x : {s : Finset α // s ∈ T}, ψ x = if x.1.card = 1 then inl (pick x) else inr x := fun _ => rfl
  have hψ_F : ∀ x : {s : Finset α // s ∈ T}, Fmix (ψ x) = F (pick x) := by
    intro x; rw [hψ_apply]; split_ifs <;> rfl
  have hOC_simp : IsSimpMap W (orderComplex (α := {s : Finset α // s ∈ T})) (fun σ => F (pick σ)) := by
    intro s hs
    simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, ?_⟩
    · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩
    · obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs.1
      refine hW_dc _ (hT xmax.1 xmax.2).2.2 (s.image fun σ => F (pick σ)) ?_ (hs.1.image _)
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hxsub : x.1 ⊆ xmax.1 := by
        rcases hs.2 x hx xmax hxmax with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
      exact Finset.mem_image_of_mem F (hxsub (hpick x))
  have hψ_img : (orderComplex (α := {s : Finset α // s ∈ T})).image (image ψ) = Mixed Dfull := by
    ext s
    rw [Finset.mem_image, mem_Mixed]
    constructor
    · rintro ⟨C, hC, rfl⟩
      simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨hCne, hCchain⟩ := hC
      have hτ_le1 : (tauOf (C.image ψ)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨x, hxC, hxa⟩ := Finset.mem_image.mp ((mem_tauOf _ a).mp ha)
        obtain ⟨y, hyC, hyb⟩ := Finset.mem_image.mp ((mem_tauOf _ b).mp hb)
        rw [hψ_apply] at hxa hyb
        have hx1 : x.1.card = 1 := by by_contra h; simp [h] at hxa
        have hy1 : y.1.card = 1 := by by_contra h; simp [h] at hyb
        have hxpa : pick x = a := by simpa [hx1] using hxa
        have hypb : pick y = b := by simpa [hy1] using hyb
        have hxeq : x.1 = {a} := (Finset.card_eq_one.mp hx1).elim fun c hc => by
          have : a = c := Finset.mem_singleton.mp (hc ▸ hxpa ▸ hpick x); rw [hc, this]
        have hyeq : y.1 = {b} := (Finset.card_eq_one.mp hy1).elim fun c hc => by
          have : b = c := Finset.mem_singleton.mp (hc ▸ hypb ▸ hpick y); rw [hc, this]
        rcases hCchain x hxC y hyC with hle | hge
        · have : a ∈ ({b} : Finset α) := hyeq ▸ hle (hxeq ▸ Finset.mem_singleton_self a)
          exact hab (Finset.mem_singleton.mp this)
        · have : b ∈ ({a} : Finset α) := hxeq ▸ hge (hyeq ▸ Finset.mem_singleton_self b)
          exact hab (Finset.mem_singleton.mp this).symm
      refine ⟨hCne.image _, ⟨fun x hx => ?_, fun x hx y hy => ?_⟩, ?_, ?_, ?_⟩
      · obtain ⟨x', hx'C, heq⟩ := Finset.mem_image.mp ((mem_chOf _ x).mp hx)
        rw [hψ_apply] at heq
        have hx'ne1 : x'.1.card ≠ 1 := by intro h; simp [h] at heq
        have hx'eq : x' = x := by simpa [hx'ne1] using heq
        subst x'
        have hpos := Finset.card_pos.mpr (hT x.1 x.2).1
        exact Finset.mem_filter.mpr ⟨x.2, by omega⟩
      · obtain ⟨x', hx'C, hx'eq⟩ := Finset.mem_image.mp ((mem_chOf _ x).mp hx)
        obtain ⟨y', hy'C, hy'eq⟩ := Finset.mem_image.mp ((mem_chOf _ y).mp hy)
        rw [hψ_apply] at hx'eq hy'eq
        have hx'ne1 : x'.1.card ≠ 1 := by intro h; simp [h] at hx'eq
        have hy'ne1 : y'.1.card ≠ 1 := by intro h; simp [h] at hy'eq
        have h1 : x' = x := by simpa [hx'ne1] using hx'eq
        have h2 : y' = y := by simpa [hy'ne1] using hy'eq
        subst x'; subst y'
        exact hCchain x hx'C y hy'C
      · intro _ hD; have := (Finset.mem_filter.mp hD).2; omega
      · intro hch_emp
        obtain ⟨x, hxC⟩ := hCne
        have hx1 : x.1.card = 1 := by
          by_contra h
          have : x ∈ chOf (C.image ψ) := (mem_chOf _ x).mpr (Finset.mem_image.mpr ⟨x, hxC, by rw [hψ_apply]; simp [h]⟩)
          rw [hch_emp] at this; simp at this
        have hxeq : x.1 = {pick x} := (Finset.card_eq_one.mp hx1).elim fun c hc => by
          have : pick x = c := Finset.mem_singleton.mp (hc ▸ hpick x); rw [hc, this]
        have hτ_eq : tauOf (C.image ψ) = x.1 := by
          have hmem : pick x ∈ tauOf (C.image ψ) :=
            (mem_tauOf _ _).mpr (Finset.mem_image.mpr ⟨x, hxC, by rw [hψ_apply]; simp [hx1]⟩)
          rw [hxeq]
          exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by simpa using hτ_le1)).symm
        rw [hτ_eq]; exact x.2
      · intro x hx
        obtain ⟨x', hx'C, hx'eq⟩ := Finset.mem_image.mp ((mem_chOf _ x).mp hx)
        rw [hψ_apply] at hx'eq
        have hx'ne1 : x'.1.card ≠ 1 := by intro h; simp [h] at hx'eq
        have h1 : x' = x := by simpa [hx'ne1] using hx'eq
        subst x'
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha => ?_, fun heq => ?_⟩
        · obtain ⟨y', hy'C, hy'eq⟩ := Finset.mem_image.mp ((mem_tauOf _ a).mp ha)
          rw [hψ_apply] at hy'eq
          have hy'1 : y'.1.card = 1 := by by_contra h; simp [h] at hy'eq
          have hypa : pick y' = a := by simpa [hy'1] using hy'eq
          have hy'eq_set : y'.1 = {a} := (Finset.card_eq_one.mp hy'1).elim fun c hc => by
            have : a = c := Finset.mem_singleton.mp (hc ▸ hypa ▸ hpick y'); rw [hc, this]
          rcases hCchain x hx'C y' hy'C with hle | hge
          · exfalso; have hcard := Finset.card_le_card hle; have hpos := Finset.card_pos.mpr (hT x.1 x.2).1; omega
          · exact hge (hy'eq_set ▸ Finset.mem_singleton_self a)
        · have hpos := Finset.card_pos.mpr (hT x.1 x.2).1
          have hcard := congrArg Finset.card heq
          omega
    · rintro ⟨hsne, hch, hτnotD, hch0, hssub⟩
      by_cases hτne : (tauOf s).Nonempty
      · have hτT : tauOf s ∈ T := by
          by_cases he : chOf s = ∅
          · exact hch0 he
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
            exact (hT x.1 x.2).2.1 _ (hssub x hx).1 hτne
        have hτ1 : (tauOf s).card = 1 := by
          have hnot2 : ¬ 2 ≤ (tauOf s).card := fun h2 => hτnotD hτne (Finset.mem_filter.mpr ⟨hτT, h2⟩)
          have hpos := Finset.card_pos.mpr hτne
          omega
        let xτ : {s : Finset α // s ∈ T} := ⟨tauOf s, hτT⟩
        refine ⟨insert xτ (chOf s), ?_, ?_⟩
        · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Or.inl le_rfl
            · exact Or.inl (hssub y hy').1
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact Or.inr (hssub x hx').1
            · exact hch.2 x hx' y hy'
        · ext z; simp only [Finset.mem_image, Finset.mem_insert]
          have hτeq : tauOf s = {pick xτ} := (Finset.card_eq_one.mp hτ1).elim fun a ha => by
            have : pick xτ = a := Finset.mem_singleton.mp (ha ▸ hpick xτ)
            rw [ha, this]
          constructor
          · rintro ⟨x, rfl | hx, rfl⟩
            · rw [hψ_apply, if_pos hτ1]
              exact (mem_tauOf s (pick xτ)).mp (hpick xτ)
            · have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hx)).2
              have hxne1 : x.1.card ≠ 1 := by omega
              rw [hψ_apply, if_neg hxne1]
              exact (mem_chOf s x).mp hx
          · intro hz
            cases z with
            | inl a =>
              have haτ : a ∈ tauOf s := (mem_tauOf s a).mpr hz
              have ha_eq : a = pick xτ := Finset.mem_singleton.mp (hτeq ▸ haτ)
              exact ⟨xτ, Or.inl rfl, by rw [hψ_apply, if_pos hτ1, ha_eq]⟩
            | inr x =>
              have hxch : x ∈ chOf s := (mem_chOf s x).mpr hz
              have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hxch)).2
              have hxne1 : x.1.card ≠ 1 := by omega
              exact ⟨x, Or.inr hxch, by rw [hψ_apply, if_neg hxne1]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hτne
        have hch_ne : (chOf s).Nonempty := by
          obtain ⟨z, hz⟩ := hsne
          cases z with
          | inl a =>
            have : a ∈ tauOf s := (mem_tauOf s a).mpr hz
            rw [hτne] at this; simp at this
          | inr x => exact ⟨x, (mem_chOf s x).mpr hz⟩
        refine ⟨chOf s, ?_, ?_⟩
        · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hch_ne, hch.2⟩
        · ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hx)).2
            have hxne1 : x.1.card ≠ 1 := by omega
            rw [hψ_apply, if_neg hxne1]
            exact (mem_chOf s x).mp hx
          · intro hz
            cases z with
            | inl a =>
              have : a ∈ tauOf s := (mem_tauOf s a).mpr hz
              rw [hτne] at this; simp at this
            | inr x =>
              have hxch : x ∈ chOf s := (mem_chOf s x).mpr hz
              have hx2 : 2 ≤ x.1.card := (Finset.mem_filter.mp (hch.1 x hxch)).2
              have hxne1 : x.1.card ≠ 1 := by omega
              exact ⟨x, hxch, by rw [hψ_apply, if_neg hxne1]⟩
  have hQ_ψ := QType_of_inj hW_dc hQ ψ (orderComplex (α := {s : Finset α // s ∈ T}))
    (fun σ => F (pick σ)) Fmix hOC_simp hψ_F
  rw [hψ_img] at hQ_ψ
  exact hT_to_M0.trans (hwalk.trans hQ_ψ.symm)

end CombinatorialEngine

section PosetSliceCollapse

variable {V : Type} [DecidableEq V]

/-- Abstract Poset Slice Collapse Theorem:
    Given finite posets C' and C with an order-preserving map π : C' → C,
    if every fiber U_P = {Q | π Q ≤ P} is either uncut (has a maximum) or cut into (Q0, Qm, Qp),
    and the joint map into W is simplicial on the mapping cylinder poset M_π = C' ⊕ C,
    then QType (orderComplex C) FC ↔ QType (orderComplex C') FCp. -/
private lemma poset_slice_Q {W : Finset (Finset V)}
    (hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → V) → Prop}
    (hQ : QClosed W Q)
    {C' C : Type*} [Fintype C'] [Fintype C] [DecidableEq C'] [DecidableEq C]
    [PartialOrder C'] [PartialOrder C]
    (π : C' → C) (hπ_mono : Monotone π)
    (FC' : C' → V) (FC : C → V)
    (hMapW : ∀ s : Finset (C' ⊕ C), s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s,
        (∃ a b, x = inl a ∧ y = inl b ∧ (a ≤ b ∨ b ≤ a)) ∨
        (∃ a b, x = inr a ∧ y = inr b ∧ (a ≤ b ∨ b ≤ a)) ∨
        (∃ a b, x = inl a ∧ y = inr b ∧ π a ≤ b) ∨
        (∃ a b, x = inr b ∧ y = inl a ∧ π a ≤ b)) →
      s.image (Sum.elim FC' FC) ∈ W)
    (hFiber : ∀ P : C,
      (∃ Qmax : C', π Qmax ≤ P ∧ ∀ q : C', π q ≤ P → q ≤ Qmax) ∨
      (∃ Q0 Qm Qp : C', π Q0 ≤ P ∧ π Qm ≤ P ∧ π Qp ≤ P ∧
        Q0 < Qm ∧ Q0 < Qp ∧ ¬ Qp ≤ Qm ∧
        (∀ q : C', π q ≤ P → q ≤ Qm ∨ q ≤ Qp) ∧
        (∀ q : C', π q ≤ P → q ≤ Qm → q ≤ Qp → q ≤ Q0))) :
    QType Q (orderComplex (α := C)) FC ↔ QType Q (orderComplex (α := C')) FC' := by
  classical
  let leM : C' ⊕ C → C' ⊕ C → Prop
    | inl a, inl b => a ≤ b
    | inr a, inr b => a ≤ b
    | inl a, inr b => π a ≤ b
    | inr _, inl _ => False
  let FM : C' ⊕ C → V := Sum.elim FC' FC
  let DeltaM : Finset (Finset (C' ⊕ C)) :=
    univ.filter fun s => s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, leM x y ∨ leM y x
  have hDM_simp : IsSimpMap W DeltaM FM := by
    intro s hs
    simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, hMapW s hs.1 ?_⟩
    · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun x hx y hy => hs.2 x (hts hx) y (hts hy)⟩
    · intro x hx y hy
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact Or.inl ⟨a, b, rfl, rfl, Or.inl h⟩
          · exact Or.inl ⟨a, b, rfl, rfl, Or.inr h⟩
        | inr b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl, h⟩))
          · exact False.elim h
      | inr a =>
        cases y with
        | inl b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact False.elim h
          · exact Or.inr (Or.inr (Or.inr ⟨b, a, rfl, rfl, h⟩))
        | inr b =>
          rcases hs.2 _ hx _ hy with h | h
          · exact Or.inr (Or.inl ⟨a, b, rfl, rfl, Or.inl h⟩)
          · exact Or.inr (Or.inl ⟨a, b, rfl, rfl, Or.inr h⟩)
  -- Collapse 1: DeltaM -> DeltaC (removing all inl q in decreasing order of q)
  have hcol_to_C : ∀ k : ℕ, ∀ rem : Finset C', rem.card = k →
      let cur := DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ rem
      QType Q cur FM ↔ QType Q (DeltaM.filter fun s => ∀ q : C', inl q ∉ s) FM := by
    intro k
    induction k with
    | zero =>
      intro rem hk
      have hrem : rem = ∅ := Finset.card_eq_zero.mp hk
      subst hrem
      have heq : (DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ (∅ : Finset C')) =
          (DeltaM.filter fun s => ∀ q : C', inl q ∉ s) := by
        ext s; simp
      rw [heq]
    | succ k ih =>
      intro rem hk
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a maximal element q0 of rem (maximizing card of {q' ∈ rem | q' ≤ q})
      obtain ⟨q0, hq0rem, hq0max⟩ := Finset.exists_max_image rem
        (fun q => (rem.filter (· ≤ q)).card) hne
      have hq0_maximal : ∀ q ∈ rem, ¬ q0 < q := by
        intro q hq hlt
        have hsub : rem.filter (· ≤ q0) ⊂ rem.filter (· ≤ q) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 hlt.le⟩
          · have hmem : q ∈ rem.filter (· ≤ q0) := heq ▸ Finset.mem_filter.mpr ⟨hq, le_rfl⟩
            exact not_le_of_gt hlt (Finset.mem_filter.mp hmem).2
        have hcardlt := Finset.card_lt_card hsub
        have hle := hq0max q hq
        omega
      let cur := DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ rem
      have hcur_simp : IsSimpMap W cur FM := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsm := hDM_simp s hs'.1
        refine ⟨hsm.1, fun t hts ht => Finset.mem_filter.mpr ⟨hsm.2.1 t hts ht, fun q hq => hs'.2 q (hts hq)⟩, hsm.2.2⟩
      let x : C' ⊕ C := inr (π q0)
      let S := cur.filter fun s => inl q0 ∈ s ∧ x ∉ s
      have hbatch : QType Q cur FM ↔ QType Q (cur \ (S ∪ S.image (insert x))) FM := by
        refine QType_batch_collapse hQ cur S FM x hcur_simp (Finset.filter_subset _ _) ?_ ?_
        · intro s hs
          have hs' := Finset.mem_filter.mp hs
          have hsC := Finset.mem_filter.mp hs'.1
          have hsD := Finset.mem_filter.mp hsC.1
          refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
          refine Finset.mem_filter.mpr ⟨?_, fun q hq => ?_⟩
          · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact Or.inl le_rfl
            · cases b with
              | inl q =>
                have hqrem : q ∈ rem := hsC.2 q hb'
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inl q) hb'
                have hqle : q ≤ q0 := by
                  rcases hcmp with h1 | h2
                  · rcases eq_or_lt_of_le h1 with rfl | hlt
                    · exact le_rfl
                    · exact absurd hlt (hq0_maximal q hqrem)
                  · exact h2
                exact Or.inr (hπ_mono hqle)
              | inr P =>
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inr P) hb'
                rcases hcmp with h1 | h2
                · exact Or.inl h1
                · exact False.elim h2
            · cases a with
              | inl q =>
                have hqrem : q ∈ rem := hsC.2 q ha'
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inl q) ha'
                have hqle : q ≤ q0 := by
                  rcases hcmp with h1 | h2
                  · rcases eq_or_lt_of_le h1 with rfl | hlt
                    · exact le_rfl
                    · exact absurd hlt (hq0_maximal q hqrem)
                  · exact h2
                exact Or.inl (hπ_mono hqle)
              | inr P =>
                have hcmp := hsD.2.2 (inl q0) hs'.2.1 (inr P) ha'
                rcases hcmp with h1 | h2
                · exact Or.inr h1
                · exact False.elim h2
            · exact hsD.2.2 a ha' b hb'
          · rcases Finset.mem_insert.mp hq with h | h
            · simp [x] at h
            · exact hsC.2 q h
        · intro s hs ρ hρ hlt
          have hs' := Finset.mem_filter.mp hs
          have hqρ : inl q0 ∈ ρ := hlt.1 hs'.2.1
          by_cases hxρ : x ∈ ρ
          · right
            refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
            have hq_er : inl q0 ∈ ρ.erase x := Finset.mem_erase.mpr ⟨by simp [x], hqρ⟩
            exact Finset.mem_filter.mpr ⟨(hcur_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inl q0, hq_er⟩,
              hq_er, Finset.notMem_erase _ _⟩
          · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hqρ, hxρ⟩)
      let rem' := rem.erase q0
      have hset : cur \ (S ∪ S.image (insert x)) =
          DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ rem' := by
        ext s
        simp only [cur, S, rem', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_erase, not_or]
        constructor
        · rintro ⟨⟨hsD, hrem⟩, hnot1, hnot2⟩
          refine ⟨hsD, fun q hq => ⟨?_, hrem q hq⟩⟩
          intro hqq0
          subst hqq0
          by_cases hxs : x ∈ s
          · apply hnot2
            have hq_er : inl q ∈ s.erase x := Finset.mem_erase.mpr ⟨by simp [x], hq⟩
            exact ⟨s.erase x, ⟨⟨(hDM_simp s hsD).2.1 _ (Finset.erase_subset _ _) ⟨inl q, hq_er⟩,
              fun q' hq' => hrem q' (Finset.mem_of_mem_erase hq')⟩, hq_er, Finset.notMem_erase _ _⟩,
              Finset.insert_erase hxs⟩
          · exact hnot1 ⟨⟨hsD, hrem⟩, hq, hxs⟩
        · rintro ⟨hsD, hrem'⟩
          refine ⟨⟨hsD, fun q hq => (hrem' q hq).2⟩, fun h => (hrem' q0 h.2.1).1 rfl, ?_⟩
          rintro ⟨t, ⟨_, hqt, _⟩, rfl⟩
          exact (hrem' q0 (Finset.mem_insert_of_mem hqt)).1 rfl
      rw [hset] at hbatch
      have hrem'_card : rem'.card = k := by rw [Finset.card_erase_of_mem hq0rem, hk]; simp
      exact hbatch.trans (ih rem' hrem'_card)
  -- Collapse 2: DeltaM -> DeltaC' (removing all inr P in increasing order of P)
  have hcol_to_C' : ∀ k : ℕ, ∀ rem : Finset C, rem.card = k →
      let cur := DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ rem
      QType Q cur FM ↔ QType Q (DeltaM.filter fun s => ∀ P : C, inr P ∉ s) FM := by
    intro k
    induction k with
    | zero =>
      intro rem hk
      have hrem : rem = ∅ := Finset.card_eq_zero.mp hk
      subst hrem
      have heq : (DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ (∅ : Finset C)) =
          (DeltaM.filter fun s => ∀ P : C, inr P ∉ s) := by
        ext s; simp
      rw [heq]
    | succ k ih =>
      intro rem hk
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick a minimal element P0 of rem (minimizing card of {P' ∈ rem | P' ≤ P})
      obtain ⟨P0, hP0rem, hP0min⟩ := Finset.exists_min_image rem
        (fun P => (rem.filter (· ≤ P)).card) hne
      have hP0_minimal : ∀ P ∈ rem, ¬ P < P0 := by
        intro P hP hlt
        have hsub : rem.filter (· ≤ P) ⊂ rem.filter (· ≤ P0) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, le_trans hz'.2 hlt.le⟩
          · have hmem : P0 ∈ rem.filter (· ≤ P) := heq.symm ▸ Finset.mem_filter.mpr ⟨hP0rem, le_rfl⟩
            exact not_le_of_gt hlt (Finset.mem_filter.mp hmem).2
        have hcardlt := Finset.card_lt_card hsub
        have hle := hP0min P hP
        omega
      let cur := DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ rem
      let rem' := rem.erase P0
      let cur' := DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ rem'
      have hcur_simp : IsSimpMap W cur FM := by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsm := hDM_simp s hs'.1
        refine ⟨hsm.1, fun t hts ht => Finset.mem_filter.mpr ⟨hsm.2.1 t hts ht, fun P hP => hs'.2 P (hts hP)⟩, hsm.2.2⟩
      -- Helper: for any s ∈ cur with inr P0 ∈ s and any inr P ∈ s, we have P0 ≤ P
      have hP0_le_inr : ∀ s ∈ cur, inr P0 ∈ s → ∀ P : C, inr P ∈ s → P0 ≤ P := by
        intro s hs hP0s P hPs
        have hs' := Finset.mem_filter.mp hs
        have hsD := Finset.mem_filter.mp hs'.1
        rcases hsD.2.2 (inr P0) hP0s (inr P) hPs with h1 | h2
        · exact h1
        · rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact le_rfl
          · exact absurd hlt (hP0_minimal P (hs'.2 P hPs))
      -- Helper: for any s ∈ cur with inr P0 ∈ s and any inl q ∈ s, we have π q ≤ P0
      have hq_le_P0 : ∀ s ∈ cur, inr P0 ∈ s → ∀ q : C', inl q ∈ s → π q ≤ P0 := by
        intro s hs hP0s q hqs
        have hs' := Finset.mem_filter.mp hs
        have hsD := Finset.mem_filter.mp hs'.1
        rcases hsD.2.2 (inl q) hqs (inr P0) hP0s with h1 | h2
        · exact h1
        · exact False.elim h2
      have hstepP0 : QType Q cur FM ↔ QType Q cur' FM := by
        rcases hFiber P0 with ⟨Qmax, hQmax_le, hQmax_top⟩ | ⟨Q0, Qm, Qp, hQ0le, hQmle, hQple, h0m, h0p, hpm, hcov, hinter⟩
        · -- Case 1: Uncut (single batch_collapse with x = inl Qmax)
          let x : C' ⊕ C := inl Qmax
          let S := cur.filter fun s => inr P0 ∈ s ∧ x ∉ s
          have hbatch : QType Q cur FM ↔ QType Q (cur \ (S ∪ S.image (insert x))) FM := by
            refine QType_batch_collapse hQ cur S FM x hcur_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsC := Finset.mem_filter.mp hs'.1
              have hsD := Finset.mem_filter.mp hsC.1
              refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
              refine Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q => exact Or.inr (hQmax_top q (hq_le_P0 s hs'.1 hs'.2.1 q hb'))
                  | inr P => exact Or.inl (le_trans hQmax_le (hP0_le_inr s hs'.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q => exact Or.inl (hQmax_top q (hq_le_P0 s hs'.1 hs'.2.1 q ha'))
                  | inr P => exact Or.inr (le_trans hQmax_le (hP0_le_inr s hs'.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp [x] at h
                · exact hsC.2 P h
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              by_cases hxρ : x ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase x := Finset.mem_erase.mpr ⟨by simp [x], hPρ⟩
                exact Finset.mem_filter.mpr ⟨(hcur_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hxρ⟩)
          have hset : cur \ (S ∪ S.image (insert x)) = cur' := by
            ext s
            simp only [cur, cur', S, rem', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
              Finset.mem_image, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨⟨hsD, hrem⟩, hnot1, hnot2⟩
              refine ⟨hsD, fun P hP => ⟨?_, hrem P hP⟩⟩
              intro hPP0; subst hPP0
              by_cases hxs : x ∈ s
              · apply hnot2
                have hP_er : inr P ∈ s.erase x := Finset.mem_erase.mpr ⟨by simp [x], hP⟩
                exact ⟨s.erase x, ⟨⟨(hDM_simp s hsD).2.1 _ (Finset.erase_subset _ _) ⟨inr P, hP_er⟩,
                  fun P' hP' => hrem P' (Finset.mem_of_mem_erase hP')⟩, hP_er, Finset.notMem_erase _ _⟩,
                  Finset.insert_erase hxs⟩
              · exact hnot1 ⟨⟨hsD, hrem⟩, hP, hxs⟩
            · rintro ⟨hsD, hrem'⟩
              refine ⟨⟨hsD, fun P hP => (hrem' P hP).2⟩, fun h => (hrem' P0 h.2.1).1 rfl, ?_⟩
              rintro ⟨t, ⟨_, hPt, _⟩, rfl⟩
              exact (hrem' P0 (Finset.mem_insert_of_mem hPt)).1 rfl
          rw [hset] at hbatch
          exact hbatch
        · -- Case 2: Cut into (Q0, Qm, Qp) -> 3 batch collapses!
          -- Sub-step 2a: collapse chains with inr P0 and some inl q with ¬ q ≤ Qm using x = inl Qp
          let S1 := cur.filter fun s => inr P0 ∈ s ∧ inl Qp ∉ s ∧ ∃ q : C', inl q ∈ s ∧ ¬ q ≤ Qm
          let K1 := cur \ (S1 ∪ S1.image (insert (inl Qp)))
          have hbatch1 : QType Q cur FM ↔ QType Q K1 FM := by
            refine QType_batch_collapse hQ cur S1 FM (inl Qp) hcur_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsC := Finset.mem_filter.mp hs'.1
              have hsD := Finset.mem_filter.mp hsC.1
              obtain ⟨qbad, hqbad_in, hqbad_nle⟩ := hs'.2.2.2
              refine ⟨hs'.2.2.1, ?_, fun h => (Finset.mem_filter.mp h).2.2.1 (Finset.mem_insert_self _ _)⟩
              refine Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                -- Every inl q ∈ s must satisfy q ≤ Qp (since it's comparable to qbad, and qbad ≰ Qm)
                have hall_le_Qp : ∀ q : C', inl q ∈ s → q ≤ Qp := by
                  intro q hq
                  rcases hcov q (hq_le_P0 s hs'.1 hs'.2.1 q hq) with hqm | hqp
                  · rcases hsD.2.2 (inl q) hq (inl qbad) hqbad_in with hle | hge
                    · have hqb_le_Qp : qbad ≤ Qp :=
                        (hcov qbad (hq_le_P0 s hs'.1 hs'.2.1 qbad hqbad_in)).resolve_left hqbad_nle
                      exact le_trans hle hqb_le_Qp
                    · exact absurd (le_trans hge hqm) hqbad_nle
                  · exact hqp
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q => exact Or.inr (hall_le_Qp q hb')
                  | inr P => exact Or.inl (le_trans hQple (hP0_le_inr s hs'.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q => exact Or.inl (hall_le_Qp q ha')
                  | inr P => exact Or.inr (le_trans hQple (hP0_le_inr s hs'.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp at h
                · exact hsC.2 P h
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              obtain ⟨qbad, hqbad_in, hqbad_nle⟩ := hs'.2.2.2
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              have hqρ : inl qbad ∈ ρ := hlt.1 hqbad_in
              have hqne : qbad ≠ Qp := fun h => hs'.2.2.1 (h ▸ hqbad_in)
              by_cases hxρ : inl Qp ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase (inl Qp), ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp, hPρ⟩
                have hq_er : inl qbad ∈ ρ.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp [hqne], hqρ⟩
                exact Finset.mem_filter.mpr ⟨(hcur_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _, ⟨qbad, hq_er, hqbad_nle⟩⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hxρ, ⟨qbad, hqρ, hqbad_nle⟩⟩)
          have hK1_char : ∀ s, s ∈ K1 ↔ s ∈ cur ∧
              (inr P0 ∈ s → ∀ q : C', inl q ∈ s → q ≠ Qp → q ≤ Qm) := by
            intro s
            simp only [K1, S1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
            constructor
            · rintro ⟨hs, hnot1, hnot2⟩
              refine ⟨hs, fun hP0 q hq hqne => ?_⟩
              by_contra hqnle
              by_cases hQps : inl Qp ∈ s
              · apply hnot2
                have hP_er : inr P0 ∈ s.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp, hP0⟩
                have hq_er : inl q ∈ s.erase (inl Qp) := Finset.mem_erase.mpr ⟨by simp [hqne], hq⟩
                exact ⟨s.erase (inl Qp), ⟨(hcur_simp s hs).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _, ⟨q, hq_er, hqnle⟩⟩, Finset.insert_erase hQps⟩
              · exact hnot1 ⟨hs, hP0, hQps, ⟨q, hq, hqnle⟩⟩
            · rintro ⟨hs, hall⟩
              refine ⟨hs, ?_, ?_⟩
              · rintro ⟨_, hP0, hQpns, ⟨q, hq, hqnle⟩⟩
                have hqne : q ≠ Qp := fun h => hQpns (h ▸ hq)
                exact hqnle (hall hP0 q hq hqne)
              · rintro ⟨t, ⟨_, hP0, hQpnt, ⟨q, hq, hqnle⟩⟩, rfl⟩
                have hqne : q ≠ Qp := fun h => hQpnt (h ▸ hq)
                exact hqnle (hall (Finset.mem_insert_of_mem hP0) q (Finset.mem_insert_of_mem hq) hqne)
          have hK1_simp : IsSimpMap W K1 FM := by
            intro s hs
            have hs' := (hK1_char s).mp hs
            have hsm := hcur_simp s hs'.1
            refine ⟨hsm.1, fun t hts ht => (hK1_char t).mpr ⟨hsm.2.1 t hts ht,
              fun hP0 q hq hne => hs'.2 (hts hP0) q (hts hq) hne⟩, hsm.2.2⟩
          -- Sub-step 2b: collapse chains in K1 containing inr P0 and inl Qp using x = inl Q0
          let S2 := K1.filter fun s => inr P0 ∈ s ∧ inl Qp ∈ s ∧ inl Q0 ∉ s
          let K2 := K1 \ (S2 ∪ S2.image (insert (inl Q0)))
          have hbatch2 : QType Q K1 FM ↔ QType Q K2 FM := by
            refine QType_batch_collapse hQ K1 S2 FM (inl Q0) hK1_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsK1 := (hK1_char s).mp hs'.1
              have hsC := Finset.mem_filter.mp hsK1.1
              have hsD := Finset.mem_filter.mp hsC.1
              refine ⟨hs'.2.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2.2 (Finset.mem_insert_self _ _)⟩
              refine (hK1_char _).mpr ⟨Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩, fun _ q hq hqne => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                have hall_cmp : ∀ q : C', inl q ∈ s → q ≠ Qp → q ≤ Q0 := by
                  intro q hq hqne
                  have hqm : q ≤ Qm := hsK1.2 hs'.2.1 q hq hqne
                  have hqp : q ≤ Qp := by
                    rcases hsD.2.2 (inl q) hq (inl Qp) hs'.2.2.1 with h1 | h2
                    · exact h1
                    · exact absurd (le_trans h2 hqm) hpm
                  exact hinter q (hq_le_P0 s hsK1.1 hs'.2.1 q hq) hqm hqp
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q =>
                    by_cases hqp : q = Qp
                    · subst hqp; exact Or.inl h0p.le
                    · exact Or.inr (hall_cmp q hb' hqp)
                  | inr P => exact Or.inl (le_trans hQ0le (hP0_le_inr s hsK1.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q =>
                    by_cases hqp : q = Qp
                    · subst hqp; exact Or.inr h0p.le
                    · exact Or.inl (hall_cmp q ha' hqp)
                  | inr P => exact Or.inr (le_trans hQ0le (hP0_le_inr s hsK1.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp at h
                · exact hsC.2 P h
              · rcases Finset.mem_insert.mp hq with heq | hq'
                · have : q = Q0 := Sum.inl.inj heq
                  subst this; exact h0m.le
                · exact hsK1.2 hs'.2.1 q hq' hqne
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              have hQpρ : inl Qp ∈ ρ := hlt.1 hs'.2.2.1
              by_cases hxρ : inl Q0 ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase (inl Q0), ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp, hPρ⟩
                have hQp_er : inl Qp ∈ ρ.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp [h0p.ne'], hQpρ⟩
                exact Finset.mem_filter.mpr ⟨(hK1_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, hQp_er, Finset.notMem_erase _ _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hQpρ, hxρ⟩)
          have hK2_char : ∀ s, s ∈ K2 ↔ s ∈ cur ∧
              (inr P0 ∈ s → ∀ q : C', inl q ∈ s → q ≤ Qm) := by
            intro s
            simp only [K2, S2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
            constructor
            · rintro ⟨hsK1, hnot1, hnot2⟩
              have hs' := (hK1_char s).mp hsK1
              refine ⟨hs'.1, fun hP0 q hq => ?_⟩
              by_cases hqp : q = Qp
              · exfalso; subst hqp
                by_cases hQ0s : inl Q0 ∈ s
                · apply hnot2
                  have hP_er : inr P0 ∈ s.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp, hP0⟩
                  have hQp_er : inl q ∈ s.erase (inl Q0) := Finset.mem_erase.mpr ⟨by simp [ne_of_gt h0p], hq⟩
                  exact ⟨s.erase (inl Q0), ⟨(hK1_simp s hsK1).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                    hP_er, hQp_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hQ0s⟩
                · exact hnot1 ⟨hsK1, hP0, hq, hQ0s⟩
              · exact hs'.2 hP0 q hq hqp
            · rintro ⟨hs, hall⟩
              have hsK1 : s ∈ K1 := (hK1_char s).mpr ⟨hs, fun hP0 q hq _ => hall hP0 q hq⟩
              refine ⟨hsK1, fun h => hpm (hall h.2.1 Qp h.2.2.1), ?_⟩
              rintro ⟨t, ⟨_, hP0, hQp, _⟩, rfl⟩
              exact hpm (hall (Finset.mem_insert_of_mem hP0) Qp (Finset.mem_insert_of_mem hQp))
          have hK2_simp : IsSimpMap W K2 FM := by
            intro s hs
            have hs' := (hK2_char s).mp hs
            have hsm := hcur_simp s hs'.1
            refine ⟨hsm.1, fun t hts ht => (hK2_char t).mpr ⟨hsm.2.1 t hts ht,
              fun hP0 q hq => hs'.2 (hts hP0) q (hts hq)⟩, hsm.2.2⟩
          -- Sub-step 2c: collapse all remaining chains in K2 containing inr P0 using x = inl Qm
          let S3 := K2.filter fun s => inr P0 ∈ s ∧ inl Qm ∉ s
          have hbatch3 : QType Q K2 FM ↔ QType Q (K2 \ (S3 ∪ S3.image (insert (inl Qm)))) FM := by
            refine QType_batch_collapse hQ K2 S3 FM (inl Qm) hK2_simp (Finset.filter_subset _ _) ?_ ?_
            · intro s hs
              have hs' := Finset.mem_filter.mp hs
              have hsK2 := (hK2_char s).mp hs'.1
              have hsC := Finset.mem_filter.mp hsK2.1
              have hsD := Finset.mem_filter.mp hsC.1
              refine ⟨hs'.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_self _ _)⟩
              refine (hK2_char _).mpr ⟨Finset.mem_filter.mpr ⟨?_, fun P hP => ?_⟩, fun _ q hq => ?_⟩
              · simp only [DeltaM, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Or.inl le_rfl
                · cases b with
                  | inl q => exact Or.inr (hsK2.2 hs'.2.1 q hb')
                  | inr P => exact Or.inl (le_trans hQmle (hP0_le_inr s hsK2.1 hs'.2.1 P hb'))
                · cases a with
                  | inl q => exact Or.inl (hsK2.2 hs'.2.1 q ha')
                  | inr P => exact Or.inr (le_trans hQmle (hP0_le_inr s hsK2.1 hs'.2.1 P ha'))
                · exact hsD.2.2 a ha' b hb'
              · rcases Finset.mem_insert.mp hP with h | h
                · simp at h
                · exact hsC.2 P h
              · rcases Finset.mem_insert.mp hq with heq | hq'
                · have : q = Qm := Sum.inl.inj heq
                  subst this; exact le_rfl
                · exact hsK2.2 hs'.2.1 q hq'
            · intro s hs ρ hρ hlt
              have hs' := Finset.mem_filter.mp hs
              have hPρ : inr P0 ∈ ρ := hlt.1 hs'.2.1
              by_cases hxρ : inl Qm ∈ ρ
              · right
                refine Finset.mem_image.mpr ⟨ρ.erase (inl Qm), ?_, Finset.insert_erase hxρ⟩
                have hP_er : inr P0 ∈ ρ.erase (inl Qm) := Finset.mem_erase.mpr ⟨by simp, hPρ⟩
                exact Finset.mem_filter.mpr ⟨(hK2_simp ρ hρ).2.1 _ (Finset.erase_subset _ _) ⟨inr P0, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _⟩
              · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, hPρ, hxρ⟩)
          have hset3 : K2 \ (S3 ∪ S3.image (insert (inl Qm))) = cur' := by
            ext s
            simp only [S3, cur', rem', Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
              Finset.mem_image, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨hsK2, hnot1, hnot2⟩
              have hs' := (hK2_char s).mp hsK2
              have hsC := Finset.mem_filter.mp hs'.1
              refine ⟨hsC.1, fun P hP => ⟨?_, hsC.2 P hP⟩⟩
              intro hPP0; subst hPP0
              by_cases hQms : inl Qm ∈ s
              · apply hnot2
                have hP_er : inr P ∈ s.erase (inl Qm) := Finset.mem_erase.mpr ⟨by simp, hP⟩
                exact ⟨s.erase (inl Qm), ⟨(hK2_simp s hsK2).2.1 _ (Finset.erase_subset _ _) ⟨inr P, hP_er⟩,
                  hP_er, Finset.notMem_erase _ _⟩, Finset.insert_erase hQms⟩
              · exact hnot1 ⟨hsK2, hP, hQms⟩
            · rintro ⟨hsD, hrem'⟩
              have hP0ns : inr P0 ∉ s := fun h => (hrem' P0 h).1 rfl
              have hsK2 : s ∈ K2 := (hK2_char s).mpr ⟨Finset.mem_filter.mpr ⟨hsD, fun P hP => (hrem' P hP).2⟩,
                fun h => absurd h hP0ns⟩
              refine ⟨hsK2, fun h => hP0ns h.2.1, ?_⟩
              rintro ⟨t, ⟨_, hP0t, _⟩, rfl⟩
              exact hP0ns (Finset.mem_insert_of_mem hP0t)
          rw [hset3] at hbatch3
          exact hbatch1.trans (hbatch2.trans hbatch3)
      have hrem'_card : rem'.card = k := by rw [Finset.card_erase_of_mem hP0rem, hk]; simp
      exact hstepP0.trans (ih rem' hrem'_card)
  -- Connect orderComplex C and orderComplex C' to the two endpoints of DeltaM
  have hM_eq_C : (DeltaM.filter fun s => ∀ q : C', inl q ∉ s) =
      (orderComplex (α := C)).image (image inr) := by
    ext s
    simp only [DeltaM, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, hcmp⟩, hnoL⟩
      let t := univ.filter fun P : C => inr P ∈ s
      have ht_eq : t.image inr = s := by
        ext z; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        cases z with
        | inl q => exact ⟨by rintro ⟨_, _, h⟩; simp at h, fun h => absurd h (hnoL q)⟩
        | inr P => simp
      have htne : t.Nonempty := by
        obtain ⟨z, hz⟩ := hsne; rw [← ht_eq] at hz
        obtain ⟨P, hP, _⟩ := Finset.mem_image.mp hz; exact ⟨P, hP⟩
      refine ⟨t, ⟨htne, fun a ha b hb => hcmp (inr a) (Finset.mem_filter.mp ha).2 (inr b) (Finset.mem_filter.mp hb).2⟩, ht_eq⟩
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨⟨htne.image _, fun x hx y hy => ?_⟩, fun q hq => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact htcmp a ha b hb
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hq; simp at h
  have hM_eq_C' : (DeltaM.filter fun s => ∀ P : C, inr P ∉ s) =
      (orderComplex (α := C')).image (image inl) := by
    ext s
    simp only [DeltaM, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsne, hcmp⟩, hnoR⟩
      let t := univ.filter fun q : C' => inl q ∈ s
      have ht_eq : t.image inl = s := by
        ext z; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        cases z with
        | inl q => simp
        | inr P => exact ⟨by rintro ⟨_, _, h⟩; simp at h, fun h => absurd h (hnoR P)⟩
      have htne : t.Nonempty := by
        obtain ⟨z, hz⟩ := hsne; rw [← ht_eq] at hz
        obtain ⟨q, hq, _⟩ := Finset.mem_image.mp hz; exact ⟨q, hq⟩
      refine ⟨t, ⟨htne, fun a ha b hb => hcmp (inl a) (Finset.mem_filter.mp ha).2 (inl b) (Finset.mem_filter.mp hb).2⟩, ht_eq⟩
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨⟨htne.image _, fun x hx y hy => ?_⟩, fun P hP => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact htcmp a ha b hb
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hP; simp at h
  have hOC_C_simp : IsSimpMap W (orderComplex (α := C)) FC := by
    intro s hs
    have hsM : s.image inr ∈ DeltaM := by
      have : s.image (inr : C → C' ⊕ C) ∈ (orderComplex (α := C)).image (image (inr : C → C' ⊕ C)) :=
        Finset.mem_image_of_mem _ hs
      rw [← hM_eq_C] at this
      exact (Finset.mem_filter.mp this).1
    have hsm := hDM_simp _ hsM
    simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, ?_⟩
    · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩
    · have := hsm.2.2; rw [Finset.image_image] at this; exact this
  have hOC_C'_simp : IsSimpMap W (orderComplex (α := C')) FC' := by
    intro s hs
    have hsM : s.image inl ∈ DeltaM := by
      have : s.image (inl : C' → C' ⊕ C) ∈ (orderComplex (α := C')).image (image (inl : C' → C' ⊕ C)) :=
        Finset.mem_image_of_mem _ hs
      rw [← hM_eq_C'] at this
      exact (Finset.mem_filter.mp this).1
    have hsm := hDM_simp _ hsM
    simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨hs.1, fun t hts ht => ?_, ?_⟩
    · simp only [orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩
    · have := hsm.2.2; rw [Finset.image_image] at this; exact this
  have h1 := hcol_to_C (Finset.univ : Finset C').card Finset.univ rfl
  have h2 := hcol_to_C' (Finset.univ : Finset C).card Finset.univ rfl
  have hfull1 : (DeltaM.filter fun s => ∀ q : C', inl q ∈ s → q ∈ (Finset.univ : Finset C')) = DeltaM := by
    ext s; simp
  have hfull2 : (DeltaM.filter fun s => ∀ P : C, inr P ∈ s → P ∈ (Finset.univ : Finset C)) = DeltaM := by
    ext s; simp
  rw [hfull1, hM_eq_C] at h1
  rw [hfull2, hM_eq_C'] at h2
  have hQC := QType_of_inj hW_dc hQ ⟨inr, Sum.inr_injective⟩ (orderComplex (α := C)) FC FM hOC_C_simp (fun _ => rfl)
  have hQC' := QType_of_inj hW_dc hQ ⟨inl, Sum.inl_injective⟩ (orderComplex (α := C')) FC' FM hOC_C'_simp (fun _ => rfl)
  exact hQC.trans (h1.symm.trans (h2.trans hQC'.symm))

end PosetSliceCollapse

section GeometricCellSlicing

private structure CellComplex (O : Type) [Fintype O] where
  cells : Finset (Set (O → ℝ))
  nonempty : ∀ P ∈ cells, P.Nonempty
  convex : ∀ P ∈ cells, Convex ℝ P
  sub_facet : ∀ P ∈ cells, ∃ a : O, P ⊆ {y : O → ℝ | y ∈ stdSimplex ℝ O ∧ y a = 0}
  cover : ∀ y : O → ℝ, y ∈ stdSimplex ℝ O → (∃ a, y a = 0) → ∃ P ∈ cells, y ∈ P
  inter_closed : ∀ P1 ∈ cells, ∀ P2 ∈ cells, (P1 ∩ P2).Nonempty → P1 ∩ P2 ∈ cells
  face_closed : ∀ P ∈ cells, ∀ ℓ : (O → ℝ) →ₗ[ℝ] ℝ,
    (∀ x ∈ P, 0 ≤ ℓ x) → (P ∩ {x | ℓ x = 0}).Nonempty → P ∩ {x | ℓ x = 0} ∈ cells

private def DefinableBy {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) (P : Set (O → ℝ)) : Prop :=
  ∃ (L0 Lp Lm : Finset ((O → ℝ) →ₗ[ℝ] ℝ)), L0 ⊆ L ∧ Lp ⊆ L ∧ Lm ⊆ L ∧
    P = {y : O → ℝ | (y ∈ stdSimplex ℝ O ∧ ∃ a, y a = 0) ∧
      (∀ h ∈ L0, h y = 0) ∧ (∀ h ∈ Lp, 0 ≤ h y) ∧ (∀ h ∈ Lm, h y ≤ 0)}

private def IsCut {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) (P : Set (O → ℝ)) : Prop :=
  (∃ x ∈ P, h x < 0) ∧ (∃ x ∈ P, 0 < h x)

private lemma not_isCut_iff {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) (P : Set (O → ℝ)) :
    ¬ IsCut h P ↔ (∀ x ∈ P, 0 ≤ h x) ∨ (∀ x ∈ P, h x ≤ 0) := by
  constructor
  · intro hc
    simp only [IsCut, not_and_or, not_exists, not_lt] at hc
    rcases hc with h1 | h2
    · exact Or.inl fun x hx => (h1 x).resolve_left (not_not.mpr hx)
    · exact Or.inr fun x hx => (h2 x).resolve_left (not_not.mpr hx)
  · rintro (h1 | h2) ⟨⟨xm, hxm, hhm⟩, ⟨xp, hxp, hhp⟩⟩
    · linarith [h1 xm hxm]
    · linarith [h2 xp hxp]

private lemma inter_zero_nonempty_of_isCut {O : Type} {h : (O → ℝ) →ₗ[ℝ] ℝ} {P : Set (O → ℝ)}
    (hconv : Convex ℝ P) (hcut : IsCut h P) :
    (P ∩ {x | h x = 0}).Nonempty := by
  obtain ⟨⟨xm, hxm, hhm⟩, ⟨xp, hxp, hhp⟩⟩ := hcut
  let d : ℝ := h xp - h xm
  have hd : 0 < d := by dsimp only [d]; linarith
  let t : ℝ := (-h xm) / d
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (by dsimp only [d]; linarith)
  have h1mt : 0 ≤ 1 - t := by linarith
  refine ⟨(1 - t) • xm + t • xp, hconv hxm hxp h1mt ht0 (by ring), ?_⟩
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul]
  have htd : t * d = -h xm := div_mul_cancel₀ (-h xm) (ne_of_gt hd)
  dsimp only [d] at htd
  linarith

private lemma slice_zero_face_exists {O : Type} {h ℓ : (O → ℝ) →ₗ[ℝ] ℝ} {P : Set (O → ℝ)}
    (hconv : Convex ℝ P) (hcut : IsCut h P)
    (hℓ_nonneg : ∀ x ∈ P, h x = 0 → 0 ≤ ℓ x) :
    ∃ lam : ℝ, ∀ x ∈ P, 0 ≤ (ℓ + lam • h) x := by
  let Sp : Set ℝ := {r : ℝ | ∃ xp ∈ P, 0 < h xp ∧ r = -(ℓ xp) / h xp}
  have hSp_ne : Sp.Nonempty := by
    obtain ⟨xp, hxp, hhp⟩ := hcut.2
    exact ⟨-(ℓ xp) / h xp, xp, hxp, hhp, rfl⟩
  have hSp_ub : ∀ xm ∈ P, h xm < 0 → ∀ r ∈ Sp, r ≤ -(ℓ xm) / h xm := by
    intro xm hxm hhm r hr
    obtain ⟨xp, hxp, hhp, rfl⟩ := hr
    let d : ℝ := h xp - h xm
    have hd : 0 < d := by dsimp only [d]; linarith
    let t : ℝ := (-h xm) / d
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by dsimp only [d]; linarith)
    let z := (1 - t) • xm + t • xp
    have hzP : z ∈ P := hconv hxm hxp (by linarith) ht0 (by ring)
    have hhz : h z = 0 := by
      simp only [z, map_add, map_smul, smul_eq_mul]
      have htd : t * d = -h xm := div_mul_cancel₀ (-h xm) (ne_of_gt hd)
      dsimp only [d] at htd; linarith
    have hℓz : 0 ≤ ℓ z := hℓ_nonneg z hzP hhz
    simp only [z, map_add, map_smul, smul_eq_mul] at hℓz
    have h1mt : 1 - t = h xp / d := by
      dsimp only [t, d]; rw [sub_div' (ne_of_gt hd)]; ring
    rw [h1mt] at hℓz
    have hmul : 0 ≤ (h xp / d * ℓ xm + (-h xm) / d * ℓ xp) * d := mul_nonneg hℓz hd.le
    have hsim : (h xp / d * ℓ xm + (-h xm) / d * ℓ xp) * d = h xp * ℓ xm - h xm * ℓ xp := by
      field_simp [ne_of_gt hd]; ring
    rw [hsim] at hmul
    have heq_neg : -(ℓ xm) / h xm = ℓ xm / (-h xm) := by
      rw [neg_div, div_neg]
    rw [heq_neg, div_le_div_iff₀ hhp (by linarith)]
    linarith
  have hSp_bdd : BddAbove Sp := by
    obtain ⟨xm, hxm, hhm⟩ := hcut.1
    exact ⟨-(ℓ xm) / h xm, hSp_ub xm hxm hhm⟩
  refine ⟨sSup Sp, fun x hx => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · have hle : sSup Sp ≤ -(ℓ x) / h x := csSup_le hSp_ne (hSp_ub x hx hlt)
    have hmul := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ -h x by linarith)
    have hsim : -(ℓ x) / h x * -h x = ℓ x := by field_simp [ne_of_lt hlt]
    rw [hsim] at hmul
    linarith
  · rw [heq, mul_zero, add_zero]
    exact hℓ_nonneg x hx heq
  · have hmem : -(ℓ x) / h x ∈ Sp := ⟨x, hx, hgt, rfl⟩
    have hle : -(ℓ x) / h x ≤ sSup Sp := le_csSup hSp_bdd hmem
    have hmul := mul_le_mul_of_nonneg_right hle hgt.le
    rw [div_mul_cancel₀ _ (ne_of_gt hgt)] at hmul
    linarith

private lemma nonneg_on_whole_of_pos_zero {O : Type} {h ℓ : (O → ℝ) →ₗ[ℝ] ℝ} {P : Set (O → ℝ)}
    (hconv : Convex ℝ P) (hℓ_pos : ∀ x ∈ P, 0 ≤ h x → 0 ≤ ℓ x)
    {x0 : O → ℝ} (hx0 : x0 ∈ P) (hh0 : 0 < h x0) (hℓ0 : ℓ x0 = 0) :
    ∀ x ∈ P, 0 ≤ ℓ x := by
  intro x hx
  by_cases hhx : 0 ≤ h x
  · exact hℓ_pos x hx hhx
  · push Not at hhx
    let d : ℝ := h x0 - h x
    have hd : 0 < d := by dsimp only [d]; linarith
    let t : ℝ := (-h x) / d
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have h1mt : 0 < 1 - t := by
      dsimp only [t, d]; rw [sub_pos, div_lt_one hd]; linarith
    let z := (1 - t) • x + t • x0
    have hzP : z ∈ P := hconv hx hx0 h1mt.le ht0 (by ring)
    have hhz : h z = 0 := by
      simp only [z, map_add, map_smul, smul_eq_mul]
      have htd : t * d = -h x := div_mul_cancel₀ (-h x) (ne_of_gt hd)
      dsimp only [d] at htd; linarith
    have hℓz : 0 ≤ ℓ z := hℓ_pos z hzP hhz.ge
    simp only [z, map_add, map_smul, smul_eq_mul, hℓ0, mul_zero, add_zero] at hℓz
    exact nonneg_of_mul_nonneg_right hℓz h1mt

private noncomputable def sliceCells {O : Type} [Fintype O]
    (cells : Finset (Set (O → ℝ))) (h : (O → ℝ) →ₗ[ℝ] ℝ) : Finset (Set (O → ℝ)) := by
  classical
  exact cells.biUnion fun P =>
    if IsCut h P then
      {P ∩ {x | h x = 0}, P ∩ {x | h x ≤ 0}, P ∩ {x | 0 ≤ h x}}
    else
      {P}

private lemma mem_sliceCells {O : Type} [Fintype O]
    {cells : Finset (Set (O → ℝ))} {h : (O → ℝ) →ₗ[ℝ] ℝ} {Q : Set (O → ℝ)} :
    Q ∈ sliceCells cells h ↔
      ∃ P ∈ cells,
        (IsCut h P ∧ (Q = P ∩ {x | h x = 0} ∨ Q = P ∩ {x | h x ≤ 0} ∨ Q = P ∩ {x | 0 ≤ h x})) ∨
        (¬ IsCut h P ∧ Q = P) := by
  classical
  simp only [sliceCells, Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hP, hQ⟩
    by_cases hc : IsCut h P
    · rw [if_pos hc] at hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      exact ⟨P, hP, Or.inl ⟨hc, hQ⟩⟩
    · rw [if_neg hc] at hQ
      exact ⟨P, hP, Or.inr ⟨hc, Finset.mem_singleton.mp hQ⟩⟩
  · rintro ⟨P, hP, ⟨hc, hQ⟩ | ⟨hc, rfl⟩⟩
    · refine ⟨P, hP, ?_⟩
      rw [if_pos hc]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hQ
    · refine ⟨Q, hP, ?_⟩
      rw [if_neg hc]
      exact Finset.mem_singleton_self Q

private lemma sliceCells_mem_of_inter_eq {O : Type} [Fintype O]
    (C : CellComplex O) (h : (O → ℝ) →ₗ[ℝ] ℝ) {P : Set (O → ℝ)} (hP : P ∈ C.cells) :
    ((P ∩ {x | h x = 0}).Nonempty → P ∩ {x | h x = 0} ∈ sliceCells C.cells h) ∧
    ((P ∩ {x | h x ≤ 0}).Nonempty → P ∩ {x | h x ≤ 0} ∈ sliceCells C.cells h) ∧
    ((P ∩ {x | 0 ≤ h x}).Nonempty → P ∩ {x | 0 ≤ h x} ∈ sliceCells C.cells h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    by_cases hc : IsCut h P
    · exact mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inl rfl⟩⟩
    · have hface : P ∩ {x | h x = 0} ∈ C.cells := by
        rcases (not_isCut_iff h P).mp hc with hge | hle
        · exact C.face_closed P hP h hge hne
        · have heq : P ∩ {x | (-h) x = 0} = P ∩ {x | h x = 0} := by ext x; simp
          rw [← heq]
          exact C.face_closed P hP (-h) (fun x hx => by simp [hle x hx]) (heq ▸ hne)
      refine mem_sliceCells.mpr ⟨P ∩ {x | h x = 0}, hface, Or.inr ⟨?_, rfl⟩⟩
      exact (not_isCut_iff h _).mpr (Or.inl fun x hx => le_of_eq hx.2.symm)
  · intro hne
    by_cases hc : IsCut h P
    · exact mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inl rfl)⟩⟩
    · rcases (not_isCut_iff h P).mp hc with hge | hle
      · have heq : P ∩ {x | h x ≤ 0} = P ∩ {x | h x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun ⟨hx, h1⟩ => ⟨hx, le_antisymm h1 (hge x hx)⟩, fun ⟨hx, h1⟩ => ⟨hx, h1.le⟩⟩
        rw [heq]
        have hface : P ∩ {x | h x = 0} ∈ C.cells := C.face_closed P hP h hge (heq ▸ hne)
        refine mem_sliceCells.mpr ⟨P ∩ {x | h x = 0}, hface, Or.inr ⟨?_, rfl⟩⟩
        exact (not_isCut_iff h _).mpr (Or.inl fun x hx => le_of_eq hx.2.symm)
      · have heq : P ∩ {x | h x ≤ 0} = P := Set.inter_eq_left.mpr hle
        rw [heq]
        exact mem_sliceCells.mpr ⟨P, hP, Or.inr ⟨hc, rfl⟩⟩
  · intro hne
    by_cases hc : IsCut h P
    · exact mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inr rfl)⟩⟩
    · rcases (not_isCut_iff h P).mp hc with hge | hle
      · have heq : P ∩ {x | 0 ≤ h x} = P := Set.inter_eq_left.mpr hge
        rw [heq]
        exact mem_sliceCells.mpr ⟨P, hP, Or.inr ⟨hc, rfl⟩⟩
      · have heq : P ∩ {x | 0 ≤ h x} = P ∩ {x | (-h) x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, LinearMap.neg_apply, neg_eq_zero]
          exact ⟨fun ⟨hx, h1⟩ => ⟨hx, le_antisymm (hle x hx) h1⟩, fun ⟨hx, h1⟩ => ⟨hx, h1.ge⟩⟩
        rw [heq]
        have hface : P ∩ {x | (-h) x = 0} ∈ C.cells :=
          C.face_closed P hP (-h) (fun x hx => by simp [hle x hx]) (heq ▸ hne)
        refine mem_sliceCells.mpr ⟨P ∩ {x | (-h) x = 0}, hface, Or.inr ⟨?_, rfl⟩⟩
        refine (not_isCut_iff h _).mpr (Or.inl fun x hx => ?_)
        have h0 : -h x = 0 := hx.2
        linarith

private lemma convex_halfspace_le {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {x : O → ℝ | h x ≤ 0} := by
  intro x hx y hy a b ha hb _
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma convex_halfspace_ge {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {x : O → ℝ | 0 ≤ h x} := by
  intro x hx y hy a b ha hb _
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma convex_hyperplane {O : Type} (h : (O → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {x : O → ℝ | h x = 0} := by
  intro x hx y hy a b _ _ _
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]; ring

private noncomputable def sliceCellComplex {O : Type} [Fintype O]
    (C : CellComplex O) (h : (O → ℝ) →ₗ[ℝ] ℝ) : CellComplex O where
  cells := sliceCells C.cells h
  nonempty := by
    intro Q hQ
    obtain ⟨P, hP, ⟨hc, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · exact inter_zero_nonempty_of_isCut (C.convex P hP) hc
    · obtain ⟨x, hx, hh⟩ := hc.1; exact ⟨x, hx, hh.le⟩
    · obtain ⟨x, hx, hh⟩ := hc.2; exact ⟨x, hx, hh.le⟩
    · exact C.nonempty Q hP
  convex := by
    intro Q hQ
    obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · exact (C.convex P hP).inter (convex_hyperplane h)
    · exact (C.convex P hP).inter (convex_halfspace_le h)
    · exact (C.convex P hP).inter (convex_halfspace_ge h)
    · exact C.convex Q hP
  sub_facet := by
    intro Q hQ
    obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · obtain ⟨a, ha⟩ := C.sub_facet P hP; exact ⟨a, Set.inter_subset_left.trans ha⟩
    · obtain ⟨a, ha⟩ := C.sub_facet P hP; exact ⟨a, Set.inter_subset_left.trans ha⟩
    · obtain ⟨a, ha⟩ := C.sub_facet P hP; exact ⟨a, Set.inter_subset_left.trans ha⟩
    · exact C.sub_facet Q hP
  cover := by
    intro y hy ha
    obtain ⟨P, hP, hyP⟩ := C.cover y hy ha
    by_cases hc : IsCut h P
    · by_cases hge : 0 ≤ h y
      · exact ⟨P ∩ {x | 0 ≤ h x}, mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inr rfl)⟩⟩, hyP, hge⟩
      · exact ⟨P ∩ {x | h x ≤ 0}, mem_sliceCells.mpr ⟨P, hP, Or.inl ⟨hc, Or.inr (Or.inl rfl)⟩⟩, hyP, le_of_not_ge hge⟩
    · exact ⟨P, mem_sliceCells.mpr ⟨P, hP, Or.inr ⟨hc, rfl⟩⟩, hyP⟩
  inter_closed := by
    intro Q1 hQ1 Q2 hQ2 hne
    have hrep3 : ∀ Q ∈ sliceCells C.cells h, ∃ P ∈ C.cells,
        Q = P ∩ {x | h x = 0} ∨ Q = P ∩ {x | h x ≤ 0} ∨ Q = P ∩ {x | 0 ≤ h x} := by
      intro Q hQ
      obtain ⟨P, hP, ⟨_, h1 | h2 | h3⟩ | ⟨hc, rfl⟩⟩ := mem_sliceCells.mp hQ
      · exact ⟨P, hP, Or.inl h1⟩
      · exact ⟨P, hP, Or.inr (Or.inl h2)⟩
      · exact ⟨P, hP, Or.inr (Or.inr h3)⟩
      · rcases (not_isCut_iff h Q).mp hc with hge | hle
        · exact ⟨Q, hP, Or.inr (Or.inr (Set.inter_eq_left.mpr hge).symm)⟩
        · exact ⟨Q, hP, Or.inr (Or.inl (Set.inter_eq_left.mpr hle).symm)⟩
    obtain ⟨A1, hA1, h1⟩ := hrep3 Q1 hQ1
    obtain ⟨A2, hA2, h2⟩ := hrep3 Q2 hQ2
    have hA1sub : Q1 ⊆ A1 := by rcases h1 with rfl | rfl | rfl <;> exact Set.inter_subset_left
    have hA2sub : Q2 ⊆ A2 := by rcases h2 with rfl | rfl | rfl <;> exact Set.inter_subset_left
    have hA12 : A1 ∩ A2 ∈ C.cells := C.inter_closed A1 hA1 A2 hA2 (hne.mono (Set.inter_subset_inter hA1sub hA2sub))
    have hm := sliceCells_mem_of_inter_eq C h hA12
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · have heq : (A1 ∩ {x | h x = 0}) ∩ (A2 ∩ {x | h x = 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x = 0}) ∩ (A2 ∩ {x | h x ≤ 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,b⟩,⟨c,_⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,⟨c,b.le⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x = 0}) ∩ (A2 ∩ {x | 0 ≤ h x}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,b⟩,⟨c,_⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,⟨c,b.ge⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x ≤ 0}) ∩ (A2 ∩ {x | h x = 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,_⟩,⟨c,b⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.le⟩,⟨c,b⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | h x ≤ 0}) ∩ (A2 ∩ {x | h x ≤ 0}) = (A1 ∩ A2) ∩ {x | h x ≤ 0} := by
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq] at hne ⊢; exact hm.2.1 hne
    · have heq : (A1 ∩ {x | h x ≤ 0}) ∩ (A2 ∩ {x | 0 ≤ h x}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨a,c⟩, le_antisymm b d⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.le⟩,⟨c,b.ge⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | 0 ≤ h x}) ∩ (A2 ∩ {x | h x = 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨fun ⟨⟨a,_⟩,⟨c,b⟩⟩ => ⟨⟨a,c⟩,b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.ge⟩,⟨c,b⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | 0 ≤ h x}) ∩ (A2 ∩ {x | h x ≤ 0}) = (A1 ∩ A2) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨a,c⟩, le_antisymm d b⟩, fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b.ge⟩,⟨c,b.le⟩⟩⟩
      rw [heq] at hne ⊢; exact hm.1 hne
    · have heq : (A1 ∩ {x | 0 ≤ h x}) ∩ (A2 ∩ {x | 0 ≤ h x}) = (A1 ∩ A2) ∩ {x | 0 ≤ h x} := by
        ext x; simp only [Set.mem_inter_iff]; tauto
      rw [heq] at hne ⊢; exact hm.2.2 hne
  face_closed := by
    intro Q hQ ℓ hℓ_nn hne
    have hzero_case : ∀ P ∈ C.cells, IsCut h P →
        (∀ x ∈ P ∩ {x | h x = 0}, 0 ≤ ℓ x) → ((P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0}).Nonempty →
        (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} ∈ sliceCells C.cells h := by
      intro P hP hc hnn hne0
      obtain ⟨lam, hlam⟩ := slice_zero_face_exists (C.convex P hP) hc (fun x hx hh => hnn x ⟨hx, hh⟩)
      have heq : (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} = (P ∩ {x | (ℓ + lam • h) x = 0}) ∩ {x | h x = 0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        constructor
        · rintro ⟨⟨hx, hh⟩, hℓ⟩; exact ⟨⟨hx, by rw [hℓ, hh]; ring⟩, hh⟩
        · rintro ⟨⟨hx, hsum⟩, hh⟩; exact ⟨⟨hx, hh⟩, by rw [hh, mul_zero, add_zero] at hsum; exact hsum⟩
      rw [heq] at hne0 ⊢
      have hFne : (P ∩ {x | (ℓ + lam • h) x = 0}).Nonempty := hne0.mono Set.inter_subset_left
      have hF : P ∩ {x | (ℓ + lam • h) x = 0} ∈ C.cells := C.face_closed P hP (ℓ + lam • h) hlam hFne
      exact (sliceCells_mem_of_inter_eq C h hF).1 hne0
    obtain ⟨P, hP, ⟨hc, rfl | rfl | rfl⟩ | ⟨hnc, rfl⟩⟩ := mem_sliceCells.mp hQ
    · exact hzero_case P hP hc hℓ_nn hne
    · -- P ∩ {h ≤ 0}
      by_cases hex : ∃ x0 ∈ P, h x0 < 0 ∧ ℓ x0 = 0
      · obtain ⟨x0, hx0, hh0, hℓ0⟩ := hex
        have hℓ_all : ∀ x ∈ P, 0 ≤ ℓ x :=
          nonneg_on_whole_of_pos_zero (h := -h) (C.convex P hP)
            (fun x hx hh => hℓ_nn x ⟨hx, by change h x ≤ 0; simp only [LinearMap.neg_apply] at hh; linarith⟩)
            hx0 (by simp only [LinearMap.neg_apply]; linarith) hℓ0
        have heq : (P ∩ {x | h x ≤ 0}) ∩ {x | ℓ x = 0} = (P ∩ {x | ℓ x = 0}) ∩ {x | h x ≤ 0} := by
          ext x; simp; tauto
        rw [heq] at hne ⊢
        have hF : P ∩ {x | ℓ x = 0} ∈ C.cells := C.face_closed P hP ℓ hℓ_all (hne.mono Set.inter_subset_left)
        exact (sliceCells_mem_of_inter_eq C h hF).2.1 hne
      · push Not at hex
        have heq : (P ∩ {x | h x ≤ 0}) ∩ {x | ℓ x = 0} = (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨hx, hle⟩, hℓ0⟩
            refine ⟨⟨hx, ?_⟩, hℓ0⟩
            rcases eq_or_lt_of_le hle with h0 | hlt
            · exact h0
            · exact absurd hℓ0 (hex x hx hlt)
          · rintro ⟨⟨hx, h0⟩, hℓ0⟩; exact ⟨⟨hx, h0.le⟩, hℓ0⟩
        rw [heq] at hne ⊢
        exact hzero_case P hP hc (fun x hx => hℓ_nn x ⟨hx.1, hx.2.le⟩) hne
    · -- P ∩ {0 ≤ h}
      by_cases hex : ∃ x0 ∈ P, 0 < h x0 ∧ ℓ x0 = 0
      · obtain ⟨x0, hx0, hh0, hℓ0⟩ := hex
        have hℓ_all : ∀ x ∈ P, 0 ≤ ℓ x :=
          nonneg_on_whole_of_pos_zero (h := h) (C.convex P hP)
            (fun x hx hh => hℓ_nn x ⟨hx, hh⟩) hx0 hh0 hℓ0
        have heq : (P ∩ {x | 0 ≤ h x}) ∩ {x | ℓ x = 0} = (P ∩ {x | ℓ x = 0}) ∩ {x | 0 ≤ h x} := by
          ext x; simp; tauto
        rw [heq] at hne ⊢
        have hF : P ∩ {x | ℓ x = 0} ∈ C.cells := C.face_closed P hP ℓ hℓ_all (hne.mono Set.inter_subset_left)
        exact (sliceCells_mem_of_inter_eq C h hF).2.2 hne
      · push Not at hex
        have heq : (P ∩ {x | 0 ≤ h x}) ∩ {x | ℓ x = 0} = (P ∩ {x | h x = 0}) ∩ {x | ℓ x = 0} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨hx, hge⟩, hℓ0⟩
            refine ⟨⟨hx, ?_⟩, hℓ0⟩
            rcases eq_or_lt_of_le hge with h0 | hlt
            · exact h0.symm
            · exact absurd hℓ0 (hex x hx hlt)
          · rintro ⟨⟨hx, h0⟩, hℓ0⟩; exact ⟨⟨hx, h0.ge⟩, hℓ0⟩
        rw [heq] at hne ⊢
        exact hzero_case P hP hc (fun x hx => hℓ_nn x ⟨hx.1, hx.2.ge⟩) hne
    · -- Uncut Q
      have hF : Q ∩ {x | ℓ x = 0} ∈ C.cells := C.face_closed Q hP ℓ hℓ_nn hne
      refine mem_sliceCells.mpr ⟨Q ∩ {x | ℓ x = 0}, hF, Or.inr ⟨?_, rfl⟩⟩
      rcases (not_isCut_iff h Q).mp hnc with hge | hle
      · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
      · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)

private lemma inter_finset_mem_cells {O : Type} [Fintype O] (C : CellComplex O)
    (S : Finset (Set (O → ℝ))) (hSsub : S ⊆ C.cells) (hSne : S.Nonempty)
    (hne : (⋂ P ∈ S, P).Nonempty) :
    (⋂ P ∈ S, P) ∈ C.cells := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hSne)
  | insert A T hAT ih =>
    by_cases hT : T.Nonempty
    · have hA : A ∈ C.cells := hSsub (Finset.mem_insert_self _ _)
      have hTsub : T ⊆ C.cells := fun P hP => hSsub (Finset.mem_insert_of_mem hP)
      have heq : (⋂ P ∈ insert A T, P) = A ∩ (⋂ P ∈ T, P) := by ext x; simp
      rw [heq] at hne ⊢
      have hTmem : (⋂ P ∈ T, P) ∈ C.cells := ih hTsub hT (hne.mono Set.inter_subset_right)
      exact C.inter_closed A hA _ hTmem hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simpa using hSsub (Finset.mem_insert_self A ∅)

/-- Slice a CellComplex by a single hyperplane h and lift QType via poset_slice_Q. -/
private lemma sliceCellComplex_Q {n r : ℕ} {j : Fin r}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (C : CellComplex (Option (Fin (n + 1))))
    (h : (Option (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ)
    (Fcell : Set (Option (Fin (n + 1)) → ℝ) → Option (Fin r × Fin (n + 1)))
    (hFcell : ∀ P : Set (Option (Fin (n + 1)) → ℝ), ∀ a0 : Option (Fin (n + 1)),
      P.Nonempty → P ⊆ {y | y ∈ stdSimplex ℝ _ ∧ y a0 = 0} →
      Fcell P ∈ ((univ.erase a0).image fun | none => (none : Option (Fin r × Fin (n + 1))) | some k => some (j, k))) :
    let W := univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let C' := sliceCellComplex C h
    letI : DecidableEq (Set (Option (Fin (n + 1)) → ℝ)) := Classical.decEq _
    QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ C.cells})) (fun P => Fcell P.1) ↔
    QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ C'.cells})) (fun P => Fcell P.1) := by
  classical
  intro W C'
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  have hW_dc : ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W := by
    intro s hs t hts ht
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩
  -- Define carrier π : C'.cells → C.cells by intersecting all P ∈ C.cells containing Q
  have hAbove_ne : ∀ q : {Q : Set (O → ℝ) // Q ∈ C'.cells}, (C.cells.filter fun P => q.1 ⊆ P).Nonempty := by
    intro q
    obtain ⟨P, hP, ⟨_, h1 | h2 | h3⟩ | ⟨_, h4⟩⟩ := mem_sliceCells.mp q.2
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h1 ▸ Set.inter_subset_left⟩⟩
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h2 ▸ Set.inter_subset_left⟩⟩
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h3 ▸ Set.inter_subset_left⟩⟩
    · exact ⟨P, Finset.mem_filter.mpr ⟨hP, h4 ▸ subset_rfl⟩⟩
  let π_val (q : {Q : Set (O → ℝ) // Q ∈ C'.cells}) : Set (O → ℝ) :=
    ⋂ P ∈ C.cells.filter (fun P => q.1 ⊆ P), P
  have hq_sub_π : ∀ q, q.1 ⊆ π_val q := by
    intro q x hx
    simp only [π_val, Set.mem_iInter, Finset.mem_filter]
    intro P hP; exact hP.2 hx
  have hπ_mem : ∀ q, π_val q ∈ C.cells := by
    intro q
    exact inter_finset_mem_cells C _ (Finset.filter_subset _ _) (hAbove_ne q)
      ((C'.nonempty q.1 q.2).mono (hq_sub_π q))
  let π : {Q : Set (O → ℝ) // Q ∈ C'.cells} → {P : Set (O → ℝ) // P ∈ C.cells} :=
    fun q => ⟨π_val q, hπ_mem q⟩
  have hπ_le_iff : ∀ q P, π q ≤ P ↔ q.1 ⊆ P.1 := by
    intro q P
    constructor
    · intro hle; exact (hq_sub_π q).trans hle
    · intro hsub x hx
      simp only [π, π_val, Set.mem_iInter, Finset.mem_filter] at hx
      exact hx P.1 ⟨P.2, hsub⟩
  have hπ_mono : Monotone π := fun q1 q2 hle =>
    (hπ_le_iff q1 (π q2)).mpr (Set.Subset.trans hle (hq_sub_π q2))
  -- Apply poset_slice_Q!
  refine poset_slice_Q hW_dc hQ π hπ_mono (fun q => Fcell q.1) (fun P => Fcell P.1) ?_ ?_
  · -- hMapW: any chain in M_π has a maximum element M_max (either in C or in C'), hence all sets ⊆ M_max ⊆ F_{a0}
    intro s hsne hcmp
    let setOf : ({Q : Set (O → ℝ) // Q ∈ C'.cells} ⊕ {P : Set (O → ℝ) // P ∈ C.cells}) → Set (O → ℝ) :=
      Sum.elim Subtype.val Subtype.val
    have hle_set : ∀ x ∈ s, ∀ y ∈ s, setOf x ⊆ setOf y ∨ setOf y ⊆ setOf x := by
      intro x hx y hy
      rcases hcmp x hx y hy with ⟨a, b, rfl, rfl, h1 | h2⟩ | ⟨a, b, rfl, rfl, h1 | h2⟩ |
        ⟨a, b, rfl, rfl, h1⟩ | ⟨a, b, rfl, rfl, h1⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl ((hπ_le_iff a b).mp h1)
      · exact Or.inr ((hπ_le_iff a b).mp h1)
    -- Find a maximal element in s w.r.t. ⊆ (maximize card of {y ∈ s | setOf y ⊆ setOf x})
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s
      (fun x => (s.filter fun y => setOf y ⊆ setOf x).card) hsne
    have hall_sub : ∀ y ∈ s, setOf y ⊆ setOf xmax := by
      intro y hy
      rcases hle_set y hy xmax hxmax with hle | hge
      · exact hle
      · by_contra hnot
        have hsub : s.filter (fun z => setOf z ⊆ setOf xmax) ⊂ s.filter (fun z => setOf z ⊆ setOf y) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.trans hge⟩
          · have : y ∈ s.filter (fun z => setOf z ⊆ setOf xmax) := heq ▸ Finset.mem_filter.mpr ⟨hy, subset_rfl⟩
            exact hnot (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hsub
        have := hmax y hy
        omega
    have hfac : ∃ a0 : O, setOf xmax ⊆ {y | y ∈ stdSimplex ℝ O ∧ y a0 = 0} := by
      cases xmax with
      | inl q => exact C'.sub_facet q.1 q.2
      | inr P => exact C.sub_facet P.1 P.2
    obtain ⟨a0, ha0⟩ := hfac
    let f0_O : O → V := fun | none => none | some k => some (j, k)
    have hfacW : (univ.erase a0).image f0_O ∈ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_er : (univ.erase a0).card = n + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        omega
      refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
      obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha
      obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
      cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2
      rw [← ho1, ← ho2]
    refine hW_dc _ hfacW _ ?_ (hsne.image _)
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hyne : (setOf y).Nonempty := by
      cases y with
      | inl q => exact C'.nonempty q.1 q.2
      | inr P => exact C.nonempty P.1 P.2
    have hysub : setOf y ⊆ {z | z ∈ stdSimplex ℝ O ∧ z a0 = 0} := (hall_sub y hy).trans ha0
    cases y with
    | inl q => exact hFcell q.1 a0 hyne hysub
    | inr P => exact hFcell P.1 a0 hyne hysub
  · -- hFiber: for every P ∈ C.cells, either uncut or cut into (P0, Pm, Pp)
    intro P
    by_cases hc : IsCut h P.1
    · right
      have h0mem : P.1 ∩ {x | h x = 0} ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inl ⟨hc, Or.inl rfl⟩⟩
      have hmmem : P.1 ∩ {x | h x ≤ 0} ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inl ⟨hc, Or.inr (Or.inl rfl)⟩⟩
      have hpmem : P.1 ∩ {x | 0 ≤ h x} ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inl ⟨hc, Or.inr (Or.inr rfl)⟩⟩
      let Q0 : {Q : Set (O → ℝ) // Q ∈ C'.cells} := ⟨P.1 ∩ {x | h x = 0}, h0mem⟩
      let Qm : {Q : Set (O → ℝ) // Q ∈ C'.cells} := ⟨P.1 ∩ {x | h x ≤ 0}, hmmem⟩
      let Qp : {Q : Set (O → ℝ) // Q ∈ C'.cells} := ⟨P.1 ∩ {x | 0 ≤ h x}, hpmem⟩
      refine ⟨Q0, Qm, Qp, (hπ_le_iff Q0 P).mpr Set.inter_subset_left,
        (hπ_le_iff Qm P).mpr Set.inter_subset_left, (hπ_le_iff Qp P).mpr Set.inter_subset_left,
        ?_, ?_, ?_, ?_, ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ⟨hx.1, hx.2.le⟩) fun heq => ?_
        obtain ⟨xm, hxm, hhm⟩ := hc.1
        have hmem : xm ∈ Q0.1 := (congrArg Subtype.val heq) ▸ ⟨hxm, hhm.le⟩
        have h0 : h xm = 0 := hmem.2
        linarith
      · refine lt_of_le_of_ne (fun x hx => ⟨hx.1, hx.2.ge⟩) fun heq => ?_
        obtain ⟨xp, hxp, hhp⟩ := hc.2
        have hmem : xp ∈ Q0.1 := (congrArg Subtype.val heq) ▸ ⟨hxp, hhp.le⟩
        have h0 : h xp = 0 := hmem.2
        linarith
      · intro hle
        obtain ⟨xp, hxp, hhp⟩ := hc.2
        have hmem : xp ∈ Qm.1 := hle ⟨hxp, hhp.le⟩
        have h0 : h xp ≤ 0 := hmem.2
        linarith
      · intro q hqle
        have hqsub : q.1 ⊆ P.1 := (hπ_le_iff q P).mp hqle
        have hsign : (∀ x ∈ q.1, h x ≤ 0) ∨ (∀ x ∈ q.1, 0 ≤ h x) := by
          obtain ⟨A, _, ⟨_, h1 | h2 | h3⟩ | ⟨hnc, h4⟩⟩ := mem_sliceCells.mp q.2
          · rw [h1]; exact Or.inl fun x hx => hx.2.le
          · rw [h2]; exact Or.inl fun x hx => hx.2
          · rw [h3]; exact Or.inr fun x hx => hx.2
          · rw [h4]; exact ((not_isCut_iff h A).mp hnc).symm
        rcases hsign with hle | hge
        · exact Or.inl fun x hx => ⟨hqsub hx, hle x hx⟩
        · exact Or.inr fun x hx => ⟨hqsub hx, hge x hx⟩
      · intro q _ hqm hqp x hx
        exact ⟨(hqm hx).1, le_antisymm (hqm hx).2 (hqp hx).2⟩
    · left
      have hPmem : P.1 ∈ C'.cells := mem_sliceCells.mpr ⟨P.1, P.2, Or.inr ⟨hc, rfl⟩⟩
      exact ⟨⟨P.1, hPmem⟩, (hπ_le_iff ⟨P.1, hPmem⟩ P).mpr subset_rfl, fun q hq => (hπ_le_iff q P).mp hq⟩

private noncomputable def sliceList {O : Type} [Fintype O]
    (C : CellComplex O) : List ((O → ℝ) →ₗ[ℝ] ℝ) → CellComplex O
  | [] => C
  | h :: hs => sliceList (sliceCellComplex C h) hs

private lemma sliceList_definable {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) :
    ∀ (hs : List ((O → ℝ) →ₗ[ℝ] ℝ)), (∀ h ∈ hs, h ∈ L) →
    ∀ (C : CellComplex O), (∀ P ∈ C.cells, DefinableBy L P) →
    ∀ P ∈ (sliceList C hs).cells, DefinableBy L P := by
  intro hs
  induction hs with
  | nil => intro _ C hC; exact hC
  | cons h hs ih =>
    classical
    intro hmem C hC
    refine ih (fun h' hh' => hmem h' (List.mem_cons_of_mem h hh')) (sliceCellComplex C h) ?_
    intro Q hQ
    have hhL : h ∈ L := hmem h List.mem_cons_self
    obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
    · obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hC P hP
      refine ⟨insert h L0, Lp, Lm, Finset.insert_subset hhL h0, hp, hm, ?_⟩
      ext y; rw [hPeq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    · obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hC P hP
      refine ⟨L0, Lp, insert h Lm, h0, hp, Finset.insert_subset hhL hm, ?_⟩
      ext y; rw [hPeq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    · obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hC P hP
      refine ⟨L0, insert h Lp, Lm, h0, Finset.insert_subset hhL hp, hm, ?_⟩
      ext y; rw [hPeq]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    · exact hC Q hP

private lemma sliceList_not_cut {O : Type} [Fintype O] :
    ∀ (hs : List ((O → ℝ) →ₗ[ℝ] ℝ)) (C : CellComplex O) (h : (O → ℝ) →ₗ[ℝ] ℝ),
      (h ∈ hs ∨ ∀ P ∈ C.cells, ¬ IsCut h P) →
      ∀ P ∈ (sliceList C hs).cells, ¬ IsCut h P := by
  intro hs
  induction hs with
  | nil =>
    intro C h hh
    rcases hh with hmem | hall
    · simp at hmem
    · exact hall
  | cons h0 hs ih =>
    intro C h hh
    refine ih (sliceCellComplex C h0) h ?_
    rcases hh with hmem | hall
    · rcases List.mem_cons.mp hmem with rfl | htail
      · right
        intro Q hQ
        obtain ⟨P, _, ⟨_, rfl | rfl | rfl⟩ | ⟨hnc, rfl⟩⟩ := mem_sliceCells.mp hQ
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hx.2.ge)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hx.2)
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hx.2)
        · exact hnc
      · exact Or.inl htail
    · right
      intro Q hQ
      obtain ⟨P, hP, ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_sliceCells.mp hQ
      · rcases (not_isCut_iff h P).mp (hall P hP) with hge | hle
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)
      · rcases (not_isCut_iff h P).mp (hall P hP) with hge | hle
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)
      · rcases (not_isCut_iff h P).mp (hall P hP) with hge | hle
        · exact (not_isCut_iff h _).mpr (Or.inl fun x hx => hge x hx.1)
        · exact (not_isCut_iff h _).mpr (Or.inr fun x hx => hle x hx.1)
      · exact hall Q hP

private lemma sliceList_Q {n r : ℕ} {j : Fin r}
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (Fcell : Set (Option (Fin (n + 1)) → ℝ) → Option (Fin r × Fin (n + 1)))
    (hFcell : ∀ P : Set (Option (Fin (n + 1)) → ℝ), ∀ a0 : Option (Fin (n + 1)),
      P.Nonempty → P ⊆ {y | y ∈ stdSimplex ℝ _ ∧ y a0 = 0} →
      Fcell P ∈ ((univ.erase a0).image fun | none => (none : Option (Fin r × Fin (n + 1))) | some k => some (j, k))) :
    ∀ (hs : List ((Option (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ)) (C : CellComplex (Option (Fin (n + 1)))),
      letI : DecidableEq (Set (Option (Fin (n + 1)) → ℝ)) := Classical.decEq _
      QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ C.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (Option (Fin (n + 1)) → ℝ) // P ∈ (sliceList C hs).cells})) (fun P => Fcell P.1) := by
  intro hs
  induction hs with
  | nil => intro C; exact Iff.rfl
  | cons h hs ih =>
    intro C
    exact (sliceCellComplex_Q hQ C h Fcell hFcell).trans (ih (sliceCellComplex C h))

private lemma exists_generic_point {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) {P : Set (O → ℝ)}
    (hne : P.Nonempty) (hconv : Convex ℝ P) (hnc : ∀ h ∈ L, ¬ IsCut h P) :
    ∃ x0 ∈ P, ∀ h ∈ L, h x0 = 0 → ∀ y ∈ P, h y = 0 := by
  classical
  by_cases hL : L.Nonempty
  · choose y0 hy0 using hne
    let pick (h : (O → ℝ) →ₗ[ℝ] ℝ) : O → ℝ :=
      if hex : ∃ y ∈ P, h y ≠ 0 then Classical.choose hex else y0
    have hpickP : ∀ h : (O → ℝ) →ₗ[ℝ] ℝ, pick h ∈ P := by
      intro h; dsimp only [pick]; split_ifs with hex
      · exact (Classical.choose_spec hex).1
      · exact hy0
    have hpick_ne : ∀ h : (O → ℝ) →ₗ[ℝ] ℝ, (∃ y ∈ P, h y ≠ 0) → h (pick h) ≠ 0 := by
      intro h hex; dsimp only [pick]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    let w : ((O → ℝ) →ₗ[ℝ] ℝ) → ℝ := fun _ => (L.card : ℝ)⁻¹
    have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
    have hw_nn : ∀ h ∈ L, 0 ≤ w h := fun _ _ => inv_nonneg.mpr hLpos.le
    have hw_sum : ∑ h ∈ L, w h = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hLpos)]
    let x0 : O → ℝ := ∑ h ∈ L, w h • pick h
    refine ⟨x0, hconv.sum_mem hw_nn hw_sum (fun h _ => hpickP h), fun h hhL hx0 y hyP => ?_⟩
    by_contra hne_y
    have hex : ∃ z ∈ P, h z ≠ 0 := ⟨y, hyP, hne_y⟩
    have hne_p : h (pick h) ≠ 0 := hpick_ne h hex
    have hx0_eq : h x0 = (L.card : ℝ)⁻¹ * ∑ h' ∈ L, h (pick h') := by
      simp only [x0, map_sum, map_smul, smul_eq_mul, w, ← Finset.mul_sum]
    rw [hx0_eq] at hx0
    have hsum0 : ∑ h' ∈ L, h (pick h') = 0 := (mul_eq_zero.mp hx0).resolve_left (inv_ne_zero (ne_of_gt hLpos))
    rcases (not_isCut_iff h P).mp (hnc h hhL) with hge | hle
    · have hterm_nn : ∀ h' ∈ L, 0 ≤ h (pick h') := fun h' _ => hge (pick h') (hpickP h')
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 h hhL
      exact hne_p hterm0
    · have hterm_nn : ∀ h' ∈ L, 0 ≤ -h (pick h') := fun h' _ => neg_nonneg.mpr (hle (pick h') (hpickP h'))
      have hsum0' : ∑ h' ∈ L, -h (pick h') = 0 := by rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0' h hhL
      exact hne_p (neg_eq_zero.mp hterm0)
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    subst hL
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨x0, hx0, by simp⟩

private lemma cells_eq_of_sliced {O : Type} [Fintype O]
    (L : Finset ((O → ℝ) →ₗ[ℝ] ℝ)) (C1 C2 : CellComplex O)
    (hdef1 : ∀ P ∈ C1.cells, DefinableBy L P)
    (hdef2 : ∀ P ∈ C2.cells, DefinableBy L P)
    (hnc1 : ∀ P ∈ C1.cells, ∀ h ∈ L, ¬ IsCut h P)
    (hnc2 : ∀ P ∈ C2.cells, ∀ h ∈ L, ¬ IsCut h P) :
    C1.cells = C2.cells := by
  classical
  let signCell (x : O → ℝ) : Set (O → ℝ) :=
    {y : O → ℝ | (y ∈ stdSimplex ℝ O ∧ ∃ a, y a = 0) ∧
      ∀ h ∈ L, (0 < h x → 0 ≤ h y) ∧ (h x < 0 → h y ≤ 0) ∧ (h x = 0 → h y = 0)}
  have hsub_of_mem : ∀ (C : CellComplex O), (∀ P ∈ C.cells, DefinableBy L P) →
      ∀ P ∈ C.cells, ∀ x ∈ P, signCell x ⊆ P := by
    intro C hdef P hP x hx y hy
    obtain ⟨L0, Lp, Lm, h0, hp, hm, hPeq⟩ := hdef P hP
    rw [hPeq] at hx ⊢
    refine ⟨hy.1, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_⟩
    · exact (hy.2 h (h0 hh)).2.2 (hx.2.1 h hh)
    · have hge := hx.2.2.1 h hh
      rcases eq_or_lt_of_le hge with h0' | hlt
      · exact ((hy.2 h (hp hh)).2.2 h0'.symm).ge
      · exact (hy.2 h (hp hh)).1 hlt
    · have hle := hx.2.2.2 h hh
      rcases eq_or_lt_of_le hle with h0' | hlt
      · exact ((hy.2 h (hm hh)).2.2 h0').le
      · exact (hy.2 h (hm hh)).2.1 hlt
  have hcell_eq_sign : ∀ (C : CellComplex O), (∀ P ∈ C.cells, DefinableBy L P) →
      (∀ P ∈ C.cells, ∀ h ∈ L, ¬ IsCut h P) →
      ∀ P ∈ C.cells, ∃ x0 ∈ P, P = signCell x0 := by
    intro C hdef hnc P hP
    obtain ⟨x0, hx0, hgen⟩ := exists_generic_point L (C.nonempty P hP) (C.convex P hP) (hnc P hP)
    refine ⟨x0, hx0, Set.Subset.antisymm (fun y hy => ?_) (hsub_of_mem C hdef P hP x0 hx0)⟩
    obtain ⟨a, ha⟩ := C.sub_facet P hP
    refine ⟨⟨(ha hy).1, a, (ha hy).2⟩, fun h hhL => ⟨?_, ?_, ?_⟩⟩
    · intro hpos
      rcases (not_isCut_iff h P).mp (hnc P hP h hhL) with hge | hle
      · exact hge y hy
      · linarith [hle x0 hx0]
    · intro hneg
      rcases (not_isCut_iff h P).mp (hnc P hP h hhL) with hge | hle
      · linarith [hge x0 hx0]
      · exact hle y hy
    · intro hz; exact hgen h hhL hz y hy
  have hsub12 : ∀ (A B : CellComplex O),
      (∀ P ∈ A.cells, DefinableBy L P) → (∀ P ∈ B.cells, DefinableBy L P) →
      (∀ P ∈ A.cells, ∀ h ∈ L, ¬ IsCut h P) → (∀ P ∈ B.cells, ∀ h ∈ L, ¬ IsCut h P) →
      A.cells ⊆ B.cells := by
    intro A B hdefA hdefB hncA hncB P hP
    obtain ⟨x0, hx0P, hPeq⟩ := hcell_eq_sign A hdefA hncA P hP
    obtain ⟨a0, ha0⟩ := A.sub_facet P hP
    have hcovB := B.cover x0 (ha0 hx0P).1 ⟨a0, (ha0 hx0P).2⟩
    let S := B.cells.filter fun Q => x0 ∈ Q
    have hSne : S.Nonempty := by
      obtain ⟨Q, hQ, hx0Q⟩ := hcovB
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hx0Q⟩⟩
    let Q0 := ⋂ Q ∈ S, Q
    have hx0Q0 : x0 ∈ Q0 := by simp [Q0, S]
    have hQ0B : Q0 ∈ B.cells := inter_finset_mem_cells B S (Finset.filter_subset _ _) hSne ⟨x0, hx0Q0⟩
    have hPQ0 : P ⊆ Q0 := hPeq.symm ▸ hsub_of_mem B hdefB Q0 hQ0B x0 hx0Q0
    have hQ0P : Q0 ⊆ P := by
      rw [hPeq]
      intro y hyQ0
      obtain ⟨a1, ha1⟩ := B.sub_facet Q0 hQ0B
      refine ⟨⟨(ha1 hyQ0).1, a1, (ha1 hyQ0).2⟩, fun h hhL => ⟨?_, ?_, ?_⟩⟩
      · intro hpos
        rcases (not_isCut_iff h Q0).mp (hncB Q0 hQ0B h hhL) with hge | hle
        · exact hge y hyQ0
        · linarith [hle x0 hx0Q0]
      · intro hneg
        rcases (not_isCut_iff h Q0).mp (hncB Q0 hQ0B h hhL) with hge | hle
        · linarith [hge x0 hx0Q0]
        · exact hle y hyQ0
      · intro hz
        rcases (not_isCut_iff h Q0).mp (hncB Q0 hQ0B h hhL) with hge | hle
        · have hF : Q0 ∩ {z | h z = 0} ∈ B.cells := B.face_closed Q0 hQ0B h hge ⟨x0, hx0Q0, hz⟩
          have hFS : Q0 ∩ {z | h z = 0} ∈ S := Finset.mem_filter.mpr ⟨hF, hx0Q0, hz⟩
          have hyF : y ∈ Q0 ∩ {z | h z = 0} := Set.mem_iInter₂.mp hyQ0 _ hFS
          exact hyF.2
        · have hF : Q0 ∩ {z | (-h) z = 0} ∈ B.cells :=
            B.face_closed Q0 hQ0B (-h) (fun z hz => by simp [hle z hz]) ⟨x0, hx0Q0, by simp [hz]⟩
          have hFS : Q0 ∩ {z | (-h) z = 0} ∈ S := Finset.mem_filter.mpr ⟨hF, hx0Q0, by simp [hz]⟩
          have hyF : y ∈ Q0 ∩ {z | (-h) z = 0} := Set.mem_iInter₂.mp hyQ0 _ hFS
          simpa using hyF.2
    have heq : P = Q0 := Set.Subset.antisymm hPQ0 hQ0P
    rw [heq]; exact hQ0B
  exact Finset.Subset.antisymm (hsub12 C1 C2 hdef1 hdef2 hnc1 hnc2) (hsub12 C2 C1 hdef2 hdef1 hnc2 hnc1)

end GeometricCellSlicing

section GeometricBridgeAndHomotopy

private lemma wedgeW_down_closed (n r : ℕ) :
    let V := Option (Fin r × Fin (n + 1))
    let W : Finset (Finset V) := univ.filter fun s =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    ∀ s ∈ W, ∀ t ⊆ s, t.Nonempty → t ∈ W := by
  intro V W s hs t hts ht
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨ht, (Finset.card_le_card hts).trans hs.2.1, fun a b ha hb => hs.2.2 a b (hts ha) (hts hb)⟩

private def equivOptFin (n : ℕ) : Option (Fin (n + 1)) ≃ Fin (n + 2) where
  toFun
    | none => 0
    | some k => k.succ
  invFun := Fin.cases none some
  left_inv a := by cases a <;> rfl
  right_inv i := by cases i using Fin.cases <;> rfl

private lemma stdSimplex_exists_pos {α : Type*} [Fintype α] {y : α → ℝ}
    (hy : y ∈ stdSimplex ℝ α) : ∃ a : α, 0 < y a := by
  by_contra hall; push Not at hall
  have hle : ∑ a : α, y a ≤ 0 := Finset.sum_nonpos fun a _ => hall a
  linarith [hy.2]

private noncomputable def pickIdx {n : ℕ} (P : Set (Option (Fin (n + 1)) → ℝ)) : Fin (n + 2) := by
  classical
  let e := equivOptFin n
  let S := univ.filter fun i : Fin (n + 2) => ∃ y ∈ P, 0 < y (e.symm i)
  exact if h : S.Nonempty then S.min' h else 0

private lemma pickIdx_mem_and_le {n : ℕ} {P : Set (Option (Fin (n + 1)) → ℝ)}
    (hne : P.Nonempty) (hstd : ∀ y ∈ P, y ∈ stdSimplex ℝ (Option (Fin (n + 1)))) :
    (∃ y ∈ P, 0 < y ((equivOptFin n).symm (pickIdx P))) ∧
    ∀ i : Fin (n + 2), (∃ y ∈ P, 0 < y ((equivOptFin n).symm i)) → pickIdx P ≤ i := by
  classical
  let e := equivOptFin n
  let S := univ.filter fun i : Fin (n + 2) => ∃ y ∈ P, 0 < y (e.symm i)
  have hSne : S.Nonempty := by
    obtain ⟨y, hyP⟩ := hne
    obtain ⟨a, ha⟩ := stdSimplex_exists_pos (hstd y hyP)
    refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyP, ?_⟩⟩
    simpa [e] using ha
  have hdef : pickIdx P = S.min' hSne := by
    dsimp only [pickIdx]; rw [dif_pos hSne]
  rw [hdef]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem S hSne)).2,
    fun i hi => Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

private lemma basis_vec_mem_stdSimplex {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (fun b : α => if b = a then (1 : ℝ) else 0) ∈ stdSimplex ℝ α := by
  refine ⟨fun b => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

private lemma geom_bridge_Q {n r : ℕ} (j : Fin r)
    {Q : ∀ N, Finset (Finset (Fin N)) → (Fin N → Option (Fin r × Fin (n + 1))) → Prop}
    (hQ : QClosed (univ.filter fun s : Finset (Option (Fin r × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1) Q)
    (m : ℕ) (S : Finset (Finset (Fin m)))
    (hS_simp : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S)
    (ψ : Fin m → Option (Fin (n + 1)) → ℝ)
    (hΨ : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ},
            ↥{y : Option (Fin (n + 1)) → ℝ | y ∈ stdSimplex ℝ (Option (Fin (n + 1))) ∧ ∃ a, y a = 0}))
    (hψ0 : ∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0)
    (hΨeq : ∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a)
    (hΨbij : Bijective hΨ) :
    let O := Option (Fin (n + 1))
    let V := Option (Fin r × Fin (n + 1))
    let S0 : Finset (Finset (Fin (n + 2))) := univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
    let f0 : Fin (n + 2) → V := Fin.cases (motive := fun _ => V) none fun k => some (j, k)
    let f1 : Fin m → V := fun u => f0 (pickIdx {ψ u})
    Q (n + 2) S0 f0 ↔ Q m S f1 := by
  classical
  intro O V S0 f0 f1
  let W : Finset (Finset V) := univ.filter fun s =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  have hW_dc := wedgeW_down_closed n r
  let e := equivOptFin n
  let R := {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
  let B := {y : O → ℝ | y ∈ stdSimplex ℝ O ∧ ∃ a, y a = 0}
  let f0_O : O → V := fun | none => none | some k => some (j, k)
  have hf0_e : ∀ i : Fin (n + 2), f0 i = f0_O (e.symm i) := by
    intro i; cases i using Fin.cases <;> rfl
  let Fcell : Set (O → ℝ) → V := fun P => f0 (pickIdx P)
  have hFcell : ∀ P : Set (O → ℝ), ∀ a0 : O, P.Nonempty →
      P ⊆ {y | y ∈ stdSimplex ℝ O ∧ y a0 = 0} → Fcell P ∈ (univ.erase a0).image f0_O := by
    intro P a0 hPne hPsub
    obtain ⟨y, hyP, hypos⟩ := (pickIdx_mem_and_le hPne (fun z hz => (hPsub hz).1)).1
    have hne : e.symm (pickIdx P) ≠ a0 := by
      intro heq; rw [heq] at hypos; linarith [(hPsub hyP).2]
    dsimp only [Fcell]
    rw [hf0_e]
    exact Finset.mem_image.mpr ⟨e.symm (pickIdx P), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
  -- Helper: every vertex u in some σ ∈ S has ψ u ∈ B
  have hψ_mem_B : ∀ u : Fin m, {u} ∈ S → ψ u ∈ B := by
    intro u huS
    let eu : Fin m → ℝ := fun w => if w = u then 1 else 0
    have heuR : eu ∈ R := ⟨basis_vec_mem_stdSimplex u, {u}, huS, fun w hw => by
      dsimp only [eu] at hw; split_ifs at hw with h
      · exact Finset.mem_singleton.mpr h
      · linarith⟩
    have heq : (hΨ ⟨eu, heuR⟩).1 = ψ u := by
      ext a; rw [hΨeq ⟨eu, heuR⟩ a]; simp [eu]
    rw [← heq]; exact (hΨ ⟨eu, heuR⟩).2
  -- Verify f0 on S0 and f1 on S are valid simplicial maps into W
  have hS0_simp : IsSimpMap W S0 f0 := by
    intro σ hσ
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨hσ.1, fun τ hτσ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, (Finset.card_le_card hτσ).trans hσ.2⟩, ?_⟩
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hσ.1.image _, Finset.card_image_le.trans hσ.2, fun a b ha hb => ?_⟩
    obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp ha
    obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp hb
    cases i1 using Fin.cases with
    | zero => simp [f0] at hi1
    | succ k1 =>
      cases i2 using Fin.cases with
      | zero => simp [f0] at hi2
      | succ k2 =>
        simp only [f0, Fin.cases_succ, Option.some.injEq] at hi1 hi2
        rw [← hi1, ← hi2]
  have hSf1_simp : IsSimpMap W S f1 := by
    intro σ hσ
    refine ⟨(hS_simp σ hσ).1, (hS_simp σ hσ).2, ?_⟩
    obtain ⟨a0, ha0⟩ := hψ0 σ hσ
    have hfacW : (univ.erase a0).image f0_O ∈ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_er : (univ.erase a0).card = n + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        omega
      refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
      obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha
      obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
      cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2
      rw [← ho1, ← ho2]
    refine hW_dc _ hfacW _ ?_ ((hS_simp σ hσ).1.image _)
    intro v hv
    obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hv
    have huS : {u} ∈ S := (hS_simp σ hσ).2 {u} (Finset.singleton_subset_iff.mpr huσ) (Finset.singleton_nonempty u)
    exact hFcell {ψ u} a0 (Set.singleton_nonempty _) (by
      intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨(hψ_mem_B u huS).1, ha0 u huσ⟩)
  -- Build CellComplex C0 from S0
  let geom0 (σ : Finset (Fin (n + 2))) : Set (O → ℝ) :=
    {y : O → ℝ | y ∈ stdSimplex ℝ O ∧ ∀ i : Fin (n + 2), 0 < y (e.symm i) → i ∈ σ}
  have hgeom0_sub : ∀ σ1 ∈ S0, ∀ σ2 ∈ S0, geom0 σ1 ⊆ geom0 σ2 ↔ σ1 ⊆ σ2 := by
    intro σ1 _ σ2 _
    constructor
    · intro hsub i hi
      let yi : O → ℝ := fun a => if a = e.symm i then 1 else 0
      have hyi : yi ∈ geom0 σ1 := ⟨basis_vec_mem_stdSimplex (e.symm i), fun k hk => by
        dsimp only [yi] at hk; split_ifs at hk with heq
        · exact (e.symm.injective heq) ▸ hi
        · linarith⟩
      exact (hsub hyi).2 i (by simp [yi])
    · intro hsub y hy
      exact ⟨hy.1, fun i hi => hsub (hy.2 i hi)⟩
  have hgeom0_pick : ∀ σ : {s : Finset (Fin (n + 2)) // s ∈ S0},
      pickIdx (geom0 σ.1) = σ.1.min' (hS0_simp σ.1 σ.2).1 := by
    intro σ
    have hne : (geom0 σ.1).Nonempty := by
      let i0 := σ.1.min' (hS0_simp σ.1 σ.2).1
      have hi0 : i0 ∈ σ.1 := Finset.min'_mem _ _
      exact ⟨fun a => if a = e.symm i0 then 1 else 0, basis_vec_mem_stdSimplex _, fun k hk => by
        dsimp only at hk; split_ifs at hk with heq
        · exact (e.symm.injective heq) ▸ hi0
        · linarith⟩
    have hpm := pickIdx_mem_and_le hne (fun _ hy => hy.1)
    apply le_antisymm
    · refine hpm.2 (σ.1.min' (hS0_simp σ.1 σ.2).1) ?_
      let i0 := σ.1.min' (hS0_simp σ.1 σ.2).1
      have hi0 : i0 ∈ σ.1 := Finset.min'_mem _ _
      exact ⟨fun a => if a = e.symm i0 then 1 else 0, ⟨basis_vec_mem_stdSimplex _, fun k hk => by
        dsimp only at hk; split_ifs at hk with heq
        · exact (e.symm.injective heq) ▸ hi0
        · linarith⟩, by dsimp only; rw [if_pos rfl]; norm_num⟩
    · obtain ⟨y, hy, hypos⟩ := hpm.1
      exact Finset.min'_le _ _ (hy.2 _ hypos)
  let C0 : CellComplex O :=
    { cells := S0.image geom0
      nonempty := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨i0, hi0⟩ := (hS0_simp σ hσ).1
        exact ⟨fun a => if a = e.symm i0 then 1 else 0, basis_vec_mem_stdSimplex _, fun k hk => by
          dsimp only at hk; split_ifs at hk with heq
          · exact (e.symm.injective heq) ▸ hi0
          · linarith⟩
      convex := by
        intro P hP
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hP
        intro x hx y hy a b ha hb hab
        refine ⟨convex_stdSimplex ℝ O hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
        by_contra hni
        have hx0 : x (e.symm i) = 0 := le_antisymm (le_of_not_gt fun h => hni (hx.2 i h)) (hx.1.1 _)
        have hy0 : y (e.symm i) = 0 := le_antisymm (le_of_not_gt fun h => hni (hy.2 i h)) (hy.1.1 _)
        have : (a • x + b • y) (e.symm i) = 0 := by simp [hx0, hy0]
        linarith
      sub_facet := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        have hlt : σ.card < (Finset.univ : Finset (Fin (n + 2))).card := by
          have := (Finset.mem_filter.mp hσ).2.2; simp; omega
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨e.symm i0, fun y hy => ⟨hy.1, ?_⟩⟩
        exact le_antisymm (le_of_not_gt fun h => hi0 (hy.2 i0 h)) (hy.1.1 _)
      cover := by
        intro y hy ⟨a0, ha0⟩
        let σ := univ.filter fun i : Fin (n + 2) => 0 < y (e.symm i)
        have hσS0 : σ ∈ S0 := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨a, ha⟩ := stdSimplex_exists_pos hy
          refine ⟨⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using ha⟩⟩, ?_⟩
          have hsub : σ ⊆ univ.erase (e a0) := fun i hi =>
            Finset.mem_erase.mpr ⟨fun heq => by
              have hpos := (Finset.mem_filter.mp hi).2
              rw [heq, Equiv.symm_apply_apply] at hpos; linarith, Finset.mem_univ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
          omega
        exact ⟨geom0 σ, Finset.mem_image_of_mem _ hσS0, hy, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      inter_closed := by
        intro P1 hP1 P2 hP2 hne
        obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hP1
        obtain ⟨σ2, hσ2, rfl⟩ := Finset.mem_image.mp hP2
        have heq : geom0 σ1 ∩ geom0 σ2 = geom0 (σ1 ∩ σ2) := by
          ext y; simp only [Set.mem_inter_iff, geom0, Set.mem_ofPred_eq, Finset.mem_inter]
          exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, fun i hi => ⟨h2 i hi, h3 i hi⟩⟩,
            fun ⟨h1, h2⟩ => ⟨⟨h1, fun i hi => (h2 i hi).1⟩, ⟨h1, fun i hi => (h2 i hi).2⟩⟩⟩
        rw [heq] at hne ⊢
        obtain ⟨y, hy⟩ := hne
        obtain ⟨a, ha⟩ := stdSimplex_exists_pos hy.1
        have hne12 : (σ1 ∩ σ2).Nonempty := ⟨e a, hy.2 (e a) (by simpa [e] using ha)⟩
        exact Finset.mem_image_of_mem _ ((hS0_simp σ1 hσ1).2.1 _ Finset.inter_subset_left hne12)
      face_closed := by
        intro P hP ℓ hℓnn hne
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        let τ := σ.filter fun i => ℓ (fun a => if a = e.symm i then 1 else 0) = 0
        have hℓ_vert : ∀ i ∈ σ, 0 ≤ ℓ (fun a => if a = e.symm i then 1 else 0) := by
          intro i hi
          exact hℓnn _ ⟨basis_vec_mem_stdSimplex _, fun k hk => by
            dsimp only at hk; split_ifs at hk with heq
            · exact (e.symm.injective heq) ▸ hi
            · linarith⟩
        have hℓ_exp : ∀ y ∈ geom0 σ, ℓ y = ∑ i ∈ σ, y (e.symm i) * ℓ (fun a => if a = e.symm i then 1 else 0) := by
          intro y hy
          have hy_eq : y = ∑ i ∈ σ, y (e.symm i) • (fun a : O => if a = e.symm i then (1 : ℝ) else 0) := by
            ext a
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            by_cases hmem : e a ∈ σ
            · rw [Finset.sum_eq_single (e a)]
              · simp [e]
              · intro b _ hba; rw [if_neg (fun heq => hba (by rw [heq, Equiv.apply_symm_apply]))]
              · intro h; exact absurd hmem h
            · rw [Finset.sum_eq_zero]
              · exact le_antisymm (le_of_not_gt fun h => hmem (hy.2 (e a) (by simpa [e] using h))) (hy.1.1 a)
              · intro b hb; rw [if_neg (fun heq => hmem (by rw [heq, Equiv.apply_symm_apply]; exact hb))]
          conv_lhs => rw [hy_eq]
          simp only [map_sum, map_smul, smul_eq_mul]
        have heq : geom0 σ ∩ {x | ℓ x = 0} = geom0 τ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, geom0, τ, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hystd, hysupp⟩, hℓy⟩
            refine ⟨hystd, fun i hi => ⟨hysupp i hi, ?_⟩⟩
            rw [hℓ_exp y ⟨hystd, hysupp⟩] at hℓy
            have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
              mul_nonneg (hystd.1 _) (hℓ_vert k hk)).mp hℓy i (hysupp i hi)
            exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hi)
          · rintro ⟨hystd, hysupp⟩
            have hyσ : y ∈ geom0 σ := ⟨hystd, fun i hi => (hysupp i hi).1⟩
            refine ⟨hyσ, ?_⟩
            rw [hℓ_exp y hyσ]
            refine Finset.sum_eq_zero fun i hi => ?_
            by_cases hpos : 0 < y (e.symm i)
            · rw [(hysupp i hpos).2, mul_zero]
            · have hy0 : y (e.symm i) = 0 := le_antisymm (le_of_not_gt hpos) (hystd.1 _)
              rw [hy0, zero_mul]
        rw [heq] at hne ⊢
        obtain ⟨y, hy⟩ := hne
        obtain ⟨a, ha⟩ := stdSimplex_exists_pos hy.1
        have hτne : τ.Nonempty := ⟨e a, hy.2 (e a) (by simpa [e] using ha)⟩
        exact Finset.mem_image_of_mem _ ((hS0_simp σ hσ).2.1 τ (Finset.filter_subset _ _) hτne) }
  -- Build CellComplex DS from S
  let geomS (σ : Finset (Fin m)) : Set (O → ℝ) :=
    {y : O → ℝ | ∃ x : Fin m → ℝ, x ∈ stdSimplex ℝ (Fin m) ∧
      (∀ u, 0 < x u → u ∈ σ) ∧ ∀ a, y a = ∑ u, x u * ψ u a}
  have hgeomS_sub : ∀ σ1 ∈ S, ∀ σ2 ∈ S, geomS σ1 ⊆ geomS σ2 ↔ σ1 ⊆ σ2 := by
    intro σ1 hσ1 σ2 hσ2
    constructor
    · intro hsub u hu
      let eu : Fin m → ℝ := fun w => if w = u then 1 else 0
      have heu : ψ u ∈ geomS σ1 := ⟨eu, basis_vec_mem_stdSimplex u, fun w hw => by
        dsimp only [eu] at hw; split_ifs at hw with h
        · exact h ▸ hu
        · linarith, fun a => by simp [eu]⟩
      obtain ⟨x, hxstd, hxsupp, hxe⟩ := hsub heu
      have hxR : x ∈ R := ⟨hxstd, σ2, hσ2, hxsupp⟩
      have heuR : eu ∈ R := ⟨basis_vec_mem_stdSimplex u, σ1, hσ1, fun w hw => by
        dsimp only [eu] at hw; split_ifs at hw with h
        · exact h ▸ hu
        · linarith⟩
      have hΨ_same : hΨ ⟨x, hxR⟩ = hΨ ⟨eu, heuR⟩ := by
        apply Subtype.ext; ext a; rw [hΨeq ⟨x, hxR⟩ a, hΨeq ⟨eu, heuR⟩ a, ← hxe a]; simp [eu]
      have hx_eq : x = eu := congrArg Subtype.val (hΨbij.1 hΨ_same)
      exact hxsupp u (by rw [hx_eq]; simp [eu])
    · intro hsub y ⟨x, hxstd, hxsupp, hxe⟩
      exact ⟨x, hxstd, fun u hu => hsub (hxsupp u hu), hxe⟩
  -- For σ ∈ S, pick u ∈ σ minimizing pickIdx {ψ u}
  let pickS (σ : {s : Finset (Fin m) // s ∈ S}) : Fin m :=
    Classical.choose (Finset.exists_min_image σ.1 (fun u => pickIdx {ψ u}) (hS_simp σ.1 σ.2).1)
  have hpickS_mem : ∀ σ : {s : Finset (Fin m) // s ∈ S}, pickS σ ∈ σ.1 := fun σ =>
    (Classical.choose_spec (Finset.exists_min_image σ.1 (fun u => pickIdx {ψ u}) (hS_simp σ.1 σ.2).1)).1
  have hpickS_min : ∀ σ : {s : Finset (Fin m) // s ∈ S}, ∀ u ∈ σ.1, pickIdx {ψ (pickS σ)} ≤ pickIdx {ψ u} := fun σ =>
    (Classical.choose_spec (Finset.exists_min_image σ.1 (fun u => pickIdx {ψ u}) (hS_simp σ.1 σ.2).1)).2
  have hgeomS_pick : ∀ σ : {s : Finset (Fin m) // s ∈ S}, pickIdx (geomS σ.1) = pickIdx {ψ (pickS σ)} := by
    intro σ
    have hσ_std : ∀ y ∈ geomS σ.1, y ∈ stdSimplex ℝ O := by
      intro y ⟨x, hxstd, hxsupp, hxe⟩
      have hxR : x ∈ R := ⟨hxstd, σ.1, σ.2, hxsupp⟩
      have heq : (hΨ ⟨x, hxR⟩).1 = y := by ext a; rw [hΨeq ⟨x, hxR⟩ a, ← hxe a]
      rw [← heq]; exact (hΨ ⟨x, hxR⟩).2.1
    have hne : (geomS σ.1).Nonempty := by
      let u0 := pickS σ
      exact ⟨ψ u0, fun w => if w = u0 then 1 else 0, basis_vec_mem_stdSimplex u0, fun w hw => by
        dsimp only at hw; split_ifs at hw with h
        · exact h ▸ hpickS_mem σ
        · linarith, fun a => by simp⟩
    have hpm := pickIdx_mem_and_le hne hσ_std
    have hu0S : {pickS σ} ∈ S := (hS_simp σ.1 σ.2).2 {pickS σ}
      (Finset.singleton_subset_iff.mpr (hpickS_mem σ)) (Finset.singleton_nonempty _)
    have hpm0 := pickIdx_mem_and_le (Set.singleton_nonempty (ψ (pickS σ)))
      (fun y hy => hy ▸ (hψ_mem_B (pickS σ) hu0S).1)
    apply le_antisymm
    · refine hpm.2 (pickIdx {ψ (pickS σ)}) ?_
      obtain ⟨y, hy, hypos⟩ := hpm0.1
      rw [Set.mem_singleton_iff.mp hy] at hypos
      exact ⟨ψ (pickS σ), ⟨fun w => if w = pickS σ then 1 else 0, basis_vec_mem_stdSimplex _, fun w hw => by
        dsimp only at hw; split_ifs at hw with h
        · exact h ▸ hpickS_mem σ
        · linarith, fun a => by simp⟩, hypos⟩
    · obtain ⟨y, ⟨x, hxstd, hxsupp, hxe⟩, hypos⟩ := hpm.1
      rw [hxe] at hypos
      have hex : ∃ u ∈ σ.1, 0 < x u * ψ u (e.symm (pickIdx (geomS σ.1))) := by
        by_contra hall; push Not at hall
        have hle : ∑ u : Fin m, x u * ψ u (e.symm (pickIdx (geomS σ.1))) ≤ 0 := by
          refine Finset.sum_nonpos fun u _ => ?_
          by_cases hu : u ∈ σ.1
          · exact hall u hu
          · have hx0 : x u = 0 := le_antisymm (le_of_not_gt fun h => hu (hxsupp u h)) (hxstd.1 u)
            rw [hx0, zero_mul]
        linarith
      obtain ⟨u, huσ, hupos⟩ := hex
      have huS : {u} ∈ S := (hS_simp σ.1 σ.2).2 {u} (Finset.singleton_subset_iff.mpr huσ) (Finset.singleton_nonempty _)
      have hψpos : 0 < ψ u (e.symm (pickIdx (geomS σ.1))) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (hxstd.1 u) hle
        linarith
      have hle_u : pickIdx {ψ u} ≤ pickIdx (geomS σ.1) :=
        (pickIdx_mem_and_le (Set.singleton_nonempty (ψ u))
          (fun z hz => hz ▸ (hψ_mem_B u huS).1)).2 _ ⟨ψ u, Set.mem_singleton _, hψpos⟩
      exact le_trans (hpickS_min σ u huσ) hle_u
  -- Linear independence of {ψ u | u ∈ σ} for every σ ∈ S
  have hψ_li : ∀ σ ∈ S, LinearIndependent ℝ (fun u : σ => ψ u.1) := by
    intro σ hσ
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_c : ∑ u : σ, c u = 0 := by
      have h0 : ∑ a : O, (∑ u : σ, c u • ψ u.1) a = 0 := by rw [hc]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_comm] at h0
      have hterm : ∀ u : σ, ∑ a : O, c u * ψ u.1 a = c u := by
        intro u
        rw [← Finset.mul_sum]
        have huS : {u.1} ∈ S := (hS_simp σ hσ).2 {u.1} (Finset.singleton_subset_iff.mpr u.2) (Finset.singleton_nonempty _)
        rw [(hψ_mem_B u.1 huS).1.2, mul_one]
      simp_rw [hterm] at h0
      exact h0
    let pos : σ → ℝ := fun u => max (c u) 0
    let neg : σ → ℝ := fun u => max (-c u) 0
    have hpos_nn : ∀ u, 0 ≤ pos u := fun u => le_max_right _ _
    have hneg_nn : ∀ u, 0 ≤ neg u := fun u => le_max_right _ _
    have hc_eq : ∀ u, c u = pos u - neg u := by
      intro u; dsimp only [pos, neg]
      by_cases h : 0 ≤ c u
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    have hsum_eq : ∑ u : σ, pos u = ∑ u : σ, neg u := by
      have : ∑ u : σ, (pos u - neg u) = 0 := by simp_rw [← hc_eq]; exact hsum_c
      rw [Finset.sum_sub_distrib] at this; linarith
    let Tsum := ∑ u : σ, pos u
    have hTnn : 0 ≤ Tsum := Finset.sum_nonneg fun u _ => hpos_nn u
    rcases eq_or_lt_of_le hTnn with hT0 | hTpos
    · have hp0 : ∀ u : σ, pos u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hpos_nn v).mp hT0.symm u (Finset.mem_univ u)
      have hn0 : ∀ u : σ, neg u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hneg_nn v).mp (hsum_eq.symm.trans hT0.symm) u (Finset.mem_univ u)
      intro u; rw [hc_eq u, hp0 u, hn0 u, sub_zero]
    · let xp : Fin m → ℝ := fun w => if h : w ∈ σ then pos ⟨w, h⟩ / Tsum else 0
      let xm : Fin m → ℝ := fun w => if h : w ∈ σ then neg ⟨w, h⟩ / Tsum else 0
      have hxpR : xp ∈ R := by
        refine ⟨⟨fun w => by dsimp only [xp]; split_ifs with h; exact div_nonneg (hpos_nn _) hTpos.le; exact le_rfl, ?_⟩,
          σ, hσ, fun w hw => by dsimp only [xp] at hw; split_ifs at hw with h; exact h; linarith⟩
        have h1 : ∑ w : Fin m, xp w = ∑ u : σ, pos u / Tsum := by
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [xp, hw])]
          rw [← Finset.sum_attach σ (fun w => xp w)]
          exact Finset.sum_congr rfl fun u _ => by simp [xp, u.2]
        rw [h1, ← Finset.sum_div, div_self (ne_of_gt hTpos)]
      have hxmR : xm ∈ R := by
        refine ⟨⟨fun w => by dsimp only [xm]; split_ifs with h; exact div_nonneg (hneg_nn _) hTpos.le; exact le_rfl, ?_⟩,
          σ, hσ, fun w hw => by dsimp only [xm] at hw; split_ifs at hw with h; exact h; linarith⟩
        have h1 : ∑ w : Fin m, xm w = ∑ u : σ, neg u / Tsum := by
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [xm, hw])]
          rw [← Finset.sum_attach σ (fun w => xm w)]
          exact Finset.sum_congr rfl fun u _ => by simp [xm, u.2]
        rw [h1, ← Finset.sum_div, ← hsum_eq, div_self (ne_of_gt hTpos)]
      have hΨ_same : hΨ ⟨xp, hxpR⟩ = hΨ ⟨xm, hxmR⟩ := by
        apply Subtype.ext; ext a
        rw [hΨeq ⟨xp, hxpR⟩ a, hΨeq ⟨xm, hxmR⟩ a]
        have hdiff : (∑ w : Fin m, xp w * ψ w a) - (∑ w : Fin m, xm w * ψ w a) =
            (∑ u : σ, c u • ψ u.1) a / Tsum := by
          rw [← Finset.sum_sub_distrib, Finset.sum_apply, Finset.sum_div]
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [xp, xm, hw])]
          rw [← Finset.sum_attach σ (fun w => xp w * ψ w a - xm w * ψ w a)]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [xp, xm, u.2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, hc_eq u]
          ring
        rw [hc, Pi.zero_apply, zero_div] at hdiff
        linarith
      have hx_eq : xp = xm := congrArg Subtype.val (hΨbij.1 hΨ_same)
      intro u
      have h1 := congrFun hx_eq u.1
      simp only [xp, xm, u.2, ↓reduceDIte] at h1
      have h2 : pos u = neg u := (div_left_inj' (ne_of_gt hTpos)).mp h1
      rw [hc_eq u, h2, sub_self]
  let DS : CellComplex O :=
    { cells := S.image geomS
      nonempty := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨u0, hu0⟩ := (hS_simp σ hσ).1
        exact ⟨ψ u0, fun w => if w = u0 then 1 else 0, basis_vec_mem_stdSimplex u0, fun w hw => by
          dsimp only at hw; split_ifs at hw with h
          · exact h ▸ hu0
          · linarith, fun a => by simp⟩
      convex := by
        intro P hP
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hP
        intro y1 ⟨x1, hx1s, hx1p, hx1e⟩ y2 ⟨x2, hx2s, hx2p, hx2e⟩ a b ha hb hab
        refine ⟨a • x1 + b • x2, convex_stdSimplex ℝ (Fin m) hx1s hx2s ha hb hab, fun u hu => ?_, fun c => ?_⟩
        · by_contra hnu
          have h1 : x1 u = 0 := le_antisymm (le_of_not_gt fun h => hnu (hx1p u h)) (hx1s.1 u)
          have h2 : x2 u = 0 := le_antisymm (le_of_not_gt fun h => hnu (hx2p u h)) (hx2s.1 u)
          have : (a • x1 + b • x2) u = 0 := by simp [h1, h2]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1e c, hx2e c, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
      sub_facet := by
        intro P hP
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨a0, ha0⟩ := hψ0 σ hσ
        refine ⟨a0, fun y ⟨x, hxstd, hxsupp, hxe⟩ => ?_⟩
        have hxR : x ∈ R := ⟨hxstd, σ, hσ, hxsupp⟩
        have hy_eq : (hΨ ⟨x, hxR⟩).1 = y := by ext a; rw [hΨeq ⟨x, hxR⟩ a, ← hxe a]
        refine ⟨hy_eq ▸ (hΨ ⟨x, hxR⟩).2.1, ?_⟩
        rw [hxe a0]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ σ
        · rw [ha0 u hu, mul_zero]
        · have hx0 : x u = 0 := le_antisymm (le_of_not_gt fun h => hu (hxsupp u h)) (hxstd.1 u)
          rw [hx0, zero_mul]
      cover := by
        intro y hy ha
        obtain ⟨⟨x, hxstd, σ, hσ, hxsupp⟩, hxy⟩ := hΨbij.2 ⟨y, hy, ha⟩
        refine ⟨geomS σ, Finset.mem_image_of_mem _ hσ, x, hxstd, hxsupp, fun a => ?_⟩
        have hval : (hΨ ⟨x, hxstd, σ, hσ, hxsupp⟩).1 a = y a := congrFun (congrArg Subtype.val hxy) a
        rw [← hval, hΨeq]
      inter_closed := by
        intro P1 hP1 P2 hP2 hne
        obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hP1
        obtain ⟨σ2, hσ2, rfl⟩ := Finset.mem_image.mp hP2
        have heq : geomS σ1 ∩ geomS σ2 = geomS (σ1 ∩ σ2) := by
          ext y
          constructor
          · rintro ⟨⟨x1, hx1s, hx1p, hx1e⟩, ⟨x2, hx2s, hx2p, hx2e⟩⟩
            have hx1R : x1 ∈ R := ⟨hx1s, σ1, hσ1, hx1p⟩
            have hx2R : x2 ∈ R := ⟨hx2s, σ2, hσ2, hx2p⟩
            have hΨ_eq : hΨ ⟨x1, hx1R⟩ = hΨ ⟨x2, hx2R⟩ := by
              apply Subtype.ext; ext a; rw [hΨeq ⟨x1, hx1R⟩ a, hΨeq ⟨x2, hx2R⟩ a, ← hx1e a, ← hx2e a]
            have hx12 : x1 = x2 := congrArg Subtype.val (hΨbij.1 hΨ_eq)
            exact ⟨x1, hx1s, fun u hu => Finset.mem_inter.mpr ⟨hx1p u hu, hx2p u (hx12 ▸ hu)⟩, hx1e⟩
          · rintro ⟨x, hxs, hxp, hxe⟩
            exact ⟨⟨x, hxs, fun u hu => (Finset.mem_inter.mp (hxp u hu)).1, hxe⟩,
              ⟨x, hxs, fun u hu => (Finset.mem_inter.mp (hxp u hu)).2, hxe⟩⟩
        rw [heq] at hne ⊢
        obtain ⟨y, x, hxs, hxp, _⟩ := hne
        obtain ⟨u, hu⟩ := stdSimplex_exists_pos hxs
        exact Finset.mem_image_of_mem _ ((hS_simp σ1 hσ1).2 _ Finset.inter_subset_left ⟨u, hxp u hu⟩)
      face_closed := by
        intro P hP ℓ hℓnn hne
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
        let τ := σ.filter fun u => ℓ (ψ u) = 0
        have hℓ_vert : ∀ u ∈ σ, 0 ≤ ℓ (ψ u) := by
          intro u hu
          exact hℓnn (ψ u) ⟨fun w => if w = u then 1 else 0, basis_vec_mem_stdSimplex u, fun w hw => by
            dsimp only at hw; split_ifs at hw with h
            · exact h ▸ hu
            · linarith, fun a => by simp⟩
        have hℓ_exp : ∀ y, ∀ x : Fin m → ℝ, (∀ a, y a = ∑ u, x u * ψ u a) → ℓ y = ∑ u, x u * ℓ (ψ u) := by
          intro y x hxe
          have hy_eq : y = ∑ u : Fin m, x u • ψ u := by
            ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxe a]
          rw [hy_eq, map_sum]; refine Finset.sum_congr rfl fun u _ => by simp
        have heq : geomS σ ∩ {y | ℓ y = 0} = geomS τ := by
          ext y
          constructor
          · rintro ⟨⟨x, hxs, hxp, hxe⟩, hℓy⟩
            refine ⟨x, hxs, fun u hu => Finset.mem_filter.mpr ⟨hxp u hu, ?_⟩, hxe⟩
            change ℓ y = 0 at hℓy
            rw [hℓ_exp y x hxe] at hℓy
            have hsum_σ : ∑ u ∈ σ, x u * ℓ (ψ u) = 0 := by
              rw [← hℓy]
              refine Finset.sum_subset (Finset.subset_univ σ) fun w _ hw => ?_
              have hx0 : x w = 0 := le_antisymm (le_of_not_gt fun h => hw (hxp w h)) (hxs.1 w)
              rw [hx0, zero_mul]
            have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
              mul_nonneg (hxs.1 w) (hℓ_vert w hw)).mp hsum_σ u (hxp u hu)
            exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hu)
          · rintro ⟨x, hxs, hxp, hxe⟩
            refine ⟨⟨x, hxs, fun u hu => (Finset.mem_filter.mp (hxp u hu)).1, hxe⟩, ?_⟩
            change ℓ y = 0
            rw [hℓ_exp y x hxe]
            refine Finset.sum_eq_zero fun u _ => ?_
            by_cases hpos : 0 < x u
            · rw [(Finset.mem_filter.mp (hxp u hpos)).2, mul_zero]
            · have hx0 : x u = 0 := le_antisymm (le_of_not_gt hpos) (hxs.1 u)
              rw [hx0, zero_mul]
        rw [heq] at hne ⊢
        obtain ⟨y, x, hxs, hxp, _⟩ := hne
        obtain ⟨u, hu⟩ := stdSimplex_exists_pos hxs
        exact Finset.mem_image_of_mem _ ((hS_simp σ hσ).2 τ (Finset.filter_subset _ _) ⟨u, hxp u hu⟩) }
  -- Build finite set L of linear functionals defining both C0 and DS
  let coordFunc (a : O) : (O → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
  let dualFuncs (σ : Finset (Fin m)) : Finset ((O → ℝ) →ₗ[ℝ] ℝ) :=
    if h : σ ∈ S then
      let b := Module.Basis.sumExtend (hψ_li σ h)
      letI : Fintype (↥σ ⊕ Module.Basis.sumExtendIndex (hψ_li σ h)) := FiniteDimensional.fintypeBasisIndex b
      Finset.univ.image fun k => b.coord k
    else ∅
  let L : Finset ((O → ℝ) →ₗ[ℝ] ℝ) :=
    (Finset.univ.image coordFunc) ∪ S.biUnion dualFuncs
  have hdef_C0 : ∀ P ∈ C0.cells, DefinableBy L P := by
    intro P hP
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
    let L0 := (Finset.univ.filter fun a : O => e a ∉ σ).image coordFunc
    refine ⟨L0, ∅, ∅, ?_, Finset.empty_subset _, Finset.empty_subset _, ?_⟩
    · intro h hh
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · ext y
      simp only [geom0, L0, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, false_implies, implies_true, and_true]
      constructor
      · intro hy
        have hlt : σ.card < (Finset.univ : Finset (Fin (n + 2))).card := by
          have := (Finset.mem_filter.mp hσ).2.2; simp; omega
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨⟨hy.1, e.symm i0, le_antisymm (le_of_not_gt fun h => hi0 (hy.2 i0 h)) (hy.1.1 _)⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        change y a = 0
        exact le_antisymm (le_of_not_gt fun h => ha (hy.2 (e a) (by simpa [e] using h))) (hy.1.1 a)
      · rintro ⟨⟨hystd, _⟩, h0⟩
        refine ⟨hystd, fun i hi => ?_⟩
        by_contra hni
        have hz : y (e.symm i) = 0 := h0 _ ⟨e.symm i, by simpa [e] using hni, rfl⟩
        linarith
  have hdef_DS : ∀ P ∈ DS.cells, DefinableBy L P := by
    intro P hP
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hP
    let b := Module.Basis.sumExtend (hψ_li σ hσ)
    have hfin_sum : Finite (↥σ ⊕ Module.Basis.sumExtendIndex (hψ_li σ hσ)) :=
      (FiniteDimensional.fintypeBasisIndex b).finite
    have hfin_idx : Finite (Module.Basis.sumExtendIndex (hψ_li σ hσ)) :=
      Finite.of_injective (Sum.inr : Module.Basis.sumExtendIndex (hψ_li σ hσ) → ↥σ ⊕ _) Sum.inr_injective
    letI : Fintype (Module.Basis.sumExtendIndex (hψ_li σ hσ)) := Fintype.ofFinite _
    have hb_inl : ∀ u : ↥σ, b (inl u) = ψ u.1 := by
      intro u
      dsimp only [b]
      unfold Module.Basis.sumExtend
      rw [Module.Basis.reindex_apply, Module.Basis.coe_extend]
      change (Equiv.Set.sumDiffSubset ((hψ_li σ hσ).linearIndepOn_id.subset_extend (Set.subset_univ _))
        (Sum.inl (Equiv.ofInjective (fun u : ↥σ => ψ u.1) (hψ_li σ hσ).injective u))).1 = ψ u.1
      rw [Equiv.Set.sumDiffSubset_apply_inl]
      rfl
    let L0 := (Finset.univ : Finset (Module.Basis.sumExtendIndex (hψ_li σ hσ))).image fun k => b.coord (inr k)
    let Lp := (Finset.univ : Finset ↥σ).image fun u => b.coord (inl u)
    have hcoord_in_L : ∀ idx, b.coord idx ∈ L := by
      intro idx
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hσ, ?_⟩)
      dsimp only [dualFuncs]
      rw [dif_pos hσ]
      exact Finset.mem_image_of_mem _ (@Finset.mem_univ _ (FiniteDimensional.fintypeBasisIndex b) idx)
    refine ⟨L0, Lp, ∅, ?_, ?_, Finset.empty_subset _, ?_⟩
    · intro h hh; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh; exact hcoord_in_L (inr k)
    · intro h hh; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hh; exact hcoord_in_L (inl u)
    · ext y
      simp only [geomS, L0, Lp, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, false_implies, implies_true, and_true]
      constructor
      · rintro ⟨x, hxstd, hxsupp, hxe⟩
        have hxR : x ∈ R := ⟨hxstd, σ, hσ, hxsupp⟩
        have hy_eq : y = ∑ u : ↥σ, x u.1 • b (inl u) := by
          ext a
          rw [hxe a, Finset.sum_apply]
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by
            have hx0 : x w = 0 := le_antisymm (le_of_not_gt fun h => hw (hxsupp w h)) (hxstd.1 w)
            rw [hx0, zero_mul])]
          rw [← Finset.sum_attach σ (fun w => x w * ψ w a)]
          refine Finset.sum_congr rfl fun u _ => by simp [hb_inl u]
        have hyB : y ∈ B := by
          have : (hΨ ⟨x, hxR⟩).1 = y := by ext a; rw [hΨeq ⟨x, hxR⟩ a, ← hxe a]
          rw [← this]; exact (hΨ ⟨x, hxR⟩).2
        refine ⟨hyB, ?_, ?_⟩
        · rintro _ ⟨k, rfl⟩
          rw [hy_eq, map_sum]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by simp), smul_zero]
        · rintro _ ⟨u, rfl⟩
          rw [hy_eq, map_sum, Finset.sum_eq_single u]
          · rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
            exact hxstd.1 u.1
          · intro v _ hvu
            rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by intro h; exact hvu (Sum.inl.inj h).symm), smul_zero]
          · intro h; exact absurd (Finset.mem_univ u) h
      · rintro ⟨⟨hystd, _⟩, h0, hp⟩
        have hy_repr : y = ∑ u : ↥σ, b.coord (inl u) y • ψ u.1 := by
          have hsum := b.sum_repr y
          rw [Fintype.sum_sum_type] at hsum
          have hright : ∑ k : Module.Basis.sumExtendIndex (hψ_li σ hσ), b.repr y (inr k) • b (inr k) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk0 : b.coord (inr k) y = 0 := h0 _ ⟨k, rfl⟩
            change b.coord (inr k) y • b (inr k) = 0
            rw [hk0, zero_smul]
          rw [hright, add_zero] at hsum
          conv_lhs => rw [← hsum]
          refine Finset.sum_congr rfl fun u _ => by rw [hb_inl u]; rfl
        have hsum_one : ∑ u : ↥σ, b.coord (inl u) y = 1 := by
          have h1 : ∑ a : O, y a = 1 := hystd.2
          rw [hy_repr] at h1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
          rw [Finset.sum_comm] at h1
          have hterm : ∀ u : ↥σ, ∑ a : O, b.coord (inl u) y * ψ u.1 a = b.coord (inl u) y := by
            intro u; rw [← Finset.mul_sum]
            have huS : {u.1} ∈ S := (hS_simp σ hσ).2 {u.1} (Finset.singleton_subset_iff.mpr u.2) (Finset.singleton_nonempty _)
            rw [(hψ_mem_B u.1 huS).1.2, mul_one]
          simp_rw [hterm] at h1
          exact h1
        let x : Fin m → ℝ := fun w => if h : w ∈ σ then b.coord (inl ⟨w, h⟩) y else 0
        refine ⟨x, ⟨fun w => by
          dsimp only [x]; split_ifs with hw
          · exact hp _ ⟨⟨w, hw⟩, rfl⟩
          · exact le_rfl, ?_⟩, fun w hw => by
          dsimp only [x] at hw; split_ifs at hw with h; exact h; linarith, fun a => ?_⟩
        · rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [x, hw])]
          rw [← Finset.sum_attach σ (fun w => x w)]
          simpa [x] using hsum_one
        · conv_lhs => rw [hy_repr]
          rw [Finset.sum_apply]
          rw [← Finset.sum_subset (Finset.subset_univ σ) (fun w _ hw => by simp [x, hw])]
          rw [← Finset.sum_attach σ (fun w => x w * ψ w a)]
          refine Finset.sum_congr rfl fun u _ => by simp [x, u.2]
  -- Slice both C0 and DS by L.toList!
  let hs := L.toList
  have hhs_mem : ∀ h ∈ hs, h ∈ L := fun h hh => Finset.mem_toList.mp hh
  let C0' := sliceList C0 hs
  let DS' := sliceList DS hs
  have hcells_eq : C0'.cells = DS'.cells := by
    refine cells_eq_of_sliced L C0' DS'
      (sliceList_definable L hs hhs_mem C0 hdef_C0)
      (sliceList_definable L hs hhs_mem DS hdef_DS)
      (fun P hP h hh => sliceList_not_cut hs C0 h (Or.inl (Finset.mem_toList.mpr hh)) P hP)
      (fun P hP h hh => sliceList_not_cut hs DS h (Or.inl (Finset.mem_toList.mpr hh)) P hP)
  -- Now chain ALL QType equivalences!
  have h1 : Q (n + 2) S0 f0 ↔ QType Q S0 f0 := (QType_iff_Q hW_dc hQ S0 f0 hS0_simp).symm
  have h2 : QType Q S0 f0 ↔ QType Q (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0}))
      (fun σ => f0 (σ.1.min' (hS0_simp σ.1 σ.2).1)) :=
    barycentric_subdiv_Q hW_dc hQ S0 f0 hS0_simp (fun σ => σ.1.min' (hS0_simp σ.1 σ.2).1)
      (fun σ => Finset.min'_mem _ _)
  let emb0 : {s : Finset (Fin (n + 2)) // s ∈ S0} ↪ {P : Set (O → ℝ) // P ∈ C0.cells} :=
    ⟨fun σ => ⟨geom0 σ.1, Finset.mem_image_of_mem _ σ.2⟩, fun a b hab =>
      have hsub := congrArg Subtype.val hab
      Subtype.ext (Finset.Subset.antisymm
        ((hgeom0_sub a.1 a.2 b.1 b.2).mp hsub.subset)
        ((hgeom0_sub b.1 b.2 a.1 a.2).mp hsub.symm.subset))⟩
  have hemb0_img : (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0})).image (image emb0) =
      orderComplex (α := {P : Set (O → ℝ) // P ∈ C0.cells}) := by
    ext s; simp only [Finset.mem_image, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨htne.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rcases htcmp a ha b hb with hle | hge
      · exact Or.inl ((hgeom0_sub a.1 a.2 b.1 b.2).mpr hle)
      · exact Or.inr ((hgeom0_sub b.1 b.2 a.1 a.2).mpr hge)
    · rintro ⟨hsne, hscmp⟩
      let t := univ.filter fun σ : {s : Finset (Fin (n + 2)) // s ∈ S0} => emb0 σ ∈ s
      have htsurj : ∀ P : {P : Set (O → ℝ) // P ∈ C0.cells}, ∃ σ, emb0 σ = P := by
        intro P; obtain ⟨σ, hσ, hPeq⟩ := Finset.mem_image.mp P.2
        exact ⟨⟨σ, hσ⟩, Subtype.ext hPeq⟩
      have ht_eq : t.image emb0 = s := by
        ext P; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨σ, hσ, rfl⟩; exact hσ
        · intro hP; obtain ⟨σ, rfl⟩ := htsurj P; exact ⟨σ, hP, rfl⟩
      have htne : t.Nonempty := by
        obtain ⟨P, hP⟩ := hsne; rw [← ht_eq] at hP
        obtain ⟨σ, hσ, _⟩ := Finset.mem_image.mp hP; exact ⟨σ, hσ⟩
      refine ⟨t, ⟨htne, fun a ha b hb => ?_⟩, ht_eq⟩
      rcases hscmp (emb0 a) (Finset.mem_filter.mp ha).2 (emb0 b) (Finset.mem_filter.mp hb).2 with hle | hge
      · exact Or.inl ((hgeom0_sub a.1 a.2 b.1 b.2).mp hle)
      · exact Or.inr ((hgeom0_sub b.1 b.2 a.1 a.2).mp hge)
  have hOC0_simp : IsSimpMap W (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0}))
      (fun σ => f0 (σ.1.min' (hS0_simp σ.1 σ.2).1)) := by
    intro s hs
    rw [mem_orderComplex] at hs
    refine ⟨hs.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩, ?_⟩
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs.1
    refine hW_dc _ (hS0_simp xmax.1 xmax.2).2.2 _ ?_ (hs.1.image _)
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxsub : x.1 ⊆ xmax.1 := by
      rcases hs.2 x hx xmax hxmax with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
    exact Finset.mem_image_of_mem f0 (hxsub (Finset.min'_mem _ _))
  have h3 : QType Q (orderComplex (α := {s : Finset (Fin (n + 2)) // s ∈ S0}))
      (fun σ => f0 (σ.1.min' (hS0_simp σ.1 σ.2).1)) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0.cells})) (fun P => Fcell P.1) := by
    rw [← hemb0_img]
    exact QType_of_inj hW_dc hQ emb0 _ _ _ hOC0_simp
      (fun σ => by change f0 (pickIdx (geom0 σ.1)) = _; rw [hgeom0_pick σ])
  have h4 : QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})) (fun P => Fcell P.1) :=
    sliceList_Q hQ Fcell hFcell hs C0
  -- Transfer from C0' to DS' via hcells_eq
  let embEq : {P : Set (O → ℝ) // P ∈ C0'.cells} ↪ {P : Set (O → ℝ) // P ∈ DS'.cells} :=
    ⟨fun P => ⟨P.1, by rw [← hcells_eq]; exact P.2⟩, fun a b h =>
      Subtype.ext (congrArg (Subtype.val : {P : Set (O → ℝ) // P ∈ DS'.cells} → Set (O → ℝ)) h)⟩
  have hOC_C0'_simp : IsSimpMap W (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})) (fun P => Fcell P.1) := by
    intro s hs
    rw [mem_orderComplex] at hs
    refine ⟨hs.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩, ?_⟩
    let score (x : {P : Set (O → ℝ) // P ∈ C0'.cells}) : ℕ := (s.filter fun y => y.1 ⊆ x.1).card
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s score hs.1
    have hall_sub : ∀ y ∈ s, y.1 ⊆ xmax.1 := by
      intro y hy
      rcases hs.2 y hy xmax hxmax with hle | hge
      · exact hle
      · by_contra hnot
        have hsub : s.filter (fun z => z.1 ⊆ xmax.1) ⊂ s.filter (fun z => z.1 ⊆ y.1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hge⟩, fun heq => ?_⟩
          have : y ∈ s.filter (fun z => z.1 ⊆ xmax.1) := heq ▸ Finset.mem_filter.mpr ⟨hy, subset_rfl⟩
          exact hnot (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hsub
        have := hmax y hy; dsimp only [score] at this; omega
    obtain ⟨a0, ha0⟩ := C0'.sub_facet xmax.1 xmax.2
    have hfacW : (univ.erase a0).image f0_O ∈ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_er : (univ.erase a0).card = n + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega
      refine ⟨(Finset.card_pos.mp (by omega)).image _, Finset.card_image_le.trans (by omega), fun a b ha hb => ?_⟩
      obtain ⟨o1, _, ho1⟩ := Finset.mem_image.mp ha; obtain ⟨o2, _, ho2⟩ := Finset.mem_image.mp hb
      cases o1 <;> cases o2 <;> simp [f0_O] at ho1 ho2; rw [← ho1, ← ho2]
    refine hW_dc _ hfacW _ ?_ (hs.1.image _)
    intro v hv; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact hFcell y.1 a0 (C0'.nonempty y.1 y.2) ((hall_sub y hy).trans ha0)
  have hembEq_img : (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})).image (image embEq) =
      orderComplex (α := {P : Set (O → ℝ) // P ∈ DS'.cells}) := by
    ext s; simp only [Finset.mem_image, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨htne.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact htcmp a ha b hb
    · rintro ⟨hsne, hscmp⟩
      let t := univ.filter fun P : {P : Set (O → ℝ) // P ∈ C0'.cells} => embEq P ∈ s
      have ht_eq : t.image embEq = s := by
        ext P; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, heq⟩ => heq ▸ ha, fun hP => ⟨⟨P.1, hcells_eq.symm ▸ P.2⟩, hP, rfl⟩⟩
      have htne : t.Nonempty := by
        obtain ⟨P, hP⟩ := hsne; rw [← ht_eq] at hP
        obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hP; exact ⟨a, ha⟩
      exact ⟨t, ⟨htne, fun a ha b hb => hscmp (embEq a) (Finset.mem_filter.mp ha).2 (embEq b) (Finset.mem_filter.mp hb).2⟩, ht_eq⟩
  have h5 : QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ C0'.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS'.cells})) (fun P => Fcell P.1) := by
    rw [← hembEq_img]
    exact QType_of_inj hW_dc hQ embEq _ _ _ hOC_C0'_simp (fun _ => rfl)
  have h6 : QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS.cells})) (fun P => Fcell P.1) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS'.cells})) (fun P => Fcell P.1) :=
    sliceList_Q hQ Fcell hFcell hs DS
  let embS : {s : Finset (Fin m) // s ∈ S} ↪ {P : Set (O → ℝ) // P ∈ DS.cells} :=
    ⟨fun σ => ⟨geomS σ.1, Finset.mem_image_of_mem _ σ.2⟩, fun a b hab =>
      have hsub := congrArg Subtype.val hab
      Subtype.ext (Finset.Subset.antisymm
        ((hgeomS_sub a.1 a.2 b.1 b.2).mp hsub.subset)
        ((hgeomS_sub b.1 b.2 a.1 a.2).mp hsub.symm.subset))⟩
  have hembS_img : (orderComplex (α := {s : Finset (Fin m) // s ∈ S})).image (image embS) =
      orderComplex (α := {P : Set (O → ℝ) // P ∈ DS.cells}) := by
    ext s; simp only [Finset.mem_image, orderComplex, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htne, htcmp⟩, rfl⟩
      refine ⟨htne.image _, fun x hx y hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rcases htcmp a ha b hb with hle | hge
      · exact Or.inl ((hgeomS_sub a.1 a.2 b.1 b.2).mpr hle)
      · exact Or.inr ((hgeomS_sub b.1 b.2 a.1 a.2).mpr hge)
    · rintro ⟨hsne, hscmp⟩
      let t := univ.filter fun σ : {s : Finset (Fin m) // s ∈ S} => embS σ ∈ s
      have htsurj : ∀ P : {P : Set (O → ℝ) // P ∈ DS.cells}, ∃ σ, embS σ = P := by
        intro P; obtain ⟨σ, hσ, hPeq⟩ := Finset.mem_image.mp P.2
        exact ⟨⟨σ, hσ⟩, Subtype.ext hPeq⟩
      have ht_eq : t.image embS = s := by
        ext P; simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨σ, hσ, rfl⟩; exact hσ
        · intro hP; obtain ⟨σ, rfl⟩ := htsurj P; exact ⟨σ, hP, rfl⟩
      have htne : t.Nonempty := by
        obtain ⟨P, hP⟩ := hsne; rw [← ht_eq] at hP
        obtain ⟨σ, hσ, _⟩ := Finset.mem_image.mp hP; exact ⟨σ, hσ⟩
      refine ⟨t, ⟨htne, fun a ha b hb => ?_⟩, ht_eq⟩
      rcases hscmp (embS a) (Finset.mem_filter.mp ha).2 (embS b) (Finset.mem_filter.mp hb).2 with hle | hge
      · exact Or.inl ((hgeomS_sub a.1 a.2 b.1 b.2).mp hle)
      · exact Or.inr ((hgeomS_sub b.1 b.2 a.1 a.2).mp hge)
  have hOCS_simp : IsSimpMap W (orderComplex (α := {s : Finset (Fin m) // s ∈ S})) (fun σ => f1 (pickS σ)) := by
    intro s hs
    rw [mem_orderComplex] at hs
    refine ⟨hs.1, fun t hts ht => mem_orderComplex.mpr ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩, ?_⟩
    obtain ⟨xmax, hxmax, hmax⟩ := Finset.exists_max_image s (fun x => x.1.card) hs.1
    refine hW_dc _ (hSf1_simp xmax.1 xmax.2).2.2 _ ?_ (hs.1.image _)
    intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxsub : x.1 ⊆ xmax.1 := by
      rcases hs.2 x hx xmax hxmax with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmax x hx)).symm.subset
    exact Finset.mem_image_of_mem f1 (hxsub (hpickS_mem x))
  have h7 : QType Q (orderComplex (α := {s : Finset (Fin m) // s ∈ S})) (fun σ => f1 (pickS σ)) ↔
      QType Q (orderComplex (α := {P : Set (O → ℝ) // P ∈ DS.cells})) (fun P => Fcell P.1) := by
    rw [← hembS_img]
    exact QType_of_inj hW_dc hQ embS _ _ _ hOCS_simp
      (fun σ => by change f0 (pickIdx (geomS σ.1)) = f0 (pickIdx {ψ (pickS σ)}); rw [hgeomS_pick σ])
  have h8 : QType Q S f1 ↔ QType Q (orderComplex (α := {s : Finset (Fin m) // s ∈ S})) (fun σ => f1 (pickS σ)) :=
    barycentric_subdiv_Q hW_dc hQ S f1 hSf1_simp pickS hpickS_mem
  have h9 : QType Q S f1 ↔ Q m S f1 := QType_iff_Q hW_dc hQ S f1 hSf1_simp
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.symm.trans (h7.symm.trans (h8.symm.trans h9)))))))

end GeometricBridgeAndHomotopy

section Kit

open Classical

private def Simp {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def EC {Z : Type} (C C' : Finset (Finset Z)) : Prop :=
  Simp C ∧ ∃ σ τ, σ ∈ C ∧ τ ∈ C ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 ∧ (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) ∧
    C' = (C.erase σ).erase τ

private abbrev Red {Z : Type} : Finset (Finset Z) → Finset (Finset Z) → Prop := Relation.ReflTransGen EC

private lemma simp_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : Simp C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Simp ((C.erase σ).erase τ) := by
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

private lemma EC.simp {Z : Type} {C C' : Finset (Finset Z)} (h : EC C C') : Simp C' := by
  obtain ⟨hC, σ, τ, _, _, h3, _, h5, rfl⟩ := h
  exact simp_collapse hC h3 h5

private lemma EC.sub {Z : Type} {C C' : Finset (Finset Z)} (h : EC C C') : C' ⊆ C := by
  obtain ⟨hC, σ, τ, _, _, h3, _, h5, rfl⟩ := h
  exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

private lemma Red.sub {Z : Type} {C C' : Finset (Finset Z)} (h : Red C C') : C' ⊆ C := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ h ih => exact h.sub.trans ih

private lemma batch_collapse {Z : Type}
    :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → Simp C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      Red C (C \ (S ∪ S.image (insert x))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    have h0 : C \ (∅ ∪ (∅ : Finset (Finset Z)).image (insert x)) = C := by simp
    rw [h0]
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
    have hstep : Red C ((C.erase σ).erase τ) := Relation.ReflTransGen.single ⟨hC, σ, τ, hσC, hτC, hτσ, hcard, hfree, rfl⟩
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : Simp C' := simp_collapse hC hτσ hfree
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

/-- Removing an upward closed family `R` with a toggling vertex `x (κ s)`. -/
private lemma matching {A ι : Type} [PartialOrder ι]
    (κ : Finset A → ι) (x : ι → A) :
    ∀ (n : ℕ) (Z R : Finset (Finset A)), R.card ≤ n → Simp Z → R ⊆ Z →
      (∀ s ∈ R, ∀ s' ∈ Z, s ⊂ s' → s' ∈ R ∧ κ s' ≤ κ s) →
      (∀ s ∈ R, insert (x (κ s)) s ∈ R ∧ κ (insert (x (κ s)) s) = κ s) →
      (∀ s ∈ R, s.erase (x (κ s)) ∈ R ∧ κ (s.erase (x (κ s))) = κ s) →
      Red Z (Z \ R) := by
  intro n
  induction n with
  | zero =>
    intro Z R hR _ _ _ _ _
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; rw [Finset.sdiff_empty]
  | succ n ih =>
    intro Z R hR hZ hRZ hup hins hers
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · rw [Finset.sdiff_empty]
    obtain ⟨k, hk⟩ := (R.image κ).exists_minimal (hRne.image κ)
    obtain ⟨s0, hs0R, hs0k⟩ := Finset.mem_image.mp hk.1
    have hmin : ∀ s ∈ R, κ s ≤ k → κ s = k := fun s hs h =>
      le_antisymm h (hk.2 (Finset.mem_image_of_mem κ hs) h)
    let S := R.filter fun s => κ s = k ∧ x k ∉ s
    let Rk := R.filter fun s => κ s = k
    have hSmem : ∀ s, s ∈ S ↔ s ∈ R ∧ κ s = k ∧ x k ∉ s := fun s => Finset.mem_filter
    have hRkmem : ∀ s, s ∈ Rk ↔ s ∈ R ∧ κ s = k := fun s => Finset.mem_filter
    have hset : S ∪ S.image (insert (x k)) = Rk := by
      ext s
      rw [Finset.mem_union, Finset.mem_image, hRkmem]
      constructor
      · rintro (h | ⟨t, ht, rfl⟩)
        · exact ⟨((hSmem s).mp h).1, ((hSmem s).mp h).2.1⟩
        · obtain ⟨h1, h2, _⟩ := (hSmem t).mp ht
          have := hins t h1; rw [h2] at this; exact this
      · rintro ⟨h1, h2⟩
        by_cases hx : x k ∈ s
        · right
          have := hers s h1; rw [h2] at this
          exact ⟨s.erase (x k), (hSmem _).mpr ⟨this.1, this.2, Finset.notMem_erase _ _⟩, Finset.insert_erase hx⟩
        · exact Or.inl ((hSmem s).mpr ⟨h1, h2, hx⟩)
    have hupk : ∀ s ∈ Rk, ∀ s' ∈ Z, s ⊂ s' → s' ∈ Rk := by
      intro s hs s' hs' hss
      obtain ⟨h1, h2⟩ := (hRkmem s).mp hs
      obtain ⟨h3, h4⟩ := hup s h1 s' hs' hss
      exact (hRkmem s').mpr ⟨h3, hmin s' h3 (h2 ▸ h4)⟩
    have hb := batch_collapse S.card Z S (x k) rfl hZ (fun s hs => hRZ ((hSmem s).mp hs).1)
      (by
        intro τ hτ
        obtain ⟨h1, h2, h3⟩ := (hSmem τ).mp hτ
        have h4 := hins τ h1; rw [h2] at h4
        exact ⟨h3, hRZ h4.1, fun h => ((hSmem _).mp h).2.2 (Finset.mem_insert_self _ _)⟩)
      (by
        intro τ hτ ρ hρ hτρ
        have hτk : τ ∈ Rk := by rw [← hset]; exact Finset.mem_union_left _ hτ
        have := hupk τ hτk ρ hρ hτρ
        rw [← hset] at this; exact Finset.mem_union.mp this)
    rw [hset] at hb
    have hRkR : Rk ⊆ R := Finset.filter_subset _ _
    have hs0Rk : s0 ∈ Rk := (hRkmem s0).mpr ⟨hs0R, hs0k⟩
    have hcard : (R \ Rk).card ≤ n := by
      have h1 : (R \ Rk).card < R.card := Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hs0R)).2 hs0Rk⟩
      omega
    have hrec := ih (Z \ Rk) (R \ Rk) hcard
      (by
        intro s hs
        obtain ⟨hsZ, hsk⟩ := Finset.mem_sdiff.mp hs
        refine ⟨(hZ s hsZ).1, fun t hts ht => Finset.mem_sdiff.mpr ⟨(hZ s hsZ).2 t hts ht, fun htk => hsk ?_⟩⟩
        rcases eq_or_ssubset_of_subset hts with rfl | hss
        · exact htk
        · exact hupk t htk s hsZ hss)
      (Finset.sdiff_subset_sdiff hRZ (Finset.Subset.refl _))
      (by
        intro s hs s' hs' hss
        obtain ⟨h1, h2⟩ := hup s (Finset.mem_sdiff.mp hs).1 s' (Finset.mem_sdiff.mp hs').1 hss
        exact ⟨Finset.mem_sdiff.mpr ⟨h1, (Finset.mem_sdiff.mp hs').2⟩, h2⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hins s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hers s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
    have hfin : (Z \ Rk) \ (R \ Rk) = Z \ R := by
      ext s; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hRkR h)⟩, fun h => h2 h.1⟩
    rw [hfin] at hrec
    exact hb.trans hrec

/-- The two closure properties of the class `P`. -/
private lemma matchRed {A ι : Type} [inst : DecidableEq A] [PartialOrder ι] {Z B : Finset (Finset A)}
    (hZ : Simp Z) (hB : Simp B) (hBZ : B ⊆ Z)
    (κ : Finset A → ι) (x : ι → A) (hmono : ∀ s s', s ⊆ s' → κ s' ≤ κ s)
    (hins : ∀ s ∈ Z, s ∉ B → insert (x (κ s)) s ∈ Z ∧ κ (insert (x (κ s)) s) = κ s)
    (hers : ∀ s ∈ Z, s ∉ B → (s.erase (x (κ s))).Nonempty ∧ s.erase (x (κ s)) ∉ B ∧
      κ (s.erase (x (κ s))) = κ s) : Red Z B := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  have h := matching κ x _ Z (Z \ B) le_rfl hZ Finset.sdiff_subset
    (fun s hs s' hs' hss => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      exact ⟨Finset.mem_sdiff.mpr ⟨hs', fun h => h2 ((hB s' h).2 s hss.subset (hZ s h1).1)⟩, hmono _ _ hss.subset⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨h3, h4⟩ := hins s h1 h2
      exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hB _ h).2 s (Finset.subset_insert _ _) (hZ s h1).1)⟩, h4⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨h3, h4, h5⟩ := hers s h1 h2
      exact ⟨Finset.mem_sdiff.mpr ⟨(hZ s h1).2 _ (Finset.erase_subset _ _) h3, h4⟩, h5⟩)
  rwa [Finset.sdiff_sdiff_eq_self hBZ] at h

private lemma EC_mk {Z : Type} [inst : DecidableEq Z] {C C' : Finset (Finset Z)} (hC : Simp C) (σ τ : Finset Z) (h1 : σ ∈ C) (h2 : τ ∈ C)
    (h3 : τ ⊂ σ) (h4 : σ.card = τ.card + 1) (h5 : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) (h6 : ∀ s, s ∈ C' ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C) : EC C C' := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  refine ⟨hC, σ, τ, h1, h2, h3, h4, h5, ?_⟩
  ext s
  rw [Finset.mem_erase, Finset.mem_erase, h6]

private lemma EC_mem {Z : Type} {C D : Finset (Finset Z)} {σ τ : Finset Z} (h : D = (C.erase σ).erase τ) :
    ∀ s, s ∈ D ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C := by
  intro s; rw [h, Finset.mem_erase, Finset.mem_erase]

/-! ### Part 2: images of complexes under vertex maps -/

private noncomputable def Img {V Z : Type} [Fintype Z] (a : V → Z) (C : Finset (Finset V)) : Finset (Finset Z) :=
  univ.filter fun s => ∃ w ∈ C, ∀ y, y ∈ s ↔ ∃ v ∈ w, a v = y

private lemma mem_Img {V Z : Type} [Fintype Z] {a : V → Z} {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img a C ↔ ∃ w ∈ C, ∀ y, y ∈ s ↔ ∃ v ∈ w, a v = y := by
  simp [Img]

private lemma image_mem_Img {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} {C : Finset (Finset V)} {w : Finset V} (h : w ∈ C) :
    w.image a ∈ Img a C := mem_Img.mpr ⟨w, h, fun y => Finset.mem_image⟩

private lemma mem_Img_iff {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img a C ↔ ∃ w ∈ C, w.image a = s := by
  rw [mem_Img]
  constructor
  · rintro ⟨w, h, h'⟩; exact ⟨w, h, by ext y; rw [h', Finset.mem_image]⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w, h, fun y => Finset.mem_image⟩

private lemma simp_Img {V Z : Type} [Fintype Z] {a : V → Z} {C : Finset (Finset V)} (hC : Simp C) : Simp (Img a C) := by
  intro s hs
  obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
  refine ⟨(hC w hw).1.image a, fun t hts ht => mem_Img.mpr ⟨w.filter fun v => a v ∈ t, ?_, ?_⟩⟩
  · refine (hC w hw).2 _ (Finset.filter_subset _ _) ?_
    obtain ⟨y, hy⟩ := ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2

private lemma Img_Img {V Z Y : Type} [Fintype Z] [Fintype Y] (a : V → Z) (b : Z → Y) (C : Finset (Finset V)) :
    Img b (Img a C) = Img (b ∘ a) C := by
  ext s
  rw [mem_Img_iff, mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hw
    exact ⟨u, hu, (Finset.image_image).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.image a, image_mem_Img hu, Finset.image_image⟩

private lemma image_mem_iff {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} (ha : Injective a) {C : Finset (Finset V)} {w : Finset V} :
    w.image a ∈ Img a C ↔ w ∈ C := by
  constructor
  · intro h
    obtain ⟨u, hu, h'⟩ := mem_Img_iff.mp h
    rwa [← Finset.image_injective ha h']
  · exact image_mem_Img

private lemma EC_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C C' : Finset (Finset V)} (h : EC C C') :
    EC (Img a C) (Img a C') := by
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨simp_Img hC, σ.image a, τ.image a, image_mem_Img h1, image_mem_Img h2, ?_, ?_, ?_, ?_⟩
  · exact (Finset.image_ssubset_image ha).mpr h3
  · rw [Finset.card_image_of_injective _ ha, Finset.card_image_of_injective _ ha, h4]
  · intro ρ hρ hτρ
    obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hρ
    rw [h5 u hu ((Finset.image_ssubset_image ha).mp hτρ)]
  · ext s
    rw [Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro hs
      obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hs
      rw [Finset.mem_erase, Finset.mem_erase] at hu
      exact ⟨fun h => hu.1 (Finset.image_injective ha h), fun h => hu.2.1 (Finset.image_injective ha h), image_mem_Img hu.2.2⟩
    · rintro ⟨h6, h7, h8⟩
      obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp h8
      exact image_mem_Img (Finset.mem_erase.mpr ⟨fun h => h6 (h ▸ rfl), Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ rfl), hu⟩⟩)

private lemma Red_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C C' : Finset (Finset V)} (h : Red C C') :
    Red (Img a C) (Img a C') :=
  by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (EC_Img ha h)

/-! ### Part 3: attaching cells -/

variable {V ι L : Type} [Fintype V] [Fintype ι] [Fintype L] [LinearOrder L]

private def Base (X : Finset (Finset V)) (s : Finset (V ⊕ ι × Option L)) : Prop := ∃ w ∈ X, ∀ y ∈ s, ∃ v ∈ w, y = inl v
private def Cone (S : ι → Finset (Finset L)) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∀ y ∈ s, y = inr (i, none) ∨ ∃ u ∈ σ, y = inr (i, some u)
private def Cyl (S : ι → Finset (Finset L)) (f : ι → L → V) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∃ t, ∀ y ∈ s, (∃ u ∈ σ, u ≤ t ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, t ≤ u ∧ y = inl (f i u)
private def Cyl2 (S : ι → Finset (Finset L)) (f f' : ι → L → V) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∃ t, ∀ y ∈ s, (∃ u ∈ σ, u ≤ t ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, t ≤ u ∧ (y = inl (f i u) ∨ y = inl (f' i u))

private noncomputable def Att (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f : ι → L → V) :
    Finset (Finset (V ⊕ ι × Option L)) :=
  univ.filter fun s => s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl S f s)
private noncomputable def Dbl (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f f' : ι → L → V) :
    Finset (Finset (V ⊕ ι × Option L)) :=
  univ.filter fun s => s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl2 S f f' s)

private lemma mem_Att {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {s} :
    s ∈ Att X S f ↔ s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl S f s) := by simp [Att]
private lemma mem_Dbl {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V} {s} :
    s ∈ Dbl X S f f' ↔ s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl2 S f f' s) := by simp [Dbl]

private lemma Base.mono {X : Finset (Finset V)} {s t : Finset (V ⊕ ι × Option L)} (h : Base X s) (hts : t ⊆ s) : Base X t := by
  obtain ⟨w, hw, h⟩ := h; exact ⟨w, hw, fun y hy => h y (hts hy)⟩
private lemma Cone.mono {S : ι → Finset (Finset L)} {s t : Finset (V ⊕ ι × Option L)} (h : Cone S s) (hts : t ⊆ s) : Cone S t := by
  obtain ⟨i, w, hw, h⟩ := h; exact ⟨i, w, hw, fun y hy => h y (hts hy)⟩
private lemma Cyl.mono {S : ι → Finset (Finset L)} {f : ι → L → V} {s t : Finset (V ⊕ ι × Option L)} (h : Cyl S f s) (hts : t ⊆ s) : Cyl S f t := by
  obtain ⟨i, w, hw, k, h⟩ := h; exact ⟨i, w, hw, k, fun y hy => h y (hts hy)⟩
private lemma Cyl2.mono {S : ι → Finset (Finset L)} {f f' : ι → L → V} {s t : Finset (V ⊕ ι × Option L)} (h : Cyl2 S f f' s) (hts : t ⊆ s) : Cyl2 S f f' t := by
  obtain ⟨i, w, hw, k, h⟩ := h; exact ⟨i, w, hw, k, fun y hy => h y (hts hy)⟩

private lemma simp_Att {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} : Simp (Att X S f) := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_Att.mp hs
  exact ⟨h, fun t hts ht => mem_Att.mpr ⟨ht, h'.imp (·.mono hts) (Or.imp (·.mono hts) (·.mono hts))⟩⟩
private lemma simp_Dbl {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V} : Simp (Dbl X S f f') := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_Dbl.mp hs
  exact ⟨h, fun t hts ht => mem_Dbl.mpr ⟨ht, h'.imp (·.mono hts) (Or.imp (·.mono hts) (·.mono hts))⟩⟩

private lemma Dbl_comm (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f f' : ι → L → V) : Dbl X S f f' = Dbl X S f' f := by
  ext s
  rw [mem_Dbl, mem_Dbl]
  have : Cyl2 S f f' s ↔ Cyl2 S f' f s := by
    unfold Cyl2
    simp only [or_comm (a := _ = inl (f _ _))]
  rw [this]

/-- The trace of a face on the new vertices. -/
private noncomputable def nv (s : Finset (V ⊕ ι × Option L)) : Finset (ι × L) := univ.filter fun p => inr (p.1, some p.2) ∈ s

private lemma mem_nv {s : Finset (V ⊕ ι × Option L)} {p} : p ∈ nv s ↔ inr (p.1, some p.2) ∈ s := by simp [nv]

private noncomputable def tg (z : V ⊕ ι × Option L) (f : ι → L → V) (K : (Finset (ι × L))ᵒᵈ) : V ⊕ ι × Option L :=
  if h : ∃ p ∈ OrderDual.ofDual K, ∀ q ∈ OrderDual.ofDual K, q.2 ≤ p.2 then inl (f h.choose.1 h.choose.2) else z

private lemma tg_spec (z : V ⊕ ι × Option L) (f : ι → L → V) {s : Finset (V ⊕ ι × Option L)} (h : (nv s).Nonempty) :
    ∃ p ∈ nv s, (∀ q ∈ nv s, q.2 ≤ p.2) ∧ tg z f (OrderDual.toDual (nv s)) = inl (f p.1 p.2) := by
  have h' : ∃ p ∈ OrderDual.ofDual (OrderDual.toDual (nv s)), ∀ q ∈ OrderDual.ofDual (OrderDual.toDual (nv s)), q.2 ≤ p.2 :=
    Finset.exists_max_image (nv s) (fun p => p.2) h
  refine ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2, ?_⟩
  unfold tg
  rw [dif_pos h']

private lemma nv_insert (s : Finset (V ⊕ ι × Option L)) (v : V) : nv (insert (inl v) s) = nv s := by
  ext p; simp [mem_nv]
private lemma nv_erase (s : Finset (V ⊕ ι × Option L)) (v : V) : nv (s.erase (inl v)) = nv s := by
  ext p; simp [mem_nv]
private lemma nv_mono {s s' : Finset (V ⊕ ι × Option L)} (h : s ⊆ s') : OrderDual.toDual (nv s') ≤ OrderDual.toDual (nv s) := by
  rw [OrderDual.toDual_le_toDual]
  intro p hp; exact mem_nv.mpr (h (mem_nv.mp hp))

/-- Homotopic attaching maps: the double cylinder collapses to either attaching complex. -/
private lemma red_Dbl {Q : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Q, ∀ u ∈ σ, f i u ∈ w ∧ f' i u ∈ w) : Red (Dbl Q S f f') (Att Q S f) := by
  rcases isEmpty_or_nonempty (V ⊕ ι × Option L) with he | ⟨⟨z⟩⟩
  · have : Dbl Q S f f' = Att Q S f := by
      ext s
      rw [mem_Dbl, mem_Att]
      constructor
      · rintro ⟨⟨y, _⟩, _⟩; exact he.elim y
      · rintro ⟨⟨y, _⟩, _⟩; exact he.elim y
    rw [this]
  have key : ∀ s ∈ Dbl Q S f f', s ∉ Att Q S f → ∃ i, ∃ σ ∈ S i, ∃ u₀ ∈ σ, inr (i, some u₀) ∈ s ∧
      tg z f (OrderDual.toDual (nv s)) = inl (f i u₀) ∧
      ∀ y ∈ s, (∃ u ∈ σ, u ≤ u₀ ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, u₀ ≤ u ∧ (y = inl (f i u) ∨ y = inl (f' i u)) := by
    intro s hs hsn
    obtain ⟨hne, hb | hc | ⟨i, σ, hσ, t, h⟩⟩ := mem_Dbl.mp hs
    · exact (hsn (mem_Att.mpr ⟨hne, Or.inl hb⟩)).elim
    · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl hc)⟩)).elim
    · have hK : (nv s).Nonempty := by
        by_contra hK
        rw [Finset.not_nonempty_iff_eq_empty] at hK
        obtain ⟨w, hw, hw'⟩ := hf i σ hσ
        refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, fun y hy => ?_⟩⟩)
        rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl | rfl⟩
        · have : (i, u) ∈ nv s := mem_nv.mpr hy
          rw [hK] at this; exact absurd this (Finset.notMem_empty _)
        · exact ⟨_, (hw' u hu).1, rfl⟩
        · exact ⟨_, (hw' u hu).2, rfl⟩
      obtain ⟨⟨i', u₀⟩, hp, hmax, htg⟩ := tg_spec z f hK
      have hp' := mem_nv.mp hp
      rcases h _ hp' with ⟨u, hu, hut, he⟩ | ⟨u, _, _, he | he⟩
      · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨i', σ, hσ, u₀, hu, hp', htg, fun y hy => ?_⟩
        rcases h y hy with ⟨v, hv, _, rfl⟩ | ⟨v, hv, htv, h''⟩
        · exact Or.inl ⟨v, hv, hmax (i', v) (mem_nv.mpr hy), rfl⟩
        · exact Or.inr ⟨v, hv, hut.trans htv, h''⟩
      · simp at he
      · simp at he
  refine matchRed simp_Dbl simp_Att ?_ (fun s => OrderDual.toDual (nv s)) (tg z f) (fun s s' h => nv_mono h) ?_ ?_
  · intro s hs
    obtain ⟨h, h'⟩ := mem_Att.mp hs
    refine mem_Dbl.mpr ⟨h, h'.imp id (Or.imp id ?_)⟩
    rintro ⟨i, σ, hσ, t, h⟩
    exact ⟨i, σ, hσ, t, fun y hy => (h y hy).imp id fun ⟨u, h1, h2, h3⟩ => ⟨u, h1, h2, Or.inl h3⟩⟩
  · intro s hs hsn
    obtain ⟨i, σ, hσ, u₀, hu₀, h1, h2, h3⟩ := key s hs hsn
    rw [h2]
    refine ⟨mem_Dbl.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i, σ, hσ, u₀, fun y hy => ?_⟩)⟩, by rw [nv_insert]⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr ⟨u₀, hu₀, le_rfl, Or.inl rfl⟩
    · exact h3 y hy
  · intro s hs hsn
    obtain ⟨i, σ, hσ, u₀, hu₀, h1, h2, h3⟩ := key s hs hsn
    rw [h2]
    have hmem : inr (i, some u₀) ∈ s.erase (inl (f i u₀)) := Finset.mem_erase.mpr ⟨by simp, h1⟩
    refine ⟨⟨_, hmem⟩, fun hA => hsn ?_, by rw [nv_erase]⟩
    have hle : ∀ u, inr (i, some u) ∈ s → u ≤ u₀ := by
      intro u hu
      rcases h3 _ hu with ⟨v, _, hv, he⟩ | ⟨v, _, _, he | he⟩
      · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
        exact he ▸ hv
      · simp at he
      · simp at he
    obtain ⟨_, ⟨w, _, hb⟩ | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp hA
    · obtain ⟨v, _, hv⟩ := hb _ hmem; simp at hv
    · have hu₀' : i = i' ∧ u₀ ∈ σ' := by
        rcases hc _ hmem with h | ⟨u, hu, h⟩
        · simp at h
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨h.1, h.2 ▸ hu⟩
      obtain ⟨rfl, hu₀'⟩ := hu₀'
      refine mem_Att.mpr ⟨⟨_, h1⟩, Or.inr (Or.inr ⟨i, σ', hσ', u₀, fun y hy => ?_⟩)⟩
      by_cases hyf : y = inl (f i u₀)
      · exact Or.inr ⟨u₀, hu₀', le_rfl, hyf⟩
      · rcases hc y (Finset.mem_erase.mpr ⟨hyf, hy⟩) with rfl | ⟨u, hu, rfl⟩
        · rcases h3 _ hy with ⟨u, _, _, h⟩ | ⟨u, _, _, h | h⟩ <;> simp at h
        · exact Or.inl ⟨u, hu, hle u hy, rfl⟩
    · have hu₀' : i = i' ∧ u₀ ∈ σ' ∧ u₀ ≤ t := by
        rcases hc _ hmem with ⟨u, hu, hut, h⟩ | ⟨u, _, _, h⟩
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨h.1, h.2 ▸ hu, h.2 ▸ hut⟩
        · simp at h
      obtain ⟨rfl, hu₀', hut⟩ := hu₀'
      refine mem_Att.mpr ⟨⟨_, h1⟩, Or.inr (Or.inr ⟨i, σ', hσ', u₀, fun y hy => ?_⟩)⟩
      by_cases hyf : y = inl (f i u₀)
      · exact Or.inr ⟨u₀, hu₀', le_rfl, hyf⟩
      · rcases hc y (Finset.mem_erase.mpr ⟨hyf, hy⟩) with ⟨u, hu, _, rfl⟩ | ⟨u, hu, htu, rfl⟩
        · exact Or.inl ⟨u, hu, hle u hy, rfl⟩
        · exact Or.inr ⟨u, hu, hut.trans htu, rfl⟩

private lemma inl_mem_Att {X : Finset (Finset V)} (hX : Simp X) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) {σ : Finset V} (hσ : σ.Nonempty) :
    σ.image inl ∈ Att X S f ↔ σ ∈ X := by
  constructor
  · intro h
    have hin : ∀ v ∈ σ, (inl v : V ⊕ ι × Option L) ∈ σ.image inl := fun v hv => Finset.mem_image_of_mem _ hv
    obtain ⟨_, ⟨w, hw, hb⟩ | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp h
    · refine (hX w hw).2 σ (fun v hv => ?_) hσ
      obtain ⟨v', hv', he⟩ := hb _ (hin v hv)
      rw [inl.injEq] at he; exact he ▸ hv'
    · obtain ⟨v, hv⟩ := hσ
      rcases hc _ (hin v hv) with h | ⟨u, _, h⟩ <;> simp at h
    · obtain ⟨w, hw, hw'⟩ := hf i' σ' hσ'
      refine (hX w hw).2 σ (fun v hv => ?_) hσ
      rcases hc _ (hin v hv) with ⟨u, _, _, h⟩ | ⟨u, hu, _, h⟩
      · simp at h
      · rw [inl.injEq] at h; exact h ▸ hw' u hu
  · intro h
    refine mem_Att.mpr ⟨hσ.image _, Or.inl ⟨σ, h, fun y hy => ?_⟩⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩

private lemma base_eq {X : Finset (Finset V)} (hX : Simp X) {s : Finset (V ⊕ ι × Option L)} (hs : s.Nonempty)
    (h : Base X s) : ∃ w ∈ X, s = w.image inl := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w.filter fun v => inl v ∈ s, (hX w hw).2 _ (Finset.filter_subset _ _) ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hs
    obtain ⟨v, hv, rfl⟩ := h y hy
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
  · ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := h y hy
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2

/-- Collapses of the base that keep the attaching complex extend over the cells. -/
private lemma red_Att {Q X : Finset (Finset V)} (hX : Simp X) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (h : Red Q X) : Red (Att Q S f) (Att X S f) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hE hR ih =>
    rename_i C C'
    refine Relation.ReflTransGen.head ?_ ih
    have hC'X := Red.sub hR
    have hC' := hE.simp
    have hCC := hE.sub
    obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
    have hσ' : σ ∉ C' := by rw [hdef]; simp
    have hτ' : τ ∉ C' := by rw [hdef]; simp
    have hfC : ∀ i, ∀ σ ∈ S i, ∃ w ∈ C, ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
      obtain ⟨w, hw, h⟩ := hf i σ hσ; exact ⟨w, hCC (hC'X hw), h⟩
    have hfC' : ∀ i, ∀ σ ∈ S i, ∃ w ∈ C', ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
      obtain ⟨w, hw, h⟩ := hf i σ hσ; exact ⟨w, hC'X hw, h⟩
    have hin : Injective (inl : V → V ⊕ ι × Option L) := inl_injective
    refine EC_mk simp_Att (σ.image inl) (τ.image inl) ((inl_mem_Att hC hfC (hC σ h1).1).mpr h1)
      ((inl_mem_Att hC hfC (hC τ h2).1).mpr h2) ((Finset.image_ssubset_image hin).mpr h3) ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ hin, Finset.card_image_of_injective _ hin, h4]
    · intro ρ hρ hτρ
      obtain ⟨hne, hb | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp hρ
      · obtain ⟨w, hw, rfl⟩ := base_eq hC hne hb
        rw [h5 w hw ((Finset.image_ssubset_image hin).mp hτρ)]
      · obtain ⟨v, hv⟩ := (hC τ h2).1
        rcases hc _ (hτρ.subset (Finset.mem_image_of_mem _ hv)) with h | ⟨u, _, h⟩ <;> simp at h
      · obtain ⟨w, hw, hw'⟩ := hfC' i' σ' hσ'
        refine (hτ' ((hC' w hw).2 τ (fun v hv => ?_) (hC τ h2).1)).elim
        rcases hc _ (hτρ.subset (Finset.mem_image_of_mem _ hv)) with ⟨u, _, _, h⟩ | ⟨u, hu, _, h⟩
        · simp at h
        · rw [inl.injEq] at h; exact h ▸ hw' u hu
    · intro s
      constructor
      · intro hs
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hτ' ((inl_mem_Att hC' hfC' (hC τ h2).1).mp hs)
        · rintro rfl; exact hσ' ((inl_mem_Att hC' hfC' (hC σ h1).1).mp hs)
        · obtain ⟨hne, h⟩ := mem_Att.mp hs
          exact mem_Att.mpr ⟨hne, h.imp (fun ⟨w, hw, h⟩ => ⟨w, hCC hw, h⟩) id⟩
      · rintro ⟨h6, h7, h8⟩
        obtain ⟨hne, h | h⟩ := mem_Att.mp h8
        · obtain ⟨w, hw, rfl⟩ := base_eq hC hne h
          refine (inl_mem_Att hC' hfC' (hC w hw).1).mpr ?_
          rw [hdef]
          exact Finset.mem_erase.mpr ⟨fun h => h6 (h ▸ rfl), Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ rfl), hw⟩⟩
        · exact mem_Att.mpr ⟨hne, Or.inr h⟩

private lemma Img_Att {Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) (X : Finset (Finset V))
    (S : ι → Finset (Finset L)) (f : ι → L → V) :
    Img (Sum.map a id) (Att X S f) = Att (Img a X) S (fun i u => a (f i u)) := by
  have hinj : Injective (Sum.map a (id : ι × Option L → _)) := Sum.map_injective.mpr ⟨ha, injective_id⟩
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨hne, h⟩ := mem_Att.mp hw
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · refine Or.inl ⟨w'.image a, image_mem_Img hw', fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨a v, Finset.mem_image_of_mem _ hv, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨u, hu, hut, rfl⟩
      · exact Or.inr ⟨u, hu, hut, rfl⟩
  · intro hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    have hr : ∀ y ∈ s, ∃ x, Sum.map a id x = y := by
      intro y hy
      rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
      · obtain ⟨v, hv, rfl⟩ := h y hy
        obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hw'
        obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨inl v', rfl⟩
      · rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact ⟨inr _, rfl⟩
        · exact ⟨inr _, rfl⟩
      · rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
        · exact ⟨inr _, rfl⟩
        · exact ⟨inl _, rfl⟩
    refine mem_Img.mpr ⟨univ.filter fun x => Sum.map a id x ∈ s, mem_Att.mpr ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, rfl⟩ := hr y hy
      exact ⟨x, by simpa using hy⟩
    · rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
      · obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hw'
        refine Or.inl ⟨w, hw, fun x hx => ?_⟩
        obtain ⟨v, hv, he⟩ := h _ (Finset.mem_filter.mp hx).2
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact ⟨v', hv', hinj he⟩
      · refine Or.inr (Or.inl ⟨i, σ, hσ, fun x hx => ?_⟩)
        rcases h _ (Finset.mem_filter.mp hx).2 with he | ⟨u, hu, he⟩
        · exact Or.inl (hinj he)
        · exact Or.inr ⟨u, hu, hinj he⟩
      · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun x hx => ?_⟩)
        rcases h _ (Finset.mem_filter.mp hx).2 with ⟨u, hu, hut, he⟩ | ⟨u, hu, hut, he⟩
        · exact Or.inl ⟨u, hu, hut, hinj he⟩
        · exact Or.inr ⟨u, hu, hut, hinj he⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hr y hy
        exact ⟨x, by simpa using hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2

/-! ### Part 4: the comparison relation between two stages -/

private def Good {V V' : Type} [Fintype V] [Fintype V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (p : V → V') : Prop :=
  Simp X ∧ Simp Y ∧ (∀ τ ∈ X, ∃ w ∈ Y, ∀ v ∈ τ, p v ∈ w) ∧
  ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V → Z) (b : V' → Z), Injective a ∧ Injective b ∧
    Red Q (Img a X) ∧ Red Q (Img b Y) ∧ ∀ τ ∈ X, ∃ w ∈ Q, ∀ v ∈ τ, a v ∈ w ∧ b (p v) ∈ w

private lemma legal_comp {V V' : Type} {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : ∀ τ ∈ X, ∃ w ∈ Y, ∀ v ∈ τ, p v ∈ w) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) :
    ∀ i, ∀ σ ∈ S i, ∃ w ∈ Y, ∀ u ∈ σ, p (f i u) ∈ w := by
  intro i σ hσ
  obtain ⟨w, hw, h1⟩ := hf i σ hσ
  obtain ⟨w', hw', h2⟩ := h w hw
  exact ⟨w', hw', fun u hu => h2 _ (h1 u hu)⟩

private lemma Good.att {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : Good X Y p) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) :
    Good (Att X S f) (Att Y S fun i u => p (f i u)) (Sum.map p id) := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  have hleg : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Q, ∀ u ∈ σ, a (f i u) ∈ w ∧ b (p (f i u)) ∈ w := by
    intro i σ hσ
    obtain ⟨w, hw, h1⟩ := hf i σ hσ
    obtain ⟨w', hw', h2⟩ := hc w hw
    exact ⟨w', hw', fun u hu => h2 _ (h1 u hu)⟩
  refine ⟨simp_Att, simp_Att, ?_, Z ⊕ ι × Option L, inferInstance,
    Dbl Q S (fun i u => a (f i u)) (fun i u => b (p (f i u))), Sum.map a id, Sum.map b id,
    Sum.map_injective.mpr ⟨ha, injective_id⟩, Sum.map_injective.mpr ⟨hb, injective_id⟩, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨τ.image (Sum.map p id), ?_, fun v hv => Finset.mem_image_of_mem _ hv⟩
    obtain ⟨hne, h⟩ := mem_Att.mp hτ
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · obtain ⟨w, hw, h2⟩ := hp w' hw'
      refine Or.inl ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨p v, h2 v hv, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨u, hu, hut, rfl⟩
      · exact Or.inr ⟨u, hu, hut, rfl⟩
  · rw [Img_Att ha]
    refine (red_Dbl hleg).trans (red_Att (simp_Img hX) ?_ hQa)
    intro i σ hσ
    obtain ⟨w, hw, h1⟩ := hf i σ hσ
    exact ⟨w.image a, image_mem_Img hw, fun u hu => Finset.mem_image_of_mem _ (h1 u hu)⟩
  · rw [Img_Att hb, Dbl_comm]
    refine (red_Dbl fun i σ hσ => ?_).trans (red_Att (simp_Img hY) ?_ hQb)
    · obtain ⟨w, hw, h1⟩ := hleg i σ hσ
      exact ⟨w, hw, fun u hu => (h1 u hu).symm⟩
    · intro i σ hσ
      obtain ⟨w, hw, h1⟩ := legal_comp hp hf i σ hσ
      exact ⟨w.image b, image_mem_Img hw, fun u hu => Finset.mem_image_of_mem _ (h1 u hu)⟩
  · intro τ hτ
    refine ⟨τ.image (Sum.map a id) ∪ τ.image (Sum.map b id ∘ Sum.map p id), ?_, fun v hv =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
       Finset.mem_union_right _ (Finset.mem_image_of_mem (Sum.map b id ∘ Sum.map p id) hv)⟩⟩
    obtain ⟨hne, h⟩ := mem_Att.mp hτ
    have hsplit : ∀ y ∈ τ.image (Sum.map a id) ∪ τ.image (Sum.map b id ∘ Sum.map p id),
        ∃ x ∈ τ, y = Sum.map a id x ∨ y = Sum.map b id (Sum.map p id x) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inl rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inr rfl⟩
    refine mem_Dbl.mpr ⟨(hne.image _).mono Finset.subset_union_left, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · obtain ⟨w, hw, h2⟩ := hc w' hw'
      refine Or.inl ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      rcases hy with rfl | rfl
      · exact ⟨_, (h2 v hv).1, rfl⟩
      · exact ⟨_, (h2 v hv).2, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · rcases hy with rfl | rfl <;> exact Or.inl rfl
      · rcases hy with rfl | rfl <;> exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · rcases hy with rfl | rfl <;> exact Or.inl ⟨u, hu, hut, rfl⟩
      · rcases hy with rfl | rfl
        · exact Or.inr ⟨u, hu, hut, Or.inl rfl⟩
        · exact Or.inr ⟨u, hu, hut, Or.inr rfl⟩

/-- Restriction along a collapse of the first stage. -/
private lemma Good.restrict {V V' U : Type} [Fintype V] [Fintype V'] [Fintype U] {T : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good T Y p) {X : Finset (Finset U)} (hX : Simp X) {g : U → V} (hg : Injective g) (hr : Red T (Img g X)) :
    Good X Y (p ∘ g) := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  have hin : ∀ τ ∈ X, τ.image g ∈ T := fun τ hτ => Red.sub hr (image_mem_Img hτ)
  refine ⟨hX, hY, ?_, Z, hZ, Q, a ∘ g, b, ha.comp hg, hb, ?_, hQb, ?_⟩
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hp _ (hin τ hτ)
    exact ⟨w, hw, fun v hv => h _ (Finset.mem_image_of_mem _ hv)⟩
  · rw [← Img_Img]
    exact hQa.trans (Red_Img ha hr)
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hc _ (hin τ hτ)
    exact ⟨w, hw, fun v hv => h _ (Finset.mem_image_of_mem _ hv)⟩

private lemma Img_id {V : Type} [Fintype V] (C : Finset (Finset V)) : Img id C = C := by
  ext s; rw [mem_Img_iff]; simp

private lemma Good.right {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) (e : V' ≃ W) : Good X (Img e Y) (e ∘ p) := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  refine ⟨hT, simp_Img hY, ?_, Z, hZ, Q, a, b ∘ e.symm, ha, hb.comp e.symm.injective, hQa, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hp τ hτ
    exact ⟨w.image e, image_mem_Img hw, fun v hv => Finset.mem_image_of_mem _ (h v hv)⟩
  · rw [Img_Img]
    have : (b ∘ e.symm) ∘ e = b := by funext x; simp
    rw [this]; exact hQb
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hc τ hτ
    exact ⟨w, hw, fun v hv => ⟨(h v hv).1, by simpa using (h v hv).2⟩⟩

private lemma Good.left {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) (e : V ≃ W) : Good (Img e X) Y (p ∘ e.symm) := by
  refine h.restrict (simp_Img h.1) e.symm.injective ?_
  rw [Img_Img]
  have : (e.symm : W → V) ∘ e = id := by funext x; simp
  rw [this, Img_id]

/-- Collapse classes. -/
private def IsoP (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E
private def ColP (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))

private lemma red_iff {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hc : ColP P) {Z : Type} {C C' : Finset (Finset Z)}
    (h : Red C C') : P C ↔ P C' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h ih =>
    obtain ⟨h0, σ, τ, h1, h2, h3, h4, h5, rfl⟩ := h
    exact ih.trans (hc σ τ h0 h1 h2 h3 h4 h5)

private lemma Img_equiv {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) (C : Finset (Finset V)) :
    ∃ e : C ≃ Img a C, ∀ s t, s.1 ⊆ t.1 ↔ (e s).1 ⊆ (e t).1 := by
  let g : C → Img a C := fun s => ⟨s.1.image a, image_mem_Img s.2⟩
  have hg : Bijective g := by
    constructor
    · intro s t h
      exact Subtype.ext (Finset.image_injective ha (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp ht
      exact ⟨⟨w, hw⟩, rfl⟩
  exact ⟨Equiv.ofBijective g hg, fun s t => (Finset.image_subset_image_iff ha).symm⟩

private lemma img_iff {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hi : IsoP P) {V Z : Type} [Fintype Z] {a : V → Z}
    (ha : Injective a) (C : Finset (Finset V)) : P C ↔ P (Img a C) := by
  obtain ⟨e, he⟩ := Img_equiv ha C
  refine ⟨hi e he, hi e.symm fun s t => ?_⟩
  have := he (e.symm s) (e.symm t)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact this.symm

private lemma Good.iff {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hi : IsoP P) (hc : ColP P) : P Y ↔ P X := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, _⟩ := h
  rw [img_iff hi hb, ← red_iff hc hQb, red_iff hc hQa, ← img_iff hi ha]


private def Sph (j m : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  ∃ (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
    (h : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
    (∀ σ ∈ T, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective h


private def W (r k : ℕ) (t : Finset (Option (Fin r × Fin (k + 1)))) : Prop :=
  t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1

private lemma W_mono {r k : ℕ} {t t' : Finset (Option (Fin r × Fin (k + 1)))} (h : W r k t) (hs : t' ⊆ t) (hn : t'.Nonempty) : W r k t' :=
  ⟨hn, (Finset.card_le_card hs).trans h.2.1, fun a b ha hb => h.2.2 a b (hs ha) (hs hb)⟩


private lemma simp_of_iff {a r k : ℕ} (e : Fin a ≃ Option (Fin r × Fin (k + 1))) {X : Finset (Finset (Fin a))}
    (h : ∀ s, s ∈ X ↔ W r k (s.image e)) : Simp X := by
  intro s hs
  have hs' := (h s).mp hs
  exact ⟨Finset.image_nonempty.mp hs'.1, fun t hts ht => (h t).mpr (W_mono hs' (Finset.image_subset_image hts) (ht.image _))⟩


private def LayD (j a b : ℕ) (X : Finset (Finset (Fin a))) (Y : Finset (Finset (Fin b))) (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin a) (e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b) : Prop :=
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ Y ↔ s.image e'.symm ∈ Ks

private lemma ks_iff {a r' m : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin a) (s : Finset (Fin a ⊕ Fin r' × Option (Fin m))) :
    (s ∈ univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i)))
    ↔ s ∈ Att X S f := by
  rw [Finset.mem_filter, mem_Att]
  simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun hne => or_congr ?_ ?_
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := base_eq hX hne h
      refine ⟨w, hw, ?_⟩
      ext y; simp only [Finset.mem_image]
  · constructor
    · rintro ⟨i, σ, hσ, h | ⟨t, h⟩⟩
      · refine Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp (h hy) with h | h
        · exact Or.inl h
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h; exact Or.inr ⟨u, hu, rfl⟩
      · refine Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩
        rcases Finset.mem_union.mp (h hy) with h | h <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        · exact Or.inl ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, rfl⟩
        · exact Or.inr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, rfl⟩
    · rintro (⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩)
      · refine ⟨i, σ, hσ, Or.inl fun y hy => ?_⟩
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      · refine ⟨i, σ, hσ, Or.inr ⟨t, fun y hy => ?_⟩⟩
        rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hut⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hut⟩, rfl⟩)

private lemma mem_Img_equiv {V Z : Type} [Fintype Z] [DecidableEq V] (e : V ≃ Z) {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img e C ↔ s.image e.symm ∈ C := by
  rw [mem_Img]
  constructor
  · rintro ⟨w, hw, h⟩
    have : s.image e.symm = w := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := (h y).mp hy; simpa using hv
      · intro hv; exact ⟨e v, (h _).mpr ⟨v, hv, rfl⟩, by simp⟩
    rwa [this]
  · intro h
    refine ⟨_, h, fun y => ?_⟩
    constructor
    · intro hy; exact ⟨e.symm y, Finset.mem_image_of_mem _ hy, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; simpa using hy

private lemma lay_iff {j a b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {Y : Finset (Finset (Fin b))} {r' m : ℕ}
    {S : Fin r' → Finset (Finset (Fin m))} {f : Fin r' → Fin m → Fin a} {e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b} :
    LayD j a b X Y r' m S f e' ↔ (∀ i, Simp (S i)) ∧ (∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) ∧ (∀ i, Sph j m (S i)) ∧
      Y = Img e' (Att X S f) := by
  unfold LayD
  constructor
  · rintro ⟨h1, ⟨ψ, hΨ, h2, h3, h4⟩, h5⟩
    refine ⟨fun i σ hσ => ⟨(h1 i σ hσ).1, (h1 i σ hσ).2.1⟩, fun i σ hσ => ⟨_, (h1 i σ hσ).2.2, fun u hu => Finset.mem_image_of_mem _ hu⟩,
      fun i => ⟨ψ i, hΨ i, h2 i, h3 i, h4 i⟩, ?_⟩
    ext s
    rw [h5, mem_Img_equiv]
    exact ks_iff hX S f _
  · rintro ⟨h1, h2, h3, rfl⟩
    choose ψ hΨ h4 h5 h6 using h3
    refine ⟨fun i σ hσ => ⟨(h1 i σ hσ).1, (h1 i σ hσ).2, ?_⟩, ⟨ψ, hΨ, h4, h5, h6⟩, fun s => ?_⟩
    · obtain ⟨w, hw, h⟩ := h2 i σ hσ
      refine (hX w hw).2 _ (fun y hy => ?_) ((h1 i σ hσ).1.image _)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact h u hu
    · rw [mem_Img_equiv]
      exact (ks_iff hX S f _).symm



private abbrev TT := Σ a : ℕ, Finset (Finset (Fin a))
private def Lay (j : ℕ) (s t : TT) : Prop := ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin s.1)
    (e' : (Fin s.1 ⊕ Fin r' × Option (Fin m)) ≃ Fin t.1), LayD j s.1 t.1 s.2 t.2 r' m S f e'

/-- Attach the same cells to the second complex and number the vertices. -/
private lemma lay_mk {j b : ℕ} {Y : Finset (Finset (Fin b))} (hY : Simp Y) {r' m : ℕ} {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin b} (h1 : ∀ i, Simp (S i)) (h2 : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Y, ∀ u ∈ σ, f i u ∈ w) (h3 : ∀ i, Sph j m (S i))
    {V : Type} [Fintype V] {Z : Finset (Finset V)} {p} (hG : Good Z (Att Y S f) p) :
    ∃ t : TT, Lay j ⟨b, Y⟩ t ∧ ∃ p, Good Z t.2 p := by
  let e₂ := Fintype.equivFin (Fin b ⊕ Fin r' × Option (Fin m))
  exact ⟨⟨_, Img e₂ (Att Y S f)⟩, ⟨r', m, S, f, e₂, (lay_iff hY).mpr ⟨h1, h2, h3, rfl⟩⟩, _, hG.right e₂⟩

private lemma chain {n₀ D : ℕ} (Inv : ℕ → TT → Prop) (t₀ : TT) (h0 : Inv n₀ t₀)
    (hs : ∀ j t, n₀ ≤ j → j < D → Inv j t → ∃ t', Lay j t t' ∧ Inv (j + 1) t') :
    ∃ u : ℕ → TT, u n₀ = t₀ ∧ ∀ j, n₀ ≤ j → (j ≤ D → Inv j (u j)) ∧ (j < D → Lay j (u j) (u (j + 1))) := by
  have hs' : ∀ j t, ∃ t', n₀ ≤ j → j < D → Inv j t → Lay j t t' ∧ Inv (j + 1) t' := by
    intro j t
    by_cases h : n₀ ≤ j ∧ j < D ∧ Inv j t
    · obtain ⟨t', h'⟩ := hs j t h.1 h.2.1 h.2.2
      exact ⟨t', fun _ _ _ => h'⟩
    · exact ⟨t, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose g hg using hs'
  let w : ℕ → TT := fun i => Nat.rec t₀ (fun i t => g (n₀ + i) t) i
  have hw : ∀ i, n₀ + i ≤ D → Inv (n₀ + i) (w i) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih => intro h; exact (hg (n₀ + i) (w i) (by omega) (by omega) (ih (by omega))).2
  refine ⟨fun j => w (j - n₀), by simp [w], fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : n₀ + i - n₀ = i := by omega
  have h2 : n₀ + i + 1 - n₀ = i + 1 := by omega
  simp only [h1, h2]
  exact ⟨hw i, fun h => (hg (n₀ + i) (w i) (by omega) h (hw i h.le)).1⟩


/-! ### Part C: comparison complexes over a fixed target -/

private lemma Simp.union {A : Type} [DecidableEq (Finset A)] {B C : Finset (Finset A)} (h : Simp B) (h' : Simp C) : Simp (B ∪ C) := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hs
  · exact ⟨(h s hs).1, fun t h1 h2 => Finset.mem_union_left _ ((h s hs).2 t h1 h2)⟩
  · exact ⟨(h' s hs).1, fun t h1 h2 => Finset.mem_union_right _ ((h' s hs).2 t h1 h2)⟩

/-- A collapse by a matching: a vertex `y` with `π y` selects the vertex `g y` that is inserted or erased. -/
private lemma togg {A : Type} [inst : DecidableEq A] [Fintype A] {Z B : Finset (Finset A)} (hZ : Simp Z) (hB : Simp B) (hBZ : B ⊆ Z)
    (π : A → Prop) (g : A → A) (hg : ∀ y, π y → ¬ π (g y)) (h1 : ∀ s ∈ Z, s ∉ B → ∃ y ∈ s, π y)
    (h2 : ∀ s ∈ Z, s ∉ B → ∀ y ∈ s, π y → insert (g y) s ∈ Z ∧ s.erase (g y) ∉ B) : Red Z B := by
  by_cases hZB : Z = B
  · rw [hZB]
  obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s ∈ Z, s ∉ B := by
    by_contra h; push Not at h
    exact hZB (Finset.Subset.antisymm h hBZ)
  obtain ⟨z, _, _⟩ := h1 s₀ hs₀ hs₀'
  let x : (Finset A)ᵒᵈ → A := fun K => if h : (OrderDual.ofDual K).Nonempty then g h.choose else z
  have key : ∀ s ∈ Z, s ∉ B → ∃ y ∈ s, π y ∧ x (OrderDual.toDual (s.filter π)) = g y := by
    intro s hs hsB
    obtain ⟨y, hy, hπ⟩ := h1 s hs hsB
    have hne : (OrderDual.ofDual (OrderDual.toDual (s.filter π))).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hπ⟩⟩
    have h3 := Finset.mem_filter.mp hne.choose_spec
    exact ⟨hne.choose, h3.1, h3.2, by simp only [x]; rw [dif_pos hne]⟩
  refine matchRed hZ hB hBZ (fun s => OrderDual.toDual (s.filter π)) x ?_ ?_ ?_
  · intro s s' h
    rw [OrderDual.toDual_le_toDual]
    exact Finset.filter_subset_filter _ h
  · intro s hs hsB
    obtain ⟨y, hy, hπ, hx⟩ := key s hs hsB
    rw [hx]
    refine ⟨(h2 s hs hsB y hy hπ).1, ?_⟩
    rw [Finset.filter_insert, if_neg (hg y hπ)]
  · intro s hs hsB
    obtain ⟨y, hy, hπ, hx⟩ := key s hs hsB
    rw [hx]
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨fun h => hg y hπ (h ▸ hπ), hy⟩⟩, (h2 s hs hsB y hy hπ).2, ?_⟩
    congr 1
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h3⟩, h4⟩; exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨fun h => hg y hπ (h ▸ h4), h3⟩, h4⟩

private lemma red_union {A : Type} [DecidableEq (Finset A)] {Q A₀ K : Finset (Finset A)} (hK : Simp K) (h : Red Q A₀) :
    (∀ s ∈ K, s ∈ Q → s ∈ A₀) → Red (Q ∪ K) (A₀ ∪ K) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | head hE hR ih =>
    rename_i C C'
    intro hi
    have hsub := Red.sub hR
    have hCC := hE.sub
    refine Relation.ReflTransGen.head ?_ (ih fun s hs hs' => hi s hs (hCC hs'))
    obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
    have hm := EC_mem hdef
    have hτ : τ ∉ K := fun h => ((hm τ).mp (hsub (hi τ h h2))).1 rfl
    have hσ : σ ∉ K := fun h => ((hm σ).mp (hsub (hi σ h h1))).2.1 rfl
    refine EC_mk (hC.union hK) σ τ (Finset.mem_union_left _ h1) (Finset.mem_union_left _ h2) h3 h4 ?_ ?_
    · intro ρ hρ hτρ
      rcases Finset.mem_union.mp hρ with hρ | hρ
      · exact h5 ρ hρ hτρ
      · exact (hτ ((hK ρ hρ).2 τ hτρ.subset (hC τ h2).1)).elim
    · intro s
      rw [Finset.mem_union, Finset.mem_union, hm]
      constructor
      · rintro (⟨h6, h7, h8⟩ | h6)
        · exact ⟨h6, h7, Or.inl h8⟩
        · exact ⟨fun h => hτ (h ▸ h6), fun h => hσ (h ▸ h6), Or.inr h6⟩
      · rintro ⟨h6, h7, h8 | h8⟩
        · exact Or.inl ⟨h6, h7, h8⟩
        · exact Or.inr h8

section Join
variable {P R : Type} [Fintype P] [Fintype R]

private noncomputable def lf (s : Finset (P ⊕ R)) : Finset P := univ.filter fun v => inl v ∈ s
private noncomputable def rt (s : Finset (P ⊕ R)) : Finset R := univ.filter fun v => inr v ∈ s
private lemma mem_lf {s : Finset (P ⊕ R)} {v} : v ∈ lf s ↔ inl v ∈ s := by simp [lf]
private lemma mem_rt {s : Finset (P ⊕ R)} {v} : v ∈ rt s ↔ inr v ∈ s := by simp [rt]

/-- The join form of the mapping cylinder of a simplicial map. -/
private noncomputable def JJ (X : Finset (Finset P)) (Y : Finset (Finset R)) (p : P → R) : Finset (Finset (P ⊕ R)) :=
  univ.filter fun s => (lf s = ∅ ∨ lf s ∈ X) ∧ rt s ∪ (lf s).image p ∈ Y

private lemma mem_JJ {X : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} {s} :
    s ∈ JJ X Y p ↔ (lf s = ∅ ∨ lf s ∈ X) ∧ rt s ∪ (lf s).image p ∈ Y := by simp [JJ]

private lemma simp_JJ {X : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hX : Simp X) (hY : Simp Y) : Simp (JJ X Y p) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_JJ.mp hs
  have hl : ∀ t ⊆ s, lf t ⊆ lf s := fun t h v hv => mem_lf.mpr (h (mem_lf.mp hv))
  have hr : ∀ t ⊆ s, rt t ⊆ rt s := fun t h v hv => mem_rt.mpr (h (mem_rt.mp hv))
  have hn : ∀ t : Finset (P ⊕ R), t.Nonempty ↔ (rt t ∪ (lf t).image p).Nonempty := by
    intro t
    constructor
    · rintro ⟨v | v, hv⟩
      · exact ⟨p v, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_lf.mpr hv))⟩
      · exact ⟨v, Finset.mem_union_left _ (mem_rt.mpr hv)⟩
    · rintro ⟨v, hv⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · exact ⟨_, mem_rt.mp hv⟩
      · obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hv; exact ⟨_, mem_lf.mp hu⟩
  refine ⟨(hn s).mpr (hY _ h2).1, fun t hts ht => mem_JJ.mpr ⟨?_, ?_⟩⟩
  · rcases Finset.eq_empty_or_nonempty (lf t) with h | h
    · exact Or.inl h
    · right
      rcases h1 with h1 | h1
      · obtain ⟨v, hv⟩ := h; have := hl t hts hv; rw [h1] at this; exact absurd this (Finset.notMem_empty _)
      · exact (hX _ h1).2 _ (hl t hts) h
  · exact (hY _ h2).2 _ (Finset.union_subset_union (hr t hts) (Finset.image_subset_image (hl t hts))) ((hn t).mp ht)

private lemma lf_ins_r (s : Finset (P ⊕ R)) (v : R) : lf (insert (inr v) s) = lf s := by ext; simp [mem_lf]
private lemma lf_er_r (s : Finset (P ⊕ R)) (v : R) : lf (s.erase (inr v)) = lf s := by ext; simp [mem_lf]
private lemma rt_ins_l (s : Finset (P ⊕ R)) (v : P) : rt (insert (inl v) s) = rt s := by ext; simp [mem_rt]
private lemma rt_er_l (s : Finset (P ⊕ R)) (v : P) : rt (s.erase (inl v)) = rt s := by ext; simp [mem_rt]
private lemma lf_ins_l (s : Finset (P ⊕ R)) (v : P) : lf (insert (inl v) s) = insert v (lf s) := by ext; simp [mem_lf]
private lemma rt_ins_r (s : Finset (P ⊕ R)) (v : R) : rt (insert (inr v) s) = insert v (rt s) := by ext; simp [mem_rt]
private lemma lf_er_l (s : Finset (P ⊕ R)) (v : P) : lf (s.erase (inl v)) = (lf s).erase v := by ext; simp [mem_lf]
private lemma rt_er_r (s : Finset (P ⊕ R)) (v : R) : rt (s.erase (inr v)) = (rt s).erase v := by ext; simp [mem_rt]
private lemma lf_im_l (t : Finset P) : lf (t.image inl : Finset (P ⊕ R)) = t := by ext; simp [mem_lf]
private lemma rt_im_l (t : Finset P) : rt (t.image inl : Finset (P ⊕ R)) = ∅ := by ext; simp [mem_rt]
private lemma lf_im_r (t : Finset R) : lf (t.image inr : Finset (P ⊕ R)) = ∅ := by ext; simp [mem_lf]
private lemma rt_im_r (t : Finset R) : rt (t.image inr : Finset (P ⊕ R)) = t := by ext; simp [mem_rt]

private lemma mem_inl {X : Finset (Finset P)} {s : Finset (P ⊕ R)} : s ∈ Img inl X ↔ rt s = ∅ ∧ lf s ∈ X := by
  rw [mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨rt_im_l w, by rwa [lf_im_l]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    ext y; rcases y with v | v
    · simp [mem_lf]
    · have : v ∉ rt s := by rw [h1]; simp
      rw [mem_rt] at this; simp [this]

private lemma mem_inr {Y : Finset (Finset R)} {s : Finset (P ⊕ R)} : s ∈ Img inr Y ↔ lf s = ∅ ∧ rt s ∈ Y := by
  rw [mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨lf_im_r w, by rwa [rt_im_r]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    ext y; rcases y with v | v
    · have : v ∉ lf s := by rw [h1]; simp
      rw [mem_lf] at this; simp [this]
    · simp [mem_rt]

private def tog (p : P → R) : P ⊕ R → P ⊕ R
  | inl v => inr (p v)
  | inr v => inr v
private def togl (q : R → P) : P ⊕ R → P ⊕ R
  | inr v => inl (q v)
  | inl v => inl v

private lemma un_ins {s : Finset (P ⊕ R)} {p : P → R} {v : P} (h : inl v ∈ s) :
    insert (p v) (rt s) ∪ (lf s).image p = rt s ∪ (lf s).image p := by
  rw [Finset.insert_union, Finset.insert_eq_self]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_lf.mpr h))

private lemma un_er {s : Finset (P ⊕ R)} {p : P → R} {v : P} (h : inl v ∈ s) :
    (rt s).erase (p v) ∪ (lf s).image p = rt s ∪ (lf s).image p := by
  have hm : p v ∈ (lf s).image p := Finset.mem_image_of_mem _ (mem_lf.mpr h)
  ext y
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (h | h); exacts [Or.inl h.2, Or.inr h]
  · rintro (h | h)
    · by_cases hy : y = p v
      · exact Or.inr (hy ▸ hm)
      · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h

private lemma JJ_mono {X X' : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (h : X' ⊆ X) : JJ X' Y p ⊆ JJ X Y p := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_JJ.mp hs
  exact mem_JJ.mpr ⟨h1.imp id (fun h' => h h'), h2⟩

private lemma JJ_shrink {X X' : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hX : Simp X) (hX' : Simp X') (hY : Simp Y)
    (h : X' ⊆ X) : Red (JJ X Y p) (JJ X' Y p) := by
  refine togg (simp_JJ hX hY) (simp_JJ hX' hY) (JJ_mono h) (fun y => ∃ v, y = inl v) (tog p) ?_ ?_ ?_
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; simp [tog] at hw
  · intro s hs hs'
    by_contra hc; push Not at hc
    refine hs' (mem_JJ.mpr ⟨Or.inl ?_, (mem_JJ.mp hs).2⟩)
    ext v; simp only [Finset.notMem_empty, iff_false, mem_lf]; exact fun hv => hc _ hv v rfl
  · rintro s hs hs' _ hy ⟨v, rfl⟩
    obtain ⟨h1, h2⟩ := mem_JJ.mp hs
    constructor
    · refine mem_JJ.mpr ⟨?_, ?_⟩
      · simp only [tog]; rwa [lf_ins_r]
      · simp only [tog]; rwa [lf_ins_r, rt_ins_r, un_ins hy]
    · intro h3
      obtain ⟨h4, h5⟩ := mem_JJ.mp h3
      simp only [tog] at h4; rw [lf_er_r] at h4
      exact hs' (mem_JJ.mpr ⟨h4, h2⟩)

private lemma JJ_empty {Y : Finset (Finset R)} {p : P → R} : JJ ∅ Y p = Img inr Y := by
  ext s
  rw [mem_JJ, mem_inr]
  constructor
  · rintro ⟨h | h, h2⟩
    · rw [h] at h2; exact ⟨h, by simpa using h2⟩
    · simp at h
  · rintro ⟨h, h2⟩; exact ⟨Or.inl h, by rw [h]; simpa using h2⟩

private lemma JJ_right {X : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hX : Simp X) (hY : Simp Y) :
    Red (JJ X Y p) (Img inr Y) := by
  rw [← JJ_empty (p := p)]
  exact JJ_shrink hX (fun s hs => by simp at hs) hY (Finset.empty_subset _)

/-- When the map is an isomorphism, the cylinder collapses to the source. -/
private lemma JJ_left {X : Finset (Finset P)} (p : P ≃ R) (hX : Simp X) : Red (JJ X (Img p X) p) (Img inl X) := by
  refine togg (simp_JJ hX (simp_Img hX)) (simp_Img hX) ?_ (fun y => ∃ v, y = inr v) (togl p.symm) ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_inl.mp hs
    exact mem_JJ.mpr ⟨Or.inr h2, by rw [h1, Finset.empty_union]; exact image_mem_Img h2⟩
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; simp [togl] at hw
  · intro s hs hs'
    by_contra hc; push Not at hc
    have h0 : rt s = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false, mem_rt]; exact fun hv => hc _ hv v rfl
    obtain ⟨h1, h2⟩ := mem_JJ.mp hs
    rcases h1 with h1 | h1
    · rw [h0, h1] at h2; exact absurd (simp_Img hX _ h2).1 (by simp)
    · exact hs' (mem_inl.mpr ⟨h0, h1⟩)
  · rintro s hs hs' _ hy ⟨v, rfl⟩
    obtain ⟨h1, h2⟩ := mem_JJ.mp hs
    simp only [togl]
    constructor
    · have h3 : rt s ∪ (insert (p.symm v) (lf s)).image p = rt s ∪ (lf s).image p := by
        rw [Finset.image_insert, Equiv.apply_symm_apply, Finset.union_insert, Finset.insert_eq_self]
        exact Finset.mem_union_left _ (mem_rt.mpr hy)
      refine mem_JJ.mpr ⟨Or.inr ?_, ?_⟩
      · rw [lf_ins_l, ← image_mem_iff p.injective]
        refine (simp_Img hX _ h2).2 _ ?_ ((Finset.insert_nonempty _ _).image _)
        rw [← h3]; exact Finset.subset_union_right
      · rw [lf_ins_l, rt_ins_l, h3]; exact h2
    · intro h3
      have h4 := (mem_inl.mp h3).1
      rw [rt_er_l] at h4
      have := mem_rt.mpr hy
      rw [h4] at this; simp at this

/-- One elementary collapse of the source. -/
private lemma JJ_step {X X' : Finset (Finset P)} {Y : Finset (Finset R)} {p : P → R} (hE : EC X X') (hY : Simp Y)
    (hp : ∀ τ ∈ X, τ.image p ∈ Y) : Red (JJ X Y p) (JJ X' Y p ∪ Img inl X) := by
  have hX' := hE.simp
  have hXX := hE.sub
  obtain ⟨hX, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
  have hm := EC_mem hdef
  obtain ⟨x₀, hx₀, hσ⟩ : ∃ x₀, x₀ ∉ τ ∧ insert x₀ τ = σ := by
    obtain ⟨x₀, hx, hx'⟩ := Finset.exists_of_ssubset h3
    refine ⟨x₀, hx', Finset.eq_of_subset_of_card_le (Finset.insert_subset hx h3.subset) ?_⟩
    rw [Finset.card_insert_of_notMem hx', h4]
  obtain ⟨v₀, hv₀⟩ := (hX τ h2).1
  have hv₀x : v₀ ≠ x₀ := fun h => hx₀ (h ▸ hv₀)
  have key : ∀ s ∈ JJ X Y p, s ∉ JJ X' Y p ∪ Img inl X → (lf s = σ ∨ lf s = τ) ∧ (rt s).Nonempty := by
    intro s hs hs'
    obtain ⟨g1, g2⟩ := mem_JJ.mp hs
    rw [Finset.mem_union, not_or] at hs'
    have g3 : ¬ (lf s = ∅ ∨ lf s ∈ X') := fun h => hs'.1 (mem_JJ.mpr ⟨h, g2⟩)
    rw [not_or] at g3
    have g4 := g1.resolve_left g3.1
    constructor
    · by_contra hc; rw [not_or] at hc
      exact g3.2 ((hm _).mpr ⟨hc.2, hc.1, g4⟩)
    · rw [Finset.nonempty_iff_ne_empty]
      exact fun h => hs'.2 (mem_inl.mpr ⟨h, g4⟩)
  have back : ∀ s, (lf s = σ ∨ lf s = τ) → (rt s).Nonempty → s ∉ JJ X' Y p ∪ Img inl X := by
    intro s hs hr hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases (mem_JJ.mp hc).1 with h | h
      · rcases hs with hs | hs <;> rw [hs] at h
        · exact absurd (hX σ h1).1 (by simp [h])
        · exact absurd (hX τ h2).1 (by simp [h])
      · rcases hs with hs | hs <;> rw [hs] at h
        · exact ((hm _).mp h).2.1 rfl
        · exact ((hm _).mp h).1 rfl
    · rw [(mem_inl.mp hc).1] at hr; simp at hr
  have hvl : ∀ s : Finset (P ⊕ R), (lf s = σ ∨ lf s = τ) → inl v₀ ∈ s := by
    rintro s (h | h) <;> refine mem_lf.mp ?_ <;> rw [h]
    · exact h3.subset hv₀
    · exact hv₀
  let κ : Finset (P ⊕ R) → Prop := fun s => rt s ⊆ {p v₀}
  let x : Prop → P ⊕ R := fun q => if q then inl x₀ else inr (p v₀)
  refine matchRed (simp_JJ hX hY) ((simp_JJ hX' hY).union (simp_Img hX)) ?_ κ x ?_ ?_ ?_
  · refine Finset.union_subset (JJ_mono hXX) fun s hs => ?_
    obtain ⟨g1, g2⟩ := mem_inl.mp hs
    exact mem_JJ.mpr ⟨Or.inr g2, by rw [g1, Finset.empty_union]; exact hp _ g2⟩
  · intro s s' h h'
    exact Finset.Subset.trans (fun v hv => mem_rt.mpr (h (mem_rt.mp hv))) h'
  · intro s hs hs'
    obtain ⟨g1, g2⟩ := key s hs hs'
    have hv := hvl s g1
    by_cases hκ : κ s
    · have hx : x (κ s) = inl x₀ := if_pos hκ
      rw [hx]
      refine ⟨mem_JJ.mpr ?_, by simp only [κ]; rw [rt_ins_l]⟩
      have g3 : insert x₀ (lf s) = σ := by
        rcases g1 with g1 | g1 <;> rw [g1]
        · rw [← hσ, Finset.insert_idem]
        · exact hσ
      rw [lf_ins_l, rt_ins_l, g3]
      refine ⟨Or.inr h1, ?_⟩
      have g4 : rt s ⊆ σ.image p := hκ.trans (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (h3.subset hv₀)))
      rw [Finset.union_eq_right.mpr g4]
      exact hp σ h1
    · have hx : x (κ s) = inr (p v₀) := if_neg hκ
      rw [hx]
      refine ⟨mem_JJ.mpr ?_, ?_⟩
      · rw [lf_ins_r, rt_ins_r, un_ins hv]; exact mem_JJ.mp hs
      · simp only [κ]; rw [rt_ins_r, Finset.insert_subset_iff]; simp
  · intro s hs hs'
    obtain ⟨g1, g2⟩ := key s hs hs'
    have hv := hvl s g1
    by_cases hκ : κ s
    · have hx : x (κ s) = inl x₀ := if_pos hκ
      rw [hx]
      refine ⟨⟨inl v₀, Finset.mem_erase.mpr ⟨fun h => hv₀x (inl_injective h), hv⟩⟩, back _ (Or.inr ?_) (by rwa [rt_er_l]),
        by simp only [κ]; rw [rt_er_l]⟩
      rw [lf_er_l]
      rcases g1 with g1 | g1 <;> rw [g1]
      · rw [← hσ, Finset.erase_insert hx₀]
      · exact Finset.erase_eq_of_notMem hx₀
    · have hx : x (κ s) = inr (p v₀) := if_neg hκ
      rw [hx]
      have g3 : ((rt s).erase (p v₀)).Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hc
        rcases hc with hc | hc
        · rw [hc] at g2; simp at g2
        · exact hκ (by simp only [κ]; rw [hc])
      refine ⟨⟨inl v₀, Finset.mem_erase.mpr ⟨by simp, hv⟩⟩, back _ (by rwa [lf_er_r]) (by rwa [rt_er_r]), ?_⟩
      simp only [κ]; rw [rt_er_r, eq_iff_iff]
      constructor
      · intro h y hy
        by_cases hy' : y = p v₀
        · simp [hy']
        · exact h (Finset.mem_erase.mpr ⟨hy', hy⟩)
      · exact fun h => (Finset.erase_subset _ _).trans h
end Join

/-- The collar of a subcomplex `A` of `Q`: it collapses to a fresh copy of `A`. -/
private lemma collar_red {Z : Type} [Fintype Z] {A Q : Finset (Finset Z)} (hA : Simp A) (hQ : Simp Q) (h : Red Q A) :
    Red (JJ A Q id) (Img inl A) := by
  have hAQ := Red.sub h
  have h1 : Red (JJ A Q id) (Img inr Q ∪ JJ A A id) := by
    refine togg (simp_JJ hA hQ) ((simp_Img hQ).union (simp_JJ hA hA)) ?_ (fun y => ∃ v, y = inl v) (tog id) ?_ ?_ ?_
    · refine Finset.union_subset (Red.sub (JJ_right hA hQ)) fun s hs => ?_
      obtain ⟨g1, g2⟩ := mem_JJ.mp hs
      exact mem_JJ.mpr ⟨g1, hAQ g2⟩
    · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩; simp [tog] at hw
    · intro s hs hs'
      by_contra hc; push Not at hc
      have h0 : lf s = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false, mem_lf]; exact fun hv => hc _ hv v rfl
      have h2 := (mem_JJ.mp hs).2
      rw [h0, Finset.image_empty, Finset.union_empty] at h2
      exact hs' (Finset.mem_union_left _ (mem_inr.mpr ⟨h0, h2⟩))
    · rintro s hs hs' _ hy ⟨v, rfl⟩
      obtain ⟨g1, g2⟩ := mem_JJ.mp hs
      constructor
      · refine mem_JJ.mpr ⟨?_, ?_⟩
        · simp only [tog]; rwa [lf_ins_r]
        · simp only [tog]; rwa [lf_ins_r, rt_ins_r, un_ins hy]
      · intro h3
        simp only [tog] at h3
        rcases Finset.mem_union.mp h3 with h3 | h3
        · have h4 := (mem_inr.mp h3).1
          rw [lf_er_r] at h4
          have := mem_lf.mpr hy
          rw [h4] at this; simp at this
        · have h4 := (mem_JJ.mp h3).2
          rw [lf_er_r, rt_er_r, un_er hy] at h4
          exact hs' (Finset.mem_union_right _ (mem_JJ.mpr ⟨g1, h4⟩))
  have h2 : Red (Img inr Q ∪ JJ A A id) (Img inr A ∪ JJ A A id) := by
    refine red_union (simp_JJ hA hA) (Red_Img inr_injective h) fun s hs hs' => ?_
    obtain ⟨g1, g2⟩ := mem_inr.mp hs'
    have g3 := (mem_JJ.mp hs).2
    rw [g1, Finset.image_empty, Finset.union_empty] at g3
    exact mem_inr.mpr ⟨g1, g3⟩
  rw [Finset.union_eq_right.mpr (Red.sub (JJ_right hA hA))] at h2
  have h3 := JJ_left (Equiv.refl Z) hA
  have h4 : Img (Equiv.refl Z) A = A := Img_id A
  rw [h4] at h3
  exact (h1.trans h2).trans h3

private lemma Img_mono {V Z : Type} [Fintype Z] {a : V → Z} {C C' : Finset (Finset V)} (h : C ⊆ C') : Img a C ⊆ Img a C' := by
  intro s hs
  obtain ⟨w, hw, h'⟩ := mem_Img.mp hs
  exact mem_Img.mpr ⟨w, h hw, h'⟩

/-- A comparison complex that contains the mapping cylinder. -/
private def GG {V V' : Type} [Fintype V] [Fintype V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (p : V → V') : Prop :=
  Simp X ∧ Simp Y ∧ (∀ τ ∈ X, τ.image p ∈ Y) ∧
  ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V ⊕ V' → Z), Simp Q ∧ Injective a ∧
    Red Q (Img a (JJ X Y p)) ∧ Red Q (Img (a ∘ inl) X)

private lemma X_sub_JJ {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (hp : ∀ τ ∈ X, τ.image p ∈ Y) : Img inl X ⊆ JJ X Y p := by
  intro s hs
  obtain ⟨g1, g2⟩ := mem_inl.mp hs
  exact mem_JJ.mpr ⟨Or.inr g2, by rw [g1, Finset.empty_union]; exact hp _ g2⟩

private lemma GG.good {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X Y p) : Good X Y p := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩ := h
  refine ⟨hX, hY, fun τ hτ => ⟨_, hp τ hτ, fun v hv => Finset.mem_image_of_mem _ hv⟩, Z, hZ, Q, a ∘ inl, a ∘ inr,
    ha.comp inl_injective, ha.comp inr_injective, h2, ?_, ?_⟩
  · rw [← Img_Img]; exact h1.trans (Red_Img ha (JJ_right hX hY))
  · intro τ hτ
    refine ⟨(τ.image inl ∪ (τ.image p).image inr).image a, Red.sub h1 (image_mem_Img (mem_JJ.mpr ?_)), fun v hv =>
      ⟨Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)),
       Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)))⟩⟩
    have e1 : lf (τ.image inl ∪ (τ.image p).image inr) = τ := by ext v; simp [mem_lf]
    have e2 : rt (τ.image inl ∪ (τ.image p).image inr) = τ.image p := by ext v; simp [mem_rt]
    rw [e1, e2, Finset.union_self]
    exact ⟨Or.inr hτ, hp τ hτ⟩

private lemma GG.fresh {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X Y p) : ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V ⊕ V' → Z), Simp Q ∧ Injective a ∧
    Red Q (Img a (JJ X Y p)) ∧ Red Q (Img (a ∘ inl) X) ∧ ∀ s, s.image a ∈ Q → s ∈ JJ X Y p := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩ := h
  have hJ := simp_JJ (p := p) hX hY
  have hA : Simp (Img a (JJ X Y p)) := simp_Img hJ
  have hA' : Simp (Img (a ∘ inl) X) := simp_Img hX
  refine ⟨Z ⊕ Z, inferInstance, JJ (Img a (JJ X Y p)) Q id, inl ∘ a, simp_JJ hA hQ, inl_injective.comp ha, ?_, ?_, ?_⟩
  · rw [← Img_Img]; exact collar_red hA hQ h1
  · have h3 : Img (a ∘ inl) X ⊆ Img a (JJ X Y p) := by rw [← Img_Img]; exact Img_mono (X_sub_JJ hp)
    have h4 : Img ((inl ∘ a) ∘ inl) X = Img (inl : Z → Z ⊕ Z) (Img (a ∘ inl) X) := by rw [Img_Img]; rfl
    rw [h4]
    exact (JJ_shrink hA hA' hQ h3).trans (collar_red hA' hQ h2)
  · intro s hs₀
    have hs : (s.image a).image (inl : Z → Z ⊕ Z) ∈ JJ (Img a (JJ X Y p)) Q id := by
      convert hs₀ using 1; ext y
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨g1, g2⟩ := mem_JJ.mp hs
    rw [lf_im_l] at g1
    rcases g1 with g1 | g1
    · rw [lf_im_l, rt_im_l, g1] at g2
      exact absurd (hQ _ g2).1 (by simp)
    · exact (image_mem_iff ha).mp g1

private lemma GG.down {V V' : Type} [Fintype V] [Fintype V'] {X X' : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X Y p) (hE : EC X X') : GG X' Y p := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩ := h
  exact ⟨hE.simp, hY, fun τ hτ => hp τ (hE.sub hτ), Z, hZ, Q, a, hQ, ha,
    h1.trans (Red_Img ha (JJ_shrink hX hE.simp hY hE.sub)),
    h2.trans (Red_Img (ha.comp inl_injective) (Relation.ReflTransGen.single hE))⟩

private lemma GG.up {V V' : Type} [Fintype V] [Fintype V'] {X X' : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : GG X' Y p) (hE : EC X X') (hp : ∀ τ ∈ X, τ.image p ∈ Y) : GG X Y p := by
  have hX : Simp X := hE.1
  have hX' := hE.simp
  have hY := h.2.1
  obtain ⟨Z, hZ, Q, a, hQ, ha, h1, h2, hf⟩ := h.fresh
  have hJ := simp_JJ (p := p) hX hY
  have hK : ∀ s ∈ Q, s ∈ Img a (JJ X Y p) → s ∈ Img a (JJ X' Y p) := by
    intro s hs hs'
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs'
    exact image_mem_Img (hf w hs)
  refine ⟨hX, hY, hp, Z, hZ, Q ∪ Img a (JJ X Y p), a, hQ.union (simp_Img hJ), ha, ?_, ?_⟩
  · have h3 := red_union (simp_Img (a := a) hJ) h1 fun s hs hs' => hK s hs' hs
    rwa [Finset.union_eq_right.mpr (Img_mono (JJ_mono hE.sub))] at h3
  · have h3 := red_union hQ (Red_Img ha (JJ_step hE hY hp)) fun s hs hs' =>
      Img_mono Finset.subset_union_left (hK s hs hs')
    have h4 : Img a (JJ X' Y p ∪ Img inl X) ∪ Q = Q ∪ Img (a ∘ inl) X := by
      ext s
      rw [Finset.mem_union, Finset.mem_union, ← Img_Img]
      constructor
      · rintro (hs | hs)
        · obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
          rcases Finset.mem_union.mp hw with hw | hw
          · exact Or.inl (Red.sub h1 (image_mem_Img hw))
          · exact Or.inr (image_mem_Img hw)
        · exact Or.inl hs
      · rintro (hs | hs)
        · exact Or.inr hs
        · exact Or.inl (Img_mono Finset.subset_union_right hs)
    rw [h4, Finset.union_comm] at h3
    refine h3.trans ?_
    have h5 := red_union (simp_Img (a := a ∘ inl) hX) h2 fun s hs hs' => by
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      rw [← Finset.image_image] at hs'
      have h6 := (mem_JJ.mp (hf _ hs')).1
      rw [lf_im_l] at h6
      rcases h6 with h6 | h6
      · exact absurd (hX w hw).1 (by simp [h6])
      · exact image_mem_Img h6
    rwa [Finset.union_eq_right.mpr (Img_mono hE.sub)] at h5

private lemma simp_of_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C : Finset (Finset V)} (h : Simp (Img a C)) : Simp C := by
  intro s hs
  obtain ⟨h1, h2⟩ := h _ (image_mem_Img hs)
  exact ⟨Finset.image_nonempty.mp h1, fun t hts ht => (image_mem_iff ha).mp (h2 _ (Finset.image_subset_image hts) (ht.image _))⟩

private lemma JJ_Img {V₁ V₂ V' : Type} [Fintype V₁] [Fintype V₂] [Fintype V'] {T : Finset (Finset V₁)} {Y : Finset (Finset V')}
    {ι : V₁ → V₂} (hι : Injective ι) {F₁ : V₁ → V'} {F₂ : V₂ → V'} (hF : ∀ u, F₂ (ι u) = F₁ u) :
    Img (Sum.map ι id) (JJ T Y F₁) = JJ (Img ι T) Y F₂ := by
  have hinj : Injective (Sum.map ι (id : V' → V')) := Sum.map_injective.mpr ⟨hι, injective_id⟩
  have e1 : ∀ w : Finset (V₁ ⊕ V'), lf (w.image (Sum.map ι id)) = (lf w).image ι := by
    intro w; ext v; simp [mem_lf]
  have e2 : ∀ w : Finset (V₁ ⊕ V'), rt (w.image (Sum.map ι id)) = rt w := by
    intro w; ext v; simp [mem_rt]
  have e3 : ∀ w : Finset (V₁ ⊕ V'), w.image (Sum.map ι id) ∈ JJ (Img ι T) Y F₂ ↔ w ∈ JJ T Y F₁ := by
    intro w
    rw [mem_JJ, mem_JJ, e1, e2, Finset.image_eq_empty, image_mem_iff hι, Finset.image_image]
    have : F₂ ∘ ι = F₁ := funext hF
    rw [this]
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    exact (e3 w).mpr hw
  · intro hs
    have h1 := (mem_JJ.mp hs).1
    have h2 : (univ.filter fun x => Sum.map ι id x ∈ s).image (Sum.map ι id) = s := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      · intro hy
        rcases y with v | v
        · rcases h1 with h1 | h1
          · have := mem_lf.mpr hy; rw [h1] at this; simp at this
          · obtain ⟨w, _, hw⟩ := mem_Img_iff.mp h1
            have := mem_lf.mpr hy
            rw [← hw] at this
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp this
            exact ⟨inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · exact ⟨inr v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [← h2] at hs ⊢
    exact image_mem_Img ((e3 _).mp hs)

private lemma GG_emb {V₁ V₂ V' : Type} [Fintype V₁] [Fintype V₂] [Fintype V'] {T : Finset (Finset V₁)} {Y : Finset (Finset V')}
    {ι : V₁ → V₂} (hι : Injective ι) {F₁ : V₁ → V'} {F₂ : V₂ → V'} (hF : ∀ u, F₂ (ι u) = F₁ u) :
    GG T Y F₁ ↔ GG (Img ι T) Y F₂ := by
  have hFF : F₂ ∘ ι = F₁ := funext hF
  constructor
  · rintro ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩
    let a₂ : V₂ ⊕ V' → Z ⊕ V₂ := fun y => match y with
      | inl v => if h : ∃ u, ι u = v then inl (a (inl h.choose)) else inr v
      | inr y => inl (a (inr y))
    have ha₂ : ∀ u, a₂ (inl (ι u)) = inl (a (inl u)) := by
      intro u
      have h : ∃ u', ι u' = ι u := ⟨u, rfl⟩
      simp only [a₂]; rw [dif_pos h, hι h.choose_spec]
    have hinj : Injective a₂ := by
      have hc : ∀ v : V₂, (∃ u, ι u = v ∧ a₂ (inl v) = inl (a (inl u))) ∨ a₂ (inl v) = inr v := by
        intro v
        by_cases h : ∃ u, ι u = v
        · obtain ⟨u, rfl⟩ := h; exact Or.inl ⟨u, rfl, ha₂ u⟩
        · right; simp only [a₂]; rw [dif_neg h]
      rintro (v | v) (w | w) hvw
      · rcases hc v with ⟨u, rfl, h3⟩ | h3 <;> rcases hc w with ⟨u', rfl, h4⟩ | h4 <;> rw [h3, h4] at hvw
        · have := inl_injective (ha (inl_injective hvw)); rw [this]
        · simp at hvw
        · simp at hvw
        · rw [inr_injective hvw]
      · have h5 : a₂ (inr w) = inl (a (inr w)) := rfl
        rcases hc v with ⟨u, rfl, h3⟩ | h3 <;> rw [h3, h5] at hvw
        · have := ha (inl_injective hvw); simp at this
        · simp at hvw
      · have h5 : a₂ (inr v) = inl (a (inr v)) := rfl
        rcases hc w with ⟨u, rfl, h3⟩ | h3 <;> rw [h3, h5] at hvw
        · have := ha (inl_injective hvw); simp at this
        · simp at hvw
      · have h5 := ha (inl_injective (show (inl (a (inr v)) : Z ⊕ V₂) = inl (a (inr w)) from hvw))
        exact congrArg inr (inr_injective h5)
    refine ⟨simp_Img hX, hY, ?_, Z ⊕ V₂, inferInstance, Img inl Q, a₂, simp_Img hQ, hinj, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hτ
      rw [Finset.image_image, hFF]; exact hp w hw
    · rw [← JJ_Img hι hF, Img_Img]
      have : a₂ ∘ Sum.map ι id = inl ∘ a := by
        funext y; rcases y with v | v
        · exact ha₂ v
        · rfl
      rw [this, ← Img_Img]
      exact Red_Img inl_injective h1
    · rw [Img_Img]
      have : (a₂ ∘ inl) ∘ ι = inl ∘ (a ∘ inl) := by funext v; exact ha₂ v
      rw [this, ← Img_Img]
      exact Red_Img inl_injective h2
  · rintro ⟨hX, hY, hp, Z, hZ, Q, a, hQ, ha, h1, h2⟩
    refine ⟨simp_of_Img hι hX, hY, ?_, Z, hZ, Q, a ∘ Sum.map ι id, hQ, ha.comp (Sum.map_injective.mpr ⟨hι, injective_id⟩), ?_, ?_⟩
    · intro τ hτ
      have := hp _ (image_mem_Img hτ)
      rwa [Finset.image_image, hFF] at this
    · rw [← Img_Img, JJ_Img hι hF]; exact h1
    · rw [Img_Img] at h2; exact h2

private lemma GG_iso {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} (hX : Simp X) (p : V ≃ V') : GG X (Img p X) p := by
  refine ⟨hX, simp_Img hX, fun τ hτ => image_mem_Img hτ, V ⊕ V', inferInstance, JJ X (Img p X) p, id, simp_JJ hX (simp_Img hX),
    injective_id, ?_, JJ_left p hX⟩
  rw [Img_id]

/-! ### Part D: spheres -/

private abbrev OO (n : ℕ) := Option (Fin 1 × Fin (n + 1))
/-- The boundary of the simplex. -/
private noncomputable def YY (n : ℕ) : Finset (Finset (OO n)) := univ.filter fun s : Finset (Option (Fin 1 × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private lemma mem_YY {n : ℕ} {s : Finset (OO n)} : s ∈ YY n ↔ s.Nonempty ∧ s.card ≤ n + 1 := by
  rw [YY, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨Finset.mem_univ _, h.1, h.2, fun a b _ _ => Subsingleton.elim _ _⟩⟩

private lemma simp_YY (n : ℕ) : Simp (YY n) := fun s hs =>
  ⟨(mem_YY.mp hs).1, fun t hts ht => mem_YY.mpr ⟨ht, (Finset.card_le_card hts).trans (mem_YY.mp hs).2⟩⟩

private lemma sph_good {n m : ℕ} {S : Finset (Finset (Fin m))} (hS : Simp S) (h : Sph n m S) : ∃ p, Good S (YY n) p := by
  obtain ⟨ψ, hΨ, h1, h2, h3⟩ := h
  have hQ : QClosed (univ.filter fun s : Finset (Option (Fin 1 × Fin (n + 1))) =>
      s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1)
      (fun N T F => GG T (YY n) F) := by
    constructor
    · intro N1 N2 ι T F1 F2 _ hF
      have : T.image (image ι) = Img ι T := by
        ext s; rw [mem_Img_iff, Finset.mem_image]
      simp only [this]
      exact GG_emb ι.injective hF
    · intro N T F σ τ hT q1 q2 q3 q4 q5
      have hT' : Simp T := fun s hs => ⟨(hT s hs).1, (hT s hs).2.1⟩
      have hE : EC T ((T.erase σ).erase τ) := EC_mk hT' σ τ q1 q2 q3 q4 q5 fun s => by rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' := h.down hE
        convert h'
      · have h' : GG ((T.erase σ).erase τ) (YY n) F := by convert h
        refine h'.up hE fun τ hτ => ?_
        have h4 := (Finset.mem_filter.mp (hT τ hτ).2.2).2
        refine mem_YY.mpr ⟨?_, ?_⟩
        · convert h4.1
        · convert h4.2.1
  have hb := geom_bridge_Q (n := n) (r := 1) 0 hQ m S (fun σ hσ => hS σ hσ) ψ hΨ h1 h2 h3
  refine ⟨_, (hb.mp ?_).good⟩
  let f0 : Fin (n + 2) → OO n := Fin.cases (motive := fun _ => OO n) none fun k => some (0, k)
  let e : Fin (n + 2) ≃ OO n :=
    { toFun := f0
      invFun := fun o => match o with | none => 0 | some (_, k) => k.succ
      left_inv := fun i => by cases i using Fin.cases <;> rfl
      right_inv := fun o => by
        rcases o with _ | ⟨i, k⟩
        · rfl
        · have : i = 0 := Subsingleton.elim _ _
          subst this; rfl }
  have hS0 : Simp (univ.filter fun s : Finset (Fin (n + 2)) => s.Nonempty ∧ s.card ≤ n + 1) := by
    intro s hs
    have h4 := (Finset.mem_filter.mp hs).2
    exact ⟨h4.1, fun t hts ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, (Finset.card_le_card hts).trans h4.2⟩⟩
  have h5 := GG_iso hS0 e
  have h6 : Img e (univ.filter fun s : Finset (Fin (n + 2)) => s.Nonempty ∧ s.card ≤ n + 1) = YY n := by
    ext s
    rw [mem_Img_equiv, Finset.mem_filter, mem_YY, Finset.image_nonempty, Finset.card_image_of_injective _ e.symm.injective]
    simp
  rw [h6] at h5
  exact h5

/-! ### Part E: suspensions glued at the base point -/

section Susp
variable {I : Type} [Fintype I]

private abbrev SV (B : I → Type) := Option (Σ i, Option (B i))
private def ap {B : I → Type} (b : Bool) (i : I) : SV B := if b then none else some ⟨i, none⟩
private def lb {B : I → Type} (i : I) (u : B i) : SV B := some ⟨i, some u⟩
private def FT {B : I → Type} (b : Bool) (i : I) (σ : Finset (B i)) (s : Finset (SV B)) : Prop :=
  ∀ y ∈ s, y = ap b i ∨ ∃ u ∈ σ, y = lb i u
private noncomputable def SW {B : I → Type} [∀ i, Fintype (B i)] (C : ∀ i, Bool → Finset (Finset (B i))) : Finset (Finset (SV B)) :=
  univ.filter fun s => s.Nonempty ∧ ((∀ y ∈ s, y = none) ∨ ∃ i b, ∃ σ ∈ C i b, FT b i σ s)

private lemma mem_SW {B : I → Type} [∀ i, Fintype (B i)] {C : ∀ i, Bool → Finset (Finset (B i))} {s} :
    s ∈ SW C ↔ s.Nonempty ∧ ((∀ y ∈ s, y = none) ∨ ∃ i b, ∃ σ ∈ C i b, FT b i σ s) := by simp [SW]

private lemma FT.mono {B : I → Type} {b : Bool} {i : I} {σ : Finset (B i)} {s t : Finset (SV B)} (h : FT b i σ s) (ht : t ⊆ s) : FT b i σ t :=
  fun y hy => h y (ht hy)

private lemma simp_SW {B : I → Type} [∀ i, Fintype (B i)] {C : ∀ i, Bool → Finset (Finset (B i))} : Simp (SW C) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_SW.mp hs
  refine ⟨h1, fun t hts ht => mem_SW.mpr ⟨ht, h2.imp (fun h y hy => h y (hts hy)) ?_⟩⟩
  rintro ⟨i, b, σ, hσ, h⟩
  exact ⟨i, b, σ, hσ, h.mono hts⟩

private lemma lb_ne {B : I → Type} (b : Bool) (i j : I) (u : B i) : lb i u ≠ (ap b j : SV B) := by
  cases b <;> simp [lb, ap]
  rintro rfl; simp
private lemma lb_none {B : I → Type} (i : I) (u : B i) : lb i u ≠ (none : SV B) := by simp [lb]
private lemma lb_inj {B : I → Type} {i : I} {u v : B i} (h : (lb i u : SV B) = lb i v) : u = v := by
  simpa [lb] using h
private lemma lb_idx {B : I → Type} {i j : I} {u : B i} {v : B j} (h : (lb i u : SV B) = lb j v) : i = j := by
  simp only [lb, Option.some.injEq, Sigma.mk.injEq] at h; exact h.1

private lemma SW_step {B : I → Type} [∀ i, Fintype (B i)] {C C' : ∀ i, Finset (Finset (B i))} (i₀ : I)
    (hne : ∀ i, i ≠ i₀ → C i = C' i) (hE : EC (C i₀) (C' i₀)) : Red (SW fun i _ => C i) (SW fun i _ => C' i) := by
  have hC' := hE.simp
  have hCC := hE.sub
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
  have hm := EC_mem hdef
  obtain ⟨x₀, hx₀, hσ⟩ : ∃ x₀, x₀ ∉ τ ∧ insert x₀ τ = σ := by
    obtain ⟨x₀, hx, hx'⟩ := Finset.exists_of_ssubset h3
    refine ⟨x₀, hx', Finset.eq_of_subset_of_card_le (Finset.insert_subset hx h3.subset) ?_⟩
    rw [Finset.card_insert_of_notMem hx', h4]
  obtain ⟨v₀, hv₀⟩ := (hC τ h2).1
  have hx₀σ : x₀ ∈ σ := hσ ▸ Finset.mem_insert_self _ _
  have key : ∀ s ∈ SW (fun i _ => C i), s ∉ SW (fun i _ => C' i) → (∃ b, FT b i₀ σ s) ∧ ∀ u ∈ τ, lb i₀ u ∈ s := by
    intro s hs hs'
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    have no : ∀ i b, ∀ ρ ∈ C' i, ¬ FT b i ρ s := fun i b ρ hρ h => hs' (mem_SW.mpr ⟨g1, Or.inr ⟨i, b, ρ, hρ, h⟩⟩)
    rcases g2 with g2 | ⟨i, b, ρ, hρ, g2⟩
    · exact (hs' (mem_SW.mpr ⟨g1, Or.inl g2⟩)).elim
    by_cases hi : i = i₀
    · subst hi
      have hρ' : ρ = σ ∨ ρ = τ := by
        by_contra hc; rw [not_or] at hc
        exact no i b ρ ((hm _).mpr ⟨hc.2, hc.1, hρ⟩) g2
      have g3 : FT b i σ s := by
        rcases hρ' with rfl | rfl
        · exact g2
        · exact fun y hy => (g2 y hy).imp id fun ⟨u, hu, h⟩ => ⟨u, h3.subset hu, h⟩
      refine ⟨⟨b, g3⟩, fun u hu => ?_⟩
      by_contra hus
      have hxu : x₀ ≠ u := fun h => hx₀ (h ▸ hu)
      have hxe : x₀ ∈ σ.erase u := Finset.mem_erase.mpr ⟨hxu, hx₀σ⟩
      refine no i b (σ.erase u) ((hm _).mpr ⟨fun h => hx₀ (h ▸ hxe), fun h => ?_, (hC σ h1).2 _ (Finset.erase_subset _ _) ⟨_, hxe⟩⟩) ?_
      · have := h3.subset hu
        rw [← h] at this; exact Finset.notMem_erase _ _ this
      · intro y hy
        refine (g3 y hy).imp id ?_
        rintro ⟨w, hw, rfl⟩
        exact ⟨w, Finset.mem_erase.mpr ⟨fun h => hus (h ▸ hy), hw⟩, rfl⟩
    · exact (no i b ρ (hne i hi ▸ hρ) g2).elim
  refine matchRed simp_SW simp_SW ?_ (fun _ => ()) (fun _ => lb i₀ x₀) (fun _ _ _ => le_rfl) ?_ ?_
  · intro s hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    refine mem_SW.mpr ⟨g1, g2.imp id ?_⟩
    rintro ⟨i, b, ρ, hρ, h⟩
    refine ⟨i, b, ρ, ?_, h⟩
    by_cases hi : i = i₀
    · subst hi; exact hCC hρ
    · rw [hne i hi]; exact hρ
  · intro s hs hs'
    obtain ⟨⟨b, g1⟩, g2⟩ := key s hs hs'
    refine ⟨mem_SW.mpr ⟨Finset.insert_nonempty _ _, Or.inr ⟨i₀, b, σ, h1, fun y hy => ?_⟩⟩, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr ⟨x₀, hx₀σ, rfl⟩
    · exact g1 y hy
  · intro s hs hs'
    obtain ⟨⟨b, g1⟩, g2⟩ := key s hs hs'
    have g3 : ∀ u ∈ τ, lb i₀ u ∈ s.erase (lb i₀ x₀) := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hx₀ (lb_inj h ▸ hu), g2 u hu⟩
    refine ⟨⟨_, g3 v₀ hv₀⟩, fun hc => ?_, rfl⟩
    obtain ⟨_, g4 | ⟨i, b', ρ, hρ, g4⟩⟩ := mem_SW.mp hc
    · exact lb_none _ _ (g4 _ (g3 v₀ hv₀))
    · have hi : i₀ = i := by
        rcases g4 _ (g3 v₀ hv₀) with h | ⟨u, _, h⟩
        · exact (lb_ne _ _ _ _ h).elim
        · exact lb_idx h
      subst hi
      refine ((hm τ).mp ((hC' ρ hρ).2 τ (fun u hu => ?_) ⟨v₀, hv₀⟩)).1 rfl
      rcases g4 _ (g3 u hu) with h | ⟨w, hw, h⟩
      · exact (lb_ne _ _ _ _ h).elim
      · exact lb_inj h ▸ hw

private lemma SW_one {B : I → Type} [∀ i, Fintype (B i)] {C : ∀ i, Finset (Finset (B i))} (i₀ : I) {E : Finset (Finset (B i₀))}
    (h : Red (C i₀) E) : Red (SW fun i _ => C i) (SW fun i _ => Function.update C i₀ E i) := by
  induction h with
  | refl => rw [Function.update_eq_self]
  | tail _ hE ih =>
    refine ih.trans (SW_step i₀ (fun i hi => ?_) ?_)
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · rw [Function.update_self, Function.update_self]; exact hE

private lemma SW_red {B : I → Type} [∀ i, Fintype (B i)] {C C' : ∀ i, Finset (Finset (B i))} (h : ∀ i, Red (C i) (C' i)) :
    Red (SW fun i _ => C i) (SW fun i _ => C' i) := by
  have h' : ∀ J : Finset I, Red (SW fun i _ => C i) (SW fun i _ => (fun j => if j ∈ J then C' j else C j) i) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, if_false]; exact Relation.ReflTransGen.refl
    | insert i₀ J hi ih =>
      have h1 := SW_one (C := fun j => if j ∈ J then C' j else C j) i₀ (E := C' i₀) (by simp only [if_neg hi]; exact h i₀)
      have h2 : Function.update (fun j => if j ∈ J then C' j else C j) i₀ (C' i₀) = fun j => if j ∈ insert i₀ J then C' j else C j := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      rw [h2] at h1
      exact ih.trans h1
  have := h' univ
  simpa using this

private def mS {B B' : I → Type} (a : ∀ i, B i → B' i) : SV B → SV B'
  | none => none
  | some ⟨i, none⟩ => some ⟨i, none⟩
  | some ⟨i, some u⟩ => some ⟨i, some (a i u)⟩

private lemma mS_ap {B B' : I → Type} (a : ∀ i, B i → B' i) (b : Bool) (i : I) : mS a (ap b i) = ap b i := by
  cases b <;> rfl
private lemma mS_lb {B B' : I → Type} (a : ∀ i, B i → B' i) (i : I) (u : B i) : mS a (lb i u) = lb i (a i u) := rfl

private lemma mS_inj {B B' : I → Type} {a : ∀ i, B i → B' i} (ha : ∀ i, Injective (a i)) : Injective (mS a) := by
  rintro (_ | ⟨i, _ | u⟩) (_ | ⟨j, _ | v⟩) h
  · rfl
  · simp [mS] at h
  · simp [mS] at h
  · simp [mS] at h
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; simp at h
  · simp [mS] at h
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; simp at h
  · simp only [mS, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' := ha i (by simpa using h)
    rw [h']

private lemma Img_SW {B B' : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (B' i)] {a : ∀ i, B i → B' i} (ha : ∀ i, Injective (a i))
    (C : ∀ i, Finset (Finset (B i))) : Img (mS a) (SW fun i _ => C i) = SW fun i _ => Img (a i) (C i) := by
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hw
    refine mem_SW.mpr ⟨g1.image _, ?_⟩
    rcases g2 with g2 | ⟨i, b, σ, hσ, g2⟩
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [g2 x hx]; rfl
    · right
      refine ⟨i, b, _, image_mem_Img hσ, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl (mS_ap a b i)
      · exact Or.inr ⟨_, Finset.mem_image_of_mem _ hu, rfl⟩
  · intro hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    have hr : ∀ y ∈ s, ∃ x, mS a x = y := by
      intro y hy
      rcases g2 with g2 | ⟨i, b, σ, hσ, g2⟩
      · exact ⟨none, (g2 y hy).symm⟩
      · rcases g2 y hy with rfl | ⟨u, hu, rfl⟩
        · exact ⟨_, mS_ap a b i⟩
        · obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hσ
          obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨lb i u', rfl⟩
    have h2 : (univ.filter fun x => mS a x ∈ s).image (mS a) = s := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, rfl⟩ := hr y hy
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [← h2]
    refine image_mem_Img (mem_SW.mpr ⟨?_, ?_⟩)
    · rw [← h2] at g1; exact Finset.image_nonempty.mp g1
    · rcases g2 with g2 | ⟨i, b, σ, hσ, g2⟩
      · left; intro x hx
        have := g2 _ (Finset.mem_filter.mp hx).2
        exact mS_inj ha this
      · right
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
        refine ⟨i, b, w, hw, fun x hx => ?_⟩
        rcases g2 _ (Finset.mem_filter.mp hx).2 with h | ⟨u, hu, h⟩
        · left; rw [← mS_ap a b i] at h; exact mS_inj ha h
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
          right; exact ⟨u', hu', mS_inj ha h⟩

private lemma Good_SW {L O : Type} [Fintype L] [Fintype O] {S : I → Finset (Finset L)} {Y : Finset (Finset O)} {p : I → L → O}
    (h : ∀ i, Good (S i) Y (p i)) :
    Good (SW (B := fun _ => L) fun i _ => S i) (SW (B := fun _ : I => O) fun _ _ => Y) (mS p) := by
  choose h1 h2 h3 Z hZ Q a b ha hb hQa hQb hc using h
  refine ⟨simp_SW, simp_SW, ?_, SV Z, inferInstance, SW fun i _ => Q i, mS a, mS b, mS_inj ha, mS_inj hb, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨τ.image (mS p), ?_, fun v hv => Finset.mem_image_of_mem _ hv⟩
    obtain ⟨g1, g2⟩ := mem_SW.mp hτ
    refine mem_SW.mpr ⟨g1.image _, ?_⟩
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [g2 x hx]; rfl
    · right
      obtain ⟨w, hw, h4⟩ := h3 i σ hσ
      refine ⟨i, c, w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl (mS_ap p c i)
      · exact Or.inr ⟨_, h4 u hu, rfl⟩
  · rw [Img_SW ha]; exact SW_red hQa
  · rw [Img_SW hb]; exact SW_red hQb
  · intro τ hτ
    refine ⟨τ.image (mS a) ∪ τ.image (mS b ∘ mS p), ?_, fun v hv =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
       Finset.mem_union_right _ (Finset.mem_image_of_mem (mS b ∘ mS p) hv)⟩⟩
    have hsplit : ∀ y ∈ τ.image (mS a) ∪ τ.image (mS b ∘ mS p), ∃ x ∈ τ, y = mS a x ∨ y = mS b (mS p x) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inl rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inr rfl⟩
    obtain ⟨g1, g2⟩ := mem_SW.mp hτ
    refine mem_SW.mpr ⟨(g1.image _).mono Finset.subset_union_left, ?_⟩
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · left; intro y hy
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rw [g2 x hx] at hy
      rcases hy with rfl | rfl <;> rfl
    · right
      obtain ⟨w, hw, h4⟩ := hc i σ hσ
      refine ⟨i, c, w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
      · rw [mS_ap, mS_ap, mS_ap] at hy
        left; exact hy.elim id id
      · right
        rcases hy with rfl | rfl
        · exact ⟨_, (h4 u hu).1, rfl⟩
        · exact ⟨_, (h4 u hu).2, rfl⟩
end Susp

/-! ### Part F: the standard wedge -/

private noncomputable def WS (r k : ℕ) : Finset (Finset (Option (Fin r × Fin (k + 1)))) := univ.filter (W r k)
private lemma mem_WS {r k : ℕ} {s} : s ∈ WS r k ↔ W r k s := by simp [WS]
private lemma simp_WS (r k : ℕ) : Simp (WS r k) := fun s hs =>
  ⟨(mem_WS.mp hs).1, fun t hts ht => mem_WS.mpr (W_mono (mem_WS.mp hs) hts ht)⟩

private lemma lb_mem_FT {I : Type} [Fintype I] {B : I → Type} {b : Bool} {i : I} {σ : Finset (B i)} {s : Finset (SV B)} (h : FT b i σ s) {j : I} {u : B j}
    (hu : lb j u ∈ s) : ∃ v ∈ σ, (lb j u : SV B) = lb i v := by
  rcases h _ hu with h | h
  · exact (lb_ne _ _ _ _ h).elim
  · exact h

private lemma wedge_good (r k : ℕ) : ∃ g, Good (SW (B := fun _ : Fin r => OO k) fun _ _ => YY k) (WS r (k + 1)) g := by
  have hcard : Fintype.card (OO k) = k + 2 := by simp
  let e : Fin (k + 1 + 1) ≃ OO k := (Fintype.equivFinOfCardEq hcard).symm
  let Bt : Fin r → Type := fun _ => OO k
  let F : Finset (Finset (OO k)) := univ.filter fun s => s.Nonempty
  let D : ∀ i : Fin r, Bool → Finset (Finset (OO k)) := fun _ b => if b then YY k else F
  let b : Option (Fin r × Fin (k + 1 + 1)) → SV Bt := fun y => match y with
    | none => none
    | some (i, c) => lb (B := Bt) i (e c)
  let g : SV Bt → Option (Fin r × Fin (k + 1 + 1)) := fun y => match y with
    | none => none
    | some ⟨i, none⟩ => some (i, 0)
    | some ⟨i, some o⟩ => some (i, e.symm o)
  have hglb : ∀ i o, g (lb (B := Bt) i o) = some (i, e.symm o) := fun _ _ => rfl
  have hblb : ∀ i c, b (some (i, c)) = lb (B := Bt) i (e c) := fun _ _ => rfl
  have hbg : ∀ i (o : OO k), b (g (lb (B := Bt) i o)) = lb (B := Bt) i o := by
    intro i o; rw [hglb, hblb, Equiv.apply_symm_apply]
  have hbinj : Injective b := by
    rintro (_ | ⟨i, c⟩) (_ | ⟨j, d⟩) h
    · rfl
    · exact (lb_none (B := Bt) _ _ h.symm).elim
    · exact (lb_none (B := Bt) _ _ h).elim
    · have h' : lb (B := Bt) i (e c) = lb (B := Bt) j (e d) := h
      obtain rfl := lb_idx h'
      rw [e.injective (lb_inj (B := Bt) h')]
  have hYF : YY k ⊆ F := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_YY.mp hs).1⟩
  have huF : (univ : Finset (OO k)) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩
  have hsub : SW (B := Bt) (fun _ _ => YY k) ⊆ SW (B := Bt) D := by
    intro s hs
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    refine mem_SW.mpr ⟨g1, g2.imp id ?_⟩
    rintro ⟨i, c, σ, hσ, h⟩
    refine ⟨i, c, σ, ?_, h⟩
    cases c
    · exact hYF hσ
    · exact hσ
  -- the standard wedge inside the comparison complex
  have hW1 : ∀ t, W r (k + 1) t → t.image b ∈ SW (B := Bt) D := by
    rintro t ⟨g1, g2, g3⟩
    refine mem_SW.mpr ⟨g1.image _, ?_⟩
    by_cases h0 : ∀ y ∈ t, y = none
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [h0 x hx]
    · push Not at h0
      obtain ⟨y₀, hy₀, hn⟩ := h0
      obtain ⟨⟨i, c₀⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hn
      right
      by_cases hN : none ∈ t
      · refine ⟨i, true, univ.filter fun o => some (i, e.symm o) ∈ t, ?_, ?_⟩
        · change _ ∈ YY k
          refine mem_YY.mpr ⟨⟨e c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy₀⟩⟩, ?_⟩
          have h1 : ((univ.filter fun o => some (i, e.symm o) ∈ t).image fun o => some (i, e.symm o)) ⊆ t.erase none := by
            intro y hy
            obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_erase.mpr ⟨by simp, (Finset.mem_filter.mp ho).2⟩
          have h2 := Finset.card_le_card h1
          rw [Finset.card_image_of_injective _ (fun o o' h => by simpa using h), Finset.card_erase_of_mem hN] at h2
          refine le_trans (le_of_eq ?_) (h2.trans (by omega : t.card - 1 ≤ k + 1))
          congr
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases x with _ | ⟨j, c⟩
          · exact Or.inl rfl
          · obtain rfl : j = i := g3 (j, c) (i, c₀) hx hy₀
            exact Or.inr ⟨e c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, rfl⟩
      · refine ⟨i, false, univ, huF, fun y hy => ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rcases x with _ | ⟨j, c⟩
        · exact (hN hx).elim
        · obtain rfl : j = i := g3 (j, c) (i, c₀) hx hy₀
          exact Or.inr ⟨e c, Finset.mem_univ _, rfl⟩
  have hW2 : ∀ s ∈ SW (B := Bt) D, (∀ i, (some ⟨i, none⟩ : SV Bt) ∉ s) → s ∈ Img b (WS r (k + 1)) := by
    intro s hs hq
    have h1 : (s.image g).image b = s := by
      rw [Finset.image_image]
      refine (Finset.image_congr (g := id) fun y hy => ?_).trans Finset.image_id
      rcases y with _ | ⟨i, _ | o⟩
      · rfl
      · exact (hq i hy).elim
      · exact hbg i o
    rw [← h1]
    refine image_mem_Img (mem_WS.mpr ?_)
    obtain ⟨g1, g2⟩ := mem_SW.mp hs
    refine ⟨g1.image _, ?_⟩
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · have h2 : s.image g ⊆ {none} := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [g2 x hx]; simp [g]
      refine ⟨(Finset.card_le_card h2).trans (by simp), fun a b' ha hb' => ?_⟩
      have := h2 ha; simp at this
    · cases c
      · have h2 : s.image g ⊆ (univ : Finset (Fin (k + 1 + 1))).image fun c => some (i, c) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
          · exact (hq i hx).elim
          · exact Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, rfl⟩
        refine ⟨(Finset.card_le_card h2).trans (Finset.card_image_le.trans (by simp)), fun a b' ha hb' => ?_⟩
        obtain ⟨_, _, h3⟩ := Finset.mem_image.mp (h2 ha)
        obtain ⟨_, _, h4⟩ := Finset.mem_image.mp (h2 hb')
        rw [← Option.some.inj h3, ← Option.some.inj h4]
      · have hσ' : σ ∈ YY k := hσ
        have h2 : s.image g ⊆ insert none (σ.image fun o => some (i, e.symm o)) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rcases g2 x hx with rfl | ⟨u, hu, rfl⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        have h5 : ∀ a, some a ∈ s.image g → a.1 = i := by
          intro a ha
          rcases Finset.mem_insert.mp (h2 ha) with h | h
          · simp at h
          · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h
            rw [← Option.some.inj h3]
        refine ⟨(Finset.card_le_card h2).trans ((Finset.card_insert_le _ _).trans ?_), fun a b' ha hb' => (h5 a ha).trans (h5 b' hb').symm⟩
        exact Nat.succ_le_succ (Finset.card_image_le.trans (mem_YY.mp hσ').2)
  have hq0 : ∀ s ∈ Img b (WS r (k + 1)), ∀ i, (some ⟨i, none⟩ : SV Bt) ∉ s := by
    intro s hs i hi
    obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hi
    rcases x with _ | ⟨j, c⟩
    · simp [b] at hx
    · exact lb_ne (B := Bt) false j i (e c) hx
  have hqt : ∀ s ∈ SW (B := Bt) D, ∀ i, (some ⟨i, none⟩ : SV Bt) ∈ s → FT (B := Bt) false i univ s := by
    intro s hs i hi
    obtain ⟨_, g2 | ⟨j, c, σ, hσ, g2⟩⟩ := mem_SW.mp hs
    · have := g2 _ hi; simp at this
    · have h1 : (some ⟨i, none⟩ : SV Bt) = ap c j := by
        rcases g2 _ hi with h | ⟨u, _, h⟩
        · exact h
        · exact (lb_ne (B := Bt) false j i u h.symm).elim
      cases c
      · obtain rfl : i = j := by simp only [ap] at h1; simpa using h1
        exact fun y hy => (g2 y hy).imp id fun ⟨u, _, h⟩ => ⟨u, Finset.mem_univ _, h⟩
      · simp [ap] at h1
  refine ⟨g, simp_SW, simp_WS _ _, ?_, SV Bt, inferInstance, SW (B := Bt) D, id, b, injective_id, hbinj, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨_, g2 | ⟨i, c, σ, hσ, g2⟩⟩ := mem_SW.mp hτ
    · refine ⟨{none}, mem_WS.mpr ⟨by simp, by simp, fun a b' ha => by simp at ha⟩, fun v hv => ?_⟩
      rw [g2 v hv]; simp [g]
    · cases c
      · refine ⟨(univ : Finset (Fin (k + 1 + 1))).image fun c => some (i, c), mem_WS.mpr ⟨Finset.univ_nonempty.image _,
          Finset.card_image_le.trans (by simp), fun a b' ha hb' => ?_⟩, fun v hv => ?_⟩
        · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp ha
          obtain ⟨_, _, h4⟩ := Finset.mem_image.mp hb'
          rw [← Option.some.inj h3, ← Option.some.inj h4]
        · rcases g2 v hv with rfl | ⟨u, hu, rfl⟩
          · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨e.symm u, Finset.mem_univ _, rfl⟩
      · have h5 : ∀ a, some a ∈ insert none (σ.image fun o => some (i, e.symm o)) → a.1 = i := by
          intro a ha
          rcases Finset.mem_insert.mp ha with h | h
          · simp at h
          · obtain ⟨_, _, h3⟩ := Finset.mem_image.mp h
            rw [← Option.some.inj h3]
        refine ⟨insert none (σ.image fun o => some (i, e.symm o)), mem_WS.mpr ⟨Finset.insert_nonempty _ _,
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (mem_YY.mp hσ).2)),
          fun a b' ha hb' => (h5 a ha).trans (h5 b' hb').symm⟩, fun v hv => ?_⟩
        rcases g2 v hv with rfl | ⟨u, hu, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  · -- toggle the cone point over a full simplex
    have h0 : Img id (SW (B := Bt) fun _ _ => YY k) = SW (B := Bt) fun _ _ => YY k := Img_id _
    refine Eq.subst (motive := fun X => Red (SW (B := Bt) D) X) h0.symm ?_
    let t : SV Bt → SV Bt := fun y => match y with
      | none => none
      | some ⟨i, _⟩ => some ⟨i, none⟩
    have key : ∀ s ∈ SW (B := Bt) D, s ∉ SW (B := Bt) (fun _ _ => YY k) → ∃ i, FT (B := Bt) false i univ s ∧ ∀ o, lb (B := Bt) i o ∈ s := by
      intro s hs hs'
      obtain ⟨g1, g2 | ⟨i, c, σ, hσ, g2⟩⟩ := mem_SW.mp hs
      · exact (hs' (mem_SW.mpr ⟨g1, Or.inl g2⟩)).elim
      · cases c
        · have g3 : FT (B := Bt) false i univ s := fun y hy => (g2 y hy).imp id fun ⟨u, _, h⟩ => ⟨u, Finset.mem_univ _, h⟩
          refine ⟨i, g3, fun o => ?_⟩
          by_contra ho
          refine hs' (mem_SW.mpr ⟨g1, Or.inr ⟨i, false, univ.erase o, mem_YY.mpr ?_, fun y hy => ?_⟩⟩)
          · have h1 : (univ.erase o : Finset (OO k)).card = k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; rfl
            exact ⟨Finset.card_pos.mp (by omega), h1.le⟩
          · refine (g3 y hy).imp id ?_
            rintro ⟨u, _, rfl⟩
            exact ⟨u, Finset.mem_erase.mpr ⟨fun h => ho (h ▸ hy), Finset.mem_univ _⟩, rfl⟩
        · exact (hs' (mem_SW.mpr ⟨g1, Or.inr ⟨i, true, σ, hσ, g2⟩⟩)).elim
    refine togg simp_SW simp_SW hsub (fun y => ∃ i o, y = lb (B := Bt) i o) t ?_ ?_ ?_
    · rintro _ ⟨i, o, rfl⟩ ⟨j, u, h⟩
      exact lb_ne (B := Bt) false j i u h.symm
    · intro s hs hs'
      obtain ⟨i, _, h⟩ := key s hs hs'
      exact ⟨_, h none, i, none, rfl⟩
    · rintro s hs hs' _ hy ⟨j, o, rfl⟩
      obtain ⟨i, h1, h2⟩ := key s hs hs'
      obtain ⟨_, _, h3⟩ := lb_mem_FT h1 hy
      obtain rfl := lb_idx h3
      have ht : t (lb (B := Bt) j o) = some ⟨j, none⟩ := rfl
      rw [ht]
      constructor
      · refine mem_SW.mpr ⟨Finset.insert_nonempty _ _, Or.inr ⟨j, false, univ, huF, fun y hy => ?_⟩⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · exact h1 y hy
      · intro hc
        have h4 : ∀ o, lb (B := Bt) j o ∈ s.erase (some ⟨j, none⟩) := fun o =>
          Finset.mem_erase.mpr ⟨lb_ne (B := Bt) false j j o, h2 o⟩
        obtain ⟨_, g2 | ⟨i, c, σ, hσ, g2⟩⟩ := mem_SW.mp hc
        · exact lb_none (B := Bt) _ _ (g2 _ (h4 none))
        · obtain ⟨_, _, h5⟩ := lb_mem_FT g2 (h4 none)
          obtain rfl := lb_idx h5
          have h6 : σ = univ := by
            refine Finset.eq_univ_iff_forall.mpr fun o => ?_
            obtain ⟨v, hv, h7⟩ := lb_mem_FT g2 (h4 o)
            exact lb_inj h7 ▸ hv
          have h7 := (mem_YY.mp hσ).2
          rw [h6, Finset.card_univ, hcard] at h7
          omega
  · let t : SV Bt → SV Bt := fun y => match y with
      | none => none
      | some ⟨i, _⟩ => lb (B := Bt) i (e 0)
    refine togg simp_SW (simp_Img (simp_WS _ _)) ?_ (fun y => ∃ i, y = (some ⟨i, none⟩ : SV Bt)) t ?_ ?_ ?_
    · intro s hs
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      exact hW1 w (mem_WS.mp hw)
    · rintro _ ⟨i, rfl⟩ ⟨j, h⟩
      exact lb_ne (B := Bt) false i j (e 0) h
    · intro s hs hs'
      by_contra hc; push Not at hc
      exact hs' (hW2 s hs fun i hi => hc _ hi i rfl)
    · rintro s hs hs' _ hy ⟨i, rfl⟩
      have h1 := hqt s hs i hy
      have ht : t (some ⟨i, none⟩) = lb (B := Bt) i (e 0) := rfl
      rw [ht]
      constructor
      · refine mem_SW.mpr ⟨Finset.insert_nonempty _ _, Or.inr ⟨i, false, univ, huF, fun y hy => ?_⟩⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr ⟨_, Finset.mem_univ _, rfl⟩
        · exact h1 y hy
      · intro hc
        exact hq0 _ hc i (Finset.mem_erase.mpr ⟨(lb_ne (B := Bt) false i i (e 0)).symm, hy⟩)
  · intro τ hτ
    obtain ⟨g1, g2⟩ := mem_SW.mp hτ
    have hn : b (g none) = none := rfl
    rcases g2 with g2 | ⟨i, c, σ, hσ, g2⟩
    · refine ⟨τ, hsub hτ, fun v hv => ?_⟩
      have h1 := g2 v hv
      subst h1
      exact ⟨hv, hv⟩
    · cases c
      · refine ⟨insert (some ⟨i, none⟩) ((univ : Finset (OO k)).image fun o => lb (B := Bt) i o), mem_SW.mpr ⟨Finset.insert_nonempty _ _,
          Or.inr ⟨i, false, univ, huF, fun y hy => ?_⟩⟩, fun v hv => ?_⟩
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Or.inl rfl
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
            exact Or.inr ⟨u, Finset.mem_univ _, rfl⟩
        · have hl : ∀ o, lb (B := Bt) i o ∈ insert (some ⟨i, none⟩) ((univ : Finset (OO k)).image fun o => lb (B := Bt) i o) := fun o =>
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ o))
          rcases g2 v hv with rfl | ⟨u, _, rfl⟩
          · exact ⟨Finset.mem_insert_self _ _, hl (e 0)⟩
          · exact ⟨hl u, by rw [hbg]; exact hl u⟩
      · refine ⟨τ, hsub hτ, fun v hv => ?_⟩
        rcases g2 v hv with rfl | ⟨u, _, rfl⟩
        · exact ⟨hv, hv⟩
        · exact ⟨hv, by rw [hbg]; exact hv⟩

/-! ### Part G: towers -/

private lemma push {n₀ D : ℕ} (hn : n₀ ≤ D) (x : ℕ → TT) (hx : ∀ j, n₀ ≤ j → j < D → Lay j (x j) (x (j + 1))) (t₀ : TT)
    (h : ∃ p, Good (x n₀).2 t₀.2 p) :
    ∃ u : ℕ → TT, u n₀ = t₀ ∧ (∀ j, n₀ ≤ j → j < D → Lay j (u j) (u (j + 1))) ∧ ∃ p, Good (x D).2 (u D).2 p := by
  obtain ⟨u, hu0, hu⟩ := chain (n₀ := n₀) (D := D) (fun j t => ∃ p, Good (x j).2 t.2 p) t₀ h (by
    rintro j ⟨b', Y'⟩ hj hjD ⟨p', hG'⟩
    obtain ⟨r₄, m₄, S₄, f₄, e₄, hq⟩ := hx j hj hjD
    obtain ⟨o1, o2, o3, o4⟩ := (lay_iff hG'.1).mp hq
    have hG3 := (hG'.att o2).left e₄
    rw [← o4] at hG3
    exact lay_mk hG'.2.1 o1 (legal_comp hG'.2.2.1 o2) o3 hG3)
  exact ⟨u, hu0, fun j hj hjD => (hu j hj).2 hjD, (hu D hn).1 le_rfl⟩

private lemma att_point {a r m : ℕ} {X : Finset (Finset (Fin a))} (v₀ : Fin a) (hv : ∀ v, v = v₀) (hX : {v₀} ∈ X)
    {S : Fin r → Finset (Finset (Fin m))} (hS : ∀ i, Simp (S i)) (f : Fin r → Fin m → Fin a) :
    ∃ h : SV (fun _ : Fin r => Fin m) ≃ Fin a ⊕ Fin r × Option (Fin m), Att X S f = Img h (SW (B := fun _ => Fin m) fun i _ => S i) := by
  let h : SV (fun _ : Fin r => Fin m) ≃ Fin a ⊕ Fin r × Option (Fin m) :=
    { toFun := fun y => match y with | none => inl v₀ | some ⟨i, x⟩ => inr (i, x)
      invFun := fun y => match y with | inl _ => none | inr (i, x) => some ⟨i, x⟩
      left_inv := by rintro (_ | ⟨i, x⟩) <;> rfl
      right_inv := by
        rintro (v | ⟨i, x⟩)
        · rw [hv v]
        · rfl }
  refine ⟨h, ?_⟩
  have hl : ∀ i u, h (lb (B := fun _ : Fin r => Fin m) i u) = inr (i, some u) := fun _ _ => rfl
  have h0 : h none = inl v₀ := rfl
  have h1 : ∀ i, h (some ⟨i, none⟩) = inr (i, none) := fun _ => rfl
  ext s
  rw [mem_Att, mem_Img_equiv, mem_SW, Finset.image_nonempty]
  refine and_congr_right fun hne => ?_
  constructor
  · rintro (⟨w, _, hb⟩ | ⟨i, σ, hσ, hc⟩ | ⟨i, σ, hσ, t, hc⟩)
    · left; intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, _, rfl⟩ := hb x hx
      rfl
    · right
      refine ⟨i, false, σ, hσ, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases hc x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · right
      refine ⟨i, true, σ, hσ, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases hc x hx with ⟨u, hu, _, rfl⟩ | ⟨u, _, _, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inl rfl
  · have hback : ∀ x ∈ s, h.symm x ∈ s.image h.symm := fun x hx => Finset.mem_image_of_mem _ hx
    have hsy : ∀ x y, h.symm x = y → x = h y := fun x y e => by rw [← e, Equiv.apply_symm_apply]
    rintro (hb | ⟨i, b, σ, hσ, hc⟩)
    · left
      refine ⟨_, hX, fun y hy => ⟨v₀, Finset.mem_singleton_self _, ?_⟩⟩
      exact (hsy _ _ (hb _ (hback y hy))).trans h0
    · cases b
      · right; left
        refine ⟨i, σ, hσ, fun y hy => ?_⟩
        rcases hc _ (hback y hy) with e | ⟨u, hu, e⟩
        · exact Or.inl (hsy _ _ e)
        · exact Or.inr ⟨u, hu, hsy _ _ e⟩
      · right; right
        obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image σ id (hS i σ hσ).1
        refine ⟨i, σ, hσ, t, fun y hy => ?_⟩
        rcases hc _ (hback y hy) with e | ⟨u, hu, e⟩
        · exact Or.inr ⟨t, ht, le_rfl, by rw [hv (f i t)]; exact (hsy _ _ e).trans h0⟩
        · exact Or.inl ⟨u, hu, hmax u hu, hsy _ _ e⟩

theorem final : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1.H3 := by
  intro N F hF Tw k D hk hD hT
  obtain ⟨M, X, ⟨e, he⟩, hst, hP⟩ := hT
  have he' : ∀ s, s ∈ X k ↔ W 0 k (s.image e) := by
    intro s; rw [he s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  have hXk := simp_of_iff e he'
  have hnone : ∀ y : Option (Fin 0 × Fin (k + 1)), y = none := by
    rintro (_ | ⟨i, _⟩)
    · rfl
    · exact i.elim0
  have hv : ∀ v, v = e.symm none := fun v => by rw [← hnone (e v), Equiv.symm_apply_apply]
  have hpt : {e.symm none} ∈ X k := by
    rw [he']
    refine ⟨by simp, by simp, fun a => a.1.elim0⟩
  -- the stage k + 1 is a wedge of suspended spheres
  obtain ⟨r', m, S, f, e', hl⟩ := hst k le_rfl (by omega)
  have hl' : LayD k _ _ (X k) (X (k + 1)) r' m S f e' := hl
  obtain ⟨g1, g2, g3, g4⟩ := (lay_iff hXk).mp hl'
  obtain ⟨h, hh⟩ := att_point (e.symm none) hv hpt g1 f
  choose p hp using fun i => sph_good (g1 i) (g3 i)
  have hG1 := ((Good_SW hp).left h).left e'
  rw [← hh, ← g4] at hG1
  let e₁ := Fintype.equivFin (SV fun _ : Fin r' => OO k)
  have hG1' := hG1.right e₁
  -- first replacement
  let x : ℕ → TT := fun j => ⟨M j, X j⟩
  have hx : ∀ j, k + 1 ≤ j → j < D → Lay j (x j) (x (j + 1)) := fun j hj hjD => hst j (by omega) hjD
  obtain ⟨u, hu0, hu, p₁, hu'⟩ := push (by omega : k + 1 ≤ D) x hx ⟨_, Img e₁ (SW (B := fun _ : Fin r' => OO k) fun _ _ => YY k)⟩ ⟨_, hG1'⟩
  -- second replacement
  obtain ⟨g, hg⟩ := wedge_good r' k
  let b := Fintype.card (Option (Fin r' × Fin (k + 1 + 1)))
  let e₂ : Fin b ≃ Option (Fin r' × Fin (k + 1 + 1)) := (Fintype.equivFin _).symm
  have hG2 := (hg.left e₁).right e₂.symm
  obtain ⟨w, hw0, hw, p₂, hw'⟩ := push (by omega : k + 1 ≤ D) u hu ⟨b, Img e₂.symm (WS r' (k + 1))⟩ (by rw [hu0]; exact ⟨_, hG2⟩)
  refine ⟨r', fun j => (w j).1, fun j => (w j).2, ?_, ?_, ?_⟩
  · have h3 : ∃ e₅ : Fin (w (k + 1)).1 ≃ Option (Fin r' × Fin (k + 1 + 1)), ∀ s, s ∈ (w (k + 1)).2 ↔ W r' (k + 1) (s.image e₅) := by
      rw [hw0]
      refine ⟨e₂, fun s => ?_⟩
      change s ∈ Img e₂.symm (WS r' (k + 1)) ↔ _
      rw [mem_Img_equiv, mem_WS, Equiv.symm_symm]
    obtain ⟨e₅, h3⟩ := h3
    refine ⟨e₅, fun s => ?_⟩
    rw [h3 s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  · intro j hj hjD
    exact hw j hj hjD
  · intro P hiso hcol hPD
    refine hP P hiso hcol ?_
    have h3 : P (w D).2 := hPD
    exact (hu'.iff (P := P) hiso hcol).mp ((hw'.iff (P := P) hiso hcol).mp h3)

end Kit

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H3

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1.H3 :=
  OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H3.final
