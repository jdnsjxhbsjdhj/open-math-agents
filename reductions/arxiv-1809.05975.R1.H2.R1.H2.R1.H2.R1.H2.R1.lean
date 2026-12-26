import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped BigOperators

private theorem degree_five_count {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ x, 5 ≤ G.degree x)
    (hedge : 2 * G.edgeFinset.card + 12 ≤ 6 * Fintype.card V) :
    12 ≤ (Finset.univ.filter (fun x => G.degree x = 5)).card := by
  have hpoint (x : V) : 6 ≤ G.degree x + (if G.degree x = 5 then 1 else 0) := by
    have hx := hdeg x
    split <;> omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_filter] at hsum
  simp at hsum
  omega

private theorem admissible_induce {V : Type} (G : SimpleGraph V) (U : Set V) :
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  admissible G → admissible (G.induce U) := by
  intro admissible hG
  have conn (D : Set U) (h : ((G.induce U).induce D).Connected) :
      (G.induce (Subtype.val '' D)).Connected := by
    let f : ((G.induce U).induce D) →g (G.induce (Subtype.val '' D)) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
        map_rel' := fun h => h }
    exact h.map f (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have lift (D : Set U) (h : D.Nonempty ∧ ((G.induce U).induce D).Connected) :
      (Subtype.val '' D).Nonempty ∧ (G.induce (Subtype.val '' D)).Connected :=
    ⟨h.1.image _, conn _ h.2⟩
  have disj {D E : Set U} (h : Disjoint D E) : Disjoint (Subtype.val '' D) (Subtype.val '' E) :=
    Set.disjoint_image_of_injective Subtype.val_injective h
  have edge {D E : Set U} (h : ∃ x ∈ D, ∃ y ∈ E, (G.induce U).Adj x y) :
      ∃ x ∈ Subtype.val '' D, ∃ y ∈ Subtype.val '' E, G.Adj x y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩
  constructor
  · rintro ⟨D, hc, hd, he⟩
    exact hG.1 ⟨fun i => Subtype.val '' D i, fun i => lift _ (hc i),
      fun i j hij => disj (hd i j hij), fun i j hij => edge (he i j hij)⟩
  · rintro ⟨D, E, hc, hc', hd, hd', hd'', he⟩
    exact hG.2 ⟨fun i => Subtype.val '' D i, fun j => Subtype.val '' E j,
      fun i => lift _ (hc i), fun j => lift _ (hc' j),
      fun i j hij => disj (hd i j hij), fun i j hij => disj (hd' i j hij),
      fun i j => disj (hd'' i j), fun i j => edge (he i j)⟩

private lemma exists_inj_match {V : Type} [DecidableEq V] (S : Finset V) (f g : V → Fin 4)
    (hf : Set.InjOn f (S : Set V)) (hg : Set.InjOn g (S : Set V)) :
    ∃ φ : Fin 4 → Fin 4, Function.Injective φ ∧ ∀ x ∈ S, φ (g x) = f x := by
  classical
  let Ig : Finset (Fin 4) := S.image g
  let If : Finset (Fin 4) := S.image f
  have hIg_card : Ig.card = S.card := Finset.card_image_of_injOn hg
  have hIf_card : If.card = S.card := Finset.card_image_of_injOn hf
  let Cg : Finset (Fin 4) := Finset.univ \ Ig
  let Cf : Finset (Fin 4) := Finset.univ \ If
  have hC_card : Fintype.card Cg = Fintype.card Cf := by
    rw [Fintype.card_coe, Fintype.card_coe]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [hIg_card, hIf_card]
  let eC : Cg ≃ Cf := Fintype.equivOfCardEq hC_card
  let eg_fn : S → Ig :=
    fun x => ⟨g x.1, Finset.mem_image_of_mem g x.2⟩
  have heg_bij : Function.Bijective eg_fn := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hg x.2 y.2 (congrArg Subtype.val hxy))
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨⟨x, hx⟩, rfl⟩
  let eg : S ≃ Ig := Equiv.ofBijective eg_fn heg_bij
  let φ : Fin 4 → Fin 4 := fun c =>
    if hc : c ∈ Ig then
      f (eg.symm ⟨c, hc⟩).1
    else
      (eC ⟨c, Finset.mem_sdiff.2 ⟨Finset.mem_univ c, hc⟩⟩).1
  refine ⟨φ, ?_, ?_⟩
  · intro c1 c2 h12
    by_cases h1 : c1 ∈ Ig <;> by_cases h2 : c2 ∈ Ig
    · simp only [φ, h1, h2, ↓reduceDIte] at h12
      have hsub : eg.symm ⟨c1, h1⟩ = eg.symm ⟨c2, h2⟩ :=
        Subtype.ext (hf (eg.symm ⟨c1, h1⟩).2 (eg.symm ⟨c2, h2⟩).2 h12)
      have := eg.symm.injective hsub
      exact congrArg Subtype.val this
    · simp only [φ, h1, h2, ↓reduceDIte] at h12
      have hmem1 : f (eg.symm ⟨c1, h1⟩).1 ∈ If :=
        Finset.mem_image_of_mem f (eg.symm ⟨c1, h1⟩).2
      have hmem2 : (eC ⟨c2, Finset.mem_sdiff.2 ⟨Finset.mem_univ c2, h2⟩⟩).1 ∉ If :=
        (Finset.mem_sdiff.1 (eC ⟨c2, Finset.mem_sdiff.2 ⟨Finset.mem_univ c2, h2⟩⟩).2).2
      rw [h12] at hmem1
      exact absurd hmem1 hmem2
    · simp only [φ, h1, h2, ↓reduceDIte] at h12
      have hmem2 : f (eg.symm ⟨c2, h2⟩).1 ∈ If :=
        Finset.mem_image_of_mem f (eg.symm ⟨c2, h2⟩).2
      have hmem1 : (eC ⟨c1, Finset.mem_sdiff.2 ⟨Finset.mem_univ c1, h1⟩⟩).1 ∉ If :=
        (Finset.mem_sdiff.1 (eC ⟨c1, Finset.mem_sdiff.2 ⟨Finset.mem_univ c1, h1⟩⟩).2).2
      rw [← h12] at hmem2
      exact absurd hmem2 hmem1
    · simp only [φ, h1, h2, ↓reduceDIte] at h12
      have hsub := eC.injective (Subtype.ext h12)
      exact congrArg Subtype.val hsub
  · intro x hx
    have hgx : g x ∈ Ig := Finset.mem_image_of_mem g hx
    simp only [φ, hgx, ↓reduceDIte]
    have hsymm : eg.symm ⟨g x, hgx⟩ = ⟨x, hx⟩ := by
      apply eg.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hsymm]

private lemma colorable_of_cutset_glue {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {A B : Set V}
    (hdisjAB : Disjoint A B)
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (cA : (G.induce (A ∪ (S : Set V))).Coloring (Fin 4))
    (cB : (G.induce (B ∪ (S : Set V))).Coloring (Fin 4))
    (hcA_inj : ∀ (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S),
      cA ⟨x, Or.inr hx⟩ = cA ⟨y, Or.inr hy⟩ → x = y)
    (hcB_inj : ∀ (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S),
      cB ⟨x, Or.inr hx⟩ = cB ⟨y, Or.inr hy⟩ → x = y) :
    G.Colorable 4 := by
  classical
  let f : V → Fin 4 := fun x => if hx : x ∈ S then cA ⟨x, Or.inr hx⟩ else 0
  let g : V → Fin 4 := fun x => if hx : x ∈ S then cB ⟨x, Or.inr hx⟩ else 0
  have hf : Set.InjOn f (S : Set V) := by
    intro x hx y hy hxy
    simp only [f, Finset.mem_coe.1 hx, Finset.mem_coe.1 hy, ↓reduceDIte] at hxy
    exact hcA_inj x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hxy
  have hg : Set.InjOn g (S : Set V) := by
    intro x hx y hy hxy
    simp only [g, Finset.mem_coe.1 hx, Finset.mem_coe.1 hy, ↓reduceDIte] at hxy
    exact hcB_inj x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hxy
  obtain ⟨φ, hφ_inj, hφ_eq⟩ := exists_inj_match S f g hf hg
  have hBS_of_not_AS : ∀ v : V, v ∉ A ∪ (S : Set V) → v ∈ B ∪ (S : Set V) := by
    intro v hv
    rcases hcov v with ha | hb | hs
    · exact absurd (Or.inl ha) hv
    · exact Or.inl hb
    · exact Or.inr hs
  let col : V → Fin 4 := fun v =>
    if hv : v ∈ A ∪ (S : Set V) then cA ⟨v, hv⟩ else φ (cB ⟨v, hBS_of_not_AS v hv⟩)
  have hcol_BS : ∀ (v : V) (hv : v ∈ B ∪ (S : Set V)), col v = φ (cB ⟨v, hv⟩) := by
    intro v hv
    by_cases hvAS : v ∈ A ∪ (S : Set V)
    · have hvS : v ∈ S := by
        rcases hvAS with ha | hs
        · rcases hv with hb | hs
          · exact absurd ha (Set.disjoint_right.1 hdisjAB hb)
          · exact hs
        · exact hs
      simp only [col, hvAS, ↓reduceDIte]
      have hEq := hφ_eq v hvS
      simp only [f, g, hvS, ↓reduceDIte] at hEq
      exact hEq.symm
    · simp only [col, hvAS, ↓reduceDIte]
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hxy
  by_cases hx : x ∈ A ∪ (S : Set V)
  · by_cases hy : y ∈ A ∪ (S : Set V)
    · simp only [col, hx, hy, ↓reduceDIte]
      exact cA.valid (show (G.induce (A ∪ (S : Set V))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    · have hyB : y ∈ B := by
        rcases hcov y with ha | hb | hs
        · exact absurd (Or.inl ha) hy
        · exact hb
        · exact absurd (Or.inr hs) hy
      have hxS : x ∈ S := by
        rcases hx with ha | hs
        · exact absurd hxy (hnoedge x ha y hyB)
        · exact hs
      rw [hcol_BS x (Or.inr hxS), hcol_BS y (Or.inl hyB)]
      intro heq
      exact cB.valid (show (G.induce (B ∪ (S : Set V))).Adj ⟨x, Or.inr hxS⟩ ⟨y, Or.inl hyB⟩ from hxy)
        (hφ_inj heq)
  · have hxB : x ∈ B := by
      rcases hcov x with ha | hb | hs
      · exact absurd (Or.inl ha) hx
      · exact hb
      · exact absurd (Or.inr hs) hx
    by_cases hy : y ∈ A ∪ (S : Set V)
    · have hyS : y ∈ S := by
        rcases hy with ha | hs
        · exact absurd hxy.symm (hnoedge y ha x hxB)
        · exact hs
      rw [hcol_BS x (Or.inl hxB), hcol_BS y (Or.inr hyS)]
      intro heq
      exact cB.valid (show (G.induce (B ∪ (S : Set V))).Adj ⟨x, Or.inl hxB⟩ ⟨y, Or.inr hyS⟩ from hxy)
        (hφ_inj heq)
    · have hyB : y ∈ B := by
        rcases hcov y with ha | hb | hs
        · exact absurd (Or.inl ha) hy
        · exact hb
        · exact absurd (Or.inr hs) hy
      rw [hcol_BS x (Or.inl hxB), hcol_BS y (Or.inl hyB)]
      intro heq
      exact cB.valid (show (G.induce (B ∪ (S : Set V))).Adj ⟨x, Or.inl hxB⟩ ⟨y, Or.inl hyB⟩ from hxy)
        (hφ_inj heq)

/-- The edge bound for graphs without a complete minor of order five. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V → ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 →
    2 * G.edgeFinset.card + 12 ≤ 6 * Fintype.card V

/-- Find a deletion coloring in a maximal admissible graph that extends after at most one component swap. -/
def H2 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  let proper : {V : Type} → SimpleGraph V → V → (V → Fin 4) → Prop :=
    fun G v f => ∀ ⦃x y⦄, G.Adj x y → x ≠ v → y ≠ v → f x ≠ f y
  let unlocked : {V : Type} → SimpleGraph V → V → (V → Fin 4) → Prop :=
    fun G v f =>
      (∃ c, ∀ x, G.Adj v x → f x ≠ c) ∨
      ∃ a b, G.Adj v a ∧ G.Adj v b ∧ f a ≠ f b ∧
        (∀ x, G.Adj v x → f x = f a → x = a) ∧
        (∀ x, G.Adj v x → f x = f b → x = b) ∧
        let p := fun x => f x = f a ∨ f x = f b
        let K : SimpleGraph _ :=
          { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v ∧ p x ∧ p y
            symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
            loopless := ⟨fun _ h => G.irrefl h.1⟩ }
        ¬ K.Reachable a b
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → admissible F → F.Colorable 4) →
    (∀ S : Finset V, G.IsClique (S : Set V) →
      (G.induce (S : Set V)ᶜ).Preconnected) →
    (∀ x, 5 ≤ G.degree x) →
    12 ≤ (Finset.univ.filter (fun x => G.degree x = 5)).card →
    ∃ v, G.degree v = 5 ∧ ∃ f : V → Fin 4, proper G v f ∧ unlocked G v f

/-- A component swap at two singleton neighbor colors frees one color. -/
def H3 : Prop :=
  let proper : {V : Type} → SimpleGraph V → V → (V → Fin 4) → Prop :=
    fun G v f => ∀ ⦃x y⦄, G.Adj x y → x ≠ v → y ≠ v → f x ≠ f y
  let unlocked : {V : Type} → SimpleGraph V → V → (V → Fin 4) → Prop :=
    fun G v f =>
      (∃ c, ∀ x, G.Adj v x → f x ≠ c) ∨
      ∃ a b, G.Adj v a ∧ G.Adj v b ∧ f a ≠ f b ∧
        (∀ x, G.Adj v x → f x = f a → x = a) ∧
        (∀ x, G.Adj v x → f x = f b → x = b) ∧
        let p := fun x => f x = f a ∨ f x = f b
        let K : SimpleGraph _ :=
          { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v ∧ p x ∧ p y
            symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
            loopless := ⟨fun _ h => G.irrefl h.1⟩ }
        ¬ K.Reachable a b
  ∀ (V : Type) (G : SimpleGraph V) (v : V) (f : V → Fin 4),
    proper G v f → unlocked G v f → G.Colorable 4


theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro density find extend V _ _ G _ hG hsmaller hmin
  classical
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  obtain ⟨F, hle, hmax⟩ := Finite.exists_le_maximal (p := admissible) hG
  have hdeg (x : V) : 5 ≤ F.degree x := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    refine (hmin x).trans (Finset.card_le_card ?_)
    intro u hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hle (Finset.mem_filter.1 hu).2⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  have hcard : 3 ≤ Fintype.card V :=
    le_trans (by decide) ((hdeg x).trans (F.degree_lt_card_verts x).le)
  have hcount := degree_five_count F hdeg (density V F hcard hmax.prop.1)
  apply Colorable.mono_left hle
  by_cases hsep : ∀ S : Finset V, F.IsClique (S : Set V) →
      (F.induce (S : Set V)ᶜ).Preconnected
  · obtain ⟨v, _, f, hf, hu⟩ := find V F hmax hsmaller hsep hdeg hcount
    exact extend V F v f hf hu
  · simp only [SimpleGraph.Preconnected, not_forall, _root_.not_imp] at hsep
    obtain ⟨S, hclique, a, b, hab⟩ := hsep
    let U := (S : Set V)ᶜ
    let A : Set V := {x | ∃ hx : x ∈ U, (F.induce U).Reachable a ⟨x, hx⟩}
    let B : Set V := {x | x ∈ U ∧ x ∉ A}
    have ha : a.val ∈ A := ⟨a.property, Reachable.refl _⟩
    have hb : b.val ∈ B := ⟨b.property, fun ⟨_, h⟩ => hab h⟩
    have hcov (x : V) : x ∈ A ∨ x ∈ B ∨ x ∈ S := by
      by_cases hx : x ∈ S
      · exact Or.inr (Or.inr hx)
      · by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Or.inl ⟨hx, hxA⟩)
    have hdisj : Disjoint A B := Set.disjoint_left.2 (fun _ hx hy => hy.2 hx)
    have hnoedge (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) : ¬ F.Adj x y := by
      rintro hxy
      obtain ⟨hxU, hr⟩ := hx
      have hU : (F.induce U).Adj ⟨x, hxU⟩ ⟨y, hy.1⟩ := hxy
      exact hy.2 ⟨hy.1, hr.trans hU.reachable⟩
    have hAc : Fintype.card ↥(A ∪ (S : Set V)) < Fintype.card V :=
      Fintype.card_lt_of_injective_of_notMem (b := b.val) Subtype.val Subtype.val_injective
        (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx.elim hb.2 hb.1)
    have hBc : Fintype.card ↥(B ∪ (S : Set V)) < Fintype.card V :=
      Fintype.card_lt_of_injective_of_notMem (b := a.val) Subtype.val Subtype.val_injective
        (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hx.elim (fun h => h.2 ha) a.property)
    obtain ⟨cA⟩ := hsmaller _ (F.induce (A ∪ (S : Set V))) hAc (admissible_induce _ _ hmax.prop)
    obtain ⟨cB⟩ := hsmaller _ (F.induce (B ∪ (S : Set V))) hBc (admissible_induce _ _ hmax.prop)
    refine colorable_of_cutset_glue hdisj hcov hnoedge cA cB ?_ ?_
    · intro x hx y hy heq
      by_contra hne
      exact cA.valid (show (F.induce (A ∪ (S : Set V))).Adj ⟨x, Or.inr hx⟩
        ⟨y, Or.inr hy⟩ from hclique hx hy hne) heq
    · intro x hx y hy heq
      by_contra hne
      exact cB.valid (show (F.induce (B ∪ (S : Set V))).Adj ⟨x, Or.inr hx⟩
        ⟨y, Or.inr hy⟩ from hclique hx hy hne) heq

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1
