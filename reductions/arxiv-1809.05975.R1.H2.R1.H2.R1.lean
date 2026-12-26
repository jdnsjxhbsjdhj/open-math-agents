import OMAReductions.R_arxiv_1809_05975_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the `t = 5` case of Hadwiger's conjecture (`arxiv-1809.05975.R1.H2.R1.H2`)
via Wagner's 1937 decomposition to the Four Color Theorem.

By strong induction on the number of vertices, we reduce `4`-colourability of every finite
`K_5`-minor-free graph to finite graphs `G` that are simultaneously:
* edge-maximal `K_5`-minor-free (adding any missing edge creates a `K_5` minor),
* connected with minimum degree at least `4`,
* `3`-connected (no vertex cutset of size at most `2`), and
* free of clique cutsets of size at most `3`.

Passing to an edge-maximal supergraph preserves `4`-colourability. Disconnected graphs and
vertices of degree at most `3` are handled by induction and greedy colouring. A clique cutset
`S` of size at most `3` splits `G` into two strictly smaller `K_5`-minor-free induced subgraphs
whose `4`-colourings are injective on `S` and hence glue after permuting `Fin 4`. A non-adjacent
`2`-cutset `{u, v}` is handled by contracting a connected component of the opposite side into an
edge `u ~ v`, which preserves `K_5`-minor-freeness and forces distinct colours on `u` and `v`
in both halves so the colourings glue.

The remaining irreducible graphs split cleanly into two classical theorems:
* `H1` (Wagner's theorem, 1937): every such edge-maximal `K_5`-minor-free `3`-connected graph
  of minimum degree at least `4` with no clique cutset of size at most `3` has no `K_{3,3}` minor
  (equivalently, it is planar; the Wagner graph `V_8` is excluded by minimum degree at least `4`).
* `H2` (Four Color Theorem for `4`-connected planar triangulations): every such graph with no
  `K_{3,3}` minor is `4`-colourable.
-/

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1

/-- Wagner's theorem (1937): an edge-maximal `K_5`-minor-free connected `3`-connected graph of
minimum degree at least `4` with no clique cutset of size at most `3` has no `K_{3,3}` minor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v →
      OMA.S_arxiv_1809_05975.HasCompleteMinor (G ⊔ SimpleGraph.edge u v) 5) →
    G.Connected →
    (∀ v : V, 4 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
    (∀ (S : Finset V) (A B : Set V), S.card ≤ 2 →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    (∀ (S : Finset V) (A B : Set V), S.card ≤ 3 → G.IsClique (S : Set V) →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))

/-- Four Color Theorem for `4`-connected planar triangulations (stated via forbidden minors `K_5`
and `K_{3,3}`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v →
      OMA.S_arxiv_1809_05975.HasCompleteMinor (G ⊔ SimpleGraph.edge u v) 5) →
    G.Connected →
    (∀ v : V, 4 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
    (∀ (S : Finset V) (A B : Set V), S.card ≤ 2 →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    (∀ (S : Finset V) (A B : Set V), S.card ≤ 3 → G.IsClique (S : Set V) →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)) →
    G.Colorable 4

section Helpers

private lemma mk_connected {V : Type} {G : SimpleGraph V} (v : V)
    (h : ∀ u w : V, G.Reachable u w) : G.Connected := by
  have : Nonempty V := ⟨v⟩
  exact ⟨h⟩

private lemma hasCompleteMinor_of_induce {V : Type} {G : SimpleGraph V} {s : Set V} {t : ℕ}
    (h : OMA.S_arxiv_1809_05975.HasCompleteMinor (G.induce s) t) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G t := by
  obtain ⟨B, hB, hdisj, hadj⟩ := h
  refine ⟨fun i => Subtype.val '' B i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hB i).1.image Subtype.val, ?_⟩
    have hc := (hB i).2
    let f : ((G.induce s).induce (B i)) →g (G.induce (Subtype.val '' B i)) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := fun h => h }
    obtain ⟨x0⟩ := hc.nonempty
    refine mk_connected (f x0) ?_
    rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
    exact (hc ⟨a', ha'⟩ ⟨b', hb'⟩).map f
  · intro i j hij
    exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj i j hij)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, huv⟩

private lemma exists_edgeMaximalNoK5Minor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hno : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧
      ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G' 5 ∧
      ∀ u v : V, u ≠ v → ¬ G'.Adj u v →
        OMA.S_arxiv_1809_05975.HasCompleteMinor (G' ⊔ SimpleGraph.edge u v) 5 := by
  classical
  let missing : SimpleGraph V → ℕ := fun H =>
    (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2)).card
  suffices ∀ k : ℕ, ∀ H : SimpleGraph V, missing H = k →
      ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor H 5 →
      ∃ G' : SimpleGraph V, H ≤ G' ∧
        ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G' 5 ∧
        ∀ u v : V, u ≠ v → ¬ G'.Adj u v →
          OMA.S_arxiv_1809_05975.HasCompleteMinor (G' ⊔ SimpleGraph.edge u v) 5 from
    this (missing G) G rfl hno
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro H hk hHno
    by_cases hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
        OMA.S_arxiv_1809_05975.HasCompleteMinor (H ⊔ SimpleGraph.edge u v) 5
    · exact ⟨H, le_rfl, hHno, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, huv, hnadj, hno'⟩ := hmax
      let H' : SimpleGraph V := H ⊔ SimpleGraph.edge u v
      have hle : H ≤ H' := le_sup_left
      have hlt : missing H' < k := by
        rw [← hk]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 ((SimpleGraph.sup_adj H _ _ _).2 (Or.inl h))⟩
        · intro heq
          have hmem : (u, v) ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨huv, hnadj⟩
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.2 ((SimpleGraph.sup_adj H _ _ _).2 (Or.inr ((SimpleGraph.edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)))
      obtain ⟨G', hle', hG'1, hG'2⟩ := ih (missing H') hlt H' rfl hno'
      exact ⟨G', hle.trans hle', hG'1, hG'2⟩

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

private lemma hasCompleteMinor_of_sup_edge_cutset {V : Type} {G : SimpleGraph V}
    {u v : V} {A B' : Set V}
    (hdisjB' : Disjoint (A ∪ ({u, v} : Set V)) B')
    (hB'conn : (G.induce B').Connected)
    {bu bv : V} (hbu : bu ∈ B') (hbv : bv ∈ B')
    (hadj_u : G.Adj u bu) (hadj_v : G.Adj v bv)
    (hmin : OMA.S_arxiv_1809_05975.HasCompleteMinor
      (G.induce (A ∪ ({u, v} : Set V)) ⊔
        SimpleGraph.edge (⟨u, Or.inr (Or.inl rfl)⟩ : ↥(A ∪ ({u, v} : Set V)))
          ⟨v, Or.inr (Or.inr rfl)⟩) 5) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  classical
  let AS : Set V := A ∪ ({u, v} : Set V)
  let u' : ↥AS := ⟨u, Or.inr (Or.inl rfl)⟩
  let v' : ↥AS := ⟨v, Or.inr (Or.inr rfl)⟩
  let GA : SimpleGraph ↥AS := G.induce AS ⊔ SimpleGraph.edge u' v'
  obtain ⟨X, hX, hXdisj, hXadj⟩ := hmin
  let Y : Fin 5 → Set V := fun i =>
    if u' ∈ X i then (Subtype.val '' X i) ∪ B' else Subtype.val '' X i
  have hY_sub : ∀ i (x : ↥AS), x ∈ X i → x.1 ∈ Y i := by
    intro i x hx
    by_cases hu : u' ∈ X i
    · simp only [Y, hu, ↓reduceIte]
      exact Or.inl ⟨x, hx, rfl⟩
    · simp only [Y, hu, ↓reduceIte]
      exact ⟨x, hx, rfl⟩
  have hY_B' : ∀ i, u' ∈ X i → B' ⊆ Y i := by
    intro i hu
    simp only [Y, hu, ↓reduceIte]
    exact Set.subset_union_right
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro i
    by_cases hu : u' ∈ X i
    · refine ⟨⟨u, hY_sub i u' hu⟩, ?_⟩
      have hB'sub : B' ⊆ Y i := hY_B' i hu
      let incB : G.induce B' →g G.induce (Y i) :=
        { toFun := fun b => ⟨b.1, hB'sub b.2⟩
          map_rel' := fun h => h }
      have hreach_B' : ∀ (b : V) (hb : b ∈ B'),
          (G.induce (Y i)).Reachable ⟨u, hY_sub i u' hu⟩ ⟨b, hB'sub hb⟩ := by
        intro b hb
        have hstep : (G.induce (Y i)).Adj ⟨u, hY_sub i u' hu⟩ ⟨bu, hB'sub hbu⟩ := hadj_u
        exact hstep.reachable.trans ((hB'conn ⟨bu, hbu⟩ ⟨b, hb⟩).map incB)
      have hreach_edge : ∀ (p q : ↥(X i)), (GA.induce (X i)).Adj p q →
          (G.induce (Y i)).Reachable ⟨p.1.1, hY_sub i p.1 p.2⟩ ⟨q.1.1, hY_sub i q.1 q.2⟩ := by
        intro p q hpq
        have hpq' : G.Adj p.1.1 q.1.1 ∨ (SimpleGraph.edge u' v').Adj p.1 q.1 := hpq
        rcases hpq' with hG | hedge
        · exact SimpleGraph.Adj.reachable hG
        · rcases ((SimpleGraph.edge_adj u' v' p.1 q.1).1 hedge).1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have hp1 : p.1.1 = u := congrArg Subtype.val hp
            have hq1 : q.1.1 = v := congrArg Subtype.val hq
            have h1 : (G.induce (Y i)).Reachable ⟨u, hY_sub i u' hu⟩ ⟨bv, hB'sub hbv⟩ :=
              hreach_B' bv hbv
            have h2 : (G.induce (Y i)).Adj ⟨bv, hB'sub hbv⟩ ⟨q.1.1, hY_sub i q.1 q.2⟩ := by
              show G.Adj bv q.1.1
              rw [hq1]
              exact hadj_v.symm
            have hp_eq : (⟨p.1.1, hY_sub i p.1 p.2⟩ : ↥(Y i)) = ⟨u, hY_sub i u' hu⟩ :=
              Subtype.ext hp1
            rw [hp_eq]
            exact h1.trans h2.reachable
          · have hp1 : p.1.1 = v := congrArg Subtype.val hp
            have hq1 : q.1.1 = u := congrArg Subtype.val hq
            have h1 : (G.induce (Y i)).Adj ⟨p.1.1, hY_sub i p.1 p.2⟩ ⟨bv, hB'sub hbv⟩ := by
              show G.Adj p.1.1 bv
              rw [hp1]
              exact hadj_v
            have h2 : (G.induce (Y i)).Reachable ⟨bv, hB'sub hbv⟩ ⟨u, hY_sub i u' hu⟩ :=
              (hreach_B' bv hbv).symm
            have hq_eq : (⟨q.1.1, hY_sub i q.1 q.2⟩ : ↥(Y i)) = ⟨u, hY_sub i u' hu⟩ :=
              Subtype.ext hq1
            rw [hq_eq]
            exact h1.reachable.trans h2
      have hreach_walk : ∀ {p q : ↥(X i)}, (GA.induce (X i)).Walk p q →
          (G.induce (Y i)).Reachable ⟨p.1.1, hY_sub i p.1 p.2⟩ ⟨q.1.1, hY_sub i q.1 q.2⟩ := by
        intro p q w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj _ ih => exact (hreach_edge _ _ hadj).trans ih
      have hreach_all : ∀ y : ↥(Y i), (G.induce (Y i)).Reachable ⟨u, hY_sub i u' hu⟩ y := by
        rintro ⟨y, hy⟩
        simp only [Y, hu, ↓reduceIte] at hy
        rcases hy with ⟨x, hx, rfl⟩ | hyB'
        · obtain ⟨w⟩ := (hX i).2 ⟨u', hu⟩ ⟨x, hx⟩
          exact hreach_walk w
        · exact hreach_B' y hyB'
      exact mk_connected ⟨u, hY_sub i u' hu⟩ (fun a b => (hreach_all a).symm.trans (hreach_all b))
    · have hY_eq : Y i = Subtype.val '' X i := by simp only [Y, hu, ↓reduceIte]
      rw [hY_eq]
      refine ⟨(hX i).1.image Subtype.val, ?_⟩
      have hreach_edge : ∀ (p q : ↥(X i)), (GA.induce (X i)).Adj p q →
          (G.induce (Subtype.val '' X i)).Adj ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ := by
        intro p q hpq
        have hpq' : G.Adj p.1.1 q.1.1 ∨ (SimpleGraph.edge u' v').Adj p.1 q.1 := hpq
        rcases hpq' with hG | hedge
        · exact hG
        · rcases ((SimpleGraph.edge_adj u' v' p.1 q.1).1 hedge).1 with ⟨hp, _⟩ | ⟨_, hq⟩
          · exact absurd (hp ▸ p.2) hu
          · exact absurd (hq ▸ q.2) hu
      let f : (GA.induce (X i)) →g (G.induce (Subtype.val '' X i)) :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_rel' := fun h => hreach_edge _ _ h }
      obtain ⟨x0⟩ := (hX i).2.nonempty
      refine mk_connected (f x0) ?_
      rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
      exact ((hX i).2 ⟨a', ha'⟩ ⟨b', hb'⟩).map f
  · intro i j hij
    have hdisj_img : Disjoint (Subtype.val '' X i) (Subtype.val '' X j) :=
      Set.disjoint_image_of_injective Subtype.val_injective (hXdisj i j hij)
    have hdisj_iB' : Disjoint (Subtype.val '' X i) B' :=
      hdisjB'.mono_left (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    have hdisj_jB' : Disjoint (Subtype.val '' X j) B' :=
      hdisjB'.mono_left (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    by_cases hui : u' ∈ X i <;> by_cases huj : u' ∈ X j
    · exact absurd huj (Set.disjoint_left.1 (hXdisj i j hij) hui)
    · simp only [Y, hui, huj, ↓reduceIte]
      exact Set.disjoint_union_left.2 ⟨hdisj_img, hdisj_jB'.symm⟩
    · simp only [Y, hui, huj, ↓reduceIte]
      exact Set.disjoint_union_right.2 ⟨hdisj_img, hdisj_iB'⟩
    · simp only [Y, hui, huj, ↓reduceIte]
      exact hdisj_img
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hXadj i j hij
    have hxy' : G.Adj x.1 y.1 ∨ (SimpleGraph.edge u' v').Adj x y := hxy
    rcases hxy' with hG | hedge
    · exact ⟨x.1, hY_sub i x hx, y.1, hY_sub j y hy, hG⟩
    · rcases ((SimpleGraph.edge_adj u' v' x y).1 hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨bv, hY_B' i hx hbv, v, hY_sub j v' hy, hadj_v.symm⟩
      · exact ⟨v, hY_sub i v' hx, bv, hY_B' j hy hbv, hadj_v⟩

private lemma component_of_cutset_pair {V : Type} [DecidableEq V] {G' : SimpleGraph V}
    {u v : V} (huv : u ≠ v)
    (hcc : ∀ (S : Finset V) (A B : Set V), S.card ≤ 3 → G'.IsClique (S : Set V) →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ w : V, w ∈ A ∨ w ∈ B ∨ w ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G'.Adj a b)
    {A B : Set V}
    (_hAne : A.Nonempty) (hBne : B.Nonempty)
    (_hdisjAB : Disjoint A B)
    (hdisjBS : Disjoint B (({u, v} : Finset V) : Set V))
    (hcov : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w ∈ ({u, v} : Finset V))
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G'.Adj a b) :
    ∃ B' : Set V, B' ⊆ B ∧ (G'.induce B').Connected ∧
      (∃ bu ∈ B', G'.Adj u bu) ∧ (∃ bv ∈ B', G'.Adj v bv) := by
  obtain ⟨b0, hb0⟩ := hBne
  let B' : Set V := {b | ∃ hb : b ∈ B, (G'.induce B).Reachable ⟨b0, hb0⟩ ⟨b, hb⟩}
  have hB'sub : B' ⊆ B := fun _ ⟨hb, _⟩ => hb
  have hB'0 : b0 ∈ B' := ⟨hb0, SimpleGraph.Reachable.refl _⟩
  have hB'conn : (G'.induce B').Connected := by
    have hwalk : ∀ {x y : ↥B} (p : (G'.induce B).Walk x y)
        (hx : (G'.induce B).Reachable ⟨b0, hb0⟩ x),
        (G'.induce B').Reachable ⟨x.1, ⟨x.2, hx⟩⟩ ⟨y.1, ⟨y.2, hx.trans ⟨p⟩⟩⟩ := by
      intro x y p
      induction p with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        intro ha
        have hb : (G'.induce B).Reachable ⟨b0, hb0⟩ b := ha.trans hadj.reachable
        have hstep : (G'.induce B').Adj ⟨a.1, ⟨a.2, ha⟩⟩ ⟨b.1, ⟨b.2, hb⟩⟩ := hadj
        exact hstep.reachable.trans (ih hb)
    have hreach_b0 : ∀ b : ↥B', (G'.induce B').Reachable ⟨b0, hB'0⟩ b := by
      rintro ⟨b, hb, hw⟩
      obtain ⟨w⟩ := hw
      exact hwalk w (SimpleGraph.Reachable.refl _)
    exact mk_connected ⟨b0, hB'0⟩ (fun x y => (hreach_b0 x).symm.trans (hreach_b0 y))
  have hadj_side : ∀ (p q : V), p ≠ q → ({p, q} : Finset V) = ({u, v} : Finset V) →
      ∃ bp ∈ B', G'.Adj p bp := by
    intro p q hpq hpq_eq
    by_contra hnp
    push Not at hnp
    have hcl_q : G'.IsClique (({q} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    have hex := hcc {q} B' (B' ∪ ({q} : Set V))ᶜ (by simp) hcl_q ⟨b0, hB'0⟩
      (by
        refine ⟨p, ?_⟩
        intro hp_mem
        rcases hp_mem with hpB' | hpq'
        · have hpS : p ∈ ({u, v} : Finset V) := by rw [← hpq_eq]; simp
          exact Set.disjoint_left.1 hdisjBS (hB'sub hpB') hpS
        · exact hpq (Set.mem_singleton_iff.1 hpq'))
      (Set.disjoint_left.2 fun x hx h => h (Or.inl hx))
      (Set.disjoint_right.2 fun x hx hxb' => by
        have hx_eq : x = q := by simpa using hx
        rw [hx_eq] at hxb'
        have hqS : q ∈ ({u, v} : Finset V) := by rw [← hpq_eq]; simp
        exact Set.disjoint_left.1 hdisjBS (hB'sub hxb') hqS)
      (Set.disjoint_right.2 fun x hx h => h (Or.inr (by simpa using hx)))
      (fun w => by
        by_cases hw1 : w ∈ B'
        · exact Or.inl hw1
        · by_cases hw2 : w = q
          · exact Or.inr (Or.inr (by simp [hw2]))
          · refine Or.inr (Or.inl ?_)
            rintro (h | h)
            · exact hw1 h
            · exact hw2 (Set.mem_singleton_iff.1 h))
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    have hy_not_B' : y ∉ B' := fun h => hy (Or.inl h)
    have hy_ne_q : y ≠ q := fun h => hy (Or.inr (Set.mem_singleton_iff.2 h))
    rcases hcov y with hyA | hyB | hyS
    · exact hnoedge y hyA x (hB'sub hx) hxy.symm
    · obtain ⟨hxB, hreach⟩ := hx
      have hstep : (G'.induce B).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := hxy
      exact hy_not_B' ⟨hyB, hreach.trans hstep.reachable⟩
    · rw [← hpq_eq] at hyS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl
      · exact hnp x hx hxy.symm
      · exact hy_ne_q rfl
  refine ⟨B', hB'sub, hB'conn, hadj_side u v huv rfl, hadj_side v u huv.symm (Finset.pair_comm v u)⟩

private lemma colorable_all_k5_free (h1 : H1) (h2 : H2) :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 →
        G.Colorable 4 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hcard G _ hno
    classical
    obtain ⟨G', hle, hno', hmax⟩ := exists_edgeMaximalNoK5Minor G hno
    suffices G'.Colorable 4 from this.mono_left hle
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) fun {u} _ => isEmptyElim u⟩
    obtain ⟨v0⟩ := hV
    by_cases hconn : G'.Connected
    · by_cases hdeg : ∀ v : V, 4 ≤ (Finset.univ.filter (fun u => G'.Adj v u)).card
      · by_cases hcc : ∀ (S : Finset V) (A B : Set V), S.card ≤ 3 → G'.IsClique (S : Set V) →
            A.Nonempty → B.Nonempty →
            Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
            (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
            ∃ a ∈ A, ∃ b ∈ B, G'.Adj a b
        · by_cases hsc : ∀ (S : Finset V) (A B : Set V), S.card ≤ 2 →
              A.Nonempty → B.Nonempty →
              Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
              (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
              ∃ a ∈ A, ∃ b ∈ B, G'.Adj a b
          · exact h2 V G' hno' hmax hconn hdeg hsc hcc (h1 V G' hno' hmax hconn hdeg hsc hcc)
          · push Not at hsc
            obtain ⟨S, A, B, hScard, hAne, hBne, hdisjAB, hdisjAS, hdisjBS, hcov, hnoedge⟩ := hsc
            have hnot_clique : ¬ G'.IsClique (S : Set V) := by
              intro hcl
              obtain ⟨a, ha, b, hb, hab⟩ :=
                hcc S A B (by omega) hcl hAne hBne hdisjAB hdisjAS hdisjBS hcov
              exact hnoedge a ha b hb hab
            unfold SimpleGraph.IsClique Set.Pairwise at hnot_clique
            push Not at hnot_clique
            obtain ⟨u, huS, v, hvS, huv, _⟩ := hnot_clique
            have hS_eq : S = {u, v} := by
              have hsub : ({u, v} : Finset V) ⊆ S := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have hcard_pair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            subst hS_eq
            obtain ⟨B', hB'sub, hB'conn, ⟨bu, hbu, hadj_uB⟩, ⟨bv, hbv, hadj_vB⟩⟩ :=
              component_of_cutset_pair huv hcc hAne hBne hdisjAB hdisjBS hcov hnoedge
            obtain ⟨A', hA'sub, hA'conn, ⟨au, hau, hadj_uA⟩, ⟨av, hav, hadj_vA⟩⟩ :=
              component_of_cutset_pair huv hcc hBne hAne hdisjAB.symm hdisjAS
                (fun w => by
                  rcases hcov w with h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inr h))
                (fun b hb a ha hab => hnoedge a ha b hb hab.symm)
            obtain ⟨a0, ha0⟩ := hAne
            obtain ⟨b0, hb0⟩ := hBne
            have hS_coe : (({u, v} : Finset V) : Set V) = ({u, v} : Set V) := by
              ext x; simp
            have hdisj_AS_B' : Disjoint (A ∪ ({u, v} : Set V)) B' := by
              rw [Set.disjoint_union_left]
              refine ⟨hdisjAB.mono_right hB'sub, ?_⟩
              rw [← hS_coe]
              exact hdisjBS.symm.mono_right hB'sub
            have hdisj_BS_A' : Disjoint (B ∪ ({u, v} : Set V)) A' := by
              rw [Set.disjoint_union_left]
              refine ⟨hdisjAB.symm.mono_right hA'sub, ?_⟩
              rw [← hS_coe]
              exact hdisjAS.symm.mono_right hA'sub
            let uA : ↥(A ∪ ({u, v} : Set V)) := ⟨u, Or.inr (Or.inl rfl)⟩
            let vA : ↥(A ∪ ({u, v} : Set V)) := ⟨v, Or.inr (Or.inr rfl)⟩
            let GA : SimpleGraph ↥(A ∪ ({u, v} : Set V)) :=
              G'.induce (A ∪ ({u, v} : Set V)) ⊔ SimpleGraph.edge uA vA
            let uB : ↥(B ∪ ({u, v} : Set V)) := ⟨u, Or.inr (Or.inl rfl)⟩
            let vB : ↥(B ∪ ({u, v} : Set V)) := ⟨v, Or.inr (Or.inr rfl)⟩
            let GB : SimpleGraph ↥(B ∪ ({u, v} : Set V)) :=
              G'.induce (B ∪ ({u, v} : Set V)) ⊔ SimpleGraph.edge uB vB
            have hno_GA : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor GA 5 :=
              fun h => hno' (hasCompleteMinor_of_sup_edge_cutset hdisj_AS_B' hB'conn hbu hbv hadj_uB hadj_vB h)
            have hno_GB : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor GB 5 :=
              fun h => hno' (hasCompleteMinor_of_sup_edge_cutset hdisj_BS_A' hA'conn hau hav hadj_uA hadj_vA h)
            have hAS_lt : Fintype.card ↥(A ∪ ({u, v} : Set V)) < n := by
              rw [← hcard]
              refine Fintype.card_lt_of_injective_of_notMem (b := b0) Subtype.val Subtype.val_injective ?_
              rintro ⟨⟨x, hx⟩, rfl⟩
              rcases hx with ha | hs
              · exact Set.disjoint_left.1 hdisjAB ha hb0
              · rw [← hS_coe] at hs
                exact Set.disjoint_left.1 hdisjBS hb0 hs
            have hBS_lt : Fintype.card ↥(B ∪ ({u, v} : Set V)) < n := by
              rw [← hcard]
              refine Fintype.card_lt_of_injective_of_notMem (b := a0) Subtype.val Subtype.val_injective ?_
              rintro ⟨⟨x, hx⟩, rfl⟩
              rcases hx with hb | hs
              · exact Set.disjoint_left.1 hdisjAB ha0 hb
              · rw [← hS_coe] at hs
                exact Set.disjoint_left.1 hdisjAS ha0 hs
            obtain ⟨cGA⟩ := ih _ hAS_lt _ rfl GA hno_GA
            obtain ⟨cGB⟩ := ih _ hBS_lt _ rfl GB hno_GB
            let cA : (G'.induce (A ∪ (({u, v} : Finset V) : Set V))).Coloring (Fin 4) :=
              SimpleGraph.Coloring.mk
                (fun x => cGA ⟨x.1, by rcases x.2 with h | h; exact Or.inl h; exact Or.inr (by simpa using h)⟩)
                (fun {x y} hxy => cGA.valid ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hxy)))
            let cB : (G'.induce (B ∪ (({u, v} : Finset V) : Set V))).Coloring (Fin 4) :=
              SimpleGraph.Coloring.mk
                (fun x => cGB ⟨x.1, by rcases x.2 with h | h; exact Or.inl h; exact Or.inr (by simpa using h)⟩)
                (fun {x y} hxy => cGB.valid ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hxy)))
            have huvA_ne : uA ≠ vA := fun h => huv (congrArg Subtype.val h)
            have huvB_ne : uB ≠ vB := fun h => huv (congrArg Subtype.val h)
            have hcA_uv : cGA uA ≠ cGA vA :=
              cGA.valid ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr ((SimpleGraph.edge_adj uA vA uA vA).2 ⟨Or.inl ⟨rfl, rfl⟩, huvA_ne⟩)))
            have hcB_uv : cGB uB ≠ cGB vB :=
              cGB.valid ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr ((SimpleGraph.edge_adj uB vB uB vB).2 ⟨Or.inl ⟨rfl, rfl⟩, huvB_ne⟩)))
            refine colorable_of_cutset_glue hdisjAB hcov hnoedge cA cB ?_ ?_
            · intro x hx y hy hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · rfl
              · exact absurd hxy hcA_uv
              · exact absurd hxy.symm hcA_uv
              · rfl
            · intro x hx y hy hxy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · rfl
              · exact absurd hxy hcB_uv
              · exact absurd hxy.symm hcB_uv
              · rfl
        · push Not at hcc
          obtain ⟨S, A, B, _, hcl, hAne, hBne, hdisjAB, hdisjAS, hdisjBS, hcov, hnoedge⟩ := hcc
          obtain ⟨a0, ha0⟩ := hAne
          obtain ⟨b0, hb0⟩ := hBne
          have hAS_lt : Fintype.card ↥(A ∪ (S : Set V)) < n := by
            rw [← hcard]
            refine Fintype.card_lt_of_injective_of_notMem (b := b0) Subtype.val Subtype.val_injective ?_
            rintro ⟨⟨x, hx⟩, rfl⟩
            rcases hx with ha | hs
            · exact Set.disjoint_left.1 hdisjAB ha hb0
            · exact Set.disjoint_left.1 hdisjBS hb0 hs
          have hBS_lt : Fintype.card ↥(B ∪ (S : Set V)) < n := by
            rw [← hcard]
            refine Fintype.card_lt_of_injective_of_notMem (b := a0) Subtype.val Subtype.val_injective ?_
            rintro ⟨⟨x, hx⟩, rfl⟩
            rcases hx with hb | hs
            · exact Set.disjoint_left.1 hdisjAB ha0 hb
            · exact Set.disjoint_left.1 hdisjAS ha0 hs
          obtain ⟨cA⟩ := ih _ hAS_lt _ rfl (G'.induce (A ∪ (S : Set V)))
            (fun h => hno' (hasCompleteMinor_of_induce h))
          obtain ⟨cB⟩ := ih _ hBS_lt _ rfl (G'.induce (B ∪ (S : Set V)))
            (fun h => hno' (hasCompleteMinor_of_induce h))
          refine colorable_of_cutset_glue hdisjAB hcov hnoedge cA cB ?_ ?_
          · intro x hx y hy hxy
            by_contra hne
            exact cA.valid (show (G'.induce (A ∪ (S : Set V))).Adj ⟨x, Or.inr hx⟩ ⟨y, Or.inr hy⟩ from
              hcl (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hne) hxy
          · intro x hx y hy hxy
            by_contra hne
            exact cB.valid (show (G'.induce (B ∪ (S : Set V))).Adj ⟨x, Or.inr hx⟩ ⟨y, Or.inr hy⟩ from
              hcl (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hne) hxy
      · push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        let nbrs : Finset V := Finset.univ.filter (fun u => G'.Adj v u)
        have hnbrs_lt : nbrs.card < 4 := hv
        let S : Set V := {u | u ≠ v}
        have hScard : Fintype.card ↥S < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by rintro ⟨⟨u, hu⟩, h⟩; exact hu h)
        obtain ⟨cS⟩ := ih _ hScard ↥S rfl (G'.induce S)
          (fun h => hno' (hasCompleteMinor_of_induce h))
        let used : Finset (Fin 4) :=
          nbrs.attach.image (fun ⟨u, hu⟩ => cS ⟨u, (G'.ne_of_adj (Finset.mem_filter.1 hu).2).symm⟩)
        have hused_lt : used.card < Fintype.card (Fin 4) := by
          have h1 : used.card ≤ nbrs.attach.card := Finset.card_image_le
          rw [Finset.card_attach] at h1
          rw [Fintype.card_fin]
          omega
        obtain ⟨col, hcol⟩ : ∃ col : Fin 4, col ∉ used := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin 4)) ⊆ used := fun x _ => hall x
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this
          omega
        refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u = v then col else cS ⟨u, hu⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (G'.ne_of_adj hab).symm
          simp only [↓reduceDIte, hb]
          intro heq
          apply hcol
          rw [heq]
          exact Finset.mem_image.2 ⟨⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hab⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            simp only [ha, ↓reduceDIte]
            intro heq
            apply hcol
            rw [← heq]
            exact Finset.mem_image.2 ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hab.symm⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact cS.valid (show (G'.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    · let A : Set V := {u | G'.Reachable v0 u}
      let B : Set V := Aᶜ
      have hBne : B.Nonempty := by
        by_contra hBemp
        rw [Set.not_nonempty_iff_eq_empty] at hBemp
        apply hconn
        refine mk_connected v0 (fun x y => ?_)
        have hx : G'.Reachable v0 x := by
          by_contra hx'
          have : x ∈ B := hx'
          rw [hBemp] at this
          exact this
        have hy : G'.Reachable v0 y := by
          by_contra hy'
          have : y ∈ B := hy'
          rw [hBemp] at this
          exact this
        exact hx.symm.trans hy
      obtain ⟨w0, hw0⟩ := hBne
      have hAcard : Fintype.card ↥A < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_of_notMem (b := w0) Subtype.val Subtype.val_injective
          (by rintro ⟨⟨u, hu⟩, rfl⟩; exact hw0 hu)
      have hBcard : Fintype.card ↥B < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_of_notMem (b := v0) Subtype.val Subtype.val_injective
          (by rintro ⟨⟨u, hu⟩, h⟩; exact (h ▸ hu : v0 ∈ B) (SimpleGraph.Reachable.refl v0))
      obtain ⟨cA⟩ := ih _ hAcard ↥A rfl (G'.induce A)
        (fun h => hno' (hasCompleteMinor_of_induce h))
      obtain ⟨cB⟩ := ih _ hBcard ↥B rfl (G'.induce B)
        (fun h => hno' (hasCompleteMinor_of_induce h))
      refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u ∈ A then cA ⟨u, hu⟩ else cB ⟨u, hu⟩) ?_⟩
      intro a b hab
      by_cases ha : a ∈ A
      · have hb : b ∈ A := ha.trans hab.reachable
        simp only [ha, hb, ↓reduceDIte]
        exact cA.valid (show (G'.induce A).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      · have hb : b ∉ A := fun hb => ha (hb.trans hab.symm.reachable)
        simp only [ha, hb, ↓reduceDIte]
        exact cB.valid (show (G'.induce B).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

end Helpers

theorem main : H1 → H2 → OMA.R_arxiv_1809_05975_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _ hno _ _
  exact colorable_all_k5_free h1 h2 (Fintype.card V) V rfl G hno

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1
