import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1
import Mathlib

/-
# Connected-component packing and EFRS sparsity reduction for Erdős 568

A quadratic Ramsey bound `R(G, K_n) ≤ a n^2` forces every induced subgraph of `G`
on at least `3` vertices to satisfy the Erdős-Faudree-Rousseau-Schelp `(2, 3)`-sparsity
condition `∑ deg ≤ 4 |s| - 6` (`H1`). After discharging `|V| ≤ 2` directly, any target
graph `H` of minimum degree at least `t₀ + 1` can be embedded into `Rᶜ` one connected
component at a time: small components embed directly into disjoint blue cliques via
finite Ramsey existence and monotonicity, while large connected components are embedded
by `H2` into the shrinking complement of previously used vertices, using the extra
degree margin `t₀ + 1` to absorb the at most `m` used vertices.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1

/-- EFRS (1993) necessary `(2, 3)`-sparsity condition for quadratic Ramsey graphs:
if `R(G, K_n) ≤ a n^2` for all `n`, then every induced subgraph of `G` on at least
`3` vertices has degree sum at most `4 |s| - 6`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ),
    0 < a →
    (∀ n : ℕ, (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    ∀ s : Finset V, 3 ≤ s.card →
      (∑ x ∈ s, (s.filter (G.Adj x)).card) + 6 ≤ 4 * s.card

/-- Connected high-minimum-degree core packing for `(2, 3)`-sparse graphs `G` of
order at least `3` with a quadratic clique Ramsey bound `R(G, K_n) ≤ a n^2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ),
    0 < a →
    3 ≤ Fintype.card V →
    (∀ n : ℕ, (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    (∀ s : Finset V, 3 ≤ s.card →
      (∑ x ∈ s, (s.filter (G.Adj x)).card) + 6 ≤ 4 * s.card) →
    ∀ L : ℕ, ∃ t ≥ max L 1, ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
        (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      H.Connected →
      (∑ x, H.degree x) ≤ m →
      (∀ x, t ≤ H.degree x) →
      (t + 1) * m ≤ Fintype.card W →
      (∀ x, R.degree x ≤ m) →
      (Fintype.card W : ℝ) < a * (Fintype.card U : ℝ) ^ 2 →
      G.IsContained R ∨ H.IsContained Rᶜ

lemma clique_zero_contained {W : Type} (R : SimpleGraph W) :
    (completeGraph (Fin 0)).IsContained R :=
  ⟨⟨⟨Fin.elim0, fun {x _} _ => Fin.elim0 x⟩, fun {x _} _ => Fin.elim0 x⟩⟩

lemma extend_clique_copy {W : Type} (R : SimpleGraph W) {k : ℕ}
    (w₀ : W) (A : Finset W) (hw₀ : w₀ ∉ A) (hadj : ∀ w ∈ A, R.Adj w₀ w)
    (h : (completeGraph (Fin k)).IsContained (R.induce (A : Set W))) :
    (completeGraph (Fin (k + 1))).IsContained R := by
  obtain ⟨f⟩ := h
  let g : Fin (k + 1) → W := Fin.cases w₀ (fun i => (f i).val)
  have hne0 : ∀ i : Fin k, (f i).val ≠ w₀ := fun i he => hw₀ (he ▸ (f i).property)
  have hinj : Function.Injective g := by
    intro a b
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => intro _; rfl
      | succ j =>
        intro hab
        simp only [g, Fin.cases_zero, Fin.cases_succ] at hab
        exact (hne0 j hab.symm).elim
    | succ i =>
      induction b using Fin.cases with
      | zero =>
        intro hab
        simp only [g, Fin.cases_zero, Fin.cases_succ] at hab
        exact (hne0 i hab).elim
      | succ j =>
        intro hab
        simp only [g, Fin.cases_succ] at hab
        exact congrArg Fin.succ (f.injective (Subtype.ext hab))
  refine ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  intro a b
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => intro hab; exact (hab rfl).elim
    | succ j =>
      intro _
      simp only [g, Fin.cases_zero, Fin.cases_succ]
      exact hadj _ (f j).property
  | succ i =>
    induction b using Fin.cases with
    | zero =>
      intro _
      simp only [g, Fin.cases_zero, Fin.cases_succ]
      exact (hadj _ (f i).property).symm
    | succ j =>
      intro hab
      simp only [g, Fin.cases_succ]
      have hij : i ≠ j := fun e => hab (congrArg Fin.succ e)
      exact induce_adj.mp (f.toHom.map_rel' hij)

lemma clique_ramsey_exists :
    ∀ k l : ℕ, ∃ N : ℕ, ∀ (W : Type) [Fintype W] (R : SimpleGraph W),
      N ≤ Fintype.card W →
      (completeGraph (Fin k)).IsContained R ∨ (completeGraph (Fin l)).IsContained Rᶜ := by
  intro k
  induction k with
  | zero =>
    intro l
    exact ⟨0, fun W _ R _ => Or.inl (clique_zero_contained R)⟩
  | succ k ihk =>
    intro l
    induction l with
    | zero =>
      exact ⟨0, fun W _ R _ => Or.inr (clique_zero_contained Rᶜ)⟩
    | succ l ihl =>
      obtain ⟨N₁, hN₁⟩ := ihk (l + 1)
      obtain ⟨N₂, hN₂⟩ := ihl
      refine ⟨N₁ + N₂ + 1, fun W _ R hW => ?_⟩
      have hpos : 0 < Fintype.card W := by omega
      obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hpos
      let rest : Finset W := univ.erase w₀
      let A : Finset W := rest.filter (fun w => R.Adj w₀ w)
      let B : Finset W := rest.filter (fun w => ¬ R.Adj w₀ w)
      have hAB : A.card + B.card = rest.card :=
        card_filter_add_card_filter_not (s := rest) (p := fun w => R.Adj w₀ w)
      have hrest : rest.card = Fintype.card W - 1 := by
        rw [card_erase_of_mem (mem_univ w₀), card_univ]
      by_cases hA : N₁ ≤ A.card
      · have hA' : N₁ ≤ Fintype.card (A : Set W) := by simpa using hA
        rcases hN₁ (A : Set W) (R.induce (A : Set W)) hA' with hred | hblue
        · refine Or.inl (extend_clique_copy R w₀ A ?_ ?_ hred)
          · intro hm
            exact (mem_erase.mp (mem_filter.mp hm).1).1 rfl
          · intro w hw
            exact (mem_filter.mp hw).2
        · exact Or.inr (OMA.R_Erdos568_erdos_568_R2.lift_blue _ R A hblue)
      · have hB : N₂ ≤ B.card := by omega
        have hB' : N₂ ≤ Fintype.card (B : Set W) := by simpa using hB
        rcases hN₂ (B : Set W) (R.induce (B : Set W)) hB' with hred | hblue
        · exact Or.inl (hred.trans (SimpleGraph.Embedding.induce (B : Set W)).isContained)
        · have hblue' : (completeGraph (Fin l)).IsContained (Rᶜ.induce (B : Set W)) := by
            obtain ⟨f⟩ := hblue
            refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
            intro x y hxy
            obtain ⟨hne, hnr⟩ := (compl_adj _ _ _).mp (f.toHom.map_rel' hxy)
            exact induce_adj.mpr ((compl_adj _ _ _).mpr
              ⟨fun he => hne (Subtype.ext he), fun ha => hnr (induce_adj.mpr ha)⟩)
          refine Or.inr (extend_clique_copy Rᶜ w₀ B ?_ ?_ hblue')
          · intro hm
            exact (mem_erase.mp (mem_filter.mp hm).1).1 rfl
          · intro w hw
            have hmem := mem_filter.mp hw
            exact (compl_adj _ _ _).mpr ⟨(mem_erase.mp hmem.1).1.symm, hmem.2⟩

lemma ramsey_embed_of_le {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph U) (R : SimpleGraph W)
    (hcard : graphRamsey G (completeGraph (Fin (Fintype.card U))) ≤ Fintype.card W) :
    G.IsContained R ∨ H.IsContained Rᶜ := by
  have hnonempty :
      ({ n : ℕ | ∀ C : SimpleGraph (Fin n),
        G.IsContained C ∨ (completeGraph (Fin (Fintype.card U))).IsContained Cᶜ }).Nonempty := by
    obtain ⟨N, hN⟩ := clique_ramsey_exists (Fintype.card V) (Fintype.card U)
    refine ⟨N, fun C => ?_⟩
    rcases hN (Fin N) C (by simp) with hred | hblue
    · left
      obtain ⟨f⟩ := hred
      let e := Fintype.equivFin V
      refine ⟨⟨⟨fun v => f (e v), ?_⟩, f.injective.comp e.injective⟩⟩
      intro x y hxy
      exact f.toHom.map_rel' (e.injective.ne hxy.ne)
    · exact Or.inr hblue
  have hmem := Nat.sInf_mem hnonempty
  set r := graphRamsey G (completeGraph (Fin (Fintype.card U)))
  have hrW : Fintype.card (Fin r) ≤ Fintype.card W := by simpa using hcard
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hrW
  rcases hmem (R.comap ι) with hred | hblue
  · left
    obtain ⟨f⟩ := hred
    refine ⟨⟨⟨fun v => ι (f v), ?_⟩, ι.injective.comp f.injective⟩⟩
    intro x y hxy
    exact f.toHom.map_rel' hxy
  · right
    obtain ⟨f⟩ := hblue
    let e := Fintype.equivFin U
    refine ⟨⟨⟨fun u => ι (f (e u)), ?_⟩, ι.injective.comp (f.injective.comp e.injective)⟩⟩
    intro x y hxy
    obtain ⟨hne, hnr⟩ := (compl_adj _ _ _).mp (f.toHom.map_rel' (e.injective.ne hxy.ne))
    exact (compl_adj _ _ _).mpr ⟨ι.injective.ne hne, hnr⟩

lemma small_order_case {V U W : Type} [Fintype V] [Fintype U] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph U) (R : SimpleGraph W)
    [DecidableRel H.Adj] {a : ℝ} {t m : ℕ}
    (hV : Fintype.card V ≤ 2) (ht : 1 ≤ t)
    (hsum : (∑ x, H.degree x) ≤ m) (hdeg : ∀ x, t ≤ H.degree x)
    (hW : (t + 1) * m ≤ Fintype.card W)
    (hWlt : (Fintype.card W : ℝ) < a * (Fintype.card U : ℝ) ^ 2) :
    G.IsContained R ∨ H.IsContained Rᶜ := by
  have hUpos : 0 < Fintype.card U := by
    by_contra h0
    have hU0 : Fintype.card U = 0 := by omega
    rw [hU0] at hWlt
    simp at hWlt
    exact not_lt_of_ge (Nat.cast_nonneg (Fintype.card W)) hWlt
  have hU_le_m : Fintype.card U ≤ m := calc
    Fintype.card U = ∑ _x : U, 1 := by simp
    _ ≤ ∑ x, H.degree x := sum_le_sum fun x _ => ht.trans (hdeg x)
    _ ≤ m := hsum
  have hW_ge2 : 2 ≤ Fintype.card W := by
    have hm1 : 1 ≤ m := by omega
    have h2 : 2 ≤ (t + 1) * m := calc
      2 = (1 + 1) * 1 := by norm_num
      _ ≤ (t + 1) * m := Nat.mul_le_mul (Nat.add_le_add_right ht 1) hm1
    exact h2.trans hW
  have hU_le_W : Fintype.card U ≤ Fintype.card W := calc
    Fintype.card U ≤ m := hU_le_m
    _ ≤ (t + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    _ ≤ Fintype.card W := hW
  by_cases hGedge : ∃ u v : V, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hGedge
    by_cases hRedge : ∃ x y : W, R.Adj x y
    · obtain ⟨x, y, hxy⟩ := hRedge
      have hpair : ∀ z : V, z = u ∨ z = v := by
        intro z
        by_contra hz
        push Not at hz
        have h3 : ({u, v, z} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hz.2.symm]
          · simp [huv.ne, hz.1.symm]
        have hle : ({u, v, z} : Finset V).card ≤ Fintype.card V := card_le_univ _
        omega
      let f : V → W := fun z => if z = u then x else y
      left
      refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
      · intro a b hab
        rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
        · exact (hab.ne rfl).elim
        · simp [f, huv.ne.symm, hxy]
        · simp [f, huv.ne.symm, hxy.symm]
        · exact (hab.ne rfl).elim
      · intro a b hab
        rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl
        · rfl
        · simp [f, huv.ne.symm] at hab; exact (hxy.ne hab).elim
        · simp [f, huv.ne.symm] at hab; exact (hxy.ne hab.symm).elim
        · rfl
    · right
      push Not at hRedge
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hU_le_W
      refine ⟨⟨⟨ι, ?_⟩, ι.injective⟩⟩
      intro a b hab
      exact (compl_adj _ _ _).mpr ⟨ι.injective.ne hab.ne, hRedge _ _⟩
  · left
    push Not at hGedge
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (hV.trans hW_ge2)
    refine ⟨⟨⟨ι, ?_⟩, ι.injective⟩⟩
    intro a b hab
    exact (hGedge a b hab).elim

lemma walk_lift_component {U : Type} [Fintype U] (H : SimpleGraph U)
    (c : H.ConnectedComponent) :
    ∀ {a b : U} (_ : H.Walk a b)
      (ha : a ∈ univ.filter (fun u => H.connectedComponentMk u = c))
      (hb : b ∈ univ.filter (fun u => H.connectedComponentMk u = c)),
      (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u = c)) : Set U)).Reachable
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro a b p
  induction p with
  | nil =>
    intro ha hb
    exact Reachable.refl _
  | @cons u v w huv q ih =>
    intro hu hw
    have hv_eq : H.connectedComponentMk v = c := by
      have hu_eq : H.connectedComponentMk u = c := (mem_filter.mp hu).2
      rw [← hu_eq]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm
    have hv : v ∈ univ.filter (fun x => H.connectedComponentMk x = c) :=
      mem_filter.mpr ⟨mem_univ v, hv_eq⟩
    exact Reachable.trans (Adj.reachable (induce_adj.mpr huv)) (ih hv hw)

lemma induce_component_connected {U : Type} [Fintype U] (H : SimpleGraph U)
    (c : H.ConnectedComponent) :
    (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u = c)) : Set U)).Connected := by
  have : Nonempty (↑(univ.filter (fun u => H.connectedComponentMk u = c)) : Set U) := by
    obtain ⟨u₀, hu₀⟩ := c.nonempty_supp
    exact ⟨⟨u₀, mem_filter.mpr ⟨mem_univ u₀, hu₀⟩⟩⟩
  refine ⟨fun x y => ?_⟩
  have hreach : H.Reachable x.val y.val := by
    apply ConnectedComponent.exact
    rw [(mem_filter.mp x.property).2, (mem_filter.mp y.property).2]
  exact hreach.elim fun p => walk_lift_component H c p x.property y.property

lemma induce_component_degree {U : Type} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (c : H.ConnectedComponent)
    (x : (↑(univ.filter (fun u => H.connectedComponentMk u = c)) : Set U)) :
    (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u = c)) : Set U)).degree x =
      H.degree x.val := by
  rw [OMA.R_Erdos568_erdos_568_R2.restrict_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
  constructor
  · exact fun h => h.2
  · intro hadj
    refine ⟨?_, hadj⟩
    rw [← (mem_filter.mp x.property).2]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm

lemma combine_component_copy {U W : Type} [Fintype U] [Fintype W]
    (H : SimpleGraph U) (R : SimpleGraph W)
    (K : Finset H.ConnectedComponent) (c : H.ConnectedComponent)
    (f : Copy (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u ∈ K)) : Set U)) Rᶜ)
    (g : Copy (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u = c)) : Set U))
      (R.induce (↑(univ \ univ.image (fun x => f x)) : Set W))ᶜ) :
    (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u ∈ insert c K)) : Set U)).IsContained Rᶜ := by
  let S_all : Finset U := univ.filter (fun u => H.connectedComponentMk u ∈ insert c K)
  let S_K : Finset U := univ.filter (fun u => H.connectedComponentMk u ∈ K)
  let S_c : Finset U := univ.filter (fun u => H.connectedComponentMk u = c)
  let Used : Finset W := univ.image (fun x => f x)
  have hmemK : ∀ x : (S_all : Set U), H.connectedComponentMk x.val ≠ c → x.val ∈ S_K := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_insert.mp (mem_filter.mp x.property).2).resolve_left hx⟩
  have hmemc : ∀ x : (S_all : Set U), H.connectedComponentMk x.val = c → x.val ∈ S_c := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, hx⟩
  let h (x : (S_all : Set U)) : W :=
    if hx : H.connectedComponentMk x.val = c then
      (g ⟨x.val, hmemc x hx⟩).val
    else
      f ⟨x.val, hmemK x hx⟩
  have hdisj : ∀ (x y : (S_all : Set U))
      (hx : H.connectedComponentMk x.val = c) (hy : H.connectedComponentMk y.val ≠ c),
      (g ⟨x.val, hmemc x hx⟩).val ≠ f ⟨y.val, hmemK y hy⟩ := by
    intro x y hx hy heq
    have hnot : (g ⟨x.val, hmemc x hx⟩).val ∉ Used :=
      (mem_sdiff.mp (g ⟨x.val, hmemc x hx⟩).property).2
    have hmem : f ⟨y.val, hmemK y hy⟩ ∈ Used :=
      mem_image_of_mem (fun z => f z) (mem_univ _)
    exact hnot (heq ▸ hmem)
  have hinj : Function.Injective h := by
    intro x y heq
    by_cases hx : H.connectedComponentMk x.val = c
    · by_cases hy : H.connectedComponentMk y.val = c
      · simp only [h, dif_pos hx, dif_pos hy] at heq
        exact Subtype.ext (Subtype.mk.inj (g.injective (Subtype.ext heq)))
      · simp only [h, dif_pos hx, dif_neg hy] at heq
        exact (hdisj x y hx hy heq).elim
    · by_cases hy : H.connectedComponentMk y.val = c
      · simp only [h, dif_neg hx, dif_pos hy] at heq
        exact (hdisj y x hy hx heq.symm).elim
      · simp only [h, dif_neg hx, dif_neg hy] at heq
        exact Subtype.ext (Subtype.mk.inj (f.injective heq))
  refine ⟨⟨⟨h, ?_⟩, hinj⟩⟩
  intro x y hxy
  have hcomp : H.connectedComponentMk x.val = H.connectedComponentMk y.val :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mp hxy)
  by_cases hx : H.connectedComponentMk x.val = c
  · have hy : H.connectedComponentMk y.val = c := hcomp.symm.trans hx
    simp only [h, dif_pos hx, dif_pos hy]
    have hadj : (R.induce (↑(univ \ Used) : Set W))ᶜ.Adj
        (g ⟨x.val, hmemc x hx⟩) (g ⟨y.val, hmemc y hy⟩) :=
      g.toHom.map_rel' (induce_adj.mpr (induce_adj.mp hxy))
    obtain ⟨hne, hnr⟩ := (compl_adj _ _ _).mp hadj
    exact (compl_adj _ _ _).mpr ⟨fun he => hne (Subtype.ext he), fun ha => hnr (induce_adj.mpr ha)⟩
  · have hy : H.connectedComponentMk y.val ≠ c := fun h' => hx (hcomp.trans h')
    simp only [h, dif_neg hx, dif_neg hy]
    exact f.toHom.map_rel' (induce_adj.mpr (induce_adj.mp hxy))

theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R2_H2_R1.H2 := by
  intro h1 h2 V _ G a ha hRamsey L
  by_cases hV : 3 ≤ Fintype.card V
  · have hSparse := h1 V G a ha hRamsey
    obtain ⟨t₀, ht₀, hConn⟩ := h2 V G a ha hV hRamsey hSparse L
    refine ⟨t₀ + 1, ht₀.trans (Nat.le_succ t₀), ?_⟩
    intro m U W _ _ H R _ _ hsum hdeg hW hR _
    by_cases hg : G.IsContained R
    · exact Or.inl hg
    right
    have ht₀_pos : 1 ≤ t₀ := (le_max_right L 1).trans ht₀
    have hU_le_m : Fintype.card U ≤ m := calc
      Fintype.card U = ∑ _x : U, 1 := by simp
      _ ≤ ∑ x, H.degree x := sum_le_sum fun x _ => (ht₀_pos.trans (Nat.le_succ t₀)).trans (hdeg x)
      _ ≤ m := hsum
    have hcomp_embed : ∀ K : Finset H.ConnectedComponent,
        (H.induce (↑(univ.filter (fun u => H.connectedComponentMk u ∈ K)) : Set U)).IsContained Rᶜ := by
      intro K
      induction K using Finset.induction_on with
      | empty =>
        refine ⟨⟨⟨fun x => by
            have hx := (mem_filter.mp x.property).2
            exact False.elim (notMem_empty _ hx),
          fun {x _} _ => by
            have hx := (mem_filter.mp x.property).2
            exact False.elim (notMem_empty _ hx)⟩,
          fun {x _} _ => by
            have hx := (mem_filter.mp x.property).2
            exact False.elim (notMem_empty _ hx)⟩⟩
      | @insert c K hc ih =>
        obtain ⟨f⟩ := ih
        let S_K : Finset U := univ.filter (fun u => H.connectedComponentMk u ∈ K)
        let S_c : Finset U := univ.filter (fun u => H.connectedComponentMk u = c)
        let Used : Finset W := univ.image (fun x => f x)
        let Avail : Finset W := univ \ Used
        have hUsed_le : Used.card ≤ m := calc
          Used.card ≤ (univ : Finset (S_K : Set U)).card := card_image_le
          _ = S_K.card := by simp
          _ ≤ Fintype.card U := card_le_univ S_K
          _ ≤ m := hU_le_m
        have hAvail_card : (t₀ + 1) * m ≤ Fintype.card (Avail : Set W) := by
          rw [show Fintype.card (Avail : Set W) = Avail.card by simp,
            card_sdiff_of_subset (subset_univ Used), card_univ]
          have hW' : (t₀ + 1) * m + m ≤ Fintype.card W := by
            simpa [Nat.add_mul, Nat.one_mul] using hW
          omega
        have hAvail_deg : ∀ w : (Avail : Set W), (R.induce (Avail : Set W)).degree w ≤ m := by
          intro w
          calc
            (R.induce (Avail : Set W)).degree w
                = (Avail.filter (R.Adj w.val)).card :=
                  OMA.R_Erdos568_erdos_568_R2.restrict_degree R Avail w
            _ ≤ (R.neighborFinset w.val).card :=
                  card_le_card fun y hy => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2
            _ = R.degree w.val := R.card_neighborFinset_eq_degree w.val
            _ ≤ m := hR w.val
        have hAvoid : ¬ G.IsContained (R.induce (Avail : Set W)) :=
          fun h => hg (h.trans (SimpleGraph.Embedding.induce (Avail : Set W)).isContained)
        have hSc_embed : (H.induce (S_c : Set U)).IsContained (R.induce (Avail : Set W))ᶜ := by
          by_cases hsmall : a * (Fintype.card (S_c : Set U) : ℝ) ^ 2 ≤ (Fintype.card (Avail : Set W) : ℝ)
          · have hle : graphRamsey G (completeGraph (Fin (Fintype.card (S_c : Set U)))) ≤
                Fintype.card (Avail : Set W) := by
              exact_mod_cast (hRamsey (Fintype.card (S_c : Set U))).trans hsmall
            exact (ramsey_embed_of_le G (H.induce (S_c : Set U))
              (R.induce (Avail : Set W)) hle).resolve_left hAvoid
          · exact (hConn m (S_c : Set U) (Avail : Set W)
              (H.induce (S_c : Set U)) (R.induce (Avail : Set W))
              (induce_component_connected H c)
              ((OMA.R_Erdos568_erdos_568_R2.restrict_sum H S_c).trans hsum)
              (fun x => by
                rw [induce_component_degree H c x]
                exact (Nat.le_succ t₀).trans (hdeg x.val))
              hAvail_card hAvail_deg (lt_of_not_ge hsmall)).resolve_left hAvoid
        obtain ⟨g⟩ := hSc_embed
        exact combine_component_copy H R K c f g
    obtain ⟨f⟩ := hcomp_embed (univ.image H.connectedComponentMk)
    refine ⟨⟨⟨fun u => f ⟨u, mem_filter.mpr ⟨mem_univ u, mem_image_of_mem _ (mem_univ u)⟩⟩, ?_⟩, ?_⟩⟩
    · intro x y hxy
      exact f.toHom.map_rel' (induce_adj.mpr hxy)
    · intro x y heq
      exact congrArg Subtype.val (f.injective heq)
  · refine ⟨max L 1, le_rfl, ?_⟩
    intro m U W _ _ H R _ _ hsum hdeg hW _ hWlt
    exact small_order_case G H R (by omega) (le_max_right L 1) hsum hdeg hW hWlt

end OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1
