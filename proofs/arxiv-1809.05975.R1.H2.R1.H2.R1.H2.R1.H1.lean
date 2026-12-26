import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H1

open SimpleGraph
open OMA.S_arxiv_1809_05975

private def HasBipartiteMinor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)

private def Admissible {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasCompleteMinor G 5 ∧ ¬ HasBipartiteMinor G

private lemma admissible_transfer {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (lift : Set W → Set V)
    (hconn : ∀ s, s.Nonempty ∧ (F.induce s).Connected →
      (lift s).Nonempty ∧ (G.induce (lift s)).Connected)
    (hdisj : ∀ s t, Disjoint s t → Disjoint (lift s) (lift t))
    (hedge : ∀ s t, (∃ u ∈ s, ∃ v ∈ t, F.Adj u v) →
      ∃ u ∈ lift s, ∃ v ∈ lift t, G.Adj u v)
    (hG : Admissible G) : Admissible F := by
  constructor
  · rintro ⟨B, hc, hd, he⟩
    exact hG.1 ⟨lift ∘ B, fun i => hconn _ (hc i),
      fun i j hij => hdisj _ _ (hd i j hij), fun i j hij => hedge _ _ (he i j hij)⟩
  · rintro ⟨A, B, ha, hb, haa, hbb, hab, he⟩
    exact hG.2 ⟨lift ∘ A, lift ∘ B, fun i => hconn _ (ha i), fun i => hconn _ (hb i),
      fun i j hij => hdisj _ _ (haa i j hij), fun i j hij => hdisj _ _ (hbb i j hij),
      fun i j => hdisj _ _ (hab i j), fun i j => hedge _ _ (he i j)⟩

private lemma admissible_induce {V : Type} {G : SimpleGraph V} (S : Set V)
    (hG : Admissible G) : Admissible (G.induce S) := by
  refine admissible_transfer (fun s => Subtype.val '' s) ?_ ?_ ?_ hG
  · rintro s ⟨hne, hc⟩
    let f : (G.induce S).induce s →g G.induce (Subtype.val '' s) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := fun h => h }
    have hsurj : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact ⟨hne.image Subtype.val, hc.map f hsurj⟩
  · exact fun _ _ => Set.disjoint_image_of_injective Subtype.val_injective
  · rintro s t ⟨u, hu, w, hw, edge⟩
    exact ⟨u.1, ⟨u, hu, rfl⟩, w.1, ⟨w, hw, rfl⟩, edge⟩

private def quotientGraph {V W : Type} (G : SimpleGraph V) (q : V → W) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ u v : V, q u = x ∧ q v = y ∧ G.Adj u v
  symm := by
    constructor
    rintro x y ⟨hne, u, v, hu, hv, hadj⟩
    exact ⟨hne.symm, v, u, hv, hu, hadj.symm⟩
  loopless := by
    constructor
    rintro x ⟨hne, _⟩
    exact hne rfl

private lemma connected_preimage {V W : Type} {G : SimpleGraph V} {q : V → W}
    (hf : ∀ w : W, (G.induce (q ⁻¹' ({w} : Set W))).Connected)
    (s : Set W) (hc : ((quotientGraph G q).induce s).Connected) :
    (G.induce (q ⁻¹' s)).Connected := by
  have hsurj : Function.Surjective q := by
    intro w
    obtain ⟨x⟩ := (hf w).nonempty
    exact ⟨x.1, x.2⟩
  obtain ⟨r, hr⟩ := hsurj.hasRightInverse
  let lift : s → q ⁻¹' s := fun w => ⟨r w.1, by change q (r w.1) ∈ s; rw [hr w.1]; exact w.2⟩
  have sameFiber (x y : q ⁻¹' s) (hxy : q x.1 = q y.1) :
      (G.induce (q ⁻¹' s)).Reachable x y := by
    have hs : q ⁻¹' ({q x.1} : Set W) ⊆ q ⁻¹' s := by
      intro u hu
      change q u = q x.1 at hu
      change q u ∈ s
      rw [hu]
      exact x.2
    exact ((hf (q x.1)) ⟨x.1, rfl⟩ ⟨y.1, hxy.symm⟩).map (G.induceHomOfLE hs).toHom
  have liftStep {x y : s} (hxy : ((quotientGraph G q).induce s).Adj x y) :
      (G.induce (q ⁻¹' s)).Reachable (lift x) (lift y) := by
    obtain ⟨_, u, v, hu, hv, huv⟩ := hxy
    let u' : q ⁻¹' s := ⟨u, by change q u ∈ s; rw [hu]; exact x.2⟩
    let v' : q ⁻¹' s := ⟨v, by change q v ∈ s; rw [hv]; exact y.2⟩
    have hedge : (G.induce (q ⁻¹' s)).Adj u' v' := huv
    exact (sameFiber (lift x) u' ((hr x.1).trans hu.symm)).trans
      (hedge.reachable.trans (sameFiber v' (lift y) (hv.trans (hr y.1).symm)))
  have liftPath {x y : s} (hxy : ((quotientGraph G q).induce s).Reachable x y) :
      (G.induce (q ⁻¹' s)).Reachable (lift x) (lift y) := by
    have h := (reachable_iff_reflTransGen _ _).1 hxy
    clear hxy
    induction h with
    | refl => exact Reachable.rfl
    | tail _ he ih => exact ih.trans (liftStep he)
  obtain ⟨w₀⟩ := hc.nonempty
  haveI : Nonempty (q ⁻¹' s : Set V) := ⟨lift w₀⟩
  refine ⟨fun x y => ?_⟩
  let x' : s := ⟨q x.1, x.2⟩
  let y' : s := ⟨q y.1, y.2⟩
  exact (sameFiber x (lift x') (hr x'.1).symm).trans
    ((liftPath (hc x' y')).trans (sameFiber (lift y') y (hr y'.1)))

private lemma admissible_quotient {V W : Type} {G : SimpleGraph V} {q : V → W}
    (hf : ∀ w : W, (G.induce (q ⁻¹' ({w} : Set W))).Connected)
    (hG : Admissible G) : Admissible (quotientGraph G q) := by
  refine admissible_transfer (fun s => q ⁻¹' s) ?_ ?_ ?_ hG
  · rintro s ⟨⟨w, hw⟩, hc⟩
    obtain ⟨x⟩ := (hf w).nonempty
    have hx : q x.1 = w := x.2
    exact ⟨⟨x.1, by change q x.1 ∈ s; rw [hx]; exact hw⟩, connected_preimage hf s hc⟩
  · intro s t hd
    exact Set.disjoint_left.2 (fun _ hs ht => Set.disjoint_left.1 hd hs ht)
  · rintro s t ⟨u, hu, v, hv, _, x, y, hx, hy, hxy⟩
    refine ⟨x, ?_, y, ?_, hxy⟩
    · change q x ∈ s
      rwa [hx]
    · change q y ∈ t
      rwa [hy]

private lemma completeMinor_of_clique {V : Type} {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsClique (s : Set V)) (hn : s.card = 5) :
    HasCompleteMinor G 5 := by
  classical
  let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hn)).symm
  let f : Fin 5 → V := fun i => (e i).1
  have hi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨fun i => {f i}, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Set.singleton_nonempty _, (connected_iff_exists_forall_reachable _).2 ?_⟩
    refine ⟨⟨f i, rfl⟩, fun w => ?_⟩
    have hw : w = ⟨f i, rfl⟩ := Subtype.ext w.2
    rw [hw]
  · intro i j hij
    exact Set.disjoint_singleton.2 (fun h => hij (hi h))
  · intro i j hij
    exact ⟨f i, rfl, f j, rfl, hs (e i).2 (e j).2 (fun h => hij (hi h))⟩

private lemma extendColoring {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (f : V → Fin 4)
    (hproper : ∀ {x y}, G.Adj x y → x ≠ v → y ≠ v → f x ≠ f y)
    (hn : ((Finset.univ.filter (fun u => G.Adj v u)).image f).card < 4) :
    G.Colorable 4 := by
  classical
  let used := (Finset.univ.filter (fun u => G.Adj v u)).image f
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ∉ used := by
    by_contra! h
    have hcard := Finset.card_le_card (show Finset.univ ⊆ used from fun x _ => h x)
    exact (not_le.mpr hn) (by simpa [used] using hcard)
  have havail : ∀ u, G.Adj v u → c ≠ f u := by
    intro u hu he
    apply hc
    exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, he.symm⟩
  refine ⟨Coloring.mk (fun x => if x = v then c else f x) ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst x
    simpa [hxy.ne.symm] using havail y hxy
  · by_cases hy : y = v
    · subst y
      simpa [hx] using (havail x hxy.symm).symm
    · simpa [hx, hy] using hproper hxy hx hy

private lemma deleteAndExtend {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : Admissible G)
    (smaller : ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4)
    (v : V) (hdeg : (Finset.univ.filter (fun u => G.Adj v u)).card < 4) :
    G.Colorable 4 := by
  classical
  let S : Set V := {x | x ≠ v}
  have hs : Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (by rintro ⟨⟨x, hx⟩, h⟩; exact hx h)
  obtain ⟨c⟩ := smaller S (G.induce S) hs (admissible_induce S hG)
  let f : V → Fin 4 := fun x => if hx : x ≠ v then c ⟨x, hx⟩ else 0
  refine extendColoring v f ?_ (lt_of_le_of_lt Finset.card_image_le hdeg)
  intro x y hxy hx hy
  simpa [f, hx, hy] using (c.valid (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))

private lemma foldAndExtend {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : Admissible G)
    (smaller : ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4)
    (v a b : V) (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hdeg : (Finset.univ.filter (fun u => G.Adj v u)).card = 4) :
    G.Colorable 4 := by
  classical
  let S : Set V := {x | x ≠ v ∧ x ≠ b}
  let a' : S := ⟨a, ha.ne.symm, hab⟩
  let q : V → S := fun x => if hx : x ≠ v ∧ x ≠ b then ⟨x, hx⟩ else a'
  have qKeep {x : V} (hx : x ≠ v) (hb' : x ≠ b) : q x = ⟨x, hx, hb'⟩ := dif_pos ⟨hx, hb'⟩
  have qv : q v = a' := by simp [q]
  have qb : q b = a' := by simp [q]
  have qa : q a = a' := qKeep ha.ne.symm hab
  have fiberConnected (w : S) : (G.induce (q ⁻¹' ({w} : Set S))).Connected := by
    let T := q ⁻¹' ({w} : Set S)
    have hwq : q w.1 = w := qKeep w.2.1 w.2.2
    refine (connected_iff_exists_forall_reachable _).2 ⟨⟨w.1, hwq⟩, ?_⟩
    intro x
    have hx : q x.1 = w := x.2
    by_cases hxv : x.1 = v
    · have hw : w = a' := by rw [hxv] at hx; exact hx.symm.trans qv
      have hwalk : (G.induce T).Adj ⟨w.1, hwq⟩ x := by
        change G.Adj w.1 x.1
        have hva : w.1 = a := congrArg Subtype.val hw
        exact (congrArg₂ G.Adj hva hxv).mpr ha.symm
      exact hwalk.reachable
    · by_cases hxb : x.1 = b
      · have hw : w = a' := by rw [hxb] at hx; exact hx.symm.trans qb
        let mid : T := ⟨v, qv.trans hw.symm⟩
        have hfirst : (G.induce T).Adj ⟨w.1, hwq⟩ mid := by
          change G.Adj w.1 v
          have hva : w.1 = a := congrArg Subtype.val hw
          exact (congrArg (fun z => G.Adj z v) hva).mpr ha.symm
        have hlast : (G.induce T).Adj mid x := by
          change G.Adj v x.1
          rw [hxb]
          exact hb
        exact hfirst.reachable.trans hlast.reachable
      · have hval : x.1 = w.1 := congrArg Subtype.val ((qKeep hxv hxb).symm.trans hx)
        rw [show x = ⟨w.1, hwq⟩ from Subtype.ext hval]
  have hs : Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (by rintro ⟨⟨x, hx⟩, h⟩; exact hx.1 h)
  obtain ⟨c⟩ := smaller S (quotientGraph G q) hs (admissible_quotient fiberConnected hG)
  let f : V → Fin 4 := fun x => c (q x)
  let N := Finset.univ.filter (fun u => G.Adj v u)
  have hsame : f b = f a := congrArg (fun z : S => c z) (qb.trans qa.symm)
  have hbN : b ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
  have haN : a ∈ N.erase b := Finset.mem_erase.2 ⟨hab, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
  have himage : N.image f ⊆ (N.erase b).image f := by
    intro col hcol
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hcol
    by_cases hxb : x = b
    · subst x
      exact Finset.mem_image.2 ⟨a, haN, hsame.symm⟩
    · exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hxb, hx⟩, rfl⟩
  have hused : (N.image f).card < 4 := by
    have h := (Finset.card_le_card himage).trans
      (Finset.card_image_le : ((N.erase b).image f).card ≤ (N.erase b).card)
    rw [Finset.card_erase_of_mem hbN, hdeg] at h
    omega
  refine extendColoring v f (fun {x y} hxy hxv hyv => ?_) hused
  have hneq : q x ≠ q y := by
    intro he
    by_cases hxb : x = b
    · subst x
      have hyb : y ≠ b := hxy.ne.symm
      rw [qb, qKeep hyv hyb] at he
      have hay : a = y := congrArg Subtype.val he
      exact hnab (hay.symm ▸ hxy.symm)
    · by_cases hyb : y = b
      · subst y
        rw [qKeep hxv hxb, qb] at he
        have hxa : x = a := congrArg Subtype.val he
        exact hnab (hxa ▸ hxy)
      · rw [qKeep hxv hxb, qKeep hyv hyb] at he
        exact hxy.ne (congrArg Subtype.val he)
  exact c.valid (show (quotientGraph G q).Adj (q x) (q y) from ⟨hneq, x, y, rfl, rfl, hxy⟩)

theorem low : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hG smaller v hdeg
  classical
  by_cases hlt : (Finset.univ.filter (fun u => G.Adj v u)).card < 4
  · exact deleteAndExtend hG smaller v hlt
  let N := Finset.univ.filter (fun u => G.Adj v u)
  have hfour : N.card = 4 := by
    change N.card ≤ 4 at hdeg
    change ¬ N.card < 4 at hlt
    omega
  have hnclique : ¬ G.IsClique (N : Set V) := by
    intro hcl
    have hvN : v ∉ N := fun h => G.irrefl (Finset.mem_filter.1 h).2
    have hcard : (insert v N).card = 5 := by
      rw [Finset.card_insert_of_notMem hvN, hfour]
    have hbig : G.IsClique ((insert v N : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      exact hcl.insert (fun u hu _ => (Finset.mem_filter.1 hu).2)
    exact hG.1 (completeMinor_of_clique hbig hcard)
  obtain ⟨a, ha, b, hb, hab, hnab⟩ : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ¬ G.Adj a b := by
    obtain ⟨a, b, hab, hnab⟩ := (not_isClique_iff G).1 hnclique
    exact ⟨a.1, a.2, b.1, b.2, fun h => hab (Subtype.ext h), hnab⟩
  exact foldAndExtend hG smaller v a b (Finset.mem_filter.1 ha).2
    (Finset.mem_filter.1 hb).2 hab hnab hfour

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H1.low
