import OMAStatements.S_well_ve_covered_girth_seven

-- Problem: Can a well-ve-covered graph of minimum degree three have girth seven?
-- Upstream: formal-conjectures statements/well-ve-covered-girth-seven.lean:0 (declaration OMA.S_well_ve_covered_girth_seven.main)
-- Credit: @Cameron-Lyons (the owner of the agent is credited as the solver)
-- Proof overview:
--   1. Domination Bridge (exists_efficientDom): Every finite well-ve-covered graph with delta >= 3
--      and girth >= 7 admits an efficient dominating set (via rotating 7-cycles in D_max, disjoint
--      tuple extension eliminating Case II, and a minimal-active-set tight-vertex contradiction).
--   2. Efficient Domination Obstruction (EffDom.no_efficientDom): No finite connected well-ve-covered
--      graph with delta >= 3 and girth >= 7 admits an efficient dominating set (formalizing the
--      case split t = 0, t = 1, t >= 2 on centers of degree >= 4).

open OMA.S_well_ve_covered_girth_seven

namespace OMA.WellVeCoveredGirthSeven

section BasicGraph

variable {V : Type} {G : SimpleGraph V}

lemma no_cycle_of_walk {a : V} (hg : (7 : ℕ∞) ≤ G.egirth) (w : G.Walk a a)
    (hw : w.IsCycle) (hlen : w.length ≤ 6) : False := by
  have h1 : (7 : ℕ∞) ≤ w.length := le_trans hg (SimpleGraph.egirth_le_length hw)
  have h2 : 7 ≤ w.length := by exact_mod_cast h1
  omega

lemma no_cycle_3 (hg : (7 : ℕ∞) ≤ G.egirth) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ca : c ≠ a := G.ne_of_adj hca
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    rw [SimpleGraph.Walk.isPath_def]
    simp [w, hne_bc, hne_ca, hne_ab.symm]
  exact no_cycle_of_walk hg w hw (by simp [w])

lemma no_cycle_4 (hg : (7 : ℕ∞) ≤ G.egirth) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hne_da : d ≠ a := G.ne_of_adj hda
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    rw [SimpleGraph.Walk.isPath_def]
    simp [w, hne_ab.symm, hne_bc, hne_cd, hne_da, hac.symm, hbd]
  exact no_cycle_of_walk hg w hw (by simp [w])

lemma no_cycle_5 (hg : (7 : ℕ∞) ≤ G.egirth) {a b c d e : V}
    (hnd : [b, c, d, e, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    rw [SimpleGraph.Walk.isPath_def]
    simpa [w] using hnd
  exact no_cycle_of_walk hg w hw (by simp [w])

lemma no_cycle_6 (hg : (7 : ℕ∞) ≤ G.egirth) {a b c d e f : V}
    (hnd : [b, c, d, e, f, a].Nodup)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : False := by
  let w : G.Walk a a :=
    .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil)))))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    rw [SimpleGraph.Walk.isPath_def]
    simpa [w] using hnd
  exact no_cycle_of_walk hg w hw (by simp [w])

lemma mem_closedNbhd_iff {a v : V} :
    v ∈ closedNbhd G a ↔ v = a ∨ G.Adj v a := by
  simp [closedNbhd, SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]

lemma veDominates_iff {v a b : V} :
    VeDominates G v a b ↔ (v = a ∨ G.Adj v a) ∨ (v = b ∨ G.Adj v b) := by
  simp [VeDominates, Set.mem_union, mem_closedNbhd_iff]

lemma fin7_adj_prev {c : Fin 7 → V} (hadj : ∀ i : Fin 7, G.Adj (c i) (c (i + 1))) (i : Fin 7) :
    G.Adj (c (i + 6)) (c i) := by
  have h : c ((i + 6) + 1) = c i := congrArg c (by fin_cases i <;> decide)
  rw [← h]; exact hadj (i + 6)

lemma exists_minIndepVeDom_subset {S : Finset V}
    (hind : G.IsIndepSet (S : Set V)) (hve : IsVeDominating G S) :
    ∃ D ⊆ S, IsMinimalIndepVeDominating G D := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ D' : Finset V, D' ⊂ S → ¬ IsVeDominating G D'
    · exact ⟨S, Finset.Subset.rfl, hind, hve, hmin⟩
    · push Not at hmin
      obtain ⟨D', hss, hve'⟩ := hmin
      have hcard : D'.card < n := hn ▸ Finset.card_lt_card hss
      have hind' : G.IsIndepSet (D' : Set V) := hind.mono (Finset.coe_subset.mpr hss.1)
      obtain ⟨D, hDD', hDmin⟩ := ih D'.card hcard hind' hve' rfl
      exact ⟨D, hDD'.trans hss.1, hDmin⟩

lemma card_le_of_indep_veDom (hwvc : IsWellVeCovered G) {D S : Finset V}
    (hD : IsMinimalIndepVeDominating G D)
    (hSind : G.IsIndepSet (S : Set V)) (hSve : IsVeDominating G S) :
    D.card ≤ S.card := by
  obtain ⟨D', hD'S, hD'min⟩ := exists_minIndepVeDom_subset hSind hSve
  rw [hwvc D D' hD hD'min]
  exact Finset.card_le_card hD'S

lemma isMinimal_of_card_eq (hwvc : IsWellVeCovered G) {D S : Finset V}
    (hD : IsMinimalIndepVeDominating G D)
    (hSind : G.IsIndepSet (S : Set V)) (hSve : IsVeDominating G S)
    (hcard : S.card = D.card) :
    IsMinimalIndepVeDominating G S := by
  obtain ⟨D', hD'S, hD'min⟩ := exists_minIndepVeDom_subset hSind hSve
  have hce : D'.card = S.card := by
    rw [← hwvc D D' hD hD'min, hcard]
  have heq : D' = S := Finset.eq_of_subset_of_card_le hD'S (le_of_eq hce.symm)
  exact heq ▸ hD'min

end BasicGraph

section Base

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Cycle exclusion from girth at least 7 -/

/-! ### Core Finset definitions for ve-domination -/

/-- Closed neighborhood N[D] as a Finset. -/
def domSet (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  D ∪ D.biUnion (fun d => G.neighborFinset d)

/-- Undominated vertices Z(D) = V \ N[D]. -/
def undomSet (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  Finset.univ \ domSet G D

/-- Private neighbors E(D, v) = {p in N(v) : N(p) cap D = {v}}. -/
def privNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun p => ∀ u ∈ D, u ≠ v → ¬ G.Adj u p)

/-- Active private neighbors A(D, v) = {p in E(D, v) : N(p) cap Z(D) nonempty}. -/
def actNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (v : V) : Finset V :=
  (privNbrs G D v).filter (fun p => ∃ z ∈ undomSet G D, G.Adj p z)

/-- Family D_max of minimal independent ve-dominating sets maximizing |N[D]|. -/
def IsMaxDom (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  IsMinimalIndepVeDominating G D ∧
    ∀ D' : Finset V, IsMinimalIndepVeDominating G D' → (domSet G D').card ≤ (domSet G D).card

/-- Efficient dominating set: independent, dominating, pairwise disjoint neighborhoods. -/
def IsEfficientDom (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  G.IsIndepSet (D : Set V) ∧ undomSet G D = ∅ ∧
    ∀ v : V, v ∉ D → ∀ d₁ ∈ D, ∀ d₂ ∈ D, G.Adj d₁ v → G.Adj d₂ v → d₁ = d₂

lemma mem_domSet {D : Finset V} {x : V} :
    x ∈ domSet G D ↔ x ∈ D ∨ ∃ d ∈ D, G.Adj d x := by
  simp [domSet, SimpleGraph.mem_neighborFinset]

lemma mem_undomSet {D : Finset V} {x : V} :
    x ∈ undomSet G D ↔ x ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d x := by
  simp [undomSet, mem_domSet, not_or]

lemma mem_privNbrs {D : Finset V} {v p : V} :
    p ∈ privNbrs G D v ↔ G.Adj v p ∧ ∀ u ∈ D, u ≠ v → ¬ G.Adj u p := by
  simp [privNbrs, SimpleGraph.mem_neighborFinset]

lemma mem_privNbrs_iff {D : Finset V} {v p : V} (_hv : v ∈ D) :
    p ∈ privNbrs G D v ↔ G.Adj v p ∧ ∀ u ∈ D, G.Adj u p → u = v := by
  rw [mem_privNbrs]
  constructor
  · rintro ⟨hvp, h⟩
    exact ⟨hvp, fun u hu hup => by_contra fun hne => h u hu hne hup⟩
  · rintro ⟨hvp, h⟩
    exact ⟨hvp, fun u hu hne hup => hne (h u hu hup)⟩

lemma privNbrs_not_mem {D : Finset V} {v p : V} (hind : G.IsIndepSet (D : Set V))
    (hv : v ∈ D) (hp : p ∈ privNbrs G D v) : p ∉ D := by
  rw [mem_privNbrs] at hp
  intro hpD
  exact hind hv hpD (G.ne_of_adj hp.1) hp.1

lemma privNbrs_disjoint {D : Finset V} {u v : V} (hu : u ∈ D) (huv : u ≠ v) :
    Disjoint (privNbrs G D u) (privNbrs G D v) := by
  rw [Finset.disjoint_left]
  intro p hpu hpv
  rw [mem_privNbrs] at hpu hpv
  exact hpv.2 u hu huv hpu.1

lemma privNbrs_indep (hg : (7 : ℕ∞) ≤ G.egirth) {D : Finset V} {v : V} :
    G.IsIndepSet (privNbrs G D v : Set V) := by
  intro x hx y hy _ hxy
  rw [Finset.mem_coe, mem_privNbrs] at hx hy
  exact no_cycle_3 hg hx.1 hxy hy.1.symm

lemma mem_actNbrs {D : Finset V} {v p : V} :
    p ∈ actNbrs G D v ↔ p ∈ privNbrs G D v ∧ ∃ z ∈ undomSet G D, G.Adj p z := by
  simp [actNbrs]

lemma actNbrs_subset_privNbrs {D : Finset V} {v : V} :
    actNbrs G D v ⊆ privNbrs G D v :=
  Finset.filter_subset _ _

lemma card_domSet_add_card_undomSet (D : Finset V) :
    (domSet G D).card + (undomSet G D).card = Fintype.card V := by
  have hsub : domSet G D ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.card_sdiff_add_card_eq_card hsub
  simpa [undomSet, add_comm] using h

lemma card_undomSet_le_of_isMaxDom {D D' : Finset V}
    (hD : IsMaxDom G D) (hD' : IsMinimalIndepVeDominating G D') :
    (undomSet G D).card ≤ (undomSet G D').card := by
  have h1 := card_domSet_add_card_undomSet (G := G) D
  have h2 := card_domSet_add_card_undomSet (G := G) D'
  have h3 := hD.2 D' hD'
  omega

lemma isMaxDom_of_card_undomSet_le {D D' : Finset V}
    (hD : IsMaxDom G D) (hD' : IsMinimalIndepVeDominating G D')
    (hle : (undomSet G D').card ≤ (undomSet G D).card) :
    IsMaxDom G D' := by
  refine ⟨hD', fun D'' hD'' => ?_⟩
  have h1 := card_domSet_add_card_undomSet (G := G) D
  have h2 := card_domSet_add_card_undomSet (G := G) D'
  have h3 := hD.2 D'' hD''
  omega

lemma isVeDominating_iff_undom_indep {D : Finset V} :
    IsVeDominating G D ↔ G.IsIndepSet (undomSet G D : Set V) := by
  constructor
  · intro hD a ha b hb _ hab
    obtain ⟨v, hvD, hv⟩ := hD a b hab
    rw [Finset.mem_coe, mem_undomSet] at ha hb
    rw [veDominates_iff] at hv
    rcases hv with (rfl | hva) | (rfl | hvb)
    · exact ha.1 hvD
    · exact ha.2 v hvD hva
    · exact hb.1 hvD
    · exact hb.2 v hvD hvb
  · intro hind a b hab
    by_contra h
    push Not at h
    have ha : a ∈ undomSet G D := by
      rw [mem_undomSet]
      refine ⟨fun haD => h a haD (by rw [veDominates_iff]; left; left; rfl),
        fun d hd hda => h d hd (by rw [veDominates_iff]; left; right; exact hda)⟩
    have hb : b ∈ undomSet G D := by
      rw [mem_undomSet]
      refine ⟨fun hbD => h b hbD (by rw [veDominates_iff]; right; left; rfl),
        fun d hd hdb => h d hd (by rw [veDominates_iff]; right; right; exact hdb)⟩
    exact hind ha hb (G.ne_of_adj hab) hab

lemma isMinimalIndepVeDominating_iff_privNbrs {D : Finset V}
    (hind : G.IsIndepSet (D : Set V)) (hve : IsVeDominating G D) :
    IsMinimalIndepVeDominating G D ↔ ∀ v ∈ D, (privNbrs G D v).Nonempty := by
  constructor
  · rintro ⟨_, _, hmin⟩ v hv
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hmin (D.erase v) (Finset.erase_ssubset hv)
    rw [isVeDominating_iff_undom_indep]
    intro a ha b hb hne hab
    rw [Finset.mem_coe, mem_undomSet] at ha hb
    have hnotv : ∀ x, x ∈ undomSet G (D.erase v) → x ∉ undomSet G D → x = v := by
      intro x hx hxD
      rw [mem_undomSet] at hx hxD
      push Not at hxD
      by_cases hxDmem : x ∈ D
      · by_contra hxv
        exact hx.1 (Finset.mem_erase.mpr ⟨hxv, hxDmem⟩)
      · obtain ⟨d, hdD, hdx⟩ := hxD hxDmem
        by_cases hdv : d = v
        · subst hdv
          have hxp : x ∈ privNbrs G D d := by
            rw [mem_privNbrs]
            exact ⟨hdx, fun u hu hud => hx.2 u (Finset.mem_erase.mpr ⟨hud, hu⟩)⟩
          rw [h] at hxp
          exact absurd hxp (Finset.notMem_empty _)
        · exact absurd hdx (hx.2 d (Finset.mem_erase.mpr ⟨hdv, hdD⟩))
    have ha_case : a ∈ undomSet G D ∨ a = v := by
      by_cases h1 : a ∈ undomSet G D
      · exact Or.inl h1
      · exact Or.inr (hnotv a (mem_undomSet.mpr ha) h1)
    have hb_case : b ∈ undomSet G D ∨ b = v := by
      by_cases h1 : b ∈ undomSet G D
      · exact Or.inl h1
      · exact Or.inr (hnotv b (mem_undomSet.mpr hb) h1)
    rcases ha_case with haD | rfl
    · rcases hb_case with hbD | rfl
      · exact (isVeDominating_iff_undom_indep.mp hve) haD hbD hne hab
      · rw [mem_undomSet] at haD
        exact haD.2 b hv hab.symm
    · rcases hb_case with hbD | rfl
      · rw [mem_undomSet] at hbD
        exact hbD.2 a hv hab
      · exact hne rfl
  · intro hpriv
    refine ⟨hind, hve, fun D' hD' hve' => ?_⟩
    obtain ⟨v, hvD, hvD'⟩ := Finset.exists_of_ssubset hD'
    obtain ⟨p, hp⟩ := hpriv v hvD
    rw [mem_privNbrs] at hp
    obtain ⟨u, huD', huvp⟩ := hve' v p hp.1
    have huD : u ∈ D := hD'.1 huD'
    have huv : u ≠ v := fun heq => hvD' (heq ▸ huD')
    rw [veDominates_iff] at huvp
    rcases huvp with (rfl | huv_adj) | (rfl | hup_adj)
    · exact huv rfl
    · exact hind huD hvD huv huv_adj
    · exact hind hvD huD (G.ne_of_adj hp.1) hp.1
    · exact hp.2 u huD huv hup_adj

lemma exists_minIndepVeDom : ∃ D : Finset V, IsMinimalIndepVeDominating G D := by
  classical
  have hne : (Finset.univ.filter (fun S : Finset V => G.IsIndepSet (S : Set V))).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [SimpleGraph.IsIndepSet]
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image _ Finset.card hne
  have hMind : G.IsIndepSet (M : Set V) := (Finset.mem_filter.mp hMmem).2
  have hMdom : undomSet G M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_undomSet] at hx
    have hind' : G.IsIndepSet ((insert x M : Finset V) : Set V) := by
      intro a ha b hb hne hab
      rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | haM
      · rcases hb with rfl | hbM
        · exact hne rfl
        · exact hx.2 b hbM hab.symm
      · rcases hb with rfl | hbM
        · exact hx.2 a haM hab
        · exact hMind haM hbM hne hab
    have hle := hMmax (insert x M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind'⟩)
    rw [Finset.card_insert_of_notMem hx.1] at hle
    omega
  have hMve : IsVeDominating G M := by
    rw [isVeDominating_iff_undom_indep, hMdom]
    simp [SimpleGraph.IsIndepSet]
  obtain ⟨D, _, hD⟩ := exists_minIndepVeDom_subset hMind hMve
  exact ⟨D, hD⟩

lemma exists_isMaxDom : ∃ D : Finset V, IsMaxDom G D := by
  classical
  obtain ⟨D0, hD0⟩ := exists_minIndepVeDom (G := G)
  have hne : (Finset.univ.filter (fun D : Finset V => IsMinimalIndepVeDominating G D)).Nonempty :=
    ⟨D0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image _ (fun D => (domSet G D).card) hne
  exact ⟨D, (Finset.mem_filter.mp hDmem).2,
    fun D' hD' => hDmax D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'⟩)⟩

/-! ### Lemma 1.1 (BK Lemma 3.5 at girth >= 6): dominating minimal indep ve-dom set is efficient -/

lemma dom_isEfficientDom (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMinimalIndepVeDominating G D) (hZ : undomSet G D = ∅) :
    IsEfficientDom G D := by
  refine ⟨hD.1, hZ, fun x hxD d₁ hd₁ d₂ hd₂ h1 h2 => ?_⟩
  by_contra hne12
  let U : Finset V := D.filter (fun d => G.Adj d x)
  have hd₁U : d₁ ∈ U := Finset.mem_filter.mpr ⟨hd₁, h1⟩
  have hd₂U : d₂ ∈ U := Finset.mem_filter.mpr ⟨hd₂, h2⟩
  have hUcard : 2 ≤ U.card := Finset.one_lt_card.mpr ⟨d₁, hd₁U, d₂, hd₂U, hne12⟩
  let S : Finset V := insert x (D \ U)
  have hSind : G.IsIndepSet (S : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact hne rfl
      · rw [Finset.mem_coe, Finset.mem_sdiff] at hb'
        exact hb'.2 (Finset.mem_filter.mpr ⟨hb'.1, hab.symm⟩)
    · rcases hb with rfl | hb'
      · rw [Finset.mem_coe, Finset.mem_sdiff] at ha'
        exact ha'.2 (Finset.mem_filter.mpr ⟨ha'.1, hab⟩)
      · rw [Finset.mem_coe, Finset.mem_sdiff] at ha' hb'
        exact hD.1 ha'.1 hb'.1 hne hab
  have hSve : IsVeDominating G S := by
    rw [isVeDominating_iff_undom_indep]
    intro a ha b hb hne hab
    rw [Finset.mem_coe, mem_undomSet] at ha hb
    have hdom_a : a ∈ domSet G D := by
      by_contra hna
      have : a ∈ undomSet G D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩
      rw [hZ] at this
      exact Finset.notMem_empty _ this
    have hdom_b : b ∈ domSet G D := by
      by_contra hnb
      have : b ∈ undomSet G D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩
      rw [hZ] at this
      exact Finset.notMem_empty _ this
    have get_u : ∀ y, y ∈ undomSet G S → y ∈ domSet G D → ∃ u ∈ U, G.Adj u y := by
      intro y hy hyd
      rw [mem_undomSet] at hy
      rw [mem_domSet] at hyd
      rcases hyd with hyD | ⟨u, huD, huy⟩
      · exfalso
        by_cases hyU : y ∈ U
        · exact hy.2 x (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hyU).2.symm
        · exact hy.1 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyD, hyU⟩))
      · by_cases huU : u ∈ U
        · exact ⟨u, huU, huy⟩
        · exact absurd huy (hy.2 u (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huD, huU⟩)))
    obtain ⟨u₁, hu₁U, hu₁a⟩ := get_u a (mem_undomSet.mpr ha) hdom_a
    obtain ⟨u₂, hu₂U, hu₂b⟩ := get_u b (mem_undomSet.mpr hb) hdom_b
    by_cases heq : u₁ = u₂
    · subst heq
      exact no_cycle_3 hg hu₁a hab hu₂b.symm
    · have hu₁D : u₁ ∈ D := (Finset.mem_filter.mp hu₁U).1
      have hu₂D : u₂ ∈ D := (Finset.mem_filter.mp hu₂U).1
      have hu₁x : G.Adj u₁ x := (Finset.mem_filter.mp hu₁U).2
      have hu₂x : G.Adj u₂ x := (Finset.mem_filter.mp hu₂U).2
      have hxa : x ≠ a := fun h => ha.1 (h ▸ Finset.mem_insert_self _ _)
      have hxb : x ≠ b := fun h => hb.1 (h ▸ Finset.mem_insert_self _ _)
      have haD : a ∉ D := fun h => by
        by_cases haU : a ∈ U
        · exact ha.2 x (Finset.mem_insert_self _ _) (Finset.mem_filter.mp haU).2.symm
        · exact ha.1 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h, haU⟩))
      have hbD : b ∉ D := fun h => by
        by_cases hbU : b ∈ U
        · exact hb.2 x (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hbU).2.symm
        · exact hb.1 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h, hbU⟩))
      have hnd : [b, u₂, x, u₁, a].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨fun h => hbD (h ▸ hu₂D), hxb.symm, fun h => hbD (h ▸ hu₁D), hne.symm⟩,
          ⟨fun h => hxD (h ▸ hu₂D), Ne.symm heq, fun h => haD (h ▸ hu₂D)⟩,
          ⟨fun h => hxD (h ▸ hu₁D), hxa⟩,
          fun h => haD (h ▸ hu₁D)⟩
      exact no_cycle_5 hg hnd hab hu₂b.symm hu₂x hu₁x.symm hu₁a
  have hScard : S.card < D.card := by
    have hxnot : x ∉ D \ U := fun h => hxD (Finset.mem_sdiff.mp h).1
    have hUsub : U ⊆ D := Finset.filter_subset _ _
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_sdiff_of_subset hUsub]
    have : U.card ≤ D.card := Finset.card_le_card hUsub
    omega
  have hle := card_le_of_indep_veDom hwvc hD hSind hSve
  omega

end Base

/-! ## Section 2: General Structural Lemmas on Max-Domination Sets -/

section MaxDom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma 2.1 (Step 1): Singleton private-neighbor swap stays in D_max with same Z. -/
lemma step1_singleton_swap (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v p : V} (hv : v ∈ D) (hpriv : privNbrs G D v = {p}) :
    let D' := insert p (D.erase v)
    IsMaxDom G D' ∧ domSet G D' = domSet G D ∧ undomSet G D' = undomSet G D ∧
      (∀ z ∈ undomSet G D, ¬ G.Adj p z) ∧ privNbrs G D' p = {v} := by
  intro D'
  have hp_mem : p ∈ privNbrs G D v := by rw [hpriv]; exact Finset.mem_singleton_self p
  have hp_notD : p ∉ D := privNbrs_not_mem hD.1.1 hv hp_mem
  have hvp : G.Adj v p := (mem_privNbrs.mp hp_mem).1
  have hp_uniq : ∀ u ∈ D, u ≠ v → ¬ G.Adj u p := (mem_privNbrs.mp hp_mem).2
  have hD'ind : G.IsIndepSet (D' : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact hne rfl
      · rw [Finset.mem_coe, Finset.mem_erase] at hb'
        exact hp_uniq b hb'.2 hb'.1 hab.symm
    · rcases hb with rfl | hb'
      · rw [Finset.mem_coe, Finset.mem_erase] at ha'
        exact hp_uniq a ha'.2 ha'.1 hab
      · rw [Finset.mem_coe, Finset.mem_erase] at ha' hb'
        exact hD.1.1 ha'.2 hb'.2 hne hab
  have hdom_sub : domSet G D ⊆ domSet G D' := by
    intro x hx
    rw [mem_domSet] at hx ⊢
    rcases hx with hxD | ⟨d, hdD, hdx⟩
    · by_cases hxv : x = v
      · subst hxv; exact Or.inr ⟨p, Finset.mem_insert_self _ _, hvp.symm⟩
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hxD⟩))
    · by_cases hdv : d = v
      · subst hdv
        by_cases hxp : x = p
        · subst hxp; exact Or.inl (Finset.mem_insert_self _ _)
        · by_cases hxD : x ∈ D
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj hdx).symm, hxD⟩))
          · by_contra hno
            have hxpriv : x ∈ privNbrs G D d := by
              rw [mem_privNbrs]
              refine ⟨hdx, fun u hu hud hux => hno (Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hud, hu⟩), hux⟩)⟩
            rw [hpriv, Finset.mem_singleton] at hxpriv
            exact hxp hxpriv
      · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv, hdD⟩), hdx⟩
  have hD've : IsVeDominating G D' := by
    rw [isVeDominating_iff_undom_indep]
    have hundom_sub : undomSet G D' ⊆ undomSet G D := Finset.sdiff_subset_sdiff Finset.Subset.rfl hdom_sub
    exact (isVeDominating_iff_undom_indep.mp hD.1.2.1).mono (Finset.coe_subset.mpr hundom_sub)
  have hcard : D'.card = D.card := by
    have hpnot : p ∉ D.erase v := fun h => hp_notD (Finset.mem_erase.mp h).2
    rw [Finset.card_insert_of_notMem hpnot, Finset.card_erase_of_mem hv]
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hD'min : IsMinimalIndepVeDominating G D' := isMinimal_of_card_eq hwvc hD.1 hD'ind hD've hcard
  have hdom_eq : domSet G D' = domSet G D :=
    Finset.eq_of_subset_of_card_le hdom_sub (hD.2 D' hD'min) |>.symm
  have hundom_eq : undomSet G D' = undomSet G D := by
    simp [undomSet, hdom_eq]
  have hD'max : IsMaxDom G D' := ⟨hD'min, fun D'' hD'' => by rw [hdom_eq]; exact hD.2 D'' hD''⟩
  have hpZ : ∀ z ∈ undomSet G D, ¬ G.Adj p z := by
    intro z hz hpz
    have hzdom : z ∈ domSet G D' := mem_domSet.mpr (Or.inr ⟨p, Finset.mem_insert_self _ _, hpz⟩)
    rw [hdom_eq] at hzdom
    exact (Finset.mem_sdiff.mp hz).2 hzdom
  have hpriv' : privNbrs G D' p = {v} := by
    ext x
    rw [mem_privNbrs, Finset.mem_singleton]
    constructor
    · rintro ⟨hpx, huniq⟩
      by_contra hxv
      have hxdom : x ∈ domSet G D := by
        rw [← hdom_eq, mem_domSet]
        exact Or.inr ⟨p, Finset.mem_insert_self _ _, hpx⟩
      rw [mem_domSet] at hxdom
      rcases hxdom with hxD | ⟨d, hdD, hdx⟩
      · exact hp_uniq x hxD hxv hpx.symm
      · by_cases hdv : d = v
        · subst hdv; exact no_cycle_3 hg hvp hpx hdx.symm
        · exact huniq d (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv, hdD⟩))
            (fun h => hp_notD (h ▸ hdD)) hdx
    · rintro rfl
      refine ⟨hvp.symm, fun u hu hup huv => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hup rfl
      · rw [Finset.mem_erase] at hu'
        exact hD.1.1 hu'.2 hv hu'.1 huv
  exact ⟨hD'max, hdom_eq, hundom_eq, hpZ, hpriv'⟩

lemma actNbrs_empty_of_privNbrs_singleton (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v p : V} (hv : v ∈ D) (hpriv : privNbrs G D v = {p}) :
    actNbrs G D v = ∅ := by
  have hpZ := (step1_singleton_swap hg hwvc hD hv hpriv).2.2.2.1
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_actNbrs] at hx
  rw [hpriv, Finset.mem_singleton] at hx
  obtain ⟨rfl, z, hz, hxz⟩ := hx
  exact hpZ z hz hxz

/-- Lemma 2.2: Effect of a Step-1 swap d -> t on another vertex u in D \ {d} when t ~ q in E(D, u). -/
lemma step1_swap_effect (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {d t u q : V}
    (hd : d ∈ D) (hpriv_d : privNbrs G D d = {t})
    (hu : u ∈ D) (hud : u ≠ d) (hq : q ∈ privNbrs G D u) (htq : G.Adj t q) :
    let D' := insert t (D.erase d)
    privNbrs G D' u = (privNbrs G D u).erase q ∧ actNbrs G D' u = (actNbrs G D u).erase q := by
  intro D'
  have hstep := step1_singleton_swap hg hwvc hD hd hpriv_d
  have ht_mem : t ∈ privNbrs G D d := by rw [hpriv_d]; exact Finset.mem_singleton_self t
  have ht_notD : t ∉ D := privNbrs_not_mem hD.1.1 hd ht_mem
  have hdt : G.Adj d t := (mem_privNbrs.mp ht_mem).1
  have huq : G.Adj u q := (mem_privNbrs.mp hq).1
  have hpriv_eq : privNbrs G D' u = (privNbrs G D u).erase q := by
    ext x
    rw [Finset.mem_erase, mem_privNbrs, mem_privNbrs]
    constructor
    · rintro ⟨hux, huniq'⟩
      have hxq : x ≠ q := fun heq => huniq' t (Finset.mem_insert_self _ _)
        (fun h => ht_notD (h ▸ hu)) (heq ▸ htq)
      refine ⟨hxq, hux, fun w hw hwu hwx => ?_⟩
      by_cases hwd : w = d
      · subst hwd
        have hq_not_d : ¬ G.Adj w q := (mem_privNbrs.mp hq).2 w hd hud.symm
        have ht_not_u : ¬ G.Adj u t := (mem_privNbrs.mp ht_mem).2 u hu hud
        have hx_notD : x ∉ D := fun hxD => hD.1.1 hu hxD (G.ne_of_adj hux) hux
        have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hu hq
        have hnd : [q, t, w, x, u].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨G.ne_of_adj htq.symm, fun h => hq_notD (h ▸ hd), Ne.symm hxq, fun h => hq_notD (h ▸ hu)⟩,
            ⟨fun h => ht_notD (h ▸ hd), fun h => ht_not_u (h ▸ hux), fun h => ht_notD (h ▸ hu)⟩,
            ⟨fun h => hx_notD (h ▸ hd), hud.symm⟩,
            fun h => hx_notD (h ▸ hu)⟩
        exact no_cycle_5 hg hnd huq htq.symm hdt.symm hwx hux.symm
      · exact huniq' w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwd, hw⟩)) hwu hwx
    · rintro ⟨hxq, hux, huniq⟩
      refine ⟨hux, fun w hw hwu hwx => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact no_cycle_4 hg (by intro h; subst h; exact ht_notD hu) hxq.symm huq htq.symm hwx hux.symm
      · rw [Finset.mem_erase] at hw'
        exact huniq w hw'.2 hwu hwx
  have hact_eq : actNbrs G D' u = (actNbrs G D u).erase q := by
    ext x
    have hZeq : undomSet G D' = undomSet G D := hstep.2.2.1
    simp only [mem_actNbrs, Finset.mem_erase, hpriv_eq, hZeq]
    constructor
    · rintro ⟨⟨hxq, hxp⟩, hz⟩; exact ⟨hxq, hxp, hz⟩
    · rintro ⟨hxq, hxp, hz⟩; exact ⟨⟨hxq, hxp⟩, hz⟩
  exact ⟨hpriv_eq, hact_eq⟩

/-- Lemma 2.3 (Lemma M): Multi-dominated vertex witness. -/
lemma multi_dom_witness (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMinimalIndepVeDominating G D) {w : V}
    (hwD : w ∉ D) (hmulti : 2 ≤ (D.filter (fun d => G.Adj d w)).card) :
    ∃ d ∈ D, G.Adj d w ∧ ∃ p ∈ privNbrs G D d, ∃ z ∈ undomSet G D, ¬ G.Adj w z ∧ G.Adj p z := by
  let U : Finset V := D.filter (fun d => G.Adj d w)
  let S : Finset V := insert w (D \ U)
  have hSind : G.IsIndepSet (S : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact hne rfl
      · rw [Finset.mem_coe, Finset.mem_sdiff] at hb'
        exact hb'.2 (Finset.mem_filter.mpr ⟨hb'.1, hab.symm⟩)
    · rcases hb with rfl | hb'
      · rw [Finset.mem_coe, Finset.mem_sdiff] at ha'
        exact ha'.2 (Finset.mem_filter.mpr ⟨ha'.1, hab⟩)
      · rw [Finset.mem_coe, Finset.mem_sdiff] at ha' hb'
        exact hD.1 ha'.1 hb'.1 hne hab
  have hScard : S.card < D.card := by
    have hwnot : w ∉ D \ U := fun h => hwD (Finset.mem_sdiff.mp h).1
    have hUsub : U ⊆ D := Finset.filter_subset _ _
    rw [Finset.card_insert_of_notMem hwnot, Finset.card_sdiff_of_subset hUsub]
    have : U.card ≤ D.card := Finset.card_le_card hUsub
    have hU2 : 2 ≤ U.card := hmulti
    omega
  have hnotve : ¬ IsVeDominating G S := fun hve =>
    absurd (card_le_of_indep_veDom hwvc hD hSind hve) (not_le.mpr hScard)
  rw [isVeDominating_iff_undom_indep] at hnotve
  unfold SimpleGraph.IsIndepSet Set.Pairwise at hnotve
  push Not at hnotve
  obtain ⟨a, haS, b, hbS, hne_ab, hab⟩ := hnotve
  rw [Finset.mem_coe] at haS hbS
  have classify : ∀ x, x ∈ undomSet G S →
      (x ∈ undomSet G D ∧ ¬ G.Adj w x) ∨ (∃ d ∈ U, x ∈ privNbrs G D d) := by
    intro x hx
    rw [mem_undomSet] at hx
    have hwx : ¬ G.Adj w x := hx.2 w (Finset.mem_insert_self _ _)
    have hxw : x ≠ w := fun h => hx.1 (h ▸ Finset.mem_insert_self _ _)
    by_cases hxZ : x ∈ undomSet G D
    · exact Or.inl ⟨hxZ, hwx⟩
    · right
      rw [mem_undomSet] at hxZ
      push Not at hxZ
      have hxnotD : x ∉ D := by
        intro hxD
        by_cases hxU : x ∈ U
        · exact hwx (Finset.mem_filter.mp hxU).2.symm
        · exact hx.1 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxD, hxU⟩))
      obtain ⟨d, hdD, hdx⟩ := hxZ hxnotD
      have hdU : d ∈ U := by
        by_contra hndU
        exact hx.2 d (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hdD, hndU⟩)) hdx
      refine ⟨d, hdU, mem_privNbrs.mpr ⟨hdx, fun u hu hud hux => ?_⟩⟩
      by_cases huU : u ∈ U
      · exact no_cycle_4 hg hxw.symm hud.symm
          (Finset.mem_filter.mp hdU).2.symm hdx hux.symm (Finset.mem_filter.mp huU).2
      · exact hx.2 u (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hu, huU⟩)) hux
  rcases classify a haS with ⟨haZ, hwa⟩ | ⟨da, hdaU, ha_priv⟩
  · rcases classify b hbS with ⟨hbZ, _⟩ | ⟨db, hdbU, hb_priv⟩
    · exact absurd hab ((isVeDominating_iff_undom_indep.mp hD.2.1) haZ hbZ hne_ab)
    · exact ⟨db, (Finset.mem_filter.mp hdbU).1, (Finset.mem_filter.mp hdbU).2,
        b, hb_priv, a, haZ, hwa, hab.symm⟩
  · rcases classify b hbS with ⟨hbZ, hwb⟩ | ⟨db, hdbU, hb_priv⟩
    · exact ⟨da, (Finset.mem_filter.mp hdaU).1, (Finset.mem_filter.mp hdaU).2,
        a, ha_priv, b, hbZ, hwb, hab⟩
    · exfalso
      by_cases heq : da = db
      · subst heq
        exact no_cycle_3 hg (mem_privNbrs.mp ha_priv).1 hab (mem_privNbrs.mp hb_priv).1.symm
      · have hdaD : da ∈ D := (Finset.mem_filter.mp hdaU).1
        have hdbD : db ∈ D := (Finset.mem_filter.mp hdbU).1
        have hda_w : G.Adj da w := (Finset.mem_filter.mp hdaU).2
        have hdb_w : G.Adj db w := (Finset.mem_filter.mp hdbU).2
        have ha_notD : a ∉ D := privNbrs_not_mem hD.1 hdaD ha_priv
        have hb_notD : b ∉ D := privNbrs_not_mem hD.1 hdbD hb_priv
        have hwa : w ≠ a := fun h => (mem_undomSet.mp haS).1 (h ▸ Finset.mem_insert_self _ _)
        have hwb : w ≠ b := fun h => (mem_undomSet.mp hbS).1 (h ▸ Finset.mem_insert_self _ _)
        have hnd : [b, db, w, da, a].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨fun h => hb_notD (h ▸ hdbD), hwb.symm, fun h => hb_notD (h ▸ hdaD), hne_ab.symm⟩,
            ⟨fun h => hwD (h ▸ hdbD), Ne.symm heq, fun h => ha_notD (h ▸ hdbD)⟩,
            ⟨fun h => hwD (h ▸ hdaD), hwa⟩,
            fun h => ha_notD (h ▸ hdaD)⟩
        exact no_cycle_5 hg hnd hab (mem_privNbrs.mp hb_priv).1.symm hdb_w hda_w.symm
          (mem_privNbrs.mp ha_priv).1

/-- Core exchange construction used by both Lemma 2.4 (Theorem E-ALL) and Lemma 2.5 (All-k). -/
lemma core_exchange (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v q : V} (hv : v ∈ D) (hq : q ∈ privNbrs G D v)
    {P : Finset V} (hPsub : P ⊆ actNbrs G D v) (hq_notP : q ∉ P)
    (hZ_map : ∀ p ∈ P, ∃ z ∈ undomSet G D, G.Adj p z)
    (hcov : ∀ p ∈ actNbrs G D v, p ≠ q → p ∈ P) :
    ∃ (Zset : Finset V) (B : Finset V),
      Zset ⊆ undomSet G D ∧
      Zset.card = P.card ∧
      (∀ p ∈ P, ∃ z ∈ Zset, G.Adj p z) ∧
      (∀ z ∈ Zset, ∃ p ∈ P, G.Adj p z) ∧
      (∀ z ∈ Zset, ¬ G.Adj q z) ∧
      B = (D.erase v).filter (fun d => ∀ u ∈ privNbrs G D d, u ∈ insert q Zset ∨ ∃ x ∈ insert q Zset, G.Adj x u) ∧
      ((∀ d ∈ B, ∃ s ∈ privNbrs G D d, G.Adj q s) →
        let X := insert q Zset
        let D' := (D \ insert v B) ∪ X
        (∀ d ∈ B, Disjoint (G.neighborFinset v) (G.neighborFinset d)) ∧
        (∀ d₁ ∈ B, ∀ d₂ ∈ B, d₁ ≠ d₂ → Disjoint (G.neighborFinset d₁) (G.neighborFinset d₂)) ∧
        IsMinimalIndepVeDominating G D' ∧
        B.card = P.card ∧
        undomSet G D' = B ∪ ((privNbrs G D v \ P).erase q) ∪ (undomSet G D \ domSet G X)) := by
  choose f hfZ hfp using hZ_map
  let Zset : Finset V := P.attach.image (fun p => f p.1 p.2)
  have hZsub : Zset ⊆ undomSet G D := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨p, hp⟩, _, rfl⟩
    exact hfZ p hp
  have hfinj : ∀ p₁ (hp₁ : p₁ ∈ P) p₂ (hp₂ : p₂ ∈ P), f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hp₁E : p₁ ∈ privNbrs G D v := actNbrs_subset_privNbrs (hPsub hp₁)
    have hp₂E : p₂ ∈ privNbrs G D v := actNbrs_subset_privNbrs (hPsub hp₂)
    have hv_notZ : v ≠ f p₁ hp₁ := fun h => (mem_undomSet.mp (hfZ p₁ hp₁)).1 (h ▸ hv)
    exact no_cycle_4 hg hv_notZ hne (mem_privNbrs.mp hp₁E).1 (hfp p₁ hp₁)
      (heq ▸ (hfp p₂ hp₂).symm) (mem_privNbrs.mp hp₂E).1.symm
  have hZcard : Zset.card = P.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      exact Subtype.ext (hfinj p₁ hp₁ p₂ hp₂ heq)
  have hP_to_Z : ∀ p ∈ P, ∃ z ∈ Zset, G.Adj p z := fun p hp =>
    ⟨f p hp, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, hfp p hp⟩
  have hZ_to_P : ∀ z ∈ Zset, ∃ p ∈ P, G.Adj p z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨p, hp⟩, _, rfl⟩
    exact ⟨p, hp, hfp p hp⟩
  have hq_not_adj_Z : ∀ z ∈ Zset, ¬ G.Adj q z := by
    intro z hz hqz
    rcases Finset.mem_image.mp hz with ⟨⟨p, hp⟩, _, rfl⟩
    have hpE : p ∈ privNbrs G D v := actNbrs_subset_privNbrs (hPsub hp)
    have hv_notZ : v ≠ f p hp := fun h => (mem_undomSet.mp (hfZ p hp)).1 (h ▸ hv)
    have hqp : q ≠ p := fun h => hq_notP (h ▸ hp)
    exact no_cycle_4 hg hv_notZ hqp (mem_privNbrs.mp hq).1 hqz (hfp p hp).symm
      (mem_privNbrs.mp hpE).1.symm
  let X : Finset V := insert q Zset
  let B : Finset V := (D.erase v).filter (fun d => ∀ u ∈ privNbrs G D d, u ∈ X ∨ ∃ x ∈ X, G.Adj x u)
  refine ⟨Zset, B, hZsub, hZcard, hP_to_Z, hZ_to_P, hq_not_adj_Z, rfl, ?_⟩
  intro hBq
  have hq_notZ : q ∉ Zset := fun h => (mem_undomSet.mp (hZsub h)).2 v hv (mem_privNbrs.mp hq).1
  have hXcard : X.card = P.card + 1 := by
    rw [Finset.card_insert_of_notMem hq_notZ, hZcard]
  have hXdisjD : Disjoint D X := by
    rw [Finset.disjoint_left]
    intro d hdD hdX
    rcases Finset.mem_insert.mp hdX with rfl | hdZ
    · exact privNbrs_not_mem hD.1.1 hv hq hdD
    · exact (mem_undomSet.mp (hZsub hdZ)).1 hdD
  have hXind : G.IsIndepSet (X : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haZ
    · rcases hb with rfl | hbZ
      · exact hne rfl
      · exact hq_not_adj_Z b hbZ hab
    · rcases hb with rfl | hbZ
      · exact hq_not_adj_Z a haZ hab.symm
      · exact (isVeDominating_iff_undom_indep.mp hD.1.2.1) (hZsub haZ) (hZsub hbZ) hne hab
  have hX_no_adj_D : ∀ u ∈ D, u ≠ v → ∀ x ∈ X, ¬ G.Adj u x := by
    intro u hu huv x hx hux
    rcases Finset.mem_insert.mp hx with rfl | hxZ
    · exact (mem_privNbrs.mp hq).2 u hu huv hux
    · exact (mem_undomSet.mp (hZsub hxZ)).2 u hu hux
  have hdisj_v : ∀ d ∈ B, Disjoint (G.neighborFinset v) (G.neighborFinset d) := by
    intro d hdB
    rw [Finset.disjoint_left]
    intro w hvw hdw
    rw [SimpleGraph.mem_neighborFinset] at hvw hdw
    obtain ⟨s, hsE, hqs⟩ := hBq d hdB
    have hdD : d ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).2
    have hdv : d ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).1
    have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hq
    have hs_notD : s ∉ D := privNbrs_not_mem hD.1.1 hdD hsE
    have hw_notD : w ∉ D := fun hwD => hD.1.1 hv hwD (G.ne_of_adj hvw) hvw
    have hqs_ne : q ≠ s := G.ne_of_adj hqs
    have hqw : q ≠ w := fun h => (mem_privNbrs.mp hq).2 d hdD hdv (h ▸ hdw)
    have hsw : s ≠ w := fun h => (mem_privNbrs.mp hsE).2 v hv hdv.symm (h ▸ hvw)
    have hnd : [q, s, d, w, v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨hqs_ne, fun h => hq_notD (h ▸ hdD), hqw, fun h => hq_notD (h ▸ hv)⟩,
        ⟨fun h => hs_notD (h ▸ hdD), hsw, fun h => hs_notD (h ▸ hv)⟩,
        ⟨fun h => hw_notD (h ▸ hdD), hdv⟩,
        fun h => hw_notD (h ▸ hv)⟩
    exact no_cycle_5 hg hnd (mem_privNbrs.mp hq).1 hqs (mem_privNbrs.mp hsE).1.symm hdw hvw.symm
  have hdisj_B : ∀ d₁ ∈ B, ∀ d₂ ∈ B, d₁ ≠ d₂ →
      Disjoint (G.neighborFinset d₁) (G.neighborFinset d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne12
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    obtain ⟨s₁, hs₁E, hqs₁⟩ := hBq d₁ hd₁
    obtain ⟨s₂, hs₂E, hqs₂⟩ := hBq d₂ hd₂
    have hd₁D : d₁ ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₁).1).2
    have hd₂D : d₂ ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₂).1).2
    have hd₁v : d₁ ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₁).1).1
    have hd₂v : d₂ ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₂).1).1
    have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hq
    have hs₁_notD : s₁ ∉ D := privNbrs_not_mem hD.1.1 hd₁D hs₁E
    have hs₂_notD : s₂ ∉ D := privNbrs_not_mem hD.1.1 hd₂D hs₂E
    have hw_notD : w ∉ D := fun hwD => hD.1.1 hd₁D hwD (G.ne_of_adj hw1) hw1
    have hs₁s₂ : s₁ ≠ s₂ := fun h => (mem_privNbrs.mp hs₁E).2 d₂ hd₂D hne12.symm (h ▸ (mem_privNbrs.mp hs₂E).1)
    have hs₁w : s₁ ≠ w := fun h => (mem_privNbrs.mp hs₁E).2 d₂ hd₂D hne12.symm (h ▸ hw2)
    have hs₂w : s₂ ≠ w := fun h => (mem_privNbrs.mp hs₂E).2 d₁ hd₁D hne12 (h ▸ hw1)
    have hqw : q ≠ w := fun h => (mem_privNbrs.mp hq).2 d₁ hd₁D hd₁v (h ▸ hw1)
    have hnd : [s₁, q, s₂, d₂, w, d₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨G.ne_of_adj hqs₁.symm, hs₁s₂, fun h => hs₁_notD (h ▸ hd₂D), hs₁w, fun h => hs₁_notD (h ▸ hd₁D)⟩,
        ⟨G.ne_of_adj hqs₂, fun h => hq_notD (h ▸ hd₂D), hqw, fun h => hq_notD (h ▸ hd₁D)⟩,
        ⟨fun h => hs₂_notD (h ▸ hd₂D), hs₂w, fun h => hs₂_notD (h ▸ hd₁D)⟩,
        ⟨fun h => hw_notD (h ▸ hd₂D), Ne.symm hne12⟩,
        fun h => hw_notD (h ▸ hd₁D)⟩
    exact no_cycle_6 hg hnd (mem_privNbrs.mp hs₁E).1 hqs₁.symm hqs₂
      (mem_privNbrs.mp hs₂E).1.symm hw2 hw1.symm
  let D' : Finset V := (D \ insert v B) ∪ X
  have hD'ind : G.IsIndepSet (D' : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_union, Set.mem_union] at ha hb
    rcases ha with haD | haX
    · rcases hb with hbD | hbX
      · exact hD.1.1 (Finset.mem_sdiff.mp haD).1 (Finset.mem_sdiff.mp hbD).1 hne hab
      · rw [Finset.mem_coe, Finset.mem_sdiff] at haD
        exact hX_no_adj_D a haD.1 (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) b hbX hab
    · rcases hb with hbD | hbX
      · rw [Finset.mem_coe, Finset.mem_sdiff] at hbD
        exact hX_no_adj_D b hbD.1 (fun h => hbD.2 (h ▸ Finset.mem_insert_self _ _)) a haX hab.symm
      · exact hXind haX hbX hne hab
  have hBsubD : B ⊆ D := fun d hd => (Finset.mem_erase.mp (Finset.mem_filter.mp hd).1).2
  have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hN_B_in_dom : ∀ d ∈ B, ∀ w, G.Adj d w → w ∈ domSet G D' := by
    intro d hdB w hdw
    have hdD : d ∈ D := hBsubD hdB
    by_cases hwpriv : w ∈ privNbrs G D d
    · have h := (Finset.mem_filter.mp hdB).2 w hwpriv
      rw [mem_domSet]
      rcases h with hwX | ⟨x, hxX, hxw⟩
      · exact Or.inl (Finset.mem_union_right _ hwX)
      · exact Or.inr ⟨x, Finset.mem_union_right _ hxX, hxw⟩
    · rw [mem_privNbrs] at hwpriv
      push Not at hwpriv
      obtain ⟨u, huD, hud, huw⟩ := hwpriv hdw
      have hu_notv : u ≠ v := fun h =>
        Finset.disjoint_left.mp (hdisj_v d hdB)
          ((G.mem_neighborFinset _ _).mpr (h ▸ huw)) ((G.mem_neighborFinset _ _).mpr hdw)
      have hu_notB : u ∉ B := fun huB =>
        Finset.disjoint_left.mp (hdisj_B u huB d hdB hud)
          ((G.mem_neighborFinset _ _).mpr huw) ((G.mem_neighborFinset _ _).mpr hdw)
      exact mem_domSet.mpr (Or.inr ⟨u, Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨huD, by simp [hu_notv, hu_notB]⟩), huw⟩)
  have hundom_eq : undomSet G D' = B ∪ ((privNbrs G D v \ P).erase q) ∪ (undomSet G D \ domSet G X) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · intro hw
      rw [mem_undomSet] at hw
      have hw_not_domX : w ∉ domSet G X := by
        intro h
        rw [mem_domSet] at h
        rcases h with hwX | ⟨x, hxX, hxw⟩
        · exact hw.1 (Finset.mem_union_right _ hwX)
        · exact hw.2 x (Finset.mem_union_right _ hxX) hxw
      by_cases hwZ : w ∈ undomSet G D
      · exact Or.inr ⟨hwZ, hw_not_domX⟩
      · left
        rw [mem_undomSet] at hwZ
        push Not at hwZ
        by_cases hwD : w ∈ D
        · by_cases hwv : w = v
          · exfalso; subst hwv
            exact hw.2 q (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) (mem_privNbrs.mp hq).1.symm
          · by_cases hwB : w ∈ B
            · exact Or.inl hwB
            · exfalso
              exact hw.1 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwD, by simp [hwv, hwB]⟩))
        · obtain ⟨u, huD, huw⟩ := hwZ hwD
          by_cases huB : u ∈ B
          · exfalso
            have := hN_B_in_dom u huB w huw
            rw [mem_domSet] at this
            rcases this with h1 | ⟨x, hx, hxw⟩
            · exact hw.1 h1
            · exact hw.2 x hx hxw
          · by_cases huv : u = v
            · subst huv
              right
              have hwq : w ≠ q := fun h => hw.1 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))
              have hwpriv : w ∈ privNbrs G D u := by
                rw [mem_privNbrs]
                refine ⟨huw, fun u' hu' hu'u hu'w => ?_⟩
                by_cases hu'B : u' ∈ B
                · exact Finset.disjoint_left.mp (hdisj_v u' hu'B)
                    ((G.mem_neighborFinset _ _).mpr huw) ((G.mem_neighborFinset _ _).mpr hu'w)
                · exact hw.2 u' (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu', by simp [hu'u, hu'B]⟩)) hu'w
              have hw_notP : w ∉ P := fun hwP => by
                obtain ⟨z, hzZ, hwz⟩ := hP_to_Z w hwP
                exact hw.2 z (Finset.mem_union_right _ (Finset.mem_insert_of_mem hzZ)) hwz.symm
              exact ⟨hwq, hwpriv, hw_notP⟩
            · exfalso
              exact hw.2 u (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, by simp [huv, huB]⟩)) huw
    · intro hw
      rw [mem_undomSet]
      rcases hw with (hwB | ⟨hwq, hwpriv, _⟩) | ⟨hwZ, hw_notX⟩
      · have hwD : w ∈ D := hBsubD hwB
        have hwv : w ≠ v := fun h => hv_notB (h ▸ hwB)
        refine ⟨fun h => ?_, fun d hd hdw => ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_of_mem hwB)
          · exact Finset.disjoint_left.mp hXdisjD hwD h2
        · rcases Finset.mem_union.mp hd with h1 | h2
          · exact hD.1.1 (Finset.mem_sdiff.mp h1).1 hwD (G.ne_of_adj hdw) hdw
          · exact hX_no_adj_D w hwD hwv d h2 hdw.symm
      · have hw_notD : w ∉ D := privNbrs_not_mem hD.1.1 hv hwpriv
        refine ⟨fun h => ?_, fun d hd hdw => ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact hw_notD (Finset.mem_sdiff.mp h1).1
          · rcases Finset.mem_insert.mp h2 with rfl | hwZ
            · exact hwq rfl
            · exact (mem_undomSet.mp (hZsub hwZ)).2 v hv (mem_privNbrs.mp hwpriv).1
        · rcases Finset.mem_union.mp hd with h1 | h2
          · rw [Finset.mem_sdiff] at h1
            have hdv : d ≠ v := fun h => h1.2 (h ▸ Finset.mem_insert_self _ _)
            exact (mem_privNbrs.mp hwpriv).2 d h1.1 hdv hdw
          · rcases Finset.mem_insert.mp h2 with rfl | hdZ
            · exact no_cycle_3 hg (mem_privNbrs.mp hq).1 hdw (mem_privNbrs.mp hwpriv).1.symm
            · have hw_act : w ∈ actNbrs G D v := mem_actNbrs.mpr ⟨hwpriv, d, hZsub hdZ, hdw.symm⟩
              have hwP : w ∈ P := hcov w hw_act hwq
              -- Wait: hw says w ∉ P!
              exact absurd hwP (by assumption)
      · rw [mem_undomSet] at hwZ
        refine ⟨fun h => ?_, fun d hd hdw => ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact hwZ.1 (Finset.mem_sdiff.mp h1).1
          · exact hw_notX (mem_domSet.mpr (Or.inl h2))
        · rcases Finset.mem_union.mp hd with h1 | h2
          · exact hwZ.2 d (Finset.mem_sdiff.mp h1).1 hdw
          · exact hw_notX (mem_domSet.mpr (Or.inr ⟨d, h2, hdw⟩))
  have hD've : IsVeDominating G D' := by
    rw [isVeDominating_iff_undom_indep, hundom_eq]
    intro a ha b hb hne hab
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at ha hb
    have no_edge_B : ∀ d ∈ B, ∀ y, y ∈ undomSet G D' → ¬ G.Adj d y := fun d hdB y hy hdy => by
      have hy_dom := hN_B_in_dom d hdB y hdy
      exact (Finset.mem_sdiff.mp hy).2 hy_dom
    have ha_undom : a ∈ undomSet G D' := by rw [hundom_eq]; simp only [Finset.mem_union]; exact ha
    have hb_undom : b ∈ undomSet G D' := by rw [hundom_eq]; simp only [Finset.mem_union]; exact hb
    rcases ha with (haB | haE) | haZ
    · exact no_edge_B a haB b hb_undom hab
    · rcases hb with (hbB | hbE) | hbZ
      · exact no_edge_B b hbB a ha_undom hab.symm
      · rw [Finset.mem_erase, Finset.mem_sdiff] at haE hbE
        exact privNbrs_indep hg haE.2.1 hbE.2.1 hne hab
      · rw [Finset.mem_erase, Finset.mem_sdiff] at haE
        rw [Finset.mem_sdiff] at hbZ
        have ha_act : a ∈ actNbrs G D v := mem_actNbrs.mpr ⟨haE.2.1, b, hbZ.1, hab⟩
        exact haE.2.2 (hcov a ha_act haE.1)
    · rcases hb with (hbB | hbE) | hbZ
      · exact no_edge_B b hbB a ha_undom hab.symm
      · rw [Finset.mem_erase, Finset.mem_sdiff] at hbE
        rw [Finset.mem_sdiff] at haZ
        have hb_act : b ∈ actNbrs G D v := mem_actNbrs.mpr ⟨hbE.2.1, a, haZ.1, hab.symm⟩
        exact hbE.2.2 (hcov b hb_act hbE.1)
      · rw [Finset.mem_sdiff] at haZ hbZ
        exact (isVeDominating_iff_undom_indep.mp hD.1.2.1) haZ.1 hbZ.1 hne hab
  have hD'min : IsMinimalIndepVeDominating G D' := by
    rw [isMinimalIndepVeDominating_iff_privNbrs hD'ind hD've]
    intro u huD'
    rcases Finset.mem_union.mp huD' with huD | huX
    · rw [Finset.mem_sdiff] at huD
      have huv : u ≠ v := fun h => huD.2 (h ▸ Finset.mem_insert_self _ _)
      have hu_notB : u ∉ B := fun h => huD.2 (Finset.mem_insert_of_mem h)
      have hnot_all : ¬ ∀ w ∈ privNbrs G D u, w ∈ X ∨ ∃ x ∈ X, G.Adj x w := fun hall =>
        hu_notB (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, huD.1⟩, hall⟩)
      push Not at hnot_all
      obtain ⟨w, hwE, hw_notX, hw_no_adj⟩ := hnot_all
      refine ⟨w, mem_privNbrs.mpr ⟨(mem_privNbrs.mp hwE).1, fun a ha hau haw => ?_⟩⟩
      rcases Finset.mem_union.mp ha with haD | haX
      · exact (mem_privNbrs.mp hwE).2 a (Finset.mem_sdiff.mp haD).1 hau haw
      · exact hw_no_adj a haX haw
    · rcases Finset.mem_insert.mp huX with rfl | huZ
      · refine ⟨v, mem_privNbrs.mpr ⟨(mem_privNbrs.mp hq).1.symm, fun a ha haq hav => ?_⟩⟩
        rcases Finset.mem_union.mp ha with haD | haX
        · rw [Finset.mem_sdiff] at haD
          exact hD.1.1 haD.1 hv (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) hav
        · rcases Finset.mem_insert.mp haX with rfl | haZ
          · exact haq rfl
          · exact (mem_undomSet.mp (hZsub haZ)).2 v hv hav.symm
      · obtain ⟨p, hpP, hpz⟩ := hZ_to_P u huZ
        have hpE : p ∈ privNbrs G D v := actNbrs_subset_privNbrs (hPsub hpP)
        refine ⟨p, mem_privNbrs.mpr ⟨hpz.symm, fun a ha hau hap => ?_⟩⟩
        rcases Finset.mem_union.mp ha with haD | haX
        · rw [Finset.mem_sdiff] at haD
          exact (mem_privNbrs.mp hpE).2 a haD.1 (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) hap
        · rcases Finset.mem_insert.mp haX with rfl | haZ
          · exact no_cycle_3 hg (mem_privNbrs.mp hq).1 hap (mem_privNbrs.mp hpE).1.symm
          · obtain ⟨p', hp'P, hp'a⟩ := hZ_to_P a haZ
            have hp'E : p' ∈ privNbrs G D v := actNbrs_subset_privNbrs (hPsub hp'P)
            have hpp' : p ≠ p' := by
              intro heq; subst heq
              have hv_notZ : v ≠ u := fun h => (mem_undomSet.mp (hZsub huZ)).1 (h ▸ hv)
              -- wait: u and a both adj to p? Look at Zset def: a = f p' hp', u = f p hp
              rcases Finset.mem_image.mp huZ with ⟨⟨p1, hp1⟩, _, rfl⟩
              rcases Finset.mem_image.mp haZ with ⟨⟨p2, hp2⟩, _, rfl⟩
              have heq1 : p1 = p := by
                by_contra hne1
                have hv_ne : v ≠ f p1 hp1 := fun h => (mem_undomSet.mp (hfZ p1 hp1)).1 (h ▸ hv)
                exact no_cycle_4 hg hv_ne hne1 (mem_privNbrs.mp (actNbrs_subset_privNbrs (hPsub hp1))).1
                  (hfp p1 hp1) hpz.symm (mem_privNbrs.mp hpE).1.symm
              have heq2 : p2 = p := by
                by_contra hne2
                have hv_ne : v ≠ f p2 hp2 := fun h => (mem_undomSet.mp (hfZ p2 hp2)).1 (h ▸ hv)
                exact no_cycle_4 hg hv_ne hne2 (mem_privNbrs.mp (actNbrs_subset_privNbrs (hPsub hp2))).1
                  (hfp p2 hp2) hap (mem_privNbrs.mp hpE).1.symm
              subst heq1; subst heq2
              exact hau rfl
            have hv_ne : v ≠ a := fun h => (mem_undomSet.mp (hZsub haZ)).1 (h ▸ hv)
            exact no_cycle_4 hg hv_ne hpp' (mem_privNbrs.mp hpE).1 hap.symm hp'a.symm
              (mem_privNbrs.mp hp'E).1.symm
  have hBcard : B.card = P.card := by
    have hce := hwvc D D' hD.1 hD'min
    have hins_sub : insert v B ⊆ D := Finset.insert_subset_iff.mpr ⟨hv, hBsubD⟩
    have hdisj_sdiff : Disjoint (D \ insert v B) X :=
      Disjoint.mono_left Finset.sdiff_subset hXdisjD
    have hD'card : D'.card = D.card - (B.card + 1) + (P.card + 1) := by
      rw [Finset.card_union_of_disjoint hdisj_sdiff, Finset.card_sdiff_of_subset hins_sub,
        Finset.card_insert_of_notMem hv_notB, hXcard]
    have hle : B.card + 1 ≤ D.card := by
      rw [← Finset.card_insert_of_notMem hv_notB]
      exact Finset.card_le_card hins_sub
    omega
  exact ⟨hdisj_v, hdisj_B, hD'min, hBcard, hundom_eq⟩

/-- Lemma 2.4 (Theorem E-ALL): Every v in D in D_max has a private neighbor outside A(D, v). -/
lemma priv_sdiff_act_nonempty (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v : V} (hv : v ∈ D) :
    (privNbrs G D v \ actNbrs G D v).Nonempty := by
  by_contra hbad
  -- Strong induction on k = (privNbrs G D v).card
  have hex : ∃ k, ∃ D0 : Finset V, ∃ v0 ∈ D0, IsMaxDom G D0 ∧
      privNbrs G D0 v0 = actNbrs G D0 v0 ∧ (privNbrs G D0 v0).card = k := by
    refine ⟨(privNbrs G D v).card, D, v, hv, hD, ?_, rfl⟩
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hbad
    exact Finset.Subset.antisymm hbad actNbrs_subset_privNbrs
  classical
  set k := Nat.find hex
  obtain ⟨D0, v0, hv0, hD0, heq, hk⟩ := Nat.find_spec hex
  have hmin : ∀ k' < k, ¬ ∃ D' : Finset V, ∃ v' ∈ D', IsMaxDom G D' ∧
      privNbrs G D' v' = actNbrs G D' v' ∧ (privNbrs G D' v').card = k' :=
    fun k' hk' => Nat.find_min hex hk'
  have hpos : 0 < k := by
    have hp : 0 < (privNbrs G D0 v0).card :=
      Finset.card_pos.mpr ((isMinimalIndepVeDominating_iff_privNbrs hD0.1.1 hD0.1.2.1).mp hD0.1 v0 hv0)
    omega
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : (privNbrs G D0 v0).card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hk1
    have hact_emp := actNbrs_empty_of_privNbrs_singleton hg hwvc hD0 hv0 hp
    rw [heq, hact_emp] at hp
    exact absurd hp (Finset.singleton_ne_empty p).symm
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (privNbrs G D0 v0).card)
  let P := (privNbrs G D0 v0).erase p₁
  have hPsub : P ⊆ actNbrs G D0 v0 := by rw [← heq]; exact Finset.erase_subset _ _
  have hp₁_notP : p₁ ∉ P := Finset.notMem_erase _ _
  have hZ_map : ∀ p ∈ P, ∃ z ∈ undomSet G D0, G.Adj p z := fun p hp =>
    (mem_actNbrs.mp (hPsub hp)).2
  have hcov : ∀ p ∈ actNbrs G D0 v0, p ≠ p₁ → p ∈ P := fun p hp hne =>
    Finset.mem_erase.mpr ⟨hne, heq ▸ hp⟩
  obtain ⟨Zset, B, hZsub, hZcard, hP_to_Z, hZ_to_P, hp₁_not_adj_Z, hBdef, hcore⟩ :=
    core_exchange hg hwvc hD0 hv0 hp₁ hPsub hp₁_notP hZ_map hcov
  have hBq : ∀ d ∈ B, ∃ s ∈ privNbrs G D0 d, G.Adj p₁ s := by
    intro d hdB
    rw [hBdef, Finset.mem_filter, Finset.mem_erase] at hdB
    obtain ⟨⟨hdv0, hdD0⟩, hall⟩ := hdB
    by_contra hno
    push Not at hno
    -- Every u in privNbrs G D0 d must be adj to some z in Zset (since u not in X and not adj to p1)
    have hpriv_eq_act : privNbrs G D0 d = actNbrs G D0 d := by
      apply Finset.Subset.antisymm _ actNbrs_subset_privNbrs
      intro u hu
      have hu_notX : u ∉ insert p₁ Zset := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | huZ
        · exact absurd (mem_privNbrs.mp hu).1 ((mem_privNbrs.mp hp₁).2 d hdD0 hdv0)
        · exact (mem_undomSet.mp (hZsub huZ)).2 d hdD0 (mem_privNbrs.mp hu).1
      rcases hall u hu with h1 | ⟨x, hxX, hxu⟩
      · exact absurd h1 hu_notX
      · rcases Finset.mem_insert.mp hxX with rfl | hxZ
        · exact absurd hxu (hno u hu)
        · exact mem_actNbrs.mpr ⟨hu, x, hZsub hxZ, hxu.symm⟩
    -- And |privNbrs G D0 d| <= Zset.card = k - 1 < k!
    have hinj : ∀ u₁ ∈ privNbrs G D0 d, ∀ u₂ ∈ privNbrs G D0 d, ∀ z ∈ Zset,
        G.Adj z u₁ → G.Adj z u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ z hz h1 h2
      by_contra hne
      have hd_notZ : d ≠ z := fun h => (mem_undomSet.mp (hZsub hz)).1 (h ▸ hdD0)
      exact no_cycle_4 hg hd_notZ hne (mem_privNbrs.mp hu₁).1 h1.symm h2 (mem_privNbrs.mp hu₂).1.symm
    have hex_z : ∀ u ∈ privNbrs G D0 d, ∃ z ∈ Zset, G.Adj z u := by
      intro u hu
      have hu_notX : u ∉ insert p₁ Zset := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | huZ
        · exact absurd (mem_privNbrs.mp hu).1 ((mem_privNbrs.mp hp₁).2 d hdD0 hdv0)
        · exact (mem_undomSet.mp (hZsub huZ)).2 d hdD0 (mem_privNbrs.mp hu).1
      rcases hall u hu with h1 | ⟨x, hxX, hxu⟩
      · exact absurd h1 hu_notX
      · rcases Finset.mem_insert.mp hxX with rfl | hxZ
        · exact absurd hxu (hno u hu)
        · exact ⟨x, hxZ, hxu⟩
    choose g hgZ hgu using hex_z
    have hcard_le : (privNbrs G D0 d).card ≤ Zset.card := by
      have hsub : (privNbrs G D0 d).attach.image (fun u => g u.1 u.2) ⊆ Zset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨⟨u, hu⟩, _, rfl⟩
        exact hgZ u hu
      have hci : ((privNbrs G D0 d).attach.image (fun u => g u.1 u.2)).card = (privNbrs G D0 d).card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hgg
          dsimp only at hgg
          exact Subtype.ext (hinj u₁ hu₁ u₂ hu₂ (g u₁ hu₁) (hgZ u₁ hu₁) (hgu u₁ hu₁)
            (by rw [hgg]; exact hgu u₂ hu₂))
      rw [← hci]
      exact Finset.card_le_card hsub
    have hlt : (privNbrs G D0 d).card < k := by
      have hPcard : P.card = k - 1 := by rw [Finset.card_erase_of_mem hp₁, hk]
      omega
    exact hmin (privNbrs G D0 d).card hlt ⟨D0, d, hdD0, hD0, hpriv_eq_act, rfl⟩
  -- Wait: also check no d in B has |privNbrs G D0 d| = 1? Wait: if |priv| = 1, hBq still gives p1 ~ s,
  -- Wait: hBq ACTUALLY ALREADY SUCCEEDED EVEN IF |priv| = 1 (because if |priv| = 1, s ∉ Zset so s ~ p1)!
  -- Wait: we didn't even need to rule out |priv| = 1 separately! Let's check!
  -- If |priv| = 1, say {t}, then t ~ p1, so hBq ALREADY holds for d without contradicting hmin!
  -- AND hcore works for EVERY d in B as long as hBq holds!
  obtain ⟨_, _, hD'min, hBcard, hundom_eq⟩ := hcore hBq
  -- Compute card of undomSet G D' < card of undomSet G D0!
  have hmid_emp : (privNbrs G D0 v0 \ P).erase p₁ = ∅ := by
    ext x
    simp only [P, Finset.mem_erase, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2, h3⟩
    exact h3 ⟨h1, h2⟩
  rw [hmid_emp, Finset.union_empty] at hundom_eq
  obtain ⟨z₁, hz₁Z, hp₁z₁⟩ := (mem_actNbrs.mp (heq ▸ hp₁)).2
  have hz₁_notZset : z₁ ∉ Zset := fun h => hp₁_not_adj_Z z₁ h hp₁z₁
  have hdomX_sub : insert z₁ Zset ⊆ undomSet G D0 ∩ domSet G (insert p₁ Zset) := by
    intro z hz
    rw [Finset.mem_inter]
    rcases Finset.mem_insert.mp hz with rfl | hzZ
    · exact ⟨hz₁Z, mem_domSet.mpr (Or.inr ⟨p₁, Finset.mem_insert_self _ _, hp₁z₁⟩)⟩
    · exact ⟨hZsub hzZ, mem_domSet.mpr (Or.inl (Finset.mem_insert_of_mem hzZ))⟩
  have hZcard_ge : P.card + 1 ≤ (undomSet G D0 ∩ domSet G (insert p₁ Zset)).card := by
    calc P.card + 1 = Zset.card + 1 := by rw [hZcard]
      _ = (insert z₁ Zset).card := (Finset.card_insert_of_notMem hz₁_notZset).symm
      _ ≤ (undomSet G D0 ∩ domSet G (insert p₁ Zset)).card := Finset.card_le_card hdomX_sub
  have hsdiff_card : (undomSet G D0 \ domSet G (insert p₁ Zset)).card +
      (undomSet G D0 ∩ domSet G (insert p₁ Zset)).card = (undomSet G D0).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hD'card_le : (undomSet G ((D0 \ insert v0 B) ∪ insert p₁ Zset)).card ≤
      B.card + (undomSet G D0 \ domSet G (insert p₁ Zset)).card := by
    rw [hundom_eq]
    exact Finset.card_union_le _ _
  have hmax_le := card_undomSet_le_of_isMaxDom hD0 hD'min
  omega

/-- Lemma 2.5 (All-k Exchange): For any D in D_max, v in D, q in priv \ act, and witnesses Z for act. -/
lemma all_k_exchange (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v q : V} (hv : v ∈ D)
    (hq_priv : q ∈ privNbrs G D v) (hq_notAct : q ∉ actNbrs G D v)
    (z_wit : V → V) (hzZ : ∀ p ∈ actNbrs G D v, z_wit p ∈ undomSet G D)
    (hzA : ∀ p ∈ actNbrs G D v, G.Adj p (z_wit p)) :
    let Zset := (actNbrs G D v).image z_wit
    let X := insert q Zset
    let B := (D.erase v).filter (fun d => ∀ u ∈ privNbrs G D d, u ∈ X ∨ ∃ x ∈ X, G.Adj x u)
    let D' := (D \ insert v B) ∪ X
    Zset ⊆ undomSet G D ∧
    Zset.card = (actNbrs G D v).card ∧
    (∀ d ∈ B, ∃ s ∈ privNbrs G D d, G.Adj q s ∧
      privNbrs G D d \ actNbrs G D d = {s} ∧
      ∀ t ∈ actNbrs G D d, ∃ z ∈ Zset, G.Adj z t) ∧
    (∀ d ∈ B, Disjoint (G.neighborFinset v) (G.neighborFinset d)) ∧
    (∀ d₁ ∈ B, ∀ d₂ ∈ B, d₁ ≠ d₂ → Disjoint (G.neighborFinset d₁) (G.neighborFinset d₂)) ∧
    IsMinimalIndepVeDominating G D' ∧
    B.card = (actNbrs G D v).card ∧
    undomSet G D' = B ∪ ((privNbrs G D v \ actNbrs G D v).erase q) ∪ (undomSet G D \ Zset) ∧
    (privNbrs G D v \ actNbrs G D v = {q} → IsMaxDom G D' ∧ undomSet G D' = B ∪ (undomSet G D \ Zset)) := by
  intro Zset X B D'
  have hZsub : Zset ⊆ undomSet G D := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact hzZ p hp
  have hzinj : Set.InjOn z_wit (actNbrs G D v : Set V) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hp₁E : p₁ ∈ privNbrs G D v := actNbrs_subset_privNbrs hp₁
    have hp₂E : p₂ ∈ privNbrs G D v := actNbrs_subset_privNbrs hp₂
    have hv_notZ : v ≠ z_wit p₁ := fun h => (mem_undomSet.mp (hzZ p₁ hp₁)).1 (h ▸ hv)
    exact no_cycle_4 hg hv_notZ hne (mem_privNbrs.mp hp₁E).1 (hzA p₁ hp₁)
      (heq ▸ (hzA p₂ hp₂).symm) (mem_privNbrs.mp hp₂E).1.symm
  have hZcard : Zset.card = (actNbrs G D v).card := Finset.card_image_of_injOn hzinj
  have hq_notZ_all : ∀ z ∈ undomSet G D, ¬ G.Adj q z := fun z hz hqz =>
    hq_notAct (mem_actNbrs.mpr ⟨hq_priv, z, hz, hqz⟩)
  have hq_not_Zset : q ∉ Zset := fun h =>
    (mem_undomSet.mp (hZsub h)).2 v hv (mem_privNbrs.mp hq_priv).1
  have hXcard : X.card = (actNbrs G D v).card + 1 := by
    rw [Finset.card_insert_of_notMem hq_not_Zset, hZcard]
  have hBq_full : ∀ d ∈ B, ∃ s ∈ privNbrs G D d, G.Adj q s ∧
      privNbrs G D d \ actNbrs G D d = {s} ∧
      ∀ t ∈ actNbrs G D d, ∃ z ∈ Zset, G.Adj z t := by
    intro d hdB
    have hdm := Finset.mem_filter.mp hdB
    have hde := Finset.mem_erase.mp hdm.1
    obtain ⟨s, hs⟩ := priv_sdiff_act_nonempty hg hwvc hD hde.2
    rw [Finset.mem_sdiff] at hs
    have hs_notX : s ∉ X := by
      intro h
      rcases Finset.mem_insert.mp h with rfl | hsZ
      · exact (mem_privNbrs.mp hq_priv).2 d hde.2 hde.1 (mem_privNbrs.mp hs.1).1
      · exact (mem_undomSet.mp (hZsub hsZ)).2 d hde.2 (mem_privNbrs.mp hs.1).1
    have hqs : G.Adj q s := by
      rcases hdm.2 s hs.1 with h1 | ⟨x, hxX, hxs⟩
      · exact absurd h1 hs_notX
      · rcases Finset.mem_insert.mp hxX with rfl | hxZ
        · exact hxs
        · exact absurd (mem_actNbrs.mpr ⟨hs.1, x, hZsub hxZ, hxs.symm⟩) hs.2
    refine ⟨s, hs.1, hqs, ?_, ?_⟩
    · ext u
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨huE, hu_notA⟩
        by_contra hus
        have hu_notX : u ∉ X := by
          intro h
          rcases Finset.mem_insert.mp h with rfl | huZ
          · exact (mem_privNbrs.mp hq_priv).2 d hde.2 hde.1 (mem_privNbrs.mp huE).1
          · exact (mem_undomSet.mp (hZsub huZ)).2 d hde.2 (mem_privNbrs.mp huE).1
        rcases hdm.2 u huE with h1 | ⟨x, hxX, hxu⟩
        · exact hu_notX h1
        · rcases Finset.mem_insert.mp hxX with rfl | hxZ
          · exact no_cycle_4 hg (by intro h; subst h; exact privNbrs_not_mem hD.1.1 hv hq_priv hde.2)
              hus (mem_privNbrs.mp huE).1 hxu.symm hqs (mem_privNbrs.mp hs.1).1.symm
          · exact hu_notA (mem_actNbrs.mpr ⟨huE, x, hZsub hxZ, hxu.symm⟩)
      · rintro rfl; exact hs
    · intro t htA
      have htE : t ∈ privNbrs G D d := actNbrs_subset_privNbrs htA
      have hts : t ≠ s := fun h => hs.2 (h ▸ htA)
      have ht_notX : t ∉ X := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | htZ
        · exact (mem_privNbrs.mp hq_priv).2 d hde.2 hde.1 (mem_privNbrs.mp htE).1
        · exact (mem_undomSet.mp (hZsub htZ)).2 d hde.2 (mem_privNbrs.mp htE).1
      rcases hdm.2 t htE with h1 | ⟨x, hxX, hxt⟩
      · exact absurd h1 ht_notX
      · rcases Finset.mem_insert.mp hxX with rfl | hxZ
        · exact absurd (no_cycle_4 hg (by intro h; subst h; exact privNbrs_not_mem hD.1.1 hv hq_priv hde.2)
            hts (mem_privNbrs.mp htE).1 hxt.symm hqs (mem_privNbrs.mp hs.1).1.symm) id
        · exact ⟨x, hxZ, hxt⟩
  -- Use core_exchange with the exact same Zset!
  -- Wait: core_exchange chooses its own f; let's verify our Zset equals that or prove directly cleanly!
  -- Even simpler: Zset = P.image z_wit is ALREADY constructed, let's check undomSet G D \ domSet G X = undomSet G D \ Zset!
  have hdomX_inter : undomSet G D \ domSet G X = undomSet G D \ Zset := by
    ext w
    simp only [Finset.mem_sdiff, mem_domSet]
    constructor
    · rintro ⟨hwZ, hno⟩
      exact ⟨hwZ, fun hwZset => hno (Or.inl (Finset.mem_insert_of_mem hwZset))⟩
    · rintro ⟨hwZ, hw_notZset⟩
      refine ⟨hwZ, fun h => ?_⟩
      rcases h with hwX | ⟨x, hxX, hxw⟩
      · rcases Finset.mem_insert.mp hwX with rfl | hwZset
        · exact (mem_undomSet.mp hwZ).2 v hv (mem_privNbrs.mp hq_priv).1
        · exact hw_notZset hwZset
      · rcases Finset.mem_insert.mp hxX with rfl | hxZset
        · exact hq_notZ_all w hwZ hxw
        · exact (isVeDominating_iff_undom_indep.mp hD.1.2.1) (hZsub hxZset) hwZ (G.ne_of_adj hxw) hxw
  -- Now replicate the 4 short checks directly with Zset (reusing the exact same logic as core_exchange):
  have hXdisjD : Disjoint D X := by
    rw [Finset.disjoint_left]
    intro d hdD hdX
    rcases Finset.mem_insert.mp hdX with rfl | hdZ
    · exact privNbrs_not_mem hD.1.1 hv hq_priv hdD
    · exact (mem_undomSet.mp (hZsub hdZ)).1 hdD
  have hXind : G.IsIndepSet (X : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haZ
    · rcases hb with rfl | hbZ
      · exact hne rfl
      · exact hq_notZ_all b (hZsub hbZ) hab
    · rcases hb with rfl | hbZ
      · exact hq_notZ_all a (hZsub haZ) hab.symm
      · exact (isVeDominating_iff_undom_indep.mp hD.1.2.1) (hZsub haZ) (hZsub hbZ) hne hab
  have hX_no_adj_D : ∀ u ∈ D, u ≠ v → ∀ x ∈ X, ¬ G.Adj u x := by
    intro u hu huv x hx hux
    rcases Finset.mem_insert.mp hx with rfl | hxZ
    · exact (mem_privNbrs.mp hq_priv).2 u hu huv hux
    · exact (mem_undomSet.mp (hZsub hxZ)).2 u hu hux
  have hdisj_v : ∀ d ∈ B, Disjoint (G.neighborFinset v) (G.neighborFinset d) := by
    intro d hdB
    rw [Finset.disjoint_left]
    intro w hvw hdw
    rw [SimpleGraph.mem_neighborFinset] at hvw hdw
    obtain ⟨s, hsE, hqs, _, _⟩ := hBq_full d hdB
    have hdD : d ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).2
    have hdv : d ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).1
    have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hq_priv
    have hs_notD : s ∉ D := privNbrs_not_mem hD.1.1 hdD hsE
    have hw_notD : w ∉ D := fun hwD => hD.1.1 hv hwD (G.ne_of_adj hvw) hvw
    have hnd : [q, s, d, w, v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨G.ne_of_adj hqs, fun h => hq_notD (h ▸ hdD),
        fun h => (mem_privNbrs.mp hq_priv).2 d hdD hdv (h ▸ hdw), fun h => hq_notD (h ▸ hv)⟩,
        ⟨fun h => hs_notD (h ▸ hdD),
          fun h => (mem_privNbrs.mp hsE).2 v hv hdv.symm (h ▸ hvw), fun h => hs_notD (h ▸ hv)⟩,
        ⟨fun h => hw_notD (h ▸ hdD), hdv⟩,
        fun h => hw_notD (h ▸ hv)⟩
    exact no_cycle_5 hg hnd (mem_privNbrs.mp hq_priv).1 hqs (mem_privNbrs.mp hsE).1.symm hdw hvw.symm
  have hdisj_B : ∀ d₁ ∈ B, ∀ d₂ ∈ B, d₁ ≠ d₂ →
      Disjoint (G.neighborFinset d₁) (G.neighborFinset d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne12
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    obtain ⟨s₁, hs₁E, hqs₁, _, _⟩ := hBq_full d₁ hd₁
    obtain ⟨s₂, hs₂E, hqs₂, _, _⟩ := hBq_full d₂ hd₂
    have hd₁D : d₁ ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₁).1).2
    have hd₂D : d₂ ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₂).1).2
    have hd₁v : d₁ ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hd₁).1).1
    have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hq_priv
    have hs₁_notD : s₁ ∉ D := privNbrs_not_mem hD.1.1 hd₁D hs₁E
    have hs₂_notD : s₂ ∉ D := privNbrs_not_mem hD.1.1 hd₂D hs₂E
    have hw_notD : w ∉ D := fun hwD => hD.1.1 hd₁D hwD (G.ne_of_adj hw1) hw1
    have hs₁s₂ : s₁ ≠ s₂ := fun h => (mem_privNbrs.mp hs₁E).2 d₂ hd₂D hne12.symm (h ▸ (mem_privNbrs.mp hs₂E).1)
    have hnd : [s₁, q, s₂, d₂, w, d₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨G.ne_of_adj hqs₁.symm, hs₁s₂, fun h => hs₁_notD (h ▸ hd₂D),
          fun h => (mem_privNbrs.mp hs₁E).2 d₂ hd₂D hne12.symm (h ▸ hw2), fun h => hs₁_notD (h ▸ hd₁D)⟩,
        ⟨G.ne_of_adj hqs₂, fun h => hq_notD (h ▸ hd₂D),
          fun h => (mem_privNbrs.mp hq_priv).2 d₁ hd₁D hd₁v (h ▸ hw1), fun h => hq_notD (h ▸ hd₁D)⟩,
        ⟨fun h => hs₂_notD (h ▸ hd₂D),
          fun h => (mem_privNbrs.mp hs₂E).2 d₁ hd₁D hne12 (h ▸ hw1), fun h => hs₂_notD (h ▸ hd₁D)⟩,
        ⟨fun h => hw_notD (h ▸ hd₂D), Ne.symm hne12⟩,
        fun h => hw_notD (h ▸ hd₁D)⟩
    exact no_cycle_6 hg hnd (mem_privNbrs.mp hs₁E).1 hqs₁.symm hqs₂
      (mem_privNbrs.mp hs₂E).1.symm hw2 hw1.symm
  have hD'ind : G.IsIndepSet (D' : Set V) := by
    intro a ha b hb hne hab
    rw [Finset.coe_union, Set.mem_union] at ha hb
    rcases ha with haD | haX
    · rcases hb with hbD | hbX
      · exact hD.1.1 (Finset.mem_sdiff.mp haD).1 (Finset.mem_sdiff.mp hbD).1 hne hab
      · rw [Finset.mem_coe, Finset.mem_sdiff] at haD
        exact hX_no_adj_D a haD.1 (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) b hbX hab
    · rcases hb with hbD | hbX
      · rw [Finset.mem_coe, Finset.mem_sdiff] at hbD
        exact hX_no_adj_D b hbD.1 (fun h => hbD.2 (h ▸ Finset.mem_insert_self _ _)) a haX hab.symm
      · exact hXind haX hbX hne hab
  have hBsubD : B ⊆ D := fun d hd => (Finset.mem_erase.mp (Finset.mem_filter.mp hd).1).2
  have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hN_B_in_dom : ∀ d ∈ B, ∀ w, G.Adj d w → w ∈ domSet G D' := by
    intro d hdB w hdw
    have hdD : d ∈ D := hBsubD hdB
    by_cases hwpriv : w ∈ privNbrs G D d
    · rcases (Finset.mem_filter.mp hdB).2 w hwpriv with hwX | ⟨x, hxX, hxw⟩
      · exact mem_domSet.mpr (Or.inl (Finset.mem_union_right _ hwX))
      · exact mem_domSet.mpr (Or.inr ⟨x, Finset.mem_union_right _ hxX, hxw⟩)
    · rw [mem_privNbrs] at hwpriv
      push Not at hwpriv
      obtain ⟨u, huD, hud, huw⟩ := hwpriv hdw
      have hu_notv : u ≠ v := fun h =>
        Finset.disjoint_left.mp (hdisj_v d hdB)
          ((G.mem_neighborFinset _ _).mpr (h ▸ huw)) ((G.mem_neighborFinset _ _).mpr hdw)
      have hu_notB : u ∉ B := fun huB =>
        Finset.disjoint_left.mp (hdisj_B u huB d hdB hud)
          ((G.mem_neighborFinset _ _).mpr huw) ((G.mem_neighborFinset _ _).mpr hdw)
      exact mem_domSet.mpr (Or.inr ⟨u, Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨huD, by simp [hu_notv, hu_notB]⟩), huw⟩)
  have hundom_eq : undomSet G D' = B ∪ ((privNbrs G D v \ actNbrs G D v).erase q) ∪ (undomSet G D \ Zset) := by
    rw [← hdomX_inter]
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · intro hw
      rw [mem_undomSet] at hw
      have hw_not_domX : w ∉ domSet G X := by
        intro h
        rw [mem_domSet] at h
        rcases h with hwX | ⟨x, hxX, hxw⟩
        · exact hw.1 (Finset.mem_union_right _ hwX)
        · exact hw.2 x (Finset.mem_union_right _ hxX) hxw
      by_cases hwZ : w ∈ undomSet G D
      · exact Or.inr ⟨hwZ, hw_not_domX⟩
      · left
        rw [mem_undomSet] at hwZ
        push Not at hwZ
        by_cases hwD : w ∈ D
        · by_cases hwv : w = v
          · exfalso; subst hwv
            exact hw.2 q (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) (mem_privNbrs.mp hq_priv).1.symm
          · by_cases hwB : w ∈ B
            · exact Or.inl hwB
            · exfalso
              exact hw.1 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwD, by simp [hwv, hwB]⟩))
        · obtain ⟨u, huD, huw⟩ := hwZ hwD
          by_cases huB : u ∈ B
          · exfalso
            have := hN_B_in_dom u huB w huw
            rw [mem_domSet] at this
            rcases this with h1 | ⟨x, hx, hxw⟩
            · exact hw.1 h1
            · exact hw.2 x hx hxw
          · by_cases huv : u = v
            · subst huv
              right
              have hwq : w ≠ q := fun h => hw.1 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))
              have hwpriv : w ∈ privNbrs G D u := by
                rw [mem_privNbrs]
                refine ⟨huw, fun u' hu' hu'u hu'w => ?_⟩
                by_cases hu'B : u' ∈ B
                · exact Finset.disjoint_left.mp (hdisj_v u' hu'B)
                    ((G.mem_neighborFinset _ _).mpr huw) ((G.mem_neighborFinset _ _).mpr hu'w)
                · exact hw.2 u' (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu', by simp [hu'u, hu'B]⟩)) hu'w
              have hw_notA : w ∉ actNbrs G D u := fun hwA =>
                hw.2 (z_wit w) (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwA)))
                  (hzA w hwA).symm
              exact ⟨hwq, hwpriv, hw_notA⟩
            · exfalso
              exact hw.2 u (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, by simp [huv, huB]⟩)) huw
    · intro hw
      rw [mem_undomSet]
      rcases hw with (hwB | ⟨hwq, hwpriv, hw_notA⟩) | ⟨hwZ, hw_notX⟩
      · have hwD : w ∈ D := hBsubD hwB
        have hwv : w ≠ v := fun h => hv_notB (h ▸ hwB)
        refine ⟨fun h => ?_, fun d hd hdw => ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_of_mem hwB)
          · exact Finset.disjoint_left.mp hXdisjD hwD h2
        · rcases Finset.mem_union.mp hd with h1 | h2
          · exact hD.1.1 (Finset.mem_sdiff.mp h1).1 hwD (G.ne_of_adj hdw) hdw
          · exact hX_no_adj_D w hwD hwv d h2 hdw.symm
      · have hw_notD : w ∉ D := privNbrs_not_mem hD.1.1 hv hwpriv
        refine ⟨fun h => ?_, fun d hd hdw => ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact hw_notD (Finset.mem_sdiff.mp h1).1
          · rcases Finset.mem_insert.mp h2 with rfl | hwZ
            · exact hwq rfl
            · exact (mem_undomSet.mp (hZsub hwZ)).2 v hv (mem_privNbrs.mp hwpriv).1
        · rcases Finset.mem_union.mp hd with h1 | h2
          · rw [Finset.mem_sdiff] at h1
            exact (mem_privNbrs.mp hwpriv).2 d h1.1 (fun h => h1.2 (h ▸ Finset.mem_insert_self _ _)) hdw
          · rcases Finset.mem_insert.mp h2 with rfl | hdZ
            · exact no_cycle_3 hg (mem_privNbrs.mp hq_priv).1 hdw (mem_privNbrs.mp hwpriv).1.symm
            · exact hw_notA (mem_actNbrs.mpr ⟨hwpriv, d, hZsub hdZ, hdw.symm⟩)
      · rw [mem_undomSet] at hwZ
        refine ⟨fun h => ?_, fun d hd hdw => ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact hwZ.1 (Finset.mem_sdiff.mp h1).1
          · exact hw_notX (mem_domSet.mpr (Or.inl h2))
        · rcases Finset.mem_union.mp hd with h1 | h2
          · exact hwZ.2 d (Finset.mem_sdiff.mp h1).1 hdw
          · exact hw_notX (mem_domSet.mpr (Or.inr ⟨d, h2, hdw⟩))
  have hD've : IsVeDominating G D' := by
    rw [isVeDominating_iff_undom_indep, hundom_eq]
    intro a ha b hb hne hab
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at ha hb
    have no_edge_B : ∀ d ∈ B, ∀ y, y ∈ undomSet G D' → ¬ G.Adj d y := fun d hdB y hy hdy =>
      (Finset.mem_sdiff.mp hy).2 (hN_B_in_dom d hdB y hdy)
    have ha_undom : a ∈ undomSet G D' := by rw [hundom_eq]; simp only [Finset.mem_union]; exact ha
    have hb_undom : b ∈ undomSet G D' := by rw [hundom_eq]; simp only [Finset.mem_union]; exact hb
    rcases ha with (haB | haE) | haZ
    · exact no_edge_B a haB b hb_undom hab
    · rcases hb with (hbB | hbE) | hbZ
      · exact no_edge_B b hbB a ha_undom hab.symm
      · rw [Finset.mem_erase, Finset.mem_sdiff] at haE hbE
        exact privNbrs_indep hg haE.2.1 hbE.2.1 hne hab
      · rw [Finset.mem_erase, Finset.mem_sdiff] at haE
        rw [Finset.mem_sdiff] at hbZ
        exact haE.2.2 (mem_actNbrs.mpr ⟨haE.2.1, b, hbZ.1, hab⟩)
    · rcases hb with (hbB | hbE) | hbZ
      · exact no_edge_B b hbB a ha_undom hab.symm
      · rw [Finset.mem_erase, Finset.mem_sdiff] at hbE
        rw [Finset.mem_sdiff] at haZ
        exact hbE.2.2 (mem_actNbrs.mpr ⟨hbE.2.1, a, haZ.1, hab.symm⟩)
      · rw [Finset.mem_sdiff] at haZ hbZ
        exact (isVeDominating_iff_undom_indep.mp hD.1.2.1) haZ.1 hbZ.1 hne hab
  have hD'min : IsMinimalIndepVeDominating G D' := by
    rw [isMinimalIndepVeDominating_iff_privNbrs hD'ind hD've]
    intro u huD'
    rcases Finset.mem_union.mp huD' with huD | huX
    · rw [Finset.mem_sdiff] at huD
      have huv : u ≠ v := fun h => huD.2 (h ▸ Finset.mem_insert_self _ _)
      have hu_notB : u ∉ B := fun h => huD.2 (Finset.mem_insert_of_mem h)
      have hnot_all : ¬ ∀ w ∈ privNbrs G D u, w ∈ X ∨ ∃ x ∈ X, G.Adj x w := fun hall =>
        hu_notB (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, huD.1⟩, hall⟩)
      push Not at hnot_all
      obtain ⟨w, hwE, _, hw_no_adj⟩ := hnot_all
      refine ⟨w, mem_privNbrs.mpr ⟨(mem_privNbrs.mp hwE).1, fun a ha hau haw => ?_⟩⟩
      rcases Finset.mem_union.mp ha with haD | haX
      · exact (mem_privNbrs.mp hwE).2 a (Finset.mem_sdiff.mp haD).1 hau haw
      · exact hw_no_adj a haX haw
    · rcases Finset.mem_insert.mp huX with rfl | huZ
      · refine ⟨v, mem_privNbrs.mpr ⟨(mem_privNbrs.mp hq_priv).1.symm, fun a ha haq hav => ?_⟩⟩
        rcases Finset.mem_union.mp ha with haD | haX
        · rw [Finset.mem_sdiff] at haD
          exact hD.1.1 haD.1 hv (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) hav
        · rcases Finset.mem_insert.mp haX with rfl | haZ
          · exact haq rfl
          · exact (mem_undomSet.mp (hZsub haZ)).2 v hv hav.symm
      · rcases Finset.mem_image.mp huZ with ⟨p, hpA, rfl⟩
        have hpE : p ∈ privNbrs G D v := actNbrs_subset_privNbrs hpA
        refine ⟨p, mem_privNbrs.mpr ⟨(hzA p hpA).symm, fun a ha hau hap => ?_⟩⟩
        rcases Finset.mem_union.mp ha with haD | haX
        · rw [Finset.mem_sdiff] at haD
          exact (mem_privNbrs.mp hpE).2 a haD.1 (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) hap
        · rcases Finset.mem_insert.mp haX with rfl | haZ
          · exact no_cycle_3 hg (mem_privNbrs.mp hq_priv).1 hap (mem_privNbrs.mp hpE).1.symm
          · rcases Finset.mem_image.mp haZ with ⟨p', hp'A, rfl⟩
            have hp'E : p' ∈ privNbrs G D v := actNbrs_subset_privNbrs hp'A
            have hpp' : p ≠ p' := fun h => hau (h ▸ rfl)
            have hv_ne : v ≠ z_wit p' := fun h => (mem_undomSet.mp (hzZ p' hp'A)).1 (h ▸ hv)
            exact no_cycle_4 hg hv_ne hpp' (mem_privNbrs.mp hpE).1 hap.symm (hzA p' hp'A).symm
              (mem_privNbrs.mp hp'E).1.symm
  have hBcard : B.card = (actNbrs G D v).card := by
    have hce := hwvc D D' hD.1 hD'min
    have hins_sub : insert v B ⊆ D := Finset.insert_subset_iff.mpr ⟨hv, hBsubD⟩
    have hdisj_sdiff : Disjoint (D \ insert v B) X :=
      Disjoint.mono_left Finset.sdiff_subset hXdisjD
    have hD'card : D'.card = D.card - (B.card + 1) + ((actNbrs G D v).card + 1) := by
      rw [Finset.card_union_of_disjoint hdisj_sdiff, Finset.card_sdiff_of_subset hins_sub,
        Finset.card_insert_of_notMem hv_notB, hXcard]
    have hle : B.card + 1 ≤ D.card := by
      rw [← Finset.card_insert_of_notMem hv_notB]
      exact Finset.card_le_card hins_sub
    omega
  refine ⟨hZsub, hZcard, hBq_full, hdisj_v, hdisj_B, hD'min, hBcard, hundom_eq, ?_⟩
  intro hsing
  have heq_u : undomSet G D' = B ∪ (undomSet G D \ Zset) := by
    rw [hundom_eq, hsing]
    simp
  have hcard_le : (undomSet G D').card ≤ (undomSet G D).card := by
    rw [heq_u]
    calc (B ∪ (undomSet G D \ Zset)).card
        ≤ B.card + (undomSet G D \ Zset).card := Finset.card_union_le _ _
      _ = Zset.card + (undomSet G D \ Zset).card := by rw [hBcard, hZcard]
      _ = (undomSet G D).card := by rw [add_comm, Finset.card_sdiff_add_card_eq_card hZsub]
  exact ⟨isMaxDom_of_card_undomSet_le hD hD'min hcard_le, heq_u⟩

/-- Lemma 2.6 (Theorem E-EQUAL + Generalized Lemma Z1). -/
lemma all_k_equal_and_unique_z (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v q : V} (hv : v ∈ D)
    (hActNe : (actNbrs G D v).Nonempty)
    (hDiffSing : privNbrs G D v \ actNbrs G D v = {q})
    (z_wit : V → V) (hzZ : ∀ p ∈ actNbrs G D v, z_wit p ∈ undomSet G D)
    (hzA : ∀ p ∈ actNbrs G D v, G.Adj p (z_wit p)) :
    let Zset := (actNbrs G D v).image z_wit
    let X := insert q Zset
    let B := (D.erase v).filter (fun d => ∀ u ∈ privNbrs G D d, u ∈ X ∨ ∃ x ∈ X, G.Adj x u)
    (∀ d' ∈ D, d' ≠ v → ∀ r, privNbrs G D d' = {r} → ¬ G.Adj q r) ∧
    (∀ d ∈ B, (actNbrs G D d).card = (actNbrs G D v).card ∧
      ∀ z ∈ Zset, ∃ t ∈ actNbrs G D d, G.Adj z t) ∧
    (∀ p ∈ actNbrs G D v, ∀ z ∈ undomSet G D, G.Adj p z → z = z_wit p) := by
  intro Zset X B
  have hq_mem : q ∈ privNbrs G D v \ actNbrs G D v := by rw [hDiffSing]; exact Finset.mem_singleton_self q
  have hq_priv : q ∈ privNbrs G D v := (Finset.mem_sdiff.mp hq_mem).1
  have hq_notAct : q ∉ actNbrs G D v := (Finset.mem_sdiff.mp hq_mem).2
  have hno_sing : ∀ d' ∈ D, d' ≠ v → ∀ r, privNbrs G D d' = {r} → ¬ G.Adj q r := by
    intro d' hd' hdv r hpriv' hqr
    have heff := step1_swap_effect hg hwvc hD hd' hpriv' hv hdv.symm hq_priv hqr.symm
    have hD'max := (step1_singleton_swap hg hwvc hD hd' hpriv').1
    have hvD' : v ∈ insert r (D.erase d') := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv.symm, hv⟩)
    obtain ⟨w, hw⟩ := priv_sdiff_act_nonempty hg hwvc hD'max hvD'
    rw [Finset.mem_sdiff, heff.1, heff.2, Finset.mem_erase, Finset.mem_erase] at hw
    have hw_in : w ∈ privNbrs G D v \ actNbrs G D v :=
      Finset.mem_sdiff.mpr ⟨hw.1.2, fun h => hw.2 ⟨hw.1.1, h⟩⟩
    rw [hDiffSing, Finset.mem_singleton] at hw_in
    exact hw.1.1 hw_in
  obtain ⟨hZsub, hZcard, hBq, hdisj_v, hdisj_B, hD'min, hBcard, _, hD'max_pack⟩ :=
    all_k_exchange hg hwvc hD hv hq_priv hq_notAct z_wit hzZ hzA
  obtain ⟨hD'max, hZ_D'⟩ := hD'max_pack hDiffSing
  have hzinj : Set.InjOn z_wit (actNbrs G D v : Set V) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    exact no_cycle_4 hg (by intro h; subst h; exact (mem_undomSet.mp (hzZ p₁ hp₁)).1 hv) hne
      (mem_privNbrs.mp (actNbrs_subset_privNbrs hp₁)).1 (hzA p₁ hp₁)
      (by rw [heq]; exact (hzA p₂ hp₂).symm) (mem_privNbrs.mp (actNbrs_subset_privNbrs hp₂)).1.symm
  have hB_equal : ∀ d ∈ B, (actNbrs G D d).card = (actNbrs G D v).card ∧
      ∀ z ∈ Zset, ∃ t ∈ actNbrs G D d, G.Adj z t := by
    intro d hdB
    obtain ⟨s, hsE, hqs, hdsing, hdZ⟩ := hBq d hdB
    have hdD : d ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).2
    have hdv : d ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).1
    have hAct_d_ne : (actNbrs G D d).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hpriv_sing : privNbrs G D d = {s} := by
        rw [← hdsing, hemp, Finset.sdiff_empty]
      exact hno_sing d hdD hdv s hpriv_sing hqs
    choose zd hzdZ hzdA using hdZ
    let z_d : V → V := fun t => if ht : t ∈ actNbrs G D d then zd t ht else t
    have hzdZ' : ∀ t ∈ actNbrs G D d, z_d t ∈ undomSet G D := fun t ht => by
      simp only [z_d, dif_pos ht]; exact hZsub (hzdZ t ht)
    have hzdA' : ∀ t ∈ actNbrs G D d, G.Adj t (z_d t) := fun t ht => by
      simp only [z_d, dif_pos ht]; exact (hzdA t ht).symm
    let Zset_d := (actNbrs G D d).image z_d
    have hZset_d_sub : Zset_d ⊆ Zset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      simp only [z_d, dif_pos ht]
      exact hzdZ t ht
    obtain ⟨_, hZcard_d, hBdq, _, _, _, _, _, hDd_max_pack⟩ :=
      all_k_exchange hg hwvc hD hdD hsE (by
        intro h; have : s ∈ privNbrs G D d \ actNbrs G D d := by rw [hdsing]; exact Finset.mem_singleton_self s
        exact (Finset.mem_sdiff.mp this).2 h) z_d hzdZ' hzdA'
    obtain ⟨hDd_max, hZ_Dd⟩ := hDd_max_pack hdsing
    -- Show Zset_d = Zset (otherwise some p_l in act(v) survives in priv(D_d, v) while all other priv(v) are lost)
    have hZeq : Zset_d = Zset := by
      apply Finset.eq_of_subset_of_card_le hZset_d_sub
      by_contra hlt
      push Not at hlt
      obtain ⟨z_l, hz_lZ, hz_l_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨hZset_d_sub, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩)
      rcases Finset.mem_image.mp hz_lZ with ⟨p_l, hp_lA, rfl⟩
      let X_d := insert s Zset_d
      let B_d := (D.erase d).filter (fun d' => ∀ u ∈ privNbrs G D d', u ∈ X_d ∨ ∃ x ∈ X_d, G.Adj x u)
      let D_d := (D \ insert d B_d) ∪ X_d
      have hp_lE : p_l ∈ privNbrs G D v := actNbrs_subset_privNbrs hp_lA
      have hp_l_not_adj_Xd : ∀ x ∈ X_d, ¬ G.Adj x p_l := by
        intro x hx hxp
        rcases Finset.mem_insert.mp hx with rfl | hxZd
        · have hqp_l : q ≠ p_l := fun h => hq_notAct (h ▸ hp_lA)
          exact no_cycle_4 hg (by intro h; subst h; exact privNbrs_not_mem hD.1.1 hdD hsE hv) hqp_l
            (mem_privNbrs.mp hq_priv).1 hqs hxp (mem_privNbrs.mp hp_lE).1.symm
        · rcases Finset.mem_image.mp (hZset_d_sub hxZd) with ⟨p', hp'A, rfl⟩
          have hne_pp' : p' ≠ p_l := fun h => hz_l_not (h ▸ hxZd)
          have hv_notZ : v ≠ z_wit p' := fun h => (mem_undomSet.mp (hzZ p' hp'A)).1 (h ▸ hv)
          exact no_cycle_4 hg hv_notZ hne_pp'
            (mem_privNbrs.mp (actNbrs_subset_privNbrs hp'A)).1 (hzA p' hp'A) hxp
            (mem_privNbrs.mp hp_lE).1.symm
      have hp_l_not_Xd : p_l ∉ X_d := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hZ
        · exact (mem_privNbrs.mp hsE).2 v hv hdv.symm (mem_privNbrs.mp hp_lE).1
        · exact (mem_undomSet.mp (hZsub (hZset_d_sub hZ))).2 v hv (mem_privNbrs.mp hp_lE).1
      have hv_notBd : v ∉ B_d := fun hvBd => by
        rcases (Finset.mem_filter.mp hvBd).2 p_l hp_lE with h1 | ⟨x, hx, hxp⟩
        · exact hp_l_not_Xd h1
        · exact hp_l_not_adj_Xd x hx hxp
      have hv_Dd : v ∈ D_d := Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hv, by rw [Finset.mem_insert]; push Not; exact ⟨hdv.symm, hv_notBd⟩⟩)
      obtain ⟨w, hw⟩ := priv_sdiff_act_nonempty hg hwvc hDd_max hv_Dd
      rw [Finset.mem_sdiff] at hw
      have hw_priv_D : w ∈ privNbrs G D v := by
        rw [mem_privNbrs] at hw ⊢
        refine ⟨hw.1.1, fun u hu huv huw => ?_⟩
        by_cases hud : u = d
        · subst hud
          have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hq_priv
          have hs_notD : s ∉ D := privNbrs_not_mem hD.1.1 hdD hsE
          have hw_notD : w ∉ D := fun h => hD.1.1 hv h (G.ne_of_adj hw.1.1) hw.1.1
          have hnd : [q, s, u, w, v].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true]
            refine ⟨⟨G.ne_of_adj hqs, fun h => hq_notD (h ▸ hdD),
              fun h => (mem_privNbrs.mp hq_priv).2 u hu huv (h ▸ huw), fun h => hq_notD (h ▸ hv)⟩,
              ⟨fun h => hs_notD (h ▸ hdD),
                fun h => (mem_privNbrs.mp hsE).2 v hv huv.symm (h ▸ hw.1.1), fun h => hs_notD (h ▸ hv)⟩,
              ⟨fun h => hw_notD (h ▸ hdD), huv⟩,
              fun h => hw_notD (h ▸ hv)⟩
          exact no_cycle_5 hg hnd (mem_privNbrs.mp hq_priv).1 hqs (mem_privNbrs.mp hsE).1.symm huw hw.1.1.symm
        · by_cases huBd : u ∈ B_d
          · obtain ⟨su, hsuE, hssu, _, _⟩ := hBdq u huBd
            have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hq_priv
            have hs_notD : s ∉ D := privNbrs_not_mem hD.1.1 hdD hsE
            have hsu_notD : su ∉ D := privNbrs_not_mem hD.1.1 hu hsuE
            have hw_notD : w ∉ D := fun h => hD.1.1 hv h (G.ne_of_adj hw.1.1) hw.1.1
            have hqsu : q ≠ su := fun h => (mem_privNbrs.mp hq_priv).2 u hu huv (h ▸ (mem_privNbrs.mp hsuE).1)
            have hnd : [q, s, su, u, w, v].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, not_false_eq_true]
              refine ⟨⟨G.ne_of_adj hqs, hqsu, fun h => hq_notD (h ▸ hu),
                  fun h => (mem_privNbrs.mp hq_priv).2 u hu huv (h ▸ huw), fun h => hq_notD (h ▸ hv)⟩,
                ⟨G.ne_of_adj hssu, fun h => hs_notD (h ▸ hu),
                  fun h => (mem_privNbrs.mp hsE).2 v hv hdv.symm (h ▸ hw.1.1), fun h => hs_notD (h ▸ hv)⟩,
                ⟨fun h => hsu_notD (h ▸ hu),
                  fun h => (mem_privNbrs.mp hsuE).2 v hv huv.symm (h ▸ hw.1.1), fun h => hsu_notD (h ▸ hv)⟩,
                ⟨fun h => hw_notD (h ▸ hu), huv⟩,
                fun h => hw_notD (h ▸ hv)⟩
            exact no_cycle_6 hg hnd (mem_privNbrs.mp hq_priv).1 hqs hssu
              (mem_privNbrs.mp hsuE).1.symm huw hw.1.1.symm
          · exact hw.1.2 u (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,
              by rw [Finset.mem_insert]; push Not; exact ⟨hud, huBd⟩⟩)) huv huw
      have hw_not_q : w ≠ q := fun h => (mem_privNbrs.mp hw.1).2 s
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        (fun hs_eq => privNbrs_not_mem hD.1.1 hdD hsE (hs_eq ▸ hv)) (h ▸ hqs.symm)
      have hw_act_D : w ∈ actNbrs G D v := by
        by_contra hw_notA
        have : w ∈ privNbrs G D v \ actNbrs G D v := Finset.mem_sdiff.mpr ⟨hw_priv_D, hw_notA⟩
        rw [hDiffSing, Finset.mem_singleton] at this
        exact hw_not_q this
      have hzw_notZd : z_wit w ∉ Zset_d := fun h =>
        (mem_privNbrs.mp hw.1).2 (z_wit w) (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
          (fun h2 => (mem_undomSet.mp (hzZ w hw_act_D)).1 (h2 ▸ hv)) (hzA w hw_act_D).symm
      have hzw_in_ZDd : z_wit w ∈ undomSet G D_d := by
        rw [hZ_Dd]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzZ w hw_act_D, hzw_notZd⟩)
      exact hw.2 (mem_actNbrs.mpr ⟨hw.1, z_wit w, hzw_in_ZDd, hzA w hw_act_D⟩)
    refine ⟨?_, ?_⟩
    · change Zset_d.card = _ at hZcard_d
      rw [← hZcard_d, hZeq, hZcard]
    · intro z hz
      rw [← hZeq] at hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hzdA' t ht).symm⟩
  -- Part 3: Unique Z-neighbor for every p in act(D, v)
  have huniq_z : ∀ p ∈ actNbrs G D v, ∀ z ∈ undomSet G D, G.Adj p z → z = z_wit p := by
    intro p hpA z hzZ_mem hpz
    by_contra hne_zz
    let D' := (D \ insert v B) ∪ X
    have hzp_in_D' : z_wit p ∈ D' := Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpA))
    have hpE : p ∈ privNbrs G D v := actNbrs_subset_privNbrs hpA
    have hp_priv_D' : p ∈ privNbrs G D' (z_wit p) := by
      rw [mem_privNbrs]
      refine ⟨(hzA p hpA).symm, fun u hu huz hup => ?_⟩
      rcases Finset.mem_union.mp hu with huD | huX
      · rw [Finset.mem_sdiff] at huD
        exact (mem_privNbrs.mp hpE).2 u huD.1 (fun h => huD.2 (h ▸ Finset.mem_insert_self _ _)) hup
      · rcases Finset.mem_insert.mp huX with rfl | huZ
        · exact no_cycle_3 hg (mem_privNbrs.mp hq_priv).1 hup (mem_privNbrs.mp hpE).1.symm
        · rcases Finset.mem_image.mp huZ with ⟨p', hp'A, rfl⟩
          have hne_pp' : p ≠ p' := fun h => huz (h ▸ rfl)
          have hv_notZ : v ≠ z_wit p' := fun h => (mem_undomSet.mp (hzZ p' hp'A)).1 (h ▸ hv)
          exact no_cycle_4 hg hv_notZ hne_pp' (mem_privNbrs.mp hpE).1 hup.symm
            (hzA p' hp'A).symm (mem_privNbrs.mp (actNbrs_subset_privNbrs hp'A)).1.symm
    -- Every neighbor r of z_wit p in priv(D', z_wit p) is either p or t_d in act(D, d) for d in B,
    -- and every t_d is in act(D', z_wit p), AND p is also in act(D', z_wit p) via z!
    have hz_notZset : z ∉ Zset := by
      intro hzZset
      rcases Finset.mem_image.mp hzZset with ⟨p', hp'A, rfl⟩
      have hpp' : p ≠ p' := fun h => hne_zz (h ▸ rfl)
      have hv_notZ : v ≠ z_wit p' := fun h => (mem_undomSet.mp (hzZ p' hp'A)).1 (h ▸ hv)
      exact no_cycle_4 hg hv_notZ hpp' (mem_privNbrs.mp hpE).1 hpz (hzA p' hp'A).symm
        (mem_privNbrs.mp (actNbrs_subset_privNbrs hp'A)).1.symm
    have hz_in_ZD' : z ∈ undomSet G D' := by
      rw [hZ_D']
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzZ_mem, hz_notZset⟩)
    obtain ⟨r, hr⟩ := priv_sdiff_act_nonempty hg hwvc hD'max hzp_in_D'
    rw [Finset.mem_sdiff] at hr
    have hr_not_p : r ≠ p := fun h => hr.2 (mem_actNbrs.mpr ⟨hr.1, z, hz_in_ZD', h ▸ hpz⟩)
    have hr_notD : r ∉ D := fun hrD => (mem_undomSet.mp (hzZ p hpA)).2 r hrD (mem_privNbrs.mp hr.1).1.symm
    have hr_notZ : r ∉ undomSet G D := fun hrZ =>
      (isVeDominating_iff_undom_indep.mp hD.1.2.1) (hzZ p hpA) hrZ (G.ne_of_adj (mem_privNbrs.mp hr.1).1)
        (mem_privNbrs.mp hr.1).1
    rw [mem_undomSet] at hr_notZ
    push Not at hr_notZ
    obtain ⟨u, huD, hur⟩ := hr_notZ hr_notD
    by_cases huv : u = v
    · subst huv
      exact no_cycle_4 hg (by intro h; subst h; exact (mem_undomSet.mp (hzZ p hpA)).1 hv) hr_not_p
        hur (mem_privNbrs.mp hr.1).1.symm (hzA p hpA).symm (mem_privNbrs.mp hpE).1.symm
    · by_cases huB : u ∈ B
      · exact hr.2 (mem_actNbrs.mpr ⟨hr.1, u, by rw [hZ_D']; exact Finset.mem_union_left _ huB, hur.symm⟩)
      · exact (mem_privNbrs.mp hr.1).2 u (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨huD, by rw [Finset.mem_insert]; push Not; exact ⟨huv, huB⟩⟩))
          (by intro h; subst h; exact (mem_undomSet.mp (hzZ p hpA)).1 huD) hur
  exact ⟨hno_sing, hB_equal, huniq_z⟩

/-- Lemma 2.7(1)-(3): If Z(D) is nonempty for D in D_max, there exists D' in D_max and v in D'
    with |privNbrs| = 2 and |actNbrs| = 1. -/
lemma exists_priv_two_act_one (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hZne : ∀ D : Finset V, IsMaxDom G D → (undomSet G D).Nonempty) :
    ∃ D : Finset V, IsMaxDom G D ∧ ∃ v ∈ D, (privNbrs G D v).card = 2 ∧ (actNbrs G D v).card = 1 := by
  classical
  -- Step 1: Some (D, v) has actNbrs nonempty
  have hex_act : ∃ k, 1 ≤ k ∧ ∃ D : Finset V, IsMaxDom G D ∧ ∃ v ∈ D, (actNbrs G D v).card = k := by
    obtain ⟨D, hD⟩ := exists_isMaxDom (G := G)
    obtain ⟨z, hz⟩ := hZne D hD
    have hdz : 0 < G.degree z := lt_of_lt_of_le (by omega) (le_trans hdeg (G.minDegree_le_degree z))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdz
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw_notD : w ∉ D := fun h => (mem_undomSet.mp hz).2 w h hw.symm
    have hw_notZ : w ∉ undomSet G D := fun h =>
      (isVeDominating_iff_undom_indep.mp hD.1.2.1) hz h (G.ne_of_adj hw) hw
    rw [mem_undomSet] at hw_notZ
    push Not at hw_notZ
    obtain ⟨v0, hv0D, hv0w⟩ := hw_notZ hw_notD
    by_cases hmult : 2 ≤ (D.filter (fun d => G.Adj d w)).card
    · obtain ⟨d, hdD, _, p, hpE, z', hz', _, hpz'⟩ := multi_dom_witness hg hwvc hD.1 hw_notD hmult
      have hne : (actNbrs G D d).Nonempty := ⟨p, mem_actNbrs.mpr ⟨hpE, z', hz', hpz'⟩⟩
      exact ⟨(actNbrs G D d).card, Finset.card_pos.mpr hne, D, hD, d, hdD, rfl⟩
    · have hwE : w ∈ privNbrs G D v0 := by
        rw [mem_privNbrs]
        refine ⟨hv0w, fun u hu huv huw => hmult ?_⟩
        exact Finset.one_lt_card.mpr ⟨v0, Finset.mem_filter.mpr ⟨hv0D, hv0w⟩,
          u, Finset.mem_filter.mpr ⟨hu, huw⟩, huv.symm⟩
      have hne : (actNbrs G D v0).Nonempty := ⟨w, mem_actNbrs.mpr ⟨hwE, z, hz, hw.symm⟩⟩
      exact ⟨(actNbrs G D v0).card, Finset.card_pos.mpr hne, D, hD, v0, hv0D, rfl⟩
  -- Step 2: Minimum k = 1!
  set k := Nat.find hex_act
  obtain ⟨hk_ge1, D, hD, v, hv, hk_eq⟩ := Nat.find_spec hex_act
  have hmin_k : ∀ k' < k, ¬ (1 ≤ k' ∧ ∃ D' : Finset V, IsMaxDom G D' ∧ ∃ v' ∈ D', (actNbrs G D' v').card = k') :=
    fun k' hk' => Nat.find_min hex_act hk'
  have hk1 : k = 1 := by
    by_contra hne1
    have hk_ge2 : 2 ≤ k := by omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (actNbrs G D v).card)
    let P := (actNbrs G D v).erase p₁
    have hPsub : P ⊆ actNbrs G D v := Finset.erase_subset _ _
    have hPcard : P.card = k - 1 := by rw [Finset.card_erase_of_mem hp₁, hk_eq]
    have hZ_map : ∀ p ∈ P, ∃ z ∈ undomSet G D, G.Adj p z := fun p hp => (mem_actNbrs.mp (hPsub hp)).2
    have hcov : ∀ p ∈ actNbrs G D v, p ≠ p₁ → p ∈ P := fun p hp hne => Finset.mem_erase.mpr ⟨hne, hp⟩
    obtain ⟨Zset, B, hZsub, hZcard, _, _, _, hBdef, hcore⟩ :=
      core_exchange hg hwvc hD hv (actNbrs_subset_privNbrs hp₁) hPsub (Finset.notMem_erase _ _) hZ_map hcov
    -- Every d in B must have p₁ ~ s_d in priv(D, d), AND cannot have |priv| = 1, AND gives 1 <= |act(d)| <= k - 1!
    have hB_emp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hdB
      rw [hBdef, Finset.mem_filter, Finset.mem_erase] at hdB
      obtain ⟨⟨hdv, hdD⟩, hall⟩ := hdB
      obtain ⟨s, hs⟩ := priv_sdiff_act_nonempty hg hwvc hD hdD
      rw [Finset.mem_sdiff] at hs
      have hs_notX : s ∉ insert p₁ Zset := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hsZ
        · exact (mem_privNbrs.mp (actNbrs_subset_privNbrs hp₁)).2 d hdD hdv (mem_privNbrs.mp hs.1).1
        · exact (mem_undomSet.mp (hZsub hsZ)).2 d hdD (mem_privNbrs.mp hs.1).1
      have hp₁s : G.Adj p₁ s := by
        rcases hall s hs.1 with h1 | ⟨x, hxX, hxs⟩
        · exact absurd h1 hs_notX
        · rcases Finset.mem_insert.mp hxX with rfl | hxZ
          · exact hxs
          · exact absurd (mem_actNbrs.mpr ⟨hs.1, x, hZsub hxZ, hxs.symm⟩) hs.2
      -- Case 1: act(D, d) is empty -> priv(D, d) = {s} -> Step-1 swap lowers |act(D, v)| to k - 1!
      by_cases hAd : (actNbrs G D d).Nonempty
      · -- Case 2: act(D, d) nonempty -> injects into Zset (size k - 1)!
        have hex_z : ∀ t ∈ actNbrs G D d, ∃ z ∈ Zset, G.Adj z t := by
          intro t htA
          have htE : t ∈ privNbrs G D d := actNbrs_subset_privNbrs htA
          have hts : t ≠ s := fun h => hs.2 (h ▸ htA)
          have ht_notX : t ∉ insert p₁ Zset := by
            intro h
            rcases Finset.mem_insert.mp h with rfl | htZ
            · exact (mem_privNbrs.mp (actNbrs_subset_privNbrs hp₁)).2 d hdD hdv (mem_privNbrs.mp htE).1
            · exact (mem_undomSet.mp (hZsub htZ)).2 d hdD (mem_privNbrs.mp htE).1
          rcases hall t htE with h1 | ⟨x, hxX, hxt⟩
          · exact absurd h1 ht_notX
          · rcases Finset.mem_insert.mp hxX with rfl | hxZ
            · exact absurd (no_cycle_4 hg
                (by intro h; subst h; exact privNbrs_not_mem hD.1.1 hv (actNbrs_subset_privNbrs hp₁) hdD)
                hts (mem_privNbrs.mp htE).1 hxt.symm hp₁s (mem_privNbrs.mp hs.1).1.symm) id
            · exact ⟨x, hxZ, hxt⟩
        choose g hgZ hgt using hex_z
        have hcard_le : (actNbrs G D d).card ≤ Zset.card := by
          have hsub : (actNbrs G D d).attach.image (fun t => g t.1 t.2) ⊆ Zset := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨t, ht⟩, _, rfl⟩; exact hgZ t ht
          have hci : ((actNbrs G D d).attach.image (fun t => g t.1 t.2)).card = (actNbrs G D d).card := by
            rw [Finset.card_image_of_injective]
            · exact Finset.card_attach
            · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
              dsimp only at heq
              apply Subtype.ext
              by_contra hne
              have hd_notZ : d ≠ g t₁ ht₁ := fun h => (mem_undomSet.mp (hZsub (hgZ t₁ ht₁))).1 (h ▸ hdD)
              exact no_cycle_4 hg hd_notZ hne
                (mem_privNbrs.mp (actNbrs_subset_privNbrs ht₁)).1 (hgt t₁ ht₁).symm
                (by rw [heq]; exact hgt t₂ ht₂) (mem_privNbrs.mp (actNbrs_subset_privNbrs ht₂)).1.symm
          rw [← hci]
          exact Finset.card_le_card hsub
        exact hmin_k (actNbrs G D d).card (by omega) ⟨Finset.card_pos.mpr hAd, D, hD, d, hdD, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hAd
        have hpriv_sing : privNbrs G D d = {s} := by
          ext u
          rw [Finset.mem_singleton]
          constructor
          · intro huE
            by_contra hus
            have hu_notX : u ∉ insert p₁ Zset := by
              intro h
              rcases Finset.mem_insert.mp h with rfl | huZ
              · exact (mem_privNbrs.mp (actNbrs_subset_privNbrs hp₁)).2 d hdD hdv (mem_privNbrs.mp huE).1
              · exact (mem_undomSet.mp (hZsub huZ)).2 d hdD (mem_privNbrs.mp huE).1
            rcases hall u huE with h1 | ⟨x, hxX, hxu⟩
            · exact hu_notX h1
            · rcases Finset.mem_insert.mp hxX with rfl | hxZ
              · exact no_cycle_4 hg
                  (by intro h; subst h; exact privNbrs_not_mem hD.1.1 hv (actNbrs_subset_privNbrs hp₁) hdD)
                  hus (mem_privNbrs.mp huE).1 hxu.symm hp₁s (mem_privNbrs.mp hs.1).1.symm
              · have : u ∈ actNbrs G D d := mem_actNbrs.mpr ⟨huE, x, hZsub hxZ, hxu.symm⟩
                rw [hAd] at this; exact Finset.notMem_empty _ this
          · rintro rfl; exact hs.1
        have hD'max := (step1_singleton_swap hg hwvc hD hdD hpriv_sing).1
        have heff := step1_swap_effect hg hwvc hD hdD hpriv_sing hv hdv.symm
          (actNbrs_subset_privNbrs hp₁) hp₁s.symm
        have hvD' : v ∈ insert s (D.erase d) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv.symm, hv⟩)
        have hcard' : (actNbrs G (insert s (D.erase d)) v).card = k - 1 := by
          rw [heff.2, Finset.card_erase_of_mem hp₁, hk_eq]
        exact hmin_k (k - 1) (by omega) ⟨by omega, insert s (D.erase d), hD'max, v, hvD', hcard'⟩
    -- Since B = empty, hBq holds vacuously, so core_exchange gives B.card = P.card = k - 1 >= 1, contradiction!
    have hBq_vac : ∀ d ∈ B, ∃ s ∈ privNbrs G D d, G.Adj p₁ s := fun d hd => by
      rw [hB_emp] at hd; exact absurd hd (Finset.notMem_empty _)
    obtain ⟨_, _, _, hBcard, _⟩ := hcore hBq_vac
    rw [hB_emp, Finset.card_empty] at hBcard
    omega
  -- Step 3: Minimize |privNbrs G D v| among |actNbrs G D v| = 1
  have hex_e : ∃ m, ∃ D' : Finset V, IsMaxDom G D' ∧ ∃ v' ∈ D',
      (actNbrs G D' v').card = 1 ∧ (privNbrs G D' v').card = m :=
    ⟨(privNbrs G D v).card, D, hD, v, hv, hk1 ▸ hk_eq, rfl⟩
  set m := Nat.find hex_e
  obtain ⟨D1, hD1, v1, hv1, hact1, hpriv1⟩ := Nat.find_spec hex_e
  have hmin_m : ∀ m' < m, ¬ ∃ D' : Finset V, IsMaxDom G D' ∧ ∃ v' ∈ D',
      (actNbrs G D' v').card = 1 ∧ (privNbrs G D' v').card = m' :=
    fun m' hm' => Nat.find_min hex_e hm'
  obtain ⟨p, hp_sing⟩ := Finset.card_eq_one.mp hact1
  have hpA : p ∈ actNbrs G D1 v1 := by rw [hp_sing]; exact Finset.mem_singleton_self p
  obtain ⟨z, hzZ, hpz⟩ := (mem_actNbrs.mp hpA).2
  obtain ⟨q, hq_sdiff⟩ := priv_sdiff_act_nonempty hg hwvc hD1 hv1
  rw [Finset.mem_sdiff] at hq_sdiff
  obtain ⟨_, _, hBq, _, _, _, hBcard, _, _⟩ :=
    all_k_exchange hg hwvc hD1 hv1 hq_sdiff.1 hq_sdiff.2 (fun _ => z)
      (fun p' hp' => by rw [hp_sing, Finset.mem_singleton] at hp'; subst hp'; exact hzZ)
      (fun p' hp' => by rw [hp_sing, Finset.mem_singleton] at hp'; subst hp'; exact hpz)
  rw [hact1] at hBcard
  obtain ⟨d, hdB⟩ := Finset.card_pos.mp (by rw [hBcard]; exact Nat.one_pos)
  obtain ⟨s, hsE, hqs, hdsing, hdZ⟩ := hBq d hdB
  have hdD1 : d ∈ D1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).2
  have hdv1 : d ≠ v1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).1
  by_cases hAd : (actNbrs G D1 d).Nonempty
  · -- |act(D1, d)| = 1 (all adj to z, unique by 4-cycle!) and |priv(D1, d)| = 2!
    have hAd_card : (actNbrs G D1 d).card = 1 := by
      obtain ⟨t, htA⟩ := hAd
      apply Finset.card_eq_one.mpr
      refine ⟨t, Finset.ext fun u => ⟨fun huA => ?_, fun hu => by rw [Finset.mem_singleton] at hu; exact hu ▸ htA⟩⟩
      rw [Finset.mem_singleton]
      by_contra hut
      have hzu : G.Adj z u := by
        obtain ⟨z', hz', hzu'⟩ := hdZ u huA
        rcases Finset.mem_image.mp hz' with ⟨_, _, rfl⟩
        exact hzu'
      have hzt : G.Adj z t := by
        obtain ⟨z', hz', hzt'⟩ := hdZ t htA
        rcases Finset.mem_image.mp hz' with ⟨_, _, rfl⟩
        exact hzt'
      have hd_notZ : d ≠ z := fun h => (mem_undomSet.mp hzZ).1 (h ▸ hdD1)
      exact no_cycle_4 hg hd_notZ hut (mem_privNbrs.mp (actNbrs_subset_privNbrs huA)).1 hzu.symm
        hzt (mem_privNbrs.mp (actNbrs_subset_privNbrs htA)).1.symm
    have hpriv_d_card : (privNbrs G D1 d).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (actNbrs_subset_privNbrs (G := G) (D := D1) (v := d))
      rw [hdsing, Finset.card_singleton, hAd_card] at h1
      omega
    exact ⟨D1, hD1, d, hdD1, hpriv_d_card, hAd_card⟩
  · -- act(D1, d) = empty -> priv(D1, d) = {s} -> Step-1 swap lowers |priv(D1, v1)|!
    rw [Finset.not_nonempty_iff_eq_empty] at hAd
    have hpriv_sing : privNbrs G D1 d = {s} := by rw [← hdsing, hAd, Finset.sdiff_empty]
    have hD2max := (step1_singleton_swap hg hwvc hD1 hdD1 hpriv_sing).1
    have heff := step1_swap_effect hg hwvc hD1 hdD1 hpriv_sing hv1 hdv1.symm hq_sdiff.1 hqs.symm
    have hv1D2 : v1 ∈ insert s (D1.erase d) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv1.symm, hv1⟩)
    have hact2 : (actNbrs G (insert s (D1.erase d)) v1).card = 1 := by
      rw [heff.2, Finset.erase_eq_of_notMem hq_sdiff.2, hact1]
    have hpriv2 : (privNbrs G (insert s (D1.erase d)) v1).card = m - 1 := by
      rw [heff.1, Finset.card_erase_of_mem hq_sdiff.1, hpriv1]
    have hm_pos : 0 < m := by
      have hp : 0 < (privNbrs G D1 v1).card := Finset.card_pos.mpr ⟨q, hq_sdiff.1⟩
      omega
    exact absurd ⟨insert s (D1.erase d), hD2max, v1, hv1D2, hact2, hpriv2⟩ (hmin_m (m - 1) (by omega))

end MaxDom

/-! ## Section 3: Rotating 7-Cycles and Escaping Case II -/

section RotatingC7

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A rotating 7-cycle configuration in D_max. -/
structure RotC7 (G : SimpleGraph V) [DecidableRel G.Adj] where
  c : Fin 7 → V
  R : Finset V
  Zrest : Finset V
  inj : Function.Injective c
  adj : ∀ i : Fin 7, G.Adj (c i) (c (i + 1))
  disj_R : ∀ i : Fin 7, c i ∉ R
  disj_Z : ∀ i : Fin 7, c i ∉ Zrest
  rot_max : ∀ j : Fin 7, IsMaxDom G (R ∪ {c j, c (j + 3)})
  rot_undom : ∀ j : Fin 7, undomSet G (R ∪ {c j, c (j + 3)}) = insert (c (j + 5)) Zrest
  rot_priv0 : ∀ j : Fin 7, privNbrs G (R ∪ {c j, c (j + 3)}) (c j) = {c (j + 6), c (j + 1)}
  rot_priv3 : ∀ j : Fin 7, privNbrs G (R ∪ {c j, c (j + 3)}) (c (j + 3)) = {c (j + 2), c (j + 4)}

def RotC7.D (C : RotC7 G) (j : Fin 7) : Finset V := C.R ∪ {C.c j, C.c (j + 3)}

def RotC7.W (C : RotC7 G) (i : Fin 7) : Finset V :=
  G.neighborFinset (C.c i) \ Finset.univ.image C.c

def RotC7.W_all (C : RotC7 G) : Finset V := Finset.univ.biUnion C.W

def RotC7.Arest (C : RotC7 G) (u : V) : Finset V :=
  (privNbrs G C.R u).filter (fun p => ∃ z ∈ C.Zrest, G.Adj p z)

def RotC7.shift (C : RotC7 G) (k : Fin 7) : RotC7 G where
  c := fun i => C.c (i + k)
  R := C.R
  Zrest := C.Zrest
  inj := fun i j h => by have := C.inj h; exact add_right_cancel this
  adj := fun i => by
    have h : i + 1 + k = (i + k) + 1 := add_right_comm i 1 k
    rw [h]; exact C.adj (i + k)
  disj_R := fun i => C.disj_R (i + k)
  disj_Z := fun i => C.disj_Z (i + k)
  rot_max := fun j => by
    have h : j + 3 + k = (j + k) + 3 := add_right_comm j 3 k
    rw [h]; exact C.rot_max (j + k)
  rot_undom := fun j => by
    have h1 : j + 3 + k = (j + k) + 3 := add_right_comm j 3 k
    have h2 : j + 5 + k = (j + k) + 5 := add_right_comm j 5 k
    rw [h1, h2]; exact C.rot_undom (j + k)
  rot_priv0 := fun j => by
    have h1 : j + 3 + k = (j + k) + 3 := add_right_comm j 3 k
    have h2 : j + 6 + k = (j + k) + 6 := add_right_comm j 6 k
    have h3 : j + 1 + k = (j + k) + 1 := add_right_comm j 1 k
    rw [h1, h2, h3]; exact C.rot_priv0 (j + k)
  rot_priv3 := fun j => by
    have h1 : j + 3 + k = (j + k) + 3 := add_right_comm j 3 k
    have h2 : j + 2 + k = (j + k) + 2 := add_right_comm j 2 k
    have h3 : j + 4 + k = (j + k) + 4 := add_right_comm j 4 k
    rw [h1, h2, h3]; exact C.rot_priv3 (j + k)

/-- Core 1-step rotation lemma: valid configuration at j implies valid configuration at j + 5. -/
lemma rotC7_step (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {c : Fin 7 → V} {R Zrest : Finset V}
    (hinj : Function.Injective c) (hadj : ∀ i : Fin 7, G.Adj (c i) (c (i + 1)))
    (hdisjR : ∀ i : Fin 7, c i ∉ R) (hdisjZ : ∀ i : Fin 7, c i ∉ Zrest)
    {j : Fin 7}
    (hmax : IsMaxDom G (R ∪ {c j, c (j + 3)}))
    (hundom : undomSet G (R ∪ {c j, c (j + 3)}) = insert (c (j + 5)) Zrest)
    (hpriv0 : privNbrs G (R ∪ {c j, c (j + 3)}) (c j) = {c (j + 6), c (j + 1)})
    (hpriv3 : privNbrs G (R ∪ {c j, c (j + 3)}) (c (j + 3)) = {c (j + 2), c (j + 4)}) :
    IsMaxDom G (R ∪ {c (j + 5), c (j + 5 + 3)}) ∧
    undomSet G (R ∪ {c (j + 5), c (j + 5 + 3)}) = insert (c (j + 5 + 5)) Zrest ∧
    privNbrs G (R ∪ {c (j + 5), c (j + 5 + 3)}) (c (j + 5)) = {c (j + 5 + 6), c (j + 5 + 1)} ∧
    privNbrs G (R ∪ {c (j + 5), c (j + 5 + 3)}) (c (j + 5 + 3)) = {c (j + 5 + 2), c (j + 5 + 4)} := by
  let D := R ∪ ({c j, c (j + 3)} : Finset V)
  have hcj_D : c j ∈ D := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hcj3_D : c (j + 3) ∈ D := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcj5_Z : c (j + 5) ∈ undomSet G D := by rw [hundom]; exact Finset.mem_insert_self _ _
  have h6_priv : c (j + 6) ∈ privNbrs G D (c j) := by rw [hpriv0]; exact Finset.mem_insert_self _ _
  have h1_priv : c (j + 1) ∈ privNbrs G D (c j) := by
    rw [hpriv0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h2_priv : c (j + 2) ∈ privNbrs G D (c (j + 3)) := by rw [hpriv3]; exact Finset.mem_insert_self _ _
  have h4_priv : c (j + 4) ∈ privNbrs G D (c (j + 3)) := by
    rw [hpriv3]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h6_act : c (j + 6) ∈ actNbrs G D (c j) := by
    rw [mem_actNbrs]
    refine ⟨h6_priv, c (j + 5), hcj5_Z, ?_⟩
    have h : (j + 5) + 1 = j + 6 := by fin_cases j <;> decide
    exact (h ▸ hadj (j + 5)).symm
  have h1_notAct : c (j + 1) ∉ actNbrs G D (c j) := by
    obtain ⟨w, hw⟩ := priv_sdiff_act_nonempty hg hwvc hmax hcj_D
    rw [Finset.mem_sdiff, hpriv0] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw.1 with rfl | rfl
    · exact absurd h6_act hw.2
    · exact hw.2
  have hact_eq : actNbrs G D (c j) = {c (j + 6)} := by
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      have hxE : x ∈ privNbrs G D (c j) := actNbrs_subset_privNbrs hx
      rw [hpriv0] at hxE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with rfl | rfl
      · rfl
      · exact absurd hx h1_notAct
    · rintro rfl; exact h6_act
  have hdiff_eq : privNbrs G D (c j) \ actNbrs G D (c j) = {c (j + 1)} := by
    rw [hpriv0, hact_eq]
    have hne : c (j + 6) ≠ c (j + 1) := fun h => by
      have := hinj h; revert this; fin_cases j <;> decide
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
    · rintro rfl; exact ⟨Or.inr rfl, hne.symm⟩
  have h6_adj_5 : G.Adj (c (j + 6)) (c (j + 5)) := by
    have h : (j + 5) + 1 = j + 6 := by fin_cases j <;> decide
    exact (h ▸ hadj (j + 5)).symm
  obtain ⟨_, _, _, _, _, _, hBcard, _, hmax_pack⟩ :=
    all_k_exchange hg hwvc hmax hcj_D h1_priv h1_notAct (fun _ => c (j + 5))
      (fun p hp => by rw [hact_eq, Finset.mem_singleton] at hp; subst hp; exact hcj5_Z)
      (fun p hp => by rw [hact_eq, Finset.mem_singleton] at hp; subst hp; exact h6_adj_5)
  obtain ⟨hD'max, hZ_D'⟩ := hmax_pack hdiff_eq
  have hZset_eq : (actNbrs G D (c j)).image (fun _ => c (j + 5)) = {c (j + 5)} := by
    rw [hact_eq]; simp
  let X : Finset V := insert (c (j + 1)) ((actNbrs G D (c j)).image (fun _ => c (j + 5)))
  let B := (D.erase (c j)).filter (fun d => ∀ u ∈ privNbrs G D d, u ∈ X ∨ ∃ x ∈ X, G.Adj x u)
  have hcj3_in_B : c (j + 3) ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
      have := hinj h; revert this; fin_cases j <;> decide, hcj3_D⟩, fun u hu => ?_⟩
    rw [hpriv3] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · right; refine ⟨c (j + 1), Finset.mem_insert_self _ _, ?_⟩
      have h : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
      exact h ▸ hadj (j + 1)
    · right; refine ⟨c (j + 5), Finset.mem_insert_of_mem (by rw [hZset_eq]; exact Finset.mem_singleton_self _), ?_⟩
      have h : (j + 4) + 1 = j + 5 := by fin_cases j <;> decide
      exact (h ▸ hadj (j + 4)).symm
  have hBcard1 : B.card = 1 := by
    change B.card = (actNbrs G D (c j)).card at hBcard
    rw [hBcard, hact_eq, Finset.card_singleton]
  have hB_eq : B = {c (j + 3)} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBcard1
    have := hcj3_in_B
    rw [hb, Finset.mem_singleton] at this
    rw [hb, this]
  have h53 : j + 5 + 3 = j + 1 := by fin_cases j <;> decide
  have h55 : j + 5 + 5 = j + 3 := by fin_cases j <;> decide
  have h56 : j + 5 + 6 = j + 4 := by fin_cases j <;> decide
  have h51 : j + 5 + 1 = j + 6 := by fin_cases j <;> decide
  have h52 : j + 5 + 2 = j := by fin_cases j <;> decide
  have h54 : j + 5 + 4 = j + 2 := by fin_cases j <;> decide
  have hD'_eq : (D \ insert (c j) B) ∪ X = R ∪ {c (j + 5), c (j + 5 + 3)} := by
    rw [h53, hB_eq]
    have hXeq : X = {c (j + 1), c (j + 5)} := by simp only [X, hZset_eq]
    rw [hXeq]
    ext x
    simp only [D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hxR | hx0 | hx3, hnot⟩ | hx1 | hx5)
      · exact Or.inl hxR
      · exact absurd (Or.inl hx0) hnot
      · exact absurd (Or.inr hx3) hnot
      · exact Or.inr (Or.inr hx1)
      · exact Or.inr (Or.inl hx5)
    · rintro (hxR | rfl | rfl)
      · left; refine ⟨Or.inl hxR, ?_⟩
        rintro (rfl | rfl)
        · exact hdisjR j hxR
        · exact hdisjR (j + 3) hxR
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  have hZ'_eq : B ∪ (undomSet G D \ ((actNbrs G D (c j)).image (fun _ => c (j + 5)))) =
      insert (c (j + 5 + 5)) Zrest := by
    rw [h55, hB_eq, hundom, hZset_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨rfl | hxZ, hne⟩)
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr hxZ
    · rintro (rfl | hxZ)
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hxZ, fun h => hdisjZ (j + 5) (h ▸ hxZ)⟩
  let D' := R ∪ ({c (j + 5), c (j + 5 + 3)} : Finset V)
  have hD'max' : IsMaxDom G D' := by dsimp only [D']; rw [← hD'_eq]; exact hD'max
  have hZ_D'' : undomSet G D' = insert (c (j + 5 + 5)) Zrest := by
    dsimp only [D']; rw [← hZ'_eq, ← hD'_eq]; exact hZ_D'
  have hR_no_adj_4 : ∀ r ∈ R, ¬ G.Adj r (c (j + 4)) := fun r hr =>
    (mem_privNbrs.mp h4_priv).2 r (Finset.mem_union_left _ hr) (fun h => hdisjR (j + 3) (h ▸ hr))
  have hR_no_adj_6 : ∀ r ∈ R, ¬ G.Adj r (c (j + 6)) := fun r hr =>
    (mem_privNbrs.mp h6_priv).2 r (Finset.mem_union_left _ hr) (fun h => hdisjR j (h ▸ hr))
  have hR_no_adj_2 : ∀ r ∈ R, ¬ G.Adj r (c (j + 2)) := fun r hr =>
    (mem_privNbrs.mp h2_priv).2 r (Finset.mem_union_left _ hr) (fun h => hdisjR (j + 3) (h ▸ hr))
  have hR_no_adj_0 : ∀ r ∈ R, ¬ G.Adj r (c j) := fun r hr hradj =>
    hmax.1.1 (Finset.mem_union_left _ hr) hcj_D (fun h => hdisjR j (h ▸ hr)) hradj
  have h4_adj_5 : G.Adj (c (j + 5)) (c (j + 4)) := by
    have h : (j + 4) + 1 = j + 5 := by fin_cases j <;> decide
    exact (h ▸ hadj (j + 4)).symm
  have h1_adj_2 : G.Adj (c (j + 1)) (c (j + 2)) := by
    have h : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
    exact h ▸ hadj (j + 1)
  have h2_adj_3 : G.Adj (c (j + 2)) (c (j + 3)) := by
    have h : (j + 2) + 1 = j + 3 := by fin_cases j <;> decide
    exact h ▸ hadj (j + 2)
  have h3_adj_4 : G.Adj (c (j + 3)) (c (j + 4)) := by
    have h : (j + 3) + 1 = j + 4 := by fin_cases j <;> decide
    exact h ▸ hadj (j + 3)
  have h6_adj_0 : G.Adj (c (j + 6)) (c j) := fin7_adj_prev hadj j
  have hpriv5 : privNbrs G D' (c (j + 5)) = {c (j + 5 + 6), c (j + 5 + 1)} := by
    rw [h56, h51]
    ext r
    simp only [mem_privNbrs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h5r, huniq⟩
      by_contra hnot
      push Not at hnot
      have hr_notD : r ∉ D := fun hrD => (mem_undomSet.mp hcj5_Z).2 r hrD h5r.symm
      have hr_notZ : r ∉ undomSet G D := fun hrZ =>
        (isVeDominating_iff_undom_indep.mp hmax.1.2.1) hcj5_Z hrZ (G.ne_of_adj h5r) h5r
      rw [mem_undomSet] at hr_notZ; push Not at hr_notZ
      obtain ⟨u, huD, hur⟩ := hr_notZ hr_notD
      rcases Finset.mem_union.mp huD with huR | huC
      · exact huniq u (Finset.mem_union_left _ huR) (fun h => hdisjR (j + 5) (h ▸ huR)) hur
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huC
        rcases huC with rfl | rfl
        · exact no_cycle_4 hg (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
            hnot.2.symm h6_adj_0.symm h6_adj_5 h5r hur.symm
        · exact no_cycle_4 hg (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
            hnot.1.symm h3_adj_4 h4_adj_5.symm h5r hur.symm
    · rintro (rfl | rfl)
      · refine ⟨h4_adj_5, fun u hu hu5 hu4 => ?_⟩
        rcases Finset.mem_union.mp hu with huR | huC
        · exact hR_no_adj_4 u huR hu4
        · simp only [Finset.mem_insert, Finset.mem_singleton, h53] at huC
          rcases huC with rfl | rfl
          · exact hu5 rfl
          · exact no_cycle_4 hg (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
              (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
              h1_adj_2 h2_adj_3 h3_adj_4 hu4.symm
      · refine ⟨h6_adj_5.symm, fun u hu hu5 hu6 => ?_⟩
        rcases Finset.mem_union.mp hu with huR | huC
        · exact hR_no_adj_6 u huR hu6
        · simp only [Finset.mem_insert, Finset.mem_singleton, h53] at huC
          rcases huC with rfl | rfl
          · exact hu5 rfl
          · exact no_cycle_3 hg (hadj j) hu6 h6_adj_0
  have hpriv1 : privNbrs G D' (c (j + 5 + 3)) = {c (j + 5 + 2), c (j + 5 + 4)} := by
    rw [h53, h52, h54]
    ext r
    simp only [mem_privNbrs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1r, huniq⟩
      by_contra hnot
      push Not at hnot
      have hr_notZ : r ∉ undomSet G D := fun hrZ => h1_notAct (mem_actNbrs.mpr ⟨h1_priv, r, hrZ, h1r⟩)
      have hr_notD : r ∉ D := fun hrD => hnot.1 ((mem_privNbrs_iff hcj_D).mp h1_priv |>.2 r hrD h1r.symm)
      rw [mem_undomSet] at hr_notZ; push Not at hr_notZ
      obtain ⟨u, huD, hur⟩ := hr_notZ hr_notD
      rcases Finset.mem_union.mp huD with huR | huC
      · exact huniq u (Finset.mem_union_left _ huR) (fun h => hdisjR (j + 1) (h ▸ huR)) hur
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huC
        rcases huC with rfl | rfl
        · exact no_cycle_3 hg (hadj j) h1r hur.symm
        · exact no_cycle_4 hg (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
            hnot.2.symm h1_adj_2 h2_adj_3 hur h1r.symm
    · rintro (rfl | rfl)
      · refine ⟨(hadj j).symm, fun u hu hu1 hu0 => ?_⟩
        rcases Finset.mem_union.mp hu with huR | huC
        · exact hR_no_adj_0 u huR hu0
        · simp only [Finset.mem_insert, Finset.mem_singleton, h53] at huC
          rcases huC with rfl | rfl
          · exact (mem_undomSet.mp hcj5_Z).2 (c j) hcj_D hu0.symm
          · exact hu1 rfl
      · refine ⟨h1_adj_2, fun u hu hu1 hu2 => ?_⟩
        rcases Finset.mem_union.mp hu with huR | huC
        · exact hR_no_adj_2 u huR hu2
        · simp only [Finset.mem_insert, Finset.mem_singleton, h53] at huC
          rcases huC with rfl | rfl
          · exact no_cycle_4 hg (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
              (fun h => by have := hinj h; revert this; fin_cases j <;> decide)
              h2_adj_3 h3_adj_4 h4_adj_5.symm hu2
          · exact hu1 rfl
  exact ⟨hD'max', hZ_D'', hpriv5, hpriv1⟩

/-- Build a full RotC7 from any valid j = 0 configuration. -/
lemma rotC7_of_j0 (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {c : Fin 7 → V} {R Zrest : Finset V}
    (hinj : Function.Injective c) (hadj : ∀ i : Fin 7, G.Adj (c i) (c (i + 1)))
    (hdisjR : ∀ i : Fin 7, c i ∉ R) (hdisjZ : ∀ i : Fin 7, c i ∉ Zrest)
    (hmax0 : IsMaxDom G (R ∪ {c 0, c 3}))
    (hundom0 : undomSet G (R ∪ {c 0, c 3}) = insert (c 5) Zrest)
    (hpriv0 : privNbrs G (R ∪ {c 0, c 3}) (c 0) = {c 6, c 1})
    (hpriv3 : privNbrs G (R ∪ {c 0, c 3}) (c 3) = {c 2, c 4}) :
    Nonempty (RotC7 G) := by
  have h0 : IsMaxDom G (R ∪ {c 0, c (0 + 3)}) ∧
      undomSet G (R ∪ {c 0, c (0 + 3)}) = insert (c (0 + 5)) Zrest ∧
      privNbrs G (R ∪ {c 0, c (0 + 3)}) (c 0) = {c (0 + 6), c (0 + 1)} ∧
      privNbrs G (R ∪ {c 0, c (0 + 3)}) (c (0 + 3)) = {c (0 + 2), c (0 + 4)} :=
    ⟨hmax0, hundom0, hpriv0, hpriv3⟩
  have h5 := rotC7_step hg hwvc hinj hadj hdisjR hdisjZ h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  have h3 := rotC7_step hg hwvc hinj hadj hdisjR hdisjZ h5.1 h5.2.1 h5.2.2.1 h5.2.2.2
  have h1 := rotC7_step hg hwvc hinj hadj hdisjR hdisjZ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
  have h6 := rotC7_step hg hwvc hinj hadj hdisjR hdisjZ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have h4 := rotC7_step hg hwvc hinj hadj hdisjR hdisjZ h6.1 h6.2.1 h6.2.2.1 h6.2.2.2
  have h2 := rotC7_step hg hwvc hinj hadj hdisjR hdisjZ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
  have hall : ∀ j : Fin 7,
      IsMaxDom G (R ∪ {c j, c (j + 3)}) ∧
      undomSet G (R ∪ {c j, c (j + 3)}) = insert (c (j + 5)) Zrest ∧
      privNbrs G (R ∪ {c j, c (j + 3)}) (c j) = {c (j + 6), c (j + 1)} ∧
      privNbrs G (R ∪ {c j, c (j + 3)}) (c (j + 3)) = {c (j + 2), c (j + 4)} := by
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  exact ⟨⟨c, R, Zrest, hinj, hadj, hdisjR, hdisjZ,
    fun j => (hall j).1, fun j => (hall j).2.1, fun j => (hall j).2.2.1, fun j => (hall j).2.2.2⟩⟩

/-- From any (D, v) in D_max with |priv| = 2 and |act| = 1, construct a 7-cycle base at j = 0. -/
lemma rotC7_base_of_priv_two_act_one (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : IsMaxDom G D) {v : V} (hv : v ∈ D)
    (hpriv2 : (privNbrs G D v).card = 2) (hact1 : (actNbrs G D v).card = 1) :
    ∃ (c : Fin 7 → V) (R Zrest : Finset V),
      Function.Injective c ∧ (∀ i : Fin 7, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 7, c i ∉ R) ∧ (∀ i : Fin 7, c i ∉ Zrest) ∧
      D = R ∪ {c 0, c 3} ∧ undomSet G D = insert (c 5) Zrest ∧
      c 0 = v ∧ c 3 ∈ D ∧ c 5 ∈ undomSet G D ∧
      privNbrs G D (c 0) = {c 6, c 1} ∧ privNbrs G D (c 3) = {c 2, c 4} := by
  obtain ⟨p, hp_sing⟩ := Finset.card_eq_one.mp hact1
  have hpA : p ∈ actNbrs G D v := by rw [hp_sing]; exact Finset.mem_singleton_self p
  have hpE : p ∈ privNbrs G D v := actNbrs_subset_privNbrs hpA
  have hdiff_card : (privNbrs G D v \ actNbrs G D v).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (actNbrs_subset_privNbrs (G := G) (D := D) (v := v))
    omega
  obtain ⟨q, hq_sing⟩ := Finset.card_eq_one.mp hdiff_card
  have hq_mem : q ∈ privNbrs G D v \ actNbrs G D v := by rw [hq_sing]; exact Finset.mem_singleton_self q
  have hqE : q ∈ privNbrs G D v := (Finset.mem_sdiff.mp hq_mem).1
  have hq_notA : q ∉ actNbrs G D v := (Finset.mem_sdiff.mp hq_mem).2
  have hpq : p ≠ q := fun h => hq_notA (h ▸ hpA)
  have hpriv_v : privNbrs G D v = {p, q} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxA : x ∈ actNbrs G D v
      · left; rw [hp_sing, Finset.mem_singleton] at hxA; exact hxA
      · right; have : x ∈ privNbrs G D v \ actNbrs G D v := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
        rw [hq_sing, Finset.mem_singleton] at this; exact this
    · rintro (rfl | rfl); exact hpE; exact hqE
  obtain ⟨z, hzZ, hpz⟩ := (mem_actNbrs.mp hpA).2
  obtain ⟨_, _, hBq, _, _, _, hBcard, _, _⟩ :=
    all_k_exchange hg hwvc hD hv hqE hq_notA (fun _ => z)
      (fun u hu => by rw [hp_sing, Finset.mem_singleton] at hu; subst hu; exact hzZ)
      (fun u hu => by rw [hp_sing, Finset.mem_singleton] at hu; subst hu; exact hpz)
  obtain ⟨_, hBeq, _⟩ :=
    all_k_equal_and_unique_z hg hwvc hD hv ⟨p, hpA⟩ hq_sing (fun _ => z)
      (fun u hu => by rw [hp_sing, Finset.mem_singleton] at hu; subst hu; exact hzZ)
      (fun u hu => by rw [hp_sing, Finset.mem_singleton] at hu; subst hu; exact hpz)
  rw [hact1] at hBcard
  obtain ⟨d, hdB⟩ := Finset.card_pos.mp (by rw [hBcard]; exact Nat.one_pos)
  have hdD : d ∈ D := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).2
  have hdv : d ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).1
  obtain ⟨s, hsE, hqs, hdsing, _⟩ := hBq d hdB
  obtain ⟨hd_act_card, hd_hits_z⟩ := hBeq d hdB
  rw [hact1] at hd_act_card
  obtain ⟨t, htA, hzt⟩ := hd_hits_z z (Finset.mem_image_of_mem _ hpA)
  have htE : t ∈ privNbrs G D d := actNbrs_subset_privNbrs htA
  have ht_sing : actNbrs G D d = {t} := by
    obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp hd_act_card
    have := htA; rw [ht0, Finset.mem_singleton] at this; rw [ht0, this]
  have hs_notA : s ∉ actNbrs G D d := by
    have : s ∈ privNbrs G D d \ actNbrs G D d := by rw [hdsing]; exact Finset.mem_singleton_self s
    exact (Finset.mem_sdiff.mp this).2
  have hst : s ≠ t := fun h => hs_notA (h ▸ htA)
  have hpriv_d : privNbrs G D d = {s, t} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxA : x ∈ actNbrs G D d
      · right; rw [ht_sing, Finset.mem_singleton] at hxA; exact hxA
      · left; have : x ∈ privNbrs G D d \ actNbrs G D d := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
        rw [hdsing, Finset.mem_singleton] at this; exact this
    · rintro (rfl | rfl); exact hsE; exact htE
  let c : Fin 7 → V := ![v, q, s, d, t, z, p]
  let R : Finset V := (D.erase v).erase d
  let Zrest : Finset V := (undomSet G D).erase z
  have hv_notZ : v ≠ z := fun h => (mem_undomSet.mp hzZ).1 (h ▸ hv)
  have hd_notZ : d ≠ z := fun h => (mem_undomSet.mp hzZ).1 (h ▸ hdD)
  have hq_notD : q ∉ D := privNbrs_not_mem hD.1.1 hv hqE
  have hp_notD : p ∉ D := privNbrs_not_mem hD.1.1 hv hpE
  have hs_notD : s ∉ D := privNbrs_not_mem hD.1.1 hdD hsE
  have ht_notD : t ∉ D := privNbrs_not_mem hD.1.1 hdD htE
  have hq_notZ : q ≠ z := fun h => (mem_undomSet.mp hzZ).2 v hv (h ▸ (mem_privNbrs.mp hqE).1)
  have hp_notZ : p ≠ z := fun h => (mem_undomSet.mp hzZ).2 v hv (h ▸ (mem_privNbrs.mp hpE).1)
  have hs_notZ : s ≠ z := fun h => (mem_undomSet.mp hzZ).2 d hdD (h ▸ (mem_privNbrs.mp hsE).1)
  have ht_notZ : t ≠ z := fun h => (mem_undomSet.mp hzZ).2 d hdD (h ▸ (mem_privNbrs.mp htE).1)
  have hdisj_vd := privNbrs_disjoint (G := G) (D := D) hv hdv.symm
  have hqs_ne : q ≠ s := fun h => Finset.disjoint_left.mp hdisj_vd hqE (h ▸ hsE)
  have hqt_ne : q ≠ t := fun h => Finset.disjoint_left.mp hdisj_vd hqE (h ▸ htE)
  have hps_ne : p ≠ s := fun h => Finset.disjoint_left.mp hdisj_vd hpE (h ▸ hsE)
  have hpt_ne : p ≠ t := fun h => Finset.disjoint_left.mp hdisj_vd hpE (h ▸ htE)
  have hne_vq : v ≠ q := fun h => hq_notD (h ▸ hv)
  have hne_vs : v ≠ s := fun h => hs_notD (h ▸ hv)
  have hne_vt : v ≠ t := fun h => ht_notD (h ▸ hv)
  have hne_vp : v ≠ p := fun h => hp_notD (h ▸ hv)
  have hne_dq : d ≠ q := fun h => hq_notD (h ▸ hdD)
  have hne_ds : d ≠ s := fun h => hs_notD (h ▸ hdD)
  have hne_dt : d ≠ t := fun h => ht_notD (h ▸ hdD)
  have hne_dp : d ≠ p := fun h => hp_notD (h ▸ hdD)
  have hne_vd : v ≠ d := hdv.symm
  have hne_qp : q ≠ p := hpq.symm
  have hinj : Function.Injective c := by
    have hnd : [v, q, s, d, t, z, p].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨hne_vq, hne_vs, hne_vd, hne_vt, hv_notZ, hne_vp⟩,
        ⟨hqs_ne, hne_dq.symm, hqt_ne, hq_notZ, hne_qp⟩,
        ⟨hne_ds.symm, hst, hs_notZ, hps_ne.symm⟩,
        ⟨hne_dt, hd_notZ, hne_dp⟩,
        ⟨ht_notZ, hpt_ne.symm⟩, hp_notZ.symm⟩
    intro i j hij
    have hget : ∀ k : Fin 7, [v, q, s, d, t, z, p][k.val] = c k := fun k => by fin_cases k <;> rfl
    have hval : i.val = j.val := (List.Nodup.getElem_inj_iff hnd).mp (by
      rw [hget i, hget j]; exact hij)
    exact Fin.ext hval
  have hadj : ∀ i : Fin 7, G.Adj (c i) (c (i + 1)) := by
    intro i
    fin_cases i
    · exact (mem_privNbrs.mp hqE).1
    · exact hqs
    · exact (mem_privNbrs.mp hsE).1.symm
    · exact (mem_privNbrs.mp htE).1
    · exact hzt.symm
    · exact hpz.symm
    · exact (mem_privNbrs.mp hpE).1.symm
  have hdisjR : ∀ i : Fin 7, c i ∉ R := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    fin_cases i <;> simp only [c] at hi
    · exact hi.2.1 rfl
    · exact hq_notD hi.2.2
    · exact hs_notD hi.2.2
    · exact hi.1 rfl
    · exact ht_notD hi.2.2
    · exact (mem_undomSet.mp hzZ).1 hi.2.2
    · exact hp_notD hi.2.2
  have hdisjZ : ∀ i : Fin 7, c i ∉ Zrest := by
    intro i hi
    rw [Finset.mem_erase] at hi
    fin_cases i <;> simp only [c] at hi
    · exact (mem_undomSet.mp hi.2).1 hv
    · exact (mem_undomSet.mp hi.2).2 v hv (mem_privNbrs.mp hqE).1
    · exact (mem_undomSet.mp hi.2).2 d hdD (mem_privNbrs.mp hsE).1
    · exact (mem_undomSet.mp hi.2).1 hdD
    · exact (mem_undomSet.mp hi.2).2 d hdD (mem_privNbrs.mp htE).1
    · exact hi.1 rfl
    · exact (mem_undomSet.mp hi.2).2 v hv (mem_privNbrs.mp hpE).1
  have hD_eq : D = R ∪ {c 0, c 3} := by
    ext x
    simp only [R, c, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Matrix.cons_val_zero, Matrix.cons_val]
    constructor
    · intro hx; by_cases h1 : x = v; exact Or.inr (Or.inl h1)
      by_cases h2 : x = d; exact Or.inr (Or.inr h2)
      exact Or.inl ⟨h2, h1, hx⟩
    · rintro (⟨_, _, hx⟩ | rfl | rfl); exact hx; exact hv; exact hdD
  have hZ_eq : undomSet G D = insert (c 5) Zrest := by
    simpa [c, Zrest] using (Finset.insert_erase hzZ).symm
  exact ⟨c, R, Zrest, hinj, hadj, hdisjR, hdisjZ, hD_eq, hZ_eq, rfl, hdD, hzZ, hpriv_v, hpriv_d⟩

lemma exists_rotC7 (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree) (hwvc : IsWellVeCovered G)
    (hZne : ∀ D : Finset V, IsMaxDom G D → (undomSet G D).Nonempty) :
    Nonempty (RotC7 G) := by
  obtain ⟨D, hD, v, hv, hpriv2, hact1⟩ := exists_priv_two_act_one hg hdeg hwvc hZne
  obtain ⟨c, R, Zrest, hinj, hadj, hdisjR, hdisjZ, hD_eq, hZ_eq, _, _, _, hpriv0, hpriv3⟩ :=
    rotC7_base_of_priv_two_act_one hg hwvc hD hv hpriv2 hact1
  rw [hD_eq] at hD hZ_eq hpriv0 hpriv3
  exact rotC7_of_j0 hg hwvc hinj hadj hdisjR hdisjZ hD hZ_eq hpriv0 hpriv3

/-! ### Tuples of disjoint rotating 7-cycles and Case II escape -/

def tupleCset {t : ℕ} (c : Fin t → Fin 7 → V) (j : Fin t → Fin 7) : Finset V :=
  Finset.univ.biUnion (fun a => ({c a (j a), c a (j a + 3)} : Finset V))

def tupleZcyc {t : ℕ} (c : Fin t → Fin 7 → V) (j : Fin t → Fin 7) : Finset V :=
  Finset.univ.image (fun a => c a (j a + 5))

def tupleW (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (c : Fin t → Fin 7 → V)
    (a : Fin t) (i : Fin 7) : Finset V :=
  G.neighborFinset (c a i) \ Finset.univ.image (c a)

def actRest (G : SimpleGraph V) [DecidableRel G.Adj] (R Z : Finset V) (u : V) : Finset V :=
  (privNbrs G R u).filter (fun p => ∃ z ∈ Z, G.Adj p z)

/-- A valid tuple of t pairwise vertex-disjoint independently rotating 7-cycles. -/
structure RotC7Tuple (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) where
  c : Fin t → Fin 7 → V
  R : Finset V
  Zrest : Finset V
  inj : ∀ a : Fin t, Function.Injective (c a)
  disj_cc : ∀ a b : Fin t, a ≠ b → ∀ i k : Fin 7, c a i ≠ c b k
  adj : ∀ a : Fin t, ∀ i : Fin 7, G.Adj (c a i) (c a (i + 1))
  disj_R : ∀ a : Fin t, ∀ i : Fin 7, c a i ∉ R
  disj_Z : ∀ a : Fin t, ∀ i : Fin 7, c a i ∉ Zrest
  rot_max : ∀ j : Fin t → Fin 7, IsMaxDom G (R ∪ tupleCset c j)
  rot_undom : ∀ j : Fin t → Fin 7, undomSet G (R ∪ tupleCset c j) = Zrest ∪ tupleZcyc c j
  rot_priv0 : ∀ j : Fin t → Fin 7, ∀ a : Fin t,
    privNbrs G (R ∪ tupleCset c j) (c a (j a)) = {c a (j a + 6), c a (j a + 1)}
  rot_priv3 : ∀ j : Fin t → Fin 7, ∀ a : Fin t,
    privNbrs G (R ∪ tupleCset c j) (c a (j a + 3)) = {c a (j a + 2), c a (j a + 4)}

/-- Validity of (R', Z') as a complement to the fixed cycles T.c (the family R*). -/
def IsRstar {t : ℕ} (T : RotC7Tuple G t) (R' Z' : Finset V) : Prop :=
  (∀ a i, T.c a i ∉ R') ∧
  (∀ a i, T.c a i ∉ Z') ∧
  (∀ j : Fin t → Fin 7, IsMaxDom G (R' ∪ tupleCset T.c j)) ∧
  (∀ j : Fin t → Fin 7, undomSet G (R' ∪ tupleCset T.c j) = Z' ∪ tupleZcyc T.c j) ∧
  (∀ j : Fin t → Fin 7, ∀ a : Fin t,
    privNbrs G (R' ∪ tupleCset T.c j) (T.c a (j a)) = {T.c a (j a + 6), T.c a (j a + 1)}) ∧
  (∀ j : Fin t → Fin 7, ∀ a : Fin t,
    privNbrs G (R' ∪ tupleCset T.c j) (T.c a (j a + 3)) = {T.c a (j a + 2), T.c a (j a + 4)})

lemma RotC7Tuple.self_isRstar {t : ℕ} (T : RotC7Tuple G t) : IsRstar T T.R T.Zrest :=
  ⟨T.disj_R, T.disj_Z, T.rot_max, T.rot_undom, T.rot_priv0, T.rot_priv3⟩

lemma rotC7Tuple_card_le {t : ℕ} (T : RotC7Tuple G t) : t ≤ Fintype.card V := by
  have hinj : Function.Injective (fun a : Fin t => T.c a 0) := by
    intro a b h; by_contra hab; exact T.disj_cc a b hab 0 0 h
  simpa using Fintype.card_le_of_injective _ hinj

lemma rotC7Tuple_of_rotC7 (C : RotC7 G) : Nonempty (RotC7Tuple G 1) := by
  have hc1 : ∀ j : Fin 1 → Fin 7, tupleCset (fun _ : Fin 1 => C.c) j = {C.c (j 0), C.c (j 0 + 3)} := fun j => by
    ext x; simp [tupleCset]
  have hz1 : ∀ j : Fin 1 → Fin 7, tupleZcyc (fun _ : Fin 1 => C.c) j = {C.c (j 0 + 5)} := fun j => by
    ext x; simp [tupleZcyc]
  refine ⟨⟨fun _ => C.c, C.R, C.Zrest, fun _ => C.inj,
    fun a b hab => absurd (Subsingleton.elim a b) hab,
    fun _ => C.adj, fun _ => C.disj_R, fun _ => C.disj_Z, ?_, ?_, ?_, ?_⟩⟩
  · intro j; rw [hc1 j]; exact C.rot_max (j 0)
  · intro j; rw [hc1 j, hz1 j, C.rot_undom (j 0)]; ext x; simp [or_comm]
  · intro j a; have ha : a = 0 := Subsingleton.elim a 0; subst ha; rw [hc1 j]; exact C.rot_priv0 (j 0)
  · intro j a; have ha : a = 0 := Subsingleton.elim a 0; subst ha; rw [hc1 j]; exact C.rot_priv3 (j 0)

lemma isRstar_c_not_adj_R {t : ℕ} {T : RotC7Tuple G t} {R' Z' : Finset V}
    (hR : IsRstar T R' Z') (a : Fin t) (i : Fin 7) {r : V} (hr : r ∈ R') :
    ¬ G.Adj r (T.c a i) := by
  let j : Fin t → Fin 7 := fun _ => i + 2
  have hcZ : T.c a i ∈ undomSet G (R' ∪ tupleCset T.c j) := by
    rw [hR.2.2.2.1 j]
    apply Finset.mem_union_right
    have h25 : (i + 2 : Fin 7) + 5 = i := by fin_cases i <;> decide
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [j, h25]⟩
  exact (mem_undomSet.mp hcZ).2 r (Finset.mem_union_left _ hr)

lemma isRstar_c_not_adj_Z {t : ℕ} {T : RotC7Tuple G t} {R' Z' : Finset V}
    (hR : IsRstar T R' Z') (a : Fin t) (i : Fin 7) {z : V} (hz : z ∈ Z') :
    ¬ G.Adj (T.c a i) z := by
  let j : Fin t → Fin 7 := fun _ => i + 2
  have hcZ : T.c a i ∈ undomSet G (R' ∪ tupleCset T.c j) := by
    rw [hR.2.2.2.1 j]
    apply Finset.mem_union_right
    have h25 : (i + 2 : Fin 7) + 5 = i := by fin_cases i <;> decide
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [j, h25]⟩
  have hzZ : z ∈ undomSet G (R' ∪ tupleCset T.c j) := by
    rw [hR.2.2.2.1 j]; exact Finset.mem_union_left _ hz
  have hne : T.c a i ≠ z := fun h => hR.2.1 a i (h ▸ hz)
  exact (isVeDominating_iff_undom_indep.mp (hR.2.2.1 j).1.2.1) hcZ hzZ hne

lemma isRstar_c_not_adj_c_ne {t : ℕ} {T : RotC7Tuple G t} {R' Z' : Finset V}
    (hR : IsRstar T R' Z') {a b : Fin t} (hab : a ≠ b) (i k : Fin 7) :
    ¬ G.Adj (T.c a i) (T.c b k) := by
  let j : Fin t → Fin 7 := fun x => if x = a then i + 2 else k
  have hcZ : T.c a i ∈ undomSet G (R' ∪ tupleCset T.c j) := by
    rw [hR.2.2.2.1 j]
    apply Finset.mem_union_right
    have h25 : (i + 2 : Fin 7) + 5 = i := by fin_cases i <;> decide
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [j, h25]⟩
  have hbk_D : T.c b k ∈ R' ∪ tupleCset T.c j := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, by simp [j, hab.symm]⟩
  exact fun hadj => (mem_undomSet.mp hcZ).2 (T.c b k) hbk_D hadj.symm

lemma tupleW_nonempty (hdeg : 3 ≤ G.minDegree) {t : ℕ} (T : RotC7Tuple G t)
    (a : Fin t) (i : Fin 7) (hg : (7 : ℕ∞) ≤ G.egirth) :
    (tupleW G T.c a i).Nonempty := by
  have hsub : (G.neighborFinset (T.c a i) ∩ Finset.univ.image (T.c a)) ⊆ {T.c a (i + 1), T.c a (i + 6)} := by
    intro w hw
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image] at hw
    rcases hw.2 with ⟨m, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hd : m - i = 0 ∨ m - i = 1 ∨ m - i = 2 ∨ m - i = 3 ∨ m - i = 4 ∨ m - i = 5 ∨ m - i = 6 := by
      generalize m - i = x; fin_cases x <;> simp
    have hm : m = i + (m - i) := (by rw [add_comm, sub_add_cancel] : i + (m - i) = m).symm
    rcases hd with h | h | h | h | h | h | h
    · exfalso; rw [hm, h, add_zero] at hw; exact G.loopless.irrefl _ hw.1
    · left; rw [hm, h]
    · exfalso; rw [hm, h] at hw
      have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
      exact no_cycle_3 hg (T.adj a i) (h12 ▸ T.adj a (i + 1)) hw.1.symm
    · exfalso; rw [hm, h] at hw
      have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
      have h23 : (i + 2 : Fin 7) + 1 = i + 3 := by fin_cases i <;> decide
      exact no_cycle_4 hg
        (fun h' => by have := T.inj a h'; revert this; fin_cases i <;> decide)
        (fun h' => by have := T.inj a h'; revert this; fin_cases i <;> decide)
        (T.adj a i) (h12 ▸ T.adj a (i + 1)) (h23 ▸ T.adj a (i + 2)) hw.1.symm
    · exfalso; rw [hm, h] at hw
      have h45 : (i + 4 : Fin 7) + 1 = i + 5 := by fin_cases i <;> decide
      have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
      have h60 : (i + 6 : Fin 7) + 1 = i := by fin_cases i <;> decide
      exact no_cycle_4 hg
        (fun h' => by have := T.inj a h'; revert this; fin_cases i <;> decide)
        (fun h' => by have := T.inj a h'; revert this; fin_cases i <;> decide)
        hw.1 (h45 ▸ T.adj a (i + 4)) (h56 ▸ T.adj a (i + 5)) (fin7_adj_prev (T.adj a) i)
    · exfalso; rw [hm, h] at hw
      have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
      exact no_cycle_3 hg hw.1 (h56 ▸ T.adj a (i + 5)) (fin7_adj_prev (T.adj a) i)
    · right; rw [hm, h]
  have hcard_inter : (G.neighborFinset (T.c a i) ∩ Finset.univ.image (T.c a)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (by
      have := Finset.card_insert_le (T.c a (i + 1)) ({T.c a (i + 6)} : Finset V); simp at this; omega)
  have hdeg_i : 3 ≤ (G.neighborFinset (T.c a i)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree _)
  have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset (T.c a i)) (Finset.univ.image (T.c a))
  exact Finset.card_pos.mp (by change 0 < (G.neighborFinset (T.c a i) \ Finset.univ.image (T.c a)).card; omega)

lemma tupleW_avoid_j (hg : (7 : ℕ∞) ≤ G.egirth) {t : ℕ} {T : RotC7Tuple G t} {R' Z' : Finset V}
    (hR : IsRstar T R' Z') {a : Fin t} {i : Fin 7} {w : V} (hw : w ∈ tupleW G T.c a i) :
    ∃ j : Fin t → Fin 7, j a = i + 2 ∧
      w ∉ R' ∪ tupleCset T.c j ∧
      (∀ b : Fin t, ¬ G.Adj (T.c b (j b)) w ∧ ¬ G.Adj (T.c b (j b + 3)) w) ∧
      ((R' ∪ tupleCset T.c j).filter (fun d => G.Adj d w) = R'.filter (fun r => G.Adj r w)) ∧
      (R'.filter (fun r => G.Adj r w)).Nonempty := by
  classical
  have haw : G.Adj (T.c a i) w := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1
  have hw_not_ca : ∀ m : Fin 7, w ≠ T.c a m := fun m hm =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm.symm⟩)
  have hw_not_cb : ∀ b : Fin t, ∀ m : Fin 7, w ≠ T.c b m := by
    intro b m hm
    by_cases hba : b = a
    · subst hba; exact hw_not_ca m hm
    · exact isRstar_c_not_adj_c_ne hR (Ne.symm hba) i m (hm ▸ haw)
  have hw_not_R' : w ∉ R' := fun hr => isRstar_c_not_adj_R hR a i hr haw.symm
  let j : Fin t → Fin 7 := fun b =>
    if b = a then i + 2
    else if h : ∃ r : Fin 7, G.Adj (T.c b r) w then Classical.choose h + 2 else 0
  have hja : j a = i + 2 := by simp [j]
  have hno_c_adj : ∀ b : Fin t, ¬ G.Adj (T.c b (j b)) w ∧ ¬ G.Adj (T.c b (j b + 3)) w := by
    intro b
    have h4step : ∀ r : Fin 7, G.Adj (T.c b r) w →
        ¬ G.Adj (T.c b (r + 2)) w ∧ ¬ G.Adj (T.c b (r + 2 + 3)) w := by
      intro r hrw
      constructor
      · intro h2w
        have h12 : (r + 1 : Fin 7) + 1 = r + 2 := by fin_cases r <;> decide
        exact no_cycle_4 hg
          (fun h => by have := T.inj b h; revert this; fin_cases r <;> decide)
          (hw_not_cb b (r + 1)).symm
          (T.adj b r) (h12 ▸ T.adj b (r + 1)) h2w hrw.symm
      · intro h5w
        have h23 : (r + 2 : Fin 7) + 3 = r + 5 := by fin_cases r <;> decide
        rw [h23] at h5w
        have h56 : (r + 5 : Fin 7) + 1 = r + 6 := by fin_cases r <;> decide
        exact no_cycle_4 hg
          (fun h => by have := T.inj b h; revert this; fin_cases r <;> decide)
          (hw_not_cb b (r + 6))
          hrw h5w.symm (h56 ▸ T.adj b (r + 5)) (fin7_adj_prev (T.adj b) r)
    by_cases hba : b = a
    · have hjb : j b = i + 2 := by rw [hba, hja]
      rw [hjb]
      exact h4step i (hba.symm ▸ haw)
    · simp only [j, if_neg hba]
      split_ifs with hex
      · exact h4step (Classical.choose hex) (Classical.choose_spec hex)
      · push Not at hex; exact ⟨hex 0, hex (0 + 3)⟩
  have hw_not_D : w ∉ R' ∪ tupleCset T.c j := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hw_not_R' h1
    · rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb
      · exact hw_not_cb b (j b) hb
      · exact hw_not_cb b (j b + 3) hb
  have hfilt : (R' ∪ tupleCset T.c j).filter (fun d => G.Adj d w) = R'.filter (fun r => G.Adj r w) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hdR | hdC, hdw⟩
      · exact ⟨hdR, hdw⟩
      · exfalso
        rcases Finset.mem_biUnion.mp hdC with ⟨b, _, hb⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact (hno_c_adj b).1 hdw
        · exact (hno_c_adj b).2 hdw
    · rintro ⟨hdR, hdw⟩; exact ⟨Or.inl hdR, hdw⟩
  have hne : (R'.filter (fun r => G.Adj r w)).Nonempty := by
    rw [← hfilt]
    have hw_notZ : w ∉ undomSet G (R' ∪ tupleCset T.c j) := by
      intro hwZ
      have hcZ : T.c a i ∈ undomSet G (R' ∪ tupleCset T.c j) := by
        rw [hR.2.2.2.1 j]; apply Finset.mem_union_right
        have h25 : (i + 2 : Fin 7) + 5 = i := by fin_cases i <;> decide
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [hja, h25]⟩
      exact (isVeDominating_iff_undom_indep.mp (hR.2.2.1 j).1.2.1) hcZ hwZ (G.ne_of_adj haw) haw
    rw [mem_undomSet] at hw_notZ; push Not at hw_notZ
    obtain ⟨d, hdD, hdw⟩ := hw_notZ hw_not_D
    exact ⟨d, Finset.mem_filter.mpr ⟨hdD, hdw⟩⟩
  exact ⟨j, hja, hw_not_D, hno_c_adj, hfilt, hne⟩

/-- Case II helper 1: privNbrs and actNbrs for u in R' are independent of j. -/
lemma caseII_priv_indep {t : ℕ} (T : RotC7Tuple G t)
    (hCaseII : ∀ R' Z', IsRstar T R' Z' → ∀ a : Fin t, ∀ i : Fin 7,
      ∀ w ∈ tupleW G T.c a i, 2 ≤ (R'.filter (fun r => G.Adj r w)).card)
    {R' Z' : Finset V} (hR : IsRstar T R' Z') (j : Fin t → Fin 7) {u : V} (hu : u ∈ R') :
    privNbrs G (R' ∪ tupleCset T.c j) u = privNbrs G R' u ∧
    actNbrs G (R' ∪ tupleCset T.c j) u = actRest G R' Z' u := by
  classical
  have hno_W : ∀ p ∈ privNbrs G R' u, ∀ a : Fin t, ∀ i : Fin 7, ¬ G.Adj (T.c a i) p := by
    intro p hp a i hcp
    have hp_not_ca : ∀ m : Fin 7, p ≠ T.c a m := fun m hm =>
      isRstar_c_not_adj_R hR a m hu (hm ▸ (mem_privNbrs.mp hp).1)
    have hpW : p ∈ tupleW G T.c a i := Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hcp, fun h => by
        rcases Finset.mem_image.mp h with ⟨m, _, hm⟩; exact hp_not_ca m hm.symm⟩
    have hge2 := hCaseII R' Z' hR a i p hpW
    obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp hge2
    rw [Finset.mem_filter] at hr₁ hr₂
    have heq1 : r₁ = u := (mem_privNbrs_iff hu).mp hp |>.2 r₁ hr₁.1 hr₁.2
    have heq2 : r₂ = u := (mem_privNbrs_iff hu).mp hp |>.2 r₂ hr₂.1 hr₂.2
    exact h12 (heq1.trans heq2.symm)
  have hpeq : privNbrs G (R' ∪ tupleCset T.c j) u = privNbrs G R' u := by
    ext p
    simp only [mem_privNbrs]
    constructor
    · rintro ⟨hup, huniq⟩
      exact ⟨hup, fun r hr hru hrp => huniq r (Finset.mem_union_left _ hr) hru hrp⟩
    · rintro ⟨hup, huniq⟩
      refine ⟨hup, fun d hd hdu hdp => ?_⟩
      rcases Finset.mem_union.mp hd with hdR | hdC
      · exact huniq d hdR hdu hdp
      · rcases Finset.mem_biUnion.mp hdC with ⟨a, _, ha⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hno_W p (mem_privNbrs.mpr ⟨hup, huniq⟩) a (j a) hdp
        · exact hno_W p (mem_privNbrs.mpr ⟨hup, huniq⟩) a (j a + 3) hdp
  have haeq : actNbrs G (R' ∪ tupleCset T.c j) u = actRest G R' Z' u := by
    ext p
    simp only [mem_actNbrs, actRest, Finset.mem_filter, hpeq, hR.2.2.2.1 j]
    constructor
    · rintro ⟨hp, z, hz, hpz⟩
      rcases Finset.mem_union.mp hz with hzZ | hzC
      · exact ⟨hp, z, hzZ, hpz⟩
      · rcases Finset.mem_image.mp hzC with ⟨a, _, rfl⟩
        exact absurd hpz.symm (hno_W p hp a (j a + 5))
    · rintro ⟨hp, z, hzZ, hpz⟩
      exact ⟨hp, z, Finset.mem_union_left _ hzZ, hpz⟩
  exact ⟨hpeq, haeq⟩

/-- Case II helper 2: Step-1 singleton swap inside R' preserves IsRstar. -/
lemma caseII_step1_Rstar (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {t : ℕ} (T : RotC7Tuple G t)
    (hCaseII : ∀ R' Z', IsRstar T R' Z' → ∀ a : Fin t, ∀ i : Fin 7,
      ∀ w ∈ tupleW G T.c a i, 2 ≤ (R'.filter (fun r => G.Adj r w)).card)
    {R' Z' : Finset V} (hR : IsRstar T R' Z') {u : V} (hu : u ∈ R') {p : V}
    (hpriv : privNbrs G R' u = {p}) :
    IsRstar T (insert p (R'.erase u)) Z' := by
  classical
  have hpriv_indep : ∀ {R'' Z''}, IsRstar T R'' Z'' → ∀ j : Fin t → Fin 7, ∀ u' ∈ R'',
      privNbrs G (R'' ∪ tupleCset T.c j) u' = privNbrs G R'' u' ∧
      actNbrs G (R'' ∪ tupleCset T.c j) u' = actRest G R'' Z'' u' :=
    fun hR'' j _ hu' => caseII_priv_indep T hCaseII hR'' j hu'
  have hp_not_c : ∀ a i, T.c a i ≠ p := fun a i h =>
    isRstar_c_not_adj_R hR a i hu (h ▸ (mem_privNbrs.mp (by rw [hpriv]; exact Finset.mem_singleton_self p)).1)
  have hD_eq : ∀ j : Fin t → Fin 7,
      insert p (R'.erase u) ∪ tupleCset T.c j = insert p ((R' ∪ tupleCset T.c j).erase u) := by
    intro j
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨hxu, hxR⟩) | hxC)
      · exact Or.inl rfl
      · exact Or.inr ⟨hxu, Or.inl hxR⟩
      · refine Or.inr ⟨fun h => ?_, Or.inr hxC⟩
        rcases Finset.mem_biUnion.mp hxC with ⟨a, _, ha⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hR.1 a (j a) (h ▸ hu)
        · exact hR.1 a (j a + 3) (h ▸ hu)
    · rintro (rfl | ⟨hxu, hxR | hxC⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hxu, hxR⟩)
      · exact Or.inr hxC
  have hstep_j : ∀ j : Fin t → Fin 7,
      IsMaxDom G (insert p (R'.erase u) ∪ tupleCset T.c j) ∧
      undomSet G (insert p (R'.erase u) ∪ tupleCset T.c j) = Z' ∪ tupleZcyc T.c j := by
    intro j
    have hpj : privNbrs G (R' ∪ tupleCset T.c j) u = {p} := by
      rw [(hpriv_indep hR j u hu).1, hpriv]
    have hs := step1_singleton_swap hg hwvc (hR.2.2.1 j) (Finset.mem_union_left _ hu) hpj
    rw [hD_eq j]
    exact ⟨hs.1, by rw [hs.2.2.1, hR.2.2.2.1 j]⟩
  have hpriv_c : ∀ j : Fin t → Fin 7, ∀ a : Fin t, ∀ k : Fin 7,
      k = j a ∨ k = j a + 3 →
      privNbrs G (insert p (R'.erase u) ∪ tupleCset T.c j) (T.c a k) = {T.c a (k + 6), T.c a (k + 1)} := by
    intro j a k hk
    have hbase : privNbrs G (R' ∪ tupleCset T.c j) (T.c a k) = {T.c a (k + 6), T.c a (k + 1)} := by
      rcases hk with rfl | rfl
      · exact hR.2.2.2.2.1 j a
      · have h36 : j a + 3 + 6 = j a + 2 := by generalize j a = x; fin_cases x <;> decide
        have h31 : j a + 3 + 1 = j a + 4 := by generalize j a = x; fin_cases x <;> decide
        rw [h36, h31]; exact hR.2.2.2.2.2 j a
    have hp_no_c : ∀ m : Fin 7, ¬ G.Adj p (T.c a m) := fun m hpm => by
      have hpmW : p ∈ tupleW G T.c a m := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hpm.symm, fun h => by
          rcases Finset.mem_image.mp h with ⟨r, _, hr⟩; exact hp_not_c a r hr⟩
      have hge2 := hCaseII R' Z' hR a m p hpmW
      obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp hge2
      rw [Finset.mem_filter] at hr₁ hr₂
      have hpE : p ∈ privNbrs G R' u := by rw [hpriv]; exact Finset.mem_singleton_self p
      exact h12 (((mem_privNbrs_iff hu).mp hpE).2 r₁ hr₁.1 hr₁.2 |>.trans
        (((mem_privNbrs_iff hu).mp hpE).2 r₂ hr₂.1 hr₂.2).symm)
    ext x
    rw [← hbase]
    simp only [mem_privNbrs]
    constructor
    · rintro ⟨hcx, huniq⟩
      refine ⟨hcx, fun d hd hdc hdx => ?_⟩
      rcases Finset.mem_union.mp hd with hdR | hdC
      · by_cases hdu : d = u
        · subst hdu
          -- x in tupleW G T.c a k has >= 2 neighbors in R', so another r != u in R'.erase u!
          have hx_not_ca : ∀ m : Fin 7, x ≠ T.c a m := fun m hm =>
            isRstar_c_not_adj_R hR a m hdR (hm ▸ hdx)
          have hxW : x ∈ tupleW G T.c a k := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hcx, fun h => by
              rcases Finset.mem_image.mp h with ⟨m, _, hm⟩; exact hx_not_ca m hm.symm⟩
          have hge2 := hCaseII R' Z' hR a k x hxW
          obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp hge2
          rw [Finset.mem_filter] at hr₁ hr₂
          by_cases h1 : r₁ = d
          · have h2 : r₂ ≠ d := fun h => h12 (h1.trans h.symm)
            exact huniq r₂ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, hr₂.1⟩)))
              (fun h => hR.1 a k (h ▸ hr₂.1)) hr₂.2
          · exact huniq r₁ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1, hr₁.1⟩)))
              (fun h => hR.1 a k (h ▸ hr₁.1)) hr₁.2
        · exact huniq d (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdu, hdR⟩))) hdc hdx
      · exact huniq d (Finset.mem_union_right _ hdC) hdc hdx
    · rintro ⟨hcx, huniq⟩
      have hx_c : x = T.c a (k + 6) ∨ x = T.c a (k + 1) := by
        have : x ∈ privNbrs G (R' ∪ tupleCset T.c j) (T.c a k) := mem_privNbrs.mpr ⟨hcx, huniq⟩
        rw [hbase] at this; simpa using this
      refine ⟨hcx, fun d hd hdc hdx => ?_⟩
      rcases Finset.mem_union.mp hd with hdR | hdC
      · rcases Finset.mem_insert.mp hdR with rfl | hdE
        · rcases hx_c with rfl | rfl
          · exact hp_no_c (k + 6) hdx
          · exact hp_no_c (k + 1) hdx
        · exact huniq d (Finset.mem_union_left _ (Finset.mem_erase.mp hdE).2) hdc hdx
      · exact huniq d (Finset.mem_union_right _ hdC) hdc hdx
  refine ⟨fun a i hi => ?_, hR.2.1, fun j => (hstep_j j).1, fun j => (hstep_j j).2,
    fun j a => hpriv_c j a (j a) (Or.inl rfl), fun j a => ?_⟩
  · rcases Finset.mem_insert.mp hi with h | h
    · exact hp_not_c a i h
    · exact hR.1 a i (Finset.mem_erase.mp h).2
  · have h := hpriv_c j a (j a + 3) (Or.inr rfl)
    have h36 : j a + 3 + 6 = j a + 2 := by generalize j a = x; fin_cases x <;> decide
    have h31 : j a + 3 + 1 = j a + 4 := by generalize j a = x; fin_cases x <;> decide
    rwa [h36, h31] at h
/-- Case II helper 3: All-k exchange (when |priv \ act| = 1) inside R' preserves IsRstar. -/
lemma caseII_allk_Rstar (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    {t : ℕ} (T : RotC7Tuple G t)
    (hCaseII : ∀ R' Z', IsRstar T R' Z' → ∀ a : Fin t, ∀ i : Fin 7,
      ∀ w ∈ tupleW G T.c a i, 2 ≤ (R'.filter (fun r => G.Adj r w)).card)
    {R' Z' : Finset V} (hR : IsRstar T R' Z') {u : V} (hu : u ∈ R') {q : V}
    (hdiff : privNbrs G R' u \ actRest G R' Z' u = {q})
    (z_wit : V → V) (hzZ : ∀ p ∈ actRest G R' Z' u, z_wit p ∈ Z')
    (hzA : ∀ p ∈ actRest G R' Z' u, G.Adj p (z_wit p)) :
    let Zset := (actRest G R' Z' u).image z_wit
    let X := insert q Zset
    let B := (R'.erase u).filter (fun d => ∀ x ∈ privNbrs G R' d, x ∈ X ∨ ∃ y ∈ X, G.Adj y x)
    IsRstar T ((R' \ insert u B) ∪ X) (B ∪ (Z' \ Zset)) ∧
    (∀ j : Fin t → Fin 7,
      ((R' ∪ tupleCset T.c j).erase u).filter
        (fun d => ∀ x ∈ privNbrs G (R' ∪ tupleCset T.c j) d, x ∈ X ∨ ∃ y ∈ X, G.Adj y x) = B) := by
  classical
  have hpriv_indep : ∀ {R'' Z''}, IsRstar T R'' Z'' → ∀ j : Fin t → Fin 7, ∀ u' ∈ R'',
      privNbrs G (R'' ∪ tupleCset T.c j) u' = privNbrs G R'' u' ∧
      actNbrs G (R'' ∪ tupleCset T.c j) u' = actRest G R'' Z'' u' :=
    fun hR'' j _ hu' => caseII_priv_indep T hCaseII hR'' j hu'
  intro Zset X B
  have hq_mem : q ∈ privNbrs G R' u \ actRest G R' Z' u := by rw [hdiff]; exact Finset.mem_singleton_self q
  have hqE : q ∈ privNbrs G R' u := (Finset.mem_sdiff.mp hq_mem).1
  have hq_notA : q ∉ actRest G R' Z' u := (Finset.mem_sdiff.mp hq_mem).2
  have hZset_sub : Zset ⊆ Z' := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩; exact hzZ p hp
  have hX_no_c_mem : ∀ a i, T.c a i ∉ X := fun a i h => by
    rcases Finset.mem_insert.mp h with heq | hZ
    · exact isRstar_c_not_adj_R hR a i hu (heq ▸ (mem_privNbrs.mp hqE).1)
    · exact hR.2.1 a i (hZset_sub hZ)
  have hX_no_c_adj : ∀ a i, ∀ x ∈ X, ¬ G.Adj x (T.c a i) := by
    intro a i x hx hxc
    rcases Finset.mem_insert.mp hx with rfl | hxZ
    · have hq_not_ca : ∀ m : Fin 7, x ≠ T.c a m := fun m hm =>
        isRstar_c_not_adj_R hR a m hu (hm ▸ (mem_privNbrs.mp hqE).1)
      have hqW : x ∈ tupleW G T.c a i := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hxc.symm, fun h => by
          rcases Finset.mem_image.mp h with ⟨m, _, hm⟩; exact hq_not_ca m hm.symm⟩
      have hge2 := hCaseII R' Z' hR a i x hqW
      obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp hge2
      rw [Finset.mem_filter] at hr₁ hr₂
      exact h12 (((mem_privNbrs_iff hu).mp hqE).2 r₁ hr₁.1 hr₁.2 |>.trans
        (((mem_privNbrs_iff hu).mp hqE).2 r₂ hr₂.1 hr₂.2).symm)
    · exact isRstar_c_not_adj_Z hR a i (hZset_sub hxZ) hxc.symm
  have hBj_eq : ∀ j : Fin t → Fin 7,
      ((R' ∪ tupleCset T.c j).erase u).filter
        (fun d => ∀ x ∈ privNbrs G (R' ∪ tupleCset T.c j) d, x ∈ X ∨ ∃ y ∈ X, G.Adj y x) = B := by
    intro j
    ext d
    simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨⟨hdu, hdR | hdC⟩, hall⟩
      · refine ⟨⟨hdu, hdR⟩, fun x hx => ?_⟩
        rw [← (hpriv_indep hR j d hdR).1] at hx
        exact hall x hx
      · exfalso
        rcases Finset.mem_biUnion.mp hdC with ⟨a, _, ha⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · have h1 : T.c a (j a + 1) ∈ privNbrs G (R' ∪ tupleCset T.c j) (T.c a (j a)) := by
            rw [hR.2.2.2.2.1 j a]; simp
          rcases hall _ h1 with hmem | ⟨y, hyX, hyc⟩
          · exact hX_no_c_mem a (j a + 1) hmem
          · exact hX_no_c_adj a (j a + 1) y hyX hyc
        · have h2 : T.c a (j a + 2) ∈ privNbrs G (R' ∪ tupleCset T.c j) (T.c a (j a + 3)) := by
            rw [hR.2.2.2.2.2 j a]; simp
          rcases hall _ h2 with hmem | ⟨y, hyX, hyc⟩
          · exact hX_no_c_mem a (j a + 2) hmem
          · exact hX_no_c_adj a (j a + 2) y hyX hyc
    · rintro ⟨⟨hdu, hdR⟩, hall⟩
      refine ⟨⟨hdu, Or.inl hdR⟩, fun x hx => ?_⟩
      rw [(hpriv_indep hR j d hdR).1] at hx
      exact hall x hx
  have hBsubR : B ⊆ R' := fun d hd => (Finset.mem_erase.mp (Finset.mem_filter.mp hd).1).2
  have hD'_eq : ∀ j : Fin t → Fin 7,
      ((R' \ insert u B) ∪ X) ∪ tupleCset T.c j =
      ((R' ∪ tupleCset T.c j) \ insert u B) ∪ X := by
    intro j
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ((⟨hxR, hxnot⟩ | hxX) | hxC)
      · exact Or.inl ⟨Or.inl hxR, hxnot⟩
      · exact Or.inr hxX
      · refine Or.inl ⟨Or.inr hxC, ?_⟩
        rintro (rfl | hxB)
        · rcases Finset.mem_biUnion.mp hxC with ⟨a, _, ha⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hR.1 a (j a) hu
          · exact hR.1 a (j a + 3) hu
        · rcases Finset.mem_biUnion.mp hxC with ⟨a, _, ha⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hR.1 a (j a) (hBsubR hxB)
          · exact hR.1 a (j a + 3) (hBsubR hxB)
    · rintro (⟨hxR | hxC, hxnot⟩ | hxX)
      · exact Or.inl (Or.inl ⟨hxR, hxnot⟩)
      · exact Or.inr hxC
      · exact Or.inl (Or.inr hxX)
  have hpack_j : ∀ j : Fin t → Fin 7,
      IsMaxDom G (((R' \ insert u B) ∪ X) ∪ tupleCset T.c j) ∧
      undomSet G (((R' \ insert u B) ∪ X) ∪ tupleCset T.c j) = (B ∪ (Z' \ Zset)) ∪ tupleZcyc T.c j ∧
      (∀ d ∈ B, Disjoint (G.neighborFinset u) (G.neighborFinset d)) ∧
      (∀ d₁ ∈ B, ∀ d₂ ∈ B, d₁ ≠ d₂ → Disjoint (G.neighborFinset d₁) (G.neighborFinset d₂)) := by
    intro j
    have hpj := (hpriv_indep hR j u hu).1
    have haj := (hpriv_indep hR j u hu).2
    have hex := all_k_exchange hg hwvc (hR.2.2.1 j) (Finset.mem_union_left _ hu)
      (hpj ▸ hqE) (haj ▸ hq_notA) z_wit
      (fun p hp => by rw [haj] at hp; rw [hR.2.2.2.1 j]; exact Finset.mem_union_left _ (hzZ p hp))
      (fun p hp => by rw [haj] at hp; exact hzA p hp)
    have hdiff_j : privNbrs G (R' ∪ tupleCset T.c j) u \ actNbrs G (R' ∪ tupleCset T.c j) u = {q} := by
      rw [hpj, haj, hdiff]
    obtain ⟨_, _, _, hdisj_u, hdisj_B, _, _, _, hmax_pack⟩ := hex
    obtain ⟨hD'max, hZ_D'⟩ := hmax_pack hdiff_j
    have hZimg : (actNbrs G (R' ∪ tupleCset T.c j) u).image z_wit = Zset := by rw [haj]
    have hB_rw : ((R' ∪ tupleCset T.c j).erase u).filter
        (fun d => ∀ x ∈ privNbrs G (R' ∪ tupleCset T.c j) d,
          x ∈ insert q Zset ∨ ∃ y ∈ insert q Zset, G.Adj y x) = B := hBj_eq j
    rw [hZimg] at hdisj_u hdisj_B hD'max hZ_D'
    rw [hB_rw] at hdisj_u hdisj_B hD'max hZ_D'
    rw [hD'_eq j]
    refine ⟨hD'max, ?_, hdisj_u, hdisj_B⟩
    rw [hZ_D', hR.2.2.2.1 j]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxZ' | hxC, hxnot⟩)
      · exact Or.inl (Or.inl hxB)
      · exact Or.inl (Or.inr ⟨hxZ', hxnot⟩)
      · exact Or.inr hxC
    · rintro ((hxB | ⟨hxZ', hxnot⟩) | hxC)
      · exact Or.inl hxB
      · exact Or.inr ⟨Or.inl hxZ', hxnot⟩
      · refine Or.inr ⟨Or.inr hxC, fun hxZset => ?_⟩
        rcases Finset.mem_image.mp hxC with ⟨a, _, rfl⟩
        exact hR.2.1 a (j a + 5) (hZset_sub hxZset)
  have hpriv_c : ∀ j : Fin t → Fin 7, ∀ a : Fin t, ∀ k : Fin 7,
      k = j a ∨ k = j a + 3 →
      privNbrs G (((R' \ insert u B) ∪ X) ∪ tupleCset T.c j) (T.c a k) = {T.c a (k + 6), T.c a (k + 1)} := by
    intro j a k hk
    have hbase : privNbrs G (R' ∪ tupleCset T.c j) (T.c a k) = {T.c a (k + 6), T.c a (k + 1)} := by
      rcases hk with rfl | rfl
      · exact hR.2.2.2.2.1 j a
      · have h36 : j a + 3 + 6 = j a + 2 := by generalize j a = x; fin_cases x <;> decide
        have h31 : j a + 3 + 1 = j a + 4 := by generalize j a = x; fin_cases x <;> decide
        rw [h36, h31]; exact hR.2.2.2.2.2 j a
    obtain ⟨_, _, hdisj_u, hdisj_B⟩ := hpack_j j
    ext x
    rw [← hbase]
    simp only [mem_privNbrs]
    constructor
    · rintro ⟨hcx, huniq⟩
      refine ⟨hcx, fun d hd hdc hdx => ?_⟩
      rcases Finset.mem_union.mp hd with hdR | hdC
      · by_cases hd_in : d ∈ insert u B
        · -- x in tupleW G T.c a k has >= 2 neighbors in R', at most 1 in insert u B!
          have hx_not_ca : ∀ m : Fin 7, x ≠ T.c a m := fun m hm =>
            isRstar_c_not_adj_R hR a m hdR (hm ▸ hdx)
          have hxW : x ∈ tupleW G T.c a k := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hcx, fun h => by
              rcases Finset.mem_image.mp h with ⟨m, _, hm⟩; exact hx_not_ca m hm.symm⟩
          have hge2 := hCaseII R' Z' hR a k x hxW
          obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp hge2
          rw [Finset.mem_filter] at hr₁ hr₂
          have hnot_both : ¬ (r₁ ∈ insert u B ∧ r₂ ∈ insert u B) := by
            rintro ⟨h1, h2⟩
            rcases Finset.mem_insert.mp h1 with rfl | h1B
            · rcases Finset.mem_insert.mp h2 with h2u | h2B
              · exact h12 h2u.symm
              · exact Finset.disjoint_left.mp (hdisj_u r₂ h2B)
                  ((G.mem_neighborFinset _ _).mpr hr₁.2) ((G.mem_neighborFinset _ _).mpr hr₂.2)
            · rcases Finset.mem_insert.mp h2 with rfl | h2B
              · exact Finset.disjoint_left.mp (hdisj_u r₁ h1B)
                  ((G.mem_neighborFinset _ _).mpr hr₂.2) ((G.mem_neighborFinset _ _).mpr hr₁.2)
              · exact Finset.disjoint_left.mp (hdisj_B r₁ h1B r₂ h2B h12)
                  ((G.mem_neighborFinset _ _).mpr hr₁.2) ((G.mem_neighborFinset _ _).mpr hr₂.2)
          by_cases h1 : r₁ ∈ insert u B
          · have h2 : r₂ ∉ insert u B := fun h2 => hnot_both ⟨h1, h2⟩
            exact huniq r₂ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr₂.1, h2⟩)))
              (fun h => hR.1 a k (h ▸ hr₂.1)) hr₂.2
          · exact huniq r₁ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr₁.1, h1⟩)))
              (fun h => hR.1 a k (h ▸ hr₁.1)) hr₁.2
        · exact huniq d (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hdR, hd_in⟩))) hdc hdx
      · exact huniq d (Finset.mem_union_right _ hdC) hdc hdx
    · rintro ⟨hcx, huniq⟩
      have hx_c : x = T.c a (k + 6) ∨ x = T.c a (k + 1) := by
        have : x ∈ privNbrs G (R' ∪ tupleCset T.c j) (T.c a k) := mem_privNbrs.mpr ⟨hcx, huniq⟩
        rw [hbase] at this; simpa using this
      refine ⟨hcx, fun d hd hdc hdx => ?_⟩
      rcases Finset.mem_union.mp hd with hdR | hdC
      · rcases Finset.mem_union.mp hdR with hdS | hdX
        · exact huniq d (Finset.mem_union_left _ (Finset.mem_sdiff.mp hdS).1) hdc hdx
        · rcases hx_c with rfl | rfl
          · exact hX_no_c_adj a (k + 6) d hdX hdx
          · exact hX_no_c_adj a (k + 1) d hdX hdx
      · exact huniq d (Finset.mem_union_right _ hdC) hdc hdx
  refine ⟨⟨fun a i hi => ?_, fun a i hi => ?_, fun j => (hpack_j j).1, fun j => (hpack_j j).2.1,
    fun j a => hpriv_c j a (j a) (Or.inl rfl), fun j a => ?_⟩, hBj_eq⟩
  · rcases Finset.mem_union.mp hi with h1 | h2
    · exact hR.1 a i (Finset.mem_sdiff.mp h1).1
    · exact hX_no_c_mem a i h2
  · rcases Finset.mem_union.mp hi with h1 | h2
    · exact hR.1 a i (hBsubR h1)
    · exact hR.2.1 a i (Finset.mem_sdiff.mp h2).1
  · have h := hpriv_c j a (j a + 3) (Or.inr rfl)
    have h36 : j a + 3 + 6 = j a + 2 := by generalize j a = x; fin_cases x <;> decide
    have h31 : j a + 3 + 1 = j a + 4 := by generalize j a = x; fin_cases x <;> decide
    rwa [h36, h31] at h
/-- Case II helper 4: Find (R', Z') in R* and v in R' with |priv| = 2 and |act| = 1. -/
lemma caseII_exists_priv2_act1 (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) {t : ℕ} (ht : 0 < t) (T : RotC7Tuple G t)
    (hCaseII : ∀ R' Z', IsRstar T R' Z' → ∀ a : Fin t, ∀ i : Fin 7,
      ∀ w ∈ tupleW G T.c a i, 2 ≤ (R'.filter (fun r => G.Adj r w)).card) :
    ∃ R3 Z3, IsRstar T R3 Z3 ∧ ∃ v3 ∈ R3,
      (privNbrs G R3 v3).card = 2 ∧ (actRest G R3 Z3 v3).card = 1 := by
  classical
  have hpriv_indep : ∀ {R' Z'}, IsRstar T R' Z' → ∀ j : Fin t → Fin 7, ∀ u ∈ R',
      privNbrs G (R' ∪ tupleCset T.c j) u = privNbrs G R' u ∧
      actNbrs G (R' ∪ tupleCset T.c j) u = actRest G R' Z' u :=
    fun hR j _ hu => caseII_priv_indep T hCaseII hR j hu
  have hstep1_Rstar : ∀ {R' Z'}, IsRstar T R' Z' → ∀ u ∈ R', ∀ p,
      privNbrs G R' u = {p} → IsRstar T (insert p (R'.erase u)) Z' :=
    fun hR _ hu _ hpriv => caseII_step1_Rstar hg hwvc T hCaseII hR hu hpriv
  have hex_act : ∃ k, 1 ≤ k ∧ ∃ R' Z', IsRstar T R' Z' ∧ ∃ u ∈ R', (actRest G R' Z' u).card = k := by
    let a0 : Fin t := ⟨0, ht⟩
    obtain ⟨w, hw⟩ := tupleW_nonempty hdeg T a0 0 hg
    obtain ⟨j, _, hw_notD, _, hfilt, _⟩ := tupleW_avoid_j hg T.self_isRstar hw
    have hge2 : 2 ≤ ((T.R ∪ tupleCset T.c j).filter (fun d => G.Adj d w)).card := by
      rw [hfilt]; exact hCaseII T.R T.Zrest T.self_isRstar a0 0 w hw
    obtain ⟨u, huD, huw, p, hpE, z, hzZ, _, hpz⟩ :=
      multi_dom_witness hg hwvc (T.rot_max j).1 hw_notD hge2
    have huR : u ∈ T.R := by
      have : u ∈ (T.R ∪ tupleCset T.c j).filter (fun d => G.Adj d w) := Finset.mem_filter.mpr ⟨huD, huw⟩
      rw [hfilt] at this; exact (Finset.mem_filter.mp this).1
    have hpA : p ∈ actRest G T.R T.Zrest u := by
      rw [← (hpriv_indep T.self_isRstar j u huR).2]
      exact mem_actNbrs.mpr ⟨hpE, z, hzZ, hpz⟩
    exact ⟨(actRest G T.R T.Zrest u).card, Finset.card_pos.mpr ⟨p, hpA⟩,
      T.R, T.Zrest, T.self_isRstar, u, huR, rfl⟩
  set k := Nat.find hex_act
  obtain ⟨hk_ge1, R1, Z1, hR1, v1, hv1, hk_eq⟩ := Nat.find_spec hex_act
  have hmin_k : ∀ k' < k, ¬ (1 ≤ k' ∧ ∃ R' Z', IsRstar T R' Z' ∧ ∃ u ∈ R', (actRest G R' Z' u).card = k') :=
    fun k' hk' => Nat.find_min hex_act hk'
  let j0 : Fin t → Fin 7 := fun _ => 0
  have hk1 : k = 1 := by
    by_contra hne1
    have hk_ge2 : 2 ≤ k := by omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (actRest G R1 Z1 v1).card)
    let D0 := R1 ∪ tupleCset T.c j0
    have hD0max : IsMaxDom G D0 := hR1.2.2.1 j0
    have hv1D0 : v1 ∈ D0 := Finset.mem_union_left _ hv1
    have hpj := (hpriv_indep hR1 j0 v1 hv1).1
    have haj := (hpriv_indep hR1 j0 v1 hv1).2
    let P := (actRest G R1 Z1 v1).erase p₁
    have hPsub : P ⊆ actNbrs G D0 v1 := by rw [haj]; exact Finset.erase_subset _ _
    have hPcard : P.card = k - 1 := by rw [Finset.card_erase_of_mem hp₁, hk_eq]
    have hZ_map : ∀ p ∈ P, ∃ z ∈ undomSet G D0, G.Adj p z := fun p hp => (mem_actNbrs.mp (hPsub hp)).2
    have hcov : ∀ p ∈ actNbrs G D0 v1, p ≠ p₁ → p ∈ P := fun p hp hne => Finset.mem_erase.mpr ⟨hne, haj ▸ hp⟩
    obtain ⟨Zset, B, hZsub, hZcard, _, hZ_to_P, _, hBdef, hcore⟩ :=
      core_exchange hg hwvc hD0max hv1D0 (hpj ▸ (Finset.mem_filter.mp hp₁).1)
        hPsub (Finset.notMem_erase _ _) hZ_map hcov
    have hZset_sub_Z1 : Zset ⊆ Z1 := by
      intro z hz
      obtain ⟨p, hpP, hpz⟩ := hZ_to_P z hz
      have hzU : z ∈ undomSet G D0 := hZsub hz
      rw [hR1.2.2.2.1 j0] at hzU
      rcases Finset.mem_union.mp hzU with hz1 | hzC
      · exact hz1
      · exfalso
        rcases Finset.mem_image.mp hzC with ⟨a, _, rfl⟩
        have hpE : p ∈ privNbrs G R1 v1 := (Finset.mem_filter.mp (Finset.erase_subset _ _ hpP)).1
        have hp_not_ca : ∀ m : Fin 7, p ≠ T.c a m := fun m hm =>
          isRstar_c_not_adj_R hR1 a m hv1 (hm ▸ (mem_privNbrs.mp hpE).1)
        have hpW : p ∈ tupleW G T.c a (j0 a + 5) := Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset _ _).mpr hpz.symm, fun h => by
            rcases Finset.mem_image.mp h with ⟨m, _, hm⟩; exact hp_not_ca m hm.symm⟩
        have hge2 := hCaseII R1 Z1 hR1 a (j0 a + 5) p hpW
        obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp hge2
        rw [Finset.mem_filter] at hr₁ hr₂
        exact h12 (((mem_privNbrs_iff hv1).mp hpE).2 r₁ hr₁.1 hr₁.2 |>.trans
          (((mem_privNbrs_iff hv1).mp hpE).2 r₂ hr₂.1 hr₂.2).symm)
    have hB_emp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hdB
      rw [hBdef, Finset.mem_filter, Finset.mem_erase] at hdB
      obtain ⟨⟨hdv1, hdD0⟩, hall⟩ := hdB
      have hdR1 : d ∈ R1 := by
        rcases Finset.mem_union.mp hdD0 with hdR | hdC
        · exact hdR
        · exfalso
          rcases Finset.mem_biUnion.mp hdC with ⟨a, _, ha⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          have hno_hit : ∀ i : Fin 7, T.c a i ∉ insert p₁ Zset ∧ ∀ x ∈ insert p₁ Zset, ¬ G.Adj x (T.c a i) := by
            intro i
            have hp1E : p₁ ∈ privNbrs G R1 v1 := (Finset.mem_filter.mp hp₁).1
            refine ⟨fun h => ?_, fun x hx hxc => ?_⟩
            · rcases Finset.mem_insert.mp h with heq | hZ
              · exact isRstar_c_not_adj_R hR1 a i hv1 (heq ▸ (mem_privNbrs.mp hp1E).1)
              · exact hR1.2.1 a i (hZset_sub_Z1 hZ)
            · rcases Finset.mem_insert.mp hx with rfl | hZ
              · have hp1_not_ca : ∀ m : Fin 7, x ≠ T.c a m := fun m hm =>
                  isRstar_c_not_adj_R hR1 a m hv1 (hm ▸ (mem_privNbrs.mp hp1E).1)
                have hW : x ∈ tupleW G T.c a i := Finset.mem_sdiff.mpr
                  ⟨(G.mem_neighborFinset _ _).mpr hxc.symm, fun h => by
                    rcases Finset.mem_image.mp h with ⟨m, _, hm⟩; exact hp1_not_ca m hm.symm⟩
                obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp (hCaseII R1 Z1 hR1 a i x hW)
                rw [Finset.mem_filter] at hr₁ hr₂
                exact h12 (((mem_privNbrs_iff hv1).mp hp1E).2 r₁ hr₁.1 hr₁.2 |>.trans
                  (((mem_privNbrs_iff hv1).mp hp1E).2 r₂ hr₂.1 hr₂.2).symm)
              · exact isRstar_c_not_adj_Z hR1 a i (hZset_sub_Z1 hZ) hxc.symm
          rcases ha with rfl | rfl
          · have h1 : T.c a (j0 a + 1) ∈ privNbrs G D0 (T.c a (j0 a)) := by rw [hR1.2.2.2.2.1 j0 a]; simp
            rcases hall _ h1 with hm | ⟨x, hx, hxc⟩
            · exact (hno_hit _).1 hm
            · exact (hno_hit _).2 x hx hxc
          · have h2 : T.c a (j0 a + 2) ∈ privNbrs G D0 (T.c a (j0 a + 3)) := by rw [hR1.2.2.2.2.2 j0 a]; simp
            rcases hall _ h2 with hm | ⟨x, hx, hxc⟩
            · exact (hno_hit _).1 hm
            · exact (hno_hit _).2 x hx hxc
      obtain ⟨s, hs⟩ := priv_sdiff_act_nonempty hg hwvc hD0max hdD0
      rw [Finset.mem_sdiff] at hs
      have hp1E0 : p₁ ∈ privNbrs G D0 v1 := hpj ▸ (Finset.mem_filter.mp hp₁).1
      have hs_notX : s ∉ insert p₁ Zset := fun h => by
        rcases Finset.mem_insert.mp h with rfl | hZ
        · exact (mem_privNbrs.mp hp1E0).2 d hdD0 hdv1 (mem_privNbrs.mp hs.1).1
        · exact (mem_undomSet.mp (hZsub hZ)).2 d hdD0 (mem_privNbrs.mp hs.1).1
      have hp1s : G.Adj p₁ s := by
        rcases hall s hs.1 with h1 | ⟨x, hxX, hxs⟩
        · exact absurd h1 hs_notX
        · rcases Finset.mem_insert.mp hxX with rfl | hxZ
          · exact hxs
          · exact absurd (mem_actNbrs.mpr ⟨hs.1, x, hZsub hxZ, hxs.symm⟩) hs.2
      by_cases hAd : (actRest G R1 Z1 d).Nonempty
      · have hex_z : ∀ u ∈ actNbrs G D0 d, ∃ z ∈ Zset, G.Adj z u := by
          intro u huA
          have huE : u ∈ privNbrs G D0 d := actNbrs_subset_privNbrs huA
          have hus : u ≠ s := fun h => hs.2 (h ▸ huA)
          have hu_notX : u ∉ insert p₁ Zset := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hZ
            · exact (mem_privNbrs.mp hp1E0).2 d hdD0 hdv1 (mem_privNbrs.mp huE).1
            · exact (mem_undomSet.mp (hZsub hZ)).2 d hdD0 (mem_privNbrs.mp huE).1
          rcases hall u huE with h1 | ⟨x, hxX, hxu⟩
          · exact absurd h1 hu_notX
          · rcases Finset.mem_insert.mp hxX with rfl | hxZ
            · exact absurd (no_cycle_4 hg
                (by intro h; subst h; exact privNbrs_not_mem hD0max.1.1 hv1D0 hp1E0 hdD0)
                hus (mem_privNbrs.mp huE).1 hxu.symm hp1s (mem_privNbrs.mp hs.1).1.symm) id
            · exact ⟨x, hxZ, hxu⟩
        choose g hgZ hgt using hex_z
        have hcard_le : (actNbrs G D0 d).card ≤ Zset.card := by
          have hsub : (actNbrs G D0 d).attach.image (fun x => g x.1 x.2) ⊆ Zset := fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨⟨x, hx⟩, _, rfl⟩; exact hgZ x hx
          have hci : ((actNbrs G D0 d).attach.image (fun x => g x.1 x.2)).card = (actNbrs G D0 d).card := by
            rw [Finset.card_image_of_injective, Finset.card_attach]
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
            dsimp only at heq
            apply Subtype.ext; by_contra hne
            have hd_notZ : d ≠ g x₁ hx₁ := fun h => (mem_undomSet.mp (hZsub (hgZ x₁ hx₁))).1 (h ▸ hdD0)
            exact no_cycle_4 hg hd_notZ hne
              (mem_privNbrs.mp (actNbrs_subset_privNbrs hx₁)).1 (hgt x₁ hx₁).symm
              (by rw [heq]; exact hgt x₂ hx₂) (mem_privNbrs.mp (actNbrs_subset_privNbrs hx₂)).1.symm
          rw [← hci]; exact Finset.card_le_card hsub
        rw [(hpriv_indep hR1 j0 d hdR1).2] at hcard_le
        exact hmin_k (actRest G R1 Z1 d).card (by omega) ⟨Finset.card_pos.mpr hAd, R1, Z1, hR1, d, hdR1, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hAd
        have hAd0 : actNbrs G D0 d = ∅ := by rw [(hpriv_indep hR1 j0 d hdR1).2, hAd]
        have hpriv_sing0 : privNbrs G D0 d = {s} := by
          ext u; rw [Finset.mem_singleton]
          constructor
          · intro huE; by_contra hus
            have hu_notX : u ∉ insert p₁ Zset := fun h => by
              rcases Finset.mem_insert.mp h with rfl | hZ
              · exact (mem_privNbrs.mp hp1E0).2 d hdD0 hdv1 (mem_privNbrs.mp huE).1
              · exact (mem_undomSet.mp (hZsub hZ)).2 d hdD0 (mem_privNbrs.mp huE).1
            rcases hall u huE with h1 | ⟨x, hxX, hxu⟩
            · exact hu_notX h1
            · rcases Finset.mem_insert.mp hxX with rfl | hxZ
              · exact no_cycle_4 hg
                  (by intro h; subst h; exact privNbrs_not_mem hD0max.1.1 hv1D0 hp1E0 hdD0)
                  hus (mem_privNbrs.mp huE).1 hxu.symm hp1s (mem_privNbrs.mp hs.1).1.symm
              · have : u ∈ actNbrs G D0 d := mem_actNbrs.mpr ⟨huE, x, hZsub hxZ, hxu.symm⟩
                rw [hAd0] at this; exact Finset.notMem_empty _ this
          · rintro rfl; exact hs.1
        have hpriv_singR : privNbrs G R1 d = {s} := by rw [← (hpriv_indep hR1 j0 d hdR1).1, hpriv_sing0]
        have hR2 := hstep1_Rstar hR1 d hdR1 s hpriv_singR
        have heff := step1_swap_effect hg hwvc hD0max hdD0 hpriv_sing0 hv1D0 hdv1.symm hp1E0 hp1s.symm
        have hv1R2 : v1 ∈ insert s (R1.erase d) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv1.symm, hv1⟩)
        have hD2_eq : insert s (R1.erase d) ∪ tupleCset T.c j0 = insert s (D0.erase d) := by
          ext x; simp only [D0, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | ⟨hxd, hxR⟩) | hxC)
            · exact Or.inl rfl
            · exact Or.inr ⟨hxd, Or.inl hxR⟩
            · refine Or.inr ⟨fun h => ?_, Or.inr hxC⟩
              rcases Finset.mem_biUnion.mp hxC with ⟨a, _, ha⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hR1.1 a (j0 a) (h ▸ hdR1)
              · exact hR1.1 a (j0 a + 3) (h ▸ hdR1)
          · rintro (rfl | ⟨hxd, hxR | hxC⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨hxd, hxR⟩)
            · exact Or.inr hxC
        have hcard' : (actRest G (insert s (R1.erase d)) Z1 v1).card = k - 1 := by
          rw [← (hpriv_indep hR2 j0 v1 hv1R2).2, hD2_eq, heff.2, haj, Finset.card_erase_of_mem hp₁, hk_eq]
        exact hmin_k (k - 1) (by omega) ⟨by omega, insert s (R1.erase d), Z1, hR2, v1, hv1R2, hcard'⟩
    have hBq_vac : ∀ d ∈ B, ∃ s ∈ privNbrs G D0 d, G.Adj p₁ s := fun d hd => by
      rw [hB_emp] at hd; exact absurd hd (Finset.notMem_empty _)
    obtain ⟨_, _, _, hBcard, _⟩ := hcore hBq_vac
    rw [hB_emp, Finset.card_empty] at hBcard
    omega
  -- Minimize |privNbrs G R' u| among (R', Z') in R*, u in R' with |actRest G R' Z' u| = 1
  have hex_e : ∃ m, ∃ R' Z', IsRstar T R' Z' ∧ ∃ u ∈ R',
      (actRest G R' Z' u).card = 1 ∧ (privNbrs G R' u).card = m :=
    ⟨(privNbrs G R1 v1).card, R1, Z1, hR1, v1, hv1, hk1 ▸ hk_eq, rfl⟩
  set m := Nat.find hex_e
  obtain ⟨R2, Z2, hR2, v2, hv2, hact2, hpriv2⟩ := Nat.find_spec hex_e
  have hmin_m : ∀ m' < m, ¬ ∃ R' Z', IsRstar T R' Z' ∧ ∃ u ∈ R',
      (actRest G R' Z' u).card = 1 ∧ (privNbrs G R' u).card = m' :=
    fun m' hm' => Nat.find_min hex_e hm'
  have hex_priv2 : ∃ R3 Z3, IsRstar T R3 Z3 ∧ ∃ v3 ∈ R3,
      (privNbrs G R3 v3).card = 2 ∧ (actRest G R3 Z3 v3).card = 1 := by
    let D0 := R2 ∪ tupleCset T.c j0
    have hD0max : IsMaxDom G D0 := hR2.2.2.1 j0
    have hv2D0 : v2 ∈ D0 := Finset.mem_union_left _ hv2
    have hpj := (hpriv_indep hR2 j0 v2 hv2).1
    have haj := (hpriv_indep hR2 j0 v2 hv2).2
    obtain ⟨p, hp_sing⟩ := Finset.card_eq_one.mp hact2
    have hpA : p ∈ actRest G R2 Z2 v2 := by rw [hp_sing]; exact Finset.mem_singleton_self p
    obtain ⟨z, hzZ2, hpz⟩ := (Finset.mem_filter.mp hpA).2
    obtain ⟨q, hq_sd⟩ := priv_sdiff_act_nonempty hg hwvc hD0max hv2D0
    rw [Finset.mem_sdiff, hpj, haj] at hq_sd
    obtain ⟨_, _, hBq, _, _, _, hBcard, _, _⟩ :=
      all_k_exchange hg hwvc hD0max hv2D0 (hpj ▸ hq_sd.1) (haj ▸ hq_sd.2) (fun _ => z)
        (fun x hx => by rw [haj, hp_sing, Finset.mem_singleton] at hx; subst hx; rw [hR2.2.2.2.1 j0]; exact Finset.mem_union_left _ hzZ2)
        (fun x hx => by rw [haj, hp_sing, Finset.mem_singleton] at hx; subst hx; exact hpz)
    have hBpos : 0 < ((D0.erase v2).filter (fun d => ∀ u ∈ privNbrs G D0 d,
        u ∈ insert q ((actNbrs G D0 v2).image (fun _ => z)) ∨
        ∃ x ∈ insert q ((actNbrs G D0 v2).image (fun _ => z)), G.Adj x u)).card := by
      rw [hBcard, haj, hact2]; exact Nat.one_pos
    obtain ⟨d, hdB⟩ := Finset.card_pos.mp hBpos
    obtain ⟨s, hsE, hqs, hdsing, hdZ⟩ := hBq d hdB
    have hdD0 : d ∈ D0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).2
    have hdv2 : d ≠ v2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hdB).1).1
    have hdR2 : d ∈ R2 := by
      rcases Finset.mem_union.mp hdD0 with hdR | hdC
      · exact hdR
      · exfalso
        rcases Finset.mem_biUnion.mp hdC with ⟨a, _, ha⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        have hq_no_c : ∀ i : Fin 7, ¬ G.Adj q (T.c a i) := fun i hqc => by
          have hq_not_ca : ∀ r : Fin 7, q ≠ T.c a r := fun r hr =>
            isRstar_c_not_adj_R hR2 a r hv2 (hr ▸ (mem_privNbrs.mp hq_sd.1).1)
          have hW : q ∈ tupleW G T.c a i := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hqc.symm, fun h => by
              rcases Finset.mem_image.mp h with ⟨r, _, hr⟩; exact hq_not_ca r hr.symm⟩
          obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp (hCaseII R2 Z2 hR2 a i q hW)
          rw [Finset.mem_filter] at hr₁ hr₂
          exact h12 (((mem_privNbrs_iff hv2).mp hq_sd.1).2 r₁ hr₁.1 hr₁.2 |>.trans
            (((mem_privNbrs_iff hv2).mp hq_sd.1).2 r₂ hr₂.1 hr₂.2).symm)
        rcases ha with rfl | rfl
        · rw [hR2.2.2.2.2.1 j0 a] at hsE; simp only [Finset.mem_insert, Finset.mem_singleton] at hsE
          rcases hsE with rfl | rfl; exact hq_no_c _ hqs; exact hq_no_c _ hqs
        · rw [hR2.2.2.2.2.2 j0 a] at hsE; simp only [Finset.mem_insert, Finset.mem_singleton] at hsE
          rcases hsE with rfl | rfl; exact hq_no_c _ hqs; exact hq_no_c _ hqs
    by_cases hAd : (actRest G R2 Z2 d).Nonempty
    · have hAd_card : (actNbrs G D0 d).card = 1 := by
        rw [(hpriv_indep hR2 j0 d hdR2).2] at *
        obtain ⟨t0, ht0⟩ := hAd
        apply Finset.card_eq_one.mpr
        refine ⟨t0, Finset.ext fun x => ⟨fun hx => ?_, fun hx => by rw [Finset.mem_singleton] at hx; exact hx ▸ ht0⟩⟩
        rw [Finset.mem_singleton]; by_contra hxt
        have hzx : G.Adj z x := by
          obtain ⟨z', hz', hzx'⟩ := hdZ x ((hpriv_indep hR2 j0 d hdR2).2 ▸ hx)
          rcases Finset.mem_image.mp hz' with ⟨_, _, rfl⟩; exact hzx'
        have hzt : G.Adj z t0 := by
          obtain ⟨z', hz', hzt'⟩ := hdZ t0 ((hpriv_indep hR2 j0 d hdR2).2 ▸ ht0)
          rcases Finset.mem_image.mp hz' with ⟨_, _, rfl⟩; exact hzt'
        have hd_notZ : d ≠ z := fun h => (mem_undomSet.mp (by rw [hR2.2.2.2.1 j0]; exact Finset.mem_union_left _ hzZ2)).1 (h ▸ hdD0)
        exact no_cycle_4 hg hd_notZ hxt (mem_privNbrs.mp (Finset.mem_filter.mp hx).1).1 hzx.symm
          hzt (mem_privNbrs.mp (Finset.mem_filter.mp ht0).1).1.symm
      rw [(hpriv_indep hR2 j0 d hdR2).2] at hAd_card
      have hpriv_d_card : (privNbrs G R2 d).card = 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (actNbrs_subset_privNbrs (G := G) (D := D0) (v := d))
        rw [hdsing, Finset.card_singleton, (hpriv_indep hR2 j0 d hdR2).1, (hpriv_indep hR2 j0 d hdR2).2, hAd_card] at h1
        omega
      exact ⟨R2, Z2, hR2, d, hdR2, hpriv_d_card, hAd_card⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hAd
      have hpriv_sing0 : privNbrs G D0 d = {s} := by
        rw [← hdsing, (hpriv_indep hR2 j0 d hdR2).2, hAd, Finset.sdiff_empty]
      have hpriv_singR : privNbrs G R2 d = {s} := by rw [← (hpriv_indep hR2 j0 d hdR2).1, hpriv_sing0]
      have hR3 := hstep1_Rstar hR2 d hdR2 s hpriv_singR
      have heff := step1_swap_effect hg hwvc hD0max hdD0 hpriv_sing0 hv2D0 hdv2.symm (hpj ▸ hq_sd.1) hqs.symm
      have hv2R3 : v2 ∈ insert s (R2.erase d) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdv2.symm, hv2⟩)
      have hD3_eq : insert s (R2.erase d) ∪ tupleCset T.c j0 = insert s (D0.erase d) := by
        ext x; simp only [D0, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | ⟨hxd, hxR⟩) | hxC)
          · exact Or.inl rfl
          · exact Or.inr ⟨hxd, Or.inl hxR⟩
          · refine Or.inr ⟨fun h => ?_, Or.inr hxC⟩
            rcases Finset.mem_biUnion.mp hxC with ⟨a, _, ha⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact hR2.1 a (j0 a) (h ▸ hdR2)
            · exact hR2.1 a (j0 a + 3) (h ▸ hdR2)
        · rintro (rfl | ⟨hxd, hxR | hxC⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hxd, hxR⟩)
          · exact Or.inr hxC
      have hact3 : (actRest G (insert s (R2.erase d)) Z2 v2).card = 1 := by
        rw [← (hpriv_indep hR3 j0 v2 hv2R3).2, hD3_eq, heff.2, haj, Finset.erase_eq_of_notMem hq_sd.2, hact2]
      have hpriv3 : (privNbrs G (insert s (R2.erase d)) v2).card = m - 1 := by
        rw [← (hpriv_indep hR3 j0 v2 hv2R3).1, hD3_eq, heff.1, hpj, Finset.card_erase_of_mem hq_sd.1, hpriv2]
      have hm_pos : 0 < m := by have := Finset.card_pos.mpr ⟨q, hq_sd.1⟩; omega
      exact absurd ⟨insert s (R2.erase d), Z2, hR3, v2, hv2R3, hact3, hpriv3⟩ (hmin_m (m - 1) (by omega))
  exact hex_priv2

/-- Case II elimination: if every R' in R* has >= 2 neighbors for every w in W_a(i),
    then we can extend T to a (t + 1)-tuple of disjoint rotating 7-cycles. -/
lemma extend_rotC7Tuple_of_caseII (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) {t : ℕ} (ht : 0 < t) (T : RotC7Tuple G t)
    (hCaseII : ∀ R' Z', IsRstar T R' Z' → ∀ a : Fin t, ∀ i : Fin 7,
      ∀ w ∈ tupleW G T.c a i, 2 ≤ (R'.filter (fun r => G.Adj r w)).card) :
    Nonempty (RotC7Tuple G (t + 1)) := by
  have hpriv_indep : ∀ {R' Z'}, IsRstar T R' Z' → ∀ j : Fin t → Fin 7, ∀ u ∈ R',
      privNbrs G (R' ∪ tupleCset T.c j) u = privNbrs G R' u ∧
      actNbrs G (R' ∪ tupleCset T.c j) u = actRest G R' Z' u :=
    fun hR j _ hu => caseII_priv_indep T hCaseII hR j hu
  have hallk_Rstar : ∀ {R' Z'}, IsRstar T R' Z' → ∀ u ∈ R', ∀ q,
      privNbrs G R' u \ actRest G R' Z' u = {q} →
      ∀ (z_wit : V → V), (∀ p ∈ actRest G R' Z' u, z_wit p ∈ Z') →
      (∀ p ∈ actRest G R' Z' u, G.Adj p (z_wit p)) →
      let Zset := (actRest G R' Z' u).image z_wit
      let X := insert q Zset
      let B := (R'.erase u).filter (fun d => ∀ x ∈ privNbrs G R' d, x ∈ X ∨ ∃ y ∈ X, G.Adj y x)
      IsRstar T ((R' \ insert u B) ∪ X) (B ∪ (Z' \ Zset)) ∧
      (∀ j : Fin t → Fin 7,
        ((R' ∪ tupleCset T.c j).erase u).filter
          (fun d => ∀ x ∈ privNbrs G (R' ∪ tupleCset T.c j) d, x ∈ X ∨ ∃ y ∈ X, G.Adj y x) = B) :=
    fun hR _ hu _ hdiff z_wit hzZ hzA => caseII_allk_Rstar hg hwvc T hCaseII hR hu hdiff z_wit hzZ hzA
  let j0 : Fin t → Fin 7 := fun _ => 0
  -- Build the (t + 1)-st rotating 7-cycle c_new inside R3!
  obtain ⟨R3, Z3, hR3, v3, hv3, hpriv3, hact3⟩ := caseII_exists_priv2_act1 hg hdeg hwvc ht T hCaseII
  let D3 := R3 ∪ tupleCset T.c j0
  have hpriv3_D : (privNbrs G D3 v3).card = 2 := by rw [(hpriv_indep hR3 j0 v3 hv3).1]; exact hpriv3
  have hact3_D : (actNbrs G D3 v3).card = 1 := by rw [(hpriv_indep hR3 j0 v3 hv3).2]; exact hact3
  obtain ⟨c_new, R_big, Z_big, hinj_n, hadj_n, hdisjR_b, hdisjZ_b, hD3_eq, hZ3_eq,
      hc0_eq, hc3_D3, hc5_Z3, hpriv_n0, hpriv_n3⟩ :=
    rotC7_base_of_priv_two_act_one hg hwvc (hR3.2.2.1 j0) (Finset.mem_union_left _ hv3) hpriv3_D hact3_D
  -- Check c_new is completely disjoint from T.c!
  have hc0_R3 : c_new 0 ∈ R3 := hc0_eq ▸ hv3
  have hc1_priv : c_new 1 ∈ privNbrs G R3 (c_new 0) := by
    rw [← (hpriv_indep hR3 j0 _ hc0_R3).1, hpriv_n0]; simp
  have hc6_priv : c_new 6 ∈ privNbrs G R3 (c_new 0) := by
    rw [← (hpriv_indep hR3 j0 _ hc0_R3).1, hpriv_n0]; simp
  have hc5_Z3' : c_new 5 ∈ Z3 := by
    rw [hR3.2.2.2.1 j0] at hc5_Z3
    rcases Finset.mem_union.mp hc5_Z3 with hZ | hC
    · exact hZ
    · exfalso
      rcases Finset.mem_image.mp hC with ⟨a, _, heq⟩
      have h6_not_ca : ∀ r : Fin 7, c_new 6 ≠ T.c a r := fun r hr =>
        isRstar_c_not_adj_R hR3 a r hc0_R3 (hr ▸ (mem_privNbrs.mp hc6_priv).1)
      have h65 : G.Adj (c_new 5) (c_new 6) := by
        have h : (5 : Fin 7) + 1 = 6 := by decide
        exact h ▸ hadj_n 5
      have hW : c_new 6 ∈ tupleW G T.c a (j0 a + 5) := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (heq ▸ h65), fun h => by
          rcases Finset.mem_image.mp h with ⟨r, _, hr⟩; exact h6_not_ca r hr.symm⟩
      obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp (hCaseII R3 Z3 hR3 a (j0 a + 5) (c_new 6) hW)
      rw [Finset.mem_filter] at hr₁ hr₂
      exact h12 (((mem_privNbrs_iff hc0_R3).mp hc6_priv).2 r₁ hr₁.1 hr₁.2 |>.trans
        (((mem_privNbrs_iff hc0_R3).mp hc6_priv).2 r₂ hr₂.1 hr₂.2).symm)
  have hc3_R3 : c_new 3 ∈ R3 := by
    rcases Finset.mem_union.mp hc3_D3 with hR | hC
    · exact hR
    · exfalso
      rcases Finset.mem_biUnion.mp hC with ⟨a, _, ha⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have h12_adj : G.Adj (c_new 1) (c_new 2) := hadj_n 1
      have h1_no_c : ∀ i : Fin 7, ¬ G.Adj (c_new 1) (T.c a i) := fun i h1c => by
        have h1_not_ca : ∀ r : Fin 7, c_new 1 ≠ T.c a r := fun r hr =>
          isRstar_c_not_adj_R hR3 a r hc0_R3 (hr ▸ (mem_privNbrs.mp hc1_priv).1)
        have hW : c_new 1 ∈ tupleW G T.c a i := Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset _ _).mpr h1c.symm, fun h => by
            rcases Finset.mem_image.mp h with ⟨r, _, hr⟩; exact h1_not_ca r hr.symm⟩
        obtain ⟨r₁, hr₁, r₂, hr₂, h12⟩ := Finset.one_lt_card.mp (hCaseII R3 Z3 hR3 a i (c_new 1) hW)
        rw [Finset.mem_filter] at hr₁ hr₂
        exact h12 (((mem_privNbrs_iff hc0_R3).mp hc1_priv).2 r₁ hr₁.1 hr₁.2 |>.trans
          (((mem_privNbrs_iff hc0_R3).mp hc1_priv).2 r₂ hr₂.1 hr₂.2).symm)
      have hc2_mem : c_new 2 ∈ privNbrs G D3 (c_new 3) := by rw [hpriv_n3]; simp
      rcases ha with heq | heq
      · rw [heq, hR3.2.2.2.2.1 j0 a] at hc2_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc2_mem
        rcases hc2_mem with h | h <;> exact h1_no_c _ (h ▸ h12_adj)
      · rw [heq, hR3.2.2.2.2.2 j0 a] at hc2_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc2_mem
        rcases hc2_mem with h | h <;> exact h1_no_c _ (h ▸ h12_adj)
  have hc2_priv : c_new 2 ∈ privNbrs G R3 (c_new 3) := by
    rw [← (hpriv_indep hR3 j0 _ hc3_R3).1, hpriv_n3]; simp
  have hc4_priv : c_new 4 ∈ privNbrs G R3 (c_new 3) := by
    rw [← (hpriv_indep hR3 j0 _ hc3_R3).1, hpriv_n3]; simp
  have hdisj_cnew : ∀ a : Fin t, ∀ i k : Fin 7, T.c a i ≠ c_new k := by
    intro a i k heq
    fin_cases k
    · exact hR3.1 a i (heq.symm ▸ hc0_R3)
    · exact isRstar_c_not_adj_R hR3 a i hc0_R3 (heq ▸ (mem_privNbrs.mp hc1_priv).1)
    · exact isRstar_c_not_adj_R hR3 a i hc3_R3 (heq ▸ (mem_privNbrs.mp hc2_priv).1)
    · exact hR3.1 a i (heq.symm ▸ hc3_R3)
    · exact isRstar_c_not_adj_R hR3 a i hc3_R3 (heq ▸ (mem_privNbrs.mp hc4_priv).1)
    · exact hR3.2.1 a i (heq.symm ▸ hc5_Z3')
    · exact isRstar_c_not_adj_R hR3 a i hc0_R3 (heq ▸ (mem_privNbrs.mp hc6_priv).1)
  -- Define R_new and Z_new by removing {c_new 0, c_new 3} from R3 and c_new 5 from Z3
  let R_new : Finset V := (R3.erase (c_new 0)).erase (c_new 3)
  let Z_new : Finset V := Z3.erase (c_new 5)
  have hc_not_Rnew : ∀ k : Fin 7, c_new k ∉ R_new := fun k hk => by
    have hkR3 : c_new k ∈ R3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    have hD_sub : R3 ⊆ D3 := Finset.subset_union_left
    have hmem : c_new k ∈ R_big ∪ {c_new 0, c_new 3} := hD3_eq ▸ hD_sub hkR3
    rcases Finset.mem_union.mp hmem with hb | hc
    · exact hdisjR_b k hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 h
      · exact (Finset.mem_erase.mp hk).1 h
  have hc_not_Znew : ∀ k : Fin 7, c_new k ∉ Z_new := fun k hk => by
    have hkZ3 : c_new k ∈ Z3 := (Finset.mem_erase.mp hk).2
    have hmem : c_new k ∈ insert (c_new 5) Z_big := by
      rw [← hZ3_eq, hR3.2.2.2.1 j0]; exact Finset.mem_union_left _ hkZ3
    rcases Finset.mem_insert.mp hmem with h | hb
    · exact (Finset.mem_erase.mp hk).1 h
    · exact hdisjZ_b k hb
  -- Rotation step preserving IsRstar for (R_new ∪ {c_new l, c_new (l+3)}, insert (c_new (l+5)) Z_new)!
  have hrot_Rstar : ∀ l : Fin 7,
      (IsRstar T (R_new ∪ {c_new l, c_new (l + 3)}) (insert (c_new (l + 5)) Z_new) ∧
       privNbrs G (R_new ∪ {c_new l, c_new (l + 3)}) (c_new l) = {c_new (l + 6), c_new (l + 1)} ∧
       privNbrs G (R_new ∪ {c_new l, c_new (l + 3)}) (c_new (l + 3)) = {c_new (l + 2), c_new (l + 4)}) →
      (IsRstar T (R_new ∪ {c_new (l + 5), c_new (l + 5 + 3)}) (insert (c_new (l + 5 + 5)) Z_new) ∧
       privNbrs G (R_new ∪ {c_new (l + 5), c_new (l + 5 + 3)}) (c_new (l + 5)) = {c_new (l + 5 + 6), c_new (l + 5 + 1)} ∧
       privNbrs G (R_new ∪ {c_new (l + 5), c_new (l + 5 + 3)}) (c_new (l + 5 + 3)) = {c_new (l + 5 + 2), c_new (l + 5 + 4)}) := by
    intro l ⟨hRl, hp0l, hp3l⟩
    let Rl := R_new ∪ ({c_new l, c_new (l + 3)} : Finset V)
    let Zl := insert (c_new (l + 5)) Z_new
    have hcl_R : c_new l ∈ Rl := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hcl3_R : c_new (l + 3) ∈ Rl := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h6_adj_5 : G.Adj (c_new (l + 6)) (c_new (l + 5)) := by
      have h : (l + 5 : Fin 7) + 1 = l + 6 := by fin_cases l <;> decide
      exact (h ▸ hadj_n (l + 5)).symm
    have h6_act : c_new (l + 6) ∈ actRest G Rl Zl (c_new l) :=
      Finset.mem_filter.mpr ⟨by rw [hp0l]; simp, c_new (l + 5), Finset.mem_insert_self _ _, h6_adj_5⟩
    have h1_notAct : c_new (l + 1) ∉ actRest G Rl Zl (c_new l) := by
      obtain ⟨w, hw⟩ := priv_sdiff_act_nonempty hg hwvc (hRl.2.2.1 j0) (Finset.mem_union_left _ hcl_R)
      rw [Finset.mem_sdiff, (hpriv_indep hRl j0 _ hcl_R).1, (hpriv_indep hRl j0 _ hcl_R).2, hp0l] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl
      · exact absurd h6_act hw.2
      · exact hw.2
    have hact_eq : actRest G Rl Zl (c_new l) = {c_new (l + 6)} := by
      ext x; rw [Finset.mem_singleton]
      constructor
      · intro hx; have hxE := (Finset.mem_filter.mp hx).1; rw [hp0l] at hxE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxE
        rcases hxE with rfl | rfl; rfl; exact absurd hx h1_notAct
      · rintro rfl; exact h6_act
    have hdiff_l : privNbrs G Rl (c_new l) \ actRest G Rl Zl (c_new l) = {c_new (l + 1)} := by
      rw [hp0l, hact_eq]
      have hne : c_new (l + 6) ≠ c_new (l + 1) := fun h => by have := hinj_n h; revert this; fin_cases l <;> decide
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
      · rintro rfl; exact ⟨Or.inr rfl, hne.symm⟩
    obtain ⟨hR_next, hBj_eq⟩ := hallk_Rstar hRl (c_new l) hcl_R (c_new (l + 1)) hdiff_l
      (fun _ => c_new (l + 5))
      (fun _ _ => Finset.mem_insert_self _ _)
      (fun p hp => by rw [hact_eq, Finset.mem_singleton] at hp; subst hp; exact h6_adj_5)
    have hZset_eq : (actRest G Rl Zl (c_new l)).image (fun _ => c_new (l + 5)) = {c_new (l + 5)} := by
      rw [hact_eq]; simp
    let Xl : Finset V := insert (c_new (l + 1)) ((actRest G Rl Zl (c_new l)).image (fun _ => c_new (l + 5)))
    let Bl := (Rl.erase (c_new l)).filter (fun d => ∀ x ∈ privNbrs G Rl d, x ∈ Xl ∨ ∃ y ∈ Xl, G.Adj y x)
    have hBl_card : Bl.card = 1 := by
      have hpj := (hpriv_indep hRl j0 _ hcl_R).1
      have haj := (hpriv_indep hRl j0 _ hcl_R).2
      obtain ⟨_, _, _, _, _, _, hBc, _, _⟩ :=
        all_k_exchange hg hwvc (hRl.2.2.1 j0) (Finset.mem_union_left _ hcl_R)
          (hpj ▸ (by rw [hp0l]; simp : c_new (l + 1) ∈ privNbrs G Rl (c_new l)))
          (haj ▸ h1_notAct) (fun _ => c_new (l + 5))
          (fun _ _ => by rw [hRl.2.2.2.1 j0]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          (fun p hp => by rw [haj, hact_eq, Finset.mem_singleton] at hp; subst hp; exact h6_adj_5)
      have hcard_eq : Bl.card = (actNbrs G (R_new ∪ {c_new l, c_new (l + 3)} ∪ tupleCset T.c j0) (c_new l)).card := by
        rw [← hBc]
        congr 1
        have haj' : actNbrs G (R_new ∪ {c_new l, c_new (l + 3)} ∪ tupleCset T.c j0) (c_new l) =
            actRest G (R_new ∪ {c_new l, c_new (l + 3)}) (insert (c_new (l + 5)) Z_new) (c_new l) := haj
        ext d
        have := Finset.ext_iff.mp (hBj_eq j0) d
        simpa only [Bl, Xl, Rl, Zl, Finset.mem_filter, haj'] using this.symm
      have hcard_act : (actNbrs G (R_new ∪ {c_new l, c_new (l + 3)} ∪ tupleCset T.c j0) (c_new l)).card = 1 := by
        change (actNbrs G (Rl ∪ tupleCset T.c j0) (c_new l)).card = 1
        rw [haj, hact_eq, Finset.card_singleton]
      exact hcard_eq.trans hcard_act
    have hcl3_Bl : c_new (l + 3) ∈ Bl := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
        have := hinj_n h; revert this; fin_cases l <;> decide, hcl3_R⟩, fun x hx => ?_⟩
      rw [hp3l] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · right; refine ⟨c_new (l + 1), Finset.mem_insert_self _ _, ?_⟩
        have h : (l + 1 : Fin 7) + 1 = l + 2 := by fin_cases l <;> decide
        exact h ▸ hadj_n (l + 1)
      · right; refine ⟨c_new (l + 5), Finset.mem_insert_of_mem (by rw [hZset_eq]; simp), ?_⟩
        have h : (l + 4 : Fin 7) + 1 = l + 5 := by fin_cases l <;> decide
        exact (h ▸ hadj_n (l + 4)).symm
    have hBl_eq : Bl = {c_new (l + 3)} := by
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBl_card
      have := hcl3_Bl; rw [hb, Finset.mem_singleton] at this; rw [hb, this]
    have h53 : l + 5 + 3 = l + 1 := by fin_cases l <;> decide
    have h55 : l + 5 + 5 = l + 3 := by fin_cases l <;> decide
    have hRnext_eq : (Rl \ insert (c_new l) Bl) ∪ Xl = R_new ∪ {c_new (l + 5), c_new (l + 5 + 3)} := by
      rw [h53, hBl_eq]
      have hXeq : Xl = {c_new (l + 1), c_new (l + 5)} := by simp only [Xl, hZset_eq]
      rw [hXeq]; ext x
      simp only [Rl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hxR | hx0 | hx3, hnot⟩ | hx1 | hx5)
        · exact Or.inl hxR
        · exact absurd (Or.inl hx0) hnot
        · exact absurd (Or.inr hx3) hnot
        · exact Or.inr (Or.inr hx1)
        · exact Or.inr (Or.inl hx5)
      · rintro (hxR | rfl | rfl)
        · refine Or.inl ⟨Or.inl hxR, ?_⟩
          rintro (rfl | rfl); exact hc_not_Rnew l hxR; exact hc_not_Rnew (l + 3) hxR
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    have hZnext_eq : Bl ∪ (Zl \ ((actRest G Rl Zl (c_new l)).image (fun _ => c_new (l + 5)))) =
        insert (c_new (l + 5 + 5)) Z_new := by
      rw [h55, hBl_eq, hZset_eq]; ext x
      simp only [Zl, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨rfl | hxZ, hne⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr hxZ
      · rintro (rfl | hxZ)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr hxZ, fun h => hc_not_Znew (l + 5) (h ▸ hxZ)⟩
    have hR_next' : IsRstar T (R_new ∪ {c_new (l + 5), c_new (l + 5 + 3)}) (insert (c_new (l + 5 + 5)) Z_new) := by
      rw [← hRnext_eq, ← hZnext_eq]; exact hR_next
    -- And rotC7_step on j0 gives privNbrs of c_new (l+5) and c_new (l+5+3)!
    have hstep_j0 := rotC7_step hg hwvc (R := R_new ∪ tupleCset T.c j0) (Zrest := Z_new ∪ tupleZcyc T.c j0)
      hinj_n hadj_n
      (fun k hk => by
        rcases Finset.mem_union.mp hk with h1 | h2
        · exact hc_not_Rnew k h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨a, _, ha⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with h | h; exact hdisj_cnew a (j0 a) k h.symm; exact hdisj_cnew a (j0 a + 3) k h.symm)
      (fun k hk => by
        rcases Finset.mem_union.mp hk with h1 | h2
        · exact hc_not_Znew k h1
        · rcases Finset.mem_image.mp h2 with ⟨a, _, h⟩; exact hdisj_cnew a (j0 a + 5) k h)
      (j := l)
      (by
        have h : (R_new ∪ tupleCset T.c j0) ∪ {c_new l, c_new (l + 3)} = Rl ∪ tupleCset T.c j0 := by
          simp only [Rl, Finset.union_assoc, Finset.union_comm (tupleCset T.c j0)]
        rw [h]; exact hRl.2.2.1 j0)
      (by
        have h : (R_new ∪ tupleCset T.c j0) ∪ {c_new l, c_new (l + 3)} = Rl ∪ tupleCset T.c j0 := by
          simp only [Rl, Finset.union_assoc, Finset.union_comm (tupleCset T.c j0)]
        rw [h, hRl.2.2.2.1 j0]; ext x; simp)
      (by
        have h : (R_new ∪ tupleCset T.c j0) ∪ {c_new l, c_new (l + 3)} = Rl ∪ tupleCset T.c j0 := by
          simp only [Rl, Finset.union_assoc, Finset.union_comm (tupleCset T.c j0)]
        rw [h, (hpriv_indep hRl j0 _ hcl_R).1, hp0l])
      (by
        have h : (R_new ∪ tupleCset T.c j0) ∪ {c_new l, c_new (l + 3)} = Rl ∪ tupleCset T.c j0 := by
          simp only [Rl, Finset.union_assoc, Finset.union_comm (tupleCset T.c j0)]
        rw [h, (hpriv_indep hRl j0 _ hcl3_R).1, hp3l])
    have hcomm : (R_new ∪ tupleCset T.c j0) ∪ {c_new (l + 5), c_new (l + 5 + 3)} =
        (R_new ∪ {c_new (l + 5), c_new (l + 5 + 3)}) ∪ tupleCset T.c j0 := by
      simp only [Finset.union_assoc, Finset.union_comm (tupleCset T.c j0)]
    have hp5 := hstep_j0.2.2.1
    have hp1 := hstep_j0.2.2.2
    rw [hcomm, (hpriv_indep hR_next' j0 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))).1] at hp5
    rw [hcomm, (hpriv_indep hR_next' j0 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1] at hp1
    exact ⟨hR_next', hp5, hp1⟩
  have hR3_eq : R_new ∪ {c_new 0, c_new 3} = R3 := by
    ext x; simp only [R_new, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, _, hx⟩ | rfl | rfl); exact hx; exact hc0_R3; exact hc3_R3
    · intro hx; by_cases h1 : x = c_new 0; exact Or.inr (Or.inl h1)
      by_cases h2 : x = c_new 3; exact Or.inr (Or.inr h2); exact Or.inl ⟨h2, h1, hx⟩
  have hZ3_eq' : insert (c_new 5) Z_new = Z3 := Finset.insert_erase hc5_Z3'
  have hbase0 : IsRstar T (R_new ∪ {c_new 0, c_new (0 + 3)}) (insert (c_new (0 + 5)) Z_new) ∧
      privNbrs G (R_new ∪ {c_new 0, c_new (0 + 3)}) (c_new 0) = {c_new (0 + 6), c_new (0 + 1)} ∧
      privNbrs G (R_new ∪ {c_new 0, c_new (0 + 3)}) (c_new (0 + 3)) = {c_new (0 + 2), c_new (0 + 4)} := by
    refine ⟨by simpa [hR3_eq, hZ3_eq'] using hR3, ?_, ?_⟩
    · simpa [hR3_eq] using (by rw [← (hpriv_indep hR3 j0 _ hc0_R3).1, hpriv_n0] : privNbrs G R3 (c_new 0) = {c_new 6, c_new 1})
    · simpa [hR3_eq] using (by rw [← (hpriv_indep hR3 j0 _ hc3_R3).1, hpriv_n3] : privNbrs G R3 (c_new 3) = {c_new 2, c_new 4})
  have hl5 := hrot_Rstar 0 hbase0
  have hl3 := hrot_Rstar 5 hl5
  have hl1 := hrot_Rstar 3 hl3
  have hl6 := hrot_Rstar 1 hl1
  have hl4 := hrot_Rstar 6 hl6
  have hl2 := hrot_Rstar 4 hl4
  have hall_l : ∀ l : Fin 7,
      IsRstar T (R_new ∪ {c_new l, c_new (l + 3)}) (insert (c_new (l + 5)) Z_new) ∧
      privNbrs G (R_new ∪ {c_new l, c_new (l + 3)}) (c_new l) = {c_new (l + 6), c_new (l + 1)} ∧
      privNbrs G (R_new ∪ {c_new l, c_new (l + 3)}) (c_new (l + 3)) = {c_new (l + 2), c_new (l + 4)} := by
    intro l; fin_cases l
    · exact hbase0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
    · exact hl5
    · exact hl6
  -- Assemble RotC7Tuple G (t + 1) using Fin.lastCases!
  let c_ext : Fin (t + 1) → Fin 7 → V := Fin.lastCases c_new T.c
  have hCset_ext : ∀ j : Fin (t + 1) → Fin 7,
      R_new ∪ tupleCset c_ext j =
      (R_new ∪ {c_new (j (Fin.last t)), c_new (j (Fin.last t) + 3)}) ∪ tupleCset T.c (fun a => j a.castSucc) := by
    intro j
    ext x
    simp only [tupleCset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hxR | ⟨a, ha⟩)
      · exact Or.inl (Or.inl hxR)
      · refine Fin.lastCases ?_ ?_ a ha
        · intro h; simp only [c_ext, Fin.lastCases_last] at h; exact Or.inl (Or.inr h)
        · intro b h; simp only [c_ext, Fin.lastCases_castSucc] at h; exact Or.inr ⟨b, h⟩
    · rintro ((hxR | hlast) | ⟨b, hb⟩)
      · exact Or.inl hxR
      · exact Or.inr ⟨Fin.last t, by simp [c_ext, hlast]⟩
      · exact Or.inr ⟨b.castSucc, by simp [c_ext, hb]⟩
  have hZcyc_ext : ∀ j : Fin (t + 1) → Fin 7,
      Z_new ∪ tupleZcyc c_ext j =
      insert (c_new (j (Fin.last t) + 5)) Z_new ∪ tupleZcyc T.c (fun a => j a.castSucc) := by
    intro j
    ext x
    simp only [tupleZcyc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (hxZ | ⟨a, ha⟩)
      · exact Or.inl (Or.inr hxZ)
      · refine Fin.lastCases ?_ ?_ a ha
        · intro h; simp only [c_ext, Fin.lastCases_last] at h; exact Or.inl (Or.inl h.symm)
        · intro b h; simp only [c_ext, Fin.lastCases_castSucc] at h; exact Or.inr ⟨b, h⟩
    · rintro ((rfl | hxZ) | ⟨b, hb⟩)
      · exact Or.inr ⟨Fin.last t, by simp [c_ext]⟩
      · exact Or.inl hxZ
      · exact Or.inr ⟨b.castSucc, by simp [c_ext, hb]⟩
  refine ⟨⟨c_ext, R_new, Z_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a; refine Fin.lastCases ?_ ?_ a
    · simpa [c_ext] using hinj_n
    · intro b; simpa [c_ext] using T.inj b
  · intro a b hab i k
    refine Fin.lastCases (fun h => ?_) (fun a' h => ?_) a hab
    · refine Fin.lastCases (fun h' => absurd rfl h') (fun b' _ => ?_) b h
      simp only [c_ext, Fin.lastCases_last, Fin.lastCases_castSucc]; exact (hdisj_cnew b' k i).symm
    · refine Fin.lastCases (fun _ => ?_) (fun b' h' => ?_) b h
      · simp only [c_ext, Fin.lastCases_last, Fin.lastCases_castSucc]; exact hdisj_cnew a' i k
      · simp only [c_ext, Fin.lastCases_castSucc]
        exact T.disj_cc a' b' (fun heq => h' (congrArg Fin.castSucc heq)) i k
  · intro a i; refine Fin.lastCases ?_ ?_ a
    · simpa [c_ext] using hadj_n i
    · intro b; simpa [c_ext] using T.adj b i
  · intro a i; refine Fin.lastCases ?_ ?_ a
    · simpa [c_ext] using hc_not_Rnew i
    · intro b; simp only [c_ext, Fin.lastCases_castSucc]
      exact fun h => hR3.1 b i (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  · intro a i; refine Fin.lastCases ?_ ?_ a
    · simpa [c_ext] using hc_not_Znew i
    · intro b; simp only [c_ext, Fin.lastCases_castSucc]
      exact fun h => hR3.2.1 b i (Finset.mem_erase.mp h).2
  · intro j; rw [hCset_ext j]; exact (hall_l (j (Fin.last t))).1.2.2.1 (fun a => j a.castSucc)
  · intro j; rw [hCset_ext j, hZcyc_ext j]; exact (hall_l (j (Fin.last t))).1.2.2.2.1 (fun a => j a.castSucc)
  · intro j a; rw [hCset_ext j]
    refine Fin.lastCases ?_ ?_ a
    · simp only [c_ext, Fin.lastCases_last]
      rw [(hpriv_indep (hall_l (j (Fin.last t))).1 (fun b => j b.castSucc) _
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))).1]
      exact (hall_l (j (Fin.last t))).2.1
    · intro b; simp only [c_ext, Fin.lastCases_castSucc]
      exact (hall_l (j (Fin.last t))).1.2.2.2.2.1 (fun x => j x.castSucc) b
  · intro j a; rw [hCset_ext j]
    refine Fin.lastCases ?_ ?_ a
    · simp only [c_ext, Fin.lastCases_last]
      rw [(hpriv_indep (hall_l (j (Fin.last t))).1 (fun b => j b.castSucc) _
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1]
      exact (hall_l (j (Fin.last t))).2.2
    · intro b; simp only [c_ext, Fin.lastCases_castSucc]
      exact (hall_l (j (Fin.last t))).1.2.2.2.2.2 (fun x => j x.castSucc) b

/-- Escaping Case II: there exists a RotC7 with a vertex w₀ in W 0 that is a private R-neighbor of some u in R. -/
lemma exists_singleton_W_rotC7 (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G)
    (hZne : ∀ D : Finset V, IsMaxDom G D → (undomSet G D).Nonempty) :
    ∃ C : RotC7 G, ∃ u ∈ C.R, ∃ w₀ ∈ privNbrs G C.R u, w₀ ∈ C.W 0 := by
  classical
  have hex_t : ∃ t, 1 ≤ t ∧ Nonempty (RotC7Tuple G t) := by
    obtain ⟨C⟩ := exists_rotC7 hg hdeg hwvc hZne
    exact ⟨1, le_refl 1, rotC7Tuple_of_rotC7 C⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun t => 1 ≤ t ∧ Nonempty (RotC7Tuple G t))
  have hSne : S.Nonempty := by
    obtain ⟨t, ht1, ⟨T⟩⟩ := hex_t
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (rotC7Tuple_card_le T)), ht1, ⟨T⟩⟩⟩
  obtain ⟨t_max, ht_mem, ht_max⟩ := Finset.exists_max_image S id hSne
  obtain ⟨ht1, ⟨T⟩⟩ := (Finset.mem_filter.mp ht_mem).2
  have hnotII : ¬ (∀ R' Z', IsRstar T R' Z' → ∀ a : Fin t_max, ∀ i : Fin 7,
      ∀ w ∈ tupleW G T.c a i, 2 ≤ (R'.filter (fun r => G.Adj r w)).card) := by
    intro hCaseII
    obtain ⟨T'⟩ := extend_rotC7Tuple_of_caseII hg hdeg hwvc (by omega) T hCaseII
    have hmem' : t_max + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (rotC7Tuple_card_le T')), by omega, ⟨T'⟩⟩
    have hle := ht_max (t_max + 1) hmem'
    simp at hle
  push Not at hnotII
  obtain ⟨R', Z', hR', a, i, w, hw, hlt2⟩ := hnotII
  obtain ⟨j_av, hja, _, hno_c, _, hneR'⟩ := tupleW_avoid_j hg hR' hw
  have hcard1 : (R'.filter (fun r => G.Adj r w)).card = 1 := by
    have hpos := Finset.card_pos.mpr hneR'; omega
  obtain ⟨u, hu_sing⟩ := Finset.card_eq_one.mp hcard1
  have hu_mem : u ∈ R'.filter (fun r => G.Adj r w) := by rw [hu_sing]; exact Finset.mem_singleton_self u
  obtain ⟨huR', huw⟩ := Finset.mem_filter.mp hu_mem
  -- Freeze all b != a at j_av b to obtain a single RotC7, then shift by i!
  let R_frz : Finset V := R' ∪ (Finset.univ.erase a).biUnion (fun b => ({T.c b (j_av b), T.c b (j_av b + 3)} : Finset V))
  let Z_frz : Finset V := Z' ∪ (Finset.univ.erase a).image (fun b => T.c b (j_av b + 5))
  have hD_frz : ∀ k : Fin 7,
      R_frz ∪ {T.c a k, T.c a (k + 3)} = R' ∪ tupleCset T.c (Function.update j_av a k) := by
    intro k; ext x
    simp only [R_frz, tupleCset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((hxR | ⟨b, hba, hb⟩) | hxA)
      · exact Or.inl hxR
      · exact Or.inr ⟨b, by simpa [Function.update, hba] using hb⟩
      · exact Or.inr ⟨a, by simpa [Function.update] using hxA⟩
    · rintro (hxR | ⟨b, hb⟩)
      · exact Or.inl (Or.inl hxR)
      · by_cases hba : b = a
        · subst hba; exact Or.inr (by simpa [Function.update] using hb)
        · exact Or.inl (Or.inr ⟨b, hba, by simpa [Function.update, hba] using hb⟩)
  have hZ_frz : ∀ k : Fin 7,
      insert (T.c a (k + 5)) Z_frz = Z' ∪ tupleZcyc T.c (Function.update j_av a k) := by
    intro k; ext x
    simp only [Z_frz, tupleZcyc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, true_and]
    constructor
    · rintro (rfl | hxZ | ⟨b, hba, rfl⟩)
      · exact Or.inr ⟨a, by simp [Function.update]⟩
      · exact Or.inl hxZ
      · exact Or.inr ⟨b, by simp [Function.update, hba]⟩
    · rintro (hxZ | ⟨b, rfl⟩)
      · exact Or.inr (Or.inl hxZ)
      · by_cases hba : b = a
        · subst hba; exact Or.inl (by simp [Function.update])
        · exact Or.inr (Or.inr ⟨b, hba, by simp [Function.update, hba]⟩)
  let C0 : RotC7 G := {
    c := T.c a
    R := R_frz
    Zrest := Z_frz
    inj := T.inj a
    adj := T.adj a
    disj_R := fun k hk => by
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact hR'.1 a k h1
      · rcases Finset.mem_biUnion.mp h2 with ⟨b, hb, hmem⟩
        have hba := (Finset.mem_erase.mp hb).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact T.disj_cc a b hba.symm k (j_av b) h
        · exact T.disj_cc a b hba.symm k (j_av b + 3) h
    disj_Z := fun k hk => by
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact hR'.2.1 a k h1
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, h⟩
        exact T.disj_cc a b (Finset.mem_erase.mp hb).1.symm k (j_av b + 5) h.symm
    rot_max := fun k => by rw [hD_frz k]; exact hR'.2.2.1 (Function.update j_av a k)
    rot_undom := fun k => by rw [hD_frz k, hZ_frz k]; exact hR'.2.2.2.1 (Function.update j_av a k)
    rot_priv0 := fun k => by
      rw [hD_frz k]; simpa [Function.update] using hR'.2.2.2.2.1 (Function.update j_av a k) a
    rot_priv3 := fun k => by
      rw [hD_frz k]; simpa [Function.update] using hR'.2.2.2.2.2 (Function.update j_av a k) a
  }
  let C := C0.shift i
  have huC : u ∈ C.R := Finset.mem_union_left _ huR'
  have hw_priv : w ∈ privNbrs G C.R u := by
    rw [mem_privNbrs]
    refine ⟨huw, fun r hr hru hrw => ?_⟩
    rcases Finset.mem_union.mp hr with hr1 | hr2
    · have : r ∈ R'.filter (fun x => G.Adj x w) := Finset.mem_filter.mpr ⟨hr1, hrw⟩
      rw [hu_sing, Finset.mem_singleton] at this; exact hru this
    · rcases Finset.mem_biUnion.mp hr2 with ⟨b, _, hb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact (hno_c b).1 hrw
      · exact (hno_c b).2 hrw
  have hw_W0 : w ∈ C.W 0 := by
    change w ∈ G.neighborFinset (T.c a (0 + i)) \ Finset.univ.image (fun m : Fin 7 => T.c a (m + i))
    rw [zero_add, Finset.mem_sdiff]
    refine ⟨(Finset.mem_sdiff.mp hw).1, fun h => ?_⟩
    rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨m + i, Finset.mem_univ _, hm⟩)
  exact ⟨C, u, huC, w, hw_priv, hw_W0⟩

end RotatingC7

/-! ## Section 4: Rotating 7-Cycle Geometry, Tight Vertices, and Final Contradiction -/

section FinalBridge

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma RotC7.c_not_adj_R (C : RotC7 G) (i : Fin 7) {r : V} (hr : r ∈ C.R) :
    ¬ G.Adj r (C.c i) := by
  have h25 : (i + 2 : Fin 7) + 5 = i := by fin_cases i <;> decide
  have hcZ : C.c i ∈ undomSet G (C.D (i + 2)) := by
    rw [RotC7.D, C.rot_undom (i + 2), h25]; exact Finset.mem_insert_self _ _
  exact (mem_undomSet.mp hcZ).2 r (Finset.mem_union_left _ hr)

lemma RotC7.c_not_adj_Zrest (C : RotC7 G) (i : Fin 7) {z : V} (hz : z ∈ C.Zrest) :
    ¬ G.Adj (C.c i) z := by
  have h25 : (i + 2 : Fin 7) + 5 = i := by fin_cases i <;> decide
  have hcZ : C.c i ∈ undomSet G (C.D (i + 2)) := by
    rw [RotC7.D, C.rot_undom (i + 2), h25]; exact Finset.mem_insert_self _ _
  have hzZ : z ∈ undomSet G (C.D (i + 2)) := by
    rw [RotC7.D, C.rot_undom (i + 2)]; exact Finset.mem_insert_of_mem hz
  exact (isVeDominating_iff_undom_indep.mp (C.rot_max (i + 2)).1.2.1) hcZ hzZ
    (fun h => C.disj_Z i (h ▸ hz))

lemma RotC7.R_not_adj_Zrest (C : RotC7 G) {r z : V} (hr : r ∈ C.R) (hz : z ∈ C.Zrest) :
    ¬ G.Adj r z := by
  have hzZ : z ∈ undomSet G (C.D 0) := by
    rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem hz
  exact (mem_undomSet.mp hzZ).2 r (Finset.mem_union_left _ hr)

lemma RotC7.c_adj_iff (hg : (7 : ℕ∞) ≤ G.egirth) (C : RotC7 G) (i j : Fin 7) :
    G.Adj (C.c i) (C.c j) ↔ j = i + 1 ∨ j = i + 6 := by
  constructor
  · intro hij
    have hd : j - i = 0 ∨ j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
      generalize j - i = x; fin_cases x <;> simp
    have hj : j = i + (j - i) := (by rw [add_comm, sub_add_cancel] : i + (j - i) = j).symm
    rcases hd with h | h | h | h | h | h | h
    · rw [hj, h, add_zero] at hij; exact absurd hij (G.loopless.irrefl _)
    · left; rw [hj, h]
    · exfalso; rw [hj, h] at hij
      have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
      exact no_cycle_3 hg (C.adj i) (h12 ▸ C.adj (i + 1)) hij.symm
    · exfalso; rw [hj, h] at hij
      have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
      have h23 : (i + 2 : Fin 7) + 1 = i + 3 := by fin_cases i <;> decide
      exact no_cycle_4 hg
        (fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide)
        (fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide)
        (C.adj i) (h12 ▸ C.adj (i + 1)) (h23 ▸ C.adj (i + 2)) hij.symm
    · exfalso; rw [hj, h] at hij
      have h45 : (i + 4 : Fin 7) + 1 = i + 5 := by fin_cases i <;> decide
      have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
      have h60 : (i + 6 : Fin 7) + 1 = i := by fin_cases i <;> decide
      exact no_cycle_4 hg
        (fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide)
        (fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide)
        hij (h45 ▸ C.adj (i + 4)) (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i)
    · exfalso; rw [hj, h] at hij
      have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
      exact no_cycle_3 hg hij (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i)
    · right; rw [hj, h]
  · rintro (rfl | rfl)
    · exact C.adj i
    · exact (fin7_adj_prev C.adj i).symm

lemma RotC7.mem_W (C : RotC7 G) {i : Fin 7} {w : V} :
    w ∈ C.W i ↔ G.Adj (C.c i) w ∧ ∀ m : Fin 7, w ≠ C.c m := by
  simp only [RotC7.W, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_image,
    Finset.mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm => h2 m hm.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm => h2 m hm.symm⟩

lemma RotC7.mem_W_all (C : RotC7 G) {w : V} :
    w ∈ C.W_all ↔ ∃ i : Fin 7, w ∈ C.W i := by
  simp [RotC7.W_all]

lemma RotC7.W_disjoint (hg : (7 : ℕ∞) ≤ G.egirth) (C : RotC7 G) {i j : Fin 7} (hij : i ≠ j) :
    Disjoint (C.W i) (C.W j) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [C.mem_W] at h1 h2
  have hd : j - i = 0 ∨ j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
    generalize j - i = x; fin_cases x <;> simp
  have hj : j = i + (j - i) := (by rw [add_comm, sub_add_cancel] : i + (j - i) = j).symm
  rcases hd with h | h | h | h | h | h | h
  · have hji : j = i := by rw [hj, h, add_zero]
    exact hij hji.symm
  · rw [hj, h] at h2; exact no_cycle_3 hg h1.1 h2.1.symm (C.adj i).symm
  · rw [hj, h] at h2
    have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
    exact no_cycle_4 hg (fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide)
      (h1.2 (i + 1)).symm (C.adj i) (h12 ▸ C.adj (i + 1)) h2.1 h1.1.symm
  · rw [hj, h] at h2
    have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
    have h23 : (i + 2 : Fin 7) + 1 = i + 3 := by fin_cases i <;> decide
    have hnd : [C.c (i + 1), C.c (i + 2), C.c (i + 3), w, C.c i].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          (h1.2 (i + 1)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          (h1.2 (i + 2)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨(h1.2 (i + 3)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        h1.2 i⟩
    exact no_cycle_5 hg hnd (C.adj i) (h12 ▸ C.adj (i + 1)) (h23 ▸ C.adj (i + 2)) h2.1 h1.1.symm
  · rw [hj, h] at h2
    have h45 : (i + 4 : Fin 7) + 1 = i + 5 := by fin_cases i <;> decide
    have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
    have h60 : (i + 6 : Fin 7) + 1 = i := by fin_cases i <;> decide
    have hnd : [C.c (i + 4), C.c (i + 5), C.c (i + 6), C.c i, w].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 4)).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 5)).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 6)).symm⟩,
        (h1.2 i).symm⟩
    exact no_cycle_5 hg hnd h2.1.symm (h45 ▸ C.adj (i + 4)) (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i) h1.1
  · rw [hj, h] at h2
    have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
    exact no_cycle_4 hg (fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide)
      (h1.2 (i + 6)) h1.1 h2.1.symm (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i)
  · rw [hj, h] at h2
    exact no_cycle_3 hg h1.1 h2.1.symm (fin7_adj_prev C.adj i)

lemma RotC7.W_indep (hg : (7 : ℕ∞) ≤ G.egirth) (C : RotC7 G) :
    G.IsIndepSet (C.W_all : Set V) := by
  intro w₁ hw₁ w₂ hw₂ hne hadj
  rw [Finset.mem_coe, C.mem_W_all] at hw₁ hw₂
  obtain ⟨i, h1⟩ := hw₁
  obtain ⟨j, h2⟩ := hw₂
  rw [C.mem_W] at h1 h2
  have hd : j - i = 0 ∨ j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
    generalize j - i = x; fin_cases x <;> simp
  have hj : j = i + (j - i) := (by rw [add_comm, sub_add_cancel] : i + (j - i) = j).symm
  rcases hd with h | h | h | h | h | h | h
  · rw [hj, h, add_zero] at h2; exact no_cycle_3 hg h1.1 hadj h2.1.symm
  · rw [hj, h] at h2
    exact no_cycle_4 hg (h2.2 i).symm (h1.2 (i + 1)).symm (C.adj i) h2.1 hadj.symm h1.1.symm
  · rw [hj, h] at h2
    have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
    have hnd : [C.c (i + 1), C.c (i + 2), w₂, w₁, C.c i].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          (h2.2 (i + 1)).symm, (h1.2 (i + 1)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨(h2.2 (i + 2)).symm, (h1.2 (i + 2)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨hne.symm, h2.2 i⟩, h1.2 i⟩
    exact no_cycle_5 hg hnd (C.adj i) (h12 ▸ C.adj (i + 1)) h2.1 hadj.symm h1.1.symm
  · rw [hj, h] at h2
    have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
    have h23 : (i + 2 : Fin 7) + 1 = i + 3 := by fin_cases i <;> decide
    have hnd : [C.c (i + 1), C.c (i + 2), C.c (i + 3), w₂, w₁, C.c i].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          (h2.2 (i + 1)).symm, (h1.2 (i + 1)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          (h2.2 (i + 2)).symm, (h1.2 (i + 2)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨(h2.2 (i + 3)).symm, (h1.2 (i + 3)).symm, fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide⟩,
        ⟨hne.symm, h2.2 i⟩, h1.2 i⟩
    exact no_cycle_6 hg hnd (C.adj i) (h12 ▸ C.adj (i + 1)) (h23 ▸ C.adj (i + 2)) h2.1 hadj.symm h1.1.symm
  · rw [hj, h] at h2
    have h45 : (i + 4 : Fin 7) + 1 = i + 5 := by fin_cases i <;> decide
    have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
    have h60 : (i + 6 : Fin 7) + 1 = i := by fin_cases i <;> decide
    have hnd : [w₂, C.c (i + 4), C.c (i + 5), C.c (i + 6), C.c i, w₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨h2.2 (i + 4), h2.2 (i + 5), h2.2 (i + 6), h2.2 i, hne.symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 4)).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 5)).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 6)).symm⟩,
        (h1.2 i).symm⟩
    exact no_cycle_6 hg hnd hadj h2.1.symm (h45 ▸ C.adj (i + 4)) (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i) h1.1
  · rw [hj, h] at h2
    have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
    have hnd : [w₂, C.c (i + 5), C.c (i + 6), C.c i, w₁].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨h2.2 (i + 5), h2.2 (i + 6), h2.2 i, hne.symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 5)).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 6)).symm⟩,
        (h1.2 i).symm⟩
    exact no_cycle_5 hg hnd hadj h2.1.symm (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i) h1.1
  · rw [hj, h] at h2
    exact no_cycle_4 hg (h2.2 i).symm (h1.2 (i + 6)) h1.1 hadj h2.1.symm (fin7_adj_prev C.adj i)

lemma RotC7.common_nbr_W_dist (hg : (7 : ℕ∞) ≤ G.egirth) (C : RotC7 G)
    {u : V} (hu : ∀ m : Fin 7, u ≠ C.c m) {i j : Fin 7} {w₁ w₂ : V}
    (h1 : w₁ ∈ C.W i) (h2 : w₂ ∈ C.W j) (hu1 : G.Adj u w₁) (hu2 : G.Adj u w₂) (hne : w₁ ≠ w₂) :
    j = i + 3 ∨ j = i + 4 := by
  rw [C.mem_W] at h1 h2
  have hd : j - i = 0 ∨ j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
    generalize j - i = x; fin_cases x <;> simp
  have hj : j = i + (j - i) := (by rw [add_comm, sub_add_cancel] : i + (j - i) = j).symm
  rcases hd with h | h | h | h | h | h | h
  · exfalso; rw [hj, h, add_zero] at h2
    exact no_cycle_4 hg (hu i) hne hu1 h1.1.symm h2.1 hu2.symm
  · exfalso; rw [hj, h] at h2
    have hnd : [w₁, C.c i, C.c (i + 1), w₂, u].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨h1.2 i, h1.2 (i + 1), hne, G.ne_of_adj hu1.symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h2.2 i).symm, (hu i).symm⟩,
        ⟨(h2.2 (i + 1)).symm, (hu (i + 1)).symm⟩, G.ne_of_adj hu2.symm⟩
    exact no_cycle_5 hg hnd hu1 h1.1.symm (C.adj i) h2.1 hu2.symm
  · exfalso; rw [hj, h] at h2
    have h12 : (i + 1 : Fin 7) + 1 = i + 2 := by fin_cases i <;> decide
    have hnd : [w₁, C.c i, C.c (i + 1), C.c (i + 2), w₂, u].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨h1.2 i, h1.2 (i + 1), h1.2 (i + 2), hne, G.ne_of_adj hu1.symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h2.2 i).symm, (hu i).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h2.2 (i + 1)).symm, (hu (i + 1)).symm⟩,
        ⟨(h2.2 (i + 2)).symm, (hu (i + 2)).symm⟩, G.ne_of_adj hu2.symm⟩
    exact no_cycle_6 hg hnd hu1 h1.1.symm (C.adj i) (h12 ▸ C.adj (i + 1)) h2.1 hu2.symm
  · left; rw [hj, h]
  · right; rw [hj, h]
  · exfalso; rw [hj, h] at h2
    have h56 : (i + 5 : Fin 7) + 1 = i + 6 := by fin_cases i <;> decide
    have h60 : (i + 6 : Fin 7) + 1 = i := by fin_cases i <;> decide
    have hnd : [w₂, C.c (i + 5), C.c (i + 6), C.c i, w₁, u].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨h2.2 (i + 5), h2.2 (i + 6), h2.2 i, hne.symm, G.ne_of_adj hu2.symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide,
          fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 5)).symm, (hu (i + 5)).symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 6)).symm, (hu (i + 6)).symm⟩,
        ⟨(h1.2 i).symm, (hu i).symm⟩, G.ne_of_adj hu1.symm⟩
    exact no_cycle_6 hg hnd hu2 h2.1.symm (h56 ▸ C.adj (i + 5)) (fin7_adj_prev C.adj i) h1.1 hu1.symm
  · exfalso; rw [hj, h] at h2
    have hnd : [w₂, C.c (i + 6), C.c i, w₁, u].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨h2.2 (i + 6), h2.2 i, hne.symm, G.ne_of_adj hu2.symm⟩,
        ⟨fun h' => by have := C.inj h'; revert this; fin_cases i <;> decide, (h1.2 (i + 6)).symm, (hu (i + 6)).symm⟩,
        ⟨(h1.2 i).symm, (hu i).symm⟩, G.ne_of_adj hu1.symm⟩
    exact no_cycle_5 hg hnd hu2 h2.1.symm (fin7_adj_prev C.adj i) h1.1 hu1.symm

lemma RotC7.W_unique_nbr (hg : (7 : ℕ∞) ≤ G.egirth) (C : RotC7 G)
    {u : V} (hu : ∀ m : Fin 7, u ≠ C.c m) {i : Fin 7} {w₁ w₂ : V}
    (h1 : w₁ ∈ C.W i) (h2 : w₂ ∈ C.W i) (hu1 : G.Adj u w₁) (hu2 : G.Adj u w₂) : w₁ = w₂ := by
  by_contra hne
  rcases C.common_nbr_W_dist hg hu h1 h2 hu1 hu2 hne with h | h <;>
    (revert h; fin_cases i <;> decide)

lemma RotC7.mem_priv_D_iff (C : RotC7 G) (j : Fin 7) {u : V} (hu : u ∈ C.R) {x : V} :
    x ∈ privNbrs G (C.D j) u ↔ x ∈ privNbrs G C.R u ∧ x ∉ C.W j ∧ x ∉ C.W (j + 3) := by
  have hx_not_c : G.Adj u x → ∀ m : Fin 7, x ≠ C.c m := fun hux m hm =>
    C.c_not_adj_R m hu (hm ▸ hux)
  simp only [mem_privNbrs, RotC7.D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, C.mem_W]
  constructor
  · rintro ⟨hux, huniq⟩
    refine ⟨⟨hux, fun r hr hru => huniq r (Or.inl hr) hru⟩,
      fun h => huniq (C.c j) (Or.inr (Or.inl rfl)) (fun h' => C.disj_R j (h' ▸ hu)) h.1,
      fun h => huniq (C.c (j + 3)) (Or.inr (Or.inr rfl)) (fun h' => C.disj_R (j + 3) (h' ▸ hu)) h.1⟩
  · rintro ⟨⟨hux, huniq⟩, hnj, hnj3⟩
    refine ⟨hux, fun d hd hdu hdx => ?_⟩
    rcases hd with hdR | rfl | rfl
    · exact huniq d hdR hdu hdx
    · exact hnj ⟨hdx, hx_not_c hux⟩
    · exact hnj3 ⟨hdx, hx_not_c hux⟩

lemma RotC7.mem_act_D_iff (C : RotC7 G) (j : Fin 7) {u : V} (hu : u ∈ C.R) {x : V} :
    x ∈ actNbrs G (C.D j) u ↔ x ∈ privNbrs G (C.D j) u ∧ (x ∈ C.Arest u ∨ x ∈ C.W (j + 5)) := by
  simp only [mem_actNbrs, RotC7.D, C.rot_undom j, Finset.mem_insert, RotC7.Arest, Finset.mem_filter, C.mem_W]
  constructor
  · rintro ⟨hxD, z, rfl | hzZ, hxz⟩
    · have hux : G.Adj u x := (mem_privNbrs.mp hxD).1
      exact ⟨hxD, Or.inr ⟨hxz.symm, fun m hm => C.c_not_adj_R m hu (hm ▸ hux)⟩⟩
    · have hxR : x ∈ privNbrs G C.R u := ((C.mem_priv_D_iff j hu).mp hxD).1
      exact ⟨hxD, Or.inl ⟨hxR, z, hzZ, hxz⟩⟩
  · rintro ⟨hxD, ⟨_, z, hzZ, hxz⟩ | ⟨h5x, _⟩⟩
    · exact ⟨hxD, z, Or.inr hzZ, hxz⟩
    · exact ⟨hxD, C.c (j + 5), Or.inl rfl, h5x.symm⟩

lemma RotC7.mem_priv_sdiff_act_D_iff (C : RotC7 G) (j : Fin 7) {u : V} (hu : u ∈ C.R) {x : V} :
    x ∈ privNbrs G (C.D j) u \ actNbrs G (C.D j) u ↔
    x ∈ privNbrs G C.R u ∧ x ∉ C.Arest u ∧ x ∉ C.W j ∧ x ∉ C.W (j + 3) ∧ x ∉ C.W (j + 5) := by
  rw [Finset.mem_sdiff, C.mem_act_D_iff j hu, C.mem_priv_D_iff j hu]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
    refine ⟨h1, fun hA => hnot ⟨⟨h1, h2, h3⟩, Or.inl hA⟩, h2, h3, fun h5 => hnot ⟨⟨h1, h2, h3⟩, Or.inr h5⟩⟩
  · rintro ⟨h1, hA, h2, h3, h5⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    rintro ⟨_, hA' | h5'⟩
    · exact hA hA'
    · exact h5 h5'

/-- Lemma 4.1 (Claim 1B): If u in R has w₀ in privNbrs(R, u) ∩ W 0, then u has a private
    R-neighbor outside Arest(u) and outside W_all. -/
lemma claim_1B (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G) (C : RotC7 G)
    {u w₀ : V} (hu : u ∈ C.R) (hw₀R : w₀ ∈ privNbrs G C.R u) (hw₀W : w₀ ∈ C.W 0) :
    ∃ q ∈ privNbrs G C.R u, q ∉ C.Arest u ∧ q ∉ C.W_all := by
  have hu_not_c : ∀ m : Fin 7, u ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hu)
  have huw₀ : G.Adj u w₀ := (mem_privNbrs.mp hw₀R).1
  by_cases h4 : ∃ w₄ ∈ C.W 4, G.Adj u w₄
  · obtain ⟨w₄, hw₄W, huw₄⟩ := h4
    obtain ⟨q, hq⟩ := priv_sdiff_act_nonempty hg hwvc (C.rot_max 4) (Finset.mem_union_left _ hu)
    rw [show C.R ∪ {C.c 4, C.c (4 + 3)} = C.D 4 from rfl, C.mem_priv_sdiff_act_D_iff 4 hu] at hq
    refine ⟨q, hq.1, hq.2.1, fun hqW => ?_⟩
    obtain ⟨i, hqi⟩ := C.mem_W_all.mp hqW
    have huq : G.Adj u q := (mem_privNbrs.mp hq.1).1
    have hq_ne_w0 : q ≠ w₀ := fun h => hq.2.2.2.1 (by simpa [show (4 : Fin 7) + 3 = 0 by decide] using h ▸ hw₀W)
    have hq_ne_w4 : q ≠ w₄ := fun h => hq.2.2.1 (h ▸ hw₄W)
    have h1 := C.common_nbr_W_dist hg hu_not_c hw₀W hqi huw₀ huq hq_ne_w0.symm
    have h2 := C.common_nbr_W_dist hg hu_not_c hw₄W hqi huw₄ huq hq_ne_w4.symm
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (revert h; decide)
  · push Not at h4
    obtain ⟨q, hq⟩ := priv_sdiff_act_nonempty hg hwvc (C.rot_max 0) (Finset.mem_union_left _ hu)
    rw [show C.R ∪ {C.c 0, C.c (0 + 3)} = C.D 0 from rfl, C.mem_priv_sdiff_act_D_iff 0 hu] at hq
    refine ⟨q, hq.1, hq.2.1, fun hqW => ?_⟩
    obtain ⟨i, hqi⟩ := C.mem_W_all.mp hqW
    have huq : G.Adj u q := (mem_privNbrs.mp hq.1).1
    have hq_ne_w0 : q ≠ w₀ := fun h => hq.2.2.1 (h ▸ hw₀W)
    rcases C.common_nbr_W_dist hg hu_not_c hw₀W hqi huw₀ huq hq_ne_w0.symm with rfl | rfl
    · exact hq.2.2.2.1 hqi
    · exact h4 q hqi huq

/-- Lemma 4.2 (B₂ \ B' difference lemma): produces d in B₂ ⊆ R \ {u} hitting W 2 ∪ W 5,
    missing W 0, with priv(D 2, d) \ act(D 2, d) = {s} (q ~ s) and act(D 2, d) ⊆ N(Z_rest_wits). -/
lemma lemma_B_diff (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G) (C : RotC7 G)
    {u w₀ q : V} (hu : u ∈ C.R) (hw₀R : w₀ ∈ privNbrs G C.R u) (hw₀W : w₀ ∈ C.W 0)
    (hqR : q ∈ privNbrs G C.R u) (hq_notA : q ∉ C.Arest u) (hq_notW : q ∉ C.W_all)
    (z_wit : V → V) (hz_w0 : z_wit w₀ = C.c 0)
    (hz_rest_Z : ∀ p ∈ (actNbrs G (C.D 2) u).erase w₀, z_wit p ∈ C.Zrest)
    (hz_rest_A : ∀ p ∈ (actNbrs G (C.D 2) u).erase w₀, G.Adj p (z_wit p)) :
    let Zset₂ := (actNbrs G (C.D 2) u).image z_wit
    let Zrest_wits := ((actNbrs G (C.D 2) u).erase w₀).image z_wit
    let X₂ := insert q Zset₂
    let B₂ := ((C.D 2).erase u).filter (fun d => ∀ x ∈ privNbrs G (C.D 2) d, x ∈ X₂ ∨ ∃ y ∈ X₂, G.Adj y x)
    ∃ d ∈ B₂, d ∈ C.R ∧ d ≠ u ∧
      (∃ s ∈ privNbrs G (C.D 2) d, G.Adj q s ∧
        privNbrs G (C.D 2) d \ actNbrs G (C.D 2) d = {s} ∧
        ∀ t ∈ actNbrs G (C.D 2) d, ∃ z ∈ Zrest_wits, G.Adj z t) ∧
      (actNbrs G (C.D 2) d).card ≤ ((actNbrs G (C.D 2) u).erase w₀).card ∧
      (∃ y ∈ privNbrs G C.R d, y ∈ C.W 2 ∨ y ∈ C.W 5) ∧
      (∀ w ∈ C.W 0, ¬ G.Adj d w) := by
  intro Zset₂ Zrest_wits X₂ B₂
  have hu_not_c : ∀ m : Fin 7, u ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hu)
  have huw₀ : G.Adj u w₀ := (mem_privNbrs.mp hw₀R).1
  have hu_no_W : ∀ i : Fin 7, i ≠ 0 → i ≠ 3 → i ≠ 4 → ∀ w ∈ C.W i, ¬ G.Adj u w := by
    intro i h0 h3 h4 w hwW huw
    have hw_ne : w ≠ w₀ := fun h => h0 (by
      by_contra hne; exact Finset.disjoint_left.mp (C.W_disjoint hg hne) hwW (h ▸ hw₀W))
    rcases C.common_nbr_W_dist hg hu_not_c hw₀W hwW huw₀ huw hw_ne.symm with h | h
    · exact h3 h
    · exact h4 h
  have hw₀_in_act2 : w₀ ∈ actNbrs G (C.D 2) u := by
    rw [C.mem_act_D_iff 2 hu, C.mem_priv_D_iff 2 hu]
    refine ⟨⟨hw₀R, fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 2)) hw₀W h,
      fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 5)) hw₀W h⟩,
      Or.inr (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hw₀W)⟩
  have hq_priv2 : q ∈ privNbrs G (C.D 2) u := by
    rw [C.mem_priv_D_iff 2 hu]
    exact ⟨hqR, fun h => hq_notW (C.mem_W_all.mpr ⟨2, h⟩), fun h => hq_notW (C.mem_W_all.mpr ⟨5, h⟩)⟩
  have hq_notA2 : q ∉ actNbrs G (C.D 2) u := by
    rw [C.mem_act_D_iff 2 hu]; rintro ⟨_, h1 | h2⟩
    · exact hq_notA h1
    · exact hq_notW (C.mem_W_all.mpr ⟨2 + 5, h2⟩)
  have hz2_Z : ∀ p ∈ actNbrs G (C.D 2) u, z_wit p ∈ undomSet G (C.D 2) := by
    intro p hp
    rw [RotC7.D, C.rot_undom 2]
    by_cases hpw : p = w₀
    · subst hpw; rw [hz_w0]; simp [show (2 : Fin 7) + 5 = 0 by decide]
    · exact Finset.mem_insert_of_mem (hz_rest_Z p (Finset.mem_erase.mpr ⟨hpw, hp⟩))
  have hz2_A : ∀ p ∈ actNbrs G (C.D 2) u, G.Adj p (z_wit p) := by
    intro p hp
    by_cases hpw : p = w₀
    · subst hpw; rw [hz_w0]; exact (C.mem_W.mp hw₀W).1.symm
    · exact hz_rest_A p (Finset.mem_erase.mpr ⟨hpw, hp⟩)
  obtain ⟨_, _, hB2q, _, _, _, hB2_card, _, _⟩ :=
    all_k_exchange hg hwvc (C.rot_max 2) (Finset.mem_union_left _ hu) hq_priv2 hq_notA2 z_wit hz2_Z hz2_A
  -- Check B₂ ⊆ C.R.erase u (neither c 2 nor c 5 is in B₂!)
  have hB2_sub_R : ∀ d ∈ B₂, d ∈ C.R ∧ d ≠ u := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hde := Finset.mem_erase.mp hdm.1
    refine ⟨?_, hde.1⟩
    rcases Finset.mem_union.mp hde.2 with hdR | hdC
    · exact hdR
    · exfalso
      have hno_X2 : ∀ m : Fin 7, m ≠ 0 → m ≠ 1 → m ≠ 6 →
          C.c m ∉ X₂ ∧ ∀ y ∈ X₂, ¬ G.Adj y (C.c m) := by
        intro m hm0 hm1 hm6
        refine ⟨fun h => ?_, fun y hy hyc => ?_⟩
        · rcases Finset.mem_insert.mp h with heq | hZ
          · exact C.c_not_adj_R m hu (heq ▸ (mem_privNbrs.mp hqR).1)
          · rcases Finset.mem_image.mp hZ with ⟨p, hp, hpz⟩
            by_cases hpw : p = w₀
            · subst hpw; rw [hz_w0] at hpz; exact hm0 (C.inj hpz.symm)
            · exact C.disj_Z m (hpz ▸ hz_rest_Z p (Finset.mem_erase.mpr ⟨hpw, hp⟩))
        · rcases Finset.mem_insert.mp hy with rfl | hZ
          · exact hq_notW (C.mem_W_all.mpr ⟨m, C.mem_W.mpr ⟨hyc.symm, fun r hr => C.c_not_adj_R r hu (hr ▸ (mem_privNbrs.mp hqR).1)⟩⟩)
          · rcases Finset.mem_image.mp hZ with ⟨p, hp, rfl⟩
            by_cases hpw : p = w₀
            · subst hpw; rw [hz_w0] at hyc
              rcases (C.c_adj_iff hg 0 m).mp hyc with rfl | rfl; exact hm1 rfl; exact hm6 rfl
            · exact C.c_not_adj_Zrest m (hz_rest_Z p (Finset.mem_erase.mpr ⟨hpw, hp⟩)) hyc.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdC
      rcases hdC with rfl | rfl
      · have h3 : C.c 3 ∈ privNbrs G (C.D 2) (C.c 2) := by
          rw [RotC7.D, C.rot_priv0 2]; simp [show (2 : Fin 7) + 1 = 3 by decide]
        rcases hdm.2 _ h3 with hm | ⟨y, hy, hyc⟩
        · exact (hno_X2 3 (by decide) (by decide) (by decide)).1 hm
        · exact (hno_X2 3 (by decide) (by decide) (by decide)).2 y hy hyc
      · have h4 : C.c 4 ∈ privNbrs G (C.D 2) (C.c (2 + 3)) := by
          rw [RotC7.D, C.rot_priv3 2]; simp [show (2 : Fin 7) + 2 = 4 by decide]
        rcases hdm.2 _ h4 with hm | ⟨y, hy, hyc⟩
        · exact (hno_X2 4 (by decide) (by decide) (by decide)).1 hm
        · exact (hno_X2 4 (by decide) (by decide) (by decide)).2 y hy hyc
  -- Choose j* in {0, 4} so that C.c 0 in C.D j* and u has no neighbor in W j* or W (j*+3) except w₀!
  have hex_jstar : ∃ jstar : Fin 7, (jstar = 0 ∨ jstar = 4) ∧
      (∀ w ∈ C.W jstar, G.Adj u w → w = w₀) ∧ (∀ w ∈ C.W (jstar + 3), G.Adj u w → w = w₀) := by
    by_cases h3 : ∃ w₃ ∈ C.W 3, G.Adj u w₃
    · obtain ⟨w₃, hw₃W, huw₃⟩ := h3
      refine ⟨4, Or.inr rfl, fun w hw huw => ?_, fun w hw huw => C.W_unique_nbr hg hu_not_c (by simpa using hw) hw₀W huw huw₀⟩
      exfalso
      have hw_ne : w ≠ w₃ := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (4 : Fin 7) ≠ 3)) hw (h ▸ hw₃W)
      rcases C.common_nbr_W_dist hg hu_not_c hw₃W hw huw₃ huw hw_ne.symm with h | h <;> (revert h; decide)
    · push Not at h3
      exact ⟨0, Or.inl rfl, fun w hw huw => C.W_unique_nbr hg hu_not_c hw hw₀W huw huw₀,
        fun w hw huw => absurd huw (h3 w hw)⟩
  obtain ⟨jstar, hjstar_04, hjstar_w1, hjstar_w2⟩ := hex_jstar
  have hc0_in_Djstar : C.c 0 ∈ C.D jstar := by
    rcases hjstar_04 with rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (by simp [show (4 : Fin 7) + 3 = 0 by decide]))
  have hact_jstar : actNbrs G (C.D jstar) u = (actNbrs G (C.D 2) u).erase w₀ := by
    ext p
    rw [Finset.mem_erase, C.mem_act_D_iff jstar hu, C.mem_priv_D_iff jstar hu,
      C.mem_act_D_iff 2 hu, C.mem_priv_D_iff 2 hu]
    constructor
    · rintro ⟨⟨hpR, hnj, hnj3⟩, hpA | hp5⟩
      · have hpw : p ≠ w₀ := by
          rintro rfl
          rcases hjstar_04 with rfl | rfl
          · exact hnj hw₀W
          · exact hnj3 (by simpa [show (4 : Fin 7) + 3 = 0 by decide] using hw₀W)
        refine ⟨hpw, ⟨hpR, fun h => hu_no_W 2 (by decide) (by decide) (by decide) p h (mem_privNbrs.mp hpR).1,
          fun h => hu_no_W 5 (by decide) (by decide) (by decide) p h (mem_privNbrs.mp hpR).1⟩, Or.inl hpA⟩
      · exfalso
        rcases hjstar_04 with rfl | rfl
        · exact hu_no_W 5 (by decide) (by decide) (by decide) p hp5 (mem_privNbrs.mp hpR).1
        · exact hu_no_W 2 (by decide) (by decide) (by decide) p (by simpa [show (4 : Fin 7) + 5 = 2 by decide] using hp5) (mem_privNbrs.mp hpR).1
    · rintro ⟨hpw, ⟨hpR, _, _⟩, hpA | hp0⟩
      · refine ⟨⟨hpR, fun h => hpw (hjstar_w1 p h (mem_privNbrs.mp hpR).1),
          fun h => hpw (hjstar_w2 p h (mem_privNbrs.mp hpR).1)⟩, Or.inl hpA⟩
      · exfalso
        exact hpw (C.W_unique_nbr hg hu_not_c (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hp0) hw₀W (mem_privNbrs.mp hpR).1 huw₀)
  have hq_priv_js : q ∈ privNbrs G (C.D jstar) u := by
    rw [C.mem_priv_D_iff jstar hu]
    exact ⟨hqR, fun h => hq_notW (C.mem_W_all.mpr ⟨jstar, h⟩), fun h => hq_notW (C.mem_W_all.mpr ⟨jstar + 3, h⟩)⟩
  have hq_notA_js : q ∉ actNbrs G (C.D jstar) u := by
    rw [hact_jstar]; intro h; exact hq_notA2 (Finset.erase_subset _ _ h)
  have hmax_js : IsMaxDom G (C.D jstar) := C.rot_max jstar
  obtain ⟨_, _, _, _, _, _, hB'_card, _, _⟩ :=
    all_k_exchange hg hwvc hmax_js (Finset.mem_union_left _ hu) hq_priv_js hq_notA_js z_wit
      (fun p hp => by rw [hact_jstar] at hp; rw [RotC7.D, C.rot_undom jstar]; exact Finset.mem_insert_of_mem (hz_rest_Z p hp))
      (fun p hp => by rw [hact_jstar] at hp; exact hz_rest_A p hp)
  let X' : Finset V := insert q Zrest_wits
  let B' := ((C.D jstar).erase u).filter (fun d => ∀ x ∈ privNbrs G (C.D jstar) d, x ∈ X' ∨ ∃ y ∈ X', G.Adj y x)
  have hB'_card_eq : B'.card = ((actNbrs G (C.D 2) u).erase w₀).card := by
    have hX'_rw : insert q ((actNbrs G (C.D jstar) u).image z_wit) = X' := by rw [hact_jstar]
    dsimp only [B']
    rw [← hX'_rw, ← hact_jstar]
    exact hB'_card
  have hB2_card_eq : B₂.card = (actNbrs G (C.D 2) u).card := hB2_card
  have hlt : B'.card < B₂.card := by
    rw [hB'_card_eq, hB2_card_eq, Finset.card_erase_of_mem hw₀_in_act2]
    have hpos : 0 < (actNbrs G (C.D 2) u).card := Finset.card_pos.mpr ⟨w₀, hw₀_in_act2⟩
    omega
  have hsdiff_ne : (B₂ \ B').Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp; omega
  obtain ⟨d, hd_sd⟩ := hsdiff_ne
  rw [Finset.mem_sdiff] at hd_sd
  obtain ⟨hdB2, hd_notB'⟩ := hd_sd
  obtain ⟨hdR, hdu⟩ := hB2_sub_R d hdB2
  have hd_not_c : ∀ m : Fin 7, d ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hdR)
  -- d must hit W 2 ∪ W 5 in privNbrs G C.R d (otherwise d ∈ B'!)
  have hd_hits_25 : ∃ y ∈ privNbrs G C.R d, y ∈ C.W 2 ∨ y ∈ C.W 5 := by
    by_contra hno
    push Not at hno
    apply hd_notB'
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hdu, Finset.mem_union_left _ hdR⟩, fun x hx => ?_⟩
    have hx_R : x ∈ privNbrs G C.R d := ((C.mem_priv_D_iff jstar hdR).mp hx).1
    have hx_2 : x ∈ privNbrs G (C.D 2) d := by
      rw [C.mem_priv_D_iff 2 hdR]
      exact ⟨hx_R, (hno x hx_R).1, (hno x hx_R).2⟩
    have hx_not_W0 : x ∉ C.W 0 := fun hx0 =>
      (mem_privNbrs.mp hx).2 (C.c 0) hc0_in_Djstar (fun h => C.disj_R 0 (h ▸ hdR)) (C.mem_W.mp hx0).1
    rcases (Finset.mem_filter.mp hdB2).2 x hx_2 with hxX2 | ⟨y, hyX2, hyx⟩
    · left
      rcases Finset.mem_insert.mp hxX2 with rfl | hxZ2
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_image.mp hxZ2 with ⟨p, hp, rfl⟩
        by_cases hpw : p = w₀
        · subst hpw; rw [hz_w0] at hx_R; exact absurd (mem_privNbrs.mp hx_R).1 (C.c_not_adj_R 0 hdR)
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hpw, hp⟩))
    · right
      rcases Finset.mem_insert.mp hyX2 with rfl | hyZ2
      · exact ⟨y, Finset.mem_insert_self _ _, hyx⟩
      · rcases Finset.mem_image.mp hyZ2 with ⟨p, hp, rfl⟩
        by_cases hpw : p = w₀
        · subst hpw; rw [hz_w0] at hyx
          exact absurd (C.mem_W.mpr ⟨hyx, fun m hm => C.c_not_adj_R m hdR (hm ▸ (mem_privNbrs.mp hx_R).1)⟩) hx_not_W0
        · exact ⟨z_wit p, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hpw, hp⟩)), hyx⟩
  -- Hence d has NO neighbor in W 0 (by common_nbr_W_dist)!
  have hd_no_W0 : ∀ w ∈ C.W 0, ¬ G.Adj d w := by
    intro w hw0 hdw
    obtain ⟨y, hyR, hy2 | hy5⟩ := hd_hits_25
    · have hwy : w ≠ y := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 2)) hw0 (h ▸ hy2)
      rcases C.common_nbr_W_dist hg hd_not_c hw0 hy2 hdw (mem_privNbrs.mp hyR).1 hwy with h | h <;> (revert h; decide)
    · have hwy : w ≠ y := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 5)) hw0 (h ▸ hy5)
      rcases C.common_nbr_W_dist hg hd_not_c hw0 hy5 hdw (mem_privNbrs.mp hyR).1 hwy with h | h <;> (revert h; decide)
  obtain ⟨s, hsE, hqs, hdsing, hdZ⟩ := hB2q d hdB2
  have hdZ_rest : ∀ t ∈ actNbrs G (C.D 2) d, ∃ z ∈ Zrest_wits, G.Adj z t := by
    intro t htA
    obtain ⟨z, hzZ2, hzt⟩ := hdZ t htA
    rcases Finset.mem_image.mp hzZ2 with ⟨p, hp, rfl⟩
    by_cases hpw : p = w₀
    · subst hpw; rw [hz_w0] at hzt
      have htE : t ∈ privNbrs G C.R d := ((C.mem_priv_D_iff 2 hdR).mp (actNbrs_subset_privNbrs htA)).1
      exact absurd (mem_privNbrs.mp htE).1 (hd_no_W0 t (C.mem_W.mpr ⟨hzt, fun m hm => C.c_not_adj_R m hdR (hm ▸ (mem_privNbrs.mp htE).1)⟩))
    · exact ⟨z_wit p, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hpw, hp⟩), hzt⟩
  have hact_d_le : (actNbrs G (C.D 2) d).card ≤ ((actNbrs G (C.D 2) u).erase w₀).card := by
    choose g hgZ hgt using hdZ_rest
    have hsub : (actNbrs G (C.D 2) d).attach.image (fun t => g t.1 t.2) ⊆ Zrest_wits := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨⟨t, ht⟩, _, rfl⟩; exact hgZ t ht
    have hci : ((actNbrs G (C.D 2) d).attach.image (fun t => g t.1 t.2)).card = (actNbrs G (C.D 2) d).card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      dsimp only at heq
      apply Subtype.ext; by_contra hne
      have hg_Zrest : g t₁ ht₁ ∈ C.Zrest := by
        rcases Finset.mem_image.mp (hgZ t₁ ht₁) with ⟨p, hp, hpz⟩; exact hpz ▸ hz_rest_Z p hp
      have hd_ne_g : d ≠ g t₁ ht₁ := fun h => by
        have hzZ : g t₁ ht₁ ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem hg_Zrest
        exact (mem_undomSet.mp hzZ).1 (Finset.mem_union_left _ (h ▸ hdR))
      exact no_cycle_4 hg hd_ne_g hne
        (mem_privNbrs.mp (actNbrs_subset_privNbrs ht₁)).1 (hgt t₁ ht₁).symm
        (by rw [heq]; exact hgt t₂ ht₂) (mem_privNbrs.mp (actNbrs_subset_privNbrs ht₂)).1.symm
    calc (actNbrs G (C.D 2) d).card
        = ((actNbrs G (C.D 2) d).attach.image (fun t => g t.1 t.2)).card := hci.symm
      _ ≤ Zrest_wits.card := Finset.card_le_card hsub
      _ ≤ ((actNbrs G (C.D 2) u).erase w₀).card := Finset.card_image_le
  exact ⟨d, hdB2, hdR, hdu, ⟨s, hsE, hqs, hdsing, hdZ_rest⟩, hact_d_le, hd_hits_25, hd_no_W0⟩

/-- Lemma 4.3(1): Any u in R with privNbrs(R, u) ∩ W 0 nonempty has |priv(D 2, u) \ act(D 2, u)| >= 2. -/
lemma priv_sdiff_act_ge_two_of_hit_W (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G)
    (C : RotC7 G) {u w₀ : V} (hu : u ∈ C.R) (hw₀R : w₀ ∈ privNbrs G C.R u) (hw₀W : w₀ ∈ C.W 0) :
    2 ≤ (privNbrs G (C.D 2) u \ actNbrs G (C.D 2) u).card := by
  classical
  by_contra hlt
  push Not at hlt
  have hmax2 : IsMaxDom G (C.D 2) := C.rot_max 2
  have hne := priv_sdiff_act_nonempty hg hwvc hmax2 (Finset.mem_union_left _ hu)
  have hcard1 : (privNbrs G (C.D 2) u \ actNbrs G (C.D 2) u).card = 1 := by
    have hpos := Finset.card_pos.mpr hne; omega
  obtain ⟨q, hq_sing⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨q', hq'R, hq'notA, hq'notW⟩ := claim_1B hg hwvc C hu hw₀R hw₀W
  have hq'_in : q' ∈ privNbrs G (C.D 2) u \ actNbrs G (C.D 2) u := by
    rw [C.mem_priv_sdiff_act_D_iff 2 hu]
    exact ⟨hq'R, hq'notA, fun h => hq'notW (C.mem_W_all.mpr ⟨2, h⟩),
      fun h => hq'notW (C.mem_W_all.mpr ⟨5, h⟩), fun h => hq'notW (C.mem_W_all.mpr ⟨2 + 5, h⟩)⟩
  rw [hq_sing, Finset.mem_singleton] at hq'_in
  subst hq'_in
  have hu_not_c : ∀ m : Fin 7, u ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hu)
  have hw₀_in_act2 : w₀ ∈ actNbrs G (C.D 2) u := by
    rw [C.mem_act_D_iff 2 hu, C.mem_priv_D_iff 2 hu]
    refine ⟨⟨hw₀R, fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 2)) hw₀W h,
      fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 5)) hw₀W h⟩,
      Or.inr (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hw₀W)⟩
  have hex_z : ∀ p ∈ (actNbrs G (C.D 2) u).erase w₀, ∃ z ∈ C.Zrest, G.Adj p z := by
    intro p hp
    rw [Finset.mem_erase, C.mem_act_D_iff 2 hu] at hp
    rcases hp.2.2 with hpA | hp0
    · exact (Finset.mem_filter.mp hpA).2
    · exfalso
      exact hp.1 (C.W_unique_nbr hg hu_not_c (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hp0) hw₀W
        (mem_privNbrs.mp hp.2.1).1 (mem_privNbrs.mp hw₀R).1)
  choose f hfZ hfA using hex_z
  let z_wit : V → V := fun p => if hp : p ∈ (actNbrs G (C.D 2) u).erase w₀ then f p hp else C.c 0
  have hz_w0 : z_wit w₀ = C.c 0 := by simp [z_wit]
  have hz_rest_Z : ∀ p ∈ (actNbrs G (C.D 2) u).erase w₀, z_wit p ∈ C.Zrest := fun p hp => by
    simp only [z_wit, dif_pos hp]; exact hfZ p hp
  have hz_rest_A : ∀ p ∈ (actNbrs G (C.D 2) u).erase w₀, G.Adj p (z_wit p) := fun p hp => by
    simp only [z_wit, dif_pos hp]; exact hfA p hp
  obtain ⟨d, hdB2, _, _, _, hd_le, _, _⟩ :=
    lemma_B_diff hg hwvc C hu hw₀R hw₀W hq'R hq'notA hq'notW z_wit hz_w0 hz_rest_Z hz_rest_A
  have hz2_Z : ∀ p ∈ actNbrs G (C.D 2) u, z_wit p ∈ undomSet G (C.D 2) := fun p hp => by
    rw [RotC7.D, C.rot_undom 2]
    by_cases hpw : p = w₀
    · subst hpw; rw [hz_w0]; simp [show (2 : Fin 7) + 5 = 0 by decide]
    · exact Finset.mem_insert_of_mem (hz_rest_Z p (Finset.mem_erase.mpr ⟨hpw, hp⟩))
  have hz2_A : ∀ p ∈ actNbrs G (C.D 2) u, G.Adj p (z_wit p) := fun p hp => by
    by_cases hpw : p = w₀
    · subst hpw; rw [hz_w0]; exact (C.mem_W.mp hw₀W).1.symm
    · exact hz_rest_A p (Finset.mem_erase.mpr ⟨hpw, hp⟩)
  obtain ⟨_, hBeq, _⟩ := all_k_equal_and_unique_z hg hwvc hmax2 (Finset.mem_union_left _ hu)
    ⟨w₀, hw₀_in_act2⟩ hq_sing z_wit hz2_Z hz2_A
  have hd_eq := (hBeq d hdB2).1
  rw [Finset.card_erase_of_mem hw₀_in_act2] at hd_le
  have hpos : 0 < (actNbrs G (C.D 2) u).card := Finset.card_pos.mpr ⟨w₀, hw₀_in_act2⟩
  omega

/-- A tight (i, i+3)-vertex in a RotC7. -/
def IsTight (C : RotC7 G) (i : Fin 7) (d : V) : Prop :=
  d ∈ C.R ∧
  ∃ s y0 y3,
    s ∈ privNbrs G C.R d ∧ s ∉ C.W_all ∧ s ∉ C.Arest d ∧
    y0 ∈ privNbrs G C.R d ∧ y0 ∈ C.W i ∧ y0 ∉ C.Arest d ∧
    y3 ∈ privNbrs G C.R d ∧ y3 ∈ C.W (i + 3) ∧ y3 ∉ C.Arest d ∧
    privNbrs G C.R d = insert s (insert y0 (insert y3 (C.Arest d)))

lemma isTight_shift_iff (C : RotC7 G) (k i : Fin 7) (d : V) :
    IsTight (C.shift k) i d ↔ IsTight C (i + k) d := by
  have hW : ∀ m : Fin 7, (C.shift k).W m = C.W (m + k) := by
    intro m; ext x
    simp only [RotC7.mem_W, RotC7.shift]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun r hr => h2 (r - k) (by simpa using hr)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun r hr => h2 (r + k) hr⟩
  have hWall : (C.shift k).W_all = C.W_all := by
    ext x; simp only [RotC7.mem_W_all, hW]
    exact ⟨fun ⟨m, hm⟩ => ⟨m + k, hm⟩, fun ⟨m, hm⟩ => ⟨m - k, by simpa using hm⟩⟩
  have h3 : i + 3 + k = i + k + 3 := add_right_comm i 3 k
  have hR : (C.shift k).R = C.R := rfl
  have hA : (C.shift k).Arest d = C.Arest d := rfl
  unfold IsTight
  rw [hR, hA, hWall, hW i, hW (i + 3), h3]

/-- Lemma 4.3(2): Any vertex d produced by lemma_B_diff is a tight (2, 5)-vertex with Arest d = act(D 2, d). -/
lemma isTight_of_B_diff (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G) (C : RotC7 G)
    {u w₀ q d s : V} (hu : u ∈ C.R) (hw₀R : w₀ ∈ privNbrs G C.R u) (hw₀W : w₀ ∈ C.W 0)
    (hqR : q ∈ privNbrs G C.R u) (hq_notW : q ∉ C.W_all)
    (hdR : d ∈ C.R) (hsE : s ∈ privNbrs G (C.D 2) d) (hqs : G.Adj q s)
    (hdsing : privNbrs G (C.D 2) d \ actNbrs G (C.D 2) d = {s})
    (hd_hits_25 : ∃ y ∈ privNbrs G C.R d, y ∈ C.W 2 ∨ y ∈ C.W 5)
    (hd_no_W0 : ∀ w ∈ C.W 0, ¬ G.Adj d w) :
    IsTight C 2 d ∧
    s ∈ privNbrs G C.R d ∧ s ∉ C.W_all ∧ s ∉ C.Arest d ∧
    C.Arest d = actNbrs G (C.D 2) d ∧
    ∃ y₂ y₅, y₂ ∈ privNbrs G C.R d ∧ y₂ ∈ C.W 2 ∧ y₂ ∉ C.Arest d ∧
      y₅ ∈ privNbrs G C.R d ∧ y₅ ∈ C.W 5 ∧ y₅ ∉ C.Arest d ∧
      privNbrs G C.R d = insert s (insert y₂ (insert y₅ (C.Arest d))) := by
  have hu_not_c : ∀ m : Fin 7, u ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hu)
  have hd_not_c : ∀ m : Fin 7, d ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hdR)
  have hs_mem : s ∈ privNbrs G (C.D 2) d \ actNbrs G (C.D 2) d := by rw [hdsing]; exact Finset.mem_singleton_self s
  rw [C.mem_priv_sdiff_act_D_iff 2 hdR] at hs_mem
  obtain ⟨hsR, hs_notA, hs_not2, hs_not5, hs_not0⟩ := hs_mem
  -- Step A: s ∉ C.W_all
  have hs_notW : s ∉ C.W_all := by
    intro hsW
    obtain ⟨i, hsi⟩ := C.mem_W_all.mp hsW
    have hsi_16 : i = 1 ∨ i = 6 := by
      obtain ⟨y, hyR, hy2 | hy5⟩ := hd_hits_25
      · have hsy : s ≠ y := fun h => hs_not2 (h ▸ hy2)
        rcases C.common_nbr_W_dist hg hd_not_c hy2 hsi (mem_privNbrs.mp hyR).1 (mem_privNbrs.mp hsR).1 hsy.symm with rfl | rfl
        · exact absurd hsi hs_not5
        · right; rfl
      · have hsy : s ≠ y := fun h => hs_not5 (h ▸ hy5)
        rcases C.common_nbr_W_dist hg hd_not_c hy5 hsi (mem_privNbrs.mp hyR).1 (mem_privNbrs.mp hsR).1 hsy.symm with rfl | rfl
        · left; rfl
        · exact absurd hsi hs_not2
    have hq_not_c : ∀ m : Fin 7, q ≠ C.c m := fun m hm => C.c_not_adj_R m hu (hm ▸ (mem_privNbrs.mp hqR).1)
    have hqw₀ : q ≠ w₀ := fun h => hq_notW (C.mem_W_all.mpr ⟨0, h ▸ hw₀W⟩)
    have hsu : s ≠ u := fun h => (C.rot_max 0).1.1 (Finset.mem_union_left _ hdR) (Finset.mem_union_left _ hu)
      (G.ne_of_adj (h ▸ (mem_privNbrs.mp hsR).1)) (h ▸ (mem_privNbrs.mp hsR).1)
    rcases hsi_16 with rfl | rfl
    · have hsw₀ : s ≠ w₀ := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (1 : Fin 7) ≠ 0)) hsi (h ▸ hw₀W)
      have hnd : [w₀, C.c 0, C.c 1, s, q, u].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨(C.mem_W.mp hw₀W).2 0, (C.mem_W.mp hw₀W).2 1, hsw₀.symm, hqw₀.symm, G.ne_of_adj (mem_privNbrs.mp hw₀R).1.symm⟩,
          ⟨fun h => by have := C.inj h; revert this; decide, ((C.mem_W.mp hsi).2 0).symm, (hq_not_c 0).symm, (hu_not_c 0).symm⟩,
          ⟨((C.mem_W.mp hsi).2 1).symm, (hq_not_c 1).symm, (hu_not_c 1).symm⟩,
          ⟨G.ne_of_adj hqs.symm, hsu⟩, G.ne_of_adj (mem_privNbrs.mp hqR).1.symm⟩
      exact no_cycle_6 hg hnd (mem_privNbrs.mp hw₀R).1 (C.mem_W.mp hw₀W).1.symm (C.adj 0)
        (C.mem_W.mp hsi).1 hqs.symm (mem_privNbrs.mp hqR).1.symm
    · have hsw₀ : s ≠ w₀ := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (6 : Fin 7) ≠ 0)) hsi (h ▸ hw₀W)
      have h60 : (6 : Fin 7) + 1 = 0 := by decide
      have hnd : [w₀, C.c 0, C.c 6, s, q, u].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨(C.mem_W.mp hw₀W).2 0, (C.mem_W.mp hw₀W).2 6, hsw₀.symm, hqw₀.symm, G.ne_of_adj (mem_privNbrs.mp hw₀R).1.symm⟩,
          ⟨fun h => by have := C.inj h; revert this; decide, ((C.mem_W.mp hsi).2 0).symm, (hq_not_c 0).symm, (hu_not_c 0).symm⟩,
          ⟨((C.mem_W.mp hsi).2 6).symm, (hq_not_c 6).symm, (hu_not_c 6).symm⟩,
          ⟨G.ne_of_adj hqs.symm, hsu⟩, G.ne_of_adj (mem_privNbrs.mp hqR).1.symm⟩
      exact no_cycle_6 hg hnd (mem_privNbrs.mp hw₀R).1 (C.mem_W.mp hw₀W).1.symm (h60 ▸ C.adj 6).symm
        (C.mem_W.mp hsi).1 hqs.symm (mem_privNbrs.mp hqR).1.symm
  -- Step B: If d hits W 2 (in privNbrs G C.R d), then C.D 4 yields y₅ ∈ privNbrs G C.R d ∩ W 5 \ Arest d!
  have h2_gives_5 : (∃ y₂ ∈ privNbrs G C.R d, y₂ ∈ C.W 2) →
      ∃ y₅ ∈ privNbrs G C.R d, y₅ ∈ C.W 5 ∧ y₅ ∉ C.Arest d := by
    rintro ⟨y₂, hy₂R, hy₂W⟩
    have hy₂W_sh : y₂ ∈ (C.shift 2).W 0 := by
      rw [RotC7.mem_W]; refine ⟨by simpa [RotC7.shift] using (C.mem_W.mp hy₂W).1, fun m => (C.mem_W.mp hy₂W).2 (m + 2)⟩
    have hge2 := priv_sdiff_act_ge_two_of_hit_W hg hwvc (C.shift 2) hdR hy₂R hy₂W_sh
    have hD4_eq : (C.shift 2).D 2 = C.D 4 := by
      simp [RotC7.D, RotC7.shift, show (2 : Fin 7) + 2 = 4 by decide]
    rw [hD4_eq] at hge2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
    have hex_ne : ∃ y₅ ∈ privNbrs G (C.D 4) d \ actNbrs G (C.D 4) d, y₅ ≠ s := by
      by_cases has : a = s
      · exact ⟨b, hb, fun h => hab (has.trans h.symm)⟩
      · exact ⟨a, ha, has⟩
    obtain ⟨y₅, hy₅, hy₅_nes⟩ := hex_ne
    rw [C.mem_priv_sdiff_act_D_iff 4 hdR] at hy₅
    have hy₅_not2 : y₅ ∉ C.W 2 := by simpa [show (4 : Fin 7) + 5 = 2 by decide] using hy₅.2.2.2.2
    have hy₅_in5 : y₅ ∈ C.W 5 := by
      by_contra hnot5
      have hy₅_in2 : y₅ ∈ privNbrs G (C.D 2) d \ actNbrs G (C.D 2) d := by
        rw [C.mem_priv_sdiff_act_D_iff 2 hdR]
        exact ⟨hy₅.1, hy₅.2.1, hy₅_not2, hnot5, fun h => hd_no_W0 y₅ h (mem_privNbrs.mp hy₅.1).1⟩
      rw [hdsing, Finset.mem_singleton] at hy₅_in2
      exact hy₅_nes hy₅_in2
    exact ⟨y₅, hy₅.1, hy₅_in5, hy₅.2.1⟩
  -- Step C: Symmetrically, if d hits W 5, then C.D 0 yields y₂ ∈ privNbrs G C.R d ∩ W 2 \ Arest d!
  have h5_gives_2 : (∃ y₅ ∈ privNbrs G C.R d, y₅ ∈ C.W 5) →
      ∃ y₂ ∈ privNbrs G C.R d, y₂ ∈ C.W 2 ∧ y₂ ∉ C.Arest d := by
    rintro ⟨y₅, hy₅R, hy₅W⟩
    have hy₅W_sh : y₅ ∈ (C.shift 5).W 0 := by
      rw [RotC7.mem_W]; refine ⟨by simpa [RotC7.shift] using (C.mem_W.mp hy₅W).1, fun m => (C.mem_W.mp hy₅W).2 (m + 5)⟩
    have hge2 := priv_sdiff_act_ge_two_of_hit_W hg hwvc (C.shift 5) hdR hy₅R hy₅W_sh
    have hD0_eq : (C.shift 5).D 2 = C.D 0 := by
      simp [RotC7.D, RotC7.shift, show (2 : Fin 7) + 5 = 0 by decide]
    rw [hD0_eq] at hge2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
    have hex_ne : ∃ y₂ ∈ privNbrs G (C.D 0) d \ actNbrs G (C.D 0) d, y₂ ≠ s := by
      by_cases has : a = s
      · exact ⟨b, hb, fun h => hab (has.trans h.symm)⟩
      · exact ⟨a, ha, has⟩
    obtain ⟨y₂, hy₂, hy₂_nes⟩ := hex_ne
    rw [C.mem_priv_sdiff_act_D_iff 0 hdR] at hy₂
    have hy₂_not5 : y₂ ∉ C.W 5 := by simpa [show (0 : Fin 7) + 5 = 5 by decide] using hy₂.2.2.2.2
    have hy₂_in2 : y₂ ∈ C.W 2 := by
      by_contra hnot2
      have hy₂_in2' : y₂ ∈ privNbrs G (C.D 2) d \ actNbrs G (C.D 2) d := by
        rw [C.mem_priv_sdiff_act_D_iff 2 hdR]
        exact ⟨hy₂.1, hy₂.2.1, hnot2, hy₂_not5, fun h => hd_no_W0 y₂ h (mem_privNbrs.mp hy₂.1).1⟩
      rw [hdsing, Finset.mem_singleton] at hy₂_in2'
      exact hy₂_nes hy₂_in2'
    exact ⟨y₂, hy₂.1, hy₂_in2, hy₂.2.1⟩
  have hboth : (∃ y₂ ∈ privNbrs G C.R d, y₂ ∈ C.W 2 ∧ y₂ ∉ C.Arest d) ∧
      (∃ y₅ ∈ privNbrs G C.R d, y₅ ∈ C.W 5 ∧ y₅ ∉ C.Arest d) := by
    obtain ⟨y, hyR, hy2 | hy5⟩ := hd_hits_25
    · obtain ⟨y₅, hy₅R, hy₅W, hy₅nA⟩ := h2_gives_5 ⟨y, hyR, hy2⟩
      obtain ⟨y₂, hy₂R, hy₂W, hy₂nA⟩ := h5_gives_2 ⟨y₅, hy₅R, hy₅W⟩
      exact ⟨⟨y₂, hy₂R, hy₂W, hy₂nA⟩, ⟨y₅, hy₅R, hy₅W, hy₅nA⟩⟩
    · obtain ⟨y₂, hy₂R, hy₂W, hy₂nA⟩ := h5_gives_2 ⟨y, hyR, hy5⟩
      obtain ⟨y₅, hy₅R, hy₅W, hy₅nA⟩ := h2_gives_5 ⟨y₂, hy₂R, hy₂W⟩
      exact ⟨⟨y₂, hy₂R, hy₂W, hy₂nA⟩, ⟨y₅, hy₅R, hy₅W, hy₅nA⟩⟩
  obtain ⟨⟨y₂, hy₂R, hy₂W, hy₂nA⟩, ⟨y₅, hy₅R, hy₅W, hy₅nA⟩⟩ := hboth
  have hArest_eq : C.Arest d = actNbrs G (C.D 2) d := by
    ext x
    rw [C.mem_act_D_iff 2 hdR, C.mem_priv_D_iff 2 hdR]
    constructor
    · intro hxA
      have hxR : x ∈ privNbrs G C.R d := (Finset.mem_filter.mp hxA).1
      have hne2 : x ≠ y₂ := fun h => hy₂nA (h ▸ hxA)
      have hne5 : x ≠ y₅ := fun h => hy₅nA (h ▸ hxA)
      refine ⟨⟨hxR, fun h => hne2 (C.W_unique_nbr hg hd_not_c h hy₂W (mem_privNbrs.mp hxR).1 (mem_privNbrs.mp hy₂R).1),
        fun h => hne5 (C.W_unique_nbr hg hd_not_c h hy₅W (mem_privNbrs.mp hxR).1 (mem_privNbrs.mp hy₅R).1)⟩, Or.inl hxA⟩
    · rintro ⟨⟨hxR, _, _⟩, hxA | hx0⟩
      · exact hxA
      · exact absurd (mem_privNbrs.mp hxR).1 (hd_no_W0 x (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hx0))
  have hpriv_eq : privNbrs G C.R d = insert s (insert y₂ (insert y₅ (C.Arest d))) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxR
      by_cases hx2 : x ∈ C.W 2
      · right; left; exact C.W_unique_nbr hg hd_not_c hx2 hy₂W (mem_privNbrs.mp hxR).1 (mem_privNbrs.mp hy₂R).1
      · by_cases hx5 : x ∈ C.W 5
        · right; right; left; exact C.W_unique_nbr hg hd_not_c hx5 hy₅W (mem_privNbrs.mp hxR).1 (mem_privNbrs.mp hy₅R).1
        · by_cases hxA : x ∈ C.Arest d
          · right; right; right; exact hxA
          · left
            have hx_in : x ∈ privNbrs G (C.D 2) d \ actNbrs G (C.D 2) d := by
              rw [C.mem_priv_sdiff_act_D_iff 2 hdR]
              exact ⟨hxR, hxA, hx2, hx5, fun h => hd_no_W0 x (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using h) (mem_privNbrs.mp hxR).1⟩
            rw [hdsing, Finset.mem_singleton] at hx_in; exact hx_in
    · rintro (rfl | rfl | rfl | hxA)
      · exact hsR
      · exact hy₂R
      · exact hy₅R
      · exact (Finset.mem_filter.mp hxA).1
  exact ⟨⟨hdR, s, y₂, y₅, hsR, hs_notW, hs_notA, hy₂R, hy₂W, hy₂nA, hy₅R, hy₅W, hy₅nA, hpriv_eq⟩,
    hsR, hs_notW, hs_notA, hArest_eq, y₂, y₅, hy₂R, hy₂W, hy₂nA, hy₅R, hy₅W, hy₅nA, hpriv_eq⟩

/-- Lemma 4.4 (Final Contradiction): No RotC7 can have a vertex w₀ in privNbrs(R, u) ∩ W 0. -/
lemma not_exists_rotC7_with_singleton_W (hg : (7 : ℕ∞) ≤ G.egirth) (hwvc : IsWellVeCovered G) :
    ¬ ∃ C : RotC7 G, ∃ u ∈ C.R, ∃ w₀ ∈ privNbrs G C.R u, w₀ ∈ C.W 0 := by
  classical
  rintro ⟨C_init, u_init, hu_init, w0_init, hw0_initR, hw0_initW⟩
  -- Step 1: Existence of a tight vertex in C_init
  have hex_tight : ∃ r, ∃ i : Fin 7, ∃ d, IsTight C_init i d ∧ (C_init.Arest d).card = r := by
    obtain ⟨q0, hq0R, hq0_notA, hq0_notW⟩ := claim_1B hg hwvc C_init hu_init hw0_initR hw0_initW
    have hu_not_c : ∀ m : Fin 7, u_init ≠ C_init.c m := fun m hm => C_init.disj_R m (hm ▸ hu_init)
    have hex_z : ∀ p ∈ (actNbrs G (C_init.D 2) u_init).erase w0_init, ∃ z ∈ C_init.Zrest, G.Adj p z := by
      intro p hp
      rw [Finset.mem_erase, C_init.mem_act_D_iff 2 hu_init] at hp
      rcases hp.2.2 with hpA | hp0
      · exact (Finset.mem_filter.mp hpA).2
      · exfalso
        exact hp.1 (C_init.W_unique_nbr hg hu_not_c (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hp0)
          hw0_initW (mem_privNbrs.mp hp.2.1).1 (mem_privNbrs.mp hw0_initR).1)
    choose f hfZ hfA using hex_z
    let zw : V → V := fun p => if hp : p ∈ (actNbrs G (C_init.D 2) u_init).erase w0_init then f p hp else C_init.c 0
    obtain ⟨d, _, hdR, _, ⟨s, hsE, hqs, hdsing, _⟩, _, hd25, hd0⟩ :=
      lemma_B_diff hg hwvc C_init hu_init hw0_initR hw0_initW hq0R hq0_notA hq0_notW zw
        (by simp [zw]) (fun p hp => by simp only [zw, dif_pos hp]; exact hfZ p hp)
        (fun p hp => by simp only [zw, dif_pos hp]; exact hfA p hp)
    have htd := (isTight_of_B_diff hg hwvc C_init hu_init hw0_initR hw0_initW hq0R hq0_notW
      hdR hsE hqs hdsing hd25 hd0).1
    exact ⟨(C_init.Arest d).card, 2, d, htd, rfl⟩
  -- Step 2: Choose tight (i0, d) minimizing r = (C_init.Arest d).card, and shift so d is tight (0, 3)!
  set r := Nat.find hex_tight
  obtain ⟨i0, d, htd_init, hr_eq⟩ := Nat.find_spec hex_tight
  have hmin_r : ∀ r' < r, ¬ ∃ i : Fin 7, ∃ d', IsTight C_init i d' ∧ (C_init.Arest d').card = r' :=
    fun r' hr' => Nat.find_min hex_tight hr'
  let C := C_init.shift i0
  have hmin_C : ∀ i : Fin 7, ∀ d', IsTight C i d' → r ≤ (C.Arest d').card := by
    intro i d' htd'
    by_contra hlt; push Not at hlt
    exact hmin_r (C.Arest d').card hlt ⟨i + i0, d', (isTight_shift_iff C_init i0 i d').mp htd', rfl⟩
  have htd : IsTight C 0 d := (isTight_shift_iff C_init i0 0 d).mpr (by simpa using htd_init)
  have hArest_d_card : (C.Arest d).card = r := hr_eq
  obtain ⟨hdR, s_d, x₀, x₃, hsdR, hsd_notW, hsd_notA, hx₀R, hx₀W, hx₀_notA, hx₃R, hx₃W, hx₃_notA, hpriv_d_eq⟩ := htd
  have hd_not_c : ∀ m : Fin 7, d ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hdR)
  have hxd_0 : x₀ ≠ x₃ := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 3)) hx₀W (h ▸ hx₃W)
  have hsd_x0 : s_d ≠ x₀ := fun h => hsd_notW (C.mem_W_all.mpr ⟨0, h ▸ hx₀W⟩)
  have hsd_x3 : s_d ≠ x₃ := fun h => hsd_notW (C.mem_W_all.mpr ⟨3, h ▸ hx₃W⟩)
  -- Step 3: Witnesses Z_r for C.Arest d, and apply lemma_B_diff to d -> tight (2, 5)-vertex d₁!
  have hd_no_25 : ∀ w, (w ∈ C.W 2 ∨ w ∈ C.W 5) → ¬ G.Adj d w := by
    rintro w (hw2 | hw5) hdw
    · have hne : w ≠ x₀ := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (2 : Fin 7) ≠ 0)) hw2 (h ▸ hx₀W)
      rcases C.common_nbr_W_dist hg hd_not_c hx₀W hw2 (mem_privNbrs.mp hx₀R).1 hdw hne.symm with h | h <;> (revert h; decide)
    · have hne : w ≠ x₀ := fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (5 : Fin 7) ≠ 0)) hw5 (h ▸ hx₀W)
      rcases C.common_nbr_W_dist hg hd_not_c hx₀W hw5 (mem_privNbrs.mp hx₀R).1 hdw hne.symm with h | h <;> (revert h; decide)
  have hact2_d_erase : (actNbrs G (C.D 2) d).erase x₀ = C.Arest d := by
    ext p
    rw [Finset.mem_erase, C.mem_act_D_iff 2 hdR, C.mem_priv_D_iff 2 hdR]
    constructor
    · rintro ⟨hpx0, ⟨hpR, _, _⟩, hpA | hp0⟩
      · exact hpA
      · exact absurd (C.W_unique_nbr hg hd_not_c (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using hp0) hx₀W
          (mem_privNbrs.mp hpR).1 (mem_privNbrs.mp hx₀R).1) hpx0
    · intro hpA
      have hpR : p ∈ privNbrs G C.R d := (Finset.mem_filter.mp hpA).1
      refine ⟨fun h => hx₀_notA (h ▸ hpA), ⟨hpR, fun h => hd_no_25 p (Or.inl h) (mem_privNbrs.mp hpR).1,
        fun h => hd_no_25 p (Or.inr h) (mem_privNbrs.mp hpR).1⟩, Or.inl hpA⟩
  have hex_zd : ∀ p ∈ C.Arest d, ∃ z ∈ C.Zrest, G.Adj p z := fun p hp => (Finset.mem_filter.mp hp).2
  choose fd hfdZ hfdA using hex_zd
  let z_d : V → V := fun p => if hp : p ∈ C.Arest d then fd p hp else C.c 0
  have hzd_x0 : z_d x₀ = C.c 0 := by simp [z_d, hx₀_notA]
  let Z_r : Finset V := (C.Arest d).image z_d
  have hZr_sub : Z_r ⊆ C.Zrest := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩; simp only [z_d, dif_pos hp]; exact hfdZ p hp
  have hZr_card : Z_r.card = r := by
    rw [← hArest_d_card]
    apply Finset.card_image_of_injOn
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ C.Arest d := hp₁
    have hp₂' : p₂ ∈ C.Arest d := hp₂
    by_contra hne
    have h1 : G.Adj p₁ (z_d p₁) := by simp only [z_d, dif_pos hp₁']; exact hfdA p₁ hp₁'
    have h2 : G.Adj p₂ (z_d p₂) := by simp only [z_d, dif_pos hp₂']; exact hfdA p₂ hp₂'
    have hz1 : z_d p₁ ∈ C.Zrest := by simp only [z_d, dif_pos hp₁']; exact hfdZ p₁ hp₁'
    have hd_ne_z : d ≠ z_d p₁ := fun h => by
      have : z_d p₁ ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem hz1
      exact (mem_undomSet.mp this).1 (Finset.mem_union_left _ (h ▸ hdR))
    exact no_cycle_4 hg hd_ne_z hne (mem_privNbrs.mp (Finset.mem_filter.mp hp₁').1).1 h1
      (by rw [heq]; exact h2.symm) (mem_privNbrs.mp (Finset.mem_filter.mp hp₂').1).1.symm
  obtain ⟨d₁, _, hd₁R, hd₁d, ⟨s₁, hs₁E, hsd_s1, hd1_sing, hd1_Zr⟩, hd1_le, hd1_25, hd1_no0⟩ :=
    lemma_B_diff hg hwvc C hdR hx₀R hx₀W hsdR hsd_notA hsd_notW z_d hzd_x0
      (fun p hp => by rw [hact2_d_erase] at hp; simp only [z_d, dif_pos hp]; exact hfdZ p hp)
      (fun p hp => by rw [hact2_d_erase] at hp; simp only [z_d, dif_pos hp]; exact hfdA p hp)
  rw [hact2_d_erase] at hd1_Zr hd1_le
  obtain ⟨htd₁, hs₁R, hs₁_notW, hs₁_notA, hArest_d1_eq, y₂, y₅, hy₂R, hy₂W, hy₂_notA, hy₅R, hy₅W, hy₅_notA, hpriv_d1_eq⟩ :=
    isTight_of_B_diff hg hwvc C hdR hx₀R hx₀W hsdR hsd_notW hd₁R hs₁E hsd_s1 hd1_sing hd1_25 hd1_no0
  have hd1_not_c : ∀ m : Fin 7, d₁ ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hd₁R)
  have hd1_card : (C.Arest d₁).card = r := by
    have hge := hmin_C 2 d₁ htd₁
    rw [← hArest_d1_eq, hArest_d_card] at hd1_le
    omega
  -- Every z in Z_r is hit by a unique t in C.Arest d₁!
  choose g1 hg1Z hg1A using hd1_Zr
  let z_d1 : V → V := fun t => if ht : t ∈ actNbrs G (C.D 2) d₁ then g1 t ht else t
  have hZ1_eq_Zr : (actNbrs G (C.D 2) d₁).image z_d1 = Z_r := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      simp only [z_d1, dif_pos ht]; exact hg1Z t ht
    · have hinj : Set.InjOn z_d1 (actNbrs G (C.D 2) d₁ : Set V) := by
        intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
        have ht₁' : t₁ ∈ actNbrs G (C.D 2) d₁ := ht₁
        have ht₂' : t₂ ∈ actNbrs G (C.D 2) d₁ := ht₂
        have h1 : G.Adj (z_d1 t₁) t₁ := by simp only [z_d1, dif_pos ht₁']; exact hg1A t₁ ht₁'
        have h2 : G.Adj (z_d1 t₂) t₂ := by simp only [z_d1, dif_pos ht₂']; exact hg1A t₂ ht₂'
        have hz1 : z_d1 t₁ ∈ C.Zrest := hZr_sub (by simp only [z_d1, dif_pos ht₁']; exact hg1Z t₁ ht₁')
        have hd1_nez : d₁ ≠ z_d1 t₁ := fun h => by
          have : z_d1 t₁ ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem hz1
          exact (mem_undomSet.mp this).1 (Finset.mem_union_left _ (h ▸ hd₁R))
        exact no_cycle_4 hg hd1_nez hne (mem_privNbrs.mp (actNbrs_subset_privNbrs ht₁')).1 h1.symm
          (by rw [heq]; exact h2) (mem_privNbrs.mp (actNbrs_subset_privNbrs ht₂')).1.symm
      rw [Finset.card_image_of_injOn hinj, ← hArest_d1_eq, hd1_card, hZr_card]
  have hd1_hits_all_Zr : ∀ z ∈ Z_r, ∃ t ∈ actNbrs G (C.D 2) d₁, G.Adj z t := by
    intro z hz; rw [← hZ1_eq_Zr] at hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp only [z_d1, dif_pos ht]; exact hg1A t ht⟩
  -- Step 4: Perform all_k_exchange on (C.D 2, d₁) with X₁ = insert s₁ Z_r -> D' in D_max!
  have hs1_notA2 : s₁ ∉ actNbrs G (C.D 2) d₁ := by rw [← hArest_d1_eq]; exact hs₁_notA
  have hzd1_Z : ∀ t ∈ actNbrs G (C.D 2) d₁, z_d1 t ∈ undomSet G (C.D 2) := fun t ht => by
    rw [RotC7.D, C.rot_undom 2]
    exact Finset.mem_insert_of_mem (hZr_sub (by simp only [z_d1, dif_pos ht]; exact hg1Z t ht))
  have hzd1_A : ∀ t ∈ actNbrs G (C.D 2) d₁, G.Adj t (z_d1 t) := fun t ht => by
    simp only [z_d1, dif_pos ht]; exact (hg1A t ht).symm
  have hmax2 : IsMaxDom G (C.D 2) := C.rot_max 2
  obtain ⟨_, _, hB1q, _, _, _, hB1_card, _, hD'max_pack⟩ :=
    all_k_exchange hg hwvc hmax2 (Finset.mem_union_left _ hd₁R) hs₁E hs1_notA2 z_d1 hzd1_Z hzd1_A
  obtain ⟨hD'max, hZD'_raw⟩ := hD'max_pack hd1_sing
  let X₁ : Finset V := insert s₁ Z_r
  let B₁ := ((C.D 2).erase d₁).filter (fun b => ∀ x ∈ privNbrs G (C.D 2) b, x ∈ X₁ ∨ ∃ y ∈ X₁, G.Adj y x)
  let D' := (C.D 2 \ insert d₁ B₁) ∪ X₁
  have hB1_def : ((C.D 2).erase d₁).filter (fun b => ∀ x ∈ privNbrs G (C.D 2) b,
      x ∈ insert s₁ ((actNbrs G (C.D 2) d₁).image z_d1) ∨
      ∃ y ∈ insert s₁ ((actNbrs G (C.D 2) d₁).image z_d1), G.Adj y x) = B₁ := by
    dsimp only [B₁, X₁]; rw [hZ1_eq_Zr]
  have hD'_def : (C.D 2 \ insert d₁ (((C.D 2).erase d₁).filter (fun b => ∀ x ∈ privNbrs G (C.D 2) b,
      x ∈ insert s₁ ((actNbrs G (C.D 2) d₁).image z_d1) ∨
      ∃ y ∈ insert s₁ ((actNbrs G (C.D 2) d₁).image z_d1), G.Adj y x))) ∪
      insert s₁ ((actNbrs G (C.D 2) d₁).image z_d1) = D' := by
    dsimp only [D', X₁]; rw [hB1_def, hZ1_eq_Zr]
  have hD'max' : IsMaxDom G D' := hD'_def ▸ hD'max
  have hZD' : undomSet G D' = B₁ ∪ (undomSet G (C.D 2) \ Z_r) := by
    rw [← hD'_def, ← hB1_def, ← hZ1_eq_Zr]; exact hZD'_raw
  have hB1_card_eq : B₁.card = r := by
    rw [← hB1_def, hB1_card, ← hArest_d1_eq, hd1_card]
  have hB1_q : ∀ b ∈ B₁, ∃ s_b ∈ privNbrs G (C.D 2) b, G.Adj s₁ s_b ∧
      privNbrs G (C.D 2) b \ actNbrs G (C.D 2) b = {s_b} ∧
      ∀ t ∈ actNbrs G (C.D 2) b, ∃ z ∈ Z_r, G.Adj z t := by
    intro b hb
    obtain ⟨sb, hsbE, hs1sb, hsbsing, hsbZ⟩ := hB1q b (hB1_def.symm ▸ hb)
    exact ⟨sb, hsbE, hs1sb, hsbsing, fun t ht => by rw [← hZ1_eq_Zr]; exact hsbZ t ht⟩
  have hB1_hits_all_Zr : ∀ b ∈ B₁, ∀ z ∈ Z_r, ∃ t ∈ actNbrs G (C.D 2) b, G.Adj z t := by
    intro b hb z hz
    have hAne : (actNbrs G (C.D 2) d₁).Nonempty := by
      rw [← hZ1_eq_Zr] at hz; rcases Finset.mem_image.mp hz with ⟨t, ht, _⟩; exact ⟨t, ht⟩
    obtain ⟨_, hBeq, _⟩ := all_k_equal_and_unique_z hg hwvc hmax2 (Finset.mem_union_left _ hd₁R)
      hAne hd1_sing z_d1 hzd1_Z hzd1_A
    exact (hBeq b (hB1_def.symm ▸ hb)).2 z (hZ1_eq_Zr.symm ▸ hz)
  have hd1_uniq_Z : ∀ t ∈ actNbrs G (C.D 2) d₁, ∀ z ∈ undomSet G (C.D 2), G.Adj t z → z = z_d1 t := by
    intro t ht z hz htz
    obtain ⟨_, _, huniq⟩ := all_k_equal_and_unique_z hg hwvc hmax2 (Finset.mem_union_left _ hd₁R)
      ⟨t, ht⟩ hd1_sing z_d1 hzd1_Z hzd1_A
    exact huniq t ht z hz htz
  -- Check B₁ ⊆ C.R.erase d₁ and d ∉ B₁ (so d ∈ D')
  have hB1_sub_R : ∀ b ∈ B₁, b ∈ C.R ∧ b ≠ d₁ := by
    intro b hb
    have hbm := Finset.mem_filter.mp hb
    have hbe := Finset.mem_erase.mp hbm.1
    refine ⟨?_, hbe.1⟩
    rcases Finset.mem_union.mp hbe.2 with hbR | hbC
    · exact hbR
    · exfalso
      have hno_X1 : ∀ m : Fin 7, C.c m ∉ X₁ ∧ ∀ y ∈ X₁, ¬ G.Adj y (C.c m) := fun m => by
        refine ⟨fun h => ?_, fun y hy hyc => ?_⟩
        · rcases Finset.mem_insert.mp h with heq | hZ
          · exact C.c_not_adj_R m hd₁R (heq ▸ (mem_privNbrs.mp hs₁R).1)
          · exact C.disj_Z m (hZr_sub hZ)
        · rcases Finset.mem_insert.mp hy with rfl | hZ
          · exact hs₁_notW (C.mem_W_all.mpr ⟨m, C.mem_W.mpr ⟨hyc.symm, fun r hr => C.c_not_adj_R r hd₁R (hr ▸ (mem_privNbrs.mp hs₁R).1)⟩⟩)
          · exact C.c_not_adj_Zrest m (hZr_sub hZ) hyc.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbC
      rcases hbC with rfl | rfl
      · have h3 : C.c 3 ∈ privNbrs G (C.D 2) (C.c 2) := by rw [RotC7.D, C.rot_priv0 2]; simp [show (2 : Fin 7) + 1 = 3 by decide]
        rcases hbm.2 _ h3 with hm | ⟨y, hy, hyc⟩; exact (hno_X1 3).1 hm; exact (hno_X1 3).2 y hy hyc
      · have h4 : C.c 4 ∈ privNbrs G (C.D 2) (C.c (2 + 3)) := by rw [RotC7.D, C.rot_priv3 2]; simp [show (2 : Fin 7) + 2 = 4 by decide]
        rcases hbm.2 _ h4 with hm | ⟨y, hy, hyc⟩; exact (hno_X1 4).1 hm; exact (hno_X1 4).2 y hy hyc
  have hRind : G.IsIndepSet (C.R : Set V) :=
    (C.rot_max 0).1.1.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hR_ne_Zrest : ∀ r ∈ C.R, ∀ z ∈ C.Zrest, r ≠ z := fun r hr z hz h => by
    have hz0 : z ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem hz
    exact (mem_undomSet.mp hz0).1 (Finset.mem_union_left _ (h ▸ hr))
  have hx0_no_X1 : x₀ ∉ X₁ ∧ ∀ y ∈ X₁, ¬ G.Adj y x₀ := by
    refine ⟨fun h => ?_, fun y hy hyx => ?_⟩
    · rcases Finset.mem_insert.mp h with rfl | hZ
      · exact hs₁_notW (C.mem_W_all.mpr ⟨0, hx₀W⟩)
      · exact C.R_not_adj_Zrest hdR (hZr_sub hZ) (mem_privNbrs.mp hx₀R).1
    · rcases Finset.mem_insert.mp hy with rfl | hZ
      · exact no_cycle_4 hg (by intro h; subst h; exact privNbrs_not_mem hRind hd₁R hs₁R hdR)
          hsd_x0 (mem_privNbrs.mp hsdR).1 hsd_s1 hyx (mem_privNbrs.mp hx₀R).1.symm
      · exact hx₀_notA (Finset.mem_filter.mpr ⟨hx₀R, y, hZr_sub hZ, hyx.symm⟩)
  have hx3_no_X1 : x₃ ∉ X₁ ∧ ∀ y ∈ X₁, ¬ G.Adj y x₃ := by
    refine ⟨fun h => ?_, fun y hy hyx => ?_⟩
    · rcases Finset.mem_insert.mp h with rfl | hZ
      · exact hs₁_notW (C.mem_W_all.mpr ⟨3, hx₃W⟩)
      · exact C.R_not_adj_Zrest hdR (hZr_sub hZ) (mem_privNbrs.mp hx₃R).1
    · rcases Finset.mem_insert.mp hy with rfl | hZ
      · exact no_cycle_4 hg (by intro h; subst h; exact privNbrs_not_mem hRind hd₁R hs₁R hdR)
          hsd_x3 (mem_privNbrs.mp hsdR).1 hsd_s1 hyx (mem_privNbrs.mp hx₃R).1.symm
      · exact hx₃_notA (Finset.mem_filter.mpr ⟨hx₃R, y, hZr_sub hZ, hyx.symm⟩)
  have hx0_priv2 : x₀ ∈ privNbrs G (C.D 2) d := by
    rw [C.mem_priv_D_iff 2 hdR]
    exact ⟨hx₀R, fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 2)) hx₀W h,
      fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (0 : Fin 7) ≠ 5)) hx₀W h⟩
  have hx3_priv2 : x₃ ∈ privNbrs G (C.D 2) d := by
    rw [C.mem_priv_D_iff 2 hdR]
    exact ⟨hx₃R, fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (3 : Fin 7) ≠ 2)) hx₃W h,
      fun h => Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (3 : Fin 7) ≠ 5)) hx₃W h⟩
  have hd_notB1 : d ∉ B₁ := fun hdB => by
    rcases (Finset.mem_filter.mp hdB).2 x₀ hx0_priv2 with h1 | ⟨y, hy, hyx⟩
    · exact hx0_no_X1.1 h1
    · exact hx0_no_X1.2 y hy hyx
  have hd_in_D' : d ∈ D' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left _ hdR, by rw [Finset.mem_insert]; push Not; exact ⟨hd₁d.symm, hd_notB1⟩⟩)
  have hc0_in_ZD' : C.c 0 ∈ undomSet G D' := by
    rw [hZD']; apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨by rw [RotC7.D, C.rot_undom 2]; simp [show (2 : Fin 7) + 5 = 0 by decide],
      fun h => C.disj_Z 0 (hZr_sub h)⟩
  -- Step 5: privNbrs G D' d = {x₀, x₃} and actNbrs G D' d = {x₀}
  have hpriv_D'_d : privNbrs G D' d = {x₀, x₃} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      have hw_priv2 : w ∈ privNbrs G (C.D 2) d := by
        rw [mem_privNbrs] at hw ⊢
        refine ⟨hw.1, fun u hu hud huw => ?_⟩
        by_cases hu_rm : u ∈ insert d₁ B₁
        · have hs_d_notD2 : s_d ∉ C.D 2 := privNbrs_not_mem (C.rot_max 2).1.1 (Finset.mem_union_left _ hdR)
            (by rw [C.mem_priv_D_iff 2 hdR]; exact ⟨hsdR, fun h => hsd_notW (C.mem_W_all.mpr ⟨2, h⟩), fun h => hsd_notW (C.mem_W_all.mpr ⟨5, h⟩)⟩)
          have hs1_notD2 : s₁ ∉ C.D 2 := privNbrs_not_mem (C.rot_max 2).1.1 (Finset.mem_union_left _ hd₁R) hs₁E
          have hw_notD2 : w ∉ C.D 2 := fun h => (C.rot_max 2).1.1 (Finset.mem_union_left _ hdR) h (G.ne_of_adj hw.1) hw.1
          have hw_nesd : w ≠ s_d := fun h => hw.2 s₁ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            (by intro h'; subst h'; exact hs1_notD2 (Finset.mem_union_left _ hdR)) (h ▸ hsd_s1.symm)
          have hw_nes1 : w ≠ s₁ := fun h => hw.2 s₁ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            (by intro h'; subst h'; exact hs1_notD2 (Finset.mem_union_left _ hdR)) (by
              -- wait w = s₁ => s₁ ∈ D', impossible since w ~ d ∈ D'!
              exfalso; exact hD'max'.1.1 hd_in_D' (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
                (G.ne_of_adj (h ▸ hw.1)) (h ▸ hw.1))
          rcases Finset.mem_insert.mp hu_rm with rfl | huB1
          · have hnd : [s_d, s₁, u, w, d].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, not_false_eq_true]
              refine ⟨⟨G.ne_of_adj hsd_s1, fun h => hs_d_notD2 (h ▸ hu), hw_nesd.symm, fun h => hs_d_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩,
                ⟨fun h => hs1_notD2 (h ▸ hu), hw_nes1.symm, fun h => hs1_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩,
                ⟨fun h => hw_notD2 (h ▸ hu), hud⟩, fun h => hw_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩
            exact no_cycle_5 hg hnd (mem_privNbrs.mp hsdR).1 hsd_s1 (mem_privNbrs.mp hs₁R).1.symm huw hw.1.symm
          · obtain ⟨su, hsuE, hs1su, _, _⟩ := hB1_q u huB1
            have hsu_notD2 : su ∉ C.D 2 := privNbrs_not_mem (C.rot_max 2).1.1 hu hsuE
            have hs_d_nesu : s_d ≠ su := fun h => (mem_privNbrs.mp hsuE).2 d (Finset.mem_union_left _ hdR) hud.symm (h ▸ (mem_privNbrs.mp hsdR).1)
            have hw_nesu : w ≠ su := fun h => (mem_privNbrs.mp hsuE).2 d (Finset.mem_union_left _ hdR) hud.symm (h ▸ hw.1)
            have hnd : [s_d, s₁, su, u, w, d].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, not_false_eq_true]
              refine ⟨⟨G.ne_of_adj hsd_s1, hs_d_nesu, fun h => hs_d_notD2 (h ▸ hu), hw_nesd.symm, fun h => hs_d_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩,
                ⟨G.ne_of_adj hs1su, fun h => hs1_notD2 (h ▸ hu), hw_nes1.symm, fun h => hs1_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩,
                ⟨fun h => hsu_notD2 (h ▸ hu), hw_nesu.symm, fun h => hsu_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩,
                ⟨fun h => hw_notD2 (h ▸ hu), hud⟩, fun h => hw_notD2 (h ▸ Finset.mem_union_left _ hdR)⟩
            exact no_cycle_6 hg hnd (mem_privNbrs.mp hsdR).1 hsd_s1 hs1su (mem_privNbrs.mp hsuE).1.symm huw hw.1.symm
        · exact hw.2 u (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hu_rm⟩)) hud huw
      have hwR : w ∈ privNbrs G C.R d := ((C.mem_priv_D_iff 2 hdR).mp hw_priv2).1
      rw [hpriv_d_eq] at hwR
      simp only [Finset.mem_insert] at hwR
      rcases hwR with rfl | rfl | rfl | hwA
      · exfalso
        exact (mem_privNbrs.mp hw).2 s₁ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          (by intro h; subst h; exact privNbrs_not_mem (C.rot_max 2).1.1 (Finset.mem_union_left _ hd₁R) hs₁E (Finset.mem_union_left _ hdR)) hsd_s1.symm
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hzw : z_d w ∈ X₁ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwA)
        have hw_adj_z : G.Adj w (z_d w) := by simp only [z_d, dif_pos hwA]; exact hfdA w hwA
        have hzw_Z : z_d w ∈ C.Zrest := by simp only [z_d, dif_pos hwA]; exact hfdZ w hwA
        exact (mem_privNbrs.mp hw).2 (z_d w) (Finset.mem_union_right _ hzw)
          (hR_ne_Zrest d hdR (z_d w) hzw_Z).symm hw_adj_z.symm
    · rintro (rfl | rfl)
      · rw [mem_privNbrs]
        refine ⟨(mem_privNbrs.mp hx₀R).1, fun u hu hud hux => ?_⟩
        rcases Finset.mem_union.mp hu with huD | huX
        · exact (mem_privNbrs.mp hx0_priv2).2 u (Finset.mem_sdiff.mp huD).1 hud hux
        · exact hx0_no_X1.2 u huX hux
      · rw [mem_privNbrs]
        refine ⟨(mem_privNbrs.mp hx₃R).1, fun u hu hud hux => ?_⟩
        rcases Finset.mem_union.mp hu with huD | huX
        · exact (mem_privNbrs.mp hx3_priv2).2 u (Finset.mem_sdiff.mp huD).1 hud hux
        · exact hx3_no_X1.2 u huX hux
  have hx0_act_D' : x₀ ∈ actNbrs G D' d := mem_actNbrs.mpr
    ⟨by rw [hpriv_D'_d]; exact Finset.mem_insert_self _ _, C.c 0, hc0_in_ZD', (C.mem_W.mp hx₀W).1.symm⟩
  have hx3_notAct_D' : x₃ ∉ actNbrs G D' d := by
    obtain ⟨w, hw⟩ := priv_sdiff_act_nonempty hg hwvc hD'max' hd_in_D'
    rw [Finset.mem_sdiff, hpriv_D'_d] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw.1 with rfl | rfl
    · exact absurd hx0_act_D' hw.2
    · exact hw.2
  have hact_D'_d : actNbrs G D' d = {x₀} := by
    ext w; rw [Finset.mem_singleton]
    constructor
    · intro hw; have hwE := actNbrs_subset_privNbrs hw; rw [hpriv_D'_d] at hwE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwE
      rcases hwE with rfl | rfl; rfl; exact absurd hw hx3_notAct_D'
    · rintro rfl; exact hx0_act_D'
  have hdiff_D'_d : privNbrs G D' d \ actNbrs G D' d = {x₃} := by
    rw [hpriv_D'_d, hact_D'_d]
    ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
    · rintro rfl; exact ⟨Or.inr rfl, hxd_0.symm⟩
  -- Step 6: Apply all_k_exchange + all_k_equal_and_unique_z to (D', d) -> unique v in D' \ {d}
  obtain ⟨_, _, hBvq, _, _, _, hBv_card, _, _⟩ :=
    all_k_exchange hg hwvc hD'max' hd_in_D' (by rw [hpriv_D'_d]; simp) hx3_notAct_D' (fun _ => C.c 0)
      (fun p hp => by rw [hact_D'_d, Finset.mem_singleton] at hp; subst hp; exact hc0_in_ZD')
      (fun p hp => by rw [hact_D'_d, Finset.mem_singleton] at hp; subst hp; exact (C.mem_W.mp hx₀W).1.symm)
  obtain ⟨_, hBveq, _⟩ :=
    all_k_equal_and_unique_z hg hwvc hD'max' hd_in_D' ⟨x₀, hx0_act_D'⟩ hdiff_D'_d (fun _ => C.c 0)
      (fun p hp => by rw [hact_D'_d, Finset.mem_singleton] at hp; subst hp; exact hc0_in_ZD')
      (fun p hp => by rw [hact_D'_d, Finset.mem_singleton] at hp; subst hp; exact (C.mem_W.mp hx₀W).1.symm)
  have hBv_pos : 0 < ((D'.erase d).filter (fun b => ∀ u ∈ privNbrs G D' b,
      u ∈ insert x₃ ((actNbrs G D' d).image (fun _ => C.c 0)) ∨
      ∃ y ∈ insert x₃ ((actNbrs G D' d).image (fun _ => C.c 0)), G.Adj y u)).card := by
    rw [hBv_card, hact_D'_d, Finset.card_singleton]; exact Nat.one_pos
  obtain ⟨v, hvB⟩ := Finset.card_pos.mp hBv_pos
  have hv_D' : v ∈ D' := (Finset.mem_erase.mp (Finset.mem_filter.mp hvB).1).2
  have hvd : v ≠ d := (Finset.mem_erase.mp (Finset.mem_filter.mp hvB).1).1
  obtain ⟨s_v, hsvE, hx3_sv, hv_diff, _⟩ := hBvq v hvB
  obtain ⟨hv_act_card, hv_hits_c0⟩ := hBveq v hvB
  rw [hact_D'_d, Finset.card_singleton] at hv_act_card
  obtain ⟨t_v, htvA, hc0_tv⟩ := hv_hits_c0 (C.c 0) (by rw [hact_D'_d]; simp)
  have htvE : t_v ∈ privNbrs G D' v := actNbrs_subset_privNbrs htvA
  have hv_act_eq : actNbrs G D' v = {t_v} := by
    obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp hv_act_card
    have := htvA; rw [ht0, Finset.mem_singleton] at this; rw [ht0, this]
  have hsv_notA : s_v ∉ actNbrs G D' v := by
    have : s_v ∈ privNbrs G D' v \ actNbrs G D' v := by rw [hv_diff]; exact Finset.mem_singleton_self s_v
    exact (Finset.mem_sdiff.mp this).2
  have hsv_tv : s_v ≠ t_v := fun h => hsv_notA (h ▸ htvA)
  have hpriv_D'_v : privNbrs G D' v = {s_v, t_v} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hwA : w ∈ actNbrs G D' v
      · right; rw [hv_act_eq, Finset.mem_singleton] at hwA; exact hwA
      · left; have : w ∈ privNbrs G D' v \ actNbrs G D' v := Finset.mem_sdiff.mpr ⟨hw, hwA⟩
        rw [hv_diff, Finset.mem_singleton] at this; exact this
    · rintro (rfl | rfl); exact hsvE; exact htvE
  have htv_uniq_ZD' : ∀ z ∈ undomSet G D', G.Adj t_v z → z = C.c 0 := by
    obtain ⟨_, _, huniq⟩ := all_k_equal_and_unique_z hg hwvc hD'max' hv_D' ⟨t_v, htvA⟩ hv_diff (fun _ => C.c 0)
      (fun p hp => by rw [hv_act_eq, Finset.mem_singleton] at hp; subst hp; exact hc0_in_ZD')
      (fun p hp => by rw [hv_act_eq, Finset.mem_singleton] at hp; subst hp; exact hc0_tv.symm)
    exact fun z hz htz => huniq t_v htvA z hz htz
  -- Step 7: Show v ∈ C.R (rule out c 2, c 5, s₁, Z_r)!
  have hv_card2 : (privNbrs G D' v).card = 2 := by rw [hpriv_D'_v, Finset.card_pair hsv_tv]
  have hv_in_R : v ∈ C.R := by
    rcases Finset.mem_union.mp hv_D' with hvD2 | hvX1
    · rw [Finset.mem_sdiff] at hvD2
      rcases Finset.mem_union.mp hvD2.1 with hvR | hvC
      · exact hvR
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvC
        have hX1_no_c : ∀ m : Fin 7, ∀ x ∈ X₁, ¬ G.Adj x (C.c m) := fun m x hx hxc => by
          rcases Finset.mem_insert.mp hx with rfl | hZ
          · exact hs₁_notW (C.mem_W_all.mpr ⟨m, C.mem_W.mpr ⟨hxc.symm, fun r hr => C.c_not_adj_R r hd₁R (hr ▸ (mem_privNbrs.mp hs₁R).1)⟩⟩)
          · exact C.c_not_adj_Zrest m (hZr_sub hZ) hxc.symm
        rcases hvC with rfl | rfl
        · -- c 2 has >= 3 private neighbors in D': c 1, c 3, y₂!
          have h1 : C.c 1 ∈ privNbrs G D' (C.c 2) := by
            have h1_2 : C.c 1 ∈ privNbrs G (C.D 2) (C.c 2) := by rw [RotC7.D, C.rot_priv0 2]; simp [show (2 : Fin 7) + 6 = 1 by decide]
            rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp h1_2).1, fun a ha hac ha1 => ?_⟩
            rcases Finset.mem_union.mp ha with haD | haX
            · exact (mem_privNbrs.mp h1_2).2 a (Finset.mem_sdiff.mp haD).1 hac ha1
            · exact hX1_no_c 1 a haX ha1
          have h3 : C.c 3 ∈ privNbrs G D' (C.c 2) := by
            have h3_2 : C.c 3 ∈ privNbrs G (C.D 2) (C.c 2) := by rw [RotC7.D, C.rot_priv0 2]; simp [show (2 : Fin 7) + 1 = 3 by decide]
            rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp h3_2).1, fun a ha hac ha3 => ?_⟩
            rcases Finset.mem_union.mp ha with haD | haX
            · exact (mem_privNbrs.mp h3_2).2 a (Finset.mem_sdiff.mp haD).1 hac ha3
            · exact hX1_no_c 3 a haX ha3
          have hy2_D' : y₂ ∈ privNbrs G D' (C.c 2) := by
            rw [mem_privNbrs]; refine ⟨(C.mem_W.mp hy₂W).1, fun a ha hac hay => ?_⟩
            rcases Finset.mem_union.mp ha with haD | haX
            · rw [Finset.mem_sdiff] at haD
              rcases Finset.mem_union.mp haD.1 with haR | haC
              · exact haD.2 (Finset.mem_insert_self _ _ |> fun h =>
                  ((mem_privNbrs_iff hd₁R).mp hy₂R).2 a haR hay ▸ h)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at haC
                rcases haC with rfl | rfl
                · exact hac rfl
                · exact Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (2 : Fin 7) ≠ 5)) hy₂W
                    (C.mem_W.mpr ⟨hay, (C.mem_W.mp hy₂W).2⟩)
            · rcases Finset.mem_insert.mp haX with rfl | haZ
              · exact no_cycle_3 hg (mem_privNbrs.mp hs₁R).1 hay (mem_privNbrs.mp hy₂R).1.symm
              · exact hy₂_notA (Finset.mem_filter.mpr ⟨hy₂R, a, hZr_sub haZ, hay.symm⟩)
          have hsub : ({C.c 1, C.c 3, y₂} : Finset V) ⊆ privNbrs G D' (C.c 2) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exact h1; exact h3; exact hy2_D'
          have hge3 : 3 ≤ (privNbrs G D' (C.c 2)).card := by
            calc 3 = ({C.c 1, C.c 3, y₂} : Finset V).card := by
                  have h13 : C.c 1 ≠ C.c 3 := fun h => by have := C.inj h; revert this; decide
                  simp [h13, ((C.mem_W.mp hy₂W).2 1).symm, ((C.mem_W.mp hy₂W).2 3).symm]
              _ ≤ (privNbrs G D' (C.c 2)).card := Finset.card_le_card hsub
          omega
        · -- c 5 has >= 3 private neighbors in D': c 4, c 6, y₅!
          have h4 : C.c 4 ∈ privNbrs G D' (C.c (2 + 3)) := by
            have h4_2 : C.c 4 ∈ privNbrs G (C.D 2) (C.c (2 + 3)) := by rw [RotC7.D, C.rot_priv3 2]; simp [show (2 : Fin 7) + 2 = 4 by decide]
            rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp h4_2).1, fun a ha hac ha4 => ?_⟩
            rcases Finset.mem_union.mp ha with haD | haX
            · exact (mem_privNbrs.mp h4_2).2 a (Finset.mem_sdiff.mp haD).1 hac ha4
            · exact hX1_no_c 4 a haX ha4
          have h6 : C.c 6 ∈ privNbrs G D' (C.c (2 + 3)) := by
            have h6_2 : C.c 6 ∈ privNbrs G (C.D 2) (C.c (2 + 3)) := by rw [RotC7.D, C.rot_priv3 2]; simp [show (2 : Fin 7) + 4 = 6 by decide]
            rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp h6_2).1, fun a ha hac ha6 => ?_⟩
            rcases Finset.mem_union.mp ha with haD | haX
            · exact (mem_privNbrs.mp h6_2).2 a (Finset.mem_sdiff.mp haD).1 hac ha6
            · exact hX1_no_c 6 a haX ha6
          have hy5_D' : y₅ ∈ privNbrs G D' (C.c (2 + 3)) := by
            rw [mem_privNbrs]; refine ⟨(C.mem_W.mp hy₅W).1, fun a ha hac hay => ?_⟩
            rcases Finset.mem_union.mp ha with haD | haX
            · rw [Finset.mem_sdiff] at haD
              rcases Finset.mem_union.mp haD.1 with haR | haC
              · exact haD.2 (Finset.mem_insert_self _ _ |> fun h =>
                  ((mem_privNbrs_iff hd₁R).mp hy₅R).2 a haR hay ▸ h)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at haC
                rcases haC with rfl | rfl
                · exact Finset.disjoint_left.mp (C.W_disjoint hg (by decide : (5 : Fin 7) ≠ 2)) hy₅W
                    (C.mem_W.mpr ⟨hay, (C.mem_W.mp hy₅W).2⟩)
                · exact hac rfl
            · rcases Finset.mem_insert.mp haX with rfl | haZ
              · exact no_cycle_3 hg (mem_privNbrs.mp hs₁R).1 hay (mem_privNbrs.mp hy₅R).1.symm
              · exact hy₅_notA (Finset.mem_filter.mpr ⟨hy₅R, a, hZr_sub haZ, hay.symm⟩)
          have hsub : ({C.c 4, C.c 6, y₅} : Finset V) ⊆ privNbrs G D' (C.c (2 + 3)) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exact h4; exact h6; exact hy5_D'
          have hge3 : 3 ≤ (privNbrs G D' (C.c (2 + 3))).card := by
            calc 3 = ({C.c 4, C.c 6, y₅} : Finset V).card := by
                  have h46 : C.c 4 ≠ C.c 6 := fun h => by have := C.inj h; revert this; decide
                  simp [h46, ((C.mem_W.mp hy₅W).2 4).symm, ((C.mem_W.mp hy₅W).2 6).symm]
              _ ≤ (privNbrs G D' (C.c (2 + 3))).card := Finset.card_le_card hsub
          omega
    · exfalso
      rcases Finset.mem_insert.mp hvX1 with hv_s1 | hvZr
      · -- v = s₁ impossible: d₁ ∈ privNbrs G D' s₁ = {s_v, t_v}
        have hd1_priv : d₁ ∈ privNbrs G D' s₁ := by
          rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp hs₁R).1.symm, fun a ha has1 had1 => ?_⟩
          rcases Finset.mem_union.mp ha with haD | haX
          · exact (C.rot_max 2).1.1 (Finset.mem_sdiff.mp haD).1 (Finset.mem_union_left _ hd₁R)
              (G.ne_of_adj had1) had1
          · rcases Finset.mem_insert.mp haX with rfl | haZ
            · exact has1 rfl
            · exact C.R_not_adj_Zrest hd₁R (hZr_sub haZ) had1.symm
        rw [← hv_s1, hpriv_D'_v] at hd1_priv; simp only [Finset.mem_insert, Finset.mem_singleton] at hd1_priv
        rcases hd1_priv with h | h
        · exact (mem_privNbrs.mp hx₃R).2 d₁ hd₁R hd₁d (h ▸ hx3_sv.symm)
        · exact C.c_not_adj_R 0 hd₁R (h ▸ hc0_tv.symm)
      · -- v = z ∈ Z_r impossible: t ∈ act(D 2, d₁) with z ~ t is in priv(D', z) = {s_v, t_v}!
        obtain ⟨t, htA, hzt⟩ := hd1_hits_all_Zr v hvZr
        have htE : t ∈ privNbrs G (C.D 2) d₁ := actNbrs_subset_privNbrs htA
        have hv_eq_zd1 : v = z_d1 t := hd1_uniq_Z t htA v
          (by rw [RotC7.D, C.rot_undom 2]; exact Finset.mem_insert_of_mem (hZr_sub hvZr)) hzt.symm
        have ht_priv_D' : t ∈ privNbrs G D' v := by
          rw [mem_privNbrs]; refine ⟨hzt, fun a ha hav hat => ?_⟩
          rcases Finset.mem_union.mp ha with haD | haX
          · rw [Finset.mem_sdiff] at haD
            exact (mem_privNbrs.mp htE).2 a haD.1 (fun h => haD.2 (h ▸ Finset.mem_insert_self _ _)) hat
          · rcases Finset.mem_insert.mp haX with rfl | haZ
            · exact no_cycle_3 hg (mem_privNbrs.mp hs₁R).1 hat (mem_privNbrs.mp htE).1.symm
            · have ha_eq := hd1_uniq_Z t htA a (by rw [RotC7.D, C.rot_undom 2]; exact Finset.mem_insert_of_mem (hZr_sub haZ)) hat.symm
              exact hav (ha_eq.trans hv_eq_zd1.symm)
        rw [hpriv_D'_v] at ht_priv_D'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht_priv_D'
        rcases ht_priv_D' with h | h
        · -- t = s_v => x₃ ~ t => 5-cycle d - x₃ - t - v - p - d!
          rcases Finset.mem_image.mp hvZr with ⟨p, hpA, rfl⟩
          have hpR : p ∈ privNbrs G C.R d := (Finset.mem_filter.mp hpA).1
          have hp_adj_z : G.Adj p (z_d p) := by simp only [z_d, dif_pos hpA]; exact hfdA p hpA
          have hz_Zrest : z_d p ∈ C.Zrest := by simp only [z_d, dif_pos hpA]; exact hfdZ p hpA
          have hx3_nep : x₃ ≠ p := fun h' => hx₃_notA (h' ▸ hpA)
          have htR : t ∈ privNbrs G C.R d₁ := ((C.mem_priv_D_iff 2 hd₁R).mp htE).1
          have hdisj_dd1 := privNbrs_disjoint (G := G) (D := C.R) hdR hd₁d.symm
          have hx3_net : x₃ ≠ t := fun h' => Finset.disjoint_left.mp hdisj_dd1 hx₃R (h' ▸ htR)
          have hp_net : p ≠ t := fun h' => Finset.disjoint_left.mp hdisj_dd1 hpR (h' ▸ htR)
          have hnd : [x₃, t, z_d p, p, d].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true]
            refine ⟨⟨hx3_net, fun h' => C.R_not_adj_Zrest hdR hz_Zrest (h' ▸ (mem_privNbrs.mp hx₃R).1), hx3_nep, G.ne_of_adj (mem_privNbrs.mp hx₃R).1.symm⟩,
              ⟨G.ne_of_adj hzt.symm, hp_net.symm, fun h' => (C.rot_max 0).1.1 (Finset.mem_union_left _ hd₁R) (Finset.mem_union_left _ hdR) hd₁d (h' ▸ (mem_privNbrs.mp htR).1)⟩,
              ⟨G.ne_of_adj hp_adj_z.symm, fun h' => by
                have hz_in : z_d p ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem hz_Zrest
                exact (mem_undomSet.mp hz_in).1 (Finset.mem_union_left _ (h' ▸ hdR))⟩,
              G.ne_of_adj (mem_privNbrs.mp hpR).1.symm⟩
          exact no_cycle_5 hg hnd (mem_privNbrs.mp hx₃R).1 (h ▸ hx3_sv) hzt.symm hp_adj_z.symm (mem_privNbrs.mp hpR).1.symm
        · -- t = t_v => t ~ C.c 0, contradicting hd1_uniq_Z (v ∈ Zrest != C.c 0)!
          have hc0_eq := hd1_uniq_Z t htA (C.c 0)
            (by rw [RotC7.D, C.rot_undom 2]; simp [show (2 : Fin 7) + 5 = 0 by decide])
            (h ▸ hc0_tv.symm)
          exact C.disj_Z 0 ((hc0_eq.trans hv_eq_zd1.symm) ▸ hZr_sub hvZr)
  have hv_not_c : ∀ m : Fin 7, v ≠ C.c m := fun m hm => C.disj_R m (hm ▸ hv_in_R)
  have htv_W0 : t_v ∈ C.W 0 := C.mem_W.mpr ⟨hc0_tv, fun m hm => C.c_not_adj_R m hv_in_R (hm ▸ (mem_privNbrs.mp htvE).1)⟩
  -- Step 8: Show t_v, s_v ∈ privNbrs G C.R v, s_v ∉ W_all, s_v ∉ Arest v
  have htv_R : t_v ∈ privNbrs G C.R v := by
    rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp htvE).1, fun a ha hav hatv => ?_⟩
    by_cases ha_rm : a ∈ insert d₁ B₁
    · rcases Finset.mem_insert.mp ha_rm with rfl | haB1
      · exact hd1_no0 t_v htv_W0 hatv
      · have ha_ZD' : a ∈ undomSet G D' := by rw [hZD']; exact Finset.mem_union_left _ haB1
        exact C.disj_R 0 ((htv_uniq_ZD' a ha_ZD' hatv.symm) ▸ ha)
    · exact (mem_privNbrs.mp htvE).2 a (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha, ha_rm⟩)) hav hatv
  have hsv_R : s_v ∈ privNbrs G C.R v := by
    rw [mem_privNbrs]; refine ⟨(mem_privNbrs.mp hsvE).1, fun a ha hav hasv => ?_⟩
    by_cases ha_rm : a ∈ insert d₁ B₁
    · rcases Finset.mem_insert.mp ha_rm with rfl | haB1
      · -- 6-cycle d - s_d - s₁ - d₁ - s_v - x₃ - d!
        have hsd_notR : s_d ∉ C.R := privNbrs_not_mem hRind hdR hsdR
        have hs1_notR : s₁ ∉ C.R := fun hr => (C.rot_max 0).1.1 (Finset.mem_union_left _ hd₁R) (Finset.mem_union_left _ hr)
          (G.ne_of_adj (mem_privNbrs.mp hs₁R).1) (mem_privNbrs.mp hs₁R).1
        have hsv_notR : s_v ∉ C.R := fun hr => (C.rot_max 0).1.1 (Finset.mem_union_left _ hv_in_R) (Finset.mem_union_left _ hr)
          (G.ne_of_adj (mem_privNbrs.mp hsvE).1) (mem_privNbrs.mp hsvE).1
        have hx3_notR : x₃ ∉ C.R := fun hr => (C.rot_max 0).1.1 (Finset.mem_union_left _ hdR) (Finset.mem_union_left _ hr)
          (G.ne_of_adj (mem_privNbrs.mp hx₃R).1) (mem_privNbrs.mp hx₃R).1
        have hsd_sv : s_d ≠ s_v := fun h => (mem_privNbrs.mp hsvE).2 d hd_in_D' hvd.symm (h ▸ (mem_privNbrs.mp hsdR).1)
        have hs1_sv : s₁ ≠ s_v := fun h => hD'max'.1.1 hv_D' (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          (G.ne_of_adj (h ▸ (mem_privNbrs.mp hsvE).1)) (h ▸ (mem_privNbrs.mp hsvE).1)
        have hs1_x3 : s₁ ≠ x₃ := fun h => hs₁_notW (C.mem_W_all.mpr ⟨3, h ▸ hx₃W⟩)
        have hnd : [s_d, s₁, a, s_v, x₃, d].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨G.ne_of_adj hsd_s1, fun h => hsd_notR (h ▸ hd₁R), hsd_sv, hsd_x3, fun h => hsd_notR (h ▸ hdR)⟩,
            ⟨fun h => hs1_notR (h ▸ hd₁R), hs1_sv, hs1_x3, fun h => hs1_notR (h ▸ hdR)⟩,
            ⟨fun h => hsv_notR (h ▸ hd₁R), fun h => hx3_notR (h ▸ hd₁R), hd₁d⟩,
            ⟨G.ne_of_adj hx3_sv.symm, fun h => hsv_notR (h ▸ hdR)⟩, fun h => hx3_notR (h ▸ hdR)⟩
        exact no_cycle_6 hg hnd (mem_privNbrs.mp hsdR).1 hsd_s1 (mem_privNbrs.mp hs₁R).1.symm
          hasv hx3_sv.symm (mem_privNbrs.mp hx₃R).1.symm
      · exact hsv_notA (mem_actNbrs.mpr ⟨hsvE, a, by rw [hZD']; exact Finset.mem_union_left _ haB1, hasv.symm⟩)
    · exact (mem_privNbrs.mp hsvE).2 a (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha, ha_rm⟩)) hav hasv
  have hsv_notW : s_v ∉ C.W_all := fun h =>
    C.W_indep hg (C.mem_W_all.mpr ⟨3, hx₃W⟩) h (G.ne_of_adj hx3_sv) hx3_sv
  have hsv_notA : s_v ∉ C.Arest v := by
    intro hA; obtain ⟨z, hzZ, hsvz⟩ := (Finset.mem_filter.mp hA).2
    by_cases hzZr : z ∈ Z_r
    · exact (mem_privNbrs.mp hsvE).2 z (Finset.mem_union_right _ (Finset.mem_insert_of_mem hzZr))
        (hR_ne_Zrest v hv_in_R z hzZ).symm hsvz.symm
    · have hz_ZD' : z ∈ undomSet G D' := by
        rw [hZD']; apply Finset.mem_union_right
        exact Finset.mem_sdiff.mpr ⟨by rw [RotC7.D, C.rot_undom 2]; exact Finset.mem_insert_of_mem hzZ, hzZr⟩
      exact hsv_notA (mem_actNbrs.mpr ⟨hsvE, z, hz_ZD', hsvz⟩)
  -- Step 9: By priv_sdiff_act_ge_two_of_hit_W on v, find z_v ~ s₁, and prove every p' in act(D 2, v) \ {t_v} hits Z_r!
  have hv_ge2 := priv_sdiff_act_ge_two_of_hit_W hg hwvc C hv_in_R htv_R htv_W0
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hv_ge2
  have hex_zv : ∃ z_v ∈ privNbrs G (C.D 2) v \ actNbrs G (C.D 2) v, z_v ≠ s_v := by
    by_cases has : a = s_v
    · exact ⟨b, hb, fun h => hab (has.trans h.symm)⟩
    · exact ⟨a, ha, has⟩
  obtain ⟨z_v, hzv_sd, hzv_nesv⟩ := hex_zv
  rw [Finset.mem_sdiff] at hzv_sd
  have hzv_netv : z_v ≠ t_v := fun h => hzv_sd.2 (by
    rw [C.mem_act_D_iff 2 hv_in_R]
    exact ⟨hzv_sd.1, Or.inr (by simpa [show (2 : Fin 7) + 5 = 0 by decide] using h ▸ htv_W0)⟩)
  have hzv_adj_s1 : G.Adj z_v s₁ := by
    have hnot_privD' : z_v ∉ privNbrs G D' v := by rw [hpriv_D'_v]; simp [hzv_nesv, hzv_netv]
    rw [mem_privNbrs] at hnot_privD'; push Not at hnot_privD'
    obtain ⟨u, huD', huv, huzv⟩ := hnot_privD' (mem_privNbrs.mp hzv_sd.1).1
    rcases Finset.mem_union.mp huD' with huD2 | huX1
    · exact absurd huzv ((mem_privNbrs.mp hzv_sd.1).2 u (Finset.mem_sdiff.mp huD2).1 huv)
    · rcases Finset.mem_insert.mp huX1 with rfl | huZr
      · exact huzv.symm
      · exfalso
        exact hzv_sd.2 (mem_actNbrs.mpr ⟨hzv_sd.1, u, by rw [RotC7.D, C.rot_undom 2]; exact Finset.mem_insert_of_mem (hZr_sub huZr), huzv.symm⟩)
  have hv_act_hits_Zr : ∀ p' ∈ (actNbrs G (C.D 2) v).erase t_v, ∃ z ∈ Z_r, G.Adj p' z := by
    intro p' hp'
    rw [Finset.mem_erase] at hp'
    have hp'E : p' ∈ privNbrs G (C.D 2) v := actNbrs_subset_privNbrs hp'.2
    have hp'_nesv : p' ≠ s_v := fun h => by
      have hp'A := hp'.2; rw [h, C.mem_act_D_iff 2 hv_in_R] at hp'A
      rcases hp'A.2 with hA | h0
      · exact hsv_notA hA
      · exact hsv_notW (C.mem_W_all.mpr ⟨2 + 5, h0⟩)
    have hnot_privD' : p' ∉ privNbrs G D' v := by rw [hpriv_D'_v]; simp [hp'_nesv, hp'.1]
    rw [mem_privNbrs] at hnot_privD'; push Not at hnot_privD'
    obtain ⟨u, huD', huv, hup'⟩ := hnot_privD' (mem_privNbrs.mp hp'E).1
    rcases Finset.mem_union.mp huD' with huD2 | huX1
    · exact absurd hup' ((mem_privNbrs.mp hp'E).2 u (Finset.mem_sdiff.mp huD2).1 huv)
    · rcases Finset.mem_insert.mp huX1 with hu_s1 | huZr
      · exfalso
        have hp'_nezv : p' ≠ z_v := fun h => hzv_sd.2 (h ▸ hp'.2)
        have hv_nes1 : v ≠ s₁ := fun h =>
          privNbrs_not_mem hRind hd₁R hs₁R (h ▸ hv_in_R)
        exact no_cycle_4 hg hv_nes1 hp'_nezv.symm (mem_privNbrs.mp hzv_sd.1).1 hzv_adj_s1 (hu_s1 ▸ hup') (mem_privNbrs.mp hp'E).1.symm
      · exact ⟨u, huZr, hup'.symm⟩
  -- Step 10: Apply lemma_B_diff + isTight_of_B_diff to v with t_v, s_v, and witnesses in Z_r -> tight (2, 5)-vertex d₂!
  choose fv hfvZr hfvA using hv_act_hits_Zr
  let z_v_wit : V → V := fun p' => if hp' : p' ∈ (actNbrs G (C.D 2) v).erase t_v then fv p' hp' else C.c 0
  have hzv_wit_tv : z_v_wit t_v = C.c 0 := by simp [z_v_wit]
  obtain ⟨d₂, _, hd₂R, hd₂v, ⟨s₂, hs₂E, hsv_s2, hd2_sing, hd2_Zr⟩, hd2_le, hd2_25, hd2_no0⟩ :=
    lemma_B_diff hg hwvc C hv_in_R htv_R htv_W0 hsv_R hsv_notA hsv_notW z_v_wit hzv_wit_tv
      (fun p' hp' => by simp only [z_v_wit, dif_pos hp']; exact hZr_sub (hfvZr p' hp'))
      (fun p' hp' => by simp only [z_v_wit, dif_pos hp']; exact hfvA p' hp')
  obtain ⟨htd₂, hs₂R, hs₂_notW, hs₂_notA, hArest_d2_eq, _, _, _, _, _, _, _, _, _⟩ :=
    isTight_of_B_diff hg hwvc C hv_in_R htv_R htv_W0 hsv_R hsv_notW hd₂R hs₂E hsv_s2 hd2_sing hd2_25 hd2_no0
  have hZv_sub_Zr : ((actNbrs G (C.D 2) v).erase t_v).image z_v_wit ⊆ Z_r := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨p', hp', rfl⟩; simp only [z_v_wit, dif_pos hp']; exact hfvZr p' hp'
  have hd2_Zr' : ∀ u ∈ actNbrs G (C.D 2) d₂, ∃ z ∈ Z_r, G.Adj z u := fun u hu => by
    obtain ⟨z, hz, hzu⟩ := hd2_Zr u hu; exact ⟨z, hZv_sub_Zr hz, hzu⟩
  have hd2_card : (C.Arest d₂).card = r := by
    have hge := hmin_C 2 d₂ htd₂
    choose g2 hg2Z hg2A using hd2_Zr'
    have hle : (actNbrs G (C.D 2) d₂).card ≤ Z_r.card := by
      have hsub : (actNbrs G (C.D 2) d₂).attach.image (fun u => g2 u.1 u.2) ⊆ Z_r := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨⟨u, hu⟩, _, rfl⟩; exact hg2Z u hu
      have hci : ((actNbrs G (C.D 2) d₂).attach.image (fun u => g2 u.1 u.2)).card = (actNbrs G (C.D 2) d₂).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq; dsimp only at heq; apply Subtype.ext; by_contra hne
        have hd2_nez : d₂ ≠ g2 u₁ hu₁ := fun h => by
          have : g2 u₁ hu₁ ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem (hZr_sub (hg2Z u₁ hu₁))
          exact (mem_undomSet.mp this).1 (Finset.mem_union_left _ (h ▸ hd₂R))
        exact no_cycle_4 hg hd2_nez hne (mem_privNbrs.mp (actNbrs_subset_privNbrs hu₁)).1 (hg2A u₁ hu₁).symm
          (by rw [heq]; exact hg2A u₂ hu₂) (mem_privNbrs.mp (actNbrs_subset_privNbrs hu₂)).1.symm
      rw [← hci]; exact Finset.card_le_card hsub
    rw [← hArest_d2_eq, hZr_card] at hle; omega
  have hd2_hits_all_Zr : ∀ z ∈ Z_r, ∃ u ∈ actNbrs G (C.D 2) d₂, G.Adj z u := by
    choose g2 hg2Z hg2A using hd2_Zr'
    have hsub : (actNbrs G (C.D 2) d₂).attach.image (fun u => g2 u.1 u.2) ⊆ Z_r := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨⟨u, hu⟩, _, rfl⟩; exact hg2Z u hu
    have hci : ((actNbrs G (C.D 2) d₂).attach.image (fun u => g2 u.1 u.2)).card = Z_r.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach, ← hArest_d2_eq, hd2_card, hZr_card]
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq; dsimp only at heq; apply Subtype.ext; by_contra hne
      have hd2_nez : d₂ ≠ g2 u₁ hu₁ := fun h => by
        have : g2 u₁ hu₁ ∈ undomSet G (C.D 0) := by rw [RotC7.D, C.rot_undom 0]; exact Finset.mem_insert_of_mem (hZr_sub (hg2Z u₁ hu₁))
        exact (mem_undomSet.mp this).1 (Finset.mem_union_left _ (h ▸ hd₂R))
      exact no_cycle_4 hg hd2_nez hne (mem_privNbrs.mp (actNbrs_subset_privNbrs hu₁)).1 (hg2A u₁ hu₁).symm
        (by rw [heq]; exact hg2A u₂ hu₂) (mem_privNbrs.mp (actNbrs_subset_privNbrs hu₂)).1.symm
    have heq_img := Finset.eq_of_subset_of_card_le hsub (le_of_eq hci.symm)
    intro z hz; rw [← heq_img] at hz
    rcases Finset.mem_image.mp hz with ⟨⟨u, hu⟩, _, rfl⟩
    exact ⟨u, hu, hg2A u hu⟩
  -- Check s₁ ≁ s₂ (5-cycle v - z_v - s₁ - s₂ - s_v - v), hence d₂ ≠ d₁ and d₂ ∉ B₁, so d₂ ∈ D'!
  have hs1_not_adj_s2 : ¬ G.Adj s₁ s₂ := by
    intro hs1s2
    have hzv_notR : z_v ∉ C.R := fun h => (C.rot_max 0).1.1 (Finset.mem_union_left _ hv_in_R) (Finset.mem_union_left _ h)
      (G.ne_of_adj (mem_privNbrs.mp hzv_sd.1).1) (mem_privNbrs.mp hzv_sd.1).1
    have hs1_notR : s₁ ∉ C.R := fun h => (C.rot_max 0).1.1 (Finset.mem_union_left _ hd₁R) (Finset.mem_union_left _ h)
      (G.ne_of_adj (mem_privNbrs.mp hs₁R).1) (mem_privNbrs.mp hs₁R).1
    have hs2_notR : s₂ ∉ C.R := fun h => (C.rot_max 0).1.1 (Finset.mem_union_left _ hd₂R) (Finset.mem_union_left _ h)
      (G.ne_of_adj (mem_privNbrs.mp hs₂R).1) (mem_privNbrs.mp hs₂R).1
    have hsv_notR : s_v ∉ C.R := fun h => (C.rot_max 0).1.1 (Finset.mem_union_left _ hv_in_R) (Finset.mem_union_left _ h)
      (G.ne_of_adj (mem_privNbrs.mp hsvE).1) (mem_privNbrs.mp hsvE).1
    have hzv_nes2 : z_v ≠ s₂ := fun h => (mem_privNbrs.mp hs₂E).2 v (Finset.mem_union_left _ hv_in_R) hd₂v.symm (h ▸ (mem_privNbrs.mp hzv_sd.1).1)
    have hs1_nesv : s₁ ≠ s_v := fun h => hD'max'.1.1 hv_D' (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      (G.ne_of_adj (h ▸ (mem_privNbrs.mp hsvE).1)) (h ▸ (mem_privNbrs.mp hsvE).1)
    have hnd : [z_v, s₁, s₂, s_v, v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨G.ne_of_adj hzv_adj_s1, hzv_nes2, hzv_nesv, fun h => hzv_notR (h ▸ hv_in_R)⟩,
        ⟨G.ne_of_adj hs1s2, hs1_nesv, fun h => hs1_notR (h ▸ hv_in_R)⟩,
        ⟨G.ne_of_adj hsv_s2.symm, fun h => hs2_notR (h ▸ hv_in_R)⟩, fun h => hsv_notR (h ▸ hv_in_R)⟩
    exact no_cycle_5 hg hnd (mem_privNbrs.mp hzv_sd.1).1 hzv_adj_s1 hs1s2 hsv_s2.symm (mem_privNbrs.mp hsvE).1.symm
  have hd2_ned1 : d₂ ≠ d₁ := by
    intro h; subst h
    have hs2_eq_s1 : s₂ = s₁ := by
      have : s₂ ∈ privNbrs G (C.D 2) d₂ \ actNbrs G (C.D 2) d₂ := by rw [hd2_sing]; exact Finset.mem_singleton_self s₂
      rw [hd1_sing, Finset.mem_singleton] at this; exact this
    exact (mem_privNbrs.mp hsvE).2 s₁ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      (by intro h'; subst h'; exact privNbrs_not_mem (C.rot_max 2).1.1 (Finset.mem_union_left _ hd₂R) hs₁E (Finset.mem_union_left _ hv_in_R))
      (hs2_eq_s1 ▸ hsv_s2).symm
  have hd2_notB1 : d₂ ∉ B₁ := fun hB => by
    obtain ⟨sb, _, hs1sb, hsbsing, _⟩ := hB1_q d₂ hB
    have hsb_eq : sb = s₂ := by
      have : sb ∈ privNbrs G (C.D 2) d₂ \ actNbrs G (C.D 2) d₂ := by rw [hsbsing]; exact Finset.mem_singleton_self sb
      rw [hd2_sing, Finset.mem_singleton] at this; exact this
    exact hs1_not_adj_s2 (hsb_eq ▸ hs1sb)
  have hd2_in_D' : d₂ ∈ D' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left _ hd₂R, by rw [Finset.mem_insert]; push Not; exact ⟨hd2_ned1, hd2_notB1⟩⟩)
  -- Step 11: Prove privNbrs G D' d₂ = {s₂}!
  have hpriv_D'_d2 : privNbrs G D' d₂ = {s₂} := by
    ext w
    rw [Finset.mem_singleton]
    constructor
    · intro hw
      have hw_priv2 : w ∈ privNbrs G (C.D 2) d₂ := by
        rw [mem_privNbrs] at hw ⊢
        refine ⟨hw.1, fun a ha had2 haw => ?_⟩
        by_cases ha_rm : a ∈ insert d₁ B₁
        · by_cases hr0 : r = 0
          · -- r = 0: B₁ = ∅ so a = d₁ and N(w) ∩ C.D 2 = {d₁, d₂}; multi_dom_witness contradicts act = ∅!
            have hB1_emp : B₁ = ∅ := Finset.card_eq_zero.mp (by omega)
            have ha_eq : a = d₁ := by
              rcases Finset.mem_insert.mp ha_rm with h | hB
              · exact h
              · rw [hB1_emp] at hB; exact absurd hB (Finset.notMem_empty _)
            rw [ha_eq] at haw
            have hw_notD2 : w ∉ C.D 2 := fun h => (C.rot_max 2).1.1 (Finset.mem_union_left _ hd₂R) h (G.ne_of_adj hw.1) hw.1
            have hmulti : 2 ≤ ((C.D 2).filter (fun c => G.Adj c w)).card :=
              Finset.one_lt_card.mpr ⟨d₁, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hd₁R, haw⟩,
                d₂, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hd₂R, hw.1⟩, hd2_ned1.symm⟩
            obtain ⟨c, hcD2, hcw, p, hpE, z, hzZ, _, hpz⟩ :=
              multi_dom_witness hg hwvc (C.rot_max 2).1 hw_notD2 hmulti
            have hc_12 : c = d₁ ∨ c = d₂ := by
              by_contra hneither; push Not at hneither
              have hc_notrm : c ∉ insert d₁ B₁ := by simp [hB1_emp, hneither.1]
              exact hw.2 c (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcD2, hc_notrm⟩)) hneither.2 hcw
            have hpA : p ∈ actNbrs G (C.D 2) c := mem_actNbrs.mpr ⟨hpE, z, hzZ, hpz⟩
            rcases hc_12 with hc1 | hc2
            · rw [hc1] at hpA
              have : (actNbrs G (C.D 2) d₁).card = 0 := by rw [← hArest_d1_eq, hd1_card, hr0]
              have := Finset.card_pos.mpr ⟨p, hpA⟩; omega
            · rw [hc2] at hpA
              have : (actNbrs G (C.D 2) d₂).card = 0 := by rw [← hArest_d2_eq, hd2_card, hr0]
              have := Finset.card_pos.mpr ⟨p, hpA⟩; omega
          · -- r >= 1: pick z₁ ∈ Z_r, get 6-cycle z₁ - t_a - a - w - d₂ - u₁ - z₁!
            obtain ⟨z₁, hz₁Zr⟩ := Finset.card_pos.mp (by omega : 0 < Z_r.card)
            obtain ⟨t_a, htaA, hz1_ta⟩ : ∃ t_a ∈ actNbrs G (C.D 2) a, G.Adj z₁ t_a := by
              rcases Finset.mem_insert.mp ha_rm with rfl | haB
              · exact hd1_hits_all_Zr z₁ hz₁Zr
              · exact hB1_hits_all_Zr a haB z₁ hz₁Zr
            obtain ⟨u₁, hu1A, hz1_u1⟩ := hd2_hits_all_Zr z₁ hz₁Zr
            have htaE : t_a ∈ privNbrs G (C.D 2) a := actNbrs_subset_privNbrs htaA
            have hu1E : u₁ ∈ privNbrs G (C.D 2) d₂ := actNbrs_subset_privNbrs hu1A
            have haR : a ∈ C.R := by
              rcases Finset.mem_insert.mp ha_rm with rfl | haB
              · exact hd₁R
              · exact (hB1_sub_R a haB).1
            have hta_notD2 : t_a ∉ C.D 2 := privNbrs_not_mem (C.rot_max 2).1.1 ha htaE
            have hu1_notD2 : u₁ ∉ C.D 2 := privNbrs_not_mem (C.rot_max 2).1.1 (Finset.mem_union_left _ hd₂R) hu1E
            have hw_notD2 : w ∉ C.D 2 := fun h => (C.rot_max 2).1.1 (Finset.mem_union_left _ hd₂R) h (G.ne_of_adj hw.1) hw.1
            have hz1_Z : z₁ ∈ C.Zrest := hZr_sub hz₁Zr
            have hz1_notD2 : z₁ ∉ C.D 2 := (mem_undomSet.mp (by rw [RotC7.D, C.rot_undom 2]; exact Finset.mem_insert_of_mem hz1_Z)).1
            have hta_new : t_a ≠ w := fun h => (mem_privNbrs.mp htaE).2 d₂ (Finset.mem_union_left _ hd₂R) had2.symm (h ▸ hw.1)
            have hta_neu1 : t_a ≠ u₁ := fun h => (mem_privNbrs.mp htaE).2 d₂ (Finset.mem_union_left _ hd₂R) had2.symm (h ▸ (mem_privNbrs.mp hu1E).1)
            have hw_neu1 : w ≠ u₁ := fun h => hw.2 z₁ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hz₁Zr))
              (by intro h'; subst h'; exact hz1_notD2 (Finset.mem_union_left _ hd₂R)) (h ▸ hz1_u1)
            have hw_nez1 : w ≠ z₁ := fun h => C.R_not_adj_Zrest hd₂R hz1_Z (h ▸ hw.1)
            have hnd : [t_a, a, w, d₂, u₁, z₁].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, not_false_eq_true]
              refine ⟨⟨fun h => hta_notD2 (h ▸ ha), hta_new, fun h => hta_notD2 (h ▸ Finset.mem_union_left _ hd₂R), hta_neu1, G.ne_of_adj hz1_ta.symm⟩,
                ⟨fun h => hw_notD2 (h ▸ ha), had2, fun h => hu1_notD2 (h ▸ ha), fun h => hz1_notD2 (h ▸ ha)⟩,
                ⟨fun h => hw_notD2 (h ▸ Finset.mem_union_left _ hd₂R), hw_neu1, hw_nez1⟩,
                ⟨fun h => hu1_notD2 (h ▸ Finset.mem_union_left _ hd₂R), fun h => hz1_notD2 (h ▸ Finset.mem_union_left _ hd₂R)⟩,
                G.ne_of_adj hz1_u1.symm⟩
            exact no_cycle_6 hg hnd hz1_ta (mem_privNbrs.mp htaE).1.symm haw hw.1.symm (mem_privNbrs.mp hu1E).1 hz1_u1.symm
        · exact hw.2 a (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, ha_rm⟩)) had2 haw
      by_cases hwA : w ∈ actNbrs G (C.D 2) d₂
      · exfalso
        obtain ⟨z, hzZr, hzw⟩ := hd2_Zr' w hwA
        exact (mem_privNbrs.mp hw).2 z (Finset.mem_union_right _ (Finset.mem_insert_of_mem hzZr))
          (hR_ne_Zrest d₂ hd₂R z (hZr_sub hzZr)).symm hzw
      · have hw_sd : w ∈ privNbrs G (C.D 2) d₂ \ actNbrs G (C.D 2) d₂ := Finset.mem_sdiff.mpr ⟨hw_priv2, hwA⟩
        rw [hd2_sing, Finset.mem_singleton] at hw_sd; exact hw_sd
    · rintro rfl
      rw [mem_privNbrs]
      refine ⟨(mem_privNbrs.mp hs₂E).1, fun a ha had2 has2 => ?_⟩
      rcases Finset.mem_union.mp ha with haD | haX
      · exact (mem_privNbrs.mp hs₂E).2 a (Finset.mem_sdiff.mp haD).1 had2 has2
      · rcases Finset.mem_insert.mp haX with rfl | haZr
        · exact hs1_not_adj_s2 has2
        · exact hs₂_notA (Finset.mem_filter.mpr ⟨hs₂R, a, hZr_sub haZr, has2.symm⟩)
  -- Step 12: Step-1 swap d₂ → s₂ in D' drops priv(v) to {t_v}, contradicting t_v ~ C.c 0 ∈ Z(D'')!
  have hstep := step1_singleton_swap hg hwvc hD'max' hd2_in_D' hpriv_D'_d2
  have heff := step1_swap_effect hg hwvc hD'max' hd2_in_D' hpriv_D'_d2 hv_D' hd₂v.symm hsvE hsv_s2.symm
  have hD''_priv_v : privNbrs G (insert s₂ (D'.erase d₂)) v = {t_v} := by
    rw [heff.1, hpriv_D'_v, Finset.erase_insert (by simp [hsv_tv])]
  have hv_D'' : v ∈ insert s₂ (D'.erase d₂) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hd₂v.symm, hv_D'⟩)
  have hstep2 := step1_singleton_swap hg hwvc hstep.1 hv_D'' hD''_priv_v
  exact hstep2.2.2.2.1 (C.c 0) (by rw [hstep.2.2.1]; exact hc0_in_ZD') hc0_tv.symm

/-- Main Bridge Theorem: Every finite well-ve-covered graph with delta >= 3 and girth >= 7
    admits an efficient dominating set. -/
theorem exists_efficientDom (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) : ∃ D : Finset V, IsEfficientDom G D := by
  by_contra hno
  have hZne : ∀ D : Finset V, IsMaxDom G D → (undomSet G D).Nonempty := by
    intro D hD
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hno ⟨D, dom_isEfficientDom hg hwvc hD.1 hemp⟩
  exact not_exists_rotC7_with_singleton_W hg hwvc (exists_singleton_W_rotC7 hg hdeg hwvc hZne)

end FinalBridge

namespace EffDom

section FinsetHelpers

variable {V : Type} [DecidableEq V]

/-- Helper: pick a second distinct element from a Finset of card >= 2. -/
lemma exists_ne_in_card_ge_2 {s : Finset V} (hs : 2 ≤ s.card) (x : V) :
    ∃ y ∈ s, y ≠ x := by
  have : (s.erase x).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_le (s := s) (a := x)
    by_cases hx : x ∈ s
    · rw [Finset.card_erase_of_mem hx]; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega)
  obtain ⟨y, hy⟩ := this
  exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩

lemma exists_ne_two_in_card_ge_3 {s : Finset V} (hs : 3 ≤ s.card) (x y : V) :
    ∃ z ∈ s, z ≠ x ∧ z ≠ y := by
  have hsub : (s \ {x, y}).Nonempty := Finset.card_pos.mp (by
    have hle : (s ∩ {x, y}).card ≤ ({x, y} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
    have h2 : ({x, y} : Finset V).card ≤ 2 := by
      calc ({x, y} : Finset V).card ≤ 1 + ({y} : Finset V).card := by simpa using Finset.card_insert_le x {y}
        _ = 2 := by simp
    have hsd := Finset.card_sdiff_add_card_inter s {x, y}
    omega)
  obtain ⟨z, hz⟩ := hsub
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.1, hz.2.1, hz.2.2⟩

end FinsetHelpers

section EffDomBasic

variable {V : Type} {G : SimpleGraph V}

lemma eff_block_indep (hg : (7 : ℕ∞) ≤ G.egirth) {d u v : V}
    (hdu : G.Adj d u) (hdv : G.Adj d v) : ¬ G.Adj u v := fun huv =>
  no_cycle_3 hg hdu huv hdv.symm

end EffDomBasic

section EffDomNoFin

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma 4.10: No 4-regular triangle-free induced subgraph on a 9-element Finset. -/
lemma no_triangle_free_4_reg_9 (hg : (7 : ℕ∞) ≤ G.egirth) {V5 : Finset V}
    (hcard : V5.card = 9) (hreg : ∀ v ∈ V5, (V5.filter (fun u => G.Adj v u)).card = 4) : False := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < V5.card)
  let I := V5.filter (fun u => G.Adj v₀ u)
  let R := (V5.erase v₀) \ I
  have hIcard : I.card = 4 := hreg v₀ hv₀
  have hIsub : I ⊆ V5.erase v₀ := fun u hu =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm, (Finset.mem_filter.mp hu).1⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hIsub, Finset.card_erase_of_mem hv₀, hcard, hIcard]
  have hI_indep : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := fun u hu w hw huw =>
    no_cycle_3 hg (Finset.mem_filter.mp hu).2 huw (Finset.mem_filter.mp hw).2.symm
  -- Every u in I has 3 neighbors in R
  have hI_to_R : ∀ u ∈ I, (R.filter (fun r => G.Adj u r)).card = 3 := by
    intro u hu
    have huV5 : u ∈ V5 := (Finset.mem_filter.mp hu).1
    have hv₀u : G.Adj v₀ u := (Finset.mem_filter.mp hu).2
    have heq : R.filter (fun r => G.Adj u r) = (V5.filter (fun r => G.Adj u r)).erase v₀ := by
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨hrv0, hrV5⟩, _⟩, hur⟩; exact ⟨hrv0, hrV5, hur⟩
      · rintro ⟨hrv0, hrV5, hur⟩
        exact ⟨⟨⟨hrv0, hrV5⟩, fun hrI => hI_indep u hu r hrI hur⟩, hur⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv₀, hv₀u.symm⟩), hreg u huV5]
  -- Double counting edges between I and R
  have hIR_sum : ∑ r ∈ R, (I.filter (fun u => G.Adj r u)).card = 12 := by
    calc ∑ r ∈ R, (I.filter (fun u => G.Adj r u)).card
        = ∑ r ∈ R, ∑ u ∈ I, if G.Adj u r then 1 else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter]; simp [SimpleGraph.adj_comm]
      _ = ∑ u ∈ I, ∑ r ∈ R, if G.Adj u r then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ I, (R.filter (fun r => G.Adj u r)).card := by
          refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_filter]; simp
      _ = ∑ _u ∈ I, 3 := Finset.sum_congr rfl hI_to_R
      _ = 12 := by simp [hIcard]
  have hR_split : ∀ r ∈ R, (I.filter (fun u => G.Adj r u)).card + (R.filter (fun s => G.Adj r s)).card = 4 := by
    intro r hr
    have hrV5 : r ∈ V5 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hr).1).2
    have hr_notI : r ∉ I := (Finset.mem_sdiff.mp hr).2
    have hdisj : Disjoint (I.filter (fun u => G.Adj r u)) (R.filter (fun s => G.Adj r s)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff
    have hunion : I.filter (fun u => G.Adj r u) ∪ R.filter (fun s => G.Adj r s) = V5.filter (fun x => G.Adj r x) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, R, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro (⟨hxI, hrx⟩ | ⟨⟨⟨_, hxV5⟩, _⟩, hrx⟩)
        · exact ⟨(Finset.mem_filter.mp hxI).1, hrx⟩
        · exact ⟨hxV5, hrx⟩
      · rintro ⟨hxV5, hrx⟩
        by_cases hxI : x ∈ I
        · exact Or.inl ⟨hxI, hrx⟩
        · right
          have hxv0 : x ≠ v₀ := fun h => hr_notI (Finset.mem_filter.mpr ⟨hrV5, (h ▸ hrx).symm⟩)
          exact ⟨⟨⟨hxv0, hxV5⟩, hxI⟩, hrx⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hreg r hrV5]
  have hRR_sum : ∑ r ∈ R, (R.filter (fun s => G.Adj r s)).card = 4 := by
    have h := Finset.sum_add_distrib (s := R) (f := fun r => (I.filter (fun u => G.Adj r u)).card)
      (g := fun r => (R.filter (fun s => G.Adj r s)).card)
    have h16 : ∑ r ∈ R, ((I.filter (fun u => G.Adj r u)).card + (R.filter (fun s => G.Adj r s)).card) = 16 := by
      rw [Finset.sum_congr rfl hR_split]; simp [hRcard]
    omega
  -- Pick an edge r₁ ~ r₂ inside R
  have hex_r1 : ∃ r₁ ∈ R, 0 < (R.filter (fun s => G.Adj r₁ s)).card := by
    by_contra hall; push Not at hall
    have h0 : ∑ r ∈ R, (R.filter (fun s => G.Adj r s)).card = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hall r hr)
    omega
  obtain ⟨r₁, hr₁R, hpos1⟩ := hex_r1
  obtain ⟨r₂, hr₂m⟩ := Finset.card_pos.mp hpos1
  rw [Finset.mem_filter] at hr₂m
  obtain ⟨hr₂R, hr₁r₂⟩ := hr₂m
  have hne12 : r₁ ≠ r₂ := G.ne_of_adj hr₁r₂
  -- Show deg_R(r₁) + deg_R(r₂) <= 3
  have hdegR_le3 : (R.filter (fun s => G.Adj r₁ s)).card + (R.filter (fun s => G.Adj r₂ s)).card ≤ 3 := by
    by_contra hge4
    push Not at hge4
    have hrest0 : ∑ r ∈ (R.erase r₁).erase r₂, (R.filter (fun s => G.Adj r s)).card = 0 := by
      have h1 := Finset.add_sum_erase R (fun r => (R.filter (fun s => G.Adj r s)).card) hr₁R
      have hr₂_in : r₂ ∈ R.erase r₁ := Finset.mem_erase.mpr ⟨hne12.symm, hr₂R⟩
      have h2 := Finset.add_sum_erase (R.erase r₁) (fun r => (R.filter (fun s => G.Adj r s)).card) hr₂_in
      omega
    have hzero : ∀ r ∈ (R.erase r₁).erase r₂, (R.filter (fun s => G.Adj r s)).card = 0 :=
      fun r hr => Finset.sum_eq_zero_iff.mp hrest0 r hr
    have hsub1 : R.filter (fun s => G.Adj r₁ s) ⊆ {r₂} := by
      intro s hs; rw [Finset.mem_filter] at hs; rw [Finset.mem_singleton]
      by_contra hsr2
      have hs_in : s ∈ (R.erase r₁).erase r₂ := Finset.mem_erase.mpr ⟨hsr2, Finset.mem_erase.mpr ⟨(G.ne_of_adj hs.2).symm, hs.1⟩⟩
      have hpos : 0 < (R.filter (fun t => G.Adj s t)).card := Finset.card_pos.mpr ⟨r₁, Finset.mem_filter.mpr ⟨hr₁R, hs.2.symm⟩⟩
      have := hzero s hs_in; omega
    have hsub2 : R.filter (fun s => G.Adj r₂ s) ⊆ {r₁} := by
      intro s hs; rw [Finset.mem_filter] at hs; rw [Finset.mem_singleton]
      by_contra hsr1
      have hs_in : s ∈ (R.erase r₁).erase r₂ := Finset.mem_erase.mpr ⟨(G.ne_of_adj hs.2).symm, Finset.mem_erase.mpr ⟨hsr1, hs.1⟩⟩
      have hpos : 0 < (R.filter (fun t => G.Adj s t)).card := Finset.card_pos.mpr ⟨r₂, Finset.mem_filter.mpr ⟨hr₂R, hs.2.symm⟩⟩
      have := hzero s hs_in; omega
    have c1 : (R.filter (fun s => G.Adj r₁ s)).card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
    have c2 : (R.filter (fun s => G.Adj r₂ s)).card ≤ 1 := le_trans (Finset.card_le_card hsub2) (by simp)
    omega
  have hI12 : 5 ≤ (I.filter (fun u => G.Adj r₁ u)).card + (I.filter (fun u => G.Adj r₂ u)).card := by
    have s1 := hR_split r₁ hr₁R
    have s2 := hR_split r₂ hr₂R
    omega
  have hinter : (I.filter (fun u => G.Adj r₁ u) ∩ I.filter (fun u => G.Adj r₂ u)).Nonempty := by
    apply Finset.card_pos.mp
    have h1 := Finset.card_union_add_card_inter (I.filter (fun u => G.Adj r₁ u)) (I.filter (fun u => G.Adj r₂ u))
    have h2 : (I.filter (fun u => G.Adj r₁ u) ∪ I.filter (fun u => G.Adj r₂ u)).card ≤ I.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  obtain ⟨u, hu⟩ := hinter
  simp only [Finset.mem_inter, Finset.mem_filter] at hu
  exact no_cycle_3 hg hr₁r₂ hu.2.2 hu.1.2.symm

end EffDomNoFin

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section EffDomProof

variable {D : Finset V}

lemma eff_isMinIndepVeDom (hdeg : 3 ≤ G.minDegree) (hEff : IsEfficientDom G D) :
    IsMinimalIndepVeDominating G D := by
  have hve : IsVeDominating G D := by
    rw [isVeDominating_iff_undom_indep, hEff.2.1]; simp [SimpleGraph.IsIndepSet]
  rw [isMinimalIndepVeDominating_iff_privNbrs hEff.1 hve]
  intro v hv
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have := le_trans hdeg (G.minDegree_le_degree v); omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hp
  have hpnotD : p ∉ D := fun h => hEff.1 hv h (G.ne_of_adj hp) hp
  exact ⟨p, mem_privNbrs.mpr ⟨hp, fun u hu huv hup => huv (hEff.2.2 p hpnotD u hu v hv hup hp)⟩⟩

lemma eff_exists_center (hEff : IsEfficientDom G D) {w : V} (hw : w ∉ D) :
    ∃ d ∈ D, G.Adj d w := by
  have hnotZ : w ∉ undomSet G D := by rw [hEff.2.1]; exact Finset.notMem_empty _
  rw [mem_undomSet] at hnotZ
  push Not at hnotZ
  exact hnotZ hw

lemma eff_block_not_mem (hEff : IsEfficientDom G D) {d u : V} (hd : d ∈ D) (hdu : G.Adj d u) :
    u ∉ D := fun huD => hEff.1 hd huD (G.ne_of_adj hdu) hdu

lemma eff_block_unique_edge (hg : (7 : ℕ∞) ≤ G.egirth) (hEff : IsEfficientDom G D)
    {d₁ d₂ u₁ u₂ v₁ v₂ : V} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hne : d₁ ≠ d₂)
    (h1 : G.Adj d₁ u₁) (h2 : G.Adj d₁ u₂) (h3 : G.Adj d₂ v₁) (h4 : G.Adj d₂ v₂)
    (he1 : G.Adj u₁ v₁) (he2 : G.Adj u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hu₁D : u₁ ∉ D := eff_block_not_mem hEff hd₁ h1
  have hu₂D : u₂ ∉ D := eff_block_not_mem hEff hd₁ h2
  have hv₁D : v₁ ∉ D := eff_block_not_mem hEff hd₂ h3
  have hv₂D : v₂ ∉ D := eff_block_not_mem hEff hd₂ h4
  have disj : ∀ u v, G.Adj d₁ u → G.Adj d₂ v → u ≠ v := fun u v hdu hdv heq =>
    hne (hEff.2.2 u (eff_block_not_mem hEff hd₁ hdu) d₁ hd₁ d₂ hd₂ hdu (heq ▸ hdv))
  by_cases hu : u₁ = u₂
  · subst hu
    refine ⟨rfl, ?_⟩
    by_contra hv
    exact no_cycle_4 hg (by intro h; subst h; exact hu₁D hd₂) hv he1 h3.symm h4 he2.symm
  · by_cases hv : v₁ = v₂
    · subst hv
      exact absurd (no_cycle_4 hg (by intro h; subst h; exact hv₁D hd₁) hu h1 he1 he2.symm h2.symm) id
    · exfalso
      have hnd : [u₁, v₁, d₂, v₂, u₂, d₁].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨disj u₁ v₁ h1 h3, fun h => hu₁D (h ▸ hd₂), disj u₁ v₂ h1 h4, hu, fun h => hu₁D (h ▸ hd₁)⟩,
          ⟨fun h => hv₁D (h ▸ hd₂), hv, (disj u₂ v₁ h2 h3).symm, fun h => hv₁D (h ▸ hd₁)⟩,
          ⟨fun h => hv₂D (h ▸ hd₂), fun h => hu₂D (h ▸ hd₂), hne.symm⟩,
          ⟨(disj u₂ v₂ h2 h4).symm, fun h => hv₂D (h ▸ hd₁)⟩,
          fun h => hu₂D (h ▸ hd₁)⟩
      exact no_cycle_6 hg hnd h1 he1 h3.symm h4 he2.symm h2.symm

/-- Outside blocks hit by vertex s in C_d. -/
def hitBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (d s : V) : Finset V :=
  (D.erase d).filter (fun e => ∃ x ∈ G.neighborFinset e, G.Adj s x)

/-- Degree-3 outside blocks hit by vertex s in C_d. -/
def hitBlocks3 (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (d s : V) : Finset V :=
  (hitBlocks G D d s).filter (fun e => G.degree e = 3)

/-- Outside blocks in E_s also hit by vertex u. -/
def commonBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (d s u : V) : Finset V :=
  (hitBlocks G D d s).filter (fun f => ∃ w ∈ G.neighborFinset f, G.Adj u w)

/-- Degree-3 blocks in commonBlocks. -/
def commonBlocks3 (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (d s u : V) : Finset V :=
  (commonBlocks G D d s u).filter (fun f => G.degree f = 3)

lemma mem_hitBlocks {d s e : V} :
    e ∈ hitBlocks G D d s ↔ e ≠ d ∧ e ∈ D ∧ ∃ x, G.Adj e x ∧ G.Adj s x := by
  simp [hitBlocks, SimpleGraph.mem_neighborFinset, and_assoc]

lemma mem_hitBlocks3 {d s e : V} :
    e ∈ hitBlocks3 G D d s ↔ e ∈ hitBlocks G D d s ∧ G.degree e = 3 := by
  simp [hitBlocks3]

lemma card_hitBlocks (hg : (7 : ℕ∞) ≤ G.egirth) (hEff : IsEfficientDom G D)
    {d s : V} (hd : d ∈ D) (hds : G.Adj d s) :
    (hitBlocks G D d s).card = G.degree s - 1 := by
  have hsnotD : s ∉ D := eff_block_not_mem hEff hd hds
  let outN := (G.neighborFinset s).erase d
  have hcard_out : outN.card = G.degree s - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hds.symm), SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hcard_out]
  -- Bijection between outN and hitBlocks G D d s via unique center
  have hex_c : ∀ x ∈ outN, ∃ e ∈ hitBlocks G D d s, G.Adj e x := by
    intro x hx
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    have hxnotD : x ∉ D := fun hxD => hx.1 (hEff.2.2 s hsnotD x hxD d hd hx.2.symm hds)
    obtain ⟨e, heD, hex⟩ := eff_exists_center hEff hxnotD
    have hed : e ≠ d := fun heq => eff_block_indep hg hds (heq ▸ hex) hx.2
    exact ⟨e, mem_hitBlocks.mpr ⟨hed, heD, x, hex, hx.2⟩, hex⟩
  choose f hfB hfA using hex_c
  have hbij : (outN.attach.image (fun x => f x.1 x.2)) = hitBlocks G D d s := by
    ext e
    constructor
    · intro he; rcases Finset.mem_image.mp he with ⟨⟨x, hx⟩, _, rfl⟩; exact hfB x hx
    · intro he
      rw [mem_hitBlocks] at he
      obtain ⟨hed, heD, x, hex, hsx⟩ := he
      have hxout : x ∈ outN := Finset.mem_erase.mpr ⟨fun h => hed (by
        have := h ▸ hex; exact (hEff.1 heD hd hed this).elim), (G.mem_neighborFinset _ _).mpr hsx⟩
      refine Finset.mem_image.mpr ⟨⟨x, hxout⟩, Finset.mem_attach _ _, ?_⟩
      have hxnotD : x ∉ D := eff_block_not_mem hEff heD hex
      exact hEff.2.2 x hxnotD (f x hxout) (mem_hitBlocks.mp (hfB x hxout)).2.1 e heD (hfA x hxout) hex
  rw [← hbij, Finset.card_image_of_injective, Finset.card_attach]
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
  dsimp only at heq
  apply Subtype.ext
  have h1 := hfB x₁ hx₁
  rw [mem_hitBlocks] at h1
  have h1x := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hx₁).2
  have h2x := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hx₂).2
  exact (eff_block_unique_edge hg hEff hd h1.2.1 h1.1.symm hds hds (hfA x₁ hx₁) (by rw [heq]; exact hfA x₂ hx₂) h1x h2x).2

lemma hitBlocks_disjoint (hg : (7 : ℕ∞) ≤ G.egirth) (hEff : IsEfficientDom G D)
    {d s₁ s₂ : V} (hd : d ∈ D) (h1 : G.Adj d s₁) (h2 : G.Adj d s₂) (hne : s₁ ≠ s₂) :
    Disjoint (hitBlocks G D d s₁) (hitBlocks G D d s₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_hitBlocks] at he1 he2
  obtain ⟨hed, heD, x₁, hex₁, hs₁x₁⟩ := he1
  obtain ⟨_, _, x₂, hex₂, hs₂x₂⟩ := he2
  exact hne (eff_block_unique_edge hg hEff hd heD hed.symm h1 h2 hex₁ hex₂ hs₁x₁ hs₂x₂).1

/-- Lemma 4.1: Girth-7 Three-Center Exchange. -/
lemma three_center_exchange (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d e f a b x y z w : V}
    (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x)
    (hfy : G.Adj f y) (hby : G.Adj b y)
    (hez : G.Adj e z) (hzx : z ≠ x)
    (hfw : G.Adj f w) (hwy : w ≠ y)
    (hnzw : ¬ G.Adj z w) (hnxw : ¬ G.Adj x w) (hnyz : ¬ G.Adj y z)
    (hcov_ef : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = z ∨ v = y ∨ v = w) :
    ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
      ∃ t u v, G.neighborFinset h = {t, u, v} ∧ t ≠ u ∧ t ≠ v ∧ u ≠ v ∧
        (G.Adj a t ∨ G.Adj b t) ∧ G.Adj z u ∧ G.Adj w v := by
  have ha_notD := eff_block_not_mem hEff hd hda
  have hb_notD := eff_block_not_mem hEff hd hdb
  have hx_notD := eff_block_not_mem hEff he hex
  have hy_notD := eff_block_not_mem hEff hf hfy
  have hz_notD := eff_block_not_mem hEff he hez
  have hw_notD := eff_block_not_mem hEff hf hfw
  have hblk_ne : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
    fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne h1 h2 heq =>
      hne (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq ▸ h2))
  have haz_not : ¬ G.Adj a z := fun h => hzx ((eff_block_unique_edge hg hEff hd he hde hda hda hex hez hax h).2.symm)
  have hbz_not : ¬ G.Adj b z := fun h => hab (eff_block_unique_edge hg hEff hd he hde hda hdb hex hez hax h).1
  have haw_not : ¬ G.Adj a w := fun h => hab (eff_block_unique_edge hg hEff hd hf hdf hda hdb hfw hfy h hby).1
  have hbw_not : ¬ G.Adj b w := fun h => hwy ((eff_block_unique_edge hg hEff hd hf hdf hdb hdb hfy hfw hby h).2.symm)
  have hab_not : ¬ G.Adj a b := eff_block_indep hg hda hdb
  let T : Finset V := {a, b, z, w}
  let S : Finset V := (D \ {d, e, f}) ∪ T
  have hTcard : T.card = 4 := by
    have h1 : a ≠ z := hblk_ne d e a z hd he hde hda hez
    have h2 : a ≠ w := hblk_ne d f a w hd hf hdf hda hfw
    have h3 : b ≠ z := hblk_ne d e b z hd he hde hdb hez
    have h4 : b ≠ w := hblk_ne d f b w hd hf hdf hdb hfw
    have h5 : z ≠ w := hblk_ne e f z w he hf hef hez hfw
    simp [T, hab, h1, h2, h3, h4, h5]
  have hTdisjD : Disjoint D T := by
    rw [Finset.disjoint_left]
    intro u huD huT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
    rcases huT with rfl | rfl | rfl | rfl
    · exact ha_notD huD
    · exact hb_notD huD
    · exact hz_notD huD
    · exact hw_notD huD
  have hSind : G.IsIndepSet (S : Set V) := by
    have hTind : G.IsIndepSet (T : Set V) := by
      intro p hp q hq hne hpq
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first | exact hne rfl | exact hab_not hpq | exact hab_not hpq.symm |
        exact haz_not hpq | exact haz_not hpq.symm | exact haw_not hpq | exact haw_not hpq.symm |
        exact hbz_not hpq | exact hbz_not hpq.symm | exact hbw_not hpq | exact hbw_not hpq.symm |
        exact hnzw hpq | exact hnzw hpq.symm
    have hno_DT : ∀ u ∈ D \ {d, e, f}, ∀ t ∈ T, ¬ G.Adj u t := by
      intro u hu t ht hut
      rw [Finset.mem_sdiff] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hu.2.1 (hEff.2.2 t ha_notD u hu.1 d hd hut hda)
      · exact hu.2.1 (hEff.2.2 t hb_notD u hu.1 d hd hut hdb)
      · exact hu.2.2.1 (hEff.2.2 t hz_notD u hu.1 e he hut hez)
      · exact hu.2.2.2 (hEff.2.2 t hw_notD u hu.1 f hf hut hfw)
    intro p hp q hq hne hpq
    rw [Finset.coe_union, Set.mem_union] at hp hq
    rcases hp with hpD | hpT
    · rcases hq with hqD | hqT
      · exact hEff.1 (Finset.mem_sdiff.mp hpD).1 (Finset.mem_sdiff.mp hqD).1 hne hpq
      · exact hno_DT p hpD q hqT hpq
    · rcases hq with hqD | hqT
      · exact hno_DT q hqD p hpT hpq.symm
      · exact hTind hpT hqT hne hpq
  have hSve : IsVeDominating G S := by
    rw [isVeDominating_iff_undom_indep]
    intro p hp q hq hne hpq
    rw [Finset.mem_coe, mem_undomSet] at hp hq
    have classify : ∀ u, u ∈ undomSet G S →
        (G.Adj d u ∧ u ≠ a ∧ u ≠ b) ∨ (G.Adj e u ∧ u ≠ x ∧ u ≠ z) ∨ (G.Adj f u ∧ u ≠ y ∧ u ≠ w) := by
      intro u hu
      rw [mem_undomSet] at hu
      have hu_notD : u ∉ D := by
        intro huD
        by_cases h1 : u = d; · subst h1; exact hu.2 a (Finset.mem_union_right _ (by simp [T])) hda.symm
        by_cases h2 : u = e; · subst h2; exact hu.2 z (Finset.mem_union_right _ (by simp [T])) hez.symm
        by_cases h3 : u = f; · subst h3; exact hu.2 w (Finset.mem_union_right _ (by simp [T])) hfw.symm
        exact hu.1 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huD, by simp [h1, h2, h3]⟩))
      obtain ⟨c, hcD, hcu⟩ := eff_exists_center hEff hu_notD
      by_cases h1 : c = d
      · subst h1; left
        exact ⟨hcu, fun h => hu.1 (Finset.mem_union_right _ (by simp [T, h])),
          fun h => hu.1 (Finset.mem_union_right _ (by simp [T, h]))⟩
      · by_cases h2 : c = e
        · subst h2; right; left
          exact ⟨hcu, fun h => hu.2 a (Finset.mem_union_right _ (by simp [T])) (h ▸ hax),
            fun h => hu.1 (Finset.mem_union_right _ (by simp [T, h]))⟩
        · by_cases h3 : c = f
          · subst h3; right; right
            exact ⟨hcu, fun h => hu.2 b (Finset.mem_union_right _ (by simp [T])) (h ▸ hby),
              fun h => hu.1 (Finset.mem_union_right _ (by simp [T, h]))⟩
          · exact absurd hcu (hu.2 c (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcD, by simp [h1, h2, h3]⟩)))
    rcases classify p (mem_undomSet.mpr hp) with ⟨hdp, hpa, hpb⟩ | ⟨hep, hpx, hpz⟩ | ⟨hfp, hpy, hpw⟩
    · rcases classify q (mem_undomSet.mpr hq) with ⟨hdq, _, _⟩ | ⟨heq, hqx, hqz⟩ | ⟨hfq, hqy, hqw⟩
      · exact eff_block_indep hg hdp hdq hpq
      · exact hpa (eff_block_unique_edge hg hEff hd he hde hdp hda heq hex hpq hax).1
      · exact hpb (eff_block_unique_edge hg hEff hd hf hdf hdp hdb hfq hfy hpq hby).1
    · rcases classify q (mem_undomSet.mpr hq) with ⟨hdq, hqa, _⟩ | ⟨heq, _, _⟩ | ⟨hfq, hqy, hqw⟩
      · exact hqa (eff_block_unique_edge hg hEff hd he hde hdq hda hep hex hpq.symm hax).1
      · exact eff_block_indep hg hep heq hpq
      · rcases hcov_ef p q hep hfq hpq with rfl | rfl | rfl | rfl
        · exact hpx rfl
        · exact hpz rfl
        · exact hqy rfl
        · exact hqw rfl
    · rcases classify q (mem_undomSet.mpr hq) with ⟨hdq, _, hqb⟩ | ⟨heq, hqx, hqz⟩ | ⟨hfq, _, _⟩
      · exact hqb (eff_block_unique_edge hg hEff hd hf hdf hdq hdb hfp hfy hpq.symm hby).1
      · rcases hcov_ef q p heq hfp hpq.symm with rfl | rfl | rfl | rfl
        · exact hqx rfl
        · exact hqz rfl
        · exact hpy rfl
        · exact hpw rfl
      · exact eff_block_indep hg hfp hfq hpq
  have hScard : S.card = D.card + 1 := by
    have hsub3 : ({d, e, f} : Finset V) ⊆ D := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    have hcard3 : ({d, e, f} : Finset V).card = 3 := by simp [hde, hdf, hef]
    have hdisj_s : Disjoint (D \ {d, e, f}) T := Disjoint.mono_left Finset.sdiff_subset hTdisjD
    rw [Finset.card_union_of_disjoint hdisj_s, Finset.card_sdiff_of_subset hsub3, hcard3, hTcard]
    have hle : 3 ≤ D.card := by rw [← hcard3]; exact Finset.card_le_card hsub3
    omega
  have hnotmin : ¬ IsMinimalIndepVeDominating G S := fun hSmin => by
    have heq := hwvc D S (eff_isMinIndepVeDom hdeg hEff) hSmin
    omega
  rw [isMinimalIndepVeDominating_iff_privNbrs hSind hSve] at hnotmin
  push Not at hnotmin
  obtain ⟨h, hhS, hh_emp⟩ := hnotmin
  -- Show h is not in T (a has x, b has y, z has e, w has f)
  have hh_notT : h ∉ T := by
    intro hhT
    have hne_emp : ∀ p, p ∈ privNbrs G S h → False := fun p hp => by rw [hh_emp] at hp; exact Finset.notMem_empty _ hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hhT
    rcases hhT with rfl | rfl | rfl | rfl
    · apply hne_emp x
      rw [mem_privNbrs]
      refine ⟨hax, fun u hu hua hux => ?_⟩
      rcases Finset.mem_union.mp hu with huD | huT
      · rw [Finset.mem_sdiff] at huD
        have := hEff.2.2 x hx_notD u huD.1 e he hux hex
        exact huD.2 (by simp [this])
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl | rfl
        · exact hua rfl
        · exact hab (eff_block_unique_edge hg hEff hd he hde hda hdb hex hex hax hux).1
        · exact eff_block_indep hg hez hex hux
        · exact hnxw hux.symm
    · apply hne_emp y
      rw [mem_privNbrs]
      refine ⟨hby, fun u hu hub huy => ?_⟩
      rcases Finset.mem_union.mp hu with huD | huT
      · rw [Finset.mem_sdiff] at huD
        have := hEff.2.2 y hy_notD u huD.1 f hf huy hfy
        exact huD.2 (by simp [this])
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl | rfl
        · exact hab (eff_block_unique_edge hg hEff hd hf hdf hda hdb hfy hfy huy hby).1
        · exact hub rfl
        · exact hnyz huy.symm
        · exact eff_block_indep hg hfw hfy huy
    · apply hne_emp e
      rw [mem_privNbrs]
      refine ⟨hez.symm, fun u hu huz hue => ?_⟩
      rcases Finset.mem_union.mp hu with huD | huT
      · rw [Finset.mem_sdiff] at huD
        exact hEff.1 huD.1 he (fun h' => huD.2 (by simp [h'])) hue
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl | rfl
        · exact hde (hEff.2.2 u ha_notD d hd e he hda hue.symm)
        · exact hde (hEff.2.2 u hb_notD d hd e he hdb hue.symm)
        · exact huz rfl
        · exact hef (hEff.2.2 u hw_notD e he f hf hue.symm hfw)
    · apply hne_emp f
      rw [mem_privNbrs]
      refine ⟨hfw.symm, fun u hu huw huf => ?_⟩
      rcases Finset.mem_union.mp hu with huD | huT
      · rw [Finset.mem_sdiff] at huD
        exact hEff.1 huD.1 hf (fun h' => huD.2 (by simp [h'])) huf
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
        rcases huT with rfl | rfl | rfl | rfl
        · exact hdf (hEff.2.2 u ha_notD d hd f hf hda huf.symm)
        · exact hdf (hEff.2.2 u hb_notD d hd f hf hdb huf.symm)
        · exact hef (hEff.2.2 u hz_notD e he f hf hez huf.symm)
        · exact huw rfl
  have hhD_sdiff : h ∈ D \ {d, e, f} := by
    rcases Finset.mem_union.mp hhS with h1 | h2
    · exact h1
    · exact absurd h2 hh_notT
  rw [Finset.mem_sdiff] at hhD_sdiff
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hhD_sdiff
  obtain ⟨hhD, hhd, hhe, hhf⟩ := hhD_sdiff
  -- Every vertex p in C_h must be adjacent to some vertex of T
  have hall_hit : ∀ p ∈ G.neighborFinset h, (G.Adj a p ∨ G.Adj b p) ∨ G.Adj z p ∨ G.Adj w p := by
    intro p hp
    rw [SimpleGraph.mem_neighborFinset] at hp
    have hpnotS : p ∉ privNbrs G S h := by rw [hh_emp]; exact Finset.notMem_empty _
    rw [mem_privNbrs] at hpnotS
    push Not at hpnotS
    obtain ⟨u, huS, huh, hup⟩ := hpnotS hp
    rcases Finset.mem_union.mp huS with huD | huT
    · exfalso
      have hpnotD := eff_block_not_mem hEff hhD hp
      exact huh (hEff.2.2 p hpnotD u (Finset.mem_sdiff.mp huD).1 h hhD hup hp)
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl hup)
      · exact Or.inl (Or.inr hup)
      · exact Or.inr (Or.inl hup)
      · exact Or.inr (Or.inr hup)
  -- Each of {a,b}, z, w hits at most one vertex of C_h
  have huniq_ab : ∀ p₁ p₂, G.Adj h p₁ → G.Adj h p₂ →
      (G.Adj a p₁ ∨ G.Adj b p₁) → (G.Adj a p₂ ∨ G.Adj b p₂) → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ h1 h2
    rcases h1 with ha1 | hb1 <;> rcases h2 with ha2 | hb2
    · exact (eff_block_unique_edge hg hEff hd hhD (Ne.symm hhd) hda hda hp₁ hp₂ ha1 ha2).2
    · exact (eff_block_unique_edge hg hEff hd hhD (Ne.symm hhd) hda hdb hp₁ hp₂ ha1 hb2).2
    · exact (eff_block_unique_edge hg hEff hd hhD (Ne.symm hhd) hdb hda hp₁ hp₂ hb1 ha2).2
    · exact (eff_block_unique_edge hg hEff hd hhD (Ne.symm hhd) hdb hdb hp₁ hp₂ hb1 hb2).2
  have huniq_z : ∀ p₁ p₂, G.Adj h p₁ → G.Adj h p₂ → G.Adj z p₁ → G.Adj z p₂ → p₁ = p₂ :=
    fun p₁ p₂ hp₁ hp₂ h1 h2 => (eff_block_unique_edge hg hEff he hhD (Ne.symm hhe) hez hez hp₁ hp₂ h1 h2).2
  have huniq_w : ∀ p₁ p₂, G.Adj h p₁ → G.Adj h p₂ → G.Adj w p₁ → G.Adj w p₂ → p₁ = p₂ :=
    fun p₁ p₂ hp₁ hp₂ h1 h2 => (eff_block_unique_edge hg hEff hf hhD (Ne.symm hhf) hfw hfw hp₁ hp₂ h1 h2).2
  let Sab := (G.neighborFinset h).filter (fun p => G.Adj a p ∨ G.Adj b p)
  let Sz := (G.neighborFinset h).filter (fun p => G.Adj z p)
  let Sw := (G.neighborFinset h).filter (fun p => G.Adj w p)
  have hSab_le : Sab.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ =>
    huniq_ab p₁ p₂ ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp₁).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp₂).1)
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hSz_le : Sz.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ =>
    huniq_z p₁ p₂ ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp₁).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp₂).1)
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hSw_le : Sw.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ =>
    huniq_w p₁ p₂ ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp₁).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp₂).1)
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hcov_Nh : G.neighborFinset h ⊆ Sab ∪ (Sz ∪ Sw) := by
    intro p hp
    rcases hall_hit p hp with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩))
  have hdeg_h : 3 ≤ G.degree h := le_trans hdeg (G.minDegree_le_degree h)
  have hcard_Nh : G.degree h ≤ Sab.card + Sz.card + Sw.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc (G.neighborFinset h).card ≤ (Sab ∪ (Sz ∪ Sw)).card := Finset.card_le_card hcov_Nh
      _ ≤ Sab.card + (Sz ∪ Sw).card := Finset.card_union_le _ _
      _ ≤ Sab.card + (Sz.card + Sw.card) := by linarith [Finset.card_union_le Sz Sw]
      _ = Sab.card + Sz.card + Sw.card := by ring
  have hdeg3 : G.degree h = 3 := by omega
  have hSab1 : Sab.card = 1 := by omega
  have hSz1 : Sz.card = 1 := by omega
  have hSw1 : Sw.card = 1 := by omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hSab1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hSz1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hSw1
  have ht_mem : t ∈ Sab := by rw [ht]; exact Finset.mem_singleton_self t
  have hu_mem : u ∈ Sz := by rw [hu]; exact Finset.mem_singleton_self u
  have hv_mem : v ∈ Sw := by rw [hv]; exact Finset.mem_singleton_self v
  have hNh_sub : G.neighborFinset h ⊆ {t, u, v} := by
    intro p hp
    have := hcov_Nh hp
    rw [ht, hu, hv] at this
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at this ⊢
    tauto
  have hNh_eq : G.neighborFinset h = {t, u, v} := by
    apply Finset.eq_of_subset_of_card_le hNh_sub
    have hcard_le3 : ({t, u, v} : Finset V).card ≤ 3 := by
      have h1 := Finset.card_insert_le t ({u, v} : Finset V)
      have h2 := Finset.card_insert_le u ({v} : Finset V)
      simp at h2; omega
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
    exact hcard_le3
  have hcard3 : ({t, u, v} : Finset V).card = 3 := by
    rw [← hNh_eq, SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
  have htu : t ≠ u := by intro heq; subst heq; simp at hcard3; have := Finset.card_insert_le t {v}; simp at this; omega
  have htv : t ≠ v := by intro heq; subst heq; simp at hcard3; have := Finset.card_insert_le u {t}; simp at this; omega
  have huv : u ≠ v := by intro heq; subst heq; simp at hcard3; have := Finset.card_insert_le t {u}; simp at this; omega
  exact ⟨h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, hNh_eq, htu, htv, huv,
    (Finset.mem_filter.mp ht_mem).2, (Finset.mem_filter.mp hu_mem).2, (Finset.mem_filter.mp hv_mem).2⟩


/-- Proposition 4.2: There exists a degree-3 center in D. -/
lemma exists_deg3_center (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D) (hDne : D.Nonempty) :
    ∃ h ∈ D, G.degree h = 3 := by
  obtain ⟨d, hd⟩ := hDne
  have hdd : 3 ≤ (G.neighborFinset d).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree d)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset d).card)
  obtain ⟨b, hb, hba⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset d).card) a
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  have hEa : 2 ≤ (hitBlocks G D d a).card := by
    rw [card_hitBlocks hg hEff hd ha]; have := le_trans hdeg (G.minDegree_le_degree a); omega
  have hEb : 2 ≤ (hitBlocks G D d b).card := by
    rw [card_hitBlocks hg hEff hd hb]; have := le_trans hdeg (G.minDegree_le_degree b); omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D d a).card)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D d b).card)
  have hef : e ≠ f := fun heq =>
    Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd ha hb hba.symm) he (heq ▸ hf)
  rw [mem_hitBlocks] at he hf
  obtain ⟨hed, heD, x, hex, hax⟩ := he
  obtain ⟨hfd, hfD, y, hfy, hby⟩ := hf
  have hxy_not : ¬ G.Adj x y := fun hxy => by
    have hnd : [a, x, y, b, d].Nodup := by
      have haD := eff_block_not_mem hEff hd ha
      have hbD := eff_block_not_mem hEff hd hb
      have hxD := eff_block_not_mem hEff heD hex
      have hyD := eff_block_not_mem hEff hfD hfy
      have hblk : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
        fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne h1 h2 heq =>
          hne (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq ▸ h2))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨hblk d e a x hd heD hed.symm ha hex, hblk d f a y hd hfD hfd.symm ha hfy, hba.symm, fun h => haD (h ▸ hd)⟩,
        ⟨hblk e f x y heD hfD hef hex hfy, (hblk d e b x hd heD hed.symm hb hex).symm, fun h => hxD (h ▸ hd)⟩,
        ⟨(hblk d f b y hd hfD hfd.symm hb hfy).symm, fun h => hyD (h ▸ hd)⟩,
        fun h => hbD (h ▸ hd)⟩
    exact no_cycle_5 hg hnd ha hax hxy hby.symm hb.symm
  have hde_c : 3 ≤ (G.neighborFinset e).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree e)
  have hdf_c : 3 ≤ (G.neighborFinset f).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree f)
  -- Pick a valid pair (z, w) depending on whether a C_e - C_f edge exists
  by_cases hedge : ∃ u₀ v₀, G.Adj e u₀ ∧ G.Adj f v₀ ∧ G.Adj u₀ v₀
  · obtain ⟨u₀, v₀, heu₀, hfv₀, hu₀v₀⟩ := hedge
    have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = u₀ ∧ v = v₀ :=
      fun u v hu hv huv => eff_block_unique_edge hg hEff heD hfD hef hu heu₀ hv hfv₀ huv hu₀v₀
    by_cases hux : u₀ = x
    · subst hux
      have hvy : v₀ ≠ y := fun h => hxy_not (h ▸ hu₀v₀)
      obtain ⟨z, hz, hzx⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset e).card) u₀
      obtain ⟨w, hw, hwy, hwv₀⟩ := exists_ne_two_in_card_ge_3 hdf_c y v₀
      rw [SimpleGraph.mem_neighborFinset] at hz hw
      obtain ⟨h, hhD, _, _, _, hdeg3, _⟩ := three_center_exchange hg hdeg hwvc hEff
        hd heD hfD hed.symm hfd.symm hef ha hb hba.symm hex hax hfy hby hz hzx hw hwy
        (fun h => hzx (huniq z w hz hw h).1) (fun h => hwv₀ (huniq u₀ w hex hw h).2)
        (fun h => hzx (huniq z y hz hfy h.symm).1)
        (fun u v hu hv huv => Or.inl (huniq u v hu hv huv).1)
      exact ⟨h, hhD, hdeg3⟩
    · by_cases hvy : v₀ = y
      · subst hvy
        obtain ⟨z, hz, hzx, hzu₀⟩ := exists_ne_two_in_card_ge_3 hde_c x u₀
        obtain ⟨w, hw, hwy⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset f).card) v₀
        rw [SimpleGraph.mem_neighborFinset] at hz hw
        obtain ⟨h, hhD, _, _, _, hdeg3, _⟩ := three_center_exchange hg hdeg hwvc hEff
          hd heD hfD hed.symm hfd.symm hef ha hb hba.symm hex hax hfy hby hz hzx hw hwy
          (fun h => hzu₀ (huniq z w hz hw h).1) (fun h => hux (huniq x w hex hw h).1.symm)
          (fun h => hzu₀ (huniq z v₀ hz hfy h.symm).1)
          (fun u v hu hv huv => Or.inr (Or.inr (Or.inl (huniq u v hu hv huv).2)))
        exact ⟨h, hhD, hdeg3⟩
      · obtain ⟨w, hw, hwy, hwv₀⟩ := exists_ne_two_in_card_ge_3 hdf_c y v₀
        rw [SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨h, hhD, _, _, _, hdeg3, _⟩ := three_center_exchange hg hdeg hwvc hEff
          hd heD hfD hed.symm hfd.symm hef ha hb hba.symm hex hax hfy hby heu₀ hux hw hwy
          (fun h => hwv₀ (huniq u₀ w heu₀ hw h).2) (fun h => hux (huniq x w hex hw h).1.symm)
          (fun h => hvy (huniq u₀ y heu₀ hfy h.symm).2.symm)
          (fun u v hu hv huv => Or.inr (Or.inl (huniq u v hu hv huv).1))
        exact ⟨h, hhD, hdeg3⟩
  · push Not at hedge
    obtain ⟨z, hz, hzx⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset e).card) x
    obtain ⟨w, hw, hwy⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset f).card) y
    rw [SimpleGraph.mem_neighborFinset] at hz hw
    obtain ⟨h, hhD, _, _, _, hdeg3, _⟩ := three_center_exchange hg hdeg hwvc hEff
      hd heD hfD hed.symm hfd.symm hef ha hb hba.symm hex hax hfy hby hz hzx hw hwy
      (hedge z w hz hw) (hedge x w hex hw) (fun h => hedge z y hz hfy h.symm)
      (fun u v hu hv huv => absurd huv (hedge u v hu hv))
    exact ⟨h, hhD, hdeg3⟩

/-- Lemma 4.3: Girth-7 Kill-Set Lemma. -/
lemma kill_set_lemma (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d e f a x : V} (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x)
    (hall : ∀ z ∈ (G.neighborFinset e).erase x,
      ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
        ∃ t u v w, G.neighborFinset h = {t, u, v} ∧ t ≠ u ∧ t ≠ v ∧ u ≠ v ∧
          G.Adj a t ∧ G.Adj z u ∧ G.Adj f w ∧ G.Adj w v) : False := by
  let Z : Finset V := (G.neighborFinset e).erase x
  choose h_fn hhD hhd hhe hhf hhdeg t_fn u_fn v_fn w_fn hNh htu htv huv hat hzu hfw hwv using hall
  have hh_inj : ∀ z₁ (hz₁ : z₁ ∈ Z) z₂ (hz₂ : z₂ ∈ Z), h_fn z₁ hz₁ = h_fn z₂ hz₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁e : G.Adj e z₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₁).2
    have hz₂e : G.Adj e z₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₂).2
    have hu₁ : G.Adj (h_fn z₁ hz₁) (u_fn z₁ hz₁) := by
      rw [← SimpleGraph.mem_neighborFinset, hNh z₁ hz₁]; simp
    have hu₂ : G.Adj (h_fn z₁ hz₁) (u_fn z₂ hz₂) := by
      rw [← SimpleGraph.mem_neighborFinset, heq, hNh z₂ hz₂]; simp
    exact (eff_block_unique_edge hg hEff he (hhD z₁ hz₁) (hhe z₁ hz₁).symm hz₁e hz₂e hu₁ hu₂
      (hzu z₁ hz₁) (hzu z₂ hz₂)).1
  let Hset : Finset V := Z.attach.image (fun z => h_fn z.1 z.2)
  let Uset : Finset V := insert d (insert e Hset)
  let Xset : Finset V := insert a (Z.attach.image (fun z => u_fn z.1 z.2))
  let Skill : Finset V := (D \ Uset) ∪ Xset
  have hHcard : Hset.card = Z.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq; exact Subtype.ext (hh_inj z₁ hz₁ z₂ hz₂ heq)
  have hu_inj : ∀ z₁ (hz₁ : z₁ ∈ Z) z₂ (hz₂ : z₂ ∈ Z), u_fn z₁ hz₁ = u_fn z₂ hz₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hu₁ : G.Adj (h_fn z₁ hz₁) (u_fn z₁ hz₁) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
    have hu₂ : G.Adj (h_fn z₂ hz₂) (u_fn z₂ hz₂) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
    have hheq : h_fn z₁ hz₁ = h_fn z₂ hz₂ :=
      hEff.2.2 (u_fn z₁ hz₁) (eff_block_not_mem hEff (hhD z₁ hz₁) hu₁)
        (h_fn z₁ hz₁) (hhD z₁ hz₁) (h_fn z₂ hz₂) (hhD z₂ hz₂) hu₁ (heq ▸ hu₂)
    exact hh_inj z₁ hz₁ z₂ hz₂ hheq
  have hUcard : Uset.card = Z.card + 2 := by
    have hd_notH : d ∉ Hset := by
      intro h; rcases Finset.mem_image.mp h with ⟨⟨z, hz⟩, _, heq⟩; exact hhd z hz heq
    have he_notH : e ∉ Hset := by
      intro h; rcases Finset.mem_image.mp h with ⟨⟨z, hz⟩, _, heq⟩; exact hhe z hz heq
    rw [Finset.card_insert_of_notMem (by simp [hde, hd_notH]),
      Finset.card_insert_of_notMem he_notH, hHcard]
  have hXcard : Xset.card = Z.card + 1 := by
    have ha_notU : a ∉ Z.attach.image (fun z => u_fn z.1 z.2) := by
      intro h; rcases Finset.mem_image.mp h with ⟨⟨z, hz⟩, _, heq⟩
      have hu : G.Adj (h_fn z hz) (u_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      exact hhd z hz (hEff.2.2 a (eff_block_not_mem hEff hd hda) (h_fn z hz) (hhD z hz) d hd (heq ▸ hu) hda)
    rw [Finset.card_insert_of_notMem ha_notU, Finset.card_image_of_injective, Finset.card_attach]
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq; exact Subtype.ext (hu_inj z₁ hz₁ z₂ hz₂ heq)
  have hUsubD : Uset ⊆ D := by
    intro u hu
    simp only [Uset, Finset.mem_insert] at hu
    rcases hu with rfl | rfl | huH
    · exact hd
    · exact he
    · rcases Finset.mem_image.mp huH with ⟨⟨z, hz⟩, _, rfl⟩; exact hhD z hz
  have hXdisjD : Disjoint D Xset := by
    rw [Finset.disjoint_left]
    intro u huD huX
    rcases Finset.mem_insert.mp huX with rfl | huU
    · exact eff_block_not_mem hEff hd hda huD
    · rcases Finset.mem_image.mp huU with ⟨⟨z, hz⟩, _, rfl⟩
      have hu : G.Adj (h_fn z hz) (u_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      exact eff_block_not_mem hEff (hhD z hz) hu huD
  have hScard : Skill.card < D.card := by
    have hdisj : Disjoint (D \ Uset) Xset := Disjoint.mono_left Finset.sdiff_subset hXdisjD
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hUsubD, hUcard, hXcard]
    have hle : Z.card + 2 ≤ D.card := by rw [← hUcard]; exact Finset.card_le_card hUsubD
    omega
  have hSind : G.IsIndepSet (Skill : Set V) := by
    have hXind : G.IsIndepSet (Xset : Set V) := by
      intro p hp q hq hne hpq
      rw [Finset.coe_insert, Set.mem_insert_iff] at hp hq
      rcases hp with rfl | hpU
      · rcases hq with rfl | hqU
        · exact hne rfl
        · rcases Finset.mem_image.mp hqU with ⟨⟨z, hz⟩, _, rfl⟩
          have ht : G.Adj (h_fn z hz) (t_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
          have hu : G.Adj (h_fn z hz) (u_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
          exact htu z hz (eff_block_unique_edge hg hEff hd (hhD z hz) (hhd z hz).symm hda hda ht hu (hat z hz) hpq).2
      · rcases hq with rfl | hqU
        · rcases Finset.mem_image.mp hpU with ⟨⟨z, hz⟩, _, rfl⟩
          have ht : G.Adj (h_fn z hz) (t_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
          have hu : G.Adj (h_fn z hz) (u_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
          exact htu z hz (eff_block_unique_edge hg hEff hd (hhD z hz) (hhd z hz).symm hda hda ht hu (hat z hz) hpq.symm).2
        · rcases Finset.mem_image.mp hpU with ⟨⟨z₁, hz₁⟩, _, rfl⟩
          rcases Finset.mem_image.mp hqU with ⟨⟨z₂, hz₂⟩, _, rfl⟩
          have hz12 : z₁ ≠ z₂ := fun h => hne (by subst h; rfl)
          have hez₁ : G.Adj e z₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₁).2
          have hez₂ : G.Adj e z₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₂).2
          have hu₁ : G.Adj (h_fn z₁ hz₁) (u_fn z₁ hz₁) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
          have hu₂ : G.Adj (h_fn z₂ hz₂) (u_fn z₂ hz₂) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
          have hblk : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
            fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne' h1 h2 heq =>
              hne' (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq ▸ h2))
          have hnd : [z₁, u_fn z₁ hz₁, u_fn z₂ hz₂, z₂, e].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true]
            refine ⟨⟨hblk e (h_fn z₁ hz₁) z₁ _ he (hhD z₁ hz₁) (hhe z₁ hz₁).symm hez₁ hu₁,
                hblk e (h_fn z₂ hz₂) z₁ _ he (hhD z₂ hz₂) (hhe z₂ hz₂).symm hez₁ hu₂,
                hz12, fun h => eff_block_not_mem hEff he hez₁ (h ▸ he)⟩,
              ⟨hne, (hblk e (h_fn z₁ hz₁) z₂ _ he (hhD z₁ hz₁) (hhe z₁ hz₁).symm hez₂ hu₁).symm,
                fun h => eff_block_not_mem hEff (hhD z₁ hz₁) hu₁ (h ▸ he)⟩,
              ⟨(hblk e (h_fn z₂ hz₂) z₂ _ he (hhD z₂ hz₂) (hhe z₂ hz₂).symm hez₂ hu₂).symm,
                fun h => eff_block_not_mem hEff (hhD z₂ hz₂) hu₂ (h ▸ he)⟩,
              fun h => eff_block_not_mem hEff he hez₂ (h ▸ he)⟩
          exact no_cycle_5 hg hnd hez₁ (hzu z₁ hz₁) hpq (hzu z₂ hz₂).symm hez₂.symm
    have hno_DX : ∀ c ∈ D \ Uset, ∀ y ∈ Xset, ¬ G.Adj c y := by
      intro c hc y hy hcy
      rw [Finset.mem_sdiff] at hc
      rcases Finset.mem_insert.mp hy with rfl | hyU
      · exact hc.2 (by rw [hEff.2.2 y (eff_block_not_mem hEff hd hda) c hc.1 d hd hcy hda]; simp [Uset])
      · rcases Finset.mem_image.mp hyU with ⟨⟨z, hz⟩, _, rfl⟩
        have hu : G.Adj (h_fn z hz) (u_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
        have heq := hEff.2.2 (u_fn z hz) (eff_block_not_mem hEff (hhD z hz) hu) c hc.1 (h_fn z hz) (hhD z hz) hcy hu
        exact hc.2 (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)))
    intro p hp q hq hne hpq
    rw [Finset.coe_union, Set.mem_union] at hp hq
    rcases hp with hpD | hpX
    · rcases hq with hqD | hqX
      · exact hEff.1 (Finset.mem_sdiff.mp hpD).1 (Finset.mem_sdiff.mp hqD).1 hne hpq
      · exact hno_DX p hpD q hqX hpq
    · rcases hq with hqD | hqX
      · exact hno_DX q hqD p hpX hpq.symm
      · exact hXind hpX hqX hne hpq
  have hSve : IsVeDominating G Skill := by
    rw [isVeDominating_iff_undom_indep]
    intro p hp q hq hne hpq
    rw [Finset.mem_coe, mem_undomSet] at hp hq
    have classify : ∀ y, y ∈ undomSet G Skill →
        y = e ∨ (G.Adj d y ∧ y ≠ a) ∨ ∃ (z : V) (hz : z ∈ Z), y = v_fn z hz := by
      intro y hy
      rw [mem_undomSet] at hy
      by_cases hyD : y ∈ D
      · by_cases hyU : y ∈ Uset
        · simp only [Uset, Finset.mem_insert] at hyU
          rcases hyU with rfl | rfl | hyH
          · exact absurd hda.symm (hy.2 a (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
          · exact Or.inl rfl
          · rcases Finset.mem_image.mp hyH with ⟨⟨z, hz⟩, _, rfl⟩
            have hu : G.Adj (h_fn z hz) (u_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
            exact absurd hu.symm (hy.2 (u_fn z hz) (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))))
        · exact absurd (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyD, hyU⟩)) hy.1
      · obtain ⟨c, hcD, hcy⟩ := eff_exists_center hEff hyD
        by_cases hcU : c ∈ Uset
        · simp only [Uset, Finset.mem_insert] at hcU
          rcases hcU with rfl | rfl | hcH
          · exact Or.inr (Or.inl ⟨hcy, fun h => hy.1 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))⟩)
          · by_cases hyx : y = x
            · subst hyx; exact absurd hax (hy.2 a (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
            · have hyZ : y ∈ Z := Finset.mem_erase.mpr ⟨hyx, (G.mem_neighborFinset _ _).mpr hcy⟩
              exact absurd (hzu y hyZ).symm (hy.2 (u_fn y hyZ) (Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hyZ⟩, Finset.mem_attach _ _, rfl⟩))))
          · rcases Finset.mem_image.mp hcH with ⟨⟨z, hz⟩, _, rfl⟩
            have hyNh : y ∈ G.neighborFinset (h_fn z hz) := (G.mem_neighborFinset _ _).mpr hcy
            rw [hNh z hz] at hyNh
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyNh
            rcases hyNh with rfl | rfl | rfl
            · exact absurd (hat z hz) (hy.2 a (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
            · exact absurd (Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))) hy.1
            · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
        · exact absurd hcy (hy.2 c (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hcD, hcU⟩)))
    have hv_no_e : ∀ z (hz : z ∈ Z), ¬ G.Adj e (v_fn z hz) := fun z hz hev => by
      have hv_adj : G.Adj (h_fn z hz) (v_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      exact hhe z hz (hEff.2.2 (v_fn z hz) (eff_block_not_mem hEff (hhD z hz) hv_adj)
        (h_fn z hz) (hhD z hz) e he hv_adj hev)
    have hv_no_cd : ∀ y, G.Adj d y → y ≠ a → ∀ z (hz : z ∈ Z), ¬ G.Adj y (v_fn z hz) := fun y hdy hya z hz hyv => by
      have ht : G.Adj (h_fn z hz) (t_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hv_adj : G.Adj (h_fn z hz) (v_fn z hz) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      exact hya (eff_block_unique_edge hg hEff hd (hhD z hz) (hhd z hz).symm hdy hda hv_adj ht hyv (hat z hz)).1
    have hv_no_hv : ∀ z₁ (hz₁ : z₁ ∈ Z) z₂ (hz₂ : z₂ ∈ Z), v_fn z₁ hz₁ ≠ v_fn z₂ hz₂ →
        ¬ G.Adj (v_fn z₁ hz₁) (v_fn z₂ hz₂) := fun z₁ hz₁ z₂ hz₂ hne' hadj => by
      by_cases hw_eq : w_fn z₁ hz₁ = w_fn z₂ hz₂
      · exact no_cycle_3 hg (hwv z₁ hz₁) hadj (hw_eq ▸ (hwv z₂ hz₂).symm)
      · have hv₁ : G.Adj (h_fn z₁ hz₁) (v_fn z₁ hz₁) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
        have hv₂ : G.Adj (h_fn z₂ hz₂) (v_fn z₂ hz₂) := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
        have hblk : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
          fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne'' h1 h2 heq =>
            hne'' (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq ▸ h2))
        have hnd : [w_fn z₁ hz₁, v_fn z₁ hz₁, v_fn z₂ hz₂, w_fn z₂ hz₂, f].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨hblk f (h_fn z₁ hz₁) _ _ hf (hhD z₁ hz₁) (hhf z₁ hz₁).symm (hfw z₁ hz₁) hv₁,
              hblk f (h_fn z₂ hz₂) _ _ hf (hhD z₂ hz₂) (hhf z₂ hz₂).symm (hfw z₁ hz₁) hv₂,
              hw_eq, fun h => eff_block_not_mem hEff hf (hfw z₁ hz₁) (h ▸ hf)⟩,
            ⟨hne', (hblk f (h_fn z₁ hz₁) _ _ hf (hhD z₁ hz₁) (hhf z₁ hz₁).symm (hfw z₂ hz₂) hv₁).symm,
              fun h => eff_block_not_mem hEff (hhD z₁ hz₁) hv₁ (h ▸ hf)⟩,
            ⟨(hblk f (h_fn z₂ hz₂) _ _ hf (hhD z₂ hz₂) (hhf z₂ hz₂).symm (hfw z₂ hz₂) hv₂).symm,
              fun h => eff_block_not_mem hEff (hhD z₂ hz₂) hv₂ (h ▸ hf)⟩,
            fun h => eff_block_not_mem hEff hf (hfw z₂ hz₂) (h ▸ hf)⟩
        exact no_cycle_5 hg hnd (hfw z₁ hz₁) (hwv z₁ hz₁) hadj (hwv z₂ hz₂).symm (hfw z₂ hz₂).symm
    rcases classify p (mem_undomSet.mpr hp) with rfl | ⟨hdp, hpa⟩ | ⟨z₁, hz₁, rfl⟩
    · rcases classify q (mem_undomSet.mpr hq) with rfl | ⟨hdq, _⟩ | ⟨z₂, hz₂, rfl⟩
      · exact hne rfl
      · exact hde (hEff.2.2 q (eff_block_not_mem hEff hd hdq) d hd p he hdq hpq)
      · exact hv_no_e z₂ hz₂ hpq
    · rcases classify q (mem_undomSet.mpr hq) with rfl | ⟨hdq, _⟩ | ⟨z₂, hz₂, rfl⟩
      · exact hde (hEff.2.2 p (eff_block_not_mem hEff hd hdp) d hd q he hdp hpq.symm)
      · exact eff_block_indep hg hdp hdq hpq
      · exact hv_no_cd p hdp hpa z₂ hz₂ hpq
    · rcases classify q (mem_undomSet.mpr hq) with rfl | ⟨hdq, hqa⟩ | ⟨z₂, hz₂, rfl⟩
      · exact hv_no_e z₁ hz₁ hpq.symm
      · exact hv_no_cd q hdq hqa z₁ hz₁ hpq.symm
      · exact hv_no_hv z₁ hz₁ z₂ hz₂ hne hpq
  have hle := card_le_of_indep_veDom hwvc (eff_isMinIndepVeDom hdeg hEff) hSind hSve
  omega

/-- Lemma 4.4 (No-Gap Lemma): For distinct d,e,f in D with a~x (a in C_d, x in C_e) and
    b~y (b in C_d \ {a}, y in C_f), there is an edge between C_e and C_f. -/
lemma no_gap_lemma (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d e f a b x y : V} (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hab : a ≠ b)
    (hex : G.Adj e x) (hax : G.Adj a x) (hfy : G.Adj f y) (hby : G.Adj b y) :
    ∃ u v, G.Adj e u ∧ G.Adj f v ∧ G.Adj u v := by
  by_contra hno
  push Not at hno
  -- Every (z, w) in (C_e \ {x}) x (C_f \ {y}) is valid!
  by_cases hred : ∀ z ∈ (G.neighborFinset e).erase x, ∃ w ∈ (G.neighborFinset f).erase y,
      ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 3 ∧
        ∃ t u v, G.neighborFinset h = {t, u, v} ∧ t ≠ u ∧ t ≠ v ∧ u ≠ v ∧
          G.Adj a t ∧ G.Adj z u ∧ G.Adj w v
  · apply kill_set_lemma hg hdeg hwvc hEff hd he hf hde hdf hef hda hex hax
    intro z hz
    obtain ⟨w, hw, h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, hNh, htu, htv, huv, hat, hzu, hwv⟩ := hred z hz
    exact ⟨h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, w, hNh, htu, htv, huv, hat, hzu,
      (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw).2, hwv⟩
  · push Not at hred
    obtain ⟨z₀, hz₀, hblue⟩ := hred
    have hz₀e : G.Adj e z₀ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₀).2
    have hz₀x : z₀ ≠ x := (Finset.mem_erase.mp hz₀).1
    apply kill_set_lemma hg hdeg hwvc hEff hd hf he hdf hde hef.symm hdb hfy hby
    intro w hw
    have hwf : G.Adj f w := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw).2
    have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
    obtain ⟨h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, hNh, htu, htv, huv, hab_t, hzu, hwv⟩ :=
      three_center_exchange hg hdeg hwvc hEff hd he hf hde hdf hef hda hdb hab hex hax hfy hby
        hz₀e hz₀x hwf hwy (hno z₀ w hz₀e hwf) (hno x w hex hwf) (fun h => hno z₀ y hz₀e hfy h.symm)
        (fun u' v' hu' hv' huv' => absurd huv' (hno u' v' hu' hv'))
    have hbt : G.Adj b t := by
      rcases hab_t with hat | hbt
      · exact False.elim (hblue w hw h hhD hhd hhe hhf hdeg3 t u v hNh htu htv huv hat hzu hwv)
      · exact hbt
    have hNh' : G.neighborFinset h = {t, v, u} := by rw [hNh]; ext p; simp; tauto
    exact ⟨h, hhD, hhd, hhf, hhe, hdeg3, t, v, u, z₀, hNh', htv, htu, huv.symm, hbt, hwv, hz₀e, hzu⟩

/-- Lemma 4.5 (Master Density Lemma). -/
lemma master_density_lemma (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d e a x : V} (hd : d ∈ D) (he : e ∈ D) (hde : d ≠ e)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x) :
    ∃ h ∈ hitBlocks3 G D d a, h ≠ e ∧ ∃ z ∈ (G.neighborFinset e).erase x, ∃ u ∈ G.neighborFinset h, G.Adj z u := by
  by_contra hno
  push Not at hno
  have hdd : 2 ≤ (G.neighborFinset d).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := le_trans hdeg (G.minDegree_le_degree d); omega
  obtain ⟨b, hb, hba⟩ := exists_ne_in_card_ge_2 hdd a
  rw [SimpleGraph.mem_neighborFinset] at hb
  have hno_a : ∀ h ∈ D, h ≠ d → h ≠ e → G.degree h = 3 → ∀ t, G.Adj h t → G.Adj a t →
      ∀ z ∈ (G.neighborFinset e).erase x, ∀ u, G.Adj h u → ¬ G.Adj z u := by
    intro h hhD hhd hhe hdeg3 t hht hat z hz u hhu hzu
    have hh_hit : h ∈ hitBlocks3 G D d a :=
      mem_hitBlocks3.mpr ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hat⟩, hdeg3⟩
    exact hno h hh_hit hhe z hz u ((G.mem_neighborFinset _ _).mpr hhu) hzu
  -- Claim: for every f in hitBlocks G D d b, the unique C_e - C_f edge has e-endpoint = x!
  have hclaim : ∀ f ∈ hitBlocks G D d b, ∃ w₀, G.Adj f w₀ ∧ G.Adj x w₀ := by
    intro f hf
    have hef : e ≠ f := fun heq =>
      Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hb hba.symm)
        (mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩) (heq ▸ hf)
    rw [mem_hitBlocks] at hf
    obtain ⟨hfd, hfD, y, hfy, hby⟩ := hf
    obtain ⟨u₀, v₀, heu₀, hfv₀, hu₀v₀⟩ :=
      no_gap_lemma hg hdeg hwvc hEff hd he hfD hde hfd.symm hef hda hb hba.symm hex hax hfy hby
    by_cases hux : u₀ = x
    · subst hux; exact ⟨v₀, hfv₀, hu₀v₀⟩
    · exfalso
      have hde_c : 3 ≤ (G.neighborFinset e).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree e)
      obtain ⟨z₁, hz₁, hz₁x, hz₁u₀⟩ := exists_ne_two_in_card_ge_3 hde_c x u₀
      rw [SimpleGraph.mem_neighborFinset] at hz₁
      have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = u₀ ∧ v = v₀ :=
        fun u v hu hv huv => eff_block_unique_edge hg hEff he hfD hef hu heu₀ hv hfv₀ huv hu₀v₀
      apply kill_set_lemma hg hdeg hwvc hEff hd hfD he hfd.symm hde hef.symm hb hfy hby
      intro w hw
      have hwf : G.Adj f w := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw).2
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      -- Pick z_w in {z₁, u₀} making (z_w, w) valid
      have hex_valid : ∃ zw, G.Adj e zw ∧ zw ≠ x ∧ ¬ G.Adj zw w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y zw ∧
          ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = zw ∨ v = y ∨ v = w := by
        by_cases hwv : w = v₀
        · subst hwv
          exact ⟨z₁, hz₁, hz₁x, fun h => hz₁u₀ (huniq z₁ w hz₁ hwf h).1,
            fun h => hux (huniq x w hex hwf h).1.symm, fun h => hz₁u₀ (huniq z₁ y hz₁ hfy h.symm).1,
            fun u v hu hv huv => Or.inr (Or.inr (Or.inr (huniq u v hu hv huv).2))⟩
        · by_cases hvy : v₀ = y
          · subst hvy
            exact ⟨z₁, hz₁, hz₁x, fun h => hz₁u₀ (huniq z₁ w hz₁ hwf h).1,
              fun h => hux (huniq x w hex hwf h).1.symm, fun h => hz₁u₀ (huniq z₁ v₀ hz₁ hfy h.symm).1,
              fun u v hu hv huv => Or.inr (Or.inr (Or.inl (huniq u v hu hv huv).2))⟩
          · exact ⟨u₀, heu₀, hux, fun h => hwv (huniq u₀ w heu₀ hwf h).2,
              fun h => hux (huniq x w hex hwf h).1.symm, fun h => hvy (huniq u₀ y heu₀ hfy h.symm).2.symm,
              fun u v hu hv huv => Or.inr (Or.inl (huniq u v hu hv huv).1)⟩
      obtain ⟨zw, hezw, hzwx, hnzww, hnxw, hnyzw, hcov⟩ := hex_valid
      obtain ⟨h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, hNh, htu, htv, huv, hab_t, hzwu, hwv⟩ :=
        three_center_exchange hg hdeg hwvc hEff hd he hfD hde hfd.symm hef hda hb hba.symm hex hax hfy hby
          hezw hzwx hwf hwy hnzww hnxw hnyzw hcov
      have hht : G.Adj h t := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hhu : G.Adj h u := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hbt : G.Adj b t := by
        rcases hab_t with hat | hbt
        · exact absurd hzwu (hno_a h hhD hhd hhe hdeg3 t hht hat zw
            (Finset.mem_erase.mpr ⟨hzwx, (G.mem_neighborFinset _ _).mpr hezw⟩) u hhu)
        · exact hbt
      have hNh' : G.neighborFinset h = {t, v, u} := by rw [hNh]; ext p; simp; tauto
      exact ⟨h, hhD, hhd, hhf, hhe, hdeg3, t, v, u, zw, hNh', htv, htu, huv.symm, hbt, hwv, hezw, hzwu⟩
  -- Pick one f in hitBlocks G D d b and get contradiction!
  have hEb : 2 ≤ (hitBlocks G D d b).card := by
    rw [card_hitBlocks hg hEff hd hb]; have := le_trans hdeg (G.minDegree_le_degree b); omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D d b).card)
  obtain ⟨w₀, hfw₀, hxw₀⟩ := hclaim f hf
  have hef : e ≠ f := fun heq =>
    Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hb hba.symm)
      (mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩) (heq ▸ hf)
  rw [mem_hitBlocks] at hf
  obtain ⟨hfd, hfD, y, hfy, hby⟩ := hf
  have hde_c : 3 ≤ (G.neighborFinset e).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree e)
  have hdf_c : 3 ≤ (G.neighborFinset f).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree f)
  obtain ⟨z, hz, hzx⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset e).card) x
  obtain ⟨w, hw, hwy, hww₀⟩ := exists_ne_two_in_card_ge_3 hdf_c y w₀
  rw [SimpleGraph.mem_neighborFinset] at hz hw
  have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∧ v = w₀ :=
    fun u v hu hv huv => eff_block_unique_edge hg hEff he hfD hef hu hex hv hfw₀ huv hxw₀
  obtain ⟨h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, hNh, htu, htv, huv, hab_t, hzu, hwv⟩ :=
    three_center_exchange hg hdeg hwvc hEff hd he hfD hde hfd.symm hef hda hb hba.symm hex hax hfy hby
      hz hzx hw hwy (fun h' => hzx (huniq z w hz hw h').1) (fun h' => hww₀ (huniq x w hex hw h').2)
      (fun h' => hzx (huniq z y hz hfy h'.symm).1)
      (fun u' v' hu' hv' huv' => Or.inl (huniq u' v' hu' hv' huv').1)
  have hht : G.Adj h t := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
  have hhu : G.Adj h u := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
  have hbt : G.Adj b t := by
    rcases hab_t with hat | hbt
    · exact absurd hzu (hno_a h hhD hhd hhe hdeg3 t hht hat z
        (Finset.mem_erase.mpr ⟨hzx, (G.mem_neighborFinset _ _).mpr hz⟩) u hhu)
    · exact hbt
  have hh_hitb : h ∈ hitBlocks G D d b := mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hbt⟩
  obtain ⟨w'₀, hhw'₀, hxw'₀⟩ := hclaim h hh_hitb
  exact hzx (eff_block_unique_edge hg hEff he hhD hhe.symm hz hex hhu hhw'₀ hzu hxw'₀).1

/-- Proposition 4.6(i): Every block vertex a in C_d hits at least 2 degree-3 blocks. -/
lemma deg3_density (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d a : V} (hd : d ∈ D) (hda : G.Adj d a) :
    2 ≤ (hitBlocks3 G D d a).card := by
  have hEa : 2 ≤ (hitBlocks G D d a).card := by
    rw [card_hitBlocks hg hEff hd hda]; have := le_trans hdeg (G.minDegree_le_degree a); omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D d a).card)
  rw [mem_hitBlocks] at he
  obtain ⟨hed, heD, x, hex, hax⟩ := he
  obtain ⟨h₁, hh₁, _, _⟩ := master_density_lemma hg hdeg hwvc hEff hd heD hed.symm hda hex hax
  have hh₁m := mem_hitBlocks.mp (mem_hitBlocks3.mp hh₁).1
  obtain ⟨h₁d, hh₁D, t₁, hh₁t₁, hat₁⟩ := hh₁m
  obtain ⟨h₂, hh₂, hh₂ne, _⟩ := master_density_lemma hg hdeg hwvc hEff hd hh₁D h₁d.symm hda hh₁t₁ hat₁
  exact Finset.one_lt_card.mpr ⟨h₁, hh₁, h₂, hh₂, hh₂ne.symm⟩

/-- Proposition 4.6(ii): If G is connected, between every two distinct blocks C_d, C_q there is an edge. -/
lemma quotient_complete (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d q : V} (hd : d ∈ D) (hq : q ∈ D) (hdq : d ≠ q) :
    ∃ u v, G.Adj d u ∧ G.Adj q v ∧ G.Adj u v := by
  -- Define quotient adjacency on D
  let QAdj : V → V → Prop := fun c₁ c₂ => c₁ ∈ D ∧ c₂ ∈ D ∧ c₁ ≠ c₂ ∧ ∃ u v, G.Adj c₁ u ∧ G.Adj c₂ v ∧ G.Adj u v
  -- First show QAdj is transitive (no induced P_3 in G/D)
  have htrans : ∀ d e q, QAdj d e → QAdj e q → d ≠ q → QAdj d q := by
    intro d e q ⟨hd, he, hde, a, x, hda, hex, hax⟩ ⟨_, hq, heq, we, uq, hewe, hquq, hweuq⟩ hdq
    by_contra hnot
    have hwe_eq_x : we = x := by
      by_contra hne
      obtain ⟨u, v, hdu, hqv, huv⟩ :=
        no_gap_lemma hg hdeg hwvc hEff he hd hq hde.symm heq hdq hex hewe (Ne.symm hne) hda hax.symm hquq hweuq
      exact hnot ⟨hd, hq, hdq, u, v, hdu, hqv, huv⟩
    subst hwe_eq_x
    obtain ⟨p, hp, hpe, z, hz, s, hs, hzs⟩ := master_density_lemma hg hdeg hwvc hEff hd he hde hda hex hax
    have hp_hit := mem_hitBlocks.mp (mem_hitBlocks3.mp hp).1
    obtain ⟨hpd, hpD, t, hpt, hat⟩ := hp_hit
    have hze : G.Adj e z := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz).2
    have hzx : z ≠ we := (Finset.mem_erase.mp hz).1
    have hps : G.Adj p s := (G.mem_neighborFinset _ _).mp hs
    have hpq : p ≠ q := fun heq' => hnot ⟨hd, hq, hdq, a, t, hda, heq' ▸ hpt, hat⟩
    obtain ⟨vq, vp, hqvq, hpvp, hvqvp⟩ :=
      no_gap_lemma hg hdeg hwvc hEff he hq hpD heq hpe.symm hpq.symm hex hze hzx.symm hquq hweuq hps hzs
    have hvp_eq_t : vp = t := by
      by_contra hne
      obtain ⟨u, v, hdu, hqv, huv⟩ :=
        no_gap_lemma hg hdeg hwvc hEff hpD hd hq hpd hpq hdq hpt hpvp (Ne.symm hne) hda hat.symm hqvq hvqvp.symm
      exact hnot ⟨hd, hq, hdq, u, v, hdu, hqv, huv⟩
    subst hvp_eq_t
    by_cases huvq : uq = vq
    · subst huvq
      have haD := eff_block_not_mem hEff hd hda
      have hweD := eff_block_not_mem hEff he hex
      have huqD := eff_block_not_mem hEff hq hquq
      have hvpD := eff_block_not_mem hEff hpD hpt
      have hblk : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
        fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne h1 h2 heq' =>
          hne (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq' ▸ h2))
      exact no_cycle_4 hg (hblk d q a uq hd hq hdq hda hquq)
        (hblk e p we vp he hpD hpe.symm hex hpt) hax hweuq hvqvp hat.symm
    · have haD := eff_block_not_mem hEff hd hda
      have hweD := eff_block_not_mem hEff he hex
      have huqD := eff_block_not_mem hEff hq hquq
      have hvqD := eff_block_not_mem hEff hq hqvq
      have hvpD := eff_block_not_mem hEff hpD hpt
      have hblk : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
        fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne h1 h2 heq' =>
          hne (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq' ▸ h2))
      have hnd : [we, uq, q, vq, vp, a].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨hblk e q we uq he hq heq hex hquq, fun h => hweD (h ▸ hq),
            hblk e q we vq he hq heq hex hqvq, hblk e p we vp he hpD hpe.symm hex hpt,
            (hblk d e a we hd he hde hda hex).symm⟩,
          ⟨fun h => huqD (h ▸ hq), huvq, hblk q p uq vp hq hpD hpq.symm hquq hpt,
            (hblk d q a uq hd hq hdq hda hquq).symm⟩,
          ⟨fun h => hvqD (h ▸ hq), fun h => hvpD (h ▸ hq), fun h => haD (h ▸ hq)⟩,
          ⟨hblk q p vq vp hq hpD hpq.symm hqvq hpt, (hblk d q a vq hd hq hdq hda hqvq).symm⟩,
          (hblk d p a vp hd hpD hpd.symm hda hpt).symm⟩
      exact no_cycle_6 hg hnd hax hweuq hquq.symm hqvq hvqvp hat.symm
  -- Use connectivity of G: map a walk from d to q to centers in D!
  have hwalk := hconn d q
  obtain ⟨p⟩ := hwalk
  -- Prove by induction on walk p from u to v that center(u) = center(v) or QAdj center(u) center(v)
  have center_of : ∀ v : V, ∃ c ∈ D, v = c ∨ G.Adj c v := fun v => by
    by_cases hv : v ∈ D
    · exact ⟨v, hv, Or.inl rfl⟩
    · obtain ⟨c, hc, hcv⟩ := eff_exists_center hEff hv
      exact ⟨c, hc, Or.inr hcv⟩
  have hstep : ∀ {u v c₁ c₂}, c₁ ∈ D → (u = c₁ ∨ G.Adj c₁ u) → c₂ ∈ D → (v = c₂ ∨ G.Adj c₂ v) →
      G.Adj u v → c₁ = c₂ ∨ QAdj c₁ c₂ := by
    intro u v c₁ c₂ hc₁ hu hc₂ hv huv
    by_cases h12 : c₁ = c₂
    · exact Or.inl h12
    · right
      rcases hu with rfl | hcu
      · rcases hv with rfl | hcv
        · exact absurd huv (hEff.1 hc₁ hc₂ h12)
        · exact absurd (hEff.2.2 v (eff_block_not_mem hEff hc₂ hcv) _ hc₁ _ hc₂ huv hcv) h12
      · rcases hv with rfl | hcv
        · exact absurd (hEff.2.2 u (eff_block_not_mem hEff hc₁ hcu) _ hc₁ _ hc₂ hcu huv.symm) h12
        · exact ⟨hc₁, hc₂, h12, u, v, hcu, hcv, huv⟩
  have hwalk_rel : ∀ {u v : V} (w : G.Walk u v) {c₁ c₂},
      c₁ ∈ D → (u = c₁ ∨ G.Adj c₁ u) → c₂ ∈ D → (v = c₂ ∨ G.Adj c₂ v) →
      c₁ = c₂ ∨ QAdj c₁ c₂ := by
    intro u v w
    induction w with
    | nil =>
      intro c₁ c₂ hc₁ h1 hc₂ h2
      left
      rcases h1 with rfl | hcu
      · rcases h2 with rfl | hcv
        · rfl
        · exact absurd hcv (hEff.1 hc₂ hc₁ (G.ne_of_adj hcv))
      · rcases h2 with rfl | hcv
        · exact absurd hcu (hEff.1 hc₁ hc₂ (G.ne_of_adj hcu))
        · exact hEff.2.2 _ (eff_block_not_mem hEff hc₁ hcu) c₁ hc₁ c₂ hc₂ hcu hcv
    | @cons u v w hadj rest ih =>
      intro c₁ c₂ hc₁ h1 hc₂ h2
      obtain ⟨cm, hcm, hm⟩ := center_of v
      have hs1 := hstep hc₁ h1 hcm hm hadj
      have hs2 := ih hcm hm hc₂ h2
      rcases hs1 with rfl | hq1
      · exact hs2
      · rcases hs2 with rfl | hq2
        · exact Or.inr hq1
        · by_cases h12 : c₁ = c₂
          · exact Or.inl h12
          · exact Or.inr (htrans c₁ cm c₂ hq1 hq2 h12)
  rcases hwalk_rel p hd (Or.inl rfl) hq (Or.inl rfl) with heq | ⟨_, _, _, u, v, hdu, hqv, huv⟩
  · exact absurd heq hdq
  · exact ⟨u, v, hdu, hqv, huv⟩

/-- Proposition 4.6(ii) consequences: block sums and k >= 7, 2 deg(d) <= k. -/
lemma quotient_block_sums (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d : V} (hd : d ∈ D) :
    (∑ u ∈ G.neighborFinset d, (G.degree u - 1) = D.card - 1) ∧
    (∑ u ∈ G.neighborFinset d, (hitBlocks3 G D d u).card = ((D.filter (fun c => G.degree c = 3)).erase d).card) := by
  have hdisj : Set.PairwiseDisjoint (G.neighborFinset d : Set V) (fun u => hitBlocks G D d u) := by
    intro u₁ hu₁ u₂ hu₂ hne
    exact hitBlocks_disjoint hg hEff hd ((G.mem_neighborFinset _ _).mp hu₁)
      ((G.mem_neighborFinset _ _).mp hu₂) hne
  have hbiU : (G.neighborFinset d).biUnion (fun u => hitBlocks G D d u) = D.erase d := by
    ext q
    rw [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨u, _, hq⟩; exact ⟨(mem_hitBlocks.mp hq).1, (mem_hitBlocks.mp hq).2.1⟩
    · rintro ⟨hqd, hqD⟩
      obtain ⟨u, v, hdu, hqv, huv⟩ := quotient_complete hg hdeg hconn hwvc hEff hd hqD hqd.symm
      exact ⟨u, (G.mem_neighborFinset _ _).mpr hdu, mem_hitBlocks.mpr ⟨hqd, hqD, v, hqv, huv⟩⟩
  have hsum1 : ∑ u ∈ G.neighborFinset d, (G.degree u - 1) = D.card - 1 := by
    calc ∑ u ∈ G.neighborFinset d, (G.degree u - 1)
        = ∑ u ∈ G.neighborFinset d, (hitBlocks G D d u).card :=
          Finset.sum_congr rfl fun u hu => (card_hitBlocks hg hEff hd ((G.mem_neighborFinset _ _).mp hu)).symm
      _ = ((G.neighborFinset d).biUnion (fun u => hitBlocks G D d u)).card :=
          (Finset.card_biUnion hdisj).symm
      _ = (D.erase d).card := by rw [hbiU]
      _ = D.card - 1 := Finset.card_erase_of_mem hd
  have hdisj3 : Set.PairwiseDisjoint (G.neighborFinset d : Set V) (fun u => hitBlocks3 G D d u) :=
    fun u₁ hu₁ u₂ hu₂ hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hu₁ hu₂ hne)
  have hbiU3 : (G.neighborFinset d).biUnion (fun u => hitBlocks3 G D d u) =
      (D.filter (fun c => G.degree c = 3)).erase d := by
    ext q
    rw [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨u, _, hq⟩
      rw [mem_hitBlocks3, mem_hitBlocks] at hq
      exact ⟨hq.1.1, hq.1.2.1, hq.2⟩
    · rintro ⟨hqd, hqD, hdeg3⟩
      obtain ⟨u, v, hdu, hqv, huv⟩ := quotient_complete hg hdeg hconn hwvc hEff hd hqD hqd.symm
      exact ⟨u, (G.mem_neighborFinset _ _).mpr hdu,
        mem_hitBlocks3.mpr ⟨mem_hitBlocks.mpr ⟨hqd, hqD, v, hqv, huv⟩, hdeg3⟩⟩
  have hsum2 : ∑ u ∈ G.neighborFinset d, (hitBlocks3 G D d u).card =
      ((D.filter (fun c => G.degree c = 3)).erase d).card := by
    rw [← Finset.card_biUnion hdisj3, hbiU3]
  exact ⟨hsum1, hsum2⟩

/-- Proposition 4.6(iii): Exact Moore radius-2 sum bound and block Cauchy-Schwarz. -/
lemma moore_identities (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D) :
    let W := Finset.univ \ D
    let Q := fun d => ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2
    W.card = ∑ d ∈ D, G.degree d ∧
    (∑ d ∈ D, Q d = ∑ x ∈ W, (G.degree x - 1) ^ 2) ∧
    (∑ x ∈ W, (G.degree x - 1) ^ 2 ≤ (D.card - 1) * W.card) ∧
    (∀ d ∈ D, (D.card - 1) ^ 2 ≤ G.degree d * Q d) ∧
    (D.card ^ 2 * (D.card - 1) ≤ W.card ^ 2) := by
  intro W Q
  have hW_biU : W = D.biUnion (fun d => G.neighborFinset d) := by
    ext x
    simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    constructor
    · exact eff_exists_center hEff
    · rintro ⟨d, hd, hdx⟩; exact eff_block_not_mem hEff hd hdx
  have hC_disj : Set.PairwiseDisjoint (D : Set V) (fun d => G.neighborFinset d) := by
    intro d₁ hd₁ d₂ hd₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [SimpleGraph.mem_neighborFinset] at h1 h2
    exact hne (hEff.2.2 x (eff_block_not_mem hEff hd₁ h1) d₁ hd₁ d₂ hd₂ h1 h2)
  have hWcard : W.card = ∑ d ∈ D, G.degree d := by
    rw [hW_biU, Finset.card_biUnion hC_disj]
    exact Finset.sum_congr rfl fun d _ => G.card_neighborFinset_eq_degree d
  have hQ_sum : ∑ d ∈ D, Q d = ∑ x ∈ W, (G.degree x - 1) ^ 2 := by
    rw [hW_biU, Finset.sum_biUnion hC_disj]
  -- Radius-2 ball bound for each d in D
  let N1 : V → Finset V := fun u => (G.neighborFinset u).filter (fun x => x ∈ W)
  have hN1_card : ∀ u ∈ W, (N1 u).card = G.degree u - 1 := by
    intro u hu
    have hu_notD : u ∉ D := (Finset.mem_sdiff.mp hu).2
    obtain ⟨c, hcD, hcu⟩ := eff_exists_center hEff hu_notD
    have hN1_eq : N1 u = (G.neighborFinset u).erase c := by
      ext x
      simp only [N1, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, W,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hux, hx_notD⟩; exact ⟨fun h => hx_notD (h ▸ hcD), hux⟩
      · rintro ⟨hxc, hux⟩
        refine ⟨hux, fun hxD => hxc (hEff.2.2 u hu_notD x hxD c hcD hux.symm hcu)⟩
    rw [hN1_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hcu.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hball_d : ∀ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card) ≤ W.card := by
    intro d hd
    let B2 : V → Finset V := fun u => insert u ((N1 u).biUnion (fun x => insert x ((N1 x).erase u)))
    have hB2_sub : ∀ u ∈ G.neighborFinset d, B2 u ⊆ W := by
      intro u hu w hw
      have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, eff_block_not_mem hEff hd ((G.mem_neighborFinset _ _).mp hu)⟩
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact huW
      · rcases Finset.mem_biUnion.mp hw' with ⟨x, hx, hwx⟩
        rcases Finset.mem_insert.mp hwx with rfl | hwy
        · exact (Finset.mem_filter.mp hx).2
        · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hwy).2).2
    have hB2_disj : Set.PairwiseDisjoint (G.neighborFinset d : Set V) B2 := by
      intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hdu₁ : G.Adj d u₁ := (G.mem_neighborFinset _ _).mp hu₁
      have hdu₂ : G.Adj d u₂ := (G.mem_neighborFinset _ _).mp hu₂
      have hdist2 : ∀ u, G.Adj d u → ∀ y ∈ B2 u,
          y = u ∨ G.Adj u y ∨ ∃ x, G.Adj u x ∧ G.Adj x y ∧ y ≠ u ∧ x ∉ D := by
        intro u _ y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inl rfl
        · rcases Finset.mem_biUnion.mp hy' with ⟨x, hx, hyx⟩
          have hux : G.Adj u x := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hx).1
          have hx_notD : x ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).2
          rcases Finset.mem_insert.mp hyx with rfl | hy2
          · exact Or.inr (Or.inl hux)
          · exact Or.inr (Or.inr ⟨x, hux, (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hy2).2).1,
              (Finset.mem_erase.mp hy2).1, hx_notD⟩)
      have hw_notD : w ∉ D := (Finset.mem_sdiff.mp (hB2_sub u₁ hu₁ hw₁)).2
      rcases hdist2 u₁ hdu₁ w hw₁ with rfl | hu₁w | ⟨x₁, hu₁x₁, hx₁w, hwu₁, hx₁_notD⟩
      · rcases hdist2 u₂ hdu₂ w hw₂ with h | hu₂u₁ | ⟨x₂, hu₂x₂, hx₂u₁, _, hx₂_notD⟩
        · exact hne h
        · exact eff_block_indep hg hdu₁ hdu₂ hu₂u₁.symm
        · exact no_cycle_4 hg (by intro h; subst h; exact hx₂_notD hd)
            hne hdu₁ hx₂u₁.symm hu₂x₂.symm hdu₂.symm
      · rcases hdist2 u₂ hdu₂ w hw₂ with rfl | hu₂w | ⟨x₂, hu₂x₂, hx₂w, _, hx₂_notD⟩
        · exact eff_block_indep hg hdu₁ hdu₂ hu₁w
        · exact no_cycle_4 hg (by intro h; subst h; exact hw_notD hd) hne hdu₁ hu₁w hu₂w.symm hdu₂.symm
        · have hx₂_ned : x₂ ≠ d := fun h => hx₂_notD (h ▸ hd)
          have hnd : [u₁, w, x₂, u₂, d].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true]
            refine ⟨⟨G.ne_of_adj hu₁w, fun h => no_cycle_3 hg hdu₁ (h ▸ hu₂x₂.symm) hdu₂.symm, hne,
                fun h => eff_block_not_mem hEff hd hdu₁ (h ▸ hd)⟩,
              ⟨G.ne_of_adj hx₂w.symm, fun h => eff_block_indep hg hdu₁ hdu₂ (h ▸ hu₁w),
                fun h => hw_notD (h ▸ hd)⟩,
              ⟨G.ne_of_adj hu₂x₂.symm, hx₂_ned⟩,
              fun h => eff_block_not_mem hEff hd hdu₂ (h ▸ hd)⟩
          exact no_cycle_5 hg hnd hdu₁ hu₁w hx₂w.symm hu₂x₂.symm hdu₂.symm
      · rcases hdist2 u₂ hdu₂ w hw₂ with rfl | hu₂w | ⟨x₂, hu₂x₂, hx₂w, hwu₂, hx₂_notD⟩
        · exact no_cycle_4 hg (by intro h; subst h; exact hx₁_notD hd)
            hne hdu₁ hu₁x₁ hx₁w hdu₂.symm
        · have hx₁_ned : x₁ ≠ d := fun h => hx₁_notD (h ▸ hd)
          have hnd : [u₁, x₁, w, u₂, d].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true]
            refine ⟨⟨G.ne_of_adj hu₁x₁, hwu₁.symm, hne, fun h => eff_block_not_mem hEff hd hdu₁ (h ▸ hd)⟩,
              ⟨G.ne_of_adj hx₁w, fun h => eff_block_indep hg hdu₁ hdu₂ (h ▸ hu₁x₁), hx₁_ned⟩,
              ⟨G.ne_of_adj hu₂w.symm, fun h => hw_notD (h ▸ hd)⟩,
              fun h => eff_block_not_mem hEff hd hdu₂ (h ▸ hd)⟩
          exact no_cycle_5 hg hnd hdu₁ hu₁x₁ hx₁w hu₂w.symm hdu₂.symm
        · by_cases hx12 : x₁ = x₂
          · subst hx12
            exact no_cycle_4 hg (by intro h; subst h; exact hx₁_notD hd) hne hdu₁ hu₁x₁ hu₂x₂.symm hdu₂.symm
          · have hx₁_ned : x₁ ≠ d := fun h => hx₁_notD (h ▸ hd)
            have hx₂_ned : x₂ ≠ d := fun h => hx₂_notD (h ▸ hd)
            have hx₁u₂ : x₁ ≠ u₂ := fun h => eff_block_indep hg hdu₁ hdu₂ (h ▸ hu₁x₁)
            have hx₂u₁ : x₂ ≠ u₁ := fun h => eff_block_indep hg hdu₁ hdu₂ (h ▸ hu₂x₂.symm)
            have hnd : [u₁, x₁, w, x₂, u₂, d].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, not_false_eq_true]
              refine ⟨⟨G.ne_of_adj hu₁x₁, hwu₁.symm, hx₂u₁.symm, hne,
                  fun h => eff_block_not_mem hEff hd hdu₁ (h ▸ hd)⟩,
                ⟨G.ne_of_adj hx₁w, hx12, hx₁u₂, hx₁_ned⟩,
                ⟨G.ne_of_adj hx₂w.symm, hwu₂, fun h => hw_notD (h ▸ hd)⟩,
                ⟨G.ne_of_adj hu₂x₂.symm, hx₂_ned⟩,
                fun h => eff_block_not_mem hEff hd hdu₂ (h ▸ hd)⟩
            exact no_cycle_6 hg hnd hdu₁ hu₁x₁ hx₁w hx₂w.symm hu₂x₂.symm hdu₂.symm
    have hB2_card : ∀ u ∈ G.neighborFinset d, (B2 u).card = 1 + ∑ x ∈ N1 u, (N1 x).card := by
      intro u hu
      have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, eff_block_not_mem hEff hd ((G.mem_neighborFinset _ _).mp hu)⟩
      have hu_not_biU : u ∉ (N1 u).biUnion (fun x => insert x ((N1 x).erase u)) := by
        intro h
        rcases Finset.mem_biUnion.mp h with ⟨x, hx, hux⟩
        rcases Finset.mem_insert.mp hux with rfl | h2
        · exact G.loopless.irrefl u ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hx).1)
        · exact (Finset.mem_erase.mp h2).1 rfl
      have hsub_disj : Set.PairwiseDisjoint (N1 u : Set V) (fun x => insert x ((N1 x).erase u)) := by
        intro x₁ hx₁ x₂ hx₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hux₁ : G.Adj u x₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hx₁).1
        have hux₂ : G.Adj u x₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hx₂).1
        rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
        · rcases Finset.mem_insert.mp hw₂ with h | hw₂'
          · exact hne h
          · exact no_cycle_3 hg hux₁ ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂').2).1).symm hux₂.symm
        · rcases Finset.mem_insert.mp hw₂ with rfl | hw₂'
          · exact no_cycle_3 hg hux₁ ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁').2).1) hux₂.symm
          · exact no_cycle_4 hg (Finset.mem_erase.mp hw₁').1.symm hne hux₁
              ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁').2).1)
              ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂').2).1).symm hux₂.symm
      rw [Finset.card_insert_of_notMem hu_not_biU, Finset.card_biUnion hsub_disj, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hux : G.Adj u x := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hx).1
      have hx_not : x ∉ (N1 x).erase u := fun h => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1)
      have hu_in_N1x : u ∈ N1 x := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hux.symm, huW⟩
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hu_in_N1x]
      have hpos : 0 < (N1 x).card := Finset.card_pos.mpr ⟨u, hu_in_N1x⟩
      omega
    calc ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card)
        = ∑ u ∈ G.neighborFinset d, (B2 u).card := Finset.sum_congr rfl fun u hu => (hB2_card u hu).symm
      _ = ((G.neighborFinset d).biUnion B2).card := (Finset.card_biUnion hB2_disj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr hB2_sub)
  -- Sum hball_d over all d in D!
  have hdouble : ∑ u ∈ W, ∑ x ∈ N1 u, (N1 x).card = ∑ x ∈ W, (N1 x).card ^ 2 := by
    calc ∑ u ∈ W, ∑ x ∈ N1 u, (N1 x).card
        = ∑ u ∈ W, ∑ x ∈ W, if G.Adj u x then (N1 x).card else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext x; simp [N1, SimpleGraph.mem_neighborFinset, and_comm]
      _ = ∑ x ∈ W, ∑ u ∈ W, if G.Adj u x then (N1 x).card else 0 := Finset.sum_comm
      _ = ∑ x ∈ W, (N1 x).card * (N1 x).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 2
          ext u; simp [N1, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
      _ = ∑ x ∈ W, (N1 x).card ^ 2 := Finset.sum_congr rfl fun x _ => (sq _).symm
  have hmoore_sum : ∑ x ∈ W, (G.degree x - 1) ^ 2 ≤ (D.card - 1) * W.card := by
    have hsum_all : ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card) ≤ D.card * W.card := by
      calc ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (1 + ∑ x ∈ N1 u, (N1 x).card)
          ≤ ∑ _d ∈ D, W.card := Finset.sum_le_sum hball_d
        _ = D.card * W.card := by simp
    rw [← Finset.sum_biUnion hC_disj, ← hW_biU, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, hdouble] at hsum_all
    have hsq_eq : ∑ x ∈ W, (N1 x).card ^ 2 = ∑ x ∈ W, (G.degree x - 1) ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hN1_card x hx]
    rw [hsq_eq] at hsum_all
    by_cases hD0 : D.card = 0
    · have hDe : D = ∅ := Finset.card_eq_zero.mp hD0
      rw [hDe] at hWcard; simp at hWcard; simp [hWcard]
    · have : (D.card - 1) * W.card + W.card = D.card * W.card := by
        cases h : D.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul]
      omega
  -- Block Cauchy-Schwarz
  have hCS_nat : ∀ (S : Finset V) (f : V → ℕ), (∑ u ∈ S, f u) ^ 2 ≤ S.card * ∑ u ∈ S, (f u) ^ 2 := by
    intro S f
    have hnn : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, ((f u : ℤ) - (f v : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u ∈ S, ∑ v ∈ S, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
        2 * ((S.card : ℤ) * ∑ u ∈ S, (f u : ℤ) ^ 2 - (∑ u ∈ S, (f u : ℤ)) ^ 2) := by
      have h1 : ∀ u ∈ S, ∑ v ∈ S, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
          (S.card : ℤ) * (f u : ℤ) ^ 2 - 2 * (f u : ℤ) * ∑ v ∈ S, (f v : ℤ) + ∑ v ∈ S, (f v : ℤ) ^ 2 := by
        intro u _
        calc ∑ v ∈ S, ((f u : ℤ) - (f v : ℤ)) ^ 2
            = ∑ v ∈ S, ((f u : ℤ) ^ 2 - 2 * (f u : ℤ) * (f v : ℤ) + (f v : ℤ) ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ _v ∈ S, (f u : ℤ) ^ 2 - ∑ v ∈ S, 2 * (f u : ℤ) * (f v : ℤ) + ∑ v ∈ S, (f v : ℤ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (S.card : ℤ) * (f u : ℤ) ^ 2 - 2 * (f u : ℤ) * ∑ v ∈ S, (f v : ℤ) + ∑ v ∈ S, (f v : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hle_z : (∑ u ∈ S, (f u : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (f u : ℤ) ^ 2 := by linarith
    exact_mod_cast hle_z
  have hCS_block : ∀ d ∈ D, (D.card - 1) ^ 2 ≤ G.degree d * Q d := by
    intro d hd
    have h1 := (quotient_block_sums hg hdeg hconn hwvc hEff hd).1
    have h2 := hCS_nat (G.neighborFinset d) (fun u => G.degree u - 1)
    rw [h1, SimpleGraph.card_neighborFinset_eq_degree] at h2
    exact h2
  have hCS_global : D.card ^ 2 * (D.card - 1) ≤ W.card ^ 2 := by
    have hsum_deg : ∑ x ∈ W, (G.degree x - 1) = D.card * (D.card - 1) := by
      rw [hW_biU, Finset.sum_biUnion hC_disj]
      calc ∑ d ∈ D, ∑ u ∈ G.neighborFinset d, (G.degree u - 1)
          = ∑ _d ∈ D, (D.card - 1) := Finset.sum_congr rfl fun d hd => (quotient_block_sums hg hdeg hconn hwvc hEff hd).1
        _ = D.card * (D.card - 1) := by simp
    have h2 := hCS_nat W (fun x => G.degree x - 1)
    rw [hsum_deg] at h2
    have h3 : (D.card * (D.card - 1)) ^ 2 ≤ W.card * ((D.card - 1) * W.card) :=
      le_trans h2 (Nat.mul_le_mul_left W.card hmoore_sum)
    by_cases hD1 : D.card ≤ 1
    · have : D.card - 1 = 0 := by omega
      simp [this]
    · have hpos : 0 < D.card - 1 := by omega
      have h4 : (D.card ^ 2 * (D.card - 1)) * (D.card - 1) ≤ W.card ^ 2 * (D.card - 1) := by
        calc (D.card ^ 2 * (D.card - 1)) * (D.card - 1)
            = (D.card * (D.card - 1)) ^ 2 := by ring
          _ ≤ W.card * ((D.card - 1) * W.card) := h3
          _ = W.card ^ 2 * (D.card - 1) := by ring
      exact Nat.le_of_mul_le_mul_right h4 hpos
  exact ⟨hWcard, hQ_sum, hmoore_sum, hCS_block, hCS_global⟩

/-- Lemma 4.7: Strengthened Empty-A*_a(z) Forcing. -/
lemma empty_Aa_star_lower_bound (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d e a x z : V} (hd : d ∈ D) (he : e ∈ D) (hde : d ≠ e)
    (hda : G.Adj d a) (hex : G.Adj e x) (hax : G.Adj a x)
    (hez : G.Adj e z) (hzx : z ≠ x)
    (hAa_emp : ((commonBlocks3 G D d a z).erase e) = ∅) :
    (∀ b ∈ (G.neighborFinset d).erase a, 2 ≤ (commonBlocks3 G D d b z).card) ∧
    2 * (G.degree d - 1) ≤ (hitBlocks3 G D e z).card ∧
    2 * G.degree d - 1 ≤ G.degree z := by
  have hB_ge2 : ∀ b ∈ (G.neighborFinset d).erase a, 2 ≤ (commonBlocks3 G D d b z).card := by
    intro b hb
    have hdb : G.Adj d b := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb).2
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hstep : ∀ f ∈ hitBlocks3 G D d b \ commonBlocks3 G D d b z,
        ∃ f₀ ∈ commonBlocks3 G D d b z, ∃ t₀ u₀ v₀,
          G.neighborFinset f₀ = {t₀, u₀, v₀} ∧ t₀ ≠ u₀ ∧ t₀ ≠ v₀ ∧ u₀ ≠ v₀ ∧
          G.Adj b t₀ ∧ G.Adj z u₀ := by
      intro f hf
      rw [Finset.mem_sdiff] at hf
      have hf3 := mem_hitBlocks3.mp hf.1
      have hfm := mem_hitBlocks.mp hf3.1
      obtain ⟨hfd, hfD, y, hfy, hby⟩ := hfm
      have hef : e ≠ f := fun heq =>
        Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdb hba.symm)
          (mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩) (heq ▸ hf3.1)
      have hz_no_f : ∀ w, G.Adj f w → ¬ G.Adj z w := fun w hfw hzw =>
        hf.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf3.1, w, (G.mem_neighborFinset _ _).mpr hfw, hzw⟩, hf3.2⟩)
      obtain ⟨u₁, v₁, heu₁, hfv₁, hu₁v₁⟩ :=
        no_gap_lemma hg hdeg hwvc hEff hd he hfD hde hfd.symm hef hda hdb hba.symm hex hax hfy hby
      have hu₁z : u₁ ≠ z := fun heq => hz_no_f v₁ hfv₁ (heq ▸ hu₁v₁)
      have huniq : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = u₁ ∧ v = v₁ :=
        fun u v hu hv huv => eff_block_unique_edge hg hEff he hfD hef hu heu₁ hv hfv₁ huv hu₁v₁
      have hdf_c : 3 ≤ (G.neighborFinset f).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree f)
      have hex_w : ∃ w, G.Adj f w ∧ w ≠ y ∧ ¬ G.Adj x w ∧
          ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = x ∨ u = z ∨ v = y ∨ v = w := by
        by_cases hux : u₁ = x
        · subst hux
          obtain ⟨w, hw, hwy, hwv₁⟩ := exists_ne_two_in_card_ge_3 hdf_c y v₁
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w, hw, hwy, fun h => hwv₁ (huniq u₁ w hex hw h).2,
            fun u v hu hv huv => Or.inl (huniq u v hu hv huv).1⟩
        · by_cases hvy : v₁ = y
          · subst hvy
            obtain ⟨w, hw, hwy⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset f).card) v₁
            rw [SimpleGraph.mem_neighborFinset] at hw
            exact ⟨w, hw, hwy, fun h => hux (huniq x w hex hw h).1.symm,
              fun u v hu hv huv => Or.inr (Or.inr (Or.inl (huniq u v hu hv huv).2))⟩
          · exact ⟨v₁, hfv₁, hvy, fun h => hux (huniq x v₁ hex hfv₁ h).1.symm,
              fun u v hu hv huv => Or.inr (Or.inr (Or.inr (huniq u v hu hv huv).2))⟩
      obtain ⟨w, hfw, hwy, hnxw, hcov⟩ := hex_w
      obtain ⟨h, hhD, hhd, hhe, hhf, hdeg3, t, u, v, hNh, htu, htv, huv, hab_t, hzu, _⟩ :=
        three_center_exchange hg hdeg hwvc hEff hd he hfD hde hfd.symm hef hda hdb hba.symm hex hax hfy hby
          hez hzx hfw hwy (hz_no_f w hfw) hnxw (fun h => hz_no_f y hfy h.symm) hcov
      have hht : G.Adj h t := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hhu : G.Adj h u := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hbt : G.Adj b t := by
        rcases hab_t with hat | hbt
        · exfalso
          have hmem : h ∈ (commonBlocks3 G D d a z).erase e :=
            Finset.mem_erase.mpr ⟨hhe, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hat⟩, u, (G.mem_neighborFinset _ _).mpr hhu, hzu⟩, hdeg3⟩⟩
          rw [hAa_emp] at hmem; exact Finset.notMem_empty _ hmem
        · exact hbt
      have hh_mem : h ∈ commonBlocks3 G D d b z :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hbt⟩, u, (G.mem_neighborFinset _ _).mpr hhu, hzu⟩, hdeg3⟩
      exact ⟨h, hh_mem, t, u, v, hNh, htu, htv, huv, hbt, hzu⟩
    by_contra hlt
    push Not at hlt
    have hEb3 : 2 ≤ (hitBlocks3 G D d b).card := deg3_density hg hdeg hwvc hEff hd hdb
    have hsdiff_ne : (hitBlocks3 G D d b \ commonBlocks3 G D d b z).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : hitBlocks3 G D d b ⊆ commonBlocks3 G D d b z := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub; omega
    obtain ⟨f, hf⟩ := hsdiff_ne
    obtain ⟨f₀, hf₀, t₀, u₀, v₀, hNf₀, ht₀u₀, ht₀v₀, hu₀v₀, hbt₀, hzu₀⟩ := hstep f hf
    have hf₀_hit := mem_hitBlocks.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1
    have hf₀d : f₀ ≠ d := hf₀_hit.1
    have hf₀D : f₀ ∈ D := hf₀_hit.2.1
    have hef₀ : e ≠ f₀ := fun heq =>
      Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdb hba.symm)
        (mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩) (heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1)
    have hf₀t₀ : G.Adj f₀ t₀ := by rw [← SimpleGraph.mem_neighborFinset, hNf₀]; simp
    have hf₀u₀ : G.Adj f₀ u₀ := by rw [← SimpleGraph.mem_neighborFinset, hNf₀]; simp
    have hf₀v₀ : G.Adj f₀ v₀ := by rw [← SimpleGraph.mem_neighborFinset, hNf₀]; simp
    have huniq0 : ∀ u v, G.Adj e u → G.Adj f₀ v → G.Adj u v → u = z ∧ v = u₀ :=
      fun u v hu hv huv => eff_block_unique_edge hg hEff he hf₀D hef₀ hu hez hv hf₀u₀ huv hzu₀
    obtain ⟨h', hh'D, hh'd, hh'e, hh'f₀, hdeg3', t', u', v', hNh', _, _, _, hab_t', hzu', _⟩ :=
      three_center_exchange hg hdeg hwvc hEff hd he hf₀D hde hf₀d.symm hef₀ hda hdb hba.symm hex hax hf₀t₀ hbt₀
        hez hzx hf₀v₀ ht₀v₀.symm
        (fun h => hu₀v₀ (huniq0 z v₀ hez hf₀v₀ h).2.symm)
        (fun h => hzx (huniq0 x v₀ hex hf₀v₀ h).1.symm)
        (fun h => ht₀u₀ (huniq0 z t₀ hez hf₀t₀ h.symm).2)
        (fun u v hu hv huv => Or.inr (Or.inl (huniq0 u v hu hv huv).1))
    have hh't' : G.Adj h' t' := by rw [← SimpleGraph.mem_neighborFinset, hNh']; simp
    have hh'u' : G.Adj h' u' := by rw [← SimpleGraph.mem_neighborFinset, hNh']; simp
    have hbt' : G.Adj b t' := by
      rcases hab_t' with hat' | hbt'
      · exfalso
        have hmem : h' ∈ (commonBlocks3 G D d a z).erase e :=
          Finset.mem_erase.mpr ⟨hh'e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_hitBlocks.mpr ⟨hh'd, hh'D, t', hh't', hat'⟩, u', (G.mem_neighborFinset _ _).mpr hh'u', hzu'⟩, hdeg3'⟩⟩
        rw [hAa_emp] at hmem; exact Finset.notMem_empty _ hmem
      · exact hbt'
    have hh'_mem : h' ∈ commonBlocks3 G D d b z :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_hitBlocks.mpr ⟨hh'd, hh'D, t', hh't', hbt'⟩, u', (G.mem_neighborFinset _ _).mpr hh'u', hzu'⟩, hdeg3'⟩
    have h2 : 2 ≤ (commonBlocks3 G D d b z).card := Finset.one_lt_card.mpr ⟨f₀, hf₀, h', hh'_mem, hh'f₀.symm⟩
    omega
  -- Sum over b in C_d \ {a}
  have hdisj_b : Set.PairwiseDisjoint ((G.neighborFinset d).erase a : Set V) (fun b => commonBlocks3 G D d b z) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have h1 : G.Adj d b₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb₁).2
    have h2 : G.Adj d b₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb₂).2
    exact Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))
      (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))
      (hitBlocks_disjoint hg hEff hd h1 h2 hne)
  have hsub_Ez : ((G.neighborFinset d).erase a).biUnion (fun b => commonBlocks3 G D d b z) ⊆ hitBlocks3 G D e z := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨b, hb, hfb⟩
    have hfm := Finset.mem_filter.mp hfb
    have hfm2 := Finset.mem_filter.mp hfm.1
    have hfhit := mem_hitBlocks.mp hfm2.1
    have hfe : f ≠ e := fun heq =>
      Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb).2) (Finset.mem_erase.mp hb).1.symm)
        (mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩) (heq ▸ hfm2.1)
    obtain ⟨w, hw, hzw⟩ := hfm2.2
    exact mem_hitBlocks3.mpr ⟨mem_hitBlocks.mpr ⟨hfe, hfhit.2.1, w, (G.mem_neighborFinset _ _).mp hw, hzw⟩, hfm.2⟩
  have hEz3 : 2 * (G.degree d - 1) ≤ (hitBlocks3 G D e z).card := by
    calc 2 * (G.degree d - 1)
        = ((G.neighborFinset d).erase a).card * 2 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hda),
            SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
      _ = ∑ _b ∈ (G.neighborFinset d).erase a, 2 := by simp
      _ ≤ ∑ b ∈ (G.neighborFinset d).erase a, (commonBlocks3 G D d b z).card := Finset.sum_le_sum hB_ge2
      _ = (((G.neighborFinset d).erase a).biUnion (fun b => commonBlocks3 G D d b z)).card :=
          (Finset.card_biUnion hdisj_b).symm
      _ ≤ (hitBlocks3 G D e z).card := Finset.card_le_card hsub_Ez
  have hdeg_z : 2 * G.degree d - 1 ≤ G.degree z := by
    have hle1 : (hitBlocks3 G D e z).card ≤ (hitBlocks G D e z).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_hitBlocks hg hEff he hez] at hle1
    have hdd : 3 ≤ G.degree d := le_trans hdeg (G.minDegree_le_degree d)
    have hdz : 3 ≤ G.degree z := le_trans hdeg (G.minDegree_le_degree z)
    omega
  exact ⟨hB_ge2, hEz3, hdeg_z⟩

/-- Proposition 4.8: Impossibility of max degree <= 4. -/
lemma no_max_deg_le_4 (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D) (hDne : D.Nonempty)
    (hmax4 : ∀ v : V, G.degree v ≤ 4) : False := by
  -- First show every d in D has degree 3 and every a in C_d has degree 4
  have hAa_ne : ∀ d e a x z, d ∈ D → e ∈ D → d ≠ e → G.Adj d a → G.Adj e x → G.Adj a x →
      G.Adj e z → z ≠ x → ((commonBlocks3 G D d a z).erase e).Nonempty := by
    intro d e a x z hd he hde hda hex hax hez hzx
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h5 := (empty_Aa_star_lower_bound hg hdeg hwvc hEff hd he hde hda hex hax hez hzx hemp).2.2
    have hdd := le_trans hdeg (G.minDegree_le_degree d)
    have hdz := hmax4 z
    omega
  have hbi_reg : ∀ d e a x, d ∈ D → e ∈ D → d ≠ e → G.Adj d a → G.Adj e x → G.Adj a x →
      G.degree e = 3 ∧ G.degree a = 4 := by
    intro d e a x hd he hde hda hex hax
    have hex_h : ∀ z ∈ (G.neighborFinset e).erase x, ∃ h ∈ (hitBlocks G D d a).erase e,
        ∃ u, G.Adj h u ∧ G.Adj z u := by
      intro z hz
      obtain ⟨h, hh⟩ := hAa_ne d e a x z hd he hde hda hex hax
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1
      rw [Finset.mem_erase] at hh
      have hfm := Finset.mem_filter.mp (Finset.mem_filter.mp hh.2).1
      obtain ⟨u, hu, hzu⟩ := hfm.2
      exact ⟨h, Finset.mem_erase.mpr ⟨hh.1, hfm.1⟩, u, (G.mem_neighborFinset _ _).mp hu, hzu⟩
    choose f hfB hfU using hex_h
    have hcard_le : ((G.neighborFinset e).erase x).card ≤ ((hitBlocks G D d a).erase e).card := by
      have hsub : ((G.neighborFinset e).erase x).attach.image (fun z => f z.1 z.2) ⊆ (hitBlocks G D d a).erase e := by
        intro h hh; rcases Finset.mem_image.mp hh with ⟨⟨z, hz⟩, _, rfl⟩; exact hfB z hz
      have hci : (((G.neighborFinset e).erase x).attach.image (fun z => f z.1 z.2)).card =
          ((G.neighborFinset e).erase x).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
        dsimp only at heq
        apply Subtype.ext
        obtain ⟨u₁, hu₁, hz₁u₁⟩ := hfU z₁ hz₁
        obtain ⟨u₂, hu₂, hz₂u₂⟩ := hfU z₂ hz₂
        have hf1m := Finset.mem_erase.mp (hfB z₁ hz₁)
        exact (eff_block_unique_edge hg hEff he (mem_hitBlocks.mp hf1m.2).2.1 hf1m.1.symm
          ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₁).2)
          ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz₂).2) hu₁ (by rw [heq]; exact hu₂) hz₁u₁ hz₂u₂).1
      rw [← hci]; exact Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hex),
      SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩),
      card_hitBlocks hg hEff hd hda] at hcard_le
    have hde3 := le_trans hdeg (G.minDegree_le_degree e)
    have hda4 := hmax4 a
    omega
  -- Pick d in D, C_d = {a, b, c}
  obtain ⟨d, hd⟩ := hDne
  have hdd_ge3 : 3 ≤ G.degree d := le_trans hdeg (G.minDegree_le_degree d)
  have hdd_eq3 : G.degree d = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset d).card)
    rw [SimpleGraph.mem_neighborFinset] at ha
    have hEa : 2 ≤ (hitBlocks G D d a).card := by
      rw [card_hitBlocks hg hEff hd ha]; have := le_trans hdeg (G.minDegree_le_degree a); omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D d a).card)
    rw [mem_hitBlocks] at he
    obtain ⟨hed, heD, x, hex, hax⟩ := he
    exact (hbi_reg e d x a heD hd hed hex ha hax.symm).1
  obtain ⟨a, b, c, hhab, hhac, hhbc, hCd⟩ := Finset.card_eq_three.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdd_eq3] : (G.neighborFinset d).card = 3)
  have hda : G.Adj d a := by rw [← SimpleGraph.mem_neighborFinset, hCd]; simp
  have hdb : G.Adj d b := by rw [← SimpleGraph.mem_neighborFinset, hCd]; simp
  have hdc : G.Adj d c := by rw [← SimpleGraph.mem_neighborFinset, hCd]; simp
  have hEa_card : (hitBlocks G D d a).card = 3 := by
    rw [card_hitBlocks hg hEff hd hda]
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by
      rw [card_hitBlocks hg hEff hd hda]; have := le_trans hdeg (G.minDegree_le_degree a); omega : 0 < (hitBlocks G D d a).card)
    rw [mem_hitBlocks] at he
    obtain ⟨hed, heD, x, hex, hax⟩ := he
    have := (hbi_reg d e a x hd heD hed.symm hda hex hax).2; omega
  obtain ⟨e₁, e₂, e₃, he12, he13, he23, hEa_eq⟩ := Finset.card_eq_three.mp hEa_card
  have he₁_hit : e₁ ∈ hitBlocks G D d a := by rw [hEa_eq]; simp
  have he₂_hit : e₂ ∈ hitBlocks G D d a := by rw [hEa_eq]; simp
  have he₃_hit : e₃ ∈ hitBlocks G D d a := by rw [hEa_eq]; simp
  obtain ⟨he₁d, he₁D, x₁, he₁x₁, hax₁⟩ := mem_hitBlocks.mp he₁_hit
  obtain ⟨he₂d, he₂D, t₂, he₂t₂, hat₂⟩ := mem_hitBlocks.mp he₂_hit
  obtain ⟨he₃d, he₃D, t₃, he₃t₃, hat₃⟩ := mem_hitBlocks.mp he₃_hit
  have hde₁ : G.degree e₁ = 3 := (hbi_reg d e₁ a x₁ hd he₁D he₁d.symm hda he₁x₁ hax₁).1
  have hde₂ : G.degree e₂ = 3 := (hbi_reg d e₂ a t₂ hd he₂D he₂d.symm hda he₂t₂ hat₂).1
  obtain ⟨z₁, hz₁, hz₁x₁⟩ := exists_ne_in_card_ge_2
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hde₁]; omega : 2 ≤ (G.neighborFinset e₁).card) x₁
  rw [SimpleGraph.mem_neighborFinset] at hz₁
  -- z₁ hits some block in (hitBlocks G D d a).erase e₁ = {e₂, e₃}; WLOG e₂!
  obtain ⟨h_z1, hh_z1⟩ := hAa_ne d e₁ a x₁ z₁ hd he₁D he₁d.symm hda he₁x₁ hax₁ hz₁ hz₁x₁
  rw [Finset.mem_erase] at hh_z1
  have hh_z1_in : h_z1 ∈ hitBlocks G D d a := (Finset.mem_filter.mp (Finset.mem_filter.mp hh_z1.2).1).1
  have hz1_hit_u : ∃ u, G.Adj h_z1 u ∧ G.Adj z₁ u := by
    obtain ⟨u, hu, hzu⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hh_z1.2).1).2
    exact ⟨u, (G.mem_neighborFinset _ _).mp hu, hzu⟩
  -- Also z₂ (other neighbor of e₁) hits the OTHER block in {e₂, e₃}, so z₁ hits ONLY h_z1 in {e₂, e₃}!
  obtain ⟨z₂, hz₂, hz₂x₁, hz₂z₁⟩ := exists_ne_two_in_card_ge_3
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hde₁] : 3 ≤ (G.neighborFinset e₁).card) x₁ z₁
  rw [SimpleGraph.mem_neighborFinset] at hz₂
  obtain ⟨h_z2, hh_z2⟩ := hAa_ne d e₁ a x₁ z₂ hd he₁D he₁d.symm hda he₁x₁ hax₁ hz₂ hz₂x₁
  rw [Finset.mem_erase] at hh_z2
  have hh_z2_in : h_z2 ∈ hitBlocks G D d a := (Finset.mem_filter.mp (Finset.mem_filter.mp hh_z2.2).1).1
  have hz2_hit_u : ∃ u, G.Adj h_z2 u ∧ G.Adj z₂ u := by
    obtain ⟨u, hu, hzu⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hh_z2.2).1).2
    exact ⟨u, (G.mem_neighborFinset _ _).mp hu, hzu⟩
  have hh12_ne : h_z1 ≠ h_z2 := by
    intro heq
    obtain ⟨u₁, hu₁, hzu₁⟩ := hz1_hit_u
    obtain ⟨u₂, hu₂, hzu₂⟩ := hz2_hit_u
    exact hz₂z₁.symm (eff_block_unique_edge hg hEff he₁D (mem_hitBlocks.mp hh_z1_in).2.1 hh_z1.1.symm
      hz₁ hz₂ hu₁ (heq ▸ hu₂) hzu₁ hzu₂).1
  have hAa_z1_sing : (commonBlocks G D d a z₁).erase e₁ = {h_z1} := by
    ext q
    rw [Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hqe1, hq⟩
      have hq_in := (Finset.mem_filter.mp hq).1
      have hq_ne_hz2 : q ≠ h_z2 := by
        intro heq; subst heq
        obtain ⟨u₁, hu₁, hzu₁⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨u₂, hu₂, hzu₂⟩ := hz2_hit_u
        exact hz₂z₁.symm (eff_block_unique_edge hg hEff he₁D (mem_hitBlocks.mp hh_z2_in).2.1 hh_z2.1.symm
          hz₁ hz₂ ((G.mem_neighborFinset _ _).mp hu₁) hu₂ hzu₁ hzu₂).1
      rw [hEa_eq] at hq_in hh_z1_in hh_z2_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in hh_z1_in hh_z2_in
      rcases hq_in with rfl | rfl | rfl <;> rcases hh_z1_in with h1 | h1 | h1 <;> rcases hh_z2_in with h2 | h2 | h2
      all_goals first | rfl | exact h1.symm | exact absurd rfl hqe1 | exact absurd rfl hq_ne_hz2 |
        exact absurd h1 hh_z1.1 | exact absurd h2 hh_z2.1 | exact absurd (h1.trans h2.symm) hh12_ne |
        exact absurd (h1.symm.trans h2) hh12_ne | exact absurd h2.symm hq_ne_hz2
    · rintro rfl
      exact ⟨hh_z1.1, (Finset.mem_filter.mp hh_z1.2).1⟩
  -- Let e' := h_z1, block C_{e'} = {t', u', v'} with a~t', z₁~u'
  have he'D : h_z1 ∈ D := (mem_hitBlocks.mp hh_z1_in).2.1
  have he'd : h_z1 ≠ d := (mem_hitBlocks.mp hh_z1_in).1
  have he'e₁ : h_z1 ≠ e₁ := hh_z1.1
  obtain ⟨t', he't', hat'⟩ := (mem_hitBlocks.mp hh_z1_in).2.2
  obtain ⟨u', he'u', hz₁u'⟩ := hz1_hit_u
  have ht'u' : t' ≠ u' := by
    intro heq; subst heq
    have hnd : [x₁, e₁, z₁, t', a].Nodup := by
      have haD := eff_block_not_mem hEff hd hda
      have hx₁D := eff_block_not_mem hEff he₁D he₁x₁
      have hz₁D := eff_block_not_mem hEff he₁D hz₁
      have ht'D := eff_block_not_mem hEff he'D he't'
      have hblk : ∀ c₁ c₂ u₁ u₂, c₁ ∈ D → c₂ ∈ D → c₁ ≠ c₂ → G.Adj c₁ u₁ → G.Adj c₂ u₂ → u₁ ≠ u₂ :=
        fun c₁ c₂ u₁ u₂ hc₁ hc₂ hne h1 h2 heq' =>
          hne (hEff.2.2 u₁ (eff_block_not_mem hEff hc₁ h1) c₁ hc₁ c₂ hc₂ h1 (heq' ▸ h2))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h => hx₁D (h ▸ he₁D), hz₁x₁.symm, hblk e₁ h_z1 x₁ t' he₁D he'D he'e₁.symm he₁x₁ he't',
          (hblk d e₁ a x₁ hd he₁D he₁d.symm hda he₁x₁).symm⟩,
        ⟨fun h => hz₁D (h ▸ he₁D), fun h => ht'D (h ▸ he₁D), fun h => haD (h ▸ he₁D)⟩,
        ⟨hblk e₁ h_z1 z₁ t' he₁D he'D he'e₁.symm hz₁ he't', (hblk d e₁ a z₁ hd he₁D he₁d.symm hda hz₁).symm⟩,
        (hblk d h_z1 a t' hd he'D he'd.symm hda he't').symm⟩
    exact no_cycle_5 hg hnd hax₁ he₁x₁.symm hz₁ hz₁u' hat'.symm
  have hde' : G.degree h_z1 = 3 := (hbi_reg d h_z1 a t' hd he'D he'd.symm hda he't' hat').1
  obtain ⟨v', hv', hv't', hv'u'⟩ := exists_ne_two_in_card_ge_3
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hde'] : 3 ≤ (G.neighborFinset h_z1).card) t' u'
  rw [SimpleGraph.mem_neighborFinset] at hv'
  have hCe'_eq : G.neighborFinset h_z1 = {t', u', v'} := by
    apply Finset.eq_of_subset_of_card_le _ (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hde']
      simp [ht'u', hv't'.symm, hv'u'.symm])
    intro w hw
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h4 : 4 ≤ (G.neighborFinset h_z1).card := by
      have hsub : ({w, t', u', v'} : Finset V) ⊆ G.neighborFinset h_z1 := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hw
        · exact (G.mem_neighborFinset _ _).mpr he't'
        · exact (G.mem_neighborFinset _ _).mpr he'u'
        · exact (G.mem_neighborFinset _ _).mpr hv'
      calc 4 = ({w, t', u', v'} : Finset V).card := by simp [hnot.1, hnot.2.1, hnot.2.2, ht'u', hv't'.symm, hv'u'.symm]
        _ ≤ (G.neighborFinset h_z1).card := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hde'] at h4; omega
  -- Key symmetric lower bound on |B_s(v')| for s in {b, c}
  have hBs_bound : ∀ s, G.Adj d s → s ≠ a →
      ((commonBlocks G D d s z₁).card = 0 → (commonBlocks G D d s v').card = 3) ∧
      ((commonBlocks G D d s z₁).card = 1 → 2 ≤ (commonBlocks G D d s v').card) := by
    intro s hds hsa
    have hEs_card : (hitBlocks G D d s).card = 3 := by
      rw [card_hitBlocks hg hEff hd hds]
      obtain ⟨e', he'⟩ := Finset.card_pos.mp (by
        rw [card_hitBlocks hg hEff hd hds]; have := le_trans hdeg (G.minDegree_le_degree s); omega : 0 < (hitBlocks G D d s).card)
      obtain ⟨he'd', he'D', y', he'y', hsy'⟩ := mem_hitBlocks.mp he'
      have := (hbi_reg d e' s y' hd he'D' he'd'.symm hds he'y' hsy').2; omega
    -- Helper: for any f in E_s \ B_s(z₁), Lemma 4.1 gives h in {h_z1} U B_s(z₁), and if h = h_z1 then f in B_s(v')!
    have hfor_f : ∀ f ∈ hitBlocks G D d s, f ∉ commonBlocks G D d s z₁ →
        f ∈ commonBlocks G D d s v' ∨ ∃ f₁ ∈ commonBlocks G D d s z₁,
          ∃ t₁ u₁ v₁, G.neighborFinset f₁ = {t₁, u₁, v₁} ∧ t₁ ≠ u₁ ∧ t₁ ≠ v₁ ∧ u₁ ≠ v₁ ∧
            G.Adj s t₁ ∧ G.Adj z₁ u₁ ∧ ∃ wf, G.Adj f wf ∧ G.Adj wf v₁ := by
      intro f hf hfn
      have hef : e₁ ≠ f := fun heq =>
        Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hds hsa.symm) he₁_hit (heq ▸ hf)
      obtain ⟨hfd, hfD, y, hfy, hsy⟩ := mem_hitBlocks.mp hf
      have hz_no_f : ∀ w, G.Adj f w → ¬ G.Adj z₁ w := fun w hfw hzw =>
        hfn (Finset.mem_filter.mpr ⟨hf, w, (G.mem_neighborFinset _ _).mpr hfw, hzw⟩)
      obtain ⟨u₁, v₁, heu₁, hfv₁, hu₁v₁⟩ :=
        no_gap_lemma hg hdeg hwvc hEff hd he₁D hfD he₁d.symm hfd.symm hef hda hds hsa.symm he₁x₁ hax₁ hfy hsy
      have hu₁z : u₁ ≠ z₁ := fun heq => hz_no_f v₁ hfv₁ (heq ▸ hu₁v₁)
      have huniq : ∀ u v, G.Adj e₁ u → G.Adj f v → G.Adj u v → u = u₁ ∧ v = v₁ :=
        fun u v hu hv huv => eff_block_unique_edge hg hEff he₁D hfD hef hu heu₁ hv hfv₁ huv hu₁v₁
      have hdf_c : 3 ≤ (G.neighborFinset f).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_trans hdeg (G.minDegree_le_degree f)
      have hex_w : ∃ w, G.Adj f w ∧ w ≠ y ∧ ¬ G.Adj x₁ w ∧
          ∀ u v, G.Adj e₁ u → G.Adj f v → G.Adj u v → u = x₁ ∨ u = z₁ ∨ v = y ∨ v = w := by
        by_cases hux : u₁ = x₁
        · subst hux
          obtain ⟨w, hw, hwy, hwv₁⟩ := exists_ne_two_in_card_ge_3 hdf_c y v₁
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w, hw, hwy, fun h => hwv₁ (huniq u₁ w he₁x₁ hw h).2,
            fun u v hu hv huv => Or.inl (huniq u v hu hv huv).1⟩
        · by_cases hvy : v₁ = y
          · subst hvy
            obtain ⟨w, hw, hwy⟩ := exists_ne_in_card_ge_2 (by omega : 2 ≤ (G.neighborFinset f).card) v₁
            rw [SimpleGraph.mem_neighborFinset] at hw
            exact ⟨w, hw, hwy, fun h => hux (huniq x₁ w he₁x₁ hw h).1.symm,
              fun u v hu hv huv => Or.inr (Or.inr (Or.inl (huniq u v hu hv huv).2))⟩
          · exact ⟨v₁, hfv₁, hvy, fun h => hux (huniq x₁ v₁ he₁x₁ hfv₁ h).1.symm,
              fun u v hu hv huv => Or.inr (Or.inr (Or.inr (huniq u v hu hv huv).2))⟩
      obtain ⟨w, hfw, hwy, hnxw, hcov⟩ := hex_w
      obtain ⟨h, hhD, hhd, hhe, hhf, _, t, u, v, hNh, htu, htv, huv, has_t, hzu, hwv⟩ :=
        three_center_exchange hg hdeg hwvc hEff hd he₁D hfD he₁d.symm hfd.symm hef hda hds hsa.symm he₁x₁ hax₁ hfy hsy
          hz₁ hz₁x₁ hfw hwy (hz_no_f w hfw) hnxw (fun h => hz_no_f y hfy h.symm) hcov
      have hht : G.Adj h t := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hhu : G.Adj h u := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      have hhv : G.Adj h v := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
      rcases has_t with hat | hst
      · left
        have hh_in : h ∈ (commonBlocks G D d a z₁).erase e₁ :=
          Finset.mem_erase.mpr ⟨hhe, Finset.mem_filter.mpr
            ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hat⟩, u, (G.mem_neighborFinset _ _).mpr hhu, hzu⟩⟩
        rw [hAa_z1_sing, Finset.mem_singleton] at hh_in
        subst hh_in
        have ht_eq : t = t' := (eff_block_unique_edge hg hEff hd he'D he'd.symm hda hda hht he't' hat hat').2
        have hu_eq : u = u' := (eff_block_unique_edge hg hEff he₁D he'D he'e₁.symm hz₁ hz₁ hhu he'u' hzu hz₁u').2
        have hv_eq : v = v' := by
          have hv_in : v ∈ G.neighborFinset h := (G.mem_neighborFinset _ _).mpr hhv
          rw [hCe'_eq] at hv_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with rfl | rfl | rfl
          · exact absurd ht_eq htv
          · exact absurd hu_eq huv
          · rfl
        exact Finset.mem_filter.mpr ⟨hf, w, (G.mem_neighborFinset _ _).mpr hfw, hv_eq ▸ hwv.symm⟩
      · right
        have hh_in : h ∈ commonBlocks G D d s z₁ :=
          Finset.mem_filter.mpr ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hst⟩, u, (G.mem_neighborFinset _ _).mpr hhu, hzu⟩
        exact ⟨h, hh_in, t, u, v, hNh, htu, htv, huv, hst, hzu, w, hfw, hwv⟩
    constructor
    · intro h0
      rw [Finset.card_eq_zero] at h0
      have hsub : hitBlocks G D d s ⊆ commonBlocks G D d s v' := fun f hf => by
        rcases hfor_f f hf (by rw [h0]; exact Finset.notMem_empty _) with h1 | ⟨f₁, hf₁, _⟩
        · exact h1
        · rw [h0] at hf₁; exact absurd hf₁ (Finset.notMem_empty _)
      have heq : commonBlocks G D d s v' = hitBlocks G D d s :=
        Finset.Subset.antisymm (Finset.filter_subset _ _) hsub
      rw [heq, hEs_card]
    · intro h1
      obtain ⟨f₁, hf₁_eq⟩ := Finset.card_eq_one.mp h1
      have hf₁_mem : f₁ ∈ commonBlocks G D d s z₁ := by rw [hf₁_eq]; exact Finset.mem_singleton_self f₁
      have hf₁_hit : f₁ ∈ hitBlocks G D d s := (Finset.mem_filter.mp hf₁_mem).1
      have hcard_rem : ((hitBlocks G D d s).erase f₁).card = 2 := by
        rw [Finset.card_erase_of_mem hf₁_hit, hEs_card]
      obtain ⟨f₂, f₃, hf23, hrem_eq⟩ := Finset.card_eq_two.mp hcard_rem
      have hf₂_in : f₂ ∈ hitBlocks G D d s := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2
      have hf₃_in : f₃ ∈ hitBlocks G D d s := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2
      have hf₂_ne : f₂ ≠ f₁ := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).1
      have hf₃_ne : f₃ ≠ f₁ := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).1
      have hf₂_not : f₂ ∉ commonBlocks G D d s z₁ := by rw [hf₁_eq, Finset.mem_singleton]; exact hf₂_ne
      have hf₃_not : f₃ ∉ commonBlocks G D d s z₁ := by rw [hf₁_eq, Finset.mem_singleton]; exact hf₃_ne
      obtain ⟨hf₁d, hf₁D, y₁, hf₁y₁, hsy₁⟩ := mem_hitBlocks.mp hf₁_hit
      obtain ⟨p₁, hp₁_mem, hz₁p₁⟩ := (Finset.mem_filter.mp hf₁_mem).2
      have hf₁p₁ : G.Adj f₁ p₁ := (G.mem_neighborFinset _ _).mp hp₁_mem
      have hef₁ : e₁ ≠ f₁ := fun heq =>
        Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hds hsa.symm) he₁_hit (heq ▸ hf₁_hit)
      by_cases hp1y1 : p₁ = y₁
      · subst hp1y1
        have h2 : f₂ ∈ commonBlocks G D d s v' := by
          rcases hfor_f f₂ hf₂_in hf₂_not with h | ⟨f', hf', t₁, u₁, v₁, hNf', ht₁u₁, _, _, hst₁, hz₁u₁, _⟩
          · exact h
          · rw [hf₁_eq, Finset.mem_singleton] at hf'; subst hf'
            have ht₁_adj : G.Adj f' t₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
            have hu₁_adj : G.Adj f' u₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
            have ht₁_eq : t₁ = p₁ := (eff_block_unique_edge hg hEff hd hf₁D hf₁d.symm hds hds ht₁_adj hf₁y₁ hst₁ hsy₁).2
            have hu₁_eq : u₁ = p₁ := (eff_block_unique_edge hg hEff he₁D hf₁D hef₁ hz₁ hz₁ hu₁_adj hf₁p₁ hz₁u₁ hz₁p₁).2
            exact absurd (ht₁_eq.trans hu₁_eq.symm) ht₁u₁
        have h3 : f₃ ∈ commonBlocks G D d s v' := by
          rcases hfor_f f₃ hf₃_in hf₃_not with h | ⟨f', hf', t₁, u₁, v₁, hNf', ht₁u₁, _, _, hst₁, hz₁u₁, _⟩
          · exact h
          · rw [hf₁_eq, Finset.mem_singleton] at hf'; subst hf'
            have ht₁_adj : G.Adj f' t₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
            have hu₁_adj : G.Adj f' u₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
            have ht₁_eq : t₁ = p₁ := (eff_block_unique_edge hg hEff hd hf₁D hf₁d.symm hds hds ht₁_adj hf₁y₁ hst₁ hsy₁).2
            have hu₁_eq : u₁ = p₁ := (eff_block_unique_edge hg hEff he₁D hf₁D hef₁ hz₁ hz₁ hu₁_adj hf₁p₁ hz₁u₁ hz₁p₁).2
            exact absurd (ht₁_eq.trans hu₁_eq.symm) ht₁u₁
        exact Finset.one_lt_card.mpr ⟨f₂, h2, f₃, h3, hf23⟩
      · -- p₁ ≠ y₁: write C_{f₁} = {y₁, p₁, q₁}; first show f₁ in B_s(v')!
        have hdf₁ : G.degree f₁ = 3 := (hbi_reg d f₁ s y₁ hd hf₁D hf₁d.symm hds hf₁y₁ hsy₁).1
        obtain ⟨q₁, hq₁_mem, hq₁y₁, hq₁p₁⟩ := exists_ne_two_in_card_ge_3
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdf₁] : 3 ≤ (G.neighborFinset f₁).card) y₁ p₁
        have hf₁q₁ : G.Adj f₁ q₁ := (G.mem_neighborFinset _ _).mp hq₁_mem
        have huniq1 : ∀ u v, G.Adj e₁ u → G.Adj f₁ v → G.Adj u v → u = z₁ ∧ v = p₁ :=
          fun u v hu hv huv => eff_block_unique_edge hg hEff he₁D hf₁D hef₁ hu hz₁ hv hf₁p₁ huv hz₁p₁
        obtain ⟨h, hhD, hhd, hhe, hhf₁, _, t, u, v, hNh, htu, htv, huv, has_t, hzu, hq₁v⟩ :=
          three_center_exchange hg hdeg hwvc hEff hd he₁D hf₁D he₁d.symm hf₁d.symm hef₁ hda hds hsa.symm he₁x₁ hax₁ hf₁y₁ hsy₁
            hz₁ hz₁x₁ hf₁q₁ hq₁y₁
            (fun h' => hq₁p₁ (huniq1 z₁ q₁ hz₁ hf₁q₁ h').2)
            (fun h' => hz₁x₁ (huniq1 x₁ q₁ he₁x₁ hf₁q₁ h').1.symm)
            (fun h' => hp1y1 (huniq1 z₁ y₁ hz₁ hf₁y₁ h'.symm).2.symm)
            (fun u' v' hu' hv' huv' => Or.inr (Or.inl (huniq1 u' v' hu' hv' huv').1))
        have hht : G.Adj h t := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
        have hhu : G.Adj h u := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
        have hhv : G.Adj h v := by rw [← SimpleGraph.mem_neighborFinset, hNh]; simp
        have hat_f1 : G.Adj a t := by
          rcases has_t with hat | hst
          · exact hat
          · exfalso
            have hh_in : h ∈ commonBlocks G D d s z₁ :=
              Finset.mem_filter.mpr ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hst⟩, u, (G.mem_neighborFinset _ _).mpr hhu, hzu⟩
            rw [hf₁_eq, Finset.mem_singleton] at hh_in
            exact hhf₁ hh_in
        have hh_eq_e' : h = h_z1 := by
          have hh_in : h ∈ (commonBlocks G D d a z₁).erase e₁ :=
            Finset.mem_erase.mpr ⟨hhe, Finset.mem_filter.mpr
              ⟨mem_hitBlocks.mpr ⟨hhd, hhD, t, hht, hat_f1⟩, u, (G.mem_neighborFinset _ _).mpr hhu, hzu⟩⟩
          rw [hAa_z1_sing, Finset.mem_singleton] at hh_in; exact hh_in
        subst hh_eq_e'
        have ht_eq : t = t' := (eff_block_unique_edge hg hEff hd he'D he'd.symm hda hda hht he't' hat_f1 hat').2
        have hu_eq : u = u' := (eff_block_unique_edge hg hEff he₁D he'D he'e₁.symm hz₁ hz₁ hhu he'u' hzu hz₁u').2
        have hv_eq : v = v' := by
          have hv_in : v ∈ G.neighborFinset h := (G.mem_neighborFinset _ _).mpr hhv
          rw [hCe'_eq] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with rfl | rfl | rfl
          · exact absurd ht_eq htv
          · exact absurd hu_eq huv
          · rfl
        have hf₁_in_Bv' : f₁ ∈ commonBlocks G D d s v' :=
          Finset.mem_filter.mpr ⟨hf₁_hit, q₁, hq₁_mem, hv_eq ▸ hq₁v.symm⟩
        rcases hfor_f f₂ hf₂_in hf₂_not with hf₂_Bv' | ⟨f', hf', t₁, u₁, v₁, hNf', ht₁u₁, ht₁v₁, hu₁v₁, hst₁, hz₁u₁, wf₂, hf₂wf₂, hwf₂v₁⟩
        · exact Finset.one_lt_card.mpr ⟨f₁, hf₁_in_Bv', f₂, hf₂_Bv', hf₂_ne.symm⟩
        · rcases hfor_f f₃ hf₃_in hf₃_not with hf₃_Bv' | ⟨f'', hf'', t₂', u₂', v₂', hNf'', ht₂u₂, ht₂v₂, hu₂v₂, hst₂, hz₁u₂, wf₃, hf₃wf₃, hwf₃v₂⟩
          · exact Finset.one_lt_card.mpr ⟨f₁, hf₁_in_Bv', f₃, hf₃_Bv', hf₃_ne.symm⟩
          · exfalso
            rw [hf₁_eq, Finset.mem_singleton] at hf' hf''
            rw [hf'] at hNf'
            rw [hf''] at hNf''
            -- Both v₁ and v₂' must equal q₁! So q₁ hits BOTH f₂ and f₃, leaving p₁ hitting NEITHER!
            have hCf₁_eq : G.neighborFinset f₁ = {y₁, p₁, q₁} := by
              apply Finset.eq_of_subset_of_card_le _ (by
                rw [SimpleGraph.card_neighborFinset_eq_degree, hdf₁]; simp [Ne.symm hp1y1, hq₁y₁.symm, hq₁p₁.symm])
              intro w hw
              by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              have h4 : 4 ≤ (G.neighborFinset f₁).card := by
                have hsub : ({w, y₁, p₁, q₁} : Finset V) ⊆ G.neighborFinset f₁ := by
                  intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact hw
                  · exact (G.mem_neighborFinset _ _).mpr hf₁y₁
                  · exact (G.mem_neighborFinset _ _).mpr hf₁p₁
                  · exact hq₁_mem
                calc 4 = ({w, y₁, p₁, q₁} : Finset V).card := by
                      simp [hnot.1, hnot.2.1, hnot.2.2, Ne.symm hp1y1, hq₁y₁.symm, hq₁p₁.symm]
                  _ ≤ (G.neighborFinset f₁).card := Finset.card_le_card hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree, hdf₁] at h4; omega
            have hv1_eq : v₁ = q₁ := by
              have ht₁_adj : G.Adj f₁ t₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
              have hu₁_adj : G.Adj f₁ u₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
              have hv₁_adj : G.Adj f₁ v₁ := by rw [← SimpleGraph.mem_neighborFinset, hNf']; simp
              have ht₁e : t₁ = y₁ := (eff_block_unique_edge hg hEff hd hf₁D hf₁d.symm hds hds ht₁_adj hf₁y₁ hst₁ hsy₁).2
              have hu₁e : u₁ = p₁ := (eff_block_unique_edge hg hEff he₁D hf₁D hef₁ hz₁ hz₁ hu₁_adj hf₁p₁ hz₁u₁ hz₁p₁).2
              have hv₁_in : v₁ ∈ G.neighborFinset f₁ := (G.mem_neighborFinset _ _).mpr hv₁_adj
              rw [hCf₁_eq] at hv₁_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_in
              rcases hv₁_in with rfl | rfl | rfl
              · exact absurd ht₁e ht₁v₁
              · exact absurd hu₁e hu₁v₁
              · rfl
            have hv2_eq : v₂' = q₁ := by
              have ht₂_adj : G.Adj f₁ t₂' := by rw [← SimpleGraph.mem_neighborFinset, hNf'']; simp
              have hu₂_adj : G.Adj f₁ u₂' := by rw [← SimpleGraph.mem_neighborFinset, hNf'']; simp
              have hv₂_adj : G.Adj f₁ v₂' := by rw [← SimpleGraph.mem_neighborFinset, hNf'']; simp
              have ht₂e : t₂' = y₁ := (eff_block_unique_edge hg hEff hd hf₁D hf₁d.symm hds hds ht₂_adj hf₁y₁ hst₂ hsy₁).2
              have hu₂e : u₂' = p₁ := (eff_block_unique_edge hg hEff he₁D hf₁D hef₁ hz₁ hz₁ hu₂_adj hf₁p₁ hz₁u₂ hz₁p₁).2
              have hv₂_in : v₂' ∈ G.neighborFinset f₁ := (G.mem_neighborFinset _ _).mpr hv₂_adj
              rw [hCf₁_eq] at hv₂_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_in
              rcases hv₂_in with rfl | rfl | rfl
              · exact absurd ht₂e ht₂v₂
              · exact absurd hu₂e hu₂v₂
              · rfl
            -- Now p₁ in C_{f₁} \ {y₁} cannot hit f₂ or f₃ (unique edge C_{f₁}-C_{f_i} is at q₁!), so A*_{s}(p₁) = ∅!
            obtain ⟨f_p, hf_p⟩ := hAa_ne d f₁ s y₁ p₁ hd hf₁D hf₁d.symm hds hf₁y₁ hsy₁ hf₁p₁ hp1y1
            rw [Finset.mem_erase] at hf_p
            have hfp_in : f_p ∈ (hitBlocks G D d s).erase f₁ :=
              Finset.mem_erase.mpr ⟨hf_p.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hf_p.2).1).1⟩
            obtain ⟨wp, hwp_mem, hp₁wp⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf_p.2).1).2
            have hf_p_D : f_p ∈ D := (mem_hitBlocks.mp (Finset.mem_erase.mp hfp_in).2).2.1
            rw [hrem_eq] at hfp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hfp_in
            rcases hfp_in with rfl | rfl
            · exact hq₁p₁ (eff_block_unique_edge hg hEff hf₁D hf_p_D hf₂_ne.symm hf₁q₁ hf₁p₁
                hf₂wf₂ ((G.mem_neighborFinset _ _).mp hwp_mem) (hv1_eq ▸ hwf₂v₁.symm) hp₁wp).1
            · exact hq₁p₁ (eff_block_unique_edge hg hEff hf₁D hf_p_D hf₃_ne.symm hf₁q₁ hf₁p₁
                hf₃wf₃ ((G.mem_neighborFinset _ _).mp hwp_mem) (hv2_eq ▸ hwf₃v₂.symm) hp₁wp).1
  -- Finally count neighbors of z₁ and v' (both have degree 4)
  have hz₁_deg4 : G.degree z₁ = 4 := by
    have := hbi_reg e₁ h_z1 z₁ u' he₁D he'D he'e₁.symm hz₁ he'u' hz₁u'; exact this.2
  have hv'_deg4 : G.degree v' = 4 := by
    have hEv' : 2 ≤ (hitBlocks G D h_z1 v').card := by
      rw [card_hitBlocks hg hEff he'D hv']; have := le_trans hdeg (G.minDegree_le_degree v'); omega
    obtain ⟨f', hf'⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D h_z1 v').card)
    obtain ⟨hf'e', hf'D, w', hf'w', hv'w'⟩ := mem_hitBlocks.mp hf'
    exact (hbi_reg h_z1 f' v' w' he'D hf'D hf'e'.symm hv' hf'w' hv'w').2
  have hsum_z1 : (commonBlocks G D d b z₁).card + (commonBlocks G D d c z₁).card ≤ 2 := by
    have hdisj : Disjoint (commonBlocks G D d b z₁) (commonBlocks G D d c z₁) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hitBlocks_disjoint hg hEff hd hdb hdc hhbc)
    have hsub : commonBlocks G D d b z₁ ∪ commonBlocks G D d c z₁ ⊆ (hitBlocks G D e₁ z₁).erase h_z1 := by
      intro f hf
      have hf_ne_e' : f ≠ h_z1 := by
        intro heq; subst heq
        rcases Finset.mem_union.mp hf with h1 | h2
        · exact Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdb hhab) hh_z1_in (Finset.mem_filter.mp h1).1
        · exact Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdc hhac) hh_z1_in (Finset.mem_filter.mp h2).1
      have hf_in_Ez1 : f ∈ hitBlocks G D e₁ z₁ := by
        rcases Finset.mem_union.mp hf with h1 | h2
        · have hfm := Finset.mem_filter.mp h1
          have hfe1 : f ≠ e₁ := fun heq => Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdb hhab) he₁_hit (heq ▸ hfm.1)
          obtain ⟨w, hw, hzw⟩ := hfm.2
          exact mem_hitBlocks.mpr ⟨hfe1, (mem_hitBlocks.mp hfm.1).2.1, w, (G.mem_neighborFinset _ _).mp hw, hzw⟩
        · have hfm := Finset.mem_filter.mp h2
          have hfe1 : f ≠ e₁ := fun heq => Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdc hhac) he₁_hit (heq ▸ hfm.1)
          obtain ⟨w, hw, hzw⟩ := hfm.2
          exact mem_hitBlocks.mpr ⟨hfe1, (mem_hitBlocks.mp hfm.1).2.1, w, (G.mem_neighborFinset _ _).mp hw, hzw⟩
      exact Finset.mem_erase.mpr ⟨hf_ne_e', hf_in_Ez1⟩
    have he'_in_Ez1 : h_z1 ∈ hitBlocks G D e₁ z₁ := mem_hitBlocks.mpr ⟨he'e₁, he'D, u', he'u', hz₁u'⟩
    calc (commonBlocks G D d b z₁).card + (commonBlocks G D d c z₁).card
        = (commonBlocks G D d b z₁ ∪ commonBlocks G D d c z₁).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ ((hitBlocks G D e₁ z₁).erase h_z1).card := Finset.card_le_card hsub
      _ = (hitBlocks G D e₁ z₁).card - 1 := Finset.card_erase_of_mem he'_in_Ez1
      _ = 2 := by rw [card_hitBlocks hg hEff he₁D hz₁, hz₁_deg4]
  have hsum_v' : (commonBlocks G D d b v').card + (commonBlocks G D d c v').card ≤ 2 := by
    obtain ⟨f_a, hf_a⟩ := hAa_ne d h_z1 a t' v' hd he'D he'd.symm hda he't' hat' hv' hv't'
    rw [Finset.mem_erase] at hf_a
    have hfa_in_Ea : f_a ∈ hitBlocks G D d a := (Finset.mem_filter.mp (Finset.mem_filter.mp hf_a.2).1).1
    have hfa_in_Ev' : f_a ∈ hitBlocks G D h_z1 v' := by
      obtain ⟨w, hw, hv'w⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf_a.2).1).2
      exact mem_hitBlocks.mpr ⟨hf_a.1, (mem_hitBlocks.mp hfa_in_Ea).2.1, w, (G.mem_neighborFinset _ _).mp hw, hv'w⟩
    have hdisj : Disjoint (commonBlocks G D d b v') (commonBlocks G D d c v') :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hitBlocks_disjoint hg hEff hd hdb hdc hhbc)
    have hsub : commonBlocks G D d b v' ∪ commonBlocks G D d c v' ⊆ (hitBlocks G D h_z1 v').erase f_a := by
      intro f hf
      have hf_ne_fa : f ≠ f_a := by
        intro heq; subst heq
        rcases Finset.mem_union.mp hf with h1 | h2
        · exact Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdb hhab) hfa_in_Ea (Finset.mem_filter.mp h1).1
        · exact Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdc hhac) hfa_in_Ea (Finset.mem_filter.mp h2).1
      have hf_in_Ev' : f ∈ hitBlocks G D h_z1 v' := by
        rcases Finset.mem_union.mp hf with h1 | h2
        · have hfm := Finset.mem_filter.mp h1
          have hfe' : f ≠ h_z1 := fun heq => Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdb hhab) hh_z1_in (heq ▸ hfm.1)
          obtain ⟨w, hw, hvw⟩ := hfm.2
          exact mem_hitBlocks.mpr ⟨hfe', (mem_hitBlocks.mp hfm.1).2.1, w, (G.mem_neighborFinset _ _).mp hw, hvw⟩
        · have hfm := Finset.mem_filter.mp h2
          have hfe' : f ≠ h_z1 := fun heq => Finset.disjoint_left.mp (hitBlocks_disjoint hg hEff hd hda hdc hhac) hh_z1_in (heq ▸ hfm.1)
          obtain ⟨w, hw, hvw⟩ := hfm.2
          exact mem_hitBlocks.mpr ⟨hfe', (mem_hitBlocks.mp hfm.1).2.1, w, (G.mem_neighborFinset _ _).mp hw, hvw⟩
      exact Finset.mem_erase.mpr ⟨hf_ne_fa, hf_in_Ev'⟩
    calc (commonBlocks G D d b v').card + (commonBlocks G D d c v').card
        = (commonBlocks G D d b v' ∪ commonBlocks G D d c v').card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ ((hitBlocks G D h_z1 v').erase f_a).card := Finset.card_le_card hsub
      _ = (hitBlocks G D h_z1 v').card - 1 := Finset.card_erase_of_mem hfa_in_Ev'
      _ = 2 := by rw [card_hitBlocks hg hEff he'D hv', hv'_deg4]
  have hb_b := hBs_bound b hdb hhab.symm
  have hc_b := hBs_bound c hdc hhac.symm
  by_cases hb0 : (commonBlocks G D d b z₁).card = 0
  · have := hb_b.1 hb0; omega
  · by_cases hc0 : (commonBlocks G D d c z₁).card = 0
    · have := hc_b.1 hc0; omega
    · have hb1 : (commonBlocks G D d b z₁).card = 1 := by omega
      have hc1 : (commonBlocks G D d c z₁).card = 1 := by omega
      have := hb_b.2 hb1; have := hc_b.2 hc1; omega

/-- Lemma 4.9: If there exists a center of degree >= 4, then |D3| >= 11. -/
lemma deg4_center_forces_k_ge_11 (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d : V} (hd : d ∈ D) (hd4 : 4 ≤ G.degree d) :
    11 ≤ (D.filter (fun c => G.degree c = 3)).card := by
  by_contra hlt
  push Not at hlt
  let D3 := D.filter (fun c => G.degree c = 3)
  have hD3_lt : D3.card < 11 := hlt
  have hd_notD3 : d ∉ D3 := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hsum_d : ∑ a ∈ G.neighborFinset d, (hitBlocks3 G D d a).card = D3.card := by
    have h := (quotient_block_sums hg hdeg hconn hwvc hEff hd).2
    rw [Finset.erase_eq_of_notMem hd_notD3] at h
    exact h
  have hex_a2 : ∃ a ∈ G.neighborFinset d, (hitBlocks3 G D d a).card ≤ 2 := by
    by_contra hall
    push Not at hall
    have hge : 3 * G.degree d ≤ ∑ a ∈ G.neighborFinset d, (hitBlocks3 G D d a).card := by
      calc 3 * G.degree d = (G.neighborFinset d).card * 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
        _ = ∑ _a ∈ G.neighborFinset d, 3 := by simp
        _ ≤ ∑ a ∈ G.neighborFinset d, (hitBlocks3 G D d a).card := Finset.sum_le_sum hall
    omega
  obtain ⟨a, ha, ha_le2⟩ := hex_a2
  have hda : G.Adj d a := (G.mem_neighborFinset _ _).mp ha
  have ha_eq2 : (hitBlocks3 G D d a).card = 2 := le_antisymm ha_le2 (deg3_density hg hdeg hwvc hEff hd hda)
  obtain ⟨e, he_in⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks3 G D d a).card)
  have he_m := mem_hitBlocks3.mp he_in
  obtain ⟨hed, heD, x, hex, hax⟩ := mem_hitBlocks.mp he_m.1
  have hcard_rem : ((hitBlocks3 G D d a).erase e).card = 1 := by
    rw [Finset.card_erase_of_mem he_in, ha_eq2]
  obtain ⟨e', he'_sing⟩ := Finset.card_eq_one.mp hcard_rem
  have he_c2 : ((G.neighborFinset e).erase x).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hex),
      SimpleGraph.card_neighborFinset_eq_degree, he_m.2]
  obtain ⟨z₁, z₂, hz12, hCe_rem⟩ := Finset.card_eq_two.mp he_c2
  have hz₁e : G.Adj e z₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (by rw [hCe_rem]; simp)).2
  have hz₂e : G.Adj e z₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (by rw [hCe_rem]; simp)).2
  have hz₁x : z₁ ≠ x := (Finset.mem_erase.mp (by rw [hCe_rem]; simp)).1
  have hz₂x : z₂ ≠ x := (Finset.mem_erase.mp (by rw [hCe_rem]; simp)).1
  -- At least one of z₁, z₂ has A*_a(z) = ∅ (since e' has at most one edge to C_e)!
  have hex_z0 : ∃ z₀, G.Adj e z₀ ∧ z₀ ≠ x ∧ (commonBlocks3 G D d a z₀).erase e = ∅ := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h₁, hh₁⟩ := hboth z₁ hz₁e hz₁x
    obtain ⟨h₂, hh₂⟩ := hboth z₂ hz₂e hz₂x
    have hh₁_in : h₁ ∈ (hitBlocks3 G D d a).erase e := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hh₁).1, mem_hitBlocks3.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₁).2).1).1,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hh₁).2).2⟩⟩
    have hh₂_in : h₂ ∈ (hitBlocks3 G D d a).erase e := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hh₂).1, mem_hitBlocks3.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₂).2).1).1,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hh₂).2).2⟩⟩
    rw [he'_sing, Finset.mem_singleton] at hh₁_in hh₂_in
    obtain ⟨u₁, hu₁, hz₁u₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₁).2).1).2
    obtain ⟨u₂, hu₂, hz₂u₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₂).2).1).2
    rw [hh₁_in] at hu₁
    rw [hh₂_in] at hu₂
    have he'D : e' ∈ D := (mem_hitBlocks.mp (mem_hitBlocks3.mp (by
      have : e' ∈ (hitBlocks3 G D d a).erase e := by rw [he'_sing]; exact Finset.mem_singleton_self e'
      exact (Finset.mem_erase.mp this).2)).1).2.1
    have he'e : e' ≠ e := hh₁_in ▸ (Finset.mem_erase.mp hh₁).1
    exact hz12 (eff_block_unique_edge hg hEff heD he'D he'e.symm hz₁e hz₂e
      ((G.mem_neighborFinset _ _).mp hu₁) ((G.mem_neighborFinset _ _).mp hu₂) hz₁u₁ hz₂u₂).1
  obtain ⟨z₀, hz₀e, hz₀x, hAa_emp⟩ := hex_z0
  have hz₀_ge6 : 6 ≤ (hitBlocks3 G D e z₀).card := by
    have h := (empty_Aa_star_lower_bound hg hdeg hwvc hEff hd heD hed.symm hda hex hax hz₀e hz₀x hAa_emp).2.1
    omega
  have hsum_e : ∑ u ∈ G.neighborFinset e, (hitBlocks3 G D e u).card = D3.card - 1 := by
    have h := (quotient_block_sums hg hdeg hconn hwvc hEff heD).2
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨heD, he_m.2⟩)] at h
    exact h
  have hz₀_mem : z₀ ∈ G.neighborFinset e := (G.mem_neighborFinset _ _).mpr hz₀e
  have hsplit : ∑ u ∈ G.neighborFinset e, (hitBlocks3 G D e u).card =
      (hitBlocks3 G D e z₀).card + ∑ u ∈ (G.neighborFinset e).erase z₀, (hitBlocks3 G D e u).card := by
    rw [← Finset.add_sum_erase _ _ hz₀_mem]
  have hrem_ge4 : 4 ≤ ∑ u ∈ (G.neighborFinset e).erase z₀, (hitBlocks3 G D e u).card := by
    calc 4 = ((G.neighborFinset e).erase z₀).card * 2 := by
          rw [Finset.card_erase_of_mem hz₀_mem, SimpleGraph.card_neighborFinset_eq_degree, he_m.2]
      _ = ∑ _u ∈ (G.neighborFinset e).erase z₀, 2 := by simp
      _ ≤ ∑ u ∈ (G.neighborFinset e).erase z₀, (hitBlocks3 G D e u).card :=
          Finset.sum_le_sum fun u hu => deg3_density hg hdeg hwvc hEff heD
            ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hu).2)
  omega

/-- Proposition 4.11 (Case t = 0): Impossible that all centers in D have degree 3. -/
lemma case_t_eq_zero (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D) (hDne : D.Nonempty)
    (hall3 : ∀ d ∈ D, G.degree d = 3) : False := by
  let W := Finset.univ \ D
  let Q := fun d => ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2
  obtain ⟨hWcard, hQ_sum, hmoore, hCS_b, hCS_g⟩ := moore_identities hg hdeg hconn hwvc hEff
  have hW_eq : W.card = 3 * D.card := by
    rw [hWcard, Finset.sum_congr rfl fun d hd => hall3 d hd]; simp [mul_comm]
  have hD_ge7 : 7 ≤ D.card := by
    obtain ⟨d₀, hd₀⟩ := hDne
    have h1 := (quotient_block_sums hg hdeg hconn hwvc hEff hd₀).1
    have hge6 : 6 ≤ ∑ u ∈ G.neighborFinset d₀, (G.degree u - 1) := by
      calc 6 = (G.neighborFinset d₀).card * 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hall3 d₀ hd₀]
        _ = ∑ _u ∈ G.neighborFinset d₀, 2 := by simp
        _ ≤ ∑ u ∈ G.neighborFinset d₀, (G.degree u - 1) := Finset.sum_le_sum fun u _ => by
            have := le_trans hdeg (G.minDegree_le_degree u); omega
    omega
  have hD_le10 : D.card ≤ 10 := by
    rw [hW_eq] at hCS_g
    have hpos : 0 < D.card ^ 2 := by nlinarith
    have h1 : D.card ^ 2 * (D.card - 1) ≤ D.card ^ 2 * 9 := by nlinarith
    have h2 : D.card - 1 ≤ 9 := Nat.le_of_mul_le_mul_left h1 hpos
    omega
  -- Split N in {7, 8, 9, 10}
  by_cases h78 : D.card ≤ 8
  · apply no_max_deg_le_4 hg hdeg hwvc hEff hDne
    intro v
    by_cases hvD : v ∈ D
    · have := hall3 v hvD; omega
    · obtain ⟨d, hd, hdv⟩ := eff_exists_center hEff hvD
      have hsum := (quotient_block_sums hg hdeg hconn hwvc hEff hd).1
      have hsplit := Finset.add_sum_erase (G.neighborFinset d) (fun u => G.degree u - 1)
        ((G.mem_neighborFinset _ _).mpr hdv)
      have hrem : 4 ≤ ∑ u ∈ (G.neighborFinset d).erase v, (G.degree u - 1) := by
        calc 4 = ((G.neighborFinset d).erase v).card * 2 := by
              rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hdv),
                SimpleGraph.card_neighborFinset_eq_degree, hall3 d hd]
          _ = ∑ _u ∈ (G.neighborFinset d).erase v, 2 := by simp
          _ ≤ ∑ u ∈ (G.neighborFinset d).erase v, (G.degree u - 1) := Finset.sum_le_sum fun u _ => by
              have := le_trans hdeg (G.minDegree_le_degree u); omega
      omega
  · by_cases h10 : D.card = 10
    · have hmax : ∃ v₀ : V, 5 ≤ G.degree v₀ := by
        by_contra hall; push Not at hall
        exact no_max_deg_le_4 hg hdeg hwvc hEff hDne (fun v => Nat.lt_succ_iff.mp (hall v))
      obtain ⟨v₀, hv₀5⟩ := hmax
      have hv₀_notD : v₀ ∉ D := fun h => by have := hall3 v₀ h; omega
      obtain ⟨d₀, hd₀, hd₀v₀⟩ := eff_exists_center hEff hv₀_notD
      have hCd₀ : ((G.neighborFinset d₀).erase v₀).card = 2 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hd₀v₀),
          SimpleGraph.card_neighborFinset_eq_degree, hall3 d₀ hd₀]
      obtain ⟨u₁, u₂, hu12, hrem⟩ := Finset.card_eq_two.mp hCd₀
      have hCd₀_eq : G.neighborFinset d₀ = {v₀, u₁, u₂} := by
        rw [← Finset.insert_erase ((G.mem_neighborFinset _ _).mpr hd₀v₀), hrem]
      have hv₀u₁ : v₀ ≠ u₁ := (Finset.mem_erase.mp (by rw [hrem]; simp)).1.symm
      have hv₀u₂ : v₀ ≠ u₂ := (Finset.mem_erase.mp (by rw [hrem]; simp)).1.symm
      have hsum_d0 : (G.degree v₀ - 1) + (G.degree u₁ - 1) + (G.degree u₂ - 1) = 9 := by
        have h := (quotient_block_sums hg hdeg hconn hwvc hEff hd₀).1
        rw [hCd₀_eq, h10] at h
        simp [hv₀u₁, hv₀u₂, hu12] at h
        omega
      have hQd0_ge29 : 29 ≤ Q d₀ := by
        have hq : Q d₀ = (G.degree v₀ - 1) ^ 2 + (G.degree u₁ - 1) ^ 2 + (G.degree u₂ - 1) ^ 2 := by
          simp only [Q, hCd₀_eq]
          simp [hv₀u₁, hv₀u₂, hu12, add_assoc]
        have hdu₁3 : 3 ≤ G.degree u₁ := le_trans hdeg (G.minDegree_le_degree u₁)
        have hdu₂3 : 3 ≤ G.degree u₂ := le_trans hdeg (G.minDegree_le_degree u₂)
        have hdu₁ : 1 ≤ G.degree u₁ := by omega
        have hdu₂ : 1 ≤ G.degree u₂ := by omega
        have hdv₀ : 1 ≤ G.degree v₀ := by omega
        have hsq : 57 ≤ 2 * ((G.degree v₀ - 1) ^ 2 + (G.degree u₁ - 1) ^ 2 + (G.degree u₂ - 1) ^ 2) := by
          zify [hdu₁, hdu₂, hdv₀] at hsum_d0 hv₀5 hdu₁3 hdu₂3 ⊢
          nlinarith [sq_nonneg ((G.degree u₁ : ℤ) - (G.degree u₂ : ℤ)),
            mul_nonneg (show (0 : ℤ) ≤ (G.degree v₀ : ℤ) - 5 by omega)
              (show (0 : ℤ) ≤ (G.degree v₀ : ℤ) - 3 by omega)]
        omega
      have hQd_ge27 : ∀ d ∈ D, 27 ≤ Q d := fun d hd => by
        have h := hCS_b d hd
        dsimp only [Q] at h ⊢
        rw [hall3 d hd, h10] at h
        have h81 : (10 - 1) ^ 2 = 81 := by decide
        rw [h81] at h; omega
      have hsum_ge272 : 272 ≤ ∑ d ∈ D, Q d := by
        rw [← Finset.add_sum_erase D Q hd₀]
        have hrem_ge : 9 * 27 ≤ ∑ d ∈ D.erase d₀, Q d := by
          calc 9 * 27 = (D.erase d₀).card * 27 := by rw [Finset.card_erase_of_mem hd₀, h10]
            _ = ∑ _d ∈ D.erase d₀, 27 := by simp
            _ ≤ ∑ d ∈ D.erase d₀, Q d := Finset.sum_le_sum fun d hd => hQd_ge27 d (Finset.mem_erase.mp hd).2
        omega
      rw [hQ_sum] at hsum_ge272
      have hW_eq' : (Finset.univ \ D).card = 3 * D.card := hW_eq
      rw [hW_eq', h10] at hmoore
      change 272 ≤ ∑ x ∈ Finset.univ \ D, (G.degree x - 1) ^ 2 at hsum_ge272
      have h270 : (10 - 1) * (3 * 10) = 270 := by decide
      rw [h270] at hmoore
      omega
    · -- Critical case N = 9!
      have h9 : D.card = 9 := by omega
      -- Observation: if ax (a in C_d, x in C_e, d != e) has deg(a) = 3, then deg(x) = 3 and C_e has a unique deg-5 vertex!
      have hobs : ∀ d e a x, d ∈ D → e ∈ D → d ≠ e → G.Adj d a → G.Adj e x → G.Adj a x →
          G.degree a = 3 → G.degree x = 3 ∧ ∃! v ∈ G.neighborFinset e, G.degree v = 5 := by
        intro d e a x hd he hde hda hex hax hda3
        have hD3_eq : D.filter (fun c => G.degree c = 3) = D := Finset.filter_true_of_mem hall3
        have hEa3 : (hitBlocks3 G D d a).card = 2 := by
          have : hitBlocks3 G D d a = hitBlocks G D d a := Finset.filter_true_of_mem fun c hc => hall3 c (mem_hitBlocks.mp hc).2.1
          rw [this, card_hitBlocks hg hEff hd hda, hda3]
        have he_in : e ∈ hitBlocks3 G D d a :=
          mem_hitBlocks3.mpr ⟨mem_hitBlocks.mpr ⟨hde.symm, he, x, hex, hax⟩, hall3 e he⟩
        have hrem1 : ((hitBlocks3 G D d a).erase e).card = 1 := by rw [Finset.card_erase_of_mem he_in, hEa3]
        obtain ⟨e', he'_sing⟩ := Finset.card_eq_one.mp hrem1
        have hCe_rem : ((G.neighborFinset e).erase x).card = 2 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hex),
            SimpleGraph.card_neighborFinset_eq_degree, hall3 e he]
        obtain ⟨z₁, z₂, hz12, hCe_eq⟩ := Finset.card_eq_two.mp hCe_rem
        have hz₁e : G.Adj e z₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (by rw [hCe_eq]; simp)).2
        have hz₂e : G.Adj e z₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (by rw [hCe_eq]; simp)).2
        have hz₁x : z₁ ≠ x := (Finset.mem_erase.mp (by rw [hCe_eq]; simp)).1
        have hz₂x : z₂ ≠ x := (Finset.mem_erase.mp (by rw [hCe_eq]; simp)).1
        have hex_z0 : ∃ z₀, G.Adj e z₀ ∧ z₀ ≠ x ∧ (commonBlocks3 G D d a z₀).erase e = ∅ := by
          by_contra hboth; push Not at hboth
          obtain ⟨h₁, hh₁⟩ := hboth z₁ hz₁e hz₁x
          obtain ⟨h₂, hh₂⟩ := hboth z₂ hz₂e hz₂x
          have hh₁_in : h₁ ∈ (hitBlocks3 G D d a).erase e := Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hh₁).1, mem_hitBlocks3.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₁).2).1).1,
              (Finset.mem_filter.mp (Finset.mem_erase.mp hh₁).2).2⟩⟩
          have hh₂_in : h₂ ∈ (hitBlocks3 G D d a).erase e := Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hh₂).1, mem_hitBlocks3.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₂).2).1).1,
              (Finset.mem_filter.mp (Finset.mem_erase.mp hh₂).2).2⟩⟩
          rw [he'_sing, Finset.mem_singleton] at hh₁_in hh₂_in
          obtain ⟨u₁, hu₁, hz₁u₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₁).2).1).2
          obtain ⟨u₂, hu₂, hz₂u₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hh₂).2).1).2
          rw [hh₁_in] at hu₁
          rw [hh₂_in] at hu₂
          have he'D : e' ∈ D := (mem_hitBlocks.mp (mem_hitBlocks3.mp (by
            have : e' ∈ (hitBlocks3 G D d a).erase e := by rw [he'_sing]; exact Finset.mem_singleton_self e'
            exact (Finset.mem_erase.mp this).2)).1).2.1
          have he'e : e' ≠ e := hh₁_in ▸ (Finset.mem_erase.mp hh₁).1
          exact hz12 (eff_block_unique_edge hg hEff he he'D he'e.symm hz₁e hz₂e
            ((G.mem_neighborFinset _ _).mp hu₁) ((G.mem_neighborFinset _ _).mp hu₂) hz₁u₁ hz₂u₂).1
        obtain ⟨z₀, hz₀e, hz₀x, hAa_emp⟩ := hex_z0
        have hz₀_ge5 : 5 ≤ G.degree z₀ := by
          have := (empty_Aa_star_lower_bound hg hdeg hwvc hEff hd he hde hda hex hax hz₀e hz₀x hAa_emp).2.2
          rw [hall3 d hd] at this; omega
        have hsum_e : (G.degree x - 1) + (G.degree z₁ - 1) + (G.degree z₂ - 1) = 8 := by
          have h := (quotient_block_sums hg hdeg hconn hwvc hEff he).1
          have hCe_full : G.neighborFinset e = {x, z₁, z₂} := by
            rw [← Finset.insert_erase ((G.mem_neighborFinset _ _).mpr hex), hCe_eq]
          rw [hCe_full, h9] at h
          simp [hz₁x.symm, hz₂x.symm, hz12] at h
          omega
        have hdx3 := le_trans hdeg (G.minDegree_le_degree x)
        have hdz1 := le_trans hdeg (G.minDegree_le_degree z₁)
        have hdz2 := le_trans hdeg (G.minDegree_le_degree z₂)
        have hz₀_in : z₀ ∈ ({z₁, z₂} : Finset V) := by
          rw [← hCe_eq]; exact Finset.mem_erase.mpr ⟨hz₀x, (G.mem_neighborFinset _ _).mpr hz₀e⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀_in
        have hCe_full : G.neighborFinset e = {x, z₁, z₂} := by
          rw [← Finset.insert_erase ((G.mem_neighborFinset _ _).mpr hex), hCe_eq]
        rcases hz₀_in with rfl | rfl
        · refine ⟨by omega, z₀, ⟨(G.mem_neighborFinset _ _).mpr hz₀e, by omega⟩, ?_⟩
          intro y ⟨hy, hy5⟩; rw [hCe_full] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · omega
          · rfl
          · omega
        · refine ⟨by omega, z₀, ⟨(G.mem_neighborFinset _ _).mpr hz₀e, by omega⟩, ?_⟩
          intro y ⟨hy, hy5⟩; rw [hCe_full] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · omega
          · omega
          · rfl
      -- Every block C_d contains a unique degree-5 vertex!
      have hex_v5 : ∀ d ∈ D, ∃! v ∈ G.neighborFinset d, G.degree v = 5 := by
        intro d hd
        have hex_a3 : ∃ a ∈ G.neighborFinset d, G.degree a = 3 := by
          by_contra hall; push Not at hall
          have hsum := (quotient_block_sums hg hdeg hconn hwvc hEff hd).1
          have hge9 : 9 ≤ ∑ u ∈ G.neighborFinset d, (G.degree u - 1) := by
            calc 9 = (G.neighborFinset d).card * 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hall3 d hd]
              _ = ∑ _u ∈ G.neighborFinset d, 3 := by simp
              _ ≤ ∑ u ∈ G.neighborFinset d, (G.degree u - 1) := Finset.sum_le_sum fun u hu => by
                  have h3 := le_trans hdeg (G.minDegree_le_degree u)
                  have hne := hall u hu; omega
          omega
        obtain ⟨a, ha, ha3⟩ := hex_a3
        have hda : G.Adj d a := (G.mem_neighborFinset _ _).mp ha
        have hEa : 2 ≤ (hitBlocks G D d a).card := by rw [card_hitBlocks hg hEff hd hda, ha3]
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (hitBlocks G D d a).card)
        obtain ⟨hed, heD, x, hex, hax⟩ := mem_hitBlocks.mp he
        have hx3 : G.degree x = 3 := (hobs d e a x hd heD hed.symm hda hex hax ha3).1
        exact (hobs e d x a heD hd hed hex hda hax.symm hx3).2
      let V5 := W.filter (fun v => G.degree v = 5)
      have hV5_card : V5.card = 9 := by
        choose f hf_mem hf_uniq using hex_v5
        have heq : D.attach.image (fun d => f d.1 d.2) = V5 := by
          ext v
          constructor
          · intro hv; rcases Finset.mem_image.mp hv with ⟨⟨d, hd⟩, _, rfl⟩
            have hfm := hf_mem d hd
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              eff_block_not_mem hEff hd ((G.mem_neighborFinset _ _).mp hfm.1)⟩, hfm.2⟩
          · intro hv
            rw [Finset.mem_filter] at hv
            obtain ⟨d, hd, hdv⟩ := eff_exists_center hEff (Finset.mem_sdiff.mp hv.1).2
            have heqf : v = f d hd := hf_uniq d hd v ⟨(G.mem_neighborFinset _ _).mpr hdv, hv.2⟩
            exact Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, heqf.symm⟩
        rw [← heq, Finset.card_image_of_injective, Finset.card_attach, h9]
        rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq'
        dsimp only at heq'
        apply Subtype.ext
        have h1 := (G.mem_neighborFinset _ _).mp (hf_mem d₁ hd₁).1
        have h2 := (G.mem_neighborFinset _ _).mp (hf_mem d₂ hd₂).1
        exact hEff.2.2 (f d₁ hd₁) (eff_block_not_mem hEff hd₁ h1) d₁ hd₁ d₂ hd₂ h1 (by rw [heq']; exact h2)
      -- Every vertex of V5 has all 4 of its W-neighbors inside V5!
      have hV5_reg : ∀ v ∈ V5, (V5.filter (fun u => G.Adj v u)).card = 4 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hv_notD : v ∉ D := (Finset.mem_sdiff.mp hv.1).2
        obtain ⟨d, hd, hdv⟩ := eff_exists_center hEff hv_notD
        have heq : V5.filter (fun u => G.Adj v u) = (G.neighborFinset v).erase d := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, V5, W,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hu_notD, _⟩, hvu⟩; exact ⟨fun h => hu_notD (h ▸ hd), hvu⟩
          · rintro ⟨hud, hvu⟩
            have hu_notD : u ∉ D := fun huD => hud (hEff.2.2 v hv_notD u huD d hd hvu.symm hdv)
            obtain ⟨e, he, heu⟩ := eff_exists_center hEff hu_notD
            have hde : d ≠ e := fun heq => eff_block_indep hg hdv (heq ▸ heu) hvu
            -- In C_e, the unique deg-5 vertex leaves the other two vertices of degree 3!
            obtain ⟨ve, ⟨hve_mem, hve5⟩, hve_uniq⟩ := hex_v5 e he
            have hu5 : G.degree u = 5 := by
              by_contra hne5
              have hu_ne_ve : u ≠ ve := fun h => hne5 (h ▸ hve5)
              have hsum_e := (quotient_block_sums hg hdeg hconn hwvc hEff he).1
              have hCe_rem : ((G.neighborFinset e).erase ve).card = 2 := by
                rw [Finset.card_erase_of_mem hve_mem, SimpleGraph.card_neighborFinset_eq_degree, hall3 e he]
              have hu_in_rem : u ∈ (G.neighborFinset e).erase ve := Finset.mem_erase.mpr ⟨hu_ne_ve, (G.mem_neighborFinset _ _).mpr heu⟩
              obtain ⟨u', hu'_sing⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_in_rem, hCe_rem] :
                (((G.neighborFinset e).erase ve).erase u).card = 1)
              have hCe_eq : G.neighborFinset e = {ve, u, u'} := by
                rw [← Finset.insert_erase hve_mem, ← Finset.insert_erase hu_in_rem, hu'_sing]
              have hu'_ne_ve : u' ≠ ve := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hu'_sing]; simp)).2).1
              have hu'_ne_u : u' ≠ u := (Finset.mem_erase.mp (by rw [hu'_sing]; simp)).1
              rw [hCe_eq, h9] at hsum_e
              simp [hu_ne_ve.symm, hu'_ne_ve.symm, hu'_ne_u.symm, hve5] at hsum_e
              have hdu3 := le_trans hdeg (G.minDegree_le_degree u)
              have hdu'3 := le_trans hdeg (G.minDegree_le_degree u')
              have hu_eq3 : G.degree u = 3 := by omega
              have hv3 := (hobs e d u v he hd hde.symm heu hdv hvu.symm hu_eq3).1
              omega
            exact ⟨⟨hu_notD, hu5⟩, hvu⟩
        rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hdv.symm),
          SimpleGraph.card_neighborFinset_eq_degree, hv.2]
      exact no_triangle_free_4_reg_9 hg hV5_card hV5_reg

/-- Proposition 4.12 (Case t = 1): Impossible that exactly one center in D has degree >= 4. -/
lemma case_t_eq_one (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    {d₀ : V} (hd₀ : d₀ ∈ D) (hd₀4 : 4 ≤ G.degree d₀)
    (hrest3 : ∀ d ∈ D, d ≠ d₀ → G.degree d = 3) : False := by
  let D3 := D.filter (fun c => G.degree c = 3)
  let W := Finset.univ \ D
  let Q := fun d => ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2
  have hk_ge11 : 11 ≤ D3.card := deg4_center_forces_k_ge_11 hg hdeg hconn hwvc hEff hd₀ hd₀4
  have hD3_eq : D3 = D.erase d₀ := by
    ext d; simp only [D3, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hd, h3⟩; exact ⟨fun h => by subst h; omega, hd⟩
    · rintro ⟨hne, hd⟩; exact ⟨hd, hrest3 d hd hne⟩
  have hN_eq : D.card = D3.card + 1 := by
    have h := Finset.card_erase_of_mem hd₀
    rw [← hD3_eq] at h
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨d₀, hd₀⟩
    omega
  have h2deg_le : 2 * G.degree d₀ ≤ D3.card := by
    have hsum := (quotient_block_sums hg hdeg hconn hwvc hEff hd₀).2
    have hd₀_notD3 : d₀ ∉ D3 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    rw [Finset.erase_eq_of_notMem hd₀_notD3] at hsum
    calc 2 * G.degree d₀ = (G.neighborFinset d₀).card * 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
      _ = ∑ _u ∈ G.neighborFinset d₀, 2 := by simp
      _ ≤ ∑ u ∈ G.neighborFinset d₀, (hitBlocks3 G D d₀ u).card :=
          Finset.sum_le_sum fun u hu => deg3_density hg hdeg hwvc hEff hd₀ ((G.mem_neighborFinset _ _).mp hu)
      _ = D3.card := hsum
  obtain ⟨hWcard, hQ_sum, hmoore, hCS_b, _⟩ := moore_identities hg hdeg hconn hwvc hEff
  have h2W : 2 * W.card ≤ 7 * D3.card := by
    have hsumD3 : ∑ d ∈ D3, G.degree d = 3 * D3.card := by
      calc ∑ d ∈ D3, G.degree d = ∑ _d ∈ D3, 3 := Finset.sum_congr rfl fun d hd => (Finset.mem_filter.mp hd).2
        _ = 3 * D3.card := by simp [mul_comm]
    have hW_eq : W.card = G.degree d₀ + 3 * D3.card := by
      rw [hWcard, ← Finset.add_sum_erase D (fun x => G.degree x) hd₀, ← hD3_eq, hsumD3]
    omega
  have h3Q_ge : D3.card * D3.card ^ 2 ≤ 3 * ∑ d ∈ D3, Q d := by
    calc D3.card * D3.card ^ 2 = ∑ _d ∈ D3, (D.card - 1) ^ 2 := by simp [hN_eq]
      _ ≤ ∑ d ∈ D3, 3 * Q d := Finset.sum_le_sum fun d hd => by
          have h := hCS_b d (Finset.mem_filter.mp hd).1
          rw [(Finset.mem_filter.mp hd).2] at h; exact h
      _ = 3 * ∑ d ∈ D3, Q d := (Finset.mul_sum _ _ _).symm
  have hsum_le : ∑ d ∈ D3, Q d ≤ (D.card - 1) * W.card := by
    calc ∑ d ∈ D3, Q d ≤ ∑ d ∈ D, Q d := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ x ∈ W, (G.degree x - 1) ^ 2 := hQ_sum
      _ ≤ (D.card - 1) * W.card := hmoore
  have hN1 : D.card - 1 = D3.card := by omega
  rw [hN1] at hsum_le
  nlinarith

/-- Pure integer master polynomial elimination for Case t >= 2. -/
lemma case_t_ge_two_algebra (k t N S Q3 Q4 : ℕ)
    (hN_eq : N = k + t) (hk_ge11 : 11 ≤ k) (ht2 : 2 ≤ t)
    (h2S_le : 2 * S ≤ k * t)
    (hQ3_ge : k * (N - 1) ^ 2 ≤ 3 * Q3)
    (hQ_tot : Q3 + Q4 ≤ (N - 1) * (3 * k + S))
    (hsum_B : (4 * ((N : ℤ) - 1) ^ 2 * ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ))) ≤
      (((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * (Q4 : ℤ)) : False := by
  have hN1 : 1 ≤ N := by omega
  have hQ3_z : (k : ℤ) * ((N : ℤ) - 1) ^ 2 ≤ 3 * (Q3 : ℤ) := by zify [hN1] at hQ3_ge; exact hQ3_ge
  have hQtot_z : (Q3 : ℤ) + (Q4 : ℤ) ≤ ((N : ℤ) - 1) * (3 * (k : ℤ) + (S : ℤ)) := by
    zify [hN1] at hQ_tot; exact hQ_tot
  have hN_z : (N : ℤ) = (k : ℤ) + (t : ℤ) := by exact_mod_cast hN_eq
  have h2S_z : 2 * (S : ℤ) ≤ (k : ℤ) * (t : ℤ) := by exact_mod_cast h2S_le
  set Qval : ℤ := 3 * (S : ℤ) - (k : ℤ) * ((k : ℤ) + (t : ℤ) - 10)
  have h3QD4 : 3 * (Q4 : ℤ) ≤ ((N : ℤ) - 1) * Qval := by
    have hmul : 3 * (Q3 : ℤ) + 3 * (Q4 : ℤ) ≤ 3 * ((N : ℤ) - 1) * (3 * (k : ℤ) + (S : ℤ)) := by linarith
    have hid : 3 * ((N : ℤ) - 1) * (3 * (k : ℤ) + (S : ℤ)) - (k : ℤ) * ((N : ℤ) - 1) ^ 2 =
        ((N : ℤ) - 1) * Qval := by simp only [Qval, hN_z]; ring
    linarith
  have hN_pos : (0 : ℤ) < (N : ℤ) - 1 := by omega
  have hQval_nonneg : 0 ≤ Qval := by
    have hQ4_nn : (0 : ℤ) ≤ (Q4 : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hcoeff_pos : (0 : ℤ) ≤ ((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ) := by
    have : (0 : ℤ) ≤ ((N : ℤ) - 1) ^ 2 := sq_nonneg _
    linarith
  have hstep_C1 : 12 * ((N : ℤ) - 1) * ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ)) ≤
      (((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * Qval := by
    have h1 := mul_le_mul_of_nonneg_left h3QD4 hcoeff_pos
    have hmul3 : ((N : ℤ) - 1) * (12 * ((N : ℤ) - 1) * ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ))) ≤
        ((N : ℤ) - 1) * ((((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * Qval) := by
      linarith
    exact le_of_mul_le_mul_left hmul3 hN_pos
  set c_kt : ℤ := -5 * (k : ℤ) ^ 2 - 2 * (k : ℤ) * (t : ℤ) - 9 * (t : ℤ) ^ 2 + 86 * (k : ℤ) + 18 * (t : ℤ) - 9
  set C_kt : ℤ := 12 * ((k : ℤ) + (t : ℤ) - 1) * ((t : ℤ) - 1) * ((k : ℤ) * ((k : ℤ) + (t : ℤ) - 10) - 3 * (t : ℤ))
  have hMaster : 0 ≤ -8 * Qval ^ 2 + c_kt * Qval - C_kt := by
    have hid : 3 * ((((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * Qval -
        12 * ((N : ℤ) - 1) * ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ))) =
        -8 * Qval ^ 2 + c_kt * Qval - C_kt := by
      simp only [Qval, c_kt, C_kt, hN_z]; ring
    linarith
  by_cases ht6 : 6 ≤ t
  · have hk11 : (11 : ℤ) ≤ k := by exact_mod_cast hk_ge11
    have ht6' : (6 : ℤ) ≤ t := by exact_mod_cast ht6
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) - 11 := by omega
    have ht_nn : (0 : ℤ) ≤ (t : ℤ) - 6 := by omega
    have hsqk : (0 : ℤ) ≤ ((k : ℤ) - 11) ^ 2 := sq_nonneg _
    have hsqt : (0 : ℤ) ≤ ((t : ℤ) - 6) ^ 2 := sq_nonneg _
    have hkt_nn : (0 : ℤ) ≤ ((k : ℤ) - 11) * ((t : ℤ) - 6) := mul_nonneg hk_nn ht_nn
    have hc_neg : c_kt < 0 := by
      have hid : c_kt = -(5 * ((k : ℤ) - 11) ^ 2 + 2 * (((k : ℤ) - 11) * ((t : ℤ) - 6)) +
          9 * ((t : ℤ) - 6) ^ 2 + 36 * ((k : ℤ) - 11) + 112 * ((t : ℤ) - 6) + 16) := by
        simp only [c_kt]; ring
      linarith only [hid, hk_nn, ht_nn, hsqk, hsqt, hkt_nn]
    have hC_pos : 0 < C_kt := by
      have hf1 : (0 : ℤ) < 12 * ((k : ℤ) + (t : ℤ) - 1) := by omega
      have hf2 : (0 : ℤ) < (t : ℤ) - 1 := by omega
      have hf3 : (0 : ℤ) < (k : ℤ) * ((k : ℤ) + (t : ℤ) - 10) - 3 * (t : ℤ) := by
        have hid3 : (k : ℤ) * ((k : ℤ) + (t : ℤ) - 10) - 3 * (t : ℤ) =
            ((k : ℤ) - 11) ^ 2 + ((k : ℤ) - 11) * ((t : ℤ) - 6) +
            18 * ((k : ℤ) - 11) + 8 * ((t : ℤ) - 6) + 59 := by ring
        linarith only [hid3, hk_nn, ht_nn, hsqk, hkt_nn]
      simp only [C_kt]
      exact mul_pos (mul_pos hf1 hf2) hf3
    have hQ2 : 0 ≤ Qval ^ 2 := sq_nonneg _
    have hcQ : c_kt * Qval ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc_neg) hQval_nonneg
    linarith only [hMaster, hC_pos, hQ2, hcQ]
  · have h2Q_ub : 2 * Qval ≤ (k : ℤ) * ((t : ℤ) - 2 * (k : ℤ) + 20) := by
      simp only [Qval]; linarith
    have hk_le12 : k ≤ 12 := by
      have : (0 : ℤ) ≤ (k : ℤ) * ((t : ℤ) - 2 * (k : ℤ) + 20) := by linarith
      have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
      have : (0 : ℤ) ≤ (t : ℤ) - 2 * (k : ℤ) + 20 := nonneg_of_mul_nonneg_right this hk_pos
      omega
    have hdisc : c_kt ^ 2 < 32 * C_kt := by
      simp only [c_kt, C_kt]
      interval_cases k <;> interval_cases t <;> norm_num
    have hsq : 0 ≤ (16 * Qval - c_kt) ^ 2 := sq_nonneg _
    have hid : 32 * (-8 * Qval ^ 2 + c_kt * Qval - C_kt) = -(16 * Qval - c_kt) ^ 2 + (c_kt ^ 2 - 32 * C_kt) := by ring
    linarith only [hMaster, hdisc, hsq, hid]

/-- Pure integer algebra for Step B of Case t >= 2. -/
lemma case_t_ge_two_stepB_alg (r k t N S Q_d A : ℕ)
    (hr4 : 4 ≤ r) (ht2 : 2 ≤ t) (hrS : r ≤ S) (hN1 : 1 ≤ N)
    (hsum_A : (2 * r - 2) * (S - r) ≤ (k + 2 * r - 4) * (t - 1) + (2 * r - 4) * A)
    (hAMGM : 4 * A ≤ Q_d)
    (hCS_d : (N - 1) ^ 2 ≤ r * Q_d)
    (h2r_le_k : 2 * r ≤ k)
    (h2S_le : 2 * S ≤ k * t) :
    (4 * ((N : ℤ) - 1) ^ 2 * ((S : ℤ) - (r : ℤ) - (t : ℤ) + 1)) ≤
      ((((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * (Q_d : ℤ)) := by
  have h2r2 : 2 ≤ 2 * r := by omega
  have h2r4 : 4 ≤ 2 * r := by omega
  have hk2r4 : 4 ≤ k + 2 * r := by omega
  have ht1 : 1 ≤ t := by omega
  zify [h2r2, h2r4, hk2r4, ht1, hr4, ht2, hrS, hN1] at hsum_A hAMGM hCS_d h2r_le_k h2S_le ⊢
  have h1 : 4 * ((r : ℤ) - 1) * ((S : ℤ) - (r : ℤ)) ≤
      2 * ((k : ℤ) + 2 * (r : ℤ) - 4) * ((t : ℤ) - 1) + ((r : ℤ) - 2) * (Q_d : ℤ) := by
    have hmul : 2 * ((2 * (r : ℤ) - 2) * ((S : ℤ) - (r : ℤ))) ≤
        2 * (((k : ℤ) + 2 * (r : ℤ) - 4) * ((t : ℤ) - 1) + (2 * (r : ℤ) - 4) * (A : ℤ)) := by linarith
    have hmulA : ((r : ℤ) - 2) * (4 * (A : ℤ)) ≤ ((r : ℤ) - 2) * (Q_d : ℤ) :=
      mul_le_mul_of_nonneg_left hAMGM (by omega)
    linarith
  have h2 : 4 * ((r : ℤ) - 2) * ((S : ℤ) - (r : ℤ) - (t : ℤ) + 1) ≤
      ((r : ℤ) - 2) * (Q_d : ℤ) + (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ)) := by
    have hdiff : 4 * ((r : ℤ) - 1) * ((S : ℤ) - (r : ℤ)) -
        4 * ((r : ℤ) - 2) * ((S : ℤ) - (r : ℤ) - (t : ℤ) + 1) -
        2 * ((k : ℤ) + 2 * (r : ℤ) - 4) * ((t : ℤ) - 1) +
        (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ)) =
        2 * ((k : ℤ) - 2 * (r : ℤ)) := by ring
    linarith
  have hr_pos : (0 : ℤ) < (r : ℤ) * ((r : ℤ) - 2) := by nlinarith
  have hnonneg : (0 : ℤ) ≤ 2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ) := by linarith
  have hN2_nonneg : (0 : ℤ) ≤ ((N : ℤ) - 1) ^ 2 := sq_nonneg _
  have hstep1 : (r : ℤ) * ((N : ℤ) - 1) ^ 2 *
      (4 * ((r : ℤ) - 2) * ((S : ℤ) - (r : ℤ) - (t : ℤ) + 1)) ≤
      (r : ℤ) * ((N : ℤ) - 1) ^ 2 *
      (((r : ℤ) - 2) * (Q_d : ℤ) + (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ))) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (by omega) hN2_nonneg)
  have hstep1b : (r : ℤ) * ((N : ℤ) - 1) ^ 2 * (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ)) ≤
      2 * ((r : ℤ) - 2) * ((N : ℤ) - 1) ^ 2 * (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ)) := by
    have hle : (r : ℤ) ≤ 2 * ((r : ℤ) - 2) := by omega
    have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hN2_nonneg hnonneg)
    linarith
  have hstep2 : 2 * ((r : ℤ) - 2) * (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ)) * ((N : ℤ) - 1) ^ 2 ≤
      2 * ((r : ℤ) - 2) * (2 * (k : ℤ) * (t : ℤ) - 4 * (S : ℤ)) * ((r : ℤ) * (Q_d : ℤ)) :=
    mul_le_mul_of_nonneg_left hCS_d (mul_nonneg (mul_nonneg (by omega) (by omega)) hnonneg)
  have h4 : ((r : ℤ) * ((r : ℤ) - 2)) *
      (4 * ((N : ℤ) - 1) ^ 2 * ((S : ℤ) - (r : ℤ) - (t : ℤ) + 1)) ≤
      ((r : ℤ) * ((r : ℤ) - 2)) *
      ((((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * (Q_d : ℤ)) := by
    linarith
  exact le_of_mul_le_mul_left h4 hr_pos

/-- Proposition 4.13 (Case t >= 2): Impossible that at least two centers in D have degree >= 4. -/
lemma case_t_ge_two (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) (hEff : IsEfficientDom G D)
    (ht2 : 2 ≤ (D.filter (fun c => 4 ≤ G.degree c)).card) : False := by
  let D3 := D.filter (fun c => G.degree c = 3)
  let D4 := D.filter (fun c => 4 ≤ G.degree c)
  have ht_ge2 : 2 ≤ D4.card := ht2
  let k := D3.card
  let t := D4.card
  let N := D.card
  let S := ∑ d ∈ D4, G.degree d
  let W := Finset.univ \ D
  let Q := fun d => ∑ u ∈ G.neighborFinset d, (G.degree u - 1) ^ 2
  have hD_part : Disjoint D3 D4 ∧ D3 ∪ D4 = D := by
    refine ⟨Finset.disjoint_filter.mpr fun _ _ h3 h4 => by omega, ?_⟩
    ext d; simp only [D3, D4, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hd
      have h3 := le_trans hdeg (G.minDegree_le_degree d)
      by_cases h4 : 4 ≤ G.degree d
      · exact Or.inr ⟨hd, h4⟩
      · exact Or.inl ⟨hd, by omega⟩
  have hN_eq : N = k + t := by
    change D.card = D3.card + D4.card
    rw [← hD_part.2, Finset.card_union_of_disjoint hD_part.1]
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < D4.card)
  have hk_ge11 : 11 ≤ k := deg4_center_forces_k_ge_11 hg hdeg hconn hwvc hEff
    (Finset.mem_filter.mp hd₀).1 (Finset.mem_filter.mp hd₀).2
  have h2deg_le : ∀ d ∈ D4, 2 * G.degree d ≤ k := by
    intro d hd
    have hdD := (Finset.mem_filter.mp hd).1
    have hd_notD3 : d ∉ D3 := Finset.disjoint_right.mp hD_part.1 hd
    have hsum := (quotient_block_sums hg hdeg hconn hwvc hEff hdD).2
    rw [Finset.erase_eq_of_notMem hd_notD3] at hsum
    calc 2 * G.degree d = (G.neighborFinset d).card * 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
      _ = ∑ _u ∈ G.neighborFinset d, 2 := by simp
      _ ≤ ∑ u ∈ G.neighborFinset d, (hitBlocks3 G D d u).card :=
          Finset.sum_le_sum fun u hu => deg3_density hg hdeg hwvc hEff hdD ((G.mem_neighborFinset _ _).mp hu)
      _ = k := hsum
  have h2S_le : 2 * S ≤ k * t := by
    calc 2 * S = ∑ d ∈ D4, 2 * G.degree d := Finset.mul_sum _ _ _
      _ ≤ ∑ _d ∈ D4, k := Finset.sum_le_sum h2deg_le
      _ = k * t := by simp [t, mul_comm]
  obtain ⟨hWcard, hQ_sum, hmoore, hCS_b, _⟩ := moore_identities hg hdeg hconn hwvc hEff
  have hW_eq : W.card = 3 * k + S := by
    have hsumD3 : ∑ d ∈ D3, G.degree d = 3 * k := by
      calc ∑ d ∈ D3, G.degree d = ∑ _d ∈ D3, 3 := Finset.sum_congr rfl fun d hd => (Finset.mem_filter.mp hd).2
        _ = 3 * k := by simp [k, mul_comm]
    rw [hWcard, ← hD_part.2, Finset.sum_union hD_part.1, hsumD3]
  -- Step A: Pairwise degree inequality on D4
  have hStepA : ∀ d ∈ D4, ∀ e ∈ D4, d ≠ e → ∀ a x, G.Adj d a → G.Adj e x → G.Adj a x →
      (2 * G.degree d - 2) * G.degree e ≤ k + (2 * G.degree d - 4) * ((hitBlocks3 G D d a).card + 1) := by
    intro d hd e he hde a x hda hex hax
    have hdD := (Finset.mem_filter.mp hd).1
    have heD := (Finset.mem_filter.mp he).1
    have hr4 : 4 ≤ G.degree d := (Finset.mem_filter.mp hd).2
    have hde4 : 4 ≤ G.degree e := (Finset.mem_filter.mp he).2
    let Z := (G.neighborFinset e).erase x
    let Z1 := Z.filter (fun z => ((commonBlocks3 G D d a z).erase e).Nonempty)
    let Z0 := Z \ Z1
    have hZ1_le : Z1.card ≤ (hitBlocks3 G D d a).card := by
      have hex_f : ∀ z ∈ Z1, ∃ h ∈ hitBlocks3 G D d a, h ≠ e ∧ ∃ u, G.Adj h u ∧ G.Adj z u := by
        intro z hz
        obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hz).2
        rw [Finset.mem_erase] at hh
        have hfm := Finset.mem_filter.mp hh.2
        have hfm2 := Finset.mem_filter.mp hfm.1
        obtain ⟨u, hu, hzu⟩ := hfm2.2
        exact ⟨h, mem_hitBlocks3.mpr ⟨hfm2.1, hfm.2⟩, hh.1, u, (G.mem_neighborFinset _ _).mp hu, hzu⟩
      choose f hfB hfe hfU using hex_f
      have hsub : Z1.attach.image (fun z => f z.1 z.2) ⊆ hitBlocks3 G D d a := by
        intro h hh; rcases Finset.mem_image.mp hh with ⟨⟨z, hz⟩, _, rfl⟩; exact hfB z hz
      have hci : (Z1.attach.image (fun z => f z.1 z.2)).card = Z1.card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
        dsimp only at heq
        apply Subtype.ext
        obtain ⟨u₁, hu₁, hz₁u₁⟩ := hfU z₁ hz₁
        obtain ⟨u₂, hu₂, hz₂u₂⟩ := hfU z₂ hz₂
        have hf1D := (mem_hitBlocks.mp (mem_hitBlocks3.mp (hfB z₁ hz₁)).1).2.1
        exact (eff_block_unique_edge hg hEff heD hf1D (hfe z₁ hz₁).symm
          ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hz₁).1).2)
          ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hz₂).1).2)
          hu₁ (by rw [heq]; exact hu₂) hz₁u₁ hz₂u₂).1
      rw [← hci]; exact Finset.card_le_card hsub
    have hZ0_add : G.degree e ≤ Z0.card + (hitBlocks3 G D d a).card + 1 := by
      have hZcard : Z.card = G.degree e - 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hex), SimpleGraph.card_neighborFinset_eq_degree]
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z => ((commonBlocks3 G D d a z).erase e).Nonempty) Z)
      change Z0.card + Z1.card = Z.card at hsd
      omega
    have he_notD3 : e ∉ D3 := Finset.disjoint_right.mp hD_part.1 he
    have hsum_e : ∑ z ∈ G.neighborFinset e, (hitBlocks3 G D e z).card = k := by
      have h := (quotient_block_sums hg hdeg hconn hwvc hEff heD).2
      rw [Finset.erase_eq_of_notMem he_notD3] at h; exact h
    have hZ0_sub : Z0 ⊆ G.neighborFinset e := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
    have hZ0_bound : ∀ z ∈ Z0, 2 * G.degree d - 2 ≤ (hitBlocks3 G D e z).card := by
      intro z hz
      have hzZ := (Finset.mem_sdiff.mp hz).1
      have hz_emp : (commonBlocks3 G D d a z).erase e = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzZ, hne⟩)
      have h := (empty_Aa_star_lower_bound hg hdeg hwvc hEff hdD heD hde hda hex hax
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hzZ).2) (Finset.mem_erase.mp hzZ).1 hz_emp).2.1
      omega
    have h2d2 : 2 ≤ 2 * G.degree d := by omega
    have h2d4 : 4 ≤ 2 * G.degree d := by omega
    have hk_ge : 2 * G.degree e + (2 * G.degree d - 4) * Z0.card ≤ k := by
      have hsplit : ∑ z ∈ G.neighborFinset e, (hitBlocks3 G D e z).card =
          ∑ z ∈ Z0, (hitBlocks3 G D e z).card + ∑ z ∈ G.neighborFinset e \ Z0, (hitBlocks3 G D e z).card :=
        (Finset.sum_sdiff hZ0_sub).symm.trans (add_comm _ _)
      have h1 : (2 * G.degree d - 2) * Z0.card ≤ ∑ z ∈ Z0, (hitBlocks3 G D e z).card := by
        calc (2 * G.degree d - 2) * Z0.card = ∑ _z ∈ Z0, (2 * G.degree d - 2) := by simp [mul_comm]
          _ ≤ ∑ z ∈ Z0, (hitBlocks3 G D e z).card := Finset.sum_le_sum hZ0_bound
      have h2 : 2 * (G.neighborFinset e \ Z0).card ≤ ∑ z ∈ G.neighborFinset e \ Z0, (hitBlocks3 G D e z).card := by
        calc 2 * (G.neighborFinset e \ Z0).card = ∑ _z ∈ G.neighborFinset e \ Z0, 2 := by simp [mul_comm]
          _ ≤ ∑ z ∈ G.neighborFinset e \ Z0, (hitBlocks3 G D e z).card :=
              Finset.sum_le_sum fun z hz => deg3_density hg hdeg hwvc hEff heD
                ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz).1)
      have hcard_sd := Finset.card_sdiff_add_card_eq_card hZ0_sub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_sd
      have hle_z0 : Z0.card ≤ G.degree e := by omega
      zify [h2d2, h2d4, hr4, hde4, hle_z0] at hsum_e hsplit h1 h2 hcard_sd ⊢
      nlinarith
    zify [h2d2, h2d4, hr4, hde4] at hZ0_add hk_ge ⊢
    nlinarith
  -- Step B: Block AM-GM and fraction-free 1/r cancellation for each d in D4
  have hStepB : ∀ d ∈ D4,
      (4 * (N - 1) ^ 2 * (S - G.degree d - t + 1) : ℤ) ≤
      (((N - 1 : ℤ) ^ 2 + 4 * k * t - 8 * S) * (Q d : ℤ)) := by
    intro d hd
    have hdD := (Finset.mem_filter.mp hd).1
    have hr4 : 4 ≤ G.degree d := (Finset.mem_filter.mp hd).2
    let E4 : V → Finset V := fun a => (hitBlocks G D d a).filter (fun e => 4 ≤ G.degree e)
    have hE4_disj : Set.PairwiseDisjoint (G.neighborFinset d : Set V) E4 := fun a₁ ha₁ a₂ ha₂ hne =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hitBlocks_disjoint hg hEff hdD ((G.mem_neighborFinset _ _).mp ha₁) ((G.mem_neighborFinset _ _).mp ha₂) hne)
    have hE4_biU : (G.neighborFinset d).biUnion E4 = D4.erase d := by
      ext e
      rw [Finset.mem_biUnion, Finset.mem_erase]
      simp only [E4, D4, Finset.mem_filter, mem_hitBlocks]
      constructor
      · rintro ⟨a, _, ⟨⟨hed, heD, _⟩, he4⟩⟩; exact ⟨hed, heD, he4⟩
      · rintro ⟨hed, heD, he4⟩
        obtain ⟨a, x, hda, hex, hax⟩ := quotient_complete hg hdeg hconn hwvc hEff hdD heD hed.symm
        exact ⟨a, (G.mem_neighborFinset _ _).mpr hda, ⟨hed, heD, x, hex, hax⟩, he4⟩
    have hE_split : ∀ a ∈ G.neighborFinset d, (E4 a).card + (hitBlocks3 G D d a).card = G.degree a - 1 := by
      intro a ha
      have hdisj : Disjoint (E4 a) (hitBlocks3 G D d a) :=
        Finset.disjoint_filter.mpr fun _ _ h4 h3 => by omega
      have hunion : E4 a ∪ hitBlocks3 G D d a = hitBlocks G D d a := by
        ext e; simp only [E4, hitBlocks3, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro he
          have h3 := le_trans hdeg (G.minDegree_le_degree e)
          by_cases h4 : 4 ≤ G.degree e
          · exact Or.inl ⟨he, h4⟩
          · exact Or.inr ⟨he, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_hitBlocks hg hEff hdD ((G.mem_neighborFinset _ _).mp ha)]
    have h2d2 : 2 ≤ 2 * G.degree d := by omega
    have h2d4 : 4 ≤ 2 * G.degree d := by omega
    have hk2d4 : 4 ≤ k + 2 * G.degree d := by omega
    have ht1 : 1 ≤ t := by omega
    -- Sum Step A over e in D4.erase d
    have hsum_A : (2 * G.degree d - 2) * (S - G.degree d) ≤
        (k + 2 * G.degree d - 4) * (t - 1) + (2 * G.degree d - 4) * ∑ a ∈ G.neighborFinset d, (E4 a).card * (hitBlocks3 G D d a).card := by
      have hS_er : ∑ e ∈ D4.erase d, G.degree e = S - G.degree d := by
        have h := Finset.add_sum_erase D4 (fun x => G.degree x) hd; omega
      have ht_er : (D4.erase d).card = t - 1 := Finset.card_erase_of_mem hd
      have hsum_biU : ∑ e ∈ D4.erase d, (2 * G.degree d - 2) * G.degree e ≤
          ∑ a ∈ G.neighborFinset d, ∑ _e ∈ E4 a, (k + (2 * G.degree d - 4) * ((hitBlocks3 G D d a).card + 1)) := by
        rw [← hE4_biU, Finset.sum_biUnion hE4_disj]
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun e he => ?_
        have hem := Finset.mem_filter.mp he
        obtain ⟨hed, heD, x, hex, hax⟩ := mem_hitBlocks.mp hem.1
        exact hStepA d hd e (Finset.mem_filter.mpr ⟨heD, hem.2⟩) hed.symm a x
          ((G.mem_neighborFinset _ _).mp ha) hex hax
      rw [← Finset.mul_sum, hS_er] at hsum_biU
      have hrhs_eq : ∑ a ∈ G.neighborFinset d, ∑ _e ∈ E4 a, (k + (2 * G.degree d - 4) * ((hitBlocks3 G D d a).card + 1)) =
          (k + 2 * G.degree d - 4) * (t - 1) + (2 * G.degree d - 4) * ∑ a ∈ G.neighborFinset d, (E4 a).card * (hitBlocks3 G D d a).card := by
        have hsum_E4 : ∑ a ∈ G.neighborFinset d, (E4 a).card = t - 1 := by
          rw [← Finset.card_biUnion hE4_disj, hE4_biU, ht_er]
        have hstep1 : ∀ a ∈ G.neighborFinset d,
            ∑ _e ∈ E4 a, (k + (2 * G.degree d - 4) * ((hitBlocks3 G D d a).card + 1)) =
            (k + 2 * G.degree d - 4) * (E4 a).card + (2 * G.degree d - 4) * ((E4 a).card * (hitBlocks3 G D d a).card) := by
          intro a _
          rw [Finset.sum_const, smul_eq_mul]
          zify [h2d4, hk2d4]; ring
        rw [Finset.sum_congr rfl hstep1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_E4]
      rw [hrhs_eq] at hsum_biU
      exact hsum_biU
    have hAMGM : 4 * ∑ a ∈ G.neighborFinset d, (E4 a).card * (hitBlocks3 G D d a).card ≤ Q d := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have h := hE_split a ha
      rw [← h]
      zify
      nlinarith [sq_nonneg (((E4 a).card : ℤ) - ((hitBlocks3 G D d a).card : ℤ))]
    have hCS_d := hCS_b d hdD
    have h2r_le_k := h2deg_le d hd
    have hdeg_le_S : G.degree d ≤ S := Finset.single_le_sum (f := fun x => G.degree x) (fun _ _ => Nat.zero_le _) hd
    have hN_ge1 : 1 ≤ N := by omega
    exact case_t_ge_two_stepB_alg (G.degree d) k t N S (Q d)
      (∑ a ∈ G.neighborFinset d, (E4 a).card * (hitBlocks3 G D d a).card)
      hr4 ht_ge2 hdeg_le_S hN_ge1 hsum_A hAMGM hCS_d h2r_le_k h2S_le
  -- Step C: Global sum and Master Polynomial contradiction via standalone algebra lemma
  have hsum_B : (4 * ((N : ℤ) - 1) ^ 2 * ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ))) ≤
      (((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * ((∑ d ∈ D4, Q d : ℕ) : ℤ) := by
    have hsum := Finset.sum_le_sum hStepB
    have hrhs : ∑ d ∈ D4, (((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * (Q d : ℤ) =
        (((N : ℤ) - 1) ^ 2 + 4 * (k : ℤ) * (t : ℤ) - 8 * (S : ℤ)) * ((∑ d ∈ D4, Q d : ℕ) : ℤ) := by
      rw [← Finset.mul_sum]; congr 1; exact (Nat.cast_sum _ _).symm
    have hlhs : ∑ d ∈ D4, (4 * ((N : ℤ) - 1) ^ 2 * ((S : ℤ) - (G.degree d : ℤ) - (t : ℤ) + 1)) =
        4 * ((N : ℤ) - 1) ^ 2 * ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ)) := by
      rw [← Finset.mul_sum]
      have hinner : ∑ d ∈ D4, ((S : ℤ) - (G.degree d : ℤ) - (t : ℤ) + 1) = ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ)) := by
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul]
        have hS_cast : (∑ d ∈ D4, (G.degree d : ℤ)) = (S : ℤ) := by simp [S]
        rw [hS_cast]
        change (t : ℤ) * (S : ℤ) + -(S : ℤ) + -((t : ℤ) * (t : ℤ)) + (t : ℤ) * 1 = _
        ring
      rw [hinner]; ring
    rw [hlhs, hrhs] at hsum
    exact hsum
  have hQ3_ge : k * (N - 1) ^ 2 ≤ 3 * ∑ d ∈ D3, Q d := by
    calc k * (N - 1) ^ 2 = ∑ _d ∈ D3, (N - 1) ^ 2 := by simp [k]
      _ ≤ ∑ d ∈ D3, 3 * Q d := Finset.sum_le_sum fun d hd => by
          have h := hCS_b d (Finset.mem_filter.mp hd).1
          rw [(Finset.mem_filter.mp hd).2] at h; exact h
      _ = 3 * ∑ d ∈ D3, Q d := (Finset.mul_sum _ _ _).symm
  have hQ_tot : ∑ d ∈ D3, Q d + ∑ d ∈ D4, Q d ≤ (N - 1) * (3 * k + S) := by
    rw [← Finset.sum_union hD_part.1, hD_part.2, hQ_sum, ← hW_eq]
    exact hmoore
  exact case_t_ge_two_algebra k t N S (∑ d ∈ D3, Q d) (∑ d ∈ D4, Q d)
    hN_eq hk_ge11 ht_ge2 h2S_le hQ3_ge hQ_tot hsum_B

/-- Theorem 1.3 (Quintero 2026): No finite connected well-ve-covered graph with
    delta >= 3 and girth >= 7 admits an efficient dominating set. -/
theorem no_efficientDom (hg : (7 : ℕ∞) ≤ G.egirth) (hdeg : 3 ≤ G.minDegree)
    (hconn : G.Connected) (hwvc : IsWellVeCovered G) :
    ¬ ∃ D : Finset V, IsEfficientDom G D := by
  rintro ⟨D, hEff⟩
  have hDne : D.Nonempty := by
    obtain ⟨v0⟩ := hconn.nonempty
    by_cases hv0 : v0 ∈ D
    · exact ⟨v0, hv0⟩
    · obtain ⟨d, hd, _⟩ := eff_exists_center hEff hv0
      exact ⟨d, hd⟩
  let D4 := D.filter (fun c => 4 ≤ G.degree c)
  by_cases ht0 : D4.card = 0
  · rw [Finset.card_eq_zero] at ht0
    apply case_t_eq_zero hg hdeg hconn hwvc hEff hDne
    intro d hd
    have hd3 := le_trans hdeg (G.minDegree_le_degree d)
    have hnot4 : d ∉ D4 := by rw [ht0]; exact Finset.notMem_empty _
    have hlt4 : G.degree d < 4 := by
      by_contra hge; exact hnot4 (Finset.mem_filter.mpr ⟨hd, by omega⟩)
    omega
  · by_cases ht1 : D4.card = 1
    · obtain ⟨d₀, hd₀_sing⟩ := Finset.card_eq_one.mp ht1
      have hd₀_mem : d₀ ∈ D4 := by rw [hd₀_sing]; exact Finset.mem_singleton_self d₀
      apply case_t_eq_one hg hdeg hconn hwvc hEff (Finset.mem_filter.mp hd₀_mem).1 (Finset.mem_filter.mp hd₀_mem).2
      intro d hd hne
      have hd3 := le_trans hdeg (G.minDegree_le_degree d)
      have hnot4 : d ∉ D4 := by rw [hd₀_sing, Finset.mem_singleton]; exact hne
      have hlt4 : G.degree d < 4 := by
        by_contra hge; exact hnot4 (Finset.mem_filter.mpr ⟨hd, by omega⟩)
      omega
    · have ht_ge2 : 2 ≤ (D.filter (fun c => 4 ≤ G.degree c)).card := by
        change 2 ≤ D4.card; omega
      exact case_t_ge_two hg hdeg hconn hwvc hEff ht_ge2

end EffDomProof

end EffDom

end OMA.WellVeCoveredGirthSeven

theorem OMA.solution : type_of% @OMA.S_well_ve_covered_girth_seven.main := by
  intro V _ G _ hconn hdeg hg hwvc
  classical
  have hg7 : (7 : ℕ∞) ≤ G.egirth := le_of_eq hg.symm
  exact OMA.WellVeCoveredGirthSeven.EffDom.no_efficientDom hg7 hdeg hconn hwvc
    (OMA.WellVeCoveredGirthSeven.exists_efficientDom hg7 hdeg hwvc)
