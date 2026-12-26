import OMAReductions.R_mo_153208_R1_H2_R1_H2_R1

/-!
# Proof of `mo-153208.R1.H2.R1.H2.R1.H2`

We prove that two irregular graphs `G, G'` on `n ≥ 5` vertices with `m ≥ 4` edges,
equal edge-deleted set-decks, and degree-class vertex covers `d, d'` cannot have
distinct cumulative degree sequences.

1. Deleting an edge `{a, b}` changes the cumulative degree sequence `c(k) = #{v | k ≤ deg v}`
   by exactly `-1_{k = deg a} - 1_{k = deg b}`.
2. Thus `Δ(k) = c_{G'}(k) - c_G(k) = 1_{k = d'} + 1_{k = y} - 1_{k = d} - 1_{k = x}`.
3. If `Δ ≠ 1_{· = d'} - 1_{· = d}`, both graphs are mono-type (`{d, x}` and `{d', y}`),
   ruled out by elementary divisibility on `m ≥ 4`.
4. Otherwise `Δ = 1_{· = d'} - 1_{· = d}` with `d ≠ d'` (WLOG `d' < d`). Degree-sum bounds
   force `d' = d - 1` and max degree `≤ d`. Since `G'` has no `{d, d}` edge, `G` must have a
   `{d, d}` edge `{u₀, v₀}` forming a 2-vertex cover of `G`. This forces `m = 2d - 1`, `d = 3`,
   `G` = bull, `G'` = pan, where `G' - {x, y₁}` contains a triangle plus a disjoint edge,
   impossible in a graph with a 2-vertex cover.
-/

namespace OMA.P_mo_153208_R1_H2_R1_H2_R1_H2

open OMA.S_mo_153208 SimpleGraph Finset MO153208Draft
open scoped Classical BigOperators

private noncomputable def cum {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (univ.filter fun v => k ≤ G.degree v).card

private noncomputable def degCnt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (univ.filter fun v => G.degree v = k).card

private lemma cum_eq_add_degCnt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    cum G k = cum G (k + 1) + degCnt G k := by
  unfold cum degCnt
  have hpart : (univ.filter fun v => k ≤ G.degree v) =
      (univ.filter fun v => k + 1 ≤ G.degree v) ∪ (univ.filter fun v => G.degree v = k) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  have hdisj : Disjoint (univ.filter fun v => k + 1 ≤ G.degree v)
      (univ.filter fun v => G.degree v = k) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega
  rw [hpart, card_union_of_disjoint hdisj]

private lemma degCnt_int {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (degCnt G k : ℤ) = (cum G k : ℤ) - (cum G (k + 1) : ℤ) := by
  have h := cum_eq_add_degCnt G k
  omega

private lemma cum_zero_of_gt {n : ℕ} (G : SimpleGraph (Fin n)) {M k : ℕ}
    (hmax : ∀ v, G.degree v ≤ M) (hk : M < k) : cum G k = 0 := by
  unfold cum
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _
  have := hmax v
  omega

private lemma cum_deleteEdge {n : ℕ} (G : SimpleGraph (Fin n))
    {a b : Fin n} (hab : G.Adj a b) (k : ℕ) :
    cum (G.deleteEdges {s(a, b)}) k +
      (if G.degree a = k then 1 else 0) + (if G.degree b = k then 1 else 0) = cum G k := by
  have hda_pos : 1 ≤ G.degree a := by
    have := card_pos.mpr ⟨b, (mem_neighborFinset _ _ _).mpr hab⟩
    rwa [card_neighborFinset_eq_degree] at this
  have hdb_pos : 1 ≤ G.degree b := by
    have := card_pos.mpr ⟨a, (mem_neighborFinset _ _ _).mpr hab.symm⟩
    rwa [card_neighborFinset_eq_degree] at this
  have hsub : (univ.filter fun v => k ≤ (G.deleteEdges {s(a, b)}).degree v) ⊆
      (univ.filter fun v => k ≤ G.degree v) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact hv.trans (SimpleGraph.degree_le_of_le (G.deleteEdges_le _))
  have hdiff : (univ.filter fun v => k ≤ G.degree v) \
      (univ.filter fun v => k ≤ (G.deleteEdges {s(a, b)}).degree v) =
      (if G.degree a = k then ({a} : Finset (Fin n)) else ∅) ∪
      (if G.degree b = k then ({b} : Finset (Fin n)) else ∅) := by
    ext v
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_union]
    rw [deleteDegree G hab v]
    by_cases hva : v = a
    · rw [hva]
      simp only [true_or, ↓reduceIte]
      have hne : a ≠ b := hab.ne
      constructor
      · intro ⟨h1, h2⟩
        left
        rw [if_pos (by omega)]
        exact mem_singleton_self a
      · rintro (h | h)
        · split_ifs at h with ha
          · omega
          · exact absurd h (notMem_empty _)
        · split_ifs at h with hb
          · exact absurd (mem_singleton.mp h) hne
          · exact absurd h (notMem_empty _)
    · by_cases hvb : v = b
      · rw [hvb]
        simp only [or_true, ↓reduceIte]
        have hne : b ≠ a := hab.ne'
        constructor
        · intro ⟨h1, h2⟩
          right
          rw [if_pos (by omega)]
          exact mem_singleton_self b
        · rintro (h | h)
          · split_ifs at h with ha
            · exact absurd (mem_singleton.mp h) hne
            · exact absurd h (notMem_empty _)
          · split_ifs at h with hb
            · omega
            · exact absurd h (notMem_empty _)
      · simp only [hva, hvb, or_self, ↓reduceIte, Nat.sub_zero, and_not_self, false_iff]
        rintro (h | h)
        · split_ifs at h
          · exact hva (mem_singleton.mp h)
          · exact notMem_empty _ h
        · split_ifs at h
          · exact hvb (mem_singleton.mp h)
          · exact notMem_empty _ h
  have hcard_diff : ((univ.filter fun v => k ≤ G.degree v) \
      (univ.filter fun v => k ≤ (G.deleteEdges {s(a, b)}).degree v)).card =
      (if G.degree a = k then 1 else 0) + (if G.degree b = k then 1 else 0) := by
    rw [hdiff]
    have hdisj : Disjoint (if G.degree a = k then ({a} : Finset (Fin n)) else ∅)
        (if G.degree b = k then ({b} : Finset (Fin n)) else ∅) := by
      split_ifs
      · exact disjoint_singleton.mpr hab.ne
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    rw [card_union_of_disjoint hdisj]
    split_ifs <;> simp
  have hadd := card_sdiff_add_card_eq_card hsub
  rw [hcard_diff] at hadd
  have hS1 : cum (G.deleteEdges {s(a, b)}) k =
      (univ.filter fun v => k ≤ (G.deleteEdges {s(a, b)}).degree v).card := by
    unfold cum; congr!
  have hS2 : cum G k = (univ.filter fun v => k ≤ G.degree v).card := rfl
  omega

/-- Every edge-deleted card of `G` is isomorphic to an edge-deleted card of `G'`. -/
private lemma card_iso_deleteEdge {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (heq : G'.edgeSet.ncard = G.edgeSet.ncard)
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard → (Sub F G ↔ Sub F G'))
    {a b : Fin n} (hab : G.Adj a b) :
    ∃ a' b' : Fin n, G'.Adj a' b' ∧
      Nonempty (G.deleteEdges {s(a, b)} ≃g G'.deleteEdges {s(a', b')}) := by
  let F := G.deleteEdges {s(a, b)}
  have hF : F.edgeSet.ncard + 1 = G.edgeSet.ncard := deleteCard G hab
  have hsub : Sub F G := ⟨Hom.ofLE (G.deleteEdges_le _), fun _ _ h => h⟩
  obtain ⟨p, hp⟩ := subRealize ((hdeck F hF).mp hsub)
  let Q := G'.comap p
  have hQcard : Q.edgeFinset.card = G'.edgeFinset.card := by
    refine card_bij (fun e _ => e.map p) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : Q.Adj u v := Q.mem_edgeSet.mp (mem_edgeFinset.mp he)
        exact mem_edgeFinset.mpr (G'.mem_edgeSet.mpr huv)
    · intro e₁ _ e₂ _ he
      exact Sym2.map.injective p.injective he
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : G'.Adj u v := G'.mem_edgeSet.mp (mem_edgeFinset.mp he)
        refine ⟨s(p.symm u, p.symm v), ?_, ?_⟩
        · exact mem_edgeFinset.mpr (Q.mem_edgeSet.mpr (by simpa [Q] using huv))
        · simp
  have hFcard : F.edgeFinset.card + 1 = Q.edgeFinset.card := by
    have hFn : F.edgeSet.ncard = F.edgeFinset.card := by convert ncardEdges F
    have hGn : G'.edgeSet.ncard = G'.edgeFinset.card := ncardEdges G'
    omega
  have hsubE : F.edgeFinset ⊆ Q.edgeFinset := edgeFinset_mono hp
  have hsdiff : (Q.edgeFinset \ F.edgeFinset).card = 1 := by
    have := card_sdiff_add_card_eq_card hsubE
    omega
  obtain ⟨e, he⟩ := card_eq_one.mp hsdiff
  have he_mem : e ∈ Q.edgeFinset \ F.edgeFinset := by rw [he]; exact mem_singleton_self e
  have hex : ∃ x y, e = s(x, y) := by
    induction e using Sym2.inductionOn with | _ x y => exact ⟨x, y, rfl⟩
  obtain ⟨x, y, rfl⟩ := hex
  have hQxy : Q.Adj x y := Q.mem_edgeSet.mp (mem_edgeFinset.mp (mem_sdiff.mp he_mem).1)
  have hFeq : F = Q.deleteEdges {s(x, y)} := by
    apply edgeFinset_inj.mp
    ext z
    simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hz
      refine ⟨mem_edgeFinset.mp (hsubE (mem_edgeFinset.mpr hz)), ?_⟩
      intro hze
      subst hze
      exact (mem_sdiff.mp he_mem).2 (mem_edgeFinset.mpr hz)
    · rintro ⟨hzQ, hzne⟩
      by_contra hzF
      have : z ∈ Q.edgeFinset \ F.edgeFinset :=
        mem_sdiff.mpr ⟨mem_edgeFinset.mpr hzQ, fun h => hzF (mem_edgeFinset.mp h)⟩
      rw [he, mem_singleton] at this
      exact hzne this
  refine ⟨p x, p y, hQxy, ⟨?_⟩⟩
  change F ≃g G'.deleteEdges {s(p x, p y)}
  rw [hFeq]
  exact {
    toEquiv := p
    map_rel_iff' := by
      intro u v
      simp only [deleteEdges_adj, Set.mem_singleton_iff, Q, comap_adj]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        intro heq_s
        apply h2
        have hmap : s(u, v).map p = s(x, y).map p := congrArg (Sym2.map p) heq_s
        simpa using hmap
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        intro heq_s
        apply h2
        have hmap : s(u, v).map p = s(x, y).map p := by simpa using heq_s
        exact Sym2.map.injective p.injective hmap
  }

/-- Matching cumulative degree difference from a single edge of `G`. -/
private lemma delta_of_edge {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (heq : G'.edgeSet.ncard = G.edgeSet.ncard)
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard → (Sub F G ↔ Sub F G'))
    {a b : Fin n} (hab : G.Adj a b) :
    ∃ a' b' : Fin n, G'.Adj a' b' ∧ ∀ k : ℕ,
      (cum G' k : ℤ) - (cum G k : ℤ) =
        (if G'.degree a' = k then 1 else 0) + (if G'.degree b' = k then 1 else 0) -
        (if G.degree a = k then 1 else 0) - (if G.degree b = k then 1 else 0) := by
  obtain ⟨a', b', hab', ⟨iso⟩⟩ := card_iso_deleteEdge heq hdeck hab
  refine ⟨a', b', hab', fun k => ?_⟩
  have hiso : cum (G.deleteEdges {s(a, b)}) k = cum (G'.deleteEdges {s(a', b')}) k :=
    cumulativeIso iso k
  have h1 := cum_deleteEdge G hab k
  have h2 := cum_deleteEdge G' hab' k
  split_ifs at h1 h2 ⊢ <;> omega

/-- Degree-sum identity for a mono-type graph where every edge has endpoints of degrees `{a, b}`. -/
private lemma mono_type_counts {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ)
    (hmono : ∀ u v, G.Adj u v → (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a)) :
    (∀ k, 1 ≤ k → k ≠ a → k ≠ b → degCnt G k = 0) ∧
    (a = b → degCnt G a * a = 2 * G.edgeFinset.card ∧
      (0 < G.edgeFinset.card → a + 1 ≤ degCnt G a)) ∧
    (a ≠ b → degCnt G a * a = G.edgeFinset.card ∧ degCnt G b * b = G.edgeFinset.card ∧
      (0 < G.edgeFinset.card → a ≤ degCnt G b ∧ b ≤ degCnt G a)) := by
  have hzero : ∀ k, 1 ≤ k → k ≠ a → k ≠ b → degCnt G k = 0 := by
    intro k hk hka hkb
    unfold degCnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v _ hv
    have hpos : 0 < (G.neighborFinset v).card := by rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hvw : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
    rcases hmono v w hvw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  refine ⟨hzero, ?_, ?_⟩
  · rintro rfl
    have hsum : ∑ v : Fin n, G.degree v = degCnt G a * a := by
      have hfilt : ∑ v : Fin n, G.degree v =
          ∑ v ∈ univ.filter (fun v => G.degree v = a), G.degree v := by
        symm
        refine sum_subset (filter_subset _ _) fun v _ hnv => ?_
        rw [mem_filter] at hnv
        by_contra hne
        have h0 := hzero (G.degree v) (by omega) (fun h => hnv ⟨mem_univ _, h⟩) (fun h => hnv ⟨mem_univ _, h⟩)
        have hmem : v ∈ univ.filter (fun w => G.degree w = G.degree v) := mem_filter.mpr ⟨mem_univ _, rfl⟩
        have hpos : 0 < degCnt G (G.degree v) := card_pos.mpr ⟨v, hmem⟩
        omega
      rw [hfilt, sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul]
      rfl
    refine ⟨by rw [← hsum, G.sum_degrees_eq_twice_card_edges], fun hm => ?_⟩
    obtain ⟨u, v, huv⟩ := edgeExists G hm
    have hu : G.degree u = a := by rcases hmono u v huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
    have hsub : insert u (G.neighborFinset u) ⊆ univ.filter (fun w => G.degree w = a) := by
      intro w hw
      rw [mem_insert] at hw
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hw with rfl | hw
      · exact hu
      · have huw : G.Adj u w := (mem_neighborFinset _ _ _).mp hw
        rcases hmono u w huw with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simp [mem_neighborFinset]), card_neighborFinset_eq_degree, hu] at hcard
    exact hcard
  · intro hab
    have hcount (x y : ℕ) (hxy : x ≠ y)
        (hxy_mono : ∀ u v, G.Adj u v → (G.degree u = x ∧ G.degree v = y) ∨ (G.degree u = y ∧ G.degree v = x)) :
        degCnt G x * x = G.edgeFinset.card ∧ (0 < G.edgeFinset.card → y ≤ degCnt G x) := by
      have hbi : G.edgeFinset.card =
          ∑ v ∈ univ.filter (fun v => G.degree v = x), (G.incidenceFinset v).card := by
        have hdisj : (univ.filter (fun v => G.degree v = x) : Set (Fin n)).PairwiseDisjoint
            (fun v => G.incidenceFinset v) := by
          intro u hu v hv huv
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e heu hev
          have hex : ∃ p q, e = s(p, q) := by
            induction e using Sym2.inductionOn with | _ p q => exact ⟨p, q, rfl⟩
          obtain ⟨p, q, rfl⟩ := hex
          rw [mem_incidenceFinset] at heu hev
          have hpq : G.Adj p q := G.mem_edgeSet.mp heu.1
          have hup : u = p ∨ u = q := by simpa using heu.2
          have hvp : v = p ∨ v = q := by simpa using hev.2
          have hdu : G.degree u = x := (mem_filter.mp hu).2
          have hdv : G.degree v = x := (mem_filter.mp hv).2
          rcases hup with rfl | rfl <;> rcases hvp with rfl | rfl
          · exact huv rfl
          · rcases hxy_mono u v hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · rcases hxy_mono v u hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · exact huv rfl
        have hbiU : G.edgeFinset =
            (univ.filter (fun v => G.degree v = x)).biUnion (fun v => G.incidenceFinset v) := by
          ext e
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_incidenceFinset]
          constructor
          · intro he
            have hex : ∃ p q, e = s(p, q) := by
              induction e using Sym2.inductionOn with | _ p q => exact ⟨p, q, rfl⟩
            obtain ⟨p, q, rfl⟩ := hex
            have hpq : G.Adj p q := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
            rcases hxy_mono p q hpq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨p, h1, mem_edgeFinset.mp he, by simp⟩
            · exact ⟨q, h2, mem_edgeFinset.mp he, by simp⟩
          · rintro ⟨_, _, he, _⟩
            exact mem_edgeFinset.mpr he
        rw [hbiU, card_biUnion hdisj]
      have heq_m : degCnt G x * x = G.edgeFinset.card := by
        rw [hbi]
        have : ∀ v ∈ univ.filter (fun v => G.degree v = x), (G.incidenceFinset v).card = x := by
          intro v hv
          rw [card_incidenceFinset_eq_degree]
          exact (mem_filter.mp hv).2
        rw [sum_congr rfl this, sum_const, smul_eq_mul]
        rfl
      refine ⟨heq_m, fun hm => ?_⟩
      obtain ⟨u, v, huv⟩ := edgeExists G hm
      have hex_y : ∃ w, G.degree w = y := by
        rcases hxy_mono u v huv with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨v, h2⟩
        · exact ⟨u, h1⟩
      obtain ⟨w, hw⟩ := hex_y
      have hsub : G.neighborFinset w ⊆ univ.filter (fun z => G.degree z = x) := by
        intro z hz
        have hwz : G.Adj w z := (mem_neighborFinset _ _ _).mp hz
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases hxy_mono w z hwz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hcard := card_le_card hsub
      rw [card_neighborFinset_eq_degree, hw] at hcard
      exact hcard
    obtain ⟨h1, h2⟩ := hcount a b hab hmono
    obtain ⟨h3, h4⟩ := hcount b a hab.symm (fun u v huv => (hmono u v huv).symm)
    exact ⟨h1, h3, fun hm => ⟨h4 hm, h2 hm⟩⟩

/-- Cumulative degree sequence of a mono-type `{a, b}` graph with `a ≥ b ≥ 1`. -/
private lemma cum_mono_type {n : ℕ} (G : SimpleGraph (Fin n)) {a b : ℕ}
    (hb : 1 ≤ b) (hba : b ≤ a)
    (hmono : ∀ u v, G.Adj u v → (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a)) :
    (∀ k, a < k → cum G k = 0) ∧
    (∀ k, b < k → k ≤ a → cum G k = degCnt G a) ∧
    (a ≠ b → ∀ k, 1 ≤ k → k ≤ b → cum G k = degCnt G a + degCnt G b) ∧
    (a = b → ∀ k, 1 ≤ k → k ≤ a → cum G k = degCnt G a) := by
  have hzero := (mono_type_counts G a b hmono).1
  have hmax : ∀ v, G.degree v ≤ a := by
    intro v
    by_contra! hgt
    have h0 := hzero (G.degree v) (by omega) (by omega) (by omega)
    have hpos : 0 < degCnt G (G.degree v) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    omega
  have hgt_zero : ∀ k, a < k → cum G k = 0 := fun k hk => cum_zero_of_gt G hmax hk
  have hmid : ∀ k, b < k → k ≤ a → cum G k = degCnt G a := by
    intro k hbk hka
    have hd : ∀ j, k ≤ j → j < a → cum G j = cum G (j + 1) := by
      intro j hkj hja
      rw [cum_eq_add_degCnt G j, hzero j (by omega) (by omega) (by omega), add_zero]
    have hstep : ∀ d, k + d ≤ a → cum G k = cum G (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        rw [ih (by omega), hd (k + d) (by omega) (by omega)]
        rfl
    have hEq := hstep (a - k) (by omega)
    rw [Nat.add_sub_cancel' hka] at hEq
    rw [hEq, cum_eq_add_degCnt G a, hgt_zero (a + 1) (by omega), zero_add]
  refine ⟨hgt_zero, hmid, ?_, ?_⟩
  · intro hab k hk hkb
    have hd : ∀ j, k ≤ j → j < b → cum G j = cum G (j + 1) := by
      intro j hkj hjb
      rw [cum_eq_add_degCnt G j, hzero j (by omega) (by omega) (by omega), add_zero]
    have hstep : ∀ d, k + d ≤ b → cum G k = cum G (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        rw [ih (by omega), hd (k + d) (by omega) (by omega)]
        rfl
    have hEq := hstep (b - k) (by omega)
    rw [Nat.add_sub_cancel' hkb] at hEq
    rw [hEq, cum_eq_add_degCnt G b, hmid (b + 1) (by omega) (by omega)]
  · rintro rfl k hk hka
    have hd : ∀ j, k ≤ j → j < a → cum G j = cum G (j + 1) := by
      intro j hkj hja
      rw [cum_eq_add_degCnt G j, hzero j (by omega) (by omega) (by omega), add_zero]
    have hstep : ∀ d, k + d ≤ a → cum G k = cum G (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        rw [ih (by omega), hd (k + d) (by omega) (by omega)]
        rfl
    have hEq := hstep (a - k) (by omega)
    rw [Nat.add_sub_cancel' hka] at hEq
    rw [hEq, cum_eq_add_degCnt G a, hgt_zero (a + 1) (by omega), zero_add]

/-- Case 1 (asymmetric helper): mono-type graphs with `max a b ≥ max a' b'` and `Δ ≠ 0` are impossible for `m ≥ 4`. -/
private lemma case1_impossible {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (hm : 4 ≤ G.edgeFinset.card) (heq : G'.edgeFinset.card = G.edgeFinset.card)
    {a b a' b' : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (hb' : 1 ≤ b') (hba' : b' ≤ a')
    (hM : a' ≤ a)
    (hmonoG : ∀ u v, G.Adj u v → (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a))
    (hmonoG' : ∀ u v, G'.Adj u v → (G'.degree u = a' ∧ G'.degree v = b') ∨ (G'.degree u = b' ∧ G'.degree v = a'))
    (hdelta : ∀ k : ℕ, (cum G' k : ℤ) - (cum G k : ℤ) =
      (if k = a' then 1 else 0) + (if k = b' then 1 else 0) -
      (if k = a then 1 else 0) - (if k = b then 1 else 0))
    (hne : ∃ k : ℕ, cum G k ≠ cum G' k) : False := by
  let m := G.edgeFinset.card
  have hm' : 0 < G'.edgeFinset.card := by omega
  obtain ⟨_, hG_eq, hG_ne⟩ := mono_type_counts G a b hmonoG
  obtain ⟨_, hG'_eq, hG'_ne⟩ := mono_type_counts G' a' b' hmonoG'
  obtain ⟨hG_gt, hG_mid, hG_lo_ne, hG_lo_eq⟩ := cum_mono_type G hb hba hmonoG
  obtain ⟨hG'_gt, hG'_mid, hG'_lo_ne, hG'_lo_eq⟩ := cum_mono_type G' hb' hba' hmonoG'
  by_cases haa' : a' < a
  · -- Subcase 1a: a' < a
    have hG'a : cum G' a = 0 := hG'_gt a haa'
    have hda := hdelta a
    rw [hG'a] at hda
    simp only [show a ≠ a' by omega, show a ≠ b' by omega, if_false, if_true] at hda
    by_cases hab : a = b
    · have hGa : cum G a = degCnt G a := hG_lo_eq hab a (by omega) le_rfl
      have hcnt : degCnt G a = 2 := by rw [hGa, if_pos hab] at hda; omega
      obtain ⟨hprod, hle⟩ := hG_eq hab
      have := hle (by omega)
      omega
    · have hGa : cum G a = degCnt G a := hG_mid a (by omega) le_rfl
      have hcnt : degCnt G a = 1 := by
        rw [hGa] at hda
        have hba_ne : a ≠ b := hab
        simp [hba_ne] at hda
        omega
      obtain ⟨hprod_a, hprod_b, hle_b⟩ := hG_ne hab
      have ham : a = m := by rw [hcnt, one_mul] at hprod_a; exact hprod_a
      have hb1 : b = 1 := by
        have := (hle_b (by omega)).2
        omega
      -- Evaluate Δ at k = m - 1 (note b = 1 < m - 1 < a = m since m ≥ 4)
      have hGm1 : cum G (m - 1) = 1 := by
        rw [hG_mid (m - 1) (by omega) (by omega), hcnt]
      have hdm1 := hdelta (m - 1)
      rw [hGm1] at hdm1
      have hm1_ne_a : m - 1 ≠ a := by omega
      have hm1_ne_b : m - 1 ≠ b := by omega
      simp only [hm1_ne_a, hm1_ne_b, if_false] at hdm1
      have hG'm1_pos : 1 ≤ cum G' (m - 1) := by split_ifs at hdm1 <;> omega
      have ha'_eq : a' = m - 1 := by
        by_contra hne'
        have hlt' : a' < m - 1 := by omega
        have := hG'_gt (m - 1) hlt'
        omega
      by_cases hab' : a' = b'
      · obtain ⟨hprod', _⟩ := hG'_eq hab'
        rw [heq, ha'_eq] at hprod'
        -- degCnt G' (m - 1) * (m - 1) = 2 * m with m ≥ 4 is impossible
        have hq : degCnt G' (m - 1) ≤ 2 := by
          by_contra! hgt
          have : 3 * (m - 1) ≤ degCnt G' (m - 1) * (m - 1) :=
            Nat.mul_le_mul_right (m - 1) (by omega)
          omega
        interval_cases h : degCnt G' (m - 1) <;> omega
      · obtain ⟨hprod', _, _⟩ := hG'_ne hab'
        rw [heq, ha'_eq] at hprod'
        have hq : degCnt G' (m - 1) ≤ 1 := by
          by_contra! hgt
          have : 2 * (m - 1) ≤ degCnt G' (m - 1) * (m - 1) :=
            Nat.mul_le_mul_right (m - 1) (by omega)
          omega
        interval_cases h : degCnt G' (m - 1) <;> omega
  · -- Subcase 1b: a' = a
    have ha_eq : a' = a := by omega
    subst a'
    have hbb' : b ≠ b' := by
      intro heq_b; subst b'
      obtain ⟨k, hk⟩ := hne
      have := hdelta k
      omega
    -- Handle b' < b vs b < b' via local helper
    have hsub1b : ∀ (H₁ H₂ : SimpleGraph (Fin n)) (x y : ℕ),
        4 ≤ H₁.edgeFinset.card → H₂.edgeFinset.card = H₁.edgeFinset.card →
        1 ≤ y → y < x → x ≤ a →
        (∀ u v, H₁.Adj u v → (H₁.degree u = a ∧ H₁.degree v = x) ∨ (H₁.degree u = x ∧ H₁.degree v = a)) →
        (∀ u v, H₂.Adj u v → (H₂.degree u = a ∧ H₂.degree v = y) ∨ (H₂.degree u = y ∧ H₂.degree v = a)) →
        (∀ k : ℕ, (cum H₂ k : ℤ) - (cum H₁ k : ℤ) =
          (if k = y then 1 else 0) - (if k = x then 1 else 0)) → False := by
      intro H₁ H₂ x y hm1 heq1 hy hyx hxa hmH1 hmH2 hd12
      obtain ⟨_, h1_eq, h1_ne⟩ := mono_type_counts H₁ a x hmH1
      obtain ⟨_, _, h2_ne⟩ := mono_type_counts H₂ a y hmH2
      obtain ⟨_, h1_mid, h1_lo_ne, h1_lo_eq⟩ := cum_mono_type H₁ (by omega) hxa hmH1
      obtain ⟨_, h2_mid, _, _⟩ := cum_mono_type H₂ hy (by omega) hmH2
      have hay : a ≠ y := by omega
      obtain ⟨h2a, _, _⟩ := h2_ne hay
      have hH2x : cum H₂ x = degCnt H₂ a := h2_mid x hyx hxa
      have hdx := hd12 x
      rw [hH2x, if_neg (by omega : x ≠ y), if_pos rfl] at hdx
      by_cases hax : a = x
      · have hH1x : cum H₁ x = degCnt H₁ a := by
          rw [← hax]; exact h1_lo_eq hax a (by omega) le_rfl
        rw [hH1x] at hdx
        obtain ⟨h1a, h1le⟩ := h1_eq hax
        have hstep : degCnt H₁ a = degCnt H₂ a + 1 := by omega
        rw [hstep, add_mul, one_mul, h2a, heq1] at h1a
        have ham1 : a = H₁.edgeFinset.card := by omega
        have hcnt2 : degCnt H₁ a = 2 := by
          have : degCnt H₁ a * a = 2 * a := by rw [hstep, add_mul, one_mul, h2a, heq1]; omega
          have ha_pos : 0 < a := by omega
          exact Nat.eq_of_mul_eq_mul_right ha_pos this
        have := h1le (by omega)
        omega
      · have hH1x : cum H₁ x = degCnt H₁ a + degCnt H₁ x := h1_lo_ne hax x (by omega) le_rfl
        rw [hH1x] at hdx
        obtain ⟨h1a, h1x, _⟩ := h1_ne hax
        have hda_eq : degCnt H₁ a = degCnt H₂ a := by
          have : degCnt H₁ a * a = degCnt H₂ a * a := by rw [h1a, h2a, heq1]
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) this
        have hx1 : degCnt H₁ x = 1 := by omega
        rw [hx1, one_mul] at h1x
        have ha_le : a ≤ H₁.edgeFinset.card := by
          have hpos : 1 ≤ degCnt H₁ a := by
            by_contra! h0; have : degCnt H₁ a = 0 := by omega
            rw [this, zero_mul] at h1a; omega
          have := Nat.mul_le_mul_right a hpos
          omega
        omega
    rcases lt_or_gt_of_ne hbb' with hlt | hgt
    · exact hsub1b G' G b' b (by omega) heq.symm hb hlt hba' hmonoG' hmonoG fun k => by
        have := hdelta k; omega
    · exact hsub1b G G' b b' hm heq hb' hgt hba hmonoG hmonoG' fun k => by
        have := hdelta k; omega

/-- If `d` is a degree-class vertex cover of `G`, then `G.edgeFinset.card ≤ d * degCnt G d`. -/
private lemma cover_edge_le {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (hcov : ∀ a b, G.Adj a b → G.degree a = d ∨ G.degree b = d) :
    G.edgeFinset.card ≤ d * degCnt G d := by
  have hsub : G.edgeFinset ⊆
      (univ.filter fun v => G.degree v = d).biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    have hex : ∃ a b, e = s(a, b) := by
      induction e using Sym2.inductionOn with | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨a, b, rfl⟩ := hex
    have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    rw [mem_biUnion]
    rcases hcov a b hab with ha | hb
    · exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, by rw [mem_incidenceFinset]; exact ⟨mem_edgeFinset.mp he, by simp⟩⟩
    · exact ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩, by rw [mem_incidenceFinset]; exact ⟨mem_edgeFinset.mp he, by simp⟩⟩
  calc
    G.edgeFinset.card ≤ ((univ.filter fun v => G.degree v = d).biUnion (fun v => G.incidenceFinset v)).card :=
      card_le_card hsub
    _ ≤ ∑ v ∈ univ.filter (fun v => G.degree v = d), (G.incidenceFinset v).card := card_biUnion_le
    _ = ∑ _v ∈ univ.filter (fun v => G.degree v = d), d :=
      sum_congr rfl fun v hv => by rw [card_incidenceFinset_eq_degree, (mem_filter.mp hv).2]
    _ = d * degCnt G d := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

/-- Sum of `k * degCnt G k` over any finset `S` of distinct degrees is at most `2 * |E(G)|`. -/
private lemma sum_degCnt_le_twice_edges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset ℕ) :
    (∑ k ∈ S, k * degCnt G k) ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  have hterm : ∀ k ∈ S, k * degCnt G k = ∑ v ∈ univ.filter (fun v => G.degree v = k), G.degree v := by
    intro k _
    rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [sum_congr rfl hterm]
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun k => univ.filter (fun v : Fin n => G.degree v = k)) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_filter, mem_univ, true_and] at hv1 hv2
    exact hab (hv1.symm.trans hv2)
  rw [← sum_biUnion hdisj]
  exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Case 2 (asymmetric helper): `Δ k = 1_{k = d'} - 1_{k = d}` with `d' < d` is impossible. -/
private lemma case2_impossible {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (hm : 4 ≤ G.edgeSet.ncard) (heq : G'.edgeSet.ncard = G.edgeSet.ncard)
    (hdeck : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G.edgeSet.ncard → (Sub F G ↔ Sub F G'))
    {d d' : ℕ} (hd' : 1 ≤ d') (hlt : d' < d)
    (hcov : ∀ a b, G.Adj a b → G.degree a = d ∨ G.degree b = d)
    (hcov' : ∀ a b, G'.Adj a b → G'.degree a = d' ∨ G'.degree b = d')
    (hdelta : ∀ k : ℕ, (cum G' k : ℤ) - (cum G k : ℤ) =
      (if k = d' then 1 else 0) - (if k = d then 1 else 0)) : False := by
  have hmE : 4 ≤ G.edgeFinset.card := by rwa [ncardEdges] at hm
  have heqE : G'.edgeFinset.card = G.edgeFinset.card := by rwa [ncardEdges, ncardEdges] at heq
  let m := G.edgeFinset.card
  have hdeck' : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G'.edgeSet.ncard → (Sub F G' ↔ Sub F G) :=
    fun F h => (hdeck F (h.trans heq)).symm
  have hdegCnt_diff (k : ℕ) :
      (degCnt G' k : ℤ) = (degCnt G k : ℤ) +
        (if k = d' then 1 else 0) - (if k + 1 = d' then 1 else 0) -
        (if k = d then 1 else 0) + (if k + 1 = d then 1 else 0) := by
    have h1 := degCnt_int G k
    have h2 := degCnt_int G' k
    have hd1 := hdelta k
    have hd2 := hdelta (k + 1)
    omega
  have hcovG : m ≤ d * degCnt G d := cover_edge_le G d hcov
  have hcovG' : m ≤ d' * degCnt G' d' := by
    have := cover_edge_le G' d' hcov'
    omega
  -- Edge-type matching from G' to G: any edge {d', y} of G' gives an edge {d, y} of G
  have hedge_match' : ∀ a' b', G'.Adj a' b' → G'.degree a' = d' →
      ∃ a b, G.Adj a b ∧ ((G.degree a = d ∧ G.degree b = G'.degree b') ∨
        (G.degree a = G'.degree b' ∧ G.degree b = d)) := by
    intro a' b' hab' ha'
    obtain ⟨a, b, hab, hmatch⟩ := delta_of_edge heq.symm hdeck' hab'
    refine ⟨a, b, hab, ?_⟩
    have hkey : ∀ k : ℕ,
        (if G.degree a = k then (1 : ℤ) else 0) + (if G.degree b = k then 1 else 0) =
        (if k = d then 1 else 0) + (if k = G'.degree b' then 1 else 0) := by
      intro k
      have h1 := hmatch k
      have h2 := hdelta k
      rw [ha'] at h1
      by_cases hkd : k = d <;> by_cases hkd' : k = d' <;> simp [hkd, hkd', eq_comm] at h1 h2 ⊢ <;> omega
    have hda := hkey d
    have hdb := hkey (G'.degree b')
    by_cases h1 : G.degree a = d
    · left
      refine ⟨h1, ?_⟩
      by_cases h2 : G.degree b = G'.degree b'
      · exact h2
      · by_cases h3 : d = G'.degree b'
        · rw [h1] at hda
          rw [← h3] at hda h2
          rw [if_pos rfl, if_neg h2] at hda
          omega
        · rw [h1, if_neg h3, if_neg h2, if_neg (Ne.symm h3), if_pos rfl] at hdb
          omega
    · right
      have h2 : G.degree b = d := by
        by_contra h2
        split_ifs at hda <;> omega
      refine ⟨?_, h2⟩
      by_contra h3
      split_ifs at hdb <;> omega
  -- Subcase 2.1: d' + 1 < d
  by_cases hgap : d' + 1 < d
  · have hfdm1' : degCnt G' (d - 1) = degCnt G (d - 1) + 1 := by
      have h := hdegCnt_diff (d - 1)
      split_ifs at h <;> omega
    have hfd' : degCnt G' d' = degCnt G d' + 1 := by
      have h := hdegCnt_diff d'
      split_ifs at h <;> omega
    have hex_v' : ∃ v', G'.degree v' = d - 1 := by
      have hpos : 0 < degCnt G' (d - 1) := by omega
      obtain ⟨v', hv'⟩ := card_pos.mp hpos
      exact ⟨v', (mem_filter.mp hv').2⟩
    obtain ⟨v', hv'⟩ := hex_v'
    have hnbr : 0 < (G'.neighborFinset v').card := by rw [card_neighborFinset_eq_degree, hv']; omega
    obtain ⟨u', hu'⟩ := card_pos.mp hnbr
    have huv' : G'.Adj u' v' := ((mem_neighborFinset _ _ _).mp hu').symm
    have hu'_deg : G'.degree u' = d' := (hcov' u' v' huv').resolve_right (by omega)
    obtain ⟨a, b, _, hmatch⟩ := hedge_match' u' v' huv' hu'_deg
    have hfdm1 : 1 ≤ degCnt G (d - 1) := by
      rcases hmatch with ⟨_, h⟩ | ⟨h, _⟩
      · rw [hv'] at h; exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      · rw [hv'] at h; exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have hsum3 := sum_degCnt_le_twice_edges G ({d, d', d - 1} : Finset ℕ)
    have hne1 : d ≠ d' := by omega
    have hne2 : d ≠ d - 1 := by omega
    have hne3 : d' ≠ d - 1 := by omega
    rw [sum_insert (by simp [hne1, hne2]), sum_insert (by simp [hne3]), sum_singleton] at hsum3
    rw [hfd', mul_add, mul_one] at hcovG'
    have hmul : d - 1 ≤ (d - 1) * degCnt G (d - 1) := Nat.le_mul_of_pos_right _ hfdm1
    omega
  -- Subcase 2.2: d' = d - 1 (so d ≥ 2)
  have hd'_eq : d' = d - 1 := by omega
  subst hd'_eq
  have hd2 : 2 ≤ d := by omega
  have hgd : degCnt G' d + 1 = degCnt G d := by
    have h := hdegCnt_diff d
    split_ifs at h <;> omega
  have hgd1 : degCnt G' (d - 1) = degCnt G (d - 1) + 2 := by
    have h := hdegCnt_diff (d - 1)
    split_ifs at h <;> omega
  have hgd2 : degCnt G' (d - 2) + 1 = degCnt G (d - 2) := by
    have h := hdegCnt_diff (d - 2)
    split_ifs at h <;> omega
  have hgd_gt : ∀ k, d < k → degCnt G' k = degCnt G k := by
    intro k hk
    have h := hdegCnt_diff k
    split_ifs at h <;> omega
  -- Max degree of G and G' is at most d
  have hmaxG : ∀ v, G.degree v ≤ d := by
    intro v
    by_contra! hgt
    let k := G.degree v
    have hfk : 1 ≤ degCnt G k := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [hgd1, mul_add] at hcovG'
    by_cases hd3 : 3 ≤ d
    · have hsum4 := sum_degCnt_le_twice_edges G ({k, d, d - 1, d - 2} : Finset ℕ)
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega),
        sum_insert (by simp; omega), sum_singleton] at hsum4
      have hk1 : k ≤ k * degCnt G k := Nat.le_mul_of_pos_right _ hfk
      have hdm2 : d - 2 ≤ (d - 2) * degCnt G (d - 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hd_eq2 : d = 2 := by omega
      have hsum3 := sum_degCnt_le_twice_edges G ({k, 2, 1} : Finset ℕ)
      rw [sum_insert (by simp; omega), sum_insert (by simp), sum_singleton] at hsum3
      have hk1 : k ≤ k * degCnt G k := Nat.le_mul_of_pos_right _ hfk
      rw [hd_eq2] at hcovG hcovG'
      simp only [show 2 - 1 = 1 by decide] at hcovG'
      omega
  have hmaxG' : ∀ v, G'.degree v ≤ d := by
    intro v
    by_contra! hgt
    have hpos : 0 < degCnt G' (G'.degree v) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [hgd_gt _ hgt] at hpos
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have := hmaxG w
    have := (mem_filter.mp hw).2
    omega
  -- Split on whether G has a {d, d} edge
  by_cases hdd : ∃ u₀ v₀, G.Adj u₀ v₀ ∧ G.degree u₀ = d ∧ G.degree v₀ = d
  · obtain ⟨u₀, v₀, huv₀, hu₀, hv₀⟩ := hdd
    -- {u₀, v₀} is a 2-vertex cover of G
    have h2cov : ∀ a b, G.Adj a b → a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀ := by
      intro a b hab
      by_contra hno
      push Not at hno
      rcases hno with ⟨hau, hav, hbu, hbv⟩
      let F := G.deleteEdges {s(a, b)}
      have hF : F.edgeSet.ncard + 1 = G.edgeSet.ncard := deleteCard G hab
      have hsub : Sub F G := ⟨Hom.ofLE (G.deleteEdges_le _), fun _ _ h => h⟩
      obtain ⟨p, hp⟩ := subRealize ((hdeck F hF).mp hsub)
      have hFadj : F.Adj u₀ v₀ := by
        simp only [F, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        exact ⟨huv₀, fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
      have hFu : F.degree u₀ = d := by
        have h1 : F.degree u₀ = G.degree u₀ - (if u₀ = a ∨ u₀ = b then 1 else 0) :=
          deleteDegree G hab u₀
        rw [h1, if_neg (by tauto), Nat.sub_zero, hu₀]
      have hFv : F.degree v₀ = d := by
        have h1 : F.degree v₀ = G.degree v₀ - (if v₀ = a ∨ v₀ = b then 1 else 0) :=
          deleteDegree G hab v₀
        rw [h1, if_neg (by tauto), Nat.sub_zero, hv₀]
      have hG'adj : G'.Adj (p u₀) (p v₀) := hp hFadj
      have hG'u : G'.degree (p u₀) = d := by
        have h1 : F.degree u₀ ≤ (G'.comap p).degree u₀ := F.degree_le_of_le hp
        have h2 : (G'.comap p).degree u₀ = G'.degree (p u₀) := (Iso.comap p G').degree_eq u₀ |>.symm
        have h3 := hmaxG' (p u₀)
        omega
      have hG'v : G'.degree (p v₀) = d := by
        have h1 : F.degree v₀ ≤ (G'.comap p).degree v₀ := F.degree_le_of_le hp
        have h2 : (G'.comap p).degree v₀ = G'.degree (p v₀) := (Iso.comap p G').degree_eq v₀ |>.symm
        have h3 := hmaxG' (p v₀)
        omega
      rcases hcov' (p u₀) (p v₀) hG'adj with h | h <;> omega
    -- Hence m = 2 * d - 1
    have hm_eq : m = 2 * d - 1 := by
      have hunion : G.edgeFinset = G.incidenceFinset u₀ ∪ G.incidenceFinset v₀ := by
        ext e
        simp only [mem_union, mem_incidenceFinset]
        constructor
        · intro he
          have hex : ∃ a b, e = s(a, b) := by
            induction e using Sym2.inductionOn with | _ a b => exact ⟨a, b, rfl⟩
          obtain ⟨a, b, rfl⟩ := hex
          have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
          rcases h2cov a b hab with rfl | rfl | rfl | rfl
          · left; exact ⟨mem_edgeFinset.mp he, by simp⟩
          · right; exact ⟨mem_edgeFinset.mp he, by simp⟩
          · left; exact ⟨mem_edgeFinset.mp he, by simp⟩
          · right; exact ⟨mem_edgeFinset.mp he, by simp⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact mem_edgeFinset.mpr he
      have hinter : G.incidenceFinset u₀ ∩ G.incidenceFinset v₀ = {s(u₀, v₀)} := by
        ext e
        simp only [mem_inter, mem_incidenceFinset, mem_singleton]
        constructor
        · rintro ⟨⟨he, hu⟩, ⟨_, hv⟩⟩
          have hex : ∃ a b, e = s(a, b) := by
            induction e using Sym2.inductionOn with | _ a b => exact ⟨a, b, rfl⟩
          obtain ⟨a, b, rfl⟩ := hex
          simp only [Sym2.mem_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv₀.ne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv₀.ne
        · rintro rfl
          exact ⟨⟨G.mem_edgeSet.mpr huv₀, by simp⟩, ⟨G.mem_edgeSet.mpr huv₀, by simp⟩⟩
      have hcu := card_union_add_card_inter (G.incidenceFinset u₀) (G.incidenceFinset v₀)
      rw [← hunion, hinter, card_singleton, card_incidenceFinset_eq_degree,
        card_incidenceFinset_eq_degree, hu₀, hv₀] at hcu
      change G.edgeFinset.card = 2 * d - 1
      omega
    -- Every vertex outside {u₀, v₀} has degree ≤ 2
    have hdeg_other : ∀ w : Fin n, w ≠ u₀ → w ≠ v₀ → G.degree w ≤ 2 := by
      intro w hwu hwv
      have hsub : G.neighborFinset w ⊆ ({u₀, v₀} : Finset (Fin n)) := by
        intro z hz
        have hwz : G.Adj w z := (mem_neighborFinset _ _ _).mp hz
        rcases h2cov w z hwz with h | h | rfl | rfl
        · exact absurd h hwu
        · exact absurd h hwv
        · simp
        · simp
      have hcard := card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hcard
      have hpair : ({u₀, v₀} : Finset (Fin n)).card = 2 := card_pair huv₀.ne
      omega
    have hd3 : 3 ≤ d := by omega
    -- Since degCnt G (d - 2) ≥ 1, there is a vertex outside {u₀, v₀} of degree d - 2 ≤ 2, so d ≤ 4
    have hd4 : d ≤ 4 := by
      have hpos : 0 < degCnt G (d - 2) := by omega
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      have hdw : G.degree w = d - 2 := (mem_filter.mp hw).2
      have hwu : w ≠ u₀ := fun h => by subst h; omega
      have hwv : w ≠ v₀ := fun h => by subst h; omega
      have := hdeg_other w hwu hwv
      omega
    -- Also degCnt G d = 2
    have hfd2 : degCnt G d = 2 := by
      have heq_set : (univ.filter fun w => G.degree w = d) = {u₀, v₀} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hdw
          by_contra hno; push Not at hno
          have := hdeg_other w hno.1 hno.2
          omega
        · rintro (rfl | rfl) <;> assumption
      unfold degCnt
      rw [heq_set, card_pair huv₀.ne]
    -- Split d = 4 vs d = 3
    by_cases hd_eq4 : d = 4
    · -- d = 4: m = 7, degCnt G 3 = 0, degCnt G' 3 = 2, contradicts 7 ≤ 3 * 2
      have hf3 : degCnt G 3 = 0 := by
        unfold degCnt
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w _ hdw
        have hwu : w ≠ u₀ := fun h => by subst h; omega
        have hwv : w ≠ v₀ := fun h => by subst h; omega
        have := hdeg_other w hwu hwv
        omega
      rw [hd_eq4] at hgd1 hcovG' hm_eq
      simp only [show 4 - 1 = 3 by decide] at hgd1 hcovG'
      omega
    · -- d = 3: m = 5, bull vs pan!
      have hd_eq3 : d = 3 := by omega
      rw [hd_eq3] at hgd hgd1 hgd2 hcovG hcovG' hm_eq hfd2 hmaxG hmaxG' hcov hcov' hu₀ hv₀
      simp only [show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide] at hgd hgd1 hgd2 hcovG' hcov'
      have hf2_ge : 1 ≤ degCnt G 2 := by omega
      have hsumG : 3 * degCnt G 3 + 2 * degCnt G 2 + 1 * degCnt G 1 = 2 * m := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        have hpart : (univ : Finset (Fin n)) =
            (univ.filter fun v => G.degree v = 3) ∪
            (univ.filter fun v => G.degree v = 2) ∪
            (univ.filter fun v => G.degree v = 1) ∪
            (univ.filter fun v => G.degree v = 0) := by
          ext v; simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]
          have := hmaxG v; omega
        have h1 : ∀ k, (∑ v ∈ univ.filter (fun v => G.degree v = k), G.degree v) = k * degCnt G k := by
          intro k
          rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]; rfl
        have hdisj12 : Disjoint (univ.filter fun v => G.degree v = 3)
            (univ.filter fun v => G.degree v = 2) := by
          rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
        have hdisj123 : Disjoint ((univ.filter fun v => G.degree v = 3) ∪
            (univ.filter fun v => G.degree v = 2)) (univ.filter fun v => G.degree v = 1) := by
          rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
        have hdisjAll : Disjoint (((univ.filter fun v => G.degree v = 3) ∪
            (univ.filter fun v => G.degree v = 2)) ∪ (univ.filter fun v => G.degree v = 1))
            (univ.filter fun v => G.degree v = 0) := by
          rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; omega
        conv_rhs => rw [hpart]
        rw [sum_union hdisjAll, sum_union hdisj123, sum_union hdisj12,
          h1 3, h1 2, h1 1, h1 0, zero_mul, add_zero]
      have hf2_eq : degCnt G 2 = 1 := by omega
      have hf1_eq : degCnt G 1 = 2 := by omega
      have hg3_eq : degCnt G' 3 = 1 := by omega
      have hg2_eq : degCnt G' 2 = 3 := by omega
      have hg1_eq : degCnt G' 1 = 1 := by omega
      -- Extract the 5 non-isolated vertices of G'
      obtain ⟨x, hx_set⟩ := card_eq_one.mp hg3_eq
      have hx_deg : G'.degree x = 3 :=
        (mem_filter.mp (by rw [hx_set]; exact mem_singleton_self x : x ∈ univ.filter fun v => G'.degree v = 3)).2
      obtain ⟨z, hz_set⟩ := card_eq_one.mp hg1_eq
      have hz_deg : G'.degree z = 1 :=
        (mem_filter.mp (by rw [hz_set]; exact mem_singleton_self z : z ∈ univ.filter fun v => G'.degree v = 1)).2
      let Y := univ.filter fun v => G'.degree v = 2
      have hY_card : Y.card = 3 := hg2_eq
      -- All 3 neighbors of x lie in Y (since deg 2 covers G' and deg x = 3 ≠ 2)
      have hx_nbr : G'.neighborFinset x = Y := by
        apply eq_of_subset_of_card_le
        · intro y hy
          have hxy : G'.Adj x y := (mem_neighborFinset _ _ _).mp hy
          exact mem_filter.mpr ⟨mem_univ _, (hcov' x y hxy).resolve_left (by omega)⟩
        · rw [card_neighborFinset_eq_degree, hx_deg, hY_card]
      -- The unique neighbor y₁ of z lies in Y
      have hz_pos : 0 < (G'.neighborFinset z).card := by rw [card_neighborFinset_eq_degree, hz_deg]; omega
      obtain ⟨y₁, hy₁_nbr⟩ := card_pos.mp hz_pos
      have hzy₁ : G'.Adj z y₁ := (mem_neighborFinset _ _ _).mp hy₁_nbr
      have hy₁_Y : y₁ ∈ Y := mem_filter.mpr ⟨mem_univ _, (hcov' z y₁ hzy₁).resolve_left (by omega)⟩
      have hxy₁ : G'.Adj x y₁ := (mem_neighborFinset _ _ _).mp (by rw [hx_nbr]; exact hy₁_Y)
      have hY_erase : (Y.erase y₁).card = 2 := by rw [card_erase_of_mem hy₁_Y, hY_card]
      obtain ⟨y₂, y₃, hy₂₃_ne, hY_pair⟩ := card_eq_two.mp hY_erase
      have hy₂_er : y₂ ∈ Y.erase y₁ := by rw [hY_pair]; exact mem_insert_self y₂ {y₃}
      have hy₃_er : y₃ ∈ Y.erase y₁ := by rw [hY_pair]; exact mem_insert_of_mem (mem_singleton_self y₃)
      have hy₂_Y : y₂ ∈ Y := (mem_erase.mp hy₂_er).2
      have hy₃_Y : y₃ ∈ Y := (mem_erase.mp hy₃_er).2
      have hy₂_ne1 : y₂ ≠ y₁ := (mem_erase.mp hy₂_er).1
      have hy₃_ne1 : y₃ ≠ y₁ := (mem_erase.mp hy₃_er).1
      have hxy₂ : G'.Adj x y₂ := (mem_neighborFinset _ _ _).mp (by rw [hx_nbr]; exact hy₂_Y)
      have hxy₃ : G'.Adj x y₃ := (mem_neighborFinset _ _ _).mp (by rw [hx_nbr]; exact hy₃_Y)
      have hy₁_deg : G'.degree y₁ = 2 := (mem_filter.mp hy₁_Y).2
      have hy₂_deg : G'.degree y₂ = 2 := (mem_filter.mp hy₂_Y).2
      -- The neighbor set of y₁ is {x, z}
      have hy₁_nbrs : G'.neighborFinset y₁ = {x, z} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          by_contra hno
          have hsub : insert w ({x, z} : Finset (Fin n)) ⊆ G'.neighborFinset y₁ := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hw
            · exact (mem_neighborFinset _ _ _).mpr hxy₁.symm
            · exact (mem_neighborFinset _ _ _).mpr hzy₁.symm
          have hxz : x ≠ z := fun h => by subst h; omega
          have hcard := card_le_card hsub
          rw [card_insert_of_notMem hno, card_pair hxz, card_neighborFinset_eq_degree, hy₁_deg] at hcard
          omega
        · rw [card_neighborFinset_eq_degree, hy₁_deg, card_pair (fun h => by subst h; omega)]
      -- The unique neighbor of z is y₁
      have hz_nbrs : G'.neighborFinset z = {y₁} := by
        apply eq_of_subset_of_card_le
        · intro w hw
          by_contra hno
          have hsub : ({w, y₁} : Finset (Fin n)) ⊆ G'.neighborFinset z := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact hw
            · exact hy₁_nbr
          have hne : w ≠ y₁ := by simpa using hno
          have hcard := card_le_card hsub
          rw [card_pair hne, card_neighborFinset_eq_degree, hz_deg] at hcard
          omega
        · rw [card_neighborFinset_eq_degree, hz_deg, card_singleton]
      -- Find the second neighbor of y₂ (other than x): it must be y₃!
      have hy₂_other : ((G'.neighborFinset y₂).erase x).card = 1 := by
        rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hxy₂.symm),
          card_neighborFinset_eq_degree, hy₂_deg]
      obtain ⟨w, hw_mem⟩ := card_pos.mp (by omega : 0 < ((G'.neighborFinset y₂).erase x).card)
      have hwx : w ≠ x := (mem_erase.mp hw_mem).1
      have hy₂w : G'.Adj y₂ w := (mem_neighborFinset _ _ _).mp (mem_erase.mp hw_mem).2
      have hwy₂ : w ≠ y₂ := hy₂w.ne'
      have hw_deg_pos : 1 ≤ G'.degree w := by
        have : y₂ ∈ G'.neighborFinset w := (mem_neighborFinset _ _ _).mpr hy₂w.symm
        have := card_pos.mpr ⟨y₂, this⟩
        rwa [card_neighborFinset_eq_degree] at this
      have hw_le3 : G'.degree w ≤ 3 := hmaxG' w
      have hw_ne_x : G'.degree w ≠ 3 := by
        intro h3
        have : w ∈ ({x} : Finset (Fin n)) := hx_set ▸ mem_filter.mpr ⟨mem_univ _, h3⟩
        exact hwx (mem_singleton.mp this)
      have hw_ne_z : w ≠ z := by
        intro h
        subst h
        have : y₂ ∈ G'.neighborFinset w := (mem_neighborFinset _ _ _).mpr hy₂w.symm
        rw [hz_nbrs, mem_singleton] at this
        exact hy₂_ne1 this
      have hw_ne_1 : G'.degree w ≠ 1 := by
        intro h1
        have : w ∈ ({z} : Finset (Fin n)) := hz_set ▸ mem_filter.mpr ⟨mem_univ _, h1⟩
        exact hw_ne_z (mem_singleton.mp this)
      have hw_Y : w ∈ Y := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hw_ne_y₁ : w ≠ y₁ := by
        intro h
        subst h
        have : y₂ ∈ G'.neighborFinset w := (mem_neighborFinset _ _ _).mpr hy₂w.symm
        rw [hy₁_nbrs, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact hxy₂.ne rfl
        · omega
      have hw_eq_y₃ : w = y₃ := by
        have : w ∈ Y.erase y₁ := mem_erase.mpr ⟨hw_ne_y₁, hw_Y⟩
        rw [hY_pair, mem_insert, mem_singleton] at this
        exact this.resolve_left hwy₂
      have hy₂y₃ : G'.Adj y₂ y₃ := hw_eq_y₃ ▸ hy₂w
      -- Delete {x, y₁} from G': triangle {x, y₂, y₃} + disjoint edge {y₁, z}
      let F := G'.deleteEdges {s(x, y₁)}
      have hF : F.edgeSet.ncard + 1 = G'.edgeSet.ncard := deleteCard G' hxy₁
      have hsub : Sub F G' := ⟨Hom.ofLE (G'.deleteEdges_le _), fun _ _ h => h⟩
      obtain ⟨p, hp⟩ := subRealize ((hdeck' F hF).mp hsub)
      have hxy₁_ne : ∀ a b, G'.Adj a b → s(a, b) ≠ s(x, y₁) → G.Adj (p a) (p b) := by
        intro a b hab hne
        exact hp (deleteEdges_adj.mpr ⟨hab, by simp [hne]⟩)
      have hGx2 : G.Adj (p x) (p y₂) := hxy₁_ne x y₂ hxy₂ (by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hy₂_ne1 h
        · exact hxy₁.ne h)
      have hGx3 : G.Adj (p x) (p y₃) := hxy₁_ne x y₃ hxy₃ (by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hy₃_ne1 h
        · exact hxy₁.ne h)
      have hG23 : G.Adj (p y₂) (p y₃) := hxy₁_ne y₂ y₃ hy₂y₃ (by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hy₃_ne1 h
        · exact hy₂_ne1 h)
      have hGz1 : G.Adj (p z) (p y₁) := hxy₁_ne z y₁ hzy₁ (by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · exact (show z ≠ x by intro e; subst e; omega) h
        · exact hxy₁.ne' h)
      -- Since {u₀, v₀} covers G, the disjoint edge {p z, p y₁} touches u₀ or v₀,
      -- leaving at most one of {u₀, v₀} inside the triangle {p x, p y₂, p y₃} — impossible!
      have hdisj_v : ∀ t ∈ ({p x, p y₂, p y₃} : Finset (Fin n)), t ≠ p z ∧ t ≠ p y₁ := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨p.injective.ne (by intro e; subst e; omega), p.injective.ne hxy₁.ne⟩
        · exact ⟨p.injective.ne (by intro e; subst e; have := (mem_filter.mp hy₂_Y).2; omega),
            p.injective.ne hy₂_ne1⟩
        · exact ⟨p.injective.ne (by intro e; subst e; have := (mem_filter.mp hy₃_Y).2; omega),
            p.injective.ne hy₃_ne1⟩
      have htri_hit : ∀ c : Fin n,
          (∀ a b, G.Adj a b → (a = p x ∨ a = p y₂ ∨ a = p y₃) →
            (b = p x ∨ b = p y₂ ∨ b = p y₃) → a = c ∨ b = c) → False := by
        intro c hc
        have h1 := hc (p x) (p y₂) hGx2 (Or.inl rfl) (Or.inr (Or.inl rfl))
        have h2 := hc (p x) (p y₃) hGx3 (Or.inl rfl) (Or.inr (Or.inr rfl))
        have h3 := hc (p y₂) (p y₃) hG23 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        have hne12 : p x ≠ p y₂ := hGx2.ne
        have hne13 : p x ≠ p y₃ := hGx3.ne
        have hne23 : p y₂ ≠ p y₃ := hG23.ne
        rcases h1 with rfl | rfl <;> rcases h3 with h | h
        · exact hne12 h.symm
        · exact hne13 h.symm
        · rcases h2 with h2 | h2
          · exact hne12 h2
          · exact hne23 h2.symm
        · exact hne23 h.symm
      rcases h2cov (p z) (p y₁) hGz1 with hz_u | hz_v | hy_u | hy_v
      · refine htri_hit v₀ fun a b hab ha hb => ?_
        have hna : a ≠ u₀ := fun e => by
          rw [e, ← hz_u] at ha
          rcases ha with h | h | h
          · exact (hdisj_v (p x) (by simp)).1 h.symm
          · exact (hdisj_v (p y₂) (by simp)).1 h.symm
          · exact (hdisj_v (p y₃) (by simp)).1 h.symm
        have hnb : b ≠ u₀ := fun e => by
          rw [e, ← hz_u] at hb
          rcases hb with h | h | h
          · exact (hdisj_v (p x) (by simp)).1 h.symm
          · exact (hdisj_v (p y₂) (by simp)).1 h.symm
          · exact (hdisj_v (p y₃) (by simp)).1 h.symm
        rcases h2cov a b hab with h | h | h | h
        · exact absurd h hna
        · exact Or.inl h
        · exact absurd h hnb
        · exact Or.inr h
      · refine htri_hit u₀ fun a b hab ha hb => ?_
        have hna : a ≠ v₀ := fun e => by
          rw [e, ← hz_v] at ha
          rcases ha with h | h | h
          · exact (hdisj_v (p x) (by simp)).1 h.symm
          · exact (hdisj_v (p y₂) (by simp)).1 h.symm
          · exact (hdisj_v (p y₃) (by simp)).1 h.symm
        have hnb : b ≠ v₀ := fun e => by
          rw [e, ← hz_v] at hb
          rcases hb with h | h | h
          · exact (hdisj_v (p x) (by simp)).1 h.symm
          · exact (hdisj_v (p y₂) (by simp)).1 h.symm
          · exact (hdisj_v (p y₃) (by simp)).1 h.symm
        rcases h2cov a b hab with h | h | h | h
        · exact Or.inl h
        · exact absurd h hna
        · exact Or.inr h
        · exact absurd h hnb
      · refine htri_hit v₀ fun a b hab ha hb => ?_
        have hna : a ≠ u₀ := fun e => by
          rw [e, ← hy_u] at ha
          rcases ha with h | h | h
          · exact (hdisj_v (p x) (by simp)).2 h.symm
          · exact (hdisj_v (p y₂) (by simp)).2 h.symm
          · exact (hdisj_v (p y₃) (by simp)).2 h.symm
        have hnb : b ≠ u₀ := fun e => by
          rw [e, ← hy_u] at hb
          rcases hb with h | h | h
          · exact (hdisj_v (p x) (by simp)).2 h.symm
          · exact (hdisj_v (p y₂) (by simp)).2 h.symm
          · exact (hdisj_v (p y₃) (by simp)).2 h.symm
        rcases h2cov a b hab with h | h | h | h
        · exact absurd h hna
        · exact Or.inl h
        · exact absurd h hnb
        · exact Or.inr h
      · refine htri_hit u₀ fun a b hab ha hb => ?_
        have hna : a ≠ v₀ := fun e => by
          rw [e, ← hy_v] at ha
          rcases ha with h | h | h
          · exact (hdisj_v (p x) (by simp)).2 h.symm
          · exact (hdisj_v (p y₂) (by simp)).2 h.symm
          · exact (hdisj_v (p y₃) (by simp)).2 h.symm
        have hnb : b ≠ v₀ := fun e => by
          rw [e, ← hy_v] at hb
          rcases hb with h | h | h
          · exact (hdisj_v (p x) (by simp)).2 h.symm
          · exact (hdisj_v (p y₂) (by simp)).2 h.symm
          · exact (hdisj_v (p y₃) (by simp)).2 h.symm
        rcases h2cov a b hab with h | h | h | h
        · exact Or.inl h
        · exact absurd h hna
        · exact Or.inr h
        · exact absurd h hnb
  · -- Subcase 2A: G has NO {d, d} edge -> G' has no deg-d vertex -> degCnt G d = 1 -> star K_{1, m}
    have hgd0 : degCnt G' d = 0 := by
      by_contra hne
      have hpos : 0 < degCnt G' d := by omega
      obtain ⟨v', hv'⟩ := card_pos.mp hpos
      have hdv' : G'.degree v' = d := (mem_filter.mp hv').2
      have hnbr : 0 < (G'.neighborFinset v').card := by rw [card_neighborFinset_eq_degree, hdv']; omega
      obtain ⟨u', hu'⟩ := card_pos.mp hnbr
      have huv' : G'.Adj u' v' := ((mem_neighborFinset _ _ _).mp hu').symm
      have hu'_deg : G'.degree u' = d - 1 := (hcov' u' v' huv').resolve_right (by omega)
      obtain ⟨a, b, hab, hmatch⟩ := hedge_match' u' v' huv' hu'_deg
      rw [hdv'] at hmatch
      rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdd ⟨a, b, hab, h1, h2⟩
      · exact hdd ⟨a, b, hab, h1, h2⟩
    have hfd1 : degCnt G d = 1 := by omega
    have hdm : m ≤ d := by rw [hfd1, mul_one] at hcovG; exact hcovG
    have hd4 : 4 ≤ d := by omega
    obtain ⟨u, hu_set⟩ := card_eq_one.mp hfd1
    have hpos_dm2 : 0 < degCnt G (d - 2) := by omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos_dm2
    have hdw : G.degree w = d - 2 := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ {u} := by
      intro z hz
      have hwz : G.Adj w z := (mem_neighborFinset _ _ _).mp hz
      have hdz : G.degree z = d := (hcov w z hwz).resolve_left (by omega)
      exact hu_set ▸ mem_filter.mpr ⟨mem_univ _, hdz⟩
    have hcard := card_le_card hsub
    rw [card_neighborFinset_eq_degree, hdw, card_singleton] at hcard
    omega

private lemma ite_eq_of_delta {d1 d2 x y u v : ℕ} (hxy : x ≠ y)
    (h : (if d2 = x then (1 : ℤ) else 0) + (if u = x then 1 else 0) -
         (if d1 = x then 1 else 0) - (if v = x then 1 else 0) =
         (if x = d2 then 1 else 0) + (if x = y then 1 else 0) -
         (if x = d1 then 1 else 0) - (if x = x then 1 else 0)) : v = x := by
  have h1 : (if d2 = x then (1 : ℤ) else 0) = (if x = d2 then 1 else 0) :=
    if h' : d2 = x then by rw [if_pos h', if_pos h'.symm] else by rw [if_neg h', if_neg (Ne.symm h')]
  have h2 : (if d1 = x then (1 : ℤ) else 0) = (if x = d1 then 1 else 0) :=
    if h' : d1 = x then by rw [if_pos h', if_pos h'.symm] else by rw [if_neg h', if_neg (Ne.symm h')]
  rw [h1, h2, if_neg hxy, if_pos rfl] at h
  by_contra hv
  rw [if_neg hv] at h
  split_ifs at h <;> omega

lemma solve_H2 : OMA.R_mo_153208_R1_H2_R1_H2_R1.H2 := by
  intro n _hn G G' hm heq hdeck _hr _hr' hc hcov hcov'
  exfalso
  obtain ⟨d, hd⟩ := hcov
  obtain ⟨d', hd'⟩ := hcov'
  have hmE : 4 ≤ G.edgeFinset.card := by rwa [ncardEdges] at hm
  have heqE : G'.edgeFinset.card = G.edgeFinset.card := by rwa [ncardEdges, ncardEdges] at heq
  have hdeck' : ∀ F : SimpleGraph (Fin n), F.edgeSet.ncard + 1 = G'.edgeSet.ncard → (Sub F G' ↔ Sub F G) :=
    fun F h => (hdeck F (h.trans heq)).symm
  have hd_pos : 1 ≤ d := by
    obtain ⟨a, b, hab⟩ := edgeExists G (by omega)
    rcases hd a b hab with ha | hb
    · have : b ∈ G.neighborFinset a := (mem_neighborFinset _ _ _).mpr hab
      have := card_pos.mpr ⟨b, this⟩
      rw [card_neighborFinset_eq_degree, ha] at this; exact this
    · have : a ∈ G.neighborFinset b := (mem_neighborFinset _ _ _).mpr hab.symm
      have := card_pos.mpr ⟨a, this⟩
      rw [card_neighborFinset_eq_degree, hb] at this; exact this
  have hd'_pos : 1 ≤ d' := by
    obtain ⟨a, b, hab⟩ := edgeExists G' (by omega)
    rcases hd' a b hab with ha | hb
    · have : b ∈ G'.neighborFinset a := (mem_neighborFinset _ _ _).mpr hab
      have := card_pos.mpr ⟨b, this⟩
      rw [card_neighborFinset_eq_degree, ha] at this; exact this
    · have : a ∈ G'.neighborFinset b := (mem_neighborFinset _ _ _).mpr hab.symm
      have := card_pos.mpr ⟨a, this⟩
      rw [card_neighborFinset_eq_degree, hb] at this; exact this
  have hne : ∃ k : ℕ, cum G k ≠ cum G' k := by
    by_contra! hall
    exact hc hall
  by_cases hcase2 : ∀ k : ℕ, (cum G' k : ℤ) - (cum G k : ℤ) =
      (if k = d' then 1 else 0) - (if k = d then 1 else 0)
  · have hdd' : d ≠ d' := by
      intro heq_d; subst heq_d
      obtain ⟨k, hk⟩ := hne
      have := hcase2 k
      omega
    rcases lt_or_gt_of_ne hdd' with hlt | hgt
    · exact case2_impossible (heq.symm ▸ hm) heq.symm hdeck' hd_pos hlt hd' hd fun k => by
        have := hcase2 k; omega
    · exact case2_impossible hm heq hdeck hd'_pos hgt hd hd' hcase2
  · -- Case 1: Δ ≠ 1_{· = d'} - 1_{· = d}
    obtain ⟨u0, v0, huv0⟩ := edgeExists G (by omega)
    obtain ⟨u0', v0', huv0', hmatch0⟩ := delta_of_edge heq hdeck huv0
    have hex_xy : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
        ∀ k : ℕ, (cum G' k : ℤ) - (cum G k : ℤ) =
          (if k = d' then 1 else 0) + (if k = y then 1 else 0) -
          (if k = d then 1 else 0) - (if k = x then 1 else 0) := by
      have hposG : ∀ w z, G.Adj w z → 1 ≤ G.degree w ∧ 1 ≤ G.degree z := by
        intro w z hwz
        constructor
        · have := card_pos.mpr ⟨z, (mem_neighborFinset _ _ _).mpr hwz⟩
          rwa [card_neighborFinset_eq_degree] at this
        · have := card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hwz.symm⟩
          rwa [card_neighborFinset_eq_degree] at this
      have hposG' : ∀ w z, G'.Adj w z → 1 ≤ G'.degree w ∧ 1 ≤ G'.degree z := by
        intro w z hwz
        constructor
        · have := card_pos.mpr ⟨z, (mem_neighborFinset _ _ _).mpr hwz⟩
          rwa [card_neighborFinset_eq_degree] at this
        · have := card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hwz.symm⟩
          rwa [card_neighborFinset_eq_degree] at this
      have hflip : ∀ a b : ℕ, (if a = b then (1 : ℤ) else 0) = (if b = a then 1 else 0) :=
        fun a b => if h : a = b then by rw [if_pos h, if_pos h.symm] else by rw [if_neg h, if_neg (Ne.symm h)]
      rcases hd u0 v0 huv0 with hu | hv <;> rcases hd' u0' v0' huv0' with hu' | hv'
      · refine ⟨G.degree v0, G'.degree v0', (hposG u0 v0 huv0).2, (hposG' u0' v0' huv0').2, fun k => ?_⟩
        have h0 := hmatch0 k; rw [hu, hu', hflip d' k, hflip (G'.degree v0') k, hflip d k, hflip (G.degree v0) k] at h0
        linarith only [h0]
      · refine ⟨G.degree v0, G'.degree u0', (hposG u0 v0 huv0).2, (hposG' u0' v0' huv0').1, fun k => ?_⟩
        have h0 := hmatch0 k; rw [hu, hv', hflip d' k, hflip (G'.degree u0') k, hflip d k, hflip (G.degree v0) k] at h0
        linarith only [h0]
      · refine ⟨G.degree u0, G'.degree v0', (hposG u0 v0 huv0).1, (hposG' u0' v0' huv0').2, fun k => ?_⟩
        have h0 := hmatch0 k; rw [hv, hu', hflip d' k, hflip (G'.degree v0') k, hflip d k, hflip (G.degree u0) k] at h0
        linarith only [h0]
      · refine ⟨G.degree u0, G'.degree u0', (hposG u0 v0 huv0).1, (hposG' u0' v0' huv0').1, fun k => ?_⟩
        have h0 := hmatch0 k; rw [hv, hv', hflip d' k, hflip (G'.degree u0') k, hflip d k, hflip (G.degree u0) k] at h0
        linarith only [h0]
    obtain ⟨x, y, hx_pos, hy_pos, hdel⟩ := hex_xy
    have hxy_ne : x ≠ y := by
      intro hxy; subst hxy
      apply hcase2
      intro k
      have := hdel k
      omega
    -- Every edge of G has endpoints {d, x}
    have hmonoG : ∀ u v, G.Adj u v →
        (G.degree u = d ∧ G.degree v = x) ∨ (G.degree u = x ∧ G.degree v = d) := by
      intro u v huv
      obtain ⟨u', v', huv', hm'⟩ := delta_of_edge heq hdeck huv
      have heq_xy : ∀ k : ℕ,
          (if G'.degree u' = k then (1 : ℤ) else 0) + (if G'.degree v' = k then 1 else 0) -
          (if G.degree u = k then 1 else 0) - (if G.degree v = k then 1 else 0) =
          (if k = d' then 1 else 0) + (if k = y then 1 else 0) -
          (if k = d then 1 else 0) - (if k = x then 1 else 0) := by
        intro k; linarith only [hm' k, hdel k]
      rcases hd u v huv with hu | hv
      · left; refine ⟨hu, ?_⟩
        rcases hd' u' v' huv' with hu' | hv'
        · have hx := heq_xy x; rw [hu, hu'] at hx
          exact ite_eq_of_delta hxy_ne hx
        · have hx := heq_xy x; rw [hu, hv', add_comm (if G'.degree u' = x then (1 : ℤ) else 0)] at hx
          exact ite_eq_of_delta hxy_ne hx
      · right; refine ⟨?_, hv⟩
        rcases hd' u' v' huv' with hu' | hv'
        · have hx := heq_xy x; rw [hv, hu', sub_right_comm] at hx
          exact ite_eq_of_delta hxy_ne hx
        · have hx := heq_xy x; rw [hv, hv', add_comm (if G'.degree u' = x then (1 : ℤ) else 0), sub_right_comm] at hx
          exact ite_eq_of_delta hxy_ne hx
    -- Every edge of G' has endpoints {d', y}
    have hmonoG' : ∀ u' v', G'.Adj u' v' →
        (G'.degree u' = d' ∧ G'.degree v' = y) ∨ (G'.degree u' = y ∧ G'.degree v' = d') := by
      intro u' v' huv'
      obtain ⟨u, v, huv, hm'⟩ := delta_of_edge heq.symm hdeck' huv'
      have heq_xy : ∀ k : ℕ,
          (if G.degree u = k then (1 : ℤ) else 0) + (if G.degree v = k then 1 else 0) -
          (if G'.degree u' = k then 1 else 0) - (if G'.degree v' = k then 1 else 0) =
          (if k = d then 1 else 0) + (if k = x then 1 else 0) -
          (if k = d' then 1 else 0) - (if k = y then 1 else 0) := by
        intro k; linarith only [hm' k, hdel k]
      rcases hd' u' v' huv' with hu' | hv'
      · left; refine ⟨hu', ?_⟩
        rcases hd u v huv with hu | hv
        · have hy := heq_xy y; rw [hu', hu] at hy
          exact ite_eq_of_delta hxy_ne.symm hy
        · have hy := heq_xy y; rw [hu', hv, add_comm (if G.degree u = y then (1 : ℤ) else 0)] at hy
          exact ite_eq_of_delta hxy_ne.symm hy
      · right; refine ⟨?_, hv'⟩
        rcases hd u v huv with hu | hv
        · have hy := heq_xy y; rw [hv', hu, sub_right_comm] at hy
          exact ite_eq_of_delta hxy_ne.symm hy
        · have hy := heq_xy y; rw [hv', hv, add_comm (if G.degree u = y then (1 : ℤ) else 0), sub_right_comm] at hy
          exact ite_eq_of_delta hxy_ne.symm hy
    -- Sort {d, x} as (a, b) with b ≤ a, and {d', y} as (a', b') with b' ≤ a'
    let a := max d x
    let b := min d x
    let a' := max d' y
    let b' := min d' y
    have hmonoG_ab : ∀ u v, G.Adj u v →
        (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a) := by
      intro u v huv
      rcases le_total d x with hdx | hxd
      · have ha : a = x := max_eq_right hdx
        have hb : b = d := min_eq_left hdx
        rw [ha, hb]; exact (hmonoG u v huv).symm
      · have ha : a = d := max_eq_left hxd
        have hb : b = x := min_eq_right hxd
        rw [ha, hb]; exact hmonoG u v huv
    have hmonoG'_ab : ∀ u v, G'.Adj u v →
        (G'.degree u = a' ∧ G'.degree v = b') ∨ (G'.degree u = b' ∧ G'.degree v = a') := by
      intro u v huv
      rcases le_total d' y with hdy | hyd
      · have ha : a' = y := max_eq_right hdy
        have hb : b' = d' := min_eq_left hdy
        rw [ha, hb]; exact (hmonoG' u v huv).symm
      · have ha : a' = d' := max_eq_left hyd
        have hb : b' = y := min_eq_right hyd
        rw [ha, hb]; exact hmonoG' u v huv
    have hdel_ab : ∀ k : ℕ, (cum G' k : ℤ) - (cum G k : ℤ) =
        (if k = a' then 1 else 0) + (if k = b' then 1 else 0) -
        (if k = a then 1 else 0) - (if k = b then 1 else 0) := by
      intro k
      have h1 : (if k = a then (1 : ℤ) else 0) + (if k = b then 1 else 0) =
          (if k = d then 1 else 0) + (if k = x then 1 else 0) := by
        rcases le_total d x with hdx | hxd
        · rw [show a = x from max_eq_right hdx, show b = d from min_eq_left hdx]; ring
        · rw [show a = d from max_eq_left hxd, show b = x from min_eq_right hxd]
      have h2 : (if k = a' then (1 : ℤ) else 0) + (if k = b' then 1 else 0) =
          (if k = d' then 1 else 0) + (if k = y then 1 else 0) := by
        rcases le_total d' y with hdy | hyd
        · rw [show a' = y from max_eq_right hdy, show b' = d' from min_eq_left hdy]; ring
        · rw [show a' = d' from max_eq_left hyd, show b' = y from min_eq_right hyd]
      linarith [hdel k, h1, h2]
    rcases le_total a' a with hle | hge
    · exact case1_impossible hmE heqE (le_min hd_pos hx_pos) (min_le_max)
        (le_min hd'_pos hy_pos) (min_le_max) hle hmonoG_ab hmonoG'_ab hdel_ab hne
    · exact case1_impossible (by omega) heqE.symm (le_min hd'_pos hy_pos) (min_le_max)
        (le_min hd_pos hx_pos) (min_le_max) hge hmonoG'_ab hmonoG_ab
        (fun k => by linarith [hdel_ab k]) (by obtain ⟨k, hk⟩ := hne; exact ⟨k, hk.symm⟩)

end OMA.P_mo_153208_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_153208_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_153208_R1_H2_R1_H2_R1_H2.solve_H2
