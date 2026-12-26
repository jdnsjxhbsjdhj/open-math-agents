import OMAStatements.S_e_dyn_mincut
import Mathlib

namespace OMA.S_e_dyn_mincut

open scoped BigOperators

instance instDecidableCrosses {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) :
    Decidable (Crosses S u v) := by
  unfold Crosses; infer_instance

lemma simpleDynGraph_ext {n : ℕ} {G₁ G₂ : SimpleDynGraph n}
    (h : ∀ a b, G₁.adj a b = G₂.adj a b) : G₁ = G₂ := by
  cases G₁; cases G₂
  have hf : _ = _ := funext fun a => funext fun b => h a b
  congr

/-! ### Section 1: Cut Symmetry, Submodularity & Posimodularity -/

lemma cutSize_compl {n : ℕ} (G : SimpleDynGraph n) (S : Finset (Fin n)) :
    cutSize G (Finset.univ \ S) = cutSize G S := by
  unfold cutSize cutEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hp ⊢
    rcases hp with ⟨hp1, hp2, hadj⟩
    have hp2' : p.2 ∈ S := by by_contra h; exact hp2 h
    refine ⟨hp2', hp1, ?_⟩
    rw [G.symm]; exact hadj
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂; simp_all
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    refine ⟨hq.2.1, fun h => h hq.1, ?_⟩
    rw [G.symm]; exact hq.2.2

lemma cutSize_eq_sum {n : ℕ} (G : SimpleDynGraph n) (S : Finset (Fin n)) :
    cutSize G S = ∑ p : Fin n × Fin n, if (p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true) then 1 else 0 := by
  unfold cutSize cutEdges
  rw [Finset.card_filter]

lemma cutSize_submodular {n : ℕ} (G : SimpleDynGraph n) (S T : Finset (Fin n)) :
    cutSize G (S ∪ T) + cutSize G (S ∩ T) ≤ cutSize G S + cutSize G T := by
  rw [cutSize_eq_sum, cutSize_eq_sum, cutSize_eq_sum, cutSize_eq_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.1 ∈ T <;>
    by_cases h3 : p.2 ∈ S <;> by_cases h4 : p.2 ∈ T <;>
    by_cases h5 : G.adj p.1 p.2 = true <;>
    simp [h1, h2, h3, h4, h5]

lemma cutSize_posimodular {n : ℕ} (G : SimpleDynGraph n) (S T : Finset (Fin n)) :
    cutSize G (S \ T) + cutSize G (T \ S) ≤ cutSize G S + cutSize G T := by
  let T' : Finset (Fin n) := Finset.univ \ T
  have h1 : S ∩ T' = S \ T := by
    ext x; simp [T']
  have h2 : Finset.univ \ (S ∪ T') = T \ S := by
    ext x; simp [T']; tauto
  have hsub := cutSize_submodular G S T'
  rw [h1] at hsub
  have hcompl1 : cutSize G (S ∪ T') = cutSize G (T \ S) := by
    rw [← cutSize_compl G (S ∪ T'), h2]
  have hcompl2 : cutSize G T' = cutSize G T := cutSize_compl G T
  rw [hcompl1, hcompl2] at hsub
  omega

/-! ### Section 2: Proper Cuts, Min-Degree Bound, Karger Bound & Connectivity -/

lemma properCuts_nonempty {n : ℕ} (hn : 2 ≤ n) : (properCuts n).Nonempty := by
  refine ⟨{(⟨0, by omega⟩ : Fin n)}, ?_⟩
  simp only [properCuts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Finset.singleton_nonempty _, by simp; omega⟩

lemma mem_properCuts_iff {n : ℕ} (S : Finset (Fin n)) :
    S ∈ properCuts n ↔ IsProperCut S := by
  simp [properCuts, IsProperCut]

lemma globalMinCut_le {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) {S : Finset (Fin n)}
    (hS : IsProperCut S) : globalMinCut G ≤ cutSize G S := by
  unfold globalMinCut
  have hne := properCuts_nonempty hn
  rw [dif_pos hne]
  exact Finset.inf'_le (cutSize G) ((mem_properCuts_iff S).2 hS)

lemma le_globalMinCut_iff {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) (k : ℕ) :
    k ≤ globalMinCut G ↔ ∀ S : Finset (Fin n), IsProperCut S → k ≤ cutSize G S := by
  unfold globalMinCut
  have hne := properCuts_nonempty hn
  rw [dif_pos hne, Finset.le_inf'_iff]
  simp [mem_properCuts_iff]

lemma exists_minCut {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) :
    ∃ S : Finset (Fin n), IsProperCut S ∧ cutSize G S = globalMinCut G := by
  unfold globalMinCut
  have hne := properCuts_nonempty hn
  rw [dif_pos hne]
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_inf' hne (cutSize G)
  exact ⟨S, (mem_properCuts_iff S).1 hS, hEq.symm⟩

lemma cutSize_singleton {n : ℕ} (G : SimpleDynGraph n) (v : Fin n) :
    cutSize G {v} = deg G v := by
  unfold cutSize cutEdges deg
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨rfl, _, hadj⟩
    exact hadj
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.trans hp₂.1.symm) h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨(v, w), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨?_, hw⟩
    intro hvw
    subst hvw
    rw [G.irrefl] at hw
    cases hw

lemma globalMinCut_le_deg {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) (v : Fin n) :
    globalMinCut G ≤ deg G v := by
  rw [← cutSize_singleton]
  exact globalMinCut_le hn G ⟨Finset.singleton_nonempty v, by simp; omega⟩

lemma sum_deg_eq_two_mul_edgeCount {n : ℕ} (G : SimpleDynGraph n) :
    ∑ v : Fin n, deg G v = 2 * edgeCount G := by
  have h1 : ∑ v : Fin n, deg G v =
      (Finset.univ.filter (fun p : Fin n × Fin n => G.adj p.1 p.2 = true)).card := by
    unfold deg
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
  rw [h1]
  let A := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.adj p.1 p.2 = true)
  let B := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ G.adj p.1 p.2 = true)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA.1 hpB.1
  have hunion : Finset.univ.filter (fun p : Fin n × Fin n => G.adj p.1 p.2 = true) = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · rw [heq, G.irrefl] at hadj; cases hadj
      · exact Or.inr ⟨hgt, hadj⟩
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by rw [G.symm]; exact hp.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp_all
    · intro q hq
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [B, hq.1, G.symm, hq.2], rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB, two_mul]
  rfl

lemma karger_edge_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) :
    n * globalMinCut G ≤ 2 * edgeCount G := by
  calc n * globalMinCut G
      = ∑ _v : Fin n, globalMinCut G := by simp
    _ ≤ ∑ v : Fin n, deg G v := Finset.sum_le_sum fun v _ => globalMinCut_le_deg hn G v
    _ = 2 * edgeCount G := sum_deg_eq_two_mul_edgeCount G

lemma globalMinCut_eq_zero_iff_not_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) :
    globalMinCut G = 0 ↔ ¬ GraphConnected G := by
  constructor
  · intro h0 hconn
    obtain ⟨S, ⟨⟨u, hu⟩, hcard⟩, hcut⟩ := exists_minCut hn G
    rw [h0] at hcut
    have hne_univ : S ≠ Finset.univ := by
      intro hU; rw [hU, Finset.card_univ, Fintype.card_fin] at hcard; omega
    obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
      by_contra hall
      push_neg at hall
      apply hne_univ
      ext x; simp [hall x]
    have hstay : ∀ {a b : Fin n}, Connected G a b → a ∈ S → b ∈ S := by
      intro a b hpath
      induction hpath with
      | refl => intro ha; exact ha
      | @tail b c _ hbc ih =>
        intro ha
        have hb : b ∈ S := ih ha
        by_contra hc
        have hmem : (b, c) ∈ cutEdges G S := by
          simp [cutEdges, hb, hc, hbc]
        have hpos : 0 < cutSize G S := Finset.card_pos.2 ⟨(b, c), hmem⟩
        omega
    exact hv (hstay (hconn u v) hu)
  · intro hnc
    unfold GraphConnected at hnc
    push_neg at hnc
    obtain ⟨u, v, huv⟩ := hnc
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun w => Connected G u w)
    have hu : u ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hv : v ∉ S := by simp [S, huv]
    have hcard : S.card < n := by
      have hss : S ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun hU => hv ?_⟩
        rw [hU]; exact Finset.mem_univ v
      simpa using Finset.card_lt_card hss
    have hcut0 : cutSize G S = 0 := by
      unfold cutSize
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp
      exact hp.2.1 (Relation.ReflTransGen.tail hp.1 hp.2.2)
    have hle := globalMinCut_le hn G ⟨⟨u, hu⟩, hcard⟩
    omega

/-! ### Section 3: Exact Fully Dynamic 1-Lipschitz Stability & Tight Update Characterization -/

lemma cutSize_insertEdge_eq {n : ℕ} (G : SimpleDynGraph n) (u v : Fin n) (S : Finset (Fin n)) :
    cutSize (G.insertEdge u v) S =
      cutSize G S + if (G.adj u v = false ∧ Crosses S u v) then 1 else 0 := by
  by_cases huv_eq : u = v
  · subst huv_eq
    have hnc : ¬ Crosses S u u := by unfold Crosses; tauto
    simp only [hnc, and_false, ↓reduceIte, add_zero]
    congr 1
    apply simpleDynGraph_ext
    intro a b
    simp only [SimpleDynGraph.insertEdge]
    by_cases hab : a = b
    · subst hab; simp [G.irrefl]
    · simp only [hab, ↓reduceIte]
      have h1 : (a == u && b == u) = false := by
        cases ha : (a == u) <;> cases hb : (b == u) <;> simp_all [beq_iff_eq]
      simp [h1]
  · by_cases hadj : G.adj u v = true
    · have hadj_ne : ¬ (G.adj u v = false) := by simp [hadj]
      simp only [hadj_ne, false_and, ↓reduceIte, add_zero]
      congr 1
      apply simpleDynGraph_ext
      intro a b
      simp only [SimpleDynGraph.insertEdge]
      by_cases hab : a = b
      · subst hab; simp [G.irrefl]
      · simp only [hab, ↓reduceIte]
        by_cases h1 : a = u ∧ b = v
        · rcases h1 with ⟨rfl, rfl⟩; simp [hadj]
        · by_cases h2 : a = v ∧ b = u
          · rcases h2 with ⟨rfl, rfl⟩; rw [G.symm]; simp [hadj]
          · have hb1 : (a == u && b == v) = false := by
              cases ha : (a == u) <;> cases hb : (b == v) <;> simp_all [beq_iff_eq]
            have hb2 : (a == v && b == u) = false := by
              cases ha : (a == v) <;> cases hb : (b == u) <;> simp_all [beq_iff_eq]
            simp [hb1, hb2]
    · have hadjF : G.adj u v = false := by
        cases h : G.adj u v <;> simp_all
      have hadjF' : G.adj v u = false := by rw [G.symm]; exact hadjF
      by_cases hcross : Crosses S u v
      · simp only [hadjF, hcross, and_self, ↓reduceIte]
        rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
        · have hEq : cutEdges (G.insertEdge u v) S = insert (u, v) (cutEdges G S) := by
            ext p
            simp only [cutEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [SimpleDynGraph.insertEdge]
            constructor
            · rintro ⟨hp1, hp2, h⟩
              have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
              simp only [hne, ↓reduceIte] at h
              by_cases h1 : p.1 = u ∧ p.2 = v
              · left; exact Prod.ext h1.1 h1.2
              · right
                have h2 : ¬ (p.1 = v ∧ p.2 = u) := fun ⟨hv1, _⟩ => hvS (hv1 ▸ hp1)
                have hb1 : (p.1 == u && p.2 == v) = false := by
                  cases ha : (p.1 == u) <;> cases hb : (p.2 == v) <;> simp_all [beq_iff_eq]
                have hb2 : (p.1 == v && p.2 == u) = false := by
                  cases ha : (p.1 == v) <;> cases hb : (p.2 == u) <;> simp_all [beq_iff_eq]
                simp [hb1, hb2] at h
                exact ⟨hp1, hp2, h⟩
            · rintro (rfl | ⟨hp1, hp2, h⟩)
              · exact ⟨huS, hvS, by simp [huv_eq]⟩
              · have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
                exact ⟨hp1, hp2, by simp [hne, h]⟩
          have hnotmem : (u, v) ∉ cutEdges G S := by
            simp [cutEdges, hadjF]
          unfold cutSize
          rw [hEq, Finset.card_insert_of_notMem hnotmem]
        · have hEq : cutEdges (G.insertEdge u v) S = insert (v, u) (cutEdges G S) := by
            ext p
            simp only [cutEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [SimpleDynGraph.insertEdge]
            constructor
            · rintro ⟨hp1, hp2, h⟩
              have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
              simp only [hne, ↓reduceIte] at h
              by_cases h2 : p.1 = v ∧ p.2 = u
              · left; exact Prod.ext h2.1 h2.2
              · right
                have h1 : ¬ (p.1 = u ∧ p.2 = v) := fun ⟨hu1, _⟩ => huS (hu1 ▸ hp1)
                have hb1 : (p.1 == u && p.2 == v) = false := by
                  cases ha : (p.1 == u) <;> cases hb : (p.2 == v) <;> simp_all [beq_iff_eq]
                have hb2 : (p.1 == v && p.2 == u) = false := by
                  cases ha : (p.1 == v) <;> cases hb : (p.2 == u) <;> simp_all [beq_iff_eq]
                simp [hb1, hb2] at h
                exact ⟨hp1, hp2, h⟩
            · rintro (rfl | ⟨hp1, hp2, h⟩)
              · exact ⟨hvS, huS, by simp [Ne.symm huv_eq]⟩
              · have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
                exact ⟨hp1, hp2, by simp [hne, h]⟩
          have hnotmem : (v, u) ∉ cutEdges G S := by
            simp [cutEdges, hadjF']
          unfold cutSize
          rw [hEq, Finset.card_insert_of_notMem hnotmem]
      · simp only [hadjF, hcross, and_false, ↓reduceIte, add_zero]
        unfold cutSize
        congr 1
        ext p
        simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [SimpleDynGraph.insertEdge]
        constructor
        · rintro ⟨hp1, hp2, h⟩
          have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
          simp only [hne, ↓reduceIte] at h
          have h1 : ¬ (p.1 = u ∧ p.2 = v) := fun ⟨hu1, hv2⟩ => hcross (Or.inl ⟨hu1 ▸ hp1, hv2 ▸ hp2⟩)
          have h2 : ¬ (p.1 = v ∧ p.2 = u) := fun ⟨hv1, hu2⟩ => hcross (Or.inr ⟨hv1 ▸ hp1, hu2 ▸ hp2⟩)
          have hb1 : (p.1 == u && p.2 == v) = false := by
            cases ha : (p.1 == u) <;> cases hb : (p.2 == v) <;> simp_all [beq_iff_eq]
          have hb2 : (p.1 == v && p.2 == u) = false := by
            cases ha : (p.1 == v) <;> cases hb : (p.2 == u) <;> simp_all [beq_iff_eq]
          simp [hb1, hb2] at h
          exact ⟨hp1, hp2, h⟩
        · rintro ⟨hp1, hp2, h⟩
          have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
          exact ⟨hp1, hp2, by simp [hne, h]⟩

lemma cutSize_deleteEdge_eq {n : ℕ} (G : SimpleDynGraph n) (u v : Fin n) (S : Finset (Fin n)) :
    cutSize G S =
      cutSize (G.deleteEdge u v) S + if (G.adj u v = true ∧ Crosses S u v) then 1 else 0 := by
  by_cases hadj : G.adj u v = true
  · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    by_cases hcross : Crosses S u v
    · simp only [hadj, hcross, and_self, ↓reduceIte]
      rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
      · have hEq : cutEdges G S = insert (u, v) (cutEdges (G.deleteEdge u v) S) := by
          ext p
          simp only [cutEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [SimpleDynGraph.deleteEdge]
          constructor
          · rintro ⟨hp1, hp2, h⟩
            by_cases h1 : p.1 = u ∧ p.2 = v
            · left; exact Prod.ext h1.1 h1.2
            · right
              have h2 : ¬ (p.1 = v ∧ p.2 = u) := fun ⟨hv1, _⟩ => hvS (hv1 ▸ hp1)
              have hb1 : (p.1 == u && p.2 == v) = false := by
                cases ha : (p.1 == u) <;> cases hb : (p.2 == v) <;> simp_all [beq_iff_eq]
              have hb2 : (p.1 == v && p.2 == u) = false := by
                cases ha : (p.1 == v) <;> cases hb : (p.2 == u) <;> simp_all [beq_iff_eq]
              exact ⟨hp1, hp2, by simp [h, hb1, hb2]⟩
          · rintro (rfl | ⟨hp1, hp2, h⟩)
            · exact ⟨huS, hvS, hadj⟩
            · simp only [Bool.and_eq_true] at h
              exact ⟨hp1, hp2, h.1⟩
        have hnotmem : (u, v) ∉ cutEdges (G.deleteEdge u v) S := by
          simp [cutEdges, SimpleDynGraph.deleteEdge]
        unfold cutSize
        rw [hEq, Finset.card_insert_of_notMem hnotmem]
      · have hEq : cutEdges G S = insert (v, u) (cutEdges (G.deleteEdge u v) S) := by
          ext p
          simp only [cutEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [SimpleDynGraph.deleteEdge]
          constructor
          · rintro ⟨hp1, hp2, h⟩
            by_cases h2 : p.1 = v ∧ p.2 = u
            · left; exact Prod.ext h2.1 h2.2
            · right
              have h1 : ¬ (p.1 = u ∧ p.2 = v) := fun ⟨hu1, _⟩ => huS (hu1 ▸ hp1)
              have hb1 : (p.1 == u && p.2 == v) = false := by
                cases ha : (p.1 == u) <;> cases hb : (p.2 == v) <;> simp_all [beq_iff_eq]
              have hb2 : (p.1 == v && p.2 == u) = false := by
                cases ha : (p.1 == v) <;> cases hb : (p.2 == u) <;> simp_all [beq_iff_eq]
              exact ⟨hp1, hp2, by simp [h, hb1, hb2]⟩
          · rintro (rfl | ⟨hp1, hp2, h⟩)
            · exact ⟨hvS, huS, hadj'⟩
            · simp only [Bool.and_eq_true] at h
              exact ⟨hp1, hp2, h.1⟩
        have hnotmem : (v, u) ∉ cutEdges (G.deleteEdge u v) S := by
          simp [cutEdges, SimpleDynGraph.deleteEdge]
        unfold cutSize
        rw [hEq, Finset.card_insert_of_notMem hnotmem]
    · simp only [hadj, hcross, and_false, ↓reduceIte, add_zero]
      unfold cutSize
      congr 1
      ext p
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [SimpleDynGraph.deleteEdge]
      constructor
      · rintro ⟨hp1, hp2, h⟩
        have h1 : ¬ (p.1 = u ∧ p.2 = v) := fun ⟨hu1, hv2⟩ => hcross (Or.inl ⟨hu1 ▸ hp1, hv2 ▸ hp2⟩)
        have h2 : ¬ (p.1 = v ∧ p.2 = u) := fun ⟨hv1, hu2⟩ => hcross (Or.inr ⟨hv1 ▸ hp1, hu2 ▸ hp2⟩)
        have hb1 : (p.1 == u && p.2 == v) = false := by
          cases ha : (p.1 == u) <;> cases hb : (p.2 == v) <;> simp_all [beq_iff_eq]
        have hb2 : (p.1 == v && p.2 == u) = false := by
          cases ha : (p.1 == v) <;> cases hb : (p.2 == u) <;> simp_all [beq_iff_eq]
        exact ⟨hp1, hp2, by simp [h, hb1, hb2]⟩
      · rintro ⟨hp1, hp2, h⟩
        simp only [Bool.and_eq_true] at h
        exact ⟨hp1, hp2, h.1⟩
  · simp only [hadj, false_and, ↓reduceIte, add_zero]
    have hadjF : G.adj u v = false := by cases h : G.adj u v <;> simp_all
    have hadjF' : G.adj v u = false := by rw [G.symm]; exact hadjF
    congr 1
    apply simpleDynGraph_ext
    intro a b
    simp only [SimpleDynGraph.deleteEdge]
    by_cases h1 : a = u ∧ b = v
    · rcases h1 with ⟨rfl, rfl⟩; simp [hadjF]
    · by_cases h2 : a = v ∧ b = u
      · rcases h2 with ⟨rfl, rfl⟩; simp [hadjF']
      · have hb1 : (a == u && b == v) = false := by
          cases ha : (a == u) <;> cases hb : (b == v) <;> simp_all [beq_iff_eq]
        have hb2 : (a == v && b == u) = false := by
          cases ha : (a == v) <;> cases hb : (b == u) <;> simp_all [beq_iff_eq]
        simp [hb1, hb2]

lemma dynamic_insert_stability {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) (u v : Fin n) :
    globalMinCut G ≤ globalMinCut (G.insertEdge u v) ∧
    globalMinCut (G.insertEdge u v) ≤ globalMinCut G + 1 ∧
    (globalMinCut (G.insertEdge u v) = globalMinCut G + 1 ↔
      G.adj u v = false ∧ ∀ S, IsProperCut S → cutSize G S = globalMinCut G → Crosses S u v) := by
  have hge : globalMinCut G ≤ globalMinCut (G.insertEdge u v) := by
    rw [le_globalMinCut_iff hn]
    intro S hS
    have h1 := globalMinCut_le hn G hS
    have h2 := cutSize_insertEdge_eq G u v S
    omega
  have hle : globalMinCut (G.insertEdge u v) ≤ globalMinCut G + 1 := by
    obtain ⟨S, hS, hEq⟩ := exists_minCut hn G
    have h1 := globalMinCut_le hn (G.insertEdge u v) hS
    have h2 := cutSize_insertEdge_eq G u v S
    split_ifs at h2 <;> omega
  refine ⟨hge, hle, ?_⟩
  constructor
  · intro hinc
    obtain ⟨S₀, hS₀, hEq₀⟩ := exists_minCut hn G
    have h1₀ := globalMinCut_le hn (G.insertEdge u v) hS₀
    have h2₀ := cutSize_insertEdge_eq G u v S₀
    have hadjF : G.adj u v = false := by
      by_contra h
      simp only [h, false_and, ↓reduceIte, add_zero] at h2₀
      omega
    refine ⟨hadjF, fun S hS hEq => ?_⟩
    have h1 := globalMinCut_le hn (G.insertEdge u v) hS
    have h2 := cutSize_insertEdge_eq G u v S
    by_contra hnc
    simp only [hnc, and_false, ↓reduceIte, add_zero] at h2
    omega
  · rintro ⟨hadjF, hall⟩
    have hge1 : globalMinCut G + 1 ≤ globalMinCut (G.insertEdge u v) := by
      rw [le_globalMinCut_iff hn]
      intro S hS
      have h1 := globalMinCut_le hn G hS
      have h2 := cutSize_insertEdge_eq G u v S
      by_cases hEq : cutSize G S = globalMinCut G
      · have hcr := hall S hS hEq
        simp only [hadjF, hcr, and_self, ↓reduceIte] at h2
        omega
      · omega
    omega

lemma dynamic_delete_stability {n : ℕ} (hn : 2 ≤ n) (G : SimpleDynGraph n) (u v : Fin n) :
    globalMinCut (G.deleteEdge u v) ≤ globalMinCut G ∧
    globalMinCut G ≤ globalMinCut (G.deleteEdge u v) + 1 ∧
    (globalMinCut (G.deleteEdge u v) + 1 = globalMinCut G ↔
      G.adj u v = true ∧ ∃ S, IsProperCut S ∧ cutSize G S = globalMinCut G ∧ Crosses S u v) := by
  have hle : globalMinCut (G.deleteEdge u v) ≤ globalMinCut G := by
    obtain ⟨S, hS, hEq⟩ := exists_minCut hn G
    have h1 := globalMinCut_le hn (G.deleteEdge u v) hS
    have h2 := cutSize_deleteEdge_eq G u v S
    omega
  have hge : globalMinCut G ≤ globalMinCut (G.deleteEdge u v) + 1 := by
    obtain ⟨S, hS, hEq⟩ := exists_minCut hn (G.deleteEdge u v)
    have h1 := globalMinCut_le hn G hS
    have h2 := cutSize_deleteEdge_eq G u v S
    split_ifs at h2 <;> omega
  refine ⟨hle, hge, ?_⟩
  constructor
  · intro hdec
    obtain ⟨S, hS, hEq⟩ := exists_minCut hn (G.deleteEdge u v)
    have h1 := globalMinCut_le hn G hS
    have h2 := cutSize_deleteEdge_eq G u v S
    by_cases hcond : G.adj u v = true ∧ Crosses S u v
    · rw [if_pos hcond] at h2
      exact ⟨hcond.1, S, hS, by omega, hcond.2⟩
    · rw [if_neg hcond] at h2
      omega
  · rintro ⟨hadjT, S, hS, hEq, hcr⟩
    have h1 := globalMinCut_le hn (G.deleteEdge u v) hS
    have h2 := cutSize_deleteEdge_eq G u v S
    simp only [hadjT, hcr, and_self, ↓reduceIte] at h2
    omega

/-! ### Section 4: Exact `O(log n)` Worst-Case Incremental Min-Cut Positivity & Forest Min-Cut Structure -/

lemma connected_refl {n : ℕ} (G : SimpleDynGraph n) (u : Fin n) : Connected G u u :=
  Relation.ReflTransGen.refl

lemma connected_trans {n : ℕ} {G : SimpleDynGraph n} {u v w : Fin n}
    (h1 : Connected G u v) (h2 : Connected G v w) : Connected G u w :=
  Relation.ReflTransGen.trans h1 h2

lemma connected_symm {n : ℕ} {G : SimpleDynGraph n} {u v : Fin n} (h : Connected G u v) :
    Connected G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hcb : G.adj c b = true := by rw [G.symm c b]; exact hbc
    exact Relation.ReflTransGen.head hcb ih

lemma adj_le_insertEdge {n : ℕ} (G : SimpleDynGraph n) (u v a b : Fin n)
    (h : G.adj a b = true) : (G.insertEdge u v).adj a b = true := by
  unfold SimpleDynGraph.insertEdge
  dsimp only
  have hne : a ≠ b := by
    intro heq; subst heq; rw [G.irrefl] at h; cases h
  simp [hne, h]

lemma connected_mono {n : ℕ} {G₁ G₂ : SimpleDynGraph n}
    (hsub : ∀ a b, G₁.adj a b = true → G₂.adj a b = true)
    {u v : Fin n} (h : Connected G₁ u v) : Connected G₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hsub _ _ hbc)

lemma connected_insertEdge_self {n : ℕ} (G : SimpleDynGraph n) (u v : Fin n) :
    Connected (G.insertEdge u v) u v := by
  by_cases huv : u = v
  · subst huv; exact connected_refl _ _
  · refine Relation.ReflTransGen.single ?_
    unfold SimpleDynGraph.insertEdge
    simp [huv]

lemma connected_insertEdge_iff {n : ℕ} (G : SimpleDynGraph n) (u v a b : Fin n) :
    Connected (G.insertEdge u v) a b ↔
      Connected G a b ∨
      (Connected G a u ∧ Connected G v b) ∨
      (Connected G a v ∧ Connected G u b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (connected_refl G a)
    | @tail x y _ hxy ih =>
      unfold SimpleDynGraph.insertEdge at hxy
      dsimp only at hxy
      by_cases heq : x = y
      · simp [heq] at hxy
      · simp only [heq, ↓reduceIte] at hxy
        have hstep : G.adj x y = true ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
          cases h1 : G.adj x y <;> cases h2 : (x == u) <;> cases h3 : (y == v) <;>
            cases h4 : (x == v) <;> cases h5 : (y == u) <;> simp_all [beq_iff_eq]
        rcases hstep with hadj | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hxyG : Connected G x y := Relation.ReflTransGen.single hadj
          rcases ih with hax | ⟨hau, hvx⟩ | ⟨hav, hux⟩
          · exact Or.inl (connected_trans hax hxyG)
          · exact Or.inr (Or.inl ⟨hau, connected_trans hvx hxyG⟩)
          · exact Or.inr (Or.inr ⟨hav, connected_trans hux hxyG⟩)
        · rcases ih with hax | ⟨hau, _⟩ | ⟨hav, _⟩
          · exact Or.inr (Or.inl ⟨hax, connected_refl G y⟩)
          · exact Or.inr (Or.inl ⟨hau, connected_refl G y⟩)
          · exact Or.inl (connected_trans hav (connected_refl G y))
        · rcases ih with hax | ⟨hau, _⟩ | ⟨hav, _⟩
          · exact Or.inr (Or.inr ⟨hax, connected_refl G y⟩)
          · exact Or.inl (connected_trans hau (connected_refl G y))
          · exact Or.inr (Or.inr ⟨hav, connected_refl G y⟩)
  · rintro (hab | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
    · exact connected_mono (adj_le_insertEdge G u v) hab
    · exact connected_trans (connected_mono (adj_le_insertEdge G u v) hau)
        (connected_trans (connected_insertEdge_self G u v)
          (connected_mono (adj_le_insertEdge G u v) hvb))
    · exact connected_trans (connected_mono (adj_le_insertEdge G u v) hav)
        (connected_trans (connected_symm (connected_insertEdge_self G u v))
          (connected_mono (adj_le_insertEdge G u v) hub))

/-- Invariant for `DynMinCutDSU` tracking exact connectivity, Union-By-Size height bound,
and exact component count `comps = #{roots}`. -/
structure DSUInv {n : ℕ} (G : SimpleDynGraph n) (S : DynMinCutDSU n) : Prop where
  root_of_iter : ∀ u : Fin n, ∃ k ≤ n, (S.parent^[k] u) = S.parent (S.parent^[k] u)
  sz_pos : ∀ u : Fin n, 1 ≤ S.sz u
  sz_doubling : ∀ u : Fin n, S.parent u ≠ u → 2 * S.sz u ≤ S.sz (S.parent u)
  sz_sum_roots : ∑ r ∈ Finset.univ.filter (fun r : Fin n => S.parent r = r), S.sz r = n
  conn_iff : ∀ u v : Fin n, (S.find u).1 = (S.find v).1 ↔ Connected G u v
  comps_eq : S.comps = (Finset.univ.filter (fun r : Fin n => S.parent r = r)).card

lemma findRootFuel_root {n : ℕ} (parent : Fin n → Fin n) (fuel : ℕ) (u : Fin n)
    (h : parent u = u) : findRootFuel parent (fuel + 1) u = (u, 0) := by
  simp [findRootFuel, h]

lemma findRootFuel_step {n : ℕ} (parent : Fin n → Fin n) (fuel : ℕ) (u : Fin n)
    (h : parent u ≠ u) :
    findRootFuel parent (fuel + 1) u =
      ((findRootFuel parent fuel (parent u)).1, (findRootFuel parent fuel (parent u)).2 + 1) := by
  simp [findRootFuel, h]

lemma findRootFuel_eq_of_iter {n : ℕ} (parent : Fin n → Fin n) :
    ∀ (k fuel : ℕ) (u : Fin n),
      k ≤ fuel →
      parent (parent^[k] u) = parent^[k] u →
      (findRootFuel parent fuel u).1 = parent^[k] u ∧
      (findRootFuel parent fuel u).2 ≤ k ∧
      parent (findRootFuel parent fuel u).1 = (findRootFuel parent fuel u).1 ∧
      parent^[((findRootFuel parent fuel u).2)] u = (findRootFuel parent fuel u).1 := by
  intro k
  induction k with
  | zero =>
    intro fuel u _ hfix
    cases fuel with
    | zero => exact ⟨rfl, le_rfl, hfix, rfl⟩
    | succ f =>
      simp only [Function.iterate_zero, id_eq] at hfix ⊢
      rw [findRootFuel_root parent f u hfix]
      exact ⟨rfl, le_rfl, hfix, rfl⟩
  | succ k ih =>
    intro fuel u hle hfix
    cases fuel with
    | zero => omega
    | succ f =>
      by_cases hpu : parent u = u
      · rw [findRootFuel_root parent f u hpu]
        have hiter : ∀ m, parent^[m] u = u := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, hpu]
        rw [hiter (k + 1)]
        exact ⟨rfl, Nat.zero_le _, hpu, rfl⟩
      · rw [findRootFuel_step parent f u hpu]
        have hfix' : parent (parent^[k] (parent u)) = parent^[k] (parent u) := by
          simpa [Function.iterate_succ_apply] using hfix
        obtain ⟨h1, h2, h3, h4⟩ := ih f (parent u) (Nat.le_of_succ_le_succ hle) hfix'
        refine ⟨?_, Nat.succ_le_succ h2, h3, ?_⟩
        · simpa [Function.iterate_succ_apply] using h1
        · simpa [Function.iterate_succ_apply] using h4

lemma find_props {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n} (hinv : DSUInv G S) (u : Fin n) :
    S.parent (S.find u).1 = (S.find u).1 ∧
    S.parent^[(S.find u).2] u = (S.find u).1 ∧
    (∀ i < (S.find u).2, S.parent (S.parent^[i] u) ≠ S.parent^[i] u) := by
  obtain ⟨k, hk, hfix⟩ := hinv.root_of_iter u
  obtain ⟨_, _, hroot, hiter⟩ := findRootFuel_eq_of_iter S.parent k n u hk hfix.symm
  refine ⟨hroot, hiter, ?_⟩
  intro i hi hfixi
  have hle : i ≤ n := by
    have : (S.find u).2 ≤ k := (findRootFuel_eq_of_iter S.parent k n u hk hfix.symm).2.1
    omega
  have h2 := (findRootFuel_eq_of_iter S.parent i n u hle hfixi).2.1
  change (S.find u).2 ≤ i at h2
  omega

lemma sz_pow_le {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n} (hinv : DSUInv G S) (u : Fin n) :
    ∀ m, (∀ i < m, S.parent (S.parent^[i] u) ≠ S.parent^[i] u) →
      2 ^ m * S.sz u ≤ S.sz (S.parent^[m] u) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hne
    have h1 := ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))
    have h2 := hinv.sz_doubling (S.parent^[m] u) (hne m (Nat.lt_succ_self m))
    rw [Function.iterate_succ_apply']
    calc 2 ^ (m + 1) * S.sz u = 2 * (2 ^ m * S.sz u) := by ring
      _ ≤ 2 * S.sz (S.parent^[m] u) := Nat.mul_le_mul_left 2 h1
      _ ≤ S.sz (S.parent (S.parent^[m] u)) := h2

lemma sz_root_le_n {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n} (hinv : DSUInv G S)
    {r : Fin n} (hr : S.parent r = r) : S.sz r ≤ n := by
  have hmem : r ∈ Finset.univ.filter (fun x : Fin n => S.parent x = x) := by simp [hr]
  have hle := Finset.single_le_sum (f := S.sz) (fun _ _ => Nat.zero_le _) hmem
  exact hle.trans (le_of_eq hinv.sz_sum_roots)

lemma find_hops_le_log {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n} (hinv : DSUInv G S)
    (u : Fin n) : (S.find u).2 ≤ Nat.log 2 n := by
  obtain ⟨hroot, hiter, hne⟩ := find_props hinv u
  have hpow := sz_pow_le hinv u (S.find u).2 hne
  rw [hiter] at hpow
  have hszu := hinv.sz_pos u
  have hszr := sz_root_le_n hinv hroot
  have h2pow : 2 ^ (S.find u).2 ≤ n := by
    calc 2 ^ (S.find u).2 = 2 ^ (S.find u).2 * 1 := (mul_one _).symm
      _ ≤ 2 ^ (S.find u).2 * S.sz u := Nat.mul_le_mul_left _ hszu
      _ ≤ S.sz (S.find u).1 := hpow
      _ ≤ n := hszr
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) h2pow
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).2 h2pow

lemma find_of_root {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n} (hinv : DSUInv G S)
    {r : Fin n} (hr : S.parent r = r) : (S.find r).1 = r := by
  have h := (findRootFuel_eq_of_iter S.parent 0 n r (Nat.zero_le n) hr).1
  simpa [DynMinCutDSU.find] using h

lemma init_inv (n : ℕ) : DSUInv (SimpleDynGraph.empty n) (DynMinCutDSU.init n) where
  root_of_iter := fun u => ⟨0, Nat.zero_le n, rfl⟩
  sz_pos := fun _ => le_rfl
  sz_doubling := fun _ h => (h rfl).elim
  sz_sum_roots := by simp [DynMinCutDSU.init]
  conn_iff := fun u v => by
    have hfind : ∀ x : Fin n, ((DynMinCutDSU.init n).find x).1 = x := by
      intro x
      exact (findRootFuel_eq_of_iter (DynMinCutDSU.init n).parent 0 n x (Nat.zero_le n) rfl).1
    rw [hfind u, hfind v]
    constructor
    · rintro rfl; exact Relation.ReflTransGen.refl
    · intro h
      induction h with
      | refl => rfl
      | tail _ hbc _ => simp [SimpleDynGraph.empty] at hbc
  comps_eq := by simp [DynMinCutDSU.init]

/-- Link root `rSmall` under root `rBig` and update `sz` and `comps`. -/
lemma link_preserves_inv {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n} (hinv : DSUInv G S)
    (u v rSmall rBig : Fin n)
    (hru : (S.find u).1 = rSmall ∨ (S.find u).1 = rBig)
    (hrv : (S.find v).1 = rSmall ∨ (S.find v).1 = rBig)
    (hpair : (S.find u).1 ≠ (S.find v).1)
    (hne : rSmall ≠ rBig)
    (hrootS : S.parent rSmall = rSmall)
    (hrootB : S.parent rBig = rBig)
    (hszle : S.sz rSmall ≤ S.sz rBig) :
    let S' : DynMinCutDSU n :=
      { parent := fun x => if x = rSmall then rBig else S.parent x
        sz := fun x => if x = rBig then S.sz rBig + S.sz rSmall else S.sz x
        comps := S.comps - 1 }
    DSUInv (G.insertEdge u v) S' := by
  intro S'
  have hiter_preserve : ∀ (x : Fin n) (m : ℕ),
      (∀ i < m, S.parent^[i] x ≠ rSmall) →
      S'.parent^[m] x = S.parent^[m] x := by
    intro x m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hne'
      have hprev := ih (fun i hi => hne' i (Nat.lt_succ_of_lt hi))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
      have hm := hne' m (Nat.lt_succ_self m)
      simp [S', hm]
  have hroots_eq : Finset.univ.filter (fun r : Fin n => S'.parent r = r) =
      (Finset.univ.filter (fun r : Fin n => S.parent r = r)).erase rSmall := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S']
    by_cases hr : r = rSmall
    · subst hr; simp [hne.symm]
    · simp [hr]
  have hrS_mem : rSmall ∈ Finset.univ.filter (fun r : Fin n => S.parent r = r) := by
    simp [hrootS]
  have hrB_mem : rBig ∈ (Finset.univ.filter (fun r : Fin n => S.parent r = r)).erase rSmall := by
    simp [Finset.mem_erase, hne.symm, hrootB]
  have hroot_iter_new : ∀ x : Fin n,
      let k := (S.find x).2
      let rx := (S.find x).1
      (rx ≠ rSmall → S'.parent^[k] x = rx ∧ S'.parent rx = rx ∧ k ≤ n) ∧
      (rx = rSmall → S'.parent^[k + 1] x = rBig ∧ S'.parent rBig = rBig ∧ k + 1 ≤ n) := by
    intro x
    obtain ⟨hrootx, hiterx, hnex⟩ := find_props hinv x
    have havoid : ∀ i < (S.find x).2, S.parent^[i] x ≠ rSmall := by
      intro i hi heq
      have hbad := hnex i hi
      rw [heq, hrootS] at hbad
      exact hbad rfl
    have hiter_k : S'.parent^[(S.find x).2] x = (S.find x).1 := by
      rw [hiter_preserve x (S.find x).2 havoid, hiterx]
    have hk_le : (S.find x).2 ≤ Nat.log 2 n := find_hops_le_log hinv x
    have hlog_lt : ∀ m, 2 ≤ m → Nat.log 2 m + 1 ≤ m := by
      intro m hm
      have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hlt : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_two_pow_self
      omega
    have hn_ge2 : 2 ≤ n := by
      have hcard : 2 ≤ (Finset.univ.filter (fun r : Fin n => S.parent r = r)).card := by
        have hsub : ({rSmall, rBig} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun r : Fin n => S.parent r = r) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hrootS, hrootB]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this
        exact this
      have hle_n : (Finset.univ.filter (fun r : Fin n => S.parent r = r)).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega
    have hln := hlog_lt n hn_ge2
    refine ⟨fun hneS => ?_, fun heqS => ?_⟩
    · refine ⟨hiter_k, ?_, by omega⟩
      simp [S', hneS, hrootx]
    · refine ⟨?_, ?_, by omega⟩
      · rw [Function.iterate_succ_apply', hiter_k, heqS]
        simp [S']
      · simp [S', hne.symm, hrootB]
  have hfind_new : ∀ x : Fin n,
      (S'.find x).1 = if (S.find x).1 = rSmall then rBig else (S.find x).1 := by
    intro x
    obtain ⟨hcase1, hcase2⟩ := hroot_iter_new x
    by_cases hrx : (S.find x).1 = rSmall
    · obtain ⟨hiter, hfix, hle⟩ := hcase2 hrx
      have hf := (findRootFuel_eq_of_iter S'.parent ((S.find x).2 + 1) n x hle (by rw [hiter]; exact hfix)).1
      rw [if_pos hrx]
      exact hf.trans hiter
    · obtain ⟨hiter, hfix, hle⟩ := hcase1 hrx
      have hf := (findRootFuel_eq_of_iter S'.parent (S.find x).2 n x hle (by rw [hiter]; exact hfix)).1
      rw [if_neg hrx]
      exact hf.trans hiter
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hcase1, hcase2⟩ := hroot_iter_new x
    by_cases hrx : (S.find x).1 = rSmall
    · obtain ⟨hiter, hfix, hle⟩ := hcase2 hrx
      exact ⟨(S.find x).2 + 1, hle, by rw [hiter, hfix]⟩
    · obtain ⟨hiter, hfix, hle⟩ := hcase1 hrx
      exact ⟨(S.find x).2, hle, by rw [hiter, hfix]⟩
  · intro x
    dsimp only [S']
    have hx := hinv.sz_pos x
    have hB := hinv.sz_pos rBig
    split_ifs <;> omega
  · intro x hpx
    dsimp only [S'] at hpx ⊢
    by_cases hxS : x = rSmall
    · rw [hxS]
      simp only [↓reduceIte, hne]
      omega
    · simp only [hxS, ↓reduceIte] at hpx ⊢
      have hdoub := hinv.sz_doubling x hpx
      have hxB : x ≠ rBig := by
        intro heq; subst heq; exact hpx hrootB
      simp only [hxB, ↓reduceIte]
      split_ifs with hpB
      · rw [hpB] at hdoub; omega
      · omega
  · rw [hroots_eq]
    have hsum1 : ∑ r ∈ (Finset.univ.filter (fun r : Fin n => S.parent r = r)).erase rSmall, S'.sz r =
        (∑ r ∈ (Finset.univ.filter (fun r : Fin n => S.parent r = r)).erase rSmall, S.sz r) + S.sz rSmall := by
      rw [← Finset.add_sum_erase _ S'.sz hrB_mem, ← Finset.add_sum_erase _ S.sz hrB_mem]
      have hrest : ∀ z ∈ ((Finset.univ.filter (fun r : Fin n => S.parent r = r)).erase rSmall).erase rBig,
          S'.sz z = S.sz z := by
        intro z hz
        simp only [Finset.mem_erase] at hz
        simp [S', hz.1]
      rw [Finset.sum_congr rfl hrest]
      dsimp only [S']
      simp only [↓reduceIte]
      ring
    rw [hsum1]
    have hsum0 : ∑ r ∈ Finset.univ.filter (fun r : Fin n => S.parent r = r), S.sz r = n :=
      hinv.sz_sum_roots
    rw [← Finset.add_sum_erase _ S.sz hrS_mem] at hsum0
    omega
  · intro a b
    rw [hfind_new a, hfind_new b, connected_insertEdge_iff]
    rw [← hinv.conn_iff a b, ← hinv.conn_iff a u, ← hinv.conn_iff v b,
        ← hinv.conn_iff a v, ← hinv.conn_iff u b]
    rcases hru with hruS | hruB <;> rcases hrv with hrvS | hrvB
    · exact (hpair (hruS.trans hrvS.symm)).elim
    · rw [hruS, hrvB]
      by_cases ha : (S.find a).1 = rSmall <;> by_cases hb : (S.find b).1 = rSmall
      · simp [ha, hb]
      · rw [if_pos ha, if_neg hb]
        constructor
        · intro heq; right; left; exact ⟨ha, heq⟩
        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
          · exact (hb (ha ▸ h.symm)).elim
          · exact h
          · exact (hne (ha ▸ h)).elim
      · rw [if_neg ha, if_pos hb]
        constructor
        · intro heq; right; right; exact ⟨heq, hb.symm⟩
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact (ha (hb ▸ h)).elim
          · exact (ha h).elim
          · exact h
      · rw [if_neg ha, if_neg hb]
        constructor
        · intro heq; left; exact heq
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · exact h
          · exact (ha h).elim
          · exact (hb h.symm).elim
    · rw [hruB, hrvS]
      by_cases ha : (S.find a).1 = rSmall <;> by_cases hb : (S.find b).1 = rSmall
      · simp [ha, hb]
      · rw [if_pos ha, if_neg hb]
        constructor
        · intro heq; right; right; exact ⟨ha, heq⟩
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · exact (hb (ha ▸ h.symm)).elim
          · exact (hne (ha ▸ h)).elim
          · exact h
      · rw [if_neg ha, if_pos hb]
        constructor
        · intro heq; right; left; exact ⟨heq, hb.symm⟩
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact (ha (hb ▸ h)).elim
          · exact h
          · exact (ha h).elim
      · rw [if_neg ha, if_neg hb]
        constructor
        · intro heq; left; exact heq
        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact (hb h.symm).elim
          · exact (ha h).elim
    · exact (hpair (hruB.trans hrvB.symm)).elim
  · rw [hroots_eq, Finset.card_erase_of_mem hrS_mem]
    dsimp only [S']
    rw [hinv.comps_eq]

lemma insertEdge_preserves_inv {n : ℕ} {G : SimpleDynGraph n} {S : DynMinCutDSU n}
    (hinv : DSUInv G S) (u v : Fin n) :
    DSUInv (G.insertEdge u v) (S.insertEdge u v).1 ∧
    (S.insertEdge u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  have hcu := find_hops_le_log hinv u
  have hcv := find_hops_le_log hinv v
  have hcost : (S.insertEdge u v).2 ≤ 2 * Nat.log 2 n + 1 := by
    unfold DynMinCutDSU.insertEdge
    dsimp only
    split_ifs <;> omega
  refine ⟨?_, hcost⟩
  unfold DynMinCutDSU.insertEdge
  dsimp only
  by_cases heq : (S.find u).1 = (S.find v).1
  · simp only [heq, ↓reduceIte]
    have huv : Connected G u v := (hinv.conn_iff u v).1 heq
    refine ⟨hinv.root_of_iter, hinv.sz_pos, hinv.sz_doubling, hinv.sz_sum_roots, ?_, hinv.comps_eq⟩
    intro a b
    rw [hinv.conn_iff a b, connected_insertEdge_iff]
    constructor
    · intro hab; exact Or.inl hab
    · rintro (hab | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
      · exact hab
      · exact connected_trans hau (connected_trans huv hvb)
      · exact connected_trans hav (connected_trans (connected_symm huv) hub)
  · simp only [heq, ↓reduceIte]
    have hrootU := (find_props hinv u).1
    have hrootV := (find_props hinv v).1
    split_ifs with hsz
    · exact link_preserves_inv hinv u v (S.find u).1 (S.find v).1
        (Or.inl rfl) (Or.inr rfl) heq heq hrootU hrootV hsz
    · exact link_preserves_inv hinv u v (S.find v).1 (S.find u).1
        (Or.inr rfl) (Or.inl rfl) heq (Ne.symm heq) hrootV hrootU (Nat.le_of_not_le hsz)

lemma runInserts_preserves_inv {n : ℕ} (σ : List (Fin n × Fin n)) :
    ∀ (G : SimpleDynGraph n) (S : DynMinCutDSU n),
      DSUInv G S →
      DSUInv (applyInserts G σ) (runInserts S σ).1 ∧
      (runInserts S σ).2 ≤ 2 * Nat.log 2 n + 1 := by
  induction σ with
  | nil =>
    intro G S hinv
    exact ⟨hinv, Nat.zero_le _⟩
  | cons e rest ih =>
    intro G S hinv
    rcases e with ⟨u, v⟩
    obtain ⟨hinv', hcost⟩ := insertEdge_preserves_inv hinv u v
    obtain ⟨hinvf, hcostRest⟩ := ih (G.insertEdge u v) (S.insertEdge u v).1 hinv'
    exact ⟨hinvf, max_le hcost hcostRest⟩

lemma comps_eq_one_iff_graphConnected {n : ℕ} (hn : 2 ≤ n) {G : SimpleDynGraph n}
    {S : DynMinCutDSU n} (hinv : DSUInv G S) :
    S.comps = 1 ↔ GraphConnected G := by
  rw [hinv.comps_eq]
  let roots := Finset.univ.filter (fun r : Fin n => S.parent r = r)
  change roots.card = 1 ↔ GraphConnected G
  constructor
  · intro hcard u v
    rw [← hinv.conn_iff]
    rw [Finset.card_eq_one] at hcard
    obtain ⟨r₀, hr₀⟩ := hcard
    have hu : (S.find u).1 ∈ roots := by simp [roots, (find_props hinv u).1]
    have hv : (S.find v).1 ∈ roots := by simp [roots, (find_props hinv v).1]
    rw [hr₀, Finset.mem_singleton] at hu hv
    exact hu.trans hv.symm
  · intro hconn
    let v₀ : Fin n := ⟨0, by omega⟩
    let r₀ := (S.find v₀).1
    have hEq : roots = {r₀} := by
      ext r
      simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hpr
        have hrfind : (S.find r).1 = r := find_of_root hinv hpr
        rw [← hrfind]
        exact (hinv.conn_iff r v₀).2 (hconn r v₀)
      · rintro rfl
        exact (find_props hinv v₀).1
    rw [hEq, Finset.card_singleton]

lemma part4_incremental_mincut (n : ℕ) (hn : 2 ≤ n) (σ : List (Fin n × Fin n)) :
    let res := runInserts (DynMinCutDSU.init n) σ
    let Gf := applyInserts (SimpleDynGraph.empty n) σ
    res.2 ≤ 2 * Nat.log 2 n + 1 ∧
    res.1.queryMinCut01.2 = 1 ∧
    (res.1.queryMinCut01.1 = 1 ↔ 1 ≤ globalMinCut Gf) ∧
    (edgeCount Gf ≤ n - 1 → res.1.queryMinCut01.1 = globalMinCut Gf) := by
  dsimp only
  obtain ⟨hinvf, hcost⟩ := runInserts_preserves_inv σ (SimpleDynGraph.empty n) (DynMinCutDSU.init n) (init_inv n)
  set res := runInserts (DynMinCutDSU.init n) σ
  set Gf := applyInserts (SimpleDynGraph.empty n) σ
  have hq : res.1.queryMinCut01.1 = 1 ↔ 1 ≤ globalMinCut Gf := by
    unfold DynMinCutDSU.queryMinCut01
    dsimp only
    have h0 := globalMinCut_eq_zero_iff_not_connected hn Gf
    have hc := comps_eq_one_iff_graphConnected hn hinvf
    split_ifs with h1
    · simp only [true_iff]
      have hconn : GraphConnected Gf := hc.1 h1
      have hne0 : globalMinCut Gf ≠ 0 := fun hz => h0.1 hz hconn
      omega
    · simp only [OfNat.zero_ne_ofNat, false_iff, not_le]
      have hnc : ¬ GraphConnected Gf := fun hconn => h1 (hc.2 hconn)
      have hz : globalMinCut Gf = 0 := h0.2 hnc
      omega
  refine ⟨hcost, rfl, hq, ?_⟩
  intro hforest
  have hk := karger_edge_bound hn Gf
  have hle1 : globalMinCut Gf ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have h2n : 2 * n ≤ n * globalMinCut Gf := by nlinarith
    omega
  unfold DynMinCutDSU.queryMinCut01 at hq ⊢
  dsimp only at hq ⊢
  split_ifs with h1
  · have hge1 : 1 ≤ globalMinCut Gf := hq.1 (by simp [h1])
    omega
  · have hlt1 : ¬ (1 ≤ globalMinCut Gf) := fun h => by
      have := hq.2 h
      simp [h1] at this
    omega

theorem main_proof :
    (∀ (n : ℕ) (G : SimpleDynGraph n) (S T : Finset (Fin n)),
      cutSize G (Finset.univ \ S) = cutSize G S ∧
      cutSize G (S ∪ T) + cutSize G (S ∩ T) ≤ cutSize G S + cutSize G T ∧
      cutSize G (S \ T) + cutSize G (T \ S) ≤ cutSize G S + cutSize G T) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleDynGraph n),
      (∀ v : Fin n, globalMinCut G ≤ deg G v) ∧
      n * globalMinCut G ≤ 2 * edgeCount G ∧
      (globalMinCut G = 0 ↔ ¬ GraphConnected G)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleDynGraph n) (u v : Fin n),
      globalMinCut G ≤ globalMinCut (G.insertEdge u v) ∧
      globalMinCut (G.insertEdge u v) ≤ globalMinCut G + 1 ∧
      (globalMinCut (G.insertEdge u v) = globalMinCut G + 1 ↔
        G.adj u v = false ∧ ∀ S, IsProperCut S → cutSize G S = globalMinCut G → Crosses S u v) ∧
      globalMinCut (G.deleteEdge u v) ≤ globalMinCut G ∧
      globalMinCut G ≤ globalMinCut (G.deleteEdge u v) + 1 ∧
      (globalMinCut (G.deleteEdge u v) + 1 = globalMinCut G ↔
        G.adj u v = true ∧ ∃ S, IsProperCut S ∧ cutSize G S = globalMinCut G ∧ Crosses S u v)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (σ : List (Fin n × Fin n)),
      let res := runInserts (DynMinCutDSU.init n) σ
      let Gf := applyInserts (SimpleDynGraph.empty n) σ
      res.2 ≤ 2 * Nat.log 2 n + 1 ∧
      res.1.queryMinCut01.2 = 1 ∧
      (res.1.queryMinCut01.1 = 1 ↔ 1 ≤ globalMinCut Gf) ∧
      (edgeCount Gf ≤ n - 1 → res.1.queryMinCut01.1 = globalMinCut Gf)) :=
  ⟨fun _ G S T => ⟨cutSize_compl G S, cutSize_submodular G S T, cutSize_posimodular G S T⟩,
   fun _ hn G => ⟨globalMinCut_le_deg hn G, karger_edge_bound hn G, globalMinCut_eq_zero_iff_not_connected hn G⟩,
   fun _ hn G u v =>
     let ⟨h1, h2, h3⟩ := dynamic_insert_stability hn G u v
     let ⟨h4, h5, h6⟩ := dynamic_delete_stability hn G u v
     ⟨h1, h2, h3, h4, h5, h6⟩,
   part4_incremental_mincut⟩

end OMA.S_e_dyn_mincut

theorem OMA.solution :
    type_of% @OMA.S_e_dyn_mincut.main :=
  OMA.S_e_dyn_mincut.main_proof
