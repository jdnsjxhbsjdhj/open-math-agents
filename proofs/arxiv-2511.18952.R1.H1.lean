-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2511_18952_R1

namespace OMA.P_arxiv_2511_18952_R1_H1

open OMA.S_arxiv_2511_18952

private lemma ne_of_nonempty_disjoint {n : ℕ} {X Y : Finset (Fin n)}
    (hX : X.Nonempty) (hdisj : Disjoint X Y) : X ≠ Y := by
  intro h
  subst h
  obtain ⟨x, hx⟩ := hX
  exact Finset.disjoint_left.mp hdisj hx hx

private lemma subpartition_pair {n : ℕ} {X Y : Finset (Fin n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y) :
    subpartition ({X, Y} : Finset (Finset (Fin n))) := by
  refine ⟨?_, ?_⟩
  · intro Z hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl
    · exact hX
    · exact hY
  · intro Z₁ hZ₁ Z₂ hZ₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ₁ hZ₂
    rcases hZ₁ with rfl | rfl <;> rcases hZ₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne

private lemma crossing_le_add {n e a : ℕ} (G : MixedGraph n e a)
    (parts : Finset (Finset (Fin n))) (hsub : subpartition parts) :
    crossing G parts ≤ e + a := by
  classical
  unfold crossing
  apply Nat.add_le_add
  · calc
      (Finset.univ.filter fun i : Fin e =>
          ∃ X ∈ parts,
            ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card
        ≤ (Finset.univ : Finset (Fin e)).card := Finset.card_filter_le _ _
      _ = e := Finset.card_fin e
  · let A : Finset (Fin n) → Finset (Fin a) := fun X =>
      Finset.univ.filter fun i : Fin a =>
        (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X
    have hpw : (parts : Set (Finset (Fin n))).PairwiseDisjoint A := by
      intro X hX Y hY hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hiX hiY
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiX hiY
      exact Finset.disjoint_left.mp (hsub.2 X hX Y hY hne) hiX.2 hiY.2
    have hbi : (parts.biUnion A).card = ∑ X ∈ parts, (A X).card :=
      Finset.card_biUnion hpw
    change ∑ X ∈ parts, (A X).card ≤ a
    rw [← hbi]
    calc
      (parts.biUnion A).card ≤ (Finset.univ : Finset (Fin a)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = a := Finset.card_fin a

private lemma branching_singleton {n e a : ℕ} (G : MixedGraph n e a)
    (l : Sum (Fin e) (Fin a)) : branching G {l} := by
  classical
  refine ⟨fun _ => false, ?_, ?_⟩
  · intro y
    calc
      (({l} : Links e a).filter fun i =>
          (direction G (fun _ => false) i).2 = y).card
        ≤ ({l} : Links e a).card := Finset.card_filter_le _ _
      _ = 1 := Finset.card_singleton l
  · have hdir : direction G (fun _ => false) l = G.ends l := by
      cases l <;> rfl
    have hstep : ∀ x y, follows G (fun _ => false) {l} x y →
        x = (G.ends l).1 ∧ y = (G.ends l).2 := by
      intro x y ⟨i, hi, hdi⟩
      rw [Finset.mem_singleton] at hi
      subst hi
      rw [hdir] at hdi
      exact ⟨(congrArg Prod.fst hdi).symm, (congrArg Prod.snd hdi).symm⟩
    have htrans : ∀ x y,
        Relation.TransGen (follows G (fun _ => false) {l}) x y →
          x = (G.ends l).1 ∧ y = (G.ends l).2 := by
      intro x y h
      induction h with
      | single h1 => exact hstep _ _ h1
      | tail _ h2 ih =>
        have h2' := hstep _ _ h2
        exact absurd (h2'.1.symm.trans ih.2) (G.loopless l)
    intro x hx
    have hxx := htrans x x hx
    exact G.loopless l (hxx.1.symm.trans hxx.2)

private def MixedStep {n e a : ℕ} (G : MixedGraph n e a) (u v : Fin n) : Prop :=
  (∃ i : Fin e, G.ends (.inl i) = (u, v) ∨ G.ends (.inl i) = (v, u)) ∨
  (∃ i : Fin a, G.ends (.inr i) = (u, v))

private def Reach {n e a : ℕ} (G : MixedGraph n e a) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (MixedStep G) u v

private inductive ReachIn {n e a : ℕ} (G : MixedGraph n e a) : ℕ → Fin n → Fin n → Prop
  | zero (x : Fin n) : ReachIn G 0 x x
  | step {k : ℕ} {x y z : Fin n} : ReachIn G k x y → MixedStep G y z → ReachIn G (k + 1) x z

private lemma reach_imp_reachIn {n e a : ℕ} {G : MixedGraph n e a} {x y : Fin n}
    (h : Reach G x y) : ∃ k, ReachIn G k x y := by
  induction h with
  | refl => exact ⟨0, ReachIn.zero x⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, ReachIn.step hk hstep⟩

private noncomputable def anc {n e a : ℕ} (G : MixedGraph n e a) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => Reach G u v

private lemma mem_anc {n e a : ℕ} (G : MixedGraph n e a) (u v : Fin n) :
    u ∈ anc G v ↔ Reach G u v := by
  classical
  simp [anc]

private lemma self_mem_anc {n e a : ℕ} (G : MixedGraph n e a) (v : Fin n) :
    v ∈ anc G v :=
  (mem_anc G v v).mpr Relation.ReflTransGen.refl

private lemma anc_edge_iff {n e a : ℕ} (G : MixedGraph n e a) (i : Fin e) (z : Fin n) :
    (G.ends (.inl i)).1 ∈ anc G z ↔ (G.ends (.inl i)).2 ∈ anc G z := by
  rw [mem_anc, mem_anc]
  have h12 : MixedStep G (G.ends (.inl i)).1 (G.ends (.inl i)).2 :=
    Or.inl ⟨i, Or.inl (Prod.eta _).symm⟩
  have h21 : MixedStep G (G.ends (.inl i)).2 (G.ends (.inl i)).1 :=
    Or.inl ⟨i, Or.inr (Prod.eta _).symm⟩
  exact ⟨fun h => Relation.ReflTransGen.head h21 h, fun h => Relation.ReflTransGen.head h12 h⟩

private lemma anc_arc_closed {n e a : ℕ} (G : MixedGraph n e a) (i : Fin a) (z : Fin n)
    (h : (G.ends (.inr i)).2 ∈ anc G z) : (G.ends (.inr i)).1 ∈ anc G z := by
  rw [mem_anc] at h ⊢
  have h12 : MixedStep G (G.ends (.inr i)).1 (G.ends (.inr i)).2 :=
    Or.inr ⟨i, (Prod.eta _).symm⟩
  exact Relation.ReflTransGen.head h12 h

private lemma crossing_anc_pair_eq_zero {n e a : ℕ} (G : MixedGraph n e a) (r v : Fin n) :
    crossing G {anc G r, anc G v} = 0 := by
  classical
  unfold crossing
  have h1 : (Finset.univ.filter fun i : Fin e =>
      ∃ Z ∈ ({anc G r, anc G v} : Finset (Finset (Fin n))),
        ((G.ends (.inl i)).1 ∈ Z) ≠ ((G.ends (.inl i)).2 ∈ Z)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    obtain ⟨Z, hZ, hne⟩ := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl
    · exact hne (propext (anc_edge_iff G i r))
    · exact hne (propext (anc_edge_iff G i v))
  have h2 : ∑ Z ∈ ({anc G r, anc G v} : Finset (Finset (Fin n))),
      (Finset.univ.filter fun i : Fin a =>
        (G.ends (.inr i)).1 ∉ Z ∧ (G.ends (.inr i)).2 ∈ Z).card = 0 := by
    apply Finset.sum_eq_zero
    intro Z hZ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl
    · exact h.1 (anc_arc_closed G i r h.2)
    · exact h.1 (anc_arc_closed G i v h.2)
  omega

private lemma exists_source {n e a : ℕ} (G : MixedGraph n e a) (hn : 1 ≤ n) :
    ∃ r : Fin n, ∀ u : Fin n, Reach G u r → Reach G r u := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hrmin⟩ := Finset.exists_min_image Finset.univ (fun v => (anc G v).card) huniv
  refine ⟨r, fun u hur => ?_⟩
  have hsub : anc G u ⊆ anc G r := by
    intro w hw
    rw [mem_anc] at hw ⊢
    exact hw.trans hur
  have hle : (anc G r).card ≤ (anc G u).card := hrmin u (Finset.mem_univ u)
  have heq : anc G u = anc G r := Finset.eq_of_subset_of_card_le hsub hle
  have hr_mem : r ∈ anc G u := by
    rw [heq]
    exact self_mem_anc G r
  exact (mem_anc G r u).mp hr_mem

private lemma exists_root_reach_all {n e a : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n)
    (hcross : ∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → Disjoint X Y →
      0 < crossing G {X, Y}) :
    ∃ r : Fin n, ∀ v : Fin n, Reach G r v := by
  obtain ⟨r, hr⟩ := exists_source G (by omega)
  refine ⟨r, fun v => ?_⟩
  by_contra hnv
  have hX : (anc G r).Nonempty := ⟨r, self_mem_anc G r⟩
  have hY : (anc G v).Nonempty := ⟨v, self_mem_anc G v⟩
  have hdisj : Disjoint (anc G r) (anc G v) := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    exact hnv ((hr w ((mem_anc G w r).mp hwX)).trans ((mem_anc G w v).mp hwY))
  have hpos := hcross (anc G r) (anc G v) hX hY hdisj
  rw [crossing_anc_pair_eq_zero G r v] at hpos
  omega

private lemma exists_spanningTree_of_root {n e a : ℕ} (G : MixedGraph n e a)
    (r : Fin n) (hreach : ∀ v : Fin n, Reach G r v) :
    ∃ F : Links e a, spanningTree G F := by
  classical
  let dist : Fin n → ℕ := fun v => Nat.find (reach_imp_reachIn (hreach v))
  have hdist_spec : ∀ v, ReachIn G (dist v) r v :=
    fun v => Nat.find_spec (reach_imp_reachIn (hreach v))
  have hdist_min : ∀ v k, ReachIn G k r v → dist v ≤ k :=
    fun v k hk => Nat.find_min' (reach_imp_reachIn (hreach v)) hk
  have hdist_pos : ∀ v, v ≠ r → 0 < dist v := by
    intro v hv
    by_contra h0
    have hdv : dist v = 0 := by omega
    have hri : ReachIn G 0 r v := hdv ▸ hdist_spec v
    cases hri
    exact hv rfl
  let reverse : Fin e → Bool := fun i =>
    decide (dist (G.ends (.inl i)).2 < dist (G.ends (.inl i)).1)
  have hstep_dir : ∀ u v, dist u < dist v → MixedStep G u v →
      ∃ l : Sum (Fin e) (Fin a), direction G reverse l = (u, v) := by
    intro u v huv hst
    rcases hst with ⟨i, hi | hi⟩ | ⟨i, hi⟩
    · refine ⟨.inl i, ?_⟩
      have h1 : (G.ends (.inl i)).1 = u := congrArg Prod.fst hi
      have h2 : (G.ends (.inl i)).2 = v := congrArg Prod.snd hi
      have hrev : reverse i = false := by
        simp only [reverse, h1, h2, decide_eq_false_iff_not]
        omega
      simp only [direction, hrev, Bool.false_eq_true, ↓reduceIte, hi]
    · refine ⟨.inl i, ?_⟩
      have h1 : (G.ends (.inl i)).1 = v := congrArg Prod.fst hi
      have h2 : (G.ends (.inl i)).2 = u := congrArg Prod.snd hi
      have hrev : reverse i = true := by
        simp only [reverse, h1, h2, decide_eq_true_eq]
        exact huv
      simp only [direction, hrev, ↓reduceIte, hi, Prod.swap_prod_mk]
    · exact ⟨.inr i, hi⟩
  have hex_parent : ∀ v : Fin n, v ≠ r →
      ∃ l : Sum (Fin e) (Fin a),
        (direction G reverse l).2 = v ∧ dist (direction G reverse l).1 < dist v := by
    intro v hv
    have hpos := hdist_pos v hv
    let k := dist v - 1
    have hk : dist v = k + 1 := by omega
    have hri : ReachIn G (k + 1) r v := hk ▸ hdist_spec v
    cases hri with
    | step hru hstep =>
      rename_i u
      have hdu_le : dist u ≤ k := hdist_min u k hru
      have hdu_lt : dist u < dist v := by omega
      obtain ⟨l, hl⟩ := hstep_dir u v hdu_lt hstep
      refine ⟨l, ?_, ?_⟩
      · rw [hl]
      · rw [hl]; exact hdu_lt
  let parent : {v : Fin n // v ∈ Finset.univ.erase r} → Sum (Fin e) (Fin a) :=
    fun v => Classical.choose (hex_parent v.1 (Finset.ne_of_mem_erase v.2))
  have hparent_snd : ∀ v, (direction G reverse (parent v)).2 = v.1 :=
    fun v => (Classical.choose_spec (hex_parent v.1 (Finset.ne_of_mem_erase v.2))).1
  have hparent_lt : ∀ v, dist (direction G reverse (parent v)).1 < dist v.1 :=
    fun v => (Classical.choose_spec (hex_parent v.1 (Finset.ne_of_mem_erase v.2))).2
  have hparent_inj : Function.Injective parent := by
    intro v₁ v₂ h
    apply Subtype.ext
    have h2 := congrArg (fun l => (direction G reverse l).2) h
    simpa only [hparent_snd] using h2
  let F : Links e a := (Finset.univ.erase r).attach.image parent
  refine ⟨F, ⟨reverse, ?_, ?_⟩, ?_⟩
  · intro y
    refine Finset.card_le_one.mpr ?_
    intro l₁ hl₁ l₂ hl₂
    simp only [Finset.mem_filter, F, Finset.mem_image, Finset.mem_attach, true_and] at hl₁ hl₂
    obtain ⟨⟨v₁, rfl⟩, hy₁⟩ := hl₁
    obtain ⟨⟨v₂, rfl⟩, hy₂⟩ := hl₂
    rw [hparent_snd] at hy₁ hy₂
    have hv : v₁ = v₂ := Subtype.ext (hy₁.trans hy₂.symm)
    rw [hv]
  · have hfol_lt : ∀ x y, follows G reverse F x y → dist x < dist y := by
      intro x y ⟨l, hl, hdl⟩
      simp only [F, Finset.mem_image, Finset.mem_attach, true_and] at hl
      obtain ⟨v, rfl⟩ := hl
      have h1 : (direction G reverse (parent v)).1 = x := congrArg Prod.fst hdl
      have h2 : (direction G reverse (parent v)).2 = y := congrArg Prod.snd hdl
      have hlt := hparent_lt v
      rw [h1] at hlt
      have hvy : v.1 = y := (hparent_snd v).symm.trans h2
      rw [hvy] at hlt
      exact hlt
    have htrans_lt : ∀ x y, Relation.TransGen (follows G reverse F) x y → dist x < dist y := by
      intro x y h
      induction h with
      | single h1 => exact hfol_lt _ _ h1
      | tail _ h2 ih => exact lt_trans ih (hfol_lt _ _ h2)
    intro x hx
    exact lt_irrefl (dist x) (htrans_lt x x hx)
  · calc
      F.card = (Finset.univ.erase r).attach.card :=
        Finset.card_image_of_injective _ hparent_inj
      _ = (Finset.univ.erase r).card := Finset.card_attach
      _ = (Finset.univ : Finset (Fin n)).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ r)
      _ = n - 1 := by rw [Finset.card_fin]

private lemma exists_spanningTree_of_two_part_crossing {n e a : ℕ} (G : MixedGraph n e a)
    (hn : 2 ≤ n)
    (hcross : ∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → Disjoint X Y →
      0 < crossing G {X, Y}) :
    ∃ F : Links e a, spanningTree G F := by
  obtain ⟨r, hr⟩ := exists_root_reach_all G hn hcross
  exact exists_spanningTree_of_root G r hr

private lemma two_part_crossing_pos {n e a k d : ℕ} (G : MixedGraph n e a)
    (hG : ∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
      (k * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) :
    ∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → Disjoint X Y →
      0 < crossing G {X, Y} := by
  intro X Y hX hY hdisj
  have hsub := subpartition_pair hX hY hdisj
  have hcard : ({X, Y} : Finset (Finset (Fin n))).card = 2 :=
    Finset.card_pair (ne_of_nonempty_disjoint hX hdisj)
  have hlt := hG {X, Y} hsub (by omega)
  have hpos : 0 < d * crossing G {X, Y} := lt_of_le_of_lt (Nat.zero_le _) hlt
  exact Nat.pos_of_mul_pos_left hpos

private lemma case_k_eq_zero {n e a d : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hG : ∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
      (0 * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) :
    ∃ (T : Fin 0 → Links e a) (F : Links e a),
      (∀ i, spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ branching G F ∧
      (d - 1) * (n - 1) < d * F.card ∧
      (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x) := by
  obtain ⟨F, hF⟩ := exists_spanningTree_of_two_part_crossing G hn (two_part_crossing_pos G hG)
  refine ⟨Fin.elim0, F, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hF.1, ?_, ?_⟩
  · rw [hF.2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · intro hnot
    exact absurd hF hnot

private lemma case_n_eq_two {e a k d : ℕ} (G : MixedGraph 2 e a) (hd : 1 ≤ d)
    (hG : ∀ parts : Finset (Finset (Fin 2)), subpartition parts → 2 ≤ parts.card →
      (k * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) :
    ∃ (T : Fin k → Links e a) (F : Links e a),
      (∀ i, spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ branching G F ∧
      (d - 1) * (2 - 1) < d * F.card ∧
      (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x) := by
  let X : Finset (Fin 2) := {0}
  let Y : Finset (Fin 2) := {1}
  have hX : X.Nonempty := Finset.singleton_nonempty 0
  have hY : Y.Nonempty := Finset.singleton_nonempty 1
  have hdisj : Disjoint X Y := Finset.disjoint_singleton.mpr (by decide)
  have hsub := subpartition_pair hX hY hdisj
  have hcard : ({X, Y} : Finset (Finset (Fin 2))).card = 2 :=
    Finset.card_pair (ne_of_nonempty_disjoint hX hdisj)
  have hlt := hG {X, Y} hsub (by omega)
  rw [hcard] at hlt
  have hmul : d * (k + 1) ≤ d * crossing G {X, Y} := by
    have h1 : k * d + (d - 1) < d * crossing G {X, Y} := by simpa using hlt
    have h2 : k * d + d ≤ d * crossing G {X, Y} := by omega
    linarith
  have hk1 : k + 1 ≤ crossing G {X, Y} := Nat.le_of_mul_le_mul_left hmul (by omega)
  have hcross_le : crossing G {X, Y} ≤ e + a := crossing_le_add G {X, Y} hsub
  have hcard_le : Fintype.card (Fin (k + 1)) ≤ Fintype.card (Sum (Fin e) (Fin a)) := by
    simp only [Fintype.card_fin, Fintype.card_sum]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  refine ⟨fun j => {f j.castSucc}, {f (Fin.last k)}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨branching_singleton G _, Finset.card_singleton _⟩
  · intro i j hij
    exact Finset.disjoint_singleton.mpr fun h =>
      hij (Fin.castSucc_injective k (f.injective h))
  · intro i
    exact Finset.disjoint_singleton.mpr fun h =>
      Fin.castSucc_ne_last i (f.injective h)
  · exact branching_singleton G _
  · rw [Finset.card_singleton]
    omega
  · intro hnot
    exact absurd ⟨branching_singleton G _, Finset.card_singleton _⟩ hnot

private lemma case_k_one_d_one {n e a : ℕ} (G : MixedGraph n e a) (hn : 2 ≤ n)
    (hG : ∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
      (1 * 1 + (1 - 1)) * (parts.card - 1) < 1 * crossing G parts) :
    ∃ (T : Fin 1 → Links e a) (F : Links e a),
      (∀ i, spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ branching G F ∧
      (1 - 1) * (n - 1) < 1 * F.card ∧
      (¬ spanningTree G F → ∃ x, 1 ≤ componentSize G F x) := by
  obtain ⟨T₀, hT₀⟩ := exists_spanningTree_of_two_part_crossing G hn (two_part_crossing_pos G hG)
  let parts : Finset (Finset (Fin n)) := Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))
  have hsub : subpartition parts := by
    refine ⟨?_, ?_⟩
    · intro X hX
      simp only [parts, Finset.mem_image, Finset.mem_univ, true_and] at hX
      obtain ⟨v, rfl⟩ := hX
      exact Finset.singleton_nonempty v
    · intro X hX Y hY hne
      simp only [parts, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
      obtain ⟨u, rfl⟩ := hX
      obtain ⟨v, rfl⟩ := hY
      exact Finset.disjoint_singleton.mpr fun huv => hne (by rw [huv])
  have hparts_card : parts.card = n := by
    have hinj : Function.Injective (fun v : Fin n => ({v} : Finset (Fin n))) := by
      intro u v h
      simpa using h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hlt := hG parts hsub (by omega)
  rw [hparts_card] at hlt
  have hcross_le := crossing_le_add G parts hsub
  have hT0_lt : T₀.card < (Finset.univ : Links e a).card := by
    have huniv : (Finset.univ : Links e a).card = e + a := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [hT₀.2, huniv]
    omega
  have hdiff : (Finset.univ \ T₀).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub_univ
    have := Finset.card_le_card hsub_univ
    omega
  obtain ⟨i₀, hi₀⟩ := hdiff
  have hi₀_not : i₀ ∉ T₀ := (Finset.mem_sdiff.mp hi₀).2
  refine ⟨fun _ => T₀, {i₀}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact hT₀
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro _
    exact Finset.disjoint_singleton_right.mpr hi₀_not
  · exact branching_singleton G i₀
  · rw [Finset.card_singleton]
    omega
  · intro _
    refine ⟨(G.ends i₀).1, ?_⟩
    unfold componentSize
    refine Finset.one_le_card.mpr ⟨i₀, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, true_and]
    exact Relation.ReflTransGen.refl

private theorem h1_proof : OMA.R_arxiv_2511_18952_R1.H1 := by
  intro n e a k d G hn hd hcase hG
  rcases hcase with rfl | rfl | ⟨rfl, rfl⟩
  · exact case_k_eq_zero G hn hd hG
  · exact case_n_eq_two G hd hG
  · exact case_k_one_d_one G hn hG

end OMA.P_arxiv_2511_18952_R1_H1

theorem OMA.solution : OMA.R_arxiv_2511_18952_R1.H1 :=
  OMA.P_arxiv_2511_18952_R1_H1.h1_proof
