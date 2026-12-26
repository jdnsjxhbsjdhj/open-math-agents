import OMAReductions.R_opg_4_flow_conjecture_R3_H1_R2

/-!
# Proof of `opg-4-flow-conjecture.R3.H1.R2.H1`

Compresses a cubic bridgeless Petersen-minor-free multigraph `(V, E, s, t)` along any
cut `(S, Sᶜ)` with `|S| ≥ 2`, `|Sᶜ| ≥ 2`, and at most `3` boundary edges:
1. `first_exit` and `no_single_cut`: bridgelessness forbids any `1`-edge cut and forces
   all `Sᶜ`-endpoints of a `2`-edge or `3`-edge cut into a single connected component `C`
   of the subgraph induced by `Sᶜ`.
2. `cut.card = 0`: restrict directly to `W = {v : V // v ∈ S}` and edges inside `S`.
3. `cut.card = 2`: set `W = {v : V // v ∈ S}` and replace the two cut edges by a single
   edge `none` joining their `S`-endpoints `u₁, u₂`; bridgelessness follows by projecting
   `Sᶜ` to `u₁` (and using `first_exit` for `none`), and any Petersen minor lifts to `G`
   by expanding `u₁`'s branch set with `C`.
4. `cut.card = 3`: set `W = Option {v : V // v ∈ S}` and contract `Sᶜ` to `none`;
   bridgelessness follows by projecting `Sᶜ` to `none`, and any Petersen minor lifts to `G`
   by expanding `none`'s branch set with `C`.
-/

-- Step opg-4-flow-conjecture.R3.H1.R2.H1: hypothesis H1 of reduction opg-4-flow-conjecture.R3.H1.R2
-- Credit: @ordinarybob

namespace OMA.P_opg_4_flow_conjecture_R3_H1_R2_H1

open Finset OMA.S_opg_4_flow_conjecture

section BasicHelpers

variable {V E : Type} (s t : E → V)

private lemma adjWithout_symm {e : E} {u w : V} (h : AdjWithout s t e u w) :
    AdjWithout s t e w u := by
  obtain ⟨e', hne, hst | hst⟩ := h
  · exact ⟨e', hne, Or.inr hst⟩
  · exact ⟨e', hne, Or.inl hst⟩

private lemma reflTransGen_adjWithout_symm {e : E} {u w : V}
    (h : Relation.ReflTransGen (AdjWithout s t e) u w) :
    Relation.ReflTransGen (AdjWithout s t e) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjWithout_symm s t hstep) ih

private lemma edgeBetween_singleton_symm {u w : V}
    (h : EdgeBetween s t {u} {w}) : EdgeBetween s t {w} {u} := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨e, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inl ⟨h1, h2⟩⟩

private def ReachIn (A : Finset V) (u w : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ EdgeBetween s t {x} {y}) u w

private lemma reachIn_symm {A : Finset V} {u w : V} (h : ReachIn s t A u w) :
    ReachIn s t A w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head
      ⟨hstep.2.1, hstep.1, edgeBetween_singleton_symm s t hstep.2.2⟩ ih

private lemma reachIn_trans {A : Finset V} {u v w : V}
    (h1 : ReachIn s t A u v) (h2 : ReachIn s t A v w) : ReachIn s t A u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma first_exit {e₀ : E} {A : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∉ A)
    (hwalk : Relation.ReflTransGen (AdjWithout s t e₀) x y) :
    ∃ u ∈ A, ∃ v ∉ A, ∃ e' : E, e' ≠ e₀ ∧
      ((s e' = u ∧ t e' = v) ∨ (s e' = v ∧ t e' = u)) ∧
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ AdjWithout s t e₀ a b) x u := by
  induction hwalk using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hy hx).elim
  | @head a b hstep _ ih =>
    by_cases hb : b ∈ A
    · obtain ⟨u, hu, v, hv, e', hne, hend, hpath⟩ := ih hb
      exact ⟨u, hu, v, hv, e', hne, hend, Relation.ReflTransGen.head ⟨hx, hb, hstep⟩ hpath⟩
    · obtain ⟨e', hne, hend⟩ := hstep
      exact ⟨a, hx, b, hb, e', hne, hend, Relation.ReflTransGen.refl⟩

end BasicHelpers

section DecHelpers

variable {V E : Type} [DecidableEq V] (s t : E → V)

private lemma no_single_cut [Fintype E] (hbr : Bridgeless s t) (A : Finset V) :
    (univ.filter (fun e => ¬ (s e ∈ A ↔ t e ∈ A))).card ≠ 1 := by
  intro hcard
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard
  have hmem : e₀ ∈ univ.filter (fun e => ¬ (s e ∈ A ↔ t e ∈ A)) := by rw [he₀]; simp
  have hcross : ¬ (s e₀ ∈ A ↔ t e₀ ∈ A) := (mem_filter.mp hmem).2
  have hex : ∃ e' : E, e' ≠ e₀ ∧ ¬ (s e' ∈ A ↔ t e' ∈ A) := by
    by_cases hs : s e₀ ∈ A
    · have ht : t e₀ ∉ A := fun ht => hcross ⟨fun _ => ht, fun _ => hs⟩
      obtain ⟨u, hu, v, hv, e', hne, hend, _⟩ := first_exit s t hs ht (hbr e₀)
      refine ⟨e', hne, ?_⟩
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · have ht : t e₀ ∈ A := by tauto
      obtain ⟨u, hu, v, hv, e', hne, hend, _⟩ :=
        first_exit s t ht hs (reflTransGen_adjWithout_symm s t (hbr e₀))
      refine ⟨e', hne, ?_⟩
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  obtain ⟨e', hne, hcross'⟩ := hex
  have hmem' : e' ∈ univ.filter (fun e => ¬ (s e ∈ A ↔ t e ∈ A)) :=
    mem_filter.mpr ⟨mem_univ e', hcross'⟩
  rw [he₀, mem_singleton] at hmem'
  exact hne hmem'

private noncomputable def compOf (A : Finset V) (v₀ : V) : Finset V :=
  letI := Classical.decPred (ReachIn s t A v₀)
  A.filter (fun w => ReachIn s t A v₀ w)

omit [DecidableEq V] in
private lemma mem_compOf {A : Finset V} {v₀ w : V} :
    w ∈ compOf s t A v₀ ↔ w ∈ A ∧ ReachIn s t A v₀ w := by
  unfold compOf
  simp only [mem_filter]

omit [DecidableEq V] in
private lemma compOf_subset (A : Finset V) (v₀ : V) : compOf s t A v₀ ⊆ A := by
  intro w hw
  exact (mem_compOf s t).mp hw |>.1

private lemma cut_comp_subset [Fintype E] (A : Finset V) (v₀ : V) :
    (univ.filter (fun e => ¬ (s e ∈ compOf s t A v₀ ↔ t e ∈ compOf s t A v₀))) ⊆
      univ.filter (fun e => ¬ (s e ∈ A ↔ t e ∈ A)) := by
  intro e he
  have hc := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ e, ?_⟩
  intro hiff
  apply hc
  constructor
  · intro hs
    have hsm := (mem_compOf s t).mp hs
    have htA : t e ∈ A := hiff.mp hsm.1
    refine (mem_compOf s t).mpr ⟨htA, reachIn_trans s t hsm.2 ?_⟩
    exact Relation.ReflTransGen.single ⟨hsm.1, htA, ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩
  · intro ht
    have htm := (mem_compOf s t).mp ht
    have hsA : s e ∈ A := hiff.mpr htm.1
    refine (mem_compOf s t).mpr ⟨hsA, reachIn_trans s t htm.2 ?_⟩
    exact Relation.ReflTransGen.single ⟨htm.1, hsA, ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩

omit [DecidableEq V] in
private lemma comp_inducesConnected (A : Finset V) (v₀ : V) :
    InducesConnected s t (compOf s t A v₀ : Set V) := by
  intro u hu w hw
  have hu' := (mem_compOf s t).mp hu
  have hw' := (mem_compOf s t).mp hw
  have hlift : ∀ {a b : V}, ReachIn s t A a b → a ∈ compOf s t A v₀ →
      Relation.ReflTransGen
        (fun x y => x ∈ (compOf s t A v₀ : Set V) ∧
          y ∈ (compOf s t A v₀ : Set V) ∧ EdgeBetween s t {x} {y}) a b := by
    intro a b hab ha
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab' hstep ih =>
      rename_i x y
      have hx : x ∈ compOf s t A v₀ :=
        (mem_compOf s t).mpr ⟨hstep.1, reachIn_trans s t ((mem_compOf s t).mp ha).2 hab'⟩
      have hy : y ∈ compOf s t A v₀ :=
        (mem_compOf s t).mpr ⟨hstep.2.1, reachIn_trans s t ((mem_compOf s t).mp hx).2
          (Relation.ReflTransGen.single hstep)⟩
      exact Relation.ReflTransGen.tail ih ⟨hx, hy, hstep.2.2⟩
  exact hlift (reachIn_trans s t (reachIn_symm s t hu'.2) hw'.2) hu

private lemma all_cut_in_single_comp [Fintype V] [Fintype E] [DecidableEq E]
    (hbr : Bridgeless s t) (S : Finset V)
    (hcut_le : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card ≤ 3)
    (hcut_ne : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).Nonempty) :
    ∃ C : Finset V, C ⊆ Sᶜ ∧ C.Nonempty ∧ InducesConnected s t (C : Set V) ∧
      ∀ e : E, ¬ (s e ∈ S ↔ t e ∈ S) →
        (s e ∈ S ∧ t e ∈ C) ∨ (t e ∈ S ∧ s e ∈ C) := by
  obtain ⟨e₁, he₁⟩ := hcut_ne
  have hcross₁ : ¬ (s e₁ ∈ S ↔ t e₁ ∈ S) := (mem_filter.mp he₁).2
  have hv₁_ex : ∃ v₁ ∈ Sᶜ, s e₁ = v₁ ∨ t e₁ = v₁ := by
    by_cases hs : s e₁ ∈ S
    · exact ⟨t e₁, mem_compl.mpr (fun ht => hcross₁ ⟨fun _ => ht, fun _ => hs⟩), Or.inr rfl⟩
    · exact ⟨s e₁, mem_compl.mpr hs, Or.inl rfl⟩
  obtain ⟨v₁, hv₁, he₁v₁⟩ := hv₁_ex
  set C : Finset V := compOf s t Sᶜ v₁
  have hCsub : C ⊆ Sᶜ := compOf_subset s t Sᶜ v₁
  have hv₁C : v₁ ∈ C := (mem_compOf s t).mpr ⟨hv₁, Relation.ReflTransGen.refl⟩
  have hcut_eq : univ.filter (fun e => ¬ (s e ∈ Sᶜ ↔ t e ∈ Sᶜ)) =
      univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_compl]; tauto
  have hsubC : univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C)) ⊆
      univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
    rw [← hcut_eq]
    exact cut_comp_subset s t Sᶜ v₁
  have he₁C : e₁ ∈ univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C)) := by
    refine mem_filter.mpr ⟨mem_univ e₁, ?_⟩
    rcases he₁v₁ with rfl | rfl
    · have hs : s e₁ ∉ S := mem_compl.mp hv₁
      have htS : t e₁ ∈ S := by tauto
      have htC : t e₁ ∉ C := fun h => (mem_compl.mp (hCsub h)) htS
      tauto
    · have ht : t e₁ ∉ S := mem_compl.mp hv₁
      have hsS : s e₁ ∈ S := by tauto
      have hsC : s e₁ ∉ C := fun h => (mem_compl.mp (hCsub h)) hsS
      tauto
  have hcardC_pos : 0 < (univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C))).card :=
    Finset.card_pos.mpr ⟨e₁, he₁C⟩
  have hcardC_ne1 : (univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C))).card ≠ 1 :=
    no_single_cut s t hbr C
  have hcardC_ge2 : 2 ≤ (univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C))).card := by omega
  have hcutC_eq : univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C)) =
      univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
    by_contra hne
    have hss : univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C)) ⊂
        univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsubC, hne⟩
    have hlt := Finset.card_lt_card hss
    have hcardC2 : (univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C))).card = 2 := by omega
    have hcardS3 : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 3 := by omega
    obtain ⟨e₃, he₃S, he₃notC⟩ := Finset.exists_of_ssubset hss
    have hcross₃ : ¬ (s e₃ ∈ S ↔ t e₃ ∈ S) := (mem_filter.mp he₃S).2
    have hv₃_ex : ∃ v₃ ∈ Sᶜ, (s e₃ = v₃ ∨ t e₃ = v₃) ∧ v₃ ∉ C := by
      by_cases hs : s e₃ ∈ S
      · have htS : t e₃ ∉ S := fun ht => hcross₃ ⟨fun _ => ht, fun _ => hs⟩
        have hsC : s e₃ ∉ C := fun h => (mem_compl.mp (hCsub h)) hs
        have htC : t e₃ ∉ C := fun htC => he₃notC (mem_filter.mpr ⟨mem_univ e₃, by tauto⟩)
        exact ⟨t e₃, mem_compl.mpr htS, Or.inr rfl, htC⟩
      · have htS : t e₃ ∈ S := by tauto
        have htC : t e₃ ∉ C := fun h => (mem_compl.mp (hCsub h)) htS
        have hsC : s e₃ ∉ C := fun hsC => he₃notC (mem_filter.mpr ⟨mem_univ e₃, by tauto⟩)
        exact ⟨s e₃, mem_compl.mpr hs, Or.inl rfl, hsC⟩
    obtain ⟨v₃, hv₃, he₃v₃, hv₃notC⟩ := hv₃_ex
    set C₃ : Finset V := compOf s t Sᶜ v₃
    have hC₃sub : C₃ ⊆ Sᶜ := compOf_subset s t Sᶜ v₃
    have hdisj : Disjoint C C₃ := by
      rw [Finset.disjoint_left]
      intro w hwC hwC₃
      apply hv₃notC
      exact (mem_compOf s t).mpr ⟨hv₃, reachIn_trans s t ((mem_compOf s t).mp hwC).2
        (reachIn_symm s t ((mem_compOf s t).mp hwC₃).2)⟩
    have hsubC₃ : univ.filter (fun e => ¬ (s e ∈ C₃ ↔ t e ∈ C₃)) ⊆
        univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
      rw [← hcut_eq]
      exact cut_comp_subset s t Sᶜ v₃
    have hdisjCut : Disjoint (univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C)))
        (univ.filter (fun e => ¬ (s e ∈ C₃ ↔ t e ∈ C₃))) := by
      rw [Finset.disjoint_left]
      intro e heC heC₃
      have h1 := (mem_filter.mp heC).2
      have h2 := (mem_filter.mp heC₃).2
      have hS_e := (mem_filter.mp (hsubC heC)).2
      by_cases hs : s e ∈ S
      · have hsC : s e ∉ C := fun h => (mem_compl.mp (hCsub h)) hs
        have hsC₃ : s e ∉ C₃ := fun h => (mem_compl.mp (hC₃sub h)) hs
        have htC : t e ∈ C := by
          by_contra ht; exact h1 ⟨fun h => (hsC h).elim, fun h => (ht h).elim⟩
        have htC₃ : t e ∈ C₃ := by
          by_contra ht; exact h2 ⟨fun h => (hsC₃ h).elim, fun h => (ht h).elim⟩
        exact (Finset.disjoint_left.mp hdisj) htC htC₃
      · have ht : t e ∈ S := by
          by_contra ht; exact hS_e ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩
        have htC : t e ∉ C := fun h => (mem_compl.mp (hCsub h)) ht
        have htC₃ : t e ∉ C₃ := fun h => (mem_compl.mp (hC₃sub h)) ht
        have hsC : s e ∈ C := by
          by_contra hs'; exact h1 ⟨fun h => (hs' h).elim, fun h => (htC h).elim⟩
        have hsC₃ : s e ∈ C₃ := by
          by_contra hs'; exact h2 ⟨fun h => (hs' h).elim, fun h => (htC₃ h).elim⟩
        exact (Finset.disjoint_left.mp hdisj) hsC hsC₃
    have hcard_union := Finset.card_le_card (Finset.union_subset hsubC hsubC₃)
    rw [Finset.card_union_of_disjoint hdisjCut] at hcard_union
    have he₃C₃ : e₃ ∈ univ.filter (fun e => ¬ (s e ∈ C₃ ↔ t e ∈ C₃)) := by
      refine mem_filter.mpr ⟨mem_univ e₃, ?_⟩
      have hv₃C₃ : v₃ ∈ C₃ := (mem_compOf s t).mpr ⟨hv₃, Relation.ReflTransGen.refl⟩
      rcases he₃v₃ with rfl | rfl
      · have hs : s e₃ ∉ S := mem_compl.mp hv₃
        have htS : t e₃ ∈ S := by
          by_contra ht; exact hcross₃ ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩
        have htC₃ : t e₃ ∉ C₃ := fun h => (mem_compl.mp (hC₃sub h)) htS
        exact fun h => htC₃ (h.mp hv₃C₃)
      · have ht : t e₃ ∉ S := mem_compl.mp hv₃
        have hsS : s e₃ ∈ S := by
          by_contra hs; exact hcross₃ ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩
        have hsC₃ : s e₃ ∉ C₃ := fun h => (mem_compl.mp (hC₃sub h)) hsS
        exact fun h => hsC₃ (h.mpr hv₃C₃)
    have hposC₃ : 0 < (univ.filter (fun e => ¬ (s e ∈ C₃ ↔ t e ∈ C₃))).card :=
      Finset.card_pos.mpr ⟨e₃, he₃C₃⟩
    have hne1C₃ := no_single_cut s t hbr C₃
    omega
  refine ⟨C, hCsub, ⟨v₁, hv₁C⟩, comp_inducesConnected s t Sᶜ v₁, ?_⟩
  intro e he
  have heC : e ∈ univ.filter (fun e => ¬ (s e ∈ C ↔ t e ∈ C)) := by
    rw [hcutC_eq]; exact mem_filter.mpr ⟨mem_univ e, he⟩
  have hc := (mem_filter.mp heC).2
  by_cases hs : s e ∈ S
  · have hsC : s e ∉ C := fun h => (mem_compl.mp (hCsub h)) hs
    have htC : t e ∈ C := by
      by_contra ht; exact hc ⟨fun h => (hsC h).elim, fun h => (ht h).elim⟩
    exact Or.inl ⟨hs, htC⟩
  · have ht : t e ∈ S := by
      by_contra ht; exact he ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩
    have htC : t e ∉ C := fun h => (mem_compl.mp (hCsub h)) ht
    have hsC : s e ∈ C := by
      by_contra hs'; exact hc ⟨fun h => (hs' h).elim, fun h => (htC h).elim⟩
    exact Or.inr ⟨ht, hsC⟩

private lemma case_zero [Fintype V] [Fintype E]
    (hbr : Bridgeless s t) (hnpet : ¬ HasMinor s t petersen)
    (hcub : ∀ v, (univ.filter (fun e => s e = v)).card + (univ.filter (fun e => t e = v)).card = 3)
    (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card)
    (hcut0 : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 0) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W)
      (a b : F → W) (j : V → W) (q : E → F),
      Fintype.card W < Fintype.card V ∧ Bridgeless a b ∧ ¬ HasMinor a b petersen ∧
      (∀ w, (univ.filter (fun e => a e = w)).card + (univ.filter (fun e => b e = w)).card = 3) ∧
      ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
        ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
        ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
        ((univ.filter D).filter (fun e => a e = j v)).card +
        ((univ.filter D).filter (fun e => b e = j v)).card := by
  have hnocut : ∀ e : E, s e ∈ S ↔ t e ∈ S := by
    intro e
    by_contra hc
    have hmem : e ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) :=
      mem_filter.mpr ⟨mem_univ e, hc⟩
    have := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have he₀_ex : ∃ e₀ : E, s e₀ ∈ S := by
    have hdeg := hcub v₀
    have hpos : 0 < (univ.filter (fun e => s e = v₀)).card ∨
        0 < (univ.filter (fun e => t e = v₀)).card := by omega
    rcases hpos with h | h
    · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp h
      exact ⟨e₀, (mem_filter.mp he₀).2 ▸ hv₀⟩
    · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp h
      exact ⟨e₀, (hnocut e₀).mpr ((mem_filter.mp he₀).2 ▸ hv₀)⟩
  obtain ⟨e₀, he₀⟩ := he₀_ex
  let W := {v : V // v ∈ S}
  let F := {e : E // s e ∈ S}
  let a : F → W := fun e => ⟨s e.1, e.2⟩
  let b : F → W := fun e => ⟨t e.1, (hnocut e.1).mp e.2⟩
  let j : V → W := fun v => if hv : v ∈ S then ⟨v, hv⟩ else ⟨v₀, hv₀⟩
  let q : E → F := fun e => if he : s e ∈ S then ⟨e, he⟩ else ⟨e₀, he₀⟩
  have hcardW : Fintype.card W < Fintype.card V := by
    have h1 : Fintype.card W = S.card := Fintype.card_coe S
    have h2 : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega
  have hbrW : Bridgeless a b := by
    intro f
    have hw := hbr f.1
    have hwalk : ∀ {x y : V} (hx : x ∈ S), Relation.ReflTransGen (AdjWithout s t f.1) x y →
        ∀ (hy : y ∈ S), Relation.ReflTransGen (AdjWithout a b f) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hxy
      induction hxy with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | tail hxz hstep ih =>
        rename_i z w
        intro hwS
        obtain ⟨e', hne, hend⟩ := hstep
        have hzS : z ∈ S := by
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hnocut e').mpr hwS
          · exact (hnocut e').mp hwS
        have he'S : s e' ∈ S := by
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzS
          · exact hwS
        refine Relation.ReflTransGen.tail (ih hzS)
          ⟨⟨e', he'S⟩, fun heq => hne (congrArg Subtype.val heq), ?_⟩
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    exact hwalk f.2 hw ((hnocut f.1).mp f.2)
  have hnpetW : ¬ HasMinor a b petersen := by
    rintro ⟨B', hne', hdisj', hconn', hedge'⟩
    apply hnpet
    refine ⟨fun p => Subtype.val '' B' p, ?_, ?_, ?_, ?_⟩
    · intro p; exact (hne' p).image Subtype.val
    · intro p q hpq
      exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj' p q hpq)
    · intro p
      rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
      have hpath := hconn' p u hu w hw
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨hx, hy, ⟨f, hst⟩⟩ := hstep
        refine Relation.ReflTransGen.tail (ih hx) ⟨⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩, ⟨f.1, ?_⟩⟩
        rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Set.mem_singleton_iff] at h1 h2
          exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · rw [Set.mem_singleton_iff] at h1 h2
          exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · intro p q hpq
      obtain ⟨f, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hedge' p q hpq
      · exact ⟨f.1, Or.inl ⟨⟨a f, h1, rfl⟩, ⟨b f, h2, rfl⟩⟩⟩
      · exact ⟨f.1, Or.inr ⟨⟨a f, h1, rfl⟩, ⟨b f, h2, rfl⟩⟩⟩
  have hpull : ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
      ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
      ((univ.filter D).filter (fun e => a e = j v)).card +
      ((univ.filter D).filter (fun e => b e = j v)).card := by
    intro v hv D _
    have hjv : j v = ⟨v, hv⟩ := dif_pos hv
    rw [hjv]
    congr 1
    · refine Finset.card_bij (fun e he => ⟨e, by
          have := (mem_filter.mp he).2; rw [this]; exact hv⟩) ?_ ?_ ?_
      · intro e he
        have he' := mem_filter.mp he
        have hD := (mem_filter.mp he'.1).2
        have hsS : s e ∈ S := he'.2 ▸ hv
        have hqe : q e = ⟨e, hsS⟩ := dif_pos hsS
        rw [hqe] at hD
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hD⟩, Subtype.ext he'.2⟩
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro f hf
        have hf' := mem_filter.mp hf
        have hD := (mem_filter.mp hf'.1).2
        have hse : s f.1 = v := congrArg Subtype.val hf'.2
        refine ⟨f.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hse⟩, rfl⟩
        have hqf : q f.1 = f := dif_pos f.2
        rwa [hqf]
    · refine Finset.card_bij (fun e he => ⟨e, (hnocut e).mpr (by
          have := (mem_filter.mp he).2; rw [this]; exact hv)⟩) ?_ ?_ ?_
      · intro e he
        have he' := mem_filter.mp he
        have hD := (mem_filter.mp he'.1).2
        have hsS : s e ∈ S := (hnocut e).mpr (he'.2 ▸ hv)
        have hqe : q e = ⟨e, hsS⟩ := dif_pos hsS
        rw [hqe] at hD
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hD⟩, Subtype.ext he'.2⟩
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro f hf
        have hf' := mem_filter.mp hf
        have hD := (mem_filter.mp hf'.1).2
        have hte : t f.1 = v := congrArg Subtype.val hf'.2
        refine ⟨f.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hte⟩, rfl⟩
        have hqf : q f.1 = f := dif_pos f.2
        rwa [hqf]
  have hcubW : ∀ w : W, (univ.filter (fun e => a e = w)).card +
      (univ.filter (fun e => b e = w)).card = 3 := by
    intro w
    have h := hpull w.1 w.2 (fun _ => True) inferInstance
    have hjw : j w.1 = w := dif_pos w.2
    rw [hjw] at h
    simpa [hcub w.1] using h.symm
  exact ⟨W, F, inferInstance, inferInstance, inferInstance, a, b, j, q,
    hcardW, hbrW, hnpetW, hcubW, hpull⟩

private lemma case_two [Fintype V] [Fintype E] [DecidableEq E]
    (hbr : Bridgeless s t) (hnpet : ¬ HasMinor s t petersen)
    (hcub : ∀ v, (univ.filter (fun e => s e = v)).card + (univ.filter (fun e => t e = v)).card = 3)
    (S : Finset V) (_hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card)
    (hcut2 : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 2) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W)
      (a b : F → W) (j : V → W) (q : E → F),
      Fintype.card W < Fintype.card V ∧ Bridgeless a b ∧ ¬ HasMinor a b petersen ∧
      (∀ w, (univ.filter (fun e => a e = w)).card + (univ.filter (fun e => b e = w)).card = 3) ∧
      ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
        ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
        ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
        ((univ.filter D).filter (fun e => a e = j v)).card +
        ((univ.filter D).filter (fun e => b e = j v)).card := by
  obtain ⟨e₁, e₂, hne12, hcut_eq⟩ := Finset.card_eq_two.mp hcut2
  obtain ⟨C, hCsub, hCne, hCconn, hCall⟩ := all_cut_in_single_comp s t hbr S (by omega)
    (Finset.card_pos.mp (by omega))
  have he₁_cross : ¬ (s e₁ ∈ S ↔ t e₁ ∈ S) := by
    have : e₁ ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by rw [hcut_eq]; simp
    exact (mem_filter.mp this).2
  have he₂_cross : ¬ (s e₂ ∈ S ↔ t e₂ ∈ S) := by
    have : e₂ ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by rw [hcut_eq]; simp
    exact (mem_filter.mp this).2
  have h1 := hCall e₁ he₁_cross
  have h2 := hCall e₂ he₂_cross
  let W := {v : V // v ∈ S}
  let F := Option {e : E // s e ∈ S ∧ t e ∈ S}
  have hu₁_ex : ∃ u₁ : W, ∃ v₁ ∈ C, (s e₁ = u₁.1 ∧ t e₁ = v₁) ∨ (t e₁ = u₁.1 ∧ s e₁ = v₁) := by
    rcases h1 with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ⟨⟨s e₁, hs⟩, t e₁, ht, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨t e₁, ht⟩, s e₁, hs, Or.inr ⟨rfl, rfl⟩⟩
  have hu₂_ex : ∃ u₂ : W, ∃ v₂ ∈ C, (s e₂ = u₂.1 ∧ t e₂ = v₂) ∨ (t e₂ = u₂.1 ∧ s e₂ = v₂) := by
    rcases h2 with ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ⟨⟨s e₂, hs⟩, t e₂, ht, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨t e₂, ht⟩, s e₂, hs, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨u₁, v₁, hv₁C, he₁end⟩ := hu₁_ex
  obtain ⟨u₂, v₂, hv₂C, he₂end⟩ := hu₂_ex
  let a : F → W := fun f => match f with
    | none => u₁
    | some e => ⟨s e.1, e.2.1⟩
  let b : F → W := fun f => match f with
    | none => u₂
    | some e => ⟨t e.1, e.2.2⟩
  let j : V → W := fun v => if hv : v ∈ S then ⟨v, hv⟩ else u₁
  let q : E → F := fun e => if h : s e ∈ S ∧ t e ∈ S then some ⟨e, h⟩ else none
  have hcardW : Fintype.card W < Fintype.card V := by
    have h1 : Fintype.card W = S.card := Fintype.card_coe S
    have h2 : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega
  have hbrW : Bridgeless a b := by
    intro f
    cases f with
    | none =>
      have hw₁ : Relation.ReflTransGen (AdjWithout s t e₁) u₁.1 v₁ := by
        rcases he₁end with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · rw [← hs, ← ht]; exact hbr e₁
        · rw [← hs, ← ht]; exact reflTransGen_adjWithout_symm s t (hbr e₁)
      have hv₁notS : v₁ ∉ S := mem_compl.mp (hCsub hv₁C)
      obtain ⟨u, huS, v, hvnotS, e', hne', hend', hpath⟩ := first_exit s t u₁.2 hv₁notS hw₁
      have he'cut : e' ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
        refine mem_filter.mpr ⟨mem_univ e', ?_⟩
        rcases hend' with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
        · exact fun h => hvnotS (htv ▸ h.mp (hsu ▸ huS))
        · exact fun h => hvnotS (hsv ▸ h.mpr (htu ▸ huS))
      rw [hcut_eq, mem_insert, mem_singleton] at he'cut
      have he'eq : e' = e₂ := he'cut.resolve_left hne'
      subst he'eq
      have hu_eq : u = u₂.1 := by
        rcases hend' with ⟨hsu, htv⟩ | ⟨hsv, htu⟩ <;>
        rcases he₂end with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
        · exact hsu.symm.trans hs2
        · exfalso; rw [ht2] at htv; exact hvnotS (htv ▸ u₂.2)
        · exfalso; rw [hs2] at hsv; exact hvnotS (hsv ▸ u₂.2)
        · exact htu.symm.trans ht2
      change Relation.ReflTransGen (AdjWithout a b none) u₁ u₂
      have hlift : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S),
          Relation.ReflTransGen (fun p r => p ∈ S ∧ r ∈ S ∧ AdjWithout s t e₁ p r) x y →
          Relation.ReflTransGen (AdjWithout a b none) ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          obtain ⟨hpS, hrS, ⟨e'', _, hst''⟩⟩ := hstep
          have he''in : s e'' ∈ S ∧ t e'' ∈ S := by
            rcases hst'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hpS, hrS⟩
            · exact ⟨hrS, hpS⟩
          refine Relation.ReflTransGen.tail (ih hpS)
            ⟨some ⟨e'', he''in⟩, Option.some_ne_none _, ?_⟩
          rcases hst'' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      have hres := hlift u₁.2 huS hpath
      have hu_sub : (⟨u, huS⟩ : W) = u₂ := Subtype.ext hu_eq
      rwa [hu_sub] at hres
    | some e₀ =>
      have hw := hbr e₀.1
      have hproj : ∀ {x y : V}, Relation.ReflTransGen (AdjWithout s t e₀.1) x y →
          Relation.ReflTransGen (AdjWithout a b (some e₀)) (j x) (j y) := by
        intro x y hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail z w _ hstep ih =>
          obtain ⟨e', hne', hend'⟩ := hstep
          refine Relation.ReflTransGen.trans ih ?_
          by_cases hz : z ∈ S
          · by_cases hwS : w ∈ S
            · have he'in : s e' ∈ S ∧ t e' ∈ S := by
                rcases hend' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hz, hwS⟩
                · exact ⟨hwS, hz⟩
              refine Relation.ReflTransGen.single
                ⟨some ⟨e', he'in⟩, fun h => hne' (congrArg Subtype.val (Option.some.inj h)), ?_⟩
              simp only [j, dif_pos hz, dif_pos hwS]
              rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            · have he'cut : e' ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
                refine mem_filter.mpr ⟨mem_univ e', ?_⟩
                rcases hend' with ⟨hsz, htw⟩ | ⟨hsw, htz⟩
                · exact fun h => hwS (htw ▸ h.mp (hsz ▸ hz))
                · exact fun h => hwS (hsw ▸ h.mpr (htz ▸ hz))
              rw [hcut_eq, mem_insert, mem_singleton] at he'cut
              simp only [j, dif_pos hz, dif_neg hwS]
              rcases he'cut with rfl | rfl
              · have hz1 : z = u₁.1 := by
                  rcases hend' with ⟨hsz, htw⟩ | ⟨hsw, htz⟩ <;>
                  rcases he₁end with ⟨hs1, ht1⟩ | ⟨ht1, hs1⟩
                  · exact hsz.symm.trans hs1
                  · exfalso; exact hwS (htw.symm.trans ht1 ▸ u₁.2)
                  · exfalso; exact hwS (hsw.symm.trans hs1 ▸ u₁.2)
                  · exact htz.symm.trans ht1
                rw [show (⟨z, hz⟩ : W) = u₁ from Subtype.ext hz1]
              · have hz2 : z = u₂.1 := by
                  rcases hend' with ⟨hsz, htw⟩ | ⟨hsw, htz⟩ <;>
                  rcases he₂end with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
                  · exact hsz.symm.trans hs2
                  · exfalso; exact hwS (htw.symm.trans ht2 ▸ u₂.2)
                  · exfalso; exact hwS (hsw.symm.trans hs2 ▸ u₂.2)
                  · exact htz.symm.trans ht2
                rw [show (⟨z, hz⟩ : W) = u₂ from Subtype.ext hz2]
                exact Relation.ReflTransGen.single ⟨none, by simp, Or.inr ⟨rfl, rfl⟩⟩
          · by_cases hwS : w ∈ S
            · have he'cut : e' ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) := by
                refine mem_filter.mpr ⟨mem_univ e', ?_⟩
                rcases hend' with ⟨hsz, htw⟩ | ⟨hsw, htz⟩
                · exact fun h => hz (hsz ▸ h.mpr (htw ▸ hwS))
                · exact fun h => hz (htz ▸ h.mp (hsw ▸ hwS))
              rw [hcut_eq, mem_insert, mem_singleton] at he'cut
              simp only [j, dif_neg hz, dif_pos hwS]
              rcases he'cut with rfl | rfl
              · have hw1 : w = u₁.1 := by
                  rcases hend' with ⟨hsz, htw⟩ | ⟨hsw, htz⟩ <;>
                  rcases he₁end with ⟨hs1, ht1⟩ | ⟨ht1, hs1⟩
                  · exfalso; exact hz (hsz.symm.trans hs1 ▸ u₁.2)
                  · exact htw.symm.trans ht1
                  · exact hsw.symm.trans hs1
                  · exfalso; exact hz (htz.symm.trans ht1 ▸ u₁.2)
                rw [show (⟨w, hwS⟩ : W) = u₁ from Subtype.ext hw1]
              · have hw2 : w = u₂.1 := by
                  rcases hend' with ⟨hsz, htw⟩ | ⟨hsw, htz⟩ <;>
                  rcases he₂end with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
                  · exfalso; exact hz (hsz.symm.trans hs2 ▸ u₂.2)
                  · exact htw.symm.trans ht2
                  · exact hsw.symm.trans hs2
                  · exfalso; exact hz (htz.symm.trans ht2 ▸ u₂.2)
                rw [show (⟨w, hwS⟩ : W) = u₂ from Subtype.ext hw2]
                exact Relation.ReflTransGen.single ⟨none, by simp, Or.inl ⟨rfl, rfl⟩⟩
            · simp only [j, dif_neg hz, dif_neg hwS]
              exact Relation.ReflTransGen.refl
      have hres := hproj hw
      have hjs : j (s e₀.1) = a (some e₀) := dif_pos e₀.2.1
      have hjt : j (t e₀.1) = b (some e₀) := dif_pos e₀.2.2
      rwa [hjs, hjt] at hres
  have hnpetW : ¬ HasMinor a b petersen := by
    classical
    rintro ⟨B', hne', hdisj', hconn', hedge'⟩
    apply hnpet
    by_cases hu1_hit : ∃ p₀, u₁ ∈ B' p₀
    · obtain ⟨p₀, hp₀⟩ := hu1_hit
      let B : {x : Finset (Fin 5) // x.card = 2} → Set V := fun p =>
        (Subtype.val '' B' p) ∪ if p = p₀ then (C : Set V) else ∅
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · intro p
        obtain ⟨w, hw⟩ := hne' p
        exact ⟨w.1, Or.inl ⟨w, hw, rfl⟩⟩
      · intro p q hpq
        rw [Set.disjoint_left]
        intro x hxp hxq
        rcases hxp with ⟨w, hw, rfl⟩ | hxpC
        · rcases hxq with ⟨w', hw', hww'⟩ | hxqC
          · have : w = w' := Subtype.ext hww'.symm
            subst this
            exact (Set.disjoint_left.mp (hdisj' p q hpq)) hw hw'
          · split_ifs at hxqC with hqp
            · exact (mem_compl.mp (hCsub hxqC)) w.2
            · exact hxqC
        · split_ifs at hxpC with hpp
          · rcases hxq with ⟨w', _, rfl⟩ | hxqC
            · exact (mem_compl.mp (hCsub hxpC)) w'.2
            · split_ifs at hxqC with hqp
              · exact hpq (hpp.trans hqp.symm)
              · exact hxqC
          · exact hxpC
      · intro p
        by_cases hpp : p = p₀
        · subst p
          have hC_in_B : ∀ c ∈ C, c ∈ B p₀ := fun c hc => Or.inr (by simp [hc])
          have hC_conn_B : ∀ c₁ ∈ C, ∀ c₂ ∈ C,
              Relation.ReflTransGen (fun x y => x ∈ B p₀ ∧ y ∈ B p₀ ∧ EdgeBetween s t {x} {y})
                c₁ c₂ := by
            intro c₁ hc₁ c₂ hc₂
            have hp := hCconn c₁ hc₁ c₂ hc₂
            induction hp with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              exact Relation.ReflTransGen.tail (ih hstep.1) ⟨hC_in_B _ hstep.1, hC_in_B _ hstep.2.1, hstep.2.2⟩
          have hu1_to_v1 : Relation.ReflTransGen
              (fun x y => x ∈ B p₀ ∧ y ∈ B p₀ ∧ EdgeBetween s t {x} {y}) u₁.1 v₁ := by
            refine Relation.ReflTransGen.single
              ⟨Or.inl ⟨u₁, hp₀, rfl⟩, hC_in_B v₁ hv₁C, ⟨e₁, ?_⟩⟩
            rcases he₁end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
          have hliftB' : ∀ w₁ ∈ B' p₀, ∀ w₂ ∈ B' p₀,
              Relation.ReflTransGen (fun x y => x ∈ B p₀ ∧ y ∈ B p₀ ∧ EdgeBetween s t {x} {y})
                w₁.1 w₂.1 := by
            intro w₁ hw₁ w₂ hw₂
            have hp := hconn' p₀ w₁ hw₁ w₂ hw₂
            induction hp with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              obtain ⟨hx, hy, ⟨f, hst⟩⟩ := hstep
              refine Relation.ReflTransGen.trans (ih hx) ?_
              cases f with
              | some e' =>
                refine Relation.ReflTransGen.single
                  ⟨Or.inl ⟨_, hx, rfl⟩, Or.inl ⟨_, hy, rfl⟩, ⟨e'.1, ?_⟩⟩
                rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [Set.mem_singleton_iff] at h1 h2
                  exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                · rw [Set.mem_singleton_iff] at h1 h2
                  exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
              | none =>
                have hv2_to_u2 : Relation.ReflTransGen
                    (fun x y => x ∈ B p₀ ∧ y ∈ B p₀ ∧ EdgeBetween s t {x} {y}) v₂ u₂.1 := by
                  have hu2B' : u₂ ∈ B' p₀ := by
                    rcases hst with ⟨_, h2⟩ | ⟨_, h2⟩
                    · rw [Set.mem_singleton_iff] at h2; change u₂ = _ at h2; exact h2 ▸ hy
                    · rw [Set.mem_singleton_iff] at h2; change u₂ = _ at h2; exact h2 ▸ hx
                  refine Relation.ReflTransGen.single
                    ⟨hC_in_B v₂ hv₂C, Or.inl ⟨u₂, hu2B', rfl⟩, ⟨e₂, ?_⟩⟩
                  rcases he₂end with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩
                  · exact Or.inl ⟨h2, h1⟩
                have hu1_to_u2 := Relation.ReflTransGen.trans hu1_to_v1
                  (Relation.ReflTransGen.trans (hC_conn_B v₁ hv₁C v₂ hv₂C) hv2_to_u2)
                have hrevB : ∀ {x y : V},
                    Relation.ReflTransGen (fun x y => x ∈ B p₀ ∧ y ∈ B p₀ ∧ EdgeBetween s t {x} {y}) x y →
                    Relation.ReflTransGen (fun x y => x ∈ B p₀ ∧ y ∈ B p₀ ∧ EdgeBetween s t {x} {y}) y x := by
                  intro x y h
                  induction h with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ hs ih' =>
                    exact Relation.ReflTransGen.head
                      ⟨hs.2.1, hs.1, edgeBetween_singleton_symm s t hs.2.2⟩ ih'
                have hu2_to_u1 := hrevB hu1_to_u2
                rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [Set.mem_singleton_iff] at h1 h2
                  rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
                  exact hu1_to_u2
                · rw [Set.mem_singleton_iff] at h1 h2
                  rw [← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
                  exact hu2_to_u1
          intro x hx y hy
          have hto_u1 : ∀ z ∈ B p₀,
              Relation.ReflTransGen (fun a b => a ∈ B p₀ ∧ b ∈ B p₀ ∧ EdgeBetween s t {a} {b})
                u₁.1 z := by
            intro z hz
            rcases hz with ⟨w, hw, rfl⟩ | hzC
            · exact hliftB' u₁ hp₀ w hw
            · simp only [↓reduceIte] at hzC
              exact Relation.ReflTransGen.trans hu1_to_v1 (hC_conn_B v₁ hv₁C z hzC)
          have hfrom_u1 : ∀ z ∈ B p₀,
              Relation.ReflTransGen (fun a b => a ∈ B p₀ ∧ b ∈ B p₀ ∧ EdgeBetween s t {a} {b})
                z u₁.1 := by
            intro z hz
            have h := hto_u1 z hz
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hs ih =>
              exact Relation.ReflTransGen.head
                ⟨hs.2.1, hs.1, edgeBetween_singleton_symm s t hs.2.2⟩ (ih hs.1)
          exact Relation.ReflTransGen.trans (hfrom_u1 x hx) (hto_u1 y hy)
        · have hu1_not : u₁ ∉ B' p := fun h =>
            (Set.disjoint_left.mp (hdisj' p p₀ hpp)) h hp₀
          intro x hx y hy
          have hx' : x ∈ Subtype.val '' B' p := by simpa [B, hpp] using hx
          have hy' : y ∈ Subtype.val '' B' p := by simpa [B, hpp] using hy
          obtain ⟨w₁, hw₁, rfl⟩ := hx'
          obtain ⟨w₂, hw₂, rfl⟩ := hy'
          have hp := hconn' p w₁ hw₁ w₂ hw₂
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            obtain ⟨hx1, hy1, ⟨f, hst⟩⟩ := hstep
            cases f with
            | none =>
              rcases hst with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [Set.mem_singleton_iff] at h1; change u₁ = _ at h1; exact (hu1_not (h1 ▸ hx1)).elim
              · rw [Set.mem_singleton_iff] at h1; change u₁ = _ at h1; exact (hu1_not (h1 ▸ hy1)).elim
            | some e' =>
              refine Relation.ReflTransGen.tail (ih hx1 (Or.inl ⟨_, hx1, rfl⟩))
                ⟨Or.inl ⟨_, hx1, rfl⟩, Or.inl ⟨_, hy1, rfl⟩, ⟨e'.1, ?_⟩⟩
              rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Set.mem_singleton_iff] at h1 h2
                exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
              · rw [Set.mem_singleton_iff] at h1 h2
                exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · intro p q hpq
        obtain ⟨f, hst⟩ := hedge' p q hpq
        cases f with
        | some e' =>
          rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e'.1, Or.inl ⟨Or.inl ⟨a (some e'), h1, rfl⟩, Or.inl ⟨b (some e'), h2, rfl⟩⟩⟩
          · exact ⟨e'.1, Or.inr ⟨Or.inl ⟨a (some e'), h1, rfl⟩, Or.inl ⟨b (some e'), h2, rfl⟩⟩⟩
        | none =>
          rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hp_eq : p = p₀ := by
              by_contra hne
              exact (Set.disjoint_left.mp (hdisj' p p₀ hne)) h1 hp₀
            subst p
            have hv2B : v₂ ∈ B p₀ := Or.inr (by simp [hv₂C])
            have hu2B : u₂.1 ∈ B q := Or.inl ⟨u₂, h2, rfl⟩
            rcases he₂end with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
            · exact ⟨e₂, Or.inr ⟨hs2 ▸ hu2B, ht2 ▸ hv2B⟩⟩
            · exact ⟨e₂, Or.inl ⟨hs2 ▸ hv2B, ht2 ▸ hu2B⟩⟩
          · have hq_eq : q = p₀ := by
              by_contra hne
              exact (Set.disjoint_left.mp (hdisj' q p₀ hne)) h1 hp₀
            subst q
            have hv2B : v₂ ∈ B p₀ := Or.inr (by simp [hv₂C])
            have hu2B : u₂.1 ∈ B p := Or.inl ⟨u₂, h2, rfl⟩
            rcases he₂end with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
            · exact ⟨e₂, Or.inl ⟨hs2 ▸ hu2B, ht2 ▸ hv2B⟩⟩
            · exact ⟨e₂, Or.inr ⟨hs2 ▸ hv2B, ht2 ▸ hu2B⟩⟩
    · push Not at hu1_hit
      refine ⟨fun p => Subtype.val '' B' p, ?_, ?_, ?_, ?_⟩
      · intro p; exact (hne' p).image Subtype.val
      · intro p q hpq
        exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj' p q hpq)
      · intro p
        rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
        have hp := hconn' p w₁ hw₁ w₂ hw₂
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          obtain ⟨hx, hy, ⟨f, hst⟩⟩ := hstep
          cases f with
          | none =>
            rcases hst with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [Set.mem_singleton_iff] at h1; change u₁ = _ at h1; exact (hu1_hit p (h1 ▸ hx)).elim
            · rw [Set.mem_singleton_iff] at h1; change u₁ = _ at h1; exact (hu1_hit p (h1 ▸ hy)).elim
          | some e' =>
            refine Relation.ReflTransGen.tail (ih hx) ⟨⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩, ⟨e'.1, ?_⟩⟩
            rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Set.mem_singleton_iff] at h1 h2
              exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · rw [Set.mem_singleton_iff] at h1 h2
              exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · intro p q hpq
        obtain ⟨f, hst⟩ := hedge' p q hpq
        cases f with
        | none =>
          rcases hst with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hu1_hit p h1).elim
          · exact (hu1_hit q h1).elim
        | some e' =>
          rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e'.1, Or.inl ⟨⟨a (some e'), h1, rfl⟩, ⟨b (some e'), h2, rfl⟩⟩⟩
          · exact ⟨e'.1, Or.inr ⟨⟨a (some e'), h1, rfl⟩, ⟨b (some e'), h2, rfl⟩⟩⟩
  have hpull : ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
      ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
      ((univ.filter D).filter (fun e => a e = j v)).card +
      ((univ.filter D).filter (fun e => b e = j v)).card := by
    intro v hv D _
    have hjv : j v = ⟨v, hv⟩ := dif_pos hv
    rw [hjv]
    have hsplit : ∀ {α : Type} (A : Finset α) (P : α → Prop) [DecidablePred P],
        (A.filter P).card + (A.filter (fun x => ¬ P x)).card = A.card := by
      intro α A P _
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ x ∈ A, ((if P x then 1 else 0) + (if ¬ P x then 1 else 0))
          = ∑ _x ∈ A, 1 := Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]
        _ = A.card := by simp
    have hL_split :
        ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
        ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
        (((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∈ S)).card +
        (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∈ S)).card +
        ((((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∉ S)).card +
        (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∉ S)).card) := by
      have h1 := hsplit ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)) (fun e => t e ∈ S)
      have h2 := hsplit ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)) (fun e => s e ∈ S)
      omega
    have hR_split :
        ((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).card +
        ((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).card =
        (((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).filter (fun f => f.isSome = true)).card +
        (((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).filter (fun f => f.isSome = true)).card +
        ((((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card +
        (((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card) := by
      have h1 := hsplit ((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)) (fun f => f.isSome = true)
      have h2 := hsplit ((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)) (fun f => f.isSome = true)
      omega
    rw [hL_split, hR_split]
    have h_int_s :
        (((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∈ S)).card =
        (((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).filter (fun f => f.isSome = true)).card := by
      refine Finset.card_bij (fun e he => some ⟨e, by
          have h1 := mem_filter.mp he
          have h2 := mem_filter.mp h1.1
          exact ⟨h2.2 ▸ hv, h1.2⟩⟩) ?_ ?_ ?_
      · intro e he
        have h1 := mem_filter.mp he
        have h2 := mem_filter.mp h1.1
        have h3 := (mem_filter.mp h2.1).2
        have hin : s e ∈ S ∧ t e ∈ S := ⟨h2.2 ▸ hv, h1.2⟩
        have hqe : q e = some ⟨e, hin⟩ := dif_pos hin
        rw [hqe] at h3
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, Subtype.ext h2.2⟩, rfl⟩
      · intro e₁ _ e₂ _ h
        exact congrArg Subtype.val (Option.some.inj h)
      · intro f hf
        have h1 := mem_filter.mp hf
        cases f with
        | none => simp at h1
        | some e =>
          have h2 := mem_filter.mp h1.1
          have hD := (mem_filter.mp h2.1).2
          have hse : s e.1 = v := congrArg Subtype.val h2.2
          have hqe : q e.1 = some e := dif_pos e.2
          refine ⟨e.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rwa [hqe]⟩, hse⟩, e.2.2⟩, rfl⟩
    have h_int_t :
        (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∈ S)).card =
        (((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).filter (fun f => f.isSome = true)).card := by
      refine Finset.card_bij (fun e he => some ⟨e, by
          have h1 := mem_filter.mp he
          have h2 := mem_filter.mp h1.1
          exact ⟨h1.2, h2.2 ▸ hv⟩⟩) ?_ ?_ ?_
      · intro e he
        have h1 := mem_filter.mp he
        have h2 := mem_filter.mp h1.1
        have h3 := (mem_filter.mp h2.1).2
        have hin : s e ∈ S ∧ t e ∈ S := ⟨h1.2, h2.2 ▸ hv⟩
        have hqe : q e = some ⟨e, hin⟩ := dif_pos hin
        rw [hqe] at h3
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, Subtype.ext h2.2⟩, rfl⟩
      · intro e₁ _ e₂ _ h
        exact congrArg Subtype.val (Option.some.inj h)
      · intro f hf
        have h1 := mem_filter.mp hf
        cases f with
        | none => simp at h1
        | some e =>
          have h2 := mem_filter.mp h1.1
          have hD := (mem_filter.mp h2.1).2
          have hte : t e.1 = v := congrArg Subtype.val h2.2
          have hqe : q e.1 = some e := dif_pos e.2
          refine ⟨e.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rwa [hqe]⟩, hte⟩, e.2.1⟩, rfl⟩
    have h_bd :
        (((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∉ S)).card +
        (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∉ S)).card =
        (((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card +
        (((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card := by
      by_cases hDn : D none
      · have hRa : (((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card =
            if u₁.1 = v then 1 else 0 := by
          split_ifs with h
          · rw [Finset.card_eq_one]
            refine ⟨none, ?_⟩
            ext f; cases f <;> simp [a, hDn, show u₁ = ⟨v, hv⟩ from Subtype.ext h]
          · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro f hf
            cases f with
            | none =>
              have := (mem_filter.mp (mem_filter.mp hf).1).2
              exact h (congrArg Subtype.val this)
            | some _ => simp at hf
        have hRb : (((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card =
            if u₂.1 = v then 1 else 0 := by
          split_ifs with h
          · rw [Finset.card_eq_one]
            refine ⟨none, ?_⟩
            ext f; cases f <;> simp [b, hDn, show u₂ = ⟨v, hv⟩ from Subtype.ext h]
          · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro f hf
            cases f with
            | none =>
              have := (mem_filter.mp (mem_filter.mp hf).1).2
              exact h (congrArg Subtype.val this)
            | some _ => simp at hf
        have hdisj_st : Disjoint
            (((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∉ S))
            (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∉ S)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have hs : s e = v := (mem_filter.mp (mem_filter.mp h1).1).2
          have hsnot : s e ∉ S := (mem_filter.mp h2).2
          exact hsnot (hs ▸ hv)
        rw [← Finset.card_union_of_disjoint hdisj_st, hRa, hRb]
        have hunion_eq :
            (((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∉ S)) ∪
            (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∉ S)) =
            ({e₁, e₂} : Finset E).filter (fun e => (s e = v ∧ t e ∉ S) ∨ (t e = v ∧ s e ∉ S)) := by
          ext e
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro (⟨⟨_, hsv⟩, htn⟩ | ⟨⟨_, htv⟩, hsn⟩)
            · have hec : e ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) :=
                mem_filter.mpr ⟨mem_univ e, by intro h; exact htn (h.mp (hsv ▸ hv))⟩
              rw [hcut_eq, mem_insert, mem_singleton] at hec
              exact ⟨hec, Or.inl ⟨hsv, htn⟩⟩
            · have hec : e ∈ univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S)) :=
                mem_filter.mpr ⟨mem_univ e, by intro h; exact hsn (h.mpr (htv ▸ hv))⟩
              rw [hcut_eq, mem_insert, mem_singleton] at hec
              exact ⟨hec, Or.inr ⟨htv, hsn⟩⟩
          · rintro ⟨_, ⟨hsv, htn⟩ | ⟨htv, hsn⟩⟩
            · have hqe : q e = none := dif_neg (fun h => htn h.2)
              exact Or.inl ⟨⟨by rwa [hqe], hsv⟩, htn⟩
            · have hqe : q e = none := dif_neg (fun h => hsn h.1)
              exact Or.inr ⟨⟨by rwa [hqe], htv⟩, hsn⟩
        rw [hunion_eq, Finset.filter_insert, Finset.filter_singleton]
        have hv1not : v₁ ∉ S := mem_compl.mp (hCsub hv₁C)
        have hv2not : v₂ ∉ S := mem_compl.mp (hCsub hv₂C)
        have hp1 : ((s e₁ = v ∧ t e₁ ∉ S) ∨ (t e₁ = v ∧ s e₁ ∉ S)) ↔ u₁.1 = v := by
          rcases he₁end with ⟨hs1, ht1⟩ | ⟨ht1, hs1⟩
          · simp [hs1, ht1, hv1not, u₁.2]
          · simp [hs1, ht1, hv1not, u₁.2]
        have hp2 : ((s e₂ = v ∧ t e₂ ∉ S) ∨ (t e₂ = v ∧ s e₂ ∉ S)) ↔ u₂.1 = v := by
          rcases he₂end with ⟨hs2, ht2⟩ | ⟨ht2, hs2⟩
          · simp [hs2, ht2, hv2not, u₂.2]
          · simp [hs2, ht2, hv2not, u₂.2]
        simp only [hp1, hp2]
        by_cases h1v : u₁.1 = v <;> by_cases h2v : u₂.1 = v <;> simp [h1v, h2v, hne12]
      · have hzero1 : (((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).filter (fun e => t e ∉ S)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          have htn : t e ∉ S := (mem_filter.mp he).2
          have hD := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
          have hqe : q e = none := dif_neg (fun h => htn h.2)
          rw [hqe] at hD; exact hDn hD
        have hzero2 : (((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).filter (fun e => s e ∉ S)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          have hsn : s e ∉ S := (mem_filter.mp he).2
          have hD := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
          have hqe : q e = none := dif_neg (fun h => hsn h.1)
          rw [hqe] at hD; exact hDn hD
        have hzero3 : (((univ.filter D).filter (fun f => a f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro f hf
          cases f with
          | none => exact hDn (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).2
          | some _ => simp at hf
        have hzero4 : (((univ.filter D).filter (fun f => b f = ⟨v, hv⟩)).filter (fun f => ¬ f.isSome = true)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro f hf
          cases f with
          | none => exact hDn (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).2
          | some _ => simp at hf
        omega
    omega
  have hcubW : ∀ w : W, (univ.filter (fun e => a e = w)).card +
      (univ.filter (fun e => b e = w)).card = 3 := by
    intro w
    have h := hpull w.1 w.2 (fun _ => True) inferInstance
    have hjw : j w.1 = w := dif_pos w.2
    rw [hjw] at h
    simpa [hcub w.1] using h.symm
  exact ⟨W, F, inferInstance, inferInstance, inferInstance, a, b, j, q,
    hcardW, hbrW, hnpetW, hcubW, hpull⟩

private lemma case_three [Fintype V] [Fintype E] [DecidableEq E]
    (hbr : Bridgeless s t) (hnpet : ¬ HasMinor s t petersen)
    (hcub : ∀ v, (univ.filter (fun e => s e = v)).card + (univ.filter (fun e => t e = v)).card = 3)
    (S : Finset V) (_hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card)
    (hcut3 : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 3) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W)
      (a b : F → W) (j : V → W) (q : E → F),
      Fintype.card W < Fintype.card V ∧ Bridgeless a b ∧ ¬ HasMinor a b petersen ∧
      (∀ w, (univ.filter (fun e => a e = w)).card + (univ.filter (fun e => b e = w)).card = 3) ∧
      ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
        ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
        ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
        ((univ.filter D).filter (fun e => a e = j v)).card +
        ((univ.filter D).filter (fun e => b e = j v)).card := by
  have hcut_ne : (univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨C, hCsub, hCne, hCconn, hCall⟩ := all_cut_in_single_comp s t hbr S (by omega) hcut_ne
  obtain ⟨e₀, he₀cut⟩ := hcut_ne
  have he₀mem : s e₀ ∈ S ∨ t e₀ ∈ S := by
    have := (mem_filter.mp he₀cut).2
    tauto
  let W := Option {v : V // v ∈ S}
  let F := {e : E // s e ∈ S ∨ t e ∈ S}
  let j : V → W := fun v => if hv : v ∈ S then some ⟨v, hv⟩ else none
  let a : F → W := fun e => j (s e.1)
  let b : F → W := fun e => j (t e.1)
  let q : E → F := fun e => if he : s e ∈ S ∨ t e ∈ S then ⟨e, he⟩ else ⟨e₀, he₀mem⟩
  have hcardW : Fintype.card W < Fintype.card V := by
    have h1 : Fintype.card W = S.card + 1 := by simp [W, Fintype.card_option, Fintype.card_coe]
    have h2 : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    omega
  have hbrW : Bridgeless a b := by
    intro f
    have hw := hbr f.1
    have hproj : ∀ {x y : V}, Relation.ReflTransGen (AdjWithout s t f.1) x y →
        Relation.ReflTransGen (AdjWithout a b f) (j x) (j y) := by
      intro x y hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨e', hne', hend'⟩ := hstep
        refine Relation.ReflTransGen.trans ih ?_
        by_cases he' : s e' ∈ S ∨ t e' ∈ S
        · refine Relation.ReflTransGen.single
            ⟨⟨e', he'⟩, fun h => hne' (congrArg Subtype.val h), ?_⟩
          rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg j h1, congrArg j h2⟩
          · exact Or.inr ⟨congrArg j h1, congrArg j h2⟩
        · push Not at he'
          rcases hend' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [j, dif_neg he'.1, dif_neg he'.2]; exact Relation.ReflTransGen.refl
          · simp only [j, dif_neg he'.2, dif_neg he'.1]; exact Relation.ReflTransGen.refl
    exact hproj hw
  have hnpetW : ¬ HasMinor a b petersen := by
    classical
    rintro ⟨B', hne', hdisj', hconn', hedge'⟩
    apply hnpet
    let liftW : W → Set V := fun w => match w with
      | some v => {v.1}
      | none => (C : Set V)
    let B : {x : Finset (Fin 5) // x.card = 2} → Set V := fun p =>
      {v : V | ∃ hv : v ∈ S, some ⟨v, hv⟩ ∈ B' p} ∪ if none ∈ B' p then (C : Set V) else ∅
    have hlift_sub : ∀ p, ∀ w ∈ B' p, liftW w ⊆ B p := by
      intro p w hw
      cases w with
      | some v =>
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        exact Or.inl ⟨v.2, hw⟩
      | none =>
        intro x hx
        refine Or.inr ?_
        rw [if_pos hw]
        exact hx
    have hlift_ne : ∀ w : W, (liftW w).Nonempty := by
      intro w
      cases w with
      | some v => exact ⟨v.1, rfl⟩
      | none => exact hCne
    have hlift_conn : ∀ p, ∀ w ∈ B' p,
        ∀ x ∈ liftW w, ∀ y ∈ liftW w,
        Relation.ReflTransGen (fun u z => u ∈ B p ∧ z ∈ B p ∧ EdgeBetween s t {u} {z}) x y := by
      intro p w hw x hx y hy
      cases w with
      | some v =>
        rw [Set.mem_singleton_iff] at hx hy
        rw [hx, hy]
      | none =>
        have hp := hCconn x hx y hy
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih =>
          have h1 : _ ∈ liftW none := hs.1
          have h2 : _ ∈ liftW none := hs.2.1
          exact Relation.ReflTransGen.tail (ih hs.1)
            ⟨hlift_sub p none hw h1, hlift_sub p none hw h2, hs.2.2⟩
    have hedge_lift : ∀ (f : F), ∃ x ∈ liftW (a f), ∃ y ∈ liftW (b f),
        (s f.1 = x ∧ t f.1 = y) := by
      intro f
      by_cases hs : s f.1 ∈ S
      · by_cases ht : t f.1 ∈ S
        · refine ⟨s f.1, ?_, t f.1, ?_, rfl, rfl⟩
          · show s f.1 ∈ liftW (j (s f.1)); simp only [j, dif_pos hs, liftW]; rfl
          · show t f.1 ∈ liftW (j (t f.1)); simp only [j, dif_pos ht, liftW]; rfl
        · have hcross : ¬ (s f.1 ∈ S ↔ t f.1 ∈ S) := by tauto
          have htfC : t f.1 ∈ C := by
            rcases hCall f.1 hcross with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact (ht h).elim
          refine ⟨s f.1, ?_, t f.1, ?_, rfl, rfl⟩
          · show s f.1 ∈ liftW (j (s f.1)); simp only [j, dif_pos hs, liftW]; rfl
          · show t f.1 ∈ liftW (j (t f.1)); simp only [j, dif_neg ht, liftW]; exact htfC
      · have ht : t f.1 ∈ S := f.2.resolve_left hs
        have hcross : ¬ (s f.1 ∈ S ↔ t f.1 ∈ S) := by tauto
        have hsfC : s f.1 ∈ C := by
          rcases hCall f.1 hcross with ⟨h, _⟩ | ⟨_, h⟩
          · exact (hs h).elim
          · exact h
        refine ⟨s f.1, ?_, t f.1, ?_, rfl, rfl⟩
        · show s f.1 ∈ liftW (j (s f.1)); simp only [j, dif_neg hs, liftW]; exact hsfC
        · show t f.1 ∈ liftW (j (t f.1)); simp only [j, dif_pos ht, liftW]; rfl
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro p
      obtain ⟨w, hw⟩ := hne' p
      obtain ⟨x, hx⟩ := hlift_ne w
      exact ⟨x, hlift_sub p w hw hx⟩
    · intro p q hpq
      rw [Set.disjoint_left]
      intro x hxp hxq
      rcases hxp with ⟨hxs, hxp'⟩ | hxpC
      · rcases hxq with ⟨_, hxq'⟩ | hxqC
        · exact (Set.disjoint_left.mp (hdisj' p q hpq)) hxp' hxq'
        · split_ifs at hxqC with hqn
          · exact (mem_compl.mp (hCsub hxqC)) hxs
          · exact hxqC
      · split_ifs at hxpC with hpn
        · rcases hxq with ⟨hxs, _⟩ | hxqC
          · exact (mem_compl.mp (hCsub hxpC)) hxs
          · split_ifs at hxqC with hqn
            · exact (Set.disjoint_left.mp (hdisj' p q hpq)) hpn hqn
            · exact hxqC
        · exact hxpC
    · intro p x hx y hy
      have hx_w : ∃ w₁ ∈ B' p, x ∈ liftW w₁ := by
        rcases hx with ⟨hxs, hxp⟩ | hxC
        · exact ⟨some ⟨x, hxs⟩, hxp, rfl⟩
        · split_ifs at hxC with hpn
          · exact ⟨none, hpn, hxC⟩
          · exact hxC.elim
      have hy_w : ∃ w₂ ∈ B' p, y ∈ liftW w₂ := by
        rcases hy with ⟨hys, hyp⟩ | hyC
        · exact ⟨some ⟨y, hys⟩, hyp, rfl⟩
        · split_ifs at hyC with hpn
          · exact ⟨none, hpn, hyC⟩
          · exact hyC.elim
      obtain ⟨w₁, hw₁, hxw₁⟩ := hx_w
      obtain ⟨w₂, hw₂, hyw₂⟩ := hy_w
      have hpath := hconn' p w₁ hw₁ w₂ hw₂
      have hreach : ∀ {u₁ u₂ : W}, u₁ ∈ B' p →
          Relation.ReflTransGen (fun z₁ z₂ => z₁ ∈ B' p ∧ z₂ ∈ B' p ∧ EdgeBetween a b {z₁} {z₂}) u₁ u₂ →
          ∀ x₁ ∈ liftW u₁, ∀ x₂ ∈ liftW u₂,
          Relation.ReflTransGen (fun a₁ a₂ => a₁ ∈ B p ∧ a₂ ∈ B p ∧ EdgeBetween s t {a₁} {a₂}) x₁ x₂ := by
        intro u₁ u₂ hu₁ hp
        induction hp with
        | refl =>
          intro x₁ hx₁ x₂ hx₂
          exact hlift_conn p u₁ hu₁ x₁ hx₁ x₂ hx₂
        | @tail z₁ z₂ _ hstep ih =>
          obtain ⟨hz₁, hz₂, ⟨f, hst⟩⟩ := hstep
          intro x₁ hx₁ x₂ hx₂
          obtain ⟨fx, hfx, fy, hfy, hsf, htf⟩ := hedge_lift f
          rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Set.mem_singleton_iff] at h1 h2
            have hfx' : fx ∈ liftW z₁ := h1 ▸ hfx
            have hfy' : fy ∈ liftW z₂ := h2 ▸ hfy
            have hmid : Relation.ReflTransGen
                (fun a₁ a₂ => a₁ ∈ B p ∧ a₂ ∈ B p ∧ EdgeBetween s t {a₁} {a₂}) fx fy :=
              Relation.ReflTransGen.single
                ⟨hlift_sub p z₁ hz₁ hfx', hlift_sub p z₂ hz₂ hfy', ⟨f.1, Or.inl ⟨hsf, htf⟩⟩⟩
            exact Relation.ReflTransGen.trans (ih x₁ hx₁ fx hfx')
              (Relation.ReflTransGen.trans hmid (hlift_conn p z₂ hz₂ fy hfy' x₂ hx₂))
          · rw [Set.mem_singleton_iff] at h1 h2
            have hfx' : fx ∈ liftW z₂ := h1 ▸ hfx
            have hfy' : fy ∈ liftW z₁ := h2 ▸ hfy
            have hmid : Relation.ReflTransGen
                (fun a₁ a₂ => a₁ ∈ B p ∧ a₂ ∈ B p ∧ EdgeBetween s t {a₁} {a₂}) fy fx :=
              Relation.ReflTransGen.single
                ⟨hlift_sub p z₁ hz₁ hfy', hlift_sub p z₂ hz₂ hfx', ⟨f.1, Or.inr ⟨hsf, htf⟩⟩⟩
            exact Relation.ReflTransGen.trans (ih x₁ hx₁ fy hfy')
              (Relation.ReflTransGen.trans hmid (hlift_conn p z₂ hz₂ fx hfx' x₂ hx₂))
      exact hreach hw₁ hpath x hxw₁ y hyw₂
    · intro p q hpq
      obtain ⟨f, hst⟩ := hedge' p q hpq
      obtain ⟨fx, hfx, fy, hfy, hsf, htf⟩ := hedge_lift f
      rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨f.1, Or.inl ⟨hsf.symm ▸ hlift_sub p (a f) h1 hfx, htf.symm ▸ hlift_sub q (b f) h2 hfy⟩⟩
      · exact ⟨f.1, Or.inr ⟨hsf.symm ▸ hlift_sub q (a f) h1 hfx, htf.symm ▸ hlift_sub p (b f) h2 hfy⟩⟩
  have hpull : ∀ v ∈ S, ∀ D : F → Prop, ∀ _ : DecidablePred D,
      ((univ.filter (fun e => D (q e))).filter (fun e => s e = v)).card +
      ((univ.filter (fun e => D (q e))).filter (fun e => t e = v)).card =
      ((univ.filter D).filter (fun e => a e = j v)).card +
      ((univ.filter D).filter (fun e => b e = j v)).card := by
    intro v hv D _
    have hjv : j v = some ⟨v, hv⟩ := dif_pos hv
    rw [hjv]
    congr 1
    · refine Finset.card_bij (fun e he => ⟨e, Or.inl ((mem_filter.mp he).2 ▸ hv)⟩) ?_ ?_ ?_
      · intro e he
        have h1 := mem_filter.mp he
        have hD := (mem_filter.mp h1.1).2
        have hm : s e ∈ S ∨ t e ∈ S := Or.inl (h1.2 ▸ hv)
        have hqe : q e = ⟨e, hm⟩ := dif_pos hm
        rw [hqe] at hD
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hD⟩, ?_⟩
        show j (s e) = some ⟨v, hv⟩
        simp only [j, h1.2, dif_pos hv]
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro f hf
        have h1 := mem_filter.mp hf
        have hD := (mem_filter.mp h1.1).2
        have hjs : j (s f.1) = some ⟨v, hv⟩ := h1.2
        have hse : s f.1 = v := by
          by_cases hs : s f.1 ∈ S
          · simp only [j, dif_pos hs] at hjs
            exact congrArg Subtype.val (Option.some.inj hjs)
          · simp only [j, dif_neg hs] at hjs
            cases hjs
        have hqf : q f.1 = f := dif_pos f.2
        exact ⟨f.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rwa [hqf]⟩, hse⟩, rfl⟩
    · refine Finset.card_bij (fun e he => ⟨e, Or.inr ((mem_filter.mp he).2 ▸ hv)⟩) ?_ ?_ ?_
      · intro e he
        have h1 := mem_filter.mp he
        have hD := (mem_filter.mp h1.1).2
        have hm : s e ∈ S ∨ t e ∈ S := Or.inr (h1.2 ▸ hv)
        have hqe : q e = ⟨e, hm⟩ := dif_pos hm
        rw [hqe] at hD
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hD⟩, ?_⟩
        show j (t e) = some ⟨v, hv⟩
        simp only [j, h1.2, dif_pos hv]
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro f hf
        have h1 := mem_filter.mp hf
        have hD := (mem_filter.mp h1.1).2
        have hjt : j (t f.1) = some ⟨v, hv⟩ := h1.2
        have hte : t f.1 = v := by
          by_cases ht : t f.1 ∈ S
          · simp only [j, dif_pos ht] at hjt
            exact congrArg Subtype.val (Option.some.inj hjt)
          · simp only [j, dif_neg ht] at hjt
            cases hjt
        have hqf : q f.1 = f := dif_pos f.2
        exact ⟨f.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rwa [hqf]⟩, hte⟩, rfl⟩
  have hcubW : ∀ w : W, (univ.filter (fun e => a e = w)).card +
      (univ.filter (fun e => b e = w)).card = 3 := by
    intro w
    cases w with
    | some v =>
      have h := hpull v.1 v.2 (fun _ => True) inferInstance
      have hjv : j v.1 = some v := dif_pos v.2
      rw [hjv] at h
      simpa [hcub v.1] using h.symm
    | none =>
      have hdisj : Disjoint (univ.filter (fun f : F => a f = none))
          (univ.filter (fun f : F => b f = none)) := by
        rw [Finset.disjoint_left]
        intro f ha hb
        have hsa : j (s f.1) = none := (mem_filter.mp ha).2
        have htb : j (t f.1) = none := (mem_filter.mp hb).2
        have hsnot : s f.1 ∉ S := by
          intro hs; simp only [j, dif_pos hs] at hsa; cases hsa
        have htnot : t f.1 ∉ S := by
          intro ht; simp only [j, dif_pos ht] at htb; cases htb
        rcases f.2 with hs | ht
        · exact hsnot hs
        · exact htnot ht
      rw [← Finset.card_union_of_disjoint hdisj, ← hcut3]
      refine Finset.card_bij (fun f _ => f.1) ?_ ?_ ?_
      · intro f hf
        refine mem_filter.mpr ⟨mem_univ f.1, ?_⟩
        rw [mem_union, mem_filter, mem_filter] at hf
        rcases hf with ⟨_, hsa⟩ | ⟨_, htb⟩
        · have hsnot : s f.1 ∉ S := by
            intro hs; change j (s f.1) = none at hsa
            simp only [j, dif_pos hs] at hsa; cases hsa
          have ht : t f.1 ∈ S := f.2.resolve_left hsnot
          tauto
        · have htnot : t f.1 ∉ S := by
            intro ht; change j (t f.1) = none at htb
            simp only [j, dif_pos ht] at htb; cases htb
          have hs : s f.1 ∈ S := f.2.resolve_right htnot
          tauto
      · intro f₁ _ f₂ _ h; exact Subtype.ext h
      · intro e he
        have hc := (mem_filter.mp he).2
        have hm : s e ∈ S ∨ t e ∈ S := by tauto
        refine ⟨⟨e, hm⟩, ?_, rfl⟩
        rw [mem_union, mem_filter, mem_filter]
        by_cases hs : s e ∈ S
        · have htnot : t e ∉ S := fun ht => hc ⟨fun _ => ht, fun _ => hs⟩
          exact Or.inr ⟨mem_univ _, dif_neg htnot⟩
        · exact Or.inl ⟨mem_univ _, dif_neg hs⟩
  exact ⟨W, F, inferInstance, inferInstance, inferInstance, a, b, j, q,
    hcardW, hbrW, hnpetW, hcubW, hpull⟩

end DecHelpers

end OMA.P_opg_4_flow_conjecture_R3_H1_R2_H1

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R3_H1_R2.H1 := by
  intro V E _ _ _ s t hbr hnpet hcub S hS hSc hcut
  let _ : DecidableEq E := Classical.decEq E
  have hne1 := OMA.P_opg_4_flow_conjecture_R3_H1_R2_H1.no_single_cut s t hbr S
  have hcases :
      (Finset.univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 0 ∨
      (Finset.univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 2 ∨
      (Finset.univ.filter (fun e => ¬ (s e ∈ S ↔ t e ∈ S))).card = 3 := by
    omega
  rcases hcases with h0 | h2 | h3
  · exact OMA.P_opg_4_flow_conjecture_R3_H1_R2_H1.case_zero s t hbr hnpet hcub S hS hSc h0
  · exact OMA.P_opg_4_flow_conjecture_R3_H1_R2_H1.case_two s t hbr hnpet hcub S hS hSc h2
  · exact OMA.P_opg_4_flow_conjecture_R3_H1_R2_H1.case_three s t hbr hnpet hcub S hS hSc h3
