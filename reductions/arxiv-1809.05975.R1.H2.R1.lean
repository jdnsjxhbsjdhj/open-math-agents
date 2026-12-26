import OMAReductions.R_arxiv_1809_05975_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Hadwiger's conjecture (core case `arxiv-1809.05975.R1.H2`)

We first reduce every `t >= 2` case to finite connected graphs whose every vertex has degree
at least `t - 1` (by strong induction on the number of vertices: disconnected graphs are
coloured component-wise, and a vertex of degree at most `t - 2` is removed and coloured
greedily). We then discharge `t = 1`, `t = 2`, and `t = 3` directly: a nonempty graph has a
`K_1` minor, an edge gives a `K_2` minor, and a longest simple path in a graph of minimum
degree at least `2` produces a cycle and hence a `K_3` minor.

The remaining values of `t` split cleanly by the classical structure of Hadwiger's conjecture:
* `H1`: `t = 4` (Dirac's theorem, 1952) — every finite connected graph of minimum degree at
  least `3` has a `K_4` minor.
* `H2`: `t = 5` (Wagner 1937 + Four Color Theorem) — connected `K_5`-minor-free graphs of
  minimum degree at least `4` are `4`-colourable.
* `H3`: `t = 6` (Robertson-Seymour-Thomas, 1993) — connected `K_6`-minor-free graphs of
  minimum degree at least `5` are `5`-colourable.
* `H4`: `t >= 7` (open) — connected `K_t`-minor-free graphs of minimum degree at least `t - 1`
  are `(t - 1)`-colourable.
-/

namespace OMA.R_arxiv_1809_05975_R1_H2_R1

/-- Dirac's theorem (`t = 4`, 1952): every finite connected graph with minimum degree at least `3`
has a `K_4` minor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    (∀ v : V, 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 4

/-- The `t = 5` case (Wagner 1937 + Four Color Theorem). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 →
    G.Connected →
    (∀ v : V, 4 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
    G.Colorable 4

/-- The `t = 6` case (Robertson-Seymour-Thomas, 1993). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 6 →
    G.Connected →
    (∀ v : V, 5 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
    G.Colorable 5

/-- The open range `t >= 7` of Hadwiger's conjecture, reduced to connected graphs of minimum
degree at least `t - 1`. -/
def H4 : Prop :=
  ∀ (t : ℕ), 7 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G t →
    G.Connected →
    (∀ v : V, t - 1 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
    G.Colorable (t - 1)

section Helpers

private lemma mk_connected {V : Type} {G : SimpleGraph V} (v : V)
    (h : ∀ u w : V, G.Reachable u w) : G.Connected := by
  have : Nonempty V := ⟨v⟩
  exact ⟨h⟩

private lemma connected_induce_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine mk_connected ⟨v, Set.mem_singleton v⟩ (fun a b => ?_)
  have hab : a = b := Subtype.ext (by rw [Set.mem_singleton_iff.1 a.2, Set.mem_singleton_iff.1 b.2])
  subst hab
  exact SimpleGraph.Reachable.refl _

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

private lemma hasCompleteMinor_one {V : Type} (G : SimpleGraph V) (v : V) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 1 := by
  refine ⟨fun _ => {v}, ?_, ?_, ?_⟩
  · intro _
    exact ⟨Set.singleton_nonempty v, connected_induce_singleton G v⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

private lemma hasCompleteMinor_two {V : Type} (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 2 := by
  refine ⟨fun i => if i = 0 then {u} else {v}, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · dsimp only
      rw [if_pos hi]
      exact ⟨Set.singleton_nonempty u, connected_induce_singleton G u⟩
    · dsimp only
      rw [if_neg hi]
      exact ⟨Set.singleton_nonempty v, connected_induce_singleton G v⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [G.ne_of_adj huv]
    · simp [(G.ne_of_adj huv).symm]
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨u, by simp, v, by simp, huv⟩
    · exact ⟨v, by simp, u, by simp, huv.symm⟩
    · exact absurd rfl hij

private lemma connected_of_isChain {V : Type} (G : SimpleGraph V) :
    ∀ (L : List V), L ≠ [] → L.IsChain G.Adj → (G.induce {x | x ∈ L}).Connected
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
    have hset : ({x : V | x ∈ ([a] : List V)} : Set V) = {a} := by
      ext x; simp
    rw [hset]
    exact connected_induce_singleton G a
  | a :: b :: t, _, hch => by
    have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
    have htail : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
    have ih := connected_of_isChain G (b :: t) (List.cons_ne_nil b t) htail
    let incl : (G.induce {x | x ∈ b :: t}) →g (G.induce {x | x ∈ a :: b :: t}) :=
      { toFun := fun x => ⟨x.1, List.mem_cons_of_mem a x.2⟩
        map_rel' := fun h => h }
    have hb_reach : ∀ x : ↥({x : V | x ∈ a :: b :: t}),
        (G.induce {x | x ∈ a :: b :: t}).Reachable ⟨b, by simp⟩ x := by
      rintro ⟨x, hx⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact SimpleGraph.Adj.reachable
          (show (G.induce {z | z ∈ x :: b :: t}).Adj ⟨b, by simp⟩ ⟨x, by simp⟩ from hab.symm)
      · exact (ih ⟨b, by simp⟩ ⟨x, hxt⟩).map incl
    exact mk_connected ⟨b, by simp⟩ (fun x y => (hb_reach x).symm.trans (hb_reach y))

private lemma hasCompleteMinor_three {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 3 := by
  have hdeg' : ∀ v : V, ∃ u1 u2 : V, G.Adj v u1 ∧ G.Adj v u2 ∧ u1 ≠ u2 := by
    intro v
    have h2 := hdeg v
    have h1 : 1 < (Finset.univ.filter (fun u => G.Adj v u)).card := by omega
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.1 h1
    exact ⟨u1, u2, (Finset.mem_filter.1 hu1).2, (Finset.mem_filter.1 hu2).2, hne⟩
  classical
  let P : ℕ → Prop := fun k => ∃ L : List V, L.length = k ∧ L.Nodup ∧ L.IsChain G.Adj
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hP1 : P 1 := ⟨[v0], rfl, List.nodup_singleton v0, List.isChain_singleton v0⟩
  have h1le : 1 ≤ Fintype.card V := Fintype.card_pos
  let k := Nat.findGreatest P (Fintype.card V)
  have hk_spec : P k := Nat.findGreatest_spec h1le hP1
  have hk_ge1 : 1 ≤ k := Nat.le_findGreatest h1le hP1
  have hk_max : ∀ m, k < m → ¬ P m := by
    intro m hm hPm
    have hPm' := hPm
    obtain ⟨L, hlen, hnd, _⟩ := hPm'
    have hle : m ≤ Fintype.card V := by
      rw [← hlen]
      exact hnd.length_le_card
    exact Nat.findGreatest_is_greatest hm hle hPm
  obtain ⟨L, hlen, hnd, hch⟩ := hk_spec
  cases L with
  | nil => simp at hlen; omega
  | cons a rest =>
    have hmem_of_adj : ∀ u, G.Adj a u → u ∈ rest := by
      intro u hau
      have hne : u ≠ a := (G.ne_of_adj hau).symm
      by_contra hu
      have huL : u ∉ a :: rest := by
        simp [hne, hu]
      have hnd' : (u :: a :: rest).Nodup := List.nodup_cons.2 ⟨huL, hnd⟩
      have hch' : (u :: a :: rest).IsChain G.Adj := List.isChain_cons_cons.2 ⟨hau.symm, hch⟩
      exact hk_max (k + 1) (Nat.lt_succ_self k) ⟨u :: a :: rest, by simp [← hlen], hnd', hch'⟩
    obtain ⟨u1, u2, hu1, hu2, hu12⟩ := hdeg' a
    have hu1_rest : u1 ∈ rest := hmem_of_adj u1 hu1
    have hu2_rest : u2 ∈ rest := hmem_of_adj u2 hu2
    cases rest with
    | nil => simp at hu1_rest
    | cons b rest' =>
      have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
      have hch_br : (b :: rest').IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
      have hnd_a : a ∉ b :: rest' := (List.nodup_cons.1 hnd).1
      have hnd_br : (b :: rest').Nodup := (List.nodup_cons.1 hnd).2
      obtain ⟨c, hc_adj, hcb⟩ : ∃ c, G.Adj a c ∧ c ≠ b := by
        by_cases h1 : u1 = b
        · exact ⟨u2, hu2, fun h2 => hu12 (h1.trans h2.symm)⟩
        · exact ⟨u1, hu1, h1⟩
      have hc_mem : c ∈ rest' := by
        have := hmem_of_adj c hc_adj
        rcases List.mem_cons.1 this with rfl | h
        · exact absurd rfl hcb
        · exact h
      obtain ⟨p, q, hrest'_eq⟩ := List.append_of_mem hc_mem
      have hbp_eq : b :: rest' = (b :: p) ++ (c :: q) := by
        simp [hrest'_eq]
      have hch_split : ((b :: p) ++ (c :: q)).IsChain G.Adj := by
        rwa [← hbp_eq]
      have hch_bp : (b :: p).IsChain G.Adj := hch_split.left_of_append
      have hlast_adj_c : G.Adj ((b :: p).getLast (List.cons_ne_nil b p)) c := by
        have := hch_split.rel_getLast_head_of_append (List.cons_ne_nil b p) (List.cons_ne_nil c q)
        simpa using this
      have hlast_mem : (b :: p).getLast (List.cons_ne_nil b p) ∈ b :: p :=
        List.getLast_mem (List.cons_ne_nil b p)
      have ha_ne_c : a ≠ c := G.ne_of_adj hc_adj
      have ha_not_bp : a ∉ b :: p := by
        intro ha
        exact hnd_a (by rw [hbp_eq]; exact List.mem_append_left _ ha)
      have hc_not_bp : c ∉ b :: p := by
        intro hc
        rw [hbp_eq] at hnd_br
        have hdisj_list := (List.nodup_append.1 hnd_br).2.2
        exact hdisj_list c hc c List.mem_cons_self rfl
      let B : Fin 3 → Set V := fun i =>
        match i with
        | ⟨0, _⟩ => {a}
        | ⟨1, _⟩ => {c}
        | ⟨2, _⟩ => {x | x ∈ b :: p}
      refine ⟨B, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨Set.singleton_nonempty a, connected_induce_singleton G a⟩
        · exact ⟨Set.singleton_nonempty c, connected_induce_singleton G c⟩
        · exact ⟨⟨b, List.mem_cons_self⟩,
            connected_of_isChain G (b :: p) (List.cons_ne_nil b p) hch_bp⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact Set.disjoint_singleton.2 ha_ne_c
        · exact Set.disjoint_singleton_left.2 ha_not_bp
        · exact Set.disjoint_singleton.2 ha_ne_c.symm
        · exact absurd rfl hij
        · exact Set.disjoint_singleton_left.2 hc_not_bp
        · exact Set.disjoint_singleton_right.2 ha_not_bp
        · exact Set.disjoint_singleton_right.2 hc_not_bp
        · exact absurd rfl hij
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact ⟨a, rfl, c, rfl, hc_adj⟩
        · exact ⟨a, rfl, b, List.mem_cons_self, hab⟩
        · exact ⟨c, rfl, a, rfl, hc_adj.symm⟩
        · exact absurd rfl hij
        · exact ⟨c, rfl, (b :: p).getLast (List.cons_ne_nil b p), hlast_mem, hlast_adj_c.symm⟩
        · exact ⟨b, List.mem_cons_self, a, rfl, hab.symm⟩
        · exact ⟨(b :: p).getLast (List.cons_ne_nil b p), hlast_mem, c, rfl, hlast_adj_c⟩
        · exact absurd rfl hij

private lemma colorable_of_connected_min_deg (t : ℕ) (ht : 2 ≤ t)
    (hconn : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G t →
      G.Connected →
      (∀ v : V, t - 1 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
      G.Colorable (t - 1)) :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G t →
        G.Colorable (t - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hcard G _ hno
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) fun {u} _ => isEmptyElim u⟩
    obtain ⟨v0⟩ := hV
    by_cases hGconn : G.Connected
    · by_cases hdeg : ∀ v : V, t - 1 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card
      · exact hconn V G hno hGconn hdeg
      · push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        let nbrs : Finset V := Finset.univ.filter (fun u => G.Adj v u)
        have hnbrs_lt : nbrs.card < t - 1 := hv
        classical
        let S : Set V := {u | u ≠ v}
        have hScard : Fintype.card ↥S < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by rintro ⟨⟨u, hu⟩, h⟩; exact hu h)
        have hnoS : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor (G.induce S) t :=
          fun h => hno (hasCompleteMinor_of_induce h)
        obtain ⟨cS⟩ := ih (Fintype.card ↥S) hScard ↥S rfl (G.induce S) hnoS
        let used : Finset (Fin (t - 1)) :=
          nbrs.attach.image (fun ⟨u, hu⟩ => cS ⟨u, (G.ne_of_adj (Finset.mem_filter.1 hu).2).symm⟩)
        have hused_lt : used.card < Fintype.card (Fin (t - 1)) := by
          have h1 : used.card ≤ nbrs.attach.card := Finset.card_image_le
          rw [Finset.card_attach] at h1
          rw [Fintype.card_fin]
          omega
        obtain ⟨col, hcol⟩ : ∃ col : Fin (t - 1), col ∉ used := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin (t - 1))) ⊆ used := fun x _ => hall x
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this
          omega
        refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u = v then col else cS ⟨u, hu⟩) ?_⟩
        intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := (G.ne_of_adj hab).symm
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
            exact cS.valid (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    · classical
      let A : Set V := {u | G.Reachable v0 u}
      let B : Set V := Aᶜ
      have hBne : B.Nonempty := by
        by_contra hBemp
        rw [Set.not_nonempty_iff_eq_empty] at hBemp
        apply hGconn
        refine mk_connected v0 (fun x y => ?_)
        have hx : G.Reachable v0 x := by
          by_contra hx'
          have : x ∈ B := hx'
          rw [hBemp] at this
          exact this
        have hy : G.Reachable v0 y := by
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
      obtain ⟨cA⟩ := ih (Fintype.card ↥A) hAcard ↥A rfl (G.induce A)
        (fun h => hno (hasCompleteMinor_of_induce h))
      obtain ⟨cB⟩ := ih (Fintype.card ↥B) hBcard ↥B rfl (G.induce B)
        (fun h => hno (hasCompleteMinor_of_induce h))
      refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u ∈ A then cA ⟨u, hu⟩ else cB ⟨u, hu⟩) ?_⟩
      intro a b hab
      by_cases ha : a ∈ A
      · have hb : b ∈ A := ha.trans hab.reachable
        simp only [ha, hb, ↓reduceDIte]
        exact cA.valid (show (G.induce A).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      · have hb : b ∉ A := fun hb => ha (hb.trans hab.symm.reachable)
        simp only [ha, hb, ↓reduceDIte]
        exact cB.valid (show (G.induce B).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1809_05975_R1.H2 := by
  intro h1 h2 h3 h4 t ht V _ G _ hno hW
  have : Fintype V := Fintype.ofFinite V
  by_cases ht7 : 7 ≤ t
  · exact colorable_of_connected_min_deg t (by omega) (h4 t ht7) _ V rfl G hno
  · interval_cases t
    · obtain ⟨W, ⟨v, _⟩, _⟩ := hW
      exact absurd (hasCompleteMinor_one G v) hno
    · obtain ⟨W, ⟨v, hv⟩, hdegW⟩ := hW
      have hpos : 0 < (W.filter (fun u => G.Adj v u)).card := by
        have := hdegW v hv
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
      exact absurd (hasCompleteMinor_two G (Finset.mem_filter.1 hu).2) hno
    · exact colorable_of_connected_min_deg 3 (by omega)
        (fun V' _ G' _ hno' hconn hdeg => by
          have := hconn.nonempty
          exact absurd (hasCompleteMinor_three G' hdeg) hno')
        _ V rfl G hno
    · exact colorable_of_connected_min_deg 4 (by omega)
        (fun V' _ G' _ hno' hconn hdeg =>
          absurd (h1 V' G' hconn hdeg) hno')
        _ V rfl G hno
    · exact colorable_of_connected_min_deg 5 (by omega) h2 _ V rfl G hno
    · exact colorable_of_connected_min_deg 6 (by omega) h3 _ V rfl G hno

end OMA.R_arxiv_1809_05975_R1_H2_R1
