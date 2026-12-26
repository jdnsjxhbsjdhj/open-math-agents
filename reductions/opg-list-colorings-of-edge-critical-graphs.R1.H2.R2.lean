import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1
import Mathlib

-- Reduction opg-list-colorings-of-edge-critical-graphs.R1.H2.R2 of step opg-list-colorings-of-edge-critical-graphs.R1.H2
-- Credit: @Genbox

/-
Work in an inclusion-minimal uncolorable set S of edges. For any partial
list coloring leaving one hole e, all Δ colors have to be blocked at e.
There are at most 2Δ-2 neighboring edges. At least two colors therefore
have a unique blocker, and either blocker can become the next hole.

This splits the problem according to whether the obstruction already
lives on a proper, ordinarily Δ-colorable subset or uses all edges.
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H2_R2

open OMA.S_opg_list_colorings_of_edge_critical_graphs



private lemma share_form {V : Type} {e f : Sym2 V} (ne : e ≠ f)
    (h : ∃ x : V, x ∈ e ∧ x ∈ f) : ∃ u v w : V, v ≠ w ∧ e = s(u,v) ∧ f = s(u,w) := by
  obtain ⟨u, he, hf⟩ := h
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hf
  exact ⟨u, v, w, fun eq => ne (congrArg (fun x => s(u,x)) eq), rfl, rfl⟩

private lemma separate_ends {V : Type} {u v w : V} (h : v ≠ w) :
    (s(u,v) : Sym2 V) ≠ s(u,w) := by
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨_, hvw⟩ | ⟨huw, hvu⟩
  · exact h hvw
  · exact h (hvu.trans huw)

private lemma neighbor_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet)
    (T : Finset (Sym2 V))
    (ht : ∀ f ∈ T, f ∈ G.edgeSet ∧ f ≠ e ∧ ∃ x : V, x ∈ e ∧ x ∈ f) :
    T.card + 2 ≤ 2 * G.maxDegree := by
  induction e using Sym2.ind with | h a b =>
  let S (v : V) := (G.incidenceFinset v).erase s(a, b)
  have bound (v : V) (hv : v ∈ s(a, b)) : (S v).card + 1 ≤ G.maxDegree := by
    have mem : s(a, b) ∈ G.incidenceFinset v :=
      (G.mem_incidenceFinset v _).mpr ⟨he, hv⟩
    unfold S
    rw [Finset.card_erase_add_one mem, G.card_incidenceFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have sub : T ⊆ S a ∪ S b := by
    intro f hf
    obtain ⟨hedge, hne, x, hx, hxf⟩ := ht f hf
    have mem : f ∈ S x :=
      Finset.mem_erase.mpr ⟨hne, (G.mem_incidenceFinset x f).mpr ⟨hedge, hxf⟩⟩
    apply Finset.mem_union.mpr
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Or.inl mem
    · exact Or.inr mem
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have ha := bound a (Sym2.mem_mk_left _ _)
  have hb := bound b (Sym2.mem_mk_right _ _)
  omega


private lemma unique_two {E : Type} (T : Finset E) (A : Finset ℕ) (c : E → ℕ)
    (h : ∀ a ∈ A, ∃ f ∈ T, c f = a) (hc : T.card + 2 ≤ 2 * A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (∃! f, f ∈ T ∧ c f = a) ∧ (∃! f, f ∈ T ∧ c f = b) := by
  let m := fun a => (T.filter fun f => c f = a).card
  let S := A.filter fun a => m a = 1
  have total : ∑ a ∈ A, m a ≤ T.card := by
    unfold m
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le _ _
  have small : 2 * A.card ≤ T.card + S.card := by
    calc
      2 * A.card = ∑ _a ∈ A, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ A, (m a + if m a = 1 then 1 else 0) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨f, hf, he⟩ := h a ha
        have pos : 0 < m a := Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, he⟩⟩
        split <;> omega
      _ ≤ T.card + S.card := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        exact Nat.add_le_add total (by simp [S])
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  simp only [S, m, Finset.mem_filter, Finset.card_eq_one_iff_existsUnique] at ha hb
  exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩


private lemma fill {V : Type} [DecidableEq V] (L : Sym2 V → Finset ℕ) :
  let good := fun (S : Finset (Sym2 V)) (c : Sym2 V → ℕ) =>
    (∀ e ∈ S, c e ∈ L e) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x : V, x ∈ e ∧ x ∈ f) → c e ≠ c f
  ∀ (S D : Finset (Sym2 V)) (e : Sym2 V) (c : Sym2 V → ℕ) (a : ℕ),
    good (S.erase e) c → D ⊆ S → a ∈ L e →
    (∀ f ∈ D, f ≠ e → (∃ x : V, x ∈ e ∧ x ∈ f) → c f ≠ a) →
    good D (Function.update c e a) := by
  intro good S D e c a h sub mem clear
  have rest (f) (hf : f ∈ D) (hne : f ≠ e) : f ∈ S.erase e :=
    Finset.mem_erase.mpr ⟨hne, sub hf⟩
  constructor
  · intro f hf
    by_cases q : f = e
    · subst f; simpa using mem
    · rw [Function.update_of_ne q]
      exact h.1 _ (rest _ hf q)
  · intro f hf g hg ne share
    by_cases q : f = e
    · subst f
      rw [Function.update_self, Function.update_of_ne ne.symm]
      exact (clear _ hg ne.symm share).symm
    rw [Function.update_of_ne q]
    by_cases r : g = e
    · subst g
      rw [Function.update_self]
      obtain ⟨x, xf, xe⟩ := share
      exact clear _ hf q ⟨x, xe, xf⟩
    rw [Function.update_of_ne r]
    exact h.2 _ (rest _ hf q) _ (rest _ hg r) ne share

private lemma mobility {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Sym2 V → Finset ℕ) (size : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) :
  let good := fun (S : Finset (Sym2 V)) (c : Sym2 V → ℕ) =>
    (∀ e ∈ S, c e ∈ L e) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x : V, x ∈ e ∧ x ∈ f) → c e ≠ c f
  let mobile := fun (S : Finset (Sym2 V)) =>
    ∀ e ∈ S, (∃ c, good (S.erase e) c ∧
      ∀ a ∈ L e, ∃ f ∈ S.erase e, (∃ x : V, x ∈ e ∧ x ∈ f) ∧ c f = a) ∧
      ∀ c, good (S.erase e) c →
        let swing := fun f : Sym2 V =>
          f ∈ S.erase e ∧ (∃ x : V, x ∈ e ∧ x ∈ f) ∧ c f ∈ L e ∧
          good (S.erase f) (Function.update c e (c f))
        ∃ f g, swing f ∧ swing g ∧ c f ≠ c g
  ∀ S, S ⊆ G.edgeFinset → (¬ ∃ c, good S c) →
    (∀ e ∈ S, ∃ c, good (S.erase e) c) → mobile S := by
  classical
  intro good mobile S sub bad holes e he
  let T := (S.erase e).filter fun f => ∃ x : V, x ∈ e ∧ x ∈ f
  have edge {f} (hf : f ∈ S) : f ∈ G.edgeSet := by simpa using sub hf
  have cover (c) (hc : good (S.erase e) c) (a) (ha : a ∈ L e) : ∃ f ∈ T, c f = a := by
    by_contra miss
    apply bad
    refine ⟨_, fill L S S e c a hc (by rfl) ha ?_⟩
    intro f hf ne share eq
    exact miss ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,hf⟩,share⟩,eq⟩
  constructor
  · obtain ⟨c,hc⟩ := holes e he
    refine ⟨c,hc,?_⟩
    intro a ha
    obtain ⟨f,hf,eq⟩ := cover c hc a ha
    obtain ⟨mem,share⟩ := Finset.mem_filter.mp hf
    exact ⟨f,mem,share,eq⟩
  intro c hc swing
  have count : T.card + 2 ≤ 2 * (L e).card := by
    rw [size _ (edge he)]
    apply neighbor_bound G (edge he)
    intro f hf
    obtain ⟨hf,share⟩ := Finset.mem_filter.mp hf
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hf
    exact ⟨edge mem, ne, share⟩
  have move (a) (ha : a ∈ L e) (h : ∃! f, f ∈ T ∧ c f = a) :
      ∃ f, swing f ∧ c f = a := by
    obtain ⟨f, ⟨hf,eq⟩, only⟩ := h
    obtain ⟨mem,share⟩ := Finset.mem_filter.mp hf
    have allowed : c f ∈ L e := eq.symm ▸ ha
    refine ⟨f, ⟨mem,share,allowed,fill L S (S.erase f) e c (c f) hc
      (Finset.erase_subset _ _) allowed ?_⟩, eq⟩
    intro g hg ne hit same
    obtain ⟨ng,mg⟩ := Finset.mem_erase.mp hg
    exact ng (only g ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,mg⟩,hit⟩,same.trans eq⟩)
  obtain ⟨a,ha,b,hb,ne,ua,ub⟩ := unique_two T (L e) c (cover c hc) count
  obtain ⟨f,hf,ef⟩ := move a ha ua
  obtain ⟨g,hg,eg⟩ := move b hb ub
  exact ⟨f,g,hf,hg,fun h => ne (ef.symm.trans (h.trans eg))⟩

/-- A proper subset with an ordinary Δ-coloring and the two-move property. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  ¬ EdgeColorable G G.maxDegree →
  (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
  ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
  let P := Finset.univ.biUnion (fun e : G.edgeSet => L e.val)
  P.card < G.edgeFinset.card →
  G.maxDegree + 1 < P.card →
  (∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e) →
  P.card * (P.card - 1) ≤ G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1) →
  let good := fun (S : Finset (Sym2 V)) (c : Sym2 V → ℕ) =>
    (∀ e ∈ S, c e ∈ L e) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x : V, x ∈ e ∧ x ∈ f) → c e ≠ c f
  let mobile := fun (S : Finset (Sym2 V)) =>
    ∀ e ∈ S, (∃ c, good (S.erase e) c ∧
      ∀ a ∈ L e, ∃ f ∈ S.erase e, (∃ x : V, x ∈ e ∧ x ∈ f) ∧ c f = a) ∧
      ∀ c, good (S.erase e) c →
        let swing := fun f : Sym2 V =>
          f ∈ S.erase e ∧ (∃ x : V, x ∈ e ∧ x ∈ f) ∧ c f ∈ L e ∧
          good (S.erase f) (Function.update c e (c f))
        ∃ f g, swing f ∧ swing g ∧ c f ≠ c g
  ∀ S ⊂ G.edgeFinset, mobile S →
    (∃ d : Sym2 V → Fin G.maxDegree, ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
      (∃ x : V, x ∈ e ∧ x ∈ f) → d e ≠ d f) →
    ∃ c, good S c

/-- The two-move property holds on the entire critical graph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  ¬ EdgeColorable G G.maxDegree →
  (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
  ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
  let P := Finset.univ.biUnion (fun e : G.edgeSet => L e.val)
  P.card < G.edgeFinset.card →
  G.maxDegree + 1 < P.card →
  (∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e) →
  P.card * (P.card - 1) ≤ G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1) →
  let good := fun (S : Finset (Sym2 V)) (c : Sym2 V → ℕ) =>
    (∀ e ∈ S, c e ∈ L e) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x : V, x ∈ e ∧ x ∈ f) → c e ≠ c f
  let mobile := fun (S : Finset (Sym2 V)) =>
    ∀ e ∈ S, (∃ c, good (S.erase e) c ∧
      ∀ a ∈ L e, ∃ f ∈ S.erase e, (∃ x : V, x ∈ e ∧ x ∈ f) ∧ c f = a) ∧
      ∀ c, good (S.erase e) c →
        let swing := fun f : Sym2 V =>
          f ∈ S.erase e ∧ (∃ x : V, x ∈ e ∧ x ∈ f) ∧ c f ∈ L e ∧
          good (S.erase f) (Function.update c e (c f))
        ∃ f g, swing f ∧ swing g ∧ c f ≠ c g
  mobile G.edgeFinset → ∃ c, good G.edgeFinset c

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1.H2 := by
  classical
  intro proper whole V _ _ G _ ncol del L size small large pairs count
  let good := fun (S : Finset (Sym2 V)) (c : Sym2 V → ℕ) =>
    (∀ e ∈ S, c e ∈ L e) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x : V, x ∈ e ∧ x ∈ f) → c e ≠ c f
  suffices ∃ c, good G.edgeFinset c by
    obtain ⟨c,hc⟩ := this
    refine ⟨c, ?_, fun e he => hc.1 e (by simpa using he)⟩
    intro u v w uv uw ne
    exact hc.2 _ (by simpa using uv : s(u,v) ∈ G.edgeFinset)
      _ (by simpa using uw : s(u,w) ∈ G.edgeFinset) (separate_ends ne) ⟨u,by simp,by simp⟩
  by_contra fail
  let bad := G.edgeFinset.powerset.filter fun S => ¬ ∃ c, good S c
  have start : G.edgeFinset ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),fail⟩
  obtain ⟨S,hS,minimal⟩ := Finset.exists_min_image bad Finset.card ⟨_,start⟩
  obtain ⟨pow,blocked⟩ := Finset.mem_filter.mp hS
  have sub := Finset.mem_powerset.mp pow
  have holes (e) (he : e ∈ S) : ∃ c, good (S.erase e) c := by
    by_contra nope
    have mem : S.erase e ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),nope⟩
    exact (Finset.card_erase_lt_of_mem he).not_ge (minimal _ mem)
  have swings := mobility G L size S sub blocked holes
  apply blocked
  by_cases eq : S = G.edgeFinset
  · subst S
    exact whole V G ncol del L size small large pairs count swings
  have strict : S ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
  apply proper V G ncol del L size small large pairs count S strict swings
  obtain ⟨r,hr,out⟩ := Finset.exists_of_ssubset strict
  obtain ⟨d,hd⟩ := del r (by simpa using hr)
  have survives {u v : V} (h : s(u,v) ∈ S) : (G.deleteEdges {r}).Adj u v := by
    have adj : G.Adj u v := by simpa using sub h
    have ne : s(u,v) ≠ r := fun eq => out (eq ▸ h)
    exact ⟨adj, by simp [ne]⟩
  refine ⟨d, ?_⟩
  intro e he f hf ne share
  obtain ⟨u,v,w,hne,rfl,rfl⟩ := share_form ne share
  exact hd u v w (survives he) (survives hf) hne

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H2_R2
