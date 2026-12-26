import OMAReductions.R_Erdos151_erdos_151_R1

/-!
# Maximal counterexamples under edge addition

At a fixed Ramsey jump choose a counterexample containing a four-clique with
as many edges as possible. Adding any missing edge ab preserves the four-clique.
A small transversal U after this addition must miss some old maximal clique.
Every missed clique acquires one of the two endpoints as an extra vertex,
and that extra vertex must lie in U. Thus all the missed cliques use the
same endpoint a outside U. Adding a to U gives a minimum transversal T of
the original graph, with both endpoints in T. Every clique hit only by a
is contained in the neighborhood of b apart from a itself.

The first step concerns a sufficient coloring condition. Pull back the edges
of a pentagon along the coloring and include the maximal two-vertex cliques.
The latter edges cannot occur in a triangle of the original graph. The second
step concerns graphs resisting this coloring and satisfying the condition on
private cliques simultaneously for every missing edge.
-/

namespace OMA.R_Erdos151_erdos_151_R1_H2_R3

open Finset SimpleGraph
open scoped Classical

/-- The five-color construction of a triangle-free subgraph hitting all big cliques. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    (∃ c : Fin m → Fin 5, ∀ Q, G.IsBigMaximalClique Q → 3 ≤ Q.card → 3 ≤ (Q.image c).card) →
    ∃ F : SimpleGraph (Fin m), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ Q, G.IsBigMaximalClique Q → ∃ u ∈ Q, ∃ v ∈ Q, F.Adj u v

/-- The remaining case has a prescribed transversal for every missing edge.
In particular each nonadjacent pair has a common neighbor in a private clique. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    Erdos151.H n < Erdos151.H (n + 1) → ¬ G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ c : Fin (n + 1) → Fin 5, ∀ Q, G.IsBigMaximalClique Q →
      3 ≤ Q.card → 3 ≤ (Q.image c).card) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ Q, G.IsBigMaximalClique Q → ∃ u ∈ Q, ∃ v ∈ Q, F.Adj u v) →
    (let priv := fun (T : Finset (Fin (n + 1))) (x : Fin (n + 1)) (Q : Finset (Fin (n + 1))) =>
       G.IsBigMaximalClique Q ∧ x ∈ Q ∧ ∀ y ∈ Q, y ∈ T → y = x
     let witness := fun (a b : Fin (n + 1)) =>
       ∃ T : Finset (Fin (n + 1)), T.card = (n + 1) - Erdos151.H (n + 1) + 1 ∧
         G.IsCliqueTransversal T ∧ a ∈ T ∧ b ∈ T ∧
         (∀ x ∈ T, ∃ Q, priv T x Q) ∧
         ∀ Q, priv T a Q → ∀ y ∈ Q, y ≠ a → G.Adj b y
     ∀ a b, a ≠ b → ¬ G.Adj a b → witness a b ∨ witness b a) →
    ∃ S : Finset (Fin (n + 1)), Erdos151.H (n + 1) ≤ S.card ∧
      ∀ Q, G.IsBigMaximalClique Q → ¬ Q ⊆ S

lemma transversal_exists {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ T : Finset (Fin m), G.IsCliqueTransversal T ∧ T.card = G.cliqueTransversalNumber := by
  apply Nat.sInf_mem (s := {k | ∃ T : Finset (Fin m), G.IsCliqueTransversal T ∧ T.card = k})
  refine ⟨univ.card, univ, ?_, rfl⟩
  intro Q hQ
  obtain ⟨x, _, hx, _, _⟩ := one_lt_card_iff.mp hQ.2
  exact ⟨x, hx, mem_univ _⟩

/-- A vertex adjacent to a whole maximal clique must belong to it. -/
lemma in_maximal {m : ℕ} {G : SimpleGraph (Fin m)} {Q : Finset (Fin m)}
    (hQ : G.IsBigMaximalClique Q) (x : Fin m)
    (hx : ∀ y ∈ Q, x ≠ y → G.Adj x y) : x ∈ Q := by
  have hi : G.IsClique (↑(insert x Q) : Set (Fin m)) := by
    rw [coe_insert, isClique_insert]
    exact ⟨hQ.1.1, hx⟩
  exact hQ.1.2 hi (subset_insert _ _) (mem_insert_self _ _)

lemma small_degree {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ)
    (h : m - k < G.cliqueTransversalNumber) (v : Fin m) :
    (univ.filter (G.Adj v)).card < k := by
  let N := univ.filter (G.Adj v)
  have ht : G.IsCliqueTransversal Nᶜ := by
    intro Q hQ
    by_contra! hmiss
    have ha : ∀ y ∈ Q, G.Adj v y := by
      intro y hy
      by_contra hny
      exact hmiss y hy (mem_compl.mpr fun hmem => hny (mem_filter.mp hmem).2)
    exact (ha v (in_maximal hQ v fun y hy _ => ha y hy)).ne rfl
  have hb : G.cliqueTransversalNumber ≤ Nᶜ.card := csInf_le' ⟨Nᶜ, ht, rfl⟩
  rw [card_compl, Fintype.card_fin] at hb
  change N.card < k
  omega

/-- An old clique can gain only the opposite endpoint. -/
lemma new_vertex {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m}
    {Q : Finset (Fin m)} (hQ : G.IsBigMaximalClique Q) (x : Fin m) (hx : x ∉ Q)
    (ha : ∀ y ∈ Q, (G ⊔ edge a b).Adj x y) :
    (x = a ∧ b ∈ Q) ∨ (x = b ∧ a ∈ Q) := by
  by_contra hn
  apply hx
  apply in_maximal hQ
  intro y hy _
  rcases (sup_adj ..).mp (ha y hy) with hg | he
  · exact hg
  rcases ((edge_adj ..).mp he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hn (.inl ⟨rfl, hy⟩)).elim
  · exact (hn (.inr ⟨rfl, hy⟩)).elim

/-- Extend a missed clique maximally and use the new transversal on that extension. -/
lemma missed {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m}
    {U Q : Finset (Fin m)} (hu : (G ⊔ edge a b).IsCliqueTransversal U)
    (hQ : G.IsBigMaximalClique Q) (hd : ∀ x ∈ Q, x ∉ U) :
    (a ∈ Q ∧ b ∈ U ∧ ∀ y ∈ Q, y ≠ a → G.Adj b y) ∨
    (b ∈ Q ∧ a ∈ U ∧ ∀ y ∈ Q, y ≠ b → G.Adj a y) := by
  let J := G ⊔ edge a b
  let D := {R : Finset (Fin m) | Q ⊆ R ∧ J.IsClique (R : Set (Fin m))}
  have hne : D.Nonempty := ⟨Q, Subset.rfl, IsClique.mono le_sup_left hQ.1.1⟩
  obtain ⟨R, ⟨⟨hsub, hc⟩, hmax⟩⟩ := D.toFinite.exists_maximal hne
  have hr : J.IsBigMaximalClique R :=
    ⟨⟨hc, fun S hs hrs => hmax ⟨hsub.trans hrs, hs⟩ hrs⟩, hQ.2.trans (card_le_card hsub)⟩
  obtain ⟨x, hx, hxu⟩ := hu R hr
  have hxq : x ∉ Q := fun h => hd x h hxu
  have ha : ∀ y ∈ Q, J.Adj x y :=
    fun y hy => hc hx (hsub hy) (fun he => hxq (he ▸ hy))
  rcases new_vertex hQ x hxq ha with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · refine Or.inr ⟨hb, hxu, ?_⟩
    intro y hy hne'
    rcases (sup_adj ..).mp (ha y hy) with h | h
    · exact h
    rcases ((edge_adj ..).mp h).1 with h | h
    · exact (hne' h.2).elim
    · exact (hxq (h.2 ▸ hy)).elim
  · refine Or.inl ⟨hb, hxu, ?_⟩
    intro y hy hne'
    rcases (sup_adj ..).mp (ha y hy) with h | h
    · exact h
    rcases ((edge_adj ..).mp h).1 with h | h
    · exact (hxq (h.2 ▸ hy)).elim
    · exact (hne' h.2).elim

lemma private_of_minimal {m : ℕ} {G : SimpleGraph (Fin m)} {T : Finset (Fin m)}
    (ht : G.IsCliqueTransversal T) (hmin : T.card ≤ G.cliqueTransversalNumber)
    (x : Fin m) (hx : x ∈ T) :
    ∃ Q, G.IsBigMaximalClique Q ∧ x ∈ Q ∧ ∀ y ∈ Q, y ∈ T → y = x := by
  have hn : ¬ G.IsCliqueTransversal (T.erase x) := by
    intro he
    have hle : G.cliqueTransversalNumber ≤ (T.erase x).card :=
      csInf_le' ⟨T.erase x, he, rfl⟩
    exact (card_erase_lt_of_mem hx).not_ge (hmin.trans hle)
  unfold IsCliqueTransversal at hn
  push Not at hn
  obtain ⟨Q, hQ, hd⟩ := hn
  have only : ∀ y ∈ Q, y ∈ T → y = x :=
    fun y hy hyt => by_contra fun h => hd y hy (mem_erase.mpr ⟨h, hyt⟩)
  obtain ⟨z, hz, hzt⟩ := ht Q hQ
  exact ⟨Q, hQ, only z hz hzt ▸ hz, only⟩

lemma build_witness {m t : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m}
    {U : Finset (Fin m)} (hu : (G ⊔ edge a b).IsCliqueTransversal U)
    (ha : a ∉ U) (hb : b ∈ U) (hcard : U.card ≤ t)
    (hbad : t < G.cliqueTransversalNumber) :
    ∃ T : Finset (Fin m), T.card = t + 1 ∧ G.IsCliqueTransversal T ∧ a ∈ T ∧ b ∈ T ∧
      (∀ x ∈ T, ∃ Q, G.IsBigMaximalClique Q ∧ x ∈ Q ∧ ∀ y ∈ Q, y ∈ T → y = x) ∧
      ∀ Q, (G.IsBigMaximalClique Q ∧ a ∈ Q ∧ ∀ y ∈ Q, y ∈ T → y = a) →
        ∀ y ∈ Q, y ≠ a → G.Adj b y := by
  let T := insert a U
  have ht : G.IsCliqueTransversal T := by
    intro Q hQ
    by_cases hh : ∃ x ∈ Q, x ∈ U
    · obtain ⟨x, hx, hu'⟩ := hh
      exact ⟨x, hx, mem_insert_of_mem hu'⟩
    push Not at hh
    rcases missed hu hQ hh with h | h
    · exact ⟨a, h.1, mem_insert_self _ _⟩
    · exact (ha h.2.1).elim
  have hle : G.cliqueTransversalNumber ≤ T.card := csInf_le' ⟨T, ht, rfl⟩
  have hsize : T.card = U.card + 1 := card_insert_of_notMem ha
  refine ⟨T, by omega, ht, mem_insert_self _ _, mem_insert_of_mem hb,
    private_of_minimal ht (by omega), ?_⟩
  intro Q hp
  have hd : ∀ x ∈ Q, x ∉ U := by
    intro x hx hxu
    exact ha (hp.2.2 x hx (mem_insert_of_mem hxu) ▸ hxu)
  exact ((missed hu hp.1 hd).resolve_right fun h => ha h.2.1).2.2

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1.H2 := by
  intro h1 h2 n G hjump hfour _
  by_contra! hbad
  let t := n + 1 - Erdos151.H (n + 1)
  let D := {J : SimpleGraph (Fin (n + 1)) | ¬ J.CliqueFree 4 ∧ t < J.cliqueTransversalNumber}
  have hne : D.Nonempty := ⟨G, hfour, hbad⟩
  obtain ⟨J, ⟨⟨hj4, hj⟩, hmax⟩⟩ := D.toFinite.exists_maximal hne
  have hno : ¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ Q, J.IsBigMaximalClique Q → ∃ u ∈ Q, ∃ v ∈ Q, F.Adj u v := by
    rintro ⟨F, hf, hit⟩
    exact hj.not_ge (OMA.R_Erdos151_erdos_151_R1.bound_of_hitting _ J F hf hit)
  have hcol : ¬ ∃ c : Fin (n + 1) → Fin 5, ∀ Q, J.IsBigMaximalClique Q →
      3 ≤ Q.card → 3 ≤ (Q.image c).card := by
    intro h
    obtain ⟨F, _, hf, hit⟩ := h1 _ J h
    exact hno ⟨F, hf, hit⟩
  suffices hs : ∃ S : Finset (Fin (n + 1)), Erdos151.H (n + 1) ≤ S.card ∧
      ∀ Q, J.IsBigMaximalClique Q → ¬ Q ⊆ S by
    obtain ⟨S, hs, hsafe⟩ := hs
    have ht : J.IsCliqueTransversal Sᶜ := by
      intro Q hQ
      by_contra! he
      exact hsafe Q hQ (fun x hx => by simpa using he x hx)
    have hle : J.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, ht, rfl⟩
    rw [card_compl, Fintype.card_fin] at hle
    exact hj.not_ge (hle.trans (Nat.sub_le_sub_left hs _))
  apply h2 n J hjump hj4 (small_degree J _ hj) hcol hno
  intro priv witness a b hab hn
  have hgood : (J ⊔ edge a b).cliqueTransversalNumber ≤ t := by
    have hlt := lt_sup_edge J a b hab hn
    by_contra! h
    exact hlt.not_ge (hmax ⟨fun hf => hj4 (CliqueFree.anti hlt.le hf), h⟩ hlt.le)
  obtain ⟨U, hu, hc⟩ := transversal_exists (J ⊔ edge a b)
  have hcard := hc.le.trans hgood
  have hmiss : ¬ J.IsCliqueTransversal U := by
    intro h
    have hle : J.cliqueTransversalNumber ≤ U.card := csInf_le' ⟨U, h, rfl⟩
    exact hj.not_ge (hle.trans hcard)
  unfold IsCliqueTransversal at hmiss
  push Not at hmiss
  obtain ⟨Q, hQ, hd⟩ := hmiss
  rcases missed hu hQ hd with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩
  · exact Or.inl (build_witness hu (hd a ha) hb hcard hj)
  · rw [edge_comm] at hu
    exact Or.inr (build_witness hu (hd b hb) ha hcard hj)

end OMA.R_Erdos151_erdos_151_R1_H2_R3
