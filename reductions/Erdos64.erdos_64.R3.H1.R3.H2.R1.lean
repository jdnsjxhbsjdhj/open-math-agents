import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3

/-! For a root r, label a vertex at distance two by the first step of a
shortest path to it. A collision of labels at one vertex gives a square.
Along a simple four-edge path outside the closed neighborhood, any labelled
endpoints must have equal labels, since otherwise closing through r gives
an octagon. Thus labels are constant on components of the auxiliary graph
joining second-layer vertices by such paths. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R3

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), ¬ (∀ r a b x y z t u : V,
    G.Adj r a → G.Adj a x → G.Adj r b → G.Adj b u →
    (r ≠ x ∧ ¬ G.Adj r x) → (r ≠ y ∧ ¬ G.Adj r y) → (r ≠ z ∧ ¬ G.Adj r z) → (r ≠ t ∧ ¬ G.Adj r t) → (r ≠ u ∧ ¬ G.Adj r u) →
    G.Adj x y → G.Adj y z → G.Adj z t → G.Adj t u →
    x ≠ z → x ≠ t → x ≠ u → y ≠ t → y ≠ u → z ≠ u → a = b) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    ¬ (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →
    (∀ r x a b : V, r ≠ x → G.Adj r a → G.Adj a x → G.Adj r b → G.Adj b x → a = b) →
    (∀ r a b x y z t u : V,
    G.Adj r a → G.Adj a x → G.Adj r b → G.Adj b u →
    (r ≠ x ∧ ¬ G.Adj r x) → (r ≠ y ∧ ¬ G.Adj r y) → (r ≠ z ∧ ¬ G.Adj r z) → (r ≠ t ∧ ¬ G.Adj r t) → (r ≠ u ∧ ¬ G.Adj r u) →
    G.Adj x y → G.Adj y z → G.Adj z t → G.Adj t u →
    x ≠ z → x ≠ t → x ≠ u → y ≠ t → y ≠ u → z ≠ u → a = b) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 3 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma separate {V : Type} {G : SimpleGraph V} {r a x : V}
    (ha : G.Adj r a) (hx : (r ≠ x ∧ ¬ G.Adj r x)) : a ≠ x :=
  fun e => hx.2 (e ▸ ha)

theorem octagon : H1 := by
  intro V G bad
  by_contra none
  apply bad
  intro r a b x y z t u ha ax hb bu ox oy oz ot ou xy yz zt tu xz xt xu yt yu zu
  by_contra ab
  obtain ⟨c, hc, len⟩ := exists_cycle8 ha ax xy yz zt tu bu.symm hb.symm
    ox.1 oy.1 oz.1 ot.1 ou.1
    (separate ha oy) (separate ha oz) (separate ha ot) (separate ha ou) ab
    xz xt xu (separate hb ox).symm
    yt yu (separate hb oy).symm
    zu (separate hb oz).symm
    (separate hb ot).symm
  exact none ⟨r, c, hc, len⟩

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro localCase core V G _ _ deg cut far
  classical
  by_cases good : (∀ r a b x y z t u : V,
    G.Adj r a → G.Adj a x → G.Adj r b → G.Adj b u →
    (r ≠ x ∧ ¬ G.Adj r x) → (r ≠ y ∧ ¬ G.Adj r y) → (r ≠ z ∧ ¬ G.Adj r z) → (r ≠ t ∧ ¬ G.Adj r t) → (r ≠ u ∧ ¬ G.Adj r u) →
    G.Adj x y → G.Adj y z → G.Adj z t → G.Adj t u →
    x ≠ z → x ≠ t → x ≠ u → y ≠ t → y ≠ u → z ≠ u → a = b)
  · by_cases unique : ∀ r x a b : V, r ≠ x → G.Adj r a → G.Adj a x →
        G.Adj r b → G.Adj b x → a = b
    · obtain ⟨k, v, c, hk, hc, len⟩ := core V G deg cut far unique good
      exact ⟨k, v, c, by omega, hc, len⟩
    · push Not at unique
      obtain ⟨r, x, a, b, rx, ra, ax, rb, bx, ab⟩ := unique
      obtain ⟨c, hc, len⟩ := exists_cycle4 ra ax bx.symm rb.symm rx ab
      exact ⟨2, r, c, by decide, hc, len⟩
  · obtain ⟨v, c, hc, len⟩ := localCase V G good
    exact ⟨3, v, c, by decide, hc, len⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
