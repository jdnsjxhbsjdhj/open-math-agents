import OMAReductions.R_Erdos151_erdos_151_R1

/-!
An open neighborhood contains no maximal clique. We can augment it by
an independent set anticomplete to it. H1 is the greedy independent set
bound (take a maximal independent subset and count its closed neighborhoods).
H2 retains only graphs where this augmentation fails numerically at every
vertex, even using the maximum degree. It asks for a large induced
triangle-free set whose edges all have common neighbors in the ambient graph.
-/
namespace OMA.R_Erdos151_erdos_151_R1_H1_R3
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (m D : ℕ) (G : SimpleGraph (Fin m)), (∀ x, ((Finset.univ.filter (G.Adj x))).card ≤ D) →
    ∀ r : Finset (Fin m), ∃ s : Finset (Fin m), s ⊆ r ∧ G.IsIndepSet ↑s ∧
      r.card ≤ s.card * (D + 1)

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))), Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    ∀ D : ℕ, (∀ x, ((Finset.univ.filter (G.Adj x))).card ≤ D) → (∃ x, ((Finset.univ.filter (G.Adj x))).card = D) →
    D < Erdos151.H (n + 1) →
    (∀ x, ((Finset.univ.filter fun y => y ∉ (Finset.univ.filter (G.Adj x)) ∧ ∀ z ∈ (Finset.univ.filter (G.Adj x)), ¬ G.Adj y z)).card ≤ (Erdos151.H (n + 1) - ((Finset.univ.filter (G.Adj x))).card - 1) * (D + 1)) →
    ∃ s : Finset (Fin (n + 1)), Erdos151.H (n + 1) ≤ s.card ∧
      (∀ a ∈ s, ∀ b ∈ s, G.Adj a b → ∃ c, G.Adj c a ∧ G.Adj c b) ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, G.Adj a b → G.Adj a c → ¬ G.Adj b c)

lemma extend {m : ℕ} {G : SimpleGraph (Fin m)} {t : Finset (Fin m)}
    (ht : G.IsBigMaximalClique t) (x : Fin m) (h : ∀ y ∈ t, G.Adj x y) : False := by
  have hc : G.IsClique (↑(insert x t : Finset (Fin m)) : Set (Fin m)) := by
    rw [Finset.coe_insert]
    exact ht.1.1.insert fun y hy _ => h y hy
  have hx : x ∈ t := ht.1.2 hc (Finset.subset_insert x t) (Finset.mem_insert_self _ _)
  exact (h x hx).ne rfl

lemma bound {m : ℕ} {G : SimpleGraph (Fin m)} (s : Finset (Fin m))
    (hs : Erdos151.H m ≤ s.card)
    (safe : ∀ t, G.IsBigMaximalClique t → t ⊆ s → False) :
    cliqueTransversalNumber G ≤ m - Erdos151.H m := by
  have ht : G.IsCliqueTransversal sᶜ := by
    intro t h
    by_contra hn
    apply safe t h
    intro a ha
    by_contra hna
    exact hn ⟨a, ha, Finset.mem_compl.mpr hna⟩
  have hl : cliqueTransversalNumber G ≤ sᶜ.card := csInf_le' ⟨sᶜ, ht, rfl⟩
  rw [Finset.card_compl, Fintype.card_fin] at hl
  omega

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1.H1 := by
  intro greedy core n G hj hk bad
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ
    (fun x => ((Finset.univ.filter (G.Adj x))).card) Finset.univ_nonempty
  let D := ((Finset.univ.filter (G.Adj v))).card
  have hd : ∀ x, ((Finset.univ.filter (G.Adj x))).card ≤ D := fun x => hv x (Finset.mem_univ x)
  by_cases big : Erdos151.H (n + 1) ≤ D
  · apply bound ((Finset.univ.filter (G.Adj v))) big
    intro t ht sub
    exact extend ht v fun y hy => (Finset.mem_filter.mp (sub hy)).2
  by_cases small : ∀ x, ((Finset.univ.filter fun y => y ∉ (Finset.univ.filter (G.Adj x)) ∧ ∀ z ∈ (Finset.univ.filter (G.Adj x)), ¬ G.Adj y z)).card ≤
      (Erdos151.H (n + 1) - ((Finset.univ.filter (G.Adj x))).card - 1) * (D + 1)
  · obtain ⟨s, hs, edges, tri⟩ := core n G hj hk bad D hd ⟨v, rfl⟩ (by omega) small
    apply bound s hs
    intro t ht sub
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp ht.2
    have ab := ht.1.1 ha hb hab
    obtain ⟨c, ca, cb⟩ := edges a (sub ha) b (sub hb) ab
    apply extend ht c
    intro y hy
    by_cases ya : a = y
    · exact ya ▸ ca
    by_cases yb : b = y
    · exact yb ▸ cb
    exact (tri a (sub ha) b (sub hb) y (sub hy) ab
      (ht.1.1 ha hy ya) (ht.1.1 hb hy yb)).elim
  push Not at small
  obtain ⟨x, hx⟩ := small
  obtain ⟨s, sub, ind, size⟩ := greedy _ D G hd ((Finset.univ.filter fun y => y ∉ (Finset.univ.filter (G.Adj x)) ∧ ∀ z ∈ (Finset.univ.filter (G.Adj x)), ¬ G.Adj y z))
  have hfar := fun y (hy : y ∈ s) => (Finset.mem_filter.mp (sub hy)).2
  have dis : Disjoint s ((Finset.univ.filter (G.Adj x))) := Finset.disjoint_left.mpr fun y hy => (hfar y hy).1
  apply bound (s ∪ (Finset.univ.filter (G.Adj x)))
  · rw [Finset.card_union_of_disjoint dis]
    have lt := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hx size)
    omega
  intro t ht incl
  by_cases inside : t ⊆ (Finset.univ.filter (G.Adj x))
  · exact extend ht x fun y hy => (Finset.mem_filter.mp (inside hy)).2
  obtain ⟨y, hy, out⟩ := Finset.not_subset.mp inside
  have sy := (Finset.mem_union.mp (incl hy)).resolve_right out
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp ht.2
  have block : ∀ z ∈ t, y ≠ z → False := by
    intro z hz ne
    have adj := ht.1.1 hy hz ne
    rcases Finset.mem_union.mp (incl hz) with sz | nz
    · exact ind sy sz ne adj
    · exact (hfar y sy).2 z nz adj
  by_cases ya : y = a
  · exact block b hb (ya.symm ▸ hab)
  exact block a ha ya

end OMA.R_Erdos151_erdos_151_R1_H1_R3
