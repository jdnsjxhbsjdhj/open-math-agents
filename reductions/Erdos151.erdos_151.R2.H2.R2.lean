import OMAReductions.R_Erdos151_erdos_151_R2

namespace OMA.R_Erdos151_erdos_151_R2_H2_R2
open Finset SimpleGraph
open scoped Classical

/-- Elementary incidence count. Count the cut twice, allowing one
degree-one exception per vertex on the S side. -/
def H1 : Prop :=
  ∀ (m d : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)),
    (∀ v, (univ.filter (G.Adj v)).card ≤ d) →
    (∀ x ∉ S, ∃ a ∈ S, G.Adj x a) →
    (∀ a ∈ S, ∀ x ∉ S, ∀ y ∉ S,
      (∀ b ∈ S, G.Adj x b → b = a) →
      (∀ b ∈ S, G.Adj y b → b = a) → x = y) →
    2 * m ≤ S.card * (d + 3)

/-- Dense case with expansion from every independent subset of the complement. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    6 ≤ Erdos151.H (n + 1) → Erdos151.H n < Erdos151.H (n + 1) →
    G.CliqueFree 4 →
    (∀ v, (Finset.univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    (∀ A B : Finset (Fin (n + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n + 1 - B.card) < Erdos151.H (n + 1)) →
    (∃ v, 2 * (n + 1) ≤ (Erdos151.H (n + 1) - 1) *
      ((univ.filter (G.Adj v)).card + 3)) →
    ∀ S : Finset (Fin (n + 1)), G.IsCliqueTransversal Sᶜ →
      (∀ I : Finset (Fin (n + 1)), Disjoint I S → G.IsIndepSet (I : Set _) →
        I.card ≤ (S.filter (fun a => ∃ x ∈ I, G.Adj x a)).card) →
      (∀ x ∉ S, ∃ a ∈ S, G.Adj x a ∧
        ((∀ b ∈ S, G.Adj x b → b = a) → ¬ ∃ z, G.Adj x z ∧ G.Adj a z)) →
      Erdos151.H (n + 1) ≤ S.card ∨
        ∃ T : Finset (Fin (n + 1)), G.IsCliqueTransversal Tᶜ ∧ S.card < T.card

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2.H2 := by
  intro count dense n G h6 hj hf hd hn hg
  let C := univ.powerset.filter (fun S : Finset (Fin (n+1)) => G.IsCliqueTransversal Sᶜ)
  have mem (S : Finset (Fin (n+1))) : S ∈ C ↔ G.IsCliqueTransversal Sᶜ := by
    simp [C]
  have empty : ∅ ∈ C := by
    apply (mem ∅).mpr
    intro t ht
    obtain ⟨a, _, ha, -⟩ := one_lt_card_iff.mp ht.2
    exact ⟨a, ha, by simp⟩
  obtain ⟨S, hs, hm⟩ := exists_max_image C card ⟨∅, empty⟩
  have tr := (mem S).mp hs
  have block (x : Fin (n+1)) (hx : x ∉ S) :
      ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x S ∧ x ∈ t := by
    have bad : ¬ G.IsCliqueTransversal (insert x S)ᶜ := by
      intro h
      have := hm _ ((mem _).mpr h)
      rw [card_insert_of_notMem hx] at this
      omega
    unfold SimpleGraph.IsCliqueTransversal at bad
    push Not at bad
    obtain ⟨t, ht, h⟩ := bad
    have sub : t ⊆ insert x S := fun b hb => by simpa only [mem_compl, not_not] using h b hb
    obtain ⟨b,hb,hbs⟩ := tr t ht
    exact ⟨t,ht,sub,(mem_insert.mp (sub hb)).resolve_right (mem_compl.mp hbs) ▸ hb⟩
  have witness (x : Fin (n+1)) (hx : x ∉ S) :
      ∃ a ∈ S, G.Adj x a ∧
        ((∀ b ∈ S, G.Adj x b → b = a) → ¬ ∃ z, G.Adj x z ∧ G.Adj a z) := by
    obtain ⟨t,ht,sub,xt⟩ := block x hx
    obtain ⟨a,ha,ne⟩ := exists_mem_ne ht.2 x
    have adj := ht.1.1 xt ha ne.symm
    refine ⟨a,(mem_insert.mp (sub ha)).resolve_left ne,adj,?_⟩
    rintro only ⟨z,xz,az⟩
    have cases' (b : Fin (n+1)) (hb : b ∈ t) : b = x ∨ b = a := by
      by_cases e : b = x
      · exact Or.inl e
      exact Or.inr (only b ((mem_insert.mp (sub hb)).resolve_left e) (ht.1.1 xt hb (Ne.symm e)))
    have hc : G.IsClique (↑(insert z t) : Set _) := by
      rw [coe_insert]
      apply ht.1.1.insert
      intro b hb _
      rcases cases' b hb with rfl | rfl
      · exact xz.symm
      · exact az.symm
    exact (cases' z (ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _))).elim
      xz.ne.symm az.ne.symm
  have expand (I : Finset (Fin (n+1))) (dis : Disjoint I S) (ind : G.IsIndepSet (I : Set _)) :
      I.card ≤ (S.filter (fun a => ∃ x ∈ I, G.Adj x a)).card := by
    let D := S.filter (fun a => ∃ x ∈ I, G.Adj x a)
    have ok : G.IsCliqueTransversal (I ∪ (S \ D))ᶜ := by
      intro t ht
      by_contra! h
      have sub (b : Fin (n+1)) (hb : b ∈ t) : b ∈ I ∪ (S \ D) := by simpa only [mem_compl, not_not] using h b hb
      obtain ⟨x,hx,xs⟩ := tr t ht
      have xi := (mem_union.mp (sub x hx)).resolve_right
        (fun e => mem_compl.mp xs (mem_sdiff.mp e).1)
      obtain ⟨b,hb,ne⟩ := exists_mem_ne ht.2 x
      have adj := ht.1.1 hx hb ne.symm
      have bd := mem_sdiff.mp ((mem_union.mp (sub b hb)).resolve_left
        (fun bi => ind xi bi ne.symm adj))
      exact bd.2 (mem_filter.mpr ⟨bd.1,x,xi,adj⟩)
    have le := hm _ ((mem _).mpr ok)
    rw [card_union_of_disjoint (dis.mono_right sdiff_subset),
      card_sdiff_of_subset (show D ⊆ S from filter_subset _ _)] at le
    change I.card ≤ D.card
    omega
  obtain ⟨v,_,hv⟩ := exists_max_image (univ : Finset (Fin (n+1)))
    (fun w => (univ.filter (G.Adj w)).card) univ_nonempty
  have bound := count (n+1) _ G S (fun w => hv w (mem_univ w))
    (fun x hx => by
      obtain ⟨a,ha,e,_⟩ := witness x hx
      exact ⟨a,ha,e⟩)
  have small : S.card < Erdos151.H (n+1) := by
    have h := hg S univ univ_nonempty (subset_univ _) (by
      intro t ht _
      obtain ⟨x,hx,e⟩ := tr t ht
      exact ⟨x,hx,mem_sdiff.mpr ⟨mem_univ _,mem_compl.mp e⟩⟩)
    omega
  have high : ∃ w, 2 * (n+1) ≤ (Erdos151.H (n+1) - 1) *
      ((univ.filter (G.Adj w)).card + 3) := by
    refine ⟨v, le_trans (bound ?_) (Nat.mul_le_mul_right _ (by omega))⟩
    intro a ha x hx y hy ux uy
    by_contra ne
    obtain ⟨b,hb,xb,no⟩ := witness x hx
    obtain ⟨c,hc,yc,_⟩ := witness y hy
    have eb := ux b hb xb
    have ec := uy c hc yc
    subst b
    subst c
    have nxy : ¬ G.Adj x y := fun e => no ux ⟨y,e,yc.symm⟩
    have ind : G.IsIndepSet (↑({x,y} : Finset _) : Set _) := by
      intro i hi j hj hij
      simp only [mem_coe, mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact nxy
      · exact fun e => nxy e.symm
      · exact (hij rfl).elim
    have le := expand {x,y} (by simp [hx,hy]) ind
    have sub : S.filter (fun b => ∃ z ∈ ({x,y} : Finset _), G.Adj z b) ⊆ {a} := by
      intro b h
      obtain ⟨bs,z,hz,e⟩ := mem_filter.mp h
      simp only [mem_insert, mem_singleton] at hz
      apply mem_singleton.mpr
      rcases hz with rfl | rfl
      · exact ux b bs e
      · exact uy b bs e
    simpa [ne] using le.trans (card_le_card sub)
  rcases dense n G h6 hj hf hd hn hg high S tr expand witness with h | ⟨T,ht,lt⟩
  · exact (small.not_ge h).elim
  · exact (lt.not_ge (hm T ((mem T).mpr ht))).elim

end OMA.R_Erdos151_erdos_151_R2_H2_R2
