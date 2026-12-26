import OMAReductions.R_opg_acyclic_edge_coloring_R1_H2_R3

-- Reduction opg-acyclic-edge-coloring.R1.H2.R3.H2.R1 of step opg-acyclic-edge-coloring.R1.H2.R3.H2
-- Credit: @erubboli

/-!
Connected regular completion, preserving the palette size. Match the
two copies of every deficient vertex to raise the minimum degree by
one, without changing any saturated degree. If a matching is needed,
its first edge connects the two layers. Iterate until the graph is
D-regular. Both properness and the cycle condition pull back along any
injective graph homomorphism, including the inclusion of the core.

The two remaining cases distinguish regular graphs that admit an
ordinary D-edge coloring from those that do not. Neither case assumes
that an ordinary edge coloring is acyclic.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R1_H2_R3_H2_R1

open SimpleGraph Finset

/-- Connected regular graphs of class I. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 5 ≤ D → G.Connected → G.IsRegularOfDegree D →
    (∃ b : Sym2 V → Fin D, ∀ u v w : V,
      G.Adj u v → G.Adj u w → v ≠ w → b s(u,v) ≠ b s(u,w)) →
    ∃ c : Sym2 V → Fin (D+2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u,v) ≠ c s(u,w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- Connected regular graphs of class II. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ), 5 ≤ D → G.Connected → G.IsRegularOfDegree D →
    (¬ ∃ b : Sym2 V → Fin D, ∀ u v w : V,
      G.Adj u v → G.Adj u w → v ≠ w → b s(u,v) ≠ b s(u,w)) →
    ∃ c : Sym2 V → Fin (D+2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u,v) ≠ c s(u,w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- Pullback only needs an injective homomorphism, not an induced embedding. -/
lemma pullback {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : G →g H) (hf : Function.Injective f)
    (c : Sym2 W → Fin k)
    (proper : ∀ u v w : W, H.Adj u v → H.Adj u w → v ≠ w → c s(u,v) ≠ c s(u,w))
    (cycles : ∀ (x : W) (p : H.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card) :
    ∃ d : Sym2 V → Fin k,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → d s(u,v) ≠ d s(u,w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map d).toFinset.card := by
  refine ⟨c ∘ Sym2.map f,?_,?_⟩
  · intro u v w huv huw hne
    exact proper _ _ _ (f.map_adj huv) (f.map_adj huw) (hf.ne hne)
  · intro x p h
    have hc := cycles (f x) (p.map f) (h.map hf)
    rwa [Walk.edges_map,List.map_map] at hc

/-- If a connected graph has a deficient vertex, one doubling keeps it
connected and increases precisely the deficient degrees. -/
lemma double_layer {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hc : G.Connected) (deficit : ∃ x, G.degree x < D) :
    ∃ (H : SimpleGraph (V × Bool)) (dec : DecidableRel H.Adj),
      letI := dec
      H.Connected ∧ (∀ x b, H.degree (x,b) = G.degree x + if G.degree x < D then 1 else 0) ∧
      ∃ f : G →g H, Function.Injective f := by
  classical
  let H : SimpleGraph (V × Bool) := {
    Adj := fun u v => (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ G.degree u.1 < D)
    symm := ⟨by
      rintro u v (⟨he,ha⟩|⟨he,hne,hd⟩)
      · exact Or.inl ⟨he.symm,ha.symm⟩
      · exact Or.inr ⟨he.symm,hne.symm,he ▸ hd⟩⟩
    loopless := ⟨by
      rintro u (⟨_,ha⟩|⟨_,hne,_⟩)
      · exact ha.ne rfl
      · exact hne rfl⟩ }
  let layer (b : Bool) : G →g H := ⟨fun x => (x,b),fun h => Or.inl ⟨rfl,h⟩⟩
  have inj (b : Bool) : Function.Injective (layer b) := fun _ _ h => congrArg Prod.fst h
  let hAdj : DecidableRel H.Adj := Classical.decRel _
  refine ⟨H,hAdj,?_,?_,layer false,inj false⟩
  · obtain ⟨x,hx⟩ := deficit
    have : Nonempty (V × Bool) := ⟨(x,false)⟩
    constructor
    rintro ⟨u,b⟩ ⟨v,d⟩
    have mid : H.Reachable (x,b) (x,d) := by
      by_cases h : b = d
      · subst d; exact Reachable.refl _
      · exact Adj.reachable (show H.Adj (x,b) (x,d) from Or.inr ⟨rfl,h,hx⟩)
    exact ((hc.preconnected u x).map (layer b)).trans (mid.trans ((hc.preconnected x v).map (layer d)))
  · intro x b
    let S := (G.neighborFinset x).image (layer b)
    have hS : S.card = G.degree x := by
      unfold S
      rw [card_image_of_injective _ (inj b),G.card_neighborFinset_eq_degree]
    have mem (y : V) (d : Bool) : (y,d) ∈ S ↔ b = d ∧ G.Adj x y := by
      simp [S,layer,eq_comm,and_comm]
    have hne : (x,!b) ∉ S := by simp [mem]
    rw [← H.card_neighborFinset_eq_degree]
    by_cases h : G.degree x < D
    · have he : H.neighborFinset (x,b) = insert (x,!b) S := by
        ext ⟨y,d⟩
        rw [H.mem_neighborFinset,mem_insert,mem]
        change (b = d ∧ G.Adj x y ∨ x = y ∧ b ≠ d ∧ G.degree x < D) ↔ _
        cases b <;> cases d <;> simp [h,eq_comm]
      rw [he,card_insert_of_notMem hne,hS,if_pos h]
    · have he : H.neighborFinset (x,b) = S := by
        ext ⟨y,d⟩
        rw [H.mem_neighborFinset,mem]
        change (b = d ∧ G.Adj x y ∨ x = y ∧ b ≠ d ∧ G.degree x < D) ↔ _
        simp [h]
      rw [he,hS,if_neg h,add_zero]

/-- The minimum-degree deficit bounds the number of doublings needed. -/
lemma regular_completion (D r : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hi : ∀ x, G.degree x ≤ D)
    (lo : ∀ x, D ≤ G.degree x + r) :
    ∃ (W : Type) (fw : Fintype W) (H : SimpleGraph W) (dec : DecidableRel H.Adj),
      letI := fw
      letI := dec
      H.Connected ∧ H.IsRegularOfDegree D ∧ Fintype.card W ≤ 2^r * Fintype.card V ∧
        ∃ f : G →g H, Function.Injective f := by
  induction r generalizing V with
  | zero =>
    refine ⟨V,inferInstance,G,inferInstance,hc,fun x => ?_,by simp,Hom.ofLE le_rfl,fun _ _ h => h⟩
    exact (hi x).antisymm (by simpa using lo x)
  | succ r ih =>
    by_cases deficient : ∃ x, G.degree x < D
    · obtain ⟨H,dec,hc',deg,f,hf⟩ := double_layer G D hc deficient
      have hi' : ∀ x, H.degree x ≤ D := by
        rintro ⟨x,b⟩
        rw [deg]
        have := hi x
        split <;> omega
      have lo' : ∀ x, D ≤ H.degree x + r := by
        rintro ⟨x,b⟩
        rw [deg]
        have := lo x
        split <;> omega
      obtain ⟨W,fw,J,d,hj,hreg,hcard,g,hg⟩ := ih H hc' hi' lo'
      refine ⟨W,fw,J,d,hj,hreg,?_,g.comp f,hg.comp hf⟩
      rw [Fintype.card_prod,Fintype.card_bool] at hcard
      exact hcard.trans_eq (by rw [pow_succ]; ring)
    · push Not at deficient
      exact ⟨V,inferInstance,G,inferInstance,hc,fun x => (hi x).antisymm (deficient x),
        Nat.le_mul_of_pos_left _ (by positivity),Hom.ofLE le_rfl,fun _ _ h => h⟩

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R1_H2_R3.H2 := by
  intro h₁ h₂ V _ G _ hc hD
  obtain ⟨W,fw,H,dec,conn,reg,_,f,hf⟩ := regular_completion G.maxDegree G.maxDegree G hc
    G.degree_le_maxDegree (fun x => Nat.le_add_left _ _)
  have good : ∃ c : Sym2 W → Fin (G.maxDegree+2),
      (∀ u v w : W, H.Adj u v → H.Adj u w → v ≠ w → c s(u,v) ≠ c s(u,w)) ∧
      ∀ (x : W) (p : H.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card := by
    exact Classical.byCases (h₁ _ H _ hD conn reg) (h₂ _ H _ hD conn reg)
  obtain ⟨c,hp,ha⟩ := good
  let i := Hom.ofLE (G₂ := G) (deleteEdges_le {e | G.IsBridge e})
  exact pullback (f.comp i) (hf.comp (show Function.Injective i from fun _ _ h => h)) c hp ha

end OMA.R_opg_acyclic_edge_coloring_R1_H2_R3_H2_R1
