import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! Triangle removal for the pair projections of rainbow blocks. -/
open EuclideanGeometry SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

private lemma representative {S F : Finset ℝ²} (h : (F ∩ S).card = 1) :
    ∃ x : S, x.val ∈ F := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (F ∩ S).card)
  exact ⟨⟨x, (Finset.mem_inter.mp hx).2⟩, (Finset.mem_inter.mp hx).1⟩

private lemma label {S : Finset ℝ²} {n : ℕ} (h : S.card ≤ n) : Nonempty (S ↪ Fin n) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2.H1 := by
  classical
  intro ρ hρ
  have he : 0 < ρ / 9 := by positivity
  refine ⟨_, triangleRemovalBound_pos he, ?_⟩
  intro n A B D Q hA hB hD hAB hAD hBD r l dense
  choose a ha using fun F : Q => representative (r F F.2).1
  choose b hb using fun F : Q => representative (r F F.2).2.1
  choose d hd using fun F : Q => representative (r F F.2).2.2
  let i := (label hA).some
  let j := (label hB).some
  let k := (label hD).some
  let f (F : Q) := (i (a F), j (b F), k (d F))
  let T := Finset.univ.image f
  have s {S U : Finset ℝ²} (dis : Disjoint S U) (x : Q → S) (y : Q → U)
      (hx : ∀ F, (x F).val ∈ F.val) (hy : ∀ F, (y F).val ∈ F.val)
      {F G : Q} (ex : x F = x G) (ey : y F = y G) : F = G := by
    apply Subtype.ext
    exact l F F.2 G G.2 _ (hx F) _ (hy F)
      (fun e => Finset.disjoint_left.mp dis (x F).2 (e ▸ (y F).2))
      (ex ▸ hx G) (ey ▸ hy G)
  have inj : Function.Injective f := by
    intro F G e
    simp [f] at e
    exact s hAB a b ha hb e.1 e.2.1
  have m {u v w : Fin n} : (u,v,w) ∈ T ↔
      ∃ F : Q, i (a F) = u ∧ j (b F) = v ∧ k (d F) = w := by
    simp [T, f]
  let _ : ExplicitDisjoint T := by
    constructor
    · intro u v w u' h h'
      obtain ⟨F,rfl,rfl,rfl⟩ := m.mp h
      obtain ⟨G,rfl,e,g⟩ := m.mp h'
      rw [s hBD b d hb hd (j.injective e) (k.injective g)]
    · intro u v w v' h h'
      obtain ⟨F,rfl,rfl,rfl⟩ := m.mp h
      obtain ⟨G,e,rfl,g⟩ := m.mp h'
      rw [s hAD a d ha hd (i.injective e) (k.injective g)]
    · intro u v w w' h h'
      obtain ⟨F,rfl,rfl,rfl⟩ := m.mp h
      obtain ⟨G,e,g,rfl⟩ := m.mp h'
      rw [s hAB a b ha hb (i.injective e) (j.injective g)]
  have far : (graph T).FarFromTriangleFree (ρ / 9) := by
    apply farFromTriangleFree
    simp [T, Finset.card_image_of_injective _ inj]
    linarith only [dense]
  have lower := far.le_card_cliqueFinset
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at lower
  let good := (A ×ˢ (B ×ˢ D)).filter (fun t =>
    (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧ (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
    (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))
  let encode (t : ℝ² × ℝ² × ℝ²) : Finset (Fin n ⊕ Fin n ⊕ Fin n) :=
    if h : t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ D then
      toTriangle (i ⟨_,h.1⟩,j ⟨_,h.2.1⟩,k ⟨_,h.2.2⟩) else ∅
  have sub : (graph T).cliqueFinset 3 ⊆ good.image encode := by
    intro t ht
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    obtain ⟨u,v,w,eq,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    obtain ⟨_,hf⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨_,hg⟩ := Graph.in₀₂_iff.mp hac
    obtain ⟨_,hh⟩ := Graph.in₁₂_iff.mp hbc
    obtain ⟨F,rfl,rfl,_⟩ := m.mp hf
    obtain ⟨G,eg,_,rfl⟩ := m.mp hg
    obtain ⟨H,_,eh,ed⟩ := m.mp hh
    refine Finset.mem_image.mpr ⟨((a F).val,(b F).val,(d G).val), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨by simp, ⟨F,F.2,ha F,hb F⟩,
        ⟨H,H.2,j.injective eh ▸ hb H,k.injective ed ▸ hd H⟩,
        ⟨G,G.2,hd G,i.injective eg ▸ ha G⟩⟩
    · simpa [encode, toTriangle_apply] using eq
  apply le_trans _ (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_image_le))
  apply le_trans _ lower
  gcongr <;> first | positivity | linarith
