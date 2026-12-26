import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R2
import Mathlib
-- Credit: @kumagi
/-! Reduce to vertex-critical graphs without clique separators.
The injective subdivision-lift lemma below is adapted from the
registered R1.H2.R1 reduction by @TheBeems; the direct clique case
is adapted from this reduction's parent by @bigdegenenergy.
The extra clique-separator restriction is independent of the
earlier minimum-degree peeling. -/
namespace OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2_H2_R1
open SimpleGraph HajosConjecture Finset
open scoped Classical
private theorem liftSubdivision {V W U : Type}
    {H : SimpleGraph U} {J : SimpleGraph W} {G : SimpleGraph V}
    (e : J →g G) (he : Function.Injective e) (h : ContainsSubdivision H J) :
    ContainsSubdivision H G := by
  obtain ⟨f, P, M⟩ := h
  let Q : ∀ a b, H.Adj a b → G.Walk (e (f a)) (e (f b)) :=
    fun a b hab => (P a b hab).map e
  have hInside (a b) (hab : H.Adj a b) :
      (Q a b hab).support.tail.dropLast = ((P a b hab).support.tail.dropLast).map e := by
    simp only [Q, Walk.support_map, List.map_tail, List.map_dropLast]
  refine ⟨e ∘ f, Q, ⟨he.comp M.injective, ?_, ?_, ?_⟩⟩
  · intro a b hab
    exact (Walk.isPath_map_iff_of_injective (f := e) he).mpr (M.isPath a b hab)
  · intro a b hab x hx
    rw [hInside] at hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
    rintro ⟨z, hz⟩
    exact M.internal_avoid a b hab y hy ⟨z, he (hz.trans hyx.symm)⟩
  · intro a b hab c d hcd hEdges x hx
    rw [hInside] at hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
    intro hx'
    rw [hInside] at hx'
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx'
    exact M.internal_disjoint a b hab c d hcd hEdges y hy
      ((he (hzx.trans hyx.symm)) ▸ hz)

private lemma subdivision_of_not_free {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : ¬ G.CliqueFree k) : ContainsSubdivision (completeGraph (Fin k)) G := by
  classical
  unfold CliqueFree at hk
  push Not at hk
  obtain ⟨s, hs⟩ := hk
  have hcard : Fintype.card (Fin k) ≤ s.card := by
    rw [Fintype.card_fin, hs.card_eq]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  have hmem (u : Fin k) : f u ∈ (s : Set V) := hf ⟨u, rfl⟩
  have hadj (u v : Fin k) (h : (completeGraph (Fin k)).Adj u v) : G.Adj (f u) (f v) :=
    hs.isClique (hmem u) (hmem v) (fun he => (completeGraph (Fin k)).ne_of_adj h (f.injective he))
  refine ⟨f, fun u v h => Walk.cons (hadj u v h) Walk.nil, ⟨f.injective, ?_, ?_, ?_⟩⟩
  · intro u v h
    exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj (hadj u v h))
  · intro u v h x hx
    simp at hx
  · intro u v huv a b hab hne x hx
    simp at hx


/-- Gluing colorings across a clique separator by relabeling colors. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A B : Finset V),
    A ∪ B = univ → G.IsClique ((A ∩ B : Finset V) : Set V) →
    (∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) →
    (G.induce (A : Set V)).Colorable r →
    (G.induce (B : Set V)).Colorable r → G.Colorable r

/-- The remaining Hajós case on a k-critical, clique-separator-free graph. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ),
    k = 5 ∨ k = 6 → G.CliqueFree k → (k : ℕ∞) ≤ G.chromaticNumber →
    (∀ S : Finset V, S.card < Fintype.card V →
      (G.induce (S : Set V)).Colorable (k - 1)) →
    (∀ A B : Finset V, A ∪ B = univ → A.card < Fintype.card V →
      B.card < Fintype.card V → G.IsClique ((A ∩ B : Finset V) : Set V) →
      ∃ x ∈ A \ B, ∃ y ∈ B \ A, G.Adj x y) →
    ContainsSubdivision (completeGraph (Fin k)) G

theorem main : H1 → H2 → OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2.H2 := by
  classical
  intro glue residual V _ G k hk _ hχ
  by_cases hfree:G.CliqueFree k
  · have hkpos:1≤k:=by rcases hk with h|h <;> omega
    have hklt:((k-1:ℕ):ℕ∞)<(k:ℕ∞):=ENat.natCast_lt_natCast.mpr (by omega)
    have solve : ∀ m : ℕ, ∀ {W : Type} [Fintype W] (J : SimpleGraph W),
        Fintype.card W = m → (k : ℕ∞) ≤ J.chromaticNumber → J.CliqueFree k →
        ContainsSubdivision (completeGraph (Fin k)) J := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro W _ J hm hJ hClique
        by_cases hp:∀ S:Finset W,S.card<Fintype.card W→(J.induce (S:Set W)).Colorable (k-1)
        · apply residual J k hk hClique hJ hp
          intro A B hU hA hB hi
          by_contra! h
          have hc:=glue J (k-1) A B hU hi h (hp A hA) (hp B hB)
          exact (not_lt_of_ge hJ) (hc.chromaticNumber_le.trans_lt hklt)
        · push Not at hp
          obtain ⟨S,hS,hno⟩:=hp
          let K:=J.induce (S:Set W)
          have hK : (k : ℕ∞) ≤ K.chromaticNumber := by
            have hlt : ((k - 1 : ℕ) : ℕ∞) < K.chromaticNumber :=
              lt_of_not_ge (fun h => hno (chromaticNumber_le_iff_colorable.mp h))
            have hle := Order.add_one_le_of_lt hlt
            rwa [← Nat.cast_add_one, Nat.sub_add_cancel hkpos] at hle
          have hkc : K.CliqueFree k := by
            refine (cliqueFree_induce_iff J (S:Set W) k).mpr ?_
            intro t _
            exact hClique t
          have hsmall : Fintype.card (S:Set W) < m := by
            simpa [←hm] using hS
          let inc : K →g J := ⟨Subtype.val, fun h => h⟩
          exact liftSubdivision inc Subtype.val_injective
            (ih (Fintype.card (S:Set W)) hsmall K rfl hK hkc)
    exact solve (Fintype.card V) G rfl hχ hfree
  · exact subdivision_of_not_free G k hfree
end OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2_H2_R1
