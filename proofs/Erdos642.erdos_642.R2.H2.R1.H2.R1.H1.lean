import OMAReductions.R_Erdos642_erdos_642_R2_H2_R1_H2_R1

/-! Mader's theorem by minimizing the order of a dense induced graph. -/

open Finset SimpleGraph
open scoped Classical

namespace Mader642

variable {n : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def pairs (U : Finset (Fin n)) :=
  (U ×ˢ U).filter fun p => G.Adj p.1 p.2

private lemma total : (pairs G univ).card = ∑ v, G.degree v := by
  unfold pairs
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro v _
  rw [← card_filter, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]

private lemma large {t : ℕ} {U A B : Finset (Fin n)}
    (size : 2*t ≤ U.card)
    (dense : 8*t*U.card < (pairs G U).card + 8*t*t)
    (minimal : ∀ W : Finset (Fin n), 2*t ≤ W.card → W.card < U.card →
      (pairs G W).card + 8*t*t ≤ 8*t*W.card)
    (cover : pairs G U ⊆ pairs G A ∪ pairs G B)
    (sub' : B ⊆ U) (lt : B.card < U.card)
    (allV : A ∪ B = U) : 2*t ≤ A.card := by
  by_contra! small
  have big : 4*t < U.card := by
    have h := card_le_card (filter_subset (fun p : Fin n × Fin n => G.Adj p.1 p.2) (U ×ˢ U))
    rw [card_product] at h
    change (pairs G U).card ≤ _ at h
    by_contra! le
    nlinarith [Nat.mul_le_mul_right U.card le, Nat.mul_le_mul_left (4*t) size]
  have ab := card_union_le A B
  rw [allV] at ab
  have mb := minimal B (by omega) lt
  have diff : A \ B = U \ B := by
    rw [← allV]
    ext
    simp
    tauto
  have inc : pairs G U ⊆ pairs G B ∪ (((A \ B) ×ˢ A) ∪ (A ×ˢ (A \ B))) := by
    intro p hp
    rcases mem_union.mp (cover hp) with h | h
    · simp only [pairs, mem_filter, mem_product, mem_union, mem_sdiff] at h ⊢
      tauto
    · exact mem_union_left _ h
  have bound := (card_le_card inc).trans (card_union_le _ _)
  have aux := card_union_le ((A \ B) ×ˢ A) (A ×ˢ (A \ B))
  rw [card_product, card_product, diff, card_sdiff_of_subset sub'] at aux
  rw [diff] at bound
  have eq := Nat.sub_add_cancel lt.le
  nlinarith [Nat.mul_le_mul_left (U.card - B.card) (show 2*A.card ≤ 8*t by omega),
    congrArg (fun z => 8*t*z) eq]

private lemma extract (k t : ℕ) (kt : k < t) (hn : 0 < n)
    (hd : ∀ v, 8*t < G.degree v) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : H →g G), Function.Injective f ∧
      k < m ∧ ∀ S : Finset (Fin m), S.card < k → (H.induce ((↑S : Set (Fin m))ᶜ)).Connected := by
  let D := univ.filter fun W : Finset (Fin n) =>
    2*t ≤ W.card ∧ 8*t*W.card < (pairs G W).card + 8*t*t
  have start : univ ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · let v : Fin n := ⟨0, hn⟩
      rw [card_univ]
      exact le_trans (by omega : 2*t ≤ 8*t)
        ((hd v).trans (degree_lt_card_verts v)).le
    · have h := sum_lt_sum_of_nonempty (s := univ)
        (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0, hn⟩, mem_univ _⟩)
        (fun i _ => hd i)
      rw [sum_const, smul_eq_mul, mul_comm] at h
      rw [total]
      omega
  obtain ⟨U, hu, least⟩ := exists_min_image D card ⟨_, start⟩
  obtain ⟨size, dense⟩ := (mem_filter.mp hu).2
  have minimal : ∀ W : Finset (Fin n), 2*t ≤ W.card → W.card < U.card →
      (pairs G W).card + 8*t*t ≤ 8*t*W.card := by
    intro W hw hl
    by_contra! h
    exact hl.not_ge (least W (mem_filter.mpr ⟨mem_univ _, hw, h⟩))
  let f : Fin U.card → Fin n := fun i => (U.equivFin.symm i).val
  have inj : Function.Injective f := fun _ _ h => U.equivFin.symm.injective (Subtype.ext h)
  have inside (i) : f i ∈ U := (U.equivFin.symm i).property
  let H := G.comap f
  refine ⟨U.card, H, ⟨f, fun h => h⟩, inj, by omega, ?_⟩
  intro S hs
  let V := ((↑S : Set (Fin U.card))ᶜ)
  let J := H.induce V
  have ne : Nonempty V := by
    obtain ⟨i, hi⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset (Fin U.card)).card by simp; omega)
    exact ⟨⟨i, hi.2⟩⟩
  refine @Connected.mk _ _ ?_ ne
  intro x y
  change J.Reachable x y
  by_contra hxy
  let R := fun v : Fin n => ∃ i : V, f i.val = v ∧ J.Reachable x i
  let T := S.image f
  let A := U.filter fun v => R v ∨ v ∈ T
  let B := U.filter fun v => ¬ R v
  have step (a b : Fin n) (ha : R a) (hb : b ∈ U) (hab : G.Adj a b) :
      R b ∨ b ∈ T := by
    obtain ⟨i, rfl, hi⟩ := ha
    let j := U.equivFin ⟨b, hb⟩
    have eq : f j = b := by simp [f, j]
    by_cases hj : j ∈ S
    · exact Or.inr (mem_image.mpr ⟨j, hj, eq⟩)
    · refine Or.inl ⟨⟨j, hj⟩, eq, hi.trans (Adj.reachable ?_)⟩
      change G.Adj (f i.val) (f j)
      rwa [eq]
  have sa : A ⊆ U := filter_subset _ _
  have sb : B ⊆ U := filter_subset _ _
  have la : A.card < U.card := by
    refine card_lt_card ⟨sa, fun h => ?_⟩
    rcases (mem_filter.mp (h (inside y.val))).2 with ⟨i, eq, hi⟩ | ht
    · have e : i = y := Subtype.ext (inj eq)
      exact hxy (e ▸ hi)
    · obtain ⟨i, hi, eq⟩ := mem_image.mp ht
      exact y.property (inj eq ▸ hi)
  have lb : B.card < U.card := by
    refine card_lt_card ⟨sb, fun h => ?_⟩
    exact (mem_filter.mp (h (inside x.val))).2 ⟨x, rfl, Reachable.refl _⟩
  have union : A ∪ B = U := by
    refine Subset.antisymm (union_subset sa sb) ?_
    intro v hv
    by_cases h : R v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, Or.inl h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, h⟩)
  have inter : (A ∩ B).card ≤ t := by
    have sub : A ∩ B ⊆ T := by
      intro v hv
      obtain ⟨ha, hb⟩ := mem_inter.mp hv
      exact (mem_filter.mp ha).2.resolve_left (mem_filter.mp hb).2
    exact (card_le_card sub).trans (card_image_le.trans (by omega))
  have cover : pairs G U ⊆ pairs G A ∪ pairs G B := by
    rintro ⟨a,b⟩ hp
    simp only [pairs, A, B, mem_union, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨ha,hb⟩,hab⟩ := hp
    by_cases ra : R a
    · exact Or.inl ⟨⟨⟨ha, Or.inl ra⟩, hb, step a b ra hb hab⟩, hab⟩
    by_cases rb : R b
    · exact Or.inl ⟨⟨⟨ha, step b a rb ha hab.symm⟩, hb, Or.inl rb⟩, hab⟩
    exact Or.inr ⟨⟨⟨ha,ra⟩,hb,rb⟩,hab⟩
  have ma := minimal A (large G size dense minimal cover sb lb union) la
  have mb := minimal B (large G size dense minimal
    (by rw [union_comm]; exact cover) sa la (by rw [union_comm]; exact union)) lb
  have count := card_union_add_card_inter A B
  rw [union] at count
  have bound := (card_le_card cover).trans (card_union_le _ _)
  nlinarith [Nat.mul_le_mul_left (8*t) (show A.card + B.card ≤ U.card + t by omega)]

end Mader642

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2_H2_R1_H2_R1.H1 := by
  intro k
  exact ⟨8*(k+1), fun _ G => Mader642.extract G k (k+1) (by omega)⟩
