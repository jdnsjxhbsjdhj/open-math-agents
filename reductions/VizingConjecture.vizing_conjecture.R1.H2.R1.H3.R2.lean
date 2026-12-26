import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1

/-!
# Vizing's inequality after identifying true twins

Vertices are true twins if they are distinct and have equal closed neighborhoods.
Identifying all such vertices preserves each factor's domination number. Projecting a
dominating set in a Cartesian product then gives a dominating set in the product of the
quotients, of at most the original size. This reduces the case with both domination
numbers at least four to graphs in which closed neighborhoods distinguish vertices.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R2

open SimpleGraph

/-- Each graph admits a quotient with distinct closed neighborhoods. The quotient map
preserves and reflects closed adjacency, including for vertices in a single fiber. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] (G : SimpleGraph α),
    ∃ (β : Type) (_ : Fintype β) (K : SimpleGraph β) (f : α → β),
      Function.Surjective f ∧
      (∀ x y, (x = y ∨ G.Adj x y) ↔ (f x = f y ∨ K.Adj (f x) (f y))) ∧
      ∀ u v, (∀ z, (z = u ∨ K.Adj z u) ↔ (z = v ∨ K.Adj z v)) → u = v

/-- Vizing's inequality for the remaining factors, whose closed neighborhoods are distinct. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β),
    4 ≤ G.dominationNumber → 4 ≤ H.dominationNumber →
    (∀ u v, (∀ z, (z = u ∨ G.Adj z u) ↔ (z = v ∨ G.Adj z v)) → u = v) →
    (∀ u v, (∀ z, (z = u ∨ H.Adj z u) ↔ (z = v ∨ H.Adj z v)) → u = v) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Take the distinct closed neighborhoods as vertices and choose one representative of each. -/
theorem exists_true_twin_quotient : H1 := by
  intro α _ G
  classical
  let C (x : α) : Set α := {z | z = x ∨ G.Adj z x}
  let Q := Set.range C
  let p (x : α) : Q := ⟨C x, x, rfl⟩
  let rep (q : Q) : α := q.property.choose
  have spec (q : Q) : C (rep q) = q.val := q.property.choose_spec
  have section_eq (q : Q) : p (rep q) = q := Subtype.ext (spec q)
  have onto : Function.Surjective p := fun q => ⟨rep q, section_eq q⟩
  let K := G.comap rep
  have right (z x : α) : (z = x ∨ G.Adj z x) ↔
      (z = rep (p x) ∨ G.Adj z (rep (p x))) :=
    Set.ext_iff.mp (spec (p x)).symm z
  have symm_closed (x y : α) : (x = y ∨ G.Adj x y) ↔ (y = x ∨ G.Adj y x) :=
    or_congr eq_comm (G.adj_comm x y)
  have compatible (x y : α) : (x = y ∨ G.Adj x y) ↔ (p x = p y ∨ K.Adj (p x) (p y)) := by
    have eq_rep : rep (p x) = rep (p y) ↔ p x = p y :=
      ⟨fun h => (section_eq _).symm.trans ((congrArg p h).trans (section_eq _)), congrArg rep⟩
    calc
      (x = y ∨ G.Adj x y) ↔ (x = rep (p y) ∨ G.Adj x (rep (p y))) := right x y
      _ ↔ (rep (p y) = x ∨ G.Adj (rep (p y)) x) := symm_closed _ _
      _ ↔ (rep (p y) = rep (p x) ∨ G.Adj (rep (p y)) (rep (p x))) := right _ _
      _ ↔ (rep (p x) = rep (p y) ∨ G.Adj (rep (p x)) (rep (p y))) := symm_closed _ _
      _ ↔ (p x = p y ∨ K.Adj (p x) (p y)) := or_congr eq_rep Iff.rfl
  refine ⟨Q, Fintype.ofSurjective p onto, K, p, onto, compatible, ?_⟩
  have mem_iff (z : α) (q : Q) : z ∈ C (rep q) ↔ p z = q ∨ K.Adj (p z) q := by
    change (z = rep q ∨ G.Adj z (rep q)) ↔ p z = q ∨ K.Adj (p z) q
    simpa only [section_eq] using compatible z (rep q)
  intro u v huv
  apply Subtype.ext
  rw [← spec u, ← spec v]
  ext z
  exact (mem_iff z u).trans ((huv (p z)).trans (mem_iff z v).symm)

/-- A surjection sending adjacent vertices to equal or adjacent vertices sends every
dominating set onto a dominating set of no larger size. -/
theorem dominationNumber_le_of_projection {α β : Type} [Fintype α]
    (G : SimpleGraph α) (K : SimpleGraph β) (f : α → β) (onto : Function.Surjective f)
    (map_adj : ∀ x y, G.Adj x y → f x = f y ∨ K.Adj (f x) (f y)) :
    K.dominationNumber ≤ G.dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber G
  refine (dominationNumber_le_of_isDominating K (D.image f) ?_).trans
    (Finset.card_image_le.trans_eq hcard)
  intro v
  obtain ⟨x, rfl⟩ := onto v
  rcases hD x with hx | ⟨y, hy, hxy⟩
  · exact Or.inl (Finset.mem_image_of_mem f hx)
  · rcases map_adj x y hxy with he | ha
    · rw [he]
      exact Or.inl (Finset.mem_image_of_mem f hy)
    · exact Or.inr ⟨f y, Finset.mem_image_of_mem f hy, ha⟩

/-- For a true-twin quotient, one representative for each vertex of a dominating set
in the quotient also dominates the original graph. -/
theorem dominationNumber_eq_of_quotient {α β : Type} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (K : SimpleGraph β) (f : α → β) (onto : Function.Surjective f)
    (h : ∀ x y, (x = y ∨ G.Adj x y) ↔ (f x = f y ∨ K.Adj (f x) (f y))) :
    G.dominationNumber = K.dominationNumber := by
  classical
  apply le_antisymm _ (dominationNumber_le_of_projection G K f onto
    (fun x y ha => (h x y).mp (Or.inr ha)))
  let rep (v : β) : α := (onto v).choose
  have section_eq (v : β) : f (rep v) = v := (onto v).choose_spec
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber K
  refine (dominationNumber_le_of_isDominating G (D.image rep) ?_).trans
    (Finset.card_image_le.trans_eq hcard)
  intro x
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ D, f x = y ∨ K.Adj (f x) y := by
    rcases hD (f x) with hx | ⟨y, hy, ha⟩
    · exact ⟨f x, hx, Or.inl rfl⟩
    · exact ⟨y, hy, Or.inr ha⟩
  have lifted := (h x (rep y)).mpr (by simpa only [section_eq] using hxy)
  rcases lifted with he | ha
  · rw [he]
    exact Or.inl (Finset.mem_image_of_mem rep hy)
  · exact Or.inr ⟨rep y, Finset.mem_image_of_mem rep hy, ha⟩

/-- Projecting the two coordinates sends a dominating set of the original Cartesian
product to one in the quotient product. Only the inequality in this direction is needed. -/
theorem box_dominationNumber_le_of_projections {α β κ τ : Type} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) (K : SimpleGraph κ) (L : SimpleGraph τ)
    (f : α → κ) (g : β → τ) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (mf : ∀ x y, G.Adj x y → f x = f y ∨ K.Adj (f x) (f y))
    (mg : ∀ x y, H.Adj x y → g x = g y ∨ L.Adj (g x) (g y)) :
    (K □ L).dominationNumber ≤ (G □ H).dominationNumber := by
  apply dominationNumber_le_of_projection (G □ H) (K □ L) (Prod.map f g)
  · rintro ⟨u, v⟩
    obtain ⟨x, rfl⟩ := hf u
    obtain ⟨y, rfl⟩ := hg v
    exact ⟨(x, y), rfl⟩
  · rintro ⟨x, y⟩ ⟨u, v⟩ h
    rcases boxProd_adj.mp h with ⟨hxu, hyv⟩ | ⟨hyv, hxu⟩
    · rcases mf x u hxu with he | ha
      · exact Or.inl (Prod.ext he (congrArg g hyv))
      · exact Or.inr (boxProd_adj.mpr (Or.inl ⟨ha, congrArg g hyv⟩))
    · rcases mg y v hyv with he | ha
      · exact Or.inl (Prod.ext (congrArg f hxu) he)
      · exact Or.inr (boxProd_adj.mpr (Or.inr ⟨ha, congrArg f hxu⟩))

/-- A quotient satisfying the two structural conditions identifies precisely the vertices
whose closed neighborhoods coincide. -/
theorem same_image_iff_same_closed_neighborhood {α β : Type} (G : SimpleGraph α)
    (K : SimpleGraph β) (f : α → β) (onto : Function.Surjective f)
    (h : ∀ x y, (x = y ∨ G.Adj x y) ↔ (f x = f y ∨ K.Adj (f x) (f y)))
    (thin : ∀ u v, (∀ z, (z = u ∨ K.Adj z u) ↔ (z = v ∨ K.Adj z v)) → u = v)
    (x y : α) : f x = f y ↔ ∀ z, (z = x ∨ G.Adj z x) ↔ (z = y ∨ G.Adj z y) := by
  constructor
  · intro e z
    rw [h z x, h z y, e]
  · intro twins
    apply thin
    intro q
    obtain ⟨z, rfl⟩ := onto q
    exact (h z x).symm.trans ((twins z).trans (h z y))

/-- If the original graph has true twins, the quotient has strictly fewer vertices. -/
theorem quotient_card_lt_of_true_twins {α β : Type} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (K : SimpleGraph β) (f : α → β) (onto : Function.Surjective f)
    (h : ∀ x y, (x = y ∨ G.Adj x y) ↔ (f x = f y ∨ K.Adj (f x) (f y)))
    (thin : ∀ u v, (∀ z, (z = u ∨ K.Adj z u) ↔ (z = v ∨ K.Adj z v)) → u = v)
    {x y : α} (ne : x ≠ y) (twins : ∀ z, (z = x ∨ G.Adj z x) ↔ (z = y ∨ G.Adj z y)) :
    Fintype.card β < Fintype.card α := by
  apply Fintype.card_lt_of_surjective_not_injective f onto
  intro inj
  exact ne (inj ((same_image_iff_same_closed_neighborhood G K f onto h thin x y).mpr twins))

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H3 := by
  intro quotients vizing α β _ _ _ _ G H hG hH
  obtain ⟨κ, iK, K, f, hf, cf, tk⟩ := quotients G
  obtain ⟨τ, iL, L, g, hg, cg, tl⟩ := quotients H
  let _ : Fintype κ := iK
  let _ : Fintype τ := iL
  have eG := dominationNumber_eq_of_quotient G K f hf cf
  have eH := dominationNumber_eq_of_quotient H L g hg cg
  calc
    G.dominationNumber * H.dominationNumber = K.dominationNumber * L.dominationNumber := by rw [eG, eH]
    _ ≤ (K □ L).dominationNumber := vizing K L (eG ▸ hG) (eH ▸ hH) tk tl
    _ ≤ (G □ H).dominationNumber := box_dominationNumber_le_of_projections G H K L f g hf hg
      (fun x y ha => (cf x y).mp (Or.inr ha)) (fun x y ha => (cg x y).mp (Or.inr ha))

/-- The restricted statement has exactly the strength of the open case with both
domination numbers at least four. -/
theorem twin_free_iff :
    H2 ↔ OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H3 := by
  constructor
  · exact main exists_true_twin_quotient
  · intro h α β _ _ G H hG hH _ _
    classical
    exact h G H hG hH

/-- Collapsing the true twins of an edge preserves its domination number, while the
domination number of the Cartesian square drops from two to one. -/
theorem edge_square_boundary :
    (⊤ : SimpleGraph (Fin 2)).dominationNumber = 1 ∧
    (⊤ : SimpleGraph (Fin 1)).dominationNumber = 1 ∧
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).dominationNumber = 2 ∧
    ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 1))).dominationNumber = 1 := by
  let squareDec (n : ℕ) : DecidableRel (((⊤ : SimpleGraph (Fin n)) □
      (⊤ : SimpleGraph (Fin n))).Adj) := fun x y => by
    change Decidable (((x.1 ≠ y.1) ∧ x.2 = y.2) ∨ ((x.2 ≠ y.2) ∧ x.1 = y.1))
    infer_instance
  let _ : DecidableRel (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).Adj) :=
    squareDec 2
  let _ : DecidableRel (((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 1))).Adj) :=
    squareDec 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dom_num_eq_computable] <;> decide

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R2
