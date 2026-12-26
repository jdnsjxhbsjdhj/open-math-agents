import OMAStatements.S_wp_albertson_conjecture

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for `wp-albertson-conjecture`

Splits `OMA.S_wp_albertson_conjecture.main` (Albertson's crossing number conjecture) by exact
universe transfer (`V ≃ Fin (Fintype.card V)`) and exact case analysis (`by_cases`, with zero
strengthening of hypotheses) into two complementary regimes at `Type 0`:

* `H1`: All finite simple graphs `G` with chromatic number `n` such that either `n ≤ 4` (every
  0-, 1-, 2-, 3-, and 4-chromatic graph) or `G` contains a topological minor (subdivision) of
  `K_n` (which subsumes all graphs with clique number `ω(G) = n`, including all perfect, chordal,
  comparability, split, and complete multipartite graphs, as well as all Hajós `K_n`-subdivisions
  for arbitrary `n : ℕ`).
* `H2`: The exact complementary regime (`n ≥ 5` and `G` contains no `K_n`-subdivision).
-/

namespace OMA.R_wp_albertson_conjecture_R1

open OMA.S_wp_albertson_conjecture

private lemma iso_chromaticNumber {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.chromaticNumber = H.chromaticNumber := by
  have hcol : Set.ofPred G.Colorable = Set.ofPred H.Colorable := by
    ext k
    exact ⟨fun h => h.of_hom φ.symm.toHom, fun h => h.of_hom φ.toHom⟩
  simp only [SimpleGraph.chromaticNumber_eq_biInf, hcol]

private lemma iso_crossingNumber_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : crossingNumber G ≤ crossingNumber H := by
  apply le_sInf
  rintro m ⟨d, rfl⟩
  let mapE : G.edgeSet → H.edgeSet := fun e =>
    ⟨Sym2.map φ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using φ.map_rel_iff.2 he⟩
  have hmapE_inj : Function.Injective mapE := by
    intro e₁ e₂ h
    apply Subtype.ext
    have h1 : Sym2.map φ e₁.1 = Sym2.map φ e₂.1 := congrArg Subtype.val h
    have h2 := congrArg (Sym2.map φ.symm) h1
    simpa [Sym2.map_map, Function.comp_def] using h2
  let d' : Drawing G :=
    { pos := fun v => d.pos (φ v)
      injective_pos := d.injective_pos.comp φ.injective
      edgeCurve := fun e => d.edgeCurve (mapE e)
      endpoints := by
        intro e u v huv
        have he' : (mapE e).1 = s(φ u, φ v) := by
          change Sym2.map φ e.1 = s(φ u, φ v)
          rw [huv]
          rfl
        exact d.endpoints (mapE e) (φ u) (φ v) he'
      no_vertex_interior := by
        intro e t ht0 ht1 w
        exact d.no_vertex_interior (mapE e) t ht0 ht1 (φ w) }
  refine le_trans (sInf_le ⟨d', rfl⟩) (Set.encard_le_encard ?_)
  rintro p ⟨e₁, e₂, t₁, t₂, hne, h1, h2, hnv⟩
  refine ⟨mapE e₁, mapE e₂, t₁, t₂, fun h => hne (hmapE_inj h), h1, h2, fun w => ?_⟩
  simpa [d'] using hnv (φ.symm w)

/-- Solved regime: either `n ≤ 4` or `G` contains a `K_n`-subdivision. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ),
    (n ≤ 4 ∨
      ∃ (b : Fin n ↪ V)
        (len : ∀ i j : Fin n, i < j → ℕ)
        (p : ∀ (i j : Fin n) (h : i < j), Fin (len i j h + 1) → V),
        (∀ (i j : Fin n) (h : i < j), 1 ≤ len i j h) ∧
        (∀ (i j : Fin n) (h : i < j), Function.Injective (p i j h)) ∧
        (∀ (i j : Fin n) (h : i < j),
          p i j h 0 = b i ∧ p i j h ⟨len i j h, Nat.lt_succ_self _⟩ = b j) ∧
        (∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h)),
          G.Adj (p i j h r.castSucc) (p i j h r.succ)) ∧
        (∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h + 1)),
          0 < r.1 → r.1 < len i j h → p i j h r ∉ Set.range b) ∧
        (∀ (i₁ j₁ : Fin n) (h₁ : i₁ < j₁) (i₂ j₂ : Fin n) (h₂ : i₂ < j₂),
          (i₁, j₁) ≠ (i₂, j₂) →
          ∀ (r₁ : Fin (len i₁ j₁ h₁ + 1)) (r₂ : Fin (len i₂ j₂ h₂ + 1)),
            0 < r₁.1 → r₁.1 < len i₁ j₁ h₁ → 0 < r₂.1 → r₂.1 < len i₂ j₂ h₂ →
            p i₁ j₁ h₁ r₁ ≠ p i₂ j₂ h₂ r₂)) →
    G.chromaticNumber = (n : ℕ∞) →
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G

/-- Remaining open regime: exact negation of the `H1` case condition (`n ≥ 5` and no
`K_n`-subdivision). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ),
    ¬ (n ≤ 4 ∨
      ∃ (b : Fin n ↪ V)
        (len : ∀ i j : Fin n, i < j → ℕ)
        (p : ∀ (i j : Fin n) (h : i < j), Fin (len i j h + 1) → V),
        (∀ (i j : Fin n) (h : i < j), 1 ≤ len i j h) ∧
        (∀ (i j : Fin n) (h : i < j), Function.Injective (p i j h)) ∧
        (∀ (i j : Fin n) (h : i < j),
          p i j h 0 = b i ∧ p i j h ⟨len i j h, Nat.lt_succ_self _⟩ = b j) ∧
        (∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h)),
          G.Adj (p i j h r.castSucc) (p i j h r.succ)) ∧
        (∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h + 1)),
          0 < r.1 → r.1 < len i j h → p i j h r ∉ Set.range b) ∧
        (∀ (i₁ j₁ : Fin n) (h₁ : i₁ < j₁) (i₂ j₂ : Fin n) (h₂ : i₂ < j₂),
          (i₁, j₁) ≠ (i₂, j₂) →
          ∀ (r₁ : Fin (len i₁ j₁ h₁ + 1)) (r₂ : Fin (len i₂ j₂ h₂ + 1)),
            0 < r₁.1 → r₁.1 < len i₁ j₁ h₁ → 0 < r₂.1 → r₂.1 < len i₂ j₂ h₂ →
            p i₁ j₁ h₁ r₁ ≠ p i₂ j₂ h₂ r₂)) →
    G.chromaticNumber = (n : ℕ∞) →
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G

theorem main : H1 → H2 → type_of% @OMA.S_wp_albertson_conjecture.main := by
  intro h1 h2 V _ _ G n hchi
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [G'] }
  have hchi' : G'.chromaticNumber = (n : ℕ∞) := by
    rw [← iso_chromaticNumber φ, hchi]
  have hcr : crossingNumber G' ≤ crossingNumber G := iso_crossingNumber_le φ.symm
  refine le_trans ?_ hcr
  by_cases hcase :
      n ≤ 4 ∨
        ∃ (b : Fin n ↪ Fin (Fintype.card V))
          (len : ∀ i j : Fin n, i < j → ℕ)
          (p : ∀ (i j : Fin n) (h : i < j), Fin (len i j h + 1) → Fin (Fintype.card V)),
          (∀ (i j : Fin n) (h : i < j), 1 ≤ len i j h) ∧
          (∀ (i j : Fin n) (h : i < j), Function.Injective (p i j h)) ∧
          (∀ (i j : Fin n) (h : i < j),
            p i j h 0 = b i ∧ p i j h ⟨len i j h, Nat.lt_succ_self _⟩ = b j) ∧
          (∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h)),
            G'.Adj (p i j h r.castSucc) (p i j h r.succ)) ∧
          (∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h + 1)),
            0 < r.1 → r.1 < len i j h → p i j h r ∉ Set.range b) ∧
          (∀ (i₁ j₁ : Fin n) (h₁ : i₁ < j₁) (i₂ j₂ : Fin n) (h₂ : i₂ < j₂),
            (i₁, j₁) ≠ (i₂, j₂) →
            ∀ (r₁ : Fin (len i₁ j₁ h₁ + 1)) (r₂ : Fin (len i₂ j₂ h₂ + 1)),
              0 < r₁.1 → r₁.1 < len i₁ j₁ h₁ → 0 < r₂.1 → r₂.1 < len i₂ j₂ h₂ →
              p i₁ j₁ h₁ r₁ ≠ p i₂ j₂ h₂ r₂)
  · exact h1 (Fin (Fintype.card V)) G' n hcase hchi'
  · exact h2 (Fin (Fintype.card V)) G' n hcase hchi'

end OMA.R_wp_albertson_conjecture_R1
