import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Hosts without a sparse quarter set, split into one general theorem and one structural step.

- H1 (blow-up lemma for guests of maximum degree three): the tolerance does not depend on the
  number of clusters. The guest edges use regular pairs `R`. A small buffer uses only
  super-regular pairs `R'`, at most three at each cluster, for example the cliques of a
  factor of the cluster graph by cliques with four vertices.
- H2 (structure of host and guest): placement of a few vertices and an assignment of the other
  guest vertices to clusters of the host.

The file proves that the two parts give the embedding.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-- Blow-up lemma with target sets for maximum degree three. The guest vertices in `U` go to the
clusters `V i` along `φ`. All edges use `ε`-uniform pairs `R` of density at least `d`; the pairs in
`R'` (at most three at each cluster) have minimum degree. The vertices of the buffer `Z` have their
first and second neighborhoods along `R'`. At most `ρ * (V i).card` vertices of each class have a
proper target set `L u`, of relative size at least `ζ`. Here `ε` and `ρ` come before the number of
clusters. -/
def H1 : Prop :=
  ∀ α ζ d : ℝ, 0 < α → 0 < ζ → 0 < d → ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ∀ r₁ : ℕ, ∃ m₀ : ℕ,
    ∀ (n r : ℕ), r ≤ r₁ → ∀ (F T : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel T.Adj]
      (U Z : Finset (Fin n)) (φ : Fin n → Fin r) (V : Fin r → Finset (Fin n))
      (R R' : SimpleGraph (Fin r)) (L : Fin n → Finset (Fin n)),
      F.maxDegree ≤ 3 →
      (∀ i, m₀ ≤ (V i).card) → (∀ i j, (V i).card ≤ 2 * (V j).card) →
      (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
      (∀ i, (U.filter fun u => φ u = i).card = (V i).card) →
      (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ u) (φ v)) →
      (∀ i j, R'.Adj i j → R.Adj i j) →
      (∀ i, ∃ N : Finset (Fin r), N.card ≤ 3 ∧ ∀ j, R'.Adj i j → j ∈ N) →
      (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ (T.edgeDensity (V i) (V j) : ℝ)) →
      (∀ i j, R'.Adj i j → ∀ a ∈ V i,
        d * ((V j).card : ℝ) ≤ (((V j).filter fun b => T.Adj a b).card : ℝ)) →
      (∀ z ∈ Z, z ∈ U) →
      (∀ i, α * ((V i).card : ℝ) ≤ ((Z.filter fun z => φ z = i).card : ℝ)) →
      (∀ z ∈ Z, ∀ y ∈ U, F.Adj z y → R'.Adj (φ z) (φ y) ∧
        ∀ x ∈ U, F.Adj y x → R'.Adj (φ y) (φ x)) →
      (∀ u ∈ U, L u ⊆ V (φ u) ∧ ζ * ((V (φ u)).card : ℝ) ≤ ((L u).card : ℝ)) →
      (∀ i, ((U.filter fun u => φ u = i ∧ L u ≠ V i).card : ℝ) ≤ ρ * ((V i).card : ℝ)) →
      ∃ g : Fin n → Fin n, (∀ u ∈ U, g u ∈ L u) ∧
        (∀ u ∈ U, ∀ v ∈ U, g u = g v → u = v) ∧
        (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → T.Adj (g u) (g v))

/-- Structure of host and guest for hosts without a sparse quarter set. The output is a set `P` of
guest vertices with an explicit placement `h`, and an assignment `φ` of the other guest vertices
to clusters `V i` of the unused part of the host. The assignment fills each cluster exactly and
has the properties that the blow-up lemma needs. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ α ζ d : ℝ, 0 < α ∧ 0 < ζ ∧ 0 < d ∧ ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
  ∃ r₁ : ℕ, ∀ m₀ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F T : SimpleGraph (Fin n))
  [DecidableRel F.Adj] [DecidableRel T.Adj] (c : Fin n → Fin 4), F.maxDegree ≤ 3 →
  (∀ u v, F.Adj u v → c u ≠ c v) →
  (∀ i j, (Finset.univ.filter (c · = i)).card ≤ (Finset.univ.filter (c · = j)).card + 1) →
  (∀ v, 3 * n ≤ 4 * T.degree v + 1) →
  (∀ S : Finset (Fin n), (1 / 4 - γ) * (n : ℝ) ≤ S.card →
    γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
  ∃ (P Z : Finset (Fin n)) (h : Fin n → Fin n) (r : ℕ) (φ : Fin n → Fin r)
    (V : Fin r → Finset (Fin n)) (R R' : SimpleGraph (Fin r)) (L : Fin n → Finset (Fin n)),
  (∀ u ∈ P, ∀ v ∈ P, (h u = h v → u = v) ∧ (F.Adj u v → T.Adj (h u) (h v))) ∧ r ≤ r₁ ∧
  (∀ i, m₀ ≤ (V i).card ∧ Disjoint (V i) (P.image h)) ∧
  (∀ i j, (V i).card ≤ 2 * (V j).card ∧ (i ≠ j → Disjoint (V i) (V j))) ∧ R' ≤ R ∧
  (∀ i, ∃ N : Finset (Fin r), N.card ≤ 3 ∧ ∀ j, R'.Adj i j → j ∈ N) ∧
  (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧
  (∀ i j, R'.Adj i j → ∀ a ∈ V i, d * (V j).card ≤ ((V j).filter (T.Adj a)).card) ∧
  (∀ z ∈ Z, z ∉ P) ∧ (∀ u ∉ P, ∀ v ∉ P, F.Adj u v → R.Adj (φ u) (φ v)) ∧
  (∀ z ∈ Z, ∀ y ∉ P, F.Adj z y →
    R'.Adj (φ z) (φ y) ∧ ∀ x ∉ P, F.Adj y x → R'.Adj (φ y) (φ x)) ∧
  (∀ u ∉ P, L u ⊆ V (φ u) ∧ ζ * (V (φ u)).card ≤ (L u).card ∧
    ∀ w ∈ P, F.Adj w u → ∀ b ∈ L u, T.Adj (h w) b) ∧
  ∀ i, (Pᶜ.filter (φ · = i)).card = (V i).card ∧
    α * (V i).card ≤ (Z.filter (φ · = i)).card ∧
    (Pᶜ.filter fun u => φ u = i ∧ L u ≠ V i).card ≤ ρ * (V i).card

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
  classical
  intro h1 h2 γ hγ hγ'
  obtain ⟨α, ζ, d, hα, hζ, hd, h2⟩ := h2 γ hγ hγ'
  obtain ⟨ε, ρ, hε, hρ, h1⟩ := h1 α ζ d hα hζ hd
  obtain ⟨r₁, h2⟩ := h2 ε ρ hε hρ
  obtain ⟨m₀, h1⟩ := h1 r₁
  obtain ⟨n₀, h2⟩ := h2 m₀
  refine ⟨n₀, ?_⟩
  intro n hn F T _ _ c hF hc hceq hT hS
  obtain ⟨P, Z, h, r, φ, V, R, R', L, hPP, hr, hmV, hVV, hRR, hR2, hreg, hsup, hZ, hhom, hbuf,
    hL, hi⟩ := h2 n hn F T c hF hc hceq hT hS
  have hU : ∀ u, u ∈ Pᶜ ↔ u ∉ P := fun u => Finset.mem_compl
  obtain ⟨g₀, k1, k2, k3⟩ := h1 n r hr F T Pᶜ Z φ V R R' L
    hF (fun i => (hmV i).1) (fun i j => (hVV i j).1) (fun i j => (hVV i j).2)
    (fun i => (hi i).1) (fun u hu v hv => hhom u ((hU u).1 hu) v ((hU v).1 hv))
    (fun i j hij => hRR hij) hR2 hreg hsup (fun z hz => (hU z).2 (hZ z hz))
    (fun i => (hi i).2.1)
    (fun z hz y hy hzy => ⟨(hbuf z hz y ((hU y).1 hy) hzy).1,
      fun x hx => (hbuf z hz y ((hU y).1 hy) hzy).2 x ((hU x).1 hx)⟩)
    (fun u hu => ⟨(hL u ((hU u).1 hu)).1, (hL u ((hU u).1 hu)).2.1⟩) (fun i => (hi i).2.2)
  have hout : ∀ u ∉ P, ∀ w ∈ P, h w ≠ g₀ u := by
    intro u hu w hw he
    have h3 := (hL u hu).1 (k1 u ((hU u).2 hu))
    exact Finset.disjoint_left.1 (hmV _).2 h3 (Finset.mem_image.2 ⟨w, hw, he⟩)
  refine ⟨fun u => if u ∈ P then h u else g₀ u, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
    · simp only [if_pos hu, if_pos hv] at huv
      exact (hPP u hu v hv).1 huv
    · simp only [if_pos hu, if_neg hv] at huv
      exact absurd huv (hout v hv u hu)
    · simp only [if_neg hu, if_pos hv] at huv
      exact absurd huv.symm (hout u hu v hv)
    · simp only [if_neg hu, if_neg hv] at huv
      exact k2 u ((hU u).2 hu) v ((hU v).2 hv) huv
  · intro u v huv
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
    · simp only [if_pos hu, if_pos hv]
      exact (hPP u hu v hv).2 huv
    · simp only [if_pos hu, if_neg hv]
      exact (hL v hv).2.2 u hu huv _ (k1 v ((hU v).2 hv))
    · simp only [if_neg hu, if_pos hv]
      exact ((hL u hu).2.2 v hv huv.symm _ (k1 u ((hU u).2 hu))).symm
    · simp only [if_neg hu, if_neg hv]
      exact k3 u ((hU u).2 hu) v ((hU v).2 hv) huv

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
