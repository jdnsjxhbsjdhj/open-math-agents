import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1

private def closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  insert x (F.neighborFinset x)

private def ball {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  (closed F x).biUnion fun y => (closed F y).biUnion (closed F)

private def InCliqueComponent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : Prop :=
  (closed F x).card = 4 ∧
    ∀ u ∈ closed F x, ∀ v ∈ closed F x, u ≠ v → F.Adj u v

private noncomputable def outside {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ¬ InCliqueComponent F x

private def Separated {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ ball F x

private def CliqueComponents {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] : Prop :=
  ∀ x ∉ outside F, ∀ y ∈ closed F x, y ∉ outside F ∧ closed F y = closed F x

/-- The vertices outside the clique components have a separated set of centers
whose radius-three balls cover them. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F.maxDegree ≤ 3 →
    CliqueComponents F ∧
      ∃ S : Finset (Fin n), S ⊆ outside F ∧ Separated F S ∧
        (outside F).card ≤ 64 * S.card

private def EmbeddingCase (ε δ η : ℝ) (l : ℕ) (m₀ : ℕ → ℕ)
    (guestCase : ∀ n : ℕ, ∀ F : SimpleGraph (Fin n), [DecidableRel F.Adj] → Prop) : Prop :=
  let d := ε / 32
  ∀ (n r m : ℕ) (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (c : Fin n → Fin 4) (V : Fin r → Finset (Fin n)) (Q : SimpleGraph (Fin r)),
    l ≤ r → m₀ r ≤ m → F.maxDegree = 3 →
    (∀ u v, F.Adj u v → c u ≠ c v) →
    (∀ u v, c u ≠ c v → F.degree u < 3 → F.degree v < 3 → F.Adj u v) →
    (∀ i j : Fin 4,
      (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1) →
    (∀ v, 3 * n ≤ 4 * H.degree v + 1) →
    (∃ v, 6 * H.degree v + 6 ≤ 5 * n) →
    Pairwise (fun i j => Disjoint (V i) (V j)) → (∀ i, (V i).card = m) →
    (1 - δ) * (n : ℝ) ≤ (r : ℝ) * (m : ℝ) →
    (∀ i j, Q.Adj i j → H.IsUniform η (V i) (V j) ∧
      d ≤ (H.edgeDensity (V i) (V j) : ℝ)) →
    (∀ i, ∃ N : Finset (Fin r), (∀ j ∈ N, Q.Adj i j) ∧
      (3 / 4 - 2 * d - δ) * (r : ℝ) ≤ (N.card : ℝ)) →
    (∀ I : Finset (Fin r), (∀ i ∈ I, ∀ j ∈ I, ¬ Q.Adj i j) →
      (I.card : ℝ) < (1 / 4 - ε / 4) * (r : ℝ)) →
    (∀ x, ∃ J : Finset (Fin r), (3 / 4 - 2 * δ - d) * (r : ℝ) ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, d * (m : ℝ) ≤ (((V i).filter (H.Adj x)).card : ℝ)) →
    guestCase n F →
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v)

/-- The guest has a positive proportion of separated centers outside its
clique components. -/
def H2 : Prop :=
  ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 8 → 0 < ρ → ρ ≤ 1 / 64 →
    ∃ (δ η : ℝ) (l : ℕ) (m₀ : ℕ → ℕ),
      0 < δ ∧ δ ≤ ε / 16 ∧ 0 < η ∧ 1 ≤ l ∧
      EmbeddingCase ε δ η l m₀ (fun n F _ =>
        ∃ S : Finset (Fin n), S ⊆ outside F ∧ Separated F S ∧
          ρ * (n : ℝ) ≤ (S.card : ℝ))

/-- The guest consists of clique components and a small graph on the
remaining vertices. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    ∃ (ρ δ η : ℝ) (l : ℕ) (m₀ : ℕ → ℕ),
      0 < ρ ∧ ρ ≤ 1 / 64 ∧ 0 < δ ∧ δ ≤ ε / 16 ∧ 0 < η ∧ 1 ≤ l ∧
      EmbeddingCase ε δ η l m₀ (fun n F _ =>
        CliqueComponents F ∧ ((outside F).card : ℝ) ≤ 64 * ρ * (n : ℝ))

private lemma weakenEmbeddingCase {ε δ η δ' η' : ℝ} {l l' : ℕ} {m₀ m₀' : ℕ → ℕ}
    {guestCase : ∀ n : ℕ, ∀ F : SimpleGraph (Fin n), [DecidableRel F.Adj] → Prop}
    (hδ : δ' ≤ δ) (hη : η' ≤ η) (hl : l ≤ l') (hm₀ : ∀ r, m₀ r ≤ m₀' r)
    (h : EmbeddingCase ε δ η l m₀ guestCase) :
    EmbeddingCase ε δ' η' l' m₀' guestCase := by
  intro n r m F H _ _ c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov hreg hQ hα hJ hg
  apply h n r m F H c V Q (hl.trans hr) ((hm₀ r).trans hm) hF hc hsat hceq
    hdeg hnd hdis hsize _ _ _ hα _ hg
  · exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcov
  · intro i j hij
    obtain ⟨hu, hd⟩ := hreg i j hij
    exact ⟨hu.mono hη, hd⟩
  · intro i
    obtain ⟨N, hN, hcard⟩ := hQ i
    exact ⟨N, hN, (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)).trans hcard⟩
  · intro x
    obtain ⟨J, hcard, hlink⟩ := hJ x
    exact ⟨J, (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)).trans hcard, hlink⟩

theorem main : H1 → H2 → H3 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1.H4 := by
  intro h1 h2 h3 ε he hemax
  obtain ⟨ρ, δ₃, η₃, l₃, m₃, hρ, hρmax, hδ₃, hδ₃max, hη₃, hl₃, embed₃⟩ :=
    h3 ε he hemax
  obtain ⟨δ₂, η₂, l₂, m₂, hδ₂, hδ₂max, hη₂, hl₂, embed₂⟩ := h2 ε ρ he hemax hρ hρmax
  have e₂ := weakenEmbeddingCase (min_le_left δ₂ δ₃) (min_le_left η₂ η₃)
    (le_max_left l₂ l₃) (fun r => le_max_left (m₂ r) (m₃ r)) embed₂
  have e₃ := weakenEmbeddingCase (min_le_right δ₂ δ₃) (min_le_right η₂ η₃)
    (le_max_right l₂ l₃) (fun r => le_max_right (m₂ r) (m₃ r)) embed₃
  refine ⟨ε / 32, min δ₂ δ₃, min η₂ η₃, max l₂ l₃, by positivity, le_rfl,
    lt_min hδ₂ hδ₃, (min_le_left _ _).trans hδ₂max, lt_min hη₂ hη₃,
    hl₂.trans (le_max_left _ _), fun r => max (m₂ r) (m₃ r), ?_⟩
  intro n r m F H _ _ c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov hreg hQ hα hJ
  obtain ⟨hcomponents, S, hS, hsep, hcard⟩ := h1 n F hF.le
  by_cases hρS : ρ * (n : ℝ) ≤ (S.card : ℝ)
  · exact e₂ n r m F H c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov
      hreg hQ hα hJ ⟨S, hS, hsep, hρS⟩
  · have hcast : ((outside F).card : ℝ) ≤ 64 * (S.card : ℝ) := by exact_mod_cast hcard
    have hsmall : ((outside F).card : ℝ) ≤ 64 * ρ * (n : ℝ) := by
      linarith only [hcast, not_le.mp hρS]
    exact e₃ n r m F H c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov
      hreg hQ hα hJ ⟨hcomponents, hsmall⟩

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1
