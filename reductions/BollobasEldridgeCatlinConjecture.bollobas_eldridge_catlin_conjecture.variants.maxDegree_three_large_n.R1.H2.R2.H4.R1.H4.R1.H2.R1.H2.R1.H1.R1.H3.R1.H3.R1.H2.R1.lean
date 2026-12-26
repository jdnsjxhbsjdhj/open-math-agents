import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The three-class core is split into one general theorem and one structural step.

- H1 (blow-up lemma for guests of maximum degree three): a dense spanning embedding theorem. The
  tolerance does not depend on the number of clusters. The guest edges use regular pairs, a small
  buffer uses super-regular pairs only, and a few guest vertices have large target sets.
- H2 (structure of host and guest): the independent set, the placement of the few exceptional
  vertices, and an assignment of the other guest vertices to clusters of the host.

The file proves that the two parts give the three-class core.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-- Blow-up lemma with target sets for maximum degree three. The guest vertices in `U` go to the
clusters `V i` along `φ`. All edges use `ε`-uniform pairs `R` of density at least `d`; the pairs in
`R'` (at most two at each cluster) have minimum degree. The vertices of the buffer `Z` have their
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
      (∀ i, ∃ N : Finset (Fin r), N.card ≤ 2 ∧ ∀ j, R'.Adj i j → j ∈ N) →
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

/-- Structure of host and guest in the three-class core. The output is an independent set `I` with
`A.card` vertices, a set `P` of guest vertices with an explicit placement `h` that covers the
exceptional set `X`, and an assignment `φ` of the other guest vertices `U` to clusters `V i` of the
unused part of the host. The assignment has the properties that the blow-up lemma needs. The
equitable 4-coloring of the guest is not an input here: it exists by the Hajnal-Szemeredi theorem. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ α ζ d : ℝ, 0 < α ∧ 0 < ζ ∧ 0 < d ∧ ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → ∃ δ
 : ℝ, 0 < δ ∧ δ ≤ γ ∧ ∃ r₁ : ℕ, ∀ m₀ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F T : SimpleGraph (Fin n))
 [DecidableRel F.Adj] [DecidableRel T.Adj] (A X : Finset (Fin n)) (D : Fin n → Finset (Fin n)),
 F.maxDegree ≤ 3 → (1 / 4 - δ) * (n : ℝ) ≤ A.card → 4 * A.card ≤ n + 1 → (∀ v ∉ A, 3 * n ≤ 4 *
 (Finset.card {b | b ∉ A ∧ T.Adj v b} + A.card) + 1) → (∀ S : Finset (Fin n), (∀ v ∈ S, v ∉ A) → (1
 / 4 - γ) * (n : ℝ) ≤ S.card → γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
 (∀ x ∈ X, x ∉ A ∧ ((D x).card : ℝ) ≤ δ * n) → (X.card : ℝ) ≤ δ * n → ∃ (I P U Z : Finset (Fin n))
 (h : Fin n → Fin n) (r : ℕ) (φ : Fin n → Fin r) (V : Fin r → Finset (Fin n)) (R R' : SimpleGraph
 (Fin r)) (L : Fin n → Finset (Fin n)), I.card = A.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ (∀ u ∈
 P, u ∉ I ∧ h u ∉ A) ∧ (∀ u ∈ P, ∀ v ∈ P, (h u = h v → u = v) ∧ (F.Adj u v → T.Adj (h u) (h v))) ∧
 X ⊆ P.image h ∧ (∀ u ∈ P, h u ∈ X → ∀ i ∈ I, F.Adj u i → (∀ j ∈ I, F.Adj u j → i = j) ∧ ∀ v ≠ u,
 F.Adj i v → if v ∈ P then h v ∉ X ∪ D (h u) else Disjoint (L v) (D (h u))) ∧ r ≤ r₁ ∧ (∀ i, m₀ ≤
 (V i).card ∧ Disjoint (V i) (A ∪ P.image h)) ∧ (∀ i j, (V i).card ≤ 2 * (V j).card ∧ (i ≠ j →
 Disjoint (V i) (V j))) ∧ R' ≤ R ∧ (∀ i, ∃ N : Finset (Fin r), N.card ≤ 2 ∧ ∀ j, R'.Adj i j → j ∈
 N) ∧ (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧ (∀ i j,
 R'.Adj i j → ∀ a ∈ V i, d * (V j).card ≤ ((V j).filter (T.Adj a)).card) ∧ (∀ u, u ∈ U ↔ u ∉ I ∧ u
 ∉ P) ∧ Z ⊆ U ∧ (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ z ∈ Z, ∀ y ∈ U, F.Adj z y →
 R'.Adj (φ z) (φ y) ∧ ∀ x ∈ U, F.Adj y x → R'.Adj (φ y) (φ x)) ∧ (∀ u ∈ U, L u ⊆ V (φ u) ∧ ζ * (V
 (φ u)).card ≤ (L u).card ∧ ∀ w ∈ P, F.Adj w u → ∀ b ∈ L u, T.Adj (h w) b) ∧ ∀ i, (U.filter (φ · =
 i)).card = (V i).card ∧ α * (V i).card ≤ (Z.filter (φ · = i)).card ∧ (U.filter fun u => φ u = i ∧
 L u ≠ V i).card ≤ ρ * (V i).card

/-- The three partial maps give one injective map with the required properties. -/
theorem glue {n : ℕ} (F T : SimpleGraph (Fin n)) (A X I P : Finset (Fin n))
    (D L : Fin n → Finset (Fin n)) (h g₀ : Fin n → Fin n)
    (hIA : I.card = A.card) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v)
    (hP : ∀ u ∈ P, u ∉ I ∧ h u ∉ A) (hinj : ∀ u ∈ P, ∀ v ∈ P, h u = h v → u = v)
    (hPE : ∀ u ∈ P, ∀ v ∈ P, F.Adj u v → T.Adj (h u) (h v))
    (hXA : ∀ x ∈ X, x ∉ A) (hXP : ∀ x ∈ X, ∃ u ∈ P, h u = x)
    (hX : ∀ u ∈ P, h u ∈ X → (∀ i ∈ I, ∀ j ∈ I, F.Adj u i → F.Adj u j → i = j) ∧
      ∀ i ∈ I, F.Adj u i → ∀ v, F.Adj i v → v ≠ u →
        (v ∈ P → h v ∉ X ∧ h v ∉ D (h u)) ∧ (v ∉ P → ∀ b ∈ L v, b ∉ D (h u)))
    (g1 : ∀ u, u ∉ I → u ∉ P → g₀ u ∈ L u)
    (g2 : ∀ u, u ∉ I → u ∉ P → g₀ u ∉ A ∧ ∀ w ∈ P, h w ≠ g₀ u)
    (g3 : ∀ u v, u ∉ I → u ∉ P → v ∉ I → v ∉ P → g₀ u = g₀ v → u = v)
    (g4 : ∀ u v, u ∉ I → u ∉ P → v ∉ I → v ∉ P → F.Adj u v → T.Adj (g₀ u) (g₀ v))
    (g5 : ∀ u, u ∉ I → u ∉ P → ∀ w ∈ P, F.Adj w u → T.Adj (h w) (g₀ u)) :
    ∃ g : Fin n → Fin n, Function.Injective g ∧ (∀ u, u ∈ I ↔ g u ∈ A) ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → T.Adj (g u) (g v)) ∧
      (∀ u, g u ∈ X → (∀ i ∈ I, ∀ j ∈ I, F.Adj u i → F.Adj u j → i = j) ∧
        ∀ i ∈ I, F.Adj u i → ∀ v, F.Adj i v → v ≠ u → g v ∉ X ∧ g v ∉ D (g u)) := by
  classical
  let e : I ≃ A := Finset.equivOfCardEq hIA
  let g : Fin n → Fin n := fun u =>
    if hu : u ∈ I then (e ⟨u, hu⟩ : Fin n) else if u ∈ P then h u else g₀ u
  have gI : ∀ u (hu : u ∈ I), g u = e ⟨u, hu⟩ := fun u hu => dif_pos hu
  have gP : ∀ u, u ∈ P → g u = h u := fun u hu => by
    simp only [g]
    rw [dif_neg (hP u hu).1, if_pos hu]
  have gU : ∀ u, u ∉ I → u ∉ P → g u = g₀ u := fun u hu hu' => by
    simp only [g]
    rw [dif_neg hu, if_neg hu']
  have gA : ∀ u, u ∈ I ↔ g u ∈ A := by
    intro u
    constructor
    · intro hu
      rw [gI u hu]
      exact (e ⟨u, hu⟩).2
    · intro hu
      by_contra hu1
      by_cases hu2 : u ∈ P
      · rw [gP u hu2] at hu
        exact (hP u hu2).2 hu
      · rw [gU u hu1 hu2] at hu
        exact (g2 u hu1 hu2).1 hu
  have gX : ∀ u, g u ∈ X → u ∈ P := by
    intro u hu
    by_contra hu2
    by_cases hu1 : u ∈ I
    · exact hXA _ hu ((gA u).1 hu1)
    · obtain ⟨w, hw, hwu⟩ := hXP _ hu
      rw [gU u hu1 hu2] at hwu
      exact (g2 u hu1 hu2).2 w hw hwu
  refine ⟨g, ?_, gA, ?_, ?_⟩
  · intro u v huv
    by_cases hu1 : u ∈ I
    · have hv1 : v ∈ I := (gA v).2 (huv ▸ (gA u).1 hu1)
      rw [gI u hu1, gI v hv1] at huv
      have := e.injective (Subtype.ext huv)
      exact congrArg Subtype.val this
    · have hv1 : v ∉ I := fun hv => hu1 ((gA u).2 (huv ▸ (gA v).1 hv))
      by_cases hu2 : u ∈ P <;> by_cases hv2 : v ∈ P
      · rw [gP u hu2, gP v hv2] at huv
        exact hinj u hu2 v hv2 huv
      · rw [gP u hu2, gU v hv1 hv2] at huv
        exact absurd huv ((g2 v hv1 hv2).2 u hu2)
      · rw [gU u hu1 hu2, gP v hv2] at huv
        exact absurd huv.symm ((g2 u hu1 hu2).2 v hv2)
      · rw [gU u hu1 hu2, gU v hv1 hv2] at huv
        exact g3 u v hu1 hu2 hv1 hv2 huv
  · intro u v hu1 hv1 huv
    by_cases hu2 : u ∈ P <;> by_cases hv2 : v ∈ P
    · rw [gP u hu2, gP v hv2]
      exact hPE u hu2 v hv2 huv
    · rw [gP u hu2, gU v hv1 hv2]
      exact g5 v hv1 hv2 u hu2 huv
    · rw [gU u hu1 hu2, gP v hv2]
      exact (g5 u hu1 hu2 v hv2 huv.symm).symm
    · rw [gU u hu1 hu2, gU v hv1 hv2]
      exact g4 u v hu1 hu2 hv1 hv2 huv
  · intro u hu
    have hu2 := gX u hu
    have hgu := gP u hu2
    rw [hgu] at hu ⊢
    obtain ⟨h1, h2⟩ := hX u hu2 hu
    refine ⟨h1, fun i hi hui v hiv hvu => ?_⟩
    have hv1 : v ∉ I := fun hv => hI i hi v hv hiv
    obtain ⟨h3, h4⟩ := h2 i hi hui v hiv hvu
    by_cases hv2 : v ∈ P
    · rw [gP v hv2]
      exact h3 hv2
    · refine ⟨fun hx => hv2 (gX v hx), ?_⟩
      rw [gU v hv1 hv2]
      exact h4 hv2 _ (g1 v hv1 hv2)

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  classical
  intro h1 h2 γ hγ hγ'
  obtain ⟨α, ζ, d, hα, hζ, hd, h2⟩ := h2 γ hγ hγ'
  obtain ⟨ε, ρ, hε, hρ, h1⟩ := h1 α ζ d hα hζ hd
  obtain ⟨δ, hδ, hδγ, r₁, h2⟩ := h2 ε ρ hε hρ
  obtain ⟨m₀, h1⟩ := h1 r₁
  obtain ⟨n₀, h2⟩ := h2 m₀
  refine ⟨δ, hδ, hδγ, n₀, ?_⟩
  intro n hn F T _ _ c A X D hF _ _ hA1 hA2 hT hS hXA hXc hD
  obtain ⟨I, P, U, Z, h, r, φ, V, R, R', L, hIA, hI, hP, hPP, hXP, hX, hr, hmV, hVV,
    hRR, hR2, hreg, hsup, hU, hZ, hhom, hbuf, hL, hi⟩ :=
    h2 n hn F T A X D hF hA1 hA2 hT hS (fun x hx => ⟨hXA x hx, hD x hx⟩) hXc
  obtain ⟨g₀, k1, k2, k3⟩ := h1 n r hr F T U Z φ V R R' L
    hF (fun i => (hmV i).1) (fun i j => (hVV i j).1) (fun i j => (hVV i j).2)
    (fun i => (hi i).1) hhom (fun i j hij => hRR hij) hR2 hreg hsup (fun z hz => hZ hz)
    (fun i => (hi i).2.1) hbuf (fun u hu => ⟨(hL u hu).1, (hL u hu).2.1⟩) (fun i => (hi i).2.2)
  have hV : ∀ i, ∀ b ∈ V i, b ∉ A ∧ ∀ w ∈ P, h w ≠ b := by
    intro i b hb
    have h3 := Finset.disjoint_left.1 (hmV i).2 hb
    refine ⟨fun h4 => h3 (Finset.mem_union_left _ h4), fun w hw hwb => h3 ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, hwb⟩)
  obtain ⟨g, q1, q2, q3, q4⟩ := glue F T A X I P D L h g₀ hIA hI hP
    (fun u hu v hv => (hPP u hu v hv).1) (fun u hu v hv => (hPP u hu v hv).2) hXA
    (fun x hx => Finset.mem_image.1 (hXP hx))
    (by
      intro u hu hux
      refine ⟨fun i hi' j hj hui huj => (hX u hu hux i hi' hui).1 j hj huj, ?_⟩
      intro i hi' hui v hiv hvu
      have h3 := (hX u hu hux i hi' hui).2 v hvu hiv
      refine ⟨fun hv => ?_, fun hv b hb => ?_⟩
      · rw [if_pos hv, Finset.mem_union, not_or] at h3
        exact h3
      · rw [if_neg hv] at h3
        exact Finset.disjoint_left.1 h3 hb)
    (fun u a b => k1 u ((hU u).2 ⟨a, b⟩))
    (fun u a b => hV (φ u) _ ((hL u ((hU u).2 ⟨a, b⟩)).1 (k1 u ((hU u).2 ⟨a, b⟩))))
    (fun u v a b a' b' => k2 u ((hU u).2 ⟨a, b⟩) v ((hU v).2 ⟨a', b'⟩))
    (fun u v a b a' b' => k3 u ((hU u).2 ⟨a, b⟩) v ((hU v).2 ⟨a', b'⟩))
    (fun u a b w hw hwu => (hL u ((hU u).2 ⟨a, b⟩)).2.2 w hw hwu _ (k1 u ((hU u).2 ⟨a, b⟩)))
  exact ⟨I, g, q1, hI, q2, q3, q4⟩

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
