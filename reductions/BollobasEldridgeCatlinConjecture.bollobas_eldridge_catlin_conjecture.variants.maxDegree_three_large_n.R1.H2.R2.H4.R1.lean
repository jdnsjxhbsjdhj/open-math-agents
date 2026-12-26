import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2
import Mathlib

/-! Reduce the spanning embedding to the case of equal clusters with a reduced minimum degree bound. -/

-- Credit: @bigdegenenergy

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1

private theorem embedding_of_sauer_spencer {n : ℕ} (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj]
    (hs : 2 * F.maxDegree * Hᶜ.maxDegree < n) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
  obtain ⟨σ, hσ⟩ :=
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1.sauer_spencer_from_scratch
      F Hᶜ (by simpa only [Fintype.card_fin] using hs)
  refine ⟨σ, σ.injective, fun u v huv => ?_⟩
  by_contra hnot
  have hne : σ u ≠ σ v := fun h => F.ne_of_adj huv (σ.injective h)
  exact hσ u v huv ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hnot⟩)

private theorem elementary_cases {n : ℕ} (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : F.maxDegree ≤ 3) (hH : ∀ v, 3 * n ≤ 4 * H.degree v + 1)
    (heasy : F.maxDegree ≤ 2 ∨ ∀ v, 5 * n < 6 * H.degree v + 6) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨id, Function.injective_id, fun u => Fin.elim0 u⟩
  have hsum (v : Fin n) := OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2.deg_add_compl_deg H v
  apply embedding_of_sauer_spencer
  rcases heasy with hsmall | hdense
  · have hmax := Hᶜ.maxDegree_le_of_forall_degree_le ((n - 1) / 4) (fun v => by
      have hv := hH v
      have hcv := hsum v
      omega)
    rw [Nat.mul_assoc]
    have hprod := Nat.mul_le_mul_right Hᶜ.maxDegree hsmall
    omega
  · have hmax := Hᶜ.maxDegree_le_of_forall_degree_le ((n - 1) / 6) (fun v => by
      have hv := hdense v
      have hcv := hsum v
      omega)
    rw [Nat.mul_assoc]
    have hprod := Nat.mul_le_mul_right Hᶜ.maxDegree hF
    omega

/-- Drop the clusters outside the high-degree core. Trim one vertex from
each larger retained cluster. The resulting regular pairs keep a density
margin and the retained reduced graph keeps an independence margin. -/
def H1 : Prop :=
  ∀ (ε d δ η : ℝ) (n t : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin t → Finset (Fin n)) (R : SimpleGraph (Fin t)) (U : Finset (Fin t)),
    0 < ε → ε ≤ 1 / 8 → 0 < d → d ≤ ε / 32 → 0 < δ → δ ≤ ε / 16 →
    0 < η → 1 ≤ t → 1 ≤ n / t → 4 ≤ δ * ((n / t : ℕ) : ℝ) →
    Pairwise (fun i j => Disjoint (P i) (P j)) →
    (∀ i, n / t ≤ (P i).card ∧ (P i).card ≤ n / t + 1) →
    (∀ i j, R.Adj i j →
      H.IsUniform (min (d / 2) (η / 2)) (P i) (P j) ∧
        2 * d ≤ (H.edgeDensity (P i) (P j) : ℝ)) →
    (1 - δ / 4) * (t : ℝ) ≤ (U.card : ℝ) →
    (∀ i ∈ U, ∃ N : Finset (Fin t),
      (∀ j ∈ N, R.Adj i j) ∧
        (3 / 4 - 2 * d - δ / 4) * (t : ℝ) ≤ (N.card : ℝ)) →
    (∀ I : Finset (Fin t),
      (∀ i ∈ I, ∀ j ∈ I, ¬ R.Adj i j) →
        (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ)) →
    ∃ (r : ℕ) (V : Fin r → Finset (Fin n)) (Q : SimpleGraph (Fin r)),
      t ≤ 2 * r ∧ r ≤ t ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, (V i).card = n / t) ∧ (1 - δ) * (n : ℝ) ≤ (r : ℝ) * ((n / t : ℕ) : ℝ) ∧
      (∀ i j, Q.Adj i j → H.IsUniform η (V i) (V j) ∧
        d ≤ (H.edgeDensity (V i) (V j) : ℝ)) ∧
      (∀ i, ∃ N : Finset (Fin r), (∀ j ∈ N, Q.Adj i j) ∧
        (3 / 4 - 2 * d - δ) * (r : ℝ) ≤ (N.card : ℝ)) ∧
      (∀ I : Finset (Fin r), (∀ i ∈ I, ∀ j ∈ I, ¬ Q.Adj i j) →
        (I.card : ℝ) < (1 / 4 - ε / 4) * (r : ℝ))

/-- The exact host degree bound and the coverage estimate imply the
cluster-neighborhood bound used to place uncovered vertices. -/
def H2 : Prop :=
  ∀ (d δ : ℝ) (n r m : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (V : Fin r → Finset (Fin n)),
    0 ≤ d → 0 < δ → δ ≤ 1 / 8 → 1 ≤ r → 1 ≤ m → 4 ≤ δ * (m : ℝ) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ i, (V i).card = m) →
    (1 - δ) * (n : ℝ) ≤ (r : ℝ) * (m : ℝ) →
    (∀ v, 3 * n ≤ 4 * H.degree v + 1) →
    ∀ x, ∃ J : Finset (Fin r), (3 / 4 - 2 * δ - d) * (r : ℝ) ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, d * (m : ℝ) ≤ (((V i).filter (H.Adj x)).card : ℝ)

/-- Add edges to the guest while keeping its coloring and degree bound.
After saturation, two vertices below degree three in distinct color
classes are always adjacent. -/
def H3 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (c : Fin n → Fin 4), F.maxDegree = 3 →
    (∀ u v, F.Adj u v → c u ≠ c v) →
    ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      letI := inst
      F ≤ G ∧ G.maxDegree = 3 ∧ (∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∀ u v, c u ≠ c v → G.degree u < 3 → G.degree v < 3 → G.Adj u v)

/-- Embed using equal-sized regular clusters with a minimum degree bound on
the whole reduced graph. The uncovered host vertices still have to be used
by the spanning embedding. -/
def H4 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 8 →
    ∃ (d δ η : ℝ) (l : ℕ),
      0 < d ∧ d ≤ ε / 32 ∧ 0 < δ ∧ δ ≤ ε / 16 ∧ 0 < η ∧ 1 ≤ l ∧
      ∃ m₀ : ℕ → ℕ,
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
          ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v)

theorem main : H1 → H2 → H3 → H4 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2.H4 := by
  intro trim links saturate embed ε he hemax
  obtain ⟨d, δ, η, l, hd, hdmax, hδ, hδmax, hη, hl, m₀, hm₀⟩ := embed ε he hemax
  obtain ⟨k, hk⟩ := exists_nat_ge (4 / δ)
  refine ⟨2 * d, δ / 4, min (d / 2) (η / 2), 2 * l,
    by linarith, by linarith, by positivity, by linarith, lt_min (by positivity) (by positivity),
    by omega, fun t => max 1 (max k ((Finset.range (t + 1)).sup m₀)), ?_⟩
  intro n t F H _ _ c P R U hlt hm hF hc hceq hH hP _ hcard hreg hU hdeg hind
  by_cases hsmall : F.maxDegree ≤ 2
  · exact elementary_cases F H hF hH (Or.inl hsmall)
  by_cases hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6
  · exact elementary_cases F H hF hH (Or.inr hdense)
  have hthreshold : ∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n := by
    simpa only [not_forall, not_lt] using hdense
  have hFexact : F.maxDegree = 3 := by omega
  have hmpos : 1 ≤ n / t := (le_max_left _ _).trans hm
  have hkm : k ≤ n / t := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hkmR : (k : ℝ) ≤ ((n / t : ℕ) : ℝ) := by exact_mod_cast hkm
  have hlarge : 4 ≤ δ * ((n / t : ℕ) : ℝ) := by
    have hh := (div_le_iff₀ hδ).mp (hk.trans hkmR)
    simpa [mul_comm] using hh
  obtain ⟨r, V, Q, hr, hrt, hdis, hsize, hcover, hregular, hdegree, hα⟩ :=
    trim ε d δ η n t H P R U he hemax hd hdmax hδ hδmax hη (by omega) hmpos hlarge
      hP hcard hreg hU hdeg hind
  have hmlarge : m₀ r ≤ n / t := by
    have hmem : r ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.le_sup (f := m₀) hmem).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hrpos : 1 ≤ r := by omega
  have hlinks := links d δ n r (n / t) H V hd.le hδ (by linarith) hrpos hmpos hlarge
    hdis hsize hcover hH
  obtain ⟨G, inst, hFG, hG, hGc, hGsat⟩ := saturate n F c hFexact hc
  obtain ⟨f, hf, hAdj⟩ := @hm₀ n r (n / t) G H inst _ c V Q (by omega) hmlarge
    hG hGc hGsat hceq hH hthreshold hdis hsize hcover hregular hdegree hα hlinks
  exact ⟨f, hf, fun u v huv => hAdj u v (hFG huv)⟩

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1
