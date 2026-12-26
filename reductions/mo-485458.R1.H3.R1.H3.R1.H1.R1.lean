import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped BigOperators ENNReal Classical

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1

open OMA.S_mo_485458

theorem upward_cylinder {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (G : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici G) = (p : ℝ) ^ G.edgeSet.ncard := by
  classical
  let U : Set (Sym2 (Fin n)) := Sym2.diagSetᶜ
  have hE : G.edgeSet ⊆ U := G.edgeSet_subset_compl_diagSet
  have himage : SimpleGraph.edgeSet '' Set.Ici G =
      {S ∈ Set.Ici G.edgeSet | S ⊆ U} := by
    ext S
    constructor
    · rintro ⟨H, hHG, rfl⟩
      exact ⟨SimpleGraph.edgeSet_mono hHG, H.edgeSet_subset_compl_diagSet⟩
    · rintro ⟨hS, hU⟩
      refine ⟨SimpleGraph.fromEdgeSet S, ?_, ?_⟩
      · exact (SimpleGraph.le_fromEdgeSet_iff G S).mpr hS
      · rw [SimpleGraph.edgeSet_fromEdgeSet]
        ext e
        exact ⟨And.left, fun he => ⟨he, hU he⟩⟩
  let t := G.edgeSet.toFinite.toFinset
  have ht : (↑t : Set (Sym2 (Fin n))) = G.edgeSet := Set.Finite.coe_toFinset _
  have hrect : (fun q : Sym2 (Fin n) → Prop => {i | q i}) ⁻¹' Set.Ici G.edgeSet =
      (↑t : Set (Sym2 (Fin n))).pi (fun _ => ({True} : Set Prop)) := by
    ext q
    simp [Set.subset_def, ht]
  -- Only coordinates required by the fixed graph contribute a factor of p.
  let ν (i : Sym2 (Fin n)) : Measure Prop :=
    toNNReal p • Measure.dirac (i ∈ U) + toNNReal (σ p) • Measure.dirac False
  let (i : Sym2 (Fin n)) : IsProbabilityMeasure (ν i) := ⟨by
    simp [ν]⟩
  rw [measureReal_def, SimpleGraph.binomialRandom_apply' p, himage,
    ← setBernoulli_apply_eq_apply_subsets U p, setBernoulli_apply', hrect]
  change ((Measure.infinitePi ν) ((↑t : Set (Sym2 (Fin n))).pi fun _ => {True})).toReal = _
  rw [Measure.infinitePi_pi (μ := ν) (s := t) (fun _ _ => MeasurableSet.of_discrete)]
  have hfactor (i : Sym2 (Fin n)) (hi : i ∈ t) :
      (toNNReal p • Measure.dirac (i ∈ U) + toNNReal (σ p) • Measure.dirac False)
        ({True} : Set Prop) = (toNNReal p : ℝ≥0∞) := by
    have hiU : i ∈ U := hE (by rw [← ht]; exact hi)
    simp [hiU]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_const, ENNReal.toReal_pow]
  have htCard : t.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, ht]
  rw [htCard]
  rfl


theorem mapped_edges {a n : ℕ} (F : SimpleGraph (Fin a)) (f : Fin a ↪ Fin n) :
    (F.map f).edgeSet.ncard = F.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

/-- Vertex permutations preserve the two cylinder masses. -/
def H1 : Prop :=
  ∀ (n d K : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (F : Σ k : Fin (K + 1), SimpleGraph (Fin k.val))
    (f g : Fin F.1.val ↪ Fin n),
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let C := fun j : Fin F.1.val ↪ Fin n => Set.Ici (F.2.map j)
    let S := {G : SimpleGraph (Fin n) | ¬ GenericallyUniversallyRigid G d}
    μ.real (C f) = μ.real (C g) ∧ μ.real (C f ∩ S) = μ.real (C g ∩ S)

/-- Copy counts concentrate when all edge-containing subpatterns have large mean. -/
def H2 : Prop :=
  ∀ (K : ℕ) (ε : ℝ), 0 < ε →
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ p : Set.Icc (0 : ℝ) 1,
        let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
        let μ := SimpleGraph.binomialRandom (Fin n) p
        let C := fun (J : P) (f : Fin J.1.val ↪ Fin n) => Set.Ici (J.2.map f)
        let W := fun J : P => ∑ f, μ.real (C J f ∩ Set.univ)
        ∀ F : P, (∃ u v, F.2.Adj u v) →
          (∀ J : P, (∃ u v, J.2.Adj u v) →
            (∃ f : Fin J.1.val ↪ Fin F.1.val, J.2.map f ≤ F.2) → B ≤ W J) →
          (∑ f, ∑ g, μ.real (C F f ∩ C F g)) - (W F) ^ 2 ≤ (ε * W F) ^ 2

/-- Critical planting for a pattern with a dense subpattern of bounded mean. -/
def H3 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ) (r B : ℝ), 0 < r → r ≤ B →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
        Real.log (n : ℝ) / (2 * (n : ℝ)) < (p : ℝ) →
        (n : ℝ) ^ (-1 + 1 / (2 * ((K + 2 : ℕ) : ℝ))) < (p : ℝ) →
        (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) →
        δ ≤ (rigidityProbability n d p).toReal →
        (rigidityProbability n d p).toReal ≤ 1 - δ →
        let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
        let μ := SimpleGraph.binomialRandom (Fin n) p
        let C := fun (J : P) (f : Fin J.1.val ↪ Fin n) => Set.Ici (J.2.map f)
        let W := fun J : P => ∑ f, μ.real (C J f ∩ Set.univ)
        let sub := fun (J F : P) => (∃ u v, J.2.Adj u v) ∧
          ∃ f : Fin J.1.val ↪ Fin F.1.val, J.2.map f ≤ F.2
        let S := {G : SimpleGraph (Fin n) | ¬ GenericallyUniversallyRigid G d}
        ∀ F : P, (∃ u v, F.2.Adj u v) →
          (∀ J : P, sub J F → r < W J) →
          (∃ J : P, sub J F ∧ J.1.val < J.2.edgeSet.ncard ∧ W J < B) →
          μ.real (⋃ f, C F f) ≤ r ∨ c * W F ≤ ∑ f, μ.real (C F f ∩ S)

/-- A variance bound controls the change in probability under copy weighting. -/
def H4 : Prop :=
  ∀ (n K : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (F : Σ k : Fin (K + 1), SimpleGraph (Fin k.val)) (ε : ℝ), 0 < ε →
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let C := fun f : Fin F.1.val ↪ Fin n => Set.Ici (F.2.map f)
    let W := ∑ f, μ.real (C f ∩ Set.univ)
    (∑ f, ∑ g, μ.real (C f ∩ C g)) - W ^ 2 ≤ (ε * W) ^ 2 →
    ∀ S : Set (SimpleGraph (Fin n)), (μ.real S - ε) * W ≤ ∑ f, μ.real (C f ∩ S)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1.H1 := by
  classical
  let Pattern (K : ℕ) := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)

  let Placement {K : ℕ} (F : Pattern K) (n : ℕ) := Fin F.1.val ↪ Fin n

  let cylinder {K n : ℕ} (F : Pattern K) (f : Placement F n) :
      Set (SimpleGraph (Fin n)) := Set.Ici (F.2.map f)

  let occurs {K n : ℕ} (F : Pattern K) : Set (SimpleGraph (Fin n)) :=
    ⋃ f : Placement F n, cylinder F f

  let Subpattern {K : ℕ} (J F : Pattern K) : Prop :=
    (∃ u v, J.2.Adj u v) ∧ ∃ f : Placement J F.1.val, J.2.map f ≤ F.2

  let countIn {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K)
      (S : Set (SimpleGraph (Fin n))) : ℝ :=
    ∑ f : Placement F n, (SimpleGraph.binomialRandom (Fin n) p).real (cylinder F f ∩ S)

  let meanCount {K : ℕ} (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) : ℝ :=
    countIn p F (Set.univ : Set (SimpleGraph (Fin n)))

  let secondMoment {K : ℕ} (n : ℕ) (p : Set.Icc (0 : ℝ) 1)
      (F : Pattern K) : ℝ :=
    ∑ f : Placement F n, ∑ g : Placement F n,
      (SimpleGraph.binomialRandom (Fin n) p).real (cylinder F f ∩ cylinder F g)

  let failure (n d : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ¬ GenericallyUniversallyRigid G d}

  have mean_formula {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) :
      meanCount n p F = (n.descFactorial F.1.val : ℝ) * (p : ℝ) ^ F.2.edgeSet.ncard := by
    classical
    have hf (f : Placement F n) :
        (SimpleGraph.binomialRandom (Fin n) p).real (cylinder F f) = (p : ℝ) ^ F.2.edgeSet.ncard := by
      change (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (F.2.map f)) = _
      rw [upward_cylinder, mapped_edges F.2 f]
    simp only [meanCount, countIn, Set.inter_univ, hf, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Placement, Fintype.card_embedding_eq, Fintype.card_fin]

  have sparse_mean_ge {K n : ℕ} (J : Pattern K) (p : Set.Icc (0 : ℝ) 1)
      (hK : 2 * K ≤ n) (he : ∃ u v, J.2.Adj u v)
      (hsparse : J.2.edgeSet.ncard ≤ J.1.val) {B : ℝ}
      (hscale : 2 * max B 1 ≤ (n : ℝ) * (p : ℝ)) :
      B ≤ meanCount n p J := by
    let k := J.1.val
    have hk : k ≤ K := Nat.lt_succ_iff.mp J.1.isLt
    have hkpos : k ≠ 0 := by
      obtain ⟨u, _, _⟩ := he
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt)
    have hbase : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n + 1 - k) := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hfall : ((n : ℝ) / 2) ^ k ≤ (n.descFactorial k : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hbase _).trans (by exact_mod_cast n.pow_sub_le_descFactorial k)
    rw [mean_formula]
    change B ≤ (n.descFactorial k : ℝ) * (p : ℝ) ^ J.2.edgeSet.ncard
    have hhalf : max B 1 ≤ ((n : ℝ) / 2) * (p : ℝ) := by linarith
    calc
      B ≤ ((n : ℝ) / 2) * (p : ℝ) := (le_max_left _ _).trans hhalf
      _ ≤ (((n : ℝ) / 2) * (p : ℝ)) ^ k := le_self_pow₀ ((le_max_right _ _).trans hhalf) hkpos
      _ = ((n : ℝ) / 2) ^ k * (p : ℝ) ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul hfall (pow_le_pow_of_le_one p.2.1 p.2.2 hsparse) (pow_nonneg p.2.1 _)
        (by positivity)

  have occurs_le_mean {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) :
      (SimpleGraph.binomialRandom (Fin n) p).real (occurs F) ≤ meanCount n p F := by
    classical
    simpa [occurs, meanCount, countIn] using
      (measureReal_iUnion_fintype_le (μ := SimpleGraph.binomialRandom (Fin n) p) (cylinder F))

  have occurs_mono {K n : ℕ} {J F : Pattern K} (h : Subpattern J F) :
      (occurs F : Set (SimpleGraph (Fin n))) ⊆ occurs J := by
    obtain ⟨_, g, hg⟩ := h
    intro G hG
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hG
    refine Set.mem_iUnion.mpr ⟨g.trans f, ?_⟩
    change J.2.map (g.trans f) ≤ G
    rw [show (J.2.map (g.trans f)) = (J.2.map g).map f from
      (J.2.map_map g f).symm]
    exact (SimpleGraph.map_monotone f hg).trans hf

  have nonneg_mean {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) :
      0 ≤ meanCount n p F := by
    classical
    exact Finset.sum_nonneg fun _ _ => measureReal_nonneg

  have no_bad_placement (h : H1) {n d K : ℕ}
      (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) (f : Placement F n) {c : ℝ}
      (hgood : c * meanCount n p F ≤ countIn p F (failure n d)) :
      c * (SimpleGraph.binomialRandom (Fin n) p).real (cylinder F f) ≤
        (SimpleGraph.binomialRandom (Fin n) p).real (cylinder F f ∩ failure n d) := by
    classical
    unfold meanCount countIn at hgood
    simp only [Set.inter_univ] at hgood
    rw [Finset.mul_sum] at hgood
    by_contra! hbad
    exact (not_lt_of_ge hgood) (Finset.sum_lt_sum
      (fun g _ => by rw [(h n d K p F g f).1, (h n d K p F g f).2]; exact hbad.le)
      ⟨f, Finset.mem_univ _, hbad⟩)

  intro hSym hConc hCrit hMoment d hd δ hδ hδhalf
  obtain ⟨c₀, hc₀, hCrit⟩ := hCrit d hd δ hδ hδhalf
  let c := min c₀ (δ / 2)
  refine ⟨c, lt_min hc₀ (half_pos hδ), ?_⟩
  intro K
  let r : ℝ := δ / (4 * (Fintype.card (Pattern K) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨B₀, _, N₁, hN₁⟩ := hConc K (δ / 2) (half_pos hδ)
  let B := max B₀ r
  obtain ⟨N₂, hN₂⟩ := hCrit K r B hr (le_max_right _ _)
  let κ : ℝ := 1 / (2 * ((K + 2 : ℕ) : ℝ))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := (tendsto_atTop_atTop.mp hpow) (2 * max B 1)
  refine ⟨max (max N₁ N₂) (max N₃ (2 * K)), ?_⟩
  intro n hn p hlo hmid hhi hδlo hδhi
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnK : 2 * K ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hscale : 2 * max B 1 ≤ (n : ℝ) * (p : ℝ) := by
    have hnpos : 0 < (n : ℝ) := by
      by_contra! h
      have hnzero : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      have hz := hN₃ n hn₃
      rw [hnzero, Real.zero_rpow (ne_of_gt hκ)] at hz
      linarith [le_max_right B (1 : ℝ)]
    refine (hN₃ n hn₃).trans ?_
    calc
      (n : ℝ) ^ κ = (n : ℝ) ^ (1 + (-1 + κ)) := by ring_nf
      _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by rw [Real.rpow_add hnpos, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmid.le hnpos.le
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
  have hfail : δ ≤ μ.real (failure n d) := by
    have hm := MeasureTheory.prob_compl_eq_one_sub (μ := μ)
      (OMA.R_mo_485458_R1_H3_R1_H3_R1.measurable_graph A)
    have hmle : μ A ≤ 1 := MeasureTheory.prob_le_one
    change δ ≤ μ.real Aᶜ
    rw [measureReal_def, hm, ENNReal.toReal_sub_of_le hmle ENNReal.one_ne_top]
    change (μ A).toReal ≤ _ at hδhi
    simp only [ENNReal.toReal_one]
    linarith
  let bad (F : Pattern K) : Set (SimpleGraph (Fin n)) :=
    {G | ∃ f : Placement F n, (∃ u v, F.2.Adj u v) ∧ G ∈ cylinder F f ∧
      μ.real (cylinder F f ∩ failure n d) < c * μ.real (cylinder F f)}
  have hbad (F : Pattern K) : μ.real (bad F) ≤ r := by
    by_cases hRare : ∃ J : Pattern K, Subpattern J F ∧ meanCount n p J ≤ r
    · obtain ⟨J, hJF, hJ⟩ := hRare
      exact (measureReal_mono (show bad F ⊆ occurs F from
        fun _ ⟨f, _, hf, _⟩ => Set.mem_iUnion.mpr ⟨f, hf⟩)).trans
        ((measureReal_mono (occurs_mono hJF)).trans ((occurs_le_mean p J).trans hJ))
    have hNR (J : Pattern K) (hJF : Subpattern J F) : r < meanCount n p J :=
      lt_of_not_ge fun hj => hRare ⟨J, hJF, hj⟩
    by_cases he : ∃ u v, F.2.Adj u v
    · have hcases : μ.real (occurs F) ≤ r ∨ c * meanCount n p F ≤ countIn p F (failure n d) := by
        by_cases hAb : ∀ J : Pattern K, Subpattern J F → B ≤ meanCount n p J
        · right
          have hvar := hN₁ n hn₁ p F he
            (fun J hEdge hCopy => (le_max_left _ _).trans (hAb J ⟨hEdge, hCopy⟩))
          have hcnt := hMoment n K p F (δ / 2) (half_pos hδ) hvar (failure n d)
          have hc : c ≤ μ.real (failure n d) - δ / 2 := by
            have := min_le_right c₀ (δ / 2)
            dsimp [c]
            linarith
          exact (mul_le_mul_of_nonneg_right hc (nonneg_mean p F)).trans hcnt
        · push Not at hAb
          obtain ⟨J, hJF, hlow⟩ := hAb
          have hdense : J.1.val < J.2.edgeSet.ncard := by
            by_contra! hs
            exact (not_le_of_gt hlow) (sparse_mean_ge J p hnK hJF.1 hs hscale)
          rcases hN₂ n hn₂ p hlo hmid hhi hδlo hδhi F he hNR ⟨J, hJF, hdense, hlow⟩ with
            hsmall | hlarge
          · exact Or.inl hsmall
          · exact Or.inr ((mul_le_mul_of_nonneg_right (min_le_left _ _) (nonneg_mean p F)).trans hlarge)
      rcases hcases with hs | hg
      · exact (measureReal_mono (show bad F ⊆ occurs F from
          fun _ ⟨f, _, hf, _⟩ => Set.mem_iUnion.mpr ⟨f, hf⟩)).trans hs
      · have hz : bad F = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro G ⟨f, _, _, hf⟩
          exact not_lt_of_ge (no_bad_placement hSym p F f hg) hf
        simpa [hz] using hr.le
    · have hz : bad F = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro G ⟨_, hf, _, _⟩
        exact he hf
      simpa [hz] using hr.le
  have hUnion : μ.real (⋃ F : Pattern K, bad F) ≤ δ / 4 := by
    calc
      _ ≤ ∑ F : Pattern K, μ.real (bad F) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _F : Pattern K, r := Finset.sum_le_sum fun F _ => hbad F
      _ = (Fintype.card (Pattern K) : ℝ) * r := by simp
      _ ≤ δ / 4 := by
        have hdpos : 0 < (4 : ℝ) * (Fintype.card (Pattern K) + 1) := by positivity
        dsimp [r]
        rw [← mul_div_assoc, div_le_iff₀ hdpos]
        nlinarith only [hδ.le]
  refine (measureReal_mono ?_).trans hUnion
  rintro G ⟨k, F, f, he, hf, hgap⟩
  exact Set.mem_iUnion.mpr ⟨⟨k, F⟩, f, he, hf, hgap⟩

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1
