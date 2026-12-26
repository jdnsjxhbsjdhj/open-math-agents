import OMAReductions.R_mo_485458_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Finset BigOperators

namespace OMA.P_mo_485458_R1_H3_R1_H1
open OMA.S_mo_485458 OMA.R_mo_485458_R1 OMA.R_mo_485458_R1_H3_R1

/-! ### Part 1: Existence of finite algebraically independent families in ℝ over ℚ -/

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  classical
  let φ : Polynomial R → Finset (ℕ × R) :=
    fun P => P.support.image (fun j => (j, P.coeff j))
  have hφ : Function.Injective φ := by
    intro P Q hPQ
    ext j
    by_cases hj : j ∈ P.support
    · have hmem : (j, P.coeff j) ∈ φ Q := by
        rw [← hPQ]
        exact Finset.mem_image_of_mem _ hj
      rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
      rcases Prod.mk.inj hj' with ⟨rfl, hcoeff⟩
      exact hcoeff.symm
    · have hP0 : P.coeff j = 0 := by
        simpa [Polynomial.mem_support_iff] using hj
      have hQ0 : Q.coeff j = 0 := by
        by_contra hne
        have hjQ : j ∈ Q.support := Polynomial.mem_support_iff.mpr hne
        have hmem : (j, Q.coeff j) ∈ φ P := by
          rw [hPQ]
          exact Finset.mem_image_of_mem _ hjQ
        rcases Finset.mem_image.mp hmem with ⟨j', hj'P, hj'⟩
        rcases Prod.mk.inj hj' with ⟨rfl, _⟩
        exact hj hj'P
      rw [hP0, hQ0]
  exact hφ.countable

private lemma countable_mvPolynomial_fin (m : ℕ) :
    Countable (MvPolynomial (Fin m) ℚ) := by
  classical
  have : Countable (Fin m →₀ ℕ) := DFunLike.coe_injective.countable
  let φ : MvPolynomial (Fin m) ℚ → Finset ((Fin m →₀ ℕ) × ℚ) :=
    fun P => P.support.image (fun d => (d, P.coeff d))
  have hφ : Function.Injective φ := by
    intro P Q hPQ
    ext d
    by_cases hd : d ∈ P.support
    · have hmem : (d, P.coeff d) ∈ φ Q := by
        rw [← hPQ]
        exact Finset.mem_image_of_mem _ hd
      rcases Finset.mem_image.mp hmem with ⟨d', _, hd'⟩
      rcases Prod.mk.inj hd' with ⟨rfl, hcoeff⟩
      exact hcoeff.symm
    · have hP0 : P.coeff d = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hd
      have hQ0 : Q.coeff d = 0 := by
        by_contra hne
        have hdQ : d ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
        have hmem : (d, Q.coeff d) ∈ φ P := by
          rw [hPQ]
          exact Finset.mem_image_of_mem _ hdQ
        rcases Finset.mem_image.mp hmem with ⟨d', hd'P, hd'⟩
        rcases Prod.mk.inj hd' with ⟨rfl, _⟩
        exact hd hd'P
      rw [hP0, hQ0]
  exact hφ.countable

private lemma countable_adjoin_range {m : ℕ} (f : Fin m → ℝ) :
    Countable (Algebra.adjoin ℚ (Set.range f)) := by
  have : Countable (MvPolynomial (Fin m) ℚ) := countable_mvPolynomial_fin m
  let ψ : MvPolynomial (Fin m) ℚ → Algebra.adjoin ℚ (Set.range f) :=
    fun P => ⟨MvPolynomial.aeval f P, by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩⟩
  have hψ : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    rcases hx with ⟨P, rfl⟩
    exact ⟨P, rfl⟩
  exact hψ.countable

private lemma exists_transcendental_of_countable (S : Subalgebra ℚ ℝ) [Countable S] :
    ∃ a : ℝ, Transcendental S a := by
  have : Countable (Polynomial S) := countable_polynomial
  have hCount : ({r : ℝ | IsAlgebraic S r}).Countable := by
    have hSub : {r : ℝ | IsAlgebraic S r} ⊆
        ⋃ P : {P : Polynomial S // P ≠ 0}, {r : ℝ | Polynomial.aeval r P.1 = 0} := by
      rintro r ⟨P, hP0, hPr⟩
      exact Set.mem_iUnion.mpr ⟨⟨P, hP0⟩, hPr⟩
    refine Set.Countable.mono hSub (Set.countable_iUnion fun P => ?_)
    let Pℝ : Polynomial ℝ := P.1.map (algebraMap S ℝ)
    have hPℝ0 : Pℝ ≠ 0 := by
      intro h0
      have hinj : Function.Injective (algebraMap S ℝ) := Subtype.val_injective
      apply P.2
      apply Polynomial.map_injective (algebraMap S ℝ) hinj
      simpa [Pℝ] using h0
    have hFin : ({r : ℝ | Polynomial.aeval r P.1 = 0}).Finite := by
      refine Pℝ.roots.toFinset.finite_toSet.subset ?_
      intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      have heval : Pℝ.eval r = 0 := by
        dsimp only [Pℝ]
        rw [← Polynomial.eval₂_eq_eval_map]
        exact hr
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPℝ0).mpr heval)
    exact hFin.countable
  have hne : ({r : ℝ | IsAlgebraic S r} : Set ℝ) ≠ Set.univ := by
    intro hU
    have hR : Countable ℝ := by
      rw [← Set.countable_univ_iff, ← hU]
      exact hCount
    exact not_countable hR
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ {r : ℝ | IsAlgebraic S r} := by
    by_contra hAll
    push Not at hAll
    exact hne (Set.eq_univ_of_forall hAll)
  exact ⟨a, ha⟩

private lemma exists_algebraicIndependent_real :
    ∀ m : ℕ, ∃ f : Fin m → ℝ, AlgebraicIndependent ℚ f
  | 0 => ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | m + 1 => by
      obtain ⟨f, hf⟩ := exists_algebraicIndependent_real m
      have : Countable (Algebra.adjoin ℚ (Set.range f)) := countable_adjoin_range f
      obtain ⟨a, ha⟩ := exists_transcendental_of_countable (Algebra.adjoin ℚ (Set.range f))
      have hOpt : AlgebraicIndependent ℚ (fun o : Option (Fin m) => o.elim a f) :=
        (hf.option_iff_transcendental a).mpr ha
      let idx : Fin (m + 1) → Option (Fin m) := Fin.cases none some
      have hidx : Function.Injective idx := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
          simp [idx] at hij
        · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
          · simp [idx] at hij
          · simp [idx] at hij
            simp [hij]
      exact ⟨(fun o : Option (Fin m) => o.elim a f) ∘ idx, hOpt.comp idx hidx⟩

/-! ### Part 2: An isolated vertex prevents generic universal rigidity -/

private lemma not_genericallyUniversallyRigid_of_isolated {n d : ℕ} (hd : 0 < d) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (v₀ : Fin n) (hIso : ∀ w : Fin n, ¬ G.Adj v₀ w) :
    ¬ GenericallyUniversallyRigid G d := by
  intro hRig
  let v₁ : Fin n := if v₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hvne : v₁ ≠ v₀ := by
    intro hEq
    by_cases h0 : v₀.val = 0
    · simp only [v₁, h0, ↓reduceIte] at hEq
      have hval : (1 : ℕ) = v₀.val := congrArg Fin.val hEq
      omega
    · simp only [v₁, h0, ↓reduceIte] at hEq
      have hval : (0 : ℕ) = v₀.val := congrArg Fin.val hEq
      exact h0 hval.symm
  obtain ⟨f, hf⟩ := exists_algebraicIndependent_real (n * d)
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let x : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun u => WithLp.toLp 2 (fun j : Fin d => f (e (u, j)))
  have hx : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2) := by
    have hEq : (fun i : Fin n × Fin d => x i.1 i.2) = f ∘ e := by
      ext i
      rfl
    rw [hEq]
    exact hf.comp e e.injective
  let y : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun u => if u = v₀ then x v₁ else x u
  have hPres : ∀ u v : Fin n, G.Adj u v → dist (x u) (x v) = dist (y u) (y v) := by
    intro u v huv
    have hu : u ≠ v₀ := by
      rintro rfl
      exact hIso v huv
    have hv : v ≠ v₀ := by
      rintro rfl
      exact hIso u huv.symm
    simp [y, hu, hv]
  have hDist := hRig x hx d le_rfl y hPres v₀ v₁
  have hy0 : y v₀ = x v₁ := by simp [y]
  have hy1 : y v₁ = x v₁ := by simp [y]
  rw [hy0, hy1, dist_self] at hDist
  have hxEq : x v₀ = x v₁ := dist_eq_zero.mp hDist
  let j₀ : Fin d := ⟨0, hd⟩
  have hCoord : (fun i : Fin n × Fin d => x i.1 i.2) (v₀, j₀) =
      (fun i : Fin n × Fin d => x i.1 i.2) (v₁, j₀) := by
    simp [hxEq]
  have hPair : (v₀, j₀) = (v₁, j₀) := hx.injective hCoord
  exact hvne (congrArg Prod.fst hPair).symm

/-! ### Part 3: Edge-avoidance probability and discrete second-moment bound -/

private lemma measurableSet_singleton_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have hEq : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl u v; rfl
    · intro h; ext u v; exact h u v
  rw [hEq]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have hm : Measurable (fun H : SimpleGraph (Fin n) => H.Adj u v) :=
    (SimpleGraph.measurable_iff_adj.mp measurable_id) u v
  exact hm (MeasurableSet.of_discrete (s := {q : Prop | q ↔ G.Adj u v}))

private lemma binomialRandom_toReal_eq_sum {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (A : Set (SimpleGraph (Fin n))) [DecidablePred (· ∈ A)] :
    (SimpleGraph.binomialRandom (Fin n) p A).toReal =
      ∑ G : SimpleGraph (Fin n),
        if G ∈ A then (SimpleGraph.binomialRandom (Fin n) p {G}).toReal else 0 := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (· ∈ A)
  have hA : A = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp [S]
  have hDisj : Set.PairwiseDisjoint (S : Set (SimpleGraph (Fin n)))
      (fun G => ({G} : Set (SimpleGraph (Fin n)))) := by
    intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  have hMeas : μ A = ∑ G ∈ S, μ {G} := by
    conv_lhs => rw [hA]
    exact MeasureTheory.measure_biUnion_finset hDisj fun G _ => measurableSet_singleton_graph G
  have hFin : ∀ G ∈ S, μ {G} ≠ ⊤ := fun G _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top MeasureTheory.prob_le_one
  rw [hMeas, ENNReal.toReal_sum hFin, Finset.sum_filter]

private lemma prob_avoid_edges {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (F : Finset (Sym2 (Fin n))) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (SimpleGraph.binomialRandom (Fin n) p {G | ∀ e ∈ F, e ∉ G.edgeSet}).toReal =
      (1 - (p : ℝ)) ^ F.card := by
  let S : Set (SimpleGraph (Fin n)) := {G | ∀ e ∈ F, e ∉ G.edgeSet}
  let T : Set (Set (Sym2 (Fin n))) := {s | ∀ e ∈ F, e ∉ s}
  have hImg : SimpleGraph.edgeSet '' S = {s ∈ T | s ⊆ Sym2.diagSetᶜ} := by
    ext s
    simp only [Set.mem_image, S, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨hG, SimpleGraph.edgeSet_subset_compl_diagSet G⟩
    · rintro ⟨hs, hSub⟩
      refine ⟨SimpleGraph.fromEdgeSet s, ?_, ?_⟩
      · intro e he hMem
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hMem
        exact hs e he hMem.1
      · ext e
        simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
        exact ⟨fun h => h.1, fun h => ⟨h, hSub h⟩⟩
  have hPre : ((fun P : Sym2 (Fin n) → Prop => {e | P e}) ⁻¹' T) =
      Set.pi (F : Set (Sym2 (Fin n))) (fun _ => ({False} : Set Prop)) := by
    ext P
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · intro h e he
      exact eq_false (h e he)
    · intro h e he
      rw [h e he]
      exact False.elim
  have hProb : SimpleGraph.binomialRandom (Fin n) p S =
      ((unitInterval.toNNReal (σ p) : ℝ≥0∞)) ^ F.card := by
    rw [SimpleGraph.binomialRandom_apply', hImg,
      ← ProbabilityTheory.setBernoulli_apply_eq_apply_subsets,
      ProbabilityTheory.setBernoulli_apply', hPre,
      Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
    have hTerm : ∀ e ∈ F,
        (unitInterval.toNNReal p • Measure.dirac (e ∈ Sym2.diagSetᶜ) +
          unitInterval.toNNReal (σ p) • Measure.dirac False) ({False} : Set Prop) =
          (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
      intro e he
      have hNotDiag : e ∈ Sym2.diagSetᶜ := hF e he
      have hne : (e ∈ Sym2.diagSetᶜ) ∉ ({False} : Set Prop) := by
        simp only [Set.mem_singleton_iff, eq_iff_iff, iff_false, not_not]
        exact hNotDiag
      have hDiracT : Measure.dirac (e ∈ Sym2.diagSetᶜ) ({False} : Set Prop) = 0 := by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hne]
      have hDiracF : Measure.dirac False ({False} : Set Prop) = 1 := by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_mem (Set.mem_singleton False)]
        rfl
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hDiracT, hDiracF]
      simp [ENNReal.smul_def]
    rw [Finset.prod_congr rfl hTerm, Finset.prod_const]
  rw [hProb, ENNReal.toReal_pow]
  simp [unitInterval.coe_symm_eq]

private def incidentEdges {n : ℕ} (v : Fin n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase v).image (fun w => s(v, w))

private lemma incidentEdges_not_diag {n : ℕ} (v : Fin n) :
    ∀ e ∈ incidentEdges v, ¬ e.IsDiag := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
  rw [Sym2.mk_isDiag_iff]
  exact (Finset.mem_erase.mp hw).1.symm

private lemma incidentEdges_card {n : ℕ} (v : Fin n) :
    (incidentEdges v).card = n - 1 := by
  rw [incidentEdges, Finset.card_image_of_injOn]
  · simp [Finset.card_erase_of_mem]
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h1 : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨_, hEq2⟩
    · rfl
    · exact absurd hEq2 h1

private lemma incidentEdges_inter {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    incidentEdges u ∩ incidentEdges v = {s(u, v)} := by
  ext e
  simp only [Finset.mem_inter, incidentEdges, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl huv
    · rfl
  · rintro rfl
    refine ⟨⟨v, huv.symm, rfl⟩, ⟨u, huv, Sym2.eq_swap⟩⟩

private lemma incidentEdges_union_card {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    (incidentEdges u ∪ incidentEdges v).card = 2 * n - 3 := by
  have hCard := Finset.card_union_add_card_inter (incidentEdges u) (incidentEdges v)
  rw [incidentEdges_card u, incidentEdges_card v, incidentEdges_inter huv,
    Finset.card_singleton] at hCard
  omega

private lemma isolated_iff_avoid {n : ℕ} (v : Fin n) (G : SimpleGraph (Fin n)) :
    (∀ w : Fin n, ¬ G.Adj v w) ↔ (∀ e ∈ incidentEdges v, e ∉ G.edgeSet) := by
  constructor
  · intro hIso e he
    rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩
    simpa [SimpleGraph.mem_edgeSet] using hIso w
  · intro hAvoid w hw
    have hne : w ≠ v := (G.ne_of_adj hw).symm
    have hmem : s(v, w) ∈ incidentEdges v :=
      Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩, rfl⟩
    exact hAvoid s(v, w) hmem (by simpa [SimpleGraph.mem_edgeSet] using hw)

private lemma prob_isolated {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (v : Fin n) :
    (SimpleGraph.binomialRandom (Fin n) p {G | ∀ w : Fin n, ¬ G.Adj v w}).toReal =
      (1 - (p : ℝ)) ^ (n - 1) := by
  have hSet : ({G : SimpleGraph (Fin n) | ∀ w : Fin n, ¬ G.Adj v w}) =
      {G | ∀ e ∈ incidentEdges v, e ∉ G.edgeSet} := by
    ext G
    exact isolated_iff_avoid v G
  rw [hSet, prob_avoid_edges p (incidentEdges v) (incidentEdges_not_diag v),
    incidentEdges_card v]

private lemma prob_isolated_pair {n : ℕ} (hn : 2 ≤ n) (p : Set.Icc (0 : ℝ) 1)
    {u v : Fin n} (huv : u ≠ v) :
    (SimpleGraph.binomialRandom (Fin n) p
      ({G | ∀ w : Fin n, ¬ G.Adj u w} ∩ {G | ∀ w : Fin n, ¬ G.Adj v w})).toReal =
      (1 - (p : ℝ)) ^ (2 * n - 3) := by
  have hSet : ({G : SimpleGraph (Fin n) | ∀ w : Fin n, ¬ G.Adj u w} ∩
      {G : SimpleGraph (Fin n) | ∀ w : Fin n, ¬ G.Adj v w}) =
      {G | ∀ e ∈ incidentEdges u ∪ incidentEdges v, e ∉ G.edgeSet} := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, isolated_iff_avoid]
    constructor
    · rintro ⟨hu, hv⟩ e (he | he)
      · exact hu e he
      · exact hv e he
    · intro h
      exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  have hNotDiag : ∀ e ∈ incidentEdges u ∪ incidentEdges v, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact incidentEdges_not_diag u e he
    · exact incidentEdges_not_diag v e he
  rw [hSet, prob_avoid_edges p _ hNotDiag, incidentEdges_union_card hn huv]

private lemma prob_no_isolated_le {n : ℕ} (hn : 2 ≤ n) (p : Set.Icc (0 : ℝ) 1)
    (hp1 : (p : ℝ) < 1) :
    (SimpleGraph.binomialRandom (Fin n) p
      {G | ∀ v : Fin n, ∃ w : Fin n, G.Adj v w}).toReal ≤
      1 / ((n : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) + (p : ℝ) / (1 - (p : ℝ)) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let w : SimpleGraph (Fin n) → ℝ := fun G => (μ {G}).toReal
  let Iso : Fin n → Set (SimpleGraph (Fin n)) := fun v => {G | ∀ u : Fin n, ¬ G.Adj v u}
  let S₀ : Set (SimpleGraph (Fin n)) := {G | ∀ v : Fin n, ∃ u : Fin n, G.Adj v u}
  let X : SimpleGraph (Fin n) → ℝ := fun G => ∑ v : Fin n, if G ∈ Iso v then (1 : ℝ) else 0
  set q : ℝ := 1 - (p : ℝ)
  have hqpos : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw_nonneg : ∀ G, 0 ≤ w G := fun G => ENNReal.toReal_nonneg
  have hw_sum : ∑ G : SimpleGraph (Fin n), w G = 1 := by
    have h := binomialRandom_toReal_eq_sum p (Set.univ : Set (SimpleGraph (Fin n)))
    simp only [Set.mem_univ, ↓reduceIte, MeasureTheory.measure_univ, ENNReal.toReal_one] at h
    exact h.symm
  have hEX : ∑ G : SimpleGraph (Fin n), w G * X G = (n : ℝ) * q ^ (n - 1) := by
    calc ∑ G : SimpleGraph (Fin n), w G * X G
      _ = ∑ G : SimpleGraph (Fin n), ∑ v : Fin n, (if G ∈ Iso v then w G else 0) := by
          refine Finset.sum_congr rfl fun G _ => ?_
          simp only [X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
      _ = ∑ v : Fin n, ∑ G : SimpleGraph (Fin n), (if G ∈ Iso v then w G else 0) :=
          Finset.sum_comm
      _ = ∑ v : Fin n, (μ (Iso v)).toReal := by
          refine Finset.sum_congr rfl fun v _ => ?_
          exact (binomialRandom_toReal_eq_sum p (Iso v)).symm
      _ = ∑ _v : Fin n, q ^ (n - 1) := by
          refine Finset.sum_congr rfl fun v _ => prob_isolated p v
      _ = (n : ℝ) * q ^ (n - 1) := by
          simp
  have hEX2 : ∑ G : SimpleGraph (Fin n), w G * (X G) ^ 2 =
      (n : ℝ) * q ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * q ^ (2 * n - 3) := by
    have hSq : ∀ G : SimpleGraph (Fin n),
        w G * (X G) ^ 2 = ∑ u : Fin n, ∑ v : Fin n,
          (if G ∈ Iso u ∩ Iso v then w G else 0) := by
      intro G
      simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : G ∈ Iso u <;> by_cases hv : G ∈ Iso v <;> simp [hu, hv]
    calc ∑ G : SimpleGraph (Fin n), w G * (X G) ^ 2
      _ = ∑ G : SimpleGraph (Fin n), ∑ u : Fin n, ∑ v : Fin n,
            (if G ∈ Iso u ∩ Iso v then w G else 0) :=
          Finset.sum_congr rfl fun G _ => hSq G
      _ = ∑ u : Fin n, ∑ G : SimpleGraph (Fin n), ∑ v : Fin n,
            (if G ∈ Iso u ∩ Iso v then w G else 0) := Finset.sum_comm
      _ = ∑ u : Fin n, ∑ v : Fin n, ∑ G : SimpleGraph (Fin n),
            (if G ∈ Iso u ∩ Iso v then w G else 0) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : Fin n, ∑ v : Fin n, (μ (Iso u ∩ Iso v)).toReal := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          exact (binomialRandom_toReal_eq_sum p (Iso u ∩ Iso v)).symm
      _ = ∑ u : Fin n, ((μ (Iso u)).toReal + ∑ v ∈ Finset.univ.erase u, (μ (Iso u ∩ Iso v)).toReal) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), Set.inter_self]
      _ = ∑ u : Fin n, (q ^ (n - 1) + ((n : ℝ) - 1) * q ^ (2 * n - 3)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [prob_isolated p u]
          congr 1
          have hOff : ∑ v ∈ Finset.univ.erase u, (μ (Iso u ∩ Iso v)).toReal =
              ∑ _v ∈ Finset.univ.erase u, q ^ (2 * n - 3) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            exact prob_isolated_pair hn p (Finset.mem_erase.mp hv).1.symm
          rw [hOff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_one]
      _ = (n : ℝ) * q ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * q ^ (2 * n - 3) := by
          simp
          ring
  set m : ℝ := (n : ℝ) * q ^ (n - 1)
  have hm_pos : 0 < m := mul_pos hn_pos (pow_pos hqpos _)
  have hS0_zero : ∀ G ∈ S₀, X G = 0 := by
    intro G hG
    simp only [X]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hnot : G ∉ Iso v := by
      intro hIv
      obtain ⟨u, hu⟩ := hG v
      exact hIv u hu
    simp [hnot]
  have hCheb : (μ S₀).toReal * m ^ 2 ≤ ∑ G : SimpleGraph (Fin n), w G * (X G - m) ^ 2 := by
    rw [binomialRandom_toReal_eq_sum p S₀, Finset.sum_mul]
    refine Finset.sum_le_sum fun G _ => ?_
    by_cases hG : G ∈ S₀
    · simp only [hG, ↓reduceIte, hS0_zero G hG, zero_sub, neg_sq]
      exact le_rfl
    · simp only [hG, ↓reduceIte, zero_mul]
      exact mul_nonneg (hw_nonneg G) (sq_nonneg _)
  have hVar : ∑ G : SimpleGraph (Fin n), w G * (X G - m) ^ 2 =
      (∑ G : SimpleGraph (Fin n), w G * (X G) ^ 2) - m ^ 2 := by
    have hExp : ∀ G : SimpleGraph (Fin n),
        w G * (X G - m) ^ 2 = w G * (X G) ^ 2 - 2 * m * (w G * X G) + m ^ 2 * w G := by
      intro G; ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hEX, hw_sum]
    ring
  rw [hVar, hEX2] at hCheb
  have hPow : q ^ (2 * n - 3) * q = q ^ (2 * n - 2) := by
    rw [← pow_succ]
    congr 1
    omega
  have hSqPow : (q ^ (n - 1)) ^ 2 = q ^ (2 * n - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hm2 : m ^ 2 = (n : ℝ) ^ 2 * q ^ (2 * n - 2) := by
    dsimp only [m]
    rw [mul_pow, hSqPow]
  have hDiv : (μ S₀).toReal ≤
      ((n : ℝ) * q ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * q ^ (2 * n - 3) - m ^ 2) / m ^ 2 := by
    rw [le_div_iff₀ (pow_pos hm_pos 2)]
    exact hCheb
  have hSimpl :
      ((n : ℝ) * q ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * q ^ (2 * n - 3) - m ^ 2) / m ^ 2 =
        1 / m + ((n : ℝ) * (p : ℝ) - 1) / ((n : ℝ) * q) := by
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hq_ne : q ≠ 0 := ne_of_gt hqpos
    rw [div_add_div _ _ hm_ne (mul_ne_zero hn_ne hq_ne),
      div_eq_div_iff (pow_ne_zero 2 hm_ne) (mul_ne_zero hm_ne (mul_ne_zero hn_ne hq_ne))]
    have hpq : (p : ℝ) = 1 - q := by dsimp only [q]; ring
    rw [hpq]
    calc ((n : ℝ) * q ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * q ^ (2 * n - 3) - m ^ 2) *
          (m * ((n : ℝ) * q))
      _ = (n : ℝ) ^ 3 * q * (q ^ (n - 1)) ^ 2 +
            m * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * (q ^ (2 * n - 3) * q) -
              m ^ 2 * (n : ℝ) * q) := by
          dsimp only [m]; ring
      _ = (n : ℝ) ^ 3 * q * q ^ (2 * n - 2) +
            m * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) * q ^ (2 * n - 2) -
              ((n : ℝ) ^ 2 * q ^ (2 * n - 2)) * (n : ℝ) * q) := by
          rw [hSqPow, hPow, hm2]
      _ = (1 * ((n : ℝ) * q) + m * ((n : ℝ) * (1 - q) - 1)) * m ^ 2 := by
          rw [hm2]; ring
  have hLast : ((n : ℝ) * (p : ℝ) - 1) / ((n : ℝ) * q) ≤ (p : ℝ) / q := by
    rw [div_le_div_iff₀ (mul_pos hn_pos hqpos) hqpos]
    nlinarith
  exact le_trans hDiv (by rw [hSimpl]; linarith)

/-! ### Part 4: Elementary analytic bounds -/

private lemma log_div_two_mul_lt_quarter {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) / (2 * (n : ℝ)) < 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hHalf : 0 < (n : ℝ) / 2 := by linarith
  have hLogHalf : Real.log ((n : ℝ) / 2) ≤ (n : ℝ) / 2 - 1 :=
    Real.log_le_sub_one_of_pos hHalf
  have hLogSplit : Real.log (n : ℝ) = Real.log ((n : ℝ) / 2) + Real.log 2 := by
    rw [← Real.log_mul (ne_of_gt hHalf) (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have hLog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hLogBound : Real.log (n : ℝ) < (n : ℝ) / 2 := by linarith
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (n : ℝ))]
  linarith

private lemma log_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hSqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hLogSqrt : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hSqrtPos
  have hEq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    have hSq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    conv_lhs => rw [← hSq]
    rw [Real.log_mul (ne_of_gt hSqrtPos) (ne_of_gt hSqrtPos)]
    ring
  linarith

private lemma exp_bound_of_p {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hple : p ≤ Real.log (n : ℝ) / (2 * (n : ℝ))) :
    1 / ((n : ℝ) * (1 - p) ^ (n - 1)) + p / (1 - p) ≤
      Real.exp (-(1 / 3 : ℝ) * Real.log (n : ℝ)) + (4 / 3 : ℝ) / Real.sqrt (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hltQ : p < 1 / 4 := lt_of_le_of_lt hple (log_div_two_mul_lt_quarter hn1)
  set q : ℝ := 1 - p
  have hq34 : (3 / 4 : ℝ) < q := by dsimp only [q]; linarith
  have hqpos : 0 < q := by linarith
  have hqle1 : q ≤ 1 := by dsimp only [q]; linarith
  have hpq_le : p / q ≤ (4 / 3 : ℝ) * p := by
    rw [div_le_iff₀ hqpos]
    nlinarith
  have hpq_log : p / q ≤ (2 / 3 : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    calc p / q ≤ (4 / 3 : ℝ) * p := hpq_le
      _ ≤ (4 / 3 : ℝ) * (Real.log (n : ℝ) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hple (by norm_num)
      _ = (2 / 3 : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by ring
  have hTerm2 : p / q ≤ (4 / 3 : ℝ) / Real.sqrt (n : ℝ) := by
    have hSqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc p / q ≤ (2 / 3 : ℝ) * Real.log (n : ℝ) / (n : ℝ) := hpq_log
      _ ≤ (2 / 3 : ℝ) * (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := by
          gcongr
          exact log_le_two_sqrt hn1
      _ = (4 / 3 : ℝ) / Real.sqrt (n : ℝ) := by
          have hSq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hn_pos)
          field_simp [ne_of_gt hSqrtPos, ne_of_gt hn_pos]
          nlinarith [hSq]
  have hExpStep : Real.exp (-(p / q)) ≤ q := by
    have h1 : 1 / q ≤ Real.exp (p / q) := by
      have hEq : 1 / q = p / q + 1 := by
        field_simp [ne_of_gt hqpos]
        dsimp only [q]
        ring
      rw [hEq]
      exact Real.add_one_le_exp (p / q)
    rw [Real.exp_neg]
    have hExpPos : 0 < Real.exp (p / q) := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀ hExpPos]
    have h2 := (div_le_iff₀ hqpos).mp h1
    linarith
  have hPowGe : Real.exp (-((n : ℝ) * (p / q))) ≤ q ^ (n - 1) := by
    have h1 : Real.exp (-((n : ℝ) * (p / q))) ≤ q ^ n := by
      have hEq : Real.exp (-((n : ℝ) * (p / q))) = (Real.exp (-(p / q))) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hEq]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hExpStep n
    have h2 : q ^ n ≤ q ^ (n - 1) := by
      have hEq : q ^ n = q ^ (n - 1) * q := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hEq]
      exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hqpos) _) hqle1
    exact le_trans h1 h2
  have hExpGe : Real.exp (-(2 / 3 : ℝ) * Real.log (n : ℝ)) ≤ q ^ (n - 1) := by
    refine le_trans ?_ hPowGe
    apply Real.exp_le_exp.mpr
    have hMul : (n : ℝ) * (p / q) ≤ (2 / 3 : ℝ) * Real.log (n : ℝ) := by
      have := (le_div_iff₀ hn_pos).mp hpq_log
      linarith
    linarith
  have hProdGe : Real.exp ((1 / 3 : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * q ^ (n - 1) := by
    calc Real.exp ((1 / 3 : ℝ) * Real.log (n : ℝ))
      _ = Real.exp (Real.log (n : ℝ)) * Real.exp (-(2 / 3 : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ = (n : ℝ) * Real.exp (-(2 / 3 : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.exp_log hn_pos]
      _ ≤ (n : ℝ) * q ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hExpGe (le_of_lt hn_pos)
  have hTerm1 : 1 / ((n : ℝ) * q ^ (n - 1)) ≤ Real.exp (-(1 / 3 : ℝ) * Real.log (n : ℝ)) := by
    have hExpPos : 0 < Real.exp ((1 / 3 : ℝ) * Real.log (n : ℝ)) := Real.exp_pos _
    have hDenPos : 0 < (n : ℝ) * q ^ (n - 1) := mul_pos hn_pos (pow_pos hqpos _)
    have hNeg : Real.exp (-(1 / 3 : ℝ) * Real.log (n : ℝ)) =
        1 / Real.exp ((1 / 3 : ℝ) * Real.log (n : ℝ)) := by
      rw [show -(1 / 3 : ℝ) * Real.log (n : ℝ) = -((1 / 3 : ℝ) * Real.log (n : ℝ)) by ring,
        Real.exp_neg, ← one_div]
    rw [hNeg]
    exact one_div_le_one_div_of_le hExpPos hProdGe
  linarith

end OMA.P_mo_485458_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1.H1 := by
  intro d hd δ hδ
  let N₁ : ℕ := Nat.ceil (Real.exp (3 * Real.log (2 / δ))) + 1
  let N₂ : ℕ := Nat.ceil ((8 / (3 * δ)) ^ 2) + 1
  refine ⟨max 2 (max N₁ N₂), fun n hn p hp => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_lt_one : (p : ℝ) < 1 := by
    have hq := OMA.P_mo_485458_R1_H3_R1_H1.log_div_two_mul_lt_quarter (by omega : 1 ≤ n)
    linarith
  have hSub : {G : SimpleGraph (Fin n) | OMA.S_mo_485458.GenericallyUniversallyRigid G d} ⊆
      {G : SimpleGraph (Fin n) | ∀ v : Fin n, ∃ w : Fin n, G.Adj v w} := by
    intro G hRig v
    by_contra hNo
    push Not at hNo
    exact OMA.P_mo_485458_R1_H3_R1_H1.not_genericallyUniversallyRigid_of_isolated
      hd hn2 G v hNo hRig
  have hMono : (OMA.S_mo_485458.rigidityProbability n d p).toReal ≤
      (SimpleGraph.binomialRandom (Fin n) p
        {G : SimpleGraph (Fin n) | ∀ v : Fin n, ∃ w : Fin n, G.Adj v w}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top MeasureTheory.prob_le_one) ?_
    exact MeasureTheory.measure_mono hSub
  have hCheb := OMA.P_mo_485458_R1_H3_R1_H1.prob_no_isolated_le hn2 p hp_lt_one
  have hExp := OMA.P_mo_485458_R1_H3_R1_H1.exp_bound_of_p hn2 p.2.1 hp
  have h1 : Real.exp (-(1 / 3 : ℝ) * Real.log (n : ℝ)) < δ / 2 := by
    have hgt : Real.exp (3 * Real.log (2 / δ)) < (n : ℝ) := by
      have hceil : Real.exp (3 * Real.log (2 / δ)) ≤ (Nat.ceil (Real.exp (3 * Real.log (2 / δ))) : ℝ) :=
        Nat.le_ceil _
      have hN1cast : (Nat.ceil (Real.exp (3 * Real.log (2 / δ))) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hnN1
      linarith
    have hLogGt : 3 * Real.log (2 / δ) < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hgt
      rwa [Real.log_exp] at this
    have hNegLt : -(1 / 3 : ℝ) * Real.log (n : ℝ) < -Real.log (2 / δ) := by linarith
    calc Real.exp (-(1 / 3 : ℝ) * Real.log (n : ℝ))
      _ < Real.exp (-Real.log (2 / δ)) := Real.exp_lt_exp.mpr hNegLt
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ)]
      _ = δ / 2 := by field_simp [ne_of_gt hδ]
  have h2 : (4 / 3 : ℝ) / Real.sqrt (n : ℝ) < δ / 2 := by
    have hgt : (8 / (3 * δ)) ^ 2 < (n : ℝ) := by
      have hceil : (8 / (3 * δ)) ^ 2 ≤ (Nat.ceil ((8 / (3 * δ)) ^ 2) : ℝ) := Nat.le_ceil _
      have hN2cast : (Nat.ceil ((8 / (3 * δ)) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hnN2
      linarith
    have hPos : 0 < 8 / (3 * δ) := by positivity
    have hSqrtGt : 8 / (3 * δ) < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (le_of_lt hPos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have hSqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_lt_iff₀ hSqrtPos]
    have hMul := (div_lt_iff₀ (by positivity : 0 < 3 * δ)).mp hSqrtGt
    linarith
  linarith
