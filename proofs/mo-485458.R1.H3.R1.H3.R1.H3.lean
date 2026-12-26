import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_485458_R1_H3_R1_H3_R1 (measurable_graph)


open scoped BigOperators

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

/-- Weighting by the normalized copy count changes the mass of a set by at most
the square root of the relative variance. -/
theorem weighted_failure_lower {Ω : Type*} (S : Finset Ω) (w X : Ω → ℝ) (δ : ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hδ : 0 ≤ δ)
    (hlo : δ ≤ ∑ a ∈ S, w a) (hhi : ∑ a ∈ S, w a ≤ 1)
    (hVar : ∑ a ∈ S, w a * (1 - X a) ^ 2 ≤ (δ / 2) ^ 2) :
    δ / 2 ≤ ∑ a ∈ S, w a * X a := by
  have hVar0 : 0 ≤ ∑ a ∈ S, w a * (1 - X a) ^ 2 :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hw a ha) (sq_nonneg _)
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun a => w a * (1 - X a)) (f := w) (g := fun a => w a * (1 - X a) ^ 2)
    hw (fun a ha => mul_nonneg (hw a ha) (sq_nonneg _))
    (fun a _ => by ring_nf; rfl)
  have hSq : (∑ a ∈ S, w a * (1 - X a)) ^ 2 ≤ (δ / 2) ^ 2 :=
    hCS.trans ((mul_le_mul_of_nonneg_right hhi hVar0).trans (by simpa using hVar))
  have hBound : ∑ a ∈ S, w a * (1 - X a) ≤ δ / 2 := by
    by_contra! h
    exact (not_lt_of_ge hSq) (sq_lt_sq' (by linarith) h)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hBound
  linarith

/-- If all copies give the same joint probability r of occurrence and failure,
the copy-count estimate controls the conditional failure probability r / q. -/
theorem common_cylinder_lower {Ω ι : Type*} (S : Finset Ω) (L : Finset ι)
    (w : Ω → ℝ) (C : ι → Ω → Prop) [DecidableRel C]
    (q r δ : ℝ) (hq : 0 < q) (hL : 0 < L.card)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hδ : 0 ≤ δ)
    (hlo : δ ≤ ∑ a ∈ S, w a) (hhi : ∑ a ∈ S, w a ≤ 1)
    (hShared : ∀ i ∈ L, (∑ a ∈ S, if C i a then w a else 0) = r)
    (hVar : ∑ a ∈ S, w a *
      (1 - (∑ i ∈ L, if C i a then (1 : ℝ) else 0) / ((L.card : ℝ) * q)) ^ 2 ≤ (δ / 2) ^ 2) :
    (δ / 2) * q ≤ r := by
  let N : Ω → ℝ := fun a => ∑ i ∈ L, if C i a then 1 else 0
  let m : ℝ := (L.card : ℝ) * q
  have hCard : 0 < (L.card : ℝ) := by exact_mod_cast hL
  have hm : 0 < m := mul_pos hCard hq
  have h := weighted_failure_lower S w (fun a => N a / m) δ hw hδ hlo hhi hVar
  have hCount : (∑ a ∈ S, w a * N a) = (L.card : ℝ) * r := by
    simp only [N, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hShared, Finset.sum_const, nsmul_eq_mul]
  simp only [← mul_div_assoc, ← Finset.sum_div, hCount] at h
  have hMul := (le_div_iff₀ hm).mp h
  apply le_of_mul_le_mul_left _ hCard
  calc
    (L.card : ℝ) * ((δ / 2) * q) = (δ / 2) * m := by dsimp [m]; ring
    _ ≤ _ := hMul


theorem raw_copy_second_moment {Ω ι : Type*} (S : Finset Ω) (L : Finset ι)
    (w : Ω → ℝ) (C : ι → Ω → Prop) [DecidableRel C] :
    (∑ a ∈ S, w a * (∑ i ∈ L, if C i a then (1 : ℝ) else 0) ^ 2) =
      ∑ i ∈ L, ∑ j ∈ L, ∑ a ∈ S, if C i a ∧ C j a then w a else 0 := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hi : C i a <;> by_cases hj : C j a <;> simp [hi, hj]

theorem normalized_copy_variance {Ω ι : Type*} (S : Finset Ω) (L : Finset ι)
    (w : Ω → ℝ) (C : ι → Ω → Prop) [DecidableRel C] (q : ℝ)
    (hMass : ∑ a ∈ S, w a = 1)
    (hMean : ∀ i ∈ L, (∑ a ∈ S, if C i a then w a else 0) = q)
    (hm : (L.card : ℝ) * q ≠ 0) :
    let M := (L.card : ℝ) * q
    (∑ a ∈ S, w a *
        (1 - (∑ i ∈ L, if C i a then (1 : ℝ) else 0) / M) ^ 2) =
      (∑ i ∈ L, ∑ j ∈ L, ∑ a ∈ S, if C i a ∧ C j a then w a else 0) / M ^ 2 - 1 := by
  let M := (L.card : ℝ) * q
  let X : Ω → ℝ := fun a => ∑ i ∈ L, if C i a then (1 : ℝ) else 0
  have hCount : (∑ a ∈ S, w a * X a) = M := by
    simp only [X, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm, Finset.sum_congr rfl hMean, Finset.sum_const, nsmul_eq_mul]
  have hTerm (a : Ω) :
      w a * (1 - X a / M) ^ 2 = w a - 2 * (w a * X a) / M + w a * X a ^ 2 / M ^ 2 := by
    ring
  change (∑ a ∈ S, w a * (1 - X a / M) ^ 2) = _
  simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, hMass, hCount]
  rw [show 2 * M / M = 2 from mul_div_cancel_right₀ 2 hm]
  rw [show (∑ a ∈ S, w a * X a ^ 2) = _ from raw_copy_second_moment S L w C]
  ring

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

theorem cylinder_prob {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici F) = (p : ℝ) ^ F.edgeSet.ncard := by
  classical
  let L := F.edgeSet.toFinite.toFinset
  have hL : (↑L : Set (Sym2 (Fin n))) = F.edgeSet := Set.Finite.coe_toFinset _
  have hPre : ((fun P : Sym2 (Fin n) → Prop => {e | P e}) ⁻¹'
      (SimpleGraph.fromEdgeSet ⁻¹' Set.Ici F)) =
      Set.pi (↑L : Set (Sym2 (Fin n))) (fun _ => ({True} : Set Prop)) := by
    ext P
    simp [hL, SimpleGraph.le_fromEdgeSet_iff, Set.subset_def, eq_iff_iff]
  rw [measureReal_def, SimpleGraph.binomialRandom_eq_map,
    Measure.map_apply SimpleGraph.measurable_fromEdgeSet (measurable_graph _),
    ProbabilityTheory.setBernoulli_apply', hPre,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  change ((∏ e ∈ L,
    (unitInterval.toNNReal p • Measure.dirac (e ∈ Sym2.diagSetᶜ) +
      unitInterval.toNNReal (σ p) • Measure.dirac False) ({True} : Set Prop))).toReal = _
  have hTerm (e : Sym2 (Fin n)) (he : e ∈ L) :
      (unitInterval.toNNReal p • Measure.dirac (e ∈ Sym2.diagSetᶜ) +
        unitInterval.toNNReal (σ p) • Measure.dirac False) ({True} : Set Prop) =
      (unitInterval.toNNReal p : ℝ≥0∞) := by
    have hmem : e ∈ F.edgeSet := by simpa [L] using he
    have hNotDiag : e ∈ Sym2.diagSetᶜ := F.edgeSet_subset_compl_diagSet hmem
    have hTrue : (e ∈ Sym2.diagSetᶜ) = True := eq_true hNotDiag
    rw [hTrue, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, ENNReal.smul_def]
  rw [Finset.prod_congr rfl hTerm, Finset.prod_const, ENNReal.toReal_pow]
  rw [Set.ncard_eq_toFinset_card F.edgeSet F.edgeSet.toFinite]
  simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal]
  rfl

theorem joint_cylinder_prob {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (F G : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici F ∩ Set.Ici G) =
      (p : ℝ) ^ (F.edgeSet ∪ G.edgeSet).ncard := by
  have hEq : Set.Ici F ∩ Set.Ici G = Set.Ici (F ⊔ G) := by
    ext H
    change (F ≤ H ∧ G ≤ H) ↔ F ⊔ G ≤ H
    exact sup_le_iff.symm
  rw [hEq, cylinder_prob, SimpleGraph.edgeSet_sup]

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


/-- Shared edges of two embeddings come from the subgraph induced by shared
vertices in the first copy. -/
theorem shared_edge_bound {n k : ℕ} (F : SimpleGraph (Fin k))
    (f g : Fin k ↪ Fin n) :
    let S : Set (Fin k) := f ⁻¹' Set.range g
    ((F.map f).edgeSet ∩ (F.map g).edgeSet).ncard ≤ (F.induce S).edgeSet.ncard := by
  let S : Set (Fin k) := f ⁻¹' Set.range g
  let e : S ↪ Fin n := (Function.Embedding.subtype (· ∈ S)).trans f
  have h : (F.map f).edgeSet ∩ (F.map g).edgeSet ⊆ ((F.induce S).map e).edgeSet := by
    rintro t ⟨htf, htg⟩
    rw [SimpleGraph.edgeSet_map] at htf ⊢
    obtain ⟨s, hs, rfl⟩ := htf
    induction s using Sym2.ind with
    | h u v =>
      have hadj : F.Adj u v := hs
      have hfg : (F.map g).Adj (f u) (f v) := htg
      obtain ⟨a, b, _, ha, hb⟩ := (SimpleGraph.map_adj g F _ _).1 hfg
      let u' : S := ⟨u, ⟨a, ha⟩⟩
      let v' : S := ⟨v, ⟨b, hb⟩⟩
      exact ⟨s(u', v'), hadj, rfl⟩
  have hcard : (((F.induce S).map e).edgeSet).ncard = (F.induce S).edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ e.sym2Map.injective]
  exact (Set.ncard_le_ncard h).trans_eq hcard

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

open OMA.S_mo_485458

theorem rigid_comap {n d : ℕ} (e : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    GenericallyUniversallyRigid G d → GenericallyUniversallyRigid (G.comap e) d := by
  intro hg x hx D hD y hxy u v
  let x' := x ∘ e.symm
  let y' := y ∘ e.symm
  have hIndependent : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x' i.1 i.2) :=
    hx.comp (Equiv.prodCongr e.symm (Equiv.refl (Fin d))) (Equiv.injective _)
  have he : ∀ a b, G.Adj a b → dist (x' a) (x' b) = dist (y' a) (y' b) := by
    intro a b hab
    apply hxy
    simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] using hab
  simpa [x', y'] using hg x' hIndependent D hD y' he (e u) (e v)

theorem rigid_map_iff {n d : ℕ} (e : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    GenericallyUniversallyRigid (G.map e.toEmbedding) d ↔ GenericallyUniversallyRigid G d := by
  constructor
  · intro hg
    have h := rigid_comap e (G.map e.toEmbedding) hg
    change GenericallyUniversallyRigid ((G.map e.toEmbedding).comap e.toEmbedding) d at h
    rwa [SimpleGraph.comap_map_eq] at h
  · intro hg
    rw [← SimpleGraph.comap_symm]
    exact rigid_comap e.symm G hg


theorem binomial_map_perm {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (e : Equiv.Perm (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).map e.simpleGraph =
      SimpleGraph.binomialRandom (Fin n) p := by
  apply Measure.ext_of_singleton
  intro G
  have hpre : e.simpleGraph ⁻¹' ({G} : Set (SimpleGraph (Fin n))) = {e.simpleGraph.symm G} := by
    ext X
    change e.simpleGraph X = G ↔ X = e.simpleGraph.symm G
    constructor
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg e.simpleGraph.symm h
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg e.simpleGraph h
  have hMeas : Measurable e.simpleGraph := fun _ _ => measurable_graph _
  have hCard : (e.simpleGraph.symm G).edgeSet.ncard = G.edgeSet.ncard := by
    change (G.comap e.toEmbedding).edgeSet.ncard = _
    rw [← SimpleGraph.map_symm, SimpleGraph.edgeSet_map,
      Set.ncard_image_of_injective _ e.symm.toEmbedding.sym2Map.injective]
  rw [Measure.map_apply hMeas (measurable_graph _), hpre, SimpleGraph.binomialRandom_singleton,
    SimpleGraph.binomialRandom_singleton, hCard]

theorem common_failure_cylinder {n k d : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (F : SimpleGraph (Fin k)) (f g : Fin k ↪ Fin n) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
    μ.real (Set.Ici (F.map f) \ A) = μ.real (Set.Ici (F.map g) \ A) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have hfg : e.simpleGraph (F.map f) = F.map g := by
    change (F.map f).comap e.symm.toEmbedding = _
    rw [SimpleGraph.comap_symm, SimpleGraph.map_map]
    congr 1
    exact funext he
  have hle (X Y : SimpleGraph (Fin n)) : e.simpleGraph X ≤ e.simpleGraph Y ↔ X ≤ Y := by
    change X.comap e.symm.toEmbedding ≤ Y.comap e.symm.toEmbedding ↔ _
    rw [SimpleGraph.comap_symm, SimpleGraph.comap_symm, SimpleGraph.map_le_iff_le_comap,
      SimpleGraph.comap_map_eq]
  have hA (X : SimpleGraph (Fin n)) : e.simpleGraph X ∈ A ↔ X ∈ A := by
    change GenericallyUniversallyRigid (X.comap e.symm.toEmbedding) d ↔ _
    rw [SimpleGraph.comap_symm]
    exact rigid_map_iff e X
  have hpre : e.simpleGraph ⁻¹' (Set.Ici (F.map g) \ A) = Set.Ici (F.map f) \ A := by
    ext X
    change (F.map g ≤ e.simpleGraph X ∧ e.simpleGraph X ∉ A) ↔ (F.map f ≤ X ∧ X ∉ A)
    rw [← hfg, hle, hA]
  have hMeas : Measurable e.simpleGraph := fun _ _ => measurable_graph _
  change μ.real (Set.Ici (F.map f) \ A) = μ.real (Set.Ici (F.map g) \ A)
  simp only [measureReal_def]
  rw [← hpre, ← Measure.map_apply hMeas (measurable_graph _), binomial_map_perm]

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

open OMA.S_mo_485458

private theorem measure_sum_indicator {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (A : Set (SimpleGraph (Fin n))) [DecidablePred (· ∈ A)] :
    (SimpleGraph.binomialRandom (Fin n) p).real A =
      ∑ G : SimpleGraph (Fin n),
        if G ∈ A then (SimpleGraph.binomialRandom (Fin n) p).real {G} else 0 := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let S := Finset.univ.filter (· ∈ A)
  have hA : A = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp [S]
  have hd : Set.PairwiseDisjoint (S : Set (SimpleGraph (Fin n)))
      (fun G => ({G} : Set (SimpleGraph (Fin n)))) := by
    intro G _ H _ hne
    exact Set.disjoint_singleton.mpr hne
  have hMeas : μ A = ∑ G ∈ S, μ {G} := by
    conv_lhs => rw [hA]
    exact measure_biUnion_finset hd fun G _ => measurable_graph _
  change (μ A).toReal = ∑ G, if G ∈ A then (μ {G}).toReal else 0
  rw [hMeas, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_filter]

/-- The second moment of the copy count certifies a uniform failure probability
for each placement of the motif. -/
theorem failure_from_overlap {n k d : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : SimpleGraph (Fin k))
    (f : Fin k ↪ Fin n) {δ : ℝ} (hδ : 0 ≤ δ) (hp : 0 < (p : ℝ))
    (hA : (rigidityProbability n d p).toReal ≤ 1 - δ)
    (hVar : let q := (p : ℝ) ^ F.edgeSet.ncard
      let m := (Fintype.card (Fin k ↪ Fin n) : ℝ) * q
      (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
        (p : ℝ) ^ ((F.map a).edgeSet ∪ (F.map b).edgeSet).ncard) / m ^ 2 - 1 ≤ (δ / 2) ^ 2) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
    (δ / 2) * μ.real (Set.Ici (F.map f)) ≤ μ.real (Set.Ici (F.map f) \ A) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
  let w : SimpleGraph (Fin n) → ℝ := fun G => μ.real {G}
  let C : (Fin k ↪ Fin n) → SimpleGraph (Fin n) → Prop := fun a G => F.map a ≤ G
  let S := Finset.univ.filter (fun G => G ∈ Aᶜ)
  let L : Finset (Fin k ↪ Fin n) := Finset.univ
  let q := (p : ℝ) ^ F.edgeSet.ncard
  let m := (L.card : ℝ) * q
  have hc_pos : 0 < L.card := Finset.card_pos.mpr ⟨f, Finset.mem_univ _⟩
  have hq : 0 < q := pow_pos hp _
  have hm : m ≠ 0 := (mul_pos (by exact_mod_cast hc_pos) hq).ne'
  have hCylinder (a : Fin k ↪ Fin n) : μ.real (Set.Ici (F.map a)) = q := by
    rw [cylinder_prob, SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ a.sym2Map.injective]
  have hMass : ∑ G, w G = 1 := by
    simpa [μ, w] using (measure_sum_indicator p Set.univ).symm
  have hMean (a : Fin k ↪ Fin n) (_ : a ∈ L) : (∑ G, if C a G then w G else 0) = q := by
    rw [← hCylinder a]
    exact (measure_sum_indicator p (Set.Ici (F.map a))).symm
  have hPair (a b : Fin k ↪ Fin n) :
      (∑ G, if C a G ∧ C b G then w G else 0) =
        (p : ℝ) ^ ((F.map a).edgeSet ∪ (F.map b).edgeSet).ncard := by
    rw [← joint_cylinder_prob]
    exact (measure_sum_indicator p (Set.Ici (F.map a) ∩ Set.Ici (F.map b))).symm
  have hVar' : (∑ G, w G * (1 - (∑ a ∈ L, if C a G then (1 : ℝ) else 0) / m) ^ 2) ≤
      (δ / 2) ^ 2 := by
    rw [normalized_copy_variance Finset.univ L w C q hMass hMean hm]
    simp_rw [hPair]
    exact hVar
  have hVarS : (∑ G ∈ S, w G * (1 - (∑ a ∈ L, if C a G then (1 : ℝ) else 0) / m) ^ 2) ≤
      (δ / 2) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      mul_nonneg measureReal_nonneg (sq_nonneg _)).trans hVar'
  have hS : (∑ G ∈ S, w G) = μ.real Aᶜ := by
    rw [measure_sum_indicator p Aᶜ, Finset.sum_filter]
  have hSlo : δ ≤ ∑ G ∈ S, w G := by
    rw [hS, measureReal_compl (measurable_graph _), probReal_univ]
    change μ.real A ≤ 1 - δ at hA
    linarith
  have hShi : ∑ G ∈ S, w G ≤ 1 :=
    hS.trans_le (by simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ Aᶜ))
  have hSF (a : Fin k ↪ Fin n) (_ : a ∈ L) :
      (∑ G ∈ S, if C a G then w G else 0) = μ.real (Set.Ici (F.map f) \ A) := by
    rw [← common_failure_cylinder p F a f, measure_sum_indicator p (Set.Ici (F.map a) \ A),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hG : G ∈ A <;> simp [hG, C, w, μ]
  change (δ / 2) * μ.real (Set.Ici (F.map f)) ≤ μ.real (Set.Ici (F.map f) \ A)
  rw [show μ.real (Set.Ici (F.map f)) = q from hCylinder f]
  exact common_cylinder_lower S L w C q _ δ hq hc_pos (fun _ _ => measureReal_nonneg) hδ
    hSlo hShi hSF hVarS


/-- Rare motifs can be discarded, and concentrated copy counts control the
conditional failure probability of every placement of the remaining motifs. -/
theorem prune_rare_or_concentrated {n d K : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hp : 0 < (p : ℝ))
    (hA : (rigidityProbability n d p).toReal ≤ 1 - δ)
    (hMotif : ∀ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)),
      let μ := SimpleGraph.binomialRandom (Fin n) p
      let M := Fintype.card (Σ j : Fin (K + 1), SimpleGraph (Fin j.val))
      let q := (p : ℝ) ^ F.edgeSet.ncard
      let m := (Fintype.card (Fin k.val ↪ Fin n) : ℝ) * q
      μ.real (⋃ f : Fin k.val ↪ Fin n, Set.Ici (F.map f)) ≤ δ / (4 * (M : ℝ)) ∨
      (∑ a : Fin k.val ↪ Fin n, ∑ b : Fin k.val ↪ Fin n,
        (p : ℝ) ^ ((F.map a).edgeSet ∪ (F.map b).edgeSet).ncard) / m ^ 2 - 1 ≤ (δ / 2) ^ 2) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
    μ.real {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
        (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
        μ.real (Set.Ici (F.map f) \ A) < (δ / 2) * μ.real (Set.Ici (F.map f))} ≤ δ / 4 := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
  let P := Σ j : Fin (K + 1), SimpleGraph (Fin j.val)
  let M := Fintype.card P
  let Bad (j : P) : Set (SimpleGraph (Fin n)) :=
    ⋃ f : Fin j.1.val ↪ Fin n,
      if μ.real (Set.Ici (j.2.map f) \ A) < (δ / 2) * μ.real (Set.Ici (j.2.map f))
      then Set.Ici (j.2.map f) else ∅
  have hm (j : P) : μ.real (Bad j) ≤ δ / (4 * (M : ℝ)) := by
    rcases hMotif j.1 j.2 with hRare | hVar
    · apply (measureReal_mono _).trans hRare
      refine Set.iUnion_mono fun f => ?_
      split_ifs <;> simp
    · have hEmpty : Bad j = ∅ := by
        ext G
        simp only [Bad, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
        push Not
        intro f
        rw [if_neg (not_lt_of_ge (failure_from_overlap p j.2 f hδ hp hA hVar))]
        simp
      rw [hEmpty, measureReal_empty]
      exact div_nonneg hδ (by positivity)
  have hSub : {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
        (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
        μ.real (Set.Ici (F.map f) \ A) < (δ / 2) * μ.real (Set.Ici (F.map f))} ⊆ ⋃ j : P, Bad j := by
    rintro G ⟨k, F, f, _, hf, hBad⟩
    refine Set.mem_iUnion.mpr ⟨⟨k, F⟩, Set.mem_iUnion.mpr ⟨f, ?_⟩⟩
    simpa only [if_pos hBad, Set.mem_Ici] using hf
  calc
    _ ≤ μ.real (⋃ j : P, Bad j) := measureReal_mono hSub
    _ ≤ ∑ j : P, μ.real (Bad j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : P, δ / (4 * (M : ℝ)) := Finset.sum_le_sum fun j _ => hm j
    _ ≤ δ / 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (M : ℝ) * (δ / (4 * (M : ℝ))) ≤ δ / 4
      by_cases hz : (M : ℝ) = 0
      · simp [hz, div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 4)]
      · field_simp
        <;> linarith

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


open scoped BigOperators Classical

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

theorem count_embeddings_overlap {n k : ℕ} (f : Fin k ↪ Fin n) (S : Set (Fin k)) :
    Nat.card {g : Fin k ↪ Fin n // ∀ a ∈ S, g a ∈ Set.range f} ≤
      k ^ S.ncard * n ^ (Sᶜ).ncard := by
  classical
  let E := Equiv.ofInjective f f.injective
  let T := {g : Fin k ↪ Fin n // ∀ a ∈ S, g a ∈ Set.range f}
  let pack : T → (S → Fin k) × ((Sᶜ : Set (Fin k)) → Fin n) := fun g =>
    (fun i => E.symm ⟨g.val i, g.property i i.property⟩, fun i => g.val i)
  have hi : Function.Injective pack := by
    intro g h e
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases his : i ∈ S
    · have him := congrArg (fun t : (S → Fin k) × ((Sᶜ : Set (Fin k)) → Fin n) =>
        E (t.1 ⟨i, his⟩)) e
      simpa [pack] using congrArg Subtype.val him
    · exact congrArg (fun t : (S → Fin k) × ((Sᶜ : Set (Fin k)) → Fin n) =>
        t.2 ⟨i, his⟩) e
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Set.fintypeCard_eq_ncard] using
    Fintype.card_le_of_injective pack hi

theorem count_embeddings_lower {n k : ℕ} (h : 2 * k ≤ n) :
    ((n : ℝ) / 2) ^ k ≤ (Fintype.card (Fin k ↪ Fin n) : ℝ) := by
  classical
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  calc
    _ = ∏ _i ∈ Finset.range k, ((n : ℝ) / 2)  := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro _ _
        positivity
      · intro i hi
        have hik := Finset.mem_range.mp hi
        have hin : i ≤ n := by omega
        rw [Nat.cast_sub hin]
        have : (2 : ℝ) * i ≤ n := by exact_mod_cast (show 2 * i ≤ n by omega)
        linarith


theorem relative_variance_overlap {n k : ℕ} (F : SimpleGraph (Fin k))
    {p : ℝ} (hp : 0 < p) {f₀ : Fin k ↪ Fin n} :
    let N := (Fintype.card (Fin k ↪ Fin n) : ℝ)
    let q := p ^ F.edgeSet.ncard
    (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
      p ^ ((F.map a).edgeSet ∪ (F.map b).edgeSet).ncard) / (N * q) ^ 2 - 1 =
    (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
      ((1 / p) ^ ((F.map a).edgeSet ∩ (F.map b).edgeSet).ncard - 1)) / N ^ 2 := by
  classical
  let N := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  let q := p ^ F.edgeSet.ncard
  let overlapSize (a b : Fin k ↪ Fin n) := ((F.map a).edgeSet ∩ (F.map b).edgeSet).ncard
  let U (a b : Fin k ↪ Fin n) := ((F.map a).edgeSet ∪ (F.map b).edgeSet).ncard
  have hN : N ≠ 0 := by
    have : Nonempty (Fin k ↪ Fin n) := ⟨f₀⟩
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin k ↪ Fin n) ≠ 0)
  have hq : q ≠ 0 := (pow_pos hp _).ne'
  have hCard (a : Fin k ↪ Fin n) : (F.map a).edgeSet.ncard = F.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ a.sym2Map.injective]
  have hTerm (a b : Fin k ↪ Fin n) : p ^ U a b = q ^ 2 * (1 / p) ^ overlapSize a b := by
    have hUI : U a b + overlapSize a b = F.edgeSet.ncard + F.edgeSet.ncard := by
      dsimp [U, overlapSize]
      rw [Set.ncard_union_add_ncard_inter, hCard, hCard]
    rw [div_pow, one_pow, mul_one_div]
    apply (eq_div_iff (pow_pos hp _).ne').2
    rw [← pow_add, hUI, pow_add, pow_two]
  have hNsum : (∑ _a : Fin k ↪ Fin n, ∑ _b : Fin k ↪ Fin n, (1 : ℝ)) = N ^ 2 := by
    simp [N, Finset.sum_const, nsmul_eq_mul, pow_two]
  change (∑ a, ∑ b, p ^ U a b) / (N * q) ^ 2 - 1 =
    (∑ a, ∑ b, ((1 / p) ^ overlapSize a b - 1)) / N ^ 2
  simp_rw [hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib, hNsum]
  field_simp [hN, hq]


theorem sum_overlap_bound {n k : ℕ} (F : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (t : ℝ) (ht : 1 ≤ t)
    (hSparse : ∀ S : Set (Fin k), (F.induce S).edgeSet.ncard ≤ S.ncard) :
    (∑ g : Fin k ↪ Fin n, (t ^ ((F.map f).edgeSet ∩ (F.map g).edgeSet).ncard - 1)) ≤
      ∑ S : Set (Fin k), if S.Nonempty then
        (k : ℝ) ^ S.ncard * (n : ℝ) ^ (Sᶜ).ncard * t ^ S.ncard else 0 := by
  classical
  let R (g : Fin k ↪ Fin n) := g ⁻¹' Set.range f
  let w (g : Fin k ↪ Fin n) (S : Set (Fin k)) :=
    if S.Nonempty ∧ S ⊆ R g then t ^ S.ncard else 0
  have hw (g : Fin k ↪ Fin n) (S : Set (Fin k)) : 0 ≤ w g S := by
    dsimp [w]
    split_ifs
    · exact pow_nonneg (by linarith) _
    · rfl
  have hI (g : Fin k ↪ Fin n) :
      ((F.map f).edgeSet ∩ (F.map g).edgeSet).ncard ≤ (R g).ncard := by
    rw [Set.inter_comm]
    exact (shared_edge_bound F g f).trans (hSparse (R g))
  calc
    _ ≤ ∑ g : Fin k ↪ Fin n, ∑ S : Set (Fin k), w g S := by
      apply Finset.sum_le_sum
      intro g _
      by_cases hR : (R g).Nonempty
      · have hm := Finset.single_le_sum (f := w g) (fun S _ => hw g S) (Finset.mem_univ (R g))
        simp only [w, hR, Set.Subset.rfl, and_self, if_true] at hm
        exact ((sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ ht (hI g))).trans hm
      · have hRempty : R g = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
        have hI0 : ((F.map f).edgeSet ∩ (F.map g).edgeSet).ncard = 0 :=
          Nat.eq_zero_of_le_zero (by simpa [hRempty] using hI g)
        simpa only [hI0, pow_zero, sub_self] using Finset.sum_nonneg (fun S _ => hw g S)
    _ = ∑ S : Set (Fin k), ∑ g : Fin k ↪ Fin n, w g S := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : S.Nonempty
      · simp only [w, hS, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hCard := count_embeddings_overlap f S
        have hCard' : (Finset.univ.filter (fun g : Fin k ↪ Fin n => S ⊆ R g)).card ≤
            k ^ S.ncard * n ^ (Sᶜ).ncard := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hCard
          simpa only [R, Set.subset_def, Set.mem_preimage] using hCard
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans ht) _)
        exact_mod_cast hCard'
      · simp [w, hS]


theorem relative_variance_sparse_bound {n k : ℕ} (F : SimpleGraph (Fin k))
    (f : Fin k ↪ Fin n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hn : 0 < n) (hnk : 2 * k ≤ n) (hpk : (k : ℝ) ≤ (n : ℝ) * p)
    (hSparse : ∀ S : Set (Fin k), (F.induce S).edgeSet.ncard ≤ S.ncard) :
    let N := (Fintype.card (Fin k ↪ Fin n) : ℝ)
    let q := p ^ F.edgeSet.ncard
    (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n,
      p ^ ((F.map a).edgeSet ∪ (F.map b).edgeSet).ncard) / (N * q) ^ 2 - 1 ≤
      4 ^ k * ((k : ℝ) / ((n : ℝ) * p)) := by
  classical
  let N := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  let t := 1 / p
  let r := (k : ℝ) / ((n : ℝ) * p)
  let B := (2 : ℝ) ^ k * ((n : ℝ) ^ k * r)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 hpk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ t := (le_div_iff₀ hp).2 (by simpa using hp1)
  have hN : 0 < N := by
    have : Nonempty (Fin k ↪ Fin n) := ⟨f⟩
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k ↪ Fin n))
  have hS (S : Set (Fin k)) :
      (if S.Nonempty then (k : ℝ) ^ S.ncard * (n : ℝ) ^ (Sᶜ).ncard * t ^ S.ncard else 0) ≤
        (n : ℝ) ^ k * r := by
    by_cases hne : S.Nonempty
    · rw [if_pos hne]
      have hs : 1 ≤ S.ncard := Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt ((Set.ncard_pos (s := S)).mpr hne))
      have hks := Set.ncard_add_ncard_compl S
      simp only [Nat.card_fin] at hks
      have heq :
          (k : ℝ) ^ S.ncard * (n : ℝ) ^ (Sᶜ).ncard * t ^ S.ncard =
            (n : ℝ) ^ k * r ^ S.ncard := by
        rw [show r = (k : ℝ) * t / (n : ℝ) from by dsimp [r, t]; ring]
        have hscaled : ((k : ℝ) * t / (n : ℝ)) ^ S.ncard =
            ((k : ℝ) ^ S.ncard * t ^ S.ncard) / (n : ℝ) ^ S.ncard := by rw [div_pow, mul_pow]
        rw [hscaled, ← mul_div_assoc, eq_div_iff (pow_pos hn' _).ne']
        calc
          _ = (n : ℝ) ^ (S.ncard + (Sᶜ).ncard) *
              ((k : ℝ) ^ S.ncard * t ^ S.ncard) := by rw [pow_add]; ring
          _ = _ := by rw [hks]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one hr0 hr1 hs) (by positivity)
    · rw [if_neg hne]
      exact mul_nonneg (by positivity) hr0
  have hB (a : Fin k ↪ Fin n) :
      (∑ b : Fin k ↪ Fin n, (t ^ ((F.map a).edgeSet ∩ (F.map b).edgeSet).ncard - 1)) ≤ B := by
    refine (sum_overlap_bound F a t ht hSparse).trans ?_
    calc
      _ ≤ ∑ _S : Set (Fin k), (n : ℝ) ^ k * r := Finset.sum_le_sum fun S _ => hS S
      _ = B := by simp [B, Finset.sum_const, nsmul_eq_mul, Fintype.card_set]
  dsimp only
  rw [relative_variance_overlap F hp (f₀ := f)]
  change (∑ a : Fin k ↪ Fin n, ∑ b : Fin k ↪ Fin n, (t ^ ((F.map a).edgeSet ∩ (F.map b).edgeSet).ncard - 1)) / N ^ 2 ≤ _
  calc
    _ ≤ (N * B) / N ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ ∑ _a : Fin k ↪ Fin n, B := Finset.sum_le_sum fun a _ => hB a
        _ = N * B := by simp [N, Finset.sum_const, nsmul_eq_mul]
    _ = B / N := by field_simp
    _ ≤ B / ((n : ℝ) / 2) ^ k :=
      div_le_div_of_nonneg_left (by dsimp [B]; positivity) (pow_pos (by positivity) _)
        (count_embeddings_lower hnk)
    _ = _ := by
      change (2 ^ k * ((n : ℝ) ^ k * r)) / ((n : ℝ) / 2) ^ k = 4 ^ k * r
      rw [div_pow, show (4 : ℝ) = 2 * 2 from by norm_num, mul_pow]
      field_simp
      <;> ring

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

theorem induced_cylinder_count_bound {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (F : SimpleGraph (Fin k)) (S : Set (Fin k)) :
    (SimpleGraph.binomialRandom (Fin n) p).real
        (⋃ f : Fin k ↪ Fin n, Set.Ici (F.map f)) ≤
      (n : ℝ) ^ S.ncard * (p : ℝ) ^ (F.induce S).edgeSet.ncard := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let e : S ↪ Fin k := Function.Embedding.subtype (· ∈ S)
  have hSub : (⋃ f : Fin k ↪ Fin n, Set.Ici (F.map f)) ⊆
      ⋃ g : S ↪ Fin n, Set.Ici ((F.induce S).map g) := by
    intro G hG
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hG
    apply Set.mem_iUnion.mpr
    refine ⟨e.trans f, ?_⟩
    change (F.induce S).map (e.trans f) ≤ G
    rw [SimpleGraph.map_le_iff_le_comap]
    intro a b hab
    exact hf ((SimpleGraph.map_adj_apply).2 hab)
  have hCard (g : S ↪ Fin n) :
      ((F.induce S).map g).edgeSet.ncard = (F.induce S).edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ g.sym2Map.injective]
  have hNum : Fintype.card (S ↪ Fin n) ≤ n ^ S.ncard := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Set.fintypeCard_eq_ncard] using
      Fintype.card_le_of_injective (fun f : S ↪ Fin n => (f : S → Fin n)) Function.Embedding.coe_injective
  calc
    _ ≤ μ.real (⋃ g : S ↪ Fin n, Set.Ici ((F.induce S).map g)) := measureReal_mono hSub
    _ ≤ ∑ g : S ↪ Fin n, μ.real (Set.Ici ((F.induce S).map g)) := measureReal_iUnion_fintype_le _
    _ = (Fintype.card (S ↪ Fin n) : ℝ) * (p : ℝ) ^ (F.induce S).edgeSet.ncard := by
      simp_rw [μ, cylinder_prob, hCard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hNum) (pow_nonneg p.property.1 _)

theorem induced_dense_rare {n k K : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (F : SimpleGraph (Fin k)) (S : Set (Fin k)) (hk : k ≤ K)
    (hK : 2 ≤ K) (hn : 1 ≤ n) (hDense : S.ncard < (F.induce S).edgeSet.ncard)
    (hp : (p : ℝ) ≤ (n : ℝ) ^ (-1 + 1 / (2 * (K : ℝ)))) :
    (SimpleGraph.binomialRandom (Fin n) p).real
        (⋃ f : Fin k ↪ Fin n, Set.Ici (F.map f)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  let v := S.ncard
  let e := (F.induce S).edgeSet.ncard
  let a : ℝ := -1 + 1 / (2 * (K : ℝ))
  let N : ℝ := n
  have hN1 : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hvK : v ≤ K := (Set.ncard_le_card S).trans (by simpa using hk)
  have hKR : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hvKR : (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast hvK
  have ha : (v : ℝ) + a * (v + 1 : ℝ) ≤ -(1 / 4 : ℝ) := by
    have hd : 0 < 2 * (K : ℝ) := by positivity
    have hfrac : ((v : ℝ) + 1) / (2 * (K : ℝ)) ≤ 3 / 4 := by
      apply (div_le_iff₀ hd).2
      linarith
    calc
      _ = -1 + ((v : ℝ) + 1) / (2 * (K : ℝ)) := by dsimp [a]; ring
      _ ≤ _ := by linarith
  calc
    _ ≤ N ^ v * (p : ℝ) ^ e := induced_cylinder_count_bound p F S
    _ ≤ N ^ v * (p : ℝ) ^ (v + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hDense) (by positivity)
    _ ≤ N ^ v * (N ^ a) ^ (v + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp _) (by positivity)
    _ = N ^ ((v : ℝ) + a * (v + 1 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_natCast, ← Real.rpow_add hN0]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 ha

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3


open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

open OMA.S_mo_485458

/-- The planted-graph estimate in the sparse part of the probability window.
Here a bounded motif either has a rare dense subgraph or has small relative
variance for its copy count. -/
theorem bad_cylinders_sparse_window (d K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      Real.log (n : ℝ) / (2 * (n : ℝ)) < (p : ℝ) →
      (p : ℝ) ≤ (n : ℝ) ^ (-1 + 1 / (2 * ((K + 2 : ℕ) : ℝ))) →
      (rigidityProbability n d p).toReal ≤ 1 - δ →
      let μ := SimpleGraph.binomialRandom (Fin n) p
      let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
      μ.real {G | ∃ (k : Fin (K + 1)) (F : SimpleGraph (Fin k.val)) (f : Fin k.val ↪ Fin n),
          (∃ u v, F.Adj u v) ∧ F.map f ≤ G ∧
          μ.real (Set.Ici (F.map f) \ A) < (δ / 2) * μ.real (Set.Ici (F.map f))} ≤ δ / 4 := by
  classical
  let M := Fintype.card (Σ j : Fin (K + 1), SimpleGraph (Fin j.val))
  let K' := K + 2
  let B := max (K' : ℝ) (4 ^ K' * (K' : ℝ) / (δ / 2) ^ 2)
  have hM : 0 < (M : ℝ) := by
    have h : Nonempty (Σ j : Fin (K + 1), SimpleGraph (Fin j.val)) := ⟨⟨0, ⊥⟩⟩
    have hcard : 0 < M := Fintype.card_pos
    exact_mod_cast hcard
  have hε : 0 < δ / (4 * (M : ℝ)) := by positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hLog.eventually_ge_atTop (2 * B))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hPow.eventually_le_const hε)
  refine ⟨max (2 * K') (max N₁ N₂), ?_⟩
  intro n hn p hpLo hpHi hA
  have hn' : 2 * K' ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hlog := hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hsmall := hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnpB : B ≤ (n : ℝ) * (p : ℝ) := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp hpLo
    linarith
  have hKnp : (K' : ℝ) ≤ (n : ℝ) * (p : ℝ) := (le_max_left _ _).trans hnpB
  have hp : 0 < (p : ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (by dsimp [K']; positivity : 0 < (K' : ℝ)) hKnp) hnR.le
  apply prune_rare_or_concentrated p hδ.le hp hA
  intro k F
  have hk : k.val ≤ K' := by dsimp [K']; omega
  by_cases hSparse : ∀ S : Set (Fin k.val), (F.induce S).edgeSet.ncard ≤ S.ncard
  · right
    have hkR : (k.val : ℝ) ≤ K' := by exact_mod_cast hk
    have hkn : 2 * k.val ≤ n := le_trans (by omega : 2 * k.val ≤ 2 * K') hn'
    let f : Fin k.val ↪ Fin n := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    refine (relative_variance_sparse_bound F f hp p.property.2 hnpos hkn (hkR.trans hKnp) hSparse).trans ?_
    have hPos : 0 < (n : ℝ) * (p : ℝ) := mul_pos hnR hp
    have hsq : 0 < (δ / 2) ^ 2 := by positivity
    have hBound : 4 ^ K' * (K' : ℝ) / (δ / 2) ^ 2 ≤ (n : ℝ) * (p : ℝ) :=
      (le_max_right _ _).trans hnpB
    calc
      _ ≤ 4 ^ K' * ((K' : ℝ) / ((n : ℝ) * (p : ℝ))) := by
        exact mul_le_mul
          (pow_le_pow_right₀ (by norm_num) hk)
          (div_le_div_of_nonneg_right hkR hPos.le) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hPos).2
        exact (div_le_iff₀ hsq).mp hBound |>.trans_eq (mul_comm _ _)
  · left
    push Not at hSparse
    obtain ⟨S, hS⟩ := hSparse
    exact (induced_dense_rare p F S hk (by dsimp [K']; omega) (by omega) hS hpHi).trans hsmall

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1.H3 :=
  fun d K δ hδ => OMA.P_mo_485458_R1_H3_R1_H3_R1_H3.bad_cylinders_sparse_window d K hδ
