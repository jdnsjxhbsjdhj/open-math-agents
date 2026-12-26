import OMAReductions.R_mo_485458_R1_H3_R1
import Mathlib

-- Credit: @longvvy

open OMA.S_mo_485458 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace BurnRigidity

variable {n d D : ℕ}

private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

-- Specializing the base point to zero and the others to the standard basis
-- shows that the determinant polynomial is nonzero.
private lemma spans (x : Fin n → E d)
    (hx : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2))
    (a : Fin n) (b : Fin d → Fin n) (hb : Function.Injective b) (ha : ∀ i, a ≠ b i) :
    Submodule.span ℝ (Set.range fun i => x (b i) - x a) = ⊤ := by
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin d) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X (b i, j) - MvPolynomial.X (a, j)
  let f := MvPolynomial.aeval (R := ℚ)
    (fun t : Fin n × Fin d => if t.1 = b t.2 then (1 : ℚ) else 0)
  have hf : f.mapMatrix M = 1 := by
    ext i j
    change f (MvPolynomial.X (b i, j) - MvPolynomial.X (a, j)) = _
    simp [f, ha, hb.eq_iff, Matrix.one_apply]
  have hM : M.det ≠ 0 := by
    intro h
    have h' := congrArg f h
    rw [AlgHom.map_det, hf, Matrix.det_one, map_zero] at h'
    exact one_ne_zero h'
  let g := MvPolynomial.aeval (R := ℚ) (fun t : Fin n × Fin d => x t.1 t.2)
  have hg : (g.mapMatrix M).det ≠ 0 := by
    rw [← AlgHom.map_det]
    exact fun h => hM ((algebraicIndependent_iff_injective_aeval.mp hx) (h.trans (map_zero g).symm))
  have he : g.mapMatrix M = Matrix.of (fun i j => x (b i) j - x a j) := by
    ext i j
    change g (MvPolynomial.X (b i, j) - MvPolynomial.X (a, j)) = x (b i) j - x a j
    simp [g]
  rw [he] at hg
  apply LinearIndependent.span_eq_top_of_card_eq_finrank' _ (by simp [E])
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  exact Matrix.linearIndependent_rows_of_det_ne_zero hg

-- The same linear combination of the new anchors has zero squared
-- distance to the new point, even if the ambient dimension has increased.
private lemma transfer (A : Fin d → E d) (B : Fin d → E D)
    (u v : E d) (U V : E D)
    (hs : Submodule.span ℝ (Set.range A) = ⊤)
    (hg : ∀ i j, ⟪A i, A j⟫ = ⟪B i, B j⟫)
    (hu : ∀ i, ⟪A i, u⟫ = ⟪B i, U⟫)
    (hv : ∀ i, ⟪A i, v⟫ = ⟪B i, V⟫)
    (hn : ‖u‖ = ‖U‖) : ⟪u, v⟫ = ⟪U, V⟫ := by
  have hm : u ∈ Submodule.span ℝ (Set.range A) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  let z := ∑ i, c i • B i
  have h (w : E d) (W : E D) (hw : ∀ i, ⟪A i, w⟫ = ⟪B i, W⟫) :
      ⟪u, w⟫ = ⟪z, W⟫ := by
    rw [← hc]
    simp only [z, sum_inner, real_inner_smul_left, hw]
  have hz : ⟪u, u⟫ = ⟪z, z⟫ := by
    apply h
    intro i
    rw [← hc]
    simp only [z, inner_sum, real_inner_smul_right, hg]
  have hzU := h u U hu
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn] at hz
  rw [real_inner_self_eq_norm_sq, hn] at hzU
  have he : z = U := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real]
    linarith only [hz, hzU]
  exact (h v V hv).trans (by rw [he])

private lemma polar (x : Fin n → E d) (y : Fin n → E D) (a i j : Fin n)
    (hi : dist (x i) (x a) = dist (y i) (y a))
    (hj : dist (x j) (x a) = dist (y j) (y a))
    (hij : dist (x i) (x j) = dist (y i) (y j)) :
    ⟪x i - x a, x j - x a⟫ = ⟪y i - y a, y j - y a⟫ := by
  simp only [dist_eq_norm] at hi hj hij
  have h := norm_sub_sq_real (x i - x a) (x j - x a)
  have k := norm_sub_sq_real (y i - y a) (y j - y a)
  rw [sub_sub_sub_cancel_right, hi, hj, hij] at h
  rw [sub_sub_sub_cancel_right] at k
  linarith only [h, k]

private def Extend (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.card ≤ k → ∃ w, ∀ t ∈ s, G.Adj w t

private lemma nextPoint {G : SimpleGraph (Fin n)} (h : Extend G (d + 2))
    (u v : Fin n) (s : Finset (Fin n)) (hs : s.card ≤ d) :
    ∃ w, G.Adj w u ∧ G.Adj w v ∧ ∀ t ∈ s, G.Adj w t := by
  obtain ⟨w, hw⟩ := h (insert u (insert v s)) (by
    have := Finset.card_insert_le u (insert v s)
    have := Finset.card_insert_le v s
    omega)
  exact ⟨w, hw _ (by simp), hw _ (by simp), fun t ht => hw t (by simp [ht])⟩

private lemma anchors {G : SimpleGraph (Fin n)} (h : Extend G (d + 2))
    (u v : Fin n) :
    ∃ (a : Fin n) (b : Fin d → Fin n), Function.Injective b ∧
      G.Adj a u ∧ G.Adj a v ∧ (∀ i, G.Adj a (b i)) ∧
      (∀ i, G.Adj (b i) u) ∧ (∀ i, G.Adj (b i) v) ∧
      ∀ i j, i ≠ j → G.Adj (b i) (b j) := by
  have build (k : ℕ) (hk : k ≤ d) :
      ∃ s : Finset (Fin n), s.card = k ∧ (∀ t ∈ s, G.Adj t u ∧ G.Adj t v) ∧
        ∀ t ∈ s, ∀ r ∈ s, t ≠ r → G.Adj t r := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, huv, hc⟩ := ih (by omega)
      obtain ⟨w, hu, hv, hw⟩ := nextPoint h u v s (by omega)
      have hn : w ∉ s := fun hw' => (hw w hw').ne rfl
      refine ⟨insert w s, by rw [Finset.card_insert_of_notMem hn, hs], ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hu, hv⟩
        · exact huv t ht
      · intro t ht r hr htr
        rcases Finset.mem_insert.mp ht with ht' | ht'
        · subst t
          exact hw r ((Finset.mem_insert.mp hr).resolve_left (Ne.symm htr))
        · rcases Finset.mem_insert.mp hr with hr' | hr'
          · subst r
            exact (hw _ ht').symm
          · exact hc _ ht' _ hr' htr
  obtain ⟨s, hs, huv, hc⟩ := build d le_rfl
  obtain ⟨a, hu, hv, ha⟩ := nextPoint h u v s hs.le
  let e := (Finset.equivFinOfCardEq hs).symm
  let b : Fin d → Fin n := fun i => (e i).val
  have hb : Function.Injective b := fun _ _ he => e.injective (Subtype.ext he)
  exact ⟨a, b, hb, hu, hv, fun i => ha _ (e i).property,
    fun i => (huv _ (e i).property).1, fun i => (huv _ (e i).property).2,
    fun i j hij => hc _ (e i).property _ (e j).property (hb.ne hij)⟩

private lemma rigid {G : SimpleGraph (Fin n)} (h : Extend G (d + 2)) :
    GenericallyUniversallyRigid G d := by
  intro x hx D _ y hy u v
  obtain ⟨a, b, hb, au, av, ab, bu, bv, bb⟩ := anchors h u v
  have hba (i) := hy _ _ (ab i).symm
  have hua := hy _ _ au.symm
  have hva := hy _ _ av.symm
  have hg (i j) : ⟪x (b i) - x a, x (b j) - x a⟫ =
      ⟪y (b i) - y a, y (b j) - y a⟫ := by
    apply polar x y a _ _ (hba i) (hba j)
    by_cases hij : i = j
    · simp [hij]
    · exact hy _ _ (bb i j hij)
  have hu (i) := polar x y a _ _ (hba i) hua (hy _ _ (bu i))
  have hv (i) := polar x y a _ _ (hba i) hva (hy _ _ (bv i))
  simp only [dist_eq_norm] at hua hva ⊢
  have ht := transfer (fun i => x (b i) - x a) (fun i => y (b i) - y a)
    (x u - x a) (x v - x a) (y u - y a) (y v - y a)
    (spans x hx a b hb (fun i => (ab i).ne)) hg hu hv hua
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_sub_sub_cancel_right (x u) (x v) (x a),
    ← sub_sub_sub_cancel_right (y u) (y v) (y a), norm_sub_sq_real,
    norm_sub_sq_real (y u - y a) (y v - y a),
    ht, hua, hva]

private abbrev Prob := Set.Icc (0 : ℝ) 1

private lemma measurableGraph (s : Set (SimpleGraph (Fin n))) : MeasurableSet s := by
  have he : s = SimpleGraph.edgeSet ⁻¹' (SimpleGraph.edgeSet '' s) :=
    (Set.preimage_image_eq _ SimpleGraph.measurableEmbedding_edgeSet.injective).symm
  rw [he]
  exact SimpleGraph.measurableEmbedding_edgeSet.measurable
    (Set.to_countable _).measurableSet

private lemma allEdges (p : Prob) (F : Finset (Sym2 (Fin n)))
    (hF : ∀ e ∈ F, e ∉ Sym2.diagSet) :
    SimpleGraph.binomialRandom (Fin n) p {G | ∀ e ∈ F, e ∈ G.edgeSet} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ F.card := by
  rw [SimpleGraph.binomialRandom_eq_map, Measure.map_apply
    SimpleGraph.measurable_fromEdgeSet (measurableGraph _), setBernoulli_apply']
  have he : (fun f : Sym2 (Fin n) → Prop => {e | f e}) ⁻¹'
      (SimpleGraph.fromEdgeSet ⁻¹' {G : SimpleGraph (Fin n) | ∀ e ∈ F, e ∈ G.edgeSet}) =
      (F : Set (Sym2 (Fin n))).pi (fun _ => {True}) := by
    ext f
    simp +contextual [Set.mem_pi, SimpleGraph.edgeSet_fromEdgeSet, hF]
  rw [he, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun e he => ?_
  simp [hF e he, Set.indicator]

-- The stars with centers outside s use disjoint sets of edges.
private def starEvent (s : Finset (Fin n)) (i : ↥(sᶜ : Finset (Fin n))) :
    Set (SimpleGraph (Fin n)) := {G | ∀ v ∈ s, G.Adj i.val v}

private lemma stars (p : Prob) (s : Finset (Fin n)) (t : Finset ↥(sᶜ : Finset (Fin n))) :
    SimpleGraph.binomialRandom (Fin n) p (⋂ i ∈ t, starEvent s i) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ (t.card * s.card) := by
  let f : ↥(sᶜ : Finset (Fin n)) × Fin n → Sym2 (Fin n) := fun q => s(q.1.val, q.2)
  have hout (i : ↥(sᶜ : Finset (Fin n))) := Finset.mem_compl.mp i.property
  have hinj : Set.InjOn f ↑(t ×ˢ s) := by
    rintro ⟨i, u⟩ _ ⟨j, v⟩ hj hij
    rcases Sym2.eq_iff.mp hij with ⟨h, rfl⟩ | ⟨h, _⟩
    · exact Prod.ext (Subtype.ext h) rfl
    · exact (hout i (h.symm ▸ (Finset.mem_product.mp hj).2)).elim
  have hF : ∀ e ∈ (t ×ˢ s).image f, e ∉ Sym2.diagSet := by
    intro e he
    obtain ⟨⟨i, u⟩, h, rfl⟩ := Finset.mem_image.mp he
    change ¬ s(i.val, u).IsDiag
    rw [Sym2.mk_isDiag_iff]
    exact fun h' => hout i (h'.symm ▸ (Finset.mem_product.mp h).2)
  have he : (⋂ i ∈ t, starEvent s i) =
      {G : SimpleGraph (Fin n) | ∀ e ∈ (t ×ˢ s).image f, e ∈ G.edgeSet} := by
    ext G
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h e he
      obtain ⟨⟨i, u⟩, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hi, hu⟩ := Finset.mem_product.mp hq
      exact h i hi u hu
    · intro h i hi u hu
      exact h _ (Finset.mem_image_of_mem (a := (i, u)) f (Finset.mem_product.mpr ⟨hi, hu⟩))
  rw [he, allEdges p _ hF, Finset.card_image_of_injOn hinj, Finset.card_product]

private def miss (s : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  ⋂ i, (starEvent s i)ᶜ

private lemma missProb (p : Prob) (s : Finset (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real (miss s) =
      (1 - (p : ℝ) ^ s.card) ^ (n - s.card) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have hs (i : ↥(sᶜ : Finset (Fin n))) :
      μ (starEvent s i) = (unitInterval.toNNReal p : ℝ≥0∞) ^ s.card := by
    simpa [μ] using stars p s {i}
  have hi : iIndepSet (starEvent s) μ := by
    apply (iIndepSet_iff_meas_biInter (fun i => measurableGraph _)).mpr
    intro t
    simp only [hs, Finset.prod_const]
    rw [← pow_mul, Nat.mul_comm s.card t.card]
    exact stars p s t
  have hc (i : ↥(sᶜ : Finset (Fin n))) :
      (μ ((starEvent s i)ᶜ)).toReal = 1 - (p : ℝ) ^ s.card := by
    change μ.real _ = _
    rw [measureReal_compl (measurableGraph _), probReal_univ, measureReal_def, hs]
    simp
  have he := (iIndepSet_iff _ _).mp hi Finset.univ (f := fun i => (starEvent s i)ᶜ)
    (fun i _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (starEvent s i))).compl)
  simp only [Finset.mem_univ, Set.iInter_true] at he
  change (μ (⋂ i, (starEvent s i)ᶜ)).toReal = _
  rw [he, ENNReal.toReal_prod]
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin]

private lemma unionBound (p : Prob) (hn : d + 2 ≤ n) :
    1 - (rigidityProbability n d p).toReal ≤
      (n : ℝ) ^ (d + 2) * (1 - (p : ℝ) ^ (d + 2)) ^ (n - (d + 2)) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A := {G : SimpleGraph (Fin n) | GenericallyUniversallyRigid G d}
  let L := Finset.powersetCard (d + 2) (Finset.univ : Finset (Fin n))
  have hsub : Aᶜ ⊆ ⋃ s ∈ L, miss s := by
    intro G hG
    by_contra h
    apply hG
    apply rigid
    intro s hs
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ s) hs (by simpa using hn)
    have htL : t ∈ L := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩
    have hm : G ∉ miss t := fun hg => h (Set.mem_iUnion₂.mpr ⟨t, htL, hg⟩)
    unfold miss at hm
    simp only [Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hm
    obtain ⟨i, hi⟩ := hm
    exact ⟨i.val, fun v hv => hi v (hst hv)⟩
  let q := (1 - (p : ℝ) ^ (d + 2)) ^ (n - (d + 2))
  have hq : 0 ≤ q := pow_nonneg
    (sub_nonneg.mpr (pow_le_one₀ p.property.1 p.property.2)) _
  calc
    _ = μ.real Aᶜ := by rw [measureReal_compl (measurableGraph _), probReal_univ]; rfl
    _ ≤ μ.real (⋃ s ∈ L, miss s) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ s ∈ L, μ.real (miss s) := measureReal_biUnion_finset_le L miss
    _ = ∑ _s ∈ L, q := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [show μ = SimpleGraph.binomialRandom (Fin n) p from rfl, missProb,
        (Finset.mem_powersetCard.mp hs).2]
      <;> rfl
    _ = (n.choose (d + 2) : ℝ) * q := by simp [L]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (d + 2)) hq

-- Uniformly for d ≥ 1, the expected number of possible extensions
-- of a (d+2)-set is at least n^(1/4)/2 once n ≥ 2(d+2).
private lemma tailBound (hd : 0 < d) (hn : 2 * (d + 2) ≤ n) (p : Prob)
    (hp : (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) ≤ (p : ℝ)) :
    (1 - (p : ℝ) ^ (d + 2)) ^ (n - (d + 2)) ≤
      Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : -(3 / 4 : ℝ) ≤ -(1 : ℝ) / (4 * d) * ((d + 2 : ℕ) : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * d)]
    linarith
  have hp' : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (p : ℝ) ^ (d + 2) := by
    refine (Real.rpow_le_rpow_of_exponent_le hn1 he).trans ?_
    rw [Real.rpow_mul_natCast hn0.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hp _
  have hc : (n : ℝ) / 2 ≤ ((n - (d + 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : d + 2 ≤ n)]
    have hh : (2 : ℝ) * ((d + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hh]
  have hm := mul_le_mul hc hp' (Real.rpow_nonneg hn0.le _) (by positivity)
  have heq : (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(3 / 4 : ℝ)) * n := by
    rw [← Real.rpow_add_one hn0.ne']
    norm_num
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ p.property.1 p.property.2))
    (show 1 - (p : ℝ) ^ (d + 2) ≤ Real.exp (-((p : ℝ) ^ (d + 2))) by
      rw [sub_eq_add_neg, add_comm]
      exact Real.add_one_le_exp _) (n - (d + 2))).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, heq]
  linarith only [hm]

private lemma decays (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k *
      Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 * (k : ℝ))
    (1 / 2) (by norm_num)).comp ht).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n),
    show (1 / 4 : ℝ) * (4 * (k : ℝ)) = k by ring, Real.rpow_natCast]

end BurnRigidity

open BurnRigidity

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1.H2 := by
  intro d hd δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((decays (d + 2)).eventually (gt_mem_nhds hδ))
  refine ⟨max N (2 * (d + 2)), fun n hn p hp => ?_⟩
  obtain ⟨hnN, hn2⟩ := max_le_iff.mp hn
  have hb := (unionBound (d := d) p (by omega : d + 2 ≤ n)).trans
    (mul_le_mul_of_nonneg_left (tailBound hd hn2 p hp) (by positivity))
  have hlt : 1 - (rigidityProbability n d p).toReal < δ := hb.trans_lt (hN n hnN)
  linarith only [hlt]
