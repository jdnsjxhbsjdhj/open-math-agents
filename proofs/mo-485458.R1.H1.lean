import OMAReductions.R_mo_485458_R1
import Mathlib

-- Credit: @longvvy

/-! Basic regularity of `rigidityProbability` for `mo-485458.R1.H1`. -/

namespace OMA_mo_485458_R1_H1

open Filter MeasureTheory SimpleGraph unitInterval
open scoped ENNReal Topology

/- ### Part 1: Monotonicity and isomorphism-invariance of `GenericallyUniversallyRigid` -/

private lemma genericallyUniversallyRigid_mono {n d : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (hle : G₁ ≤ G₂) (hG₁ : OMA.S_mo_485458.GenericallyUniversallyRigid G₁ d) :
    OMA.S_mo_485458.GenericallyUniversallyRigid G₂ d := by
  intro x hx D hD y hy
  exact hG₁ x hx D hD y (fun u v huv => hy u v (hle huv))

private lemma genericallyUniversallyRigid_comap {n d : ℕ} (e : Fin n ≃ Fin n)
    (G : SimpleGraph (Fin n)) (hG : OMA.S_mo_485458.GenericallyUniversallyRigid G d) :
    OMA.S_mo_485458.GenericallyUniversallyRigid (G.comap e) d := by
  intro x hx D hD y hy u v
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun i => x (e.symm i)
  let y' : Fin n → EuclideanSpace ℝ (Fin D) := fun i => y (e.symm i)
  have hx' : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x' i.1 i.2) := by
    let τ : Fin n × Fin d ≃ Fin n × Fin d := Equiv.prodCongr e.symm (Equiv.refl (Fin d))
    exact hx.comp τ τ.injective
  have hy' : ∀ a b, G.Adj a b → dist (x' a) (x' b) = dist (y' a) (y' b) := by
    intro a b hab
    have hcomap : (G.comap e).Adj (e.symm a) (e.symm b) := by
      simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply]
      exact hab
    exact hy (e.symm a) (e.symm b) hcomap
  have hall := hG x' hx' D hD y' hy' (e u) (e v)
  simpa [x', y'] using hall

/- ### Part 2: Existence of a finite algebraically independent family in `ℝ` over `ℚ` -/

private lemma exists_algebraicIndependent_fin :
    ∀ m : ℕ, ∃ f : Fin m → ℝ, AlgebraicIndependent ℚ f
  | 0 => ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℝ).injective⟩
  | m + 1 => by
      obtain ⟨f, hf⟩ := exists_algebraicIndependent_fin m
      let S : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range f)
      have hS_count : Countable S := by
        have hMv_count : Countable (MvPolynomial (Fin m) ℚ) :=
          Function.Injective.countable (f := AddMonoidAlgebra.coeff)
            (fun ⟨_⟩ ⟨_⟩ h => congrArg AddMonoidAlgebra.ofCoeff h)
        have hsurj : Function.Surjective
            (fun p : MvPolynomial (Fin m) ℚ =>
              (⟨MvPolynomial.aeval f p, by
                dsimp only [S]
                rw [Algebra.adjoin_range_eq_range_aeval]
                exact ⟨p, rfl⟩⟩ : S)) := by
          rintro ⟨a, ha⟩
          dsimp only [S] at ha
          rw [Algebra.adjoin_range_eq_range_aeval] at ha
          rcases ha with ⟨p, rfl⟩
          exact ⟨p, rfl⟩
        exact Function.Surjective.countable hsurj
      have hPoly_count : Countable (Polynomial S) :=
        Function.Injective.countable (f := fun p : Polynomial S => p.toFinsupp.coeff)
          (fun a b h => Polynomial.ext fun k => congrArg (fun u : ℕ →₀ S => u k) h)
      have halg_count : Set.Countable {r : ℝ | IsAlgebraic S r} := by
        have hsub : {r : ℝ | IsAlgebraic S r} ⊆
            ⋃ p : {p : Polynomial S // p ≠ 0}, {r : ℝ | Polynomial.aeval r p.1 = 0} := by
          rintro r ⟨p, hp0, hpr⟩
          exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpr⟩
        refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
        have hmap_ne : p.1.map (algebraMap S ℝ) ≠ 0 := by
          intro h0
          apply p.2
          exact Polynomial.map_injective (algebraMap S ℝ) Subtype.val_injective (by simpa using h0)
        have hfin : {r : ℝ | Polynomial.aeval r p.1 = 0}.Finite := by
          refine Set.Finite.subset (p.1.map (algebraMap S ℝ)).roots.toFinset.finite_toSet ?_
          intro r hr
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
            Polynomial.IsRoot]
          change Polynomial.aeval r p.1 = 0 at hr
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hr
          exact hr
        exact hfin.countable
      have hex_tr : ∃ a : ℝ, Transcendental S a := by
        by_contra hall
        push Not at hall
        have huniv : (Set.univ : Set ℝ) ⊆ {r : ℝ | IsAlgebraic S r} := by
          intro r _
          by_contra hnot
          exact hall r hnot
        have hc : Set.Countable (Set.univ : Set ℝ) := halg_count.mono huniv
        have hcr : Countable ℝ := (Set.countable_univ_iff).mp hc
        exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hcr
      obtain ⟨a, ha⟩ := hex_tr
      have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin m) => o.elim a f) :=
        (hf.option_iff_transcendental a).mpr ha
      let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
      exact ⟨(fun o : Option (Fin m) => o.elim a f) ∘ e, hopt.comp e e.injective⟩

/- ### Part 3: Boundary values at `p = 0` and `p = 1` -/

private lemma not_genericallyUniversallyRigid_bot {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    ¬ OMA.S_mo_485458.GenericallyUniversallyRigid (⊥ : SimpleGraph (Fin n)) d := by
  intro hbot
  let e : Fin n × Fin d ≃ Fin (Fintype.card (Fin n × Fin d)) := Fintype.equivFin _
  obtain ⟨g, hg⟩ := exists_algebraicIndependent_fin (Fintype.card (Fin n × Fin d))
  have hf : AlgebraicIndependent ℚ (g ∘ e) := hg.comp e e.injective
  let x : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => g (e (i, k)))
  have hx : AlgebraicIndependent ℚ (fun p : Fin n × Fin d => x p.1 p.2) := hf
  have hdist := hbot x hx d le_rfl (fun _ => 0) (fun u v huv => False.elim huv)
    ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne_pt : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := by
    intro heq
    have hcoord := congrFun (congrArg WithLp.ofLp heq) ⟨0, hd⟩
    have hinj := hf.injective hcoord
    have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := congrArg Prod.fst hinj
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  rw [_root_.dist_self] at hdist
  exact hne_pt (_root_.dist_eq_zero.mp hdist)

private lemma genericallyUniversallyRigid_top (n d : ℕ) :
    OMA.S_mo_485458.GenericallyUniversallyRigid (⊤ : SimpleGraph (Fin n)) d := by
  intro x _ D _ y hy u v
  by_cases huv : u = v
  · subst huv; simp
  · exact hy u v (by simp [huv])

private lemma measurableSet_singleton_simpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have h1 : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
    ext H; simp [SimpleGraph.ext_iff, funext_iff]
  rw [h1]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have h2 : {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
      (fun H : SimpleGraph (Fin n) => H.Adj u v) ⁻¹' {G.Adj u v} := by
    ext H; simp [eq_iff_iff]
  rw [h2]
  exact MeasurableSet.of_discrete.preimage (by fun_prop)

private lemma measurableSet_simpleGraph {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    MeasurableSet A := by
  classical
  have hA : A = ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A),
      ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  rw [hA]
  exact Finset.measurableSet_biUnion _ fun G _ => measurableSet_singleton_simpleGraph G

private lemma rigidityProbability_zero {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    (OMA.S_mo_485458.rigidityProbability n d ⟨0, by norm_num, by norm_num⟩).toReal = 0 := by
  have hzero : (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = (0 : I) := rfl
  rw [OMA.S_mo_485458.rigidityProbability, hzero, SimpleGraph.binomialRandom_zero]
  rw [Measure.dirac_apply' _ (measurableSet_simpleGraph _)]
  simp [not_genericallyUniversallyRigid_bot hn hd]

private lemma rigidityProbability_one (n d : ℕ) :
    (OMA.S_mo_485458.rigidityProbability n d ⟨1, by norm_num, by norm_num⟩).toReal = 1 := by
  have hone : (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = (1 : I) := rfl
  rw [OMA.S_mo_485458.rigidityProbability, hone, SimpleGraph.binomialRandom_one]
  rw [Measure.dirac_apply' _ (measurableSet_simpleGraph _)]
  simp [genericallyUniversallyRigid_top n d]

/- ### Part 4: Exact finite-sum formula, continuity, and monotonicity in `p` -/

private abbrev EdgeIdx (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private lemma card_edgeIdx (n : ℕ) : Fintype.card (EdgeIdx n) = n.choose 2 := by
  have h : Fintype.card (↑(Sym2.diagSet (α := Fin n))ᶜ) = (Fintype.card (Fin n)).choose 2 :=
    Sym2.card_diagSet_compl
  rw [Fintype.card_fin] at h
  exact h

private def graphOfBits {n : ℕ} (x : EdgeIdx n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = true}

private lemma mem_edgeSet_graphOfBits {n : ℕ} (x : EdgeIdx n → Bool) (e : EdgeIdx n) :
    e.1 ∈ (graphOfBits x).edgeSet ↔ x e = true := by
  simp only [graphOfBits, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
    Sym2.diagSet]
  exact ⟨fun ⟨⟨_, hx⟩, _⟩ => hx, fun hx => ⟨⟨e.2, hx⟩, e.2⟩⟩

private noncomputable def bitsGraphEquiv (n : ℕ) : (EdgeIdx n → Bool) ≃ SimpleGraph (Fin n) := by
  classical
  exact
    { toFun := graphOfBits
      invFun := fun G e => decide (e.1 ∈ G.edgeSet)
      left_inv := fun x => by
        funext e
        simp [mem_edgeSet_graphOfBits]
      right_inv := fun G => by
        apply SimpleGraph.edgeSet_injective
        ext e
        simp only [graphOfBits, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
          Sym2.diagSet, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨_, he⟩, _⟩; exact he
        · intro he
          have hnd : ¬ e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet G he
          exact ⟨⟨hnd, he⟩, hnd⟩ }

private lemma graphOfBits_mono {n : ℕ} {x y : EdgeIdx n → Bool}
    (hxy : ∀ e : EdgeIdx n, x e = true → y e = true) :
    graphOfBits x ≤ graphOfBits y := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  intro e he
  have hnd : ¬ e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
  exact (mem_edgeSet_graphOfBits y ⟨e, hnd⟩).mpr (hxy ⟨e, hnd⟩ ((mem_edgeSet_graphOfBits x ⟨e, hnd⟩).mp he))

private lemma ncard_edgeSet_graphOfBits {n : ℕ} (x : EdgeIdx n → Bool) :
    (graphOfBits x).edgeSet.ncard = (Finset.univ.filter fun e : EdgeIdx n => x e = true).card := by
  have heq : (graphOfBits x).edgeSet =
      Subtype.val '' ((Finset.univ.filter fun e : EdgeIdx n => x e = true) : Set (EdgeIdx n)) := by
    ext e
    constructor
    · intro he
      have hnd : ¬ e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ he
      exact ⟨⟨e, hnd⟩, by simp [(mem_edgeSet_graphOfBits x ⟨e, hnd⟩).mp he], rfl⟩
    · rintro ⟨⟨e, hnd⟩, he, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact (mem_edgeSet_graphOfBits x ⟨e, hnd⟩).mpr he
  rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private noncomputable def evalProb {n : ℕ} (q : EdgeIdx n → ℝ) (A : Set (SimpleGraph (Fin n))) : ℝ := by
  classical
  exact ∑ x : EdgeIdx n → Bool,
    (∏ e : EdgeIdx n, if x e then q e else 1 - q e) * (if graphOfBits x ∈ A then (1 : ℝ) else 0)

private lemma binomialRandom_toReal_eq_evalProb (n : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p A).toReal = evalProb (fun _ => (p : ℝ)) A := by
  classical
  have hA : A = ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A), ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A)))
      (fun G : SimpleGraph (Fin n) => ({G} : Set (SimpleGraph (Fin n)))) := by
    intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  have hmeas : ∀ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A),
      MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
    fun G _ => measurableSet_singleton_simpleGraph G
  have hsum_enn : SimpleGraph.binomialRandom (Fin n) p A =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A),
        SimpleGraph.binomialRandom (Fin n) p {G} := by
    conv_lhs => rw [hA]
    exact measure_biUnion_finset hdisj hmeas
  rw [hsum_enn, ENNReal.toReal_sum (fun G _ => measure_ne_top _ _)]
  have hterm : ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) p {G}).toReal =
        (p : ℝ) ^ G.edgeSet.ncard * (1 - (p : ℝ)) ^ (n.choose 2 - G.edgeSet.ncard) := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton (p := (p : I)) G]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
    simp [Nat.card_eq_fintype_card, Fintype.card_fin, unitInterval.coe_symm_eq]
  simp_rw [hterm]
  rw [Finset.sum_filter]
  unfold evalProb
  refine (Fintype.sum_equiv (bitsGraphEquiv n) _ _ fun x => ?_).symm
  dsimp only [bitsGraphEquiv, Equiv.coe_fn_mk]
  by_cases hmem : graphOfBits x ∈ A
  · simp only [if_pos hmem, mul_one]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ncard_edgeSet_graphOfBits x]
    congr 2
    have hcompl : (Finset.univ.filter fun e : EdgeIdx n => ¬ x e = true).card +
        (Finset.univ.filter fun e : EdgeIdx n => x e = true).card = Fintype.card (EdgeIdx n) := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun e : EdgeIdx n => x e = true)
      rw [Finset.card_univ] at this
      omega
    rw [card_edgeIdx n] at hcompl
    omega
  · simp [hmem]

private lemma continuous_binomialRandom_toReal (n : ℕ) (A : Set (SimpleGraph (Fin n))) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 => (SimpleGraph.binomialRandom (Fin n) p A).toReal) := by
  have heq : (fun p : Set.Icc (0 : ℝ) 1 => (SimpleGraph.binomialRandom (Fin n) p A).toReal) =
      fun p : Set.Icc (0 : ℝ) 1 => evalProb (fun _ => (p : ℝ)) A :=
    funext fun p => binomialRandom_toReal_eq_evalProb n p A
  rw [heq]
  classical
  unfold evalProb
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun e _ => ?_
  cases x e
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

private lemma evalProb_update_mono {n : ℕ} {A : Set (SimpleGraph (Fin n))}
    (hA : ∀ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, G₁ ≤ G₂ → G₁ ∈ A → G₂ ∈ A)
    {q : EdgeIdx n → ℝ} (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1)
    (e₀ : EdgeIdx n) {t : ℝ} (hqt : q e₀ ≤ t) :
    evalProb q A ≤ evalProb (Function.update q e₀ t) A := by
  classical
  unfold evalProb
  let equiv := Equiv.piSplitAt e₀ (fun _ : EdgeIdx n => Bool)
  rw [← Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl),
      ← Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun x' _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have hprod_eq : ∀ (r : EdgeIdx n → ℝ) (b : Bool),
      (∏ e : EdgeIdx n, if equiv.symm (b, x') e then r e else 1 - r e) =
        (if b then r e₀ else 1 - r e₀) *
          ∏ e : {e : EdgeIdx n // e ≠ e₀}, if x' e then r e.1 else 1 - r e.1 := by
    intro r b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have h0 : equiv.symm (b, x') e₀ = b := by simp [equiv]
    rw [h0]
    congr 1
    refine Finset.prod_bij (fun e he => ⟨e, Finset.ne_of_mem_erase he⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      (fun ⟨e, he⟩ _ => ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, rfl⟩)
      (fun e he => ?_)
    have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
    have hval : equiv.symm (b, x') e = x' ⟨e, hne⟩ := by simp [equiv, hne]
    rw [hval]
  rw [hprod_eq q true, hprod_eq q false,
      hprod_eq (Function.update q e₀ t) true, hprod_eq (Function.update q e₀ t) false]
  have hupd_rest : (∏ e : {e : EdgeIdx n // e ≠ e₀},
      if x' e then Function.update q e₀ t e.1 else 1 - Function.update q e₀ t e.1) =
      ∏ e : {e : EdgeIdx n // e ≠ e₀}, if x' e then q e.1 else 1 - q e.1 := by
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Function.update_of_ne e.2]
  rw [hupd_rest, Function.update_self]
  set P : ℝ := ∏ e : {e : EdgeIdx n // e ≠ e₀}, if x' e then q e.1 else 1 - q e.1
  have hP_nn : 0 ≤ P := by
    refine Finset.prod_nonneg fun e _ => ?_
    cases x' e
    · simp; linarith [(hq e.1).2]
    · simp; exact (hq e.1).1
  set indT : ℝ := if graphOfBits (equiv.symm (true, x')) ∈ A then 1 else 0
  set indF : ℝ := if graphOfBits (equiv.symm (false, x')) ∈ A then 1 else 0
  have hind_le : indF ≤ indT := by
    dsimp only [indF, indT]
    by_cases hF : graphOfBits (equiv.symm (false, x')) ∈ A
    · have hleG : graphOfBits (equiv.symm (false, x')) ≤ graphOfBits (equiv.symm (true, x')) := by
        refine graphOfBits_mono fun e he => ?_
        by_cases he0 : e = e₀
        · subst he0; simp [equiv] at he
        · simpa [equiv, he0] using he
      have hT : graphOfBits (equiv.symm (true, x')) ∈ A := hA hleG hF
      simp [hF, hT]
    · simp only [if_neg hF]; split_ifs <;> norm_num
  simp only [↓reduceIte, Bool.false_eq_true]
  have hdiff : 0 ≤ (t - q e₀) * (indT - indF) := mul_nonneg (by linarith) (by linarith)
  have hmul : 0 ≤ P * ((t - q e₀) * (indT - indF)) := mul_nonneg hP_nn hdiff
  linarith

private lemma monotone_binomialRandom_toReal {n : ℕ} {A : Set (SimpleGraph (Fin n))}
    (hA : ∀ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, G₁ ≤ G₂ → G₁ ∈ A → G₂ ∈ A) :
    Monotone (fun p : Set.Icc (0 : ℝ) 1 => (SimpleGraph.binomialRandom (Fin n) p A).toReal) := by
  intro p₁ p₂ hp
  dsimp only
  rw [binomialRandom_toReal_eq_evalProb, binomialRandom_toReal_eq_evalProb]
  have hp_le : (p₁ : ℝ) ≤ (p₂ : ℝ) := hp
  let qOf : Finset (EdgeIdx n) → EdgeIdx n → ℝ := fun s e => if e ∈ s then (p₂ : ℝ) else (p₁ : ℝ)
  have hqOf_mem : ∀ (s : Finset (EdgeIdx n)) (e : EdgeIdx n), qOf s e ∈ Set.Icc (0 : ℝ) 1 := by
    intro s e; dsimp only [qOf]; split_ifs
    · exact p₂.2
    · exact p₁.2
  have hind : ∀ s : Finset (EdgeIdx n), evalProb (qOf ∅) A ≤ evalProb (qOf s) A := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | insert e₀ s he₀ ih =>
        have hupd : qOf (insert e₀ s) = Function.update (qOf s) e₀ (p₂ : ℝ) := by
          funext e
          by_cases he : e = e₀
          · subst he; simp [qOf]
          · simp [qOf, he]
        rw [hupd]
        refine ih.trans (evalProb_update_mono hA (hqOf_mem s) e₀ ?_)
        simp [qOf, he₀, hp_le]
  have h0 : qOf ∅ = fun _ => (p₁ : ℝ) := by funext e; simp [qOf]
  have h1 : qOf Finset.univ = fun _ => (p₂ : ℝ) := by funext e; simp [qOf]
  have hres := hind Finset.univ
  rwa [h0, h1] at hres

end OMA_mo_485458_R1_H1

theorem OMA.solution : OMA.R_mo_485458_R1.H1 := by
  intro d hd
  refine ⟨fun n => ⟨fun _ _ hle hG => OMA_mo_485458_R1_H1.genericallyUniversallyRigid_mono hle hG,
      fun e G hG => OMA_mo_485458_R1_H1.genericallyUniversallyRigid_comap e G hG⟩,
    fun n hn => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact OMA_mo_485458_R1_H1.continuous_binomialRandom_toReal n _
  · exact OMA_mo_485458_R1_H1.monotone_binomialRandom_toReal
      (fun _ _ hle hG => OMA_mo_485458_R1_H1.genericallyUniversallyRigid_mono hle hG)
  · exact OMA_mo_485458_R1_H1.rigidityProbability_zero hn hd
  · exact OMA_mo_485458_R1_H1.rigidityProbability_one n d
