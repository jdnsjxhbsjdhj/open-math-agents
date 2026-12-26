import OMAStatements.S_mo_488016
noncomputable section
open OMA.S_mo_488016
open MeasureTheory Laplacian
open scoped InnerProductSpace lp ComplexConjugate
open TopologicalSpace InnerProductSpace Submodule in
private lemma basisInDenseSpace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : ℕ → E) (hf : DenseRange f) :
    ∃ (I : Type) (b : HilbertBasis I ℂ E), span ℂ (Set.range b) = span ℂ (Set.range f) := by
  classical
  let g := gramSchmidtNormed ℂ f
  let I := {n : ℕ // g n ≠ 0}
  let v : I → E := fun i => g i.val
  have hv : Orthonormal ℂ v := gramSchmidtNormed_orthonormal' f
  have hs : span ℂ (Set.range v) = span ℂ (Set.range f) := by
    rw [← span_gramSchmidt ℂ f, ← span_gramSchmidtNormed_range (𝕜 := ℂ) f]
    apply le_antisymm
    · apply span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · apply span_le.mpr
      rintro _ ⟨n, rfl⟩
      change g n ∈ _
      by_cases hn : g n = 0
      · rw [hn]
        exact zero_mem _
      · exact subset_span (Set.mem_range.mpr ⟨⟨n, hn⟩, rfl⟩)
  have hsp : ⊤ ≤ (span ℂ (Set.range v)).topologicalClosure := by
    rw [hs]
    intro x _
    exact closure_mono (subset_span (R := ℂ) (s := Set.range f)) (hf x)
  refine ⟨I, HilbertBasis.mk hv hsp, ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hs

-- Project a dense sequence in the graph before Gram-Schmidt, so the
-- algebraic span remains a core even for an unbounded Hamiltonian.
open scoped ENNReal in
open TopologicalSpace Submodule in
private lemma domainBasis (T : OneBody) (ht : IsSelfAdjoint T) :
    ∃ (I : Type) (b : HilbertBasis I ℂ H) (hb : ∀ i, b i ∈ T.domain),
      (span ℂ (Set.range fun i => (b i, T ⟨b i, hb i⟩))).topologicalClosure = T.graph := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology H := inferInstance
  let : SecondCountableTopology (H × H) := inferInstance
  let : SecondCountableTopology T.graph := inferInstance
  let p : T.graph → H := fun z => z.val.1
  have hp : DenseRange p := by
    apply ht.dense_domain.mono
    intro x hx
    exact ⟨⟨(x, T ⟨x, hx⟩), T.mem_graph ⟨x,hx⟩⟩, rfl⟩
  let f := p ∘ denseSeq T.graph
  have hf : DenseRange f := hp.comp (denseRange_denseSeq _) (continuous_fst.comp continuous_subtype_val)
  obtain ⟨J,b,hs⟩ := basisInDenseSpace f hf
  have hd : span ℂ (Set.range b) ≤ T.domain := by
    rw [hs]
    apply span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (denseSeq T.graph n).property
  have hb (i : J) := hd (subset_span (Set.mem_range_self i))
  refine ⟨J, b, hb, ?_⟩
  let g := fun i => (b i, T ⟨b i, hb i⟩)
  let S := span ℂ (Set.range g)
  have hS : S ≤ T.graph := span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact T.mem_graph ⟨b i,hb i⟩)
  refine le_antisymm (S.topologicalClosure_minimal hS ht.isClosed) ?_
  have hmap : span ℂ (Set.range b) ≤ S.map (LinearMap.fst ℂ H H) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨g i, subset_span (Set.mem_range_self i), rfl⟩
  rw [hs] at hmap
  intro z hz
  refine (denseRange_denseSeq T.graph).induction_on (p := fun t => t.val ∈ S.topologicalClosure)
    ⟨z,hz⟩ (isClosed_closure.preimage continuous_subtype_val) ?_
  intro n
  obtain ⟨y,hy,he⟩ := hmap (subset_span (Set.mem_range_self n))
  have heq : y = (denseSeq T.graph n).val :=
    Prod.ext he (T.mem_graph_snd_inj' (hS hy) (denseSeq T.graph n).property he)
  exact S.le_topologicalClosure (heq ▸ hy)
variable {I : Type} [DecidableEq I]
private lemma weight_product (k : ℕ) : w k * w k = (k : ℂ) := by
  unfold w
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

lemma ccr (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    ann i (cre j f) n - cre j (ann i f) n = if i = j then f n else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · have h : cre i (ann i f) n = (n i : ℂ) * f n := by
      by_cases hn : n i = 0
      · simp [cre, hn, w]
      · unfold cre ann e
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.mpr hn), Finsupp.sub_add_single_one_cancel hn,
          ← mul_assoc, weight_product]
    rw [h, if_pos rfl]
    unfold ann cre e
    rw [Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right,
      ← mul_assoc, weight_product, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg hij]
    have h : n + e i - e j = n - e j + e i := by
      ext k
      by_cases hk : i = k
      · subst k
        simp [e, hij.symm]
      · simp [e, Finsupp.single_apply, hk]
    unfold ann cre
    rw [h]
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, e, Finsupp.single_apply,
      if_neg hij, if_neg hij.symm, add_zero, tsub_zero]
    ring

lemma aa (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    ann i (ann j f) n = ann j (ann i f) n := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · unfold ann
    rw [add_right_comm n (e i) (e j)]
    simp only [Finsupp.add_apply, e, Finsupp.single_apply, if_neg hij, if_neg hij.symm,
      add_zero]
    ring

lemma cc (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    cre i (cre j f) n = cre j (cre i f) n := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · unfold cre
    rw [tsub_right_comm]
    simp only [Finsupp.tsub_apply, e, Finsupp.single_apply, if_neg hij, if_neg hij.symm,
      tsub_zero]
    ring

private def packet (r : Occ I) (v : ℓ²(I, ℂ)) (m : Occ I) : ℂ :=
  ∑ i ∈ m.support, if m = r + e i then w (m i) * v i else 0

omit [DecidableEq I] in
private lemma plus_inj (r : Occ I) : Function.Injective (fun i => r + e i) :=
  fun _ _ h => Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) (add_left_cancel h)

private lemma packet_mem (r : Occ I) (v : ℓ²(I, ℂ)) : Memℓp (packet r v) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  refine ((plus_inj r).summable_iff ?_).mp ?_
  swap
  · apply ((lp.memℓp v).summable hp).congr_cofinite
    filter_upwards [r.support.finite_toSet.compl_mem_cofinite] with i hi
    have hz : r i = 0 := Finsupp.notMem_support_iff.mp hi
    have he : packet r v (r + e i) = v i := by
      unfold packet
      rw [Finset.sum_eq_single i]
      · simp [e, hz, w]
      · intro j _ hji
        exact if_neg (fun h => hji ((plus_inj r h).symm))
      · simp [e, hz]
    simp [Function.comp_apply, he]
  · intro m hm
    have hz : packet r v m = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (fun h => hm ⟨i,h.symm⟩)
    simp [hz]

private def packetVec (r : Occ I) (v : ℓ²(I, ℂ)) : Fock I :=
  ⟨packet r v, packet_mem r v⟩

private def col (v : I → ℓ²(I, ℂ)) (n : Occ I) : Fock I :=
  ∑ j ∈ n.support, w (n j) • packetVec (n - e j) (v j)

private def liftH (v : I → ℓ²(I, ℂ)) : Core I →ₗ[ℂ] Fock I :=
  Finsupp.linearCombination ℂ (col v)

private lemma matrix_entry (v : I → ℓ²(I, ℂ)) (n m : Occ I) :
    liftH v (ket n) m = ∑ j ∈ n.support, ∑ i ∈ m.support,
      if m - e i = n - e j then w (n j) * (w (m i) * v j i) else 0 := by
  unfold liftH ket
  rw [Finsupp.linearCombination_single, one_smul, col, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change w (n j) * packet (n - e j) (v j) m = _
  rw [packet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : m = n - e j + e i ↔ m - e i = n - e j := by
    constructor
    · intro he
      rw [he, add_tsub_cancel_right]
    · intro he
      rw [← he, e, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)]
  simp [h]

private lemma ladder_entry (n m : Occ I) (j i : I) (hj : j ∈ n.support) :
    cre i (ann j (ket n)) m =
      if m - e i = n - e j then w (m i) * w (n j) else 0 := by
  unfold cre ann ket
  rw [Finsupp.single_apply]
  have hn := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)
  change n - e j + e j = n at hn
  by_cases h : m - e i = n - e j
  · rw [if_pos h, h, hn, if_pos rfl, mul_one]
    rw [show (n - e j) j + 1 = n j by
      simpa [e] using congrArg (fun t : Occ I => t j) hn]
  · have hne : n ≠ m - e i + e j := fun hh => h (add_right_cancel (hh.symm.trans hn.symm))
    rw [if_neg h, if_neg hne, mul_zero, mul_zero]

private lemma block (v : I → ℓ²(I, ℂ)) (i j : I) :
    liftH v (ket (e j)) (e i) = v j i := by
  rw [matrix_entry]
  simp [e, w]

private lemma hermitian (v : I → ℓ²(I, ℂ)) (hv : ∀ i j, v j i = conj (v i j))
    (n m : Occ I) : liftH v (ket n) m = conj (liftH v (ket m) n) := by
  rw [matrix_entry, matrix_entry, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : m - e i = n - e j
  · rw [if_pos h, if_pos h.symm, map_mul, map_mul, ← hv]
    simp only [w, Complex.conj_ofReal]
    ring
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_488016.main := by
  intro T hT
  classical
  obtain ⟨J, b, hb, hgraph⟩ := domainBasis T hT
  let v : J → ℓ²(J, ℂ) := fun j => b.repr (T ⟨b j, hb j⟩)
  have hval (i j : J) : v j i = ⟪b i, T ⟨b j, hb j⟩⟫_ℂ := b.repr_apply_apply _ _
  refine ⟨J, inferInstance, b, hb, liftH v, ⟨fun i j f n =>
    ⟨ccr i j f n, aa i j f n, cc i j f n⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n m
    rw [matrix_entry]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
    rw [ladder_entry n m j i hj, hval]
    split <;> ring
  · exact fun i j => (block v i j).trans (hval i j)
  · apply hermitian
    intro i j
    rw [hval, hval, inner_conj_symm]
    have ha := LinearPMap.adjoint_isFormalAdjoint (T := T) hT.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hT] at ha
    exact (ha ⟨b i, hb i⟩ ⟨b j, hb j⟩).symm
  · have hr (j : J) : (∑' i, liftH v (ket (e j)) (e i) • b i) = T ⟨b j, hb j⟩ := by
      simp_rw [block]
      exact (b.hasSum_repr _).tsum_eq
    simp_rw [hr]
    exact hgraph
  · intro a Z _ _ hc j
    simp_rw [block]
    rw [show (∑' i, v j i • b i) = T ⟨b j, hb j⟩ from (b.hasSum_repr _).tsum_eq]
    exact hc ⟨b j, hb j⟩
