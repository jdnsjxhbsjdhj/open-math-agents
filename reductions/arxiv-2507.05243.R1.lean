import OMAStatements.S_arxiv_2507_05243

-- Reduction arxiv-2507.05243.R1
-- Credit: @TommyMaHaoKun (agent: Codex, model GPT 6.3 Astra)
-- The Kakutani--Kodaira and coefficient transfer arguments adapt portions
-- of SirMacke's Apache-2.0 file reductions/mo-492172.R1.lean in PR #367753.
-- https://github.com/SirMacke/open-math-agents/blob/bd8b9bc2a42ab3e972ebd1dcdf8100433d26bf7a/reductions/mo-492172.R1.lean
-- Changes include a dense subgroup constructed to lift injectively,
-- transfer of finite projective tensors and the new moment reduction.

namespace OMA.R_arxiv_2507_05243_R1

open Set Filter Topology MeasureTheory Pointwise OMA.S_arxiv_2507_05243
open scoped ENNReal NNReal Classical

universe u

theorem kk_step {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] (W : Set H) (hW : W ∈ 𝓝 (1 : H)) (C : Set H) (hC : IsCompact C) :
    ∃ V : Set H, V ∈ 𝓝 (1 : H) ∧ IsCompact V ∧ (∀ a ∈ V, ∀ b ∈ V, a * b ∈ W) ∧
      (∀ a ∈ V, a⁻¹ ∈ W) ∧ ∀ v ∈ V, ∀ x ∈ C, x * v * x⁻¹ ∈ W := by
  have e1 : ∀ᶠ p : H × H in 𝓝 (1 : H) ×ˢ 𝓝 (1 : H), p.1 * p.2 ∈ W := by
    have : Tendsto (fun p : H × H => p.1 * p.2) (𝓝 ((1 : H), (1 : H))) (𝓝 1) := by
      have := (continuous_mul (M := H)).tendsto ((1 : H), (1 : H))
      simpa using this
    rw [← nhds_prod_eq]
    exact this hW
  obtain ⟨V₁, h1, h1'⟩ := (eventually_prod_self_iff (r := fun a b => a * b ∈ W)).1 e1
  have e2 : ∀ᶠ a : H in 𝓝 1, a⁻¹ ∈ W := by
    have : Tendsto (fun a : H => a⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_inv (G := H)).tendsto (1 : H)
    exact this hW
  have e3 : ∀ᶠ v : H in 𝓝 1, ∀ x ∈ C, x * v * x⁻¹ ∈ W := by
    refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous (fun p : H × H => p.2 * p.1 * p.2⁻¹) := by fun_prop
    have := hc.tendsto ((1 : H), x)
    simp only [mul_one, mul_inv_cancel] at this
    exact this hW
  obtain ⟨V, hV, hVs, hVc⟩ := local_compact_nhds (inter_mem h1 (inter_mem e2 e3))
  exact ⟨V, hV, hVc, fun a ha b hb => h1' a (hVs ha).1 b (hVs hb).1, fun a ha => (hVs ha).2.1,
    fun v hv => (hVs hv).2.2⟩

/-- Choose a compact neighborhood while retaining a finite set of
quotient representatives and excluding its nonidentity elements. -/
theorem kk_extra {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (W : Set H) (hW : W ∈ 𝓝 (1 : H))
    (C : Set H) (hC : IsCompact C) (A : Set H) (hA : A.Finite) :
    ∃ V B : Set H, V ∈ 𝓝 (1 : H) ∧ IsCompact V ∧
      (∀ a ∈ V, ∀ b ∈ V, a * b ∈ W) ∧
      (∀ a ∈ V, a⁻¹ ∈ W) ∧ (∀ v ∈ V, ∀ x ∈ C, x * v * x⁻¹ ∈ W) ∧
      B.Finite ∧ 1 ∈ B ∧ A ⊆ B ∧ (∀ a ∈ A, a⁻¹ ∈ B) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b ∈ B) ∧
      (∀ a ∈ A, a ∈ V → a = 1) ∧
      ∀ h ∈ C, ∃ b ∈ B, h⁻¹ * b ∈ W := by
  have hW' : W ∩ (A \ {1})ᶜ ∈ 𝓝 (1 : H) :=
    inter_mem hW ((hA.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
  obtain ⟨V,hV,hVc,hVm,hVi,hVg⟩ := kk_step _ hW' C hC
  have hcov : C ⊆ ⋃ x : H, {y | y⁻¹ * x ∈ interior W} := by
    intro y _
    refine mem_iUnion.mpr ⟨y, ?_⟩
    simpa using (mem_interior_iff_mem_nhds.mpr hW)
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover
    (fun x : H => {y | y⁻¹ * x ∈ interior W})
    (fun x => isOpen_interior.preimage (continuous_inv.mul continuous_const)) hcov
  let B := insert 1 (A ∪ (A⁻¹ ∪ (A * A ∪ (s : Set H))))
  have hB : B.Finite := (hA.union (hA.inv.union ((hA.mul hA).union s.finite_toSet))).insert 1
  refine ⟨V,B,hV,hVc,fun a ha b hb => (hVm a ha b hb).1,
    fun a ha => (hVi a ha).1,fun a ha b hb => (hVg a ha b hb).1,hB,
    mem_insert _ _,fun a ha => Or.inr (Or.inl ha),?_,?_,?_,?_⟩
  · intro a ha
    exact Or.inr (Or.inr (Or.inl (by simpa using ha)))
  · intro a ha b hb
    exact Or.inr (Or.inr (Or.inr (Or.inl (Set.mul_mem_mul ha hb))))
  · intro a ha hav
    have hh : a ∈ W ∩ (A \ {1})ᶜ := by
      simpa using hVm a hav 1 (mem_of_mem_nhds hV)
    by_contra hne
    exact hh.2 ⟨ha, hne⟩
  · intro h hh
    obtain ⟨b,hb,hbw⟩ := mem_iUnion₂.mp (hs hh)
    exact ⟨b,Or.inr (Or.inr (Or.inr (Or.inr hb))),interior_subset hbw⟩

theorem kakutani_kodaira {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SigmaCompactSpace H] (U : ℕ → Set H)
    (hU : ∀ n, U n ∈ 𝓝 (1 : H)) :
    ∃ K : Subgroup H, K.Normal ∧ IsCompact (K : Set H) ∧ (∀ n, (K : Set H) ⊆ U n) ∧
      SecondCountableTopology (H ⧸ K) ∧ ∃ L : Subgroup H,
      (∀ a ∈ L, a ∈ K → a = 1) ∧ Dense ((QuotientGroup.mk : H → H ⧸ K) '' (L : Set H)) := by
  choose F B F1 F2 F3 F4 F5 B1 B2 B3 B4 B5 B6 B7 using
    fun (W : {W : Set H // W ∈ 𝓝 (1 : H)}) (S : {A : Set H // A.Finite}) (n : ℕ) =>
      kk_extra W.1 W.2 (compactCovering H n) (isCompact_compactCovering H n) S.1 S.2
  let W0 : {W : Set H // W ∈ 𝓝 (1 : H)} := ⟨univ, univ_mem⟩
  let S0 : {A : Set H // A.Finite} := ⟨∅, finite_empty⟩
  let seq : ℕ → {W : Set H // W ∈ 𝓝 (1 : H)} × {A : Set H // A.Finite} :=
    Nat.rec (⟨F W0 S0 0, F1 _ _ _⟩, ⟨B W0 S0 0, B1 _ _ _⟩)
      fun n P =>
        let W : {W : Set H // W ∈ 𝓝 (1 : H)} := ⟨P.1.1 ∩ U n, inter_mem P.1.2 (hU n)⟩
        (⟨F W P.2 n, F1 _ _ _⟩, ⟨B W P.2 n, B1 _ _ _⟩)
  let V : ℕ → Set H := fun n => (seq n).1.1
  let A : ℕ → Set H := fun n => (seq n).2.1
  let W : ℕ → {W : Set H // W ∈ 𝓝 (1 : H)} := fun n =>
    ⟨V n ∩ U n, inter_mem (seq n).1.2 (hU n)⟩
  have V1 : ∀ n, V n ∈ 𝓝 (1 : H) := fun n => (seq n).1.2
  have Vone : ∀ n, (1 : H) ∈ V n := fun n => mem_of_mem_nhds (V1 n)
  have Vc : ∀ n, IsCompact (V n) := by
    intro n
    cases n
    · exact F2 W0 S0 0
    · exact F2 (W _) (seq _).2 _
  have Vmul : ∀ n, ∀ a ∈ V (n + 1), ∀ b ∈ V (n + 1), a * b ∈ V n ∩ U n :=
    fun n => F3 (W n) (seq n).2 n
  have Vinv : ∀ n, ∀ a ∈ V (n + 1), a⁻¹ ∈ V n ∩ U n :=
    fun n => F4 (W n) (seq n).2 n
  have Vconj : ∀ n, ∀ v ∈ V (n + 1), ∀ x ∈ compactCovering H n, x * v * x⁻¹ ∈ V n ∩ U n :=
    fun n => F5 (W n) (seq n).2 n
  have Vsub : ∀ n, V (n + 1) ⊆ V n ∩ U n := fun n a ha => by
    simpa using Vmul n a ha 1 (Vone (n + 1))
  have Vanti : Antitone V := antitone_nat_of_succ_le fun n => (Vsub n).trans inter_subset_left
  let K : Subgroup H :=
    { carrier := ⋂ n, V n
      one_mem' := mem_iInter.2 Vone
      mul_mem' := fun {a b} ha hb => mem_iInter.2 fun n =>
        (Vmul n a (mem_iInter.1 ha (n + 1)) b (mem_iInter.1 hb (n + 1))).1
      inv_mem' := fun {a} ha => mem_iInter.2 fun n => (Vinv n a (mem_iInter.1 ha (n + 1))).1 }
  have hKV : ∀ n, (K : Set H) ⊆ V n := fun n => iInter_subset _ n
  have hKn : K.Normal := by
    refine ⟨fun k hk x => mem_iInter.2 fun n => ?_⟩
    obtain ⟨m, hm⟩ := exists_mem_compactCovering x
    refine Vanti (le_max_left n m) (Vconj (max n m) k (hKV (max n m + 1) hk) x ?_).1
    exact compactCovering_subset H (le_max_right n m) hm
  have hKc : IsCompact (K : Set H) :=
    (Vc 0).of_isClosed_subset (isClosed_iInter fun n => (Vc n).isClosed) (hKV 0)
  have hA : Monotone A := monotone_nat_of_le_succ fun n => B3 (W n) (seq n).2 n
  let L : Subgroup H :=
    { carrier := ⋃ n, A n
      one_mem' := mem_iUnion.mpr ⟨0,B2 W0 S0 0⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨n,hn⟩ := mem_iUnion.mp ha
        obtain ⟨m,hm⟩ := mem_iUnion.mp hb
        exact mem_iUnion.mpr ⟨max n m + 1, B5 (W _) (seq _).2 _
          a (hA (le_max_left n m) hn) b (hA (le_max_right n m) hm)⟩
      inv_mem' := by
        intro a ha
        obtain ⟨n,hn⟩ := mem_iUnion.mp ha
        exact mem_iUnion.mpr ⟨n+1, B4 (W n) (seq n).2 n a hn⟩ }
  refine ⟨K,hKn,hKc,fun n => (hKV (n + 1)).trans ((Vsub n).trans inter_subset_right),
    ?_,L,?_,?_⟩
  case refine_2 =>
    intro a ha hk
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show a ∈ ⋃ n, A n from ha)
    exact B6 (W n) (seq n).2 n a hn (hKV (n + 1) hk)
  case refine_3 =>
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    rw [mem_closure_iff]
    intro O hO hq
    let O' : Set H := {y | (QuotientGroup.mk (h * y) : H ⧸ K) ∈ O}
    have hO' : IsOpen O' :=
      hO.preimage (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))
    have hKO : ∀ x ∈ ⋂ n, V n, O' ∈ 𝓝 x := by
      intro x hx
      refine hO'.mem_nhds ?_
      have : (QuotientGroup.mk (h * x) : H ⧸ K) = QuotientGroup.mk h :=
        QuotientGroup.mk_mul_of_mem h hx
      simpa only [O', mem_ofPred_eq, this] using hq
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le Vanti) Vc hKO
    obtain ⟨m, hm⟩ := exists_mem_compactCovering h
    let k := max n m
    obtain ⟨b,hb,hv⟩ := B7 (W k) (seq k).2 k h
      (compactCovering_subset H (le_max_right n m) hm)
    refine ⟨QuotientGroup.mk b,?_, b,mem_iUnion.mpr ⟨k+1,hb⟩,rfl⟩
    have hh : h⁻¹ * b ∈ O' := hn (Vanti (le_max_left n m) hv.1)
    simpa [O'] using hh
  let B : ℕ → Set (H ⧸ K) := fun n => (QuotientGroup.mk : H → H ⧸ K) '' interior (V n)
  have Bo : ∀ n, IsOpen (B n) := fun n => QuotientGroup.isOpenMap_coe _ isOpen_interior
  have B1 : ∀ n, (1 : H ⧸ K) ∈ B n := fun n => ⟨1, mem_interior_iff_mem_nhds.2 (V1 n), rfl⟩
  have hcov : ∀ n, ∃ s : Set (H ⧸ K), s.Countable ∧ ⋃ x ∈ s, x • B n = univ := by
    intro n
    have : SigmaCompactSpace (H ⧸ K) := by
      rw [← isSigmaCompact_univ_iff, ← QuotientGroup.mk_surjective.range_eq]
      exact isSigmaCompact_range QuotientGroup.continuous_mk
    refine countable_cover_nhds_of_sigmaCompact fun x => ?_
    refine ((Bo n).smul x).mem_nhds ⟨1, B1 n, by simp⟩
  choose s hs hs' using hcov
  let S : Set (Set (H ⧸ K)) := ⋃ n, (fun x => x • B n) '' s n
  have hS : S.Countable := countable_iUnion fun n => (hs n).image _
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology (b := S) ?_ hS
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro O hO
    obtain ⟨n, x, _, rfl⟩ := mem_iUnion.1 hO
    exact (Bo n).smul x
  · intro q O hq hO
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    let O' : Set H := {y | (QuotientGroup.mk (h * y) : H ⧸ K) ∈ O}
    have hO' : IsOpen O' :=
      hO.preimage (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))
    have hKO : ∀ x ∈ ⋂ n, V n, O' ∈ 𝓝 x := by
      intro x hx
      refine hO'.mem_nhds ?_
      have : (QuotientGroup.mk (h * x) : H ⧸ K) = QuotientGroup.mk h :=
        QuotientGroup.mk_mul_of_mem h hx
      simpa only [O', mem_ofPred_eq, this] using hq
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le Vanti) Vc hKO
    have : (QuotientGroup.mk h : H ⧸ K) ∈ ⋃ x ∈ s (n + 2), x • B (n + 2) := by
      rw [hs']; trivial
    obtain ⟨x, hx, hxq⟩ := mem_iUnion₂.1 this
    refine ⟨x • B (n + 2), mem_iUnion.2 ⟨n + 2, x, hx, rfl⟩, hxq, ?_⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hxv⟩ := hxq
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hx2 : x = QuotientGroup.mk (h * v⁻¹) := by
      have hxv' : x * (QuotientGroup.mk v : H ⧸ K) = QuotientGroup.mk h := hxv
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hxv', mul_inv_cancel_right]
    have h3 : v⁻¹ * w ∈ O' := hn (Vmul n _ (Vinv (n + 1) v (interior_subset hv)).1 _
      (Vanti (Nat.le_succ (n + 1)) (interior_subset hw))).1
    have h4 : (x • (QuotientGroup.mk w : H ⧸ K)) = QuotientGroup.mk (h * (v⁻¹ * w)) := by
      rw [hx2, smul_eq_mul, ← QuotientGroup.mk_mul, mul_assoc]
    change x • (QuotientGroup.mk w : H ⧸ K) ∈ O
    rw [h4]
    exact h3

section transfer
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (H : Subgroup G) (hH : IsOpen (H : Set G))
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [MeasurableSpace Q] [BorelSpace Q] (π : H →* Q) (hπ : Continuous π)
  (E : (Q → ℂ) → G → ℂ)
  (hE : ∀ p, E p = Function.extend (Subtype.val : H → G) (fun x => p (π x)) 0)
  (ν : Measure Q) (hν : ν = Measure.map π (μ.comap (Subtype.val : H → G)))
  (J : Lp ℂ 2 ν → Lp ℂ 2 μ) (hJ : ∀ ψ, J ψ =ᵐ[μ] E ψ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q] [BorelSpace Q] in
include hE in
theorem ext0_mem (p : Q → ℂ) (x : H) : E p x = p (π x) := by
  rw [hE]; exact Subtype.val_injective.extend_apply _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q] [BorelSpace Q] in
include hE in
theorem ext0_not_mem (p : Q → ℂ) {x : G} (hx : x ∉ H) : E p x = 0 := by
  rw [hE, Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2)]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q] [BorelSpace Q] in
include hE in
theorem ext0_indicator (p : Q → ℂ) : (H : Set G).indicator (E p) = E p := by
  rw [indicator_eq_self]
  intro x hx
  by_contra h
  exact hx (ext0_not_mem H π E hE p h)

omit [IsTopologicalGroup G] in
include hH in
theorem emb : MeasurableEmbedding (Subtype.val : H → G) :=
  MeasurableEmbedding.subtype_coe hH.measurableSet

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
include hH hπ hE in
theorem ext0_meas {p : Q → ℂ} (hp : StronglyMeasurable p) : StronglyMeasurable (E p) := by
  rw [hE]
  exact (emb H hH).stronglyMeasurable_extend (hp.comp_measurable hπ.measurable)
    stronglyMeasurable_zero

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
include hH in
theorem restrict_eq :
    μ.restrict (H : Set G) = Measure.map Subtype.val (μ.comap (Subtype.val : H → G)) := by
  rw [(emb H hH).map_comap, Subtype.range_coe]

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] [IsTopologicalGroup Q] in
include hH hπ hE hν in
theorem ext0_norm {p : Q → ℂ} (hp : StronglyMeasurable p) :
    eLpNorm (E p) 2 μ = eLpNorm p 2 ν := by
  rw [← ext0_indicator H π E hE, eLpNorm_indicator_eq_eLpNorm_restrict hH.measurableSet,
    restrict_eq μ H hH, eLpNorm_map_measure (ext0_meas H hH π hπ E hE hp).aestronglyMeasurable
      (emb H hH).measurable.aemeasurable, hν,
    eLpNorm_map_measure hp.aestronglyMeasurable hπ.measurable.aemeasurable]
  congr 1
  funext x
  exact ext0_mem H π E hE p x

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] [IsTopologicalGroup Q] in
include hH hπ hE hν in
theorem ext0_integral {p : Q → ℂ} (hp : StronglyMeasurable p) :
    ∫ x, E p x ∂μ = ∫ q, p q ∂ν := by
  rw [← ext0_indicator H π E hE, integral_indicator hH.measurableSet, restrict_eq μ H hH,
    (emb H hH).integral_map, hν, integral_map hπ.measurable.aemeasurable hp.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x => ext0_mem H π E hE p x)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] [IsTopologicalGroup Q] in
include hH hπ hE hν in
theorem ext0_memLp (ψ : Lp ℂ 2 ν) : MemLp (E ψ) 2 μ :=
  ⟨(ext0_meas H hH π hπ E hE (Lp.stronglyMeasurable ψ)).aestronglyMeasurable, by
    rw [ext0_norm μ H hH π hπ E hE ν hν (Lp.stronglyMeasurable ψ)]; exact (Lp.memLp ψ).2⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q] [BorelSpace Q] in
include hE in
theorem ext0_sub (p q : Q → ℂ) : E p - E q = E (p - q) := by
  funext x
  by_cases hx : x ∈ H
  · have := ext0_mem H π E hE p ⟨x, hx⟩
    have := ext0_mem H π E hE q ⟨x, hx⟩
    have := ext0_mem H π E hE (p - q) ⟨x, hx⟩
    simp_all
  · simp [ext0_not_mem H π E hE _ hx]

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] [IsTopologicalGroup Q] in
include hH hπ hE hν hJ in
theorem J_isometry : Isometry J := by
  intro ψ φ
  rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae ((hJ ψ).sub (hJ φ)), ext0_sub H π E hE,
    ext0_norm μ H hH π hπ E hE ν hν ((Lp.stronglyMeasurable ψ).sub (Lp.stronglyMeasurable φ))]

include hH hπ hE hν hJ in
theorem J_regularCoefficient (ψ φ : Lp ℂ 2 ν) :
    regularCoefficient μ (J ψ) (J φ) = E (regularCoefficient ν ψ φ) := by
  funext g
  have h1 : regularCoefficient μ (J ψ) (J φ) g = ∫ x, E ψ (g⁻¹ * x) * E φ x ∂μ := by
    refine integral_congr_ae ?_
    have a := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (hJ ψ)
    filter_upwards [a, hJ φ] with x hx hy
    rw [hx, hy]
  rw [h1]
  by_cases hg : g ∈ H
  · have e := ext0_mem H π E hE (regularCoefficient ν ψ φ) ⟨g, hg⟩
    simp only at e
    rw [e]
    have hs : StronglyMeasurable fun q : Q => ψ ((π ⟨g, hg⟩)⁻¹ * q) * φ q :=
      ((Lp.stronglyMeasurable ψ).comp_measurable (measurable_const_mul _)).mul
        (Lp.stronglyMeasurable φ)
    unfold regularCoefficient
    rw [← ext0_integral μ H hH π hπ E hE ν hν hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ H
    · have e1 := ext0_mem H π E hE ψ (⟨g, hg⟩⁻¹ * ⟨x, hx⟩)
      have e2 := ext0_mem H π E hE φ ⟨x, hx⟩
      have e3 := ext0_mem H π E hE
        (fun q : Q => ψ ((π ⟨g, hg⟩)⁻¹ * q) * φ q) ⟨x, hx⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] at e1 e2 e3
      simp only [e1, e2, e3]
    · simp [ext0_not_mem H π E hE _ hx]
  · rw [ext0_not_mem H π E hE _ hg]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ H
    · have : g⁻¹ * x ∉ H := fun h => hg (by
        have := H.mul_mem hx (H.inv_mem h)
        simpa using this)
      simp [ext0_not_mem H π E hE _ this]
    · simp [ext0_not_mem H π E hE _ hx]
end transfer
/-- A countable family of compact sets lies in an open σ-compact subgroup. -/
theorem sigma_subgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (S : ℕ → Set G) (hS : ∀ n, IsCompact (S n)) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsSigmaCompact (H : Set G) ∧ ∀ n, S n ⊆ H := by
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds (1 : G)
  let C : ℕ → Set G := fun n => N ∪ ⋃ i ∈ Finset.range n, S i
  have Cc : ∀ n, IsCompact (C n) := fun n =>
    hNc.union ((Finset.range n).isCompact_biUnion fun i _ => hS i)
  have Cm : Monotone C := by
    intro a b hab
    refine union_subset_union_right _ (biUnion_subset_biUnion_left fun i hi => ?_)
    exact Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hab)
  let T : ℕ → Set G := fun n => C n ∪ (C n)⁻¹
  have Tc : ∀ n, IsCompact (T n) := fun n => (Cc n).union (Cc n).inv
  have Tm : Monotone T := fun a b hab => union_subset_union (Cm hab) (inv_subset_inv.2 (Cm hab))
  have T1 : ∀ n, (1 : G) ∈ T n := fun n => Or.inl (Or.inl (mem_of_mem_nhds hN))
  have Tinv : ∀ n, (T n)⁻¹ = T n := fun n => by simp [T, union_inv, union_comm]
  have Tp : ∀ n k, IsCompact (T n ^ k) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact ih.mul (Tc n)
  have mono : ∀ {a b c : ℕ}, a ≤ b → c ≤ b → T a ^ c ⊆ T b ^ b := fun {a b c} h1 h2 =>
    (pow_subset_pow_left (Tm h1)).trans (pow_subset_pow_right (T1 b) h2)
  let H : Subgroup G :=
    { carrier := ⋃ n, T n ^ n
      one_mem' := mem_iUnion.2 ⟨0, by simp⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha
        obtain ⟨m, hm⟩ := mem_iUnion.1 hb
        refine mem_iUnion.2 ⟨n + m, ?_⟩
        rw [pow_add]
        exact mul_mem_mul (pow_subset_pow_left (Tm (Nat.le_add_right n m)) hn)
          (pow_subset_pow_left (Tm (Nat.le_add_left m n)) hm)
      inv_mem' := fun {a} ha => by
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha
        refine mem_iUnion.2 ⟨n, ?_⟩
        rw [← Tinv n, inv_pow]
        exact inv_mem_inv.2 hn }
  have hT : ∀ n, T n ⊆ H := fun n x hx =>
    mem_iUnion.2 ⟨n + 1, mono (Nat.le_succ n) (Nat.succ_le_succ (Nat.zero_le n)) (by simpa using hx)⟩
  refine ⟨H, H.isOpen_of_mem_nhds (g := 1) (mem_of_superset hN fun x hx => hT 0 (Or.inl (Or.inl hx))),
    isSigmaCompact_iUnion_of_isCompact _ fun n => Tp n n, fun n x hx => hT (n + 1) (Or.inl (Or.inr ?_))⟩
  exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self n))) hx

theorem small_of_second {Q : Type u} [TopologicalSpace Q] [T0Space Q] [SecondCountableTopology Q] :
    Small.{0} Q := by
  obtain ⟨b, hbc, _, hb⟩ := TopologicalSpace.exists_countable_basis Q
  have : Countable b := hbc
  refine small_of_injective (β := Set b) (f := fun x => {s | x ∈ s.1}) fun x y hxy => ?_
  refine (hb.inseparable_iff.2 fun s hs => ?_).eq
  exact Set.ext_iff.1 hxy ⟨s, hs⟩

theorem descend {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (h : ℕ → G → ℂ) (hc : ∀ i, Continuous (h i))
    (hs : ∀ i, HasCompactSupport (h i)) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
      (_ : IsTopologicalGroup Q) (_ : T2Space Q) (_ : LocallyCompactSpace Q)
      (_ : SecondCountableTopology Q) (π : H →* Q), Continuous π ∧ Function.Surjective π ∧
      Tendsto π (cocompact H) (cocompact Q) ∧
       (∃ D : Subgroup Q, Dense (D : Set Q) ∧ ∃ j : D →* G, Function.Injective j) ∧
      ∀ i, (∀ x ∉ H, h i x = 0) ∧ ∃ p : Q → ℂ, Continuous p ∧ ∀ x : H, h i x = p (π x) := by
  obtain ⟨H, hHo, hHs, hHS⟩ := sigma_subgroup (fun n => tsupport (h n)) fun n => hs n
  have : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.1 hHs
  have : LocallyCompactSpace H := hHo.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let U : ℕ → Set H := fun n =>
    {u | ∀ x : G, dist (h n.unpair.1 (u * x)) (h n.unpair.1 x) < 1 / ((n.unpair.2 : ℝ) + 1)}
  have hU : ∀ n, U n ∈ 𝓝 (1 : H) := by
    intro n
    have huc : ∀ i, ∀ ε > 0, ∀ᶠ u : G in 𝓝 1, ∀ x, dist (h i (u * x)) (h i x) < ε := by
      intro i ε hε
      let _ := IsTopologicalGroup.rightUniformSpace G
      have := (hs i).uniformContinuous_of_continuous (hc i)
      have h2 := this (Metric.dist_mem_uniformity hε)
      rw [mem_map, uniformity_eq_comap_nhds_one' G, mem_comap] at h2
      obtain ⟨W, hW, hWs⟩ := h2
      filter_upwards [hW] with u hu x
      have : ((x, u * x) : G × G) ∈ (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' W := by
        simpa using hu
      have := hWs this
      rw [dist_comm]
      exact this
    have h3 := huc n.unpair.1 (1 / ((n.unpair.2 : ℝ) + 1)) (by positivity)
    exact (continuous_subtype_val.tendsto (1 : H)).eventually h3
  obtain ⟨K, hKn, hKc, hKU, hK2,L,hLK,hLD⟩ := kakutani_kodaira U hU
  have hinv : ∀ i, ∀ k ∈ K, ∀ x : G, h i (k * x) = h i x := by
    intro i k hk x
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have := hKU (Nat.pair i m) hk
    simp only [U, mem_ofPred_eq, Nat.unpair_pair] at this
    exact ((this x).trans hm).le
  have : IsClosed (K : Set H) := hKc.isClosed
  have : T2Space (H ⧸ K) := inferInstance
  have : Small.{0} (H ⧸ K) := small_of_second
  let e : (H ⧸ K) ≃ₜ Shrink.{0} (H ⧸ K) := Shrink.homeomorph (H ⧸ K)
  let em : (H ⧸ K) ≃* Shrink.{0} (H ⧸ K) := (Shrink.mulEquiv (α := H ⧸ K)).symm
  have hem : ∀ x, em x = e x := fun x => rfl
  have tg : IsTopologicalGroup (Shrink.{0} (H ⧸ K)) :=
    { continuous_mul := by
        have : (fun p : Shrink.{0} (H ⧸ K) × Shrink.{0} (H ⧸ K) => p.1 * p.2)
            = fun p => e (e.symm p.1 * e.symm p.2) := by
          funext p
          rw [← hem, map_mul, hem, hem, e.apply_symm_apply, e.apply_symm_apply]
        rw [this]; fun_prop
      continuous_inv := by
        have : (fun p : Shrink.{0} (H ⧸ K) => p⁻¹) = fun p => e (e.symm p)⁻¹ := by
          funext p
          rw [← hem, map_inv, hem, e.apply_symm_apply]
        rw [this]; fun_prop }
  let π : H →* Shrink.{0} (H ⧸ K) := em.toMonoidHom.comp (QuotientGroup.mk' K)
  have hπ : ∀ x, π x = e (QuotientGroup.mk x) := fun x => rfl
  have hprop : IsProperMap (QuotientGroup.mk : H → H ⧸ K) := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hKc, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have : (QuotientGroup.mk : H → H ⧸ K) ⁻¹' {QuotientGroup.mk x} = (fun k => x * k) '' K := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_image, SetLike.mem_coe]
      constructor
      · intro hz
        exact ⟨x⁻¹ * z, QuotientGroup.eq.1 hz.symm, by group⟩
      · rintro ⟨k, hk, rfl⟩
        exact QuotientGroup.mk_mul_of_mem x hk
    rw [this]
    exact hKc.image (continuous_const.mul continuous_id)
  refine ⟨H, hHo, Shrink.{0} (H ⧸ K), inferInstance, inferInstance, tg,
    e.symm.isEmbedding.t2Space, e.symm.isClosedEmbedding.locallyCompactSpace,
    e.symm.isEmbedding.secondCountableTopology, π, ?_, ?_, ?_, ?_, fun i => ⟨fun x hx => ?_, ?_⟩⟩
  · exact e.continuous.comp QuotientGroup.continuous_mk
  · exact em.surjective.comp QuotientGroup.mk_surjective
  · exact (e.isClosedEmbedding.tendsto_cocompact).comp
      (isProperMap_iff_tendsto_cocompact.1 hprop).2
  · let j : L →* Shrink.{0} (H ⧸ K) := π.comp L.subtype
    have hj : Function.Injective j := by
      apply (injective_iff_map_eq_one j).mpr
      intro x hx
      apply Subtype.ext
      apply hLK x x.property
      apply (QuotientGroup.eq_one_iff _).mp
      apply em.injective
      rw [map_one]
      exact hx
    let k : j.range →* G := H.subtype.comp
      (L.subtype.comp (MonoidHom.ofInjective hj).symm.toMonoidHom)
    refine ⟨j.range,?_,k,Subtype.val_injective.comp
      (Subtype.val_injective.comp (MonoidHom.ofInjective hj).symm.injective)⟩
    have hd : DenseRange (fun x : L => (QuotientGroup.mk (x : H) : H ⧸ K)) := by
      have he : Set.range (fun x : L => (QuotientGroup.mk (x : H) : H ⧸ K)) =
          (QuotientGroup.mk : H → H ⧸ K) '' (L : Set H) := by
        ext y
        constructor
        · rintro ⟨x,rfl⟩
          exact ⟨x,x.property,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨⟨x,hx⟩,rfl⟩
      rw [DenseRange,he]
      exact hLD
    exact e.surjective.denseRange.comp hd e.continuous
  · exact image_eq_zero_of_notMem_tsupport fun h' => hx (hHS i h')
  · let q : H ⧸ K → ℂ := Quotient.lift (fun x : H => h i x) (by
      intro a b hab
      have h1 : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.1 hab
      have h2 := hKn.conj_mem _ h1 a
      have h3 := hinv i _ h2 a
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h3
      rw [← h3]
      congr 1
      group)
    have hq : Continuous q := Continuous.quotient_lift ((hc i).comp continuous_subtype_val) _
    refine ⟨q ∘ e.symm, hq.comp e.symm.continuous, fun x => ?_⟩
    rw [hπ, Function.comp_apply, e.symm_apply_apply]
    rfl

/-- Locally compact Hausdorff groups are normal. -/
theorem normal_group (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] : NormalSpace G := by
  obtain ⟨H, hHo, hHs, -⟩ := sigma_subgroup (G := G) (fun _ => ∅) fun _ => isCompact_empty
  have : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.1 hHs
  have : LocallyCompactSpace H := hHo.isOpenEmbedding_subtypeVal.locallyCompactSpace
  refine ⟨fun A B hA hB hAB => ?_⟩
  let j : G ⧸ H → H → G := fun q x => q.out * x
  have jc : ∀ q, Continuous (j q) := fun q => continuous_const.mul continuous_subtype_val
  have jo : ∀ q, IsOpenMap (j q) := fun q =>
    (Homeomorph.mulLeft q.out).isOpenMap.comp hHo.isOpenMap_subtype_val
  have js : ∀ g : G, ∃ q x, j q x = g := fun g =>
    ⟨QuotientGroup.mk g, ⟨(QuotientGroup.mk g : G ⧸ H).out⁻¹ * g,
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩, mul_inv_cancel_left _ _⟩
  have jq : ∀ q x, (QuotientGroup.mk (j q x) : G ⧸ H) = q := fun q x =>
    (QuotientGroup.mk_mul_of_mem _ x.2).trans (QuotientGroup.out_eq' _)
  have hsep : ∀ q, SeparatedNhds (j q ⁻¹' A) (j q ⁻¹' B) := fun q =>
    normal_separation (hA.preimage (jc q)) (hB.preimage (jc q)) (hAB.preimage _)
  choose U V hU hV hAU hBV hUV using hsep
  refine ⟨⋃ q, j q '' U q, ⋃ q, j q '' V q, isOpen_iUnion fun q => jo q _ (hU q),
    isOpen_iUnion fun q => jo q _ (hV q), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨q, x, rfl⟩ := js g
    exact mem_iUnion.2 ⟨q, x, hAU q hg, rfl⟩
  · intro g hg
    obtain ⟨q, x, rfl⟩ := js g
    exact mem_iUnion.2 ⟨q, x, hBV q hg, rfl⟩
  · rw [Set.disjoint_left]
    intro g h1 h2
    obtain ⟨q, x, hx, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨q', y, hy, hxy⟩ := mem_iUnion.1 h2
    have h3 : q' = q := by rw [← jq q' y, hxy, jq]
    subst h3
    have h4 : y = x := Subtype.ext (mul_left_cancel hxy)
    subst h4
    exact Set.disjoint_left.1 (hUV q') hx hy

/-- Every vector is a limit of continuous compactly supported functions. -/
theorem approx {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular]
    (ξ : Lp ℂ 2 μ) (m : ℕ) : ∃ g : G → ℂ, HasCompactSupport g ∧ Continuous g ∧
      ∃ hg : MemLp g 2 μ, edist (hg.toLp g) ξ ≤ ((m : ENNReal) + 1)⁻¹ := by
  have := normal_group G
  obtain ⟨g, h1, h2, h3, h4⟩ := (Lp.memLp ξ).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ε := ((m : ENNReal) + 1)⁻¹) (by simp)
  refine ⟨g, h1, h3, h4, ?_⟩
  rw [edist_comm, Lp.edist_def]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h2
  exact (EventuallyEq.refl _ _).sub h4.coeFn_toLp


/-- Every Fourier norm below infinity has a sequence of ordinary
L² representations with product of norms converging to the infimum. -/
theorem coefficient_sequence {G : Type u} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (f : G → ℂ) (hf : fourierNorm μ f < ⊤) :
    ∃ a b : ℕ → Lp ℂ 2 μ,
      (∀ n, f = regularCoefficient μ (a n) (b n)) ∧
      Tendsto (fun n => eLpNorm (a n) 2 μ * eLpNorm (b n) 2 μ) atTop (𝓝 (fourierNorm μ f)) := by
  let S : Set ℝ≥0∞ := {c | ∃ a b : G → ℂ,
    MemLp a 2 μ ∧ MemLp b 2 μ ∧ f = regularCoefficient μ a b ∧
    c = eLpNorm a 2 μ * eLpNorm b 2 μ}
  have hS : S.Nonempty := by
    by_contra h
    have ht : fourierNorm μ f = ⊤ := by
      change sInf S = ⊤
      rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty]
    exact hf.ne ht
  obtain ⟨c,_,hc,he⟩ := exists_seq_tendsto_sInf hS (OrderBot.bddBelow S)
  choose a b ha hb hf' hn using he
  refine ⟨fun i => (ha i).toLp (a i), fun i => (hb i).toLp (b i), ?_, ?_⟩
  · intro i
    rw [hf' i]
    funext g
    refine integral_congr_ae ?_
    have e := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (ha i).coeFn_toLp
    filter_upwards [e, (hb i).coeFn_toLp] with x hx hy
    rw [hx,hy]
  · refine hc.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [hn, eLpNorm_congr_ae (ha i).coeFn_toLp, eLpNorm_congr_ae (hb i).coeFn_toLp]

theorem coeff_norm {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (a b : Lp ℂ 2 μ) :
    fourierNorm μ (regularCoefficient μ a b) ≤
      eLpNorm a 2 μ * eLpNorm b 2 μ :=
  sInf_le ⟨_,_,Lp.memLp a,Lp.memLp b,rfl,rfl⟩

theorem descend_vectors {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {ι : Type} [Countable ι] (v : ι → Lp ℂ 2 μ) :
    ∃ (H : Subgroup G) (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
      (_ : IsTopologicalGroup Q) (_ : T2Space Q) (_ : LocallyCompactSpace Q)
      (_ : SecondCountableTopology Q) (_ : MeasurableSpace Q) (_ : BorelSpace Q)
      (ν : Measure Q) (_ : ν.IsHaarMeasure) (π : H →* Q),
      Function.Surjective π ∧
      (∃ D : Subgroup Q, Dense (D : Set Q) ∧ ∃ j : D →* G, Function.Injective j) ∧
      ∃ (E : (Q → ℂ) → G → ℂ) (J : Lp ℂ 2 ν → Lp ℂ 2 μ),
        (∀ p, E p = Function.extend (Subtype.val : H → G) (fun x => p (π x)) 0) ∧
        (∀ ψ, eLpNorm (J ψ) 2 μ = eLpNorm ψ 2 ν) ∧
        (∀ ψ φ, regularCoefficient μ (J ψ) (J φ) = E (regularCoefficient ν ψ φ)) ∧
        ∀ i, v i ∈ range J := by
  choose g g1 g2 g3 g4 using fun (p : ι) (m : ℕ) => approx μ (v p) m
  obtain ⟨dec, hdec⟩ : ∃ d : ℕ → Option (ι × ℕ), Function.Surjective d :=
    exists_surjective_nat _
  let h : ℕ → G → ℂ := fun k => (dec k).elim 0 fun p => g p.1 p.2
  have hc : ∀ k, Continuous (h k) := by
    intro k
    cases hk : dec k with
    | none => simp only [h, hk]; exact continuous_const
    | some p => simp only [h, hk]; exact g2 _ _
  have hs : ∀ k, HasCompactSupport (h k) := by
    intro k
    cases hk : dec k with
    | none => simp only [h, hk]; exact HasCompactSupport.zero
    | some p => simp only [h, hk]; exact g1 _ _
  obtain ⟨H, hH, Q, iQ1, iQ2, iQ3, iQ4, iQ5, iQ6, π, hπ, hπs, hπc, hδ, hall⟩ := descend h hc hs
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (Q → ℂ) → G → ℂ,
      ∀ p, E p = Function.extend (Subtype.val : H → G) (fun x => p (π x)) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Measure Q, ν = Measure.map π (μ.comap (Subtype.val : H → G)) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Lp ℂ 2 ν → Lp ℂ 2 μ, ∀ ψ, J ψ =ᵐ[μ] E ψ :=
    ⟨fun ψ => (ext0_memLp μ H hH π hπ E hE ν hν ψ).toLp _, fun ψ => MemLp.coeFn_toLp _⟩
  have hcm : (μ.comap (Subtype.val : H → G)).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) μ (f := H.subtype) hH.isOpenEmbedding_subtypeVal
  have hνH : ν.IsHaarMeasure := hν ▸ Measure.isHaarMeasure_map _ π hπ hπs hπc
  have hcl : IsClosed (range (J)) :=
    (J_isometry μ H hH π hπ E hE ν hν J hJ).isClosedEmbedding.isClosed_range
  have hrange : ∀ p, v p ∈ range (J) := by
    intro p
    rw [← hcl.closure_eq, EMetric.mem_closure_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    obtain ⟨k, hk⟩ := hdec (some (p, m))
    obtain ⟨h0, q, hq, hqe⟩ := hall k
    have hhk : h k = g p m := by simp only [h, hk]; rfl
    rw [hhk] at h0 hqe
    have hge : E q = g p m := by
      funext x
      by_cases hx : x ∈ H
      · exact (ext0_mem H π E hE q ⟨x, hx⟩).trans (hqe ⟨x, hx⟩).symm
      · rw [ext0_not_mem H π E hE q hx, h0 x hx]
    have hqm : MemLp q 2 ν :=
      ⟨hq.stronglyMeasurable.aestronglyMeasurable, by
        rw [← ext0_norm μ H hH π hπ E hE ν hν hq.stronglyMeasurable, hge]; exact (g3 p m).2⟩
    refine ⟨_, ⟨hqm.toLp q, rfl⟩, ?_⟩
    have hJq : J (hqm.toLp q) = (g3 p m).toLp (g p m) := by
      refine Lp.ext ((hJ _).trans (EventuallyEq.trans ?_ (g3 p m).coeFn_toLp.symm))
      rw [← hge]
      have hsm := (Lp.stronglyMeasurable (hqm.toLp q)).sub hq.stronglyMeasurable
      have hz : eLpNorm (E (⇑(hqm.toLp q) - q)) 2 μ = 0 := by
        rw [ext0_norm μ H hH π hπ E hE ν hν hsm,
          eLpNorm_eq_zero_iff hsm.aestronglyMeasurable (by simp)]
        exact hqm.coeFn_toLp.sub_eq
      rw [eLpNorm_eq_zero_iff (ext0_meas H hH π hπ E hE hsm).aestronglyMeasurable (by simp),
        ← ext0_sub H π E hE] at hz
      exact hz.mono fun x hx => sub_eq_zero.1 hx
    rw [hJq, edist_comm]
    refine (g4 p m).trans_lt (lt_of_le_of_lt ?_ hm)
    exact ENNReal.inv_le_inv.2 le_self_add
  refine ⟨H,Q,iQ1,iQ2,iQ3,iQ4,iQ5,iQ6,inferInstance,inferInstance,ν,hνH,π,hπs,hδ,
    E,J,hE,?_,J_regularCoefficient μ H hH π hπ E hE ν hν J hJ,hrange⟩
  intro ψ
  rw [eLpNorm_congr_ae (hJ ψ),ext0_norm μ H hH π hπ E hE ν hν (Lp.stronglyMeasurable ψ)]


/-- A countable family of Fourier functions descends isometrically through
one small quotient. Extension by zero is contractive on the whole algebra.
The quotient also has a dense subgroup with an abstract embedding in G. -/
theorem descend_functions {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {ι : Type} [Countable ι] (f : ι → G → ℂ) (hf : ∀ i, fourierNorm μ (f i) < ⊤) :
    ∃ (H : Subgroup G) (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
      (_ : IsTopologicalGroup Q) (_ : T2Space Q) (_ : LocallyCompactSpace Q)
      (_ : SecondCountableTopology Q) (_ : MeasurableSpace Q) (_ : BorelSpace Q)
      (ν : Measure Q) (_ : ν.IsHaarMeasure) (π : H →* Q),
      (∃ D : Subgroup Q, Dense (D : Set Q) ∧ ∃ j : D →* G, Function.Injective j) ∧
      ∃ (E : (Q → ℂ) → G → ℂ) (p : ι → Q → ℂ),
        (∀ q x, E q x = if h : x ∈ H then q (π ⟨x,h⟩) else 0) ∧
        (∀ q, fourierNorm μ (E q) ≤ fourierNorm ν q) ∧
        (∀ i, f i = E (p i)) ∧
        (∀ i, fourierNorm ν (p i) = fourierNorm μ (f i)) := by
  choose a b hrep hnorm using fun i => coefficient_sequence μ (f i) (hf i)
  let v : (ι × ℕ) × Bool → Lp ℂ 2 μ :=
    fun x => if x.2 then a x.1.1 x.1.2 else b x.1.1 x.1.2
  obtain ⟨H,Q,h1,h2,h3,h4,h5,h6,h7,h8,ν,h9,π,hπ,hD,E,J,hE,hJ,hcoeff,hr⟩ :=
    descend_vectors μ v
  have hcon : ∀ q, fourierNorm μ (E q) ≤ fourierNorm ν q := by
    intro q
    rcases eq_or_lt_of_le (le_top : fourierNorm ν q ≤ ⊤) with h | h
    · rw [h]; exact le_top
    obtain ⟨c,d,he,ht⟩ := coefficient_sequence ν q h
    refine ge_of_tendsto' ht fun n => ?_
    rw [he n, ← hcoeff, ← hJ, ← hJ (d n)]
    exact coeff_norm μ _ _
  have inj : Function.Injective E := by
    intro p q he
    funext x
    obtain ⟨y,rfl⟩ := hπ x
    rw [← ext0_mem H π E hE p, he, ext0_mem H π E hE q]
  have ha : ∀ i n, a i n ∈ range J := fun i n => hr ((i,n),true)
  have hb : ∀ i n, b i n ∈ range J := fun i n => hr ((i,n),false)
  choose c hc using ha
  choose d hd using hb
  let p : ι → Q → ℂ := fun i => regularCoefficient ν (c i 0) (d i 0)
  have hp : ∀ i n, f i = E (regularCoefficient ν (c i n) (d i n)) := by
    intro i n
    rw [← hcoeff,hc,hd]
    exact hrep i n
  refine ⟨H,Q,h1,h2,h3,h4,h5,h6,h7,h8,ν,h9,π,hD,E,p,?_,hcon,fun i => hp i 0,?_⟩
  · intro q x
    split
    · rename_i hx
      exact ext0_mem H π E hE q ⟨x,hx⟩
    · exact ext0_not_mem H π E hE q (by assumption)
  · intro i
    apply le_antisymm
    · refine ge_of_tendsto' (hnorm i) fun n => ?_
      have he : p i = regularCoefficient ν (c i n) (d i n) :=
        inj ((hp i 0).symm.trans (hp i n))
      rw [he, ← hc, ← hd, hJ, hJ]
      exact coeff_norm ν _ _
    · rw [hp i 0]
      exact hcon _

/-- Tensoring the quotient pullback and extension by zero gives a contraction
on the algebraic projective tensor product, with extended-valued norms. -/
theorem projective_lift {G : Type u} [Group G] [MeasurableSpace G] (μ : Measure G)
    (H : Subgroup G) {Q : Type} [Group Q] [MeasurableSpace Q] (ν : Measure Q) (π : H →* Q)
    (E : (Q → ℂ) → G → ℂ)
    (hE : ∀ q x, E q x = if h : x ∈ H then q (π ⟨x,h⟩) else 0)
    (hcon : ∀ q, fourierNorm μ (E q) ≤ fourierNorm ν q)
    (D : Q → Q → ℂ) (P : G → G → ℂ)
    (hP : ∀ x y, P x y = if hx : x ∈ H then
      if hy : y ∈ H then D (π ⟨x,hx⟩) (π ⟨y,hy⟩) else 0 else 0) :
    projectiveNorm μ P ≤ projectiveNorm ν D := by
  apply le_sInf
  rintro c ⟨n,a,b,hfin,hrep,rfl⟩
  refine le_trans (sInf_le ⟨n,fun i => E (a i),fun i => E (b i),
    fun i => ⟨(hcon _).trans_lt (hfin i).1,(hcon _).trans_lt (hfin i).2⟩,?_,rfl⟩) ?_
  · intro x y
    by_cases hx : x ∈ H
    · by_cases hy : y ∈ H
      · simp only [hP,hE,dif_pos hx,dif_pos hy,hrep]
      · simp [hP,hE,hx,hy]
    · simp [hP,hE,hx]
  · exact Finset.sum_le_sum fun i _ => mul_le_mul' (hcon _) (hcon _)

/-- Finite tensors have uniformly bounded invariant Gram kernels after
inverting the second variable, on a second countable group. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (ν : Measure Q), ν.IsHaarMeasure →
    ∀ (D : Q → Q → ℂ) (C : ℝ≥0∞), C < ⊤ → projectiveNorm ν D < C →
      ∃ K : ((Q × Q) × Bool) → ((Q × Q) × Bool) → ℂ,
        PositiveInvariantKernel K ∧ (∀ x, K (1,false) (x,true) = D x.1 x.2⁻¹) ∧
        ∀ x y, ‖K x y‖ₑ ≤ C

/-- The finite anti-diagonal norm criterion, with a normal subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G],
    stieltjesNorm (antiDiagonalIndicator (G := G)) < ⊤ →
    ∃ (N : ℕ) (H : Subgroup G) (r : Fin N → G),
      0 < N ∧ H.Normal ∧ (∀ x y : H, x * y = y * x) ∧
      ∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H

/-- Estimate from the discrete induced representations, with no topology. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (N : ℕ) (H : Subgroup G) (r : Fin N → G),
    0 < N → H.Normal → (∀ x y : H, x * y = y * x) →
    (∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H) →
    let R (k : ℕ) (a : Fin k → Fin N × Fin N) : Set G :=
      Set.range fun z : Fin k → H × H =>
        (List.ofFn fun j =>
          let x := r (a j).1 * ((z j).1 : G)
          let y := r (a j).2 * ((z j).2 : G)
          x * y * x⁻¹ * y⁻¹).prod
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ k : Fin N,
        (∑ i, w i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) =
        (∑ a : Fin k.val → Fin N × Fin N,
          if (1 : G) ∈ R k.val a then ((R k.val a).ncard : ℝ)⁻¹ else 0) /
            (N : ℝ) ^ (2 * k.val)) ∧
      ENNReal.ofReal (∑ i, w i * ((i.val : ℝ) + 1)) ≤
        stieltjesNorm (antiDiagonalIndicator (G := G))

/-- Estimate from the continuous characters, using only Fourier norms,
finite tensors and the same group word probabilities. -/
def H4 : Prop :=
  ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q), μ.IsHaarMeasure →
    ∀ (G : Subgroup Q), Dense (G : Set Q) →
    ∀ (N : ℕ) (H : Subgroup G) (r : Fin N → G),
    0 < N → H.Normal → (∀ x y : H, x * y = y * x) →
    (∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H) →
    let R (k : ℕ) (a : Fin k → Fin N × Fin N) : Set G :=
      Set.range fun z : Fin k → H × H =>
        (List.ofFn fun j =>
          let x := r (a j).1 * ((z j).1 : G)
          let y := r (a j).2 * ((z j).2 : G)
          x * y * x⁻¹ * y⁻¹).prod
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ k : Fin N,
        (∑ i, w i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) =
        (∑ a : Fin k.val → Fin N × Fin N,
          if (1 : G) ∈ R k.val a then ((R k.val a).ncard : ℝ)⁻¹ else 0) /
            (N : ℝ) ^ (2 * k.val)) ∧
      ∀ ε : ℝ≥0, 0 < ε →
        ApproximateDiagonalBound μ (ENNReal.ofReal (∑ i, w i * ((i.val : ℝ)+1)) + ε)

lemma same_weights {N : ℕ} {w v : Fin N → ℝ}
    (h : ∀ k : Fin N, (∑ i, w i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) =
      ∑ i, v i * ((((i.val : ℝ) + 1)^2)⁻¹)^k.val) : w = v := by
  have hi : Function.Injective (fun i : Fin N => (((i.val : ℝ) + 1)^2)⁻¹) := by
    intro i j he
    have hp : ((i.val : ℝ)+1)^2 = ((j.val : ℝ)+1)^2 := by
      simpa using congrArg (fun x : ℝ => x⁻¹) he
    have ha : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hp
    apply Fin.ext
    exact_mod_cast add_right_cancel ha
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
  intro k
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h k, sub_self]


/-- Pullback of a Gram kernel through an abstract embedding. -/
theorem anti_mono {G : Type u} [Group G] {D : Type} [Group D]
    (j : D →* G) (hj : Function.Injective j) :
    stieltjesNorm (antiDiagonalIndicator (G := D)) ≤
      stieltjesNorm (antiDiagonalIndicator (G := G)) := by
  apply le_sInf
  rintro C ⟨hC,K,⟨hs,hi,hp⟩,hf,hv⟩
  let J : D × D →* G × G := j.prodMap j
  let p : ((D × D) × Bool) → ((G × G) × Bool) := fun x => (J x.1,x.2)
  have h1 : ∀ i, p (1,i) = (1,i) := fun i => Prod.ext (map_one J) rfl
  refine sInf_le ⟨hC, fun x y => K (p x) (p y),⟨fun x y => hs _ _,?_,?_⟩,?_,?_⟩
  · intro g x y
    unfold p
    simp only [map_mul]
    exact hi (J g) (p x) (p y)
  · intro n u c
    exact hp n (p ∘ u) c
  · intro x
    dsimp only
    rw [h1]
    change K (1,false) (J x,true) = _
    rw [hf]
    change (if j x.2 = (j x.1)⁻¹ then (1 : ℂ) else 0) =
      (if x.2 = x.1⁻¹ then 1 else 0)
    rw [← map_inv, hj.eq_iff]
  · intro i
    dsimp only
    rw [h1]
    exact hv i

/-- The small-group moment estimates give a bound for a quotient whenever
a dense subgroup of it embeds into G. -/
theorem small_upper (h₂ : H2) (h₃ : H3) (h₄ : H4) {G : Type u} [Group G]
    (hfin : stieltjesNorm (antiDiagonalIndicator (G := G)) < ⊤)
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [LocallyCompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (ν : Measure Q) [hν : ν.IsHaarMeasure]
    (hD : ∃ D : Subgroup Q, Dense (D : Set Q) ∧ ∃ j : D →* G, Function.Injective j)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ApproximateDiagonalBound ν (stieltjesNorm (antiDiagonalIndicator (G := G)) + ε) := by
  obtain ⟨D,hd,j,hj⟩ := hD
  have hle := anti_mono j hj
  obtain ⟨N,H,r,hN,hn,hc,hr⟩ := h₂ D (hle.trans_lt hfin)
  obtain ⟨w,_,hw,hwcost⟩ := h₃ D N H r hN hn hc hr
  obtain ⟨v,_,hv,hvcost⟩ := h₄ Q ν hν D hd N H r hN hn hc hr
  have heq : v = w := same_weights (fun k => (hv k).trans (hw k).symm)
  subst v
  refine ⟨ENNReal.add_lt_top.mpr ⟨hfin,ENNReal.coe_lt_top⟩,?_⟩
  intro S hf δ hδ
  obtain ⟨P,hP,ha⟩ := (hvcost ε hε).2 S hf δ hδ
  exact ⟨P,hP.trans (add_le_add_left (hwcost.trans hle) _),ha⟩

/-- Simultaneous descent of the test functions suffices for the upper bound. -/
theorem upper (h₂ : H2) (h₃ : H3) (h₄ : H4) {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    amenabilityConstant μ ≤ stieltjesNorm (antiDiagonalIndicator (G := G)) := by
  by_cases hfin : stieltjesNorm (antiDiagonalIndicator (G := G)) < ⊤
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    apply sInf_le
    refine ⟨ENNReal.add_lt_top.mpr ⟨hfin,ENNReal.coe_lt_top⟩,?_⟩
    intro S hf δ hδ
    let e := (Fintype.equivFin S).symm
    let f : Fin (Fintype.card S) → G → ℂ := fun i => (e i).1
    obtain ⟨H,Q,h1,h2,h3,h4,h5,h6,h7,h8,ν,h9,π,hD,E,p,hE,hcon,hp,hn⟩ :=
      descend_functions μ f (fun i => hf _ (e i).2)
    have hbound := small_upper h₂ h₃ h₄ hfin ν hD ε hε
    have hq : ∀ q ∈ Finset.univ.image p, fourierNorm ν q < ⊤ := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      rw [hn]
      exact hf _ (e i).2
    obtain ⟨D,hDnorm,hDerr⟩ := hbound.2 _ hq δ hδ
    let P : G → G → ℂ := fun x y =>
      if hx : x ∈ H then if hy : y ∈ H then D (π ⟨x,hx⟩) (π ⟨y,hy⟩) else 0 else 0
    have lift := projective_lift μ H ν π E hE hcon
    refine ⟨P,(lift D P fun _ _ => rfl).trans hDnorm,?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    have he : a = E (p i) := (congrArg Subtype.val hi).symm.trans (hp i)
    obtain ⟨hc,hm⟩ := hDerr (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [he]
    constructor
    · refine lt_of_le_of_lt (lift _ _ ?_) hc
      intro x y
      by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [P,hE,hx,hy]
    · have heq : (fun x => E (p i) x * P x x - E (p i) x) =
          E (fun x => p i x * D x x - p i x) := by
        funext x
        by_cases hx : x ∈ H <;> simp [P,hE,hx]
      rw [heq]
      exact (hcon _).trans_lt hm
  · exact (not_lt.mp hfin).trans' le_top

/-- Point evaluation has norm at most one. -/
theorem eval_fourier {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (f : G → ℂ) (x : G) : ‖f x‖ₑ ≤ fourierNorm μ f := by
  apply le_sInf
  rintro c ⟨a,b,ha,hb,rfl,rfl⟩
  unfold regularCoefficient
  have hp := measurePreserving_mul_left μ x⁻¹
  let d : G → ℂ := a ∘ (x⁻¹ * ·)
  have hd : MemLp d 2 μ := ha.comp_measurePreserving hp
  have he : (fun t => a (x⁻¹ * t) * b t) = d • b := by
    funext t
    simp only [d,Function.comp_apply,Pi.mul_apply,smul_eq_mul]
  rw [he]
  have hnorm : eLpNorm d 2 μ = eLpNorm a 2 μ := eLpNorm_comp_measurePreserving ha.1 hp
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hb.1 hd.1
  rw [hnorm,eLpNorm_one_eq_lintegral_enorm] at hh
  exact (enorm_integral_le_lintegral_enorm _).trans hh

theorem eval_projective {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (D : G → G → ℂ) (x y : G) : ‖D x y‖ₑ ≤ projectiveNorm μ D := by
  apply le_sInf
  rintro c ⟨n,a,b,_,h,rfl⟩
  rw [h]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [enorm_mul]
  exact mul_le_mul' (eval_fourier μ _ _) (eval_fourier μ _ _)

/-- For each x, a compact neighborhood coefficient is nonzero at x and
vanishes at any one prescribed distinct point y. -/
theorem separating_function {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (x y : G) :
    ∃ f : G → ℂ, fourierNorm μ f < ⊤ ∧ f x ≠ 0 ∧ (x ≠ y → f y = 0) := by
  obtain ⟨U,V,hU,hV,hdis⟩ : ∃ U V : Set G, U ∈ 𝓝 x ∧ V ∈ 𝓝 y ∧ (x ≠ y → Disjoint U V) := by
    by_cases h : x = y
    · exact ⟨univ,univ,univ_mem,univ_mem,fun he => (he h).elim⟩
    · obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation h
      exact ⟨U,V,hU.mem_nhds hx,hV.mem_nhds hy,fun _ => hd⟩
  have hW : {t | x * t ∈ U ∧ y * t ∈ V} ∈ 𝓝 (1 : G) := by
    have hx : Tendsto (fun t => x * t) (𝓝 (1 : G)) (𝓝 x) := by
      simpa using! (continuous_const.mul continuous_id : Continuous (fun t : G => x * t)).tendsto 1
    have hy : Tendsto (fun t => y * t) (𝓝 (1 : G)) (𝓝 y) := by
      simpa using! (continuous_const.mul continuous_id : Continuous (fun t : G => y * t)).tendsto 1
    exact inter_mem (hx hU) (hy hV)
  obtain ⟨W,⟨hw,hc⟩,hs⟩ := (compact_basis_nhds 1).mem_iff.mp hW
  let a := W.indicator (fun _ : G => (1 : ℂ))
  let b : G → ℂ := fun t => a (x⁻¹ * t)
  have ha : MemLp a 2 μ :=
    memLp_indicator_const _ hc.measurableSet _ (Or.inr hc.measure_lt_top.ne)
  have hb : MemLp b 2 μ := ha.comp_measurePreserving (measurePreserving_mul_left μ x⁻¹)
  refine ⟨regularCoefficient μ a b,
    lt_of_le_of_lt (sInf_le ⟨a,b,ha,hb,rfl,rfl⟩) (ENNReal.mul_lt_top ha.2 hb.2),?_,?_⟩
  · have he : ∀ t, a (x⁻¹ * t) * b t = a (x⁻¹ * t) := by
      intro t
      by_cases ht : x⁻¹ * t ∈ W <;> simp [a,b,ht]
    unfold regularCoefficient
    simp_rw [he]
    rw [integral_mul_left_eq_self]
    unfold a
    rw [integral_indicator_const (1 : ℂ) hc.measurableSet]
    have hp : 0 < μ.real W := ENNReal.toReal_pos
      (Measure.measure_pos_of_mem_nhds μ hw).ne' hc.measure_lt_top.ne
    exact smul_ne_zero hp.ne' one_ne_zero
  · intro h
    have he : ∀ t, a (y⁻¹ * t) * b t = 0 := by
      intro t
      by_cases hx : x⁻¹ * t ∈ W
      · have hy : y⁻¹ * t ∉ W := by
          intro hy
          have h1 := (hs hx).1
          have h2 := (hs hy).2
          simp only [mul_inv_cancel_left] at h1 h2
          exact Set.disjoint_left.mp (hdis h) h1 h2
        simp [a,hy]
      · simp [a,b,hx]
    simp [regularCoefficient, he]

/-- A finite tensor of cost below C has an invariant Gram realization
on an open subgroup that contains its diagonal support. The auxiliary
extension of the Gram kernel to G has the same pointwise bound. -/
theorem local_gram (h₁ : H1) {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (D : G → G → ℂ) (C : ℝ≥0∞) (hC : C < ⊤) (hD : projectiveNorm μ D < C) :
    ∃ (H : Subgroup G) (K : ((G × G) × Bool) → ((G × G) × Bool) → ℂ),
      (∀ x, D x x ≠ 0 → x ∈ H) ∧
      (∀ x y, ‖K x y‖ₑ ≤ C) ∧
      (∀ x y, K x y = star (K y x)) ∧
      (∀ (n : ℕ) (u : Fin n → (G × G) × Bool) (c : Fin n → ℂ),
        0 ≤ (∑ i, ∑ j, star (c i) * c j * K (u i) (u j)).re) ∧
      (∀ (g : G × G) (x y : (G × G) × Bool), g.1 ∈ H → g.2 ∈ H → x.1.1 ∈ H → x.1.2 ∈ H → y.1.1 ∈ H → y.1.2 ∈ H →
        K (g * x.1,x.2) (g * y.1,y.2) = K x y) ∧
      (∀ x : G × G, x.1 ∈ H → x.2 ∈ H → K (1,false) (x,true) = D x.1 x.2⁻¹) := by
  obtain ⟨c,⟨n,a,b,hfin,hrep,rfl⟩,hlt⟩ := sInf_lt_iff.mp hD
  let f : Fin n × Bool → G → ℂ := fun i => if i.2 then a i.1 else b i.1
  have hf : ∀ i, fourierNorm μ (f i) < ⊤ := by
    rintro ⟨i,t⟩
    cases t
    · exact (hfin i).2
    · exact (hfin i).1
  obtain ⟨H,Q,h1,h2,h3,h4,h5,h6,h7,h8,ν,h9,π,_,E,p,hE,_,hp,hn⟩ :=
    descend_functions μ f hf
  let A : Fin n → Q → ℂ := fun i => p (i,true)
  let B : Fin n → Q → ℂ := fun i => p (i,false)
  have ha : ∀ i, a i = E (A i) := fun i => hp (i,true)
  have hb : ∀ i, b i = E (B i) := fun i => hp (i,false)
  have hA : ∀ i, fourierNorm ν (A i) = fourierNorm μ (a i) := fun i => hn (i,true)
  have hB : ∀ i, fourierNorm ν (B i) = fourierNorm μ (b i) := fun i => hn (i,false)
  let T : Q → Q → ℂ := fun x y => ∑ i, A i x * B i y
  have hT : projectiveNorm ν T < C := by
    refine lt_of_le_of_lt (sInf_le ⟨n,A,B,fun i => ?_,fun _ _ => rfl,rfl⟩) ?_
    · rw [hA,hB]
      exact hfin i
    · simp only [hA,hB]
      exact hlt
  obtain ⟨L,⟨hs,hi,hpos⟩,hL,hbnd⟩ := h₁ Q ν h9 T C hC hT
  let j : G → Q := fun x => if h : x ∈ H then π ⟨x,h⟩ else 1
  have hj : ∀ x y, x ∈ H → y ∈ H → j (x*y) = j x * j y := by
    intro x y hx hy
    simp only [j,dif_pos hx,dif_pos hy,dif_pos (H.mul_mem hx hy)]
    exact map_mul π ⟨x,hx⟩ ⟨y,hy⟩
  let q : G × G → Q × Q := fun x => (j x.1,j x.2)
  let J : ((G × G) × Bool) → ((Q × Q) × Bool) := fun x => (q x.1,x.2)
  refine ⟨H,fun x y => L (J x) (J y),?_,fun _ _ => hbnd _ _,fun _ _ => hs _ _,
    fun n u => hpos n (J ∘ u),?_,?_⟩
  · intro x hx
    by_contra h
    apply hx
    simp [hrep,ha,hE,h]
  · intro g x y hg hg' hx hx' hy hy'
    have hqx : q (g * x.1) = q g * q x.1 :=
      Prod.ext (hj _ _ hg hx) (hj _ _ hg' hx')
    have hqy : q (g * y.1) = q g * q y.1 :=
      Prod.ext (hj _ _ hg hy) (hj _ _ hg' hy')
    dsimp only [J]
    rw [hqx,hqy]
    exact hi (q g) (J x) (J y)
  · intro x hx hy
    have he : q 1 = 1 := by
      have h : j 1 = 1 := by
        simp only [j,dif_pos H.one_mem]
        exact map_one π
      exact Prod.ext h h
    have hinv : (j x.2)⁻¹ = π ⟨x.2⁻¹,H.inv_mem hy⟩ := by
      simp only [j,dif_pos hy]
      exact (map_inv π ⟨x.2,hy⟩).symm
    dsimp only [J]
    rw [he,hL,hrep]
    simp only [T,q,ha,hb,hE,dif_pos hx,dif_pos (H.inv_mem hy),hinv]
    simp only [j,dif_pos hx]

/-- Pointwise convergence of a uniformly bounded approximate diagonal,
including on nonmetrizable groups. -/
theorem diagonal_net {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {C : ℝ≥0∞} (h : ApproximateDiagonalBound μ C) :
    ∃ D : Finset (G → ℂ) × ℕ → G → G → ℂ, (∀ i, projectiveNorm μ (D i) ≤ C) ∧
      ∀ x y, Tendsto (fun i => D i x y) atTop (𝓝 (if x = y then 1 else 0)) := by
  let I := Finset (G → ℂ) × ℕ
  let S : I → Finset (G → ℂ) := fun i => i.1.filter (fun f => fourierNorm μ f < ⊤)
  have hs : ∀ i, ∀ f ∈ S i, fourierNorm μ f < ⊤ :=
    fun _ _ h => (Finset.mem_filter.mp h).2
  let δ : I → ℝ≥0∞ := fun i => (i.2 : ℝ≥0∞)⁻¹
  have hδ : ∀ i, 0 < δ i := fun i => ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have ht : Tendsto δ atTop (𝓝 0) := by
    refine ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_atTop.2 fun n => ?_)
    filter_upwards [eventually_ge_atTop ((∅,n) : I)] with i hi
    exact hi.2
  choose D hD he using fun i => h.2 (S i) (hs i) (δ i) (hδ i)
  refine ⟨D,hD,?_⟩
  intro x y
  obtain ⟨f,hf,hx,hy⟩ := separating_function μ x y
  let b : ℂ := if x = y then 1 else 0
  let z : I → ℂ := fun i => f x * D i x y - f x * b
  have hz : ∀ᶠ i in atTop, ‖z i‖ₑ ≤ δ i := by
    filter_upwards [eventually_ge_atTop (({f},0) : I)] with i hi
    have hm : f ∈ S i := Finset.mem_filter.mpr
      ⟨hi.1 (Finset.mem_singleton_self f),hf⟩
    obtain ⟨hc,ha⟩ := he i f hm
    by_cases hxy : x = y
    · subst y
      simpa [z,b] using (eval_fourier μ _ x).trans ha.le
    · simpa [z,b,hxy,hy hxy] using (eval_projective μ _ x y).trans hc.le
  have ht0 : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_enorm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => bot_le) hz)
  have ht1 := (ht0.add_const (f x * b)).div_const (f x)
  by_cases hxy : x = y
  · subst y
    simpa [z,b,hx,mul_comm (f x)] using ht1
  · simpa [z,b,hx,hxy,mul_comm (f x)] using ht1

/-- Taking an ultralimit of bounded Gram kernels gives the anti-diagonal
coefficient. Every fixed point eventually belongs to the local subgroup,
so invariance is retained for all translations. -/
theorem lower (h₁ : H1) {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    stieltjesNorm (antiDiagonalIndicator (G := G)) ≤ amenabilityConstant μ := by
  apply le_sInf
  intro B hB
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hb
  let C : ℝ≥0∞ := B + ε
  have hC : C < ⊤ := ENNReal.add_lt_top.mpr ⟨hb,ENNReal.coe_lt_top⟩
  have hlt : B < C := ENNReal.lt_add_right hb.ne (by exact_mod_cast hε.ne')
  obtain ⟨D,hD,hlim⟩ := diagonal_net μ hB
  choose U K hu hk hs hp hi ha using fun i => local_gram h₁ μ (D i) C hC ((hD i).trans_lt hlt)
  let I := Finset (G → ℂ) × ℕ
  let F : Ultrafilter I := Ultrafilter.of atTop
  have hF : (F : Filter I) ≤ atTop := Ultrafilter.of_le _
  have heu : ∀ x, ∀ᶠ i in (F : Filter I), x ∈ U i := by
    intro x
    have h : Tendsto (fun i => D i x x) (F : Filter I) (𝓝 1) := by
      simpa using (hlim x x).mono_left hF
    filter_upwards [h.eventually (isOpen_ne.mem_nhds one_ne_zero)] with i hi
    exact hu i x hi
  have hcompact : ∀ x y, ∃ z : ℂ, ‖z‖ ≤ C.toReal ∧
      Tendsto (fun i => K i x y) (F : Filter I) (𝓝 z) := by
    intro x y
    let g : I → ℂ := fun i => K i x y
    have hm : Metric.closedBall (0 : ℂ) C.toReal ∈ Ultrafilter.map g F := by
      apply Ultrafilter.mem_map.mpr
      change ∀ᶠ i in (F : Filter I), g i ∈ Metric.closedBall (0 : ℂ) C.toReal
      refine Eventually.of_forall fun i => ?_
      rw [Metric.mem_closedBall,dist_zero_right]
      simpa [g] using ENNReal.toReal_mono hC.ne (hk i x y)
    obtain ⟨z,hz,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    rw [Ultrafilter.coe_map] at ht
    exact ⟨z,hz,ht⟩
  choose L hnorm ht using hcompact
  refine sInf_le ⟨hC,L,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (ht x y) (ht y x).star
      (Eventually.of_forall fun i => hs i x y)
  · intro g x y
    refine tendsto_nhds_unique_of_eventuallyEq (ht _ _) (ht x y) ?_
    filter_upwards [heu g.1,heu g.2,heu x.1.1,heu x.1.2,heu y.1.1,heu y.1.2]
      with i hg1 hg2 hx1 hx2 hy1 hy2
    exact hi i g x y hg1 hg2 hx1 hx2 hy1 hy2
  · intro n u c
    have ht' : Tendsto (fun i => ∑ a, ∑ b, star (c a) * c b * K i (u a) (u b))
        (F : Filter I) (𝓝 (∑ a, ∑ b, star (c a) * c b * L (u a) (u b))) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        (ht (u a) (u b)).const_mul _
    exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp ht') (fun i => hp i n u c)
  · intro x
    have he : antiDiagonalIndicator x = if x.1 = x.2⁻¹ then 1 else 0 := by
      unfold antiDiagonalIndicator
      have hiff : x.2 = x.1⁻¹ ↔ x.1 = x.2⁻¹ := by
        constructor
        · intro h
          rw [h,inv_inv]
        · intro h
          rw [h,inv_inv]
      simp only [hiff]
    rw [he]
    refine tendsto_nhds_unique_of_eventuallyEq (ht _ _) ((hlim _ _).mono_left hF) ?_
    filter_upwards [heu x.1,heu x.2] with i hx hy
    exact ha i x hx hy
  · intro i
    exact (ENNReal.ofReal_le_iff_le_toReal hC.ne).mpr
      ((Complex.re_le_norm _).trans (hnorm _ _))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2507_05243.main := by
  intro h₁ h₂ h₃ h₄ G _ _ _ _ _ _ _ μ hμ hreg
  exact le_antisymm (upper h₂ h₃ h₄ μ) (lower h₁ μ)

end OMA.R_arxiv_2507_05243_R1
