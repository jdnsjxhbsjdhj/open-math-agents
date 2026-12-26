import OMAStatements.S_mo_492172
import Mathlib

-- Reduction mo-492172.R1 of Bad approximate unit in the Fourier algebra
-- Credit: @SirMacke
-- The target for every locally compact group in every universe follows from the target for
-- second countable groups in Type: H1 is the countable discrete case, H2 the non-discrete case.
-- Finitely many L2 vectors live on an open sigma-compact subgroup H and factor through H/K for a
-- compact normal K with H/K second countable (Kakutani-Kodaira), and coefficients transfer exactly.

namespace OMA.R_mo_492172_R1

open Set Filter Topology MeasureTheory Pointwise OMA.S_mo_492172

/-- The approximation property for countable discrete groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
    [Countable G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G),
    μ.IsHaarMeasure →
    ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, InFourierAlgebra μ u ∧
        ∀ i, FourierNormLt μ (fun x ↦ u x * f i x - f i x) ε

/-- The approximation property for second countable non-discrete locally compact groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G),
    ¬ DiscreteTopology G → μ.IsHaarMeasure →
    ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
      ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, InFourierAlgebra μ u ∧
        ∀ i, FourierNormLt μ (fun x ↦ u x * f i x - f i x) ε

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

theorem kakutani_kodaira {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SigmaCompactSpace H] (U : ℕ → Set H)
    (hU : ∀ n, U n ∈ 𝓝 (1 : H)) :
    ∃ K : Subgroup H, K.Normal ∧ IsCompact (K : Set H) ∧ (∀ n, (K : Set H) ⊆ U n) ∧
      SecondCountableTopology (H ⧸ K) := by
  choose F F1 F2 F3 F4 F5 using fun (W : {W : Set H // W ∈ 𝓝 (1 : H)}) (n : ℕ) =>
    kk_step W.1 W.2 (compactCovering H n) (isCompact_compactCovering H n)
  let V' : ℕ → {W : Set H // W ∈ 𝓝 (1 : H)} := fun n => Nat.rec ⟨F ⟨univ, univ_mem⟩ 0, F1 _ _⟩
    (fun n V => ⟨F ⟨V.1 ∩ U n, inter_mem V.2 (hU n)⟩ n, F1 _ _⟩) n
  let V : ℕ → Set H := fun n => (V' n).1
  have V1 : ∀ n, V n ∈ 𝓝 (1 : H) := fun n => (V' n).2
  have Vone : ∀ n, (1 : H) ∈ V n := fun n => mem_of_mem_nhds (V1 n)
  have Vc : ∀ n, IsCompact (V n) := by
    intro n; cases n
    · exact F2 _ _
    · exact F2 _ _
  have Vmul : ∀ n, ∀ a ∈ V (n + 1), ∀ b ∈ V (n + 1), a * b ∈ V n ∩ U n := fun n =>
    F3 ⟨V n ∩ U n, inter_mem (V1 n) (hU n)⟩ n
  have Vinv : ∀ n, ∀ a ∈ V (n + 1), a⁻¹ ∈ V n ∩ U n := fun n =>
    F4 ⟨V n ∩ U n, inter_mem (V1 n) (hU n)⟩ n
  have Vconj : ∀ n, ∀ v ∈ V (n + 1), ∀ x ∈ compactCovering H n, x * v * x⁻¹ ∈ V n ∩ U n :=
    fun n => F5 ⟨V n ∩ U n, inter_mem (V1 n) (hU n)⟩ n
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
  refine ⟨K, hKn, hKc, fun n => (hKV (n + 1)).trans ((Vsub n).trans inter_subset_right), ?_⟩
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

include hE in
theorem ext0_mem (p : Q → ℂ) (x : H) : E p x = p (π x) := by
  rw [hE]; exact Subtype.val_injective.extend_apply _ _ _

include hE in
theorem ext0_not_mem (p : Q → ℂ) {x : G} (hx : x ∉ H) : E p x = 0 := by
  rw [hE, Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2)]
  rfl

include hE in
theorem ext0_indicator (p : Q → ℂ) : (H : Set G).indicator (E p) = E p := by
  rw [indicator_eq_self]
  intro x hx
  by_contra h
  exact hx (ext0_not_mem H π E hE p h)

include hH in
theorem emb : MeasurableEmbedding (Subtype.val : H → G) :=
  MeasurableEmbedding.subtype_coe hH.measurableSet

include hH hπ hE in
theorem ext0_meas {p : Q → ℂ} (hp : StronglyMeasurable p) : StronglyMeasurable (E p) := by
  rw [hE]
  exact (emb H hH).stronglyMeasurable_extend (hp.comp_measurable hπ.measurable)
    stronglyMeasurable_zero

include hH in
theorem restrict_eq :
    μ.restrict (H : Set G) = Measure.map Subtype.val (μ.comap (Subtype.val : H → G)) := by
  rw [(emb H hH).map_comap, Subtype.range_coe]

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

include hH hπ hE hν in
theorem ext0_integral {p : Q → ℂ} (hp : StronglyMeasurable p) :
    ∫ x, E p x ∂μ = ∫ q, p q ∂ν := by
  rw [← ext0_indicator H π E hE, integral_indicator hH.measurableSet, restrict_eq μ H hH,
    (emb H hH).integral_map, hν, integral_map hπ.measurable.aemeasurable hp.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x => ext0_mem H π E hE p x)

include hH hπ hE hν in
theorem ext0_memLp (ψ : Lp ℂ 2 ν) : MemLp (E ψ) 2 μ :=
  ⟨(ext0_meas H hH π hπ E hE (Lp.stronglyMeasurable ψ)).aestronglyMeasurable, by
    rw [ext0_norm μ H hH π hπ E hE ν hν (Lp.stronglyMeasurable ψ)]; exact (Lp.memLp ψ).2⟩

include hE in
theorem ext0_sub (p q : Q → ℂ) : E p - E q = E (p - q) := by
  funext x
  by_cases hx : x ∈ H
  · have := ext0_mem H π E hE p ⟨x, hx⟩
    have := ext0_mem H π E hE q ⟨x, hx⟩
    have := ext0_mem H π E hE (p - q) ⟨x, hx⟩
    simp_all
  · simp [ext0_not_mem H π E hE _ hx]

include hH hπ hE hν hJ in
theorem J_isometry : Isometry J := by
  intro ψ φ
  rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae ((hJ ψ).sub (hJ φ)), ext0_sub H π E hE,
    ext0_norm μ H hH π hπ E hE ν hν ((Lp.stronglyMeasurable ψ).sub (Lp.stronglyMeasurable φ))]

include hH hπ hE hν hJ in
theorem J_norm (ψ : Lp ℂ 2 ν) : ‖J ψ‖ = ‖ψ‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hJ ψ),
    ext0_norm μ H hH π hπ E hE ν hν (Lp.stronglyMeasurable ψ)]

include hH hπ hE hν hJ in
theorem J_coefficient (ψ φ : Lp ℂ 2 ν) :
    coefficient μ (J ψ) (J φ) = E (coefficient ν ψ φ) := by
  funext g
  have h1 : coefficient μ (J ψ) (J φ) g = ∫ x, E ψ (g⁻¹ * x) * star (E φ x) ∂μ := by
    refine integral_congr_ae ?_
    have a := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (hJ ψ)
    filter_upwards [a, hJ φ] with x hx hy
    rw [hx, hy]
  rw [h1]
  by_cases hg : g ∈ H
  · have e := ext0_mem H π E hE (coefficient ν ψ φ) ⟨g, hg⟩
    simp only at e
    rw [e]
    have hs : StronglyMeasurable fun q : Q => ψ ((π ⟨g, hg⟩)⁻¹ * q) * star (φ q) :=
      ((Lp.stronglyMeasurable ψ).comp_measurable (measurable_const_mul _)).mul
        (continuous_star.comp_stronglyMeasurable (Lp.stronglyMeasurable φ))
    unfold coefficient
    rw [← ext0_integral μ H hH π hπ E hE ν hν hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ H
    · have e1 := ext0_mem H π E hE ψ (⟨g, hg⟩⁻¹ * ⟨x, hx⟩)
      have e2 := ext0_mem H π E hE φ ⟨x, hx⟩
      have e3 := ext0_mem H π E hE
        (fun q : Q => ψ ((π ⟨g, hg⟩)⁻¹ * q) * star (φ q)) ⟨x, hx⟩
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
  obtain ⟨K, hKn, hKc, hKU, hK2⟩ := kakutani_kodaira U hU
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
    e.symm.isEmbedding.secondCountableTopology, π, ?_, ?_, ?_, fun i => ⟨fun x hx => ?_, ?_⟩⟩
  · exact e.continuous.comp QuotientGroup.continuous_mk
  · exact em.surjective.comp QuotientGroup.mk_surjective
  · exact (e.isClosedEmbedding.tendsto_cocompact).comp
      (isProperMap_iff_tendsto_cocompact.1 hprop).2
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

theorem main : H1 → H2 → type_of% @OMA.S_mo_492172.main := by
  intro h1 h2 G _ _ _ _ _ _ _ μ hμ hreg n f hf ε hε
  choose ξ η hfe using hf
  let v : Fin n × Bool → Lp ℂ 2 μ := fun p => if p.2 then ξ p.1 else η p.1
  choose g g1 g2 g3 g4 using fun (p : Fin n × Bool) (m : ℕ) => approx μ (v p) m
  obtain ⟨dec, hdec⟩ : ∃ d : ℕ → Option ((Fin n × Bool) × ℕ), Function.Surjective d :=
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
  obtain ⟨H, hH, Q, iQ1, iQ2, iQ3, iQ4, iQ5, iQ6, π, hπ, hπs, hπc, hall⟩ := descend h hc hs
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
  have hξ : ∀ i, ∃ a, J a = ξ i := fun i => hrange (i, true)
  have hη : ∀ i, ∃ a, J a = η i := fun i => hrange (i, false)
  choose a ha using hξ
  choose b hb using hη
  have key : ∃ u : Q → ℂ, InFourierAlgebra ν u ∧ ∀ i, FourierNormLt ν
      (fun x ↦ u x * coefficient ν (a i) (b i) x
        - coefficient ν (a i) (b i) x) ε := by
    by_cases hd : DiscreteTopology Q
    · have : Countable Q := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
      exact h1 Q ν hνH n _ (fun i => ⟨a i, b i, rfl⟩) ε hε
    · exact h2 Q ν hd hνH n _ (fun i => ⟨a i, b i, rfl⟩) ε hε
  obtain ⟨u, ⟨c, d, rfl⟩, hu⟩ := key
  refine ⟨_, ⟨J c, J d, rfl⟩, fun i => ?_⟩
  obtain ⟨r, s, hrs, hlt⟩ := hu i
  refine ⟨J r, J s, ?_, by rwa [J_norm μ H hH π hπ E hE ν hν J hJ, J_norm μ H hH π hπ E hE ν hν J hJ]⟩
  have hco := J_coefficient μ H hH π hπ E hE ν hν J hJ
  rw [hco, hco, ← hrs, hfe i, ← ha i, ← hb i, hco]
  funext x
  by_cases hx : x ∈ H
  · have e := fun w : Q → ℂ => ext0_mem H π E hE w ⟨x, hx⟩
    simp only at e
    simp only [e]
  · simp [ext0_not_mem H π E hE _ hx]

end OMA.R_mo_492172_R1
