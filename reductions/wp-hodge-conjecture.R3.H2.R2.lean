import OMAReductions.R_wp_hodge_conjecture_R3

/-!
# Finite period detection and separation of individual cycles
Credit: @ogawa-tdu

A reduction of wp-hodge-conjecture.R3.H2. The first input concerns only
the complex span of the period functions on smooth cycles. The second
asks for one detecting test on each individual cycle on which a rational
cocycle gives an obstruction. No uniform choice is assumed there.

Select tests by strict dimension drops in the dual of the complex span.
The resulting family works for all cocycles at once. A separate extension
over the rationals recovers each cocycle on the full space of smooth cycles.
The space of cycles and the rational dimension of the target field need
not be finite. The empty family is allowed.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R2
open OMA.S_wp_hodge_conjecture

/-- Off-diagonal period functions on smooth cycles span a finite-dimensional
complex vector space. No cohomology model has to be chosen. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    let Z := {c : Chain (2*k) (HSpace n) // ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let Ω := {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω}
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun ω : Ω => fun c : Z => period ω.val c.val)))

/-- A single detecting test may depend on both the cocycle and the cycle.
No linear readings or simultaneous choices of forms are required. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k : ℕ, k ≤ d →
    ∀ φ : Simplex (2*k) (HSpace n) → ℚ,
      (∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        (∑ i : Fin (2*k+2), (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0) →
      (∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
        ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
          Finsupp.linearCombination ℚ φ a = 0) →
      ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        Finsupp.linearCombination ℚ φ c ≠ 0 →
          ∃ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω ∧ period ω c ≠ 0

/-- A family of linear tests on a finite-dimensional space has a subfamily
of size at most the dimension with the same common kernel. The target need
not be finite-dimensional and the index type may be empty. -/
theorem finite_detection {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (P : ι → V →ₗ[K] W) :
    ∃ (r : ℕ) (a : Fin r → ι), r ≤ Module.finrank K V ∧
      ∀ v : V, (∀ j, P (a j) v = 0) → ∀ i, P i v = 0 := by
  classical
  suffices aux : ∀ m : ℕ, ∀ U : Submodule K V, Module.finrank K U ≤ m →
      ∃ (r : ℕ) (a : Fin r → ι), r ≤ m ∧
        ∀ v : V, v ∈ U → (∀ j, P (a j) v = 0) → ∀ i, P i v = 0 by
    obtain ⟨r,a,hr,ha⟩ := aux (Module.finrank K V) ⊤ (by simp)
    exact ⟨r,a,hr,fun v => ha v Submodule.mem_top⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hU
    by_cases h : ∀ v : V, v ∈ U → ∀ i, P i v = 0
    · exact ⟨0,Fin.elim0,Nat.zero_le _,fun v hv _ => h v hv⟩
    push Not at h
    obtain ⟨v,hv,i,hi⟩ := h
    -- One test detects v, so its kernel strictly decreases the dimension.
    let T := U ⊓ LinearMap.ker (P i)
    have hlt : T < U := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      exact hi (LinearMap.mem_ker.mp (show v ∈ T from h hv).2)
    have hm := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hU
    obtain ⟨r,a,hr,ha⟩ := ih _ hm T le_rfl
    refine ⟨r+1,Fin.cons i a,lt_of_le_of_lt hr hm,?_⟩
    intro w hw he
    apply ha w
    · exact ⟨hw,LinearMap.mem_ker.mpr (by simpa only [Fin.cons_zero] using he 0)⟩
    · intro j
      simpa only [Fin.cons_succ] using he j.succ

/-- A second finite detection principle. It suffices that the functions
span a finite-dimensional space over their target field. The points being
tested need no vector space structure at all. -/
theorem span_detection {L V ι : Type} [Field L] (P : ι → V → L)
    [FiniteDimensional L (Submodule.span L (Set.range P))] :
    ∃ (r : ℕ) (a : Fin r → ι), r ≤ Module.finrank L (Submodule.span L (Set.range P)) ∧
      ∀ v : V, (∀ j, P (a j) v = 0) → ∀ i, P i v = 0 := by
  let U := Submodule.span L (Set.range P)
  let b (i : ι) : U := ⟨P i, Submodule.subset_span ⟨i,rfl⟩⟩
  -- Every evaluation at a point belongs to the dual of U.
  obtain ⟨r,a,hr,ha⟩ := finite_detection (fun i => Module.Dual.eval L U (b i))
  rw [Subspace.dual_finrank_eq] at hr
  refine ⟨r,a,hr,fun v => ?_⟩
  let ev : Module.Dual L U := (LinearMap.proj v).comp U.subtype
  exact ha ev

section
variable {K V W T : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]

/-- Choose one linear reconstruction on the measurement space. On realizable
data it returns a vector with precisely those measurements. -/
theorem linear_reconstruction (A : V →ₗ[K] W) :
    ∃ S : W →ₗ[K] V, ∀ v, A (S (A v)) = A v := by
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨S, hS⟩ := s.exists_extend
  refine ⟨S, fun v => ?_⟩
  have e : S (A v) = s (A.rangeRestrict v) := LinearMap.congr_fun hS (A.rangeRestrict v)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict v))

/-- A linear map annihilating the common kernel is a sum of linear readings
of the measurements. Only the index set needs to be finite. -/
theorem factor_finite {r : ℕ} (P : Fin r → V →ₗ[K] W) (F : V →ₗ[K] T)
    (h : ∀ v : V, (∀ i, P i v = 0) → F v = 0) :
    ∃ f : Fin r → (W →ₗ[K] T), ∀ v, F v = ∑ j, f j (P j v) := by
  let A : V →ₗ[K] (Fin r → W) := LinearMap.pi P
  obtain ⟨S, hS⟩ := linear_reconstruction A
  refine ⟨fun j => (F.comp S).comp (LinearMap.single K (fun _ : Fin r => W) j), fun v => ?_⟩
  have e : F (v - S (A v)) = 0 := by
    apply h
    intro i
    rw [map_sub, sub_eq_zero]
    exact congrFun (hS v).symm i
  rw [map_sub, sub_eq_zero] at e
  change F v = ∑ j, (F.comp S) (Pi.single j (A v j))
  rw [← map_sum, Finset.univ_sum_single]
  exact e
end

open OMA.R_wp_hodge_conjecture_R3 hiding H1 H2 main

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3.H2 := by
  intro finiteSpan detect n d X sm k hk
  let Z : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    { carrier := {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
      zero_mem' := ⟨zero_in _ X, fun _ h => (h rfl).elim, zero_cycle _⟩
      add_mem' := by
        rintro a b ⟨ha,sa,za⟩ ⟨hb,sb,zb⟩
        refine ⟨sum_in ha hb (Set.Subset.refl _) (Set.Subset.refl _), ?_, ?_⟩
        · intro s hs
          by_cases h : a s = 0
          · exact sb s (by simpa [h] using hs)
          exact sa s h
        · simpa using cycles_linear za zb 1
      smul_mem' := by
        rintro q a ⟨ha,sa,za⟩
        refine ⟨scale_in ha q, ?_, ?_⟩
        · intro s hs
          apply sa s
          intro h
          exact hs (by simp [h])
        · simpa using cycles_linear za (zero_cycle _) q }
  let Ω := {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω}
  let P := fun ω : Ω => fun c : Z => period ω.val c.val
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range P)) := finiteSpan n d X sm k hk
  obtain ⟨r,a,_,ha⟩ := span_detection P
  let M (j : Fin r) : Z →ₗ[ℚ] ℂ :=
    (Finsupp.linearCombination ℚ (simplexPeriod (a j).val)).comp Z.subtype
  have hm (j : Fin r) (c : Z) : M j c = P (a j) c := by
    simp only [M,P,LinearMap.comp_apply,Submodule.subtype_apply,
      Finsupp.linearCombination_apply,Rat.smul_def,period]
  intro φ hc hs
  let F := (Finsupp.linearCombination ℚ φ).comp Z.subtype
  have annihilates (c : Z) (hz : ∀ j, M j c = 0) : F c = 0 := by
    by_contra hn
    obtain ⟨ω,hω,hnz⟩ := detect n d X sm k hk φ hc hs c.val
      c.property.1 c.property.2.1 c.property.2.2 hn
    exact hnz (ha c (fun j => (hm j c).symm.trans (hz j)) ⟨ω,hω⟩)
  obtain ⟨f,hf⟩ := factor_finite M F annihilates
  refine ⟨r,fun j => (a j).val,f,fun j => (a j).property,?_⟩
  intro c hX hsm hz
  let v : Z := ⟨c,hX,hsm,hz⟩
  exact (hf v).trans (Finset.sum_congr rfl fun j _ => congrArg (f j) (hm j v))

end OMA.R_wp_hodge_conjecture_R3_H2_R2
