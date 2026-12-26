import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Dimension.Finrank

/-
# Proof of `wp-hodge-conjecture.R3.H2.R1.H1`

Proves finite dimensionality over `ℚ` of the image of smooth rational `2k`-cycles on a
smooth projective variety `X ⊆ HSpace n` modulo small-support cycles and boundaries.

## Proof outline
1. **Barycentric subdivision** (`two_set_subdivision`, reused from merged
   `proofs/wp-hodge-conjecture.R2.H3.R3.H2.lean` by `@scipher888`): Hatcher Prop. 2.21
   for rational singular cycles on `Y ⊆ U ∪ V` with `U, V` open, plus `boundary_boundary`.
2. **Mayer–Vietoris finite-dimensionality** (`finite_homology_iUnion_convex`):
   - Straight-line cone homotopy gives `Module.Finite ℚ (Homology q U)` for every convex `U`.
   - Two-set subdivision gives an exact surjection/kernel pair yielding
     `Module.Finite ℚ (Homology q (U ∪ V))` from `U`, `V`, and `U ∩ V`.
   - Induction on `m` proves `Module.Finite ℚ (Homology q (⋃ i : Fin m, U i))` for any finite
     family of open convex sets `U i`.
3. **Compactness and nearest-point tubular retraction** (`exists_open_retract_of_smoothProj`):
   - `ProjAlg n X` yields `IsCompact X` as the continuous image of the unit-sphere zero locus.
   - Via the Euclidean equivalence `HSpace n ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1) × Fin (n+1) × Bool)`
     and 1-variable Cauchy derivative bounds (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`),
     each holomorphic chart `φ = euc ∘ projPt ∘ g` has locally Lipschitz derivative, giving a
     local quadratic normal bound `dist(y₂ - y₁, T_{y₁} X') ≤ C_x ‖y₂ - y₁‖²`.
   - Compactness upgrades this to a uniform `C > 0` across `X'`, making the nearest point
     `r'(z) ∈ X'` unique and continuous on the open tube `W' = {z | dist(z, X') < 1 / (2 C)}`.
4. **Conclusion**: Cover compact `X ⊆ W` by finitely many open convex preimages of Euclidean
   balls inside `W`; their union `U` has finite-dimensional `Homology (2*k) U`, the retraction
   `r : U → X` surjects `Homology (2*k) U` onto `Homology (2*k) X`, and `range (B.mkQ ∘ Z.subtype)`
   is a submodule of a quotient of `Homology (2*k) X`, hence `Module.Finite ℚ`.
-/

namespace OMA.P_wp_hodge_conjecture_R3_H2_R1_H1

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R3 OMA.R_wp_hodge_conjecture_R3_H2_R1
open scoped BigOperators RealInnerProductSpace

noncomputable section

private def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

private lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

private lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

private lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

private lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

private lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

private lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Part 2: Affine simplices and affine chains inside `BarySimplex m` -/

private def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

private def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

private lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

private lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

private lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

private lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

private def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).property.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r) = (k : ℝ) + 1 := by
      calc (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r)
          = ∑ _i : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => (v i).property.2
        _ = (k : ℝ) + 1 := by simp
    rw [hsum]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp⟩

private lemma affSimplex_bary {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    affSimplex v (bary w) = bary (fun i => affSimplex v (w i)) := by
  ext r
  simp only [affSimplex_apply, bary]
  calc (∑ j : Fin (l + 1), ((1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j * (v j).val r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / ((k : ℝ) + 1)) * ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), (w i).val j * (v j).val r :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), (w i).val j * (v j).val r := by
        rw [Finset.sum_comm]

/-! ### Part 3: Affine chains, cone operator, and `∂² = 0` -/

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

private lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

private def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

private lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

private lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

private def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

private lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

private def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

private lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
    affBoundary 0 m (affCone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

private lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

private lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

private lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

private def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

private lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

private lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

private lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (p : BarySimplex m) (c : AffChain k m) :
    affMap f (affCone p c) = affCone (f p) (affMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

/-! ### Part 4: Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

private def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

private def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

private lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

private lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (homotop k w) = homotop k (affSimplex f ∘ w)
  | 0, w => by simp [homotop]
  | k + 1, w => by
    rw [homotop, homotop, affMap_affCone, affSimplex_bary]
    congr 1
    rw [map_sub, map_sub, affMap_single, affMap_subdiv, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_homotop f k (w ∘ i.succAbove)]
    rfl

private lemma affBoundary_subdiv :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary k m (subdiv (k + 1) v) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [subdiv, affBoundary_affCone_zero]
    have haug : aug (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove)) = 0 := by
      simp only [subdiv]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
      norm_num
    rw [haug, zero_smul, sub_zero]
  | k + 1, m, v => by
    rw [subdiv, affBoundary_affCone_succ]
    have hzero : affBoundary k m
        (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary k m (((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • subdiv k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_subdiv k m (v ∘ i.succAbove)]
        rfl
      simp_rw [hterm]
      exact double_face_cancel (fun w => subdiv k w) v
    rw [hzero, map_zero, sub_zero]

private lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

private lemma affBoundary_homotop_succ :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary (k + 1) m (homotop (k + 1) v) =
        Finsupp.single v 1 - subdiv (k + 1) v -
          ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have h0 : affBoundary 0 m (Finsupp.single v 1 - subdiv 1 v -
        ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • homotop 0 (v ∘ i.succAbove)) = 0 := by
      simp only [homotop, smul_zero, Finset.sum_const_zero, sub_zero, map_sub,
        affBoundary_single, affBoundary_subdiv, one_smul]
      have heq : (∑ i : Fin 2, Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
          ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [subdiv]
      rw [heq, sub_self]
    rw [h0, map_zero, sub_zero]
  | k + 1, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have hzero : affBoundary (k + 1) m (Finsupp.single v 1 - subdiv (k + 2) v -
        ∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sub, map_sub, affBoundary_single, one_smul, affBoundary_subdiv, map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary (k + 1) m (((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 -
          ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove) -
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • homotop k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_homotop_succ k m (v ∘ i.succAbove), smul_sub, smul_sub]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        double_face_cancel (fun w => homotop k w) v, sub_zero]
      have h1 : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℚ)) =
          ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h1, sub_sub_sub_cancel_right, sub_self]
    rw [hzero, map_zero, sub_zero]

/-! ### Part 5: Subdivision and homotopy operators on singular chains `Chain k E` -/

private def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

private def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

private lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

private lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

private lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (subdivChain (k + 1) c) = subdivChain k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [subdivChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_subdiv, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivChain_single, map_smul, map_smul]
    congr 1
    unfold simplexFace
    rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
        stdVert (k + 1) ∘ i.succAbove := by
      funext a; exact affSimplex_stdVert_apply _ a
    rw [hcomp]

private lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (homotopChain 0 c) = c - subdivChain 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s q =>
    rw [homotopChain_single, subdivChain_single, map_smul, boundary_pushChain,
      ← evalAff_affBoundary, affBoundary_homotop_zero, map_sub, map_sub,
      evalAff_single, pushChain_single, affSimplex_stdVert, ContinuousMap.comp_id,
      smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homotopChain (k + 1) c) + homotopChain k (boundary k c) =
      c - subdivChain (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h := congrArg₂ (· + ·) hx hy
    have hlhs : boundary (k + 1) (homotopChain (k + 1) x) +
        boundary (k + 1) (homotopChain (k + 1) y) +
        (homotopChain k (boundary k x) + homotopChain k (boundary k y)) =
        (boundary (k + 1) (homotopChain (k + 1) x) + homotopChain k (boundary k x)) +
        (boundary (k + 1) (homotopChain (k + 1) y) + homotopChain k (boundary k y)) := by abel
    rw [hlhs, h]
    abel
  | single s q =>
    rw [homotopChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_homotop_succ,
      map_sub, map_sub, map_sub, map_sub, evalAff_single, pushChain_single,
      affSimplex_stdVert, ContinuousMap.comp_id, map_sum, map_sum, subdivChain_single,
      smul_sub, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : (∑ i : Fin (k + 2), homotopChain k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
        ∑ i : Fin (k + 2), pushChain s (evalAff (((-1 : ℚ) ^ i.val) • homotop k (stdVert (k + 1) ∘ i.succAbove))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homotopChain_single, map_smul, map_smul]
      congr 1
      unfold simplexFace
      rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_homotop]
      have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
          stdVert (k + 1) ∘ i.succAbove := by
        funext a; exact affSimplex_stdVert_apply _ a
      rw [hcomp]
    rw [hsum]
    abel

private lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

private lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Part 6: Iterated subdivision and mesh-diameter contraction -/

private lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

private lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

private lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hY : ChainIn Y c) (hc : IsCycle c) :
    ∃ b : Chain (k + 1) E, ChainIn Y b ∧ boundary k b = c - (subdivChain k)^[r] c := by
  refine ⟨∑ t ∈ Finset.range r, homotopChain k ((subdivChain k)^[t] c), ?_, ?_⟩
  · refine chainIn_sum (Finset.range r) _ fun t _ => ?_
    exact chainIn_homotopChain (chainIn_subdivIter t hY)
  · rw [map_sum]
    have hterm : ∀ t ∈ Finset.range r,
        boundary k (homotopChain k ((subdivChain k)^[t] c)) =
          (subdivChain k)^[t] c - (subdivChain k)^[t + 1] c := by
      intro t _
      rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t hc), Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Affine-level iterated subdivision operator `AffChain k m →ₗ[ℚ] AffChain k m`. -/
private def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

private lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

private lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
    subdivChain k (evalAff c) = evalAff (subdivAff k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, subdivChain_single, subdivAff_single, map_smul,
      ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex v ∘ stdVert k = v := by
      funext a; exact affSimplex_stdVert_apply v a
    rw [hcomp]

private lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

private lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Part 7: Metric diameter contraction in `BarySimplex m` -/

private lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
    dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have hx0 : 0 ≤ x.val r := x.property.1 r
  have hy0 : 0 ≤ y.val r := y.property.1 r
  have hx1 : x.val r ≤ 1 := by
    calc x.val r ≤ ∑ i : Fin (m + 1), x.val i :=
          Finset.single_le_sum (fun i _ => x.property.1 i) (Finset.mem_univ r)
      _ = 1 := x.property.2
  have hy1 : y.val r ≤ 1 := by
    calc y.val r ≤ ∑ i : Fin (m + 1), y.val i :=
          Finset.single_le_sum (fun i _ => y.property.1 i) (Finset.mem_univ r)
      _ = 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

private lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq, affSimplex_apply, affSimplex_apply]
  have hdiff : (∑ i : Fin (k + 1), x.val i * (v i).val r) -
      (∑ j : Fin (k + 1), y.val j * (v j).val r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r) := by
    have h1 : (∑ i : Fin (k + 1), x.val i * (v i).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc x.val i * (v i).val r = x.val i * (∑ j : Fin (k + 1), y.val j) * (v i).val r := by
            rw [y.property.2, mul_one]
        _ = (∑ j : Fin (k + 1), x.val i * y.val j) * (v i).val r := by rw [Finset.mul_sum]
        _ = ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin (k + 1), y.val j * (v j).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v j).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc y.val j * (v j).val r = (∑ i : Fin (k + 1), x.val i) * y.val j * (v j).val r := by
            rw [x.property.2, one_mul]
        _ = (∑ i : Fin (k + 1), x.val i * y.val j) * (v j).val r := by rw [Finset.sum_mul]
        _ = ∑ i : Fin (k + 1), x.val i * y.val j * (v j).val r := Finset.sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (x.property.1 i) (y.property.1 j))]
        have hcoord : |(v i).val r - (v j).val r| ≤ D := by
          have := dist_le_pi_dist (v i).val (v j).val r
          rw [Real.dist_eq] at this
          exact this.trans (hv i j)
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = D := by
        have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D) =
            (∑ i : Fin (k + 1), x.val i) * (∑ j : Fin (k + 1), y.val j) * D := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this, x.property.2, y.property.2, one_mul, one_mul]

private lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq]
  change |(1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r| ≤ _
  have hdiff : (1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r =
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_va : (∑ i : Fin (k + 1), (v a).val r) = ((k : ℝ) + 1) * (v a).val r := by
      simp
    have herase : (∑ i : Fin (k + 1), ((v i).val r - (v a).val r)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum_va]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hcard : (Finset.univ.erase a).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  calc (1 / ((k : ℝ) + 1)) * |∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r)|
      ≤ (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, |(v i).val r - (v a).val r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have := dist_le_pi_dist (v i).val (v a).val r
        rw [Real.dist_eq] at this
        exact this.trans (hv i a)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring

private lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (t : BarySimplex k) :
    dist (bary v) (affSimplex v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq, affSimplex_apply]
  have hdiff : (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r =
      ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
    calc (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r
        = (∑ i : Fin (k + 1), t.val i) * (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [t.property.2, one_mul]
      _ = (∑ i : Fin (k + 1), t.val i * (bary v).val r) - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r)|
      ≤ ∑ i : Fin (k + 1), |t.val i * ((bary v).val r - (v i).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), t.val i * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
        have hcoord : |(bary v).val r - (v i).val r| ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
          have := dist_le_pi_dist (bary v).val (v i).val r
          rw [Real.dist_eq] at this
          exact this.trans (dist_bary_vertex_le hD v hv i)
        exact mul_le_mul_of_nonneg_left hcoord (t.property.1 i)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [← Finset.sum_mul, t.property.2, one_mul]

private lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
    {w : Fin (k + 2) → BarySimplex m} (hw : affCone p c w ≠ 0) :
    ∃ w' : Fin (k + 1) → BarySimplex m, c w' ≠ 0 ∧ w = Fin.cons p w' := by
  have hsum : affCone p c = ∑ w' ∈ c.support, Finsupp.single (Fin.cons p w') (c w') := by
    rw [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => by simp
  rw [hsum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w', hw'mem, hw'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨w', Finsupp.mem_support_iff.mp hw'mem, ?_⟩
  by_contra hne
  exact hw'ne (Finsupp.single_eq_of_ne hne)

private lemma subdiv_support_diam :
    ∀ (k m : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (v : Fin (k + 1) → BarySimplex m),
        (∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D) →
        ∀ w : Fin (k + 1) → BarySimplex m, subdiv k v w ≠ 0 →
          (∀ c : Fin (k + 1), ∃ t : BarySimplex k, w c = affSimplex v t) ∧
          (∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, m, D, hD, v, _, w, hw => by
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun c => ⟨stdVert 0 c, (affSimplex_stdVert_apply w c).symm⟩, fun a b => ?_⟩
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | k + 1, m, D, hD, v, hv, w, hw => by
    simp only [subdiv] at hw
    obtain ⟨w', hw'ne, rfl⟩ := support_affCone_mem (bary v) _ hw
    rw [Finsupp.finsetSum_apply] at hw'ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'ne
    have hsub_ne : subdiv k (v ∘ i.succAbove) w' ≠ 0 := by
      intro h0; exact hi (by simp [h0])
    have hv_i : ∀ a b : Fin (k + 1), dist ((v ∘ i.succAbove) a) ((v ∘ i.succAbove) b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := subdiv_support_diam k m hD (v ∘ i.succAbove) hv_i w' hsub_ne
    have hconv_v : ∀ c : Fin (k + 1), ∃ t : BarySimplex (k + 1), w' c = affSimplex v t := by
      intro c
      obtain ⟨t', ht'⟩ := hconv' c
      refine ⟨affSimplex (stdVert (k + 1) ∘ i.succAbove) t', ?_⟩
      rw [ht']
      have hface := simplexFace_affSimplex v i
      unfold simplexFace at hface
      rw [stdSimplex_map_eq_affSimplex] at hface
      exact (congrArg (fun (f : Simplex k (BarySimplex m)) => f t') hface).symm
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · cases c using Fin.cases with
      | zero =>
        refine ⟨bary (stdVert (k + 1)), ?_⟩
        rw [Fin.cons_zero, affSimplex_bary]
        congr 1
        funext j; exact (affSimplex_stdVert_apply v j).symm
      | succ c' =>
        rw [Fin.cons_succ]
        exact hconv_v c'
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp; positivity
        | succ b' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨t, ht⟩ := hconv_v b'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
          obtain ⟨t, ht⟩ := hconv_v a'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
        | succ b' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hratio hD)

private lemma subdivAffIter_diam (k : ℕ) :
    ∀ r : ℕ, ∀ w : Fin (k + 1) → BarySimplex k,
      ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))) w ≠ 0 →
        ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro w hw a b
    have heq : w = stdVert k := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    simpa using dist_le_one_barySimplex (stdVert k a) (stdVert k b)
  | succ r ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))
    have hsum : subdivAff k k c = ∑ v ∈ c.support, c v • subdiv k v := by
      rw [subdivAff, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum, Finsupp.finsetSum_apply] at hw
    obtain ⟨v, hvmem, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsub_ne : subdiv k v w ≠ 0 := by
      intro h0; exact hvne (by simp [h0])
    have hv_diam := ih v (Finsupp.mem_support_iff.mp hvmem)
    have hD0 : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by positivity
    have hstep := (subdiv_support_diam k k hD0 v hv_diam w hsub_ne).2 a b
    simpa [pow_succ'] using hstep

/-! ### Part 8: Compactness of `BarySimplex j` and Lebesgue number lemma -/

private lemma isCompact_barySimplex (j : ℕ) :
    IsCompact (Set.univ : Set (BarySimplex j)) := by
  have hsub : _root_.stdSimplex ℝ (Fin (j + 1)) ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (j + 1))) := by
    have heq : _root_.stdSimplex ℝ (Fin (j + 1)) =
        (⋂ i : Fin (j + 1), {x : Fin (j + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (j + 1) → ℝ | ∑ i : Fin (j + 1), x i = 1} := by
      ext x; simp [_root_.stdSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Fin (j + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset hclosed hsub)
  exact isCompact_univ

private lemma exists_lebesgue_two_open {E : Type} [TopologicalSpace E]
    {Y U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hYUV : Y ⊆ U ∪ V)
    {j : ℕ} (s : Simplex j E) (hsY : ∀ x, s x ∈ Y) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (w : Fin (j + 1) → BarySimplex j),
        (∀ a b : Fin (j + 1), dist (w a) (w b) < δ) →
        (∀ x : BarySimplex j, s (affSimplex w x) ∈ U) ∨
        (∀ x : BarySimplex j, s (affSimplex w x) ∈ V) := by
  let cov : Bool → Set (BarySimplex j) := fun b => if b then s ⁻¹' U else s ⁻¹' V
  have hopen : ∀ b : Bool, IsOpen (cov b) := by
    intro b; cases b <;> simp [cov]
    · exact hV.preimage s.continuous
    · exact hU.preimage s.continuous
  have hcover : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ b : Bool, cov b := by
    intro x _
    rcases hYUV (hsY x) with hxU | hxV
    · exact Set.mem_iUnion.mpr ⟨true, hxU⟩
    · exact Set.mem_iUnion.mpr ⟨false, hxV⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma
    (isCompact_barySimplex j) hopen hcover
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  let x₀ : BarySimplex j := affSimplex w (stdVert j 0)
  obtain ⟨b, hb⟩ := hδ x₀ (Set.mem_univ x₀)
  have hball : ∀ x : BarySimplex j, dist x₀ (affSimplex w x) < δ := by
    intro x
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
    have hD_lt : D < δ := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hw p.1 p.2
    have hD_nonneg : 0 ≤ D := le_trans dist_nonneg
      (Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ ((0 : Fin (j + 1)), (0 : Fin (j + 1)))))
    have hv : ∀ a c : Fin (j + 1), dist (w a) (w c) ≤ D := fun a c =>
      Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ (a, c))
    exact lt_of_le_of_lt (dist_affSimplex_le hD_nonneg w hv (stdVert j 0) x) hD_lt
  cases b
  · right
    intro x
    exact hb (hball x)
  · left
    intro x
    exact hb (hball x)

/-! ### Main theorem -/


private lemma two_set_subdivision {E : Type} [TopologicalSpace E]
    {Y U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hYUV : Y ⊆ U ∪ V)
    {j : ℕ} (a : Chain j E) (haY : ChainIn Y a) (haCyc : IsCycle a) :
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) ∧
      ∃ b : Chain (j + 1) E, ChainIn Y b ∧ boundary j b = a - u := by
  classical
  -- Obtain a positive Lebesgue number δ for each simplex in `a.support`
  have hex : ∀ s ∈ a.support,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (w : Fin (j + 1) → BarySimplex j),
          (∀ p q : Fin (j + 1), dist (w p) (w q) < δ) →
          (∀ x : BarySimplex j, s (affSimplex w x) ∈ U) ∨
          (∀ x : BarySimplex j, s (affSimplex w x) ∈ V) := fun s hs =>
    exists_lebesgue_two_open hU hV hYUV s (haY s (Finsupp.mem_support_iff.mp hs))
  choose δf hδpos hδsmall using hex
  -- Uniform positive lower bound δ across the finite support of `a`
  let δ : ℝ :=
    if hne : a.support.Nonempty then
      a.support.attach.inf' (Finset.attach_nonempty_iff.mpr hne) (fun s => δf s.1 s.2)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro s _
      exact hδpos s.1 s.2
    · exact one_pos
  have hδ_le : ∀ (s : Simplex j E) (hs : s ∈ a.support), δ ≤ δf s hs := by
    intro s hs
    have hne : a.support.Nonempty := ⟨s, hs⟩
    dsimp only [δ]
    rw [dif_pos hne]
    exact Finset.inf'_le (f := fun x : {x // x ∈ a.support} => δf x.1 x.2) (Finset.mem_attach _ ⟨s, hs⟩)
  -- Choose iteration count r with `(j / (j + 1))^r < δ`
  have hq_nonneg : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hq_lt_one : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have htend : Filter.Tendsto (fun r : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend δ hδ_pos)
  have hpow_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ r < δ := by
    have h := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nonneg r)] at h
    exact h
  -- Set u = subdivChain^[r] a and extract b from telescoping homotopy
  refine ⟨(subdivChain j)^[r] a, chainIn_subdivIter r haY, isCycle_subdivIter r haCyc, ?_,
    exists_homotopy_subdivIter r haY haCyc⟩
  -- Verify every simplex in the support of `u` maps into U or into V
  intro σ hσ
  have ha_eq : a = ∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    have hlin : ∀ m : ℕ, ∀ (f : Simplex j E → Chain j E),
        (subdivChain j)^[m] (∑ s ∈ a.support, a s • f s) =
          ∑ s ∈ a.support, a s • (subdivChain j)^[m] (f s) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [map_smul, Function.iterate_succ_apply']
    conv_lhs => rw [ha_eq]
    exact hlin r (fun s => Finsupp.single s (1 : ℚ))
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0; exact hsne (by simp [h0])
  rw [subdivIter_single] at hiter_ne
  set c := (subdivAff j j)^[r] (Finsupp.single (stdVert j) (1 : ℚ))
  have hpush_eq : pushChain s (evalAff c) =
      ∑ w ∈ c.support, Finsupp.single (s.comp (affSimplex w)) (c w) := by
    have heval : evalAff c = ∑ w ∈ c.support, Finsupp.single (affSimplex w) (c w) := by
      rw [evalAff, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun w _ => pushChain_single s (affSimplex w) (c w)
  rw [hpush_eq, Finsupp.finsetSum_apply] at hiter_ne
  obtain ⟨w, hwmem, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hiter_ne
  have hσ_eq : σ = s.comp (affSimplex w) := by
    by_contra hne
    exact hwne (Finsupp.single_eq_of_ne hne)
  subst hσ_eq
  have hw_diam : ∀ p q : Fin (j + 1), dist (w p) (w q) < δf s hs := fun p q =>
    lt_of_le_of_lt (subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem) p q)
      (lt_of_lt_of_le hpow_lt (hδ_le s hs))
  exact hδsmall s hs w hw_diam


/-! ### Part 6: `∂ ∘ ∂ = 0`, Singular Homology `Homology q A`, and Mayer–Vietoris Finiteness -/

private lemma succAbove_comp_succAbove_comm {k : ℕ} {i : Fin (k + 3)} {j : Fin (k + 2)}
    (hij : j.castSucc < i) :
    i.succAbove ∘ j.succAbove =
      j.castSucc.succAbove ∘ (i.pred (fun h => by subst h; exact Fin.not_lt_zero _ hij)).succAbove := by
  funext a
  ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def] at hij ⊢
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at * <;> omega

private lemma boundary_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 2) E) : boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [boundary_single, map_smul, map_sum]
    suffices h : (∑ i : Fin (k + 3), boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) = 0 by
      rw [h, smul_zero]
    have hterm : ∀ i : Fin (k + 3),
        boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
          ∑ j : Fin (k + 2),
            Finsupp.single (simplexFace (simplexFace s i) j) ((-1 : ℚ) ^ (i.val + j.val)) := by
      intro i
      rw [boundary_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, pow_add]
    simp_rw [hterm]
    let term (i : Fin (k + 3)) (j : Fin (k + 2)) : Chain k E :=
      Finsupp.single (simplexFace (simplexFace s i) j) ((-1 : ℚ) ^ (i.val + j.val))
    have hsplit : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), term i j) =
        (∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => p.2.castSucc < p.1),
          term p.1 p.2) +
        (∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => ¬ p.2.castSucc < p.1),
          term p.1 p.2) := by
      rw [Finset.sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
    rw [hsplit]
    let S₁ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => p.2.castSucc < p.1)
    let S₂ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => ¬ p.2.castSucc < p.1)
    have hne0 : ∀ {i : Fin (k + 3)} {j : Fin (k + 2)}, j.castSucc < i → i ≠ 0 :=
      fun h h0 => by subst h0; exact Fin.not_lt_zero _ h
    have hneg : ∑ p ∈ S₁, term p.1 p.2 = -(∑ p ∈ S₂, term p.1 p.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (hne0 (Finset.mem_filter.mp hp).2)))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_def,
          Fin.val_castSucc, Fin.val_pred]
        have : p.2.val < p.1.val := hlt
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt₁ : p₁.2.castSucc < p₁.1 := (Finset.mem_filter.mp hp₁).2
        have hlt₂ : p₂.2.castSucc < p₂.1 := (Finset.mem_filter.mp hp₂).2
        have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
        have h2 : p₁.1.pred (hne0 hlt₁) = p₂.1.pred (hne0 hlt₂) := congrArg Prod.snd heq
        apply Prod.ext
        · ext; have := congrArg Fin.val h2; simp only [Fin.val_pred] at this
          have : p₁.2.val < p₁.1.val := hlt₁
          have : p₂.2.val < p₂.1.val := hlt₂
          omega
        · ext; simpa using congrArg Fin.val h1
      · intro q hq
        have hle : q.1 ≤ q.2.castSucc := not_lt.mp (Finset.mem_filter.mp hq).2
        have hq1_lt : q.1.val < k + 2 := by
          have h1 : q.1.val ≤ q.2.val := hle
          have h2 : q.2.val < k + 2 := q.2.isLt
          omega
        refine ⟨(q.2.succ, ⟨q.1.val, hq1_lt⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc, Fin.val_succ]
          have : q.1.val ≤ q.2.val := hle
          omega
        · apply Prod.ext
          · ext; simp
          · ext; simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hface : simplexFace (simplexFace s p.1) p.2 =
            simplexFace (simplexFace s p.2.castSucc) (p.1.pred (hne0 hlt)) := by
          have hcomp := succAbove_comp_succAbove_comm hlt
          have h1 := stdSimplex_map_eq_affSimplex p.1
          have h2 := stdSimplex_map_eq_affSimplex p.2
          have h3 := stdSimplex_map_eq_affSimplex p.2.castSucc
          have h4 := stdSimplex_map_eq_affSimplex (p.1.pred (hne0 hlt))
          have hl : (⟨_root_.stdSimplex.map p.1.succAbove, _root_.stdSimplex.continuous_map p.1.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map p.2.succAbove, _root_.stdSimplex.continuous_map p.2.succAbove⟩ =
              affSimplex (stdVert (k + 2) ∘ (p.1.succAbove ∘ p.2.succAbove)) := by
            rw [h1, h2, affSimplex_comp]
            congr 1; funext a; exact affSimplex_stdVert_apply _ _
          have hr : (⟨_root_.stdSimplex.map p.2.castSucc.succAbove,
                _root_.stdSimplex.continuous_map p.2.castSucc.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map (p.1.pred (hne0 hlt)).succAbove,
                _root_.stdSimplex.continuous_map (p.1.pred (hne0 hlt)).succAbove⟩ =
              affSimplex (stdVert (k + 2) ∘
                (p.2.castSucc.succAbove ∘ (p.1.pred (hne0 hlt)).succAbove)) := by
            rw [h3, h4, affSimplex_comp]
            congr 1; funext a; exact affSimplex_stdVert_apply _ _
          have hlr : (⟨_root_.stdSimplex.map p.1.succAbove, _root_.stdSimplex.continuous_map p.1.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map p.2.succAbove, _root_.stdSimplex.continuous_map p.2.succAbove⟩ =
              (⟨_root_.stdSimplex.map p.2.castSucc.succAbove,
                _root_.stdSimplex.continuous_map p.2.castSucc.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map (p.1.pred (hne0 hlt)).succAbove,
                _root_.stdSimplex.continuous_map (p.1.pred (hne0 hlt)).succAbove⟩ := by
            rw [hl, hr, hcomp]
          ext t
          exact congrArg s (congrArg (fun f : Simplex k (BarySimplex (k + 2)) => f t) hlr)
        dsimp only [term]
        rw [hface, ← Finsupp.single_neg]
        congr 1
        have hp1 : 1 ≤ p.1.val := by have : p.2.val < p.1.val := hlt; omega
        have hexp : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred (hne0 hlt)).val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_pred]; omega
        rw [hexp, pow_succ]
        ring
    rw [hneg, neg_add_cancel]

private lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (-c) := by
  intro s hs t; exact hc s (by simpa using hs) t

private lemma chainIn_sub {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) : ChainIn X (c₁ - c₂) := by
  rw [sub_eq_add_neg]; exact chainIn_add h₁ (chainIn_neg h₂)

private lemma chainIn_mono {k : ℕ} {E : Type*} [TopologicalSpace E] {X Y : Set E}
    (hXY : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) : ChainIn Y c :=
  fun s hs t => hXY (hc s hs t)

private lemma chainIn_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {b : Chain (k + 1) E} (hb : ChainIn X b) : ChainIn X (boundary k b) := by
  have hsum : boundary k b =
      ∑ s ∈ b.support, b s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    rw [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum b.support _ fun s hs => chainIn_smul _ (chainIn_sum Finset.univ _ fun i _ => ?_)
  exact chainIn_single _ _ fun t => hb s (Finsupp.mem_support_iff.mp hs) _

private lemma isCycle_zero {k : ℕ} {E : Type*} [TopologicalSpace E] : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => simp [IsCycle]

private lemma isCycle_add {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c₁ c₂ : Chain k E} (h₁ : IsCycle c₁) (h₂ : IsCycle c₂) : IsCycle (c₁ + c₂) := by
  cases k with
  | zero => trivial
  | succ j => simp only [IsCycle] at h₁ h₂ ⊢; rw [map_add, h₁, h₂, add_zero]

private lemma isCycle_smul {k : ℕ} {E : Type*} [TopologicalSpace E]
    (q : ℚ) {c : Chain k E} (hc : IsCycle c) : IsCycle (q • c) := by
  cases k with
  | zero => trivial
  | succ j => simp only [IsCycle] at hc ⊢; rw [map_smul, hc, smul_zero]

private lemma isCycle_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (b : Chain (k + 1) E) : IsCycle (boundary k b) := by
  cases k with
  | zero => trivial
  | succ j => exact boundary_boundary b

private def cycleSubmodule (q : ℕ) {E : Type*} [TopologicalSpace E] (A : Set E) :
    Submodule ℚ (Chain q E) where
  carrier := {c | ChainIn A c ∧ IsCycle c}
  zero_mem' := ⟨chainIn_zero A, isCycle_zero⟩
  add_mem' := fun h₁ h₂ => ⟨chainIn_add h₁.1 h₂.1, isCycle_add h₁.2 h₂.2⟩
  smul_mem' := fun r _ hc => ⟨chainIn_smul r hc.1, isCycle_smul r hc.2⟩

private def boundarySubmodule (q : ℕ) {E : Type*} [TopologicalSpace E] (A : Set E) :
    Submodule ℚ (Chain q E) where
  carrier := {c | ∃ b : Chain (q + 1) E, ChainIn A b ∧ boundary q b = c}
  zero_mem' := ⟨0, chainIn_zero A, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact ⟨b₁ + b₂, chainIn_add hb₁ hb₂, map_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨b, hb, rfl⟩
    exact ⟨r • b, chainIn_smul r hb, map_smul _ _ _⟩

private abbrev Homology (q : ℕ) {E : Type*} [TopologicalSpace E] (A : Set E) :=
  cycleSubmodule q A ⧸ (boundarySubmodule q A).comap (cycleSubmodule q A).subtype

private def homologyMk {q : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E} :
    cycleSubmodule q A →ₗ[ℚ] Homology q A :=
  ((boundarySubmodule q A).comap (cycleSubmodule q A).subtype).mkQ

private lemma homologyMk_eq_zero_iff {q : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    (x : cycleSubmodule q A) :
    homologyMk x = 0 ↔ ∃ b : Chain (q + 1) E, ChainIn A b ∧ boundary q b = x.val := by
  change ((boundarySubmodule q A).comap (cycleSubmodule q A).subtype).mkQ x = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

private lemma homologyMk_add {q : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    (x y : cycleSubmodule q A) :
    homologyMk x + homologyMk y = homologyMk (x + y) :=
  (map_add homologyMk x y).symm

private lemma homologyMk_smul {q : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    (r : ℚ) (x : cycleSubmodule q A) :
    r • homologyMk x = homologyMk (r • x) :=
  (map_smul homologyMk r x).symm

private def homologyMapInc {q : ℕ} {E : Type*} [TopologicalSpace E] {A B : Set E} (hAB : A ⊆ B) :
    Homology q A →ₗ[ℚ] Homology q B :=
  Submodule.liftQ _
    (homologyMk.comp (Submodule.inclusion (fun _ hc => ⟨chainIn_mono hAB hc.1, hc.2⟩)))
    (by
      rintro ⟨c, hc⟩ hmem
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
      obtain ⟨b, hb, hbc⟩ := hmem
      exact ⟨b, chainIn_mono hAB hb, hbc⟩)

/-! #### Straight-line cone homotopy for convex sets -/

private lemma bary_coord_le_one {q : ℕ} (t : BarySimplex q) (i : Fin (q + 1)) :
    t.val i ≤ 1 := by
  have hle := Finset.single_le_sum (f := t.val) (fun j _ => t.property.1 j) (Finset.mem_univ i)
  linarith [t.property.2]

private lemma bary_tail_sum {q : ℕ} (t : BarySimplex (q + 1)) :
    ∑ i : Fin (q + 1), t.val i.succ = 1 - t.val 0 := by
  have h := t.property.2
  rw [Fin.sum_univ_succ] at h
  linarith

private def coneRescale {q : ℕ} (t : BarySimplex (q + 1)) (ht : t.val 0 ≠ 1) : BarySimplex q :=
  ⟨fun i => t.val i.succ / (1 - t.val 0), by
    have hpos : 0 < 1 - t.val 0 := lt_of_le_of_ne (sub_nonneg.mpr (bary_coord_le_one t 0))
      (sub_ne_zero.mpr (Ne.symm ht)).symm
    refine ⟨fun i => div_nonneg (t.property.1 i.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div, bary_tail_sum, div_self hpos.ne']⟩

private def coneMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) : Simplex (q + 1) E where
  toFun t :=
    if h : t.val 0 = 1 then x₀
    else t.val 0 • x₀ + (1 - t.val 0) • s (coneRescale t h)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h1 : t.val 0 = 1
    · -- Continuity at apex `t.val 0 = 1` via boundedness of `s` on compact `BarySimplex q`
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : BarySimplex q, ‖s u - x₀‖ ≤ M := by
        have hcomp : IsCompact (Set.range (fun u : BarySimplex q => ‖s u - x₀‖)) :=
          isCompact_range (s.continuous.sub continuous_const).norm
        obtain ⟨M, hM⟩ := hcomp.bddAbove
        exact ⟨max M 0, le_max_right _ _, fun u => le_trans (hM ⟨u, rfl⟩) (le_max_left _ _)⟩
      obtain ⟨M, hMnn, hM⟩ := hbdd
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hM1 : 0 < M + 1 := by linarith
      refine ⟨ε / (M + 1), div_pos hε hM1, fun t' ht' => ?_⟩
      simp only [dif_pos h1]
      by_cases h1' : t'.val 0 = 1
      · simp only [dif_pos h1', dist_self]; exact hε
      · simp only [dif_neg h1', dist_eq_norm]
        have hdiff : t'.val 0 • x₀ + (1 - t'.val 0) • s (coneRescale t' h1') - x₀ =
            (1 - t'.val 0) • (s (coneRescale t' h1') - x₀) := by
          rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (bary_coord_le_one t' 0))]
        have hdist0 : 1 - t'.val 0 < ε / (M + 1) := by
          have h0 : dist (t'.val 0) (t.val 0) ≤ dist t' t := dist_le_pi_dist t'.val t.val 0
          rw [h1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (bary_coord_le_one t' 0))] at h0
          exact lt_of_le_of_lt h0 ht'
        have hlt : (1 - t'.val 0) * M < ε := by
          calc (1 - t'.val 0) * M ≤ (1 - t'.val 0) * (M + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (bary_coord_le_one t' 0))
            _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hdist0 hM1
            _ = ε := div_mul_cancel₀ ε hM1.ne'
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM _) (sub_nonneg.mpr (bary_coord_le_one t' 0))) hlt
    · -- Continuity away from `t.val 0 = 1`
      let g : BarySimplex (q + 1) → E := fun u =>
        if hu : u.val 0 = 1 then x₀
        else u.val 0 • x₀ + (1 - u.val 0) • s (coneRescale u hu)
      have hopen : IsOpen {u : BarySimplex (q + 1) | u.val 0 ≠ 1} :=
        isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
      have hcont_res : ContinuousOn (fun u : BarySimplex (q + 1) =>
          (fun i : Fin (q + 1) => u.val i.succ / (1 - u.val 0)))
          {u | u.val 0 ≠ 1} := by
        refine continuousOn_pi.mpr fun i => ContinuousOn.div
          (((continuous_apply i.succ).comp continuous_subtype_val).continuousOn)
          (continuousOn_const.sub ((continuous_apply 0).comp continuous_subtype_val).continuousOn)
          (fun u hu => sub_ne_zero.mpr (Ne.symm hu))
      have hcont_sub : ContinuousOn (fun u : BarySimplex (q + 1) =>
          if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu)
          {u | u.val 0 ≠ 1} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        refine (continuousOn_iff_continuous_domRestrict.mp hcont_res).congr fun ⟨u, hu⟩ => ?_
        have hu' : u.val 0 ≠ 1 := hu
        change (fun i : Fin (q + 1) => u.val i.succ / (1 - u.val 0)) =
          (if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu).val
        rw [dif_neg hu']; rfl
      have hcont_f : ContinuousAt (fun u : BarySimplex (q + 1) =>
          u.val 0 • x₀ + (1 - u.val 0) •
            s (if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu)) t := by
        refine ContinuousAt.add
          ((((continuous_apply 0).comp continuous_subtype_val).continuousAt).smul continuousAt_const)
          ((continuousAt_const.sub ((continuous_apply 0).comp continuous_subtype_val).continuousAt).smul
            (s.continuous.continuousAt.comp (hcont_sub.continuousAt (hopen.mem_nhds h1))))
      refine hcont_f.congr ?_
      filter_upwards [hopen.mem_nhds h1] with u hu
      simp [hu]

private lemma coneMap_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hconv : Convex ℝ A) {x₀ : E} (hx₀ : x₀ ∈ A)
    {q : ℕ} {s : Simplex q E} (hs : ∀ u, s u ∈ A) (t : BarySimplex (q + 1)) :
    coneMap x₀ s t ∈ A := by
  dsimp only [coneMap, ContinuousMap.coe_mk]
  split_ifs with h
  · exact hx₀
  · exact hconv hx₀ (hs _) (t.property.1 0) (sub_nonneg.mpr (bary_coord_le_one t 0)) (by ring)

private lemma simplexFace_coneMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) :
    simplexFace (coneMap x₀ s) 0 = s := by
  ext u
  have hmap : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 = 0 := by
    have h : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 =
        (affSimplex (stdVert (q + 1) ∘ (0 : Fin (q + 2)).succAbove) u).val 0 :=
      congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex (0 : Fin (q + 2)))
    rw [h, affSimplex_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [stdVert, (Fin.succ_ne_zero i).symm]
  have hmap_succ : ∀ i : Fin (q + 1),
      (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ = u.val i := by
    intro i
    have h : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ =
        (affSimplex (stdVert (q + 1) ∘ (0 : Fin (q + 2)).succAbove) u).val i.succ :=
      congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f u).val i.succ)
        (stdSimplex_map_eq_affSimplex (0 : Fin (q + 2)))
    rw [h, affSimplex_apply]
    simp only [Function.comp_apply]
    have hsum : (∑ a : Fin (q + 1), u.val a * (stdVert (q + 1) ((0 : Fin (q + 2)).succAbove a)).val i.succ) =
        ∑ a : Fin (q + 1), if a = i then u.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [stdVert, Fin.succAbove_zero]
      by_cases ha : a = i
      · subst ha; simp
      · have hne : i.succ ≠ a.succ := fun heq => ha (Fin.succ_injective _ heq).symm
        simp [ha, hne]
    rw [hsum]; simp
  change (coneMap x₀ s) (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u) = s u
  dsimp only [coneMap, ContinuousMap.coe_mk]
  have hne : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 ≠ 1 := by rw [hmap]; norm_num
  rw [dif_neg hne, hmap, zero_smul, zero_add, sub_zero, one_smul]
  congr 1
  ext i
  change (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ /
      (1 - (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0) = u.val i
  rw [hmap, hmap_succ, sub_zero, div_one]

private lemma simplexFace_coneMap_zero_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : Simplex 0 E) :
    simplexFace (coneMap x₀ s) 1 = ContinuousMap.const (BarySimplex 0) x₀ := by
  ext u
  have hmap : (_root_.stdSimplex.map (1 : Fin 2).succAbove u).val 0 = 1 := by
    have h : (_root_.stdSimplex.map (1 : Fin 2).succAbove u).val 0 =
        (affSimplex (stdVert 1 ∘ (1 : Fin 2).succAbove) u).val 0 :=
      congrArg (fun f : Simplex 0 (BarySimplex 1) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex (1 : Fin 2))
    rw [h, affSimplex_apply, Fin.sum_univ_one]
    have hu0 : u.val 0 = 1 := by simpa using u.property.2
    simp [stdVert, hu0]
  change (coneMap x₀ s) (_root_.stdSimplex.map (1 : Fin 2).succAbove u) = x₀
  dsimp only [coneMap, ContinuousMap.coe_mk]
  rw [dif_pos hmap]

private lemma simplexFace_coneMap_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex (q + 1) E) (j : Fin (q + 2)) :
    simplexFace (coneMap x₀ s) j.succ = coneMap x₀ (simplexFace s j) := by
  have hidx_zero : j.succ.succAbove 0 = 0 := by
    ext; simp only [Fin.succAbove, Fin.lt_def]; split_ifs <;> simp_all
  have hidx_succ : ∀ i : Fin (q + 1), j.succ.succAbove i.succ = (j.succAbove i).succ := by
    intro i
    ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  ext u
  have hmap0 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 = u.val 0 := by
    have h : (_root_.stdSimplex.map j.succ.succAbove u).val 0 =
        (affSimplex (stdVert (q + 2) ∘ j.succ.succAbove) u).val 0 :=
      congrArg (fun f : Simplex (q + 1) (BarySimplex (q + 2)) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex j.succ)
    rw [h, affSimplex_apply, Fin.sum_univ_succ]
    simp only [Function.comp_apply, hidx_zero, hidx_succ]
    have h0 : (stdVert (q + 2) 0).val 0 = 1 := by simp [stdVert]
    have hrest : ∀ i : Fin (q + 1), (stdVert (q + 2) (j.succAbove i).succ).val 0 = 0 := fun i => by
      simp [stdVert, (Fin.succ_ne_zero (j.succAbove i)).symm]
    simp [h0, hrest]
  change (coneMap x₀ s) (_root_.stdSimplex.map j.succ.succAbove u) =
    (coneMap x₀ (simplexFace s j)) u
  dsimp only [coneMap, ContinuousMap.coe_mk]
  by_cases hu0 : u.val 0 = 1
  · have hm1 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 = 1 := hmap0.trans hu0
    rw [dif_pos hm1, dif_pos hu0]
  · have hm1 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 ≠ 1 := by rw [hmap0]; exact hu0
    rw [dif_neg hm1, dif_neg hu0, hmap0]
    congr 2
    change s (coneRescale (_root_.stdSimplex.map j.succ.succAbove u) hm1) =
      s (_root_.stdSimplex.map j.succAbove (coneRescale u hu0))
    congr 1
    ext r
    have hl : (_root_.stdSimplex.map j.succ.succAbove u).val r.succ =
        ∑ i : Fin (q + 1), u.val i.succ * (stdVert (q + 1) (j.succAbove i)).val r := by
      have h : (_root_.stdSimplex.map j.succ.succAbove u).val r.succ =
          (affSimplex (stdVert (q + 2) ∘ j.succ.succAbove) u).val r.succ :=
        congrArg (fun f : Simplex (q + 1) (BarySimplex (q + 2)) => (f u).val r.succ)
          (stdSimplex_map_eq_affSimplex j.succ)
      rw [h, affSimplex_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, hidx_zero, hidx_succ]
      have h0 : (stdVert (q + 2) 0).val r.succ = 0 := by simp [stdVert, Fin.succ_ne_zero]
      rw [h0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [stdVert, Fin.succ_inj]
    have hr : (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r =
        ∑ i : Fin (q + 1), (u.val i.succ / (1 - u.val 0)) * (stdVert (q + 1) (j.succAbove i)).val r := by
      have h : (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r =
          (affSimplex (stdVert (q + 1) ∘ j.succAbove) (coneRescale u hu0)).val r :=
        congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f (coneRescale u hu0)).val r)
          (stdSimplex_map_eq_affSimplex j)
      rw [h, affSimplex_apply]
      rfl
    change (_root_.stdSimplex.map j.succ.succAbove u).val r.succ /
        (1 - (_root_.stdSimplex.map j.succ.succAbove u).val 0) =
      (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r
    rw [hmap0, hl, hr, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring

private def coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex q E => Finsupp.single (coneMap x₀ s) (1 : ℚ))

private lemma coneChain_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) (r : ℚ) :
    coneChain x₀ q (Finsupp.single s r) = Finsupp.single (coneMap x₀ s) r := by
  simp [coneChain]

private lemma chainIn_coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hconv : Convex ℝ A) {x₀ : E} (hx₀ : x₀ ∈ A)
    {q : ℕ} {c : Chain q E} (hc : ChainIn A c) :
    ChainIn A (coneChain x₀ q c) := by
  have hsum : coneChain x₀ q c = ∑ s ∈ c.support, Finsupp.single (coneMap x₀ s) (c s) := by
    rw [coneChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [hsum]
  exact chainIn_sum c.support _ fun s hs =>
    chainIn_single _ _ (coneMap_mem hconv hx₀ (hc s (Finsupp.mem_support_iff.mp hs)))

private lemma boundary_coneChain_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (c : Chain 0 E) :
    boundary 0 (coneChain x₀ 0 c) =
      c - (c.sum fun _ r => r) • Finsupp.single (ContinuousMap.const (BarySimplex 0) x₀) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]
    abel
  | single s r =>
    rw [coneChain_single, boundary_single, Fin.sum_univ_two, simplexFace_coneMap_zero,
      simplexFace_coneMap_zero_const, Finsupp.sum_single_index rfl]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      smul_eq_mul, mul_one, sub_eq_add_neg, smul_neg, Finsupp.single_neg]

private lemma boundary_coneChain_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (j : ℕ) (c : Chain (j + 1) E) :
    boundary (j + 1) (coneChain x₀ (j + 1) c) = c - coneChain x₀ j (boundary j c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s r =>
    rw [coneChain_single, boundary_single, boundary_single, Fin.sum_univ_succ,
      simplexFace_coneMap_zero, map_smul, map_sum, smul_add, Finsupp.smul_single,
      Fin.val_zero, pow_zero, smul_eq_mul, mul_one, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [simplexFace_coneMap_succ, coneChain_single, Fin.val_succ, pow_succ, ← Finsupp.single_neg]
    congr 1; ring

private lemma finite_homology_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℕ) {A : Set E} (hconv : Convex ℝ A) :
    Module.Finite ℚ (Homology q A) := by
  by_cases hne : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    cases q with
    | zero =>
      let c₀ : cycleSubmodule 0 A :=
        ⟨Finsupp.single (ContinuousMap.const (BarySimplex 0) x₀) 1,
          chainIn_single _ _ (fun _ => hx₀), trivial⟩
      let f : ℚ →ₗ[ℚ] Homology 0 A := LinearMap.toSpanSingleton ℚ (Homology 0 A) (homologyMk c₀)
      refine Module.Finite.of_surjective f ?_
      intro x
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨c.sum fun _ r => r, ?_⟩
      change (c.sum fun _ r => r) • homologyMk c₀ = homologyMk ⟨c, hc⟩
      rw [← sub_eq_zero, ← map_smul, ← map_sub, homologyMk_eq_zero_iff]
      refine ⟨-(coneChain x₀ 0 c), chainIn_neg (chainIn_coneChain hconv hx₀ hc.1), ?_⟩
      rw [map_neg, boundary_coneChain_zero]
      change -(c - (c.sum fun _ r => r) • Finsupp.single (ContinuousMap.const (BarySimplex 0) x₀) 1) =
        (c.sum fun _ r => r) • Finsupp.single (ContinuousMap.const (BarySimplex 0) x₀) 1 - c
      abel
    | succ j =>
      have : Subsingleton (Homology (j + 1) A) := by
        refine subsingleton_iff.mpr fun x y => ?_
        obtain ⟨⟨cx, hcx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨⟨cy, hcy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hzero : ∀ (c : cycleSubmodule (j + 1) A), homologyMk c = 0 := by
          intro ⟨c, hc⟩
          rw [homologyMk_eq_zero_iff]
          refine ⟨coneChain x₀ (j + 1) c, chainIn_coneChain hconv hx₀ hc.1, ?_⟩
          rw [boundary_coneChain_succ, hc.2, map_zero, sub_zero]
        exact (hzero ⟨cx, hcx⟩).trans (hzero ⟨cy, hcy⟩).symm
      exact inferInstance
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have : Subsingleton (Homology q (∅ : Set E)) := by
      refine subsingleton_iff.mpr fun x y => ?_
      obtain ⟨⟨cx, hcx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨⟨cy, hcy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h0 : ∀ c : Chain q E, ChainIn (∅ : Set E) c → c = 0 := by
        intro c hc
        ext s
        by_contra hne
        exact hc s hne (stdVert q 0)
      have hx0 : cx = 0 := h0 cx hcx.1
      have hy0 : cy = 0 := h0 cy hcy.1
      congr 1; exact Subtype.ext (hx0.trans hy0.symm)
    exact inferInstance

/-! #### Mayer–Vietoris finiteness for open unions -/

private lemma split_chain_two_sets {q : ℕ} {E : Type*} [TopologicalSpace E] {U V : Set E}
    (u : Chain q E) (hu : ∀ s, u s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ a b : Chain q E, ChainIn U a ∧ ChainIn V b ∧ u = a + b := by
  classical
  let a : Chain q E := u.filter (fun s => ∀ t, s t ∈ U)
  let b : Chain q E := u.filter (fun s => ¬ ∀ t, s t ∈ U)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact hU t
    · exact absurd rfl hs
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact absurd rfl hs
    · exact (hu s hs).resolve_left hU t
  · ext s
    simp only [a, b, Finsupp.add_apply, Finsupp.filter_apply]
    split_ifs <;> simp

private lemma finite_homology_union {E : Type} [TopologicalSpace E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ q : ℕ, Module.Finite ℚ (Homology q U) → Module.Finite ℚ (Homology q V) →
      (∀ j : ℕ, q = j + 1 → Module.Finite ℚ (Homology j (U ∩ V))) →
      Module.Finite ℚ (Homology q (U ∪ V)) := by
  intro q hfinU hfinV hfinUV
  -- Sum map `Φ : H_q(U) × H_q(V) → H_q(U ∪ V)`
  let Φ : Homology q U × Homology q V →ₗ[ℚ] Homology q (U ∪ V) :=
    (homologyMapInc Set.subset_union_left).comp (LinearMap.fst ℚ _ _) +
    (homologyMapInc Set.subset_union_right).comp (LinearMap.snd ℚ _ _)
  have hfin_rangeΦ : Module.Finite ℚ (LinearMap.range Φ) :=
    Module.Finite.of_surjective Φ.rangeRestrict (fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩)
  cases q with
  | zero =>
    have hsurj : Function.Surjective Φ := by
      intro x
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hsplit : ∀ s, c s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V) := by
        intro s hs
        rcases hc.1 s hs (stdVert 0 0) with hmemU | hmemV
        · left; intro t
          have ht : t = stdVert 0 0 := by
            ext i; fin_cases i
            have ht0 : t.val 0 = 1 := by simpa using t.property.2
            simp [stdVert]
          rw [ht]; exact hmemU
        · right; intro t
          have ht : t = stdVert 0 0 := by
            ext i; fin_cases i
            have ht0 : t.val 0 = 1 := by simpa using t.property.2
            simp [stdVert]
          rw [ht]; exact hmemV
      obtain ⟨a, b, haU, hbV, rfl⟩ := split_chain_two_sets c hsplit
      refine ⟨(homologyMk ⟨a, haU, trivial⟩, homologyMk ⟨b, hbV, trivial⟩), ?_⟩
      change homologyMk ⟨a, chainIn_mono Set.subset_union_left haU, trivial⟩ +
          homologyMk ⟨b, chainIn_mono Set.subset_union_right hbV, trivial⟩ =
        homologyMk ⟨a + b, hc⟩
      rw [← map_add]; rfl
    exact Module.Finite.of_surjective Φ hsurj
  | succ j =>
    have hfin_inter : Module.Finite ℚ (Homology j (U ∩ V)) := hfinUV j rfl
    -- Submodule `P` of pairs `(a, b)` in `U × V` whose sum is a cycle
    let P : Submodule ℚ (Chain (j + 1) E × Chain (j + 1) E) :=
      { carrier := {p | ChainIn U p.1 ∧ ChainIn V p.2 ∧ boundary j (p.1 + p.2) = 0}
        zero_mem' := ⟨chainIn_zero U, chainIn_zero V, by simp⟩
        add_mem' := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, hb₁, h₁⟩ ⟨ha₂, hb₂, h₂⟩
          refine ⟨chainIn_add ha₁ ha₂, chainIn_add hb₁ hb₂, ?_⟩
          change boundary j ((a₁ + a₂) + (b₁ + b₂)) = 0
          have : (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) := by abel
          rw [this, map_add, h₁, h₂, add_zero]
        smul_mem' := by
          rintro r ⟨a, b⟩ ⟨ha, hb, h⟩
          refine ⟨chainIn_smul r ha, chainIn_smul r hb, ?_⟩
          change boundary j (r • a + r • b) = 0
          rw [← smul_add, map_smul, h, smul_zero] }
    let π : P →ₗ[ℚ] Homology (j + 1) (U ∪ V) :=
      { toFun := fun p => homologyMk
          ⟨p.val.1 + p.val.2,
            chainIn_add (chainIn_mono Set.subset_union_left p.property.1)
              (chainIn_mono Set.subset_union_right p.property.2.1),
            p.property.2.2⟩
        map_add' := fun p₁ p₂ =>
          (congrArg homologyMk (Subtype.ext (by
            change (p₁.val.1 + p₂.val.1) + (p₁.val.2 + p₂.val.2) =
              (p₁.val.1 + p₁.val.2) + (p₂.val.1 + p₂.val.2)
            abel))).trans (homologyMk_add _ _).symm
        map_smul' := fun r p =>
          (congrArg homologyMk (Subtype.ext (by
            change r • p.val.1 + r • p.val.2 = r • (p.val.1 + p.val.2)
            exact (smul_add r p.val.1 p.val.2).symm))).trans (homologyMk_smul r _).symm }
    have hπ_surj : Function.Surjective π := by
      intro x
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨u, _, huCyc, huSplit, b, hbY, hbu⟩ :=
        two_set_subdivision hU hV Set.Subset.rfl c hc.1 hc.2
      obtain ⟨a, a', haU, ha'V, rfl⟩ := split_chain_two_sets u huSplit
      refine ⟨⟨(a, a'), haU, ha'V, huCyc⟩, ?_⟩
      change homologyMk ⟨a + a',
        chainIn_add (chainIn_mono Set.subset_union_left haU) (chainIn_mono Set.subset_union_right ha'V),
        huCyc⟩ = homologyMk ⟨c, hc⟩
      rw [← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff]
      refine ⟨-b, chainIn_neg hbY, ?_⟩
      rw [map_neg, hbu]; change -(c - (a + a')) = a + a' - c; abel
    let δ : P →ₗ[ℚ] Homology j (U ∩ V) :=
      { toFun := fun p => homologyMk
          ⟨boundary j p.val.1,
            ⟨fun s hs t => ⟨chainIn_boundary p.property.1 s hs t, by
              have hneg : boundary j p.val.1 = -boundary j p.val.2 := by
                have h0 := p.property.2.2
                rw [map_add] at h0
                exact eq_neg_of_add_eq_zero_left h0
              rw [hneg] at hs
              exact chainIn_neg (chainIn_boundary p.property.2.1) s hs t⟩,
             isCycle_boundary p.val.1⟩⟩
        map_add' := fun p₁ p₂ =>
          ((homologyMk_add _ _).trans (congrArg homologyMk (Subtype.ext (by
            change boundary j p₁.val.1 + boundary j p₂.val.1 = boundary j (p₁.val.1 + p₂.val.1)
            exact (map_add _ _ _).symm)))).symm
        map_smul' := fun r p =>
          ((homologyMk_smul r _).trans (congrArg homologyMk (Subtype.ext (by
            change r • boundary j p.val.1 = boundary j (r • p.val.1)
            exact (map_smul _ _ _).symm)))).symm }
    -- Kernel inclusion: `ker δ ≤ ker ((range Φ).mkQ ∘ π)`
    let qMap : P →ₗ[ℚ] Homology (j + 1) (U ∪ V) ⧸ LinearMap.range Φ :=
      (LinearMap.range Φ).mkQ.comp π
    have hker : LinearMap.ker δ ≤ LinearMap.ker qMap := by
      intro p hp
      rw [LinearMap.mem_ker] at hp ⊢
      change homologyMk ⟨boundary j p.val.1, _⟩ = 0 at hp
      rw [homologyMk_eq_zero_iff] at hp
      obtain ⟨d, hdUV, hdb⟩ := hp
      have hdU : ChainIn U d := chainIn_mono Set.inter_subset_left hdUV
      have hdV : ChainIn V d := chainIn_mono Set.inter_subset_right hdUV
      have ha' : boundary j (p.val.1 - d) = 0 := by
        rw [map_sub, hdb, sub_self]
      have hb' : boundary j (p.val.2 + d) = 0 := by
        rw [map_add, hdb, add_comm, ← map_add, p.property.2.2]
      have hmemΦ : π p ∈ LinearMap.range Φ := by
        refine ⟨(homologyMk ⟨p.val.1 - d, chainIn_sub p.property.1 hdU, ha'⟩,
          homologyMk ⟨p.val.2 + d, chainIn_add p.property.2.1 hdV, hb'⟩), ?_⟩
        change homologyMk ⟨p.val.1 - d,
            chainIn_mono Set.subset_union_left (chainIn_sub p.property.1 hdU), ha'⟩ +
          homologyMk ⟨p.val.2 + d,
            chainIn_mono Set.subset_union_right (chainIn_add p.property.2.1 hdV), hb'⟩ = π p
        refine (homologyMk_add _ _).trans (congrArg homologyMk (Subtype.ext ?_))
        change (p.val.1 - d) + (p.val.2 + d) = p.val.1 + p.val.2
        abel
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmemΦ
    -- Factor `qMap` through `range δ`, which is finite-dimensional over `ℚ`
    obtain ⟨s, hs⟩ := δ.rangeRestrict.exists_rightInverse_of_surjective δ.range_rangeRestrict
    let T : LinearMap.range δ →ₗ[ℚ] Homology (j + 1) (U ∪ V) ⧸ LinearMap.range Φ :=
      qMap.comp s
    have hT_eq : ∀ p : P, T (δ.rangeRestrict p) = qMap p := fun p => by
      have he : δ (s (δ.rangeRestrict p)) = δ p :=
        congrArg Subtype.val (LinearMap.congr_fun hs (δ.rangeRestrict p))
      have hz : s (δ.rangeRestrict p) - p ∈ LinearMap.ker δ := by
        rw [LinearMap.mem_ker, map_sub, he, sub_self]
      exact sub_eq_zero.mp (by simpa only [T, LinearMap.comp_apply, map_sub] using
        (LinearMap.mem_ker.mp (hker hz)))
    have hT_surj : Function.Surjective T := by
      intro y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨p, rfl⟩ := hπ_surj x
      exact ⟨δ.rangeRestrict p, hT_eq p⟩
    have hfin_rangeδ : Module.Finite ℚ (LinearMap.range δ) :=
      Module.Finite.of_injective (LinearMap.range δ).subtype Subtype.val_injective
    have hfin_quot : Module.Finite ℚ (Homology (j + 1) (U ∪ V) ⧸ LinearMap.range Φ) :=
      Module.Finite.of_surjective T hT_surj
    exact Module.Finite.of_submodule_quotient (LinearMap.range Φ)

private lemma finite_homology_iUnion_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (U : Fin m → Set E),
      (∀ i, IsOpen (U i)) → (∀ i, Convex ℝ (U i)) →
      ∀ q : ℕ, Module.Finite ℚ (Homology q (⋃ i : Fin m, U i)) := by
  intro m
  induction m with
  | zero =>
    intro U _ _ q
    have hempty : (⋃ i : Fin 0, U i) = ∅ := by simp
    rw [hempty]
    exact finite_homology_convex q convex_empty
  | succ m ih =>
    intro U hopen hconv q
    let U₁ : Set E := ⋃ i : Fin m, U i.castSucc
    let U₂ : Set E := U (Fin.last m)
    have hunion : (⋃ i : Fin (m + 1), U i) = U₁ ∪ U₂ := by
      ext x
      simp only [U₁, U₂, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast j => exact Or.inl ⟨j, hi⟩
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, hl⟩
    rw [hunion]
    have hopen1 : IsOpen U₁ := isOpen_iUnion fun i => hopen i.castSucc
    have hopen2 : IsOpen U₂ := hopen (Fin.last m)
    have hfin1 : Module.Finite ℚ (Homology q U₁) :=
      ih (fun i => U i.castSucc) (fun i => hopen i.castSucc) (fun i => hconv i.castSucc) q
    have hfin2 : Module.Finite ℚ (Homology q U₂) :=
      finite_homology_convex q (hconv (Fin.last m))
    have hfin12 : ∀ j : ℕ, q = j + 1 → Module.Finite ℚ (Homology j (U₁ ∩ U₂)) := by
      intro j _
      have hinter : U₁ ∩ U₂ = ⋃ i : Fin m, (U i.castSucc ∩ U (Fin.last m)) := by
        ext x; simp [U₁, U₂]
      rw [hinter]
      exact ih (fun i => U i.castSucc ∩ U (Fin.last m))
        (fun i => (hopen i.castSucc).inter (hopen (Fin.last m)))
        (fun i => (hconv i.castSucc).inter (hconv (Fin.last m))) j
    exact @finite_homology_union E _ U₁ U₂ hopen1 hopen2 q hfin1 hfin2 hfin12

/-! #### Retraction transfers finite-dimensionality of homology -/

private lemma finite_homology_of_retract {E : Type} [TopologicalSpace E]
    {X U : Set E} (hXU : X ⊆ U) (r : E → E) (hr_cont : ContinuousOn r U)
    (hr_mem : ∀ z ∈ U, r z ∈ X) (hr_fix : ∀ x ∈ X, r x = x) (q : ℕ)
    (hfinU : Module.Finite ℚ (Homology q U)) :
    Module.Finite ℚ (Homology q X) := by
  classical
  let pushSimplex : ∀ {k : ℕ}, Simplex k E → Simplex k E := fun s =>
    if h : ∀ t, s t ∈ U then
      ⟨fun t => r (s t), hr_cont.comp_continuous s.continuous h⟩
    else s
  let pushR (k : ℕ) : Chain k E →ₗ[ℚ] Chain k E :=
    Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (pushSimplex s) (1 : ℚ))
  have hpushR_single : ∀ {k : ℕ} (s : Simplex k E) (c : ℚ),
      pushR k (Finsupp.single s c) = Finsupp.single (pushSimplex s) c := fun s c => by
    simp [pushR]
  have hpushSimplex_mem : ∀ {k : ℕ} (s : Simplex k E), (∀ t, s t ∈ U) →
      ∀ t, pushSimplex s t ∈ X := by
    intro k s hs t
    dsimp only [pushSimplex]
    rw [dif_pos hs]
    exact hr_mem _ (hs t)
  have hpushSimplex_fix : ∀ {k : ℕ} (s : Simplex k E), (∀ t, s t ∈ X) →
      pushSimplex s = s := by
    intro k s hs
    have hsU : ∀ t, s t ∈ U := fun t => hXU (hs t)
    ext t
    dsimp only [pushSimplex]
    rw [dif_pos hsU]
    exact hr_fix _ (hs t)
  have hpushSimplex_face : ∀ {k : ℕ} (s : Simplex (k + 1) E), (∀ t, s t ∈ U) →
      ∀ i : Fin (k + 2), simplexFace (pushSimplex s) i = pushSimplex (simplexFace s i) := by
    intro k s hs i
    have hsi : ∀ t, simplexFace s i t ∈ U := fun t => hs _
    ext t
    change (pushSimplex s) (_root_.stdSimplex.map i.succAbove t) = (pushSimplex (simplexFace s i)) t
    dsimp only [pushSimplex]
    rw [dif_pos hs, dif_pos hsi]
    rfl
  have hpushR_chainIn : ∀ {k : ℕ} {c : Chain k E}, ChainIn U c → ChainIn X (pushR k c) := by
    intro k c hc
    have hsum : pushR k c = ∑ s ∈ c.support, Finsupp.single (pushSimplex s) (c s) := by
      dsimp only [pushR]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum]
    exact chainIn_sum c.support _ fun s hs =>
      chainIn_single _ _ (hpushSimplex_mem s (hc s (Finsupp.mem_support_iff.mp hs)))
  have hpushR_fix : ∀ {k : ℕ} {c : Chain k E}, ChainIn X c → pushR k c = c := by
    intro k c hc
    have hsum : pushR k c = ∑ s ∈ c.support, Finsupp.single (pushSimplex s) (c s) := by
      dsimp only [pushR]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hpushSimplex_fix s (hc s (Finsupp.mem_support_iff.mp hs))]
  have hpushR_bdry : ∀ {k : ℕ} {c : Chain (k + 1) E}, ChainIn U c →
      boundary k (pushR (k + 1) c) = pushR k (boundary k c) := by
    intro k c hc
    have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
      conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsU : ∀ t, s t ∈ U := hc s (Finsupp.mem_support_iff.mp hs)
    rw [hpushR_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpushR_single, hpushSimplex_face s hsU i]
  have hpushR_cyc : ∀ {k : ℕ} {c : Chain k E}, ChainIn U c → IsCycle c → IsCycle (pushR k c) := by
    intro k c hc hcyc
    cases k with
    | zero => trivial
    | succ j =>
      simp only [IsCycle] at hcyc ⊢
      rw [hpushR_bdry hc, hcyc, map_zero]
  let rMap : cycleSubmodule q U →ₗ[ℚ] cycleSubmodule q X :=
    { toFun := fun c => ⟨pushR q c.val, hpushR_chainIn c.property.1, hpushR_cyc c.property.1 c.property.2⟩
      map_add' := fun x y => Subtype.ext (map_add (pushR q) x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul (pushR q) a x.val) }
  let rHom : Homology q U →ₗ[ℚ] Homology q X :=
    Submodule.liftQ _ (homologyMk.comp rMap) (by
      rintro ⟨c, hc⟩ ⟨b, hbU, hbc⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
      exact ⟨pushR (q + 1) b, hpushR_chainIn hbU, (hpushR_bdry hbU).trans (congrArg (pushR q) hbc)⟩)
  have hsurj : Function.Surjective rHom := by
    intro y
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨homologyMk ⟨c, chainIn_mono hXU hc.1, hc.2⟩, ?_⟩
    change homologyMk ⟨pushR q c, hpushR_chainIn (chainIn_mono hXU hc.1),
      hpushR_cyc (chainIn_mono hXU hc.1) hc.2⟩ = homologyMk ⟨c, hc⟩
    congr 1; apply Subtype.ext
    exact hpushR_fix hc.1
  exact Module.Finite.of_surjective rHom hsurj

/-! ### Part 7: Compactness and Nearest-Point Tubular Retraction for `SmoothProj n d X` -/

private lemma sum_mul_star_eq_sum_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < ‖z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))

private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_sum_norm_sq]
  exact_mod_cast (sum_norm_sq_pos_of_ne_zero hz).ne'

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div
    (((continuous_apply ij.1).continuousOn).mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn)
    (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).continuousOn).mul
        (continuous_star.comp (continuous_apply j)).continuousOn)
    (fun z hz => sum_mul_star_ne_zero hz)

private lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1}
  let SX : Set (Fin (n + 1) → ℂ) := S ∩ {z | ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).norm.pow 2)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hle : ‖z j‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 := hz
      linarith
    nlinarith [norm_nonneg (z j)]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSX_closed : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
    have heq : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
        ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by
      ext z; simp
    rw [heq]
    refine isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hSX_comp : IsCompact SX := hS_comp.inter_right hSX_closed
  have hSX_ne0 : SX ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1 := hz.1
    rw [h0] at h1
    simp at h1
  have himg : projPt '' SX = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr ⟨z, hSX_ne0 hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, rfl, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz0
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (inv_pos.mpr hrpos).ne'
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc0 z⟩
      · change ∑ j : Fin (n + 1), ‖c * z j‖ ^ 2 = 1
        have hsq : ∀ j, ‖c * z j‖ ^ 2 = r⁻¹ ^ 2 * ‖z j‖ ^ 2 := fun j => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hrpos).le]
        simp_rw [hsq, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        have hsc : MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i : Fin (n + 1), d i = e := by
            have := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hprod : ∏ i : Fin (n + 1), (c • z) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hdeg]
          rw [hprod]; ring
        rw [hsc, hzeq f hf, mul_zero]
  rw [← himg]
  exact hSX_comp.image_of_continuousOn ((continuousOn_projPt n).mono hSX_ne0)

/-! #### Euclidean inner product space equivalence for `HSpace n` -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1) × Bool)

private def eucEquiv (n : ℕ) : HSpace n ≃L[ℝ] Euc n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun p => if p.2.2 then (x (p.1, p.2.1)).im else (x (p.1, p.2.1)).re)
      invFun := fun y ij => Complex.mk (y (ij.1, ij.2, false)) (y (ij.1, ij.2, true))
      map_add' := fun x₁ x₂ => by
        ext ⟨i, j, b⟩; cases b <;> simp
      map_smul' := fun r x => by
        ext ⟨i, j, b⟩; cases b <;> simp
      left_inv := fun x => by
        ext ⟨i, j⟩ : 1
        apply Complex.ext <;> simp
      right_inv := fun y => by
        ext ⟨i, j, b⟩; cases b <;> simp }

/-! #### Local `C²` Lipschitz derivative bound via 1D Cauchy estimates -/

private lemma holomorphic_fderiv_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ u ∈ Metric.closedBall u₀ r, ‖fderiv ℝ g u‖ ≤ K) ∧
        (∀ u₁ ∈ Metric.closedBall u₀ r, ∀ u₂ ∈ Metric.closedBall u₀ r,
          ‖fderiv ℝ g u₁ - fderiv ℝ g u₂‖ ≤ K * ‖u₁ - u₂‖) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  -- Step 1: First-order bound on `closedBall u₀ (r₀ / 2)`
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  -- Step 2: Lipschitz bound for `g` on `closedBall u₀ (r₀ / 2)`
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  -- Step 3: Lipschitz bound for `fderiv ℂ g` on `closedBall u₀ (r₀ / 4)`
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  -- Transfer bounds from `fderiv ℂ g` to `fderiv ℝ g = (fderiv ℂ g).restrictScalars ℝ`
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    max (2 * M / r₀) (8 * M / r₀ ^ 2), le_trans (by positivity) (le_max_left _ _), ?_, ?_⟩
  · intro u hu
    have hd : DifferentiableAt ℂ g u :=
      hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu)))
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    have hnorm : ‖(fderiv ℂ g u).restrictScalars ℝ‖ ≤ ‖fderiv ℂ g u‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => (fderiv ℂ g u).le_opNorm v
    exact hnorm.trans ((hfd_bound u (Metric.closedBall_subset_closedBall (by linarith) hu)).trans
      (le_max_left _ _))
  · intro u₁ hu₁ u₂ hu₂
    have hd₁ : DifferentiableAt ℂ g u₁ :=
      hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))
    have hd₂ : DifferentiableAt ℂ g u₂ :=
      hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))
    rw [(hd₁.hasFDerivAt.restrictScalars ℝ).fderiv, (hd₂.hasFDerivAt.restrictScalars ℝ).fderiv]
    have hnorm : ‖(fderiv ℂ g u₁).restrictScalars ℝ - (fderiv ℂ g u₂).restrictScalars ℝ‖ ≤
        ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        (fderiv ℂ g u₁ - fderiv ℂ g u₂).le_opNorm v
    exact hnorm.trans ((hfd_lip u₁ hu₁ u₂ hu₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma contDiffAt_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (projPt (n := n)) z := by
  rw [contDiffAt_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiffAt ℝ 2 (fun w : Fin (n + 1) → ℂ => w j) z := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff.contDiffAt
  have hstar : ContDiffAt ℝ 2 (fun w : ℂ => star w) (z ij.2) :=
    Complex.conjCLE.contDiff.contDiffAt
  have hnum : ContDiffAt ℝ 2 (fun w : Fin (n + 1) → ℂ => w ij.1 * star (w ij.2)) z :=
    (hproj ij.1).mul (hstar.comp z (hproj ij.2))
  have hden : ContDiffAt ℝ 2 (fun w : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), w j * star (w j)) z :=
    ContDiffAt.sum fun j _ =>
      (hproj j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (hproj j))
  have hinv_c : ContDiffAt ℝ 2 (fun w : ℂ => w⁻¹) (∑ j : Fin (n + 1), z j * star (z j)) :=
    (contDiffAt_inv (𝕜 := ℂ) (sum_mul_star_ne_zero hz)).restrict_scalars ℝ
  have hdiv_eq : (fun w : Fin (n + 1) → ℂ =>
      w ij.1 * star (w ij.2) / ∑ j : Fin (n + 1), w j * star (w j)) =
      fun w => (w ij.1 * star (w ij.2)) * (∑ j : Fin (n + 1), w j * star (w j))⁻¹ := by
    funext w; exact div_eq_mul_inv _ _
  change ContDiffAt ℝ 2 (fun w : Fin (n + 1) → ℂ =>
      w ij.1 * star (w ij.2) / ∑ j : Fin (n + 1), w j * star (w j)) z
  rw [hdiv_eq]
  exact hnum.mul (hinv_c.comp z hden)

private lemma projPt_fderiv_lipschitz {n : ℕ} {z₀ : Fin (n + 1) → ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ z ∈ Metric.closedBall z₀ ρ, z ≠ 0) ∧
      ∃ L : ℝ, 0 ≤ L ∧
        (∀ z ∈ Metric.closedBall z₀ ρ, ‖fderiv ℝ (projPt (n := n)) z‖ ≤ L) ∧
        (∀ z₁ ∈ Metric.closedBall z₀ ρ, ∀ z₂ ∈ Metric.closedBall z₀ ρ,
          ‖fderiv ℝ (projPt (n := n)) z₁ - fderiv ℝ (projPt (n := n)) z₂‖ ≤ L * ‖z₁ - z₂‖) := by
  have hc2 : ContDiffAt ℝ 2 (projPt (n := n)) z₀ := contDiffAt_projPt hz₀
  have hc1_fd : ContDiffAt ℝ 1 (fderiv ℝ (projPt (n := n))) z₀ :=
    hc2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K_lip, s, hs_nhds, hs_lip⟩ := hc1_fd.exists_lipschitzOnWith
  have hopen_nz : IsOpen {z : Fin (n + 1) → ℂ | z ≠ 0} := isOpen_ne
  obtain ⟨ρ₁, hρ₁pos, hρ₁sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs_nhds (hopen_nz.mem_nhds hz₀))
  let ρ : ℝ := ρ₁ / 2
  have hρpos : 0 < ρ := by positivity
  have hρball : Metric.closedBall z₀ ρ ⊆ Metric.ball z₀ ρ₁ :=
    Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)
  have hρs : Metric.closedBall z₀ ρ ⊆ s := fun z hz => (hρ₁sub (hρball hz)).1
  have hρnz : ∀ z ∈ Metric.closedBall z₀ ρ, z ≠ 0 := fun z hz => (hρ₁sub (hρball hz)).2
  let L : ℝ := max (K_lip : ℝ) (‖fderiv ℝ (projPt (n := n)) z₀‖ + (K_lip : ℝ) * ρ)
  have hLnn : 0 ≤ L := le_trans (NNReal.coe_nonneg K_lip) (le_max_left _ _)
  refine ⟨ρ, hρpos, hρnz, L, hLnn, ?_, ?_⟩
  · intro z hz
    have h1 : ‖fderiv ℝ (projPt (n := n)) z - fderiv ℝ (projPt (n := n)) z₀‖ ≤ (K_lip : ℝ) * ‖z - z₀‖ := by
      simpa only [dist_eq_norm] using hs_lip.dist_le_mul z (hρs hz) z₀ (hρs (Metric.mem_closedBall_self hρpos.le))
    have h2 : ‖z - z₀‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have h3 := norm_sub_norm_le (fderiv ℝ (projPt (n := n)) z) (fderiv ℝ (projPt (n := n)) z₀)
    have h4 : (K_lip : ℝ) * ‖z - z₀‖ ≤ (K_lip : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg K_lip)
    exact le_trans (by linarith) (le_max_right _ _)
  · intro z₁ hz₁ z₂ hz₂
    have h1 : ‖fderiv ℝ (projPt (n := n)) z₁ - fderiv ℝ (projPt (n := n)) z₂‖ ≤ (K_lip : ℝ) * ‖z₁ - z₂‖ := by
      simpa only [dist_eq_norm] using hs_lip.dist_le_mul z₁ (hρs hz₁) z₂ (hρs hz₂)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private lemma injective_clm_lower_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hinj : Function.Injective L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v : E, c₀ * ‖v‖ ≤ ‖L v‖ := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨‖v₀‖⁻¹ • v₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
    obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hsph_ne L.continuous.norm.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀
      norm_num at hu₀
    have hc₀ : 0 < ‖L u₀‖ := norm_pos_iff.mpr (fun h => hu₀_ne (hinj (h.trans (map_zero L).symm)))
    refine ⟨‖L u₀‖, hc₀, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hvpos).le,
          inv_mul_cancel₀ hvpos.ne']
      have hle : ‖L u₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := hmin hw
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hvpos).le] at hle
      have h1 := mul_le_mul_of_nonneg_right hle hvpos.le
      rw [mul_right_comm, inv_mul_cancel₀ hvpos.ne', one_mul] at h1
      exact h1

private lemma norm_sub_starProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Submodule ℝ E) [T.HasOrthogonalProjection] (x : E) {w : E} (hw : w ∈ T) :
    ‖x - T.starProjection x‖ ≤ ‖x - w‖ := by
  rw [Submodule.starProjection_minimal (U := T) x]
  have hbdd : BddBelow (Set.range fun y : T => ‖x - (y : E)‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact norm_nonneg _
  exact ciInf_le hbdd ⟨w, hw⟩

/-- Local quadratic normal bound around any point `x ∈ X` of a smooth projective variety. -/
private lemma local_quadratic_normal_bound {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {x : HSpace n} (hx : x ∈ X) :
    ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ∀ y ∈ (eucEquiv n '' X) ∩ Metric.ball (eucEquiv n x) ε,
        ∃ (T : Submodule ℝ (Euc n)),
          (∀ z : Euc n, (∀ y' ∈ eucEquiv n '' X, ‖z - y‖ ≤ ‖z - y'‖) →
            ∀ w ∈ T, ⟪z - y, w⟫ = 0) ∧
          (∀ y' ∈ (eucEquiv n '' X) ∩ Metric.ball (eucEquiv n x) ε,
            ‖(y' - y) - T.starProjection (y' - y)‖ ≤ C * ‖y' - y‖ ^ 2) := by
  obtain ⟨U, V, g, h, ⟨hU, hg_diff, hg_mem⟩, hV, hxV, himg, hh_cont, hhg, hfd_inj⟩ := hX.2.2 x hx
  have hxXV : x ∈ X ∩ V := ⟨hx, hxV⟩
  rw [← himg] at hxXV
  obtain ⟨u₀, hu₀U, hu₀eq⟩ := hxXV
  -- Lipschitz derivative for `g` around `u₀`
  obtain ⟨r_g, hr_g_pos, hr_g_sub, K_g, hKg_nn, hfdg_bd, hfdg_lip⟩ :=
    holomorphic_fderiv_lipschitz hU hg_diff hu₀U
  -- Lipschitz derivative for `projPt` around `g u₀`
  obtain ⟨ρ_p, hρp_pos, hρp_nz, L_p, hLp_nn, hfdp_bd, hfdp_lip⟩ :=
    projPt_fderiv_lipschitz (hg_mem u₀ hu₀U).1
  -- Shrink radius so `g '' closedBall u₀ r₀ ⊆ closedBall (g u₀) ρ_p`
  have hg_cont : ContinuousAt g u₀ := (hg_diff.differentiableAt (hU.mem_nhds hu₀U)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_maps⟩ := Metric.continuousAt_iff.mp hg_cont (ρ_p / 2) (by positivity)
  let r₀ : ℝ := min r_g (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr_g_pos (by positivity)
  have hr₀_sub_g : Metric.closedBall u₀ r₀ ⊆ Metric.closedBall u₀ r_g :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hr₀_sub_U : Metric.closedBall u₀ r₀ ⊆ U := hr₀_sub_g.trans hr_g_sub
  have hr₀_maps_p : ∀ u ∈ Metric.closedBall u₀ r₀, g u ∈ Metric.closedBall (g u₀) ρ_p := by
    intro u hu
    have hlt : dist u u₀ < r₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact Metric.mem_closedBall.mpr ((hr₁_maps hlt).le.trans (by linarith))
  -- Define `φ := eucEquiv n ∘ projPt ∘ g`
  let φ : HChartSpace d → Euc n := fun u => eucEquiv n (projPt (g u))
  have hφ_hfd : ∀ u ∈ Metric.closedBall u₀ r₀,
      HasFDerivAt φ ((eucEquiv n).toContinuousLinearMap.comp
        ((fderiv ℝ (projPt (n := n)) (g u)).comp (fderiv ℝ g u))) u := by
    intro u hu
    have h1 : HasFDerivAt g (fderiv ℝ g u) u :=
      ((hg_diff.differentiableAt (hU.mem_nhds (hr₀_sub_U hu))).restrictScalars ℝ).hasFDerivAt
    have h2 : HasFDerivAt (projPt (n := n)) (fderiv ℝ (projPt (n := n)) (g u)) (g u) :=
      ((contDiffAt_projPt (hρp_nz _ (hr₀_maps_p u hu))).differentiableAt (by norm_num)).hasFDerivAt
    exact ((eucEquiv n).hasFDerivAt.comp u (h2.comp u h1))
  have hφ_fderiv_eq : ∀ u ∈ Metric.closedBall u₀ r₀,
      fderiv ℝ φ u = (eucEquiv n).toContinuousLinearMap.comp
        ((fderiv ℝ (projPt (n := n)) (g u)).comp (fderiv ℝ g u)) :=
    fun u hu => (hφ_hfd u hu).fderiv
  -- Lipschitz bound for `g` on `closedBall u₀ r₀`
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ r₀, ∀ u₂ ∈ Metric.closedBall u₀ r₀,
      ‖g u₁ - g u₂‖ ≤ K_g * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ u ∈ Metric.closedBall u₀ r₀,
        HasFDerivWithinAt g (fderiv ℝ g u) (Metric.closedBall u₀ r₀) u := fun u hu =>
      (((hg_diff.differentiableAt (hU.mem_nhds (hr₀_sub_U hu))).restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf
      (fun u hu => hfdg_bd u (hr₀_sub_g hu)) (convex_closedBall u₀ r₀) hu₂ hu₁
  -- Lipschitz bound for `fderiv ℝ φ` on `closedBall u₀ r₀`
  let K : ℝ := ‖(eucEquiv n).toContinuousLinearMap‖ * (L_p * K_g ^ 2 + L_p * K_g)
  have hKnn : 0 ≤ K := by positivity
  have hφ_lip : ∀ u₁ ∈ Metric.closedBall u₀ r₀, ∀ u₂ ∈ Metric.closedBall u₀ r₀,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ K * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    rw [hφ_fderiv_eq u₁ hu₁, hφ_fderiv_eq u₂ hu₂]
    have hrew : (eucEquiv n).toContinuousLinearMap.comp
          ((fderiv ℝ (projPt (n := n)) (g u₁)).comp (fderiv ℝ g u₁)) -
        (eucEquiv n).toContinuousLinearMap.comp
          ((fderiv ℝ (projPt (n := n)) (g u₂)).comp (fderiv ℝ g u₂)) =
        (eucEquiv n).toContinuousLinearMap.comp
          (((fderiv ℝ (projPt (n := n)) (g u₁) - fderiv ℝ (projPt (n := n)) (g u₂)).comp
              (fderiv ℝ g u₁)) +
            ((fderiv ℝ (projPt (n := n)) (g u₂)).comp (fderiv ℝ g u₁ - fderiv ℝ g u₂))) := by
      ext v; simp
    rw [hrew]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have htri := norm_add_le
      ((fderiv ℝ (projPt (n := n)) (g u₁) - fderiv ℝ (projPt (n := n)) (g u₂)).comp (fderiv ℝ g u₁))
      ((fderiv ℝ (projPt (n := n)) (g u₂)).comp (fderiv ℝ g u₁ - fderiv ℝ g u₂))
    have ht1 : ‖(fderiv ℝ (projPt (n := n)) (g u₁) - fderiv ℝ (projPt (n := n)) (g u₂)).comp
        (fderiv ℝ g u₁)‖ ≤ L_p * K_g ^ 2 * ‖u₁ - u₂‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hfdp_lip (g u₁) (hr₀_maps_p u₁ hu₁) (g u₂) (hr₀_maps_p u₂ hu₂)
      have h2 := hg_lip u₁ hu₁ u₂ hu₂
      have h3 := hfdg_bd u₁ (hr₀_sub_g hu₁)
      have h12 : ‖fderiv ℝ (projPt (n := n)) (g u₁) - fderiv ℝ (projPt (n := n)) (g u₂)‖ ≤
          L_p * (K_g * ‖u₁ - u₂‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hLp_nn)
      calc _ ≤ (L_p * (K_g * ‖u₁ - u₂‖)) * K_g :=
              mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
        _ = L_p * K_g ^ 2 * ‖u₁ - u₂‖ := by ring
    have ht2 : ‖(fderiv ℝ (projPt (n := n)) (g u₂)).comp (fderiv ℝ g u₁ - fderiv ℝ g u₂)‖ ≤
        L_p * K_g * ‖u₁ - u₂‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hfdp_bd (g u₂) (hr₀_maps_p u₂ hu₂)
      have h2 := hfdg_lip u₁ (hr₀_sub_g hu₁) u₂ (hr₀_sub_g hu₂)
      calc _ ≤ L_p * (K_g * ‖u₁ - u₂‖) := mul_le_mul h1 h2 (norm_nonneg _) hLp_nn
        _ = L_p * K_g * ‖u₁ - u₂‖ := by ring
    have hsum : ‖(fderiv ℝ (projPt (n := n)) (g u₁) - fderiv ℝ (projPt (n := n)) (g u₂)).comp
          (fderiv ℝ g u₁) +
        (fderiv ℝ (projPt (n := n)) (g u₂)).comp (fderiv ℝ g u₁ - fderiv ℝ g u₂)‖ ≤
        (L_p * K_g ^ 2 + L_p * K_g) * ‖u₁ - u₂‖ := by linarith
    calc ‖(eucEquiv n).toContinuousLinearMap‖ * _
        ≤ ‖(eucEquiv n).toContinuousLinearMap‖ * ((L_p * K_g ^ 2 + L_p * K_g) * ‖u₁ - u₂‖) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = K * ‖u₁ - u₂‖ := by dsimp only [K]; ring
  -- Taylor quadratic error on `closedBall u₀ r₀`
  have hφ_taylor : ∀ u ∈ Metric.closedBall u₀ r₀, ∀ v ∈ Metric.closedBall u₀ r₀,
      ‖φ v - φ u - (fderiv ℝ φ u) (v - u)‖ ≤ K * ‖v - u‖ ^ 2 := by
    intro u hu v hv
    let ψ : HChartSpace d → Euc n := fun w => φ w - (fderiv ℝ φ u) w
    have hψ_diff : ∀ w ∈ Metric.closedBall u ‖v - u‖ ∩ Metric.closedBall u₀ r₀,
        HasFDerivWithinAt ψ (fderiv ℝ φ w - fderiv ℝ φ u)
          (Metric.closedBall u ‖v - u‖ ∩ Metric.closedBall u₀ r₀) w := fun w hw => by
      have h1 : HasFDerivAt ψ (fderiv ℝ φ w - fderiv ℝ φ u) w := by
        have ht := (hφ_hfd w hw.2).sub (fderiv ℝ φ u).hasFDerivAt
        rwa [← hφ_fderiv_eq w hw.2] at ht
      exact h1.hasFDerivWithinAt
    have hψ_bd : ∀ w ∈ Metric.closedBall u ‖v - u‖ ∩ Metric.closedBall u₀ r₀,
        ‖fderiv ℝ φ w - fderiv ℝ φ u‖ ≤ K * ‖v - u‖ := fun w hw => by
      have h1 := hφ_lip w hw.2 u hu
      have h2 : ‖w - u‖ ≤ ‖v - u‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hKnn)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hψ_diff hψ_bd
      ((convex_closedBall u ‖v - u‖).inter (convex_closedBall u₀ r₀))
      ⟨Metric.mem_closedBall_self (norm_nonneg _), hu⟩
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm], hv⟩
    have heq : ψ v - ψ u = φ v - φ u - (fderiv ℝ φ u) (v - u) := by
      dsimp only [ψ]; rw [map_sub]; abel
    rw [heq] at hmvt
    calc _ ≤ K * ‖v - u‖ * ‖v - u‖ := hmvt
      _ = K * ‖v - u‖ ^ 2 := by ring
  -- Lower bound on `fderiv ℝ φ u₀` from injectivity of `fderiv ℝ (projPt ∘ g) u₀`
  have hL0_inj : Function.Injective (fderiv ℝ φ u₀) := by
    have hcomp : fderiv ℝ φ u₀ =
        (eucEquiv n).toContinuousLinearMap.comp (fderiv ℝ (fun t => projPt (g t)) u₀) := by
      have h1 : DifferentiableAt ℝ (fun t => projPt (g t)) u₀ :=
        ((contDiffAt_projPt (hg_mem u₀ hu₀U).1).differentiableAt (by norm_num)).comp u₀
          ((hg_diff.differentiableAt (hU.mem_nhds hu₀U)).restrictScalars ℝ)
      exact ((eucEquiv n).hasFDerivAt.comp u₀ h1.hasFDerivAt).fderiv
    rw [hcomp]
    exact (eucEquiv n).injective.comp (hfd_inj u₀ hu₀U)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := injective_clm_lower_bound (fderiv ℝ φ u₀) hL0_inj
  -- Choose `r₂ ≤ r₀` small enough that `(3 * K) * r₂ ≤ c₀ / 2`
  let r₂ : ℝ := min r₀ (c₀ / (6 * (K + 1)))
  have hr₂_pos : 0 < r₂ := lt_min hr₀_pos (by positivity)
  have hr₂_le : r₂ ≤ r₀ := min_le_left _ _
  have hKr₂ : 3 * K * r₂ ≤ c₀ / 2 := by
    have h1 : r₂ ≤ c₀ / (6 * (K + 1)) := min_le_right _ _
    have h2 : 3 * K * r₂ ≤ 3 * (K + 1) * (c₀ / (6 * (K + 1))) := by
      calc 3 * K * r₂ ≤ 3 * (K + 1) * r₂ := by nlinarith
        _ ≤ 3 * (K + 1) * (c₀ / (6 * (K + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 3 * (K + 1) * (c₀ / (6 * (K + 1))) = c₀ / 2 := by field_simp; ring
    linarith
  -- Bi-Lipschitz lower bound on `closedBall u₀ r₂`
  have hφ_lower : ∀ u ∈ Metric.closedBall u₀ r₂, ∀ v ∈ Metric.closedBall u₀ r₂,
      (c₀ / 2) * ‖v - u‖ ≤ ‖φ v - φ u‖ := by
    intro u hu v hv
    have hu0 : u ∈ Metric.closedBall u₀ r₀ := Metric.closedBall_subset_closedBall hr₂_le hu
    have hv0 : v ∈ Metric.closedBall u₀ r₀ := Metric.closedBall_subset_closedBall hr₂_le hv
    have hvu_le : ‖v - u‖ ≤ 2 * r₂ := by
      have h1 : ‖u - u₀‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have h2 : ‖v - u₀‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      calc ‖v - u‖ = ‖(v - u₀) - (u - u₀)‖ := by abel_nf
        _ ≤ ‖v - u₀‖ + ‖u - u₀‖ := norm_sub_le _ _
        _ ≤ 2 * r₂ := by linarith
    have h1 : c₀ * ‖v - u‖ ≤ ‖(fderiv ℝ φ u₀) (v - u)‖ := hc₀ (v - u)
    have h2 : ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (v - u)‖ ≤ K * r₂ * ‖v - u‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hl := hφ_lip u hu0 u₀ (Metric.mem_closedBall_self hr₀_pos.le)
      have hu_le : ‖u - u₀‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      calc ‖fderiv ℝ φ u - fderiv ℝ φ u₀‖ * ‖v - u‖
          ≤ (K * ‖u - u₀‖) * ‖v - u‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
        _ ≤ (K * r₂) * ‖v - u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hKnn) (norm_nonneg _)
    have h3 : ‖φ v - φ u - (fderiv ℝ φ u) (v - u)‖ ≤ 2 * K * r₂ * ‖v - u‖ := by
      calc ‖φ v - φ u - (fderiv ℝ φ u) (v - u)‖ ≤ K * ‖v - u‖ ^ 2 := hφ_taylor u hu0 v hv0
        _ = K * ‖v - u‖ * ‖v - u‖ := by ring
        _ ≤ (K * (2 * r₂)) * ‖v - u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvu_le hKnn) (norm_nonneg _)
        _ = 2 * K * r₂ * ‖v - u‖ := by ring
    have htri1 : ‖(fderiv ℝ φ u₀) (v - u)‖ ≤
        ‖φ v - φ u‖ + ‖φ v - φ u - (fderiv ℝ φ u) (v - u)‖ +
          ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (v - u)‖ := by
      have hid : (fderiv ℝ φ u₀) (v - u) =
          (φ v - φ u) - (φ v - φ u - (fderiv ℝ φ u) (v - u)) -
            (fderiv ℝ φ u - fderiv ℝ φ u₀) (v - u) := by
        simp
      calc ‖(fderiv ℝ φ u₀) (v - u)‖
          ≤ ‖(φ v - φ u) - (φ v - φ u - (fderiv ℝ φ u) (v - u))‖ +
            ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (v - u)‖ := by
            conv_lhs => rw [hid]
            exact norm_sub_le _ _
        _ ≤ ‖φ v - φ u‖ + ‖φ v - φ u - (fderiv ℝ φ u) (v - u)‖ +
            ‖(fderiv ℝ φ u - fderiv ℝ φ u₀) (v - u)‖ := by
            linarith [norm_sub_le (φ v - φ u) (φ v - φ u - (fderiv ℝ φ u) (v - u))]
    have hKr_mul : 3 * K * r₂ * ‖v - u‖ ≤ (c₀ / 2) * ‖v - u‖ :=
      mul_le_mul_of_nonneg_right hKr₂ (norm_nonneg _)
    linarith
  -- Find `ε > 0` such that `(eucEquiv n '' X) ∩ ball (eucEquiv n x) ε ⊆ φ '' ball u₀ r₂`
  have hx_eq : eucEquiv n x = φ u₀ := by simp [φ, hu₀eq]
  have hh_at : ContinuousWithinAt h (X ∩ V) x := hh_cont x ⟨hx, hxV⟩
  have hhu₀ : h x = u₀ := by rw [← hu₀eq]; exact hhg u₀ hu₀U
  have hpre : h ⁻¹' Metric.ball u₀ r₂ ∈ nhdsWithin x (X ∩ V) := by
    rw [← hhu₀] at *
    exact hh_at (Metric.isOpen_ball.mem_nhds (by rw [hhu₀]; exact Metric.mem_ball_self hr₂_pos))
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := hpre
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.isOpen_iff.mp hV x hxV
  let ε_X : ℝ := min ε₁ ε₂
  have hεX_pos : 0 < ε_X := lt_min hε₁_pos hε₂_pos
  -- Transfer ball from `HSpace n` to `Euc n` via `eucEquiv n`
  have hsymm_cont : ContinuousAt (eucEquiv n).symm (eucEquiv n x) :=
    (eucEquiv n).symm.continuous.continuousAt
  obtain ⟨ε, hε_pos, hε_maps⟩ := Metric.continuousAt_iff.mp hsymm_cont ε_X hεX_pos
  let C : ℝ := max (K * (2 / c₀) ^ 2) 1
  refine ⟨ε, C, hε_pos, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  have hsub_ball : ∀ y ∈ (eucEquiv n '' X) ∩ Metric.ball (eucEquiv n x) ε,
      ∃ u ∈ Metric.ball u₀ r₂, φ u = y := by
    rintro _ ⟨⟨y₀, hy₀X, rfl⟩, hy_ball⟩
    have hy₀_dist : dist y₀ x < ε_X := by
      have := hε_maps hy_ball
      simpa using this
    have hy₀V : y₀ ∈ V := hε₂_sub (lt_of_lt_of_le hy₀_dist (min_le_right _ _))
    have hy₀XV : y₀ ∈ X ∩ V := ⟨hy₀X, hy₀V⟩
    have hy₀_img : y₀ ∈ (fun u => projPt (g u)) '' U := himg.symm ▸ hy₀XV
    obtain ⟨u, huU, hu_eq⟩ := hy₀_img
    have hu_h : h y₀ = u := by rw [← hu_eq]; exact hhg u huU
    have hu_ball : u ∈ Metric.ball u₀ r₂ := by
      rw [← hu_h]
      exact hε₁_sub ⟨lt_of_lt_of_le hy₀_dist (min_le_left _ _), hy₀XV⟩
    exact ⟨u, hu_ball, by simp [φ, hu_eq]⟩
  intro y hy
  obtain ⟨u, hu_ball, rfl⟩ := hsub_ball y hy
  have hu_cl : u ∈ Metric.closedBall u₀ r₂ := Metric.ball_subset_closedBall hu_ball
  have hu_cl0 : u ∈ Metric.closedBall u₀ r₀ := Metric.closedBall_subset_closedBall hr₂_le hu_cl
  let T : Submodule ℝ (Euc n) := LinearMap.range (fderiv ℝ φ u).toLinearMap
  refine ⟨T, ?_, ?_⟩
  · -- Orthogonality of `z - φ u` to `T` when `φ u` is a nearest point in `eucEquiv n '' X`
    intro z hmin w hw
    obtain ⟨v, rfl⟩ := hw
    -- Consider `γ(t) = ‖z - φ (u + t • v)‖^2`, which has a local minimum at `t = 0`
    let f : ℝ → ℝ := fun t => ‖z - φ (u + t • v)‖ ^ 2
    have hmin_f : IsLocalMin f 0 := by
      have hopen_t : IsOpen {t : ℝ | u + t • v ∈ Metric.ball u₀ r₂} :=
        Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen_t.mem_nhds (by simpa using hu_ball)] with t ht
      have hmemX : φ (u + t • v) ∈ eucEquiv n '' X :=
        ⟨projPt (g (u + t • v)), (hg_mem _ (hr₀_sub_U (Metric.closedBall_subset_closedBall hr₂_le
          (Metric.ball_subset_closedBall ht)))).2, rfl⟩
      have hle := hmin _ hmemX
      dsimp only [f]
      simpa using sq_le_sq' (by linarith [norm_nonneg (z - φ u), norm_nonneg (z - φ (u + t • v))]) hle
    have hderiv_f : HasDerivAt f (-2 * ⟪z - φ u, (fderiv ℝ φ u) v⟫) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      have hφ0 : HasFDerivAt φ (fderiv ℝ φ u) (u + (0 : ℝ) • v) := by
        have htmp := hφ_hfd u hu_cl0
        rw [← hφ_fderiv_eq u hu_cl0] at htmp
        have h0eq : u + (0 : ℝ) • v = u := by simp
        rwa [h0eq]
      have h2 : HasDerivAt (fun t : ℝ => z - φ (u + t • v)) (-((fderiv ℝ φ u) v)) 0 := by
        simpa only [Function.comp_def] using (hφ0.comp_hasDerivAt 0 h1).const_sub z
      have h3 := h2.inner ℝ h2
      have h4 : (fun t : ℝ => ⟪z - φ (u + t • v), z - φ (u + t • v)⟫) = f := by
        funext t; exact real_inner_self_eq_norm_sq _
      rw [h4] at h3
      have h0eq : u + (0 : ℝ) • v = u := by simp
      rw [h0eq, inner_neg_left, inner_neg_right] at h3
      have hval : -⟪z - φ u, (fderiv ℝ φ u) v⟫ + -⟪(fderiv ℝ φ u) v, z - φ u⟫ =
          -2 * ⟪z - φ u, (fderiv ℝ φ u) v⟫ := by
        rw [real_inner_comm ((fderiv ℝ φ u) v)]; ring
      rwa [hval] at h3
    have h0 := hmin_f.hasDerivAt_eq_zero hderiv_f
    change ⟪z - φ u, (fderiv ℝ φ u) v⟫ = 0
    linarith
  · -- Quadratic normal bound for `y' ∈ (eucEquiv n '' X) ∩ ball (eucEquiv n x) ε`
    intro y' hy'
    obtain ⟨v, hv_ball, rfl⟩ := hsub_ball y' hy'
    have hv_cl : v ∈ Metric.closedBall u₀ r₂ := Metric.ball_subset_closedBall hv_ball
    have hv_cl0 : v ∈ Metric.closedBall u₀ r₀ := Metric.closedBall_subset_closedBall hr₂_le hv_cl
    have hmin_proj : ‖(φ v - φ u) - T.starProjection (φ v - φ u)‖ ≤
        ‖(φ v - φ u) - (fderiv ℝ φ u) (v - u)‖ :=
      norm_sub_starProjection_le T (φ v - φ u) ⟨v - u, rfl⟩
    have hlow := hφ_lower u hu_cl v hv_cl
    have hvu : ‖v - u‖ ≤ (2 / c₀) * ‖φ v - φ u‖ := by
      have : (2 / c₀) * ((c₀ / 2) * ‖v - u‖) = ‖v - u‖ := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    calc ‖(φ v - φ u) - T.starProjection (φ v - φ u)‖
        ≤ ‖(φ v - φ u) - (fderiv ℝ φ u) (v - u)‖ := hmin_proj
      _ ≤ K * ‖v - u‖ ^ 2 := hφ_taylor u hu_cl0 v hv_cl0
      _ ≤ K * ((2 / c₀) * ‖φ v - φ u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvu 2) hKnn
      _ = (K * (2 / c₀) ^ 2) * ‖φ v - φ u‖ ^ 2 := by ring
      _ ≤ C * ‖φ v - φ u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- Global uniform quadratic normal bound over compact `eucEquiv n '' X`. -/
private lemma global_quadratic_normal_bound {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ C : ℝ, 0 < C ∧
      ∀ y ∈ eucEquiv n '' X,
        ∃ (T : Submodule ℝ (Euc n)),
          (∀ z : Euc n, (∀ y' ∈ eucEquiv n '' X, ‖z - y‖ ≤ ‖z - y'‖) →
            ∀ w ∈ T, ⟪z - y, w⟫ = 0) ∧
          (∀ y' ∈ eucEquiv n '' X,
            ‖(y' - y) - T.starProjection (y' - y)‖ ≤ C * ‖y' - y‖ ^ 2) := by
  classical
  let X' : Set (Euc n) := eucEquiv n '' X
  have hX'_comp : IsCompact X' := (isCompact_of_projAlg hX.1).image (eucEquiv n).continuous
  have hX'_ne : X'.Nonempty := hX.2.1.nonempty.image (eucEquiv n)
  have hloc : ∀ y ∈ X', ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ∀ p ∈ X' ∩ Metric.ball y ε,
        ∃ (T : Submodule ℝ (Euc n)),
          (∀ z : Euc n, (∀ y' ∈ X', ‖z - p‖ ≤ ‖z - y'‖) → ∀ w ∈ T, ⟪z - p, w⟫ = 0) ∧
          (∀ y' ∈ X' ∩ Metric.ball y ε,
            ‖(y' - p) - T.starProjection (y' - p)‖ ≤ C * ‖y' - p‖ ^ 2) := by
    rintro _ ⟨x, hx, rfl⟩
    exact local_quadratic_normal_bound hX hx
  choose εf Cf hεf_pos hCf_pos hloc_spec using fun (y : X') => hloc y.val y.property
  -- Finite cover of compact `X'` by `ball y.val (εf y / 2)`
  obtain ⟨S, hScov⟩ := hX'_comp.elim_finite_subcover
    (fun y : X' => Metric.ball y.val (εf y / 2))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (by linarith [hεf_pos ⟨y, hy⟩])⟩)
  have hSne : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hX'_ne
    have hmem := hScov hy₀
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  let ε₀ : ℝ := S.inf' hSne (fun i => εf i / 2)
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hSne).mpr fun i _ => by linarith [hεf_pos i]
  let C₀ : ℝ := S.sup' hSne (fun i => Cf i)
  let C : ℝ := max C₀ (1 / ε₀)
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < 1 / ε₀) (le_max_right _ _), ?_⟩
  intro y hy
  have hmem := hScov hy
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨i, hiS, hyi⟩ := hmem
  have hy_in : y ∈ X' ∩ Metric.ball i.val (εf i) :=
    ⟨hy, Metric.ball_subset_ball (by linarith [hεf_pos i]) hyi⟩
  obtain ⟨T, hT_orth, hT_quad⟩ := hloc_spec i y hy_in
  refine ⟨T, hT_orth, fun y' hy' => ?_⟩
  by_cases hclose : ‖y' - y‖ < ε₀
  · have hε₀_le : ε₀ ≤ εf i / 2 := Finset.inf'_le (fun j => εf j / 2) hiS
    have hy'_ball : y' ∈ Metric.ball i.val (εf i) := by
      rw [Metric.mem_ball, dist_eq_norm] at hyi ⊢
      calc ‖y' - i.val‖ = ‖(y' - y) + (y - i.val)‖ := by abel_nf
        _ ≤ ‖y' - y‖ + ‖y - i.val‖ := norm_add_le _ _
        _ < ε₀ + εf i / 2 := add_lt_add hclose hyi
        _ ≤ εf i := by linarith
    have hCi : Cf i ≤ C := le_trans (Finset.le_sup' (fun j => Cf j) hiS) (le_max_left _ _)
    exact (hT_quad y' ⟨hy', hy'_ball⟩).trans (mul_le_mul_of_nonneg_right hCi (sq_nonneg _))
  · push Not at hclose
    have hproj_le : ‖(y' - y) - T.starProjection (y' - y)‖ ≤ ‖y' - y‖ := by
      simpa only [sub_zero] using norm_sub_starProjection_le T (y' - y) (Submodule.zero_mem T)
    have h1 : ‖y' - y‖ ≤ (1 / ε₀) * ‖y' - y‖ ^ 2 := by
      have : 1 ≤ (1 / ε₀) * ‖y' - y‖ := by
        rw [one_div, inv_mul_eq_div, one_le_div hε₀_pos]; exact hclose
      calc ‖y' - y‖ = 1 * ‖y' - y‖ := (one_mul _).symm
        _ ≤ ((1 / ε₀) * ‖y' - y‖) * ‖y' - y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = (1 / ε₀) * ‖y' - y‖ ^ 2 := by ring
    exact hproj_le.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Existence of an open neighborhood `W ⊇ X` in `HSpace n` admitting a continuous retraction onto `X`. -/
private lemma exists_open_retract_of_smoothProj {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) :
    ∃ (W : Set (HSpace n)) (r : HSpace n → HSpace n),
      IsOpen W ∧ X ⊆ W ∧ ContinuousOn r W ∧ (∀ z ∈ W, r z ∈ X) ∧ (∀ x ∈ X, r x = x) := by
  classical
  let X' : Set (Euc n) := eucEquiv n '' X
  have hX'_comp : IsCompact X' := (isCompact_of_projAlg hX.1).image (eucEquiv n).continuous
  have hX'_ne : X'.Nonempty := hX.2.1.nonempty.image (eucEquiv n)
  obtain ⟨C, hC_pos, hC⟩ := global_quadratic_normal_bound hX
  let δ : ℝ := 1 / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  let W' : Set (Euc n) := ⋃ y ∈ X', Metric.ball y δ
  have hW'_open : IsOpen W' := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hX'_sub_W' : X' ⊆ W' := fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self hδ_pos)
  -- Existence and uniqueness of nearest point in `X'` for every `z ∈ W'`
  have hnearest : ∀ z : Euc n, ∃ y ∈ X', ∀ y' ∈ X', ‖z - y‖ ≤ ‖z - y'‖ := fun z => by
    obtain ⟨y, hy, hmin⟩ := hX'_comp.exists_isMinOn hX'_ne
      (continuous_const.sub continuous_id).norm.continuousOn
    exact ⟨y, hy, fun y' hy' => hmin hy'⟩
  have hunique : ∀ z ∈ W', ∀ y₁ ∈ X', ∀ y₂ ∈ X',
      (∀ y' ∈ X', ‖z - y₁‖ ≤ ‖z - y'‖) → (∀ y' ∈ X', ‖z - y₂‖ ≤ ‖z - y'‖) → y₁ = y₂ := by
    intro z hz y₁ hy₁ y₂ hy₂ hmin₁ hmin₂
    by_contra hne
    have hpos_diff : 0 < ‖y₂ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hlt_δ : ‖z - y₁‖ < δ := by
      simp only [W', Set.mem_iUnion] at hz
      obtain ⟨y₀, hy₀, hball⟩ := hz
      rw [Metric.mem_ball, dist_eq_norm] at hball
      exact lt_of_le_of_lt (hmin₁ y₀ hy₀) hball
    obtain ⟨T, hT_orth, hT_quad⟩ := hC y₁ hy₁
    have horth : ⟪z - y₁, T.starProjection (y₂ - y₁)⟫ = 0 :=
      hT_orth z hmin₁ _ (Submodule.starProjection_apply_mem T _)
    have hinner : ⟪z - y₁, y₂ - y₁⟫ ≤ ‖z - y₁‖ * (C * ‖y₂ - y₁‖ ^ 2) := by
      have heq : ⟪z - y₁, y₂ - y₁⟫ = ⟪z - y₁, (y₂ - y₁) - T.starProjection (y₂ - y₁)⟫ := by
        rw [inner_sub_right (z - y₁) (y₂ - y₁) (T.starProjection (y₂ - y₁)), horth, sub_zero]
      rw [heq]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hT_quad y₂ hy₂) (norm_nonneg _))
    have hstrict : 2 * ⟪z - y₁, y₂ - y₁⟫ < ‖y₂ - y₁‖ ^ 2 := by
      have h1 : 2 * (‖z - y₁‖ * (C * ‖y₂ - y₁‖ ^ 2)) < 2 * (δ * (C * ‖y₂ - y₁‖ ^ 2)) := by
        have hpos : 0 < C * ‖y₂ - y₁‖ ^ 2 := mul_pos hC_pos (sq_pos_of_pos hpos_diff)
        nlinarith
      have h2 : 2 * (δ * (C * ‖y₂ - y₁‖ ^ 2)) = ‖y₂ - y₁‖ ^ 2 := by
        dsimp only [δ]; field_simp
      linarith
    have hsq : ‖z - y₂‖ ^ 2 = ‖z - y₁‖ ^ 2 + ‖y₂ - y₁‖ ^ 2 - 2 * ⟪z - y₁, y₂ - y₁⟫ := by
      have heq : z - y₂ = (z - y₁) - (y₂ - y₁) := by abel
      rw [heq, norm_sub_sq_real]
      ring
    have hgt : ‖z - y₁‖ ^ 2 < ‖z - y₂‖ ^ 2 := by linarith
    have hle : ‖z - y₂‖ ^ 2 ≤ ‖z - y₁‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin₂ y₁ hy₁) 2
    linarith
  choose r' hr'_mem hr'_min using hnearest
  have hr'_fix : ∀ y ∈ X', r' y = y := fun y hy =>
    hunique y (hX'_sub_W' hy) (r' y) (hr'_mem y) y hy (hr'_min y)
      (fun y' _ => by rw [sub_self, norm_zero]; exact norm_nonneg _)
  -- Continuity of `r'` on `W'` via compactness of `X'` + uniqueness
  have hr'_cont : ContinuousOn r' W' := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ m : ℕ, ∃ z_m ∈ W', dist z_m z < (1 : ℝ) / ((m : ℝ) + 1) ∧ ε ≤ dist (r' z_m) (r' z) :=
      fun m => hnot (1 / ((m : ℝ) + 1)) (by positivity)
    choose zs hzs_W hzs_dist hzs_far using hex
    have hzs_tend : Filter.Tendsto zs Filter.atTop (nhds z) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun m hm => lt_trans (hzs_dist m) ?_⟩
      have hm1 : (1 : ℝ) / η < (m : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ m + 1 by omega))
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have := (div_lt_iff₀ hη).mp hm1
      linarith
    obtain ⟨y, hyX', φ, hφ_mono, hφ_tend⟩ := hX'_comp.tendsto_subseq (fun m => hr'_mem (zs m))
    have hmin_y : ∀ y' ∈ X', ‖z - y‖ ≤ ‖z - y'‖ := by
      intro y' hy'
      have ht1 : Filter.Tendsto (fun k => ‖zs (φ k) - r' (zs (φ k))‖) Filter.atTop (nhds ‖z - y‖) :=
        ((hzs_tend.comp hφ_mono.tendsto_atTop).sub hφ_tend).norm
      have ht2 : Filter.Tendsto (fun k => ‖zs (φ k) - y'‖) Filter.atTop (nhds ‖z - y'‖) :=
        ((hzs_tend.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds).norm
      exact le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun k => hr'_min (zs (φ k)) y' hy')
    have hy_eq : y = r' z := hunique z hz y hyX' (r' z) (hr'_mem z) hmin_y (hr'_min z)
    rw [hy_eq] at hφ_tend
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hφ_tend ε hε)
    exact not_lt_of_ge (hzs_far (φ K)) (hK K le_rfl)
  -- Pull `W'` and `r'` back to `HSpace n` via `eucEquiv n`
  let W : Set (HSpace n) := (eucEquiv n) ⁻¹' W'
  let r : HSpace n → HSpace n := fun z => (eucEquiv n).symm (r' (eucEquiv n z))
  refine ⟨W, r, hW'_open.preimage (eucEquiv n).continuous,
    fun x hx => hX'_sub_W' ⟨x, hx, rfl⟩,
    (eucEquiv n).symm.continuous.comp_continuousOn
      (hr'_cont.comp (eucEquiv n).continuous.continuousOn fun _ hz => hz),
    ?_, ?_⟩
  · intro z _
    obtain ⟨x, hxX, hxeq⟩ := hr'_mem (eucEquiv n z)
    dsimp only [r]
    rw [← hxeq, (eucEquiv n).symm_apply_apply]
    exact hxX
  · intro x hx
    dsimp only [r]
    rw [hr'_fix (eucEquiv n x) ⟨x, hx, rfl⟩, (eucEquiv n).symm_apply_apply]

/-! ### Part 8: Final Assembly for `OMA.R_wp_hodge_conjecture_R3_H2_R1.H1` -/

private lemma main_proof : OMA.R_wp_hodge_conjecture_R3_H2_R1.H1 := by
  intro n d X hX k _
  classical
  -- Step 1: Open neighborhood `W ⊇ X` with continuous retraction `r : W → X`
  obtain ⟨W, r, hW_open, hXW, hr_cont, hr_mem, hr_fix⟩ := exists_open_retract_of_smoothProj hX
  -- Step 2: Cover compact `X` by finitely many open convex sets `U_i ⊆ W`
  have hX_comp : IsCompact X := isCompact_of_projAlg hX.1
  have hball : ∀ x ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ W :=
    fun x hx => Metric.isOpen_iff.mp hW_open x (hXW hx)
  choose ρf hρf_pos hρf_sub using fun (x : X) => hball x.val x.property
  obtain ⟨S, hScov⟩ := hX_comp.elim_finite_subcover
    (fun x : X => Metric.ball x.val (ρf x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρf_pos ⟨x, hx⟩)⟩)
  let e := S.equivFin
  let Ufam : Fin S.card → Set (HSpace n) := fun i => Metric.ball (e.symm i).val.val (ρf (e.symm i).val)
  let U : Set (HSpace n) := ⋃ i : Fin S.card, Ufam i
  have hXU : X ⊆ U := by
    intro x hx
    have hmem := hScov hx
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hyS, hxy⟩ := hmem
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hyS⟩, ?_⟩
    simpa [Ufam] using hxy
  have hUW : U ⊆ W := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact hρf_sub (e.symm i).val hi
  -- Step 3: `Homology (2 * k) U` is finite-dimensional, hence `Homology (2 * k) X` is too
  have hfinU : Module.Finite ℚ (Homology (2 * k) U) :=
    finite_homology_iUnion_convex S.card Ufam
      (fun _ => Metric.isOpen_ball) (fun _ => convex_ball _ _) (2 * k)
  have hfinX : Module.Finite ℚ (Homology (2 * k) X) :=
    finite_homology_of_retract hXU r (hr_cont.mono hUW) (fun z hz => hr_mem z (hUW hz)) hr_fix (2 * k) hfinU
  -- Step 4: `range (B.mkQ ∘ Z.subtype)` is a submodule of the image of `Homology (2 * k) X` in `Chain ⧸ B`
  let Z : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
    Submodule.span ℚ {c : Chain (2 * k) (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B : Submodule ℚ (Chain (2 * k) (HSpace n)) :=
    Submodule.span ℚ {c : Chain (2 * k) (HSpace n) |
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
      (∃ s : Simplex (2 * k + 1) (HSpace n), (∀ t, s t ∈ X) ∧
        c = boundary (2 * k) (Finsupp.single s 1))}
  have hZ_le : Z ≤ cycleSubmodule (2 * k) X :=
    Submodule.span_le.mpr fun _ hc => ⟨hc.1, hc.2.2⟩
  have hB_le : boundarySubmodule (2 * k) X ≤ B := by
    rintro _ ⟨b, hbX, rfl⟩
    have hsum : boundary (2 * k) b =
        ∑ s ∈ b.support, b s • boundary (2 * k) (Finsupp.single s 1) := by
      conv_lhs => rw [← Finsupp.sum_single b, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem B fun s hs => Submodule.smul_mem B (b s) ?_
    exact Submodule.subset_span (Or.inr ⟨s, hbX s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  let ψ : Homology (2 * k) X →ₗ[ℚ] Chain (2 * k) (HSpace n) ⧸ B :=
    Submodule.liftQ _ (B.mkQ.comp (cycleSubmodule (2 * k) X).subtype) (by
      rintro ⟨c, hc⟩ hmem
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hB_le hmem)
  have hfin_rangeψ : Module.Finite ℚ (LinearMap.range ψ) :=
    Module.Finite.of_surjective ψ.rangeRestrict (fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩)
  have hrange_le : LinearMap.range (B.mkQ.comp Z.subtype) ≤ LinearMap.range ψ := by
    rintro _ ⟨⟨c, hcZ⟩, rfl⟩
    refine ⟨homologyMk ⟨c, hZ_le hcZ⟩, rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hrange_le)
    (Submodule.inclusion_injective hrange_le)

end

end OMA.P_wp_hodge_conjecture_R3_H2_R1_H1

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1.H1 :=
  OMA.P_wp_hodge_conjecture_R3_H2_R1_H1.main_proof
