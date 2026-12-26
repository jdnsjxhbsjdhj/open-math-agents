import OMAReductions.R_wp_hodge_conjecture_R1_H3_R3
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor

-- Step wp-hodge-conjecture.R1.H3.R3.H1
-- Credit: @jangsa
/-
Fine subdivision preserving all smooth periods

The chain homotopy is thin. Each (q+1)-simplex that it uses factors
through the original q-simplex by an affine reparametrization. Its
period against any (q+1)-form is zero by the dimension bound, and
Stokes gives simultaneous preservation of the q-periods. Neither the
Hodge type nor closedness of the test form is needed in positive degree.
Uniform continuity on the finitely many source simplices controls the
mesh. Enlarge a finite net by the vertices of the resulting chain.

This file adapts the following merged sources under Apache 2.0.
* @scipher888, PR 366223, wp-hodge-conjecture.R3.H2.R1.H1
  The affine subdivision, chain homotopy and contraction estimates.
* @longvvy, PR 363294, wp-hodge-conjecture.R3.H2.R2.H1
  The simplex calculus and Stokes theorem.
Both sources are taken at 0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91.
The import supplies @William7743's compactness and chain lemmas.
-/

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-! ### Subdivision on chains -/

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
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

lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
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

lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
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

lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Affine simplices and affine chains inside `BarySimplex m` -/

def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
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

lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

lemma affSimplex_comp {k l m : ℕ}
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

lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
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

lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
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

lemma affSimplex_bary {k l m : ℕ}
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

/-! ### Affine chains, cone operator, and `∂² = 0` -/

abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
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

lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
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

lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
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

def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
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

/-! ### Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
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

lemma affBoundary_subdiv :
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

lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

lemma affBoundary_homotop_succ :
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

/-! ### Subdivision and homotopy operators on singular chains `Chain k E` -/

def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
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

lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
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

lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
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

lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Iterated subdivision and mesh-diameter contraction -/

lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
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
def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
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

lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Metric diameter contraction in `BarySimplex m` -/

lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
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

lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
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

lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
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

lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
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

lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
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

lemma subdiv_support_diam :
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

lemma subdivAffIter_diam (k : ℕ) :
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

/-! ### Compactness of `BarySimplex j` -/

lemma isCompact_barySimplex (j : ℕ) :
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

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section

open Filter MeasureTheory Set Topology
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ### Simplex calculus and Stokes -/

lemma not_offDiagonalTest_zero {n d : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2 * 0)} : ¬ OffDiagonalTest X d 0 ω := by
  rintro ⟨_, a, b, hab, hne, _⟩
  omega

/-- Pullback of an ambient `m`-form `ω` along a map `r`. -/
noncomputable def pullbackForm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (r : E → F) (ω : AmbientForm F m) : AmbientForm E m :=
  fun x => (ω (r x)).compContinuousLinearMap (fderiv ℝ r x)

lemma contDiff_compContinuousLinearMap_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (m : ℕ) :
    ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) := by
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let IdxE := Fin m → Fin (Module.finrank ℝ E)
  let evE : (E [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] (IdxE → ℂ) :=
    { toFun := fun A idx => A (fun i => bE (idx i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevE_inj : Function.Injective evE := by
    intro A₁ A₂ h
    apply ContinuousAlternatingMap.ext
    intro v
    have h1 : A₁.toMultilinearMap = A₂.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => bE) fun idx => congrFun h idx
    exact congrArg (fun M => M v) h1
  obtain ⟨L_lin, hL_lin⟩ := evE.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hevE_inj)
  let L : (IdxE → ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) := L_lin.toContinuousLinearMap
  have hL_left : ∀ A : E [⋀^Fin m]→L[ℝ] ℂ, L (evE A) = A := fun A =>
    LinearMap.congr_fun hL_lin A
  have hev_eq : ∀ (p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F)) (idx : IdxE),
      evE (p.1.compContinuousLinearMap p.2) idx =
        ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) := by
    intro p idx
    change p.1 (fun i => p.2 (bE (idx i))) = _
    have hexp : (fun i : Fin m => p.2 (bE (idx i))) =
        fun i => ∑ j : Fin (Module.finrank ℝ F), bF.repr (p.2 (bE (idx i))) j • bF j := by
      ext i
      exact (bF.sum_repr (p.2 (bE (idx i)))).symm
    rw [hexp]
    have hml := p.1.toMultilinearMap.map_sum_finset
      (fun i j => bF.repr (p.2 (bE (idx i))) j • bF j)
      (fun _ => (Finset.univ : Finset (Fin (Module.finrank ℝ F))))
    change p.1.toMultilinearMap (fun i => ∑ j ∈ Finset.univ, bF.repr (p.2 (bE (idx i))) j • bF j) = _
    rw [hml]
    have hpi_univ : (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin (Module.finrank ℝ F)))) = Finset.univ := by
      ext k; simp
    rw [hpi_univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact p.1.toMultilinearMap.map_smul_univ (fun i => bF.repr (p.2 (bE (idx i))) (k i)) (fun i => bF (k i))
  have hcomp_smooth : ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => evE (p.1.compContinuousLinearMap p.2)) := by
    rw [contDiff_pi]
    intro idx
    have heq_idx : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        evE (p.1.compContinuousLinearMap p.2) idx) =
        fun p => ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) :=
      funext fun p => hev_eq p idx
    rw [heq_idx]
    refine ContDiff.sum fun k _ => ?_
    have hprod : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        ∏ i ∈ (Finset.univ : Finset (Fin m)), bF.repr (p.2 (bE (idx i))) (k i)) := by
      classical
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have hstep : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
            ∏ i ∈ insert a s, bF.repr (p.2 (bE (idx i))) (k i)) =
            fun p => bF.repr (p.2 (bE (idx a))) (k a) *
              ∏ i ∈ s, bF.repr (p.2 (bE (idx i))) (k i) := by
          ext p; exact Finset.prod_insert ha
        rw [hstep]
        let coord : F →L[ℝ] ℝ := (bF.coord (k a)).toContinuousLinearMap
        let ev_g : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (bE (idx a))
        exact ((coord.comp ev_g).contDiff.comp contDiff_snd).mul ih
    have hval : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        p.1 (fun i => bF (k i))) :=
      (ContinuousAlternatingMap.apply ℝ F ℂ (fun i => bF (k i))).contDiff.comp contDiff_fst
    exact hprod.smul hval
  have heq : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) =
      fun p => L (evE (p.1.compContinuousLinearMap p.2)) := by
    ext p v; rw [hL_left]
  rw [heq]
  exact L.contDiff.comp hcomp_smooth

lemma contDiffOn_fderiv_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) :
    ContDiffOn ℝ CInf (fderiv ℝ f) U := by
  refine contDiffOn_infty.mpr fun r => ?_
  have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
  have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by
    simpa using hf.of_le hle
  exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
    (fderivWithin_of_isOpen hU hu).symm

lemma contDiffOn_pullbackForm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {U : Set E} {V : Set F} {r : E → F} {ω : AmbientForm F m}
    (hU : IsOpen U) (hr : ContDiffOn ℝ CInf r U)
    (hmaps : Set.MapsTo r U V) (hω : ContDiffOn ℝ CInf ω V) :
    ContDiffOn ℝ CInf (pullbackForm r ω) U := by
  have h1 : ContDiffOn ℝ CInf (fun x => ω (r x)) U := hω.comp hr hmaps
  have h2 : ContDiffOn ℝ CInf (fderiv ℝ r) U := contDiffOn_fderiv_of_contDiffOn hU hr
  exact (contDiff_compContinuousLinearMap_pair (E := E) (F := F) m).comp_contDiffOn (h1.prodMk h2)

lemma minSmoothness_two_le_CInf : minSmoothness ℝ 2 ≤ CInf := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

/-- The open standard `m`-simplex in `Param m = Fin m → ℝ`. -/
def openSimplex (m : ℕ) : Set (Param m) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

lemma openSimplex_isOpen (m : ℕ) : IsOpen (openSimplex m) := by
  have h1 : IsOpen {u : Param m | ∀ i, 0 < u i} := by
    have : {u : Param m | ∀ i, 0 < u i} = ⋂ i : Fin m, {u : Param m | 0 < u i} := by
      ext u; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {u : Param m | ∑ i, u i < 1} :=
    isOpen_lt (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma openSimplex_subset_stdSimplex (m : ℕ) : openSimplex m ⊆ stdSimplex m := fun _ hu =>
  ⟨fun i => (hu.1 i).le, hu.2.le⟩

lemma volume_hyperplane_coord_eq_zero (m : ℕ) (i : Fin m) :
    volume {u : Param m | u i = 0} = 0 := by
  let S : Submodule ℝ (Param m) := LinearMap.ker (LinearMap.proj i)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ S := by rw [htop]; trivial
    simp [S] at hmem
  exact Measure.addHaar_submodule volume S hS_ne

lemma volume_hyperplane_sum_eq_one {m : ℕ} (hm : 1 ≤ m) :
    volume {u : Param m | ∑ i, u i = 1} = 0 := by
  let S : Submodule ℝ (Param m) :=
    LinearMap.ker (∑ i : Fin m, LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    let e0 : Param m := Pi.single ⟨0, hm⟩ (1 : ℝ)
    have hmem : e0 ∈ S := by rw [htop]; trivial
    have hsum : ∑ i : Fin m, e0 i = 0 := by
      simpa [S, LinearMap.sum_apply] using hmem
    have h1 : ∑ i : Fin m, e0 i = 1 := by simp [e0]
    linarith
  let e0 : Param m := Pi.single ⟨0, hm⟩ (1 : ℝ)
  have heq : {u : Param m | ∑ i, u i = 1} = (fun u => u + (-e0)) ⁻¹' (S : Set (Param m)) := by
    ext u
    simp only [Set.mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker, LinearMap.sum_apply,
      LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Set.mem_ofPred_eq]
    have h1 : ∑ i : Fin m, e0 i = 1 := by simp [e0]
    rw [h1]
    constructor <;> intro h <;> linarith
  rw [heq, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume S hS_ne

lemma stdSimplex_ae_eq_openSimplex {m : ℕ} (hm : 1 ≤ m) :
    (stdSimplex m : Set (Param m)) =ᵐ[volume] openSimplex m := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : stdSimplex m \ openSimplex m ⊆
        (⋃ i : Fin m, {u : Param m | u i = 0}) ∪ {u : Param m | ∑ i, u i = 1} := by
      intro u ⟨hu_std, hu_not⟩
      by_cases hsum : ∑ i, u i = 1
      · exact Or.inr hsum
      · left
        have hlt : ∑ i, u i < 1 := lt_of_le_of_ne hu_std.2 hsum
        have hnotall : ¬ ∀ i, 0 < u i := fun hall => hu_not ⟨hall, hlt⟩
        push Not at hnotall
        obtain ⟨i, hi⟩ := hnotall
        exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hu_std.1 i)⟩
    refine measure_mono_null hsub (measure_union_null ?_ (volume_hyperplane_sum_eq_one hm))
    exact measure_iUnion_null fun i => volume_hyperplane_coord_eq_zero m i
  · rw [Set.sdiff_eq_empty.mpr (openSimplex_subset_stdSimplex m), measure_empty]

/-- Map an affine point `u ∈ stdSimplex m` to the barycentric simplex `BarySimplex m`. -/
def affineToBary {m : ℕ} (u : Param m) (hu : u ∈ stdSimplex m) : BarySimplex m :=
  ⟨Fin.cons (1 - ∑ i, u i) u, by
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using sub_nonneg.mpr hu.2
      · simpa using hu.1 i
    · rw [Fin.sum_univ_succ]
      simp⟩

lemma simplexExtension_mem_of_chainIn {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {s : Simplex m E} (hsX : ∀ t, s t ∈ X) (hsm : IsSmoothSimplex s)
    {u : Param m} (hu : u ∈ stdSimplex m) :
    simplexExtension s u ∈ X := by
  have hspec := Classical.choose_spec hsm
  have hEq : simplexExtension s = Classical.choose hsm := by
    simp [simplexExtension, hsm]
  rw [hEq]
  have hb := hspec.2 (affineToBary u hu)
  have harg : (fun i : Fin m => (affineToBary u hu).val i.succ) = u := by
    ext i; simp [affineToBary]
  rw [harg] at hb
  rw [hb]
  exact hsX (affineToBary u hu)

lemma simplexExtension_contDiff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex m E} (hsm : IsSmoothSimplex s) :
    ContDiff ℝ CInf (simplexExtension s) := by
  have hspec := Classical.choose_spec hsm
  have hEq : simplexExtension s = Classical.choose hsm := by
    simp [simplexExtension, hsm]
  rw [hEq]
  exact contDiff_infty.mpr fun r => hspec.1 r

/-- Compactness of `stdSimplex m ⊆ Param m`. -/
lemma isCompact_stdSimplex (m : ℕ) : IsCompact (stdSimplex m) := by
  have hclosed : IsClosed (stdSimplex m) := by
    have h1 : IsClosed {u : Param m | ∀ i, 0 ≤ u i} := by
      have : {u : Param m | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u : Param m | 0 ≤ u i} := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Param m | ∑ i, u i ≤ 1} :=
      isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : stdSimplex m ⊆ Metric.closedBall (0 : Param m) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hu.1 i)]
    exact (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2
  exact (isCompact_closedBall (0 : Param m) 1).of_isClosed_subset hclosed hsub

lemma measurableSet_stdSimplex (m : ℕ) : MeasurableSet (stdSimplex m) :=
  (isCompact_stdSimplex m).measurableSet

/-- Affine face map `faceMap a : Param q → Param (q + 1)` corresponding to `stdSimplex.map a.succAbove`. -/
def faceMap {q : ℕ} (a : Fin (q + 2)) (u : Param q) : Param (q + 1) :=
  Fin.cases (Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u)
    (fun r => r.insertNth (α := fun _ => ℝ) 0 u) a

lemma faceMap_zero {q : ℕ} (u : Param q) :
    faceMap (0 : Fin (q + 2)) u = Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u := rfl

lemma faceMap_succ {q : ℕ} (r : Fin (q + 1)) (u : Param q) :
    faceMap r.succ u = r.insertNth (α := fun _ => ℝ) 0 u := rfl

lemma faceMap_bary {q : ℕ} (a : Fin (q + 2)) (t : BarySimplex q) :
    faceMap a (fun j => t.val j.succ) = fun i => (_root_.stdSimplex.map a.succAbove t).val i.succ := by
  have hsum : 1 - ∑ j : Fin q, t.val j.succ = t.val 0 := by
    have ht1 : ∑ k : Fin (q + 1), t.val k = 1 := t.property.2
    rw [Fin.sum_univ_succ] at ht1
    linarith
  have hmap_apply : ∀ (b : Fin (q + 2)) (k : Fin (q + 2)),
      (_root_.stdSimplex.map b.succAbove t).val k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => b.succAbove j = k), t.val j := fun b k => by
    change FunOnFinite.linearMap ℝ ℝ b.succAbove t.val k = _
    rw [FunOnFinite.linearMap_apply_apply]
  refine Fin.cases ?_ (fun r => ?_) a
  · ext i
    rw [faceMap_zero, hmap_apply 0]
    have hfilt : Finset.univ.filter (fun j : Fin (q + 1) => (0 : Fin (q + 2)).succAbove j = i.succ) = {i} := by
      ext j
      simp
    rw [hfilt, Finset.sum_singleton]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hsum]
    · simp
  · ext i
    rw [faceMap_succ, hmap_apply r.succ]
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · have hfilt : Finset.univ.filter (fun k : Fin (q + 1) => r.succ.succAbove k = r.succ) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact r.succ.succAbove_ne k
      rw [hfilt, Finset.sum_empty, Fin.insertNth_apply_same]
    · have hfilt : Finset.univ.filter (fun k : Fin (q + 1) => r.succ.succAbove k = (r.succAbove j).succ) = {j.succ} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← Fin.succ_succAbove_succ r j]
        exact (Fin.succAbove_right_injective (p := r.succ)).eq_iff
      rw [hfilt, Finset.sum_singleton, Fin.insertNth_apply_succAbove]

lemma faceMap_mapsTo {q : ℕ} (a : Fin (q + 2)) {u : Param q} (hu : u ∈ S_wp_hodge_conjecture.stdSimplex q) :
    faceMap a u ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · rw [faceMap_zero]
    refine ⟨fun i => Fin.cases (by simpa using sub_nonneg.mpr hu.2) (fun j => by simpa using hu.1 j) i, ?_⟩
    rw [Fin.sum_univ_succ]
    simp
  · rw [faceMap_succ]
    refine ⟨fun i => Fin.succAboveCases r (by simp) (fun j => by simpa using hu.1 j) i, ?_⟩
    rw [Fin.sum_univ_succAbove _ r]
    simpa using hu.2

lemma faceMap_contDiff {q : ℕ} (a : Fin (q + 2)) : ContDiff ℝ CInf (faceMap a) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have heq : (fun u : Param q => faceMap (0 : Fin (q + 2)) u 0) = fun u => 1 - ∑ j : Fin q, u j := by
        ext u; simp [faceMap_zero]
      rw [heq]
      exact contDiff_const.sub (ContDiff.sum fun j _ =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff)
    · have heq : (fun u : Param q => faceMap (0 : Fin (q + 2)) u j.succ) = fun u => u j := by
        ext u; simp [faceMap_zero]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff
  · rw [contDiff_pi]
    intro i
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · have heq : (fun u : Param q => faceMap r.succ u r) = fun _ => 0 := by
        ext u; simp [faceMap_succ]
      rw [heq]; exact contDiff_const
    · have heq : (fun u : Param q => faceMap r.succ u (r.succAbove j)) = fun u => u j := by
        ext u; simp [faceMap_succ]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff

lemma faceMap_succ_fderiv {q : ℕ} (r : Fin (q + 1)) (u : Param q) (j : Fin q) :
    fderiv ℝ (faceMap r.succ) u (Pi.single j (1 : ℝ)) = Pi.single (r.succAbove j) (1 : ℝ) := by
  let L : Param q →L[ℝ] Param (q + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => r.insertNth (α := fun _ => ℝ) 0 v
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.succAboveCases r (by simp) (fun k => by simp) i
        map_smul' := fun c v => by
          ext i; refine Fin.succAboveCases r (by simp) (fun k => by simp) i }
  have hEq : faceMap r.succ = L := by ext v i; rfl
  rw [hEq, L.hasFDerivAt.fderiv]
  ext i
  refine Fin.succAboveCases r ?_ (fun k => ?_) i
  · simp [L, (r.succAbove_ne j).symm]
  · simp [L, Pi.single_apply, (Fin.succAbove_right_injective (p := r)).eq_iff]

lemma faceMap_zero_fderiv {q : ℕ} (u : Param q) (j : Fin q) :
    fderiv ℝ (faceMap (0 : Fin (q + 2))) u (Pi.single j (1 : ℝ)) =
      Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ) := by
  let L : Param q →L[ℝ] Param (q + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => Fin.cons (α := fun _ => ℝ) (- ∑ k : Fin q, v k) v
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.cases (by simp [Finset.sum_add_distrib]; ring) (fun k => by simp) i
        map_smul' := fun c v => by
          ext i; refine Fin.cases (by simp [← Finset.mul_sum, smul_eq_mul]) (fun k => by simp) i }
  let c0 : Param (q + 1) := Pi.single (0 : Fin (q + 1)) (1 : ℝ)
  have hEq : faceMap (0 : Fin (q + 2)) = fun v => c0 + L v := by
    ext v i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [faceMap_zero, c0, L, sub_eq_add_neg]
    · simp [faceMap_zero, c0, L]
  have hfd : HasFDerivAt (faceMap (0 : Fin (q + 2))) L u := by
    rw [hEq]
    exact L.hasFDerivAt.const_add c0
  rw [hfd.fderiv]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [L, Pi.single_apply]
  · simp [L, Pi.single_apply]

/-- Smoothness and period evaluation on a face of a smooth simplex. -/
lemma isSmoothSimplex_simplexFace {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex (q + 1) E} (hsm : IsSmoothSimplex s) (a : Fin (q + 2)) :
    IsSmoothSimplex (simplexFace s a) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  refine ⟨g ∘ faceMap a, fun r => (hg_sm.comp (faceMap_contDiff a)).of_le (WithTop.coe_le_coe.mpr le_top),
    fun t => ?_⟩
  change g (faceMap a (fun j => t.val j.succ)) = s (_root_.stdSimplex.map a.succAbove t)
  rw [faceMap_bary a t]
  have hspec := Classical.choose_spec hsm
  have hEq : g = Classical.choose hsm := by simp [g, simplexExtension, hsm]
  rw [hEq]
  exact hspec.2 (_root_.stdSimplex.map a.succAbove t)

lemma simplexPeriod_simplexFace {n q : ℕ} (hq : 1 ≤ q)
    (α : AmbientForm (HSpace n) q) {s : Simplex (q + 1) (HSpace n)}
    (hsm : IsSmoothSimplex s) (a : Fin (q + 2)) :
    simplexPeriod α (simplexFace s a) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex q,
        (pullbackForm (simplexExtension s) α) (faceMap a u)
          (fun j => fderiv ℝ (faceMap a) u (Pi.single j (1 : ℝ))) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  have hface_sm : IsSmoothSimplex (simplexFace s a) := isSmoothSimplex_simplexFace hsm a
  let g_a := simplexExtension (simplexFace s a)
  have hga_sm : ContDiff ℝ CInf g_a := simplexExtension_contDiff hface_sm
  have hga_eq : ∀ u ∈ S_wp_hodge_conjecture.stdSimplex q, g_a u = g (faceMap a u) := by
    intro u hu
    have hspec_a := Classical.choose_spec hface_sm
    have hEq_a : g_a = Classical.choose hface_sm := by simp [g_a, simplexExtension, hface_sm]
    have hspec_s := Classical.choose_spec hsm
    have hEq_s : g = Classical.choose hsm := by simp [g, simplexExtension, hsm]
    have hb := hspec_a.2 (affineToBary u hu)
    have harg : (fun j : Fin q => (affineToBary u hu).val j.succ) = u := by
      ext j; simp [affineToBary]
    rw [harg] at hb
    rw [hEq_a, hb]
    change s (_root_.stdSimplex.map a.succAbove (affineToBary u hu)) = g (faceMap a u)
    rw [hEq_s, ← hspec_s.2 (_root_.stdSimplex.map a.succAbove (affineToBary u hu)), ← faceMap_bary a, harg]
  dsimp only [simplexPeriod]
  change (∫ u in S_wp_hodge_conjecture.stdSimplex q, α (g_a u) (fun j => fderiv ℝ g_a u (Pi.single j (1 : ℝ)))) = _
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hq),
    setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hq)]
  refine setIntegral_congr_fun (openSimplex_isOpen q).measurableSet fun u hu => ?_
  have hev : g_a =ᶠ[𝓝 u] g ∘ faceMap a := by
    filter_upwards [(openSimplex_isOpen q).mem_nhds hu] with v hv
    exact hga_eq v (openSimplex_subset_stdSimplex q hv)
  have hg_diff : DifferentiableAt ℝ g (faceMap a u) :=
    hg_sm.contDiffAt.differentiableAt (by simp [CInf])
  have hf_diff : DifferentiableAt ℝ (faceMap a) u :=
    (faceMap_contDiff a).contDiffAt.differentiableAt (by simp [CInf])
  have hfd : fderiv ℝ g_a u = (fderiv ℝ g (faceMap a u)).comp (fderiv ℝ (faceMap a) u) := by
    rw [hev.fderiv_eq]
    exact (hg_diff.hasFDerivAt.comp u hf_diff.hasFDerivAt).fderiv
  rw [hga_eq u (openSimplex_subset_stdSimplex q hu), hfd]
  rfl

/-- Fubini + 1D FTC on `stdSimplex (q + 1)` for a smooth function `F : Param (q + 1) → ℂ`. -/
lemma integral_stdSimplex_partial_deriv {q : ℕ} {W : Set (Param (q + 1))} {F : Param (q + 1) → ℂ}
    (hW : IsOpen W) (hSW : S_wp_hodge_conjecture.stdSimplex (q + 1) ⊆ W) (hF : ContDiffOn ℝ CInf F W)
    (r : Fin (q + 1)) :
    (∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), fderiv ℝ F t (Pi.single r (1 : ℝ))) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex q,
        (F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
         F (r.insertNth (α := fun _ => ℝ) 0 u)) := by
  let e : Param (q + 1) ≃ᵐ ℝ × Param q :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) r
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) r
  have he_symm : MeasurePreserving e.symm volume volume := he.symm
  let f : Param (q + 1) → ℂ := fun t => fderiv ℝ F t (Pi.single r (1 : ℝ))
  have hf_cont : ContinuousOn f (S_wp_hodge_conjecture.stdSimplex (q + 1)) := by
    have hfd : ContinuousOn (fderiv ℝ F) W := (contDiffOn_fderiv_of_contDiffOn hW hF).continuousOn
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single r (1 : ℝ))).continuous.comp_continuousOn (hfd.mono hSW)
  have hf_intOn : IntegrableOn f (S_wp_hodge_conjecture.stdSimplex (q + 1)) volume :=
    hf_cont.integrableOn_compact (isCompact_stdSimplex (q + 1))
  have hpre_eq : ∀ (s : ℝ) (u : Param q),
      e.symm (s, u) ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) ↔
        u ∈ S_wp_hodge_conjecture.stdSimplex q ∧ s ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin q, u j) := by
    intro s u
    have hsymm : e.symm (s, u) = r.insertNth (α := fun _ => ℝ) s u := rfl
    rw [hsymm]
    simp only [S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hnn, hsum⟩
      rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same] at hsum
      have hsum' : s + ∑ j : Fin q, u j ≤ 1 := by simpa using hsum
      have hs0 : 0 ≤ s := by simpa using hnn r
      have hu0 : ∀ j : Fin q, 0 ≤ u j := fun j => by simpa using hnn (r.succAbove j)
      exact ⟨⟨hu0, by linarith⟩, hs0, by linarith⟩
    · rintro ⟨⟨hu0, husum⟩, hs0, hsle⟩
      refine ⟨fun i => Fin.succAboveCases r (by simpa using hs0) (fun j => by simpa using hu0 j) i, ?_⟩
      rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
      have : (∑ j : Fin q, r.insertNth (α := fun _ => ℝ) s u (r.succAbove j)) = ∑ j : Fin q, u j := by
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [this]
      linarith
  have h_emb := he_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f (S_wp_hodge_conjecture.stdSimplex (q + 1))
  rw [← h_emb, ← integral_indicator (e.symm.measurable (measurableSet_stdSimplex (q + 1)))]
  have hint_prod : Integrable ((e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm)) volume := by
    rw [integrable_indicator_iff (e.symm.measurable (measurableSet_stdSimplex (q + 1)))]
    exact (he_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hf_intOn
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ u : Param q,
      (∫ s : ℝ, (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
        (S_wp_hodge_conjecture.stdSimplex q).indicator
          (fun u => F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
                    F (r.insertNth (α := fun _ => ℝ) 0 u)) u := by
    intro u
    by_cases hu : u ∈ S_wp_hodge_conjecture.stdSimplex q
    · rw [Set.indicator_of_mem hu]
      let b : ℝ := 1 - ∑ j : Fin q, u j
      have hb : 0 ≤ b := sub_nonneg.mpr hu.2
      have hind_eq : (fun s : ℝ => (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
          (Set.Icc (0 : ℝ) b).indicator (fun s => f (r.insertNth (α := fun _ => ℝ) s u)) := by
        ext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) b
        · have hm : (s, u) ∈ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := (hpre_eq s u).mpr ⟨hu, hs⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hs]; rfl
        · have hnm : (s, u) ∉ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := fun h => hs ((hpre_eq s u).mp h).2
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hs]
      rw [hind_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb]
      -- Apply 1D FTC to s ↦ F (r.insertNth s u) on [0, b]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt (fun τ : ℝ => F (r.insertNth (α := fun _ => ℝ) τ u))
            (f (r.insertNth (α := fun _ => ℝ) s u)) s := by
        intro s hs
        rw [Set.uIcc_of_le hb] at hs
        have hmem_S : r.insertNth (α := fun _ => ℝ) s u ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) :=
          (hpre_eq s u).mpr ⟨hu, hs⟩
        have hF_at : HasFDerivAt F (fderiv ℝ F (r.insertNth (α := fun _ => ℝ) s u))
            (r.insertNth (α := fun _ => ℝ) s u) :=
          ((hF.contDiffAt (hW.mem_nhds (hSW hmem_S))).differentiableAt (by simp [CInf])).hasFDerivAt
        have hline : HasDerivAt (fun τ : ℝ => r.insertNth (α := fun _ => ℝ) τ u)
            (Pi.single r (1 : ℝ)) s := by
          have hlin_eq : (fun τ : ℝ => r.insertNth (α := fun _ => ℝ) τ u) =
              fun τ => r.insertNth (α := fun _ => ℝ) 0 u + τ • Pi.single r (1 : ℝ) := by
            ext τ i
            refine Fin.succAboveCases r ?_ (fun j => ?_) i
            · simp
            · simp
          rw [hlin_eq]
          simpa using ((hasDerivAt_id s).smul_const (Pi.single r (1 : ℝ))).const_add
            (r.insertNth (α := fun _ => ℝ) 0 u)
        exact hF_at.comp_hasDerivAt s hline
      have hcont_seg : ContinuousOn (fun s : ℝ => f (r.insertNth (α := fun _ => ℝ) s u)) (Set.Icc 0 b) := by
        have hline_c : Continuous (fun s : ℝ => r.insertNth (α := fun _ => ℝ) s u) := by
          rw [continuous_pi_iff]
          intro i
          refine Fin.succAboveCases r ?_ (fun j => ?_) i
          · simp only [Fin.insertNth_apply_same]; exact continuous_id
          · simpa using continuous_const
        exact hf_cont.comp hline_c.continuousOn fun s hs => (hpre_eq s u).mpr ⟨hu, hs⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_seg.intervalIntegrable_of_Icc hb)
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun s : ℝ => (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
          fun _ => 0 := by
        ext s
        have hnm : (s, u) ∉ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := fun h => hu ((hpre_eq s u).mp h).1
        rw [Set.indicator_of_notMem hnm]
      rw [hzero, integral_zero]
  trans (∫ u : Param q, (S_wp_hodge_conjecture.stdSimplex q).indicator
    (fun u => F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
              F (r.insertNth (α := fun _ => ℝ) 0 u)) u)
  · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)
  · rw [integral_indicator (measurableSet_stdSimplex q)]

/-- Coordinate rotation equivalence `rotPerm l : Fin q ≃ Fin q` sending `l ↦ 0`,
`j < l ↦ j + 1`, and `j > l ↦ j`. -/
def rotPerm {q : ℕ} (hq : 1 ≤ q) (l : Fin q) : Fin q ≃ Fin q where
  toFun j :=
    if hlt : j.val < l.val then ⟨j.val + 1, by omega⟩
    else if heq : j.val = l.val then ⟨0, hq⟩
    else j
  invFun k :=
    if h0 : k.val = 0 then l
    else if hle : k.val ≤ l.val then ⟨k.val - 1, by omega⟩
    else k
  left_inv j := by
    ext
    dsimp only
    by_cases hlt : j.val < l.val
    · have h1 : ¬ (j.val + 1 = 0) := by omega
      have h2 : j.val + 1 ≤ l.val := by omega
      simp only [dif_pos hlt, dif_neg h1, dif_pos h2]
      omega
    · by_cases heq : j.val = l.val
      · simp only [dif_neg hlt, dif_pos heq, dite_true]
        omega
      · have h1 : ¬ (j.val = 0) := by omega
        have h2 : ¬ (j.val ≤ l.val) := by omega
        simp only [dif_neg hlt, dif_neg heq, dif_neg h1, dif_neg h2]
  right_inv k := by
    ext
    dsimp only
    by_cases h0 : k.val = 0
    · have h1 : ¬ (l.val < l.val) := by omega
      simp only [dif_pos h0, dif_neg h1, dite_true]
      omega
    · by_cases hle : k.val ≤ l.val
      · have h1 : k.val - 1 < l.val := by omega
        simp only [dif_neg h0, dif_pos hle, dif_pos h1]
        omega
      · have h1 : ¬ (k.val < l.val) := by omega
        have h2 : ¬ (k.val = l.val) := by omega
        simp only [dif_neg h0, dif_neg hle, dif_neg h1, dif_neg h2]

/-- Measure-preserving affine bijection `stdSimplex q → stdSimplex q` relating the slanted face
`r.insertNth (1 - ∑ u) u` to `faceMap 0 v`. -/
lemma integral_stdSimplex_slanted_face {q : ℕ} (hq : 1 ≤ q)
    (F : Param (q + 1) → ℂ) (r : Fin (q + 1)) :
    (∫ u in S_wp_hodge_conjecture.stdSimplex q, F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u)) =
      ∫ v in S_wp_hodge_conjecture.stdSimplex q, F (faceMap (0 : Fin (q + 2)) v) := by
  refine Fin.cases ?_ (fun l => ?_) r
  · refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
    congr 1
    ext i
    refine Fin.cases (by simp [faceMap_zero]) (fun j => by simp [faceMap_zero]) i
  · let z0 : Fin q := ⟨0, hq⟩
    let L0 : Param q →ₗ[ℝ] Param q :=
      { toFun := fun u => Function.update u z0 (- ∑ i : Fin q, u i)
        map_add' := fun u v => by
          ext j
          by_cases hj : j = z0
          · subst hj; simp [Finset.sum_add_distrib]; ring
          · simp [hj]
        map_smul' := fun c u => by
          ext j
          by_cases hj : j = z0
          · subst hj; simp [← Finset.mul_sum, smul_eq_mul]
          · simp [hj] }
    have hL0_inv : L0.comp L0 = LinearMap.id := by
      apply LinearMap.ext
      intro u
      ext j
      by_cases hj : j = z0
      · subst hj
        simp only [LinearMap.comp_apply, LinearMap.id_apply, L0, LinearMap.coe_mk, AddHom.coe_mk,
          Function.update_self]
        have hsum : (∑ i : Fin q, Function.update u z0 (-∑ k : Fin q, u k) i) = - u z0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Function.update_self]
          have herase : (∑ i ∈ Finset.univ.erase z0, Function.update u z0 (-∑ k : Fin q, u k) i) =
              ∑ i ∈ Finset.univ.erase z0, u i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [herase]
          have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z0)
          linarith
        rw [hsum, neg_neg]
      · simp [L0, hj]
    have hdet_sq : (LinearMap.det L0) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hL0_inv, LinearMap.det_id]
    have hdet_abs : |LinearMap.det L0| = 1 := by
      rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
      · simp [h1]
      · simp [hm1]
    let eL0 : Param q ≃L[ℝ] Param q :=
      (LinearEquiv.ofLinearMap L0 L0 hL0_inv hL0_inv).toContinuousLinearEquiv
    have heL0_mp : MeasurePreserving eL0 volume volume := by
      have h1 : Measure.map eL0 volume = volume := by
        ext s hs
        rw [Measure.map_apply eL0.continuous.measurable hs]
        have hpre := MeasureTheory.Measure.addHaar_preimage_linearMap volume
          (f := L0) (by rw [← abs_pos, hdet_abs]; norm_num) s
        simpa [eL0, hdet_abs] using hpre
      exact ⟨eL0.continuous.measurable, h1⟩
    let c0 : Param q := Pi.single z0 (1 : ℝ)
    let invZero : Param q ≃ᵐ Param q :=
      eL0.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight c0)
    have hinvZero_mp : MeasurePreserving invZero volume volume :=
      (MeasureTheory.measurePreserving_add_right volume c0).comp heL0_mp
    let σ := rotPerm hq l
    let permEq : Param q ≃ᵐ Param q :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin q => ℝ) σ.symm
    have hperm_mp : MeasurePreserving permEq volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin q => ℝ) σ.symm
    let τ : Param q ≃ᵐ Param q := invZero.trans permEq
    have hτ_mp : MeasurePreserving τ volume volume := hperm_mp.comp hinvZero_mp
    have hinvZero_apply : ∀ (u : Param q) (k : Fin q),
        invZero u k = if k = z0 then 1 - ∑ i : Fin q, u i else u k := by
      intro u k
      change (L0 u + c0) k = _
      by_cases hk : k = z0
      · subst hk; simp [L0, c0, sub_eq_add_neg, add_comm]
      · simp [L0, c0, hk]
    have hτ_apply : ∀ (u : Param q) (j : Fin q), τ u j = invZero u (σ j) := by
      intro u j
      change (Equiv.piCongrLeft (fun _ : Fin q => ℝ) σ.symm (invZero u)) j = _
      simp [Equiv.piCongrLeft_apply, σ]
    have hinvZero_sum : ∀ u : Param q, ∑ k : Fin q, invZero u k = 1 - u z0 := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hinvZero_apply, if_pos rfl]
      have herase : (∑ k ∈ Finset.univ.erase z0, invZero u k) = ∑ k ∈ Finset.univ.erase z0, u k :=
        Finset.sum_congr rfl fun k hk => by rw [hinvZero_apply, if_neg (Finset.ne_of_mem_erase hk)]
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z0)
      linarith
    have hτ_sum : ∀ u : Param q, ∑ j : Fin q, τ u j = 1 - u z0 := by
      intro u
      simp_rw [hτ_apply]
      rw [Equiv.sum_comp σ (invZero u), hinvZero_sum]
    have hτ_pre : τ ⁻¹' S_wp_hodge_conjecture.stdSimplex q = S_wp_hodge_conjecture.stdSimplex q := by
      ext u
      simp only [Set.mem_preimage, S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, hτ_sum]
      constructor
      · rintro ⟨hnn, hsum⟩
        have huz0 : 0 ≤ u z0 := by linarith
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = z0
          · subst hk; exact huz0
          · have h1 := hnn (σ.symm k)
            rw [hτ_apply, Equiv.apply_symm_apply, hinvZero_apply, if_neg hk] at h1
            exact h1
        · have h1 := hnn (σ.symm z0)
          rw [hτ_apply, Equiv.apply_symm_apply, hinvZero_apply, if_pos rfl] at h1
          linarith
      · rintro ⟨hnn, hsum⟩
        refine ⟨fun j => ?_, by linarith [hnn z0]⟩
        rw [hτ_apply, hinvZero_apply]
        split_ifs
        · linarith
        · exact hnn _
    have hτ_face : ∀ u : Param q,
        faceMap (0 : Fin (q + 2)) (τ u) = l.succ.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u := by
      intro u
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [faceMap_zero, Fin.cons_zero, hτ_sum]
        have h0eq : (0 : Fin (q + 1)) = l.succ.succAbove z0 := by
          ext; simp [z0, Fin.succAbove]
        rw [h0eq, Fin.insertNth_apply_succAbove]
        ring
      · rw [faceMap_zero, Fin.cons_succ, hτ_apply, hinvZero_apply]
        by_cases hlt : j.val < l.val
        · have hσ : σ j = ⟨j.val + 1, by omega⟩ := by
            dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_pos hlt]
          have hne : σ j ≠ z0 := by rw [hσ]; intro h; have := congrArg Fin.val h; simp [z0] at this
          rw [if_neg hne, hσ]
          have hjs : j.succ = l.succ.succAbove ⟨j.val + 1, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact Fin.lt_def.mpr (by dsimp; omega)
          rw [hjs, Fin.insertNth_apply_succAbove]
        · by_cases heq : j.val = l.val
          · have hjl : j = l := Fin.ext heq
            subst hjl
            have hσ : σ j = z0 := by
              dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_neg hlt, dif_pos rfl]
            rw [if_pos hσ, Fin.insertNth_apply_same]
          · have hσ : σ j = j := by
              dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_neg hlt, dif_neg heq]
            have hne : σ j ≠ z0 := by
              rw [hσ]; intro h; have := congrArg Fin.val h; simp [z0] at this; omega
            rw [if_neg hne, hσ]
            have hjs : j.succ = l.succ.succAbove j := by
              rw [Fin.succAbove_of_le_castSucc]
              exact Fin.le_def.mpr (by dsimp; omega)
            rw [hjs, Fin.insertNth_apply_succAbove]
    have hcomp := hτ_mp.setIntegral_preimage_emb τ.measurableEmbedding
      (fun v => F (faceMap (0 : Fin (q + 2)) v)) (S_wp_hodge_conjecture.stdSimplex q)
    rw [hτ_pre] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
    rw [hτ_face u]

/-- Moving an inserted argument from position `l` to position `0` multiplies an alternating map by `(-1)^l`. -/
lemma alternating_insertNth_eq_cons {q' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin (q' + 1)]→L[ℝ] ℂ) (l : Fin (q' + 1)) (x : E) (w : Fin q' → E) :
    A (l.insertNth (α := fun _ => E) x w) = ((-1 : ℤ) ^ l.val) • A (Fin.cons (α := fun _ => E) x w) := by
  classical
  induction hl : l.val generalizing l with
  | zero =>
    have hl0 : l = 0 := Fin.ext hl
    subst hl0
    simp only [pow_zero, one_smul]
    congr 1; funext i; refine Fin.cases (by simp) (fun j => by simp) i
  | succ k ih =>
    let l' : Fin (q' + 1) := ⟨k, by omega⟩
    let j0 : Fin q' := ⟨k, by omega⟩
    have hl_ne : l' ≠ l := by intro h; have := congrArg Fin.val h; dsimp [l'] at this; omega
    have hcomp : (l.insertNth (α := fun _ => E) x w) ∘ Equiv.swap l' l =
        l'.insertNth (α := fun _ => E) x w := by
      funext i
      simp only [Function.comp_apply]
      by_cases hi1 : i = l'
      · rw [hi1, Equiv.swap_apply_left, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · by_cases hi2 : i = l
        · rw [hi2, Equiv.swap_apply_right]
          have h1 : l' = l.succAbove j0 := by
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact Fin.lt_def.mpr (by dsimp [l', j0]; omega)
          have h2 : l = l'.succAbove j0 := by
            rw [Fin.succAbove_of_le_castSucc]
            · ext; dsimp [j0]; omega
            · exact Fin.le_def.mpr (by dsimp [l', j0]; omega)
          conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
          conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          by_cases hlt : i.val < k
          · let m : Fin q' := ⟨i.val, by omega⟩
            have h1 : i = l.succAbove m := by
              rw [Fin.succAbove_of_castSucc_lt]
              · ext; rfl
              · exact Fin.lt_def.mpr (by dsimp [m]; omega)
            have h2 : i = l'.succAbove m := by
              rw [Fin.succAbove_of_castSucc_lt]
              · ext; rfl
              · exact Fin.lt_def.mpr (by dsimp [l', m]; omega)
            conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
          · have hgt : k + 1 < i.val := by
              have hne1 : i.val ≠ k := fun h => hi1 (Fin.ext h)
              have hne2 : i.val ≠ k + 1 := fun h => hi2 (Fin.ext (by omega))
              omega
            let m : Fin q' := ⟨i.val - 1, by omega⟩
            have h1 : i = l.succAbove m := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; dsimp [m]; omega
              · exact Fin.le_def.mpr (by dsimp [m]; omega)
            have h2 : i = l'.succAbove m := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; dsimp [m]; omega
              · exact Fin.le_def.mpr (by dsimp [l', m]; omega)
            conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
    have hsw := A.toAlternatingMap.map_swap (l.insertNth (α := fun _ => E) x w) hl_ne
    rw [hcomp] at hsw
    have hneg : A (l.insertNth (α := fun _ => E) x w) = - A (l'.insertNth (α := fun _ => E) x w) := by
      have := congrArg Neg.neg hsw
      simpa using this.symm
    rw [hneg, ih l' rfl, pow_succ, mul_neg_one, neg_smul]

/-- Alternating expansion for the slanted face `0`:
`A (e_1 - e_0, ..., e_q - e_0) = ∑ r : Fin (q + 1), (-1)^r • A (r.removeNth e)`. -/
lemma alternating_face0_expand {q : ℕ} (A : Param (q + 1) [⋀^Fin q]→L[ℝ] ℂ) :
    A (fun j : Fin q => Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ)) =
      ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) •
        A (r.removeNth (fun i : Fin (q + 1) => (Pi.single i (1 : ℝ) : Param (q + 1)))) := by
  classical
  cases q with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1; funext j; exact Fin.elim0 j
  | succ q' =>
    let e : Fin (q' + 2) → Param (q' + 2) := fun i => Pi.single i (1 : ℝ)
    have hsub : (fun j : Fin (q' + 1) => e j.succ - e 0) =
        (fun _ : Fin (q' + 1) => - e 0) + (fun j : Fin (q' + 1) => e j.succ) := by
      ext j k; simp [sub_eq_add_neg, add_comm]
    change A.toMultilinearMap (fun j : Fin (q' + 1) => e j.succ - e 0) = _
    rw [hsub]
    have hexp := A.toMultilinearMap.map_add_univ (fun _ : Fin (q' + 1) => - e 0) (fun j : Fin (q' + 1) => e j.succ)
    rw [hexp]
    have hzero_ge2 : ∀ S : Finset (Fin (q' + 1)), 2 ≤ S.card →
        A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ) = 0 := by
      intro S hS
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact A.map_eq_zero_of_eq _ (by simp [hj₁, hj₂]) hne
    let T : Finset (Finset (Fin (q' + 1))) :=
      insert ∅ (Finset.univ.image fun l : Fin (q' + 1) => ({l} : Finset (Fin (q' + 1))))
    have hsum_T : (∑ S : Finset (Fin (q' + 1)), A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ)) =
        ∑ S ∈ T, A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun S _ hSnot => ?_
      apply hzero_ge2 S
      by_contra hlt
      have hle1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0] at hSnot
        exact hSnot (Finset.mem_insert_self ∅ _)
      · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
        exact hSnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
    change (∑ S : Finset (Fin (q' + 1)), A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ)) = _
    rw [hsum_T]
    have hnot_mem : (∅ : Finset (Fin (q' + 1))) ∉
        Finset.univ.image (fun l : Fin (q' + 1) => ({l} : Finset (Fin (q' + 1)))) := by
      simp
    rw [Finset.sum_insert hnot_mem, Finset.sum_image (by
      intro l₁ _ l₂ _ h; exact Finset.singleton_injective h)]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp; rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hupd : (fun j : Fin (q' + 1) => if j ∈ ({l} : Finset (Fin (q' + 1))) then - e 0 else e j.succ) =
          Function.update (fun j : Fin (q' + 1) => e j.succ) l (- e 0) := by
        ext j k; by_cases hj : j = l <;> simp [hj]
      rw [hupd]
      change A.toAlternatingMap (Function.update (fun j : Fin (q' + 1) => e j.succ) l (- e 0)) = _
      rw [A.toAlternatingMap.map_update_neg]
      have hins : Function.update (fun j : Fin (q' + 1) => e j.succ) l (e 0) =
          l.insertNth (α := fun _ => Param (q' + 2)) (e 0) (l.removeNth (fun j : Fin (q' + 1) => e j.succ)) := by
        ext j k
        refine Fin.succAboveCases l ?_ (fun m => ?_) j
        · simp
        · simp [Fin.removeNth]
      rw [hins]
      have hmap := alternating_insertNth_eq_cons A l (e 0) (l.removeNth (fun j : Fin (q' + 1) => e j.succ))
      have hrem : Fin.cons (α := fun _ => Param (q' + 2)) (e 0)
          (l.removeNth (fun j : Fin (q' + 1) => e j.succ)) = l.succ.removeNth e := by
        funext j
        refine Fin.cases ?_ (fun m => ?_) j
        · change e 0 = e (l.succ.succAbove 0)
          rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.castSucc_zero]; exact Fin.succ_pos l)]; rfl
        · simp [Fin.removeNth, Fin.succ_succAbove_succ]
      change -(A (l.insertNth (α := fun _ => Param (q' + 2)) (e 0) (l.removeNth fun j => e j.succ))) = _
      rw [hmap, hrem, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- Stokes' Theorem on a smooth `(q + 1)`-simplex (`q ≥ 1`) inside an open set `U₀`. -/
lemma stokes_simplex {n q : ℕ} (hq : 1 ≤ q) {U₀ : TopologicalSpace.Opens (HSpace n)}
    {α : AmbientForm (HSpace n) q} (hα : ContDiffOn ℝ CInf α U₀)
    {s : Simplex (q + 1) (HSpace n)} (hsU : ∀ t, s t ∈ (U₀ : Set (HSpace n)))
    (hsm : IsSmoothSimplex s) :
    simplexPeriod (extDeriv α) s =
      ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  let W : Set (Param (q + 1)) := g ⁻¹' U₀
  have hW_open : IsOpen W := U₀.isOpen.preimage hg_sm.continuous
  have hSW : S_wp_hodge_conjecture.stdSimplex (q + 1) ⊆ W := fun u hu =>
    simplexExtension_mem_of_chainIn hsU hsm hu
  let β : AmbientForm (Param (q + 1)) q := pullbackForm g α
  have hβ_sm : ContDiffOn ℝ CInf β W :=
    contDiffOn_pullbackForm hW_open hg_sm.contDiffOn (fun _ hu => hu) hα
  let e : Fin (q + 1) → Param (q + 1) := fun i => Pi.single i (1 : ℝ)
  -- On W, (extDeriv α) (g t) (Dg t ∘ e) = extDeriv β t e
  have hpb_ext : ∀ t ∈ W,
      (extDeriv α) (g t) (fun i => fderiv ℝ g t (e i)) = extDeriv β t e := by
    intro t ht
    have hα_diff : DifferentiableAt ℝ α (g t) :=
      (hα.contDiffAt (U₀.isOpen.mem_nhds ht)).differentiableAt (by simp [CInf])
    have hpb := extDeriv_pullback (r := CInf) hα_diff hg_sm.contDiffAt minSmoothness_two_le_CInf
    change ((extDeriv α (g t)).compContinuousLinearMap (fderiv ℝ g t)) e =
      (extDeriv (fun x => (α (g x)).compContinuousLinearMap (fderiv ℝ g x)) t) e
    rw [hpb]
  let F : Fin (q + 1) → Param (q + 1) → ℂ := fun r t => β t (r.removeNth e)
  have hF_sm : ∀ r : Fin (q + 1), ContDiffOn ℝ CInf (F r) W := fun r =>
    (ContinuousAlternatingMap.apply ℝ (Param (q + 1)) ℂ (r.removeNth e)).contDiff.comp_contDiffOn hβ_sm
  have hF_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun t => ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) (S_wp_hodge_conjecture.stdSimplex (q + 1)) volume := by
    intro r
    have hfd_c : ContinuousOn (fderiv ℝ (F r)) W := (contDiffOn_fderiv_of_contDiffOn hW_open (hF_sm r)).continuousOn
    have hc : ContinuousOn (fun t => ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) (S_wp_hodge_conjecture.stdSimplex (q + 1)) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e r)).continuous.comp_continuousOn (hfd_c.mono hSW)).const_smul _
    exact hc.integrableOn_compact (isCompact_stdSimplex (q + 1))
  have hFace_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (faceMap (0 : Fin (q + 2)) u)) (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hc : ContinuousOn (fun u => F r (faceMap (0 : Fin (q + 2)) u)) (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp (faceMap_contDiff 0).continuous.continuousOn
        fun u hu => hSW (faceMap_mapsTo 0 hu)
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  have hFace_int' : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u))
        (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hmap_c : Continuous (fun u : Param q => r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.succAboveCases r ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)
      · simpa using continuous_apply j
    have hc : ContinuousOn (fun u => F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u))
        (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp hmap_c.continuousOn fun u hu => by
        apply hSW
        refine ⟨fun i => Fin.succAboveCases r (by simpa using sub_nonneg.mpr hu.2)
          (fun j => by simpa using hu.1 j) i, ?_⟩
        rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
        have : (∑ j : Fin q, r.insertNth (α := fun _ => ℝ) (1 - ∑ j, u j) u (r.succAbove j)) =
            ∑ j : Fin q, u j := Finset.sum_congr rfl fun j _ => by simp
        rw [this]; linarith
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  have hFace0_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (r.insertNth (α := fun _ => ℝ) 0 u)) (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hc : ContinuousOn (fun u => F r (faceMap r.succ u)) (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp (faceMap_contDiff r.succ).continuous.continuousOn
        fun u hu => hSW (faceMap_mapsTo r.succ hu)
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  -- Main calculation
  calc
    simplexPeriod (extDeriv α) s
      = ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), extDeriv β t e := by
          dsimp only [simplexPeriod]
          refine setIntegral_congr_fun (measurableSet_stdSimplex (q + 1)) fun t ht => ?_
          exact hpb_ext t (hSW ht)
    _ = ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r) := by
          refine setIntegral_congr_fun (measurableSet_stdSimplex (q + 1)) fun t ht => ?_
          have hβ_diff : DifferentiableAt ℝ β t :=
            (hβ_sm.contDiffAt (hW_open.mem_nhds (hSW ht))).differentiableAt (by simp [CInf])
          exact extDeriv_apply hβ_diff e
    _ = ∑ r : Fin (q + 1), ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r) := by
          exact integral_finsetSum Finset.univ fun r _ => hF_int r
    _ = ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q,
            (F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
             F r (r.insertNth (α := fun _ => ℝ) 0 u)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsm : (∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) =
              ((-1 : ℂ) ^ r.val) * ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), fderiv ℝ (F r) t (e r) := by
            simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact integral_const_mul _ _
          rw [hsm, integral_stdSimplex_partial_deriv hW_open hSW (hF_sm r) r]
    _ = (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q, F r (faceMap (0 : Fin (q + 2)) u)) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ (r.val + 1)) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q, F r (faceMap r.succ u)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [integral_sub (hFace_int' r) (hFace0_int r), integral_stdSimplex_slanted_face hq (F r) r]
          simp_rw [← faceMap_succ]
          rw [pow_succ]
          ring
    _ = (∫ u in S_wp_hodge_conjecture.stdSimplex q, ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) • F r (faceMap (0 : Fin (q + 2)) u)) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.succ.val) * simplexPeriod α (simplexFace s r.succ)) := by
          congr 1
          · rw [integral_finsetSum Finset.univ fun r _ => by
              have h1 := (hFace_int r).const_mul ((-1 : ℂ) ^ r.val)
              simpa [zsmul_eq_mul] using h1]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact (integral_const_mul _ _).symm
          · refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [simplexPeriod_simplexFace hq α hsm r.succ]
            refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
            dsimp only [F, β]
            congr 1
            funext j
            rw [faceMap_succ_fderiv r u j]
            rfl
    _ = ((-1 : ℂ) ^ (0 : Fin (q + 2)).val) * simplexPeriod α (simplexFace s 0) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.succ.val) * simplexPeriod α (simplexFace s r.succ)) := by
          congr 1
          rw [Fin.val_zero, pow_zero, one_mul, simplexPeriod_simplexFace hq α hsm 0]
          refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
          have harg : (fun j : Fin q => fderiv ℝ (faceMap (0 : Fin (q + 2))) u (Pi.single j (1 : ℝ))) =
              fun j : Fin q => Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ) := by
            funext j; exact faceMap_zero_fderiv u j
          rw [harg]
          exact (alternating_face0_expand (β (faceMap 0 u))).symm
    _ = ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
          exact (Fin.sum_univ_succ (fun a : Fin (q + 2) => ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a))).symm

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter
open scoped BigOperators
noncomputable section

/-- Trace any simplex surviving cancellation to one input simplex and a
tuple of vertices of the subdivided parameter simplex. -/
lemma trace_simplex {E : Type} [TopologicalSpace E] {j : ℕ} (r : ℕ) (a : Chain j E)
    (σ : Simplex j E) (hσ : (subdivChain j)^[r] a σ ≠ 0) :
    ∃ s ∈ a.support, ∃ w : Fin (j+1) → BarySimplex j,
      σ = s.comp (affSimplex w) ∧
      ∀ p q : Fin (j+1), dist (w p) (w q) ≤ ((j : ℝ) / (j+1)) ^ r := by
  classical
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    clear hσ
    induction r with
    | zero => exact (OMA.R_wp_hodge_conjecture_R1_H3_R3.atom_decomp a).symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun s _ => by
        rw [map_smul, Function.iterate_succ_apply']
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0
    exact hsne (by simp [h0])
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
  refine ⟨s,hs,w,?_,subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem)⟩
  by_contra hne
  exact hwne (Finsupp.single_eq_of_ne hne)

lemma mesh {E : Type} [MetricSpace E] {j : ℕ} (a : Chain j E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ σ, (subdivChain j)^[r] a σ ≠ 0 →
      ∀ x y, dist (σ x) (σ y) < δ := by
  have : CompactSpace (BarySimplex j) := isCompact_univ_iff.mp (isCompact_barySimplex j)
  let c := (j : ℝ) / (j+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c < 1 := by
    unfold c
    rw [div_lt_one (by positivity)]
    linarith
  have hall : ∀ᶠ r : ℕ in atTop, ∀ s ∈ a.support, ∀ u v : BarySimplex j,
      dist u v ≤ c ^ r → dist (s u) (s v) < δ := by
    rw [Filter.eventually_all_finset]
    intro s _
    obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous s.continuous) δ hδ
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').eventually
      (gt_mem_nhds hε)] with r hr u v huv
    exact he (lt_of_le_of_lt huv hr)
  filter_upwards [hall] with r hr σ hσ x y
  obtain ⟨s,hs,w,rfl,hw⟩ := trace_simplex r a σ hσ
  exact hr s hs _ _ (dist_affSimplex_le (pow_nonneg hc r) w hw x y)

lemma vertices_net {n j : ℕ} {X : Set (HSpace n)} (hc : IsCompact X)
    {a : Chain j (HSpace n)} (ha : ChainIn X a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) ∧
      (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) ∧
      ∀ s, a s ≠ 0 → ∀ i, s (_root_.stdSimplex.vertex i) ∈ S := by
  classical
  obtain ⟨T,hTX,hT,hcover⟩ := finite_cover_balls_of_compact hc hδ
  let verts : Simplex j (HSpace n) → Finset (HSpace n) :=
    fun s => Finset.univ.image (fun i : Fin (j+1) => s (_root_.stdSimplex.vertex i))
  refine ⟨hT.toFinset ∪ a.support.biUnion verts,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hTX (hT.mem_toFinset.mp hx)
    · obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ha s (Finsupp.mem_support_iff.mp hs) _
  · intro x hx
    obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨y,Finset.mem_union_left _ (hT.mem_toFinset.mpr hy),Metric.mem_ball.mp hd⟩
  · intro s hs i
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s,Finsupp.mem_support_iff.mpr hs,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators
noncomputable section

/-! An affine parametrization factors through a Euclidean space of the
dimension of the original simplex. This also applies to the one-higher
dimensional simplices in the chain homotopy. -/

def reparam {p q : ℕ} (v : Fin (p+1) → BarySimplex q) (t : Param p) : Param q :=
  fun j => (1 - ∑ i, t i) * (v 0).val j.succ + ∑ i, t i * (v i.succ).val j.succ

lemma reparam_smooth {p q : ℕ} (v : Fin (p+1) → BarySimplex q) :
    ContDiff ℝ CInf (reparam v) := by
  rw [contDiff_pi]
  intro j
  have h (i : Fin p) : ContDiff ℝ CInf (fun t : Param p => t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).mul contDiff_const).add
    (ContDiff.sum fun i _ => (h i).mul contDiff_const)

lemma reparam_bary {p q : ℕ} (v : Fin (p+1) → BarySimplex q) (x : BarySimplex p) :
    reparam v (fun i => x.val i.succ) = fun j => (affSimplex v x).val j.succ := by
  have hx := x.property.2
  rw [Fin.sum_univ_succ] at hx
  funext j
  rw [affSimplex_apply,Fin.sum_univ_succ]
  simp only [reparam,← hx,add_sub_cancel_right]

lemma affine_smooth {p q n : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (p+1) → BarySimplex q) : IsSmoothSimplex (s.comp (affSimplex v)) := by
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨g ∘ reparam v,fun r => (hg r).comp (contDiff_infty.mp (reparam_smooth v) r),?_⟩
  intro t
  rw [Function.comp_apply,reparam_bary]
  exact he _

/-- A simplex in the homotopy has zero period against every form of its
dimension. Only the interior of the standard simplex affects the integral. -/
lemma thin {q n : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (q+2) → BarySimplex q) (β : AmbientForm (HSpace n) (q+1)) :
    simplexPeriod β (s.comp (affSimplex v)) = 0 := by
  let σ := s.comp (affSimplex v)
  have hσ : IsSmoothSimplex σ := affine_smooth hs v
  obtain ⟨g,hg,he⟩ := hs
  have agree : ∀ u ∈ S_wp_hodge_conjecture.stdSimplex (q+1),
      simplexExtension σ u = (g ∘ reparam v) u := by
    intro u hu
    let t := affineToBary u hu
    have hc := (Classical.choose_spec hσ).2 t
    have hu' : (fun j : Fin (q+1) => t.val j.succ) = u := by
      ext j
      simp [t,affineToBary]
    have ha : (g ∘ reparam v) (fun j => t.val j.succ) = σ t := by
      rw [Function.comp_apply,reparam_bary]
      exact he _
    rw [hu'] at hc ha
    rw [show simplexExtension σ = Classical.choose hσ by simp [simplexExtension,hσ],hc,ha]
  unfold simplexPeriod
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex (Nat.succ_pos q))]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have hev : simplexExtension σ =ᶠ[𝓝 u] g ∘ reparam v := by
    filter_upwards [(openSimplex_isOpen _).mem_nhds hu] with t ht
    exact agree t (openSimplex_subset_stdSimplex _ ht)
  have hdg : DifferentiableAt ℝ g (reparam v u) :=
    (hg 1).contDiffAt.differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (reparam v) u :=
    (reparam_smooth v).contDiffAt.differentiableAt (by simp [CInf])
  have hder : fderiv ℝ (simplexExtension σ) u =
      (fderiv ℝ g (reparam v u)).comp (fderiv ℝ (reparam v) u) := by
    rw [hev.fderiv_eq]
    exact (hdg.hasFDerivAt.comp u hdr.hasFDerivAt).fderiv
  let A := (β (simplexExtension σ u)).compContinuousLinearMap (fderiv ℝ g (reparam v u))
  let w : Fin (q+1) → Param q := fun j => fderiv ℝ (reparam v) u (Pi.single j (1 : ℝ))
  have hd : ¬ LinearIndependent ℝ w := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp [Param] at hle
  change β (simplexExtension σ u)
    (fun j => fderiv ℝ (simplexExtension σ) u (Pi.single j (1 : ℝ))) = 0
  rw [hder]
  exact A.toAlternatingMap.map_linearDependent w hd

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1_H3_R3 (on_eq projective_compact)
open scoped BigOperators
noncomputable section

lemma smooth_iter {n q : ℕ} {c : Chain q (HSpace n)} (hc : IsSmoothChain c) (r : ℕ) :
    IsSmoothChain ((subdivChain q)^[r] c) := by
  intro σ hσ
  obtain ⟨s,hs,w,rfl,_⟩ := trace_simplex r c σ hσ
  exact affine_smooth (hc s (Finsupp.mem_support_iff.mp hs)) w

/-- Stokes on a simplex factored through a lower-dimensional simplex.
Closedness is unnecessary. -/
lemma thin_boundary {q n : ℕ} (hq : 1 ≤ q) {s : Simplex q (HSpace n)}
    (hs : IsSmoothSimplex s) (v : Fin (q+2) → BarySimplex q)
    {ω : AmbientForm (HSpace n) q} (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    Finsupp.linearCombination ℚ (simplexPeriod ω)
      (boundary q (Finsupp.single (s.comp (affSimplex v)) 1)) = 0 := by
  have he := stokes_simplex (n := n) (q := q) hq
    (U₀ := ⊤) (α := ω) (contDiff_infty.mpr hω).contDiffOn
    (fun _ => Set.mem_univ _) (affine_smooth hs v)
  rw [thin hs v] at he
  rw [boundary_single,one_smul,map_sum]
  simpa only [Finsupp.linearCombination_single,Rat.smul_def,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one] using he.symm

lemma period_step {q n : ℕ} (hq : 1 ≤ q) {c : Chain q (HSpace n)}
    (hc : IsSmoothChain c) (hz : IsCycle c) {ω : AmbientForm (HSpace n) q}
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    period ω (subdivChain q c) = period ω c := by
  let P := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have hP (u : Chain q (HSpace n)) : P u = period ω u := by
    simp only [P,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have h : ((P.comp (boundary q)).comp (homotopChain q)) c = 0 := by
    apply on_eq _ (0 : Chain q (HSpace n) →ₗ[ℚ] ℂ) c
    intro s hs
    change P (boundary q (homotopChain q (Finsupp.single s 1))) = 0
    rw [homotopChain_single,one_smul]
    suffices ∀ a : AffChain (q+1) q, P (boundary q (pushChain s (evalAff a))) = 0 from
      this _
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,zero_add]
    | single v b =>
      rw [evalAff_single,pushChain_single]
      have he : Finsupp.single (s.comp (affSimplex v)) b =
          b • Finsupp.single (s.comp (affSimplex v)) (1 : ℚ) := by simp
      rw [he,map_smul,map_smul,show P (boundary q
        (Finsupp.single (s.comp (affSimplex v)) 1)) = 0 from
        thin_boundary hq (hc s hs) v hω,smul_zero]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,boundary_homotopChain_of_isCycle hz,
    map_sub,hP,hP,sub_eq_zero] at h
  exact h.symm

lemma period_iter {q n : ℕ} (hq : 1 ≤ q) {c : Chain q (HSpace n)}
    (hc : IsSmoothChain c) (hz : IsCycle c) (r : ℕ) {ω : AmbientForm (HSpace n) q}
    (hω : ∀ i : ℕ, ContDiff ℝ i ω) :
    period ω ((subdivChain q)^[r] c) = period ω c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',period_step hq (smooth_iter hc r)
      (isCycle_subdivIter r hz) hω,ih]

end
end OMA.FineHodge

open OMA.FineHodge OMA.S_wp_hodge_conjecture

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R3.H1 := by
  intro n d X hX k c hc hs hz δ hδ
  obtain ⟨r,hr⟩ := (mesh c hδ).exists
  have hu := chainIn_subdivIter r hc
  refine ⟨(subdivChain (2*k))^[r] c,hu,smooth_iter hs r,isCycle_subdivIter r hz,
    exists_homotopy_subdivIter r hc hz,?_,hr,
    vertices_net (OMA.R_wp_hodge_conjecture_R1_H3_R3.projective_compact hX.1) hu hδ⟩
  intro η hη
  by_cases hk : k = 0
  · subst k
    exact (not_offDiagonalTest_zero hη).elim
  · exact period_iter (by omega : 1 ≤ 2*k) hs hz r hη.1
