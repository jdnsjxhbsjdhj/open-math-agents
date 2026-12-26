import OMAReductions.R_wp_hodge_conjecture_R1_H3_R3
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Basic

-- Step wp-hodge-conjecture.R1.H3.R3.H2
-- Credit: @jangsa
/-
Relative cochains on projective algebraic pairs

1. The comparison uses a neighborhood retraction of each of X and Y.
   Extend the functional to a neighborhood of X by pushforward. A prism
   shows that the extension vanishes on cycles near Y. Subtract a
   coboundary to make it vanish on chains there. Apply the result to
   affine simplices, and a second prism to compare fine cycles with
   their affine straightenings. The formula forces vanishing on distant
   tuples starting near Y as well. There are no smoothness assumptions.
2. To obtain the retractions even in the presence of singularities,
   prove a one-variable real projection theorem by sign elimination.
   This gives monotone selections of least-gradient points near a
   compact zero set of a nonnegative polynomial.
3. Bound the length of a discrete gradient descent by the variation
   of such a selection. A local secant estimate works even across
   jumps of the selector. This gives continuity of the limiting map.
4. Express the projective set by polynomial equations on complex
   matrix columns and a unit-sphere equation in real coordinates.

The affine simplex and cone calculations adapt @scipher888's PR 366223
(OMA file proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean at
0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91, Apache 2.0).
The parent reduction, @William7743's PR 326724, supplies projective
compactness, equivariance and chain identities. The variation argument
is inspired by K. Kurdyka, On gradients of functions definable in
o-minimal structures, Ann. Inst. Fourier 48 (1998), Thm. 1,
https://doi.org/10.5802/aif.1638.
-/

/-! The affine simplex and cone calculation adapt @scipher888's
subdivision source, PR 366223, Apache 2.0. -/
namespace OMA.PairHodge
open OMA.S_wp_hodge_conjecture
noncomputable section

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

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

end
end OMA.PairHodge

/-!
# Prisms on ordered tuples

The cone and augmentation here generalize the cone calculation in
@scipher888's subdivision proof (Apache 2.0, PR 366223). The two ends of
a prism are distinguished by a Boolean label. The recursive filling of
the two ends and the prisms on the faces uses formal tuples throughout.
-/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {A B : Type*}

abbrev TupleChain (k : ℕ) (A : Type*) := (Fin (k + 1) → A) →₀ ℚ

def bd (k : ℕ) (A : Type*) : TupleChain (k + 1) A →ₗ[ℚ] TupleChain k A :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma bd_single {k : ℕ} (v : Fin (k + 2) → A) (q : ℚ) :
    bd k A (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [bd]

def cone {k : ℕ} (p : A) : TupleChain k A →ₗ[ℚ] TupleChain (k + 1) A :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

lemma cone_single {k : ℕ} (p : A)
    (v : Fin (k + 1) → A) (q : ℚ) :
    cone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [cone]

def aug : TupleChain 0 A →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma aug_single (v : Fin 1 → A) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

lemma bd_cone_zero (p : A) (c : TupleChain 0 A) :
    bd 0 A (cone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [cone_single, bd_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

lemma bd_cone_succ {k : ℕ} (p : A) (c : TupleChain (k + 1) A) :
    bd (k + 1) A (cone p c) = c - cone p (bd k A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [cone_single, bd_single, bd_single, Fin.sum_univ_succ]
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
    rw [hsucc i, cone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

def send {k : ℕ} (f : A → B) :
    TupleChain k A →ₗ[ℚ] TupleChain k B :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

lemma send_single {k : ℕ} (f : A → B)
    (v : Fin (k + 1) → A) (q : ℚ) :
    send f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [send]

lemma send_cone {k : ℕ} (f : A → B)
    (p : A) (c : TupleChain k A) :
    send f (cone p c) = cone (f p) (send f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [cone_single, send_single, send_single, cone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

def cap {k : ℕ} (v : Fin (k+1) → A) (b : Bool) : TupleChain k (A × Bool) :=
  Finsupp.single (fun i => (v i,b)) 1

lemma bd_cap {k : ℕ} (v : Fin (k+2) → A) (b : Bool) :
    bd k (A × Bool) (cap v b) =
      ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • cap (v ∘ i.succAbove) b := by
  simp [cap, bd_single, Function.comp_def]

def prism : (k : ℕ) → (Fin (k+1) → A) → TupleChain (k+1) (A × Bool)
  | 0, v => cone (v 0,false) (cap v false - cap v true)
  | k+1, v => cone (v 0,false) (cap v false - cap v true -
      ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • prism k (v ∘ i.succAbove))

lemma send_cap {k : ℕ} (f : A → B) (v : Fin (k+1) → A) (b : Bool) :
    send (Prod.map f id) (cap v b) = cap (f ∘ v) b := by
  rw [cap,send_single]
  rfl

lemma send_prism (f : A → B) :
    ∀ (k : ℕ) (v : Fin (k+1) → A),
      send (Prod.map f id) (prism k v) = prism k (f ∘ v)
  | 0, v => by
    rw [prism,prism,send_cone,map_sub,send_cap,send_cap]
    rfl
  | k+1, v => by
    rw [prism,prism,send_cone,map_sub,map_sub (send _),send_cap,send_cap,map_sum]
    simp_rw [map_smul, send_prism f k]
    rfl

lemma bd_prism_zero (v : Fin 1 → A) :
    bd 0 _ (prism 0 v) = cap v false - cap v true := by
  rw [prism,bd_cone_zero]
  simp [map_sub,cap,aug_single]

lemma bd_prism :
    ∀ (k : ℕ) (v : Fin (k+2) → A), bd (k+1) _ (prism (k+1) v) =
      cap v false - cap v true -
        ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • prism k (v ∘ i.succAbove)
  | 0, v => by
    rw [prism,bd_cone_succ,map_sub,map_sub (bd _ _),bd_cap,bd_cap,map_sum]
    simp_rw [map_smul,bd_prism_zero,smul_sub]
    rw [Finset.sum_sub_distrib,sub_self,map_zero,sub_zero]
  | k+1,v => by
    rw [prism,bd_cone_succ,map_sub,map_sub (bd _ _),bd_cap,bd_cap,map_sum]
    simp_rw [map_smul,bd_prism k, smul_sub,Function.comp_assoc]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      OMA.PairHodge.double_face_cancel (prism k) v,sub_zero,sub_self,map_zero,sub_zero]

end HodgePair.Prism
end

/-! Affine interpolation and the geometric prism. An arbitrary assignment
of new vertices is allowed. No continuity of that assignment is used. -/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open scoped BigOperators

variable {p q n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blend (v : Fin (q+1) → E) : Simplex q E where
  toFun t := ∑ i, t.val i • v i
  continuous_toFun := by
    exact continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

lemma blend_vertex (v : Fin (q+1) → E) (j : Fin (q+1)) :
    blend v (stdVert q j) = v j := by
  change (∑ i : Fin (q+1), (if i = j then (1:ℝ) else 0) • v i) = v j
  simp

lemma blend_mem {U : Set E} (hU : Convex ℝ U) {v : Fin (q+1) → E}
    (hv : ∀ i, v i ∈ U) (t : BarySimplex q) :
    blend v t ∈ U :=
  hU.sum_mem (fun i _ => t.property.1 i) t.property.2 (fun i _ => hv i)

lemma blend_comp (v : Fin (q+1) → E) (w : Fin (p+1) → BarySimplex q) :
    (blend v).comp (affSimplex w) = blend (fun i => blend v (w i)) := by
  apply ContinuousMap.ext
  intro t
  change (∑ j, (∑ i, t.val i * (w i).val j) • v j) =
    ∑ i, t.val i • ∑ j, (w i).val j • v j
  simp_rw [Finset.sum_smul,Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

lemma blend_face (v : Fin (q+2) → E) (i : Fin (q+2)) :
    simplexFace (blend v) i = blend (v ∘ i.succAbove) := by
  rw [simplexFace, stdSimplex_map_eq_affSimplex,blend_comp]
  simp only [Function.comp_apply,blend_vertex,Function.comp_def]

def vertices (s : Simplex q E) (j : Fin (q+1)) := s (stdVert q j)

omit [NormedSpace ℝ E] in
lemma vertices_face (s : Simplex (q+1) E) (i : Fin (q+2)) :
    vertices (simplexFace s i) = vertices s ∘ i.succAbove := by
  funext j
  rw [vertices,simplexFace,stdSimplex_map_eq_affSimplex,ContinuousMap.comp_apply,
    affSimplex_stdVert_apply]
  rfl

def straight (a : E → E) (s : Simplex q E) := blend (a ∘ vertices s)

lemma straight_face (a : E → E) (s : Simplex (q+1) E) (i : Fin (q+2)) :
    simplexFace (straight a s) i = straight a (simplexFace s i) := by
  rw [straight,straight,blend_face,vertices_face]
  rfl

abbrev Color (q : ℕ) := Fin (q+1) × Bool

def floorMap (v : Fin (p+1) → Color q) :=
  affSimplex (fun i => stdVert q (v i).1)

def height (v : Fin (p+1) → Color q) :=
  blend (fun i => if (v i).2 then (1:ℝ) else 0)

lemma height_bounds (v : Fin (p+1) → Color q) (x : BarySimplex p) :
    height v x ∈ Set.Icc (0:ℝ) 1 := by
  apply blend_mem (convex_Icc (0:ℝ) 1) _ x
  intro i
  split <;> simp

def interpolate (s u : Simplex q E) (v : Fin (p+1) → Color q) :
    Simplex p E where
  toFun x := (1 - height v x) • s (floorMap v x) + height v x • u (floorMap v x)
  continuous_toFun := by
    exact ((continuous_const.sub (height v).continuous).smul
      (s.continuous.comp (floorMap v).continuous)).add
      ((height v).continuous.smul (u.continuous.comp (floorMap v).continuous))

lemma interpolate_mem {U : Set E} (hU : Convex ℝ U) {s u : Simplex q E}
    (hs : ∀ x, s x ∈ U) (hu : ∀ x, u x ∈ U) (v : Fin (p+1) → Color q)
    (x : BarySimplex p) : interpolate s u v x ∈ U := by
  have hh := height_bounds v x
  exact hU (hs _) (hu _) (sub_nonneg.mpr hh.2) hh.1 (sub_add_cancel _ _)

lemma interpolate_face (s u : Simplex q E) (v : Fin (p+2) → Color q)
    (i : Fin (p+2)) :
    simplexFace (interpolate s u v) i = interpolate s u (v ∘ i.succAbove) := by
  have ht : simplexFace (height v) i = height (v ∘ i.succAbove) := blend_face _ _
  have hb : simplexFace (floorMap v) i = floorMap (v ∘ i.succAbove) :=
    simplexFace_affSimplex _ _
  apply ContinuousMap.ext
  intro x
  change (1 - simplexFace (height v) i x) • s (simplexFace (floorMap v) i x) +
      simplexFace (height v) i x • u (simplexFace (floorMap v) i x) = _
  rw [ht,hb]
  rfl

lemma interpolate_send (s u : Simplex (q+1) E) (v : Fin (p+1) → Color q)
    (i : Fin (q+2)) :
    interpolate s u (Prod.map i.succAbove id ∘ v) =
      interpolate (simplexFace s i) (simplexFace u i) v := by
  have hb : (affSimplex (stdVert (q+1) ∘ i.succAbove)).comp (floorMap v) =
      floorMap (Prod.map i.succAbove id ∘ v) := by
    rw [floorMap,affSimplex_comp]
    simp only [affSimplex_stdVert_apply]
    rfl
  apply ContinuousMap.ext
  intro x
  rw [simplexFace,simplexFace,stdSimplex_map_eq_affSimplex]
  change (1 - height v x) • s (floorMap (Prod.map i.succAbove id ∘ v) x) +
    height v x • u (floorMap (Prod.map i.succAbove id ∘ v) x) = _
  rw [← hb]
  rfl

lemma interpolate_end (s u : Simplex q E) (b : Bool) :
    interpolate s u (fun i => (i,b)) = if b then u else s := by
  apply ContinuousMap.ext
  intro x
  have hf : floorMap (fun i : Fin (q+1) => (i,b)) x = x :=
    DFunLike.congr_fun (affSimplex_stdVert q) x
  have hh : height (fun i : Fin (q+1) => (i,b)) x = if b then (1:ℝ) else 0 := by
    change (∑ i, x.val i • (if b then (1:ℝ) else 0)) = _
    rw [← Finset.sum_smul,x.property.2,one_smul]
  change (1 - height (fun i : Fin (q+1) => (i,b)) x) •
    s (floorMap (fun i : Fin (q+1) => (i,b)) x) +
    height (fun i : Fin (q+1) => (i,b)) x • u (floorMap (fun i : Fin (q+1) => (i,b)) x) = _
  rw [hh,hf]
  cases b <;> simp

end HodgePair.Prism
end

/-! The geometric interpolation defines a chain homotopy from the identity
to straightening with any assignment of new vertices. -/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open scoped BigOperators

variable {p q n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lin (a : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (straight a s) 1)

lemma lin_single (a : E → E) (s : Simplex q E) (x : ℚ) :
    lin a q (Finsupp.single s x) = Finsupp.single (straight a s) x := by
  simp [lin]

lemma boundary_lin (a : E → E) (c : Chain (q+1) E) :
    boundary q (lin a (q+1) c) = lin a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s r => simp only [lin_single,boundary_single,map_smul,map_sum,straight_face]

def realize (s u : Simplex q E) (p : ℕ) :
    TupleChain p (Color q) →ₗ[ℚ] Chain p E :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (interpolate s u v) 1)

lemma realize_single (s u : Simplex q E) (v : Fin (p+1) → Color q) (x : ℚ) :
    realize s u p (Finsupp.single v x) = Finsupp.single (interpolate s u v) x := by
  simp [realize]

lemma realize_boundary (s u : Simplex q E) (c : TupleChain (p+1) (Color q)) :
    boundary p (realize s u (p+1) c) = realize s u p (bd p _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v r =>
    simp only [realize_single,boundary_single,bd_single,map_smul,map_sum,interpolate_face]

lemma realize_send (s u : Simplex (q+1) E) (c : TupleChain p (Color q)) (i : Fin (q+2)) :
    realize s u p (send (Prod.map i.succAbove id) c) =
      realize (simplexFace s i) (simplexFace u i) p c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v r =>
    rw [send_single,realize_single,realize_single,interpolate_send]

lemma realize_cap (s u : Simplex q E) (b : Bool) :
    realize s u q (cap id b) = Finsupp.single (if b then u else s) 1 := by
  rw [cap,realize_single]
  exact congrArg (fun y => Finsupp.single y 1) (interpolate_end s u b)

lemma realize_prism_face (s u : Simplex (q+1) E) (i : Fin (q+2)) :
    realize s u (q+1) (prism q (id ∘ i.succAbove)) =
      realize (simplexFace s i) (simplexFace u i) (q+1) (prism q id) := by
  rw [← realize_send]
  exact congrArg (realize s u (q+1)) (send_prism i.succAbove q id).symm

def track (a : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ (fun s => realize s (straight a s) (q+1) (prism q id))

lemma track_single (a : E → E) (s : Simplex q E) (x : ℚ) :
    track a q (Finsupp.single s x) = x • realize s (straight a s) (q+1) (prism q id) :=
  Finsupp.linearCombination_single _ _ _

lemma boundary_track_zero (a : E → E) (c : Chain 0 E) :
    boundary 0 (track a 0 c) = c - lin a 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [track_single, map_smul, realize_boundary, bd_prism_zero, map_sub,
      realize_cap,realize_cap,lin_single]
    simp [smul_sub]

lemma boundary_track_succ (a : E → E) (c : Chain (q+1) E) :
    boundary (q+1) (track a (q+1) c) = c - lin a (q+1) c - track a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [track_single,map_smul,realize_boundary,bd_prism,map_sub,map_sub,
      realize_cap,realize_cap,map_sum,boundary_single,lin_single,map_smul,map_sum,
      smul_sub,smul_sub]
    simp only [Bool.false_eq_true,↓reduceIte,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp_rw [map_smul,realize_prism_face,straight_face,track_single]

lemma boundary_track (a : E → E) {c : Chain q E} (hz : IsCycle c) :
    boundary q (track a q c) = c - lin a q c := by
  cases q with
  | zero => exact boundary_track_zero a c
  | succ j =>
    change boundary j c = 0 at hz
    rw [boundary_track_succ,hz,map_zero,sub_zero]

lemma lin_cycle (a : E → E) {c : Chain q E} (hz : IsCycle c) :
    IsCycle (lin a q c) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hz
    change boundary j _ = 0
    rw [boundary_lin,hz,map_zero]

end HodgePair.Prism
end

namespace HodgePair
open OMA.S_wp_hodge_conjecture OMA.PairHodge
noncomputable section

theorem factor_on {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (M : Submodule ℚ A)
    (F : A →ₗ[ℚ] B) (L : A →ₗ[ℚ] ℚ)
    (h : ∀ x ∈ M, F x = 0 → L x = 0) :
    ∃ H : B →ₗ[ℚ] ℚ, ∀ x ∈ M, L x = H (F x) := by
  let f := F.comp M.subtype
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let t := (L.comp M.subtype).comp g
  obtain ⟨H,hH⟩ := t.exists_extend
  refine ⟨H,?_⟩
  intro x hx
  let u : M := ⟨x,hx⟩
  let v := f.rangeRestrict u
  have he : f.rangeRestrict (g v) = v := LinearMap.ext_iff.mp hg v
  have hh : F (g v).val = F x := congrArg Subtype.val he
  have ha := h (x - (g v).val) (M.sub_mem hx (g v).property) (by rw [map_sub,hh,sub_self])
  rw [map_sub,sub_eq_zero] at ha
  exact ha.trans (LinearMap.ext_iff.mp hH v).symm

def bdAny {E : Type} [TopologicalSpace E] (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j-1) E :=
  Nat.casesOn (motive := fun a => Chain a E →ₗ[ℚ] Chain (a-1) E) j 0 (fun t => boundary t)

lemma cycle_iff_bd {E : Type} [TopologicalSpace E] {j : ℕ} (c : Chain j E) :
    IsCycle c ↔ bdAny j c = 0 := by
  cases j with
  | zero => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | succ j => rfl

lemma vertex_std {j : ℕ} (i : Fin (j+1)) :
    stdVert j i = _root_.stdSimplex.vertex i := by
  ext l
  simp [stdVert,Pi.single_apply]
  rfl

end
end HodgePair

/-! Comparing singular cycles with their images in a neighborhood. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open OMA.R_wp_hodge_conjecture_R1_H3_R3 (on_eq atom_decomp)
open HodgePair.Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q p : ℕ}

def sweep (a : C(E,E)) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ (fun s => realize s (a.comp s) (q+1) (prism q id))

lemma sweep_single (a : C(E,E)) (s : Simplex q E) (x : ℚ) :
    sweep a q (Finsupp.single s x) = x • realize s (a.comp s) (q+1) (prism q id) :=
  Finsupp.linearCombination_single _ _ _

omit [NormedSpace ℝ E] in
lemma post_face (a : C(E,E)) (s : Simplex (q+1) E) (i : Fin (q+2)) :
    simplexFace (a.comp s) i = a.comp (simplexFace s i) := rfl

lemma boundary_sweep_zero (a : C(E,E)) (c : Chain 0 E) :
    boundary 0 (sweep a 0 c) = c - pushChain a c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [sweep_single,map_smul,realize_boundary,bd_prism_zero,map_sub,
      realize_cap,realize_cap,pushChain_single]
    simp [smul_sub]

lemma boundary_sweep_succ (a : C(E,E)) (c : Chain (q+1) E) :
    boundary (q+1) (sweep a (q+1) c) =
      c - pushChain a c - sweep a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [sweep_single,map_smul,realize_boundary,bd_prism,map_sub,map_sub,
      realize_cap,realize_cap,map_sum,boundary_single,pushChain_single,map_smul,map_sum,
      smul_sub,smul_sub]
    simp only [Bool.false_eq_true,↓reduceIte,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp_rw [map_smul,realize_prism_face,post_face,sweep_single]

lemma boundary_sweep (a : C(E,E)) {c : Chain q E} (hz : IsCycle c) :
    boundary q (sweep a q c) = c - pushChain a c := by
  cases q with
  | zero => exact boundary_sweep_zero a c
  | succ j =>
    change boundary j c = 0 at hz
    rw [boundary_sweep_succ,hz,map_zero,sub_zero]

variable {X Y U V : Set E} {r : ℝ} {a : C(E,E)}

lemma realize_inside {s u : Simplex q E} (c : TupleChain p (Color q))
    (h : ∀ x, ∀ t ∈ Set.Icc (0:ℝ) 1, (1-t) • s x + t • u x ∈ U) :
    ChainIn U (realize s u p c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact chainIn_zero _
  | add x y hx hy => rw [map_add]; exact chainIn_add hx hy
  | single v w =>
    rw [realize_single]
    exact chainIn_single _ _ fun t => h (floorMap v t) _ (height_bounds v t)

omit [NormedSpace ℝ E] in
lemma on_atoms {c : Chain q E} (F : Chain q E →ₗ[ℚ] Chain p E)
    (h : ∀ s, c s ≠ 0 → ChainIn U (F (Finsupp.single s 1))) :
    ChainIn U (F c) := by
  rw [← atom_decomp c,map_sum]
  apply chainIn_sum
  intro s hs
  rw [map_smul]
  exact chainIn_smul _ (h _ (Finsupp.mem_support_iff.mp hs))

lemma sweep_inside (h : ∀ x ∈ V, ∀ t ∈ Set.Icc (0:ℝ) 1,
    (1-t) • x + t • a x ∈ U) {c : Chain q E} (hc : ChainIn V c) :
    ChainIn U (sweep a q c) := by
  apply on_atoms
  intro s hs
  rw [sweep_single,one_smul]
  exact realize_inside _ fun x => h _ (hc s hs x)

lemma track_inside (ht : Metric.thickening r X ⊆ U)
    {c : Chain q E} (hc : ChainIn X c) (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < r) :
    ChainIn U (track id q c) := by
  apply on_atoms
  intro s hs
  rw [track_single,one_smul]
  let o := stdVert q 0
  have hb := convex_ball (s o) r
  have hm : ∀ x, s x ∈ Metric.ball (s o) r := fun x => hf s hs x o
  have hw : ∀ x, straight id s x ∈ Metric.ball (s o) r :=
    blend_mem hb (fun i => hm (stdVert q i))
  apply realize_inside
  intro x t h
  exact ht (Metric.mem_thickening_iff.mpr ⟨s o,hc s hs o,
    hb (hm x) (hw x) (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)⟩)

omit [NormedSpace ℝ E] in
lemma push_fixed (h : ∀ x ∈ X, a x = x) {c : Chain q E} (hc : ChainIn X c) :
    pushChain a c = c := by
  apply on_eq _ LinearMap.id c
  intro s hs
  rw [pushChain_single,show a.comp s = s from ContinuousMap.ext fun x => h _ (hc s hs x)]
  rfl

omit [NormedSpace ℝ E] in
lemma push_cycle (a : C(E,E)) {c : Chain q E} (hz : IsCycle c) :
    IsCycle (pushChain a c) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hz
    change boundary j _ = 0
    rw [boundary_pushChain,hz,map_zero]

end HodgePair.Rel
end

/-! Normalization of a cochain vanishing on cycles. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge

variable {E : Type} [TopologicalSpace E] {q : ℕ} {V : Set E}

lemma bd_sq (c : Chain (q+2) E) : boundary q (boundary (q+1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s r =>
    let f (u : Fin (q+1) → Fin (q+3)) : Simplex q E :=
      s.comp ⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩
    have hf (i : Fin (q+3)) (j : Fin (q+2)) :
        simplexFace (simplexFace s i) j = f (i.succAbove ∘ j.succAbove) := by
      apply ContinuousMap.ext
      intro t
      exact congrArg s (_root_.stdSimplex.map_comp_apply j.succAbove i.succAbove t)
    have hz := double_face_cancel (fun u => Finsupp.single (f u) (1:ℚ)) id
    rw [boundary_single,map_smul,map_sum]
    apply smul_eq_zero_of_right
    simp only [boundary_single,hf]
    simpa only [Function.id_comp,Finsupp.smul_single,smul_eq_mul,mul_one] using hz

lemma bd_cycle (b : Chain (q+1) E) : IsCycle (boundary q b) := by
  cases q with
  | zero => trivial
  | succ j => exact bd_sq _

def chainsOn (V : Set E) (q : ℕ) : Submodule ℚ (Chain q E) where
  carrier := {c | ChainIn V c}
  zero_mem' := chainIn_zero _
  add_mem' := fun hx hy => chainIn_add hx hy
  smul_mem' := fun a _ h => chainIn_smul a h

lemma normalize (φ : Chain q E →ₗ[ℚ] ℚ)
    (h : ∀ c, ChainIn V c → IsCycle c → φ c = 0) :
    ∃ ψ : Chain q E →ₗ[ℚ] ℚ, (∀ c, ChainIn V c → ψ c = 0) ∧
      ∀ c, IsCycle c → ψ c = φ c := by
  obtain ⟨H,hH⟩ := factor_on (chainsOn V q) (bdAny q) φ
    (fun c hc hz => h c hc ((cycle_iff_bd c).mpr hz))
  refine ⟨φ - H.comp (bdAny q),?_,?_⟩
  · exact fun c hc => sub_eq_zero.mpr (hH c hc)
  · intro c hz
    rw [LinearMap.sub_apply,LinearMap.comp_apply,(cycle_iff_bd c).mp hz,map_zero,sub_zero]

end HodgePair.Rel
end

/-! Enlarging a pair without changing the cocycle on cycles. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : ℕ} {X Y U V : Set E}

/-- A global *ambient* map that is a retraction on a neighborhood.
Its values outside that neighborhood need not belong to the set. -/
def HasRetraction {F : Type} [TopologicalSpace F] (X : Set F) : Prop :=
  ∃ (U : Set F) (r : C(F,F)), IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

theorem thicken (hX : HasRetraction X) (hY : HasRetraction Y)
    (hyx : Y ⊆ X) (hcx : IsCompact X) (hcy : IsCompact Y)
    (φ : Chain q E →ₗ[ℚ] ℚ)
    (hc : ∀ b, ChainIn X b → φ (boundary q b) = 0)
    (hy : ∀ a, ChainIn Y a → IsCycle a → φ a = 0) :
    ∃ r > (0:ℝ), ∃ ψ : Chain q E →ₗ[ℚ] ℚ,
      (∀ b, ChainIn (Metric.thickening r X) b → ψ (boundary q b) = 0) ∧
      (∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0) ∧
      ∀ c, ChainIn X c → IsCycle c → ψ c = φ c := by
  obtain ⟨U,f,ho,hsub,hfix,hf⟩ := hX
  obtain ⟨W,g,hw,hyw,hgy,hg⟩ := hY
  obtain ⟨ε,hε,hu⟩ := hcx.exists_thickening_subset_open ho hsub
  let V := W ∩ {x | dist x (g x) < ε}
  have hv : IsOpen V :=
    hw.inter (isOpen_lt (continuous_id.dist g.continuous) continuous_const)
  have hyV : Y ⊆ V := fun y h => ⟨hyw h,by simp [hgy y h,hε]⟩
  have hs : ∀ x ∈ V, ∀ t ∈ Set.Icc (0:ℝ) 1, (1-t) • x + t • g x ∈ U := by
    intro x hx t ht
    have h1 : x ∈ Metric.ball (g x) ε := hx.2
    have h2 : g x ∈ Metric.ball (g x) ε := Metric.mem_ball_self hε
    exact hu (Metric.mem_thickening_iff.mpr ⟨g x,hyx (hg _ hx.1),
      convex_ball _ _ h1 h2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩)
  let θ : Chain q E →ₗ[ℚ] ℚ := φ.comp (pushChain f)
  have hc' : ∀ b, ChainIn U b → θ (boundary q b) = 0 := by
    intro b hb
    change φ (pushChain f (boundary q b)) = 0
    rw [← boundary_pushChain]
    exact hc _ (chainIn_pushChain hf hb)
  have hy' : ∀ c, ChainIn V c → IsCycle c → θ c = 0 := by
    intro c hi hz
    have ha := hc' _ (sweep_inside hs hi)
    rw [boundary_sweep g hz,map_sub,sub_eq_zero] at ha
    have hb := chainIn_pushChain (fun x (hx : x ∈ V) => hg x hx.1) hi
    rw [ha,show θ (pushChain g c) = φ (pushChain f (pushChain g c)) from rfl,
      push_fixed hfix (show ChainIn X (pushChain g c) from fun s h t => hyx (hb s h t))]
    exact hy _ hb (push_cycle g hz)
  obtain ⟨ψ,hzero,hψ⟩ := normalize θ hy'
  obtain ⟨δ,hδ,ht⟩ := hcy.exists_thickening_subset_open hv hyV
  let r := min ε (δ/2)
  have h1 : Metric.thickening r X ⊆ U := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx
    exact hu (Metric.mem_thickening_iff.mpr ⟨y,hy,hxy.trans_le (min_le_left _ _)⟩)
  have h2 : Metric.thickening (2*r) Y ⊆ V := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx
    exact ht (Metric.mem_thickening_iff.mpr ⟨y,hy,hxy.trans_le
      (by unfold r; linarith [min_le_right ε (δ/2)])⟩)
  refine ⟨r,lt_min hε (half_pos hδ),ψ,?_,?_,?_⟩
  · intro b hb
    rw [hψ _ (bd_cycle b)]
    exact hc' _ fun s h t => h1 (hb s h t)
  · exact fun a ha => hzero a fun s h t => h2 (ha s h t)
  · intro c hi hz
    rw [hψ _ hz]
    change φ (pushChain f c) = _
    rw [push_fixed hfix hi]

end HodgePair.Rel
end

/-! An Alexander–Spanier cochain at one radius for each relative cocycle. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open OMA.R_wp_hodge_conjecture_R1_H3_R3 (on_eq projective_compact)
open Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
variable {X Y : Set E} {r : ℝ} {ψ : Chain q E →ₗ[ℚ] ℚ}

def readTuple (ψ : Chain q E →ₗ[ℚ] ℚ) (r : ℝ) (Y : Set E) :
    TupleChain q E →ₗ[ℚ] ℚ := by
  classical
  exact Finsupp.linearCombination ℚ fun z =>
    if z 0 ∈ Metric.thickening r Y then 0 else ψ (Finsupp.single (blend z) 1)

omit [NormedSpace ℝ E] in
def vertexMap (q : ℕ) (E : Type) [TopologicalSpace E] :
    Chain q E →ₗ[ℚ] TupleChain q E :=
  Finsupp.linearCombination ℚ (fun s =>
    Finsupp.single (fun i : Fin (q+1) => s (_root_.stdSimplex.vertex i)) 1)

def faceMap (q : ℕ) (E : Type) : TupleChain (q+1) E →ₗ[ℚ] TupleChain q E :=
  Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (q+2),
    ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) 1)

lemma readTuple_near (ψ : Chain q E →ₗ[ℚ] ℚ) (z : Fin (q+1) → E)
    (h : ∃ y ∈ Y, dist (z 0) y < r) : readTuple ψ r Y (Finsupp.single z 1) = 0 := by
  classical
  rw [readTuple,Finsupp.linearCombination_single,one_smul,if_pos (Metric.mem_thickening_iff.mpr h)]

lemma readTuple_fine (hp : ∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0)
    (z : Fin (q+1) → E) (hz : ∀ i j, dist (z i) (z j) < r) :
    readTuple ψ r Y (Finsupp.single z 1) = ψ (Finsupp.single (blend z) 1) := by
  classical
  rw [readTuple,Finsupp.linearCombination_single,one_smul]
  split
  · rename_i h
    symm
    apply hp
    apply chainIn_single
    intro x
    obtain ⟨y,hy,hd⟩ := Metric.mem_thickening_iff.mp h
    have hb : blend z x ∈ Metric.ball (z 0) r :=
      blend_mem (convex_ball _ _) (fun i => hz i 0) x
    apply Metric.mem_thickening_iff.mpr
    refine ⟨y,hy,?_⟩
    rw [two_mul]
    exact (dist_triangle _ (z 0) _).trans_lt (add_lt_add (Metric.mem_ball.mp hb) hd)
  · rfl

lemma readTuple_closed
    (hb : ∀ b, ChainIn (Metric.thickening r X) b → ψ (boundary q b) = 0)
    (hp : ∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0)
    (b : Fin (q+2) → E) (hi : ∀ i, b i ∈ X) (hf : ∀ i j, dist (b i) (b j) < r) :
    readTuple ψ r Y (faceMap q E (Finsupp.single b 1)) = 0 := by
  have he : ChainIn (Metric.thickening r X) (Finsupp.single (blend b) 1) := by
    apply chainIn_single
    intro x
    exact Metric.mem_thickening_iff.mpr ⟨b 0,hi 0,
      blend_mem (convex_ball (b 0) r) (fun i => hf i 0) x⟩
  apply Eq.trans _ (hb _ he)
  rw [faceMap,Finsupp.linearCombination_single,one_smul,map_sum,boundary_single,
    one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,readTuple_fine hp (b ∘ i.succAbove) (fun x y => hf _ _),blend_face,
    ← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma readTuple_cycle
    (hb : ∀ b, ChainIn (Metric.thickening r X) b → ψ (boundary q b) = 0)
    (hp : ∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0)
    (c : Chain q E) (hi : ChainIn X c) (hz : IsCycle c)
    (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < r) :
    ψ c = readTuple ψ r Y (vertexMap q E c) := by
  have e := hb _ (track_inside (Set.Subset.refl _) hi hf)
  rw [boundary_track id hz,map_sub,sub_eq_zero] at e
  rw [e]
  apply on_eq (ψ.comp (lin id q)) ((readTuple ψ r Y).comp (vertexMap q E)) c
  intro s hs
  rw [LinearMap.comp_apply,lin_single,LinearMap.comp_apply,vertexMap,
    Finsupp.linearCombination_single,one_smul,readTuple_fine hp _ (fun i j => hf s hs _ _)]
  have h : straight id s = blend (fun i => s (_root_.stdSimplex.vertex i)) := by
    rw [straight,Function.id_comp]
    exact congrArg blend (funext fun i => congrArg s (vertex_std i))
  rw [h]

abbrev ProjectiveRetractions : Prop :=
  ∀ n : ℕ, ∀ X : Set (HSpace n), ProjAlg n X → HasRetraction X

theorem comparison (h : ProjectiveRetractions) :
    OMA.R_wp_hodge_conjecture_R1_H3_R3.H2 := by
  intro n j X Y hX hYX hY φ hc hy V D
  obtain ⟨r,hr,ψ,hb,hp,he⟩ :=
    thicken (h _ _ hX) (h _ _ hY) hYX (projective_compact hX) (projective_compact hY) φ hc hy
  exact ⟨r,hr,readTuple ψ r Y,readTuple_closed hb hp,
    fun z _ hz => readTuple_near ψ z hz,
    fun c hi hz hf => (he c hi hz).symm.trans (readTuple_cycle hb hp c hi hz hf)⟩

end HodgePair.Rel
end

/-!
# Sign cells of real univariate polynomials

We use bounded one-variable projection. In a derivative-closed family
every sign cell is convex. At a regular point (no zeros except zero
polynomials), even the open segment between two compatible weak
signs has the original signs.
-/
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

def Same (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)
def Weak (a b : ℝ) : Prop := (0 < a → 0 ≤ b) ∧ (a < 0 → b ≤ 0)

variable {a b c d : ℝ}

lemma Same.refl (a : ℝ) : Same a a := ⟨Iff.rfl,Iff.rfl⟩
lemma Same.symm (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩
lemma Same.trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

lemma Same.eq_zero (h : Same a b) : a = 0 ↔ b = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,
    h.1,h.2]

lemma Same.ne_zero (h : Same a b) : a ≠ 0 ↔ b ≠ 0 := h.eq_zero.not

lemma Same.weak (h : Same a b) : Weak a b := ⟨fun ha => (h.1.mp ha).le,fun ha => (h.2.mp ha).le⟩
lemma Weak.refl (a : ℝ) : Weak a a := (Same.refl a).weak
lemma Weak.change (h : Weak a b) (ha : Same a c) (hb : Same b d) : Weak c d :=
  ⟨fun h₁ => le_of_not_gt (fun hd => (h.1 (ha.1.mpr h₁)).not_gt (hb.2.mpr hd)),
   fun h₁ => le_of_not_gt (fun hd => (h.2 (ha.2.mpr h₁)).not_gt (hb.1.mpr hd))⟩

lemma same_pos (ha : 0 < a) (hb : 0 < b) : Same a b :=
  ⟨iff_of_true ha hb,iff_of_false ha.not_gt hb.not_gt⟩
lemma same_neg (ha : a < 0) (hb : b < 0) : Same a b :=
  ⟨iff_of_false ha.not_gt hb.not_gt,iff_of_true ha hb⟩

lemma same_mul_pos (ha : 0 < a) (hb : 0 < b) : Same (a*c) (b*d) ↔ Same c d := by
  simp only [Same,mul_pos_iff_of_pos_left ha,mul_pos_iff_of_pos_left hb,
    mul_neg_iff,ha,hb,ha.not_gt,hb.not_gt,true_and,false_and,or_false]

lemma same_strict (ha : a ≠ 0) (hb : Weak a b) (hd : Weak a d)
    (hbc : b < c) (hcd : c < d) : Same a c := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · exact same_neg hn (hcd.trans_le (hd.2 hn))
  · exact same_pos hp ((hb.1 hp).trans_lt hbc)

variable {I : Type} {Q : I → ℝ[X]} {t : ℝ}

def Stable (Q : I → ℝ[X]) : Prop :=
  ∀ i, (Q i).derivative ≠ 0 → ∃ j, Q j = (Q i).derivative

def Regular (Q : I → ℝ[X]) (t : ℝ) : Prop :=
  ∀ i, (Q i).eval t = 0 → Q i = 0

def Cell (Q : I → ℝ[X]) (t : ℝ) : Set ℝ :=
  {x | ∀ i, Weak ((Q i).eval t) ((Q i).eval x)}

lemma cell_self (Q : I → ℝ[X]) (t : ℝ) : t ∈ Cell Q t := fun _ => Weak.refl _

lemma cell_closed (Q : I → ℝ[X]) (t : ℝ) : IsClosed (Cell Q t) := by
  simp only [Cell,Weak,ofPred_forall,ofPred_and]
  exact isClosed_iInter fun i => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (Q i).continuous)
    (isClosed_iInter fun _ => isClosed_le (Q i).continuous continuous_const)

lemma cell_nhds [Finite I] {u : ℝ} (hu : u ∈ Cell Q t) (hr : Regular Q u) :
    Cell Q t ∈ 𝓝 u := by
  change ∀ᶠ x in 𝓝 u, ∀ i, Weak ((Q i).eval t) ((Q i).eval x)
  rw [Filter.eventually_all]
  intro i
  rcases lt_trichotomy ((Q i).eval u) 0 with hn|hz|hp
  · filter_upwards [((Q i).continuous.tendsto u).eventually (gt_mem_nhds hn)] with y hy
    exact (hu i).change (Same.refl _) (same_neg hn hy)
  · rw [hr i hz]
    exact Eventually.of_forall (fun y => by simp [Weak])
  · filter_upwards [((Q i).continuous.tendsto u).eventually (lt_mem_nhds hp)] with y hy
    exact (hu i).change (Same.refl _) (same_pos hp hy)

lemma sign_between (hd : Stable Q) (hr : Regular Q t) (ha : a ∈ Cell Q t)
    (hb : b ∈ Cell Q t) (i : I) (x : ℝ) (hx : x ∈ Ioo a b) :
    Same ((Q i).eval t) ((Q i).eval x) := by
  generalize he : (Q i).natDegree = n
  induction n using Nat.strong_induction_on generalizing i x with
  | h n ih =>
    by_cases hz : (Q i).derivative = 0
    · rw [eq_C_of_derivative_eq_zero hz,eval_C,eval_C]
      exact Same.refl _
    obtain ⟨j,hj⟩ := hd i hz
    have hdeg : (Q j).natDegree < n := by
      rw [hj,← he]
      exact natDegree_derivative_lt (derivative_ne_zero.mp hz)
    have hn : (Q i).eval t ≠ 0 := fun h => hz (by rw [hr i h,map_zero])
    have hn' : (Q j).eval t ≠ 0 := fun h => hz (hj.symm.trans (hr j h))
    have he' (z : ℝ) (hz' : z ∈ interior (Icc a b)) :
        Same ((Q j).eval t) (deriv (fun y => (Q i).eval y) z) := by
      rw [Polynomial.deriv,← hj]
      exact ih (Q j).natDegree hdeg j z (by rwa [interior_Icc] at hz') rfl
    have hab := hx.1.trans hx.2
    have ha' := left_mem_Icc.mpr hab.le
    have hb' := right_mem_Icc.mpr hab.le
    have hx' := Ioo_subset_Icc_self hx
    rcases lt_or_gt_of_ne hn' with hneg|hpos
    · have hm := strictAntiOn_of_deriv_neg (convex_Icc a b) (Q i).continuous.continuousOn
        (fun y hy => (he' y hy).2.mp hneg)
      exact same_strict hn (hb i) (ha i) (hm hx' hb' hx.2) (hm ha' hx' hx.1)
    · have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) (Q i).continuous.continuousOn
        (fun y hy => (he' y hy).1.mp hpos)
      exact same_strict hn (ha i) (hb i) (hm ha' hx' hx.1) (hm hx' hb' hx.2)

end HodgePair.RealAlg

/-!
# Saving the signs of a polynomial from boundary data

If one additional polynomial has a nonzero derivative in the lower
family, its extrema on a closed cell are attained at interval endpoints
or roots of active lower polynomials. Those are exactly the values that
can be transferred by evaluation and remainders.
-/
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

abbrev Box := Icc (-1:ℝ) 1
variable {I : Type} {Q R : I → ℝ[X]} {p q : ℝ[X]} {t u a b v : ℝ}

def Fits (Q R : I → ℝ[X]) (t u : ℝ) : Prop :=
  ∀ i, Same ((Q i).eval t) ((R i).eval u)

def Edge (Q : I → ℝ[X]) (t : ℝ) : Prop :=
  t = -1 ∨ t = 1 ∨ ¬ Regular Q t

lemma edge_ext [Finite I] (hd : ∃ i, Q i = p.derivative ∧ Q i ≠ 0)
    (ha : a ∈ Box ∩ Cell Q t)
    (he : IsExtrOn (fun x => p.eval x) (Box ∩ Cell Q t) a) : Edge Q a := by
  by_contra h
  obtain ⟨hl,hr,hreg⟩ : a ≠ -1 ∧ a ≠ 1 ∧ Regular Q a := by
    simpa [Edge,not_or] using h
  have hn : Box ∩ Cell Q t ∈ 𝓝 a := inter_mem
    (Icc_mem_nhds (lt_of_le_of_ne ha.1.1 (Ne.symm hl)) (lt_of_le_of_ne ha.1.2 hr))
    (cell_nhds ha.2 hreg)
  have hz := (he.isLocalExtr hn).deriv_eq_zero
  rw [Polynomial.deriv] at hz
  obtain ⟨i,hi,hi'⟩ := hd
  exact hi' (hreg i (by rw [hi,hz]))

lemma fit_between (hd : Stable R) (hr : Regular R u)
    (h : Fits Q R t u) (ha : a ∈ Box ∩ Cell R u) (hb : b ∈ Box ∩ Cell R u)
    (h₁ : q.eval a < v) (h₂ : v < q.eval b) :
    ∃ w ∈ Box, Fits Q R t w ∧ q.eval w = v := by
  rcases le_total a b with hab|hab
  · obtain ⟨w,hw,he⟩ := intermediate_value_Ioo hab q.continuous.continuousOn
      (show v ∈ Ioo (q.eval a) (q.eval b) from ⟨h₁,h₂⟩)
    exact ⟨w,⟨ha.1.1.trans hw.1.le,hw.2.le.trans hb.1.2⟩,
      fun i => (h i).trans (sign_between hd hr ha.2 hb.2 i w hw),he⟩
  · obtain ⟨w,hw,he⟩ := intermediate_value_Ioo' hab q.continuous.continuousOn
      (show v ∈ Ioo (q.eval a) (q.eval b) from ⟨h₁,h₂⟩)
    exact ⟨w,⟨hb.1.1.trans hw.1.le,hw.2.le.trans ha.1.2⟩,
      fun i => (h i).trans (sign_between hd hr hb.2 ha.2 i w hw),he⟩

theorem add_sign [Finite I] (hd : Stable R) (hp : ∃ i, Q i = p.derivative ∧ Q i ≠ 0)
    (hb : ∀ x ∈ Box, Edge Q x →
      ∃ y ∈ Box, Fits Q R x y ∧ Same (p.eval x) (q.eval y))
    (ht : t ∈ Box) (hu : u ∈ Box) (hr : Regular R u) (h : Fits Q R t u) :
    ∃ w ∈ Box, Fits Q R t w ∧ Same (p.eval t) (q.eval w) := by
  by_cases he : Edge Q t
  · exact hb _ ht he
  let K := Box ∩ Cell Q t
  have hk : IsCompact K := isCompact_Icc.inter_right (cell_closed Q t)
  have hm : t ∈ K := ⟨ht,cell_self _ _⟩
  have hn : u ∈ Box ∩ Cell R u := ⟨hu,cell_self _ _⟩
  have hx : ¬ IsExtrOn (fun x => p.eval x) K t := fun ht' => he (edge_ext hp hm ht')
  have send (x : ℝ) (hx : x ∈ K) (he : Edge Q x) :
      ∃ y ∈ Box ∩ Cell R u, Same (p.eval x) (q.eval y) := by
    obtain ⟨y,hy,hf,hv⟩ := hb _ hx.1 he
    exact ⟨y,⟨hy,fun i => (hx.2 i).change (h i) (hf i)⟩,hv⟩
  obtain ⟨x,hx',hmn⟩ := hk.exists_isMinOn ⟨t,hm⟩ p.continuous.continuousOn
  obtain ⟨y,hy',hmx⟩ := hk.exists_isMaxOn ⟨t,hm⟩ p.continuous.continuousOn
  have hmin : p.eval x < p.eval t := lt_of_not_ge
    (fun hg => hx (Or.inl (fun _ hz => hg.trans (hmn hz))))
  have hmax : p.eval t < p.eval y := lt_of_not_ge
    (fun hg => hx (Or.inr (fun _ hz => (hmx hz).trans hg)))
  obtain ⟨a,ha,sa⟩ := send x hx' (edge_ext hp hx' (Or.inl hmn))
  obtain ⟨b,hb,sb⟩ := send y hy' (edge_ext hp hy' (Or.inr hmx))
  rcases lt_trichotomy (p.eval t) 0 with hneg|hz|hpos
  · by_cases hh : q.eval u < 0
    · exact ⟨u,hu,h,same_neg hneg hh⟩
    have hq := sa.2.mp (hmin.trans hneg)
    obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h ha hn
      (show q.eval a < q.eval a / 2 from by linarith) (by linarith)
    exact ⟨w,hw,hf,same_neg hneg (by linarith)⟩
  · obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h ha hb (sa.2.mp (hmin.trans_eq hz))
      (sb.1.mp (hz.symm.trans_lt hmax))
    exact ⟨w,hw,hf,by rw [hz,hw']; exact Same.refl _⟩
  · by_cases hh : 0 < q.eval u
    · exact ⟨u,hu,h,same_pos hpos hh⟩
    have hq := sb.1.mp (hpos.trans hmax)
    obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h hn hb
      (show q.eval u < q.eval b / 2 from by linarith) (by linarith)
    exact ⟨w,hw,hf,same_pos hpos (by linarith)⟩

end HodgePair.RealAlg

/-! Polynomial pseudo-remainders control a sign at a root, without
division in the ring of parameters. Each reduction multiplies the
value by a square of a nonzero leading coefficient. -/
namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A]

def Agree (C₀ : Finset A) (f g : A →+* ℝ) : Prop := ∀ c ∈ C₀, Same (f c) (g c)

def Signs (S : Finset A[X]) (f g : A →+* ℝ) (t u : ℝ) : Prop :=
  ∀ p ∈ S, Same ((p.map f).eval t) ((p.map g).eval u)

variable {C₀ D : Finset A} {S T : Finset A[X]} {f g : A →+* ℝ} {t u : ℝ}

lemma Agree.mono (h : Agree D f g) (hle : C₀ ⊆ D) : Agree C₀ f g :=
  fun c hc => h c (hle hc)
lemma Signs.mono (h : Signs T f g t u) (hle : S ⊆ T) : Signs S f g t u :=
  fun p hp => h p (hle hp)

lemma map_drop (p : A[X]) (h : f p.leadingCoeff = 0) : p.map f = p.eraseLead.map f := by
  have e := congrArg (Polynomial.map f) p.eraseLead_add_C_mul_X_pow
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,h,C_0,zero_mul,add_zero] at e
  exact e.symm

lemma map_active (p : A[X]) (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := by
  intro he
  apply h
  rw [leadingCoeff,← coeff_map,he,coeff_zero]

lemma eval_drop (p : A[X]) (f : A →+* ℝ) (x : ℝ) :
    (p.eraseLead.map f).eval x = (p.map f).eval x - f p.leadingCoeff * x ^ p.natDegree := by
  have e := congrArg (fun a : A[X] => (a.map f).eval x) p.eraseLead_add_C_mul_X_pow
  apply eq_sub_of_add_eq
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,eval_add,eval_mul,eval_C,eval_pow,eval_X] using e

lemma remainder (q : A[X]) (hq : 0 < q.natDegree) (p : A[X]) :
    ∃ r : A[X], r.natDegree < q.natDegree ∧ ∀ f : A →+* ℝ, f q.leadingCoeff ≠ 0 →
      ∀ x, (q.map f).eval x = 0 → Same ((p.map f).eval x) ((r.map f).eval x) := by
  generalize he : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hl : p.natDegree < q.natDegree
    · exact ⟨p,hl,fun _ _ _ _ => Same.refl _⟩
    let j := p.natDegree - q.natDegree
    let r := C q.leadingCoeff *
      (C q.leadingCoeff * p.eraseLead - C p.leadingCoeff * (q.eraseLead * X^j))
    have hdeg : r.natDegree < n := by
      apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      rw [max_lt_iff]
      constructor
      · exact (natDegree_C_mul_le _ _).trans_lt
          (p.eraseLead_natDegree_le.trans_lt (by omega))
      · apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
        apply lt_of_le_of_lt natDegree_mul_le
        apply lt_of_le_of_lt (Nat.add_le_add q.eraseLead_natDegree_le (natDegree_X_pow_le _))
        unfold j
        omega
    obtain ⟨s,hs,eh⟩ := ih r.natDegree hdeg r rfl
    refine ⟨s,hs,?_⟩
    intro f hf x hx
    refine Same.trans ?_ (eh f hf x hx)
    have e : (r.map f).eval x = f q.leadingCoeff ^ 2 * (p.map f).eval x := by
      simp only [r,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X,eval_mul,eval_sub,eval_C,eval_pow,eval_X,eval_drop,hx]
      have hj : x^p.natDegree = x^q.natDegree * x^j := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_not_gt hl)]
      rw [hj]
      ring
    rw [e]
    simpa only [one_mul] using (same_mul_pos (c := (p.map f).eval x)
      (d := (p.map f).eval x) zero_lt_one (sq_pos_of_ne_zero hf)).mpr (Same.refl _)

/-- A finite control set covers every possible loss of degree on
specializing q. All auxiliary polynomials have strictly smaller degree. -/
theorem root_data (p q : A[X]) :
    ∃ (D : Finset A) (T : Finset A[X]),
      (∀ r ∈ T, r.natDegree < q.natDegree) ∧
      ∀ f g : A →+* ℝ, Agree D f g →
        (q.map f = 0 ↔ q.map g = 0) ∧
        ∀ t u, q.map f ≠ 0 → (q.map f).eval t = 0 → (q.map g).eval u = 0 →
          Signs T f g t u → Same ((p.map f).eval t) ((p.map g).eval u) := by
  classical
  generalize he : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases h0 : q.natDegree = 0
    · refine ⟨{q.coeff 0},∅,by simp,?_⟩
      intro f g hf
      have hv := (hf _ (Finset.mem_singleton_self _)).eq_zero
      rw [eq_C_of_natDegree_eq_zero h0,Polynomial.map_C,Polynomial.map_C]
      constructor
      · simpa only [C_eq_zero] using hv
      · intro t u hn hh
        exact (hn (by simpa only [C_eq_zero,eval_C] using hh)).elim
    have hd : q.eraseLead.natDegree < n := q.eraseLead_natDegree_le.trans_lt (by omega)
    obtain ⟨D,T,hT,hw⟩ := ih q.eraseLead.natDegree hd q.eraseLead rfl
    obtain ⟨r,hr,her⟩ := remainder q (Nat.pos_of_ne_zero h0) p
    refine ⟨insert q.leadingCoeff D,insert r T,?_,?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact hr.trans_eq he
      exact (hT s h).trans hd
    intro f g h
    have hl := (h _ (Finset.mem_insert_self _ _)).eq_zero
    by_cases hq : f q.leadingCoeff = 0
    · rw [map_drop q hq,map_drop q (hl.mp hq)]
      obtain ⟨ha,hb⟩ := hw f g (h.mono (Finset.subset_insert _ _))
      exact ⟨ha,fun t u hn h₁ h₂ hs => hb t u hn h₁ h₂ (hs.mono (Finset.subset_insert _ _))⟩
    have hq' := hl.not.mp hq
    refine ⟨iff_of_false (map_active q hq) (map_active q hq'),?_⟩
    intro t u _ h₁ h₂ hs
    exact (her f hq t h₁).trans ((hs r (Finset.mem_insert_self _ _)).trans (her g hq' u h₂).symm)

end HodgePair.RealAlg

/-! Finite controls for closed interval endpoints and specialized roots. -/
namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A] {p : A[X]} {S T : Finset A[X]} {d : ℕ}

/-- Close a finite family under differentiation. Only polynomials of
strictly lower degree than the bound can be added. -/
lemma derivatives (S : Finset A[X]) (hS : ∀ q ∈ S, q.natDegree ≤ d+1) :
    ∃ D : Finset A[X], S ⊆ D ∧ (∀ q ∈ D, q ∈ S ∨ q.natDegree ≤ d) ∧
      ∀ f : A →+* ℝ, Stable (fun i : ↥D => i.1.map f) := by
  classical
  let D := S.biUnion fun q => (Finset.range (d+2)).image fun j => derivative^[j] q
  have hm {q : A[X]} {j : ℕ} (hq : q ∈ S) (hj : j < d+2) : derivative^[j] q ∈ D :=
    Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩
  have de (q : A[X]) (j : ℕ) : (derivative^[j] q).natDegree ≤ q.natDegree - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (natDegree_derivative_le _).trans (by omega)
  refine ⟨D,fun q hq => hm (j:=0) hq (by omega),?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    by_cases he : j = 0
    · subst j; exact Or.inl hq
    exact Or.inr ((de _ _).trans (by have := hS q hq; omega))
  · intro f i h
    obtain ⟨r,hr⟩ := i
    obtain ⟨q,hq,hq'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq'
    simp only [derivative_map,← Function.iterate_succ_apply'] at h
    have hlt : j+1 < d+2 := by
      by_contra hl
      have hz : q.natDegree < j+1 := by have := hS q hq; omega
      exact h (by rw [iterate_derivative_eq_zero hz,Polynomial.map_zero])
    exact ⟨⟨_,hm hq hlt⟩,by simp only [Function.iterate_succ_apply',derivative_map]⟩

lemma endpoints (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      Signs S f g (-1) (-1) ∧ Signs S f g 1 1 := by
  classical
  refine ⟨S.image (fun q => q.eval (-1)) ∪ S.image (fun q => q.eval 1),?_⟩
  intro f g h
  constructor
  · intro q hq
    have h' := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
      (fun a : A[X] => a.eval (-1)) hq))
    simpa only [map_neg,map_one] using (show Same
      ((q.map f).eval (f (-1))) ((q.map g).eval (g (-1))) by rw [eval_map_apply,eval_map_apply]; exact h')
  · intro q hq
    have h' := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun a : A[X] => a.eval 1) hq))
    simpa only [map_one] using (show Same
      ((q.map f).eval (f 1)) ((q.map g).eval (g 1)) by rw [eval_map_apply,eval_map_apply]; exact h')

lemma roots (p : A[X]) (S : Finset A[X]) (hS : ∀ q ∈ S, q.natDegree ≤ d+1) :
    ∃ (C₀ : Finset A) (T : Finset A[X]), S ⊆ T ∧
      (∀ r ∈ T, r ∈ S ∨ r.natDegree ≤ d) ∧
      ∀ f g : A →+* ℝ, Agree C₀ f g → ∀ t u, Signs T f g t u →
        (Regular (fun i : ↥S => i.1.map f) t → Regular (fun i : ↥S => i.1.map g) u) ∧
        (¬ Regular (fun i : ↥S => i.1.map f) t →
          Same ((p.map f).eval t) ((p.map g).eval u)) := by
  classical
  choose C₀ T ht he using fun q => root_data p q
  refine ⟨S.biUnion C₀,S ∪ S.biUnion T,Finset.subset_union_left,?_,?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · exact Or.inl h
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp h
    exact Or.inr (Nat.lt_succ_iff.mp ((ht q r h).trans_le (hS _ hq)))
  intro f g h t u hs
  have hc (q : A[X]) (hq : q ∈ S) : Agree (C₀ q) f g :=
    h.mono fun c hm => Finset.mem_biUnion.mpr ⟨q,hq,hm⟩
  have hm (q : A[X]) (hq : q ∈ S) : Signs (T q) f g t u :=
    hs.mono fun r hr => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hr⟩)
  have hq (i : ↥S) := (hs _ (Finset.mem_union_left _ i.property)).eq_zero
  constructor
  · intro hr i hi
    exact (he i.1 f g (hc _ i.property)).1.mp (hr i ((hq i).mpr hi))
  · intro hr
    unfold Regular at hr
    push Not at hr
    obtain ⟨i,hi,hn⟩ := hr
    exact (he _ f g (hc _ i.property)).2 t u hn hi ((hq i).mp hi) (hm _ i.property)

end HodgePair.RealAlg

/-!
# One real variable of quantifier elimination

A finite family of signs in a bounded variable projects to a test using
only finitely many signs in the coefficient ring. The proof eliminates a
polynomial of maximal degree by examining the extrema on sign cells of
its derivative and the other polynomials. Pseudo-remainders recover the
signs at the endpoints, even after specialization drops the degree.
-/
namespace HodgePair.RealAlg
open Polynomial
open scoped Classical

variable {A : Type} [CommRing A]

def Controlled (S : Finset A[X]) : Prop :=
  ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
    ∀ t ∈ Box, ∃ u ∈ Box, Signs S f g t u

variable {p : A[X]} {S : Finset A[X]} {d : ℕ}

lemma eval_endpoints (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      ∀ v : ℝ, (v = -1 ∨ v = 1) → Signs S f g v v := by
  obtain ⟨D,hD⟩ := endpoints S
  refine ⟨D,?_⟩
  rintro f g h v (rfl|rfl)
  · exact (hD f g h).1
  · exact (hD f g h).2

lemma include_top (hp : p.natDegree = d+1) (hs : ∀ q ∈ S, q.natDegree ≤ d+1)
    (prev : ∀ T : Finset A[X], (∀ q ∈ T, q ∈ S ∨ q.natDegree ≤ d) → Controlled T) :
    Controlled (insert p S) := by
  classical
  have hpd : p.derivative.natDegree ≤ d :=
    (natDegree_derivative_le p).trans (by omega)
  obtain ⟨D,hD,hde,hst⟩ := derivatives (d:=d) (insert p.derivative S) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hpd.trans (Nat.le_succ _)
    exact hs q h)
  have hNew : ∀ q ∈ D, q ∈ S ∨ q.natDegree ≤ d := by
    intro q hq
    rcases hde _ hq with h|h
    · rcases Finset.mem_insert.mp h with rfl|h
      · exact Or.inr hpd
      exact Or.inl h
    exact Or.inr h
  obtain ⟨Cr,T,hT,ht,hr⟩ := roots (d:=d) p D (by
    intro q hq
    exact (hNew q hq).elim (hs q) (fun h => h.trans (Nat.le_succ _)))
  obtain ⟨Ct,hCt⟩ := prev T fun q hq => (ht q hq).elim (hNew q) Or.inr
  obtain ⟨Cl,hCl⟩ := prev (insert p.eraseLead S) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact Or.inr (p.eraseLead_natDegree_le.trans (by omega))
    exact Or.inl h)
  obtain ⟨Ce,hCe⟩ := eval_endpoints (insert p D)
  refine ⟨insert p.leadingCoeff ((Cr ∪ Ct) ∪ (Cl ∪ Ce)),?_⟩
  intro f g h t hbox
  have h0 := (h _ (Finset.mem_insert_self _ _)).eq_zero
  have h' := h.mono (Finset.subset_insert _ _)
  have hL := h'.mono Finset.subset_union_left
  have hR := h'.mono Finset.subset_union_right
  by_cases hf : f p.leadingCoeff = 0
  · obtain ⟨u,hu,hS⟩ := hCl f g (hR.mono Finset.subset_union_left) t hbox
    refine ⟨u,hu,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hh
    · rw [map_drop q hf,map_drop q (h0.mp hf)]
      exact hS _ (Finset.mem_insert_self _ _)
    exact hS q (Finset.mem_insert_of_mem hh)
  let Q := fun i : ↥D => i.1.map f
  let R := fun i : ↥D => i.1.map g
  have hi : ∃ i, Q i = (p.map f).derivative ∧ Q i ≠ 0 := by
    let i : ↥D := ⟨p.derivative,hD (Finset.mem_insert_self _ _)⟩
    have he : Q i = (p.map f).derivative := (derivative_map p f).symm
    exact ⟨i,he,he.symm ▸ (derivative_ne_zero.mpr
      (by rw [natDegree_map_of_leadingCoeff_ne_zero f hf,hp]; omega))⟩
  have hC := hCt f g (hL.mono Finset.subset_union_right)
  have hroot := hr f g (hL.mono Finset.subset_union_left)
  have hfit {x y} (hs : Signs T f g x y) : Fits Q R x y :=
    fun i => hs _ (hT i.property)
  have hb : ∀ x ∈ Box, Edge Q x → ∃ y ∈ Box,
      Fits Q R x y ∧ Same ((p.map f).eval x) ((p.map g).eval y) := by
    intro x hx he
    rcases or_assoc.symm.mp he with hv | hn
    · have hem := hCe f g (hR.mono Finset.subset_union_right) x hv
      exact ⟨x,hx,fun i => hem _ (Finset.mem_insert_of_mem i.property),
        hem _ (Finset.mem_insert_self _ _)⟩
    obtain ⟨y,hy,hm⟩ := hC x hx
    exact ⟨y,hy,hfit hm,(hroot x y hm).2 hn⟩
  have ex : ∃ u ∈ Box, Fits Q R t u ∧ Same ((p.map f).eval t) ((p.map g).eval u) := by
    by_cases he : Regular Q t
    · obtain ⟨u,hu,hm⟩ := hC t hbox
      exact add_sign (hst g) hi hb hbox hu ((hroot t u hm).1 he) (hfit hm)
    exact hb t hbox (Or.inr (Or.inr he))
  obtain ⟨u,hu,hm,hp'⟩ := ex
  refine ⟨u,hu,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hh
  · exact hp'
  exact hm ⟨q,hD (Finset.mem_insert_of_mem hh)⟩

lemma projected_degree (d : ℕ) (S : Finset A[X]) (hs : ∀ p ∈ S, p.natDegree ≤ d) :
    Controlled S := by
  classical
  induction d generalizing S with
  | zero =>
    refine ⟨S.image fun p => p.coeff 0,fun f g h t ht => ⟨t,ht,?_⟩⟩
    intro p hp
    have he := h _ (Finset.mem_image_of_mem (fun p : A[X] => p.coeff 0) hp)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hs p hp)),
      Polynomial.map_C,Polynomial.map_C,eval_C,eval_C]
    exact he
  | succ d ih =>
    suffices block : ∀ H : Finset A[X], ∀ T : Finset A[X],
        (∀ q ∈ T, q.natDegree ≤ d ∨ (q ∈ H ∧ q.natDegree = d+1)) → Controlled T by
      apply block S S
      exact fun p hp => or_iff_not_imp_left.mpr fun hn => ⟨hp,by have := hs p hp; omega⟩
    intro H
    induction H using Finset.induction_on with
    | empty =>
      intro T h
      exact ih T (fun p hp => (h p hp).resolve_right (by simp))
    | @insert p H _ hprev =>
      intro T h
      by_cases hb : p ∈ T ∧ p.natDegree = d+1
      · rw [← Finset.insert_erase hb.1]
        apply include_top hb.2
        · intro q hq
          rcases h q (Finset.mem_of_mem_erase hq) with hd|⟨_,hd⟩
          · omega
          exact hd.le
        intro U hu
        apply hprev
        intro q hq
        rcases hu q hq with hm|hd
        · obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hm
          simpa only [Finset.mem_insert,hne,false_or] using h q ht
        exact Or.inl hd
      apply hprev
      intro q hq
      rcases h q hq with hd|⟨hm,hd⟩
      · exact Or.inl hd
      rcases Finset.mem_insert.mp hm with rfl|hh
      · exact (hb ⟨hq,hd⟩).elim
      exact Or.inr ⟨hh,hd⟩

theorem projection (S : Finset A[X]) : Controlled S :=
  projected_degree (S.sup Polynomial.natDegree) S (fun _ hq => Finset.le_sup hq)

end HodgePair.RealAlg

/-! Pass from a bounded coordinate to an arbitrary real coordinate. -/
namespace HodgePair.RealAlg
open Polynomial Set

private lemma parametrize (t : ℝ) :
    ∃ x ∈ Box, 0 < 1-x^2 ∧ x/(1-x^2) = t := by
  let f := fun x : ℝ => x - t*(1-x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : f (-1) < 0 := by norm_num [f]
  have h2 : 0 < f 1 := by norm_num [f]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 1)
    hf.continuousOn (show 0 ∈ Ioo (f (-1)) (f 1) from ⟨h1,h2⟩)
  have hd : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  exact ⟨x,Ioo_subset_Icc_self hx,hd,(div_eq_iff hd.ne').mpr (sub_eq_zero.mp hz)⟩

variable {A : Type} [CommRing A]

lemma homogenize (p : A[X]) :
    ∃ (n : ℕ) (q : A[X]), ∀ f : A →+* ℝ, ∀ x : ℝ, 0 < 1-x^2 →
      (q.map f).eval x = (1-x^2)^n * (p.map f).eval (x/(1-x^2)) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,C a,fun _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m,u,hu⟩ := hp
    obtain ⟨n,v,hv⟩ := hq
    refine ⟨m+n,(1-X^2)^n * u + (1-X^2)^m * v,?_⟩
    intro f x hx
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_one,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_one,
      hu _ _ hx,hv _ _ hx,pow_add]
    ring
  | monomial k c h =>
    obtain ⟨n,u,hu⟩ := h
    refine ⟨n+1,u*X,?_⟩
    intro f x hx
    have e (p : A[X]) (y : ℝ) : ((p*X).map f).eval y = (p.map f).eval y * y := by
      rw [Polynomial.map_mul,eval_mul,Polynomial.map_X,eval_X]
    rw [pow_succ (X : A[X]) k,← mul_assoc (C c),e,e,hu f x hx,pow_succ (1-x^2) n]
    field_simp

/-- Eliminate one unrestricted real variable. The result is a finite list
of signs in the coefficient ring. The list serves for all specializations. -/
theorem project_all (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      ∀ t : ℝ, ∃ u : ℝ, Signs S f g t u := by
  classical
  choose n q h using (homogenize (A:=A))
  obtain ⟨C₀,hc⟩ := projection (insert (1-X^2) (S.image q))
  refine ⟨C₀,?_⟩
  intro f g ha t
  obtain ⟨x,hx,hp,rfl⟩ := parametrize t
  obtain ⟨y,_,hs⟩ := hc f g ha x hx
  have ht : Same (1-x^2) (1-y^2) := by
    simpa using hs _ (Finset.mem_insert_self _ _)
  have hy := ht.1.mp hp
  refine ⟨y/(1-y^2),?_⟩
  intro p hp'
  have he := hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hp'))
  rw [h p f x hp,h p g y hy] at he
  exact (same_mul_pos (pow_pos hp _) (pow_pos hy _)).mp he

end HodgePair.RealAlg

/-!
# Semialgebraic formulas

Parametrize by the real points of a commutative real algebra. A predicate
is definable here if finitely many elements' signs determine its truth.
Closure under quantifying over a real number follows by adjoining an
indeterminate and projecting the signs, with no effective assumptions.
-/
namespace HodgePair.RealAlg
open Polynomial
open scoped Classical

abbrev Point (A : Type) [CommRing A] [Algebra ℝ A] := A →ₐ[ℝ] ℝ

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

def Def (P : Point A → Prop) : Prop :=
  ∃ C₀ : Finset A, ∀ f g : Point A, Agree C₀ f.toRingHom g.toRingHom → (P f ↔ P g)

namespace Def
variable {P Q : Point A → Prop}

lemma congr (h : Def P) (e : ∀ f, P f ↔ Q f) : Def Q := by
  obtain ⟨C₀,h⟩ := h
  exact ⟨C₀,fun f g hs => (e f).symm.trans ((h f g hs).trans (e g))⟩

lemma base (b : Prop) : Def (fun _ : Point A => b) :=
  ⟨∅,fun _ _ _ => Iff.rfl⟩

lemma neg (h : Def P) : Def fun f => ¬ P f := by
  obtain ⟨C₀,h⟩ := h
  exact ⟨C₀,fun f g hs => (h f g hs).not⟩

lemma both (h : Def P) (k : Def Q) : Def fun f => P f ∧ Q f := by
  obtain ⟨C₀,h⟩ := h
  obtain ⟨D,k⟩ := k
  exact ⟨C₀ ∪ D,fun f g hs =>
    and_congr (h f g (hs.mono Finset.subset_union_left)) (k f g (hs.mono Finset.subset_union_right))⟩

lemma either (h : Def P) (k : Def Q) : Def fun f => P f ∨ Q f := by
  obtain ⟨C₀,h⟩ := h
  obtain ⟨D,k⟩ := k
  exact ⟨C₀ ∪ D,fun f g hs =>
    or_congr (h f g (hs.mono Finset.subset_union_left)) (k f g (hs.mono Finset.subset_union_right))⟩

lemma implies (h : Def P) (k : Def Q) : Def fun f => P f → Q f :=
  (h.neg.either k).congr fun _ => or_iff_not_imp_left.trans (by simp)

lemma allFinite {I : Type} [Finite I] {R : Point A → I → Prop}
    (h : ∀ i, Def (fun f => R f i)) : Def fun f => ∀ i, R f i := by
  let _ := Fintype.ofFinite I
  choose C₀ hc using h
  refine ⟨Finset.univ.biUnion C₀,fun f g hs => forall_congr' fun i => hc i f g ?_⟩
  exact hs.mono (fun c hm => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩)

lemma someFinite {I : Type} [Finite I] {R : Point A → I → Prop}
    (h : ∀ i, Def (fun f => R f i)) : Def fun f => ∃ i, R f i :=
  (allFinite (R := fun f i => ¬ R f i) (fun i => (h i).neg)).neg.congr fun _ => by simp

lemma lt (a b : A) : Def fun f : Point A => f a < f b := by
  refine ⟨{b-a},?_⟩
  intro f g hs
  have hh : Same (f (b-a)) (g (b-a)) := hs _ (Finset.mem_singleton_self _)
  simpa only [map_sub,sub_pos] using hh.1

lemma le (a b : A) : Def fun f : Point A => f a ≤ f b :=
  (lt b a).neg.congr fun _ => not_lt

lemma eq (a b : A) : Def fun f : Point A => f a = f b :=
  ((le a b).both (le b a)).congr fun _ => le_antisymm_iff.symm

lemma precomp (h : Def P) (i : A →ₐ[ℝ] B) :
    Def fun f : Point B => P (f.comp i) := by
  obtain ⟨C₀,h⟩ := h
  refine ⟨C₀.image i,fun f g hs => h (f.comp i) (g.comp i) ?_⟩
  exact fun c hc => hs _ (Finset.mem_image_of_mem i hc)

noncomputable def extend (f : Point A) (x : ℝ) : Point A[X] :=
  eval₂AlgHom f x (fun _ => Commute.all _ _)

lemma extend_apply (f : Point A) (x : ℝ) (p : A[X]) :
    extend f x p = (p.map f.toRingHom).eval x := by
  rw [Polynomial.eval_map]
  rfl

@[simp] lemma extend_X (f : Point A) (x : ℝ) : extend f x X = x := by
  rw [extend_apply,Polynomial.map_X,eval_X]

@[simp] lemma extend_C (f : Point A) (x : ℝ) :
    (extend f x).comp CAlgHom = f := by
  apply AlgHom.ext
  intro a
  change extend f x (C a) = f a
  rw [extend_apply,Polynomial.map_C,eval_C]
  rfl

lemma ex {R : Point A → ℝ → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (z : B),
      Def fun f : Point B => R (f.comp i) (f z)) :
    Def fun f => ∃ x, R f x := by
  obtain ⟨S,hs⟩ := h A[X] CAlgHom X
  obtain ⟨C₀,hc⟩ := project_all S
  have hw : ∀ f g : Point A, Agree C₀ f.toRingHom g.toRingHom →
      (∃ x, R f x) → ∃ y, R g y := by
    rintro f g hfg ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hc _ _ hfg x
    have he : Agree S (extend f x).toRingHom (extend g y).toRingHom := by
      intro p hp
      change Same (extend f x p) (extend g y p)
      rw [extend_apply,extend_apply]
      exact hy p hp
    have hi := hs (extend f x) (extend g y) he
    simp only [extend_C,extend_X] at hi
    exact ⟨y,hi.mp hx⟩
  exact ⟨C₀,fun f g hfg => ⟨hw f g hfg,hw g f (fun c hc => (hfg c hc).symm)⟩⟩

lemma all {R : Point A → ℝ → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (z : B),
      Def fun f : Point B => R (f.comp i) (f z)) :
    Def fun f => ∀ x, R f x :=
  (ex (R := fun f x => ¬ R f x) (fun _ _ _ i z => (h _ i z).neg)).neg.congr
    fun _ => by simp

end Def
end HodgePair.RealAlg

/-! Real vector quantification and substitution for parameter polynomials. -/
namespace HodgePair.RealAlg
open scoped Classical
variable {A B I : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

namespace Def

private theorem exAux (s : Finset I) :
    ∀ {A : Type} [CommRing A] [Algebra ℝ A] {R : Point A → (I → ℝ) → Prop},
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) →
    Def fun f => ∃ x, (∀ j ∉ s, x j = 0) ∧ R f x := by
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ R h
    refine (h A (AlgHom.id ℝ A) (fun _ => 0)).congr ?_
    intro f
    simp only [map_zero,AlgHom.comp_id,Finset.notMem_empty,not_false_eq_true,forall_const]
    exact ⟨fun hf => ⟨_,fun _ => rfl,hf⟩,fun ⟨x,hx,hf⟩ => (funext hx : x = fun _ => 0) ▸ hf⟩
  | @insert j s hj ih =>
    intro A _ _ R h
    let P (f : Point A) (t : ℝ) := ∃ x : I → ℝ, (∀ i ∉ s, x i = 0) ∧
      R f (Function.update x j t)
    have hp : Def (fun f => ∃ t, P f t) := by
      apply ex
      intro B _ _ i z
      apply ih (R := fun f x => R (f.comp i) (Function.update x j (f z)))
      intro D _ _ l v
      refine (h D (l.comp i) (Function.update v j (l z))).congr ?_
      intro f
      have he : (fun a => f (Function.update v j (l z) a)) =
          Function.update (fun a => f (v a)) j (f (l z)) := by
        funext a
        by_cases ha : a = j
        · subst a; simp
        simp [ha]
      rw [he]
      rfl
    refine hp.congr ?_
    intro f
    constructor
    · rintro ⟨t,x,hx,hr⟩
      refine ⟨_,?_,hr⟩
      intro a ha
      rw [Finset.mem_insert,not_or] at ha
      rw [Function.update_of_ne ha.1,hx a ha.2]
    · rintro ⟨x,hx,hr⟩
      refine ⟨x j,Function.update x j 0,?_,by simpa using hr⟩
      intro a ha
      by_cases h : a = j
      · subst a; simp
      rw [Function.update_of_ne h,hx a (by simp [h,ha])]

theorem exVec [Finite I] {R : Point A → (I → ℝ) → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) :
    Def fun f => ∃ x, R f x := by
  let _ := Fintype.ofFinite I
  exact (exAux (.univ : Finset I) h).congr fun _ => by simp

theorem allVec [Finite I] {R : Point A → (I → ℝ) → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) :
    Def fun f => ∀ x, R f x :=
  (exVec (R := fun f x => ¬ R f x) (fun _ _ _ i z => (h _ i z).neg)).neg.congr
    fun _ => by simp

end Def

def AlgebraicFn (p : (I → ℝ) → ℝ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (a : I → A), ∃ b : A, ∀ f : Point A,
    p (fun i => f (a i)) = f b

namespace AlgebraicFn
variable {p q : (I → ℝ) → ℝ}

lemma const (c : ℝ) : AlgebraicFn (I := I) fun _ => c :=
  fun A _ _ _ => ⟨algebraMap ℝ A c,fun f => (f.commutes c).symm⟩

lemma coord (i : I) : AlgebraicFn (I := I) fun x => x i :=
  fun _ _ _ a => ⟨a i,fun _ => rfl⟩

lemma add (hp : AlgebraicFn p) (hq : AlgebraicFn q) : AlgebraicFn fun x => p x + q x := by
  intro A _ _ a
  obtain ⟨u,hu⟩ := hp A a
  obtain ⟨v,hv⟩ := hq A a
  exact ⟨u+v,fun f => by simp only [hu,hv,map_add]⟩

lemma mul (hp : AlgebraicFn p) (hq : AlgebraicFn q) : AlgebraicFn fun x => p x * q x := by
  intro A _ _ a
  obtain ⟨u,hu⟩ := hp A a
  obtain ⟨v,hv⟩ := hq A a
  exact ⟨u*v,fun f => by simp only [hu,hv,map_mul]⟩

lemma sum {J : Type} [Fintype J] {r : J → (I → ℝ) → ℝ} (h : ∀ j, AlgebraicFn (r j)) :
    AlgebraicFn fun x => ∑ j, r j x := by
  intro A _ _ a
  choose u hu using fun j => h j A a
  exact ⟨∑ j, u j,fun f => by simp only [hu,map_sum]⟩

end AlgebraicFn
end HodgePair.RealAlg

/-! One-dimensional finite sign tests stabilize immediately to either
side of every real point. -/
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

def Tame (P : ℝ → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (z : A), Def (fun f : Point A => P (f z))

def Right (P : ℝ → Prop) (a : ℝ) : Prop :=
  ∃ b, a < b ∧ ∀ x, a < x → x < b → P x

def Left (P : ℝ → Prop) (a : ℝ) : Prop :=
  ∃ b, b < a ∧ ∀ x, b < x → x < a → P x

variable {P Q : ℝ → Prop} {a : ℝ}

theorem Right.and (h : Right P a) (k : Right Q a) : Right (fun x => P x ∧ Q x) a := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨min u v,lt_min hu hv,fun x hx hy => ⟨h _ hx (lt_min_iff.mp hy).1,k _ hx (lt_min_iff.mp hy).2⟩⟩

theorem Right.imp (h : Right P a) (k : ∀ x, P x → Q x) : Right Q a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun x hx hy => k _ (h _ hx hy)⟩

lemma same_connected {s : Set ℝ} (hc : IsPreconnected s)
    (p : ℝ[X]) (h : ∀ x ∈ s, p ≠ 0 → p.eval x ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : Same (p.eval x) (p.eval y) := by
  by_cases he : p = 0
  · subst p; simp only [eval_zero]; exact Same.refl _
  have hn (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) (h₁ : p.eval u < 0) (h₂ : 0 < p.eval v) :
      False := by
    obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hu hv p.continuous.continuousOn
      (show 0 ∈ Icc (p.eval u) (p.eval v) from ⟨h₁.le,h₂.le⟩)
    exact h _ hz he hz'
  rcases lt_or_gt_of_ne (h _ hx he) with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (h _ hy he) with h₂|h₂
  · exact same_neg h₁ h₂
  · exact (hn _ _ hx hy h₁ h₂).elim
  · exact (hn _ _ hy hx h₂ h₁).elim
  · exact same_pos h₁ h₂

lemma finite_signs (h : Tame P) (a : ℝ) :
    ∃ c d, c < a ∧ a < d ∧
      (∀ x ∈ Ioo c a, ∀ y ∈ Ioo c a, P x ↔ P y) ∧
      ∀ x ∈ Ioo a d, ∀ y ∈ Ioo a d, P x ↔ P y := by
  obtain ⟨C₀,hc⟩ := h ℝ[X] X
  let Good := {x : ℝ | ∀ p ∈ C₀, p ≠ 0 → p.eval x ≠ 0}
  have hg : Good ∈ 𝓝[≠] a := by
    apply nhdsNE_le_cofinite
    change ∀ᶠ x in cofinite, ∀ p ∈ C₀, p ≠ 0 → p.eval x ≠ 0
    rw [eventually_all_finset]
    intro p _
    by_cases h : p = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hp : ∀ᶠ x in (cofinite : Filter ℝ), ¬p.IsRoot x :=
      (finite_setOfPred_isRoot h).compl_mem_cofinite
    exact hp.mono fun _ hx _ => hx
  have hconst : ∀ s ⊆ Good, IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, P x ↔ P y := by
    intro s hs hpre x hx y hy
    have he := hc (aeval x) (aeval y) (by
      intro p hp
      change Same (aeval x p) (aeval y p)
      change Same (p.eval x) (p.eval y)
      exact same_connected hpre p (fun z hz => hs hz p hp) hx hy)
    simpa using he
  have hl : Good ∈ 𝓝[<] a := nhdsWithin_mono a (show Iio a ⊆ {a}ᶜ from fun _ h => h.ne) hg
  have hr : Good ∈ 𝓝[>] a := nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun _ h => h.ne') hg
  obtain ⟨c,hc,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨d,hd,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  exact ⟨c,d,hc,hd,hconst _ h₁ isPreconnected_Ioo,hconst _ h₂ isPreconnected_Ioo⟩

lemma Tame.right (h : Tame P) (a : ℝ) : Right P a ∨ Right (fun t => ¬ P t) a := by
  obtain ⟨_,d,_,hd,_,he⟩ := finite_signs h a
  obtain ⟨t,h₁,h₂⟩ := exists_between hd
  by_cases ht : P t
  · exact Or.inl ⟨_,hd,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).mp ht⟩
  exact Or.inr ⟨_,hd,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).not.mp ht⟩

lemma Tame.left (h : Tame P) (a : ℝ) : Left P a ∨ Left (fun t => ¬ P t) a := by
  obtain ⟨c,_,hc,_,he,_⟩ := finite_signs h a
  obtain ⟨t,h₁,h₂⟩ := exists_between hc
  by_cases ht : P t
  · exact Or.inl ⟨_,hc,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).mp ht⟩
  exact Or.inr ⟨_,hc,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).not.mp ht⟩

end HodgePair.RealAlg

/-! Definable functions of one variable and the two local order tests. -/
namespace HodgePair.RealAlg
open Set
variable {g : ℝ → ℝ}

lemma Left.imp {P Q : ℝ → Prop} (h : Left P a) (k : ∀ x, P x → Q x) : Left Q a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun x hx hy => k _ (h _ hx hy)⟩

def RealGraph (g : ℝ → ℝ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x y : A),
    Def (fun f : Point A => g (f x) = f y)

lemma RealGraph.le (h : RealGraph g) {A : Type} [CommRing A] [Algebra ℝ A] (x y : A) :
    Def (fun f : Point A => g (f x) ≤ g (f y)) := by
  have h' : Def (fun f : Point A =>
      ∃ u v : ℝ, g (f x) = u ∧ g (f y) = v ∧ u ≤ v) := by
    apply Def.ex
    intro B _ _ i u
    apply Def.ex
    intro D _ _ j v
    exact (h D (j (i x)) (j u)).both ((h D (j (i y)) v).both (Def.le _ _))
  exact h'.congr fun _ => by simp

lemma RealGraph.right (h : RealGraph g) :
    Tame (fun t => Right (fun u => g t ≤ g u) t) := by
  intro A _ _ t
  unfold Right
  apply Def.ex
  intro B _ _ i v
  refine (Def.lt (i t) v).both ?_
  apply Def.all
  intro D _ _ j u
  exact (Def.lt (j (i t)) u).implies ((Def.lt u (j v)).implies (h.le _ _))

lemma RealGraph.left (h : RealGraph g) :
    Tame (fun t => Left (fun u => g u ≤ g t) t) := by
  intro A _ _ t
  unfold Left
  apply Def.ex
  intro B _ _ i v
  refine (Def.lt v (i t)).both ?_
  apply Def.all
  intro D _ _ j u
  exact (Def.lt (j v) u).implies ((Def.lt u (j (i t))).implies (h.le _ _))

lemma RealGraph.otherRight (h : RealGraph g) (t : ℝ)
    (hn : ¬ Right (fun u => g t ≤ g u) t) : Right (fun u => g u < g t) t := by
  have ht : Tame (fun u => g t ≤ g u) := by
    intro A _ _ u
    exact (h.le (algebraMap ℝ A t) u).congr fun f => by rw [f.commutes]; rfl
  exact ((ht.right t).resolve_left hn).imp fun _ hu => lt_of_not_ge hu

lemma RealGraph.otherLeft (h : RealGraph g) (t : ℝ)
    (hn : ¬ Left (fun u => g u ≤ g t) t) : Left (fun u => g t < g u) t := by
  have ht : Tame (fun u => g u ≤ g t) := by
    intro A _ _ u
    exact (h.le u (algebraMap ℝ A t)).congr fun f => by rw [f.commutes]; rfl
  exact ((ht.left t).resolve_left hn).imp fun _ hu => lt_of_not_ge hu

end HodgePair.RealAlg

/-! Local comparisons in ordered real intervals, without continuity. -/
namespace HodgePair.RealAlg
open Set
variable {a b : ℝ}

lemma order_of_germs (g : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, Left (fun x => g x ≤ g t) t ∧ Right (fun x => g t ≤ g x) t) :
    g a ≤ g b := by
  let s := {x ∈ Icc a b | g a ≤ g x}
  have ha : a ∈ s := ⟨⟨le_rfl,hab⟩,le_rfl⟩
  have hb : b ∈ upperBounds s := fun _ hx => hx.1.2
  let r := sSup s
  have hr : r ∈ Icc a b := ⟨le_csSup ⟨_,hb⟩ ha,csSup_le ⟨_,ha⟩ hb⟩
  obtain ⟨⟨l,hl,h₁⟩,⟨u,hu,h₂⟩⟩ := h r hr
  obtain ⟨t,ht,hlt⟩ := exists_lt_of_lt_csSup (s := s) ⟨_,ha⟩ hl
  have htr : t ≤ r := le_csSup ⟨_,hb⟩ ht
  have hgr : g a ≤ g r := ht.2.trans (htr.eq_or_lt.elim (fun he => he ▸ le_rfl) (h₁ _ hlt))
  rcases hr.2.eq_or_lt with he|hlt'
  · exact he ▸ hgr
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hlt' hu)
  have hxs : x ∈ s := ⟨⟨hr.1.trans hx.le,(lt_min_iff.mp hx').1.le⟩,
    hgr.trans (h₂ x hx (lt_min_iff.mp hx').2)⟩
  exact (hx.not_ge (le_csSup ⟨_,hb⟩ hxs)).elim

/-- Two points of an open interval must fall in each other's assigned neighborhoods.
Only countably many rational subintervals can be chosen. -/
lemma overlap {L R : ℝ → ℝ → Prop} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, Left (L t) t ∧ Right (R t) t) :
    ∃ x y, x < y ∧ L y x ∧ R x y := by
  classical
  have aux (t : Ioo a b) : ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < t.val ∧ t.val < (q.2 : ℝ) ∧
      (∀ x, (q.1 : ℝ) < x → x < t.val → L t.val x) ∧
      ∀ x, t.val < x → x < (q.2 : ℝ) → R t.val x := by
    obtain ⟨⟨l,hl,h₁⟩,⟨u,hu,h₂⟩⟩ := h t t.prop
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hl
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    exact ⟨(p,q),hp',hq,fun x hx => h₁ x (hp.trans hx),fun x hx hy => h₂ x hx (hy.trans hq')⟩
  choose f hf using aux
  by_contra hn
  have hh (x y : Ioo a b) (he : f x = f y) (hxy : x.val < y.val) : False := by
    have hy := hf y
    rw [← he] at hy
    exact hn ⟨x,y,hxy,hy.2.2.1 _ (hf x).1 hxy,(hf x).2.2.2 _ hxy hy.2.1⟩
  have hi : Function.Injective f := by
    intro x y he
    rcases lt_trichotomy x.val y.val with hxy|hxy|hxy
    · exact (hh x y he hxy).elim
    · exact Subtype.ext hxy
    exact (hh y x he.symm hxy).elim
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (Set.countable_coe_iff.mp (hi.countable)))

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set

def Ordered (g : ℝ → ℝ) (s : Set ℝ) := MonotoneOn g s ∨ AntitoneOn g s

theorem RealGraph.monotone {g : ℝ → ℝ} (h : RealGraph g) (a : ℝ) :
    ∃ b, a < b ∧ Ordered g (Ioo a b) := by
  rcases h.left.right a with hl|hl <;> rcases h.right.right a with hr|hr
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    refine ⟨b,hb,.inl ?_⟩
    intro x hx y hy hxy
    exact order_of_germs g hxy fun t ht => hg _ (hx.1.trans_le ht.1) (ht.2.trans_lt hy.2)
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    obtain ⟨x,y,_,hy,hx⟩ := overlap (L := fun t u => g u ≤ g t) (R := fun t u => g u < g t)
      hb fun t ht => ⟨(hg t ht.1 ht.2).1,h.otherRight t (hg t ht.1 ht.2).2⟩
    exact (hx.not_ge hy).elim
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    obtain ⟨x,y,_,hy,hx⟩ := overlap (L := fun t u => g t < g u) (R := fun t u => g t ≤ g u)
      hb fun t ht => ⟨h.otherLeft t (hg t ht.1 ht.2).1,(hg t ht.1 ht.2).2⟩
    exact (hy.not_ge hx).elim
  obtain ⟨b,hb,hg⟩ := hl.and hr
  refine ⟨b,hb,.inr ?_⟩
  intro x hx y hy hxy
  refine neg_le_neg_iff.mp (order_of_germs (fun u => -g u) hxy ?_)
  intro t ht
  obtain ⟨h₁,h₂⟩ := hg t (hx.1.trans_le ht.1) (ht.2.trans_lt hy.2)
  exact ⟨(h.otherLeft t h₁).imp fun _ hu => neg_le_neg hu.le,
    (h.otherRight t h₂).imp fun _ hu => neg_le_neg hu.le⟩

lemma Ordered.mono {g : ℝ → ℝ} {s t : Set ℝ} (h : Ordered g s) (hst : t ⊆ s) :
    Ordered g t := h.imp (·.mono hst) (·.mono hst)

lemma restrict_right {I : Type} [Finite I] {P : I → ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ i, ∃ c, a < c ∧ P i c)
    (d : ∀ i x y, x ≤ y → P i y → P i x) :
    ∃ c, a < c ∧ c ≤ b ∧ ∀ i, P i c := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ c, a < c ∧ c ≤ b ∧ ∀ i ∈ s, P i c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b,hab,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,hx',hp⟩ := ih
      obtain ⟨y,hy,hi⟩ := h i
      refine ⟨min x y,lt_min hx hy,(min_le_left _ _).trans hx',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact d _ _ _ (min_le_right _ _) hi
      exact d _ _ _ (min_le_left _ _) (hp j hj)
  obtain ⟨c,hc,h₁,h₂⟩ := aux .univ
  exact ⟨c,hc,h₁,fun i => h₂ i (Finset.mem_univ _)⟩

end HodgePair.RealAlg

/-!
# Simultaneous selection of extrema of compact fibers

Subsequent minimizations are over the minimizing set of the preceding
ones. After doing this for each scalar coordinate there is at most one
point in each fiber. No uniqueness of a minimizer is assumed.
-/
namespace HodgePair.RealAlg
open Set
open scoped Classical
variable {I : Type} [Finite I]

structure Family (S : ℝ → Set (I → ℝ)) : Prop where
  compact : ∀ t, IsCompact (S t)
  formula : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (t : A) (x : I → A),
    Def fun f : Point A => (fun i => f (x i)) ∈ S (f t)

namespace Family

variable {S : ℝ → Set (I → ℝ)} {p : (I → ℝ) → ℝ}

def best (S : ℝ → Set (I → ℝ)) (p : (I → ℝ) → ℝ) (t : ℝ) :=
  {x ∈ S t | ∀ y ∈ S t, p x ≤ p y}

lemma improve (h : Family S) (hp : AlgebraicFn p) (hc : Continuous p) :
    Family (best S p) := by
  constructor
  · intro t
    have he : best S p t = S t ∩ ⋂ y ∈ S t, {x | p x ≤ p y} := by
      ext x
      simp [best]
    rw [he]
    exact (h.compact t).inter_right (isClosed_biInter fun y _ => isClosed_le hc continuous_const)
  intro A _ _ t x
  refine (h.formula A t x).both ?_
  apply Def.allVec
  intro B _ _ i y
  refine (h.formula B (i t) y).implies ?_
  obtain ⟨u,hu⟩ := hp B (i ∘ x)
  obtain ⟨v,hv⟩ := hp B y
  exact (Def.le u v).congr fun f => by rw [← hu,← hv]; rfl

omit [Finite I] in
lemma achieve (h : Family S) (hc : Continuous p) (t : ℝ) (ht : (S t).Nonempty) :
    (best S p t).Nonempty := by
  obtain ⟨x,hx,hi⟩ := (h.compact t).exists_isMinOn ht hc.continuousOn
  exact ⟨x,hx,fun y hy => hi hy⟩

lemma narrow (h : Family S) (s : Finset I) :
    ∃ T : ℝ → Set (I → ℝ), Family T ∧ (∀ t, T t ⊆ S t) ∧
      (∀ t, (S t).Nonempty → (T t).Nonempty) ∧
      ∀ t, ∀ x ∈ T t, ∀ y ∈ T t, ∀ i ∈ s, x i = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,h,fun _ => Subset.rfl,fun _ => id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T,k,hsub,hn,he⟩ := ih
    refine ⟨best T (fun x => x i),k.improve (.coord i) (continuous_apply i),
      fun t _ hx => hsub t hx.1,fun t ht => k.achieve (continuous_apply i) t (hn t ht),?_⟩
    intro t x hx y hy j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    exact he t x hx.1 y hy.1 _ hj

lemma unique (h : Family S) :
    ∃ T : ℝ → Set (I → ℝ), Family T ∧ (∀ t, T t ⊆ S t) ∧
      (∀ t, (S t).Nonempty → (T t).Nonempty) ∧ ∀ t, (T t).Subsingleton := by
  let _ := Fintype.ofFinite I
  obtain ⟨T,k,hsub,hn,he⟩ := h.narrow .univ
  exact ⟨T,k,hsub,hn,fun t x hx y hy => funext fun i => he t x hx y hy i (Finset.mem_univ _)⟩

lemma select (h : Family S) :
    ∃ z : ℝ → I → ℝ, (∀ t, (S t).Nonempty → z t ∈ S t) ∧
      ∀ p, AlgebraicFn p → RealGraph (fun t => p (z t)) := by
  obtain ⟨T,k,hsub,hn,he⟩ := h.unique
  let z : ℝ → I → ℝ := fun t => if ht : (T t).Nonempty then ht.choose else 0
  have hz (t) (ht : (T t).Nonempty) : z t ∈ T t := by
    simp only [z,dif_pos ht]
    exact ht.choose_spec
  refine ⟨z,fun t ht => hsub t (hz t (hn t ht)),?_⟩
  intro p hp A _ _ t u
  have hf : Def (fun f : Point A => ∃ x ∈ T (f t), p x = f u) := by
    apply Def.exVec
    intro B _ _ i x
    obtain ⟨v,hv⟩ := hp B x
    exact (k.formula B (i t) x).both ((Def.eq v (i u)).congr fun f => by rw [hv]; rfl)
  have hm : Def (fun f : Point A => (T (f t)).Nonempty) := by
    unfold Set.Nonempty
    apply Def.exVec
    intro B _ _ i x
    exact k.formula B (i t) x
  have h0 : Def (fun f : Point A => p 0 = f u) :=
    (Def.eq (algebraMap ℝ A (p 0)) u).congr fun f => by rw [f.commutes]; rfl
  refine (hf.either (hm.neg.both h0)).congr ?_
  intro f
  constructor
  · rintro (⟨x,hx,hy⟩|⟨hx,hy⟩)
    · change p (z (f t)) = f u
      rw [he _ (hz _ ⟨x,hx⟩) hx]
      exact hy
    simpa only [z,dif_neg hx] using hy
  intro ht
  by_cases hx : (T (f t)).Nonempty
  · exact Or.inl ⟨_,hz _ hx,ht⟩
  exact Or.inr ⟨hx,by simpa only [z,dif_neg hx] using ht⟩

end Family
end HodgePair.RealAlg

/-! Select a point on each small positive level, minimizing a given cost.
The coordinates and the value are simultaneously monotone. -/
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I]
variable {F G : (I → ℝ) → ℝ}

structure LevelPath (F G : (I → ℝ) → ℝ) (z : ℝ → I → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  level : ∀ t ∈ Ioo 0 d, F (z t) = t
  least : ∀ t ∈ Ioo 0 d, ∀ x, F x = t → G (z t) ≤ G x
  coords : ∀ i, Ordered (fun t => z t i) (Ioo 0 d)
  cost : MonotoneOn (fun t => G (z t)) (Ioo 0 d)

/-- When the cost is zero on the zero set, it gets uniformly small near level zero. -/
lemma small_values {E : Type} [TopologicalSpace E] {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x)
    (hz : ∀ x, f x = 0 → g x = 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x, f x < δ → g x < r := by
  let K := {x | f x ≤ 1} ∩ {x | r ≤ g x}
  have hc : IsCompact K := hk.inter_right (isClosed_le continuous_const hg)
  rcases K.eq_empty_or_nonempty with he|he
  · refine ⟨1,one_pos,fun x hx => lt_of_not_ge fun h => ?_⟩
    have hy : x ∈ K := ⟨hx.le,h⟩
    exact Set.notMem_empty _ (he ▸ hy)
  obtain ⟨x,hx,hi⟩ := hc.exists_isMinOn he hf.continuousOn
  have hpos : 0 < f x := (hn x).lt_of_ne fun h =>
    hr.not_ge ((show r ≤ g x from hx.2).trans_eq (hz x h.symm))
  exact ⟨f x,hpos,fun y hy => lt_of_not_ge fun h => hy.not_ge (hi ⟨hy.le.trans hx.1,h⟩)⟩

omit [Fintype I] in
lemma levelFamily (hf : Continuous F) (af : AlgebraicFn F) (hk : IsCompact {x | F x ≤ 1}) :
    Family (fun t => {x | F x = t ∧ t ≤ 1}) := by
  constructor
  · intro t
    exact hk.of_isClosed_subset ((isClosed_eq hf continuous_const).inter isClosed_const)
      (fun _ hx => le_trans hx.1.le hx.2)
  intro A _ _ t x
  obtain ⟨u,hu⟩ := af A x
  exact ((Def.eq u t).both (Def.le t 1)).congr fun f => by
    simp only [mem_ofPred_eq,hu,map_one]

theorem level_path (hf : Continuous F) (af : AlgebraicFn F)
    (hg : Continuous G) (ag : AlgebraicFn G)
    (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x) (hn' : ∀ x, 0 ≤ G x)
    (hz : ∀ x, F x = 0 → G x = 0)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ z d, LevelPath F G z d := by
  have H := levelFamily hf af hk
  obtain ⟨z,hz',hdef⟩ := (H.improve ag hg).select
  obtain ⟨b,hb,ho⟩ := (hdef G ag).monotone 0
  obtain ⟨d,hd,hd',hc⟩ := restrict_right
    (P := fun i c => Ordered (fun t => z t i) (Ioo 0 c))
    (lt_min (lt_min hb h₁) one_pos)
    (fun i => (hdef _ (.coord i)).monotone 0)
    (fun _ _ _ h hx => hx.mono (Ioo_subset_Ioo_right h))
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hd₃,hd₄⟩ := le_min_iff.mp hd₁
  have hmin (t) (ht : t ∈ Ioo 0 d) :
      F (z t) = t ∧ ∀ y, F y = t → G (z t) ≤ G y := by
    obtain ⟨x,hx⟩ := intermediate_value_univ x₀ x₁ hf (show t ∈ Icc (F x₀) (F x₁) from
      ⟨h₀.trans_le ht.1.le,ht.2.le.trans hd₄⟩)
    have hm := hz' t (H.achieve hg t ⟨x,hx,ht.2.le.trans hd₂⟩)
    exact ⟨hm.1.1,fun y hy => hm.2 y ⟨hy,ht.2.le.trans hd₂⟩⟩
  refine ⟨z,d,hd,hd₂,fun t ht => (hmin t ht).1,fun t ht => (hmin t ht).2,hc,?_⟩
  rcases ho.mono (Ioo_subset_Ioo_right hd₃) with hm|hm
  · exact hm
  intro x hx y _ _
  refine le_trans (le_of_not_gt fun hp => ?_) (hn' (z y))
  obtain ⟨δ,hδ,hs⟩ := small_values hf hg hk hn hz hp
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hx.1 hδ)
  obtain ⟨htx,htδ⟩ := lt_min_iff.mp hu
  have htt : t ∈ Ioo 0 d := ⟨ht,htx.trans hx.2⟩
  exact (hs (z t) ((hmin t htt).1.trans_lt htδ)).not_ge (hm htt hx htx.le)

end HodgePair.RealAlg

/-! An increasing bound for the variation, normalized to tend to zero. -/
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {z : ℝ → I → ℝ} {d : ℝ}

structure Gauge (S : ℝ → ℝ) (d : ℝ) : Prop where
  zero : S 0 = 0
  mono : MonotoneOn S (Ico 0 d)
  small : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Ico 0 δ, S t < ε

lemma variation {K : Set (I → ℝ)} (hk : IsCompact K)
    (hz : ∀ t ∈ Ioo 0 d, z t ∈ K)
    (ho : ∀ i, Ordered (fun t => z t i) (Ioo 0 d)) :
    ∃ R : ℝ → ℝ, BddBelow (R '' Ioo 0 d) ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ R t - R s := by
  classical
  have ha (i : I) : ∃ p : (I → ℝ) → ℝ, Continuous p ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → p (z t) - p (z s) = ‖(z t - z s) i‖ := by
    rcases ho i with h|h
    · refine ⟨fun x => x i,continuous_apply i,fun s hs t ht hst => ?_⟩
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h hs ht hst))]
    refine ⟨fun x => -x i,(continuous_apply i).neg,fun s hs t ht hst => ?_⟩
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (h hs ht hst))]
    ring
  choose p hp he using ha
  let f (x) := ∑ i, p i x
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hp i
  refine ⟨fun t => f (z t),(hk.image hf).bddBelow.mono ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,hz t ht,rfl⟩
  intro s hs t ht hst
  unfold f
  rw [← Finset.sum_sub_distrib]
  simp_rw [fun i => he i s hs t ht hst]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    fun i => Finset.single_le_sum (f := fun j => ‖(z t - z s) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma normalize_variation (hd : 0 < d) {R : ℝ → ℝ} (hb : BddBelow (R '' Ioo 0 d))
    (h : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ R t - R s) :
    ∃ S, Gauge S d ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ S t - S s := by
  let L := sInf (R '' Ioo 0 d)
  let S (t : ℝ) := if 0 < t then R t - L else 0
  have hs (t) (ht : t ∈ Ioo 0 d) : S t = R t - L := if_pos ht.1
  have hl (t) (ht : t ∈ Ioo 0 d) : L ≤ R t := csInf_le hb (mem_image_of_mem R ht)
  have hh (s) (h₁ : s ∈ Ioo 0 d) (t) (h₂ : t ∈ Ioo 0 d) (hst : s ≤ t) :
      ‖z t - z s‖ ≤ S t - S s := by
    rw [hs _ h₁,hs _ h₂,sub_sub_sub_cancel_right]
    exact h s h₁ t h₂ hst
  have hm : MonotoneOn S (Ico 0 d) := by
    intro s hs' t ht hst
    rcases hs'.1.eq_or_lt with he|he
    · subst s
      simp only [S,lt_self_iff_false,↓reduceIte]
      split
      · exact sub_nonneg.mpr (hl _ ⟨by assumption,ht.2⟩)
      exact le_rfl
    exact sub_nonneg.mp ((norm_nonneg _).trans
      (hh _ ⟨he,hs'.2⟩ _ ⟨he.trans_le hst,ht.2⟩ hst))
  refine ⟨S,⟨by simp [S],hm,?_⟩,hh⟩
  intro ε hε
  obtain ⟨_,⟨v,hv,rfl⟩,hu⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ioo.mpr hd).image R) (show L < ε + L from lt_add_of_pos_left _ hε)
  refine ⟨v,hv.1,fun t ht => ?_⟩
  have hv' : S v < ε := by rw [hs v hv]; exact sub_lt_iff_lt_add.mpr hu
  exact lt_of_le_of_lt (hm ⟨ht.1,ht.2.trans hv.2⟩ ⟨hv.1.le,hv.2⟩ ht.2.le) hv'

end HodgePair.RealAlg

/-!
# Variation along a choice of points in level sets

The selector z need not be continuous. For nearby levels s and t,
either z(s) is near z(t) and the derivative estimate at z(t) applies,
or the distance of the chosen points is large compared with |s - t|.
This gives a local comparison that extends across the interval.
-/
namespace HodgePair.RealAlg
open Set Filter Asymptotics
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℝ} {z : ℝ → E} {S : ℝ → ℝ} {d u v K : ℝ}

lemma point_bound {x : E} (hf : DifferentiableAt ℝ F x)
    (hK : ‖fderiv ℝ F x‖ ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ y, ‖y - x‖ < ρ → ‖F y - F x‖ ≤ (K + ε) * ‖y - x‖ := by
  have hl := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf.hasFDerivAt) he
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨ρ,hρ,fun y hy => ?_⟩
  have hm : ‖F y - F x - (fderiv ℝ F x) (y-x)‖ ≤ ε * ‖y-x‖ :=
    hb (show y ∈ Metric.ball x ρ by rwa [Metric.mem_ball,dist_eq_norm])
  have ha := ((fderiv ℝ F x).le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rw [add_mul,add_comm (K * _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hm ha)

lemma chosen_bound (hf : Differentiable ℝ F)
    (hz : ∀ t ∈ Ioo 0 d, F (z t) = t)
    {t : ℝ} (ht : t ∈ Ioo 0 d) (hK : ‖fderiv ℝ F (z t)‖ ≤ K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 d ∧ |s - t| ≤ (K + ε) * ‖z s - z t‖ := by
  obtain ⟨ρ,hρ,hb⟩ := point_bound (hf _) hK he
  filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t (mul_pos he hρ)] with s hs hs'
  refine ⟨hs,?_⟩
  rcases lt_or_ge ‖z s - z t‖ ρ with h|h
  · simpa only [hz s hs,hz t ht,Real.norm_eq_abs] using hb (z s) h
  rw [Metric.mem_ball,Real.dist_eq] at hs'
  exact hs'.le.trans (mul_le_mul (le_add_of_nonneg_left ((norm_nonneg _).trans hK))
    h hρ.le (add_nonneg ((norm_nonneg _).trans hK) he.le))

lemma secant (hf : Differentiable ℝ F)
    (hz : ∀ t ∈ Ioo 0 d, F (z t) = t)
    (hs : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ S t - S s)
    (hu : u ∈ Ioo 0 d) (hv : v ∈ Ioo 0 d) (huv : u ≤ v)
    (hK : ∀ t ∈ Icc u v, ‖fderiv ℝ F (z t)‖ ≤ K) :
    v - u ≤ K * (S v - S u) := by
  have hc : 0 ≤ K := (norm_nonneg _).trans (hK u ⟨le_rfl,huv⟩)
  have haux (ε : ℝ) (he : 0 < ε) : v - u ≤ (K+ε) * (S v - S u) := by
    let g (t : ℝ) := (K+ε)*S t - t
    have hg : g u ≤ g v := by
      apply order_of_germs _ huv
      intro t ht
      have ht' : t ∈ Ioo 0 d := ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
      have hb := chosen_bound hf hz ht' (hK t ht) he
      obtain ⟨l,hl,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (show {s | s ∈ Ioo 0 d ∧ |s - t| ≤ (K+ε) * ‖z s - z t‖} ∈ 𝓝[<] t from
          nhdsWithin_le_nhds hb)
      obtain ⟨r,hr,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (show {s | s ∈ Ioo 0 d ∧ |s - t| ≤ (K+ε) * ‖z s - z t‖} ∈ 𝓝[>] t from
          nhdsWithin_le_nhds hb)
      refine ⟨⟨l,hl,?_⟩,⟨r,hr,?_⟩⟩
      · intro s hls hst
        obtain ⟨h₀,h₃⟩ := h₁ (show s ∈ Ioo l t from ⟨hls,hst⟩)
        rw [abs_of_neg (sub_neg.mpr hst),norm_sub_rev] at h₃
        have := h₃.trans (mul_le_mul_of_nonneg_left (hs _ h₀ _ ht' hst.le) (add_nonneg hc he.le))
        unfold g
        linarith only [this]
      intro s hts hsr
      obtain ⟨h₀,h₃⟩ := h₂ (show s ∈ Ioo t r from ⟨hts,hsr⟩)
      rw [abs_of_pos (sub_pos.mpr hts)] at h₃
      have := h₃.trans (mul_le_mul_of_nonneg_left (hs _ ht' _ h₀ hts.le) (add_nonneg hc he.le))
      unfold g
      linarith only [this]
    unfold g at hg
    linarith only [hg]
  have hh : Tendsto (fun ε => (K + ε) * (S v - S u)) (𝓝[>] (0 : ℝ)) (𝓝 (K * (S v - S u))) := by
    simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := K) |>.add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0))).mul
        (tendsto_const_nhds (x := S v - S u))
  exact ge_of_tendsto hh (eventually_mem_nhdsWithin.mono fun ε hε => haux ε hε)

end HodgePair.RealAlg

/-!
# Uniform slope control near a compact zero set

Inspired by K. Kurdyka, On gradients of functions definable in o-minimal
structures (1998), Theorem 1. This form for discrete descent only needs
one-sided estimates on increments, with no differentiation of a selected
path and no regularity of the zero set.
-/
namespace HodgePair.RealAlg
open Set

variable {E : Type}
variable {F G : E → ℝ} {d C : ℝ} {S : ℝ → ℝ}

structure Slope (F G : E → ℝ) (C : ℝ) (S : ℝ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  gauge : Gauge S d
  bound : ∀ x, F x < d → ∀ u, 0 ≤ u → u ≤ F x →
    F x - u ≤ C * Real.sqrt (G x) * (S (F x) - S u)

lemma Slope.positive (h : Slope F G C S d) (x : E) (hx : F x ∈ Ioo 0 d) :
    0 < G x := by
  by_contra! hn
  have h' := h.bound _ hx.2 0 le_rfl hx.1.le
  rw [Real.sqrt_eq_zero_of_nonpos hn,mul_zero,zero_mul,sub_zero] at h'
  exact hx.1.not_ge h'

lemma secant_zero {K v u : ℝ} (hs : Gauge S d) (hv : v ∈ Ioo 0 d)
    (hk : 0 ≤ K) (h : ∀ w, 0 < w → w ≤ v → v - w ≤ K * (S v - S w))
    (hu : 0 ≤ u) (huv : u ≤ v) : v - u ≤ K * (S v - S u) := by
  rcases hu.eq_or_lt with rfl|hu
  · apply le_of_forall_pos_le_add
    intro ε hε
    let t := min ε v
    have ht : 0 < t := lt_min hε hv.1
    have htv : t ≤ v := min_le_right _ _
    have hm := hs.mono (show (0:ℝ) ∈ Ico 0 d from ⟨le_rfl,hv.1.trans hv.2⟩)
      (show t ∈ Ico 0 d from ⟨ht.le,htv.trans_lt hv.2⟩) ht.le
    have ha := (h t ht htv).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hm (S v)) hk)
    linarith only [ha,show t ≤ ε from min_le_left _ _]
  exact h _ hu huv

variable {I : Type} [Fintype I]

theorem slope_control {f g : (I → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (af : AlgebraicFn f)
    (hg : Continuous g) (ag : AlgebraicFn g)
    (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x) (hn' : ∀ x, 0 ≤ g x)
    (hz : ∀ x, f x = 0 → g x = 0)
    (hC : 0 ≤ C) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.sqrt (g x))
    {x₀ x₁} (h₀ : f x₀ = 0) (h₁ : 0 < f x₁) :
    ∃ S d, Slope f g C S d := by
  obtain ⟨z,d,h⟩ := level_path hf.continuous af hg ag hk hn hn' hz h₀ h₁
  have hK (t) (ht : t ∈ Ioo 0 d) : z t ∈ {x | f x ≤ 1} :=
    (h.level t ht).trans_le (ht.2.le.trans h.small)
  obtain ⟨R,hb,hR⟩ := variation hk hK h.coords
  obtain ⟨S,hs,hS⟩ := normalize_variation h.pos hb hR
  refine ⟨S,d,h.pos,h.small,hs,?_⟩
  intro x hx u hu hu'
  rcases (hn x).eq_or_lt with he|he
  · have he' := le_antisymm (hu'.trans he.ge) hu
    rw [he',← he,sub_self,sub_self,mul_zero]
  have hv : f x ∈ Ioo 0 d := ⟨he,hx⟩
  refine secant_zero hs hv (mul_nonneg hC (Real.sqrt_nonneg _)) ?_ hu hu'
  intro w hw hw'
  refine secant hf h.level hS ⟨hw,hw'.trans_lt hx⟩ hv hw' ?_
  intro t ht
  have ht' : t ∈ Ioo 0 d := ⟨hw.trans_le ht.1,ht.2.trans_lt hx⟩
  exact (hbound _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((h.cost ht' hv ht.2).trans (h.least _ hv x rfl))) hC)

end HodgePair.RealAlg

/-! Real polynomial expressions together with the calculus facts we need. -/
namespace HodgePair.RealAlg
variable {I : Type} [Fintype I]

structure PolyFn (p : (I → ℝ) → ℝ) : Prop where
  alg : AlgebraicFn p
  smooth : ContDiff ℝ (1+1) p
  linear : ∀ v, AlgebraicFn fun x => fderiv ℝ p x v

namespace PolyFn
variable {p q : (I → ℝ) → ℝ}

lemma diff (hp : PolyFn p) : Differentiable ℝ p :=
  hp.smooth.differentiable (by decide)

lemma deriv (hp : PolyFn p) : ContDiff ℝ 1 (fderiv ℝ p) :=
  (contDiff_succ_iff_fderiv.mp hp.smooth).2.2

lemma const (c : ℝ) : PolyFn (I := I) fun _ => c := by
  refine ⟨.const c,contDiff_const,fun v => ?_⟩
  simpa using (AlgebraicFn.const (I := I) 0)

lemma coord (i : I) : PolyFn (I := I) fun x => x i := by
  refine ⟨.coord i,contDiff_apply ℝ ℝ i,fun v => ?_⟩
  simp_rw [(hasFDerivAt_apply (𝕜 := ℝ) i (F' := fun _ : I => ℝ) _).fderiv]
  exact .const (v i)

lemma add (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x + q x := by
  refine ⟨hp.alg.add hq.alg,hp.smooth.add hq.smooth,fun v => ?_⟩
  simp_rw [fderiv_fun_add (hp.diff _) (hq.diff _),add_apply]
  exact (hp.linear v).add (hq.linear v)

lemma mul (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x * q x := by
  refine ⟨hp.alg.mul hq.alg,hp.smooth.mul hq.smooth,fun v => ?_⟩
  simp_rw [fderiv_fun_mul (hp.diff _) (hq.diff _),add_apply,
    smul_apply,smul_eq_mul]
  exact (hp.alg.mul (hq.linear v)).add (hq.alg.mul (hp.linear v))

lemma neg (hp : PolyFn p) : PolyFn fun x => -p x := by
  simpa only [neg_one_mul] using (const (-1)).mul hp

lemma sub (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x - q x := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma pow (hp : PolyFn p) (k : ℕ) : PolyFn fun x => p x ^ k := by
  induction k with
  | zero => simpa using (const (I := I) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hp

lemma sum {J : Type} {r : J → (I → ℝ) → ℝ} (s : Finset J) (h : ∀ j ∈ s, PolyFn (r j)) :
    PolyFn fun x => ∑ j ∈ s, r j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

end PolyFn
end HodgePair.RealAlg

/-!
# The coordinate gradient

Use the sup norm on the product, and the Euclidean squared length as
cost. The two estimates comparing them suffice for the iteration.
-/
noncomputable section
namespace HodgePair.RealAlg
open Set
open scoped Classical
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

def grad (F : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) :=
  fderiv ℝ F x (Pi.single i 1)

def cost (F : (I → ℝ) → ℝ) (x : I → ℝ) := ∑ i, (grad F x i)^2

lemma cost_nonneg (F : (I → ℝ) → ℝ) (x) : 0 ≤ cost F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma PolyFn.grad_continuous (h : PolyFn F) : Continuous (grad F) :=
  continuous_pi fun _ => h.deriv.continuous.clm_apply continuous_const

lemma PolyFn.cost_continuous (h : PolyFn F) : Continuous (cost F) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp h.grad_continuous).pow 2

lemma PolyFn.cost_alg (h : PolyFn F) : AlgebraicFn (cost F) := by
  unfold cost
  apply AlgebraicFn.sum
  intro i
  simp only [sq,grad]
  exact (h.linear _).mul (h.linear _)

lemma min_grad (hn : ∀ x, 0 ≤ F x) (x) (hx : F x = 0) : grad F x = 0 := by
  have hmin : IsLocalMin F x := Filter.Eventually.of_forall fun y => hx.trans_le (hn y)
  funext i
  simp [grad,hmin.fderiv_eq_zero]

lemma min_cost (hn : ∀ x, 0 ≤ F x) (x) (hx : F x = 0) : cost F x = 0 := by
  simp [cost,min_grad hn x hx]

lemma coord_bound (F : (I → ℝ) → ℝ) (x) (i) :
    ‖grad F x i‖ ≤ Real.sqrt (cost F x) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => (grad F x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma grad_bound (F : (I → ℝ) → ℝ) (x) : ‖grad F x‖ ≤ Real.sqrt (cost F x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (coord_bound F x)

lemma coord_expansion (F : (I → ℝ) → ℝ) (x v) :
    fderiv ℝ F x v = ∑ i, v i * grad F x i := by
  have he : ∑ i, (v i) • (Pi.single i 1 : I → ℝ) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = fderiv ℝ F x (∑ i, v i • (Pi.single i 1 : I → ℝ)) := by rw [he]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,grad]

lemma grad_eval (F : (I → ℝ) → ℝ) (x) :
    fderiv ℝ F x (grad F x) = cost F x := by
  simp only [coord_expansion,cost,sq]

lemma norm_bound (F : (I → ℝ) → ℝ) (x) :
    ‖fderiv ℝ F x‖ ≤ (Fintype.card I : ℝ) * Real.sqrt (cost F x) := by
  refine (fderiv ℝ F x).opNorm_le_bound (by positivity) fun v => ?_
  rw [coord_expansion]
  calc
    _ ≤ ∑ i, ‖v i * grad F x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖v‖ * Real.sqrt (cost F x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (coord_bound F x i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

lemma PolyFn.slope (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ S d, Slope F (cost F) (Fintype.card I : ℝ) S d :=
  slope_control h.diff h.alg h.cost_continuous h.cost_alg hk hn (cost_nonneg F)
    (min_cost hn) (by positivity) (norm_bound F) h₀ h₁

end HodgePair.RealAlg
end

/-! A uniform quadratic remainder estimate in a neighborhood of a compact set. -/
namespace HodgePair.RealAlg
open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

lemma compact_taylor {F : E → ℝ} (hf : Differentiable ℝ F)
    (h₂ : ContDiff ℝ 1 (fderiv ℝ F)) {K : Set E} (hk : IsCompact K) :
    ∃ B > (0:ℝ), ∀ x ∈ K, ∀ y, ‖y-x‖ ≤ 1 →
      F y - F x - fderiv ℝ F x (y-x) ≤ B * ‖y-x‖^2 := by
  let D := fderiv ℝ F
  have hc : Continuous (fderiv ℝ D) := h₂.continuous_fderiv one_ne_zero
  obtain ⟨M,hm⟩ := (hk.cthickening (r := 1)).exists_bound_of_continuousOn
    (f := fderiv ℝ D) hc.continuousOn
  let B := max 1 M
  have hb : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨B,hb,?_⟩
  intro x hx y hy
  have hbound (z) (hz : z ∈ closedBall x 1) : ‖fderiv ℝ D z‖ ≤ B :=
    (hm z (closedBall_subset_cthickening hx 1 hz)).trans (le_max_right _ _)
  have hd (z) (hz : z ∈ closedBall x ‖y-x‖) : ‖D z - D x‖ ≤ B * ‖y-x‖ := by
    have hz' := closedBall_subset_closedBall hy hz
    have hi := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z _ => h₂.differentiable_one z) hbound (mem_closedBall_self zero_le_one) hz'
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hi.trans (mul_le_mul_of_nonneg_left hz hb.le)
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (fun z _ => hf z) hd (mem_closedBall_self (norm_nonneg _))
    (show y ∈ closedBall x ‖y-x‖ by rw [mem_closedBall,dist_eq_norm])
  rw [Real.norm_eq_abs,mul_assoc,← sq] at he
  exact (le_abs_self _).trans he

lemma step_size {A B : ℝ} (hb : 0 < B) :
    ∃ τ > (0:ℝ), τ * A ≤ 1 ∧ B * τ ≤ 1/2 := by
  let M := max 1 A
  have hm : 0 < M := one_pos.trans_le (le_max_left _ _)
  let τ := min (1/M) ((1/2)/B)
  have ht : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨τ,ht,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (show A ≤ M from le_max_right _ _) ht.le).trans
      ((le_div_iff₀ hm).mp (min_le_left _ _))
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp (min_le_right _ _)

end HodgePair.RealAlg

/-! A fixed positive step decreases the polynomial by at least half
the predicted first-order decrease, uniformly on the compact sublevel. -/
noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

def step (F : (I → ℝ) → ℝ) (τ : ℝ) (x : I → ℝ) := x - τ • grad F x

omit [Fintype I] in
lemma step_sub (F : (I → ℝ) → ℝ) (τ : ℝ) (x) : step F τ x - x = -(τ • grad F x) := by
  simp [step]

lemma step_norm (F : (I → ℝ) → ℝ) {τ : ℝ} (ht : 0 < τ) (x) :
    ‖step F τ x - x‖ = τ * ‖grad F x‖ := by
  rw [step_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]

lemma step_dist (F : (I → ℝ) → ℝ) {τ : ℝ} (ht : 0 < τ) (x) :
    dist x (step F τ x) ≤ τ * Real.sqrt (cost F x) := by
  rw [dist_comm,dist_eq_norm,step_norm F ht]
  exact mul_le_mul_of_nonneg_left (grad_bound F x) ht.le

lemma PolyFn.decrease (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) :
    ∃ τ > (0:ℝ), ∀ x, F x ≤ 1 → τ/2 * cost F x ≤ F x - F (step F τ x) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (f := grad F) h.grad_continuous.continuousOn
  obtain ⟨B,hB,hb⟩ := compact_taylor h.diff h.deriv hk
  obtain ⟨τ,ht,h₁,h₂⟩ := step_size (A := A) hB
  refine ⟨τ,ht,fun x hx => ?_⟩
  have hd : ‖step F τ x - x‖ ≤ 1 := by
    rw [step_norm F ht]
    exact (mul_le_mul_of_nonneg_left (hA x hx) ht.le).trans h₁
  have ha := hb x hx _ hd
  have hlin : fderiv ℝ F x (step F τ x - x) = -(τ * cost F x) := by
    rw [step_sub,map_neg,map_smul,grad_eval,smul_eq_mul]
  rw [hlin,step_norm F ht] at ha
  have hc := cost_nonneg F x
  have hs : ‖grad F x‖^2 ≤ cost F x :=
    (pow_le_pow_left₀ (norm_nonneg _) (grad_bound F x) 2).trans_eq (Real.sq_sqrt hc)
  have hu : B * (τ * ‖grad F x‖)^2 ≤ τ/2 * cost F x := by
    calc
      _ = (B * τ) * τ * ‖grad F x‖^2 := by ring
      _ ≤ (1/2) * τ * cost F x := mul_le_mul (mul_le_mul_of_nonneg_right h₂ ht.le)
        hs (sq_nonneg _) (by positivity)
      _ = _ := by ring
  linarith only [ha,hu]

end HodgePair.RealAlg
end

/-!
# Convergence and continuity of a discrete retraction

We allow a discontinuous length bound L. Continuity follows by
performing a fixed finite number of steps and estimating both tails
near a single starting point.
-/
namespace HodgePair.RealAlg
open Filter Set
open scoped Topology
variable {E : Type} [MetricSpace E]

structure Descent (F : E → ℝ) (T : E → E) (L : E → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  valid : Continuous F
  step : Continuous T
  nonneg : ∀ x, 0 ≤ F x
  fix : ∀ x, F x = 0 → T x = x
  dec : ∀ x, F x < d → F (T x) ≤ F x
  strict : ∀ x, F x < d → T x = x → F x = 0
  length : ∀ x, F x < d → 0 ≤ L x
  drop : ∀ x, F x < d → dist x (T x) ≤ L x - L (T x)
  tail : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x, F x < δ → L x < ε

namespace Descent
variable {F L : E → ℝ} {T : E → E} {d : ℝ} {x : E}

lemma energy (h : Descent F T L d) (hx : F x < d) (n : ℕ) : F (T^[n] x) ≤ F x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (h.dec _ (ih.trans_lt hx)).trans ih

lemma length_bound (h : Descent F T L d) (hx : F x < d) (m n : ℕ) (hmn : m ≤ n) :
    dist (T^[m] x) (T^[n] x) ≤ L (T^[m] x) - L (T^[n] x) := by
  induction n,hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    refine (dist_triangle _ (T^[n] x) _).trans ?_
    have hh := h.drop _ ((h.energy hx n).trans_lt hx)
    linarith only [ih,hh]

lemma cauchy (h : Descent F T L d) (hx : F x < d) : CauchySeq (fun n => T^[n] x) := by
  let a (n : ℕ) := L (T^[n] x)
  have hanti : Antitone a := fun m n hmn =>
    sub_nonneg.mp (dist_nonneg.trans (h.length_bound hx m n hmn))
  have hb : BddBelow (range a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact h.length _ ((h.energy hx n).trans_lt hx)
  refine cauchySeq_of_le_tendsto_0' (fun n => a n - ⨅ i, a i) ?_ ?_
  · intro m n hmn
    exact (h.length_bound hx m n hmn).trans (sub_le_sub_left (ciInf_le hb n) _)
  simpa only [sub_self] using (tendsto_atTop_ciInf hanti hb).sub
    (tendsto_const_nhds (x := ⨅ i, a i))

variable {r : E → E}

lemma target (h : Descent F T L d) (hx : F x < d) {u : E}
    (hr : Tendsto (fun n => T^[n] x) atTop (𝓝 u)) : F u = 0 := by
  have he : F u ≤ F x :=
    le_of_tendsto (h.valid.continuousAt.tendsto.comp hr) (Eventually.of_forall (h.energy hx))
  apply h.strict u (he.trans_lt hx)
  refine tendsto_nhds_unique (h.step.continuousAt.tendsto.comp hr) ?_
  have hs := hr.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,Function.iterate_succ_apply'] using hs

lemma remainder (h : Descent F T L d) (hx : F x < d) {u : E}
    (hr : Tendsto (fun n => T^[n] x) atTop (𝓝 u)) (m : ℕ) :
    dist (T^[m] x) u ≤ L (T^[m] x) := by
  refine le_of_tendsto (tendsto_const_nhds.dist hr) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (h.length_bound hx m n hn).trans
    (sub_le_self _ (h.length _ ((h.energy hx n).trans_lt hx)))

lemma continuous_limit (h : Descent F T L d)
    (hr : ∀ y, F y < d → Tendsto (fun n => T^[n] y) atTop (𝓝 (r y))) (hx : F x < d) :
    ContinuousAt r x := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,hl⟩ := h.tail (ε/3) he
  have ht := h.valid.continuousAt.tendsto.comp (hr x hx)
  rw [h.target hx (hr x hx)] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have hy := h.step.iterate m
  filter_upwards [h.valid.continuousAt.eventually (gt_mem_nhds hx),
    (h.valid.comp hy).continuousAt.eventually (gt_mem_nhds hm),
    hy.continuousAt.eventually (Metric.ball_mem_nhds (T^[m] x) he)] with y fy fy' dy
  have hy' := (h.remainder fy (hr y fy) m).trans_lt (hl _ fy')
  have hx' := (h.remainder hx (hr x hx) m).trans_lt (hl _ hm)
  rw [dist_comm] at hy'
  exact lt_of_le_of_lt (dist_triangle4 (r y) (T^[m] y) (T^[m] x) (r x))
    (by linarith only [hy',hx',dy])

end Descent
end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

lemma PolyFn.descent (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ T L d, Descent F T L d := by
  obtain ⟨τ,hτ,hstep⟩ := h.decrease hk
  obtain ⟨S,d,hs⟩ := h.slope hk hn h₀ h₁
  let C := (Fintype.card I : ℝ)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  let T := step F τ
  let L := fun x => 2*C*S (F x)
  have hfix (x) (hx : F x = 0) : T x = x := by
    simp [T,step,min_grad hn x hx]
  have hdec (x) (hx : F x < d) : F (T x) ≤ F x := by
    have hm := hstep x (hx.le.trans hs.small)
    exact sub_nonneg.mp ((mul_nonneg (by positivity) (cost_nonneg F x)).trans hm)
  have hl (x) (hx : F x < d) : 0 ≤ S (F x) :=
    hs.gauge.zero.symm.trans_le (hs.gauge.mono ⟨le_rfl,hs.pos⟩ ⟨hn x,hx⟩ (hn x))
  refine ⟨T,L,d,hs.pos,h.smooth.continuous,continuous_id.sub
    ((show Continuous (fun _ : I → ℝ => τ) from continuous_const).smul h.grad_continuous),hn,hfix,hdec,?_,
    fun x hx => mul_nonneg (by positivity) (hl x hx),?_,?_⟩
  · intro x hx he
    rcases (hn x).eq_or_lt with hz|hz
    · exact hz.symm
    have ha : τ/2 * cost F x ≤ F x - F (T x) := hstep _ (hx.le.trans hs.small)
    rw [he,sub_self] at ha
    exact ((mul_pos (show 0 < τ/2 by positivity) (hs.positive x ⟨hz,hx⟩)).not_ge ha).elim
  · intro x hx
    rcases (hn x).eq_or_lt with hz|hz
    · simp [hfix x hz.symm]
    have ha := hstep x (hx.le.trans hs.small)
    have hb := hs.bound x hx (F (T x)) (hn _) (hdec x hx)
    have hp : 0 < Real.sqrt (cost F x) := Real.sqrt_pos.mpr (hs.positive x ⟨hz,hx⟩)
    refine (step_dist F hτ x).trans ?_
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = 2 * (τ/2 * cost F x) := by rw [mul_assoc,← sq,Real.sq_sqrt (cost_nonneg F x)]; ring
      _ ≤ 2 * (C * Real.sqrt (cost F x) * (S (F x) - S (F (T x)))) :=
        mul_le_mul_of_nonneg_left (ha.trans hb) (by norm_num)
      _ = _ := by unfold L; ring
  intro ε hε
  have hcp : 0 < 2*C+1 := by positivity
  obtain ⟨δ,hδ,hm⟩ := hs.gauge.small _ (div_pos hε hcp)
  refine ⟨min d δ,lt_min hs.pos hδ,?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := lt_min_iff.mp hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (hl x hx)) ((lt_div_iff₀' hcp).mp (hm _ ⟨hn x,hx'⟩))

end HodgePair.RealAlg

/-! Extension to a globally continuous ambient map, including the cases
of an empty zero set or an identically vanishing polynomial. -/
namespace HodgePair.RealAlg
open Filter Set
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F L : E → ℝ} {T : E → E} {d : ℝ}

def Retracts {A : Type} [TopologicalSpace A] (X : Set A) : Prop :=
  ∃ (U : Set A) (r : A → A), Continuous r ∧ IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

lemma Descent.retracts (h : Descent F T L d) : Retracts {x | F x = 0} := by
  classical
  have hlim (x : E) : ∃ u, F x < d → Tendsto (fun n => T^[n] x) atTop (𝓝 u) := by
    by_cases hx : F x < d
    · obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (h.cauchy hx)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun hp => (hx hp).elim⟩
  choose r hr using hlim
  let w (x) := max 0 (min 1 (2 - 3 * F x / d))
  have hw : Continuous w := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul h.valid).div_const d)))
  have h₁ (x) (hx : F x < d/3) : w x = 1 := by
    have ht : 3 * F x / d ≤ 1 := (div_le_iff₀ h.pos).mpr (by linarith)
    unfold w
    rw [min_eq_left (by linarith : 1 ≤ 2 - 3 * F x / d),max_eq_right zero_le_one]
  have hc : Continuous (fun x => w x • r x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : F x < d
    · exact hw.continuousAt.smul (h.continuous_limit hr hx)
    have hh : 2*d/3 < F x := by linarith [h.pos]
    refine (continuousAt_const (y := (0:E))).congr ?_
    filter_upwards [h.valid.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    have ht : 2 ≤ 3 * F y / d := (le_div_iff₀ h.pos).mpr (by linarith)
    have hw₀ : w y = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))
    rw [hw₀,zero_smul]
  have hp := h.pos
  refine ⟨{x | F x < d/3},fun x => w x • r x,hc,isOpen_lt h.valid continuous_const,
    fun x hx => (show F x = 0 from hx).trans_lt (by positivity),?_,?_⟩
  · intro x hx
    change F x = 0 at hx
    change w x • r x = x
    rw [h₁ x (by linarith),one_smul]
    have ha := hr x (hx.trans_lt hp)
    simp only [Function.iterate_fixed (h.fix x hx)] at ha
    exact tendsto_nhds_unique ha tendsto_const_nhds
  intro x hx
  change F x < d/3 at hx
  change F (w x • r x) = 0
  rw [h₁ x hx,one_smul]
  exact h.target (by linarith : F x < d) (hr x (by linarith))

variable {I : Type} [Fintype I]

theorem PolyFn.retracts {f : (I → ℝ) → ℝ} (h : PolyFn f)
    (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x) : Retracts {x | f x = 0} := by
  by_cases hx : ∃ x, f x = 0
  · obtain ⟨x,hx⟩ := hx
    by_cases hy : ∃ y, 0 < f y
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨T,L,d,hd⟩ := h.descent hk hn hx hy
      exact hd.retracts
    exact ⟨univ,id,continuous_id,isOpen_univ,subset_univ _,fun _ _ => rfl,
      fun z _ => le_antisymm (le_of_not_gt (fun hz => hy ⟨z,hz⟩)) (hn z)⟩
  exact ⟨∅,id,continuous_id,isOpen_empty,fun z hz => (hx ⟨z,hz⟩).elim,
    fun _ _ => rfl,fun _ hy => hy.elim⟩

end HodgePair.RealAlg

/-! Real coordinates and complex polynomial expressions. -/
noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I J : Type}

def pack (v : I × Bool → ℝ) (i : I) : ℂ := ⟨v (i,true),v (i,false)⟩
def unpack (x : I → ℂ) (a : I × Bool) := if a.2 then (x a.1).re else (x a.1).im

lemma continuous_pack : Continuous (pack (I := I)) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun v : I × Bool → ℝ => (v (i,true),v (i,false))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact Complex.equivRealProdCLM.symm.continuous.comp hc

lemma continuous_unpack : Continuous (unpack (I := I)) := by
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact Complex.continuous_im.comp (continuous_apply i)
  exact Complex.continuous_re.comp (continuous_apply i)

@[simp] lemma pack_unpack (x : I → ℂ) : pack (unpack x) = x := by
  funext i
  rfl

lemma Retracts.transfer {X : Set (I → ℂ)} (h : Retracts (pack ⁻¹' X)) : Retracts X := by
  obtain ⟨U,r,hc,ho,hs,h₁,h₂⟩ := h
  have ha (x) (hx : x ∈ X) : unpack x ∈ pack ⁻¹' X := by simpa
  refine ⟨unpack ⁻¹' U,fun x => pack (r (unpack x)),
    continuous_pack.comp (hc.comp continuous_unpack),ho.preimage continuous_unpack,
    fun x hx => hs (ha x hx),fun x hx => ?_,fun x hx => h₂ _ hx⟩
  simp only [h₁ _ (ha x hx),pack_unpack]

variable [Fintype I]

def CPoly (p : (I → ℝ) → ℂ) :=
  (PolyFn fun x => (p x).re) ∧ PolyFn fun x => (p x).im

namespace CPoly

variable {p q : (I → ℝ) → ℂ}

lemma const (c : ℂ) : CPoly (I := I) fun _ => c := ⟨.const _,.const _⟩

lemma packed (i : I) : CPoly (fun v : I × Bool → ℝ => pack v i) :=
  ⟨.coord (i,true),.coord (i,false)⟩

lemma conj (hp : CPoly p) : CPoly fun x => star (p x) := ⟨hp.1,hp.2.neg⟩

lemma add (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x + q x :=
  ⟨hp.1.add hq.1,hp.2.add hq.2⟩

lemma sub (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x - q x :=
  ⟨hp.1.sub hq.1,hp.2.sub hq.2⟩

lemma mul (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x * q x :=
  ⟨(hp.1.mul hq.1).sub (hp.2.mul hq.2),(hp.1.mul hq.2).add (hp.2.mul hq.1)⟩

lemma sq (hp : CPoly p) : PolyFn fun x => Complex.normSq (p x) :=
  (hp.1.mul hp.1).add (hp.2.mul hp.2)

lemma sum {r : J → (I → ℝ) → ℂ} (s : Finset J) (h : ∀ j ∈ s, CPoly (r j)) :
    CPoly fun x => ∑ j ∈ s, r j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

lemma eval {z : (I → ℝ) → J → ℂ} (h : ∀ j, CPoly (fun x => z x j))
    (p : MvPolynomial J ℂ) : CPoly fun x => MvPolynomial.eval (z x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (h j)

end CPoly
end HodgePair.RealAlg
end

/-! Packaging a finite system of real or complex polynomial equations
as the zero set of a single nonnegative real polynomial. -/
noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {P Q : (I → ℝ) → Prop}

def Penalty (P : (I → ℝ) → Prop) : Prop :=
  ∃ f : (I → ℝ) → ℝ, PolyFn f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ P x

lemma CPoly.penalty {p : (I → ℝ) → ℂ} (h : CPoly p) : Penalty (fun x => p x = 0) :=
  ⟨_,h.sq,fun _ => Complex.normSq_nonneg _,fun _ => Complex.normSq_eq_zero⟩

lemma Penalty.both (h : Penalty P) (k : Penalty Q) : Penalty (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,hn,he⟩ := h
  obtain ⟨g,hg,hm,hh⟩ := k
  exact ⟨_,hf.add hg,fun x => add_nonneg (hn x) (hm x),fun x =>
    (add_eq_zero_iff_of_nonneg (hn x) (hm x)).trans (and_congr (he x) (hh x))⟩

lemma Penalty.all {J : Type} [Fintype J] {R : (I → ℝ) → J → Prop}
    (h : ∀ j, Penalty fun x => R x j) : Penalty (fun x => ∀ j, R x j) := by
  choose f hf hn he using h
  refine ⟨fun x => ∑ j, f j x,PolyFn.sum _ fun j _ => hf j,
    fun x => Finset.sum_nonneg fun j _ => hn j x,fun x => ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j x)]
  simp only [Finset.mem_univ,forall_const,he]

lemma Penalty.finite {J : Type} (s : Finset J) {R : (I → ℝ) → J → Prop}
    (h : ∀ j ∈ s, Penalty fun x => R x j) : Penalty (fun x => ∀ j ∈ s, R x j) := by
  classical
  simpa only [Subtype.forall] using
    (Penalty.all (R := fun x (j : s) => R x j.val) (fun j => h j j.prop))

lemma Penalty.sphere (h : Penalty P) :
    Retracts {x : I → ℝ | (∑ i, x i ^ 2) = 1 ∧ P x} := by
  obtain ⟨f,hf,hn,he⟩ := h
  let r (x : I → ℝ) := (∑ i, x i ^ 2) - 1
  have hr : PolyFn r := (PolyFn.sum (r := fun i (x : I → ℝ) => x i ^ 2)
    Finset.univ (fun i _ => (PolyFn.coord i).pow 2)).sub (.const 1)
  let F (x : I → ℝ) := r x ^ 2 + f x
  have hh : PolyFn F := (hr.pow 2).add hf
  have hc : IsCompact {x | F x ≤ 1} := by
    refine (isCompact_closedBall (0 : I → ℝ) 2).of_isClosed_subset
      (isClosed_le hh.smooth.continuous continuous_const) ?_
    intro x hx
    have h₂ : (∑ i, x i ^ 2) ≤ 2 := by
      change ((∑ i, x i ^ 2) - 1)^2 + f x ≤ 1 at hx
      nlinarith [hn x,sq_nonneg ((∑ i, x i ^ 2)-2)]
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have h₃ := Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have ht : {x : I → ℝ | (∑ i, x i ^ 2) = 1 ∧ P x} = {x | F x = 0} := by
    ext x
    simp only [mem_ofPred_eq,F,add_eq_zero_iff_of_nonneg (sq_nonneg _) (hn x),
      sq_eq_zero_iff,r,sub_eq_zero,he]
  rw [ht]
  exact hh.retracts hc (fun x => add_nonneg (sq_nonneg _) (hn x))

end HodgePair.RealAlg
end

/-!
# Equations for a projective algebraic set in projector coordinates

Each nonzero column must represent the matrix itself. Clear the column
norm squared in this condition so it is automatic on zero columns.
Impose the homogeneous equations even on zero columns and a single
unit-sphere equation to exclude the zero matrix.
-/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1 (sum_mul_star_ne_zero projPt_eq_iff)
open OMA.R_wp_hodge_conjecture_R1_H3_R3 (eval_smul)
open Set
variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Forms (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

def col (x : HSpace n) (j : Fin (n+1)) := fun i => x (i,j)

def energy {I : Type} [Fintype I] (v : I → ℂ) := ∑ i, v i * star (v i)

def residual (x : HSpace n) (j : Fin (n+1)) (a : Coord n) :=
  x a * energy (col x j) - col x j a.1 * star (col x j a.2)

lemma finitely_many (S : Set (Forms n)) :
    ∃ T : Finset (Forms n), ↑T ⊆ S ∧
      ∀ z, (∀ p ∈ T, MvPolynomial.eval z p = 0) → ∀ p ∈ S, MvPolynomial.eval z p = 0 := by
  have hfg : (Ideal.span S).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨T,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Forms n) S).mp hfg
  refine ⟨T,ht,?_⟩
  intro z hz
  have hh : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval z) := by
    rw [show Ideal.span S = Ideal.span (↑T : Set (Forms n)) from he]
    exact Ideal.span_le.mpr fun p hp => hz p hp
  exact fun _ hp => hh (Ideal.subset_span hp)

lemma energy_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : energy (projPt z) = 1 := by
  let D := ∑ i, z i * star (z i)
  have hd : D ≠ 0 := sum_mul_star_ne_zero hz
  have he (a : Coord n) : projPt z a * star (projPt z a) =
      z a.1 * star (z a.1) * (z a.2 * star (z a.2)) / (D * star D) := by
    change z a.1 * star (z a.2) / D * star (z a.1 * star (z a.2) / D) = _
    rw [star_div₀,star_mul,star_star,div_mul_div_comm]
    ring
  unfold energy
  simp_rw [he]
  rw [← Finset.sum_div,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  have hstar : star D = D := by
    unfold D
    simp only [star_sum,star_mul,star_star]
  change D * D / (D * star D) = _
  rw [hstar,div_self (mul_ne_zero hd hd)]

lemma col_proj (z : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    ∃ c : ℂ, col (projPt z) j = c • z := by
  refine ⟨star (z j) / energy z,?_⟩
  funext i
  simp only [col,projPt,Pi.smul_apply,smul_eq_mul,energy]
  ring

lemma residual_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (j : Fin (n+1)) (a : Coord n) :
    residual (projPt z) j a = 0 := by
  unfold residual
  by_cases hc : col (projPt z) j = 0
  · simp [hc,energy]
  obtain ⟨c,he⟩ := col_proj z j
  have hne : c ≠ 0 := fun h => hc (by rw [he,h,zero_smul])
  have hp := (projPt_eq_iff hc hz).mpr ⟨c,hne,fun i => by rw [he]; rfl⟩
  have hq := congrFun hp a
  change col (projPt z) j a.1 * star (col (projPt z) j a.2) / energy (col (projPt z) j)
    = projPt z a at hq
  exact sub_eq_zero.mpr ((div_eq_iff (sum_mul_star_ne_zero hc)).mp hq).symm

theorem column_test {X : Set (HSpace n)} (h : ProjAlg n X) :
    ∃ T : Finset (Forms n), ∀ x, x ∈ X ↔ energy x = 1 ∧
      (∀ j a, residual x j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col x j) p = 0 := by
  obtain ⟨S,hom,mem⟩ := h
  obtain ⟨T,ht,he⟩ := finitely_many S
  refine ⟨T,fun x => ?_⟩
  rw [mem]
  constructor
  · rintro ⟨z,hz,rfl,hp⟩
    refine ⟨energy_proj hz,residual_proj hz,fun j p hpt => ?_⟩
    obtain ⟨c,hc⟩ := col_proj z j
    obtain ⟨d,hd⟩ := hom p (ht hpt)
    rw [hc,eval_smul hd,hp p (ht hpt),mul_zero]
  rintro ⟨hs,hr,hp⟩
  have hn : ∃ j, col x j ≠ 0 := by
    by_contra! h₀
    have hx : x = 0 := funext fun a => congrFun (h₀ a.2) a.1
    simp [hx,energy] at hs
  obtain ⟨j,hj⟩ := hn
  refine ⟨col x j,hj,?_,he _ (hp j)⟩
  funext a
  exact (div_eq_iff (sum_mul_star_ne_zero hj)).mpr (sub_eq_zero.mp (hr j a)).symm

end HodgePair.Rel
end

/-! Application to all projective algebraic pairs. -/
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
open HodgePair.RealAlg
open Set
variable {n : ℕ}

lemma unit_coordinate (v : Coord n × Bool → ℝ) :
    energy (pack v) = 1 ↔ (∑ i, v i ^ 2) = 1 := by
  have he : energy (pack v) = ((∑ i, v i ^ 2 : ℝ) : ℂ) := by
    unfold energy
    rw [Fintype.sum_prod_type (fun i : Coord n × Bool => v i ^ 2),Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,Complex.star_def,Complex.mul_conj]
    simp only [Complex.normSq_apply,pack,sq]
  rw [he,Complex.ofReal_eq_one]

lemma residual_poly (j : Fin (n+1)) (a : Coord n) :
    CPoly (fun v : Coord n × Bool → ℝ => residual (pack v) j a) := by
  have hc (i : Fin (n+1)) : CPoly (fun v : Coord n × Bool → ℝ => col (pack v) j i) :=
    CPoly.packed (i,j)
  have he : CPoly (fun v : Coord n × Bool → ℝ => energy (col (pack v) j)) :=
    CPoly.sum _ fun i _ => (hc i).mul (hc i).conj
  exact ((CPoly.packed a).mul he).sub ((hc a.1).mul (hc a.2).conj)

theorem projector_retracts {X : Set (HSpace n)} (h : ProjAlg n X) :
    HasRetraction X := by
  obtain ⟨T,ht⟩ := column_test h
  let P (v : Coord n × Bool → ℝ) :=
    (∀ j a, residual (pack v) j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col (pack v) j) p = 0
  have hp : Penalty P := by
    apply Penalty.both
    · exact Penalty.all (fun j => Penalty.all (fun a => (residual_poly j a).penalty))
    refine Penalty.all (fun j => Penalty.finite T (fun p _ => ?_))
    exact (CPoly.eval (z := fun v : Coord n × Bool → ℝ => col (pack v) j)
      (fun i => CPoly.packed (i,j)) p).penalty
  have he : pack ⁻¹' X = {v | (∑ i, v i ^ 2) = 1 ∧ P v} := by
    ext v
    rw [mem_preimage,ht,unit_coordinate]
    rfl
  have hx : Retracts (pack ⁻¹' X) := by rw [he]; exact hp.sphere
  obtain ⟨U,r,hc,ho,hs,hf,hr⟩ := hx.transfer
  exact ⟨U,⟨r,hc⟩,ho,hs,hf,hr⟩

theorem relative_comparison : OMA.R_wp_hodge_conjecture_R1_H3_R3.H2 :=
  comparison (fun _ _ => projector_retracts)

end HodgePair.Rel

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R3.H2 :=
  HodgePair.Rel.relative_comparison
