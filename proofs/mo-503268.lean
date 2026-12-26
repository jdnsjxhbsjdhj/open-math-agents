import OMAStatements.S_mo_503268
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace OMA.Proof503268.Part2

open scoped BigOperators TensorProduct DirectSum
open OMA.S_mo_503268

/-! ### Section 1: Simplicial vertex-map identities and `StdSimplex` nonemptiness -/

def baseVertex (k : ℕ) : StdSimplex k :=
  ⟨fun i => if i = 0 then 1 else 0,
   ⟨fun i => by dsimp; split_ifs <;> norm_num,
    by simp⟩⟩

lemma pushSimplex_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (g : Fin (b + 1) → Fin (c + 1)) :
    (pushSimplex g).comp (pushSimplex f) = pushSimplex (g ∘ f) := by
  ext t r
  change ∑ q ∈ Finset.univ.filter (fun q => g q = r),
      (∑ p ∈ Finset.univ.filter (fun p => f p = q), t.1 p) =
    ∑ p ∈ Finset.univ.filter (fun p => g (f p) = r), t.1 p
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun p => g (f p) = r))
    (t := Finset.univ.filter (fun q => g q = r))
    (g := f)]
  · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨fun h => ⟨h.symm ▸ hq, h⟩, fun h => h.2⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp

lemma pushSimplex_id {a : ℕ} :
    pushSimplex (id : Fin (a + 1) → Fin (a + 1)) = ContinuousMap.id _ := by
  ext t i
  change ∑ p ∈ Finset.univ.filter (fun p : Fin (a + 1) => p = i), t.1 p = t.1 i
  rw [Finset.sum_filter, Finset.sum_ite_eq' Finset.univ i t.1, if_pos (Finset.mem_univ i)]

lemma pushSimplex_cast_rfl {a : ℕ} :
    pushSimplex (Fin.cast (rfl : a + 1 = a + 1)) = ContinuousMap.id _ :=
  pushSimplex_id

lemma faceMap_comp_le {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j) :
    (faceMap (k + 1) j.succ).comp (faceMap k i) =
    (faceMap (k + 1) i.castSucc).comp (faceMap k j) := by
  simp only [faceMap, pushSimplex_comp]
  congr 1
  funext m
  ext
  simp only [Function.comp_apply]
  have hij' : i.val ≤ j.val := hij
  by_cases hm1 : m.val < i.val
  · have h1 : m.castSucc < i := hm1
    have h2 : m.castSucc < j := lt_of_lt_of_le hm1 hij'
    rw [Fin.succAbove_of_castSucc_lt i m h1, Fin.succAbove_of_castSucc_lt j m h2]
    have h3 : m.castSucc.castSucc < j.succ := by simp [Fin.lt_def]; omega
    have h4 : m.castSucc.castSucc < i.castSucc := by simp [Fin.lt_def]; omega
    rw [Fin.succAbove_of_castSucc_lt j.succ _ h3, Fin.succAbove_of_castSucc_lt i.castSucc _ h4]
  · by_cases hm2 : m.val < j.val
    · have h1 : i ≤ m.castSucc := by simp [Fin.le_def]; omega
      have h2 : m.castSucc < j := hm2
      rw [Fin.succAbove_of_le_castSucc i m h1, Fin.succAbove_of_castSucc_lt j m h2]
      have h3 : m.succ.castSucc < j.succ := by simp [Fin.lt_def]; omega
      have h4 : i.castSucc ≤ m.castSucc.castSucc := by simp [Fin.le_def]; omega
      rw [Fin.succAbove_of_castSucc_lt j.succ _ h3, Fin.succAbove_of_le_castSucc i.castSucc _ h4]
      simp
    · have h1 : i ≤ m.castSucc := by simp [Fin.le_def]; omega
      have h2 : j ≤ m.castSucc := by simp [Fin.le_def]; omega
      rw [Fin.succAbove_of_le_castSucc i m h1, Fin.succAbove_of_le_castSucc j m h2]
      have h3 : j.succ ≤ m.succ.castSucc := by simp [Fin.le_def]; omega
      have h4 : i.castSucc ≤ m.succ.castSucc := by simp [Fin.le_def]; omega
      rw [Fin.succAbove_of_le_castSucc j.succ _ h3, Fin.succAbove_of_le_castSucc i.castSucc _ h4]

/-! ### Section 2: Finite fiber helpers and linearity of `lfBoundary`, `cochainDiff`, `capProduct`-/

lemma mul_finsum_int {α : Type*} (r : ℤ) (f : α → ℤ) :
    r * (∑ᶠ a, f a) = ∑ᶠ a, r * f a := by
  by_cases hr : r = 0
  · subst hr; simp
  · by_cases hf : (Function.support f).Finite
    · rw [finsum_eq_sum _ hf]
      have hrf : (Function.support (fun a => r * f a)).Finite :=
        hf.subset fun a ha => by
          simp only [Function.mem_support, ne_eq] at ha ⊢
          exact fun h0 => ha (mul_eq_zero_of_right r h0)
      rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
      · rw [Finset.mul_sum]
      · intro a ha
        simp only [Function.mem_support, ne_eq] at ha
        exact hf.mem_toFinset.mpr fun h0 => ha (mul_eq_zero_of_right r h0)
    · have hrf : ¬ (Function.support (fun a => r * f a)).Finite := by
        intro hfin
        apply hf
        refine hfin.subset fun a ha => ?_
        simp only [Function.mem_support, ne_eq] at ha ⊢
        exact mul_ne_zero hr ha
      rw [finsum_of_infinite_support hf, finsum_of_infinite_support hrf, mul_zero]

lemma finite_fiber_of_lf {M : Type*} [TopologicalSpace M] {a b : ℕ}
    (c : LFChainSubmodule M b) (g : C(StdSimplex a, StdSimplex b)) (τ : SingSimplex M a) :
    Set.Finite {σ : SingSimplex M b | c.1 σ ≠ 0 ∧ σ.comp g = τ} := by
  obtain ⟨U, _, hxU, hfin⟩ := c.2 (τ (baseVertex a))
  refine hfin.subset fun σ hσ => ⟨hσ.1, τ (baseVertex a), ?_, hxU⟩
  exact ⟨g (baseVertex a), congrArg (fun f : SingSimplex M a => f (baseVertex a)) hσ.2⟩

lemma finite_support_ite_lf {M : Type*} [TopologicalSpace M] {a b : ℕ}
    (c : LFChainSubmodule M b) (g : C(StdSimplex a, StdSimplex b)) (τ : SingSimplex M a)
    (w : SingSimplex M b → ℤ) :
    (Function.support fun σ : SingSimplex M b =>
      @ite ℤ (σ.comp g = τ) (Classical.propDecidable _) (w σ * c.1 σ) 0).Finite := by
  refine (finite_fiber_of_lf c g τ).subset fun σ hσ => ?_
  simp only [Function.mem_support, ne_eq] at hσ
  by_cases h : σ.comp g = τ
  · rw [if_pos h] at hσ
    exact ⟨fun hc => hσ (mul_eq_zero_of_right _ hc), h⟩
  · rw [if_neg h] at hσ
    exact (hσ rfl).elim

lemma finite_support_ite_lf_one {M : Type*} [TopologicalSpace M] {a b : ℕ}
    (c : LFChainSubmodule M b) (g : C(StdSimplex a, StdSimplex b)) (τ : SingSimplex M a) :
    (Function.support fun σ : SingSimplex M b =>
      @ite ℤ (σ.comp g = τ) (Classical.propDecidable _) (c.1 σ) 0).Finite := by
  simpa using finite_support_ite_lf c g τ (fun _ => 1)

lemma lfBoundaryNat_add {M : Type*} [TopologicalSpace M] (k : ℕ)
    (c₁ c₂ : LFChainSubmodule M (k + 1)) :
    lfBoundaryNat k (c₁ + c₂) = lfBoundaryNat k c₁ + lfBoundaryNat k c₂ := by
  apply Subtype.ext
  funext τ
  simp only [lfBoundaryNat, lfBoundaryFun, Submodule.coe_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add]
  congr 1
  have h1 := finite_support_ite_lf_one c₁ (faceMap k j) τ
  have h2 := finite_support_ite_lf_one c₂ (faceMap k j) τ
  rw [← finsum_add_distrib h1 h2]
  refine finsum_congr fun σ => ?_
  by_cases h : σ.comp (faceMap k j) = τ <;> simp [h]

lemma lfBoundaryNat_smul {M : Type*} [TopologicalSpace M] (k : ℕ)
    (r : ℤ) (c : LFChainSubmodule M (k + 1)) :
    lfBoundaryNat k (r • c) = r • lfBoundaryNat k c := by
  apply Subtype.ext
  funext τ
  simp only [lfBoundaryNat, lfBoundaryFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [mul_finsum_int]
  refine finsum_congr fun σ => ?_
  by_cases h : σ.comp (faceMap k j) = τ <;> simp [h]

noncomputable def lfBoundaryNatLinear (M : Type*) [TopologicalSpace M] (k : ℕ) :
    LFChainSubmodule M (k + 1) →ₗ[ℤ] LFChainSubmodule M k where
  toFun := lfBoundaryNat k
  map_add' := lfBoundaryNat_add k
  map_smul' := lfBoundaryNat_smul k

lemma lfBoundary_add (M : Type*) [TopologicalSpace M] (k : ℤ)
    (c₁ c₂ : LFChain M (k + 1)) :
    lfBoundary M k (c₁ + c₂) = lfBoundary M k c₁ + lfBoundary M k c₂ := by
  cases k with
  | ofNat m => exact lfBoundaryNat_add m c₁ c₂
  | negSucc _ => rfl

lemma lfBoundary_smul (M : Type*) [TopologicalSpace M] (k : ℤ)
    (r : ℤ) (c : LFChain M (k + 1)) :
    lfBoundary M k (r • c) = r • lfBoundary M k c := by
  cases k with
  | ofNat m => exact lfBoundaryNat_smul m r c
  | negSucc _ => rfl

lemma lfBoundary_zero (M : Type*) [TopologicalSpace M] (k : ℤ) :
    lfBoundary M k 0 = 0 := by
  cases k with
  | ofNat m => exact (lfBoundaryNatLinear M m).map_zero
  | negSucc _ => rfl

lemma lfBoundary_neg (M : Type*) [TopologicalSpace M] (k : ℤ) (c : LFChain M (k + 1)) :
    lfBoundary M k (-c) = -lfBoundary M k c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← lfBoundary_add, neg_add_cancel, lfBoundary_zero]

lemma lfBoundary_sub (M : Type*) [TopologicalSpace M] (k : ℤ) (c₁ c₂ : LFChain M (k + 1)) :
    lfBoundary M k (c₁ - c₂) = lfBoundary M k c₁ - lfBoundary M k c₂ := by
  rw [sub_eq_add_neg, lfBoundary_add, lfBoundary_neg, sub_eq_add_neg]

lemma cochainDiffNat_add {M : Type*} [TopologicalSpace M] (k : ℕ)
    (α₁ α₂ : SingSimplex M k → ℤ) :
    cochainDiffNat k (α₁ + α₂) = cochainDiffNat k α₁ + cochainDiffNat k α₂ := by
  funext σ
  simp only [cochainDiffNat, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma cochainDiffNat_smul {M : Type*} [TopologicalSpace M] (k : ℕ)
    (r : ℤ) (α : SingSimplex M k → ℤ) :
    cochainDiffNat k (r • α) = r • cochainDiffNat k α := by
  funext σ
  simp only [cochainDiffNat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma cochainDiff_add (M : Type*) [TopologicalSpace M] (p : ℤ) (α₁ α₂ : Cochain M p) :
    cochainDiff M p (α₁ + α₂) = cochainDiff M p α₁ + cochainDiff M p α₂ := by
  cases p with
  | ofNat k => exact cochainDiffNat_add k α₁ α₂
  | negSucc m =>
    cases m with
    | zero => simp [cochainDiff]
    | succ _ => rfl

lemma cochainDiff_smul (M : Type*) [TopologicalSpace M] (p : ℤ) (r : ℤ) (α : Cochain M p) :
    cochainDiff M p (r • α) = r • cochainDiff M p α := by
  cases p with
  | ofNat k => exact cochainDiffNat_smul k r α
  | negSucc m =>
    cases m with
    | zero => simp [cochainDiff]
    | succ _ => rfl

lemma cochainDiff_zero (M : Type*) [TopologicalSpace M] (p : ℤ) :
    cochainDiff M p 0 = 0 := by
  have h := cochainDiff_smul M p 0 0
  rwa [zero_smul, zero_smul] at h

lemma cochainDiff_neg (M : Type*) [TopologicalSpace M] (p : ℤ) (α : Cochain M p) :
    cochainDiff M p (-α) = -cochainDiff M p α := by
  have h := cochainDiff_smul M p (-1) α
  rwa [neg_one_zsmul, neg_one_zsmul] at h

lemma cochainDiff_sub (M : Type*) [TopologicalSpace M] (p : ℤ) (α₁ α₂ : Cochain M p) :
    cochainDiff M p (α₁ - α₂) = cochainDiff M p α₁ - cochainDiff M p α₂ := by
  rw [sub_eq_add_neg, cochainDiff_add, cochainDiff_neg, sub_eq_add_neg]

/-! ### Section 3: `d ∘ d = 0` for both `cochainDiff` and `lfBoundary` -/

lemma sum_alternating_faces_eq_zero {k : ℕ} {G : Type*} [AddCommGroup G]
    (F : Fin (k + 3) → Fin (k + 2) → G)
    (hF : ∀ (i j : Fin (k + 2)), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
      ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) • F j i = 0 := by
  let P := Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 ≤ p.2)
  have hsplit :
      (∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
        ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) • F j i) =
      (∑ p ∈ P, ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • F p.1.castSucc p.2) +
      (∑ p ∈ P, ((-1 : ℤ) ^ ((p.2 : ℕ) + 1 + (p.1 : ℕ))) • F p.2.succ p.1) := by
    rw [← Finset.sum_product']
    have hdisj : Disjoint
        (P.image fun p : Fin (k + 2) × Fin (k + 2) => (p.1.castSucc, p.2))
        (P.image fun p : Fin (k + 2) × Fin (k + 2) => (p.2.succ, p.1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨q, hq, hEq⟩
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have h1 : q.2.val + 1 = p.1.val := congrArg (fun z => z.1.val) hEq
      have h2 : q.1.val = p.2.val := congrArg (fun z => z.2.val) hEq
      omega
    have hunion :
        (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) =
        (P.image fun p => (p.1.castSucc, p.2)) ∪
        (P.image fun p => (p.2.succ, p.1)) := by
      ext ⟨j, i⟩
      dsimp only [P]
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        true_and, true_iff]
      by_cases hji : j.val ≤ i.val
      · left
        refine ⟨(⟨j.val, by omega⟩, i), hji, ?_⟩
        ext <;> simp
      · right
        refine ⟨(i, ⟨j.val - 1, by omega⟩), ?_, ?_⟩
        · change i.val ≤ j.val - 1; omega
        · ext
          · change (j.val - 1) + 1 = j.val; omega
          · rfl
    have hsumU :
        (∑ x : Fin (k + 3) × Fin (k + 2),
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • F x.1 x.2) =
        (∑ x ∈ P.image (fun p => (p.1.castSucc, p.2)),
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • F x.1 x.2) +
        (∑ x ∈ P.image (fun p => (p.2.succ, p.1)),
          ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • F x.1 x.2) := by
      rw [← Finset.sum_union hdisj, ← hunion]
    rw [Finset.univ_product_univ, hsumU, Finset.sum_image, Finset.sum_image]
    · rfl
    · intro p _ q _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext h2 (Fin.succ_injective _ h1)
    · intro p _ q _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext (Fin.castSucc_injective _ h1) h2
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
  rw [hF p.1 p.2 hle, ← add_smul]
  have hsign : (-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) +
      (-1 : ℤ) ^ ((p.2 : ℕ) + 1 + (p.1 : ℕ)) = 0 := by
    have : (p.2 : ℕ) + 1 + (p.1 : ℕ) = ((p.1 : ℕ) + (p.2 : ℕ)) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [hsign, zero_smul]

lemma cochainDiffNat_sq {M : Type*} [TopologicalSpace M] (k : ℕ)
    (α : SingSimplex M k → ℤ) :
    cochainDiffNat (k + 1) (cochainDiffNat k α) = 0 := by
  funext σ
  change ∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) *
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) *
        α ((σ.comp (faceMap (k + 1) j)).comp (faceMap k i))) = 0
  have hrew :
      (∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) *
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) *
          α ((σ.comp (faceMap (k + 1) j)).comp (faceMap k i)))) =
      ∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
        ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) •
          α (σ.comp ((faceMap (k + 1) j).comp (faceMap k i))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, smul_eq_mul, mul_assoc, ContinuousMap.comp_assoc]
  rw [hrew]
  exact sum_alternating_faces_eq_zero
    (fun j i => α (σ.comp ((faceMap (k + 1) j).comp (faceMap k i))))
    (fun i j hij => by rw [faceMap_comp_le hij])

lemma cochainDiff_sq (M : Type*) [TopologicalSpace M] (p : ℤ) (α : Cochain M p) :
    cochainDiff M (p + 1) (cochainDiff M p α) = 0 := by
  cases p with
  | ofNat k => exact cochainDiffNat_sq k α
  | negSucc m =>
    cases m with
    | zero => exact cochainDiff_zero M 0
    | succ r =>
      cases r with
      | zero => rfl
      | succ _ => rfl

lemma finsum_comp_general {M : Type*} [TopologicalSpace M] {a b c : ℕ}
    (f : LFChainSubmodule M c) (g₁ : C(StdSimplex b, StdSimplex c))
    (g₂ : C(StdSimplex a, StdSimplex b)) (w₁ : SingSimplex M b → ℤ) (w₂ : SingSimplex M c → ℤ)
    (τ : SingSimplex M a) :
    (∑ᶠ ρ : SingSimplex M b,
      @ite ℤ (ρ.comp g₂ = τ) (Classical.propDecidable _)
        (w₁ ρ * ∑ᶠ σ : SingSimplex M c,
          @ite ℤ (σ.comp g₁ = ρ) (Classical.propDecidable _) (w₂ σ * f.1 σ) 0) 0) =
    ∑ᶠ σ : SingSimplex M c,
      @ite ℤ (σ.comp (g₁.comp g₂) = τ) (Classical.propDecidable _)
        (w₁ (σ.comp g₁) * (w₂ σ * f.1 σ)) 0 := by
  classical
  have hfinS := finite_fiber_of_lf f (g₁.comp g₂) τ
  let S : Finset (SingSimplex M c) := hfinS.toFinset
  let R : Finset (SingSimplex M b) := S.image (fun σ => σ.comp g₁)
  have hinner : ∀ ρ : SingSimplex M b, ρ.comp g₂ = τ →
      (w₁ ρ * ∑ᶠ σ : SingSimplex M c,
        @ite ℤ (σ.comp g₁ = ρ) (Classical.propDecidable _) (w₂ σ * f.1 σ) 0) =
      ∑ σ ∈ S, @ite ℤ (σ.comp g₁ = ρ) (Classical.propDecidable _)
        (w₁ (σ.comp g₁) * (w₂ σ * f.1 σ)) 0 := by
    intro ρ hρ
    rw [finsum_eq_sum_of_support_subset _ (s := S), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h1 : σ.comp g₁ = ρ
      · rw [if_pos h1, if_pos h1, h1]
      · rw [if_neg h1, if_neg h1, mul_zero]
    · intro σ hσ
      simp only [Function.mem_support, ne_eq] at hσ
      by_cases h1 : σ.comp g₁ = ρ
      · rw [if_pos h1] at hσ
        exact hfinS.mem_toFinset.mpr
          ⟨fun hc => hσ (mul_eq_zero_of_right _ hc), by rw [← ContinuousMap.comp_assoc, h1, hρ]⟩
      · rw [if_neg h1] at hσ; exact (hσ rfl).elim
  have houter :
      (∑ᶠ ρ : SingSimplex M b,
        @ite ℤ (ρ.comp g₂ = τ) (Classical.propDecidable _)
          (w₁ ρ * ∑ᶠ σ : SingSimplex M c,
            @ite ℤ (σ.comp g₁ = ρ) (Classical.propDecidable _) (w₂ σ * f.1 σ) 0) 0) =
      ∑ ρ ∈ R, ∑ σ ∈ S,
        @ite ℤ (σ.comp g₁ = ρ) (Classical.propDecidable _)
          (w₁ (σ.comp g₁) * (w₂ σ * f.1 σ)) 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := R)]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      rcases Finset.mem_image.mp hρ with ⟨σ, hσ, rfl⟩
      have hcomp : (σ.comp g₁).comp g₂ = τ := by
        rw [ContinuousMap.comp_assoc]; exact (hfinS.mem_toFinset.mp hσ).2
      rw [if_pos hcomp, hinner _ hcomp]
    · intro ρ hρ
      simp only [Function.mem_support, ne_eq] at hρ
      by_cases hcomp : ρ.comp g₂ = τ
      · rw [if_pos hcomp, hinner ρ hcomp] at hρ
        obtain ⟨σ, hσS, hσne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
        by_cases h1 : σ.comp g₁ = ρ
        · exact Finset.mem_image.mpr ⟨σ, hσS, h1⟩
        · rw [if_neg h1] at hσne; exact (hσne rfl).elim
      · rw [if_neg hcomp] at hρ; exact (hρ rfl).elim
  rw [houter, Finset.sum_comm]
  have hrhs :
      (∑ᶠ σ : SingSimplex M c,
        @ite ℤ (σ.comp (g₁.comp g₂) = τ) (Classical.propDecidable _)
          (w₁ (σ.comp g₁) * (w₂ σ * f.1 σ)) 0) =
      ∑ σ ∈ S, w₁ (σ.comp g₁) * (w₂ σ * f.1 σ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [if_pos (hfinS.mem_toFinset.mp hσ).2]
    · intro σ hσ
      simp only [Function.mem_support, ne_eq] at hσ
      by_cases h1 : σ.comp (g₁.comp g₂) = τ
      · rw [if_pos h1] at hσ
        exact hfinS.mem_toFinset.mpr
          ⟨fun hc => hσ (by rw [hc, mul_zero, mul_zero]), h1⟩
      · rw [if_neg h1] at hσ; exact (hσ rfl).elim
  rw [hrhs]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hmem : σ.comp g₁ ∈ R := Finset.mem_image_of_mem _ hσ
  have : (∑ ρ ∈ R, @ite ℤ (σ.comp g₁ = ρ) (Classical.propDecidable _)
      (w₁ (σ.comp g₁) * (w₂ σ * f.1 σ)) 0) =
      ∑ ρ ∈ R, if σ.comp g₁ = ρ then w₁ (σ.comp g₁) * (w₂ σ * f.1 σ) else 0 := by
    refine Finset.sum_congr rfl fun ρ _ => by by_cases h : σ.comp g₁ = ρ <;> simp [h]
  rw [this, Finset.sum_ite_eq R (σ.comp g₁) (fun _ => w₁ (σ.comp g₁) * (w₂ σ * f.1 σ)),
      if_pos hmem]

lemma lfBoundaryNat_sq {M : Type*} [TopologicalSpace M] (k : ℕ)
    (c : LFChainSubmodule M (k + 2)) :
    lfBoundaryNat k (lfBoundaryNat (k + 1) c) = 0 := by
  apply Subtype.ext
  funext τ
  simp only [lfBoundaryNat, lfBoundaryFun, Submodule.coe_zero, Pi.zero_apply]
  have h1 : ∀ i : Fin (k + 2),
      (∑ᶠ ρ : SingSimplex M (k + 1),
        @ite ℤ (ρ.comp (faceMap k i) = τ) (Classical.propDecidable _)
          (∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) *
            ∑ᶠ σ : SingSimplex M (k + 2),
              @ite ℤ (σ.comp (faceMap (k + 1) j) = ρ) (Classical.propDecidable _) (c.1 σ) 0) 0) =
      ∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) *
        ∑ᶠ σ : SingSimplex M (k + 2),
          @ite ℤ (σ.comp ((faceMap (k + 1) j).comp (faceMap k i)) = τ)
            (Classical.propDecidable _) (c.1 σ) 0 := by
    intro i
    have hsum :
        (fun ρ : SingSimplex M (k + 1) =>
          @ite ℤ (ρ.comp (faceMap k i) = τ) (Classical.propDecidable _)
            (∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) *
              ∑ᶠ σ : SingSimplex M (k + 2),
                @ite ℤ (σ.comp (faceMap (k + 1) j) = ρ) (Classical.propDecidable _) (c.1 σ) 0) 0) =
        fun ρ => ∑ j : Fin (k + 3), (-1 : ℤ) ^ (j : ℕ) *
          @ite ℤ (ρ.comp (faceMap k i) = τ) (Classical.propDecidable _)
            (∑ᶠ σ : SingSimplex M (k + 2),
              @ite ℤ (σ.comp (faceMap (k + 1) j) = ρ) (Classical.propDecidable _) (c.1 σ) 0) 0 := by
      funext ρ
      by_cases h : ρ.comp (faceMap k i) = τ <;> simp [h]
    rw [hsum, finsum_sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_finsum_int]
      congr 1
      have hg := finsum_comp_general c (faceMap (k + 1) j) (faceMap k i) (fun _ => 1) (fun _ => 1) τ
      simpa using hg
    · intro j _
      have hfin := finite_fiber_of_lf c ((faceMap (k + 1) j).comp (faceMap k i)) τ
      refine (hfin.image (fun σ => σ.comp (faceMap (k + 1) j))).subset fun ρ hρ => ?_
      simp only [Function.mem_support, ne_eq] at hρ
      by_cases h : ρ.comp (faceMap k i) = τ
      · rw [if_pos h] at hρ
        have hne : (∑ᶠ σ : SingSimplex M (k + 2),
            @ite ℤ (σ.comp (faceMap (k + 1) j) = ρ) (Classical.propDecidable _) (c.1 σ) 0) ≠ 0 :=
          fun h0 => hρ (mul_eq_zero_of_right _ h0)
        by_contra hnot
        apply hne
        refine finsum_eq_zero_of_forall_eq_zero fun σ => ?_
        by_cases h2 : σ.comp (faceMap (k + 1) j) = ρ
        · rw [if_pos h2]
          by_contra hc0
          exact hnot ⟨σ, ⟨hc0, by rw [← ContinuousMap.comp_assoc, h2, h]⟩, h2⟩
        · exact if_neg h2
      · rw [if_neg h, mul_zero] at hρ; exact (hρ rfl).elim
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrew :
      (∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
        (-1 : ℤ) ^ (i : ℕ) * ((-1 : ℤ) ^ (j : ℕ) *
          ∑ᶠ σ : SingSimplex M (k + 2),
            @ite ℤ (σ.comp ((faceMap (k + 1) j).comp (faceMap k i)) = τ)
              (Classical.propDecidable _) (c.1 σ) 0)) =
      ∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
        ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) •
          (∑ᶠ σ : SingSimplex M (k + 2),
            @ite ℤ (σ.comp ((faceMap (k + 1) j).comp (faceMap k i)) = τ)
              (Classical.propDecidable _) (c.1 σ) 0) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, smul_eq_mul]; ring
  rw [hrew]
  exact sum_alternating_faces_eq_zero
    (fun j i => ∑ᶠ σ : SingSimplex M (k + 2),
      @ite ℤ (σ.comp ((faceMap (k + 1) j).comp (faceMap k i)) = τ)
        (Classical.propDecidable _) (c.1 σ) 0)
    (fun i j hij => by rw [faceMap_comp_le hij])

/-! ### Section 4: Bilinearity and Leibniz rule for `capProductNat` -/

lemma capProductNat_add_left {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α₁ α₂ : SingSimplex M p → ℤ) (c : LFChainSubmodule M (q + p)) :
    capProductNat q p (α₁ + α₂) c = capProductNat q p α₁ c + capProductNat q p α₂ c := by
  apply Subtype.ext; funext τ
  simp only [capProductNat, capProductFun, Submodule.coe_add, Pi.add_apply]
  have h1 := finite_support_ite_lf c (frontFace q p) τ (fun σ => α₁ (σ.comp (backFace q p)))
  have h2 := finite_support_ite_lf c (frontFace q p) τ (fun σ => α₂ (σ.comp (backFace q p)))
  rw [← finsum_add_distrib h1 h2]
  refine finsum_congr fun σ => ?_
  by_cases h : σ.comp (frontFace q p) = τ <;> simp [h, add_mul]

lemma capProductNat_smul_left {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (r : ℤ) (α : SingSimplex M p → ℤ) (c : LFChainSubmodule M (q + p)) :
    capProductNat q p (r • α) c = r • capProductNat q p α c := by
  apply Subtype.ext; funext τ
  simp only [capProductNat, capProductFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_finsum_int]
  refine finsum_congr fun σ => ?_
  by_cases h : σ.comp (frontFace q p) = τ <;> simp [h, mul_assoc]

lemma capProductNat_add_right {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α : SingSimplex M p → ℤ) (c₁ c₂ : LFChainSubmodule M (q + p)) :
    capProductNat q p α (c₁ + c₂) = capProductNat q p α c₁ + capProductNat q p α c₂ := by
  apply Subtype.ext; funext τ
  simp only [capProductNat, capProductFun, Submodule.coe_add, Pi.add_apply]
  have h1 := finite_support_ite_lf c₁ (frontFace q p) τ (fun σ => α (σ.comp (backFace q p)))
  have h2 := finite_support_ite_lf c₂ (frontFace q p) τ (fun σ => α (σ.comp (backFace q p)))
  rw [← finsum_add_distrib h1 h2]
  refine finsum_congr fun σ => ?_
  by_cases h : σ.comp (frontFace q p) = τ <;> simp [h, mul_add]

lemma capProductNat_smul_right {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α : SingSimplex M p → ℤ) (r : ℤ) (c : LFChainSubmodule M (q + p)) :
    capProductNat q p α (r • c) = r • capProductNat q p α c := by
  apply Subtype.ext; funext τ
  simp only [capProductNat, capProductFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_finsum_int]
  refine finsum_congr fun σ => ?_
  by_cases h : σ.comp (frontFace q p) = τ <;> simp [h, mul_left_comm]

def castLFSub {M : Type*} [TopologicalSpace M] {a b : ℕ} (h : a = b)
    (c : LFChainSubmodule M a) : LFChainSubmodule M b :=
  h ▸ c

lemma castLFSub_symm_cancel {M : Type*} [TopologicalSpace M] {a b : ℕ} (h : a = b)
    (c : LFChainSubmodule M a) : castLFSub h.symm (castLFSub h c) = c := by
  subst h; rfl

lemma castLFSub_add {M : Type*} [TopologicalSpace M] {a b : ℕ} (h : a = b)
    (c₁ c₂ : LFChainSubmodule M a) : castLFSub h (c₁ + c₂) = castLFSub h c₁ + castLFSub h c₂ := by
  subst h; rfl

lemma castLFSub_smul {M : Type*} [TopologicalSpace M] {a b : ℕ} (h : a = b)
    (r : ℤ) (c : LFChainSubmodule M a) : castLFSub h (r • c) = r • castLFSub h c := by
  subst h; rfl

lemma castLFSub_trans {M : Type*} [TopologicalSpace M] {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : LFChainSubmodule M a) : castLFSub h2 (castLFSub h1 x) = castLFSub (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma castLFSub_lfPushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) {a b : ℕ} (h : a = b) (c : LFChainSubmodule M a) :
    castLFSub h (lfPushforwardNat f a c) = lfPushforwardNat f b (castLFSub h c) := by
  subst h; rfl

lemma castLFSub_lfBoundaryNat {M : Type*} [TopologicalSpace M] {a b : ℕ} (h : a = b)
    (c : LFChainSubmodule M (a + 1)) :
    castLFSub h (lfBoundaryNat a c) = lfBoundaryNat b (castLFSub (congrArg (· + 1) h) c) := by
  subst h; rfl

lemma lfBoundaryNat_capProductNat_aux {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α : SingSimplex M p → ℤ) (c : LFChainSubmodule M (q + p + 1)) :
    lfBoundaryNat q (capProductNat (q + 1) p α (castLFSub (Nat.add_right_comm q 1 p).symm c)) =
    capProductNat q p α (lfBoundaryNat (q + p) c) +
    ((-1 : ℤ) ^ (q + 1)) • capProductNat q (p + 1) (cochainDiffNat p α) c := by
  have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (d : LFChainSubmodule M a)
      (g : C(StdSimplex q, StdSimplex b)) (w : SingSimplex M b → ℤ) (τ : SingSimplex M q),
      (∑ᶠ σ : SingSimplex M b,
        @ite ℤ (σ.comp g = τ) (Classical.propDecidable _) (w σ * (castLFSub hab d).1 σ) 0) =
      ∑ᶠ σ : SingSimplex M a,
        @ite ℤ (σ.comp ((pushSimplex (Fin.cast (congrArg (· + 1) hab.symm))).comp g) = τ)
          (Classical.propDecidable _)
          (w (σ.comp (pushSimplex (Fin.cast (congrArg (· + 1) hab.symm)))) * d.1 σ) 0 := by
    intro a b hab d g w τ
    subst hab
    have hid : pushSimplex (Fin.cast (congrArg (· + 1) (rfl : a = a).symm)) =
        ContinuousMap.id _ := pushSimplex_id
    simp only [castLFSub]
    refine finsum_congr fun σ => ?_
    rw [hid, ContinuousMap.id_comp, ContinuousMap.comp_id]
  have hcast_front_le : ∀ j : Fin (q + 1),
      (pushSimplex (Fin.cast (congrArg (· + 1) (Nat.add_right_comm q 1 p)))).comp
        ((frontFace (q + 1) p).comp (faceMap q j.castSucc)) =
      (faceMap (q + p) (Fin.cast (by omega) (Fin.castAdd (p + 1) j))).comp (frontFace q p) := by
    intro j
    simp only [faceMap, frontFace, pushSimplex_comp]
    congr 1; funext m; ext
    simp only [Function.comp_apply, Fin.val_cast, Fin.val_castAdd]
    by_cases h : m.val < j.val
    · have h1 : (Fin.cast (Nat.add_right_comm q 1 p) (Fin.castAdd p m)).castSucc <
          Fin.cast (by omega) (Fin.castAdd (p + 1) j) := by change m.val < j.val; exact h
      have h2 : m.castSucc < j.castSucc := by change m.val < j.val; exact h
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; simp
    · have h1 : Fin.cast (by omega) (Fin.castAdd (p + 1) j) ≤
          (Fin.cast (Nat.add_right_comm q 1 p) (Fin.castAdd p m)).castSucc := by
        change j.val ≤ m.val; omega
      have h2 : j.castSucc ≤ m.castSucc := by change j.val ≤ m.val; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; simp
  have hcast_back_le : ∀ j : Fin (q + 1),
      (pushSimplex (Fin.cast (congrArg (· + 1) (Nat.add_right_comm q 1 p)))).comp
        (backFace (q + 1) p) =
      (faceMap (q + p) (Fin.cast (by omega) (Fin.castAdd (p + 1) j))).comp (backFace q p) := by
    intro j
    simp only [faceMap, backFace, pushSimplex_comp]
    congr 1; funext m; ext
    simp only [Function.comp_apply, Fin.val_cast, Fin.val_natAdd]
    have h1 : Fin.cast (by omega) (Fin.castAdd (p + 1) j) ≤ (Fin.natAdd q m).castSucc := by
      change j.val ≤ q + m.val; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1]; simp; omega
  have hcast_front_last :
      (pushSimplex (Fin.cast (congrArg (· + 1) (Nat.add_right_comm q 1 p)))).comp
        ((frontFace (q + 1) p).comp (faceMap q (Fin.last (q + 1)))) =
      frontFace q (p + 1) := by
    simp only [faceMap, frontFace, pushSimplex_comp]
    congr 1; funext m; ext
    simp only [Function.comp_apply, Fin.val_cast, Fin.val_castAdd]
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last m)]; simp
  have hcast_back_zero :
      (pushSimplex (Fin.cast (congrArg (· + 1) (Nat.add_right_comm q 1 p)))).comp
        (backFace (q + 1) p) =
      (backFace q (p + 1)).comp (faceMap p 0) := by
    simp only [faceMap, backFace, pushSimplex_comp]
    congr 1; funext m; ext
    simp only [Function.comp_apply, Fin.val_cast, Fin.val_natAdd, Fin.succAbove_zero, Fin.val_succ]
    omega
  have hfront_gt : ∀ r : Fin (p + 1),
      (faceMap (q + p) (Fin.cast (by omega) (Fin.natAdd (q + 1) r))).comp (frontFace q p) =
      frontFace q (p + 1) := by
    intro r
    simp only [faceMap, frontFace, pushSimplex_comp]
    congr 1; funext m; ext
    simp only [Function.comp_apply, Fin.val_cast, Fin.val_castAdd]
    have h : (Fin.cast (Nat.add_right_comm q 1 p) (Fin.castAdd p m)).castSucc <
        Fin.cast (by omega) (Fin.natAdd (q + 1) r) := by
      change m.val < (q + 1) + r.val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h]; simp
  have hback_gt : ∀ r : Fin (p + 1),
      (faceMap (q + p) (Fin.cast (by omega) (Fin.natAdd (q + 1) r))).comp (backFace q p) =
      (backFace q (p + 1)).comp (faceMap p r.succ) := by
    intro r
    simp only [faceMap, backFace, pushSimplex_comp]
    congr 1; funext m; ext
    simp only [Function.comp_apply, Fin.val_natAdd]
    by_cases h : m.val < r.val + 1
    · have h1 : (Fin.natAdd q m).castSucc < Fin.cast (by omega) (Fin.natAdd (q + 1) r) := by
        change q + m.val < (q + 1) + r.val; omega
      have h2 : m.castSucc < r.succ := by change m.val < r.val + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; simp
    · have h1 : Fin.cast (by omega) (Fin.natAdd (q + 1) r) ≤ (Fin.natAdd q m).castSucc := by
        change (q + 1) + r.val ≤ q + m.val; omega
      have h2 : r.succ ≤ m.castSucc := by change r.val + 1 ≤ m.val; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; simp; omega
  apply Subtype.ext
  funext τ
  have hLHS :
      (lfBoundaryNat q
        (capProductNat (q + 1) p α (castLFSub (Nat.add_right_comm q 1 p).symm c))).1 τ =
      (∑ j : Fin (q + 1), (-1 : ℤ) ^ (j : ℕ) *
        ∑ᶠ σ : SingSimplex M (q + p + 1),
          @ite ℤ (σ.comp ((faceMap (q + p) (Fin.cast (by omega) (Fin.castAdd (p + 1) j))).comp
            (frontFace q p)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((faceMap (q + p) (Fin.cast (by omega) (Fin.castAdd (p + 1) j))).comp
              (backFace q p))) * c.1 σ) 0) +
      (-1 : ℤ) ^ (q + 1) *
        ∑ᶠ σ : SingSimplex M (q + p + 1),
          @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((backFace q (p + 1)).comp (faceMap p 0))) * c.1 σ) 0 := by
    simp only [lfBoundaryNat, lfBoundaryFun, capProductNat, capProductFun]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hg := finsum_comp_general (castLFSub (Nat.add_right_comm q 1 p).symm c)
        (frontFace (q + 1) p) (faceMap q j.castSucc)
        (fun _ => 1) (fun σ => α (σ.comp (backFace (q + 1) p))) τ
      simp only [one_mul] at hg
      rw [hg, hcast_eq (Nat.add_right_comm q 1 p).symm c
        ((frontFace (q + 1) p).comp (faceMap q j.castSucc))
        (fun σ => α (σ.comp (backFace (q + 1) p))) τ]
      refine finsum_congr fun σ => ?_
      rw [hcast_front_le j, ContinuousMap.comp_assoc, hcast_back_le j]
    · simp only [Fin.val_last]
      congr 1
      have hg := finsum_comp_general (castLFSub (Nat.add_right_comm q 1 p).symm c)
        (frontFace (q + 1) p) (faceMap q (Fin.last (q + 1)))
        (fun _ => 1) (fun σ => α (σ.comp (backFace (q + 1) p))) τ
      simp only [one_mul] at hg
      rw [hg, hcast_eq (Nat.add_right_comm q 1 p).symm c
        ((frontFace (q + 1) p).comp (faceMap q (Fin.last (q + 1))))
        (fun σ => α (σ.comp (backFace (q + 1) p))) τ]
      refine finsum_congr fun σ => ?_
      rw [hcast_front_last, ContinuousMap.comp_assoc, hcast_back_zero]
  have hRHS1 :
      (capProductNat q p α (lfBoundaryNat (q + p) c)).1 τ =
      (∑ j : Fin (q + 1), (-1 : ℤ) ^ (j : ℕ) *
        ∑ᶠ σ : SingSimplex M (q + p + 1),
          @ite ℤ (σ.comp ((faceMap (q + p) (Fin.cast (by omega) (Fin.castAdd (p + 1) j))).comp
            (frontFace q p)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((faceMap (q + p) (Fin.cast (by omega) (Fin.castAdd (p + 1) j))).comp
              (backFace q p))) * c.1 σ) 0) +
      ∑ r : Fin (p + 1), (-1 : ℤ) ^ (q + 1 + (r : ℕ)) *
        ∑ᶠ σ : SingSimplex M (q + p + 1),
          @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((backFace q (p + 1)).comp (faceMap p r.succ))) * c.1 σ) 0 := by
    simp only [capProductNat, capProductFun, lfBoundaryNat, lfBoundaryFun]
    have hrew :
        (fun ρ : SingSimplex M (q + p) =>
          @ite ℤ (ρ.comp (frontFace q p) = τ) (Classical.propDecidable _)
            (α (ρ.comp (backFace q p)) *
              ∑ j : Fin (q + p + 2), (-1 : ℤ) ^ (j : ℕ) *
                ∑ᶠ σ : SingSimplex M (q + p + 1),
                  @ite ℤ (σ.comp (faceMap (q + p) j) = ρ)
                    (Classical.propDecidable _) (c.1 σ) 0) 0) =
        fun ρ => ∑ j : Fin (q + p + 2), (-1 : ℤ) ^ (j : ℕ) *
          @ite ℤ (ρ.comp (frontFace q p) = τ) (Classical.propDecidable _)
            (α (ρ.comp (backFace q p)) *
              ∑ᶠ σ : SingSimplex M (q + p + 1),
                @ite ℤ (σ.comp (faceMap (q + p) j) = ρ)
                  (Classical.propDecidable _) (c.1 σ) 0) 0 := by
      funext ρ
      by_cases h : ρ.comp (frontFace q p) = τ
      · rw [if_pos h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos h, mul_left_comm]
      · simp [h]
    rw [hrew, finsum_sum_comm]
    · have hsum_j :
          (∑ j : Fin (q + p + 2),
            ∑ᶠ ρ : SingSimplex M (q + p), (-1 : ℤ) ^ (j : ℕ) *
              @ite ℤ (ρ.comp (frontFace q p) = τ) (Classical.propDecidable _)
                (α (ρ.comp (backFace q p)) *
                  ∑ᶠ σ : SingSimplex M (q + p + 1),
                    @ite ℤ (σ.comp (faceMap (q + p) j) = ρ)
                      (Classical.propDecidable _) (c.1 σ) 0) 0) =
          ∑ j : Fin (q + p + 2), (-1 : ℤ) ^ (j : ℕ) *
            ∑ᶠ σ : SingSimplex M (q + p + 1),
              @ite ℤ (σ.comp ((faceMap (q + p) j).comp (frontFace q p)) = τ)
                (Classical.propDecidable _)
                (α (σ.comp ((faceMap (q + p) j).comp (backFace q p))) * c.1 σ) 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_finsum_int]
        congr 1
        have hg := finsum_comp_general c (faceMap (q + p) j) (frontFace q p)
          (fun ρ => α (ρ.comp (backFace q p))) (fun _ => 1) τ
        simp only [one_mul, ContinuousMap.comp_assoc] at hg
        exact hg
      rw [hsum_j]
      let e : Fin (q + 1) ⊕ Fin (p + 1) ≃ Fin (q + p + 2) :=
        finSumFinEquiv.trans (finCongr (by omega))
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hej : e (Sum.inl j) = Fin.cast (by omega) (Fin.castAdd (p + 1) j) := by
          ext; simp [e]
        rw [hej]; rfl
      · refine Finset.sum_congr rfl fun r _ => ?_
        have her : e (Sum.inr r) = Fin.cast (by omega) (Fin.natAdd (q + 1) r) := by
          ext; simp [e]
        rw [her]
        simp only [Fin.val_cast, Fin.val_natAdd]
        refine congrArg _ (finsum_congr fun σ => ?_)
        rw [hfront_gt r, hback_gt r]
    · intro j _
      have hfin := finite_fiber_of_lf c ((faceMap (q + p) j).comp (frontFace q p)) τ
      refine (hfin.image (fun σ => σ.comp (faceMap (q + p) j))).subset fun ρ hρ => ?_
      simp only [Function.mem_support, ne_eq] at hρ
      by_cases h : ρ.comp (frontFace q p) = τ
      · rw [if_pos h] at hρ
        have hne : (∑ᶠ σ : SingSimplex M (q + p + 1),
            @ite ℤ (σ.comp (faceMap (q + p) j) = ρ) (Classical.propDecidable _) (c.1 σ) 0) ≠ 0 :=
          fun h0 => hρ (by rw [h0, mul_zero, mul_zero])
        by_contra hnot
        apply hne
        refine finsum_eq_zero_of_forall_eq_zero fun σ => ?_
        by_cases h2 : σ.comp (faceMap (q + p) j) = ρ
        · rw [if_pos h2]
          by_contra hc0
          exact hnot ⟨σ, ⟨hc0, by rw [← ContinuousMap.comp_assoc, h2, h]⟩, h2⟩
        · exact if_neg h2
      · rw [if_neg h, mul_zero] at hρ; exact (hρ rfl).elim
  have hRHS2 :
      (((-1 : ℤ) ^ (q + 1)) • capProductNat q (p + 1) (cochainDiffNat p α) c).1 τ =
      (-1 : ℤ) ^ (q + 1) *
        ∑ᶠ σ : SingSimplex M (q + p + 1),
          @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((backFace q (p + 1)).comp (faceMap p 0))) * c.1 σ) 0 -
      ∑ r : Fin (p + 1), (-1 : ℤ) ^ (q + 1 + (r : ℕ)) *
        ∑ᶠ σ : SingSimplex M (q + p + 1),
          @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((backFace q (p + 1)).comp (faceMap p r.succ))) * c.1 σ) 0 := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, capProductNat, capProductFun,
      cochainDiffNat]
    have hrew :
        (fun σ : SingSimplex M (q + (p + 1)) =>
          @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
            ((∑ s : Fin (p + 2), (-1 : ℤ) ^ (s : ℕ) *
              α ((σ.comp (backFace q (p + 1))).comp (faceMap p s))) * c.1 σ) 0) =
        fun σ => ∑ s : Fin (p + 2), (-1 : ℤ) ^ (s : ℕ) *
          @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
            (α (σ.comp ((backFace q (p + 1)).comp (faceMap p s))) * c.1 σ) 0 := by
      funext σ
      by_cases h : σ.comp (frontFace q (p + 1)) = τ
      · rw [if_pos h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [if_pos h, mul_assoc, ContinuousMap.comp_assoc]
      · simp [h]
    have hcomm :
        (∑ᶠ σ : SingSimplex M (q + p + 1),
          ∑ s : Fin (p + 2), (-1 : ℤ) ^ (s : ℕ) *
            @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
              (α (σ.comp ((backFace q (p + 1)).comp (faceMap p s))) * c.1 σ) 0) =
        ∑ s : Fin (p + 2),
          ∑ᶠ σ : SingSimplex M (q + p + 1), (-1 : ℤ) ^ (s : ℕ) *
            @ite ℤ (σ.comp (frontFace q (p + 1)) = τ) (Classical.propDecidable _)
              (α (σ.comp ((backFace q (p + 1)).comp (faceMap p s))) * c.1 σ) 0 := by
      refine finsum_sum_comm Finset.univ _ fun s _ => ?_
      have hfin := finite_support_ite_lf c (frontFace q (p + 1)) τ
        (fun σ => α (σ.comp ((backFace q (p + 1)).comp (faceMap p s))))
      refine hfin.subset fun σ hσ => ?_
      simp only [Function.mem_support, ne_eq] at hσ ⊢
      exact fun h0 => hσ (mul_eq_zero_of_right _ h0)
    rw [hrew, hcomm, Fin.sum_univ_succ, mul_add, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Fin.val_zero, pow_zero, one_mul]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_finsum_int, ← mul_assoc]
      simp only [Fin.val_succ]
      have hsign : (-1 : ℤ) ^ (q + 1) * (-1 : ℤ) ^ ((r : ℕ) + 1) =
          -((-1 : ℤ) ^ (q + 1 + (r : ℕ))) := by
        rw [pow_add, pow_succ]; ring
      rw [hsign, neg_mul]
  rw [Submodule.coe_add, Pi.add_apply, hLHS, hRHS1, hRHS2]
  ring

lemma lfBoundaryNat_capProductNat {M : Type*} [TopologicalSpace M] (q p : ℕ)
    (α : SingSimplex M p → ℤ) (c : LFChainSubmodule M (q + 1 + p)) :
    lfBoundaryNat q (capProductNat (q + 1) p α c) =
    capProductNat q p α (lfBoundaryNat (q + p) (castLFSub (Nat.add_right_comm q 1 p) c)) +
    ((-1 : ℤ) ^ (q + 1)) •
      capProductNat q (p + 1) (cochainDiffNat p α) (castLFSub (Nat.add_right_comm q 1 p) c) := by
  have h := lfBoundaryNat_capProductNat_aux q p α (castLFSub (Nat.add_right_comm q 1 p) c)
  rwa [castLFSub_symm_cancel] at h

/-! ### Section 5: Functoriality and naturality under homeomorphisms -/

def simplexEquiv {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℕ) : SingSimplex M k ≃ SingSimplex N k where
  toFun σ := (homeoToCont f).comp σ
  invFun τ := (homeoToCont f.symm).comp τ
  left_inv σ := ContinuousMap.ext fun t => f.symm_apply_apply (σ t)
  right_inv τ := ContinuousMap.ext fun t => f.apply_symm_apply (τ t)

lemma finsum_comp_equiv_int {α β : Type*} (e : α ≃ β) (g : β → ℤ) :
    (∑ᶠ a, g (e a)) = ∑ᶠ b, g b := by
  classical
  by_cases h : (Function.support g).Finite
  · have h' : (Function.support fun a => g (e a)).Finite := by
      have : (Function.support fun a => g (e a)) = e ⁻¹' Function.support g := rfl
      rw [this]; exact h.preimage e.injective.injOn
    rw [finsum_eq_sum _ h', finsum_eq_sum _ h]
    refine Finset.sum_nbij e ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha; exact h.mem_toFinset.mpr (h'.mem_toFinset.mp ha)
    · intro a₁ _ a₂ _ heq; exact e.injective heq
    · intro b hb
      exact ⟨e.symm b, h'.mem_toFinset.mpr (by simpa using h.mem_toFinset.mp hb),
        e.apply_symm_apply b⟩
  · have h' : ¬ (Function.support fun a => g (e a)).Finite := by
      intro hfin; apply h
      have : Function.support g = e '' (Function.support fun a => g (e a)) := by
        ext b; simp only [Function.mem_support, Set.mem_image]
        exact ⟨fun hb => ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩,
          fun ⟨a, ha, he⟩ => he ▸ ha⟩
      rw [this]; exact hfin.image e
    rw [finsum_of_infinite_support h', finsum_of_infinite_support h]

lemma lfPushforwardNat_refl {M : Type*} [TopologicalSpace M] (k : ℕ)
    (c : LFChainSubmodule M k) : lfPushforwardNat (Homeomorph.refl M) k c = c := by
  apply Subtype.ext; funext τ; rfl

lemma lfPushforwardNat_trans {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (f : M ≃ₜ N) (g : N ≃ₜ P) (k : ℕ) (c : LFChainSubmodule M k) :
    lfPushforwardNat (f.trans g) k c = lfPushforwardNat g k (lfPushforwardNat f k c) := by
  apply Subtype.ext; funext τ; rfl

lemma lfPushforwardNat_add {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℕ) (c₁ c₂ : LFChainSubmodule M k) :
    lfPushforwardNat f k (c₁ + c₂) = lfPushforwardNat f k c₁ + lfPushforwardNat f k c₂ := by
  apply Subtype.ext; funext τ; rfl

lemma lfPushforwardNat_smul {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℕ) (r : ℤ) (c : LFChainSubmodule M k) :
    lfPushforwardNat f k (r • c) = r • lfPushforwardNat f k c := by
  apply Subtype.ext; funext τ; rfl

def lfPushforwardNatLinear {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℕ) : LFChainSubmodule M k →ₗ[ℤ] LFChainSubmodule N k where
  toFun := lfPushforwardNat f k
  map_add' := lfPushforwardNat_add f k
  map_smul' := lfPushforwardNat_smul f k

lemma lfPushforward_add {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℤ) (c₁ c₂ : LFChain M k) :
    lfPushforward f k (c₁ + c₂) = lfPushforward f k c₁ + lfPushforward f k c₂ := by
  cases k with
  | ofNat m => exact lfPushforwardNat_add f m c₁ c₂
  | negSucc _ => rfl

lemma lfBoundaryNat_pushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℕ) (c : LFChainSubmodule M (k + 1)) :
    lfBoundaryNat k (lfPushforwardNat f (k + 1) c) =
    lfPushforwardNat f k (lfBoundaryNat k c) := by
  apply Subtype.ext; funext τ
  simp only [lfBoundaryNat, lfBoundaryFun, lfPushforwardNat]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← finsum_comp_equiv_int (simplexEquiv f (k + 1))]
  refine finsum_congr fun σ => ?_
  have hcomp : ((simplexEquiv f (k + 1) σ).comp (faceMap k j) = τ) ↔
      (σ.comp (faceMap k j) = (homeoToCont f.symm).comp τ) := by
    constructor
    · intro h
      ext t
      have ht := congrArg (fun g : SingSimplex N k => g t) h
      change f (σ (faceMap k j t)) = τ t at ht
      change σ (faceMap k j t) = f.symm (τ t)
      rw [← ht, f.symm_apply_apply]
    · intro h
      ext t
      have ht := congrArg (fun g : SingSimplex M k => g t) h
      change σ (faceMap k j t) = f.symm (τ t) at ht
      change f (σ (faceMap k j t)) = τ t
      rw [ht, f.apply_symm_apply]
  have hval : (homeoToCont f.symm).comp (simplexEquiv f (k + 1) σ) = σ :=
    (simplexEquiv f (k + 1)).symm_apply_apply σ
  by_cases h : σ.comp (faceMap k j) = (homeoToCont f.symm).comp τ
  · rw [if_pos (hcomp.mpr h), if_pos h, hval]
  · rw [if_neg (mt hcomp.mp h), if_neg h]

lemma lfBoundary_pushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℤ) (c : LFChain M (k + 1)) :
    lfBoundary N k (lfPushforward f (k + 1) c) = lfPushforward f k (lfBoundary M k c) := by
  cases k with
  | ofNat m => exact lfBoundaryNat_pushforward f m c
  | negSucc _ => rfl

lemma cochainPushforward_refl {M : Type*} [TopologicalSpace M] (p : ℤ) (α : Cochain M p) :
    cochainPushforward (Homeomorph.refl M) p α = α := by
  cases p with
  | ofNat _ => funext σ; rfl
  | negSucc _ => rfl

lemma cochainPushforward_trans {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (f : M ≃ₜ N) (g : N ≃ₜ P) (p : ℤ) (α : Cochain M p) :
    cochainPushforward (f.trans g) p α =
    cochainPushforward g p (cochainPushforward f p α) := by
  cases p with
  | ofNat _ => funext σ; rfl
  | negSucc _ => rfl

lemma cochainPushforward_add {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (p : ℤ) (α₁ α₂ : Cochain M p) :
    cochainPushforward f p (α₁ + α₂) =
    cochainPushforward f p α₁ + cochainPushforward f p α₂ := by
  cases p with
  | ofNat _ => funext σ; rfl
  | negSucc _ => rfl

lemma cochainPushforward_smul {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (p : ℤ) (r : ℤ) (α : Cochain M p) :
    cochainPushforward f p (r • α) = r • cochainPushforward f p α := by
  cases p with
  | ofNat _ => funext σ; rfl
  | negSucc _ => rfl

def cochainPushforwardLinear {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (p : ℤ) : Cochain M p →ₗ[ℤ] Cochain N p where
  toFun := cochainPushforward f p
  map_add' := cochainPushforward_add f p
  map_smul' := cochainPushforward_smul f p

lemma cochainDiff_cochainPushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (p : ℤ) (α : Cochain M p) :
    cochainDiff N p (cochainPushforward f p α) =
    cochainPushforward f (p + 1) (cochainDiff M p α) := by
  cases p with
  | ofNat k =>
    funext σ
    rfl
  | negSucc m =>
    cases m with
    | zero => funext σ; rfl
    | succ _ => rfl

lemma capProductNat_pushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (q p : ℕ) (α : SingSimplex M p → ℤ) (c : LFChainSubmodule M (q + p)) :
    capProductNat q p (fun σ => α ((homeoToCont f.symm).comp σ))
      (lfPushforwardNat f (q + p) c) =
    lfPushforwardNat f q (capProductNat q p α c) := by
  apply Subtype.ext; funext τ
  simp only [capProductNat, capProductFun, lfPushforwardNat]
  rw [← finsum_comp_equiv_int (simplexEquiv f (q + p))]
  refine finsum_congr fun σ => ?_
  have hcomp : ((simplexEquiv f (q + p) σ).comp (frontFace q p) = τ) ↔
      (σ.comp (frontFace q p) = (homeoToCont f.symm).comp τ) := by
    constructor
    · intro h; ext t
      have ht := congrArg (fun g : SingSimplex N q => g t) h
      change f (σ (frontFace q p t)) = τ t at ht
      change σ (frontFace q p t) = f.symm (τ t)
      rw [← ht, f.symm_apply_apply]
    · intro h; ext t
      have ht := congrArg (fun g : SingSimplex M q => g t) h
      change σ (frontFace q p t) = f.symm (τ t) at ht
      change f (σ (frontFace q p t)) = τ t
      rw [ht, f.apply_symm_apply]
  have hval : (homeoToCont f.symm).comp (simplexEquiv f (q + p) σ) = σ :=
    (simplexEquiv f (q + p)).symm_apply_apply σ
  have hback : (homeoToCont f.symm).comp ((simplexEquiv f (q + p) σ).comp (backFace q p)) =
      σ.comp (backFace q p) := by
    rw [← ContinuousMap.comp_assoc, hval]
  by_cases h : σ.comp (frontFace q p) = (homeoToCont f.symm).comp τ
  · rw [if_pos (hcomp.mpr h), if_pos h, hval, hback]
  · rw [if_neg (mt hcomp.mp h), if_neg h]

/-! ### Section 6: Truncated complex `TruncLF`, total complex `ZigzagComplex`, and zigzag maps -/

/-- `ℤ`-linear transport of `LFChain M a` along an integer equality `a = b`. -/
def lfCast {M : Type*} [TopologicalSpace M] {a b : ℤ} (h : a = b) :
    LFChain M a →ₗ[ℤ] LFChain M b where
  toFun := Eq.mp (congrArg (LFChain M) h)
  map_add' := fun _ _ => by subst h; rfl
  map_smul' := fun _ _ => by subst h; rfl

lemma lfCast_rfl {M : Type*} [TopologicalSpace M] {a : ℤ} (c : LFChain M a) :
    lfCast (rfl : a = a) c = c := rfl

lemma lfCast_trans {M : Type*} [TopologicalSpace M] {a b c : ℤ}
    (h1 : a = b) (h2 : b = c) (x : LFChain M a) :
    lfCast h2 (lfCast h1 x) = lfCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma lfBoundary_cast {M : Type*} [TopologicalSpace M] {a b : ℤ} (h : a = b)
    (c : LFChain M (a + 1)) :
    lfCast h (lfBoundary M a c) = lfBoundary M b (lfCast (congrArg (· + (1 : ℤ)) h) c) := by
  subst h; rfl

lemma lfPushforward_cast {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) {a b : ℤ} (h : a = b) (c : LFChain M a) :
    lfCast h (lfPushforward f a c) = lfPushforward f b (lfCast h c) := by
  subst h; rfl

/-- `IsLFCycle` in degree `Int.ofNat n` as a `ℤ`-submodule of `LFChainSubmodule M n`. -/
def LFCycleSub (M : Type*) [TopologicalSpace M] (n : ℕ) :
    Submodule ℤ (LFChainSubmodule M n) where
  carrier := {z | IsLFCycle M (Int.ofNat n) z}
  zero_mem' := by
    change lfBoundary M ((Int.ofNat n) - 1)
      (lfCast (sub_add_cancel (Int.ofNat n) 1).symm (0 : LFChain M (Int.ofNat n))) = 0
    rw [map_zero, lfBoundary_zero]
  add_mem' := by
    intro a b ha hb
    let a' : LFChain M (Int.ofNat n) := a
    let b' : LFChain M (Int.ofNat n) := b
    have ha' : lfBoundary M ((Int.ofNat n) - 1)
        (lfCast (sub_add_cancel (Int.ofNat n) 1).symm a') = 0 := ha
    have hb' : lfBoundary M ((Int.ofNat n) - 1)
        (lfCast (sub_add_cancel (Int.ofNat n) 1).symm b') = 0 := hb
    change lfBoundary M ((Int.ofNat n) - 1)
      (lfCast (sub_add_cancel (Int.ofNat n) 1).symm (a' + b')) = 0
    rw [map_add, lfBoundary_add, ha', hb', add_zero]
  smul_mem' := by
    intro r a ha
    let a' : LFChain M (Int.ofNat n) := a
    have ha' : lfBoundary M ((Int.ofNat n) - 1)
        (lfCast (sub_add_cancel (Int.ofNat n) 1).symm a') = 0 := ha
    change lfBoundary M ((Int.ofNat n) - 1)
      (lfCast (sub_add_cancel (Int.ofNat n) 1).symm (r • a')) = 0
    rw [map_smul, lfBoundary_smul, ha', smul_zero]

lemma isLFCycle_ofNat_succ {M : Type*} [TopologicalSpace M] (m : ℕ)
    (c : LFChainSubmodule M (m + 1)) :
    IsLFCycle M (Int.ofNat (m + 1)) c ↔ lfBoundaryNat m c = 0 := by
  let c' : LFChain M (Int.ofNat (m + 1)) := c
  have hEq : (Int.ofNat (m + 1) : ℤ) - 1 = Int.ofNat m := by
    change ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ); omega
  change lfBoundary M ((Int.ofNat (m + 1)) - 1)
    (lfCast (sub_add_cancel (Int.ofNat (m + 1)) 1).symm c') = 0 ↔
    lfBoundary M (Int.ofNat m) c' = 0
  have hbc := lfBoundary_cast hEq (lfCast (sub_add_cancel (Int.ofNat (m + 1)) 1).symm c')
  rw [lfCast_trans, lfCast_rfl] at hbc
  constructor
  · intro h; rw [h, map_zero] at hbc; exact hbc.symm
  · intro h
    have hinv := congrArg (lfCast hEq.symm) hbc
    rw [lfCast_trans, lfCast_rfl, h, map_zero] at hinv
    exact hinv

lemma isLFCycle_ofNat_zero {M : Type*} [TopologicalSpace M] (c : LFChainSubmodule M 0) :
    IsLFCycle M (Int.ofNat 0) c := by
  let c' : LFChain M (Int.ofNat 0) := c
  have hEq : (Int.ofNat 0 : ℤ) - 1 = Int.negSucc 0 := rfl
  change lfBoundary M ((Int.ofNat 0) - 1)
    (lfCast (sub_add_cancel (Int.ofNat 0) 1).symm c') = 0
  have hbc := lfBoundary_cast hEq (lfCast (sub_add_cancel (Int.ofNat 0) 1).symm c')
  have h0 : lfBoundary M (Int.negSucc 0)
      (lfCast (congrArg (· + (1 : ℤ)) hEq)
        (lfCast (sub_add_cancel (Int.ofNat 0) 1).symm c')) = 0 := rfl
  rw [h0] at hbc
  have hinv := congrArg (lfCast hEq.symm) hbc
  rw [lfCast_trans, lfCast_rfl, map_zero] at hinv
  exact hinv

lemma isLFCycle_lfBoundaryNat {M : Type*} [TopologicalSpace M] (n : ℕ)
    (c : LFChainSubmodule M (n + 1)) :
    IsLFCycle M (Int.ofNat n) (lfBoundaryNat n c) := by
  cases n with
  | zero => exact isLFCycle_ofNat_zero _
  | succ m =>
    rw [isLFCycle_ofNat_succ]
    exact lfBoundaryNat_sq m c

lemma lfBoundaryNat_of_isLFCycle {M : Type*} [TopologicalSpace M] {a b : ℕ} (h : a = b + 1)
    (d : LFChainSubmodule M a) (hd : IsLFCycle M (Int.ofNat a) d) :
    lfBoundaryNat b (castLFSub h d) = 0 := by
  subst h
  exact (isLFCycle_ofNat_succ b d).mp hd

lemma isLFCycle_pushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (k : ℤ) (c : LFChain M k) (hc : IsLFCycle M k c) :
    IsLFCycle N k (lfPushforward f k c) := by
  change lfBoundary M (k - 1) (lfCast (sub_add_cancel k 1).symm c) = 0 at hc
  change lfBoundary N (k - 1) (lfCast (sub_add_cancel k 1).symm (lfPushforward f k c)) = 0
  rw [lfPushforward_cast, lfBoundary_pushforward, hc]
  cases k - 1 with
  | ofNat m => exact (lfPushforwardNatLinear f m).map_zero
  | negSucc _ => rfl

/-- The truncated locally finite complex `(τ_{≥ n} C_•^{lf}(M))[-n]`. -/
def TruncLF {n : ℕ} (M : OrientedPDManifold n) : ℕ → Type
  | 0 => LFCycleSub M.carrier n
  | s + 1 => LFChainSubmodule M.carrier (n + s + 1)

instance instAddCommGroupTruncLF {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → AddCommGroup (TruncLF M s)
  | 0 => inferInstanceAs (AddCommGroup (LFCycleSub M.carrier n))
  | s + 1 => inferInstanceAs (AddCommGroup (LFChainSubmodule M.carrier (n + s + 1)))

instance instTorsionFreeLFSub (M : Type*) [TopologicalSpace M] (k : ℕ) :
    Module.IsTorsionFree ℤ (LFChainSubmodule M k) :=
  Function.Injective.moduleIsTorsionFree (LFChainSubmodule M k).subtype
    Subtype.val_injective (fun _ _ => rfl)

instance instTorsionFreeTruncLF {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → Module.IsTorsionFree ℤ (TruncLF M s)
  | 0 => Function.Injective.moduleIsTorsionFree
      (LFCycleSub M.carrier n).subtype Subtype.val_injective (fun _ _ => rfl)
  | s + 1 => instTorsionFreeLFSub M.carrier (n + s + 1)

instance instFlatTruncLF {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) :
    Module.Flat ℤ (TruncLF M s) :=
  inferInstance

instance instTorsionFreeCochain (M : Type*) [TopologicalSpace M] :
    (p : ℤ) → Module.IsTorsionFree ℤ (Cochain M p)
  | Int.ofNat p => inferInstanceAs (Module.IsTorsionFree ℤ (SingSimplex M p → ℤ))
  | Int.negSucc _ => inferInstanceAs (Module.IsTorsionFree ℤ PUnit)

instance instFlatCochain (M : Type*) [TopologicalSpace M] (p : ℤ) :
    Module.Flat ℤ (Cochain M p) :=
  inferInstance

/-- Boundary maps `TruncLF M (s + 1) →ₗ[ℤ] TruncLF M s`. -/
noncomputable def truncDiff {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → TruncLF M (s + 1) →ₗ[ℤ] TruncLF M s
  | 0 =>
    { toFun := fun c => ⟨lfBoundaryNat n c, isLFCycle_lfBoundaryNat n c⟩
      map_add' := fun c₁ c₂ => Subtype.ext (lfBoundaryNat_add n c₁ c₂)
      map_smul' := fun r c => Subtype.ext (lfBoundaryNat_smul n r c) }
  | s + 1 => lfBoundaryNatLinear M.carrier (n + s + 1)

lemma truncDiff_sq {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) (c : TruncLF M (s + 2)) :
    truncDiff M s (truncDiff M (s + 1) c) = 0 := by
  cases s with
  | zero => exact Subtype.ext (lfBoundaryNat_sq n c)
  | succ s' => exact lfBoundaryNat_sq (n + s' + 1) c

/-- Underlying `LFChainSubmodule M (n + s)` of an element of `TruncLF M s`. -/
def truncToLFSub {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → TruncLF M s →ₗ[ℤ] LFChainSubmodule M.carrier (n + s)
  | 0 => (LFCycleSub M.carrier n).subtype
  | _ + 1 => LinearMap.id

/-- Pushforward on `TruncLF` along a homeomorphism `f : M ≃ₜ N`. -/
def truncPushforward {n : ℕ} {M N : OrientedPDManifold n} (f : M.carrier ≃ₜ N.carrier) :
    (s : ℕ) → TruncLF M s →ₗ[ℤ] TruncLF N s
  | 0 =>
    { toFun := fun z => ⟨lfPushforwardNat f n z.1, isLFCycle_pushforward f (Int.ofNat n) z.1 z.2⟩
      map_add' := fun _ _ => Subtype.ext (lfPushforwardNat_add f n _ _)
      map_smul' := fun _ _ => Subtype.ext (lfPushforwardNat_smul f n _ _) }
  | s + 1 => lfPushforwardNatLinear f (n + s + 1)

lemma truncPushforward_refl {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) (c : TruncLF M s) :
    truncPushforward (Homeomorph.refl M.carrier) s c = c := by
  cases s with
  | zero => exact Subtype.ext (lfPushforwardNat_refl n c.1)
  | succ s' => exact lfPushforwardNat_refl (n + s' + 1) c

lemma truncPushforward_trans {n : ℕ} {M N P : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (g : N.carrier ≃ₜ P.carrier) (s : ℕ) (c : TruncLF M s) :
    truncPushforward (f.trans g) s c = truncPushforward g s (truncPushforward f s c) := by
  cases s with
  | zero => exact Subtype.ext (lfPushforwardNat_trans f g n c.1)
  | succ s' => exact lfPushforwardNat_trans f g (n + s' + 1) c

lemma truncDiff_pushforward {n : ℕ} {M N : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (s : ℕ) (c : TruncLF M (s + 1)) :
    truncDiff N s (truncPushforward f (s + 1) c) =
    truncPushforward f s (truncDiff M s c) := by
  cases s with
  | zero => exact Subtype.ext (lfBoundaryNat_pushforward f n c)
  | succ s' => exact lfBoundaryNat_pushforward f (n + s' + 1) c

/-- Orientation degree as a `ℤ`-linear map `TruncLF M 0 →ₗ[ℤ] ℤ`. -/
def orientDegLinear {n : ℕ} (M : OrientedPDManifold n) : TruncLF M 0 →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun z => M.orientDeg ⟨z.1, z.2⟩
      map_zero' := by
        let z0 : {z : LFChain M.carrier (Int.ofNat n) //
            IsLFCycle M.carrier (Int.ofNat n) z} :=
          ⟨0, (LFCycleSub M.carrier n).zero_mem⟩
        have h := M.orientDeg_add z0 z0 ((LFCycleSub M.carrier n).add_mem z0.2 z0.2)
        have h0 : (⟨z0.1 + z0.1, (LFCycleSub M.carrier n).add_mem z0.2 z0.2⟩ :
            {z : LFChain M.carrier (Int.ofNat n) //
              IsLFCycle M.carrier (Int.ofNat n) z}) = z0 :=
          Subtype.ext (add_zero _)
        rw [h0] at h
        change M.orientDeg z0 = 0
        omega
      map_add' := fun z₁ z₂ => M.orientDeg_add ⟨z₁.1, z₁.2⟩ ⟨z₂.1, z₂.2⟩
        ((LFCycleSub M.carrier n).add_mem z₁.2 z₂.2) }

lemma orientDegLinear_truncDiff_zero {n : ℕ} (M : OrientedPDManifold n) (c : TruncLF M 1) :
    orientDegLinear M (truncDiff M 0 c) = 0 :=
  (M.orientDeg_zero_iff ⟨(truncDiff M 0 c).1, (truncDiff M 0 c).2⟩).mpr ⟨c, rfl⟩

/-- `ℤ`-linear transport of `Cochain M p` along an integer equality `p = q`. -/
def cochainCast {M : Type*} [TopologicalSpace M] {p q : ℤ} (h : p = q) :
    Cochain M p →ₗ[ℤ] Cochain M q where
  toFun := Eq.mp (congrArg (Cochain M) h)
  map_add' := fun _ _ => by subst h; rfl
  map_smul' := fun _ _ => by subst h; rfl

lemma cochainCast_rfl {M : Type*} [TopologicalSpace M] {p : ℤ} (α : Cochain M p) :
    cochainCast (rfl : p = p) α = α := rfl

lemma cochainCast_trans {M : Type*} [TopologicalSpace M] {p q r : ℤ}
    (h1 : p = q) (h2 : q = r) (α : Cochain M p) :
    cochainCast h2 (cochainCast h1 α) = cochainCast (h1.trans h2) α := by
  subst h1; subst h2; rfl

lemma cochainCast_cochainPushforward {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) {p q : ℤ} (h : p = q) (α : Cochain M p) :
    cochainCast h (cochainPushforward f p α) = cochainPushforward f q (cochainCast h α) := by
  subst h; rfl

/-- `cochainDiff` as a `ℤ`-linear map. -/
def cochainDiffLin (M : Type*) [TopologicalSpace M] (p : ℤ) :
    Cochain M p →ₗ[ℤ] Cochain M (p + 1) where
  toFun := cochainDiff M p
  map_add' := cochainDiff_add M p
  map_smul' := cochainDiff_smul M p

lemma cochainCast_cochainDiffLin {M : Type*} [TopologicalSpace M] {p q : ℤ} (h : p = q)
    (α : Cochain M p) :
    cochainCast (congrArg (· + (1 : ℤ)) h) (cochainDiffLin M p α) =
    cochainDiffLin M q (cochainCast h α) := by
  subst h; rfl

lemma cochainDiffLin_sq (M : Type*) [TopologicalSpace M] (p : ℤ) (α : Cochain M p) :
    cochainDiffLin M (p + 1) (cochainDiffLin M p α) = 0 :=
  cochainDiff_sq M p α

/-- Sign `(-1) ^ (k.natAbs)` flips at every integer step `k + 1 ↦ k`. -/
lemma neg_one_pow_natAbs_succ (k : ℤ) :
    (-1 : ℤ) ^ (k + 1).natAbs = -((-1 : ℤ) ^ k.natAbs) := by
  have hmod : (k + 1).natAbs % 2 = (k.natAbs + 1) % 2 := by omega
  rcases Nat.even_or_odd k.natAbs with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h1 : Even k.natAbs := ⟨m, hm⟩
    have h2 : Odd (k + 1).natAbs := by
      rw [Nat.odd_iff]; omega
    rw [h1.neg_one_pow, h2.neg_one_pow]
  · have h1 : Odd k.natAbs := ⟨m, hm⟩
    have h2 : Even (k + 1).natAbs := by
      rw [Nat.even_iff]; omega
    rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num

lemma neg_one_pow_natAbs_ofNat (q : ℕ) :
    (-1 : ℤ) ^ (Int.ofNat q).natAbs = (-1 : ℤ) ^ q := rfl

lemma neg_one_pow_natAbs_sq (k : ℤ) :
    (-1 : ℤ) ^ k.natAbs * (-1 : ℤ) ^ k.natAbs = 1 := by
  rw [← mul_pow]; norm_num

/-- Horizontal differential on the `s`-th summand of `ZigzagComplex M` in degree `k + 1 → k`. -/
def horizCochainLin {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (s : ℕ) :
    Cochain M.carrier ((n : ℤ) - (k + 1 - (s : ℤ))) →ₗ[ℤ]
      Cochain M.carrier ((n : ℤ) - (k - (s : ℤ))) :=
  ((-1 : ℤ) ^ (k + 1).natAbs) •
    ((cochainCast (by omega : (n : ℤ) - (k + 1 - (s : ℤ)) + 1 = (n : ℤ) - (k - (s : ℤ)))).comp
      (cochainDiffLin M.carrier ((n : ℤ) - (k + 1 - (s : ℤ)))))

/-- Cast on the cochain factor for the vertical differential `(s + 1) → s` in degree `k + 1 → k`. -/
def vertCochainLin {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (s : ℕ) :
    Cochain M.carrier ((n : ℤ) - (k + 1 - ((s + 1 : ℕ) : ℤ))) →ₗ[ℤ]
      Cochain M.carrier ((n : ℤ) - (k - (s : ℤ))) :=
  cochainCast (by push_cast; omega)

/-- The `s`-th tensor summand of `ZigzagComplex M` in total degree `k`. -/
abbrev ZigzagTerm {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (s : ℕ) : Type :=
  Cochain M.carrier ((n : ℤ) - (k - (s : ℤ))) ⊗[ℤ] TruncLF M s

/-- Underlying direct sum of `ZigzagComplex M` in total degree `k`. -/
abbrev ZigzagX {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) : Type :=
  ⨁ s : ℕ, ZigzagTerm M k s

/-- Differential on the `s`-th summand of `ZigzagComplex M` in degree `k + 1 → k`. -/
noncomputable def zigzagDiffSummand {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) :
    (s : ℕ) → ZigzagTerm M (k + 1) s →+ ZigzagX M k
  | 0 =>
    (DirectSum.of (ZigzagTerm M k) 0).comp
      (TensorProduct.map (horizCochainLin M k 0) LinearMap.id).toAddMonoidHom
  | s + 1 =>
    (DirectSum.of (ZigzagTerm M k) (s + 1)).comp
      (TensorProduct.map (horizCochainLin M k (s + 1)) LinearMap.id).toAddMonoidHom +
    (DirectSum.of (ZigzagTerm M k) s).comp
      (TensorProduct.map (vertCochainLin M k s) (truncDiff M s)).toAddMonoidHom

/-- The total differential `ZigzagX M (k + 1) →+ ZigzagX M k`. -/
noncomputable def zigzagDiffLinear {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) :
    ZigzagX M (k + 1) →+ ZigzagX M k :=
  DirectSum.toAddMonoid (zigzagDiffSummand M k)

lemma cochainShiftCast_zero {M : Type*} [TopologicalSpace M] (n : ℕ) (k : ℤ) :
    cochainShiftCast n k (0 : Cochain M ((n : ℤ) - (k + 1) + 1)) = 0 :=
  (cochainCast (by omega : (n : ℤ) - (k + 1) + 1 = (n : ℤ) - k)).map_zero

lemma cochainShiftCast_add {M : Type*} [TopologicalSpace M] (n : ℕ) (k : ℤ)
    (a b : Cochain M ((n : ℤ) - (k + 1) + 1)) :
    cochainShiftCast n k (a + b) = cochainShiftCast n k a + cochainShiftCast n k b :=
  (cochainCast (by omega : (n : ℤ) - (k + 1) + 1 = (n : ℤ) - k)).map_add a b

lemma horizCochainLin_comp_horiz {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (s : ℕ)
    (α : Cochain M.carrier ((n : ℤ) - (k + 1 + 1 - (s : ℤ)))) :
    horizCochainLin M k s (horizCochainLin M (k + 1) s α) = 0 := by
  simp only [horizCochainLin, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  rw [← cochainCast_cochainDiffLin (h := (by omega :
      (n : ℤ) - (k + 1 + 1 - (s : ℤ)) + 1 = (n : ℤ) - (k + 1 - (s : ℤ))))]
  have hsq : cochainDiffLin M.carrier _ (cochainDiffLin M.carrier _ α) = 0 :=
    cochainDiff_sq M.carrier _ α
  rw [hsq, map_zero, map_zero, smul_zero, smul_zero]

lemma horiz_vert_anticomm {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (s : ℕ)
    (α : Cochain M.carrier ((n : ℤ) - (k + 1 + 1 - ((s + 1 : ℕ) : ℤ)))) :
    horizCochainLin M k s (vertCochainLin M (k + 1) s α) +
    vertCochainLin M k s (horizCochainLin M (k + 1) (s + 1) α) = 0 := by
  simp only [horizCochainLin, vertCochainLin, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  rw [← cochainCast_cochainDiffLin, cochainCast_trans, cochainCast_trans]
  rw [neg_one_pow_natAbs_succ (k + 1), neg_smul, add_neg_cancel]

lemma zigzagDiffLinear_sq {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (x : ⨁ s : ℕ, ZigzagTerm M (k + 1 + 1) s) :
    zigzagDiffLinear M k (zigzagDiffLinear M (k + 1) x) = 0 := by
  refine DirectSum.induction_on x (by simp) (fun s t => ?_) (fun x₁ x₂ h1 h2 => by
    rw [map_add, map_add, h1, h2, add_zero])
  refine TensorProduct.induction_on t (by simp) (fun α c => ?_) (fun t₁ t₂ h1 h2 => by
    rw [map_add, map_add, map_add, h1, h2, add_zero])
  cases s with
  | zero =>
    simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
      LinearMap.id_apply, horizCochainLin_comp_horiz, TensorProduct.zero_tmul, map_zero]
  | succ s' =>
    cases s' with
    | zero =>
      simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
        AddMonoidHom.add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        TensorProduct.map_tmul, LinearMap.id_apply, map_add, horizCochainLin_comp_horiz,
        TensorProduct.zero_tmul, map_zero, zero_add]
      rw [← map_add, ← TensorProduct.add_tmul, add_comm, horiz_vert_anticomm,
        TensorProduct.zero_tmul, map_zero]
    | succ s'' =>
      simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
        AddMonoidHom.add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        TensorProduct.map_tmul, LinearMap.id_apply, map_add, horizCochainLin_comp_horiz,
        TensorProduct.zero_tmul, map_zero, zero_add, truncDiff_sq, TensorProduct.tmul_zero,
        add_zero]
      rw [← map_add, ← TensorProduct.add_tmul]
      rw [add_comm (vertCochainLin M k (s'' + 1) _), horiz_vert_anticomm,
        TensorProduct.zero_tmul, map_zero]

/-- `AddMonoidHom` transport of `ZigzagX M a` along `a = b`. -/
def zigzagXCast {n : ℕ} (M : OrientedPDManifold n) {a b : ℤ} (h : a = b) :
    ZigzagX M a →+ ZigzagX M b where
  toFun := Eq.mp (congrArg (ZigzagX M) h)
  map_zero' := by subst h; rfl
  map_add' := fun _ _ => by subst h; rfl

lemma zigzagXCast_apply {n : ℕ} (M : OrientedPDManifold n) {a b : ℤ} (h : a = b)
    (x : ZigzagX M a) (s : ℕ) :
    (zigzagXCast M h x) s = Eq.mp (congrArg (fun r => ZigzagTerm M r s) h) (x s) := by
  subst h; rfl

lemma zigzagXCast_diff {n : ℕ} (M : OrientedPDManifold n) {a b : ℤ} (h : a = b)
    (y : ZigzagX M (a + 1)) :
    zigzagXCast M h (zigzagDiffLinear M a y) =
    zigzagDiffLinear M b (zigzagXCast M (congrArg (· + (1 : ℤ)) h) y) := by
  subst h; rfl

lemma zigzagXCast_of {n : ℕ} (M : OrientedPDManifold n) {a b : ℤ} (h : a = b)
    (s : ℕ) (α : Cochain M.carrier ((n : ℤ) - (a - (s : ℤ)))) (c : TruncLF M s) :
    zigzagXCast M h (DirectSum.of (ZigzagTerm M a) s (α ⊗ₜ[ℤ] c)) =
    DirectSum.of (ZigzagTerm M b) s
      (cochainCast (by rw [h] : (n : ℤ) - (a - (s : ℤ)) = (n : ℤ) - (b - (s : ℤ))) α ⊗ₜ[ℤ] c) := by
  subst h; rfl

lemma horiz_cast_eq {n : ℕ} (M : OrientedPDManifold n) {k' k : ℤ} (hk : k' + 1 = k) (s : ℕ)
    (u : ZigzagTerm M k s) :
    TensorProduct.map (horizCochainLin M k' s) LinearMap.id
      (Eq.mp (congrArg (fun r => ZigzagTerm M r s) hk.symm) u) =
    ((-1 : ℤ) ^ k.natAbs) •
      TensorProduct.map
        ((cochainCast (by omega : (n : ℤ) - (k - (s : ℤ)) + 1 = (n : ℤ) - (k' - (s : ℤ)))).comp
          (cochainDiffLin M.carrier ((n : ℤ) - (k - (s : ℤ))))) LinearMap.id u := by
  subst hk
  simp only [horizCochainLin, TensorProduct.map_smul_left]
  rfl

lemma vert_cast_eq {n : ℕ} (M : OrientedPDManifold n) {k' k : ℤ} (hk : k' + 1 = k) (s : ℕ)
    (u : ZigzagTerm M k (s + 1)) :
    TensorProduct.map (vertCochainLin M k' s) (truncDiff M s)
      (Eq.mp (congrArg (fun r => ZigzagTerm M r (s + 1)) hk.symm) u) =
    TensorProduct.map (cochainCast (by push_cast; omega :
        (n : ℤ) - (k - ((s + 1 : ℕ) : ℤ)) = (n : ℤ) - (k' - (s : ℤ)))) (truncDiff M s) u := by
  subst hk; rfl

/-- Natural intermediate complex `D_•(M) = Tot^⊕(C^{n-•}(M) ⊗_ℤ τ_{≥ n} C_•^{lf}(M)[-n])`. -/
noncomputable def ZigzagComplex {n : ℕ} (M : OrientedPDManifold n) : ZChainComplex where
  X k := ZigzagX M k
  d k := zigzagDiffLinear M k
  d_sq k := zigzagDiffLinear_sq M k

lemma zigzag_isZCycle_sub {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (x y : ZigzagX M k) (hx : IsZCycle (ZigzagComplex M) k x)
    (hy : IsZCycle (ZigzagComplex M) k y) :
    IsZCycle (ZigzagComplex M) k (x - y) := by
  change zigzagDiffLinear M (k - 1) (zigzagXCast M (sub_add_cancel k 1).symm (x - y)) = 0
  have hx' : zigzagDiffLinear M (k - 1) (zigzagXCast M (sub_add_cancel k 1).symm x) = 0 := hx
  have hy' : zigzagDiffLinear M (k - 1) (zigzagXCast M (sub_add_cancel k 1).symm y) = 0 := hy
  rw [map_sub, map_sub, hx', hy', sub_self]

lemma zigzag_isZCycle_diff {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (y : ZigzagX M (k + 1)) :
    IsZCycle (ZigzagComplex M) k (zigzagDiffLinear M k y) := by
  change zigzagDiffLinear M (k - 1)
    (zigzagXCast M (sub_add_cancel k 1).symm (zigzagDiffLinear M k y)) = 0
  rw [zigzagXCast_diff M (sub_add_cancel k 1).symm y, zigzagDiffLinear_sq M (k - 1)]

/-- Functorial map `ZigzagX M k →+ ZigzagX N k` for a homeomorphism `f`. -/
noncomputable def zigzagMapLinear {n : ℕ} {M N : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (k : ℤ) :
    ZigzagX M k →+ ZigzagX N k :=
  DirectSum.map fun s =>
    (TensorProduct.map (cochainPushforwardLinear f ((n : ℤ) - (k - (s : ℤ))))
      (truncPushforward f s)).toAddMonoidHom

lemma zigzagMap_refl {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (x : ZigzagX M k) :
    zigzagMapLinear (Homeomorph.refl M.carrier) k x = x := by
  refine DirectSum.induction_on x (by simp) (fun s t => ?_) (fun _ _ h1 h2 => by
    rw [map_add, h1, h2])
  refine TensorProduct.induction_on t (by simp) (fun α c => ?_) (fun _ _ h1 h2 => by
    rw [map_add, map_add, h1, h2])
  simp only [zigzagMapLinear, DirectSum.map_of, LinearMap.toAddMonoidHom_coe,
    TensorProduct.map_tmul, cochainPushforwardLinear, LinearMap.coe_mk, AddHom.coe_mk,
    cochainPushforward_refl, truncPushforward_refl]

lemma zigzagMap_trans {n : ℕ} {M N P : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (g : N.carrier ≃ₜ P.carrier) (k : ℤ)
    (x : ZigzagX M k) :
    zigzagMapLinear (f.trans g) k x = zigzagMapLinear g k (zigzagMapLinear f k x) := by
  refine DirectSum.induction_on x (by simp) (fun s t => ?_) (fun _ _ h1 h2 => by
    rw [map_add, map_add, map_add, h1, h2])
  refine TensorProduct.induction_on t (by simp) (fun α c => ?_) (fun _ _ h1 h2 => by
    rw [map_add, map_add, map_add, map_add, h1, h2])
  simp only [zigzagMapLinear, DirectSum.map_of, LinearMap.toAddMonoidHom_coe,
    TensorProduct.map_tmul, cochainPushforwardLinear, LinearMap.coe_mk, AddHom.coe_mk,
    cochainPushforward_trans, truncPushforward_trans]

lemma zigzagMap_comm_d {n : ℕ} {M N : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (k : ℤ) (x : ZigzagX M (k + 1)) :
    zigzagDiffLinear N k (zigzagMapLinear f (k + 1) x) =
    zigzagMapLinear f k (zigzagDiffLinear M k x) := by
  refine DirectSum.induction_on x (by simp) (fun s t => ?_) (fun _ _ h1 h2 => by
    rw [map_add, map_add, map_add, map_add, h1, h2])
  refine TensorProduct.induction_on t (by simp) (fun α c => ?_) (fun _ _ h1 h2 => by
    rw [map_add, map_add, map_add, map_add, map_add, h1, h2])
  have hhoriz : ∀ (s' : ℕ) (β : Cochain M.carrier ((n : ℤ) - (k + 1 - (s' : ℤ)))),
      horizCochainLin N k s' (cochainPushforward f _ β) =
      cochainPushforward f _ (horizCochainLin M k s' β) := by
    intro s' β
    simp only [horizCochainLin, LinearMap.smul_apply, LinearMap.comp_apply,
      cochainDiffLin, LinearMap.coe_mk, AddHom.coe_mk, cochainDiff_cochainPushforward,
      cochainCast_cochainPushforward, cochainPushforward_smul]
  have hvert : ∀ (s' : ℕ) (β : Cochain M.carrier ((n : ℤ) - (k + 1 - ((s' + 1 : ℕ) : ℤ)))),
      vertCochainLin N k s' (cochainPushforward f _ β) =
      cochainPushforward f _ (vertCochainLin M k s' β) := by
    intro s' β
    exact cochainCast_cochainPushforward f _ β
  cases s with
  | zero =>
    simp only [zigzagMapLinear, DirectSum.map_of, zigzagDiffLinear, DirectSum.toAddMonoid_of,
      zigzagDiffSummand, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      TensorProduct.map_tmul, LinearMap.id_apply, cochainPushforwardLinear,
      LinearMap.coe_mk, AddHom.coe_mk, hhoriz]
  | succ s' =>
    simp only [zigzagMapLinear, DirectSum.map_of, zigzagDiffLinear, DirectSum.toAddMonoid_of,
      zigzagDiffSummand, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      cochainPushforwardLinear, LinearMap.coe_mk, AddHom.coe_mk, hhoriz, hvert,
      truncDiff_pushforward]

/-- Bilinear helper for `zigzagLeftSummand` at `s = 0`. -/
def zigzagLeftBilin {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) :
    Cochain M.carrier ((n : ℤ) - (k - (0 : ℕ))) →ₗ[ℤ]
      TruncLF M 0 →ₗ[ℤ] Cochain M.carrier ((n : ℤ) - k) where
  toFun α :=
    { toFun := fun z => orientDegLinear M z • cochainCast (by omega) α
      map_add' := fun z₁ z₂ => by rw [map_add, add_smul]
      map_smul' := fun r z => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }
  map_add' α₁ α₂ := by
    ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, smul_add, LinearMap.add_apply]
  map_smul' r α := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_comm r, LinearMap.smul_apply,
      RingHom.id_apply]

/-- Left zigzag map `D_k(M) → C^{n-k}(M)`: `α ⊗ z ↦ orientDeg(z) • α` at `s=0`, else `0`. -/
noncomputable def zigzagLeftSummand {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) :
    (s : ℕ) → ZigzagTerm M k s →+ Cochain M.carrier ((n : ℤ) - k)
  | 0 => (TensorProduct.lift (zigzagLeftBilin M k)).toAddMonoidHom
  | _ + 1 => 0

lemma zigzagLeftSummand_zero_tmul {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (α : Cochain M.carrier ((n : ℤ) - (k - (0 : ℕ)))) (z : TruncLF M 0) :
    zigzagLeftSummand M k 0 (α ⊗ₜ[ℤ] z) = orientDegLinear M z • cochainCast (by omega) α := by
  change TensorProduct.lift (zigzagLeftBilin M k) (α ⊗ₜ[ℤ] z) = _
  rw [TensorProduct.lift.tmul]
  rfl

noncomputable def zigzagLeftLinear {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) :
    ZigzagX M k →+ Cochain M.carrier ((n : ℤ) - k) :=
  DirectSum.toAddMonoid (zigzagLeftSummand M k)

lemma zigzagLeft_chainMap {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (x : ZigzagX M (k + 1)) :
    cochainShiftCast n k
      (cochainDiff M.carrier ((n : ℤ) - (k + 1)) (zigzagLeftLinear M (k + 1) x)) =
    ((-1 : ℤ) ^ (k + 1).natAbs) • zigzagLeftLinear M k (zigzagDiffLinear M k x) := by
  refine DirectSum.induction_on x (by
    simp only [map_zero, cochainDiff_zero, smul_zero, cochainShiftCast_zero])
    (fun s t => ?_) (fun _ _ h1 h2 => by
      simp only [map_add, cochainDiff_add, smul_add, cochainShiftCast_add, h1, h2])
  refine TensorProduct.induction_on t (by
    simp only [map_zero, cochainDiff_zero, smul_zero, cochainShiftCast_zero])
    (fun α c => ?_) (fun _ _ h1 h2 => by
      simp only [map_add, cochainDiff_add, smul_add, cochainShiftCast_add, h1, h2])
  cases s with
  | zero =>
    simp only [zigzagLeftLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
      zigzagDiffSummand, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      TensorProduct.map_tmul, LinearMap.id_apply, zigzagLeftSummand_zero_tmul,
      horizCochainLin, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    rw [cochainDiff_smul, smul_comm (orientDegLinear M c) ((-1 : ℤ) ^ (k + 1).natAbs),
      ← smul_assoc, smul_eq_mul, neg_one_pow_natAbs_sq, one_smul]
    change cochainCast (by omega : (n : ℤ) - (k + 1) + 1 = (n : ℤ) - k)
        (orientDegLinear M c • cochainDiffLin M.carrier _ (cochainCast _ α)) =
      orientDegLinear M c • cochainCast (by omega : (n : ℤ) - (k - (0 : ℕ)) = (n : ℤ) - k)
        (cochainCast (by omega : (n : ℤ) - (k + 1 - (0 : ℕ)) + 1 = (n : ℤ) - (k - (0 : ℕ)))
          (cochainDiffLin M.carrier _ α))
    rw [map_smul, ← cochainCast_cochainDiffLin, cochainCast_trans, cochainCast_trans]
  | succ s' =>
    cases s' with
    | zero =>
      simp only [zigzagLeftLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
        zigzagDiffSummand, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
        zigzagLeftSummand_zero_tmul, orientDegLinear_truncDiff_zero, zero_smul]
      simp only [zigzagLeftSummand, AddMonoidHom.zero_apply, cochainDiff_zero, zero_add,
        smul_zero, cochainShiftCast_zero]
    | succ _ =>
      simp only [zigzagLeftLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
        zigzagDiffSummand, zigzagLeftSummand, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
        AddMonoidHom.zero_apply, cochainDiff_zero, add_zero, smul_zero, cochainShiftCast_zero]

lemma zigzagLeft_natural {n : ℕ} {M N : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (hf : IsOrientationPreservingHomeo M N f) (k : ℤ)
    (x : ZigzagX M k) :
    zigzagLeftLinear N k (zigzagMapLinear f k x) =
    cochainPushforward f ((n : ℤ) - k) (zigzagLeftLinear M k x) := by
  refine DirectSum.induction_on x (by
    simp only [map_zero]; exact (cochainPushforwardLinear f _).map_zero.symm)
    (fun s t => ?_) (fun _ _ h1 h2 => by
      simp only [map_add, cochainPushforward_add, h1, h2])
  refine TensorProduct.induction_on t (by
    simp only [map_zero]; exact (cochainPushforwardLinear f _).map_zero.symm)
    (fun α c => ?_) (fun _ _ h1 h2 => by
      simp only [map_add, cochainPushforward_add, h1, h2])
  cases s with
  | zero =>
    simp only [zigzagMapLinear, DirectSum.map_of, zigzagLeftLinear, DirectSum.toAddMonoid_of,
      LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, zigzagLeftSummand_zero_tmul,
      cochainPushforwardLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have hdeg : orientDegLinear N (truncPushforward f 0 c) = orientDegLinear M c :=
      hf ⟨c.1, c.2⟩ (isLFCycle_pushforward f (Int.ofNat n) c.1 c.2)
    rw [hdeg, cochainCast_cochainPushforward, cochainPushforward_smul]
  | succ _ =>
    simp only [zigzagMapLinear, DirectSum.map_of, zigzagLeftLinear, DirectSum.toAddMonoid_of,
      LinearMap.toAddMonoidHom_coe, zigzagLeftSummand, TensorProduct.map_tmul,
      AddMonoidHom.zero_apply]
    exact (cochainPushforwardLinear f _).map_zero.symm

/-- Bilinear cap product at summand `s`: `C^{n-(k-s)}(M) ⊗ TruncLF M s → LFChain M k`. -/
noncomputable def capProductAt {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) (s : ℕ) :
    Cochain M.carrier ((n : ℤ) - (k - (s : ℤ))) →ₗ[ℤ] TruncLF M s →ₗ[ℤ] LFChain M.carrier k :=
  match k with
  | Int.ofNat q =>
    if h : q ≤ n + s then
      { toFun := fun α =>
        { toFun := fun c =>
            let α' : SingSimplex M.carrier (n + s - q) → ℤ :=
              cochainCast (by
                change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega :
                (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q)) α
            let c' : LFChainSubmodule M.carrier (q + (n + s - q)) :=
              castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s c)
            capProductNat q (n + s - q) α' c'
          map_add' := fun c₁ c₂ => by
            let α' : SingSimplex M.carrier (n + s - q) → ℤ :=
              cochainCast (by
                change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega :
                (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q)) α
            change capProductNat q (n + s - q) α'
                (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s (c₁ + c₂))) =
              capProductNat q (n + s - q) α'
                (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s c₁)) +
              capProductNat q (n + s - q) α'
                (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s c₂))
            rw [map_add, castLFSub_add, capProductNat_add_right]
          map_smul' := fun r c => by
            let α' : SingSimplex M.carrier (n + s - q) → ℤ :=
              cochainCast (by
                change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega :
                (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q)) α
            change capProductNat q (n + s - q) α'
                (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s (r • c))) =
              r • capProductNat q (n + s - q) α'
                (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s c))
            rw [map_smul, castLFSub_smul, capProductNat_smul_right] }
        map_add' := fun α₁ α₂ => by
          ext c
          have hcast : (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q) := by
            change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega
          let α₁' : SingSimplex M.carrier (n + s - q) → ℤ := cochainCast hcast α₁
          let α₂' : SingSimplex M.carrier (n + s - q) → ℤ := cochainCast hcast α₂
          change capProductNat q (n + s - q) (cochainCast hcast (α₁ + α₂)) _ =
            capProductNat q (n + s - q) α₁' _ + capProductNat q (n + s - q) α₂' _
          have hsum : (cochainCast hcast (α₁ + α₂) : SingSimplex M.carrier (n + s - q) → ℤ) =
              α₁' + α₂' := map_add (cochainCast hcast) α₁ α₂
          rw [hsum, capProductNat_add_left]
        map_smul' := fun r α => by
          ext c
          have hcast : (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q) := by
            change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega
          let α' : SingSimplex M.carrier (n + s - q) → ℤ := cochainCast hcast α
          change capProductNat q (n + s - q) (cochainCast hcast (r • α)) _ =
            r • capProductNat q (n + s - q) α' _
          have hsm : (cochainCast hcast (r • α) : SingSimplex M.carrier (n + s - q) → ℤ) =
              r • α' := map_smul (cochainCast hcast) r α
          rw [hsm, capProductNat_smul_left] }
    else 0
  | Int.negSucc _ => 0

noncomputable def zigzagRightLinear {n : ℕ} (M : OrientedPDManifold n) (k : ℤ) :
    ZigzagX M k →+ LFChain M.carrier k :=
  DirectSum.toAddMonoid fun s => (TensorProduct.lift (capProductAt M k s)).toAddMonoidHom

lemma capProductNat_cast {X : Type*} [TopologicalSpace X] {q p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (hm : q + p₁ = q + p₂) (β : SingSimplex X p₁ → ℤ) (d : LFChainSubmodule X (q + p₁)) :
    capProductNat q p₂ (cochainCast (congrArg Int.ofNat hp) β) (castLFSub hm d) =
    capProductNat q p₁ β d := by
  subst hp; rfl

lemma eq_mp_lfSub {X : Type*} [TopologicalSpace X] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (c : LFChainSubmodule X m₁) :
    Eq.mp (congrArg (fun m => ↥(LFChainSubmodule X m)) hm) c = castLFSub hm c := by
  subst hm; rfl

lemma capProduct_ofNat_pos {X : Type*} [TopologicalSpace X] (n q : ℕ) (h : q ≤ n)
    (α : Cochain X ((n : ℤ) - Int.ofNat q)) (c : LFChain X (Int.ofNat n)) :
    capProduct n (Int.ofNat q) α c =
    capProductNat q (n - q) (cochainCast (Int.ofNat_sub h).symm α)
      (castLFSub (Nat.add_sub_of_le h).symm c) := by
  have h1 : capProduct n (Int.ofNat q) α c =
      capProductNat q (n - q) (cochainCast (Int.ofNat_sub h).symm α)
        (Eq.mp (congrArg (fun m => ↥(LFChainSubmodule X m)) (Nat.add_sub_of_le h).symm) c) := by
    unfold capProduct
    dsimp only
    apply congrFun
    apply congrFun
    exact dif_pos h
  exact h1.trans (congrArg (capProductNat q (n - q) _) (eq_mp_lfSub _ c))

lemma capProduct_ofNat_neg {X : Type*} [TopologicalSpace X] (n q : ℕ) (h : ¬ q ≤ n)
    (α : Cochain X ((n : ℤ) - Int.ofNat q)) (c : LFChain X (Int.ofNat n)) :
    capProduct n (Int.ofNat q) α c = 0 := by
  unfold capProduct
  dsimp only
  apply congrFun
  apply congrFun
  exact dif_neg h

lemma capProductAt_zero_eq_capProduct {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (α : Cochain M.carrier ((n : ℤ) - k)) (μ : TruncLF M 0) :
    capProductAt M k 0 (cochainCast (by omega : (n : ℤ) - k = (n : ℤ) - (k - (0 : ℕ))) α) μ =
    capProduct n k α μ.1 := by
  cases k with
  | negSucc _ => rfl
  | ofNat q =>
    by_cases h : q ≤ n
    · have h' : q ≤ n + 0 := h
      rw [capProduct_ofNat_pos n q h α μ.1]
      have hcast0 : (n : ℤ) - (Int.ofNat q - ((0 : ℕ) : ℤ)) = Int.ofNat (n + 0 - q) := by
        change (n : ℤ) - ((q : ℤ) - ((0 : ℕ) : ℤ)) = ((n + 0 - q : ℕ) : ℤ); omega
      let αL : SingSimplex M.carrier (n - q) → ℤ :=
        cochainCast hcast0
          (cochainCast (by omega : (n : ℤ) - Int.ofNat q = (n : ℤ) - (Int.ofNat q - (0 : ℕ))) α)
      have hL : capProductAt M (Int.ofNat q) 0
          (cochainCast (by omega : (n : ℤ) - Int.ofNat q = (n : ℤ) - (Int.ofNat q - (0 : ℕ))) α) μ =
          capProductNat q (n - q) αL (castLFSub (Nat.add_sub_of_le h).symm μ.1) := by
        simp only [capProductAt, dif_pos h']
        rfl
      have hα : αL = (cochainCast (Int.ofNat_sub h).symm α : SingSimplex M.carrier (n - q) → ℤ) :=
        cochainCast_trans _ _ α
      rw [hL, hα]
    · have h' : ¬ (q ≤ n + 0) := h
      rw [capProduct_ofNat_neg n q h α μ.1]
      simp only [capProductAt, dif_neg h', LinearMap.zero_apply]

lemma zigzagRight_chainMap {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (x : ZigzagX M (k + 1)) :
    lfBoundary M.carrier k (zigzagRightLinear M (k + 1) x) =
    zigzagRightLinear M k (zigzagDiffLinear M k x) := by
  refine DirectSum.induction_on x (by simp [lfBoundary_zero]) (fun s t => ?_)
    (fun _ _ h1 h2 => by simp only [map_add, lfBoundary_add, h1, h2])
  refine TensorProduct.induction_on t (by simp [lfBoundary_zero]) (fun α c => ?_)
    (fun _ _ h1 h2 => by simp only [map_add, lfBoundary_add, h1, h2])
  cases k with
  | negSucc _ => rfl
  | ofNat q =>
    by_cases hle : q + 1 ≤ n + s
    · -- Main case `q + 1 ≤ n + s`: Leibniz rule!
      have hle' : q ≤ n + s := by omega
      set p := n + s - (q + 1) with hp_def
      have hp1 : n + s - q = p + 1 := by omega
      have hqp : q + 1 + p = n + s := by omega
      have hα_cast : (n : ℤ) - (Int.ofNat q + 1 - (s : ℤ)) = Int.ofNat p := by
        change (n : ℤ) - (((q : ℤ) + 1) - (s : ℤ)) = (p : ℤ); omega
      let αp : SingSimplex M.carrier p → ℤ := cochainCast hα_cast α
      have hLHS_eq :
          lfBoundary M.carrier (Int.ofNat q)
            (zigzagRightLinear M (Int.ofNat q + 1)
              (DirectSum.of (ZigzagTerm M (Int.ofNat q + 1)) s (α ⊗ₜ[ℤ] c))) =
          lfBoundaryNat q (capProductNat (q + 1) p αp
            (castLFSub hqp.symm (truncToLFSub M s c))) := by
        simp only [zigzagRightLinear, DirectSum.toAddMonoid_of, LinearMap.toAddMonoidHom_coe,
          TensorProduct.lift.tmul]
        change lfBoundaryNat q (capProductAt M (Int.ofNat (q + 1)) s α c) = _
        simp only [capProductAt, dif_pos hle, LinearMap.coe_mk, AddHom.coe_mk]
        rfl
      rw [hLHS_eq, lfBoundaryNat_capProductNat]
      -- Simplify horizontal term: `(-1)^(q+1) • capProductNat q (p+1) (cochainDiffNat p α') c'`
      have hhoriz_term :
          capProductAt M (Int.ofNat q) s (horizCochainLin M (Int.ofNat q) s α) c =
          ((-1 : ℤ) ^ (q + 1)) •
            capProductNat q (p + 1) (cochainDiffNat p αp)
              (castLFSub (Nat.add_right_comm q 1 p)
                (castLFSub hqp.symm (truncToLFSub M s c))) := by
        have hcast_q : (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q) := by
          change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega
        simp only [capProductAt, dif_pos hle', LinearMap.coe_mk, AddHom.coe_mk,
          horizCochainLin, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
        let β0 : SingSimplex M.carrier (n + s - q) → ℤ :=
          cochainCast hcast_q
            (cochainCast (by omega :
                (n : ℤ) - (Int.ofNat q + 1 - (s : ℤ)) + 1 = (n : ℤ) - (Int.ofNat q - (s : ℤ)))
              (cochainDiffLin M.carrier _ α))
        change ((-1 : ℤ) ^ (Int.ofNat q + 1).natAbs) •
            capProductNat q (n + s - q) β0
              (castLFSub (Nat.add_sub_of_le hle').symm (truncToLFSub M s c)) = _
        have hsign : (-1 : ℤ) ^ (Int.ofNat q + 1).natAbs = (-1 : ℤ) ^ (q + 1) := rfl
        rw [hsign]
        congr 1
        have hcast_c :
            castLFSub (Nat.add_sub_of_le hle').symm (truncToLFSub M s c) =
            castLFSub (by omega : q + p + 1 = q + (n + s - q))
              (castLFSub (Nat.add_right_comm q 1 p)
                (castLFSub hqp.symm (truncToLFSub M s c))) := by
          rw [castLFSub_trans, castLFSub_trans]
        have hα_eq :
            β0 = cochainCast (congrArg Int.ofNat hp1.symm) (cochainDiffNat p αp) := by
          dsimp only [β0]
          rw [cochainCast_trans]
          have hstep := cochainCast_cochainDiffLin hα_cast α
          have hcast_q1 : (n : ℤ) - (Int.ofNat q + 1 - (s : ℤ)) + 1 = Int.ofNat (n + s - q) := by
            change (n : ℤ) - (((q : ℤ) + 1) - (s : ℤ)) + 1 = ((n + s - q : ℕ) : ℤ); omega
          have hstep2 : cochainCast (congrArg Int.ofNat hp1.symm)
              (cochainDiffLin M.carrier (Int.ofNat p) (cochainCast hα_cast α)) =
            cochainCast hcast_q1 (cochainDiffLin M.carrier _ α) := by
            rw [← hstep, cochainCast_trans]
          exact hstep2.symm
        rw [hα_eq, hcast_c]
        clear hα_eq hcast_c
        exact capProductNat_cast hp1.symm _ (cochainDiffNat p αp)
          (castLFSub (Nat.add_right_comm q 1 p) (castLFSub hqp.symm (truncToLFSub M s c)))
      -- Now split on `s = 0` vs `s = s' + 1` for the vertical term!
      cases s with
      | zero =>
        simp only [zigzagRightLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
          zigzagDiffSummand, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
          TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul]
        rw [hhoriz_term]
        have hc_cyc : lfBoundaryNat (q + p)
            (castLFSub (Nat.add_right_comm q 1 p)
              (castLFSub hqp.symm (truncToLFSub M 0 c))) = 0 := by
          rw [castLFSub_trans]
          exact lfBoundaryNat_of_isLFCycle (by omega) c.1 c.2
        rw [hc_cyc]
        have hzero : capProductNat q p αp 0 = 0 := by
          simpa using capProductNat_smul_right q p αp 0 0
        rw [hzero, zero_add]
      | succ s' =>
        simp only [zigzagRightLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
          zigzagDiffSummand, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
          LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
          TensorProduct.lift.tmul]
        rw [hhoriz_term, add_comm]
        congr 1
        have hle_prev : q ≤ n + s' := by omega
        have hp_prev : n + s' - q = p := by omega
        have hcast_prev : (n : ℤ) - (Int.ofNat q - (s' : ℤ)) = Int.ofNat (n + s' - q) := by
          change (n : ℤ) - ((q : ℤ) - (s' : ℤ)) = ((n + s' - q : ℕ) : ℤ); omega
        let α_prev : SingSimplex M.carrier (n + s' - q) → ℤ :=
          cochainCast hcast_prev (cochainCast (by push_cast; omega) α)
        have hgoal_rhs :
            capProductAt M (Int.ofNat q) s' (vertCochainLin M (Int.ofNat q) s' α)
              (truncDiff M s' c) =
            capProductNat q (n + s' - q) α_prev
              (castLFSub (Nat.add_sub_of_le hle_prev).symm
                (truncToLFSub M s' (truncDiff M s' c))) := by
          simp only [capProductAt, dif_pos hle_prev, vertCochainLin]
          rfl
        have hα_prev :
            α_prev = (cochainCast (congrArg Int.ofNat hp_prev.symm)
              (cochainCast hα_cast α) : SingSimplex M.carrier (n + s' - q) → ℤ) := by
          dsimp only [α_prev]
          rw [cochainCast_trans, cochainCast_trans]
        have hc_prev :
            castLFSub (Nat.add_sub_of_le hle_prev).symm (truncToLFSub M s' (truncDiff M s' c)) =
            castLFSub (by omega : q + p = q + (n + s' - q))
              (lfBoundaryNat (q + p)
                (castLFSub (Nat.add_right_comm q 1 p)
                  (castLFSub hqp.symm (truncToLFSub M (s' + 1) c)))) := by
          have hqp_eq : q + p = n + s' := by omega
          have hbd : truncToLFSub M s' (truncDiff M s' c) = lfBoundaryNat (n + s') c := by
            cases s' <;> rfl
          rw [hbd, castLFSub_trans, ← castLFSub_lfBoundaryNat hqp_eq.symm, castLFSub_trans]
          rfl
        rw [hgoal_rhs, hα_prev, hc_prev]
        clear hgoal_rhs hα_prev hc_prev α_prev
        exact (capProductNat_cast hp_prev.symm _ αp _).symm
    · -- Case `q + 1 > n + s`: both sides are `0`!
      have hLHS0 :
          lfBoundary M.carrier (Int.ofNat q)
            (zigzagRightLinear M (Int.ofNat q + 1)
              (DirectSum.of (ZigzagTerm M (Int.ofNat q + 1)) s (α ⊗ₜ[ℤ] c))) = 0 := by
        simp only [zigzagRightLinear, DirectSum.toAddMonoid_of, LinearMap.toAddMonoidHom_coe,
          TensorProduct.lift.tmul]
        change lfBoundaryNat q (capProductAt M (Int.ofNat (q + 1)) s α c) = 0
        simp only [capProductAt, dif_neg hle, LinearMap.zero_apply]
        exact lfBoundary_zero M.carrier (Int.ofNat q)
      rw [hLHS0]
      -- Horizontal term: `α` has degree `n - (q + 1 - s) < 0`, so `α : PUnit` and `horiz = 0`!
      have hhoriz0 : horizCochainLin M (Int.ofNat q) s α = 0 := by
        have hneg : ∃ m : ℕ, (n : ℤ) - (Int.ofNat q + 1 - (s : ℤ)) = Int.negSucc m :=
          ⟨q - (n + s), by
            rw [Int.negSucc_eq]
            change (n : ℤ) - (((q : ℤ) + 1) - (s : ℤ)) = -(((q - (n + s) : ℕ) : ℤ) + 1); omega⟩
        rcases hneg with ⟨m, hm⟩
        simp only [horizCochainLin, LinearMap.smul_apply, LinearMap.comp_apply]
        have hd0 : cochainDiffLin M.carrier ((n : ℤ) - (Int.ofNat q + 1 - (s : ℤ))) α = 0 := by
          have : cochainDiffLin M.carrier (Int.negSucc m) (cochainCast hm α) = 0 := by
            cases m with
            | zero => rfl
            | succ _ => rfl
          have hback := cochainCast_cochainDiffLin hm α
          rw [this] at hback
          have hinv := congrArg (cochainCast (congrArg (· + (1 : ℤ)) hm.symm)) hback
          rw [cochainCast_trans, map_zero] at hinv
          exact hinv
        rw [hd0, map_zero, smul_zero]
      cases s with
      | zero =>
        simp only [zigzagRightLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
          zigzagDiffSummand, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
          TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul,
          hhoriz0, map_zero, LinearMap.zero_apply]
      | succ s' =>
        have hle_prev : ¬ (q ≤ n + s') := by omega
        simp only [zigzagRightLinear, zigzagDiffLinear, DirectSum.toAddMonoid_of,
          zigzagDiffSummand, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
          LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
          TensorProduct.lift.tmul, hhoriz0, map_zero, LinearMap.zero_apply, zero_add,
          capProductAt, dif_neg hle_prev]

lemma zigzagRight_natural {n : ℕ} {M N : OrientedPDManifold n}
    (f : M.carrier ≃ₜ N.carrier) (k : ℤ) (x : ZigzagX M k) :
    zigzagRightLinear N k (zigzagMapLinear f k x) =
    lfPushforward f k (zigzagRightLinear M k x) := by
  refine DirectSum.induction_on x (by
    simp only [map_zero]
    cases k with
    | ofNat m => exact (lfPushforwardNatLinear f m).map_zero.symm
    | negSucc _ => rfl)
    (fun s t => ?_) (fun _ _ h1 h2 => by
      simp only [map_add, lfPushforward_add, h1, h2])
  refine TensorProduct.induction_on t (by
    simp only [map_zero]
    cases k with
    | ofNat m => exact (lfPushforwardNatLinear f m).map_zero.symm
    | negSucc _ => rfl)
    (fun α c => ?_) (fun _ _ h1 h2 => by
      simp only [map_add, lfPushforward_add, h1, h2])
  cases k with
  | negSucc _ => rfl
  | ofNat q =>
    simp only [zigzagMapLinear, DirectSum.map_of, zigzagRightLinear, DirectSum.toAddMonoid_of,
      LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      cochainPushforwardLinear, LinearMap.coe_mk, AddHom.coe_mk, capProductAt]
    by_cases h : q ≤ n + s
    · rw [dif_pos h, dif_pos h]
      have hcast_q : (n : ℤ) - (Int.ofNat q - (s : ℤ)) = Int.ofNat (n + s - q) := by
        change (n : ℤ) - ((q : ℤ) - (s : ℤ)) = ((n + s - q : ℕ) : ℤ); omega
      let αN : SingSimplex N.carrier (n + s - q) → ℤ :=
        cochainCast hcast_q (cochainPushforward f ((n : ℤ) - (Int.ofNat q - (s : ℤ))) α)
      let αM : SingSimplex M.carrier (n + s - q) → ℤ := cochainCast hcast_q α
      change capProductNat q (n + s - q) αN
          (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub N s (truncPushforward f s c))) =
        lfPushforwardNat f q (capProductNat q (n + s - q) αM
          (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s c)))
      have hα_pf : αN = fun σ => αM ((homeoToCont f.symm).comp σ) :=
        cochainCast_cochainPushforward f hcast_q α
      have hc_pf :
          castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub N s (truncPushforward f s c)) =
          lfPushforwardNat f (q + (n + s - q))
            (castLFSub (Nat.add_sub_of_le h).symm (truncToLFSub M s c)) := by
        have htr : truncToLFSub N s (truncPushforward f s c) =
            lfPushforwardNat f (n + s) (truncToLFSub M s c) := by
          cases s <;> rfl
        rw [htr, castLFSub_lfPushforward f]
      rw [hα_pf, hc_pf]
      exact capProductNat_pushforward f q (n + s - q) αM _
    · rw [dif_neg h, dif_neg h]
      simp only [LinearMap.zero_apply, lfPushforward]
      exact (lfPushforwardNatLinear f q).map_zero.symm

/-! ### Section 7: 3-step exactness proof (Steps A -> B -> C) and `existsNaturalZigzag_all` -/

/-- Kernel complex `C_• = ker(orientDeg : TruncLF M → ℤ[0])`. -/
def KerOrient {n : ℕ} (M : OrientedPDManifold n) : ℕ → Type
  | 0 => LinearMap.ker (orientDegLinear M)
  | s + 1 => TruncLF M (s + 1)

instance instAddCommGroupKerOrient {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → AddCommGroup (KerOrient M s)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (orientDegLinear M)))
  | s + 1 => instAddCommGroupTruncLF M (s + 1)

instance instTorsionFreeKerOrient {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → Module.IsTorsionFree ℤ (KerOrient M s)
  | 0 => Function.Injective.moduleIsTorsionFree
      (LinearMap.ker (orientDegLinear M)).subtype Subtype.val_injective (fun _ _ => rfl)
  | s + 1 => instTorsionFreeTruncLF M (s + 1)

instance instFlatKerOrient {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) :
    Module.Flat ℤ (KerOrient M s) :=
  inferInstance

/-- Inclusion `KerOrient M s →ₗ[ℤ] TruncLF M s`. -/
def kerOrientIncl {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → KerOrient M s →ₗ[ℤ] TruncLF M s
  | 0 => (LinearMap.ker (orientDegLinear M)).subtype
  | _ + 1 => LinearMap.id

lemma kerOrientIncl_injective {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) :
    Function.Injective (kerOrientIncl M s) := by
  cases s with
  | zero => exact Subtype.val_injective
  | succ _ => exact Function.injective_id

/-- Differential `KerOrient M (s + 1) →ₗ[ℤ] KerOrient M s`. -/
noncomputable def kerOrientDiff {n : ℕ} (M : OrientedPDManifold n) :
    (s : ℕ) → KerOrient M (s + 1) →ₗ[ℤ] KerOrient M s
  | 0 =>
    { toFun := fun c => ⟨truncDiff M 0 c, orientDegLinear_truncDiff_zero M c⟩
      map_add' := fun _ _ => Subtype.ext (map_add (truncDiff M 0) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (truncDiff M 0) _ _) }
  | s + 1 => truncDiff M (s + 1)

lemma kerOrientIncl_diff {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) (c : KerOrient M (s + 1)) :
    kerOrientIncl M s (kerOrientDiff M s c) = truncDiff M s (kerOrientIncl M (s + 1) c) := by
  cases s <;> rfl

lemma kerOrientDiff_zero_surj {n : ℕ} (M : OrientedPDManifold n) :
    Function.Surjective (kerOrientDiff M 0) := by
  intro ⟨z, hz⟩
  have hbd : IsLFBoundary M.carrier (Int.ofNat n) z.1 :=
    (M.orientDeg_zero_iff ⟨z.1, z.2⟩).mp hz
  rcases hbd with ⟨b, hb⟩
  exact ⟨b, Subtype.ext (Subtype.ext hb)⟩

lemma kerOrientDiff_exact {n : ℕ} (M : OrientedPDManifold n) (s : ℕ) :
    Function.Exact (kerOrientDiff M (s + 1)) (kerOrientDiff M s) := by
  intro c
  constructor
  · intro hc
    let c' : LFChainSubmodule M.carrier (n + s + 1) := c
    have hcyc : IsLFCycle M.carrier (Int.ofNat (n + s + 1)) c' := by
      rw [isLFCycle_ofNat_succ]
      cases s with
      | zero => exact congrArg (fun u => u.1.1) hc
      | succ s' => exact hc
    have hbd : IsLFBoundary M.carrier (Int.ofNat (n + s + 1)) c' :=
      M.top_vanishing (Int.ofNat (n + s + 1))
        (by change (n : ℤ) < ((n + s + 1 : ℕ) : ℤ); omega) c' hcyc
    rcases hbd with ⟨b, hb⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    cases s with
    | zero => exact Subtype.ext (truncDiff_sq M 0 b)
    | succ s' => exact truncDiff_sq M (s' + 1) b

lemma lTensor_kerOrientDiff_surj {n : ℕ} (M : OrientedPDManifold n)
    {P : Type*} [AddCommGroup P] [Module ℤ P] :
    Function.Surjective (LinearMap.lTensor P (kerOrientDiff M 0)) :=
  LinearMap.lTensor_surjective P (kerOrientDiff_zero_surj M)

lemma lTensor_kerOrientDiff_exact {n : ℕ} (M : OrientedPDManifold n)
    {P : Type*} [AddCommGroup P] [Module ℤ P] [Module.Flat ℤ P] (s : ℕ) :
    Function.Exact (LinearMap.lTensor P (kerOrientDiff M (s + 1)))
      (LinearMap.lTensor P (kerOrientDiff M s)) :=
  Module.Flat.lTensor_exact P (kerOrientDiff_exact M s)

/-- Submodules of `Cochain M p` are torsion-free (hence flat over `ℤ`). -/
instance instTorsionFreeSubmoduleCochain (M : Type*) [TopologicalSpace M] (p : ℤ)
    (S : Submodule ℤ (Cochain M p)) : Module.IsTorsionFree ℤ S :=
  Function.Injective.moduleIsTorsionFree S.subtype Subtype.val_injective (fun _ _ => rfl)

/-- 3-Step Exactness Theorem (Steps A → B → C): every cycle in `ZigzagComplex M` mapped to `0`
by `zigzagLeftLinear` is a boundary in `ZigzagComplex M`. -/
lemma zigzag_left_ker_exact {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (x : ⨁ s : ℕ, ZigzagTerm M k s) (hx_cyc : IsZCycle (ZigzagComplex M) k x)
    (hx_left : zigzagLeftLinear M k x = 0) :
    IsZBoundary (ZigzagComplex M) k x := by
  classical
  -- Step 0: Lift `x` from `⨁ s, Cochain ⊗ TruncLF` into `⨁ s, Cochain ⊗ KerOrient`!
  let K (r : ℤ) := Cochain M.carrier ((n : ℤ) - r)
  have hlift0 : ∃ xt : ∀ s : ℕ, K (k - (s : ℤ)) ⊗[ℤ] KerOrient M s,
      (∀ s, s ∉ x.support → xt s = 0) ∧
      ∀ (s : ℕ), LinearMap.lTensor (K (k - (s : ℤ))) (kerOrientIncl M s) (xt s) = x s := by
    have h0_mem : ∃ u0 : K (k - (0 : ℕ)) ⊗[ℤ] KerOrient M 0,
        LinearMap.lTensor (K (k - (0 : ℕ))) (kerOrientIncl M 0) u0 = x 0 := by
      have hex_orient : Function.Exact (kerOrientIncl M 0) (orientDegLinear M) := by
        intro z; exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨⟨_, h⟩, he⟩ => he ▸ h⟩
      have hex_ten := Module.Flat.lTensor_exact (K (k - (0 : ℕ))) hex_orient
      have hmap0 : LinearMap.lTensor (K (k - (0 : ℕ))) (orientDegLinear M) (x 0) = 0 := by
        -- Compare `zigzagLeftLinear M k x` with `(id ⊗ orientDeg) (x 0)` via `TensorProduct.rid`!
        have hlx : zigzagLeftSummand M k 0 (x 0) = 0 := by
          have hsum : zigzagLeftLinear M k x = zigzagLeftSummand M k 0 (x 0) := by
            conv_lhs => rw [← DirectSum.sum_support_of x]
            rw [map_sum]
            by_cases h0s : (0 : ℕ) ∈ x.support
            · rw [Finset.sum_eq_single 0]
              · simp [zigzagLeftLinear]
              · intro s _ hs0
                cases s with
                | zero => exact (hs0 rfl).elim
                | succ s' => simp [zigzagLeftLinear, zigzagLeftSummand]
              · intro h0'; exact (h0' h0s).elim
            · have hx0 : x 0 = 0 := by
                by_contra hne; exact h0s (DFinsupp.mem_support_iff.mpr hne)
              rw [hx0, map_zero]
              refine Finset.sum_eq_zero fun s hs => ?_
              cases s with
              | zero => exact (h0s hs).elim
              | succ s' => simp [zigzagLeftLinear, zigzagLeftSummand]
          rw [← hsum, hx_left]
        -- `TensorProduct.rid ℤ (K (k - 0))` matches `zigzagLeftSummand 0 t` up to `cochainCast`.
        apply (TensorProduct.rid ℤ (K (k - (0 : ℕ)))).injective
        rw [map_zero]
        have hrid : ∀ t : ZigzagTerm M k 0,
            TensorProduct.rid ℤ (K (k - (0 : ℕ)))
              (LinearMap.lTensor (K (k - (0 : ℕ))) (orientDegLinear M) t) =
            cochainCast (by omega : (n : ℤ) - k = (n : ℤ) - (k - (0 : ℕ)))
              (zigzagLeftSummand M k 0 t) := by
          intro t
          refine TensorProduct.induction_on t (by simp) (fun α c => ?_) (fun _ _ h1 h2 => by
            simp only [map_add, h1, h2])
          simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, zigzagLeftSummand_zero_tmul,
            map_smul, cochainCast_trans, cochainCast_rfl]
        rw [hrid (x 0), hlx, map_zero]
      exact (hex_ten (x 0)).mp hmap0
    refine ⟨fun s => match s with
      | 0 => if (0 : ℕ) ∈ x.support then h0_mem.choose else 0
      | s' + 1 => x (s' + 1), ?_, ?_⟩
    · intro s hs
      cases s with
      | zero => exact if_neg hs
      | succ s' => exact DFinsupp.notMem_support_iff.mp hs
    · intro s
      cases s with
      | zero =>
        by_cases h0s : (0 : ℕ) ∈ x.support
        · rw [if_pos h0s]; exact h0_mem.choose_spec
        · rw [if_neg h0s, map_zero, DFinsupp.notMem_support_iff.mp h0s]
      | succ s' =>
        let u : K (k - ((s' + 1 : ℕ) : ℤ)) ⊗[ℤ] TruncLF M (s' + 1) := x (s' + 1)
        change LinearMap.lTensor (K (k - ((s' + 1 : ℕ) : ℤ))) LinearMap.id u = u
        exact TensorProduct.induction_on u (by simp)
          (fun _ _ => rfl) (fun _ _ h1 h2 => by rw [map_add, h1, h2])
  rcases hlift0 with ⟨xt, hxt_supp, hxt_eq⟩
  -- Extract the cycle equation of `xt` at every summand `s`:
  -- `(horiz ⊗ id)(xt s) + (vert ⊗ kerOrientDiff s)(xt (s + 1)) = 0` at every summand `s`.
  have hcyc_x : ∀ s : ℕ,
      TensorProduct.map (horizCochainLin M (k - 1) s) LinearMap.id
        (Eq.mp (congrArg (fun r => ZigzagTerm M r s) (sub_add_cancel k 1).symm) (x s)) +
      TensorProduct.map (vertCochainLin M (k - 1) s) (truncDiff M s)
        (Eq.mp (congrArg (fun r => ZigzagTerm M r (s + 1)) (sub_add_cancel k 1).symm)
          (x (s + 1))) = 0 := by
    intro s
    have hd0 : (zigzagDiffLinear M (k - 1) (zigzagXCast M (sub_add_cancel k 1).symm x)) s = 0 := by
      have h : zigzagDiffLinear M (k - 1) (zigzagXCast M (sub_add_cancel k 1).symm x) = 0 := hx_cyc
      rw [h]; rfl
    have hcomp_d : ∀ (z : ZigzagX M ((k - 1) + 1)),
        (zigzagDiffLinear M (k - 1) z) s =
        TensorProduct.map (horizCochainLin M (k - 1) s) LinearMap.id (z s) +
        TensorProduct.map (vertCochainLin M (k - 1) s) (truncDiff M s) (z (s + 1)) := by
      intro z
      refine DirectSum.induction_on z (by simp) (fun t u => ?_) (fun z₁ z₂ h1 h2 => by
        simp only [map_add, DirectSum.add_apply, h1, h2]; abel)
      cases t with
      | zero =>
        simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
          AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
        by_cases hs : s = 0
        · subst hs; simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
        · simp [DirectSum.of_eq_of_ne _ _ _ hs, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero s)]
      | succ t' =>
        simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
          AddMonoidHom.add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
          DirectSum.add_apply]
        by_cases h1 : s = t' + 1
        · subst h1
          simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_self t'),
            DirectSum.of_eq_of_ne _ _ _ (by omega : t' + 1 + 1 ≠ t' + 1)]
        · by_cases h2 : s = t'
          · subst h2
            simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h1]
          · have h3 : s + 1 ≠ t' + 1 := fun he => h2 (Nat.succ.inj he)
            simp [DirectSum.of_eq_of_ne _ _ _ h1, DirectSum.of_eq_of_ne _ _ _ h2,
              DirectSum.of_eq_of_ne _ _ _ h3]
    rw [hcomp_d, zigzagXCast_apply, zigzagXCast_apply] at hd0
    exact hd0
  -- Simplify `(k - 1) + 1 = k` cleanly by defining `dK` directly on `K (k - s)`!
  let dK (s : ℕ) : K (k - (s : ℤ)) →ₗ[ℤ] K (k - 1 - (s : ℤ)) :=
    (cochainCast (by omega : (n : ℤ) - (k - (s : ℤ)) + 1 = (n : ℤ) - (k - 1 - (s : ℤ)))).comp
      (cochainDiffLin M.carrier ((n : ℤ) - (k - (s : ℤ))))
  let dK_up (s : ℕ) : K (k + 1 - (s : ℤ)) →ₗ[ℤ] K (k - (s : ℤ)) :=
    (cochainCast (by omega : (n : ℤ) - (k + 1 - (s : ℤ)) + 1 = (n : ℤ) - (k - (s : ℤ)))).comp
      (cochainDiffLin M.carrier ((n : ℤ) - (k + 1 - (s : ℤ))))
  let castStep (s : ℕ) : K (k - ((s + 1 : ℕ) : ℤ)) →ₗ[ℤ] K (k - 1 - (s : ℤ)) :=
    cochainCast (by push_cast; omega)
  have hcyc_xt : ∀ s : ℕ,
      ((-1 : ℤ) ^ k.natAbs) • TensorProduct.map (dK s) LinearMap.id (xt s) +
      TensorProduct.map (castStep s) (kerOrientDiff M s) (xt (s + 1)) = 0 := by
    intro s
    apply Module.Flat.lTensor_preserves_injective_linearMap (kerOrientIncl M s)
      (kerOrientIncl_injective M s)
    rw [map_zero, map_add, map_smul]
    have h1 : LinearMap.lTensor _ (kerOrientIncl M s)
        (TensorProduct.map (dK s) LinearMap.id (xt s)) =
        TensorProduct.map (dK s) LinearMap.id (x s) := by
      rw [← hxt_eq s]
      change (TensorProduct.map LinearMap.id (kerOrientIncl M s)).comp
          (TensorProduct.map (dK s) LinearMap.id) (xt s) =
        (TensorProduct.map (dK s) LinearMap.id).comp
          (TensorProduct.map LinearMap.id (kerOrientIncl M s)) (xt s)
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
    have h2 : LinearMap.lTensor _ (kerOrientIncl M s)
        (TensorProduct.map (castStep s) (kerOrientDiff M s) (xt (s + 1))) =
        TensorProduct.map (castStep s) (truncDiff M s) (x (s + 1)) := by
      rw [← hxt_eq (s + 1)]
      change (TensorProduct.map LinearMap.id (kerOrientIncl M s)).comp
          (TensorProduct.map (castStep s) (kerOrientDiff M s)) (xt (s + 1)) =
        (TensorProduct.map (castStep s) (truncDiff M s)).comp
          (TensorProduct.map LinearMap.id (kerOrientIncl M (s + 1))) (xt (s + 1))
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
      congr 2; ext c; exact kerOrientIncl_diff M s c
    rw [h1, h2]
    have hcx := hcyc_x s
    rw [horiz_cast_eq M (sub_add_cancel k 1) s (x s),
      vert_cast_eq M (sub_add_cancel k 1) s (x (s + 1))] at hcx
    exact hcx
  -- Step A: `B s := range(dK s)` and `w s := (dK_range s ⊗ id)(xt s) ∈ B s ⊗ KerOrient s`.
  let B (s : ℕ) : Submodule ℤ (K (k - 1 - (s : ℤ))) := LinearMap.range (dK s)
  let dK_toB (s : ℕ) : K (k - (s : ℤ)) →ₗ[ℤ] B s := (dK s).rangeRestrict
  have hdK_toB_surj : ∀ s, Function.Surjective (dK_toB s) := fun s =>
    LinearMap.surjective_rangeRestrict (dK s)
  have hdK_next_comp : ∀ s : ℕ,
      (cochainDiffLin M.carrier ((n : ℤ) - (k - 1 - (s : ℤ)))).comp (dK s) = 0 := by
    intro s; ext α
    simp only [dK, LinearMap.comp_apply, LinearMap.zero_apply]
    have hstep := cochainCast_cochainDiffLin
      (h := (by omega : (n : ℤ) - (k - (s : ℤ)) + 1 = (n : ℤ) - (k - 1 - (s : ℤ))))
      (cochainDiffLin M.carrier _ α)
    rw [cochainDiffLin_sq, map_zero] at hstep
    exact hstep.symm
  have hw_ker : ∀ t : ℕ,
      LinearMap.lTensor (B (t + 1)) (kerOrientDiff M t)
        (TensorProduct.map (dK_toB (t + 1)) LinearMap.id (xt (t + 1))) = 0 := by
    intro t
    apply Module.Flat.rTensor_preserves_injective_linearMap (B (t + 1)).subtype
      Subtype.val_injective
    rw [map_zero]
    have hcomp_eq :
        (LinearMap.rTensor (KerOrient M t) (B (t + 1)).subtype)
          (LinearMap.lTensor (B (t + 1)) (kerOrientDiff M t)
            (TensorProduct.map (dK_toB (t + 1)) LinearMap.id (xt (t + 1)))) =
        TensorProduct.map (dK (t + 1)) (kerOrientDiff M t) (xt (t + 1)) := by
      change ((TensorProduct.map (B (t + 1)).subtype LinearMap.id).comp
          ((TensorProduct.map LinearMap.id (kerOrientDiff M t)).comp
            (TensorProduct.map (dK_toB (t + 1)) LinearMap.id))) (xt (t + 1)) = _
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
      rfl
    rw [hcomp_eq]
    let post : K (k - 1 - (t : ℤ)) →ₗ[ℤ] K (k - 1 - ((t + 1 : ℕ) : ℤ)) :=
      (cochainCast (by push_cast; omega)).comp (cochainDiffLin M.carrier _)
    have hfac : dK (t + 1) = post.comp (castStep t) := by
      ext α
      simp only [dK, post, castStep, LinearMap.comp_apply]
      dsimp only [K]
      rw [← cochainCast_cochainDiffLin, cochainCast_trans]
    have hkill : post.comp (dK t) = 0 := by
      ext α
      simp only [post, LinearMap.comp_apply, LinearMap.zero_apply]
      have h0 : cochainDiffLin M.carrier _ (dK t α) = 0 :=
        LinearMap.congr_fun (hdK_next_comp t) α
      rw [h0, map_zero]
    have happly := congrArg (TensorProduct.map post LinearMap.id) (hcyc_xt t)
    simp only [map_zero, map_add] at happly
    rw [map_smul] at happly
    have ht1 : TensorProduct.map post LinearMap.id
        (TensorProduct.map (dK t) LinearMap.id (xt t)) = 0 := by
      change ((TensorProduct.map post LinearMap.id).comp
        (TensorProduct.map (dK t) LinearMap.id)) (xt t) = 0
      rw [← TensorProduct.map_comp, hkill, TensorProduct.map_zero_left]; rfl
    have ht2 : TensorProduct.map post LinearMap.id
        (TensorProduct.map (castStep t) (kerOrientDiff M t) (xt (t + 1))) =
        TensorProduct.map (dK (t + 1)) (kerOrientDiff M t) (xt (t + 1)) := by
      change ((TensorProduct.map post LinearMap.id).comp
        (TensorProduct.map (castStep t) (kerOrientDiff M t))) (xt (t + 1)) = _
      rw [← TensorProduct.map_comp, ← hfac, LinearMap.id_comp]
    rw [ht1, smul_zero, zero_add, ht2] at happly
    exact happly
  -- Now lift `w s := (dK_toB s ⊗ id) (xt s)` along `id_{B s} ⊗ kerOrientDiff M s` for every `s`!
  have hu_ex : ∀ s : ℕ, ∃ u : B s ⊗[ℤ] KerOrient M (s + 1),
      LinearMap.lTensor (B s) (kerOrientDiff M s) u =
      TensorProduct.map (dK_toB s) LinearMap.id (xt s) := by
    intro s
    cases s with
    | zero => exact lTensor_kerOrientDiff_surj M _
    | succ t => exact (lTensor_kerOrientDiff_exact M t _).mp (hw_ker t)
  -- Step B: Lift each `u s` along `(dK_toB s ∘ cast_up) ⊗ id` to `y (s + 1)`!
  have hy_ex : ∀ s : ℕ, ∃ y : K (k + 1 - ((s + 1 : ℕ) : ℤ)) ⊗[ℤ] KerOrient M (s + 1),
      TensorProduct.map ((dK_toB s).comp (vertCochainLin M k s)) LinearMap.id y =
      (hu_ex s).choose := by
    intro s
    have hsurj : Function.Surjective ((dK_toB s).comp (vertCochainLin M k s)) := by
      intro b
      obtain ⟨α, rfl⟩ := hdK_toB_surj s b
      refine ⟨cochainCast (by push_cast; omega) α, ?_⟩
      simp only [LinearMap.comp_apply, vertCochainLin]
      dsimp only [K]
      rw [cochainCast_trans, cochainCast_rfl]
    exact LinearMap.rTensor_surjective (KerOrient M (s + 1)) hsurj (hu_ex s).choose
  let yTerm (s : ℕ) : K (k + 1 - ((s + 1 : ℕ) : ℤ)) ⊗[ℤ] KerOrient M (s + 1) :=
    if s ∈ x.support then (hy_ex s).choose else 0
  let y : ZigzagX M (k + 1) :=
    ∑ s ∈ x.support,
      DirectSum.of (ZigzagTerm M (k + 1)) (s + 1)
        (LinearMap.lTensor _ (kerOrientIncl M (s + 1)) (yTerm s))
  let firstTerm : (s : ℕ) → K (k - (s : ℤ)) ⊗[ℤ] KerOrient M s
    | 0 => 0
    | t + 1 => TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id (yTerm t)
  let dyTerm (s : ℕ) : K (k - (s : ℤ)) ⊗[ℤ] KerOrient M s :=
    firstTerm s + TensorProduct.map (vertCochainLin M k s) (kerOrientDiff M s) (yTerm s)
  have hsum_apply : ∀ (S : Finset ℕ) (f : ℕ → ZigzagX M k) (s : ℕ),
      (∑ t ∈ S, f t) s = ∑ t ∈ S, (f t) s := by
    intro S f s
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha, DirectSum.add_apply, ih]
  have hdy_eq : ∀ s : ℕ,
      LinearMap.lTensor _ (kerOrientIncl M s) (dyTerm s) = (zigzagDiffLinear M k y) s := by
    intro s
    have hdy_sum : (zigzagDiffLinear M k y) s =
        ∑ t ∈ x.support,
          (zigzagDiffLinear M k
            (DirectSum.of (ZigzagTerm M (k + 1)) (t + 1)
              (LinearMap.lTensor _ (kerOrientIncl M (t + 1)) (yTerm t)))) s := by
      dsimp only [y]; rw [map_sum]; exact hsum_apply x.support _ s
    rw [hdy_sum]
    have hterm_apply : ∀ t : ℕ,
        (zigzagDiffLinear M k
          (DirectSum.of (ZigzagTerm M (k + 1)) (t + 1)
            (LinearMap.lTensor _ (kerOrientIncl M (t + 1)) (yTerm t)))) s =
        (if t + 1 = s then
          DirectSum.of (ZigzagTerm M k) (t + 1)
            (TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id
              (LinearMap.lTensor _ (kerOrientIncl M (t + 1)) (yTerm t))) s else 0) +
        (if t = s then
          DirectSum.of (ZigzagTerm M k) t
            (TensorProduct.map (vertCochainLin M k t) (truncDiff M t)
              (LinearMap.lTensor _ (kerOrientIncl M (t + 1)) (yTerm t))) s else 0) := by
      intro t
      simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
        AddMonoidHom.add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        DirectSum.add_apply]
      congr 1
      · by_cases h : t + 1 = s
        · rw [if_pos h]
        · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      · by_cases h : t = s
        · rw [if_pos h]
        · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    simp_rw [hterm_apply, Finset.sum_add_distrib]
    rw [map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · cases s with
      | zero =>
        change LinearMap.lTensor _ (kerOrientIncl M 0) 0 = _
        rw [map_zero]
        exact (Finset.sum_eq_zero fun t _ => if_neg (Nat.succ_ne_zero t)).symm
      | succ t =>
        by_cases hts : t ∈ x.support
        · rw [Finset.sum_eq_single t]
          · rw [if_pos rfl, DirectSum.of_eq_same]
            change (TensorProduct.map LinearMap.id (kerOrientIncl M (t + 1))).comp
                (TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id) (yTerm t) =
              (TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id).comp
                (TensorProduct.map LinearMap.id (kerOrientIncl M (t + 1))) (yTerm t)
            rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
            simp only [LinearMap.id_comp, LinearMap.comp_id]
          · intro t' _ ht'; exact if_neg (fun he => ht' (Nat.succ.inj he))
          · intro h'; exact (h' hts).elim
        · have hy0 : yTerm t = 0 := if_neg hts
          change LinearMap.lTensor _ (kerOrientIncl M (t + 1))
            (TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id (yTerm t)) = _
          rw [hy0, map_zero, map_zero]
          refine (Finset.sum_eq_zero fun t' ht' => ?_).symm
          exact if_neg (fun he => hts (by rw [← Nat.succ.inj he]; exact ht'))
    · by_cases hss : s ∈ x.support
      · rw [Finset.sum_eq_single s]
        · rw [if_pos rfl, DirectSum.of_eq_same]
          change (TensorProduct.map LinearMap.id (kerOrientIncl M s)).comp
              (TensorProduct.map (vertCochainLin M k s) (kerOrientDiff M s)) (yTerm s) =
            (TensorProduct.map (vertCochainLin M k s) (truncDiff M s)).comp
              (TensorProduct.map LinearMap.id (kerOrientIncl M (s + 1))) (yTerm s)
          rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
          simp only [LinearMap.id_comp, LinearMap.comp_id]
          congr 2; ext c; exact kerOrientIncl_diff M s c
        · intro t _ ht; exact if_neg ht
        · intro h'; exact (h' hss).elim
      · have hy0 : yTerm s = 0 := if_neg hss
        rw [hy0, map_zero, map_zero]
        refine (Finset.sum_eq_zero fun t ht => ?_).symm
        exact if_neg (fun he => hss (by rw [← he]; exact ht))
  -- Define `xt2 s := xt s - dyTerm s` and verify `(dK s ⊗ id) (xt2 s) = 0` for EVERY `s`!
  let xt2 (s : ℕ) : K (k - (s : ℤ)) ⊗[ℤ] KerOrient M s := xt s - dyTerm s
  have hxt2_dK : ∀ s : ℕ, TensorProduct.map (dK s) LinearMap.id (xt2 s) = 0 := by
    intro s
    have hdk_horiz : (dK s).comp (horizCochainLin M k s) = 0 := by
      ext α
      simp only [dK, horizCochainLin, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, map_smul]
      rw [← cochainCast_cochainDiffLin, cochainDiffLin_sq, map_zero, map_zero, smul_zero]
    dsimp only [xt2, dyTerm]
    rw [map_sub, map_add]
    have hfirst0 : TensorProduct.map (dK s) LinearMap.id (firstTerm s) = 0 := by
      cases s with
      | zero => exact map_zero _
      | succ t =>
        change ((TensorProduct.map (dK (t + 1)) LinearMap.id).comp
          (TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id)) (yTerm t) = 0
        rw [← TensorProduct.map_comp, hdk_horiz, TensorProduct.map_zero_left]; rfl
    rw [hfirst0, zero_add]
    by_cases hss : s ∈ x.support
    · have hy_spec : TensorProduct.map ((dK_toB s).comp (vertCochainLin M k s)) LinearMap.id
          (yTerm s) = (hu_ex s).choose := by
        dsimp only [yTerm]; rw [if_pos hss]; exact (hy_ex s).choose_spec
      have hu_spec : LinearMap.lTensor (B s) (kerOrientDiff M s) (hu_ex s).choose =
          TensorProduct.map (dK_toB s) LinearMap.id (xt s) := (hu_ex s).choose_spec
      have hB_eq : TensorProduct.map (dK_toB s) LinearMap.id (xt s) =
          TensorProduct.map (dK_toB s) LinearMap.id
            (TensorProduct.map (vertCochainLin M k s) (kerOrientDiff M s) (yTerm s)) := by
        rw [← hu_spec, ← hy_spec]
        change ((TensorProduct.map LinearMap.id (kerOrientDiff M s)).comp
            (TensorProduct.map ((dK_toB s).comp (vertCochainLin M k s)) LinearMap.id)) (yTerm s) =
          ((TensorProduct.map (dK_toB s) LinearMap.id).comp
            (TensorProduct.map (vertCochainLin M k s) (kerOrientDiff M s))) (yTerm s)
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
        simp only [LinearMap.id_comp, LinearMap.comp_id]
      have hpush := congrArg (LinearMap.rTensor (KerOrient M s) (B s).subtype) hB_eq
      have hr_comp : ∀ u : K (k - (s : ℤ)) ⊗[ℤ] KerOrient M s,
          LinearMap.rTensor (KerOrient M s) (B s).subtype
            (TensorProduct.map (dK_toB s) LinearMap.id u) =
          TensorProduct.map (dK s) LinearMap.id u := by
        intro u
        change ((TensorProduct.map (B s).subtype LinearMap.id).comp
          (TensorProduct.map (dK_toB s) LinearMap.id)) u = _
        rw [← TensorProduct.map_comp, LinearMap.id_comp]; rfl
      rw [hr_comp, hr_comp] at hpush
      rw [hpush, sub_self]
    · have hxt0 : xt s = 0 := hxt_supp s hss
      have hy0 : yTerm s = 0 := if_neg hss
      rw [hxt0, hy0, map_zero, map_zero, map_zero, sub_self]
  let Ssupp : Finset ℕ := x.support ∪ x.support.image (· + 1)
  have hxt2_supp : ∀ s, s ∉ Ssupp → xt2 s = 0 := by
    intro s hs
    have hs1 : s ∉ x.support := fun h => hs (Finset.mem_union_left _ h)
    have hxt0 : xt s = 0 := hxt_supp s hs1
    have hy0 : yTerm s = 0 := if_neg hs1
    have hfirst0 : firstTerm s = 0 := by
      cases s with
      | zero => rfl
      | succ t =>
        have hts : t ∉ x.support := fun h =>
          hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
        change TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id (yTerm t) = 0
        dsimp only [yTerm]; rw [if_neg hts, map_zero]
    dsimp only [xt2, dyTerm]
    rw [hxt0, hy0, hfirst0, map_zero, add_zero, sub_zero]
  -- Step C: Lift `xt2 s` into `Z s ⊗ KerOrient s` where `Z s := LinearMap.ker (dK s)`!
  let Z (s : ℕ) : Submodule ℤ (K (k - (s : ℤ))) := LinearMap.ker (dK s)
  have hz_ex : ∀ s : ℕ, ∃ z : Z s ⊗[ℤ] KerOrient M s,
      LinearMap.rTensor (KerOrient M s) (Z s).subtype z = xt2 s := by
    intro s
    have hex_Z : Function.Exact (Z s).subtype (dK s) := by
      intro α; exact ⟨fun h => ⟨⟨α, h⟩, rfl⟩, fun ⟨⟨_, h⟩, he⟩ => he ▸ h⟩
    have hex_ten := Module.Flat.rTensor_exact (KerOrient M s) hex_Z
    exact (hex_ten (xt2 s)).mp (hxt2_dK s)
  let zTerm (s : ℕ) : Z s ⊗[ℤ] KerOrient M s := if s ∈ Ssupp then (hz_ex s).choose else 0
  have hzTerm_eq : ∀ s : ℕ, LinearMap.rTensor (KerOrient M s) (Z s).subtype (zTerm s) = xt2 s := by
    intro s
    by_cases h : s ∈ Ssupp
    · dsimp only [zTerm]; rw [if_pos h]; exact (hz_ex s).choose_spec
    · dsimp only [zTerm]; rw [if_neg h, map_zero, hxt2_supp s h]
  have hxt2_vert : ∀ s : ℕ,
      TensorProduct.map (castStep s) (kerOrientDiff M s) (xt2 (s + 1)) = 0 := by
    intro s
    let x2 : ZigzagX M k := x - zigzagDiffLinear M k y
    have hx2_eq : ∀ t : ℕ, LinearMap.lTensor _ (kerOrientIncl M t) (xt2 t) = x2 t := by
      intro t
      dsimp only [xt2, x2]
      rw [map_sub, hxt_eq t, hdy_eq t]; rfl
    have hx2_cyc : IsZCycle (ZigzagComplex M) k x2 :=
      zigzag_isZCycle_sub M k x (zigzagDiffLinear M k y) hx_cyc (zigzag_isZCycle_diff M k y)
    apply Module.Flat.lTensor_preserves_injective_linearMap (kerOrientIncl M s)
      (kerOrientIncl_injective M s)
    rw [map_zero]
    have h2 : LinearMap.lTensor _ (kerOrientIncl M s)
        (TensorProduct.map (castStep s) (kerOrientDiff M s) (xt2 (s + 1))) =
        TensorProduct.map (castStep s) (truncDiff M s) (x2 (s + 1)) := by
      rw [← hx2_eq (s + 1)]
      change (TensorProduct.map LinearMap.id (kerOrientIncl M s)).comp
          (TensorProduct.map (castStep s) (kerOrientDiff M s)) (xt2 (s + 1)) =
        (TensorProduct.map (castStep s) (truncDiff M s)).comp
          (TensorProduct.map LinearMap.id (kerOrientIncl M (s + 1))) (xt2 (s + 1))
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
      congr 2; ext c; exact kerOrientIncl_diff M s c
    rw [h2]
    have hd2 : (zigzagDiffLinear M (k - 1) (zigzagXCast M (sub_add_cancel k 1).symm x2)) s = 0 := by
      have h : zigzagDiffLinear M (k - 1)
          (zigzagXCast M (sub_add_cancel k 1).symm x2) = 0 := hx2_cyc
      rw [h]; rfl
    have hcomp_d : ∀ (z : ZigzagX M ((k - 1) + 1)),
        (zigzagDiffLinear M (k - 1) z) s =
        TensorProduct.map (horizCochainLin M (k - 1) s) LinearMap.id (z s) +
        TensorProduct.map (vertCochainLin M (k - 1) s) (truncDiff M s) (z (s + 1)) := by
      intro z
      refine DirectSum.induction_on z (by simp) (fun t u => ?_) (fun z₁ z₂ h1 h2 => by
        simp only [map_add, DirectSum.add_apply, h1, h2]; abel)
      cases t with
      | zero =>
        simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
          AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
        by_cases hs : s = 0
        · subst hs; simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
        · simp [DirectSum.of_eq_of_ne _ _ _ hs, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero s)]
      | succ t' =>
        simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
          AddMonoidHom.add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
          DirectSum.add_apply]
        by_cases h1 : s = t' + 1
        · subst h1
          simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_self t'),
            DirectSum.of_eq_of_ne _ _ _ (by omega : t' + 1 + 1 ≠ t' + 1)]
        · by_cases h2 : s = t'
          · subst h2
            simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h1]
          · have h3 : s + 1 ≠ t' + 1 := fun he => h2 (Nat.succ.inj he)
            simp [DirectSum.of_eq_of_ne _ _ _ h1, DirectSum.of_eq_of_ne _ _ _ h2,
              DirectSum.of_eq_of_ne _ _ _ h3]
    rw [hcomp_d, zigzagXCast_apply, zigzagXCast_apply,
      horiz_cast_eq M (sub_add_cancel k 1) s (x2 s),
      vert_cast_eq M (sub_add_cancel k 1) s (x2 (s + 1))] at hd2
    have hdk_x2 : TensorProduct.map (dK s) LinearMap.id (x2 s) = 0 := by
      rw [← hx2_eq s]
      have hcomm : TensorProduct.map (dK s) LinearMap.id
          (LinearMap.lTensor _ (kerOrientIncl M s) (xt2 s)) =
          LinearMap.lTensor _ (kerOrientIncl M s)
            (TensorProduct.map (dK s) LinearMap.id (xt2 s)) := by
        change ((TensorProduct.map (dK s) LinearMap.id).comp
            (TensorProduct.map LinearMap.id (kerOrientIncl M s))) (xt2 s) =
          ((TensorProduct.map LinearMap.id (kerOrientIncl M s)).comp
            (TensorProduct.map (dK s) LinearMap.id)) (xt2 s)
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
        simp only [LinearMap.id_comp, LinearMap.comp_id]
      rw [hcomm, hxt2_dK s, map_zero]
    rw [hdk_x2, smul_zero, zero_add] at hd2
    exact hd2
  have hz_ker : ∀ s : ℕ,
      LinearMap.lTensor (Z (s + 1)) (kerOrientDiff M s) (zTerm (s + 1)) = 0 := by
    intro s
    apply Module.Flat.rTensor_preserves_injective_linearMap
      ((castStep s).comp (Z (s + 1)).subtype)
      (by
        intro a b hab
        have h1 := congrArg (cochainCast (by push_cast; omega :
          (n : ℤ) - (k - 1 - (s : ℤ)) = (n : ℤ) - (k - ((s + 1 : ℕ) : ℤ)))) hab
        simp only [LinearMap.comp_apply, castStep, Submodule.coe_subtype] at h1
        dsimp only [K] at h1
        rw [cochainCast_trans, cochainCast_trans, cochainCast_rfl, cochainCast_rfl] at h1
        exact Subtype.ext h1)
    rw [map_zero]
    have hcomm :
        LinearMap.rTensor (KerOrient M s) ((castStep s).comp (Z (s + 1)).subtype)
          (LinearMap.lTensor (Z (s + 1)) (kerOrientDiff M s) (zTerm (s + 1))) =
        TensorProduct.map (castStep s) (kerOrientDiff M s)
          (LinearMap.rTensor (KerOrient M (s + 1)) (Z (s + 1)).subtype (zTerm (s + 1))) := by
      change ((TensorProduct.map ((castStep s).comp (Z (s + 1)).subtype) LinearMap.id).comp
          (TensorProduct.map LinearMap.id (kerOrientDiff M s))) (zTerm (s + 1)) =
        ((TensorProduct.map (castStep s) (kerOrientDiff M s)).comp
          (TensorProduct.map (Z (s + 1)).subtype LinearMap.id)) (zTerm (s + 1))
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
    rw [hcomm, hzTerm_eq (s + 1), hxt2_vert s]
  have hv_ex : ∀ s : ℕ, ∃ v : Z s ⊗[ℤ] KerOrient M (s + 1),
      LinearMap.lTensor (Z s) (kerOrientDiff M s) v = zTerm s := by
    intro s
    cases s with
    | zero => exact lTensor_kerOrientDiff_surj M _
    | succ t => exact (lTensor_kerOrientDiff_exact M t _).mp (hz_ker t)
  let vTerm (s : ℕ) : Z s ⊗[ℤ] KerOrient M (s + 1) :=
    if s ∈ Ssupp then (hv_ex s).choose else 0
  let vLift (s : ℕ) : ZigzagTerm M (k + 1) (s + 1) :=
    TensorProduct.map
      ((cochainCast (by push_cast; omega :
        (n : ℤ) - (k - (s : ℤ)) = (n : ℤ) - (k + 1 - ((s + 1 : ℕ) : ℤ)))).comp (Z s).subtype)
      (kerOrientIncl M (s + 1))
      (vTerm s)
  let v : ZigzagX M (k + 1) :=
    ∑ s ∈ Ssupp, DirectSum.of (ZigzagTerm M (k + 1)) (s + 1) (vLift s)
  refine ⟨y + v, ?_⟩
  change zigzagDiffLinear M k (y + v) = x
  rw [map_add]
  apply DirectSum.ext
  intro s
  rw [DirectSum.add_apply]
  have hdv_s : (zigzagDiffLinear M k v) s =
      LinearMap.lTensor _ (kerOrientIncl M s) (xt2 s) := by
    have hdv_sum : (zigzagDiffLinear M k v) s =
        ∑ t ∈ Ssupp,
          (zigzagDiffLinear M k
            (DirectSum.of (ZigzagTerm M (k + 1)) (t + 1) (vLift t))) s := by
      dsimp only [v]; rw [map_sum]; exact hsum_apply Ssupp _ s
    rw [hdv_sum]
    have hhoriz_v : ∀ t : ℕ,
        TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id (vLift t) = 0 := by
      intro t
      dsimp only [vLift]
      change ((TensorProduct.map (horizCochainLin M k (t + 1)) LinearMap.id).comp
        (TensorProduct.map _ (kerOrientIncl M (t + 1)))) (vTerm t) = 0
      rw [← TensorProduct.map_comp]
      have h0 : (horizCochainLin M k (t + 1)).comp
          ((cochainCast (by push_cast; omega)).comp (Z t).subtype) = 0 := by
        ext ⟨α, hα⟩
        simp only [horizCochainLin, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.zero_apply, Submodule.coe_subtype]
        have hd0 : cochainDiffLin M.carrier ((n : ℤ) - (k - (t : ℤ))) α = 0 := by
          have h1 : dK t α = 0 := hα
          have h2 := congrArg (cochainCast (by omega :
            (n : ℤ) - (k - 1 - (t : ℤ)) = (n : ℤ) - (k - (t : ℤ)) + 1)) h1
          simp only [dK, LinearMap.comp_apply, map_zero] at h2
          dsimp only [K] at h2
          rw [cochainCast_trans, cochainCast_rfl] at h2
          exact h2
        rw [← cochainCast_cochainDiffLin, hd0, map_zero, map_zero, smul_zero]
      rw [h0, TensorProduct.map_zero_left]; rfl
    have hterm_v : ∀ t : ℕ,
        (zigzagDiffLinear M k
          (DirectSum.of (ZigzagTerm M (k + 1)) (t + 1) (vLift t))) s =
        if t = s then
          DirectSum.of (ZigzagTerm M k) t
            (TensorProduct.map (vertCochainLin M k t) (truncDiff M t) (vLift t)) s else 0 := by
      intro t
      simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
        AddMonoidHom.add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        hhoriz_v t, map_zero, zero_add]
      by_cases h : t = s
      · rw [if_pos h]
      · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    simp_rw [hterm_v]
    by_cases hss : s ∈ Ssupp
    · rw [Finset.sum_eq_single s]
      · rw [if_pos rfl, DirectSum.of_eq_same]
        have hv_spec : LinearMap.lTensor (Z s) (kerOrientDiff M s) (vTerm s) = zTerm s := by
          dsimp only [vTerm]; rw [if_pos hss]; exact (hv_ex s).choose_spec
        rw [← hzTerm_eq s, ← hv_spec]
        dsimp only [vLift]
        change ((TensorProduct.map (vertCochainLin M k s) (truncDiff M s)).comp
            (TensorProduct.map _ (kerOrientIncl M (s + 1)))) (vTerm s) =
          ((TensorProduct.map LinearMap.id (kerOrientIncl M s)).comp
            ((TensorProduct.map (Z s).subtype LinearMap.id).comp
              (TensorProduct.map LinearMap.id (kerOrientDiff M s)))) (vTerm s)
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
        simp only [LinearMap.id_comp, LinearMap.comp_id]
        congr 1
        refine congrArg₂ TensorProduct.map ?_ ?_
        · ext ⟨α, _⟩
          simp only [LinearMap.comp_apply, vertCochainLin, Submodule.coe_subtype]
          rw [cochainCast_trans, cochainCast_rfl]
        · ext c; exact (kerOrientIncl_diff M s c).symm
      · intro t _ ht; exact if_neg ht
      · intro h'; exact (h' hss).elim
    · rw [hxt2_supp s hss, map_zero]
      exact Finset.sum_eq_zero fun t ht => if_neg fun he => hss (by rw [← he]; exact ht)
  rw [hdv_s, ← hdy_eq s, ← map_add]
  have hadd : dyTerm s + xt2 s = xt s := add_sub_cancel _ _
  rw [hadd, hxt_eq s]

/-- Section `secM k α = of 0 (α ⊗ₜ μ)` for a fundamental cycle `μ`. -/
noncomputable def zigzagSection {n : ℕ} (M : OrientedPDManifold n)
    (μ : TruncLF M 0) (k : ℤ) (α : Cochain M.carrier ((n : ℤ) - k)) :
    ZigzagX M k :=
  DirectSum.of (ZigzagTerm M k) 0
    (cochainCast (by omega : (n : ℤ) - k = (n : ℤ) - (k - (0 : ℕ))) α ⊗ₜ[ℤ] μ)

lemma zigzagLeft_section {n : ℕ} (M : OrientedPDManifold n) (μ : TruncLF M 0)
    (hμ : M.orientDeg ⟨μ.1, μ.2⟩ = 1) (k : ℤ) (α : Cochain M.carrier ((n : ℤ) - k)) :
    zigzagLeftLinear M k (zigzagSection M μ k α) = α := by
  simp only [zigzagSection, zigzagLeftLinear, DirectSum.toAddMonoid_of,
    zigzagLeftSummand_zero_tmul, cochainCast_trans, cochainCast_rfl]
  change M.orientDeg ⟨μ.1, μ.2⟩ • α = α
  rw [hμ, one_smul]

lemma zigzagRight_section {n : ℕ} (M : OrientedPDManifold n) (μ : TruncLF M 0)
    (k : ℤ) (α : Cochain M.carrier ((n : ℤ) - k)) :
    zigzagRightLinear M k (zigzagSection M μ k α) = capProduct n k α μ.1 := by
  simp only [zigzagSection, zigzagRightLinear, DirectSum.toAddMonoid_of,
    LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul]
  exact capProductAt_zero_eq_capProduct M k α μ

lemma zigzagSection_isZCycle {n : ℕ} (M : OrientedPDManifold n) (μ : TruncLF M 0)
    (k : ℤ) (α : Cochain M.carrier ((n : ℤ) - k))
    (hα : IsCochainCocycle M.carrier ((n : ℤ) - k) α) :
    IsZCycle (ZigzagComplex M) k (zigzagSection M μ k α) := by
  change zigzagDiffLinear M (k - 1)
    (zigzagXCast M (sub_add_cancel k 1).symm (zigzagSection M μ k α)) = 0
  dsimp only [zigzagSection]
  rw [zigzagXCast_of, cochainCast_trans]
  simp only [zigzagDiffLinear, DirectSum.toAddMonoid_of, zigzagDiffSummand,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
    LinearMap.id_apply, horizCochainLin, LinearMap.smul_apply, LinearMap.comp_apply]
  have hd0 : cochainDiffLin M.carrier ((n : ℤ) - ((k - 1) + 1 - (0 : ℕ)))
      (cochainCast (by omega : (n : ℤ) - k = (n : ℤ) - ((k - 1) + 1 - (0 : ℕ))) α) = 0 := by
    rw [← cochainCast_cochainDiffLin]
    change cochainCast _ (cochainDiff M.carrier ((n : ℤ) - k) α) = 0
    rw [hα, map_zero]
  rw [hd0, map_zero, smul_zero, TensorProduct.zero_tmul, map_zero]

lemma zigzagLeft_injective_on_H {n : ℕ} (M : OrientedPDManifold n) (k : ℤ)
    (x : ZigzagX M k) (hx : IsZCycle (ZigzagComplex M) k x)
    (hbd : IsCochainCoboundary M.carrier ((n : ℤ) - k) (zigzagLeftLinear M k x)) :
    IsZBoundary (ZigzagComplex M) k x := by
  obtain ⟨μ₀, hμ₀⟩ := M.orientDeg_surj
  let μ : TruncLF M 0 := ⟨μ₀.1, μ₀.2⟩
  rcases hbd with ⟨β, hβ⟩
  let β' : Cochain M.carrier ((n : ℤ) - (k + 1)) :=
    cochainCast (by omega : (n : ℤ) - k - 1 = (n : ℤ) - (k + 1)) β
  let y : ZigzagX M (k + 1) :=
    ((-1 : ℤ) ^ (k + 1).natAbs) • zigzagSection M μ (k + 1) β'
  have hleft_dy : zigzagLeftLinear M k (zigzagDiffLinear M k y) = zigzagLeftLinear M k x := by
    have hcm := zigzagLeft_chainMap M k y
    have hcm2 := congrArg (fun u => ((-1 : ℤ) ^ (k + 1).natAbs) • u) hcm
    simp only [← smul_assoc, smul_eq_mul, neg_one_pow_natAbs_sq, one_smul] at hcm2
    rw [← hcm2]
    dsimp only [y]
    rw [map_zsmul, zigzagLeft_section M μ hμ₀ (k + 1) β', cochainDiff_smul]
    change ((-1 : ℤ) ^ (k + 1).natAbs) •
      cochainCast (by omega : (n : ℤ) - (k + 1) + 1 = (n : ℤ) - k)
        (((-1 : ℤ) ^ (k + 1).natAbs) • cochainDiffLin M.carrier _ β') = zigzagLeftLinear M k x
    rw [map_smul, ← smul_assoc, smul_eq_mul, neg_one_pow_natAbs_sq, one_smul]
    dsimp only [β']
    rw [← cochainCast_cochainDiffLin, cochainCast_trans]
    change cochainCast (by omega : (n : ℤ) - k - 1 + 1 = (n : ℤ) - k)
      (cochainDiff M.carrier ((n : ℤ) - k - 1) β) = _
    rw [hβ]
    exact cochainCast_trans (by omega : (n : ℤ) - k = (n : ℤ) - k - 1 + 1)
      (by omega : (n : ℤ) - k - 1 + 1 = (n : ℤ) - k) (zigzagLeftLinear M k x)
  have hx'_cyc : IsZCycle (ZigzagComplex M) k (x - zigzagDiffLinear M k y) :=
    zigzag_isZCycle_sub M k x (zigzagDiffLinear M k y) hx (zigzag_isZCycle_diff M k y)
  have hx'_left : zigzagLeftLinear M k (x - zigzagDiffLinear M k y) = 0 := by
    rw [map_sub, hleft_dy, sub_self]
  obtain ⟨z, hz⟩ := zigzag_left_ker_exact M k (x - zigzagDiffLinear M k y) hx'_cyc hx'_left
  let z' : ZigzagX M (k + 1) := z
  refine ⟨z' + y, ?_⟩
  change zigzagDiffLinear M k (z' + y) = x
  rw [map_add]
  have hz' : zigzagDiffLinear M k z' = x - zigzagDiffLinear M k y := hz
  rw [hz', sub_add_cancel]

lemma zigzagLeft_cycle_cocycle {n : ℕ} (M : OrientedPDManifold n) {k' k : ℤ} (hk : k' + 1 = k)
    (x : ZigzagX M k) (hx : zigzagDiffLinear M k' (zigzagXCast M hk.symm x) = 0) :
    IsCochainCocycle M.carrier ((n : ℤ) - k) (zigzagLeftLinear M k x) := by
  subst hk
  have hcm := zigzagLeft_chainMap M k' x
  have h0 : zigzagDiffLinear M k' x = 0 := hx
  rw [h0, map_zero, smul_zero] at hcm
  have h2 := congrArg (cochainCast (by omega : (n : ℤ) - k' = (n : ℤ) - (k' + 1) + 1)) hcm
  change cochainCast (by omega : (n : ℤ) - k' = (n : ℤ) - (k' + 1) + 1)
    (cochainCast (by omega : (n : ℤ) - (k' + 1) + 1 = (n : ℤ) - k')
      (cochainDiff M.carrier ((n : ℤ) - (k' + 1)) (zigzagLeftLinear M (k' + 1) x))) =
    cochainCast (by omega : (n : ℤ) - k' = (n : ℤ) - (k' + 1) + 1) 0 at h2
  rw [cochainCast_trans, cochainCast_rfl, map_zero] at h2
  exact h2

/-- Main Theorem of Part 2: Question 2 of MO 503268 holds in every dimension `n : ℕ`. -/
theorem existsNaturalZigzag_all : ∀ n : ℕ, ExistsNaturalZigzag n := by
  intro n
  refine ⟨ZigzagComplex,
    fun f _ k => zigzagMapLinear f k,
    fun M k => zigzagLeftLinear M k,
    fun M k => zigzagRightLinear M k,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. `DMap refl = id`
  · intro M _ k x; exact zigzagMap_refl M k x
  -- 2. `DMap (f.trans g) = DMap g ∘ DMap f`
  · intro M N P f g _ _ _ k x; exact zigzagMap_trans f g k x
  -- 3. `DMap` commutes with `d`
  · intro M N f _ k x; exact zigzagMap_comm_d f k x
  -- 4. `leftMap` chain-map identity
  · intro M k x; exact zigzagLeft_chainMap M k x
  -- 5. `leftMap` naturality
  · intro M N f hf k x; exact zigzagLeft_natural f hf k x
  -- 6. `leftMap` quasi-isomorphism
  · intro M k
    constructor
    · intro α hα
      obtain ⟨μ₀, hμ₀⟩ := M.orientDeg_surj
      let μ : TruncLF M 0 := ⟨μ₀.1, μ₀.2⟩
      refine ⟨zigzagSection M μ k α, zigzagSection_isZCycle M μ k α hα, ?_⟩
      change IsCochainCoboundary M.carrier ((n : ℤ) - k)
        (zigzagLeftLinear M k (zigzagSection M μ k α) - α)
      rw [zigzagLeft_section M μ hμ₀ k α, sub_self]
      refine ⟨0, ?_⟩
      rw [cochainDiff_zero]
      exact (cochainCast (by omega : (n : ℤ) - k = (n : ℤ) - k - 1 + 1)).map_zero.symm
    · intro x hx hbd
      exact zigzagLeft_injective_on_H M k x hx hbd
  -- 7. `rightMap` chain-map identity
  · intro M k x; exact zigzagRight_chainMap M k x
  -- 8. `rightMap` naturality
  · intro M N f _ k x; exact zigzagRight_natural f k x
  -- 9. `rightMap` quasi-isomorphism
  · intro M k
    obtain ⟨μ₀, hμ₀⟩ := M.orientDeg_surj
    let μ : TruncLF M 0 := ⟨μ₀.1, μ₀.2⟩
    have hpd := M.poincare_duality μ₀ hμ₀ k
    constructor
    · intro z hz
      obtain ⟨α, hα, hbd⟩ := hpd.1 z hz
      refine ⟨zigzagSection M μ k α, zigzagSection_isZCycle M μ k α hα, ?_⟩
      change IsLFBoundary M.carrier k (zigzagRightLinear M k (zigzagSection M μ k α) - z)
      rw [zigzagRight_section M μ k α]
      exact hbd
    · intro x hx hbd_right
      let x' : ZigzagX M k := x
      let α := zigzagLeftLinear M k x'
      have hα_cyc : IsCochainCocycle M.carrier ((n : ℤ) - k) α :=
        zigzagLeft_cycle_cocycle M (sub_add_cancel k 1) x' hx
      have hx'_cyc : IsZCycle (ZigzagComplex M) k (x' - zigzagSection M μ k α) :=
        zigzag_isZCycle_sub M k x' (zigzagSection M μ k α) hx
          (zigzagSection_isZCycle M μ k α hα_cyc)
      have hx'_left : zigzagLeftLinear M k (x' - zigzagSection M μ k α) = 0 := by
        rw [map_sub, zigzagLeft_section M μ hμ₀ k α, sub_self]
      obtain ⟨w, hw⟩ := zigzag_left_ker_exact M k _ hx'_cyc hx'_left
      let w' : ZigzagX M (k + 1) := w
      have hcap_bd : IsLFBoundary M.carrier k (capProduct n k α μ.1) := by
        rcases hbd_right with ⟨b, hb⟩
        refine ⟨b - zigzagRightLinear M (k + 1) w', ?_⟩
        have hb' : lfBoundary M.carrier k b = zigzagRightLinear M k x' := hb
        have hw' : zigzagDiffLinear M k w' = x' - zigzagSection M μ k α := hw
        rw [lfBoundary_sub, hb', zigzagRight_chainMap, hw', map_sub, zigzagRight_section]
        exact sub_sub_cancel _ _
      exact zigzagLeft_injective_on_H M k x' hx (hpd.2 α hα_cyc hcap_bd)
  -- 10. Realizes Poincare duality `α ↦ α ∩ [M]`
  · intro M k α μ₀ hα hμ₀ x hx hleft_bd
    let x' : ZigzagX M k := x
    let μ : TruncLF M 0 := ⟨μ₀.1, μ₀.2⟩
    have hx'_cyc : IsZCycle (ZigzagComplex M) k (x' - zigzagSection M μ k α) :=
      zigzag_isZCycle_sub M k x' (zigzagSection M μ k α) hx (zigzagSection_isZCycle M μ k α hα)
    have hx'_bd : IsCochainCoboundary M.carrier ((n : ℤ) - k)
        (zigzagLeftLinear M k (x' - zigzagSection M μ k α)) := by
      rw [map_sub, zigzagLeft_section M μ hμ₀ k α]
      exact hleft_bd
    obtain ⟨w, hw⟩ := zigzagLeft_injective_on_H M k _ hx'_cyc hx'_bd
    let w' : ZigzagX M (k + 1) := w
    refine ⟨zigzagRightLinear M (k + 1) w', ?_⟩
    have hw' : zigzagDiffLinear M k w' = x' - zigzagSection M μ k α := hw
    change lfBoundary M.carrier k (zigzagRightLinear M (k + 1) w') =
      zigzagRightLinear M k x' - capProduct n k α μ.1
    rw [zigzagRight_chainMap, hw', map_sub, zigzagRight_section]

end OMA.Proof503268.Part2

namespace OMA.Proof503268.Part1

noncomputable section

open scoped BigOperators
open OMA.S_mo_503268

/-! ### Section A: The oriented smooth 2-sphere `S2` and 180-degree rotation `rotX` -/

/-- The unit 2-sphere in `ℝ³`. -/
abbrev S2Type : Type := {p : Fin 3 → ℝ // p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1}

lemma S2Type_compact : IsCompact (Set.univ : Set S2Type) := by
  have hclosed : IsClosed {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} := by
    refine isClosed_eq ?_ continuous_const
    exact (((continuous_apply (0 : Fin 3)).pow 2).add
      ((continuous_apply (1 : Fin 3)).pow 2)).add ((continuous_apply (2 : Fin 3)).pow 2)
  have hbdd : Bornology.IsBounded {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := hp
    have hi : p i ^ 2 ≤ 1 := by
      fin_cases i <;> (dsimp; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)])
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hcomp : IsCompact {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  exact isCompact_iff_isCompact_univ.mp hcomp

def stereoNTo (p : S2Type) : Fin 2 → ℝ :=
  ![p.1 0 / (1 - p.1 2), p.1 1 / (1 - p.1 2)]

def stereoNInv (y : Fin 2 → ℝ) : S2Type :=
  let r := y 0 ^ 2 + y 1 ^ 2
  ⟨![2 * y 0 / (r + 1), 2 * y 1 / (r + 1), (r - 1) / (r + 1)], by
    have hr : r + 1 ≠ 0 := by dsimp [r]; positivity
    dsimp [r]
    field_simp
    ring⟩

def stereoSTo (p : S2Type) : Fin 2 → ℝ :=
  ![p.1 0 / (1 + p.1 2), -(p.1 1) / (1 + p.1 2)]

def stereoSInv (y : Fin 2 → ℝ) : S2Type :=
  let r := y 0 ^ 2 + y 1 ^ 2
  ⟨![2 * y 0 / (r + 1), -(2 * y 1) / (r + 1), (1 - r) / (r + 1)], by
    have hr : r + 1 ≠ 0 := by dsimp [r]; positivity
    dsimp [r]
    field_simp
    ring⟩

def chartN : OpenPartialHomeomorph S2Type (Fin 2 → ℝ) where
  toFun := stereoNTo
  invFun := stereoNInv
  source := {p : S2Type | p.1 2 ≠ 1}
  target := Set.univ
  map_source' := fun _ _ => trivial
  map_target' := fun y _ => by
    change (y 0 ^ 2 + y 1 ^ 2 - 1) / (y 0 ^ 2 + y 1 ^ 2 + 1) ≠ 1
    have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
    intro h
    have h1 := (div_eq_one_iff_eq hr).mp h
    linarith
  left_inv' := fun p hp => by
    have h1 : 1 - p.1 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    have hp2 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := p.2
    apply Subtype.ext
    funext i
    fin_cases i <;>
    · dsimp [stereoNInv, stereoNTo]
      have hden : (p.1 0 / (1 - p.1 2)) ^ 2 + (p.1 1 / (1 - p.1 2)) ^ 2 + 1 =
          2 / (1 - p.1 2) := by
        field_simp
        nlinarith
      rw [hden]
      field_simp
      try nlinarith
  right_inv' := fun y _ => by
    have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
    funext i
    fin_cases i <;>
    · dsimp [stereoNTo, stereoNInv]
      have hsub : 1 - (y 0 ^ 2 + y 1 ^ 2 - 1) / (y 0 ^ 2 + y 1 ^ 2 + 1) =
          2 / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
      rw [hsub]
      field_simp
  open_source := isOpen_ne_fun ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
    continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    have hden : ∀ p ∈ {p : S2Type | p.1 2 ≠ 1}, 1 - p.1 2 ≠ 0 :=
      fun p hp => sub_ne_zero.mpr (Ne.symm hp)
    fin_cases i
    · exact ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).continuousOn.div
        (continuous_const.sub
          ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)).continuousOn
        hden
    · exact ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).continuousOn.div
        (continuous_const.sub
          ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)).continuousOn
        hden
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    rw [continuous_pi_iff]
    intro i
    have hden : ∀ y : Fin 2 → ℝ, y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := fun y => by positivity
    have hcr : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 + 1) :=
      (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2)).add
        continuous_const
    fin_cases i
    · exact (continuous_const.mul (continuous_apply (0 : Fin 2))).div hcr hden
    · exact (continuous_const.mul (continuous_apply (1 : Fin 2))).div hcr hden
    · exact ((((continuous_apply (0 : Fin 2)).pow 2).add
        ((continuous_apply (1 : Fin 2)).pow 2)).sub continuous_const).div hcr hden

def chartS : OpenPartialHomeomorph S2Type (Fin 2 → ℝ) where
  toFun := stereoSTo
  invFun := stereoSInv
  source := {p : S2Type | p.1 2 ≠ -1}
  target := Set.univ
  map_source' := fun _ _ => trivial
  map_target' := fun y _ => by
    change (1 - (y 0 ^ 2 + y 1 ^ 2)) / (y 0 ^ 2 + y 1 ^ 2 + 1) ≠ -1
    have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
    intro h
    have h1 : 1 - (y 0 ^ 2 + y 1 ^ 2) = -(y 0 ^ 2 + y 1 ^ 2 + 1) := by
      have := congrArg (· * (y 0 ^ 2 + y 1 ^ 2 + 1)) h
      field_simp at this
      linarith
    linarith
  left_inv' := fun p hp => by
    have h1 : 1 + p.1 2 ≠ 0 := by intro h0; apply hp; linarith
    have hp2 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := p.2
    apply Subtype.ext
    funext i
    fin_cases i <;>
    · dsimp [stereoSInv, stereoSTo]
      have hden : (p.1 0 / (1 + p.1 2)) ^ 2 + (-(p.1 1) / (1 + p.1 2)) ^ 2 + 1 =
          2 / (1 + p.1 2) := by
        field_simp
        nlinarith
      rw [hden]
      field_simp
      try nlinarith
  right_inv' := fun y _ => by
    have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
    funext i
    fin_cases i <;>
    · dsimp [stereoSTo, stereoSInv]
      have hadd : 1 + (1 - (y 0 ^ 2 + y 1 ^ 2)) / (y 0 ^ 2 + y 1 ^ 2 + 1) =
          2 / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
      rw [hadd]
      field_simp
  open_source := isOpen_ne_fun ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
    continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    have hden : ∀ p ∈ {p : S2Type | p.1 2 ≠ -1}, 1 + p.1 2 ≠ 0 :=
      fun p hp h0 => hp (by linarith)
    fin_cases i
    · exact ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).continuousOn.div
        (continuous_const.add
          ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)).continuousOn
        hden
    · exact (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).neg).continuousOn.div
        (continuous_const.add
          ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)).continuousOn
        hden
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    rw [continuous_pi_iff]
    intro i
    have hden : ∀ y : Fin 2 → ℝ, y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := fun y => by positivity
    have hcr : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 + 1) :=
      (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2)).add
        continuous_const
    fin_cases i
    · exact (continuous_const.mul (continuous_apply (0 : Fin 2))).div hcr hden
    · exact ((continuous_const.mul (continuous_apply (1 : Fin 2))).neg).div hcr hden
    · exact (continuous_const.sub (((continuous_apply (0 : Fin 2)).pow 2).add
        ((continuous_apply (1 : Fin 2)).pow 2))).div hcr hden

/-- Complex inversion `w ↦ w⁻¹` on `ℝ² \ {0}`. -/
def inv2 (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![y 0 / (y 0 ^ 2 + y 1 ^ 2), -(y 1) / (y 0 ^ 2 + y 1 ^ 2)]

lemma chartN_apply (p : S2Type) : chartN p = stereoNTo p := rfl
lemma chartN_symm_apply (y : Fin 2 → ℝ) : chartN.symm y = stereoNInv y := rfl
lemma chartS_apply (p : S2Type) : chartS p = stereoSTo p := rfl
lemma chartS_symm_apply (y : Fin 2 → ℝ) : chartS.symm y = stereoSInv y := rfl

lemma chartS_comp_chartN_symm (y : Fin 2 → ℝ) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    chartS (chartN.symm y) = inv2 y := by
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [chartS_apply, chartN_symm_apply]
  funext i
  fin_cases i <;>
  · dsimp [stereoSTo, stereoNInv, inv2]
    have hadd : 1 + (y 0 ^ 2 + y 1 ^ 2 - 1) / (y 0 ^ 2 + y 1 ^ 2 + 1) =
        2 * (y 0 ^ 2 + y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
    rw [hadd]
    field_simp

lemma chartN_comp_chartS_symm (y : Fin 2 → ℝ) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    chartN (chartS.symm y) = inv2 y := by
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [chartN_apply, chartS_symm_apply]
  funext i
  fin_cases i <;>
  · dsimp [stereoNTo, stereoSInv, inv2]
    have hsub : 1 - (1 - (y 0 ^ 2 + y 1 ^ 2)) / (y 0 ^ 2 + y 1 ^ 2 + 1) =
        2 * (y 0 ^ 2 + y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
    rw [hsub]
    field_simp

lemma chartN_symm_mem_chartS_iff (y : Fin 2 → ℝ) :
    chartN.symm y ∈ chartS.source ↔ y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
  change (y 0 ^ 2 + y 1 ^ 2 - 1) / (y 0 ^ 2 + y 1 ^ 2 + 1) ≠ -1 ↔ y 0 ^ 2 + y 1 ^ 2 ≠ 0
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · intro h h0
    apply h
    rw [h0]
    norm_num
  · intro h0 h
    apply h0
    have h1 := congrArg (· * (y 0 ^ 2 + y 1 ^ 2 + 1)) h
    field_simp at h1
    linarith

lemma chartS_symm_mem_chartN_iff (y : Fin 2 → ℝ) :
    chartS.symm y ∈ chartN.source ↔ y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
  change (1 - (y 0 ^ 2 + y 1 ^ 2)) / (y 0 ^ 2 + y 1 ^ 2 + 1) ≠ 1 ↔ y 0 ^ 2 + y 1 ^ 2 ≠ 0
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · intro h h0
    apply h
    rw [h0]
    norm_num
  · intro h0 h
    apply h0
    have h1 := congrArg (· * (y 0 ^ 2 + y 1 ^ 2 + 1)) h
    field_simp at h1
    linarith

lemma inv2_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) inv2 {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} := by
  rw [contDiffOn_pi]
  intro i
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2)
      {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
    (((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)).contDiffOn
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn.div hr (fun y hy => hy)
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).neg.contDiffOn.div hr (fun y hy => hy)

lemma inv2_fderiv_det_pos (y : Fin 2 → ℝ) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    0 < (fderiv ℝ inv2 y).toLinearMap.det := by
  let r : ℝ := y 0 ^ 2 + y 1 ^ 2
  have hrpos : 0 < r := lt_of_le_of_ne (by dsimp [r]; positivity) (Ne.symm hy)
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) p0 y := hasFDerivAt_apply 0 y
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) p1 y := hasFDerivAt_apply 1 y
  have hr_deriv : HasFDerivAt (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2)
      ((2 * y 0) • p0 + (2 * y 1) • p1) y := by
    have h0sq : HasFDerivAt (fun x : Fin 2 → ℝ => x 0 * x 0) ((2 * y 0) • p0) y := by
      have hm := h0.mul h0
      have heq : y 0 • p0 + y 0 • p0 = (2 * y 0) • p0 := by rw [← add_smul, two_mul]
      rwa [heq] at hm
    have h1sq : HasFDerivAt (fun x : Fin 2 → ℝ => x 1 * x 1) ((2 * y 1) • p1) y := by
      have hm := h1.mul h1
      have heq : y 1 • p1 + y 1 • p1 = (2 * y 1) • p1 := by rw [← add_smul, two_mul]
      rwa [heq] at hm
    have hfn : (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) =
        (fun x : Fin 2 → ℝ => x 0 * x 0 + x 1 * x 1) := by funext x; ring
    rw [hfn]
    exact h0sq.add h1sq
  have hinv : HasFDerivAt (fun x : Fin 2 → ℝ => (x 0 ^ 2 + x 1 ^ 2)⁻¹)
      ((-(r ^ 2)⁻¹) • ((2 * y 0) • p0 + (2 * y 1) • p1)) y :=
    (hasDerivAt_inv hy).comp_hasFDerivAt y hr_deriv
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (r ^ 2)⁻¹ • ((r • p0) - (y 0) • ((2 * y 0) • p0 + (2 * y 1) • p1))
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (r ^ 2)⁻¹ • ((r • (-p1)) - (-(y 1)) • ((2 * y 0) • p0 + (2 * y 1) • p1))
  have hf0 : HasFDerivAt (fun x : Fin 2 → ℝ => inv2 x 0) L0 y := by
    have hd := h0.mul hinv
    have hfn : (fun x : Fin 2 → ℝ => inv2 x 0) =
        (fun x : Fin 2 → ℝ => x 0 * (x 0 ^ 2 + x 1 ^ 2)⁻¹) := by
      funext x; simp [inv2, div_eq_mul_inv]
    have heq : y 0 • ((-(r ^ 2)⁻¹) • ((2 * y 0) • p0 + (2 * y 1) • p1)) +
        (y 0 ^ 2 + y 1 ^ 2)⁻¹ • p0 = L0 := by
      ext v; simp only [L0, add_apply, sub_apply, smul_apply, smul_eq_mul]
      have hr : r ≠ 0 := hy
      change y 0 * (-(r ^ 2)⁻¹ * (2 * y 0 * p0 v + 2 * y 1 * p1 v)) + r⁻¹ * p0 v =
        (r ^ 2)⁻¹ * (r * p0 v - y 0 * (2 * y 0 * p0 v + 2 * y 1 * p1 v))
      field_simp; ring
    rw [hfn, ← heq]; exact hd
  have hf1 : HasFDerivAt (fun x : Fin 2 → ℝ => inv2 x 1) L1 y := by
    have hd := h1.neg.mul hinv
    have hfn : (fun x : Fin 2 → ℝ => inv2 x 1) =
        (fun x : Fin 2 → ℝ => -(x 1) * (x 0 ^ 2 + x 1 ^ 2)⁻¹) := by
      funext x; simp [inv2, div_eq_mul_inv]
    have heq : (-(y 1)) • ((-(r ^ 2)⁻¹) • ((2 * y 0) • p0 + (2 * y 1) • p1)) +
        (y 0 ^ 2 + y 1 ^ 2)⁻¹ • (-p1) = L1 := by
      ext v; simp only [L1, add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
      have hr : r ≠ 0 := hy
      change -(y 1) * (-(r ^ 2)⁻¹ * (2 * y 0 * p0 v + 2 * y 1 * p1 v)) + r⁻¹ * -(p1 v) =
        (r ^ 2)⁻¹ * (r * -(p1 v) - -(y 1) * (2 * y 0 * p0 v + 2 * y 1 * p1 v))
      field_simp; ring
    rw [hfn, ← heq]; exact hd
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![L0, L1]
  have hL : HasFDerivAt inv2 L y := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  rw [hL.fderiv]
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix' L.toLinearMap 0 0 = (y 1 ^ 2 - y 0 ^ 2) / r ^ 2 := by
    simp [LinearMap.toMatrix'_apply, L, L0, p0, p1, r]; ring
  have h01 : LinearMap.toMatrix' L.toLinearMap 0 1 = -(2 * y 0 * y 1) / r ^ 2 := by
    simp [LinearMap.toMatrix'_apply, L, L0, p0, p1, r]; ring
  have h10 : LinearMap.toMatrix' L.toLinearMap 1 0 = (2 * y 0 * y 1) / r ^ 2 := by
    simp [LinearMap.toMatrix'_apply, L, L1, p0, p1, r]; ring
  have h11 : LinearMap.toMatrix' L.toLinearMap 1 1 = (y 1 ^ 2 - y 0 ^ 2) / r ^ 2 := by
    simp [LinearMap.toMatrix'_apply, L, L1, p0, p1, r]; ring
  rw [h00, h01, h10, h11]
  have hval : (y 1 ^ 2 - y 0 ^ 2) / r ^ 2 * ((y 1 ^ 2 - y 0 ^ 2) / r ^ 2) -
      -(2 * y 0 * y 1) / r ^ 2 * (2 * y 0 * y 1 / r ^ 2) = 1 / r ^ 2 := by
    have hr2 : r ≠ 0 := hy
    field_simp
    dsimp [r]
    ring
  rw [hval]
  positivity

lemma fderiv_det_congr_open {f g : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {s : Set (Fin 2 → ℝ)}
    (hs : IsOpen s) (hfg : Set.EqOn f g s) {y : Fin 2 → ℝ} (hy : y ∈ s) :
    fderiv ℝ f y = fderiv ℝ g y :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hs.mem_nhds hy) hfg)

def S2 : OrientedSmoothManifold 2 where
  carrier := S2Type
  charts := {chartN, chartS}
  cover := fun p => by
    by_cases h : p.1 2 = 1
    · refine ⟨chartS, Or.inr rfl, ?_⟩
      change p.1 2 ≠ -1
      linarith
    · exact ⟨chartN, Or.inl rfl, h⟩
  oriented_atlas := by
    intro e₁ he₁ e₂ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · have hset : chartN.symm ⁻¹' chartN.source ∩ chartN.target = Set.univ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
        exact ⟨chartN.map_target' (Set.mem_univ y), trivial⟩
      have heq : Set.EqOn (chartN ∘ chartN.symm) id Set.univ :=
        fun y _ => chartN.right_inv' (Set.mem_univ y)
      rw [hset]
      refine ⟨contDiffOn_id.congr heq, fun y _ => ?_⟩
      rw [fderiv_det_congr_open isOpen_univ heq (Set.mem_univ y), fderiv_id]
      simp
    · have hset : chartN.symm ⁻¹' chartS.source ∩ chartN.target =
          {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, chartN_symm_mem_chartS_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
      have hopen : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
        isOpen_ne_fun (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
          continuous_const
      have heq : Set.EqOn (chartS ∘ chartN.symm) inv2 {y | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
        fun y hy => chartS_comp_chartN_symm y hy
      rw [hset]
      refine ⟨inv2_contDiffOn.congr heq, fun y hy => ?_⟩
      rw [fderiv_det_congr_open hopen heq hy]
      exact inv2_fderiv_det_pos y hy
    · have hset : chartS.symm ⁻¹' chartN.source ∩ chartS.target =
          {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, chartS_symm_mem_chartN_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
      have hopen : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
        isOpen_ne_fun (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
          continuous_const
      have heq : Set.EqOn (chartN ∘ chartS.symm) inv2 {y | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
        fun y hy => chartN_comp_chartS_symm y hy
      rw [hset]
      refine ⟨inv2_contDiffOn.congr heq, fun y hy => ?_⟩
      rw [fderiv_det_congr_open hopen heq hy]
      exact inv2_fderiv_det_pos y hy
    · have hset : chartS.symm ⁻¹' chartS.source ∩ chartS.target = Set.univ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
        exact ⟨chartS.map_target' (Set.mem_univ y), trivial⟩
      have heq : Set.EqOn (chartS ∘ chartS.symm) id Set.univ :=
        fun y _ => chartS.right_inv' (Set.mem_univ y)
      rw [hset]
      refine ⟨contDiffOn_id.congr heq, fun y _ => ?_⟩
      rw [fderiv_det_congr_open isOpen_univ heq (Set.mem_univ y), fderiv_id]
      simp

/-- `180°` rotation around the `x`-axis on `S²`. -/
def rotXFun (p : S2Type) : S2Type :=
  ⟨![p.1 0, -(p.1 1), -(p.1 2)], by
    have h := p.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith⟩

lemma rotXFun_invol (p : S2Type) : rotXFun (rotXFun p) = p := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [rotXFun]

lemma continuous_rotXFun : Continuous rotXFun := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · dsimp [rotXFun]; exact (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
  · dsimp [rotXFun]; exact ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).neg
  · dsimp [rotXFun]; exact ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).neg

def rotX : S2Type ≃ₜ S2Type where
  toFun := rotXFun
  invFun := rotXFun
  left_inv := rotXFun_invol
  right_inv := rotXFun_invol
  continuous_toFun := continuous_rotXFun
  continuous_invFun := continuous_rotXFun

lemma rotX_apply (p : S2Type) : rotX p = rotXFun p := rfl

lemma rotX_chartS_chartN (y : Fin 2 → ℝ) : chartS (rotX (chartN.symm y)) = y := by
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [chartS_apply, rotX_apply, chartN_symm_apply]
  funext i
  fin_cases i <;>
  · dsimp [rotXFun, stereoSTo, stereoNInv]
    have hden : 1 + -((y 0 ^ 2 + y 1 ^ 2 - 1) / (y 0 ^ 2 + y 1 ^ 2 + 1)) =
        2 / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
    rw [hden]
    field_simp

lemma rotX_chartN_chartS (y : Fin 2 → ℝ) : chartN (rotX (chartS.symm y)) = y := by
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [chartN_apply, rotX_apply, chartS_symm_apply]
  funext i
  fin_cases i <;>
  · dsimp [rotXFun, stereoNTo, stereoSInv]
    have hden : 1 - -((1 - (y 0 ^ 2 + y 1 ^ 2)) / (y 0 ^ 2 + y 1 ^ 2 + 1)) =
        2 / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
    rw [hden]
    field_simp

lemma rotX_chartN_chartN (y : Fin 2 → ℝ) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    chartN (rotX (chartN.symm y)) = inv2 y := by
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [chartN_apply, rotX_apply, chartN_symm_apply]
  funext i
  fin_cases i <;>
  · dsimp [rotXFun, stereoNTo, stereoNInv, inv2]
    have hden : 1 - -((y 0 ^ 2 + y 1 ^ 2 - 1) / (y 0 ^ 2 + y 1 ^ 2 + 1)) =
        2 * (y 0 ^ 2 + y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
    rw [hden]
    field_simp

lemma rotX_chartS_chartS (y : Fin 2 → ℝ) (hy : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    chartS (rotX (chartS.symm y)) = inv2 y := by
  have hr : y 0 ^ 2 + y 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [chartS_apply, rotX_apply, chartS_symm_apply]
  funext i
  fin_cases i <;>
  · dsimp [rotXFun, stereoSTo, stereoSInv, inv2]
    have hden : 1 + -((1 - (y 0 ^ 2 + y 1 ^ 2)) / (y 0 ^ 2 + y 1 ^ 2 + 1)) =
        2 * (y 0 ^ 2 + y 1 ^ 2) / (y 0 ^ 2 + y 1 ^ 2 + 1) := by field_simp; ring
    rw [hden]
    field_simp

lemma rotX_isOrientationPreservingDiffeo : IsOrientationPreservingDiffeo S2 S2 rotX := by
  intro e₁ he₁ e₂ he₂
  dsimp only [S2] at he₁ he₂ ⊢
  have hsymm : rotX.symm = rotX := rfl
  have hopen : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
    isOpen_ne_fun (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · have hset : chartN.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartN.target =
        {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      have hiff : rotX (chartN.symm y) ∈ chartN.source ↔ chartN.symm y ∈ chartS.source := by
        change -((chartN.symm y).1 2) ≠ 1 ↔ (chartN.symm y).1 2 ≠ -1
        constructor <;> intro h h0 <;> apply h <;> linarith
      rw [hiff, chartN_symm_mem_chartS_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    have heq : Set.EqOn (chartN ∘ rotX ∘ chartN.symm) inv2 {y | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
      fun y hy => rotX_chartN_chartN y hy
    change ContDiffOn ℝ (⊤ : ℕ∞) (chartN ∘ rotX ∘ chartN.symm)
        (chartN.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartN.target) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (chartN ∘ rotX ∘ chartN.symm)
        (chartN.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartN.target) ∧
      ∀ y ∈ chartN.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartN.target,
        0 < (fderiv ℝ (chartN ∘ rotX ∘ chartN.symm) y).toLinearMap.det
    rw [hset]
    refine ⟨inv2_contDiffOn.congr heq, inv2_contDiffOn.congr heq, fun y hy => ?_⟩
    rw [fderiv_det_congr_open hopen heq hy]
    exact inv2_fderiv_det_pos y hy
  · have hset1 : chartN.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartN.target = Set.univ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
      refine ⟨?_, trivial⟩
      change -((chartN.symm y).1 2) ≠ -1
      have h := chartN.map_target' (Set.mem_univ y)
      change (chartN.symm y).1 2 ≠ 1 at h
      intro h0; apply h; linarith
    have hset2 : chartS.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartS.target = Set.univ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
      refine ⟨?_, trivial⟩
      change -((chartS.symm y).1 2) ≠ 1
      have h := chartS.map_target' (Set.mem_univ y)
      change (chartS.symm y).1 2 ≠ -1 at h
      intro h0; apply h; linarith
    have heq1 : Set.EqOn (chartS ∘ rotX ∘ chartN.symm) id Set.univ :=
      fun y _ => rotX_chartS_chartN y
    have heq2 : Set.EqOn (chartN ∘ rotX ∘ chartS.symm) id Set.univ :=
      fun y _ => rotX_chartN_chartS y
    change ContDiffOn ℝ (⊤ : ℕ∞) (chartS ∘ rotX ∘ chartN.symm)
        (chartN.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartN.target) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (chartN ∘ rotX ∘ chartS.symm)
        (chartS.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartS.target) ∧
      ∀ y ∈ chartN.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartN.target,
        0 < (fderiv ℝ (chartS ∘ rotX ∘ chartN.symm) y).toLinearMap.det
    rw [hset1, hset2]
    refine ⟨contDiffOn_id.congr heq1, contDiffOn_id.congr heq2, fun y _ => ?_⟩
    rw [fderiv_det_congr_open isOpen_univ heq1 (Set.mem_univ y), fderiv_id]
    simp
  · have hset1 : chartS.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartS.target = Set.univ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
      refine ⟨?_, trivial⟩
      change -((chartS.symm y).1 2) ≠ 1
      have h := chartS.map_target' (Set.mem_univ y)
      change (chartS.symm y).1 2 ≠ -1 at h
      intro h0; apply h; linarith
    have hset2 : chartN.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartN.target = Set.univ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
      refine ⟨?_, trivial⟩
      change -((chartN.symm y).1 2) ≠ -1
      have h := chartN.map_target' (Set.mem_univ y)
      change (chartN.symm y).1 2 ≠ 1 at h
      intro h0; apply h; linarith
    have heq1 : Set.EqOn (chartN ∘ rotX ∘ chartS.symm) id Set.univ :=
      fun y _ => rotX_chartN_chartS y
    have heq2 : Set.EqOn (chartS ∘ rotX ∘ chartN.symm) id Set.univ :=
      fun y _ => rotX_chartS_chartN y
    change ContDiffOn ℝ (⊤ : ℕ∞) (chartN ∘ rotX ∘ chartS.symm)
        (chartS.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartS.target) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (chartS ∘ rotX ∘ chartN.symm)
        (chartN.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartN.target) ∧
      ∀ y ∈ chartS.symm ⁻¹' (rotX ⁻¹' chartN.source) ∩ chartS.target,
        0 < (fderiv ℝ (chartN ∘ rotX ∘ chartS.symm) y).toLinearMap.det
    rw [hset1, hset2]
    refine ⟨contDiffOn_id.congr heq1, contDiffOn_id.congr heq2, fun y _ => ?_⟩
    rw [fderiv_det_congr_open isOpen_univ heq1 (Set.mem_univ y), fderiv_id]
    simp
  · have hset : chartS.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartS.target =
        {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≠ 0} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      have hiff : rotX (chartS.symm y) ∈ chartS.source ↔ chartS.symm y ∈ chartN.source := by
        change -((chartS.symm y).1 2) ≠ -1 ↔ (chartS.symm y).1 2 ≠ 1
        constructor <;> intro h h0 <;> apply h <;> linarith
      rw [hiff, chartS_symm_mem_chartN_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    have heq : Set.EqOn (chartS ∘ rotX ∘ chartS.symm) inv2 {y | y 0 ^ 2 + y 1 ^ 2 ≠ 0} :=
      fun y hy => rotX_chartS_chartS y hy
    change ContDiffOn ℝ (⊤ : ℕ∞) (chartS ∘ rotX ∘ chartS.symm)
        (chartS.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartS.target) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (chartS ∘ rotX ∘ chartS.symm)
        (chartS.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartS.target) ∧
      ∀ y ∈ chartS.symm ⁻¹' (rotX ⁻¹' chartS.source) ∩ chartS.target,
        0 < (fderiv ℝ (chartS ∘ rotX ∘ chartS.symm) y).toLinearMap.det
    rw [hset]
    refine ⟨inv2_contDiffOn.congr heq, inv2_contDiffOn.congr heq, fun y hy => ?_⟩
    rw [fderiv_det_congr_open hopen heq hy]
    exact inv2_fderiv_det_pos y hy

/-! ### Section B: `H_0^{BM}(S²)` is generated by `[e₀]` -/

def e0 : S2Type := ⟨![1, 0, 0], by simp⟩
def e1 : S2Type := ⟨![0, 1, 0], by simp⟩
def e2 : S2Type := ⟨![0, 0, 1], by simp⟩

def negS2 (p : S2Type) : S2Type :=
  ⟨fun i => -(p.1 i), by have h := p.2; nlinarith⟩

def dotS2 (u v : S2Type) : ℝ :=
  u.1 0 * v.1 0 + u.1 1 * v.1 1 + u.1 2 * v.1 2

def vtx (k : ℕ) (i : Fin (k + 1)) : StdSimplex k :=
  ⟨fun j => if j = i then 1 else 0,
   ⟨fun j => by dsimp; split_ifs <;> norm_num, by simp⟩⟩

lemma stdSimplex_zero_eq (t : StdSimplex 0) : t = vtx 0 0 := by
  apply Subtype.ext; funext i; fin_cases i
  have h := t.2.2
  simp at h
  simp [vtx, h]

def const0 (p : S2Type) : SingSimplex S2Type 0 := ContinuousMap.const _ p

lemma singSimplex0_eq_const0 (σ : SingSimplex S2Type 0) : σ = const0 (σ (vtx 0 0)) := by
  apply ContinuousMap.ext; intro t
  rw [stdSimplex_zero_eq t]
  rfl

def singleLF {M : Type*} [TopologicalSpace M] {k : ℕ} (σ₀ : SingSimplex M k) :
    LFChainSubmodule M k :=
  ⟨fun σ => @ite ℤ (σ = σ₀) (Classical.propDecidable _) 1 0, fun _ =>
    ⟨Set.univ, isOpen_univ, trivial, (Set.finite_singleton σ₀).subset fun σ h => by
      by_cases he : σ = σ₀
      · exact he
      · simp [he] at h⟩⟩

def single0 (p : S2Type) : LFChainSubmodule S2Type 0 := singleLF (const0 p)

lemma rotX_e0 : rotX e0 = e0 := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [rotX, rotXFun, e0]

lemma lfPushforward_rotX_single0_e0 :
    lfPushforward rotX (Int.ofNat 0) (single0 e0) = single0 e0 := by
  apply Subtype.ext; funext τ
  change @ite ℤ ((homeoToCont rotX.symm).comp τ = const0 e0) (Classical.propDecidable _) 1 0 =
    @ite ℤ (τ = const0 e0) (Classical.propDecidable _) 1 0
  have hiff : (homeoToCont rotX.symm).comp τ = const0 e0 ↔ τ = const0 e0 := by
    constructor
    · intro h
      apply ContinuousMap.ext; intro t
      have ht := congrArg (fun g : SingSimplex S2Type 0 => g t) h
      change rotXFun (τ t) = e0 at ht
      have := congrArg rotXFun ht
      rw [rotXFun_invol] at this
      have he0 : rotXFun e0 = e0 := rotX_e0
      rw [he0] at this
      exact this
    · intro h
      rw [h]; apply ContinuousMap.ext; intro t; exact rotX_e0
  by_cases h : τ = const0 e0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

lemma lfBoundaryNat_single1 (γ : SingSimplex S2Type 1) :
    lfBoundaryNat 0 (singleLF γ) = single0 (γ (vtx 1 1)) - single0 (γ (vtx 1 0)) := by
  apply Subtype.ext; funext τ
  simp only [lfBoundaryNat, lfBoundaryFun, singleLF, single0, Submodule.coe_sub, Pi.sub_apply]
  have h0 : γ.comp (faceMap 0 0) = const0 (γ (vtx 1 1)) := by
    apply ContinuousMap.ext; intro t
    rw [stdSimplex_zero_eq t]
    change γ (faceMap 0 0 (vtx 0 0)) = γ (vtx 1 1)
    congr 1; apply Subtype.ext; funext i; fin_cases i <;>
    · simp [faceMap, pushSimplex, pushSimplexFun, vtx]
  have h1 : γ.comp (faceMap 0 1) = const0 (γ (vtx 1 0)) := by
    apply ContinuousMap.ext; intro t
    rw [stdSimplex_zero_eq t]
    change γ (faceMap 0 1 (vtx 0 0)) = γ (vtx 1 0)
    congr 1; apply Subtype.ext; funext i; fin_cases i <;>
    · change ∑ p ∈ Finset.univ.filter (fun p : Fin 1 => (1 : Fin 2).succAbove p = _),
        (vtx 0 0).1 p = _
      simp [Fin.succAbove, vtx]
  have hf : ∀ j : Fin 2,
      (∑ᶠ σ : SingSimplex S2Type 1,
        @ite ℤ (σ.comp (faceMap 0 j) = τ) (Classical.propDecidable _)
          (@ite ℤ (σ = γ) (Classical.propDecidable _) 1 0) 0) =
      @ite ℤ (τ = γ.comp (faceMap 0 j)) (Classical.propDecidable _) 1 0 := by
    intro j
    rw [finsum_eq_single _ γ]
    · by_cases h : τ = γ.comp (faceMap 0 j)
      · rw [if_pos h.symm, if_pos rfl, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    · intro σ hσ
      by_cases h : σ.comp (faceMap 0 j) = τ
      · rw [if_pos h, if_neg hσ]
      · rw [if_neg h]
  have hsum : (∑ j : Fin (0 + 1 + 1), (-1 : ℤ) ^ (j : ℕ) *
      ∑ᶠ σ : SingSimplex S2Type (0 + 1),
        @ite ℤ (σ.comp (faceMap 0 j) = τ) (Classical.propDecidable _)
          (@ite ℤ (σ = γ) (Classical.propDecidable _) 1 0) 0) =
      (∑ᶠ σ : SingSimplex S2Type 1,
        @ite ℤ (σ.comp (faceMap 0 0) = τ) (Classical.propDecidable _)
          (@ite ℤ (σ = γ) (Classical.propDecidable _) 1 0) 0) -
      (∑ᶠ σ : SingSimplex S2Type 1,
        @ite ℤ (σ.comp (faceMap 0 1) = τ) (Classical.propDecidable _)
          (@ite ℤ (σ = γ) (Classical.propDecidable _) 1 0) 0) := by
    rw [Fin.sum_univ_two]; norm_num; ring
  rw [hsum, hf 0, hf 1, h0, h1]

def pathFromE0 (q : S2Type) : SingSimplex S2Type 1 :=
  if hq : q.1 0 ≠ -1 then
    ⟨fun t =>
      let v : Fin 3 → ℝ := fun i => t.1 0 * e0.1 i + t.1 1 * q.1 i
      let norm2 : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      ⟨fun i => v i / Real.sqrt norm2, by
        have hsum : t.1 0 + t.1 1 = 1 := by
          have := t.2.2; simpa [Fin.sum_univ_two] using this
        have hq2 := q.2
        have hq0_ge : -1 < q.1 0 := by
          have : q.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
          have hle : -1 ≤ q.1 0 := by nlinarith
          exact lt_of_le_of_ne hle (Ne.symm hq)
        have hn2 : norm2 = (t.1 0 - t.1 1) ^ 2 + 2 * t.1 0 * t.1 1 * (1 + q.1 0) := by
          simp only [norm2, v, e0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          calc (t.1 0 * 1 + t.1 1 * q.1 0) ^ 2 + (t.1 0 * 0 + t.1 1 * q.1 1) ^ 2 +
              (t.1 0 * 0 + t.1 1 * q.1 2) ^ 2
              = t.1 0 ^ 2 + t.1 1 ^ 2 * (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) +
                2 * t.1 0 * t.1 1 * q.1 0 := by ring
            _ = (t.1 0 - t.1 1) ^ 2 + 2 * t.1 0 * t.1 1 * (1 + q.1 0) := by rw [hq2]; ring
        have hpos : 0 < norm2 := by
          rw [hn2]
          have ht0 := t.2.1 0
          have ht1 := t.2.1 1
          by_cases h01 : t.1 0 = t.1 1
          · have ht0h : t.1 0 = 1 / 2 := by linarith
            have ht1h : t.1 1 = 1 / 2 := by linarith
            rw [ht0h, ht1h]; linarith
          · have hsq : 0 < (t.1 0 - t.1 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h01)
            have hmul : 0 ≤ 2 * t.1 0 * t.1 1 * (1 + q.1 0) := by
              have : 0 < 1 + q.1 0 := by linarith
              positivity
            linarith
        have hsq : Real.sqrt norm2 ^ 2 = norm2 := Real.sq_sqrt (le_of_lt hpos)
        have hne : norm2 ≠ 0 := ne_of_gt hpos
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq]
        exact div_self hne⟩,
     by
      apply Continuous.subtype_mk
      rw [continuous_pi_iff]
      intro i
      have hcv : ∀ j : Fin 3, Continuous (fun t : StdSimplex 1 =>
          t.1 0 * e0.1 j + t.1 1 * q.1 j) := fun j =>
        (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).mul continuous_const).add
          (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).mul continuous_const)
      have hcn : Continuous (fun t : StdSimplex 1 =>
          Real.sqrt ((t.1 0 * e0.1 0 + t.1 1 * q.1 0) ^ 2 +
            (t.1 0 * e0.1 1 + t.1 1 * q.1 1) ^ 2 +
            (t.1 0 * e0.1 2 + t.1 1 * q.1 2) ^ 2)) :=
        Real.continuous_sqrt.comp ((((hcv 0).pow 2).add ((hcv 1).pow 2)).add ((hcv 2).pow 2))
      refine (hcv i).div hcn fun t => ?_
      have hsum : t.1 0 + t.1 1 = 1 := by have := t.2.2; simpa [Fin.sum_univ_two] using this
      have hq2 := q.2
      have hq0_ge : -1 < q.1 0 := by
        have : q.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
        exact lt_of_le_of_ne (by nlinarith) (Ne.symm hq)
      have hpos : 0 < (t.1 0 * e0.1 0 + t.1 1 * q.1 0) ^ 2 +
          (t.1 0 * e0.1 1 + t.1 1 * q.1 1) ^ 2 + (t.1 0 * e0.1 2 + t.1 1 * q.1 2) ^ 2 := by
        have hn2 : (t.1 0 * e0.1 0 + t.1 1 * q.1 0) ^ 2 +
            (t.1 0 * e0.1 1 + t.1 1 * q.1 1) ^ 2 + (t.1 0 * e0.1 2 + t.1 1 * q.1 2) ^ 2 =
            (t.1 0 - t.1 1) ^ 2 + 2 * t.1 0 * t.1 1 * (1 + q.1 0) := by
          simp only [e0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          calc (t.1 0 * 1 + t.1 1 * q.1 0) ^ 2 + (t.1 0 * 0 + t.1 1 * q.1 1) ^ 2 +
              (t.1 0 * 0 + t.1 1 * q.1 2) ^ 2
              = t.1 0 ^ 2 + t.1 1 ^ 2 * (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2) +
                2 * t.1 0 * t.1 1 * q.1 0 := by ring
            _ = (t.1 0 - t.1 1) ^ 2 + 2 * t.1 0 * t.1 1 * (1 + q.1 0) := by rw [hq2]; ring
        rw [hn2]
        have ht0 := t.2.1 0; have ht1 := t.2.1 1
        by_cases h01 : t.1 0 = t.1 1
        · have ht0h : t.1 0 = 1 / 2 := by linarith
          have ht1h : t.1 1 = 1 / 2 := by linarith
          rw [ht0h, ht1h]; linarith
        · have : 0 < (t.1 0 - t.1 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h01)
          have : 0 < 1 + q.1 0 := by linarith
          nlinarith [mul_nonneg ht0 ht1]
      exact ne_of_gt (Real.sqrt_pos.mpr hpos)⟩
  else
    ⟨fun t => ⟨![Real.cos (Real.pi * t.1 1), Real.sin (Real.pi * t.1 1), 0], by
      simp [Real.cos_sq_add_sin_sq]⟩,
     by
      apply Continuous.subtype_mk
      rw [continuous_pi_iff]
      intro i
      have ht1 : Continuous (fun t : StdSimplex 1 => Real.pi * t.1 1) :=
        continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)
      fin_cases i
      · dsimp; exact Real.continuous_cos.comp ht1
      · dsimp; exact Real.continuous_sin.comp ht1
      · dsimp; exact continuous_const⟩

lemma pathFromE0_zero (q : S2Type) : pathFromE0 q (vtx 1 0) = e0 := by
  dsimp only [pathFromE0]
  split_ifs with hq
  · apply Subtype.ext; funext i
    simp [vtx, e0]
  · apply Subtype.ext; funext i
    fin_cases i <;> simp [vtx, e0]

lemma pathFromE0_one (q : S2Type) : pathFromE0 q (vtx 1 1) = q := by
  dsimp only [pathFromE0]
  split_ifs with hq
  · apply Subtype.ext; funext i
    have hq2 := q.2
    simp [vtx, hq2]
  · push Not at hq
    have hq2 := q.2
    have h1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
    have h2 : q.1 2 = 0 := by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
    apply Subtype.ext; funext i
    fin_cases i <;> simp [vtx, hq, h1, h2]

lemma lfChain0_S2_finite_support (c : LFChainSubmodule S2Type 0) :
    Set.Finite {σ : SingSimplex S2Type 0 | c.1 σ ≠ 0} := by
  have hcov : ∀ x : S2Type, ∃ U : Set S2Type, IsOpen U ∧ x ∈ U ∧
      Set.Finite {σ : SingSimplex S2Type 0 | c.1 σ ≠ 0 ∧ (Set.range σ ∩ U).Nonempty} := c.2
  choose U hU_open hU_mem hU_fin using hcov
  obtain ⟨F, hF⟩ := S2Type_compact.elim_finite_subcover U hU_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  refine (F.finite_toSet.biUnion fun x _ => hU_fin x).subset fun σ hσ => ?_
  have hmem : σ (vtx 0 0) ∈ ⋃ x ∈ F, U x := hF (Set.mem_univ _)
  rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxF, hxU⟩
  exact Set.mem_iUnion₂.mpr ⟨x, hxF, hσ, σ (vtx 0 0), ⟨vtx 0 0, rfl⟩, hxU⟩

lemma lfChain0_S2_homologous_to_e0 (c : LFChainSubmodule S2Type 0) :
    ∃ (m : ℤ) (b : LFChainSubmodule S2Type 1),
      c = m • single0 e0 + lfBoundaryNat 0 b := by
  classical
  have hfin := lfChain0_S2_finite_support c
  let S : Finset (SingSimplex S2Type 0) := hfin.toFinset
  refine ⟨∑ σ ∈ S, c.1 σ, ∑ σ ∈ S, c.1 σ • singleLF (pathFromE0 (σ (vtx 0 0))), ?_⟩
  have hbd : lfBoundaryNat 0 (∑ σ ∈ S, c.1 σ • singleLF (pathFromE0 (σ (vtx 0 0)))) =
      ∑ σ ∈ S, c.1 σ • (single0 (σ (vtx 0 0)) - single0 e0) := by
    have hlin : ∀ (F : Finset (SingSimplex S2Type 0)),
        lfBoundaryNat 0 (∑ σ ∈ F, c.1 σ • singleLF (pathFromE0 (σ (vtx 0 0)))) =
        ∑ σ ∈ F, c.1 σ • lfBoundaryNat 0 (singleLF (pathFromE0 (σ (vtx 0 0)))) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        apply Subtype.ext; funext τ; simp [lfBoundaryNat, lfBoundaryFun]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Part2.lfBoundaryNat_add, Part2.lfBoundaryNat_smul, ih]
    rw [hlin]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lfBoundaryNat_single1, pathFromE0_one, pathFromE0_zero]
  rw [hbd]
  apply Subtype.ext; funext τ
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Submodule.coe_sum, Finset.sum_apply, Submodule.coe_sub, Pi.sub_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  have hsimp : (∑ σ ∈ S, (c.1 σ * (single0 e0).1 τ +
      c.1 σ * ((single0 (σ (vtx 0 0))).1 τ - (single0 e0).1 τ))) =
      ∑ σ ∈ S, c.1 σ * (single0 (σ (vtx 0 0))).1 τ := by
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hsimp]
  have hsing : ∀ σ : SingSimplex S2Type 0,
      (single0 (σ (vtx 0 0))).1 τ = @ite ℤ (τ = σ) (Classical.propDecidable _) 1 0 := by
    intro σ
    change @ite ℤ (τ = const0 (σ (vtx 0 0))) (Classical.propDecidable _) 1 0 = _
    rw [← singSimplex0_eq_const0 σ]
  simp_rw [hsing]
  by_cases hτ : τ ∈ S
  · rw [Finset.sum_eq_single τ]
    · rw [if_pos rfl, mul_one]
    · intro σ _ hστ; rw [if_neg (Ne.symm hστ), mul_zero]
    · intro h'; exact (h' hτ).elim
  · have hc0 : c.1 τ = 0 := by
      by_contra hne; exact hτ (hfin.mem_toFinset.mpr hne)
    rw [hc0]
    exact (Finset.sum_eq_zero fun σ hσ => by
      have hne : τ ≠ σ := fun he => hτ (he ▸ hσ)
      rw [if_neg hne, mul_zero]).symm

/-! ### Section C: Explicit 8-triangle octahedron 2-cycle `Z` on `S²` -/

def sphEdge (u v : S2Type) (huv : dotS2 u v = 0) : SingSimplex S2Type 1 :=
  ⟨fun t =>
    let norm2 : ℝ := t.1 0 ^ 2 + t.1 1 ^ 2
    ⟨fun i => (t.1 0 * u.1 i + t.1 1 * v.1 i) / Real.sqrt norm2, by
      have hsum : t.1 0 + t.1 1 = 1 := by have := t.2.2; simpa [Fin.sum_univ_two] using this
      have hpos : 0 < norm2 := by dsimp [norm2]; nlinarith [sq_nonneg (t.1 0 - t.1 1)]
      have hsq : Real.sqrt norm2 ^ 2 = norm2 := Real.sq_sqrt (le_of_lt hpos)
      have hnum : (t.1 0 * u.1 0 + t.1 1 * v.1 0) ^ 2 +
          (t.1 0 * u.1 1 + t.1 1 * v.1 1) ^ 2 +
          (t.1 0 * u.1 2 + t.1 1 * v.1 2) ^ 2 = norm2 := by
        have hu := u.2; have hv := v.2; dsimp [dotS2] at huv
        calc (t.1 0 * u.1 0 + t.1 1 * v.1 0) ^ 2 + (t.1 0 * u.1 1 + t.1 1 * v.1 1) ^ 2 +
            (t.1 0 * u.1 2 + t.1 1 * v.1 2) ^ 2
            = t.1 0 ^ 2 * (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) +
              t.1 1 ^ 2 * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) +
              2 * t.1 0 * t.1 1 * (u.1 0 * v.1 0 + u.1 1 * v.1 1 + u.1 2 * v.1 2) := by ring
          _ = norm2 := by rw [hu, hv, huv]; dsimp [norm2]; ring
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq, hnum]
      exact div_self (ne_of_gt hpos)⟩,
   by
    apply Continuous.subtype_mk; rw [continuous_pi_iff]; intro i
    have hcn : Continuous (fun t : StdSimplex 1 => Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)) :=
      Real.continuous_sqrt.comp
        ((((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).pow 2).add
        (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).pow 2))
    refine ((((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).mul continuous_const)).div hcn
      fun t => ?_
    have hsum : t.1 0 + t.1 1 = 1 := by have := t.2.2; simpa [Fin.sum_univ_two] using this
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (t.1 0 - t.1 1)]))⟩

def sphTri (u v w : S2Type) (huv : dotS2 u v = 0) (hvw : dotS2 v w = 0) (hwu : dotS2 w u = 0) :
    SingSimplex S2Type 2 :=
  ⟨fun t =>
    let norm2 : ℝ := t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2
    ⟨fun i => (t.1 0 * u.1 i + t.1 1 * v.1 i + t.1 2 * w.1 i) / Real.sqrt norm2, by
      have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by
        have := t.2.2; simpa [Fin.sum_univ_three] using this
      have hpos : 0 < norm2 := by
        dsimp [norm2]
        nlinarith [sq_nonneg (t.1 0 - t.1 1), sq_nonneg (t.1 1 - t.1 2), sq_nonneg (t.1 2 - t.1 0)]
      have hsq : Real.sqrt norm2 ^ 2 = norm2 := Real.sq_sqrt (le_of_lt hpos)
      have hnum : (t.1 0 * u.1 0 + t.1 1 * v.1 0 + t.1 2 * w.1 0) ^ 2 +
          (t.1 0 * u.1 1 + t.1 1 * v.1 1 + t.1 2 * w.1 1) ^ 2 +
          (t.1 0 * u.1 2 + t.1 1 * v.1 2 + t.1 2 * w.1 2) ^ 2 = norm2 := by
        have hu := u.2; have hv := v.2; have hw := w.2
        dsimp [dotS2] at huv hvw hwu
        calc (t.1 0 * u.1 0 + t.1 1 * v.1 0 + t.1 2 * w.1 0) ^ 2 +
            (t.1 0 * u.1 1 + t.1 1 * v.1 1 + t.1 2 * w.1 1) ^ 2 +
            (t.1 0 * u.1 2 + t.1 1 * v.1 2 + t.1 2 * w.1 2) ^ 2
            = t.1 0 ^ 2 * (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2) +
              t.1 1 ^ 2 * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) +
              t.1 2 ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2) +
              2 * t.1 0 * t.1 1 * (u.1 0 * v.1 0 + u.1 1 * v.1 1 + u.1 2 * v.1 2) +
              2 * t.1 1 * t.1 2 * (v.1 0 * w.1 0 + v.1 1 * w.1 1 + v.1 2 * w.1 2) +
              2 * t.1 2 * t.1 0 * (w.1 0 * u.1 0 + w.1 1 * u.1 1 + w.1 2 * u.1 2) := by ring
          _ = norm2 := by rw [hu, hv, hw, huv, hvw, hwu]; dsimp [norm2]; ring
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq, hnum]
      exact div_self (ne_of_gt hpos)⟩,
   by
    apply Continuous.subtype_mk; rw [continuous_pi_iff]; intro i
    have hcn : Continuous (fun t : StdSimplex 2 =>
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)) :=
      Real.continuous_sqrt.comp
        (((((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).pow 2).add
          (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).pow 2)).add
          (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).pow 2))
    refine (((((continuous_apply (0 : Fin 3)).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).mul continuous_const)).add
      (((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).mul continuous_const)).div hcn
      fun t => ?_
    have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by
      have := t.2.2; simpa [Fin.sum_univ_three] using this
    exact ne_of_gt (Real.sqrt_pos.mpr
      (by nlinarith [sq_nonneg (t.1 0 - t.1 1), sq_nonneg (t.1 1 - t.1 2),
        sq_nonneg (t.1 2 - t.1 0)]))⟩

lemma faceMap1_val (j : Fin 3) (t : StdSimplex 1) (r : Fin 3) :
    (faceMap 1 j t).1 r =
    ∑ p ∈ Finset.univ.filter (fun p : Fin 2 => j.succAbove p = r), t.1 p :=
  rfl

lemma sphTri_face0 (u v w : S2Type) (huv : dotS2 u v = 0) (hvw : dotS2 v w = 0)
    (hwu : dotS2 w u = 0) :
    (sphTri u v w huv hvw hwu).comp (faceMap 1 0) = sphEdge v w hvw := by
  ext t i
  have hf0 : (faceMap 1 0 t).1 0 = 0 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  have hf1 : (faceMap 1 0 t).1 1 = t.1 0 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  have hf2 : (faceMap 1 0 t).1 2 = t.1 1 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  change ((faceMap 1 0 t).1 0 * u.1 i + (faceMap 1 0 t).1 1 * v.1 i +
      (faceMap 1 0 t).1 2 * w.1 i) /
      Real.sqrt ((faceMap 1 0 t).1 0 ^ 2 + (faceMap 1 0 t).1 1 ^ 2 + (faceMap 1 0 t).1 2 ^ 2) =
    (t.1 0 * v.1 i + t.1 1 * w.1 i) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
  rw [hf0, hf1, hf2]; ring_nf

lemma sphTri_face1 (u v w : S2Type) (huv : dotS2 u v = 0) (hvw : dotS2 v w = 0)
    (hwu : dotS2 w u = 0) :
    (sphTri u v w huv hvw hwu).comp (faceMap 1 1) =
    sphEdge u w (by dsimp [dotS2] at hwu ⊢; linarith) := by
  ext t i
  have hf0 : (faceMap 1 1 t).1 0 = t.1 0 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  have hf1 : (faceMap 1 1 t).1 1 = 0 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  have hf2 : (faceMap 1 1 t).1 2 = t.1 1 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  change ((faceMap 1 1 t).1 0 * u.1 i + (faceMap 1 1 t).1 1 * v.1 i +
      (faceMap 1 1 t).1 2 * w.1 i) /
      Real.sqrt ((faceMap 1 1 t).1 0 ^ 2 + (faceMap 1 1 t).1 1 ^ 2 + (faceMap 1 1 t).1 2 ^ 2) =
    (t.1 0 * u.1 i + t.1 1 * w.1 i) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
  rw [hf0, hf1, hf2]; ring_nf

lemma sphTri_face2 (u v w : S2Type) (huv : dotS2 u v = 0) (hvw : dotS2 v w = 0)
    (hwu : dotS2 w u = 0) :
    (sphTri u v w huv hvw hwu).comp (faceMap 1 2) = sphEdge u v huv := by
  ext t i
  have hf0 : (faceMap 1 2 t).1 0 = t.1 0 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  have hf1 : (faceMap 1 2 t).1 1 = t.1 1 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  have hf2 : (faceMap 1 2 t).1 2 = 0 := by
    rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]; simp [Fin.succAbove]
  change ((faceMap 1 2 t).1 0 * u.1 i + (faceMap 1 2 t).1 1 * v.1 i +
      (faceMap 1 2 t).1 2 * w.1 i) /
      Real.sqrt ((faceMap 1 2 t).1 0 ^ 2 + (faceMap 1 2 t).1 1 ^ 2 + (faceMap 1 2 t).1 2 ^ 2) =
    (t.1 0 * u.1 i + t.1 1 * v.1 i) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
  rw [hf0, hf1, hf2]; ring_nf

lemma rotX_comp_sphEdge (u v : S2Type) (huv : dotS2 u v = 0) :
    (homeoToCont rotX).comp (sphEdge u v huv) =
    sphEdge (rotX u) (rotX v) (by
      dsimp [dotS2, rotX, rotXFun] at huv ⊢; linarith) := by
  ext t i
  fin_cases i
  · change (t.1 0 * u.1 0 + t.1 1 * v.1 0) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2) =
      (t.1 0 * u.1 0 + t.1 1 * v.1 0) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
    rfl
  · change -((t.1 0 * u.1 1 + t.1 1 * v.1 1) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)) =
      (t.1 0 * -(u.1 1) + t.1 1 * -(v.1 1)) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
    ring
  · change -((t.1 0 * u.1 2 + t.1 1 * v.1 2) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)) =
      (t.1 0 * -(u.1 2) + t.1 1 * -(v.1 2)) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
    ring

lemma rotX_comp_sphTri (u v w : S2Type) (huv : dotS2 u v = 0) (hvw : dotS2 v w = 0)
    (hwu : dotS2 w u = 0) :
    (homeoToCont rotX).comp (sphTri u v w huv hvw hwu) =
    sphTri (rotX u) (rotX v) (rotX w)
      (by dsimp [dotS2, rotX, rotXFun] at huv ⊢; linarith)
      (by dsimp [dotS2, rotX, rotXFun] at hvw ⊢; linarith)
      (by dsimp [dotS2, rotX, rotXFun] at hwu ⊢; linarith) := by
  ext t i
  fin_cases i
  · change (t.1 0 * u.1 0 + t.1 1 * v.1 0 + t.1 2 * w.1 0) /
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2) =
      (t.1 0 * u.1 0 + t.1 1 * v.1 0 + t.1 2 * w.1 0) /
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)
    rfl
  · change -((t.1 0 * u.1 1 + t.1 1 * v.1 1 + t.1 2 * w.1 1) /
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)) =
      (t.1 0 * -(u.1 1) + t.1 1 * -(v.1 1) + t.1 2 * -(w.1 1)) /
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)
    ring
  · change -((t.1 0 * u.1 2 + t.1 1 * v.1 2 + t.1 2 * w.1 2) /
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)) =
      (t.1 0 * -(u.1 2) + t.1 1 * -(v.1 2) + t.1 2 * -(w.1 2)) /
        Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)
    ring

def octT1 : SingSimplex S2Type 2 :=
  sphTri e0 e1 e2 (by simp [dotS2, e0, e1]) (by simp [dotS2, e1, e2]) (by simp [dotS2, e2, e0])
def octT2 : SingSimplex S2Type 2 :=
  sphTri e0 (negS2 e1) e2 (by simp [dotS2, e0, e1, negS2]) (by simp [dotS2, e1, e2, negS2])
    (by simp [dotS2, e2, e0])
def octT3 : SingSimplex S2Type 2 :=
  sphTri (negS2 e0) e1 e2 (by simp [dotS2, e0, e1, negS2]) (by simp [dotS2, e1, e2])
    (by simp [dotS2, e2, e0, negS2])
def octT4 : SingSimplex S2Type 2 :=
  sphTri (negS2 e0) (negS2 e1) e2 (by simp [dotS2, e0, e1, negS2]) (by simp [dotS2, e1, e2, negS2])
    (by simp [dotS2, e2, e0, negS2])

def evalW (α : SingSimplex S2Type 2 → ℤ) : ℤ :=
  α octT1 - α octT2 - α octT3 + α octT4

def evalZ (α : SingSimplex S2Type 2 → ℤ) : ℤ :=
  evalW α + evalW (fun τ => α ((homeoToCont rotX).comp τ))

lemma evalZ_add (α β : SingSimplex S2Type 2 → ℤ) :
    evalZ (α + β) = evalZ α + evalZ β := by
  simp only [evalZ, evalW, Pi.add_apply]; ring

lemma evalZ_smul (m : ℤ) (α : SingSimplex S2Type 2 → ℤ) :
    evalZ (m • α) = m * evalZ α := by
  simp only [evalZ, evalW, Pi.smul_apply, smul_eq_mul]; ring

lemma evalZ_even_of_rotX_inv (α : SingSimplex S2Type 2 → ℤ)
    (h : ∀ τ, α ((homeoToCont rotX).comp τ) = α τ) :
    2 ∣ evalZ α := by
  refine ⟨evalW α, ?_⟩
  simp only [evalZ, evalW, h]; ring

lemma rotX_neg_e0 : rotX (negS2 e0) = negS2 e0 := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [rotX, rotXFun, negS2, e0]
lemma rotX_e1 : rotX e1 = negS2 e1 := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [rotX, rotXFun, negS2, e1]
lemma rotX_neg_e1 : rotX (negS2 e1) = e1 := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [rotX, rotXFun, negS2, e1]
lemma rotX_e2 : rotX e2 = negS2 e2 := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [rotX, rotXFun, negS2, e2]

lemma evalZ_cochainDiffNat (η : SingSimplex S2Type 1 → ℤ) :
    evalZ (cochainDiffNat 1 η) = 0 := by
  have hcd : ∀ τ : SingSimplex S2Type 2,
      cochainDiffNat 1 η τ =
      η (τ.comp (faceMap 1 0)) - η (τ.comp (faceMap 1 1)) + η (τ.comp (faceMap 1 2)) := by
    intro τ
    change ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) * η (τ.comp (faceMap 1 j)) = _
    rw [Fin.sum_univ_three]; norm_num; ring
  have hface_rot : ∀ (τ : SingSimplex S2Type 2) (j : Fin 3),
      ((homeoToCont rotX).comp τ).comp (faceMap 1 j) =
      (homeoToCont rotX).comp (τ.comp (faceMap 1 j)) := fun _ _ => rfl
  simp only [evalZ, evalW, hcd, hface_rot, octT1, octT2, octT3, octT4,
    sphTri_face0, sphTri_face1, sphTri_face2,
    rotX_comp_sphEdge, rotX_e0, rotX_neg_e0, rotX_e1, rotX_neg_e1, rotX_e2]
  ring

/-! ### Section D: Hopf bundle `S³ → S²`, path/simplex lifting, and Hopf 2-cocycle `c₁` -/

abbrev S3Type : Type := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}
abbrev S1Type : Type := {u : ℂ // Complex.normSq u = 1}

def hopf (z : S3Type) : S2Type :=
  ⟨![2 * (z.1.1 * starRingEnd ℂ z.1.2).re,
     2 * (z.1.1 * starRingEnd ℂ z.1.2).im,
     Complex.normSq z.1.1 - Complex.normSq z.1.2], by
    have hz := z.2
    have hm : (z.1.1 * starRingEnd ℂ z.1.2).re ^ 2 +
        (z.1.1 * starRingEnd ℂ z.1.2).im ^ 2 =
        Complex.normSq z.1.1 * Complex.normSq z.1.2 := by
      have h1 := Complex.normSq_mul z.1.1 (starRingEnd ℂ z.1.2)
      rw [Complex.normSq_conj, Complex.normSq_apply] at h1
      nlinarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith⟩

def s1Act (u : S1Type) (z : S3Type) : S3Type :=
  ⟨(u.1 * z.1.1, u.1 * z.1.2), by
    rw [Complex.normSq_mul, Complex.normSq_mul, u.2, one_mul, one_mul, z.2]⟩

lemma hopf_s1Act (u : S1Type) (z : S3Type) : hopf (s1Act u z) = hopf z := by
  have hprod : (u.1 * z.1.1) * starRingEnd ℂ (u.1 * z.1.2) = z.1.1 * starRingEnd ℂ z.1.2 := by
    rw [map_mul]
    have hu : u.1 * starRingEnd ℂ u.1 = 1 := by
      rw [Complex.mul_conj, u.2]; norm_num
    calc (u.1 * z.1.1) * (starRingEnd ℂ u.1 * starRingEnd ℂ z.1.2)
        = (u.1 * starRingEnd ℂ u.1) * (z.1.1 * starRingEnd ℂ z.1.2) := by ring
      _ = z.1.1 * starRingEnd ℂ z.1.2 := by rw [hu, one_mul]
  apply Subtype.ext; funext i
  fin_cases i
  · change 2 * ((u.1 * z.1.1) * starRingEnd ℂ (u.1 * z.1.2)).re =
      2 * (z.1.1 * starRingEnd ℂ z.1.2).re
    rw [hprod]
  · change 2 * ((u.1 * z.1.1) * starRingEnd ℂ (u.1 * z.1.2)).im =
      2 * (z.1.1 * starRingEnd ℂ z.1.2).im
    rw [hprod]
  · change Complex.normSq (u.1 * z.1.1) - Complex.normSq (u.1 * z.1.2) =
      Complex.normSq z.1.1 - Complex.normSq z.1.2
    rw [Complex.normSq_mul, Complex.normSq_mul, u.2, one_mul, one_mul]

def fiberRatioVal (z w : S3Type) : ℂ :=
  z.1.1 * starRingEnd ℂ w.1.1 + z.1.2 * starRingEnd ℂ w.1.2

lemma hopf_eq_coords {z w : S3Type} (h : hopf z = hopf w) :
    Complex.normSq z.1.1 = Complex.normSq w.1.1 ∧
    Complex.normSq z.1.2 = Complex.normSq w.1.2 ∧
    z.1.1 * starRingEnd ℂ z.1.2 = w.1.1 * starRingEnd ℂ w.1.2 := by
  have h0 : (hopf z).1 0 = (hopf w).1 0 := congrArg (fun p : S2Type => p.1 0) h
  have h1 : (hopf z).1 1 = (hopf w).1 1 := congrArg (fun p : S2Type => p.1 1) h
  have h2 : (hopf z).1 2 = (hopf w).1 2 := congrArg (fun p : S2Type => p.1 2) h
  simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hz := z.2; have hw := w.2
  refine ⟨by linarith, by linarith, Complex.ext (by linarith) (by linarith)⟩

lemma fiberRatioVal_normSq {z w : S3Type} (h : hopf z = hopf w) :
    Complex.normSq (fiberRatioVal z w) = 1 := by
  obtain ⟨hn1, hn2, hcross⟩ := hopf_eq_coords h
  have hcross_conj : starRingEnd ℂ z.1.1 * z.1.2 = starRingEnd ℂ w.1.1 * w.1.2 := by
    have hc := congrArg (starRingEnd ℂ) hcross
    simpa [map_mul, mul_comm] using hc
  have hmul : fiberRatioVal z w * starRingEnd ℂ (fiberRatioVal z w) = 1 := by
    dsimp only [fiberRatioVal]
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hrew : (z.1.1 * starRingEnd ℂ w.1.1 + z.1.2 * starRingEnd ℂ w.1.2) *
        (starRingEnd ℂ z.1.1 * w.1.1 + starRingEnd ℂ z.1.2 * w.1.2) =
        (z.1.1 * starRingEnd ℂ z.1.1) * (w.1.1 * starRingEnd ℂ w.1.1) +
        (z.1.2 * starRingEnd ℂ z.1.2) * (w.1.2 * starRingEnd ℂ w.1.2) +
        (z.1.1 * starRingEnd ℂ z.1.2) * (starRingEnd ℂ w.1.1 * w.1.2) +
        (starRingEnd ℂ z.1.1 * z.1.2) * (w.1.1 * starRingEnd ℂ w.1.2) := by ring
    rw [hrew, ← hcross, ← hcross_conj]
    have hrew2 : (z.1.1 * starRingEnd ℂ z.1.1) * (w.1.1 * starRingEnd ℂ w.1.1) +
        (z.1.2 * starRingEnd ℂ z.1.2) * (w.1.2 * starRingEnd ℂ w.1.2) +
        (z.1.1 * starRingEnd ℂ z.1.2) * (starRingEnd ℂ z.1.1 * z.1.2) +
        (starRingEnd ℂ z.1.1 * z.1.2) * (z.1.1 * starRingEnd ℂ z.1.2) =
        (z.1.1 * starRingEnd ℂ z.1.1) * (w.1.1 * starRingEnd ℂ w.1.1) +
        (z.1.2 * starRingEnd ℂ z.1.2) * (w.1.2 * starRingEnd ℂ w.1.2) +
        2 * (z.1.1 * starRingEnd ℂ z.1.1) * (z.1.2 * starRingEnd ℂ z.1.2) := by ring
    rw [hrew2, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj,
      ← hn1, ← hn2]
    norm_cast
    have hz := z.2
    nlinarith
  have hmc := Complex.mul_conj (fiberRatioVal z w)
  rw [hmul] at hmc
  exact_mod_cast hmc.symm

def fiberRatio (z w : S3Type) (h : hopf z = hopf w) : S1Type :=
  ⟨fiberRatioVal z w, fiberRatioVal_normSq h⟩

lemma s1Act_fiberRatio {z w : S3Type} (h : hopf z = hopf w) :
    s1Act (fiberRatio z w h) w = z := by
  obtain ⟨hn1, hn2, hcross⟩ := hopf_eq_coords h
  have hcross_conj : starRingEnd ℂ z.1.1 * z.1.2 = starRingEnd ℂ w.1.1 * w.1.2 := by
    have hc := congrArg (starRingEnd ℂ) hcross
    simpa [map_mul, mul_comm] using hc
  apply Subtype.ext
  apply Prod.ext
  · change (z.1.1 * starRingEnd ℂ w.1.1 + z.1.2 * starRingEnd ℂ w.1.2) * w.1.1 = z.1.1
    calc (z.1.1 * starRingEnd ℂ w.1.1 + z.1.2 * starRingEnd ℂ w.1.2) * w.1.1
        = z.1.1 * (w.1.1 * starRingEnd ℂ w.1.1) + z.1.2 * (w.1.1 * starRingEnd ℂ w.1.2) := by ring
      _ = z.1.1 * (Complex.normSq z.1.1 : ℂ) + z.1.2 * (z.1.1 * starRingEnd ℂ z.1.2) := by
          rw [Complex.mul_conj, ← hn1, ← hcross]
      _ = z.1.1 * ((Complex.normSq z.1.1 : ℂ) + z.1.2 * starRingEnd ℂ z.1.2) := by ring
      _ = z.1.1 * ((Complex.normSq z.1.1 + Complex.normSq z.1.2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj]; push_cast; rfl
      _ = z.1.1 := by rw [z.2]; simp
  · change (z.1.1 * starRingEnd ℂ w.1.1 + z.1.2 * starRingEnd ℂ w.1.2) * w.1.2 = z.1.2
    calc (z.1.1 * starRingEnd ℂ w.1.1 + z.1.2 * starRingEnd ℂ w.1.2) * w.1.2
        = z.1.1 * (starRingEnd ℂ w.1.1 * w.1.2) + z.1.2 * (w.1.2 * starRingEnd ℂ w.1.2) := by ring
      _ = z.1.1 * (starRingEnd ℂ z.1.1 * z.1.2) + z.1.2 * (Complex.normSq z.1.2 : ℂ) := by
          rw [Complex.mul_conj, ← hn2, ← hcross_conj]
      _ = z.1.2 * (z.1.1 * starRingEnd ℂ z.1.1 + (Complex.normSq z.1.2 : ℂ)) := by ring
      _ = z.1.2 * ((Complex.normSq z.1.1 + Complex.normSq z.1.2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj]; push_cast; rfl
      _ = z.1.2 := by rw [z.2]; simp

lemma fiberRatioVal_self (z : S3Type) : fiberRatioVal z z = 1 := by
  dsimp only [fiberRatioVal]
  rw [Complex.mul_conj, Complex.mul_conj]
  exact_mod_cast z.2

lemma fiberRatioVal_s1Act_left (u : S1Type) (z w : S3Type) :
    fiberRatioVal (s1Act u z) w = u.1 * fiberRatioVal z w := by
  dsimp only [fiberRatioVal, s1Act]; ring

lemma fiberRatioVal_mul {z w v : S3Type} (h1 : hopf z = hopf w) (h2 : hopf w = hopf v) :
    fiberRatioVal z v = fiberRatioVal z w * fiberRatioVal w v := by
  have hz : fiberRatioVal z v = fiberRatioVal (s1Act (fiberRatio z w h1) w) v := by
    rw [s1Act_fiberRatio h1]
  have hw : fiberRatioVal w v = fiberRatioVal (s1Act (fiberRatio w v h2) v) v := by
    rw [s1Act_fiberRatio h2]
  rw [hz, fiberRatioVal_s1Act_left, hw, fiberRatioVal_s1Act_left, fiberRatioVal_self, mul_one]
  rfl

lemma fiberRatioVal_conj (z w : S3Type) :
    fiberRatioVal w z = starRingEnd ℂ (fiberRatioVal z w) := by
  dsimp only [fiberRatioVal]
  rw [map_add, map_mul, map_mul]
  simp [mul_comm]

/-- Continuous section of `hopf` over `{p ∈ S² | p₂ ≠ -1}` (contains the upper hemisphere). -/
def secUpper (p : S2Type) (hp : p.1 2 ≠ -1) : S3Type :=
  ⟨(((Real.sqrt ((1 + p.1 2) / 2) : ℝ) : ℂ),
    ⟨p.1 0 / Real.sqrt (2 * (1 + p.1 2)), -(p.1 1) / Real.sqrt (2 * (1 + p.1 2))⟩), by
    have hp2 := p.2
    have hpos : 0 < 1 + p.1 2 := by
      have : p.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
      have hge : -1 ≤ p.1 2 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (by intro he; apply hp; linarith)
    rw [Complex.normSq_ofReal, Complex.normSq_apply]
    dsimp only
    have hs1 : Real.sqrt ((1 + p.1 2) / 2) * Real.sqrt ((1 + p.1 2) / 2) = (1 + p.1 2) / 2 :=
      Real.mul_self_sqrt (by linarith)
    have hs2 : Real.sqrt (2 * (1 + p.1 2)) ^ 2 = 2 * (1 + p.1 2) :=
      Real.sq_sqrt (by linarith)
    rw [hs1]
    have hden : Real.sqrt (2 * (1 + p.1 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have h2 : p.1 0 / Real.sqrt (2 * (1 + p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 + p.1 2))) +
        -(p.1 1) / Real.sqrt (2 * (1 + p.1 2)) * (-(p.1 1) / Real.sqrt (2 * (1 + p.1 2))) =
        (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 + p.1 2)) := by
      calc p.1 0 / Real.sqrt (2 * (1 + p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 + p.1 2))) +
            -(p.1 1) / Real.sqrt (2 * (1 + p.1 2)) * (-(p.1 1) / Real.sqrt (2 * (1 + p.1 2)))
          = (p.1 0 ^ 2 + p.1 1 ^ 2) / (Real.sqrt (2 * (1 + p.1 2)) ^ 2) := by field_simp
        _ = (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 + p.1 2)) := by rw [hs2]
    rw [h2]
    have hnum : p.1 0 ^ 2 + p.1 1 ^ 2 = (1 - p.1 2) * (1 + p.1 2) := by nlinarith
    rw [hnum]
    have hne : 1 + p.1 2 ≠ 0 := ne_of_gt hpos
    field_simp; ring⟩

lemma hopf_secUpper (p : S2Type) (hp : p.1 2 ≠ -1) : hopf (secUpper p hp) = p := by
  have hp2 := p.2
  have hpos : 0 < 1 + p.1 2 := by
    have : p.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have hge : -1 ≤ p.1 2 := by nlinarith
    exact lt_of_le_of_ne (by linarith) (by intro he; apply hp; linarith)
  have hratio : Real.sqrt ((1 + p.1 2) / 2) / Real.sqrt (2 * (1 + p.1 2)) = 1 / 2 := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (2 * (1 + p.1 2)) = 2 * Real.sqrt ((1 + p.1 2) / 2) := by
      have : 2 * (1 + p.1 2) = 4 * ((1 + p.1 2) / 2) := by ring
      rw [this, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    rw [h2]
    have hs : Real.sqrt ((1 + p.1 2) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp
  have hs1 : Real.sqrt ((1 + p.1 2) / 2) * Real.sqrt ((1 + p.1 2) / 2) = (1 + p.1 2) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hs2 : Real.sqrt (2 * (1 + p.1 2)) ^ 2 = 2 * (1 + p.1 2) :=
    Real.sq_sqrt (by linarith)
  apply Subtype.ext; funext i
  fin_cases i
  · change 2 * (((Real.sqrt ((1 + p.1 2) / 2) : ℝ) : ℂ) *
      starRingEnd ℂ (⟨p.1 0 / Real.sqrt (2 * (1 + p.1 2)),
        -(p.1 1) / Real.sqrt (2 * (1 + p.1 2))⟩ : ℂ)).re = p.1 0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    calc 2 * (Real.sqrt ((1 + p.1 2) / 2) * (p.1 0 / Real.sqrt (2 * (1 + p.1 2))) -
          0 * -(-(p.1 1) / Real.sqrt (2 * (1 + p.1 2))))
        = 2 * p.1 0 * (Real.sqrt ((1 + p.1 2) / 2) / Real.sqrt (2 * (1 + p.1 2))) := by ring
      _ = p.1 0 := by rw [hratio]; ring
  · change 2 * (((Real.sqrt ((1 + p.1 2) / 2) : ℝ) : ℂ) *
      starRingEnd ℂ (⟨p.1 0 / Real.sqrt (2 * (1 + p.1 2)),
        -(p.1 1) / Real.sqrt (2 * (1 + p.1 2))⟩ : ℂ)).im = p.1 1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    calc 2 * (Real.sqrt ((1 + p.1 2) / 2) * -(-(p.1 1) / Real.sqrt (2 * (1 + p.1 2))) +
          0 * (p.1 0 / Real.sqrt (2 * (1 + p.1 2))))
        = 2 * p.1 1 * (Real.sqrt ((1 + p.1 2) / 2) / Real.sqrt (2 * (1 + p.1 2))) := by ring
      _ = p.1 1 := by rw [hratio]; ring
  · change Complex.normSq ((Real.sqrt ((1 + p.1 2) / 2) : ℝ) : ℂ) -
      Complex.normSq (⟨p.1 0 / Real.sqrt (2 * (1 + p.1 2)),
        -(p.1 1) / Real.sqrt (2 * (1 + p.1 2))⟩ : ℂ) = p.1 2
    rw [Complex.normSq_ofReal, Complex.normSq_apply, hs1]
    dsimp only
    have hden : Real.sqrt (2 * (1 + p.1 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have h2 : p.1 0 / Real.sqrt (2 * (1 + p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 + p.1 2))) +
        -(p.1 1) / Real.sqrt (2 * (1 + p.1 2)) * (-(p.1 1) / Real.sqrt (2 * (1 + p.1 2))) =
        (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 + p.1 2)) := by
      calc p.1 0 / Real.sqrt (2 * (1 + p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 + p.1 2))) +
            -(p.1 1) / Real.sqrt (2 * (1 + p.1 2)) * (-(p.1 1) / Real.sqrt (2 * (1 + p.1 2)))
          = (p.1 0 ^ 2 + p.1 1 ^ 2) / (Real.sqrt (2 * (1 + p.1 2)) ^ 2) := by field_simp
        _ = (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 + p.1 2)) := by rw [hs2]
    rw [h2]
    have hnum : p.1 0 ^ 2 + p.1 1 ^ 2 = (1 - p.1 2) * (1 + p.1 2) := by nlinarith
    rw [hnum]
    have hne : 1 + p.1 2 ≠ 0 := ne_of_gt hpos
    field_simp; ring

/-- Continuous section of `hopf` over `{p ∈ S² | p₂ ≠ 1}` (contains the lower hemisphere). -/
def secLower (p : S2Type) (hp : p.1 2 ≠ 1) : S3Type :=
  ⟨(⟨p.1 0 / Real.sqrt (2 * (1 - p.1 2)), p.1 1 / Real.sqrt (2 * (1 - p.1 2))⟩,
    ((Real.sqrt ((1 - p.1 2) / 2) : ℝ) : ℂ)), by
    have hp2 := p.2
    have hpos : 0 < 1 - p.1 2 := by
      have : p.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
      have hle : p.1 2 ≤ 1 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (by intro he; apply hp; linarith)
    rw [Complex.normSq_ofReal, Complex.normSq_apply]
    dsimp only
    have hs1 : Real.sqrt ((1 - p.1 2) / 2) * Real.sqrt ((1 - p.1 2) / 2) = (1 - p.1 2) / 2 :=
      Real.mul_self_sqrt (by linarith)
    have hs2 : Real.sqrt (2 * (1 - p.1 2)) ^ 2 = 2 * (1 - p.1 2) :=
      Real.sq_sqrt (by linarith)
    rw [hs1]
    have hden : Real.sqrt (2 * (1 - p.1 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have h2 : p.1 0 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 - p.1 2))) +
        p.1 1 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 1 / Real.sqrt (2 * (1 - p.1 2))) =
        (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 - p.1 2)) := by
      calc p.1 0 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 - p.1 2))) +
            p.1 1 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 1 / Real.sqrt (2 * (1 - p.1 2)))
          = (p.1 0 ^ 2 + p.1 1 ^ 2) / (Real.sqrt (2 * (1 - p.1 2)) ^ 2) := by field_simp
        _ = (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 - p.1 2)) := by rw [hs2]
    rw [h2]
    have hnum : p.1 0 ^ 2 + p.1 1 ^ 2 = (1 + p.1 2) * (1 - p.1 2) := by nlinarith
    rw [hnum]
    have hne : 1 - p.1 2 ≠ 0 := ne_of_gt hpos
    field_simp; ring⟩

lemma hopf_secLower (p : S2Type) (hp : p.1 2 ≠ 1) : hopf (secLower p hp) = p := by
  have hp2 := p.2
  have hpos : 0 < 1 - p.1 2 := by
    have : p.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have hle : p.1 2 ≤ 1 := by nlinarith
    exact lt_of_le_of_ne (by linarith) (by intro he; apply hp; linarith)
  have hratio : Real.sqrt ((1 - p.1 2) / 2) / Real.sqrt (2 * (1 - p.1 2)) = 1 / 2 := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (2 * (1 - p.1 2)) = 2 * Real.sqrt ((1 - p.1 2) / 2) := by
      have : 2 * (1 - p.1 2) = 4 * ((1 - p.1 2) / 2) := by ring
      rw [this, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    rw [h2]
    have hs : Real.sqrt ((1 - p.1 2) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp
  have hs1 : Real.sqrt ((1 - p.1 2) / 2) * Real.sqrt ((1 - p.1 2) / 2) = (1 - p.1 2) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hs2 : Real.sqrt (2 * (1 - p.1 2)) ^ 2 = 2 * (1 - p.1 2) :=
    Real.sq_sqrt (by linarith)
  apply Subtype.ext; funext i
  fin_cases i
  · change 2 * ((⟨p.1 0 / Real.sqrt (2 * (1 - p.1 2)),
        p.1 1 / Real.sqrt (2 * (1 - p.1 2))⟩ : ℂ) *
      starRingEnd ℂ ((Real.sqrt ((1 - p.1 2) / 2) : ℝ) : ℂ)).re = p.1 0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    calc 2 * (p.1 0 / Real.sqrt (2 * (1 - p.1 2)) * Real.sqrt ((1 - p.1 2) / 2) -
          p.1 1 / Real.sqrt (2 * (1 - p.1 2)) * -0)
        = 2 * p.1 0 * (Real.sqrt ((1 - p.1 2) / 2) / Real.sqrt (2 * (1 - p.1 2))) := by ring
      _ = p.1 0 := by rw [hratio]; ring
  · change 2 * ((⟨p.1 0 / Real.sqrt (2 * (1 - p.1 2)),
        p.1 1 / Real.sqrt (2 * (1 - p.1 2))⟩ : ℂ) *
      starRingEnd ℂ ((Real.sqrt ((1 - p.1 2) / 2) : ℝ) : ℂ)).im = p.1 1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    calc 2 * (p.1 0 / Real.sqrt (2 * (1 - p.1 2)) * -0 +
          p.1 1 / Real.sqrt (2 * (1 - p.1 2)) * Real.sqrt ((1 - p.1 2) / 2))
        = 2 * p.1 1 * (Real.sqrt ((1 - p.1 2) / 2) / Real.sqrt (2 * (1 - p.1 2))) := by ring
      _ = p.1 1 := by rw [hratio]; ring
  · change Complex.normSq (⟨p.1 0 / Real.sqrt (2 * (1 - p.1 2)),
        p.1 1 / Real.sqrt (2 * (1 - p.1 2))⟩ : ℂ) -
      Complex.normSq ((Real.sqrt ((1 - p.1 2) / 2) : ℝ) : ℂ) = p.1 2
    rw [Complex.normSq_ofReal, Complex.normSq_apply, hs1]
    dsimp only
    have hden : Real.sqrt (2 * (1 - p.1 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have h2 : p.1 0 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 - p.1 2))) +
        p.1 1 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 1 / Real.sqrt (2 * (1 - p.1 2))) =
        (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 - p.1 2)) := by
      calc p.1 0 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 0 / Real.sqrt (2 * (1 - p.1 2))) +
            p.1 1 / Real.sqrt (2 * (1 - p.1 2)) * (p.1 1 / Real.sqrt (2 * (1 - p.1 2)))
          = (p.1 0 ^ 2 + p.1 1 ^ 2) / (Real.sqrt (2 * (1 - p.1 2)) ^ 2) := by field_simp
        _ = (p.1 0 ^ 2 + p.1 1 ^ 2) / (2 * (1 - p.1 2)) := by rw [hs2]
    rw [h2]
    have hnum : p.1 0 ^ 2 + p.1 1 ^ 2 = (1 + p.1 2) * (1 - p.1 2) := by nlinarith
    rw [hnum]
    have hne : 1 - p.1 2 ≠ 0 := ne_of_gt hpos
    field_simp; ring

/-- On the equator `p₂ = 0`, `fiberRatio (secLower p) (secUpper p) = p₀ + i p₁`. -/
lemma fiberRatioVal_secLower_secUpper (p : S2Type) (hp0 : p.1 2 = 0)
    (hpL : p.1 2 ≠ 1) (hpU : p.1 2 ≠ -1) :
    fiberRatioVal (secLower p hpL) (secUpper p hpU) = ⟨p.1 0, p.1 1⟩ := by
  have hratio : Real.sqrt ((1 : ℝ) / 2) / Real.sqrt (2 : ℝ) = 1 / 2 := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt (2 : ℝ) = 2 * Real.sqrt ((1 : ℝ) / 2) := by
      rw [show Real.sqrt (2 : ℝ) = Real.sqrt (4 * ((1 : ℝ) / 2)) by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    rw [h2]
    have hs : Real.sqrt ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  apply Complex.ext
  · simp only [fiberRatioVal, secLower, secUpper, hp0, add_zero, sub_zero, mul_one,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    calc p.1 0 / Real.sqrt 2 * Real.sqrt (1 / 2) - p.1 1 / Real.sqrt 2 * -0 +
          (Real.sqrt (1 / 2) * (p.1 0 / Real.sqrt 2) - 0 * -(-(p.1 1) / Real.sqrt 2))
        = 2 * p.1 0 * (Real.sqrt (1 / 2) / Real.sqrt 2) := by ring
      _ = p.1 0 := by rw [hratio]; ring
  · simp only [fiberRatioVal, secLower, secUpper, hp0, add_zero, sub_zero, mul_one,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    calc p.1 0 / Real.sqrt 2 * -0 + p.1 1 / Real.sqrt 2 * Real.sqrt (1 / 2) +
          (Real.sqrt (1 / 2) * -(-(p.1 1) / Real.sqrt 2) + 0 * (p.1 0 / Real.sqrt 2))
        = 2 * p.1 1 * (Real.sqrt (1 / 2) / Real.sqrt 2) := by ring
      _ = p.1 1 := by rw [hratio]; ring

/-- Chart-free Pauli parallel transport `(I + q·σ) z / √(2(1 + hopf(z)·q))`. -/
def hopfTransport (z : S3Type) (q : S2Type) (hq : 0 < 1 + dotS2 (hopf z) q) : S3Type :=
  let w1 : ℂ := ((1 + q.1 2 : ℝ) : ℂ) * z.1.1 + (⟨q.1 0, q.1 1⟩ : ℂ) * z.1.2
  let w2 : ℂ := (⟨q.1 0, -(q.1 1)⟩ : ℂ) * z.1.1 + ((1 - q.1 2 : ℝ) : ℂ) * z.1.2
  let d : ℝ := Real.sqrt (2 * (1 + dotS2 (hopf z) q))
  ⟨(w1 / (d : ℂ), w2 / (d : ℂ)), by
    have hd_sq : d ^ 2 = 2 * (1 + dotS2 (hopf z) q) := Real.sq_sqrt (by linarith)
    have hd_ne : d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hnorm : Complex.normSq w1 + Complex.normSq w2 = 2 * (1 + dotS2 (hopf z) q) := by
      have hz := z.2; have hq2 := q.2
      simp only [w1, w2, dotS2, hopf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      set a1 := z.1.1.re; set b1 := z.1.1.im; set a2 := z.1.2.re; set b2 := z.1.2.im
      set q0 := q.1 0; set q1 := q.1 1; set q2 := q.1 2
      have hpoly :
          ((1 + q2) * a1 - 0 * b1 + (q0 * a2 - q1 * b2)) *
            ((1 + q2) * a1 - 0 * b1 + (q0 * a2 - q1 * b2)) +
          ((1 + q2) * b1 + 0 * a1 + (q0 * b2 + q1 * a2)) *
            ((1 + q2) * b1 + 0 * a1 + (q0 * b2 + q1 * a2)) +
          ((q0 * a1 - -q1 * b1 + ((1 - q2) * a2 - 0 * b2)) *
            (q0 * a1 - -q1 * b1 + ((1 - q2) * a2 - 0 * b2)) +
          (q0 * b1 + -q1 * a1 + ((1 - q2) * b2 + 0 * a2)) *
            (q0 * b1 + -q1 * a1 + ((1 - q2) * b2 + 0 * a2))) =
          (1 + (q0 ^ 2 + q1 ^ 2 + q2 ^ 2)) * (a1 * a1 + b1 * b1 + (a2 * a2 + b2 * b2)) +
          2 * (2 * (a1 * a2 - b1 * -b2) * q0 + 2 * (a1 * -b2 + b1 * a2) * q1 +
            (a1 * a1 + b1 * b1 - (a2 * a2 + b2 * b2)) * q2) := by ring
      rw [hpoly, hq2, hz]; ring
    rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, ← add_div, hnorm]
    have : d * d = d ^ 2 := by ring
    rw [this, hd_sq]
    exact div_self (by linarith)⟩

lemma hopf_hopfTransport (z : S3Type) (q : S2Type) (hq : 0 < 1 + dotS2 (hopf z) q) :
    hopf (hopfTransport z q hq) = q := by
  let w1 : ℂ := ((1 + q.1 2 : ℝ) : ℂ) * z.1.1 + (⟨q.1 0, q.1 1⟩ : ℂ) * z.1.2
  let w2 : ℂ := (⟨q.1 0, -(q.1 1)⟩ : ℂ) * z.1.1 + ((1 - q.1 2 : ℝ) : ℂ) * z.1.2
  let d : ℝ := Real.sqrt (2 * (1 + dotS2 (hopf z) q))
  have hd_sq : d ^ 2 = 2 * (1 + dotS2 (hopf z) q) := Real.sq_sqrt (by linarith)
  have hd_ne : d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have h1p : 1 + dotS2 (hopf z) q ≠ 0 := ne_of_gt hq
  have hz := z.2; have hq2 := q.2
  have hdiv_prod : (w1 / (d : ℂ)) * starRingEnd ℂ (w2 / (d : ℂ)) =
      (w1 * starRingEnd ℂ w2) / ((d ^ 2 : ℝ) : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
    push_cast; ring
  apply Subtype.ext; funext i
  fin_cases i
  · change 2 * ((w1 / (d : ℂ)) * starRingEnd ℂ (w2 / (d : ℂ))).re = q.1 0
    rw [hdiv_prod, Complex.div_ofReal_re, hd_sq]
    have hid : 2 * (w1 * starRingEnd ℂ w2).re = 2 * (1 + dotS2 (hopf z) q) * q.1 0 := by
      simp only [w1, w2, dotS2, hopf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      set a1 := z.1.1.re; set b1 := z.1.1.im; set a2 := z.1.2.re; set b2 := z.1.2.im
      set q0 := q.1 0; set q1 := q.1 1; set q2 := q.1 2
      have hpoly :
          2 * (((1 + q2) * a1 - 0 * b1 + (q0 * a2 - q1 * b2)) *
              (q0 * a1 - -q1 * b1 + ((1 - q2) * a2 - 0 * b2)) -
            ((1 + q2) * b1 + 0 * a1 + (q0 * b2 + q1 * a2)) *
              -(q0 * b1 + -q1 * a1 + ((1 - q2) * b2 + 0 * a2))) =
          2 * (a1 * a1 + b1 * b1 + (a2 * a2 + b2 * b2)) * q0 +
          2 * (2 * (a1 * a2 - b1 * -b2) * q0 + 2 * (a1 * -b2 + b1 * a2) * q1 +
            (a1 * a1 + b1 * b1 - (a2 * a2 + b2 * b2)) * q2) * q0 +
          2 * (a1 * a2 + b1 * b2) * (1 - (q0 ^ 2 + q1 ^ 2 + q2 ^ 2)) := by ring
      rw [hpoly, hz, hq2]; ring
    rw [mul_div_assoc', hid]; field_simp
  · change 2 * ((w1 / (d : ℂ)) * starRingEnd ℂ (w2 / (d : ℂ))).im = q.1 1
    rw [hdiv_prod, Complex.div_ofReal_im, hd_sq]
    have hid : 2 * (w1 * starRingEnd ℂ w2).im = 2 * (1 + dotS2 (hopf z) q) * q.1 1 := by
      simp only [w1, w2, dotS2, hopf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      set a1 := z.1.1.re; set b1 := z.1.1.im; set a2 := z.1.2.re; set b2 := z.1.2.im
      set q0 := q.1 0; set q1 := q.1 1; set q2 := q.1 2
      have hpoly :
          2 * (((1 + q2) * a1 - 0 * b1 + (q0 * a2 - q1 * b2)) *
              -(q0 * b1 + -q1 * a1 + ((1 - q2) * b2 + 0 * a2)) +
            ((1 + q2) * b1 + 0 * a1 + (q0 * b2 + q1 * a2)) *
              (q0 * a1 - -q1 * b1 + ((1 - q2) * a2 - 0 * b2))) =
          2 * (a1 * a1 + b1 * b1 + (a2 * a2 + b2 * b2)) * q1 +
          2 * (2 * (a1 * a2 - b1 * -b2) * q0 + 2 * (a1 * -b2 + b1 * a2) * q1 +
            (a1 * a1 + b1 * b1 - (a2 * a2 + b2 * b2)) * q2) * q1 +
          2 * (b1 * a2 - a1 * b2) * (1 - (q0 ^ 2 + q1 ^ 2 + q2 ^ 2)) := by ring
      rw [hpoly, hz, hq2]; ring
    rw [mul_div_assoc', hid]; field_simp
  · change Complex.normSq (w1 / (d : ℂ)) - Complex.normSq (w2 / (d : ℂ)) = q.1 2
    rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, ← sub_div]
    have hid : Complex.normSq w1 - Complex.normSq w2 = 2 * (1 + dotS2 (hopf z) q) * q.1 2 := by
      simp only [w1, w2, dotS2, hopf, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      set a1 := z.1.1.re; set b1 := z.1.1.im; set a2 := z.1.2.re; set b2 := z.1.2.im
      set q0 := q.1 0; set q1 := q.1 1; set q2 := q.1 2
      have hpoly :
          (((1 + q2) * a1 - 0 * b1 + (q0 * a2 - q1 * b2)) *
            ((1 + q2) * a1 - 0 * b1 + (q0 * a2 - q1 * b2)) +
          ((1 + q2) * b1 + 0 * a1 + (q0 * b2 + q1 * a2)) *
            ((1 + q2) * b1 + 0 * a1 + (q0 * b2 + q1 * a2))) -
          ((q0 * a1 - -q1 * b1 + ((1 - q2) * a2 - 0 * b2)) *
            (q0 * a1 - -q1 * b1 + ((1 - q2) * a2 - 0 * b2)) +
          (q0 * b1 + -q1 * a1 + ((1 - q2) * b2 + 0 * a2)) *
            (q0 * b1 + -q1 * a1 + ((1 - q2) * b2 + 0 * a2))) =
          2 * (a1 * a1 + b1 * b1 + (a2 * a2 + b2 * b2)) * q2 +
          (1 - (q0 ^ 2 + q1 ^ 2 + q2 ^ 2)) * (a1 * a1 + b1 * b1 - (a2 * a2 + b2 * b2)) +
          2 * (2 * (a1 * a2 - b1 * -b2) * q0 + 2 * (a1 * -b2 + b1 * a2) * q1 +
            (a1 * a1 + b1 * b1 - (a2 * a2 + b2 * b2)) * q2) * q2 := by ring
      rw [hpoly, hz, hq2]; ring
    have : d * d = d ^ 2 := by ring
    rw [hid, this, hd_sq]; field_simp

lemma continuous_hopfTransport {X : Type*} [TopologicalSpace X]
    (g : X → S3Type) (q : X → S2Type) (hg : Continuous g) (hq : Continuous q)
    (hpos : ∀ x, 0 < 1 + dotS2 (hopf (g x)) (q x)) :
    Continuous (fun x => hopfTransport (g x) (q x) (hpos x)) := by
  have hg1 : Continuous (fun x => (g x).1.1) := continuous_fst.comp (continuous_subtype_val.comp hg)
  have hg2 : Continuous (fun x => (g x).1.2) := continuous_snd.comp (continuous_subtype_val.comp hg)
  have hq_i : ∀ i : Fin 3, Continuous (fun x => (q x).1 i) := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp hq)
  have hhopf : Continuous (fun x => hopf (g x)) := by
    apply Continuous.subtype_mk; rw [continuous_pi_iff]; intro i
    have hprod : Continuous (fun x => (g x).1.1 * starRingEnd ℂ (g x).1.2) :=
      hg1.mul (Complex.continuous_conj.comp hg2)
    fin_cases i
    · dsimp [hopf]; exact continuous_const.mul (Complex.continuous_re.comp hprod)
    · dsimp [hopf]; exact continuous_const.mul (Complex.continuous_im.comp hprod)
    · dsimp [hopf]
      exact (Complex.continuous_normSq.comp hg1).sub (Complex.continuous_normSq.comp hg2)
  have hdot : Continuous (fun x => dotS2 (hopf (g x)) (q x)) := by
    have hh_i : ∀ i : Fin 3, Continuous (fun x => (hopf (g x)).1 i) := fun i =>
      (continuous_apply i).comp (continuous_subtype_val.comp hhopf)
    exact (((hh_i 0).mul (hq_i 0)).add ((hh_i 1).mul (hq_i 1))).add ((hh_i 2).mul (hq_i 2))
  have hd : Continuous (fun x => ((Real.sqrt (2 * (1 + dotS2 (hopf (g x)) (q x))) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add hdot)))
  have hd_ne : ∀ x, ((Real.sqrt (2 * (1 + dotS2 (hopf (g x)) (q x))) : ℝ) : ℂ) ≠ 0 := fun x => by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by linarith [hpos x]))
  have hmk : ∀ {f g : X → ℝ}, Continuous f → Continuous g →
      Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
    intro f g hf hg
    have heq : (fun x => (⟨f x, g x⟩ : ℂ)) =
        fun x => ((f x : ℝ) : ℂ) + ((g x : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [heq]
    exact (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  have hw1 : Continuous (fun x =>
      ((1 + (q x).1 2 : ℝ) : ℂ) * (g x).1.1 + (⟨(q x).1 0, (q x).1 1⟩ : ℂ) * (g x).1.2) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add (hq_i 2))).mul hg1).add
      ((hmk (hq_i 0) (hq_i 1)).mul hg2)
  have hw2 : Continuous (fun x =>
      (⟨(q x).1 0, -((q x).1 1)⟩ : ℂ) * (g x).1.1 + ((1 - (q x).1 2 : ℝ) : ℂ) * (g x).1.2) :=
    ((hmk (hq_i 0) (hq_i 1).neg).mul hg1).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub (hq_i 2))).mul hg2)
  apply Continuous.subtype_mk
  exact (hw1.div hd hd_ne).prodMk (hw2.div hd hd_ne)

/-- `StdSimplex k` is compact (closed and bounded in `Fin (k + 1) → ℝ`). -/
lemma stdSimplex_isCompact (k : ℕ) :
    IsCompact {t : Fin (k + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
  have hclosed : IsClosed {t : Fin (k + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    have hset : {t : Fin (k + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} =
        (⋂ i : Fin (k + 1), {t : Fin (k + 1) → ℝ | (0 : ℝ) ≤ t i}) ∩
        {t : Fin (k + 1) → ℝ | ∑ i, t i = 1} := by
      ext t; simp
    rw [hset]
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hbdd : Bornology.IsBounded {t : Fin (k + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (k + 1) → ℝ)]
    refine ⟨1, fun t ⟨h0, hs⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    have hle : t i ≤ 1 := by
      have h1 : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 i)]
    exact hle
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

instance instCompactSpaceStdSimplex (k : ℕ) : CompactSpace (StdSimplex k) :=
  isCompact_iff_compactSpace.mp (stdSimplex_isCompact k)

/-- Radial contraction `(t, s) ↦ (1 - s) • vtx k 0 + s • t` on `StdSimplex k`. -/
def simplexContraction (k : ℕ) (t : StdSimplex k) (s : Set.Icc (0 : ℝ) 1) : StdSimplex k :=
  ⟨fun i => (1 - s.1) * (vtx k 0).1 i + s.1 * t.1 i,
   ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) ((vtx k 0).2.1 i))
      (mul_nonneg s.2.1 (t.2.1 i)),
    by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (vtx k 0).2.2, t.2.2]
      ring⟩⟩

lemma continuous_simplexContraction (k : ℕ) :
    Continuous (fun p : StdSimplex k × Set.Icc (0 : ℝ) 1 => simplexContraction k p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro i
  have hs : Continuous (fun p : StdSimplex k × Set.Icc (0 : ℝ) 1 => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous (fun p : StdSimplex k × Set.Icc (0 : ℝ) 1 => p.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  exact ((continuous_const.sub hs).mul continuous_const).add (hs.mul ht)

lemma dotS2_pos_of_dist_lt {p q : S2Type} (h : dist p q < 1 / 2) :
    0 < 1 + dotS2 p q := by
  have hi : ∀ i : Fin 3, |p.1 i - q.1 i| < 1 / 2 := fun i => by
    have hle : |p.1 i - q.1 i| ≤ dist p q := by
      change |p.1 i - q.1 i| ≤ dist p.1 q.1
      simpa [Real.dist_eq] using dist_le_pi_dist p.1 q.1 i
    linarith
  have hsq : ∀ i : Fin 3, (p.1 i - q.1 i) ^ 2 < 1 / 4 := fun i => by
    have h1 := hi i
    have h2 := abs_lt.mp h1
    nlinarith
  have hp := p.2; have hq := q.2
  have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
  dsimp [dotS2]
  nlinarith

/-- Point-by-point lift `L0 : S² → S³` (`secUpper` off the south pole, else `secLower`). -/
def L0 (p : S2Type) : S3Type :=
  if h : p.1 2 ≠ -1 then secUpper p h
  else secLower p (by push Not at h; linarith)

lemma hopf_L0 (p : S2Type) : hopf (L0 p) = p := by
  dsimp only [L0]
  split_ifs with h
  · exact hopf_secUpper p h
  · exact hopf_secLower p (by push Not at h; linarith)

/-- Every continuous map `f : Δ^k → S²` lifts continuously along `hopf : S³ → S²`. -/
lemma exists_hopf_lift (k : ℕ) (f : SingSimplex S2Type k) :
    ∃ g : C(StdSimplex k, S3Type), ∀ t, hopf (g t) = f t := by
  let H : StdSimplex k × Set.Icc (0 : ℝ) 1 → S2Type :=
    fun p => f (simplexContraction k p.1 p.2)
  have hH : Continuous H := f.continuous.comp (continuous_simplexContraction k)
  have hU : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous hH
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuous_iff.mp hU (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let sVal : ℕ → Set.Icc (0 : ℝ) 1 := fun m =>
    ⟨min ((m : ℝ) / ((N : ℝ) + 1)) 1,
     ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩⟩
  have hs_step : ∀ m : ℕ, dist (sVal m) (sVal (m + 1)) < δ := fun m => by
    change |min ((m : ℝ) / ((N : ℝ) + 1)) 1 - min (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1| < δ
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hle : min ((m : ℝ) / ((N : ℝ) + 1)) 1 ≤ min (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 := by
      refine min_le_min ?_ le_rfl
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hdiff : min (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 - min ((m : ℝ) / ((N : ℝ) + 1)) 1 ≤
        1 / ((N : ℝ) + 1) := by
      have h1 : (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - ((m : ℝ) / ((N : ℝ) + 1)) =
          1 / ((N : ℝ) + 1) := by push_cast; rw [← sub_div]; ring
      by_cases hm : (m : ℝ) / ((N : ℝ) + 1) ≤ 1
      · rw [min_eq_left hm]
        have := min_le_left (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1
        linarith
      · have hm1 : 1 ≤ (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) := by
          push_cast; have := div_le_div_of_nonneg_right (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
            (le_of_lt hpos); linarith
        rw [min_eq_right (le_of_lt (not_le.mp hm)), min_eq_right hm1, sub_self]
        positivity
    linarith
  have hdot : ∀ (m : ℕ) (t : StdSimplex k),
      0 < 1 + dotS2 (H (t, sVal m)) (H (t, sVal (m + 1))) := fun m t => by
    apply dotS2_pos_of_dist_lt
    apply hδ_bound
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hs_step m
  have hH0 : ∀ t : StdSimplex k, H (t, sVal 0) = f (vtx k 0) := fun t => by
    dsimp only [H]
    have h0 : (sVal 0).1 = 0 := by simp [sVal]
    congr 1; apply Subtype.ext; funext i
    change (1 - (sVal 0).1) * (vtx k 0).1 i + (sVal 0).1 * t.1 i = (vtx k 0).1 i
    rw [h0]; ring
  have hH1 : ∀ t : StdSimplex k, H (t, sVal (N + 1)) = f t := fun t => by
    dsimp only [H]
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (sVal (N + 1)).1 = 1 := by
      dsimp only [sVal]
      have hdiv : (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = 1 := by push_cast; exact div_self hpos
      rw [hdiv, min_self]
    congr 1; apply Subtype.ext; funext i
    change (1 - (sVal (N + 1)).1) * (vtx k 0).1 i + (sVal (N + 1)).1 * t.1 i = t.1 i
    rw [h1]; ring
  let rec liftStep : (m : ℕ) →
      {g : StdSimplex k → S3Type // Continuous g ∧ ∀ t, hopf (g t) = H (t, sVal m)}
    | 0 => ⟨fun _ => L0 (f (vtx k 0)), continuous_const, fun t => by rw [hopf_L0, hH0 t]⟩
    | m + 1 =>
      let prev := liftStep m
      ⟨fun t => hopfTransport (prev.1 t) (H (t, sVal (m + 1)))
          (by rw [prev.2.2 t]; exact hdot m t),
       continuous_hopfTransport prev.1 (fun t => H (t, sVal (m + 1))) prev.2.1
         (hH.comp (continuous_id.prodMk continuous_const))
         (fun t => by rw [prev.2.2 t]; exact hdot m t),
       fun t => hopf_hopfTransport _ _ _⟩
  let gN := liftStep (N + 1)
  exact ⟨⟨gN.1, gN.2.1⟩, fun t => (gN.2.2 t).trans (hH1 t)⟩

/-- Normalized circle covering map `θ ↦ exp(2π i θ)`. -/
def exp2pi (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)

lemma exp2pi_normSq (θ : ℝ) : Complex.normSq (exp2pi θ) = 1 := by
  rw [exp2pi, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma exp2pi_zero : exp2pi 0 = 1 := by
  simp [exp2pi]

lemma exp2pi_add (a b : ℝ) : exp2pi (a + b) = exp2pi a * exp2pi b := by
  dsimp only [exp2pi]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp2pi_neg (θ : ℝ) : exp2pi (-θ) = starRingEnd ℂ (exp2pi θ) := by
  have h1 : exp2pi θ * starRingEnd ℂ (exp2pi θ) = 1 := by
    rw [Complex.mul_conj, exp2pi_normSq]; norm_num
  have h2 : exp2pi (-θ) * exp2pi θ = 1 := by
    rw [← exp2pi_add, neg_add_cancel, exp2pi_zero]
  calc exp2pi (-θ) = exp2pi (-θ) * (exp2pi θ * starRingEnd ℂ (exp2pi θ)) := by rw [h1, mul_one]
    _ = (exp2pi (-θ) * exp2pi θ) * starRingEnd ℂ (exp2pi θ) := by ring
    _ = starRingEnd ℂ (exp2pi θ) := by rw [h2, one_mul]

lemma exp2pi_sub (a b : ℝ) : exp2pi (a - b) = exp2pi a * starRingEnd ℂ (exp2pi b) := by
  rw [sub_eq_add_neg, exp2pi_add, exp2pi_neg]

lemma exp2pi_eq_cos_sin (θ : ℝ) :
    exp2pi θ = (⟨Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)⟩ : ℂ) := by
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * θ)
  · exact Complex.exp_ofReal_mul_I_im (2 * Real.pi * θ)

lemma exp2pi_eq_one_iff (θ : ℝ) : exp2pi θ = 1 ↔ ∃ n : ℤ, θ = (n : ℝ) := by
  rw [exp2pi, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at him
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    refine ⟨n, ?_⟩
    have hmul : 2 * Real.pi * θ = 2 * Real.pi * (n : ℝ) := by linarith
    exact mul_left_cancel₀ hpi hmul
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

lemma exp2pi_eq_iff (a b : ℝ) : exp2pi a = exp2pi b ↔ ∃ n : ℤ, a - b = (n : ℝ) := by
  rw [← exp2pi_eq_one_iff, exp2pi_sub]
  constructor
  · intro h
    rw [h, Complex.mul_conj, exp2pi_normSq]; norm_num
  · intro h
    have hb : starRingEnd ℂ (exp2pi b) * exp2pi b = 1 := by
      rw [mul_comm, Complex.mul_conj, exp2pi_normSq]; norm_num
    calc exp2pi a = exp2pi a * (starRingEnd ℂ (exp2pi b) * exp2pi b) := by rw [hb, mul_one]
      _ = (exp2pi a * starRingEnd ℂ (exp2pi b)) * exp2pi b := by ring
      _ = exp2pi b := by rw [h, one_mul]

lemma exp2pi_arg_div (u : S1Type) : exp2pi (Complex.arg u.1 / (2 * Real.pi)) = u.1 := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hnorm : ‖u.1‖ = 1 := by
    have hsq : ‖u.1‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, u.2]
    nlinarith [norm_nonneg u.1]
  have h := Complex.norm_mul_exp_arg_mul_I u.1
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  dsimp only [exp2pi]
  rw [mul_div_cancel₀ _ hpi]
  exact h

/-- Continuous lifting of maps `Δ^k → S¹` along `exp2pi : ℝ → S¹`. -/
lemma exists_s1_lift (k : ℕ) (u : C(StdSimplex k, S1Type)) :
    ∃ φ : StdSimplex k → ℝ, Continuous φ ∧ ∀ t, exp2pi (φ t) = (u t).1 := by
  let H : StdSimplex k × Set.Icc (0 : ℝ) 1 → S1Type :=
    fun p => u (simplexContraction k p.1 p.2)
  have hH : Continuous H := u.continuous.comp (continuous_simplexContraction k)
  have hU : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous hH
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuous_iff.mp hU 1 (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let sVal : ℕ → Set.Icc (0 : ℝ) 1 := fun m =>
    ⟨min ((m : ℝ) / ((N : ℝ) + 1)) 1,
     ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩⟩
  have hs_step : ∀ m : ℕ, dist (sVal m) (sVal (m + 1)) < δ := fun m => by
    change |min ((m : ℝ) / ((N : ℝ) + 1)) 1 - min (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1| < δ
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hle : min ((m : ℝ) / ((N : ℝ) + 1)) 1 ≤ min (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 := by
      refine min_le_min ?_ le_rfl
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hdiff : min (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 - min ((m : ℝ) / ((N : ℝ) + 1)) 1 ≤
        1 / ((N : ℝ) + 1) := by
      have h1 : (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - ((m : ℝ) / ((N : ℝ) + 1)) =
          1 / ((N : ℝ) + 1) := by push_cast; rw [← sub_div]; ring
      by_cases hm : (m : ℝ) / ((N : ℝ) + 1) ≤ 1
      · rw [min_eq_left hm]
        have := min_le_left (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1
        linarith
      · have hm1 : 1 ≤ (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) := by
          push_cast; have := div_le_div_of_nonneg_right (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
            (le_of_lt hpos); linarith
        rw [min_eq_right (le_of_lt (not_le.mp hm)), min_eq_right hm1, sub_self]
        positivity
    linarith
  have hre : ∀ (m : ℕ) (t : StdSimplex k),
      0 < ((H (t, sVal (m + 1))).1 * starRingEnd ℂ (H (t, sVal m)).1).re := fun m t => by
    have hd : dist (H (t, sVal m)).1 (H (t, sVal (m + 1))).1 < 1 := by
      change dist (H (t, sVal m)) (H (t, sVal (m + 1))) < 1
      apply hδ_bound
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hs_step m
    have hns : Complex.normSq ((H (t, sVal m)).1 - (H (t, sVal (m + 1))).1) < 1 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm]
      nlinarith [dist_nonneg (x := (H (t, sVal m)).1) (y := (H (t, sVal (m + 1))).1)]
    have hz1 := (H (t, sVal m)).2
    have hz2 := (H (t, sVal (m + 1))).2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at hns hz1 hz2 ⊢
    nlinarith
  have hH0 : ∀ t : StdSimplex k, H (t, sVal 0) = u (vtx k 0) := fun t => by
    dsimp only [H]
    have h0 : (sVal 0).1 = 0 := by simp [sVal]
    congr 1; apply Subtype.ext; funext i
    change (1 - (sVal 0).1) * (vtx k 0).1 i + (sVal 0).1 * t.1 i = (vtx k 0).1 i
    rw [h0]; ring
  have hH1 : ∀ t : StdSimplex k, H (t, sVal (N + 1)) = u t := fun t => by
    dsimp only [H]
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (sVal (N + 1)).1 = 1 := by
      dsimp only [sVal]
      have hdiv : (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = 1 := by push_cast; exact div_self hpos
      rw [hdiv, min_self]
    congr 1; apply Subtype.ext; funext i
    change (1 - (sVal (N + 1)).1) * (vtx k 0).1 i + (sVal (N + 1)).1 * t.1 i = t.1 i
    rw [h1]; ring
  let rec liftStep : (m : ℕ) →
      {φ : StdSimplex k → ℝ // Continuous φ ∧ ∀ t, exp2pi (φ t) = (H (t, sVal m)).1}
    | 0 => ⟨fun _ => Complex.arg (u (vtx k 0)).1 / (2 * Real.pi), continuous_const,
            fun t => by rw [exp2pi_arg_div, hH0 t]⟩
    | m + 1 =>
      let prev := liftStep m
      let w : StdSimplex k → ℂ :=
        fun t => (H (t, sVal (m + 1))).1 * starRingEnd ℂ (exp2pi (prev.1 t))
      have hw_eq : ∀ t, w t = (H (t, sVal (m + 1))).1 * starRingEnd ℂ (H (t, sVal m)).1 :=
        fun t => by dsimp only [w]; rw [prev.2.2 t]
      have hw_cont : Continuous w := by
        have h1 : Continuous (fun t => (H (t, sVal (m + 1))).1) :=
          continuous_subtype_val.comp (hH.comp (continuous_id.prodMk continuous_const))
        have h2 : Continuous (fun t => exp2pi (prev.1 t)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul prev.2.1)).mul continuous_const)
        exact h1.mul (Complex.continuous_conj.comp h2)
      have harg_cont : Continuous (fun t => Complex.arg (w t)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hre_t : 0 < (w t).re := by rw [hw_eq t]; exact hre m t
        exact (Complex.continuousAt_arg (Or.inl hre_t)).comp hw_cont.continuousAt
      ⟨fun t => prev.1 t + Complex.arg (w t) / (2 * Real.pi),
       prev.2.1.add (harg_cont.div_const _),
       fun t => by
         have hw_ns : Complex.normSq (w t) = 1 := by
           rw [hw_eq t, Complex.normSq_mul, Complex.normSq_conj, (H (t, sVal (m + 1))).2,
             (H (t, sVal m)).2, mul_one]
         rw [exp2pi_add, exp2pi_arg_div ⟨w t, hw_ns⟩]
         dsimp only [w]
         have h1 : exp2pi (prev.1 t) * starRingEnd ℂ (exp2pi (prev.1 t)) = 1 := by
           rw [Complex.mul_conj, exp2pi_normSq]; norm_num
         calc exp2pi (prev.1 t) * ((H (t, sVal (m + 1))).1 * starRingEnd ℂ (exp2pi (prev.1 t)))
             = (H (t, sVal (m + 1))).1 *
                 (exp2pi (prev.1 t) * starRingEnd ℂ (exp2pi (prev.1 t))) := by ring
           _ = (H (t, sVal (m + 1))).1 := by rw [h1, mul_one]⟩
  let φN := liftStep (N + 1)
  exact ⟨φN.1, φN.2.1, fun t => (φN.2.2 t).trans (congrArg Subtype.val (hH1 t))⟩

/-- Two continuous lifts of the same map `Δ^k → S¹` differ by a constant integer (via IVT). -/
lemma s1_lift_diff_const (k : ℕ) {φ₁ φ₂ : StdSimplex k → ℝ}
    (h1 : Continuous φ₁) (h2 : Continuous φ₂) (heq : ∀ t, exp2pi (φ₁ t) = exp2pi (φ₂ t)) :
    ∀ t : StdSimplex k, φ₁ t - φ₂ t = φ₁ (vtx k 0) - φ₂ (vtx k 0) := by
  intro t
  have hint : ∀ x : StdSimplex k, ∃ n : ℤ, φ₁ x - φ₂ x = (n : ℝ) :=
    fun x => (exp2pi_eq_iff (φ₁ x) (φ₂ x)).mp (heq x)
  obtain ⟨m, hm⟩ := hint (vtx k 0)
  obtain ⟨n, hn⟩ := hint t
  by_contra hne
  have hmn : m ≠ n := fun h => hne (by rw [hn, hm, h])
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 :=
    fun s => ⟨max 0 (min s 1), ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩
  have hclamp : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let f : ℝ → ℝ := fun s => (φ₁ - φ₂) (simplexContraction k t (clamp s))
  have hf_cont : Continuous f :=
    (h1.sub h2).comp ((continuous_simplexContraction k).comp (continuous_const.prodMk hclamp))
  have hf0 : f 0 = (m : ℝ) := by
    have hs : simplexContraction k t (clamp 0) = vtx k 0 := by
      apply Subtype.ext; funext i; simp [simplexContraction, clamp]
    change φ₁ (simplexContraction k t (clamp 0)) - φ₂ (simplexContraction k t (clamp 0)) = (m : ℝ)
    rw [hs, hm]
  have hf1 : f 1 = (n : ℝ) := by
    have hs : simplexContraction k t (clamp 1) = t := by
      apply Subtype.ext; funext i; simp [simplexContraction, clamp]
    change φ₁ (simplexContraction k t (clamp 1)) - φ₂ (simplexContraction k t (clamp 1)) = (n : ℝ)
    rw [hs, hn]
  have hhalf : ∃ s ∈ Set.Icc (0 : ℝ) 1, f s = ((min m n : ℤ) : ℝ) + 1 / 2 := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hmin : min m n = m := min_eq_left (le_of_lt hlt)
      rw [hmin]
      have hmem : (m : ℝ) + 1 / 2 ∈ Set.Icc (f 0) (f 1) := by
        rw [hf0, hf1]
        have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        exact ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
    · have hmin : min m n = n := min_eq_right (le_of_lt hgt)
      rw [hmin]
      have hmem : (n : ℝ) + 1 / 2 ∈ Set.Icc (f 1) (f 0) := by
        rw [hf0, hf1]
        have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        exact ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
  rcases hhalf with ⟨s, _, hs⟩
  obtain ⟨r, hr⟩ := hint (simplexContraction k t (clamp s))
  change φ₁ (simplexContraction k t (clamp s)) - φ₂ (simplexContraction k t (clamp s)) = _ at hs
  rw [hr] at hs
  have h2 : (2 * r : ℤ) = 2 * min m n + 1 := by
    have : ((2 * r : ℤ) : ℝ) = ((2 * min m n + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_one, hs]
      ring
    exact_mod_cast this
  omega

/-- Net winding-angle change `φ(1) - φ(0)` of a continuous map `u : Δ¹ → S¹`. -/
def angleDelta (u : C(StdSimplex 1, S1Type)) : ℝ :=
  let φ := (exists_s1_lift 1 u).choose
  φ (vtx 1 1) - φ (vtx 1 0)

lemma angleDelta_eq_of_lift (u : C(StdSimplex 1, S1Type)) {ψ : StdSimplex 1 → ℝ}
    (hψ : Continuous ψ) (hlift : ∀ t, exp2pi (ψ t) = (u t).1) :
    angleDelta u = ψ (vtx 1 1) - ψ (vtx 1 0) := by
  have hspec := (exists_s1_lift 1 u).choose_spec
  have hconst := s1_lift_diff_const 1 hspec.1 hψ
    (fun t => (hspec.2 t).trans (hlift t).symm) (vtx 1 1)
  dsimp only [angleDelta]
  linarith

def s1Mul (u v : C(StdSimplex 1, S1Type)) : C(StdSimplex 1, S1Type) :=
  ⟨fun t => ⟨(u t).1 * (v t).1, by rw [Complex.normSq_mul, (u t).2, (v t).2, mul_one]⟩,
   ((continuous_subtype_val.comp u.continuous).mul
     (continuous_subtype_val.comp v.continuous)).subtype_mk _⟩

def s1Conj (u : C(StdSimplex 1, S1Type)) : C(StdSimplex 1, S1Type) :=
  ⟨fun t => ⟨starRingEnd ℂ (u t).1, by rw [Complex.normSq_conj, (u t).2]⟩,
   (Complex.continuous_conj.comp (continuous_subtype_val.comp u.continuous)).subtype_mk _⟩

lemma angleDelta_mul (u v : C(StdSimplex 1, S1Type)) :
    angleDelta (s1Mul u v) = angleDelta u + angleDelta v := by
  obtain ⟨φu, hφu, hlu⟩ := exists_s1_lift 1 u
  obtain ⟨φv, hφv, hlv⟩ := exists_s1_lift 1 v
  rw [angleDelta_eq_of_lift u hφu hlu, angleDelta_eq_of_lift v hφv hlv]
  rw [angleDelta_eq_of_lift (s1Mul u v) (hφu.add hφv)
    (fun t => by rw [Pi.add_apply, exp2pi_add, hlu t, hlv t]; rfl)]
  dsimp only [Pi.add_apply]
  ring

lemma angleDelta_conj (u : C(StdSimplex 1, S1Type)) :
    angleDelta (s1Conj u) = -angleDelta u := by
  obtain ⟨φu, hφu, hlu⟩ := exists_s1_lift 1 u
  rw [angleDelta_eq_of_lift u hφu hlu]
  rw [angleDelta_eq_of_lift (s1Conj u) hφu.neg
    (fun t => by rw [Pi.neg_apply, exp2pi_neg, hlu t]; rfl)]
  dsimp only [Pi.neg_apply]
  ring

lemma exp2pi_angleDelta (u : C(StdSimplex 1, S1Type)) :
    exp2pi (angleDelta u) = (u (vtx 1 1)).1 * starRingEnd ℂ (u (vtx 1 0)).1 := by
  obtain ⟨φ, hφ, hl⟩ := exists_s1_lift 1 u
  rw [angleDelta_eq_of_lift u hφ hl, exp2pi_sub, hl, hl]

lemma faceMap1_vtx (j : Fin 3) (i : Fin 2) :
    faceMap 1 j (vtx 1 i) = vtx 2 (j.succAbove i) := by
  apply Subtype.ext; funext r
  rw [faceMap1_val, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> fin_cases i <;> fin_cases r <;> simp [Fin.succAbove, vtx]

lemma angleDelta_boundary_of_simplex2 (u : C(StdSimplex 2, S1Type)) :
    angleDelta (u.comp (faceMap 1 0)) - angleDelta (u.comp (faceMap 1 1)) +
      angleDelta (u.comp (faceMap 1 2)) = 0 := by
  obtain ⟨Φ, hΦ, hl⟩ := exists_s1_lift 2 u
  have hj : ∀ j : Fin 3,
      angleDelta (u.comp (faceMap 1 j)) =
        Φ (vtx 2 (j.succAbove 1)) - Φ (vtx 2 (j.succAbove 0)) := fun j => by
    rw [angleDelta_eq_of_lift (u.comp (faceMap 1 j)) (hΦ.comp (faceMap 1 j).continuous)
      (fun t => hl (faceMap 1 j t))]
    rw [Function.comp_apply, Function.comp_apply, faceMap1_vtx, faceMap1_vtx]
  rw [hj 0, hj 1, hj 2]
  have h00 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have h01 : (0 : Fin 3).succAbove 1 = 2 := by decide
  have h10 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 3).succAbove 1 = 2 := by decide
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  rw [h00, h01, h10, h11, h20, h21]
  ring

/-- Endpoint-pinned lift `L1 γ : Δ¹ → S³` agreeing with `L0` at both vertices. -/
def L1 (γ : SingSimplex S2Type 1) : C(StdSimplex 1, S3Type) :=
  let h0 := (exists_hopf_lift 1 γ).choose
  have hh0 : ∀ t, hopf (h0 t) = γ t := (exists_hopf_lift 1 γ).choose_spec
  let u0 : S1Type :=
    fiberRatio (L0 (γ (vtx 1 0))) (h0 (vtx 1 0)) ((hopf_L0 _).trans (hh0 _).symm)
  let h1 : StdSimplex 1 → S3Type := fun t => s1Act u0 (h0 t)
  have hh1 : ∀ t, hopf (h1 t) = γ t := fun t => (hopf_s1Act u0 (h0 t)).trans (hh0 t)
  let u1 : S1Type :=
    fiberRatio (L0 (γ (vtx 1 1))) (h1 (vtx 1 1)) ((hopf_L0 _).trans (hh1 _).symm)
  let θ1 : ℝ := Complex.arg u1.1 / (2 * Real.pi)
  ⟨fun t => s1Act ⟨exp2pi (t.1 1 * θ1), exp2pi_normSq _⟩ (h1 t), by
    have hc_h01 : Continuous (fun t => (h0 t).1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp h0.continuous)
    have hc_h02 : Continuous (fun t => (h0 t).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp h0.continuous)
    have hc_e : Continuous (fun t : StdSimplex 1 => exp2pi (t.1 1 * θ1)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul
            (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).mul
              continuous_const))).mul
          continuous_const)
    apply Continuous.subtype_mk
    exact (hc_e.mul (continuous_const.mul hc_h01)).prodMk
      (hc_e.mul (continuous_const.mul hc_h02))⟩

lemma hopf_L1 (γ : SingSimplex S2Type 1) (t : StdSimplex 1) : hopf (L1 γ t) = γ t := by
  change hopf (s1Act _ (s1Act _ ((exists_hopf_lift 1 γ).choose t))) = γ t
  rw [hopf_s1Act, hopf_s1Act]
  exact (exists_hopf_lift 1 γ).choose_spec t

lemma L1_vtx0 (γ : SingSimplex S2Type 1) : L1 γ (vtx 1 0) = L0 (γ (vtx 1 0)) := by
  let h0 := (exists_hopf_lift 1 γ).choose
  have hh0 : ∀ t, hopf (h0 t) = γ t := (exists_hopf_lift 1 γ).choose_spec
  let u0 : S1Type :=
    fiberRatio (L0 (γ (vtx 1 0))) (h0 (vtx 1 0)) ((hopf_L0 _).trans (hh0 _).symm)
  let h1 : StdSimplex 1 → S3Type := fun t => s1Act u0 (h0 t)
  have hh1 : ∀ t, hopf (h1 t) = γ t := fun t => (hopf_s1Act u0 (h0 t)).trans (hh0 t)
  let u1 : S1Type :=
    fiberRatio (L0 (γ (vtx 1 1))) (h1 (vtx 1 1)) ((hopf_L0 _).trans (hh1 _).symm)
  let θ1 : ℝ := Complex.arg u1.1 / (2 * Real.pi)
  change s1Act ⟨exp2pi ((vtx 1 0).1 1 * θ1), exp2pi_normSq _⟩ (h1 (vtx 1 0)) = L0 (γ (vtx 1 0))
  have hv : (vtx 1 0).1 1 = 0 := by simp [vtx]
  have he : (⟨exp2pi ((vtx 1 0).1 1 * θ1), exp2pi_normSq _⟩ : S1Type) = ⟨1, by simp⟩ := by
    apply Subtype.ext; dsimp only; rw [hv, zero_mul, exp2pi_zero]
  rw [he]
  have h1_act : s1Act ⟨1, by simp⟩ (h1 (vtx 1 0)) = h1 (vtx 1 0) := by
    apply Subtype.ext; apply Prod.ext <;> simp [s1Act]
  rw [h1_act]
  exact s1Act_fiberRatio _

lemma L1_vtx1 (γ : SingSimplex S2Type 1) : L1 γ (vtx 1 1) = L0 (γ (vtx 1 1)) := by
  let h0 := (exists_hopf_lift 1 γ).choose
  have hh0 : ∀ t, hopf (h0 t) = γ t := (exists_hopf_lift 1 γ).choose_spec
  let u0 : S1Type :=
    fiberRatio (L0 (γ (vtx 1 0))) (h0 (vtx 1 0)) ((hopf_L0 _).trans (hh0 _).symm)
  let h1 : StdSimplex 1 → S3Type := fun t => s1Act u0 (h0 t)
  have hh1 : ∀ t, hopf (h1 t) = γ t := fun t => (hopf_s1Act u0 (h0 t)).trans (hh0 t)
  let u1 : S1Type :=
    fiberRatio (L0 (γ (vtx 1 1))) (h1 (vtx 1 1)) ((hopf_L0 _).trans (hh1 _).symm)
  let θ1 : ℝ := Complex.arg u1.1 / (2 * Real.pi)
  change s1Act ⟨exp2pi ((vtx 1 1).1 1 * θ1), exp2pi_normSq _⟩ (h1 (vtx 1 1)) = L0 (γ (vtx 1 1))
  have hv : (vtx 1 1).1 1 = 1 := by simp [vtx]
  have he : (⟨exp2pi ((vtx 1 1).1 1 * θ1), exp2pi_normSq _⟩ : S1Type) = u1 := by
    apply Subtype.ext; dsimp only; rw [hv, one_mul]; exact exp2pi_arg_div u1
  rw [he]
  exact s1Act_fiberRatio _

/-- Continuous `S¹`-valued ratio along the `j`-th edge of a lifted 2-simplex `g`. -/
def edgeRatio (τ : SingSimplex S2Type 2) (g : C(StdSimplex 2, S3Type))
    (hg : ∀ t, hopf (g t) = τ t) (j : Fin 3) : C(StdSimplex 1, S1Type) :=
  ⟨fun t => fiberRatio (L1 (τ.comp (faceMap 1 j)) t) (g (faceMap 1 j t))
      ((hopf_L1 _ t).trans (hg _).symm), by
    have hc1 : Continuous (fun t => (L1 (τ.comp (faceMap 1 j)) t).1) :=
      continuous_subtype_val.comp (L1 (τ.comp (faceMap 1 j))).continuous
    have hc2 : Continuous (fun t => (g (faceMap 1 j t)).1) :=
      continuous_subtype_val.comp (g.continuous.comp (faceMap 1 j).continuous)
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp hc1).mul
        (Complex.continuous_conj.comp (continuous_fst.comp hc2))).add
      ((continuous_snd.comp hc1).mul
        (Complex.continuous_conj.comp (continuous_snd.comp hc2)))⟩

/-- Real-valued Hopf obstruction `hopfReal τ g` of a 2-simplex `τ` and lift `g`. -/
def hopfReal (τ : SingSimplex S2Type 2) (g : C(StdSimplex 2, S3Type))
    (hg : ∀ t, hopf (g t) = τ t) : ℝ :=
  angleDelta (edgeRatio τ g hg 0) - angleDelta (edgeRatio τ g hg 1) +
    angleDelta (edgeRatio τ g hg 2)

lemma hopfReal_independent (τ : SingSimplex S2Type 2)
    (g₁ g₂ : C(StdSimplex 2, S3Type)) (hg₁ : ∀ t, hopf (g₁ t) = τ t)
    (hg₂ : ∀ t, hopf (g₂ t) = τ t) :
    hopfReal τ g₁ hg₁ = hopfReal τ g₂ hg₂ := by
  let v : C(StdSimplex 2, S1Type) :=
    ⟨fun t => fiberRatio (g₁ t) (g₂ t) ((hg₁ t).trans (hg₂ t).symm), by
      have hc1 := continuous_subtype_val.comp g₁.continuous
      have hc2 := continuous_subtype_val.comp g₂.continuous
      apply Continuous.subtype_mk
      exact ((continuous_fst.comp hc1).mul
          (Complex.continuous_conj.comp (continuous_fst.comp hc2))).add
        ((continuous_snd.comp hc1).mul
          (Complex.continuous_conj.comp (continuous_snd.comp hc2)))⟩
  have hmul : ∀ j : Fin 3,
      edgeRatio τ g₂ hg₂ j = s1Mul (edgeRatio τ g₁ hg₁ j) (v.comp (faceMap 1 j)) := by
    intro j
    apply ContinuousMap.ext; intro t; apply Subtype.ext
    exact fiberRatioVal_mul ((hopf_L1 _ t).trans (hg₁ _).symm) ((hg₁ _).trans (hg₂ _).symm)
  dsimp only [hopfReal]
  rw [hmul 0, hmul 1, hmul 2, angleDelta_mul, angleDelta_mul, angleDelta_mul]
  have hbd := angleDelta_boundary_of_simplex2 v
  linarith

lemma hopfReal_is_int (τ : SingSimplex S2Type 2) (g : C(StdSimplex 2, S3Type))
    (hg : ∀ t, hopf (g t) = τ t) :
    ∃ m : ℤ, hopfReal τ g hg = (m : ℝ) := by
  rw [← exp2pi_eq_one_iff]
  dsimp only [hopfReal]
  rw [exp2pi_add, exp2pi_sub, exp2pi_angleDelta, exp2pi_angleDelta, exp2pi_angleDelta]
  have hv : ∀ (j : Fin 3) (i : Fin 2),
      (edgeRatio τ g hg j (vtx 1 i)).1 =
        fiberRatioVal (L0 (τ (vtx 2 (j.succAbove i)))) (g (vtx 2 (j.succAbove i))) := by
    intro j i
    dsimp only [edgeRatio, ContinuousMap.coe_mk, fiberRatio]
    rw [faceMap1_vtx]
    fin_cases i
    · change fiberRatioVal (L1 (τ.comp (faceMap 1 j)) (vtx 1 0)) _ = _
      rw [L1_vtx0]; simp [ContinuousMap.comp_apply, faceMap1_vtx]
    · change fiberRatioVal (L1 (τ.comp (faceMap 1 j)) (vtx 1 1)) _ = _
      rw [L1_vtx1]; simp [ContinuousMap.comp_apply, faceMap1_vtx]
  rw [hv 0 1, hv 0 0, hv 1 1, hv 1 0, hv 2 1, hv 2 0]
  have h00 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have h01 : (0 : Fin 3).succAbove 1 = 2 := by decide
  have h10 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 3).succAbove 1 = 2 := by decide
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  rw [h00, h01, h10, h11, h20, h21]
  set r0 := fiberRatioVal (L0 (τ (vtx 2 0))) (g (vtx 2 0))
  set r1 := fiberRatioVal (L0 (τ (vtx 2 1))) (g (vtx 2 1))
  set r2 := fiberRatioVal (L0 (τ (vtx 2 2))) (g (vtx 2 2))
  have hr0 : r0 * starRingEnd ℂ r0 = 1 := by
    rw [Complex.mul_conj, fiberRatioVal_normSq ((hopf_L0 _).trans (hg _).symm)]; norm_num
  have hr1 : r1 * starRingEnd ℂ r1 = 1 := by
    rw [Complex.mul_conj, fiberRatioVal_normSq ((hopf_L0 _).trans (hg _).symm)]; norm_num
  have hr2 : r2 * starRingEnd ℂ r2 = 1 := by
    rw [Complex.mul_conj, fiberRatioVal_normSq ((hopf_L0 _).trans (hg _).symm)]; norm_num
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  calc r2 * starRingEnd ℂ r1 * (starRingEnd ℂ r2 * r0) * (r1 * starRingEnd ℂ r0)
      = (r0 * starRingEnd ℂ r0) * (r1 * starRingEnd ℂ r1) * (r2 * starRingEnd ℂ r2) := by ring
    _ = 1 := by rw [hr0, hr1, hr2]; ring

/-- The Hopf 2-cocycle `c₁ ∈ C²(S²; ℤ)` representing the generator of `H²(S²; ℤ) ≅ ℤ`. -/
def hopfCocycle (τ : SingSimplex S2Type 2) : ℤ :=
  (hopfReal_is_int τ (exists_hopf_lift 2 τ).choose (exists_hopf_lift 2 τ).choose_spec).choose

lemma hopfCocycle_cast_eq (τ : SingSimplex S2Type 2) (g : C(StdSimplex 2, S3Type))
    (hg : ∀ t, hopf (g t) = τ t) :
    ((hopfCocycle τ : ℤ) : ℝ) = hopfReal τ g hg := by
  have h1 := (hopfReal_is_int τ (exists_hopf_lift 2 τ).choose
    (exists_hopf_lift 2 τ).choose_spec).choose_spec
  exact h1.symm.trans (hopfReal_independent τ _ g _ hg)

lemma cochainDiffNat_hopfCocycle : cochainDiffNat 2 hopfCocycle = 0 := by
  funext ρ
  change ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * hopfCocycle (ρ.comp (faceMap 2 i)) = 0
  rw [Fin.sum_univ_four]
  norm_num
  apply Int.cast_injective (α := ℝ)
  push_cast
  obtain ⟨g, hg⟩ := exists_hopf_lift 3 ρ
  have hgi : ∀ i : Fin 4, ∀ t : StdSimplex 2, hopf (g.comp (faceMap 2 i) t) =
      (ρ.comp (faceMap 2 i)) t := fun i t => hg (faceMap 2 i t)
  rw [hopfCocycle_cast_eq _ (g.comp (faceMap 2 0)) (hgi 0),
    hopfCocycle_cast_eq _ (g.comp (faceMap 2 1)) (hgi 1),
    hopfCocycle_cast_eq _ (g.comp (faceMap 2 2)) (hgi 2),
    hopfCocycle_cast_eq _ (g.comp (faceMap 2 3)) (hgi 3)]
  dsimp only [hopfReal]
  have hed : ∀ {i₁ i₂ : Fin 4} {j₁ j₂ : Fin 3},
      (faceMap 2 i₁).comp (faceMap 1 j₁) = (faceMap 2 i₂).comp (faceMap 1 j₂) →
      edgeRatio (ρ.comp (faceMap 2 i₁)) (g.comp (faceMap 2 i₁)) (hgi i₁) j₁ =
      edgeRatio (ρ.comp (faceMap 2 i₂)) (g.comp (faceMap 2 i₂)) (hgi i₂) j₂ := by
    intro i₁ i₂ j₁ j₂ hcomp
    have hρ : (ρ.comp (faceMap 2 i₁)).comp (faceMap 1 j₁) =
        (ρ.comp (faceMap 2 i₂)).comp (faceMap 1 j₂) := by
      apply ContinuousMap.ext; intro t
      exact congrArg (fun φ : C(StdSimplex 1, StdSimplex 3) => ρ (φ t)) hcomp
    apply ContinuousMap.ext; intro t; apply Subtype.ext
    dsimp only [edgeRatio, ContinuousMap.coe_mk, fiberRatio, ContinuousMap.comp_apply]
    have hg_t : g (faceMap 2 i₁ (faceMap 1 j₁ t)) = g (faceMap 2 i₂ (faceMap 1 j₂ t)) :=
      congrArg (fun φ : C(StdSimplex 1, StdSimplex 3) => g (φ t)) hcomp
    rw [hρ, hg_t]
  have h10 : (faceMap 2 1).comp (faceMap 1 0) = (faceMap 2 0).comp (faceMap 1 0) :=
    Part2.faceMap_comp_le (k := 1) (i := 0) (j := 0) (by decide)
  have h20 : (faceMap 2 2).comp (faceMap 1 0) = (faceMap 2 0).comp (faceMap 1 1) :=
    Part2.faceMap_comp_le (k := 1) (i := 0) (j := 1) (by decide)
  have h30 : (faceMap 2 3).comp (faceMap 1 0) = (faceMap 2 0).comp (faceMap 1 2) :=
    Part2.faceMap_comp_le (k := 1) (i := 0) (j := 2) (by decide)
  have h21 : (faceMap 2 2).comp (faceMap 1 1) = (faceMap 2 1).comp (faceMap 1 1) :=
    Part2.faceMap_comp_le (k := 1) (i := 1) (j := 1) (by decide)
  have h31 : (faceMap 2 3).comp (faceMap 1 1) = (faceMap 2 1).comp (faceMap 1 2) :=
    Part2.faceMap_comp_le (k := 1) (i := 1) (j := 2) (by decide)
  have h32 : (faceMap 2 3).comp (faceMap 1 2) = (faceMap 2 2).comp (faceMap 1 2) :=
    Part2.faceMap_comp_le (k := 1) (i := 2) (j := 2) (by decide)
  rw [hed h10, hed h20, hed h30, hed h21, hed h31, hed h32]
  ring

lemma continuous_secUpper_comp {X : Type*} [TopologicalSpace X]
    (f : X → S2Type) (hf : Continuous f) (h : ∀ x, (f x).1 2 ≠ -1) :
    Continuous (fun x => secUpper (f x) (h x)) := by
  have hf_i : ∀ i : Fin 3, Continuous (fun x => (f x).1 i) := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp hf)
  have hpos : ∀ x, 0 < 1 + (f x).1 2 := fun x => by
    have hx := (f x).2
    have : (f x).1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((f x).1 0), sq_nonneg ((f x).1 1)]
    exact lt_of_le_of_ne (by nlinarith) (by intro he; exact h x (by linarith))
  have hd : Continuous (fun x => Real.sqrt (2 * (1 + (f x).1 2))) :=
    Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add (hf_i 2)))
  have hd_ne : ∀ x, Real.sqrt (2 * (1 + (f x).1 2)) ≠ 0 := fun x =>
    ne_of_gt (Real.sqrt_pos.mpr (by linarith [hpos x]))
  have h1 : Continuous (fun x => ((Real.sqrt ((1 + (f x).1 2) / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_const.add (hf_i 2)).div_const 2))
  have h2 : Continuous (fun x =>
      (⟨(f x).1 0 / Real.sqrt (2 * (1 + (f x).1 2)),
        -((f x).1 1) / Real.sqrt (2 * (1 + (f x).1 2))⟩ : ℂ)) := by
    have heq : (fun x =>
        (⟨(f x).1 0 / Real.sqrt (2 * (1 + (f x).1 2)),
          -((f x).1 1) / Real.sqrt (2 * (1 + (f x).1 2))⟩ : ℂ)) =
        fun x => (((f x).1 0 / Real.sqrt (2 * (1 + (f x).1 2)) : ℝ) : ℂ) +
          (((-((f x).1 1) / Real.sqrt (2 * (1 + (f x).1 2))) : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [heq]
    exact (Complex.continuous_ofReal.comp ((hf_i 0).div hd hd_ne)).add
      ((Complex.continuous_ofReal.comp ((hf_i 1).neg.div hd hd_ne)).mul continuous_const)
  exact (h1.prodMk h2).subtype_mk _

lemma continuous_secLower_comp {X : Type*} [TopologicalSpace X]
    (f : X → S2Type) (hf : Continuous f) (h : ∀ x, (f x).1 2 ≠ 1) :
    Continuous (fun x => secLower (f x) (h x)) := by
  have hf_i : ∀ i : Fin 3, Continuous (fun x => (f x).1 i) := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp hf)
  have hpos : ∀ x, 0 < 1 - (f x).1 2 := fun x => by
    have hx := (f x).2
    have : (f x).1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((f x).1 0), sq_nonneg ((f x).1 1)]
    exact lt_of_le_of_ne (by nlinarith) (by intro he; exact h x (by linarith))
  have hd : Continuous (fun x => Real.sqrt (2 * (1 - (f x).1 2))) :=
    Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub (hf_i 2)))
  have hd_ne : ∀ x, Real.sqrt (2 * (1 - (f x).1 2)) ≠ 0 := fun x =>
    ne_of_gt (Real.sqrt_pos.mpr (by linarith [hpos x]))
  have h2 : Continuous (fun x => ((Real.sqrt ((1 - (f x).1 2) / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_const.sub (hf_i 2)).div_const 2))
  have h1 : Continuous (fun x =>
      (⟨(f x).1 0 / Real.sqrt (2 * (1 - (f x).1 2)),
        (f x).1 1 / Real.sqrt (2 * (1 - (f x).1 2))⟩ : ℂ)) := by
    have heq : (fun x =>
        (⟨(f x).1 0 / Real.sqrt (2 * (1 - (f x).1 2)),
          (f x).1 1 / Real.sqrt (2 * (1 - (f x).1 2))⟩ : ℂ)) =
        fun x => (((f x).1 0 / Real.sqrt (2 * (1 - (f x).1 2)) : ℝ) : ℂ) +
          (((f x).1 1 / Real.sqrt (2 * (1 - (f x).1 2)) : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [heq]
    exact (Complex.continuous_ofReal.comp ((hf_i 0).div hd hd_ne)).add
      ((Complex.continuous_ofReal.comp ((hf_i 1).div hd hd_ne)).mul continuous_const)
  exact (h1.prodMk h2).subtype_mk _

lemma sphTri_upper_z_nonneg (u v : S2Type) (hu2 : u.1 2 = 0) (hv2 : v.1 2 = 0)
    {huv : dotS2 u v = 0} {hv : dotS2 v e2 = 0} {hu : dotS2 e2 u = 0} (t : StdSimplex 2) :
    0 ≤ (sphTri u v e2 huv hv hu t).1 2 := by
  change 0 ≤ (t.1 0 * u.1 2 + t.1 1 * v.1 2 + t.1 2 * e2.1 2) /
    Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2 + t.1 2 ^ 2)
  rw [hu2, hv2]
  have he2 : e2.1 2 = 1 := by simp [e2]
  rw [he2]
  exact div_nonneg (by linarith [t.2.1 2]) (Real.sqrt_nonneg _)

/-- Helper to evaluate `angleDelta` on an equatorial arc via `± arccos`. -/
lemma angleDelta_equator_nonneg (γ : SingSimplex S2Type 1)
    (hz : ∀ t, (γ t).1 2 = 0) (hy : ∀ t, 0 ≤ (γ t).1 1)
    (u : C(StdSimplex 1, S1Type)) (hu : ∀ t, (u t).1 = ⟨(γ t).1 0, (γ t).1 1⟩) :
    angleDelta u =
      (Real.arccos ((γ (vtx 1 1)).1 0) - Real.arccos ((γ (vtx 1 0)).1 0)) / (2 * Real.pi) := by
  let ψ : StdSimplex 1 → ℝ := fun t => Real.arccos ((γ t).1 0) / (2 * Real.pi)
  have hψ : Continuous ψ :=
    (Real.continuous_arccos.comp
      ((continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp γ.continuous))).div_const _
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hlift : ∀ t, exp2pi (ψ t) = (u t).1 := fun t => by
    rw [hu t, exp2pi_eq_cos_sin]
    dsimp only [ψ]
    rw [mul_div_cancel₀ _ hpi]
    have hp := (γ t).2
    rw [hz t] at hp
    have h01 : -1 ≤ (γ t).1 0 ∧ (γ t).1 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ((γ t).1 1)]
    have hsin : Real.sin (Real.arccos ((γ t).1 0)) = (γ t).1 1 := by
      rw [Real.sin_arccos]
      have h1 : 1 - (γ t).1 0 ^ 2 = (γ t).1 1 ^ 2 := by nlinarith
      rw [h1, Real.sqrt_sq (hy t)]
    apply Complex.ext
    · exact Real.cos_arccos h01.1 h01.2
    · exact hsin
  rw [angleDelta_eq_of_lift u hψ hlift]
  dsimp only [ψ]; ring

lemma angleDelta_equator_nonpos (γ : SingSimplex S2Type 1)
    (hz : ∀ t, (γ t).1 2 = 0) (hy : ∀ t, (γ t).1 1 ≤ 0)
    (u : C(StdSimplex 1, S1Type)) (hu : ∀ t, (u t).1 = ⟨(γ t).1 0, (γ t).1 1⟩) :
    angleDelta u =
      (Real.arccos ((γ (vtx 1 0)).1 0) - Real.arccos ((γ (vtx 1 1)).1 0)) / (2 * Real.pi) := by
  let ψ : StdSimplex 1 → ℝ := fun t => -(Real.arccos ((γ t).1 0)) / (2 * Real.pi)
  have hψ : Continuous ψ :=
    ((Real.continuous_arccos.comp
      ((continuous_apply (0 : Fin 3)).comp
        (continuous_subtype_val.comp γ.continuous))).neg).div_const _
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hlift : ∀ t, exp2pi (ψ t) = (u t).1 := fun t => by
    rw [hu t, exp2pi_eq_cos_sin]
    dsimp only [ψ]
    rw [mul_div_cancel₀ _ hpi, Real.cos_neg, Real.sin_neg]
    have hp := (γ t).2
    rw [hz t] at hp
    have h01 : -1 ≤ (γ t).1 0 ∧ (γ t).1 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ((γ t).1 1)]
    have hsin : -Real.sin (Real.arccos ((γ t).1 0)) = (γ t).1 1 := by
      rw [Real.sin_arccos]
      have h1 : 1 - (γ t).1 0 ^ 2 = (-(γ t).1 1) ^ 2 := by nlinarith
      rw [h1, Real.sqrt_sq (neg_nonneg.mpr (hy t))]
      ring
    apply Complex.ext
    · exact Real.cos_arccos h01.1 h01.2
    · exact hsin
  rw [angleDelta_eq_of_lift u hψ hlift]
  dsimp only [ψ]; ring

/-- Edge winding contribution using `secUpper` or `secLower` (no dependent proof argument). -/
def edgeDeltaSecUpper (γ : SingSimplex S2Type 1) : ℝ :=
  @dite ℝ (∀ t, (γ t).1 2 ≠ -1) (Classical.propDecidable _) (fun h =>
    angleDelta ⟨fun t => fiberRatio (L1 γ t) (secUpper (γ t) (h t))
        ((hopf_L1 γ t).trans (hopf_secUpper _ _).symm), by
      have hc1 := continuous_subtype_val.comp (L1 γ).continuous
      have hc2 := continuous_subtype_val.comp (continuous_secUpper_comp γ γ.continuous h)
      apply Continuous.subtype_mk
      exact ((continuous_fst.comp hc1).mul
          (Complex.continuous_conj.comp (continuous_fst.comp hc2))).add
        ((continuous_snd.comp hc1).mul
          (Complex.continuous_conj.comp (continuous_snd.comp hc2)))⟩)
    (fun _ => 0)

def edgeDeltaSecLower (γ : SingSimplex S2Type 1) : ℝ :=
  @dite ℝ (∀ t, (γ t).1 2 ≠ 1) (Classical.propDecidable _) (fun h =>
    angleDelta ⟨fun t => fiberRatio (L1 γ t) (secLower (γ t) (h t))
        ((hopf_L1 γ t).trans (hopf_secLower _ _).symm), by
      have hc1 := continuous_subtype_val.comp (L1 γ).continuous
      have hc2 := continuous_subtype_val.comp (continuous_secLower_comp γ γ.continuous h)
      apply Continuous.subtype_mk
      exact ((continuous_fst.comp hc1).mul
          (Complex.continuous_conj.comp (continuous_fst.comp hc2))).add
        ((continuous_snd.comp hc1).mul
          (Complex.continuous_conj.comp (continuous_snd.comp hc2)))⟩)
    (fun _ => 0)

lemma edgeDeltaSecUpper_sub_Lower (γ : SingSimplex S2Type 1) (hz : ∀ t, (γ t).1 2 = 0) :
    edgeDeltaSecUpper γ - edgeDeltaSecLower γ =
      angleDelta ⟨fun t => ⟨⟨(γ t).1 0, (γ t).1 1⟩, by
          have hp := (γ t).2; rw [hz t] at hp
          simp only [Complex.normSq_apply]; nlinarith⟩, by
        have hc0 := (continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp γ.continuous)
        have hc1 := (continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp γ.continuous)
        have heq : (fun t => (⟨(γ t).1 0, (γ t).1 1⟩ : ℂ)) =
            fun t => (((γ t).1 0 : ℝ) : ℂ) + (((γ t).1 1 : ℝ) : ℂ) * Complex.I := by
          funext t
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, add_zero, zero_add, sub_zero]
        apply Continuous.subtype_mk
        rw [heq]
        exact (Complex.continuous_ofReal.comp hc0).add
          ((Complex.continuous_ofReal.comp hc1).mul continuous_const)⟩ := by
  have hU : ∀ t, (γ t).1 2 ≠ -1 := fun t => by rw [hz t]; norm_num
  have hL : ∀ t, (γ t).1 2 ≠ 1 := fun t => by rw [hz t]; norm_num
  simp only [edgeDeltaSecUpper, edgeDeltaSecLower, dif_pos hU, dif_pos hL]
  rw [sub_eq_add_neg, ← angleDelta_conj, ← angleDelta_mul]
  congr 1
  apply ContinuousMap.ext; intro t; apply Subtype.ext
  dsimp only [s1Mul, s1Conj, ContinuousMap.coe_mk, fiberRatio]
  rw [← fiberRatioVal_conj, mul_comm,
    ← fiberRatioVal_mul ((hopf_secLower _ _).trans (hopf_L1 γ t).symm)
      ((hopf_L1 γ t).trans (hopf_secUpper _ _).symm)]
  exact fiberRatioVal_secLower_secUpper (γ t) (hz t) (hL t) (hU t)

lemma hopfCocycle_eq_secUpper (τ : SingSimplex S2Type 2) (h : ∀ t, (τ t).1 2 ≠ -1) :
    ((hopfCocycle τ : ℤ) : ℝ) =
      edgeDeltaSecUpper (τ.comp (faceMap 1 0)) -
      edgeDeltaSecUpper (τ.comp (faceMap 1 1)) +
      edgeDeltaSecUpper (τ.comp (faceMap 1 2)) := by
  let g : C(StdSimplex 2, S3Type) :=
    ⟨fun t => secUpper (τ t) (h t), continuous_secUpper_comp τ τ.continuous h⟩
  have h0 : ∀ t, ((τ.comp (faceMap 1 0)) t).1 2 ≠ -1 := fun t => h (faceMap 1 0 t)
  have h1 : ∀ t, ((τ.comp (faceMap 1 1)) t).1 2 ≠ -1 := fun t => h (faceMap 1 1 t)
  have h2 : ∀ t, ((τ.comp (faceMap 1 2)) t).1 2 ≠ -1 := fun t => h (faceMap 1 2 t)
  simp only [edgeDeltaSecUpper, dif_pos h0, dif_pos h1, dif_pos h2]
  exact hopfCocycle_cast_eq τ g (fun t => hopf_secUpper (τ t) (h t))

lemma hopfCocycle_eq_secLower (τ : SingSimplex S2Type 2) (h : ∀ t, (τ t).1 2 ≠ 1) :
    ((hopfCocycle τ : ℤ) : ℝ) =
      edgeDeltaSecLower (τ.comp (faceMap 1 0)) -
      edgeDeltaSecLower (τ.comp (faceMap 1 1)) +
      edgeDeltaSecLower (τ.comp (faceMap 1 2)) := by
  let g : C(StdSimplex 2, S3Type) :=
    ⟨fun t => secLower (τ t) (h t), continuous_secLower_comp τ τ.continuous h⟩
  have h0 : ∀ t, ((τ.comp (faceMap 1 0)) t).1 2 ≠ 1 := fun t => h (faceMap 1 0 t)
  have h1 : ∀ t, ((τ.comp (faceMap 1 1)) t).1 2 ≠ 1 := fun t => h (faceMap 1 1 t)
  have h2 : ∀ t, ((τ.comp (faceMap 1 2)) t).1 2 ≠ 1 := fun t => h (faceMap 1 2 t)
  simp only [edgeDeltaSecLower, dif_pos h0, dif_pos h1, dif_pos h2]
  exact hopfCocycle_cast_eq τ g (fun t => hopf_secLower (τ t) (h t))

lemma oct_edge_cancel (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : ℝ) :
    (c1 - c2 + a1) - (c3 - c2 + a2) - (c1 - c4 + a3) + (c3 - c4 + a4) +
    ((d1 - d2 + b2) - (d3 - d2 + b1) - (d1 - d4 + b4) + (d3 - d4 + b3)) =
    (a1 - b1) - (a2 - b2) - (a3 - b3) + (a4 - b4) := by ring

lemma sphEdge_equator_z (u v : S2Type) (hu : u.1 2 = 0) (hv : v.1 2 = 0) (huv : dotS2 u v = 0)
    (t : StdSimplex 1) : (sphEdge u v huv t).1 2 = 0 := by
  change (t.1 0 * u.1 2 + t.1 1 * v.1 2) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2) = 0
  rw [hu, hv]; ring

lemma sphEdge_v0 (u v : S2Type) (huv : dotS2 u v = 0) : sphEdge u v huv (vtx 1 0) = u := by
  apply Subtype.ext; funext i; simp [sphEdge, vtx]

lemma sphEdge_v1 (u v : S2Type) (huv : dotS2 u v = 0) : sphEdge u v huv (vtx 1 1) = v := by
  apply Subtype.ext; funext i; simp [sphEdge, vtx]

lemma edgeDelta_equator_eval_nonneg (u v : S2Type) (hu2 : u.1 2 = 0) (hv2 : v.1 2 = 0)
    (huv : dotS2 u v = 0) (hu1 : 0 ≤ u.1 1) (hv1 : 0 ≤ v.1 1) :
    edgeDeltaSecUpper (sphEdge u v huv) - edgeDeltaSecLower (sphEdge u v huv) =
      (Real.arccos (v.1 0) - Real.arccos (u.1 0)) / (2 * Real.pi) := by
  have hz : ∀ t, (sphEdge u v huv t).1 2 = 0 := sphEdge_equator_z u v hu2 hv2 huv
  have hy : ∀ t, 0 ≤ (sphEdge u v huv t).1 1 := fun t => by
    change 0 ≤ (t.1 0 * u.1 1 + t.1 1 * v.1 1) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2)
    exact div_nonneg (add_nonneg (mul_nonneg (t.2.1 0) hu1) (mul_nonneg (t.2.1 1) hv1))
      (Real.sqrt_nonneg _)
  rw [edgeDeltaSecUpper_sub_Lower _ hz, angleDelta_equator_nonneg _ hz hy _ (fun _ => rfl),
    sphEdge_v0, sphEdge_v1]

lemma edgeDelta_equator_eval_nonpos (u v : S2Type) (hu2 : u.1 2 = 0) (hv2 : v.1 2 = 0)
    (huv : dotS2 u v = 0) (hu1 : u.1 1 ≤ 0) (hv1 : v.1 1 ≤ 0) :
    edgeDeltaSecUpper (sphEdge u v huv) - edgeDeltaSecLower (sphEdge u v huv) =
      (Real.arccos (u.1 0) - Real.arccos (v.1 0)) / (2 * Real.pi) := by
  have hz : ∀ t, (sphEdge u v huv t).1 2 = 0 := sphEdge_equator_z u v hu2 hv2 huv
  have hy : ∀ t, (sphEdge u v huv t).1 1 ≤ 0 := fun t => by
    change (t.1 0 * u.1 1 + t.1 1 * v.1 1) / Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2) ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (t.2.1 0) hu1)
        (mul_nonpos_of_nonneg_of_nonpos (t.2.1 1) hv1))
      (Real.sqrt_nonneg _)
  rw [edgeDeltaSecUpper_sub_Lower _ hz, angleDelta_equator_nonpos _ hz hy _ (fun _ => rfl),
    sphEdge_v0, sphEdge_v1]

lemma evalZ_hopfCocycle : evalZ hopfCocycle = 1 := by
  apply Int.cast_injective (α := ℝ)
  dsimp only [evalZ, evalW]
  push_cast
  have hU1_ge : ∀ t, 0 ≤ (octT1 t).1 2 := fun t =>
    sphTri_upper_z_nonneg e0 e1 (by simp [e0]) (by simp [e1]) t
  have hU2_ge : ∀ t, 0 ≤ (octT2 t).1 2 := fun t =>
    sphTri_upper_z_nonneg e0 (negS2 e1) (by simp [e0]) (by simp [e1, negS2]) t
  have hU3_ge : ∀ t, 0 ≤ (octT3 t).1 2 := fun t =>
    sphTri_upper_z_nonneg (negS2 e0) e1 (by simp [e0, negS2]) (by simp [e1]) t
  have hU4_ge : ∀ t, 0 ≤ (octT4 t).1 2 := fun t =>
    sphTri_upper_z_nonneg (negS2 e0) (negS2 e1) (by simp [e0, negS2]) (by simp [e1, negS2]) t
  have hU1 : ∀ t, (octT1 t).1 2 ≠ -1 := fun t => by linarith [hU1_ge t]
  have hU2 : ∀ t, (octT2 t).1 2 ≠ -1 := fun t => by linarith [hU2_ge t]
  have hU3 : ∀ t, (octT3 t).1 2 ≠ -1 := fun t => by linarith [hU3_ge t]
  have hU4 : ∀ t, (octT4 t).1 2 ≠ -1 := fun t => by linarith [hU4_ge t]
  have hL_rot : ∀ (τ : SingSimplex S2Type 2), (∀ t, 0 ≤ (τ t).1 2) →
      ∀ t, (((homeoToCont rotX).comp τ) t).1 2 ≠ 1 := fun τ hτ t => by
    change -((τ t).1 2) ≠ 1
    linarith [hτ t]
  have hL1 : ∀ t, (((homeoToCont rotX).comp octT1) t).1 2 ≠ 1 := hL_rot octT1 hU1_ge
  have hL2 : ∀ t, (((homeoToCont rotX).comp octT2) t).1 2 ≠ 1 := hL_rot octT2 hU2_ge
  have hL3 : ∀ t, (((homeoToCont rotX).comp octT3) t).1 2 ≠ 1 := hL_rot octT3 hU3_ge
  have hL4 : ∀ t, (((homeoToCont rotX).comp octT4) t).1 2 ≠ 1 := hL_rot octT4 hU4_ge
  rw [hopfCocycle_eq_secUpper octT1 hU1, hopfCocycle_eq_secUpper octT2 hU2,
    hopfCocycle_eq_secUpper octT3 hU3, hopfCocycle_eq_secUpper octT4 hU4,
    hopfCocycle_eq_secLower _ hL1, hopfCocycle_eq_secLower _ hL2,
    hopfCocycle_eq_secLower _ hL3, hopfCocycle_eq_secLower _ hL4]
  have hface_rot : ∀ (τ : SingSimplex S2Type 2) (j : Fin 3),
      ((homeoToCont rotX).comp τ).comp (faceMap 1 j) =
        (homeoToCont rotX).comp (τ.comp (faceMap 1 j)) := fun _ _ => rfl
  simp only [hface_rot, octT1, octT2, octT3, octT4,
    sphTri_face0, sphTri_face1, sphTri_face2,
    rotX_comp_sphEdge, rotX_e0, rotX_neg_e0, rotX_e1, rotX_neg_e1, rotX_e2]
  rw [oct_edge_cancel]
  rw [edgeDelta_equator_eval_nonneg e0 e1 (by simp [e0]) (by simp [e1]) _
      (by simp [e0]) (by simp [e1]),
    edgeDelta_equator_eval_nonpos e0 (negS2 e1) (by simp [e0]) (by simp [e1, negS2]) _
      (by simp [e0]) (by simp [e1, negS2]),
    edgeDelta_equator_eval_nonneg (negS2 e0) e1 (by simp [e0, negS2]) (by simp [e1]) _
      (by simp [e0, negS2]) (by simp [e1]),
    edgeDelta_equator_eval_nonpos (negS2 e0) (negS2 e1) (by simp [e0, negS2])
      (by simp [e1, negS2]) _ (by simp [e0, negS2]) (by simp [e1, negS2])]
  have he0_0 : e0.1 0 = 1 := by simp [e0]
  have hne0_0 : (negS2 e0).1 0 = -1 := by simp [e0, negS2]
  have he1_0 : e1.1 0 = 0 := by simp [e1]
  have hne1_0 : (negS2 e1).1 0 = 0 := by simp [e1, negS2]
  rw [he0_0, hne0_0, he1_0, hne1_0, Real.arccos_one, Real.arccos_zero, Real.arccos_neg_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### Section E: Main obstruction `¬ ExistsNaturalDirectMap 2` -/

theorem not_existsNaturalDirectMap_two : ¬ ExistsNaturalDirectMap 2 := by
  rintro ⟨Φ, s, hs, hadd, hchain, hnat, hqiso⟩
  have hcyc : IsCochainCocycle S2Type (Int.ofNat 2) hopfCocycle := cochainDiffNat_hopfCocycle
  obtain ⟨c, _, ⟨η, hη⟩⟩ := (hqiso S2 0).1 hopfCocycle hcyc
  let c0 : LFChainSubmodule S2Type 0 := c
  obtain ⟨m, b, hcb⟩ := lfChain0_S2_homologous_to_e0 c0
  let Φ0 : LFChainSubmodule S2Type 0 →+ (SingSimplex S2Type 2 → ℤ) :=
    AddMonoidHom.mk' (Φ S2 0) (hadd S2 0)
  let αc : SingSimplex S2Type 2 → ℤ := Φ0 c0
  let α0 : SingSimplex S2Type 2 → ℤ := Φ0 (single0 e0)
  let αb : SingSimplex S2Type 2 → ℤ := Φ0 (lfBoundaryNat 0 b)
  have hΦc : αc = m • α0 + αb := by
    dsimp only [αc, α0, αb]
    rw [hcb, map_add, map_zsmul]
  have hinv : ∀ τ : SingSimplex S2Type 2, α0 ((homeoToCont rotX).comp τ) = α0 τ := by
    have hn := hnat S2 S2 rotX rotX_isOrientationPreservingDiffeo (Int.ofNat 0) (single0 e0)
    have hpf : (lfPushforward rotX (Int.ofNat 0) (single0 e0) :
        LFChain S2.carrier (Int.ofNat 0)) = single0 e0 :=
      lfPushforward_rotX_single0_e0
    have hstep : cochainPullback rotX (((2 : ℕ) : ℤ) - Int.ofNat 0)
        (Φ S2 (Int.ofNat 0) (lfPushforward rotX (Int.ofNat 0) (single0 e0))) =
        cochainPullback rotX (((2 : ℕ) : ℤ) - Int.ofNat 0) (Φ S2 (Int.ofNat 0) (single0 e0)) :=
      congrArg (fun x : LFChain S2.carrier (Int.ofNat 0) =>
        cochainPullback rotX (((2 : ℕ) : ℤ) - Int.ofNat 0) (Φ S2 (Int.ofNat 0) x)) hpf
    have hn' : cochainPullback rotX (((2 : ℕ) : ℤ) - Int.ofNat 0)
        (Φ S2 (Int.ofNat 0) (single0 e0)) = Φ S2 (Int.ofNat 0) (single0 e0) :=
      hstep.symm.trans hn
    intro τ
    exact congrArg (fun α : SingSimplex S2Type 2 → ℤ => α τ) hn'
  have h2_single : 2 ∣ evalZ α0 := evalZ_even_of_rotX_inv α0 hinv
  have hbd_zero : evalZ αb = 0 := by
    let ηb : SingSimplex S2Type 1 → ℤ := Φ S2 1 b
    have hch' : cochainDiffNat 1 ηb = s 0 • αb := hchain S2 0 b
    have hev : evalZ (cochainDiffNat 1 ηb) = evalZ (s 0 • αb) := congrArg evalZ hch'
    rw [evalZ_cochainDiffNat, evalZ_smul] at hev
    rcases hs 0 with h1 | hm1
    · rw [h1, one_mul] at hev; exact hev.symm
    · rw [hm1] at hev; linarith
  have hev_diff : evalZ αc = evalZ hopfCocycle := by
    let η0 : SingSimplex S2Type 1 → ℤ := η
    have hη' : cochainDiffNat 1 η0 = αc - hopfCocycle := hη
    have h0 : evalZ (αc - hopfCocycle) = 0 := by
      rw [← hη']; exact evalZ_cochainDiffNat η0
    have hsub : evalZ (αc - hopfCocycle) = evalZ αc - evalZ hopfCocycle := by
      rw [sub_eq_add_neg, evalZ_add]
      have : evalZ (-hopfCocycle) = -evalZ hopfCocycle := by
        have := evalZ_smul (-1) hopfCocycle
        simpa using this
      rw [this]; ring
    linarith
  rw [hΦc, evalZ_add, evalZ_smul, hbd_zero, add_zero, evalZ_hopfCocycle] at hev_diff
  rcases h2_single with ⟨k, hk⟩
  rw [hk] at hev_diff
  have h2eq : 2 * (m * k) = 1 := by
    calc 2 * (m * k) = m * (2 * k) := by ring
      _ = 1 := hev_diff
  omega

end

end OMA.Proof503268.Part1

theorem OMA.solution : type_of% @OMA.S_mo_503268.main :=
  ⟨OMA.Proof503268.Part1.not_existsNaturalDirectMap_two,
   OMA.Proof503268.Part2.existsNaturalZigzag_all⟩
