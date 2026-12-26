import OMAStatements.S_mo_196319

-- Credit: @bigdegenenergy
/-!
Reduces mo-196319 (whether Borsuk's conjecture can fail only on infinite sets in some dimension)
to dimension 9 by splitting into:
- H1, H2, H3: the 9-dimensional rank-one projector counterexample to Borsuk's conjecture on
  bounded sets (adapted from OpenAI, A nine-dimensional counterexample to Borsuk's covering
  assertion, github.com/openai/math commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, Apache-2.0);
- H4: Borsuk's conjecture for all finite sets of positive diameter in 9-dimensional Euclidean space.
-/
namespace OMA.R_mo_196319_R1

open Metric Finset
open scoped RealInnerProductSpace Classical

def H1 : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 9),
    (∀ x, ‖x‖ = 1 → ‖f x‖ ^ 2 = 3 / 4) ∧
    ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → dist (f x) (f y) ^ 2 = 2 * (1 - ⟪x, y⟫ ^ 2)

def H2 : Prop :=
  ∀ U : Fin 10 → Set (EuclideanSpace ℝ (Fin 4)),
    (∀ x, ‖x‖ = 1 → ∃ i, x ∈ U i) →
    (∀ i, ∃ b : ℝ, b < 2 ∧ ∀ x ∈ U i, ∀ y ∈ U i,
      ‖x‖ = 1 → ‖y‖ = 1 → 2 * (1 - ⟪x, y⟫ ^ 2) ≤ b) →
    ∃ T Q : Finset (Fin 10) → Prop, (
      (∀ S, Q S → S.card = 4) ∧
      (∀ S U, Q S → U ⊆ S → U.card = 3 → T U) ∧
      (∀ U, T U → ∃ S, Q S ∧ U ⊆ S) ∧
      (∀ S U, Q S → U ⊆ S → U.card = 3 →
        ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S) ∧
      (∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
        (T U ↔ ¬ T (Sᶜ \ U))) ∧
      (∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
        ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2)) ∧ ∃ S, Q S

def H3 : Prop :=
  ∀ T Q : Finset (Fin 10) → Prop, (
    (∀ S, Q S → S.card = 4) ∧
    (∀ S U, Q S → U ⊆ S → U.card = 3 → T U) ∧
    (∀ U, T U → ∃ S, Q S ∧ U ⊆ S) ∧
    (∀ S U, Q S → U ⊆ S → U.card = 3 →
      ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S) ∧
    (∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
      (T U ↔ ¬ T (Sᶜ \ U))) ∧
    (∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
      ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2)) → ¬ ∃ S, Q S

def H4 : Prop :=
  ∀ T : Set (OMA.S_mo_196319.Space 9),
    T.Finite → 0 < Metric.ediam T → OMA.S_mo_196319.HasBorsukCover T

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_196319.main := by
  rintro ⟨f, _, hd⟩ topological finiteObstruction hfin
  let X : Set (OMA.S_mo_196319.Space 9) := f '' {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1}
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hsquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hdX : Metric.ediam X = ENNReal.ofReal (Real.sqrt 2) := by
    apply le_antisymm
    · apply ediam_le
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hd x y hx hy, sq_nonneg ⟪x, y⟫, dist_nonneg (x := f x) (y := f y)]
    · let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
      let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
      have hu : ‖u‖ = 1 := by simp [u]
      have hv : ‖v‖ = 1 := by simp [v]
      have hi : ⟪u, v⟫ = 0 := by simp [u, v, EuclideanSpace.inner_single_left]
      have hh := hd u v hu hv
      rw [hi] at hh
      have hdist : dist (f u) (f v) = Real.sqrt 2 := by
        nlinarith [dist_nonneg (x := f u) (y := f v)]
      rw [← hdist, ← edist_dist]
      exact edist_le_ediam_of_mem (show f u ∈ X from ⟨u, hu, rfl⟩) ⟨v, hv, rfl⟩
  refine ⟨9, ⟨X, ?_, ?_, ?_⟩, hfin⟩
  · rw [hdX]
    exact ENNReal.ofReal_pos.mpr hsqrt
  · rw [hdX]
    exact ENNReal.ofReal_lt_top
  · rintro ⟨C, hcover, hsmall⟩
    have hU (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) : ∃ i, x ∈ f ⁻¹' C i := by
      change ∃ i, f x ∈ C i
      exact Set.mem_iUnion.mp (hcover.symm ▸ (show f x ∈ X from ⟨x, hx, rfl⟩))
    obtain ⟨T, Q, h, hQ⟩ := topological (fun i => f ⁻¹' C i) hU (by
      intro i
      have hii := hsmall i
      rw [hdX] at hii
      have hne := (hii.trans_le le_top).ne
      have hlt := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr hii
      rw [ENNReal.toReal_ofReal hsqrt.le] at hlt
      change diam (C i) < Real.sqrt 2 at hlt
      refine ⟨diam (C i) ^ 2, by nlinarith [diam_nonneg (s := C i)], ?_⟩
      intro x hx y hy hxu hyu
      rw [← hd x y hxu hyu]
      exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem' hne hx hy) 2)
    exact finiteObstruction T Q h hQ

end OMA.R_mo_196319_R1
