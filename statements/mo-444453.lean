import Mathlib

/-!
# Inverting the orientation of an almost contact structure

Source: https://mathoverflow.net/questions/444453

Almost contact structures on the sphere of dimension 2n+1 are maps J from the sphere to the space of orthogonal complex
structures on R^(2n+2), up to homotopy: the structure (xi, j) is completed by sending the Reeb direction to the normal.
Inverting the orientation of xi (and j) replaces J by -J. For n = 4k+3 the classifying group is Z + Z/2, and the last
part of the question asks whether the Z/2 summand can be flipped geometrically, for instance by this inversion.

`main` treats this. A complex structure J gives the path cos (pi t) + sin (pi t) J from 1 to -1 in the orthogonal group
(the Bott map), so two families J, K over a space S give a loop, whose class `diff J K` in the fundamental group of the
space of maps from S to the orthogonal group is the stable difference class; for a sphere of dimension q this group maps
to homotopy groups of the orthogonal group, among them the one of degree q+1. (1) `diff J K` depends only on the homotopy
classes. (2) Inverting both structures inverts the class. (3) If K is a constant K0 that anticommutes with another complex
structure, then inverting J alone inverts the class; hence every invariant of the class in a group in which its value has
order at most two, such as any Z/2-valued homomorphism, is unchanged. (4) Such K0 exist in all dimensions 4m, that is
2n+2 with n odd. The question on the class of the overtwisted structure is not treated.
-/

namespace OMA.S_mo_444453

/-- Orthogonal complex structures on `R^I`: skew matrices with square `-1`. -/
abbrev CStr (I : Type) [Fintype I] [DecidableEq I] : Type := {J : Matrix I I ℝ // J.transpose = -J ∧ J * J = -1}

variable {S I : Type} [TopologicalSpace S] [Fintype I] [DecidableEq I]

/-- The opposite complex structure. -/
def opp (J : CStr I) : CStr I :=
  ⟨-J.1, by rw [Matrix.transpose_neg, J.2.1], by rw [neg_mul_neg, J.2.2]⟩

/-- The family `s ↦ -J s`. -/
def oppose (J : C(S, CStr I)) : C(S, CStr I) :=
  ⟨fun s => opp (J s), by unfold opp; fun_prop⟩

/-- The point `cos (pi t) + sin (pi t) J` of the orthogonal group. -/
noncomputable def bottPt (t : ℝ) (J : CStr I) : Matrix.orthogonalGroup I ℝ :=
  ⟨Real.cos (Real.pi * t) • (1 : Matrix I I ℝ) + Real.sin (Real.pi * t) • J.1, by
    have h : ∀ (c s : ℝ) (A : Matrix I I ℝ), (c • (1 : Matrix I I ℝ) + s • A) * (c • (1 : Matrix I I ℝ) + s • (-A)) =
        (c * c) • (1 : Matrix I I ℝ) - (s * s) • (A * A) := by
      intro c s A
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, mul_neg]
      module
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, J.2.1, h, J.2.2, smul_neg, sub_neg_eq_add, ← add_smul, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, one_smul]⟩

/-- The element `-1` of the orthogonal group. -/
def negOne : Matrix.orthogonalGroup I ℝ :=
  ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, one_mul]⟩

/-- The Bott map: a family of complex structures gives a path from `1` to `-1` in the space of maps from `S` to the
orthogonal group. -/
noncomputable def bott (J : C(S, CStr I)) :
    Path (1 : C(S, Matrix.orthogonalGroup I ℝ)) (ContinuousMap.const S negOne) where
  toFun t := ⟨fun s => bottPt t (J s), by unfold bottPt; fun_prop⟩
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    unfold bottPt Function.uncurry
    simp only [ContinuousMap.coe_mk]
    fun_prop
  source' := by
    ext s i j
    simp [bottPt]
  target' := by
    ext s i j
    simp [bottPt, negOne]

/-- The difference class of two families of complex structures. -/
noncomputable def diff (J K : C(S, CStr I)) : FundamentalGroup C(S, Matrix.orthogonalGroup I ℝ) 1 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((bott J).trans (bott K).symm))

theorem main :
    (∀ (S I : Type) [TopologicalSpace S] [LocallyCompactSpace S] [Fintype I] [DecidableEq I],
      (∀ J J' K K' : C(S, CStr I), J.Homotopic J' → K.Homotopic K' → diff J K = diff J' K') ∧
      (∀ J K : C(S, CStr I), diff (oppose J) (oppose K) = (diff J K)⁻¹) ∧
      (∀ (J : C(S, CStr I)) (K0 L0 : CStr I), K0.1 * L0.1 = -(L0.1 * K0.1) →
        diff (oppose J) (ContinuousMap.const S K0) = (diff J (ContinuousMap.const S K0))⁻¹ ∧
        ∀ (A : Type) [Group A] (f : FundamentalGroup C(S, Matrix.orthogonalGroup I ℝ) 1 →* A),
          f (diff J (ContinuousMap.const S K0)) ^ 2 = 1 →
          f (diff (oppose J) (ContinuousMap.const S K0)) = f (diff J (ContinuousMap.const S K0)))) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I], ∃ K0 L0 : CStr (Fin 4 × I), K0.1 * L0.1 = -(L0.1 * K0.1)) := by
  sorry

end OMA.S_mo_444453
