import OMAStatements.S_mo_198739
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduction R1 for mo-198739: Nonidentity points on abelian varieties over Q^sol

Splits the problem of finding a non-identity point over a finite solvable Galois extension
of Q on any positive-dimensional abelian variety A/Q into four independent lemmas:

* H1: Existence of a Q-simple positive-dimensional abelian subvariety B ↪ A
  (closed group-scheme immersion of minimal positive Krull dimension).
* H2: Solvable Galois closure of low-degree (≤ 4) points: any non-basepoint over a
  degree ≤ 4 extension L/Q lifts to a non-basepoint over a finite Galois solvable K/Q.
* H3: Dimension-1 case (elliptic curves): every 1-dimensional abelian variety over Q
  admits a non-identity point over a finite extension of degree ≤ 4.
* H4: Higher-dimensional Q-simple case (dim ≥ 2): every Q-simple abelian variety over Q
  of Krull dimension ≥ 2 admits a non-identity point over a finite solvable Galois extension.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace OMA.R_mo_198739_R1

def H1 : Prop :=
  let S := Spec (CommRingCat.of ℚ)
  ∀ (A : Over S) [GrpObj A],
    IsProper A.hom → GeometricallyIntegral A.hom → 0 < topologicalKrullDim A.left →
    ∃ (B : Over S) (_ : GrpObj B) (f : B ⟶ A),
      IsProper B.hom ∧ GeometricallyIntegral B.hom ∧ 0 < topologicalKrullDim B.left ∧
      IsClosedImmersion f.left ∧ IsMonHom f ∧
      ∀ (C : Over S) [GrpObj C] (g : C ⟶ B),
        IsProper C.hom → GeometricallyIntegral C.hom →
        0 < topologicalKrullDim C.left → IsClosedImmersion g.left → IsMonHom g →
        topologicalKrullDim B.left ≤ topologicalKrullDim C.left

def H2 : Prop :=
  let S := Spec (CommRingCat.of ℚ)
  ∀ (X : Over S) (e : S ⟶ X.left),
    e ≫ X.hom = 𝟙 S →
    (∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ 4 ∧
      ∃ q : Spec (CommRingCat.of L) ⟶ X.left,
        let sL := Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
        q ≫ X.hom = sL ∧ q ≠ sL ≫ e) →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Group.IsSolvable (K ≃ₐ[ℚ] K) ∧
      ∃ p : Spec (CommRingCat.of K) ⟶ X.left,
        let sK := Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
        p ≫ X.hom = sK ∧ p ≠ sK ≫ e

def H3 : Prop :=
  let S := Spec (CommRingCat.of ℚ)
  ∀ (A : Over S) [GrpObj A],
    IsProper A.hom → GeometricallyIntegral A.hom → topologicalKrullDim A.left = 1 →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ 4 ∧
      ∃ q : Spec (CommRingCat.of L) ⟶ A.left,
        let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
        q ≫ A.hom = s ∧ q ≠ s ≫ η[A].left

def H4 : Prop :=
  let S := Spec (CommRingCat.of ℚ)
  ∀ (A : Over S) [GrpObj A],
    IsProper A.hom → GeometricallyIntegral A.hom → 2 ≤ topologicalKrullDim A.left →
    (∀ (C : Over S) [GrpObj C] (g : C ⟶ A),
      IsProper C.hom → GeometricallyIntegral C.hom →
      0 < topologicalKrullDim C.left → IsClosedImmersion g.left → IsMonHom g →
      topologicalKrullDim A.left ≤ topologicalKrullDim C.left) →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Group.IsSolvable (K ≃ₐ[ℚ] K) ∧
      ∃ p : Spec (CommRingCat.of K) ⟶ A.left,
        let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
        p ≫ A.hom = s ∧ p ≠ s ≫ η[A].left

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_198739.main := by
  intro h1 h2 h3 h4
  dsimp only
  intro A _ hProp hGeom hDim
  obtain ⟨B, hGrpB, f, hBp, hBg, hBdim, hBci, hBmon, hBsimple⟩ := h1 A hProp hGeom hDim
  have hdim_cases : topologicalKrullDim B.left = 1 ∨ 2 ≤ topologicalKrullDim B.left := by
    cases hd : topologicalKrullDim B.left with
    | bot =>
      rw [hd] at hBdim
      exact absurd hBdim (by simp)
    | coe e =>
      cases e with
      | top => right; exact le_top
      | coe n =>
        rw [hd] at hBdim
        have hn : 0 < n := by simpa using hBdim
        by_cases h1n : n = 1
        · left; subst h1n; rfl
        · right
          have h2n : 2 ≤ n := by omega
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h2n)
  have hBpt :
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
        FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Group.IsSolvable (K ≃ₐ[ℚ] K) ∧
        ∃ p : Spec (CommRingCat.of K) ⟶ B.left,
          let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
          p ≫ B.hom = s ∧ p ≠ s ≫ η[B].left := by
    rcases hdim_cases with hdim1 | hdim2
    · exact h2 B η[B].left (by simp) (h3 B hBp hBg hdim1)
    · exact h4 B hBp hBg hdim2 hBsimple
  obtain ⟨K, hFieldK, hAlgK, hFin, hGal, hSolv, p, hpHom, hpNe⟩ := hBpt
  refine ⟨K, hFieldK, hAlgK, hFin, hGal, hSolv, p ≫ f.left, ?_, ?_⟩
  · simp [hpHom]
  · intro heq
    have hη : η[B].left ≫ f.left = η[A].left := by
      simpa only [Over.comp_left] using congrArg Over.Hom.left (IsMonHom.one_hom (f := f))
    have hcomp : p ≫ f.left = (Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) ≫ η[B].left) ≫ f.left := by
      rw [Category.assoc, hη]
      exact heq
    exact hpNe ((cancel_mono f.left).mp hcomp)

end OMA.R_mo_198739_R1
