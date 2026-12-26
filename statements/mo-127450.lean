import Mathlib

namespace OMA.S_mo_127450

open CategoryTheory AlgebraicGeometry

/-- 以标准分次多项式环的 Proj 定义复射影空间及其结构态射。 -/
noncomputable def projectiveSpace (n : ℕ) : Over (Spec (.of ℂ)) :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))

/-- 存在到某个有限维复射影空间的闭浸入。 -/
def ProjectiveOverC {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ (projectiveSpace n).left),
    IsClosedImmersion i ∧ i ≫ (projectiveSpace n).hom = p

/-- 拟射影性允许浸入的像仅局部闭。 -/
def QuasiProjectiveOverC {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ (projectiveSpace n).left),
    IsImmersion i ∧ i ≫ (projectiveSpace n).hom = p

/-- 每个底点都有开邻域 U，使得 E 在 U 上的限制是 F 沿 U 的基变换。 -/
def ZariskiBundle {F E B : Scheme.{0}} (f : F ⟶ Spec (.of ℂ))
    (π : E ⟶ B) (b : B ⟶ Spec (.of ℂ)) : Prop :=
  ∀ x : B, ∃ U : B.Opens, x ∈ U ∧
    ∃ t : (π ⁻¹ᵁ U).toScheme ⟶ F, IsPullback t (π ∣_ U) f (U.ι ≫ b)

/-- 若底与纤维都射影，则总空间固有，且其拟射影性等价于射影性。 -/
theorem main :
    ∀ (F E B : Scheme.{0}) (f : F ⟶ Spec (.of ℂ)) (π : E ⟶ B) (b : B ⟶ Spec (.of ℂ)),
      ZariskiBundle f π b → ProjectiveOverC f → ProjectiveOverC b →
      IsProper π ∧ IsProper (π ≫ b) ∧
        (QuasiProjectiveOverC (π ≫ b) ↔ ProjectiveOverC (π ≫ b)) := by sorry

end OMA.S_mo_127450
