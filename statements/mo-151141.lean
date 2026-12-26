import Mathlib

/-!
# Čech classes of principal bundles for covers which are not good

Source: https://mathoverflow.net/questions/151141

The post computes w₂ of an SO(N)-bundle on the 2-sphere in two ways: by a Čech 2-cocycle of signs
for the good cover given by the faces of a tetrahedron, and by cutting the sphere into two
hemispheres, lifting the gluing loop on the equator to Spin(N) and reading off the mismatch at the
end. It asks for a general method for covers which are not good, and why the two computations agree.

Here p : S → G is any surjective homomorphism of topological groups which is a covering map and
has central kernel, for example Spin(N) → SO(N). main states:

1. (any cover) Let g i j be transition functions on an arbitrary family of sets U i. If each g i j has
   a continuous lift to S on U i ∩ U j, then the defect ε i j k = ĝ i j ĝ j k (ĝ i k)⁻¹ is a continuous
   cocycle with values in the kernel; another choice of lifts changes it by the coboundary of a
   continuous kernel valued cochain; and it is such a coboundary exactly when the lifts can be
   chosen to form a cocycle, that is when the bundle lifts to S. No contractibility is used.
2. (overlap a circle) A loop γ in G has a well defined mismatch μ in the kernel: every lift of γ to
   a path γ' satisfies γ' 1 = μ γ' 0. It is trivial exactly when γ lifts to a loop.
3. (tetrahedron against hemispheres) Let three faces with common vertex O be glued along edges by
   r i and to a fourth face by g i, and let h i trivialise the bundle over the union of the three
   faces. Then the mismatch of the resulting gluing loop h i g i along the boundary of the fourth
   face, times the product of the signs at its three vertices, is the sign at O. If the kernel has
   two elements, the mismatch is therefore the product of the four signs.
4. For the double cover z ↦ z² of the circle, that is Spin(2) → SO(2), the gluing loop of degree k has
   mismatch (-1)^k.

Each face at O is parametrised by a square (s, t), with s = 0 collapsed to O, the edges t = 0 and
t = 1, and the outer arc s = 1.

Scope: this treats the obstruction classes with values in the kernel of a covering group, such as
w₂. The comparison in 3 is for the sphere, at the level of the evaluated class. The identification of
these cocycles with the usual characteristic classes, hypercovers in general, and the case of the
projective plane are not treated.
-/

namespace OMA.S_mo_151141

open unitInterval

/-- Transition functions of a principal G-bundle for the family of sets U. -/
structure Transition {X ι G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    (U : ι → Set X) (g : ι → ι → X → G) : Prop where
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  coc : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x

/-- Continuous lifts of the transition functions, with no cocycle condition. -/
structure Lifts {X ι S G : Type} [TopologicalSpace X] [TopologicalSpace S] [Group S] [Group G]
    (p : S →* G) (U : ι → Set X) (g : ι → ι → X → G) (l : ι → ι → X → S) : Prop where
  cont : ∀ i j, ContinuousOn (l i j) (U i ∩ U j)
  lift : ∀ i j, ∀ x ∈ U i ∩ U j, p (l i j x) = g i j x

/-- The defect of the cocycle condition. -/
def defect {X ι S : Type} [Group S] (l : ι → ι → X → S) (i j k : ι) (x : X) : S :=
  l i j x * l j k x * (l i k x)⁻¹

/-- A continuous 1-cochain with values in the kernel of p. -/
structure KerCochain {X ι S G : Type} [TopologicalSpace X] [TopologicalSpace S] [Group S] [Group G]
    (p : S →* G) (U : ι → Set X) (c : ι → ι → X → S) : Prop where
  cont : ∀ i j, ContinuousOn (c i j) (U i ∩ U j)
  ker : ∀ i j, ∀ x ∈ U i ∩ U j, p (c i j x) = 1

theorem main :
    (∀ (S G : Type) [TopologicalSpace S] [Group S] [IsTopologicalGroup S] [TopologicalSpace G]
      [Group G] [IsTopologicalGroup G] (p : S →* G), IsCoveringMap p → Function.Surjective p →
      (∀ z, p z = 1 → ∀ a, z * a = a * z) →
      -- arbitrary covers
      (∀ (X ι : Type) [TopologicalSpace X] (U : ι → Set X) (g : ι → ι → X → G), Transition U g →
        (∀ l, Lifts p U g l →
          (∀ i j k, ContinuousOn (defect l i j k) (U i ∩ U j ∩ U k) ∧
            ∀ x ∈ U i ∩ U j ∩ U k, p (defect l i j k x) = 1) ∧
          (∀ i j k m, ∀ x ∈ U i ∩ U j ∩ U k ∩ U m,
            defect l i j k x * defect l i k m x = defect l j k m x * defect l i j m x) ∧
          (∀ l', Lifts p U g l' → ∃ c, KerCochain p U c ∧ ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
            defect l' i j k x = defect l i j k x * (c i j x * c j k x * (c i k x)⁻¹)) ∧
          ((∃ l', Lifts p U g l' ∧ Transition U l') ↔
            ∃ c, KerCochain p U c ∧ ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
              defect l i j k x = c i j x * c j k x * (c i k x)⁻¹))) ∧
      -- loops
      (∀ γ : C(I, G), γ 0 = γ 1 →
        ∃ μ : S, p μ = 1 ∧ (∀ γ' : C(I, S), (∀ t, p (γ' t) = γ t) → γ' 1 = μ * γ' 0) ∧
          (∃ γ' : C(I, S), ∀ t, p (γ' t) = γ t) ∧
          (μ = 1 ↔ ∃ γ' : C(I, S), (∀ t, p (γ' t) = γ t) ∧ γ' 0 = γ' 1)) ∧
      -- the tetrahedron
      (∀ (h : Fin 3 → C(I × I, G)) (r g : Fin 3 → C(I, G)),
        (∀ i t, h i (0, t) = h i (0, 0)) → (∀ i s, h i (s, 1) * r i s = h (i + 1) (s, 0)) →
        (∀ i, r i 1 * g (i + 1) 0 = g i 1) →
        (∀ i, h i (1, 1) * g i 1 = h (i + 1) (1, 0) * g (i + 1) 0) ∧
        ∀ (r' g' γ' : Fin 3 → C(I, S)), (∀ i t, p (r' i t) = r i t) → (∀ i t, p (g' i t) = g i t) →
          (∀ i t, p (γ' i t) = h i (1, t) * g i t) → γ' 0 1 = γ' 1 0 → γ' 1 1 = γ' 2 0 →
          p (r' 0 0 * r' 1 0 * r' 2 0) = 1 ∧ (∀ i, p (r' i 1 * g' (i + 1) 0 * (g' i 1)⁻¹) = 1) ∧
          γ' 2 1 * (γ' 0 0)⁻¹ * ((r' 0 1 * g' 1 0 * (g' 0 1)⁻¹) * (r' 1 1 * g' 2 0 * (g' 1 1)⁻¹) *
            (r' 2 1 * g' 0 0 * (g' 2 1)⁻¹)) = r' 0 0 * r' 1 0 * r' 2 0)) ∧
    -- the double cover of the circle
    IsCoveringMap (fun z : Circle => z ^ 2) ∧
    ∀ (k : ℤ) (γ' : C(I, Circle)), (∀ t : I, γ' t ^ 2 = Circle.exp (2 * Real.pi * k * t)) →
      γ' 1 = (-1) ^ k * γ' 0 := by
  sorry

end OMA.S_mo_151141
