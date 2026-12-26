/-
Vector bundle deformations on X × 𝔸¹: k[t]ˣ = kˣ, SL₂ shear homotopy, and Čech 1-cocycles

Source: https://mathoverflow.net/questions/369540
Given X = Y × 𝔸¹, Z = Y × {0}, U = X \ Z, and two vector bundles on X
isomorphic on U and on Z, the question asks whether one can deform one into
the other over X × 𝔸¹ while keeping the restrictions to U × 𝔸¹ and Z × 𝔸¹
constant.

We formalize the exact transition-function and Čech 1-cocycle theorems
governing vector bundles and their 𝔸¹-deformations:
1. Rank-1 rigidity over any integral domain k:
   Every unit p ∈ (Polynomial k)ˣ is constant (∃ u : kˣ, p = Polynomial.C u.val)!
   (So line-bundle gluing automorphisms over U × 𝔸¹ carry no nonconstant t-dependence.)
2. Rank-2 nontrivial 𝔸¹-shear homotopy in SL₂(k[t]):
   For ANY commutative ring k and ANY a : k, the shear matrix
   shearMat a = ![![1, C a * X], ![0, 1]] satisfies:
   - det (shearMat a) = 1 (lies in SL₂(k[t]) globally over 𝔸¹!);
   - Evaluating at t = 0 yields I₂ = 1;
   - Evaluating at t = 1 yields the unipotent matrix ![![1, a], ![0, 1]]!
   - One-parameter subgroup law: shearMat (a + b) = shearMat a * shearMat b!
3. Čech 1-cocycle gauge equivalence (preserving cocycle & diagonal conditions):
   For ANY group G and index set I, given a 1-cocycle g : I → I → G
   (g i i = 1 and g i j * g j k = g i k) and ANY coboundary gauge h : I → G,
   the transformed cocycle g'(i, j) = h i * g i j * (h j)⁻¹ satisfies
   g' i i = 1 and g' i j * g' j k = g' i k!

Not formalized: constructing non-trivial 𝔸¹-deformations of arbitrary rank-r
bundles on Y × 𝔸¹ × 𝔸¹ with fixed restrictions to U and Z.

Conventions: Explicit universe u; polynomials via Polynomial k; matrices via
Matrix (Fin 2) (Fin 2) (Polynomial k).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_369540

universe u

/-- Elementary unipotent shear matrix [[1, a t], [0, 1]] ∈ SL₂(k[t]). -/
noncomputable def shearMat {k : Type u} [CommRing k] (a : k) :
    Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  Matrix.of fun (i j : Fin 2) => match i, j with
    | 0, 0 => 1 | 0, 1 => Polynomial.C a * Polynomial.X | 1, 0 => 0 | 1, 1 => 1

theorem main : (∀ (k : Type u) [CommRing k] [IsDomain k] (p : (Polynomial k)ˣ), ∃ u : kˣ, p.val = Polynomial.C u.val) ∧ (∀ (k : Type u) [CommRing k] (a b : k), (shearMat a).det = 1 ∧ (shearMat a).map (Polynomial.evalRingHom 0) = 1 ∧ (shearMat a).map (Polynomial.evalRingHom 1) = Matrix.of (fun (i j : Fin 2) => match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1) ∧ shearMat (a + b) = shearMat a * shearMat b) ∧ (∀ (I G : Type u) [Group G] (g : I → I → G) (h : I → G), (∀ i, g i i = 1) → (∀ i j k, g i j * g j k = g i k) → let g' : I → I → G := fun i j => h i * g i j * (h j)⁻¹; (∀ i, g' i i = 1) ∧ (∀ i j k, g' i j * g' j k = g' i k)) := by sorry

end OMA.S_mo_369540
