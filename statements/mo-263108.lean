/-
Inverse systems of punctured pairs and the five lemma for local cohomology

Source: https://mathoverflow.net/questions/263108
For a regular local scheme X (such as Spec C[[t_1,...,t_d]]) presented as an
inverse limit of smooth varieties X_i with closed point 0 lifting to each X_i,
the question asks whether relative etale cohomology of (X - {0}, X) is the
colimit of that of (X_i - {0}, X_i). Comments point out that the pairs
(X_i - {0}, X_i) do NOT form an inverse system because points of X_j (j > i)
other than 0 can map to 0 in X_i; one must instead remove the entire preimage
of 0 descending to X_i.

We formalize both this exact functoriality obstruction and the localization
five-lemma comparison:
1. Punctured-pair functoriality: given f : Xj -> Xi with f pj = pi, f maps
   Xj \ {pj} into Xi \ {pi} if and only if f^{-1}({pi}) = {pj}.
2. Corrected preimage-pair inverse system: for any f : Xj -> Xi and subset
   Zi subset Xi, f always maps Xj \ f^{-1}(Zi) into Xi \ Zi, and for
   composable g : Xk -> Xj, f : Xj -> Xi we have
   (f . g)^{-1}(Zi) = g^{-1}(f^{-1}(Zi)).
3. Concrete counterexample over any nontrivial type k: the projection
   f : k x k -> k, (x, y) |-> x maps (0, 0) to 0 (with 0 in k), yet for any
   a != 0 we have (0, a) in (k x k) \ {(0, 0)} with f (0, a) = 0, so f fails
   to map (k x k) \ {(0, 0)} into k \ {0}.
4. Five lemma for morphisms of localization exact sequences of k-vector spaces:
   given a commutative diagram with exact rows of length 5 where the outer four
   vertical maps are bijective (f1 surjective, f2 and f4 bijective, f5
   injective), the middle vertical map f3 (modeling the comparison map on
   cohomology with support H^n_Z) is bijective.

Not formalized: Zariski/etale excision and Popescu's theorem presenting
Spec C[[t_1,...,t_d]] as a cofiltered limit of smooth C-varieties.

Conventions: Spaces Xj, Xi, Xk are Types; cohomology groups are k-vector
spaces in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_263108

theorem main : (∀ (Xj Xi : Type u) (f : Xj → Xi) (pj : Xj) (pi : Xi), f pj = pi → (Set.MapsTo f ({pj}ᶜ) ({pi}ᶜ) ↔ f ⁻¹' {pi} = {pj})) ∧ (∀ (Xk Xj Xi : Type u) (g : Xk → Xj) (f : Xj → Xi) (Zi : Set Xi), Set.MapsTo f (f ⁻¹' Zi)ᶜ Ziᶜ ∧ (f ∘ g) ⁻¹' Zi = g ⁻¹' (f ⁻¹' Zi)) ∧ (∀ (k : Type u) [Zero k] [Nontrivial k], ¬ Set.MapsTo (Prod.fst : k × k → k) ({((0 : k), (0 : k))}ᶜ) ({(0 : k)}ᶜ)) ∧ (∀ (k : Type u) [Field k] (A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type u) [AddCommGroup A1] [Module k A1] [AddCommGroup A2] [Module k A2] [AddCommGroup A3] [Module k A3] [AddCommGroup A4] [Module k A4] [AddCommGroup A5] [Module k A5] [AddCommGroup B1] [Module k B1] [AddCommGroup B2] [Module k B2] [AddCommGroup B3] [Module k B3] [AddCommGroup B4] [Module k B4] [AddCommGroup B5] [Module k B5] (a1 : A1 →ₗ[k] A2) (a2 : A2 →ₗ[k] A3) (a3 : A3 →ₗ[k] A4) (a4 : A4 →ₗ[k] A5) (b1 : B1 →ₗ[k] B2) (b2 : B2 →ₗ[k] B3) (b3 : B3 →ₗ[k] B4) (b4 : B4 →ₗ[k] B5) (f1 : A1 →ₗ[k] B1) (f2 : A2 →ₗ[k] B2) (f3 : A3 →ₗ[k] B3) (f4 : A4 →ₗ[k] B4) (f5 : A5 →ₗ[k] B5), a1.range = a2.ker → a2.range = a3.ker → a3.range = a4.ker → b1.range = b2.ker → b2.range = b3.ker → b3.range = b4.ker → f2.comp a1 = b1.comp f1 → f3.comp a2 = b2.comp f2 → f4.comp a3 = b3.comp f3 → f5.comp a4 = b4.comp f4 → Function.Surjective f1 → Function.Bijective f2 → Function.Bijective f4 → Function.Injective f5 → Function.Bijective f3) := by sorry

end OMA.S_mo_263108
