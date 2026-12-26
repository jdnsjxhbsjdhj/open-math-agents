import Mathlib

/-!
# Strict p-torsion units of Morava E-theory: the computation at height 1

Source: https://mathoverflow.net/questions/258540

The question asks for an explanation of the method of Rezk for E_infinity (Z/p, GL_1 (E_n)) = K (Z/p, n) at heights 1 and
2. Since K(n)-localization kills Eilenberg-MacLane spectra, a map from HZ/p to gl_1 E lands in the fibre F of the
logarithm from gl_1 E to its localization. `main` is the algebra of this method at height 1. Let k be algebraically closed
of characteristic p, W = W(k) and phi the Frobenius of W. The Adams operation psi^p on pi_{2m} of E_1 is p^m phi, and on
pi_{2m} the logarithm is 1 - p^{m-1} phi for m > 0. On units it is (1/p) log (x^p / phi x), so its kernel
is given (p odd) by phi x = x^p.
An abelian group A in degree d of F contributes Hom (Z/p, A) in degree d and Ext^1 (Z/p, A) = A/pA in degree d - 1.
(1) Degree 0: the solutions of phi x = x^p are the Teichmuller elements, on the nonzero ones multiplication by p (that
is x to x^p) is bijective, so there is no contribution.
(2) Degree 2: the map 1 - phi is onto and its kernel is Z_p, with no p-torsion and with quotient Z/p modulo p. So the only
contribution is Z/p in degree 1, the homotopy of K (Z/p, 1).
(3) Degree 2m with m > 1: the map 1 - p^{m-1} phi is bijective, so there is no contribution.
The spectra themselves are not formalized.
-/

namespace OMA.S_mo_258540

open WittVector

/-- The logarithm on `pi_{2m}`, for `m > 0`: the map `x ↦ x - p^(m-1) φ x` on `W(k)`. -/
noncomputable def logMap (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (m : ℕ) :
    WittVector p k →+ WittVector p k :=
  AddMonoidHom.id _ - (AddMonoidHom.mulLeft ((p : WittVector p k) ^ (m - 1))).comp
    (frobenius : WittVector p k →+* WittVector p k).toAddMonoidHom

/-- The group of units `x` of `W(k)` with `φ x = x ^ p`: the kernel of the logarithm on `pi_0`. -/
noncomputable def strictUnits (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : Subgroup (WittVector p k)ˣ :=
  (Units.map (frobenius : WittVector p k →+* WittVector p k).toMonoidHom).eqLocus (powMonoidHom p)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
    ((∀ x : (WittVector p k)ˣ, x ∈ strictUnits p k ↔ ∃ a : k, a ≠ 0 ∧ (x : WittVector p k) = teichmuller p a) ∧
      Function.Bijective (fun x : strictUnits p k => x ^ p)) ∧
    (Function.Surjective (logMap p k 1) ∧ Nonempty ((logMap p k 1).ker ≃+ ℤ_[p]) ∧
      (∀ x : (logMap p k 1).ker, p • x = 0 → x = 0) ∧
      Nonempty ((logMap p k 1).ker ⧸ (nsmulAddMonoidHom (α := (logMap p k 1).ker) p).range ≃+ ZMod p)) ∧
    (∀ m : ℕ, 1 < m → Function.Bijective (logMap p k m)) := by
  sorry

end OMA.S_mo_258540
