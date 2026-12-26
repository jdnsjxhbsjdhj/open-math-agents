import Mathlib

/-!
# CH^1 = Pic is not a Zariski sheaf (MO 370188)

Source: https://mathoverflow.net/questions/370188
Claim lives in: comments [4] and [2] on the question ("CH^1 is not a sheaf for the Zariski
topology (if it were, we would have Pic(P^1) = 0)" and "we have a Zariski covering A^1 cup A^1
of P^1. If Pic were to satisfy the Zariski sheaf condition, then we would have an injection
0 -> Pic(P^1) -> Pic(A^1) x Pic(A^1). However, Pic(P^1) = Z and Pic(A^1) = 0, so this can
not be.").

Conventions mapped to Mathlib:
- For any field `K : Type u`, `𝔸¹_K = Spec K[x]` has Picard group `CommRing.Pic (Polynomial K)`
  and `𝔾_{m,K} = Spec K[x, x⁻¹]` has Picard group `CommRing.Pic (LaurentPolynomial K)`.
- Covering `ℙ¹_K = U₀ ∪ U₁` with `U₀ ≅ Spec K[t]`, `U₁ ≅ Spec K[s]`, and
  `U₀ ∩ U₁ ≅ Spec K[t, t⁻¹]` (restriction `res₀ : K[t] →+* K[t, t⁻¹]` sending `X ↦ T 1` and
  `res₁ : K[s] →+* K[t, t⁻¹]` sending `X ↦ T (-1)`), the Čech cohomology group
  `H¹({U₀, U₁}, Oˣ)` (= `Pic(ℙ¹_K)` since `Pic(U₀) = Pic(U₁) = 0`) is defined as the quotient
  `PicP1 K := (LaurentPolynomial K)ˣ ⧸ coboundarySubgroup K`.
- Zariski sheafness on a scheme `X : Scheme.{u}` uses `Presheaf.IsSheaf (Opens.grothendieckTopology X)`.

Statement:
For any universe `u` and any field `K : Type u`:
1. `Pic(𝔸¹_K) = 0` and `Pic(𝔾_{m,K}) = 0`: `Subsingleton (CommRing.Pic (Polynomial K))` and
   `Subsingleton (CommRing.Pic (LaurentPolynomial K))`.
2. `Pic(ℙ¹_K) ≅ ℤ`: `Nonempty (PicP1 K ≃* Multiplicative ℤ)`, and the tautological class
   `[T 1]` (corresponding to `O(1)`) is nontrivial in `PicP1 K`.
3. No injective map exists from `PicP1 K` to `CommRing.Pic (Polynomial K) × CommRing.Pic (Polynomial K)`.
4. Zariski sheaf obstruction: for every scheme `X : Scheme.{u}`, every Zariski open cover
   `U₀, U₁ : X.Opens` with `U₀ ⊔ U₁ = ⊤`, and every presheaf `F : X.Opensᵒᵖ ⥤ Type u`:
   - if `Presheaf.IsSheaf (Opens.grothendieckTopology X) F`, then the restriction map
     `s ↦ (F.map (homOfLE le_top).op s, F.map (homOfLE le_top).op s)` is injective;
   - consequently, if `F.obj (op ⊤) ≃ PicP1 K`, `F.obj (op U₀) ≃ CommRing.Pic (Polynomial K)`,
     and `F.obj (op U₁) ≃ CommRing.Pic (Polynomial K)`, then
     `¬ Presheaf.IsSheaf (Opens.grothendieckTopology X) F`.

What is not stated:
This formalizes the counterexample showing `CH¹ = Pic` is not a Zariski sheaf via `ℙ¹_K = 𝔸¹_K ∪ 𝔸¹_K`.
It does not construct the scheme `ℙ¹_K` directly from `Scheme.GlueData`, nor does it treat higher
Chow groups `CHⁿ` (`n ≥ 2`) or other Grothendieck topologies.

Credit: @yhay81
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace OMA.S_mo_370188

noncomputable def res₀ (K : Type u) [Field K] : Polynomial K →+* LaurentPolynomial K :=
  Polynomial.toLaurent

noncomputable def res₁ (K : Type u) [Field K] : Polynomial K →+* LaurentPolynomial K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

noncomputable def coboundarySubgroup (K : Type u) [Field K] : Subgroup (LaurentPolynomial K)ˣ :=
  Subgroup.map (Units.map (res₀ K).toMonoidHom) ⊤ ⊔
  Subgroup.map (Units.map (res₁ K).toMonoidHom) ⊤

abbrev PicP1 (K : Type u) [Field K] : Type u :=
  (LaurentPolynomial K)ˣ ⧸ coboundarySubgroup K

noncomputable def TUnit (K : Type u) [Field K] (n : ℤ) : (LaurentPolynomial K)ˣ where
  val := LaurentPolynomial.T n
  inv := LaurentPolynomial.T (-n)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

theorem main : ∀ (K : Type u) [Field K], Subsingleton (CommRing.Pic (Polynomial K)) ∧ Subsingleton (CommRing.Pic (LaurentPolynomial K)) ∧ Nonempty (PicP1 K ≃* Multiplicative ℤ) ∧ (QuotientGroup.mk (TUnit K 1) : PicP1 K) ≠ 1 ∧ (¬ ∃ f : PicP1 K → CommRing.Pic (Polynomial K) × CommRing.Pic (Polynomial K), Function.Injective f) ∧ (∀ (X : Scheme.{u}) (U₀ U₁ : X.Opens), U₀ ⊔ U₁ = ⊤ → ∀ (F : X.Opensᵒᵖ ⥤ Type u), (Presheaf.IsSheaf (Opens.grothendieckTopology X) F → Function.Injective (fun s : F.obj (op ⊤) => (F.map (homOfLE (le_top : U₀ ≤ ⊤)).op s, F.map (homOfLE (le_top : U₁ ≤ ⊤)).op s))) ∧ (Nonempty (F.obj (op ⊤) ≃ PicP1 K) → Nonempty (F.obj (op U₀) ≃ CommRing.Pic (Polynomial K)) → Nonempty (F.obj (op U₁) ≃ CommRing.Pic (Polynomial K)) → ¬ Presheaf.IsSheaf (Opens.grothendieckTopology X) F)) := by sorry

end OMA.S_mo_370188
