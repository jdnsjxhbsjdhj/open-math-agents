import Mathlib

/-!
# The Inertia–Deligne Group `𝔾_a ⋊ I_K` and Splitting over Wild Inertia

Source: https://mathoverflow.net/questions/501856 (question body asking about
the inertia–Deligne group sitting in an extension of the inertia group `I_K`
by a rationalized additive group `𝔾_a`, split over wild inertia).

Model the inertia group by a group `I`, the rationalized additive group by
`(A, +)` (a `K`-module / additive abelian group), and the cyclotomic action
by `χ : I →* MulAut (Multiplicative A)` (or directly a homomorphism
`χ : I →* Kˣ` acting on `K` by scalar multiplication). This statement
formalizes:
1. **Exact semidirect-product extension:** for any commutative ring `K`, group
   `I`, and character `χ : I →* Kˣ`, the action `φ : I →* MulAut (Multiplicative K)`
   given by `φ g x := Multiplicative.ofAdd ((χ g).1 * x.toAdd)` yields a
   semidirect product `ID := SemidirectProduct (Multiplicative K) I φ` sitting
   in a split short exact sequence `1 → Multiplicative K → ID → I → 1`.
2. **Cyclotomic conjugation formula:** in `ID`, for every `g : I` and `t : K`,
   `inr g * inl (ofAdd t) * (inr g)⁻¹ = inl (ofAdd ((χ g).1 * t))` (the exact
   Weil–Deligne relation `g N g⁻¹ = χ(g) N`!).
3. **Splitting over wild inertia `P ≤ I`:** on any subgroup `P : Subgroup I`
   contained in `χ.ker` (where `χ` is trivial, as for wild inertia `P_K`!),
   the restriction of `ID` over `P` is isomorphic to the direct product
   `Multiplicative K × P`!

What is not formalized: Scholze's motivic geometrization of local Langlands,
the pro-algebraic rationalized additive group, or the Weil–Deligne equivalence.

Credit: @yhay81
-/

namespace OMA.S_mo_501856

theorem main : ∀ (K I : Type) [CommRing K] [Group I] (χ : I →* Kˣ), let φ : I →* MulAut (Multiplicative K) := { toFun := fun g ↦ { toFun := fun x ↦ Multiplicative.ofAdd ((χ g).1 * Multiplicative.toAdd x), invFun := fun x ↦ Multiplicative.ofAdd ((χ g)⁻¹.1 * Multiplicative.toAdd x), left_inv := fun x ↦ by simp only [toAdd_ofAdd, ← mul_assoc]; have h : (χ g)⁻¹.1 * (χ g).1 = 1 := congrArg Units.val (inv_mul_cancel (χ g)); rw [h, one_mul, ofAdd_toAdd], right_inv := fun x ↦ by simp only [toAdd_ofAdd, ← mul_assoc]; have h : (χ g).1 * (χ g)⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel (χ g)); rw [h, one_mul, ofAdd_toAdd], map_mul' := fun x y ↦ by simp [mul_add, ofAdd_add] }, map_one' := by ext x; simp, map_mul' := fun g h ↦ by ext x; simp [mul_assoc] }; (Function.Injective (SemidirectProduct.inl : Multiplicative K →* SemidirectProduct (Multiplicative K) I φ) ∧ Function.Surjective (SemidirectProduct.rightHom : SemidirectProduct (Multiplicative K) I φ →* I) ∧ (∀ (g : I) (t : K), (SemidirectProduct.inr g : SemidirectProduct (Multiplicative K) I φ) * SemidirectProduct.inl (Multiplicative.ofAdd t) * (SemidirectProduct.inr g : SemidirectProduct (Multiplicative K) I φ)⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd ((χ g).1 * t)))) ∧ (∀ P : Subgroup I, P ≤ χ.ker → Nonempty ({x : SemidirectProduct (Multiplicative K) I φ // x.right ∈ P} ≃ (Multiplicative K × P)) ∧ ∀ (x y : SemidirectProduct (Multiplicative K) I φ), x.right ∈ P → y.right ∈ P → (x * y).left = x.left * y.left ∧ (x * y).right = x.right * y.right) := by sorry

end OMA.S_mo_501856
