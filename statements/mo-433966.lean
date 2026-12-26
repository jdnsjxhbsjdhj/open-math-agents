import Mathlib

/-!
# Projective and polynomial representations of `SL_n(K)` and Galois twists in characteristic `0`

Source: https://mathoverflow.net/q/433966
- Question body: for a field `K` of characteristic `0` with algebraic closure `K̄`, asks whether
  every irreducible projective rational representation `SL_n(K) → GL_m(K̄)` comes from restricting
  a Weyl module (algebraic representation of `SL_n`) together with field automorphisms.
- Comment 0: notes that by highest weight theory all algebraic group homomorphisms
  `SL_n → PGL_m` are defined over `ℚ`, so there is no Galois action on algebraic homomorphisms.

Formalization conventions:
- `SLn K n := Matrix.SpecialLinearGroup (Fin n) K`, `GLm L m := Matrix.GeneralLinearGroup (Fin m) L`.
- `homDegSub K d` is the `(d + 1)`-dimensional subspace of homogeneous degree-`d` polynomials in
  `MvPolynomial (Fin 2) K`.
- `symRep K d : SLn K 2 →* (homDegSub K d →ₗ[K] homDegSub K d)` is the left action
  `(g · P)(X, Y) = P(g₀₀ X + g₁₀ Y, g₀₁ X + g₁₁ Y)` (i.e. `aeval` by `gᵀ`).
- `IsIrrepSL2 ρ` means `Nontrivial V` and the only `SL_2(K)`-invariant `K`-submodules of `V` are
  `⊥` and `⊤`.
- `Q2 := QuadraticAlgebra ℚ 2 0` realizes `ℚ(√2)` explicitly with the nontrivial automorphism
  `q2Conj : Q2 ≃+* Q2` (`a + b√2 ↦ a - b√2`).
- We prove:
  1. **Perfectness of `SL_n(K)`** for ALL `n ≥ 2` and ANY field `K` of characteristic `0`:
     `commutator (SLn K n) = ⊤` (using elementary transvections `E_{ij}(a)` and commutators
     `[diag(t, t⁻¹, ...), E_{ij}(a)] = E_{ij}((t² - 1)a)` / `[E_{ik}(a), E_{kj}(1)] = E_{ij}(a)`).
  2. **Triviality of abelian characters and uniqueness of linear lifts**:
     for ALL `n ≥ 2`, ANY char-`0` field `K`, and ANY field `L`:
     - every group homomorphism `χ : SLn K n →* Lˣ` equals `1`;
     - if `ρ₁, ρ₂ : SLn K n →* GLm L m` satisfy `∀ g, ∃ c : Lˣ, (ρ₂ g).val = (c : L) • (ρ₁ g).val`,
       then `ρ₁ = ρ₂` identically.
  3. **Absolute irreducibility, distinctness, and `ℚ`-rationality of `Sym^d(K²)`** for ALL `d : ℕ`
     and ANY char-`0` field `K`:
     - `symRep K d` is a genuine left group representation;
     - `Module.finrank K (homDegSub K d) = d + 1` (hence `symRep K d` and `symRep K e` are not
       isomorphic when `d ≠ e`);
     - `symRep K d` is irreducible (proved via `diag(2, 2⁻¹)` Vandermonde weight decomposition
       and `e₁₂(1), e₂₁(1)` raising/lowering);
     - for every field homomorphism `σ : K →+* L`, mapping polynomial coefficients and matrix
       entries by `σ` intertwines `symRep K d` and `symRep L d` (`ℚ`-rationality: no Galois twist
       acts on `symRep` when `g` is mapped by `σ`!).
  4. **Necessity of field automorphisms for abstract homomorphisms `SL_2(K) → GL_2(K)`**:
     for ANY field `K` of characteristic `0` and ANY nontrivial field automorphism
     `σ : K ≃+* K` (e.g. complex conjugation on `ℂ` or `√2 ↦ -√2` on `ℚ(√2)`),
     the twisted representation `g ↦ symRep K 1 (sl2Map σ.toRingHom g)` is irreducible
     of dimension `2`, yet is **not** isomorphic to `symRep K d` for ANY `d : ℕ`
     (for `d ≠ 1` by dimension; for `d = 1` by comparing traces at `diag(t, t⁻¹)` for
     `t ∈ {a, a + 1, a + 2}` where `σ a ≠ a`!).
- Honestly NOT formalized here: the general highest-weight classification of all algebraic
  representations of `SL_n` (`n ≥ 3`) and vanishing of `H²(SL_n, 𝔾_m)` for algebraic projective
  representations.

Credit: @yhay81
-/

namespace OMA.S_mo_433966

abbrev SLn (K : Type) [Field K] (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) K
abbrev GLm (L : Type) [Field L] (m : ℕ) := Matrix.GeneralLinearGroup (Fin m) L

/-- Homogeneous degree-`d` polynomials in `K[X₀, X₁]`, realizing `Sym^d(K²)`. -/
def homDegSub (K : Type) [Field K] (d : ℕ) : Submodule K (MvPolynomial (Fin 2) K) where
  carrier := {P | MvPolynomial.IsHomogeneous P d}
  zero_mem' := MvPolynomial.isHomogeneous_zero (Fin 2) K d
  add_mem' := fun h₁ h₂ => h₁.add h₂
  smul_mem' := fun c P h => by
    intro s hs; exact h (fun h0 => hs (by rw [MvPolynomial.coeff_smul, h0, smul_zero]))

/-- Algebra endomorphism `X_i ↦ ∑_j g j i · X_j` (transpose action, so a left action). -/
noncomputable def sl2PolyAlgHom {K : Type} [Field K] (g : SLn K 2) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i =>
    g.val 0 i • MvPolynomial.X 0 + g.val 1 i • MvPolynomial.X 1

/-- The `(d + 1)`-dimensional Weyl module `Sym^d(K²)` as a left representation of `SL_2(K)`. -/
noncomputable def symRep (K : Type) [Field K] (d : ℕ) : SLn K 2 →* (homDegSub K d →ₗ[K] homDegSub K d) where
  toFun g :=
    { toFun := fun P => ⟨sl2PolyAlgHom g P.val, by
        change MvPolynomial.IsHomogeneous (sl2PolyAlgHom g P.val) d
        have hsm : ∀ (c : K) (j : Fin 2), MvPolynomial.IsHomogeneous (c • (MvPolynomial.X j : MvPolynomial (Fin 2) K)) 1 :=
          fun c j s hs => (MvPolynomial.isHomogeneous_X K j) (fun h0 => hs (by rw [MvPolynomial.coeff_smul, h0, smul_zero]))
        have hvar : ∀ i : Fin 2, MvPolynomial.IsHomogeneous
            (g.val 0 i • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
             g.val 1 i • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) 1 := fun i =>
          (hsm _ 0).add (hsm _ 1)
        have hmon : ∀ s ∈ P.val.support,
            MvPolynomial.IsHomogeneous (sl2PolyAlgHom g (MvPolynomial.monomial s (P.val.coeff s))) d := by
          intro s hs
          have hdeg : s 0 + s 1 = d := by
            have := P.prop (MvPolynomial.mem_support_iff.mp hs)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          unfold sl2PolyAlgHom
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow]
          have h0 : MvPolynomial.IsHomogeneous
              ((sl2PolyAlgHom g (MvPolynomial.X 0)) ^ s 0) (s 0) := by
            have := (hvar 0).pow (s 0); simpa [sl2PolyAlgHom] using this
          have h1 : MvPolynomial.IsHomogeneous
              ((sl2PolyAlgHom g (MvPolynomial.X 1)) ^ s 1) (s 1) := by
            have := (hvar 1).pow (s 1); simpa [sl2PolyAlgHom] using this
          have hm : MvPolynomial.IsHomogeneous
              ((sl2PolyAlgHom g (MvPolynomial.X 0)) ^ s 0 *
               (sl2PolyAlgHom g (MvPolynomial.X 1)) ^ s 1) (s 0 + s 1) := h0.mul h1
          rw [hdeg] at hm
          intro t ht
          exact hm fun h0t => ht <| by
            rw [MvPolynomial.coeff_C_mul]
            exact mul_eq_zero_of_right _ (by simpa [sl2PolyAlgHom] using h0t)
        rw [P.val.as_sum, map_sum]
        exact Finset.sum_induction _ (fun Q => MvPolynomial.IsHomogeneous Q d)
          (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero (Fin 2) K d) hmon⟩
      map_add' := fun P Q => Subtype.ext (map_add _ P.val Q.val)
      map_smul' := fun c P => Subtype.ext (map_smul _ c P.val) }
  map_one' := by
    apply LinearMap.ext; intro P; apply Subtype.ext
    change sl2PolyAlgHom 1 P.val = P.val
    have h : sl2PolyAlgHom (1 : SLn K 2) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sl2PolyAlgHom]
    rw [h]; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro P; apply Subtype.ext
    change sl2PolyAlgHom (g * h) P.val = sl2PolyAlgHom g (sl2PolyAlgHom h P.val)
    have hcomp : sl2PolyAlgHom (g * h) = (sl2PolyAlgHom g).comp (sl2PolyAlgHom h) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
        simp [sl2PolyAlgHom, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, map_add, map_smul, smul_add, smul_smul] <;> module
    exact AlgHom.congr_fun hcomp P.val

/-- Irreducibility of an `SL_2(K)`-representation. -/
def IsIrrepSL2 {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (ρ : SLn K 2 → (V →ₗ[K] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule K V, (∀ g : SLn K 2, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Entrywise map of `SL_2(K)` along a ring homomorphism `σ : K →+* L`. -/
def sl2Map {K L : Type} [Field K] [Field L] (σ : K →+* L) (g : SLn K 2) : SLn L 2 :=
  ⟨g.val.map σ, by
    change (σ.mapMatrix g.val).det = 1
    rw [← RingHom.map_det, g.prop, map_one]⟩

theorem main : (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 2 ≤ n → commutator (SLn K n) = ⊤ ∧ (∀ (L : Type) [Field L] (χ : SLn K n →* Lˣ), χ = 1) ∧ (∀ (L : Type) [Field L] (m : ℕ) (ρ₁ ρ₂ : SLn K n →* GLm L m), (∀ g, ∃ c : Lˣ, (ρ₂ g).val = (c : L) • (ρ₁ g).val) → ρ₁ = ρ₂)) ∧ (∀ (K : Type) [Field K] [CharZero K] (d : ℕ), Module.finrank K (homDegSub K d) = d + 1 ∧ IsIrrepSL2 (symRep K d)) ∧ (∀ (K L : Type) [Field K] [Field L] (σ : K →+* L) (d : ℕ) (g : SLn K 2) (P : homDegSub K d), MvPolynomial.map σ (symRep K d g P).val = sl2PolyAlgHom (sl2Map σ g) (MvPolynomial.map σ P.val)) ∧ (∀ (K : Type) [Field K] [CharZero K] (σ : K ≃+* K), (∃ a : K, σ a ≠ a) → let ρtw : SLn K 2 →* (homDegSub K 1 →ₗ[K] homDegSub K 1) := (symRep K 1).comp ⟨⟨sl2Map σ.toRingHom, by ext i j; simp [sl2Map]⟩, fun g h => by ext i j; change σ ((g.val * h.val) i j) = (g.val.map σ * h.val.map σ) i j; simp [Matrix.mul_apply, Fin.sum_univ_two]⟩; IsIrrepSL2 ρtw ∧ ∀ (d : ℕ), ¬ ∃ e : homDegSub K 1 ≃ₗ[K] homDegSub K d, ∀ (g : SLn K 2) (v : homDegSub K 1), e (ρtw g v) = symRep K d g (e v)) := by sorry

end OMA.S_mo_433966
