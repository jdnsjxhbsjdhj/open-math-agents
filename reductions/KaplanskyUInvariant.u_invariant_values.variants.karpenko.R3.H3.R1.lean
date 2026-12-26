import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-Reduction R1 of Karpenko's Finite Quadric-Tower Anisotropy (`R3.H3`)

This sub-reduction factors `OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.H3`
into three independent components matching Karpenko (2026), Proposition 3.1 and Theorem 7.2:

1. `H1`: Over `K₀ = FractionRing (MvPolynomial (Fin (2 * n + 1)) ℚ)` (`n ≥ 1`), the even Clifford
   algebra of the generic `(2 * n + 1)`-dimensional diagonal form `⟨X_0, ..., X_{2n}⟩` has no
   zero divisors (Karpenko condition (6.1): `ind C₀(φ₀) = 2^n`).
2. `H2`: Single-step preservation of Karpenko condition (7.1) (`ind C₀(φ) ≥ 2^(n - 1)`, i.e.
   `C₀(φ)` either has no zero divisors or is isomorphic to `M_2(D)` for a finite-dimensional
   division algebra `D` of dimension `4 ^ (n - 1)`) across the explicit affine quadric function
   field of any anisotropic diagonal `(2 * n + 2)`-form (`n ≥ 2`).
3. `H3`: Geometric core of Karpenko Theorem 7.2 over normalized pure-quadric towers of
   characteristic `0` starting from any non-degenerate `(2 * n + 1)`-form satisfying condition
   (6.1), with condition (7.1) already supplied at every stage (`n ≥ 4`, `n + 1` and `n + 2`
   not powers of `2`).
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1

open scoped BigOperators
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3

/-- Condition (6.1) for the generic `(2 * n + 1)`-form over `ℚ(X_0, ..., X_{2n})`:
its even Clifford algebra has no zero divisors. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    let R := MvPolynomial (Fin (2 * n + 1)) ℚ
    let K₀ := FractionRing R
    let a₀ : Fin (2 * n + 1) → K₀ := fun j => algebraMap R K₀ (MvPolynomial.X j)
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K₀ a₀))

/-- Single-step preservation of Karpenko's condition (7.1) over the explicit affine quadric
function field of any anisotropic diagonal `(2 * n + 2)`-form. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin (2 * n + 1) → K),
      (∀ i : Fin (2 * n + 1), a i ≠ 0) →
      (NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) ∨
        ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
          (_ : Module.Finite K D) (_ : NoZeroDivisors D),
          Module.finrank K D = 4 ^ (n - 1) ∧
          Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
            Matrix (Fin 2) (Fin 2) D)) →
      ∀ (b : Fin (2 * n + 2) → K),
        (∀ y : Fin (2 * n + 2) → K, (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0) →
        let R := MvPolynomial (Fin (2 * n)) K
        let L := FractionRing R
        let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
          (algebraMap K L (b (Fin.last (2 * n + 1))) +
            ∑ k : Fin (2 * n), algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        let aQ : Fin (2 * n + 1) → Q := fun i => algebraMap K Q (a i)
        NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ)) ∨
        ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra Q D)
          (_ : Module.Finite Q D) (_ : NoZeroDivisors D),
          Module.finrank Q D = 4 ^ (n - 1) ∧
          Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ) ≃ₐ[Q]
            Matrix (Fin 2) (Fin 2) D)

/-- Geometric core of Karpenko Theorem 7.2: anisotropy along any finite pure-quadric tower of
characteristic `0` starting from a non-degenerate `(2 * n + 1)`-form with division even Clifford
algebra, given condition (7.1) at every stage. -/
def H3 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    (∀ r : ℕ, 2 ^ r ≠ n + 1) → (∀ r : ℕ, 2 ^ r ≠ n + 2) →
    ∀ (s : ℕ) (K : Fin (s + 1) → Type) [∀ i : Fin (s + 1), Field (K i)]
      [∀ i : Fin (s + 1), CharZero (K i)]
      (f : ∀ t : Fin s, K t.castSucc →+* K t.succ)
      (a : ∀ i : Fin (s + 1), Fin (2 * n + 1) → K i),
      (∀ j : Fin (2 * n + 1), a 0 j ≠ 0) →
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K 0) (a 0))) →
      (∀ (t : Fin s) (j : Fin (2 * n + 1)), a t.succ j = f t (a t.castSucc j)) →
      (∀ t : Fin s,
        ∃ (b : Fin (2 * n + 2) → K t.castSucc),
          (∀ y : Fin (2 * n + 2) → K t.castSucc,
            (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (2 * n)) (K t.castSucc)
          let L := FractionRing R
          let δ : L := - (algebraMap (K t.castSucc) L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
            (algebraMap (K t.castSucc) L (b (Fin.last (2 * n + 1))) +
              ∑ k : Fin (2 * n), algebraMap (K t.castSucc) L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K t.succ ≃+* Q,
            ∀ x : K t.castSucc, e (f t x) = algebraMap (K t.castSucc) Q x) →
      (∀ i : Fin (s + 1),
        NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K i) (a i))) ∨
        ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra (K i) D)
          (_ : Module.Finite (K i) D) (_ : NoZeroDivisors D),
          Module.finrank (K i) D = 4 ^ (n - 1) ∧
          Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K i) (a i)) ≃ₐ[K i]
            Matrix (Fin 2) (Fin 2) D)) →
      ∀ x : Fin (2 * n + 1) → K (Fin.last s),
        (∑ j : Fin (2 * n + 1), a (Fin.last s) j * x j ^ 2) = 0 → x = 0

lemma charZero_of_ringHom {K L : Type*} [Ring K] [Ring L] [CharZero K]
    (f : K →+* L) (hf : Function.Injective f) : CharZero L := by
  refine ⟨fun a b h => ?_⟩
  exact Nat.cast_injective (R := K) (hf (by simpa only [map_natCast] using h))

private lemma quadric_radicand_not_sq_even (n : ℕ) (hn : 1 ≤ n) {K : Type*} [Field K]
    [NeZero (2 : K)] (b : Fin (2 * n + 2) → K) (hb : ∀ j : Fin (2 * n + 2), b j ≠ 0) :
    let R := MvPolynomial (Fin (2 * n)) K
    let L := FractionRing R
    let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
      (algebraMap K L (b (Fin.last (2 * n + 1))) +
        ∑ k : Fin (2 * n), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  revert b hb
  rw [hm]
  exact fun b hb => quadric_radicand_not_sq_gen m b hb

private noncomputable def mvPolyRingEquiv {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] {d₁ d₂ : ℕ}
    (e : K₁ ≃+* K₂) (hd : d₁ = d₂) :
    MvPolynomial (Fin d₁) K₁ ≃+* MvPolynomial (Fin d₂) K₂ :=
  (MvPolynomial.mapEquiv (Fin d₁) e).trans (MvPolynomial.renameEquiv K₂ (finCongr hd)).toRingEquiv

private lemma mvPolyRingEquiv_C {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] {d₁ d₂ : ℕ}
    (e : K₁ ≃+* K₂) (hd : d₁ = d₂) (c : K₁) :
    mvPolyRingEquiv e hd (MvPolynomial.C c) = MvPolynomial.C (e c) := by
  simp [mvPolyRingEquiv]

private lemma mvPolyRingEquiv_X {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] {d₁ d₂ : ℕ}
    (e : K₁ ≃+* K₂) (hd : d₁ = d₂) (k : Fin d₁) :
    mvPolyRingEquiv e hd (MvPolynomial.X k) = MvPolynomial.X (k.cast hd) := by
  simp [mvPolyRingEquiv]

private noncomputable def fracMvPolyRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂] {d₁ d₂ : ℕ}
    (e : K₁ ≃+* K₂) (hd : d₁ = d₂) :
    FractionRing (MvPolynomial (Fin d₁) K₁) ≃+* FractionRing (MvPolynomial (Fin d₂) K₂) :=
  let R₁ := MvPolynomial (Fin d₁) K₁
  let R₂ := MvPolynomial (Fin d₂) K₂
  let F₁ := FractionRing R₁
  let F₂ := FractionRing R₂
  let eR := mvPolyRingEquiv e hd
  let g1 : R₁ →+* F₂ := (algebraMap R₂ F₂).comp (eR : R₁ →+* R₂)
  let g2 : R₂ →+* F₁ := (algebraMap R₁ F₁).comp (eR.symm : R₂ →+* R₁)
  let h1 : Function.Injective g1 := (IsFractionRing.injective R₂ F₂).comp eR.injective
  let h2 : Function.Injective g2 := (IsFractionRing.injective R₁ F₁).comp eR.symm.injective
  let toF : F₁ →+* F₂ := IsFractionRing.lift h1
  let invF : F₂ →+* F₁ := IsFractionRing.lift h2
  have hleft : invF.comp toF = RingHom.id F₁ :=
    IsLocalization.ringHom_ext (nonZeroDivisors R₁) (RingHom.ext fun p => by
      change IsFractionRing.lift h2 (IsFractionRing.lift h1 (algebraMap R₁ F₁ p)) =
        algebraMap R₁ F₁ p
      rw [IsFractionRing.lift_algebraMap (g := g1) h1 p]
      change IsFractionRing.lift h2 (algebraMap R₂ F₂ (eR p)) = algebraMap R₁ F₁ p
      rw [IsFractionRing.lift_algebraMap (g := g2) h2 (eR p)]
      change algebraMap R₁ F₁ (eR.symm (eR p)) = algebraMap R₁ F₁ p
      rw [RingEquiv.symm_apply_apply])
  have hright : toF.comp invF = RingHom.id F₂ :=
    IsLocalization.ringHom_ext (nonZeroDivisors R₂) (RingHom.ext fun p => by
      change IsFractionRing.lift h1 (IsFractionRing.lift h2 (algebraMap R₂ F₂ p)) =
        algebraMap R₂ F₂ p
      rw [IsFractionRing.lift_algebraMap (g := g2) h2 p]
      change IsFractionRing.lift h1 (algebraMap R₁ F₁ (eR.symm p)) = algebraMap R₂ F₂ p
      rw [IsFractionRing.lift_algebraMap (g := g1) h1 (eR.symm p)]
      change algebraMap R₂ F₂ (eR (eR.symm p)) = algebraMap R₂ F₂ p
      rw [RingEquiv.apply_symm_apply])
  { toFun := toF
    invFun := invF
    left_inv := fun x => congrArg (fun g : F₁ →+* F₁ => g x) hleft
    right_inv := fun x => congrArg (fun g : F₂ →+* F₂ => g x) hright
    map_mul' := toF.map_mul'
    map_add' := toF.map_add' }

private lemma fracMvPolyRingEquiv_algebraMap_poly {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {d₁ d₂ : ℕ} (e : K₁ ≃+* K₂) (hd : d₁ = d₂) (p : MvPolynomial (Fin d₁) K₁) :
    fracMvPolyRingEquiv e hd (algebraMap (MvPolynomial (Fin d₁) K₁) _ p) =
      algebraMap (MvPolynomial (Fin d₂) K₂) _ (mvPolyRingEquiv e hd p) := by
  let R₁ := MvPolynomial (Fin d₁) K₁
  let R₂ := MvPolynomial (Fin d₂) K₂
  let F₁ := FractionRing R₁
  let F₂ := FractionRing R₂
  let eR := mvPolyRingEquiv e hd
  let g1 : R₁ →+* F₂ := (algebraMap R₂ F₂).comp (eR : R₁ →+* R₂)
  have h1 : Function.Injective g1 := (IsFractionRing.injective R₂ F₂).comp eR.injective
  change IsFractionRing.lift h1 (algebraMap R₁ F₁ p) = g1 p
  exact IsFractionRing.lift_algebraMap (g := g1) h1 p

private lemma fracMvPolyRingEquiv_algebraMap_scalar {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {d₁ d₂ : ℕ} (e : K₁ ≃+* K₂) (hd : d₁ = d₂) (c : K₁) :
    fracMvPolyRingEquiv e hd (algebraMap K₁ (FractionRing (MvPolynomial (Fin d₁) K₁)) c) =
      algebraMap K₂ (FractionRing (MvPolynomial (Fin d₂) K₂)) (e c) := by
  change fracMvPolyRingEquiv e hd
    (algebraMap (MvPolynomial (Fin d₁) K₁) _ (MvPolynomial.C c)) =
    algebraMap (MvPolynomial (Fin d₂) K₂) _ (MvPolynomial.C (e c))
  rw [fracMvPolyRingEquiv_algebraMap_poly, mvPolyRingEquiv_C]

private def quadraticAlgebraRingEquiv {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂]
    (e : L₁ ≃+* L₂) {δ₁ : L₁} {δ₂ : L₂} (hδ : e δ₁ = δ₂) :
    QuadraticAlgebra L₁ δ₁ 0 ≃+* QuadraticAlgebra L₂ δ₂ 0 where
  toFun z := ⟨e z.re, e z.im⟩
  invFun z := ⟨e.symm z.re, e.symm z.im⟩
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp
  map_add' x y := by
    ext <;> simp
  map_mul' x y := by
    ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul, hδ]
    · simp only [QuadraticAlgebra.im_mul, map_add, map_mul, map_zero, zero_mul, add_zero]

private noncomputable def quadricEquivOfRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {d₁ d₂ : ℕ} (e : K₁ ≃+* K₂) (hd : d₁ = d₂) (b₁ : Fin (d₁ + 2) → K₁) :
    let R₁ := MvPolynomial (Fin d₁) K₁
    let L₁ := FractionRing R₁
    let δ₁ : L₁ := - (algebraMap K₁ L₁ (b₁ (Fin.castSucc (Fin.last d₁))))⁻¹ *
      (algebraMap K₁ L₁ (b₁ (Fin.last (d₁ + 1))) +
        ∑ k : Fin d₁, algebraMap K₁ L₁ (b₁ k.castSucc.castSucc) *
          (algebraMap R₁ L₁ (MvPolynomial.X k)) ^ 2)
    let b₂ : Fin (d₂ + 2) → K₂ := fun j => e (b₁ (j.cast (by omega)))
    let R₂ := MvPolynomial (Fin d₂) K₂
    let L₂ := FractionRing R₂
    let δ₂ : L₂ := - (algebraMap K₂ L₂ (b₂ (Fin.castSucc (Fin.last d₂))))⁻¹ *
      (algebraMap K₂ L₂ (b₂ (Fin.last (d₂ + 1))) +
        ∑ k : Fin d₂, algebraMap K₂ L₂ (b₂ k.castSucc.castSucc) *
          (algebraMap R₂ L₂ (MvPolynomial.X k)) ^ 2)
    QuadraticAlgebra L₁ δ₁ 0 ≃+* QuadraticAlgebra L₂ δ₂ 0 := by
  dsimp only
  refine quadraticAlgebraRingEquiv (fracMvPolyRingEquiv e hd) ?_
  have hcast1 : (Fin.castSucc (Fin.last d₂)).cast (by omega : d₂ + 2 = d₁ + 2) =
      Fin.castSucc (Fin.last d₁) := by ext; simp [hd]
  have hcast2 : (Fin.last (d₂ + 1)).cast (by omega : d₂ + 2 = d₁ + 2) =
      Fin.last (d₁ + 1) := by ext; simp [hd]
  simp only [map_mul, map_neg, map_inv₀, map_add, map_sum, map_pow,
    fracMvPolyRingEquiv_algebraMap_scalar, fracMvPolyRingEquiv_algebraMap_poly,
    mvPolyRingEquiv_X, hcast1, hcast2]
  congr 1
  congr 1
  refine Fintype.sum_equiv (finCongr hd) _ _ (fun k => ?_)
  have hcastk : ((finCongr hd k).castSucc.castSucc).cast (by omega : d₂ + 2 = d₁ + 2) =
      k.castSucc.castSucc := by ext; simp
  simp [hcastk]

private lemma quadricEquivOfRingEquiv_algebraMap {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    {d₁ d₂ : ℕ} (e : K₁ ≃+* K₂) (hd : d₁ = d₂) (b₁ : Fin (d₁ + 2) → K₁) (x : K₁) :
    quadricEquivOfRingEquiv e hd b₁ (algebraMap K₁ _ x) = algebraMap K₂ _ (e x) := by
  ext
  · change fracMvPolyRingEquiv e hd (algebraMap K₁ _ x) = algebraMap K₂ _ (e x)
    exact fracMvPolyRingEquiv_algebraMap_scalar e hd x
  · change fracMvPolyRingEquiv e hd 0 = 0
    exact map_zero _

private noncomputable def cliffordEvenRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂] {d : ℕ}
    (e : K₁ ≃+* K₂) (a₁ : Fin d → K₁) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares K₁ a₁) ≃+*
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares K₂ (fun i => e (a₁ i))) := by
  let Q₁ := QuadraticMap.weightedSumSquares K₁ a₁
  let Q₂ := QuadraticMap.weightedSumSquares K₂ (fun i => e (a₁ i))
  let C₁ := CliffordAlgebra.even Q₁
  let C₂ := CliffordAlgebra.even Q₂
  have hQ : ∀ v : Fin d → K₁, Q₂ (fun i => e (v i)) = e (Q₁ v) := by
    intro v
    simp only [Q₁, Q₂, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, map_sum, map_mul]
  letI alg₁₂ : Algebra K₁ C₂ := Algebra.compHom C₂ e.toRingHom
  letI alg₂₁ : Algebra K₂ C₁ := Algebra.compHom C₁ e.symm.toRingHom
  have hsmul₁₂ : ∀ (r : K₁) (x : C₂), r • x = (e r) • x := fun _ _ => rfl
  have hsmul₂₁ : ∀ (r : K₂) (x : C₁), r • x = (e.symm r) • x := fun _ _ => rfl
  let eh₁ : CliffordAlgebra.EvenHom Q₁ C₂ :=
    { bilin :=
        LinearMap.mk₂ K₁
          (fun u v => (CliffordAlgebra.even.ι Q₂).bilin (fun i => e (u i)) (fun i => e (v i)))
          (fun u₁ u₂ v => by
            have hadd : (fun i => e ((u₁ + u₂) i)) = (fun i => e (u₁ i)) + (fun i => e (u₂ i)) := by
              funext i; exact map_add e _ _
            rw [hadd, map_add, LinearMap.add_apply])
          (fun r u v => by
            have hsm : (fun i => e ((r • u) i)) = (e r) • (fun i => e (u i)) := by
              funext i; exact map_mul e _ _
            rw [hsm, map_smul, LinearMap.smul_apply, hsmul₁₂])
          (fun u v₁ v₂ => by
            have hadd : (fun i => e ((v₁ + v₂) i)) = (fun i => e (v₁ i)) + (fun i => e (v₂ i)) := by
              funext i; exact map_add e _ _
            rw [hadd, map_add])
          (fun r u v => by
            have hsm : (fun i => e ((r • v) i)) = (e r) • (fun i => e (v i)) := by
              funext i; exact map_mul e _ _
            rw [hsm, map_smul, hsmul₁₂])
      contract := fun v => by
        change (CliffordAlgebra.even.ι Q₂).bilin (fun i => e (v i)) (fun i => e (v i)) =
          algebraMap K₂ C₂ (e (Q₁ v))
        rw [(CliffordAlgebra.even.ι Q₂).contract, hQ]
      contract_mid := fun u v w => by
        change (CliffordAlgebra.even.ι Q₂).bilin (fun i => e (u i)) (fun i => e (v i)) *
            (CliffordAlgebra.even.ι Q₂).bilin (fun i => e (v i)) (fun i => e (w i)) =
          (e (Q₁ v)) • (CliffordAlgebra.even.ι Q₂).bilin (fun i => e (u i)) (fun i => e (w i))
        rw [(CliffordAlgebra.even.ι Q₂).contract_mid, hQ] }
  let hQ' : ∀ v : Fin d → K₂, Q₁ (fun i => e.symm (v i)) = e.symm (Q₂ v) := by
    intro v
    simp only [Q₁, Q₂, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, map_sum, map_mul,
      RingEquiv.symm_apply_apply]
  let eh₂ : CliffordAlgebra.EvenHom Q₂ C₁ :=
    { bilin :=
        LinearMap.mk₂ K₂
          (fun u v => (CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (u i)) (fun i => e.symm (v i)))
          (fun u₁ u₂ v => by
            have hadd : (fun i => e.symm ((u₁ + u₂) i)) =
                (fun i => e.symm (u₁ i)) + (fun i => e.symm (u₂ i)) := by
              funext i; exact map_add e.symm _ _
            rw [hadd, map_add, LinearMap.add_apply])
          (fun r u v => by
            have hsm : (fun i => e.symm ((r • u) i)) = (e.symm r) • (fun i => e.symm (u i)) := by
              funext i; exact map_mul e.symm _ _
            rw [hsm, map_smul, LinearMap.smul_apply, hsmul₂₁])
          (fun u v₁ v₂ => by
            have hadd : (fun i => e.symm ((v₁ + v₂) i)) =
                (fun i => e.symm (v₁ i)) + (fun i => e.symm (v₂ i)) := by
              funext i; exact map_add e.symm _ _
            rw [hadd, map_add])
          (fun r u v => by
            have hsm : (fun i => e.symm ((r • v) i)) = (e.symm r) • (fun i => e.symm (v i)) := by
              funext i; exact map_mul e.symm _ _
            rw [hsm, map_smul, hsmul₂₁])
      contract := fun v => by
        change (CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (v i)) (fun i => e.symm (v i)) =
          algebraMap K₁ C₁ (e.symm (Q₂ v))
        rw [(CliffordAlgebra.even.ι Q₁).contract, hQ']
      contract_mid := fun u v w => by
        change (CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (u i)) (fun i => e.symm (v i)) *
            (CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (v i)) (fun i => e.symm (w i)) =
          (e.symm (Q₂ v)) •
            (CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (u i)) (fun i => e.symm (w i))
        rw [(CliffordAlgebra.even.ι Q₁).contract_mid, hQ'] }
  let f₁ : C₁ →ₐ[K₁] C₂ := CliffordAlgebra.even.lift Q₁ eh₁
  let f₂ : C₂ →ₐ[K₂] C₁ := CliffordAlgebra.even.lift Q₂ eh₂
  let f₂₁ : C₁ →ₐ[K₁] C₁ :=
    { toRingHom := f₂.toRingHom.comp f₁.toRingHom
      commutes' := fun r => by
        change f₂ (f₁ (algebraMap K₁ C₁ r)) = algebraMap K₁ C₁ r
        have h1 : f₁ (algebraMap K₁ C₁ r) = algebraMap K₂ C₂ (e r) := f₁.commutes r
        rw [h1]
        have h2 : f₂ (algebraMap K₂ C₂ (e r)) = algebraMap K₁ C₁ (e.symm (e r)) := f₂.commutes (e r)
        rw [h2, RingEquiv.symm_apply_apply] }
  let f₁₂ : C₂ →ₐ[K₂] C₂ :=
    { toRingHom := f₁.toRingHom.comp f₂.toRingHom
      commutes' := fun r => by
        change f₁ (f₂ (algebraMap K₂ C₂ r)) = algebraMap K₂ C₂ r
        have h2 : f₂ (algebraMap K₂ C₂ r) = algebraMap K₁ C₁ (e.symm r) := f₂.commutes r
        rw [h2]
        have h1 : f₁ (algebraMap K₁ C₁ (e.symm r)) = algebraMap K₂ C₂ (e (e.symm r)) :=
          f₁.commutes (e.symm r)
        rw [h1, RingEquiv.apply_symm_apply] }
  have hleft : f₂₁ = AlgHom.id K₁ C₁ := by
    apply CliffordAlgebra.even.algHom_ext Q₁
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro u v
    change f₂ (f₁ ((CliffordAlgebra.even.ι Q₁).bilin u v)) = (CliffordAlgebra.even.ι Q₁).bilin u v
    rw [CliffordAlgebra.even.lift_ι]
    change f₂ ((CliffordAlgebra.even.ι Q₂).bilin (fun i => e (u i)) (fun i => e (v i))) = _
    rw [CliffordAlgebra.even.lift_ι]
    change (CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (e (u i))) (fun i => e.symm (e (v i))) = _
    simp
  have hright : f₁₂ = AlgHom.id K₂ C₂ := by
    apply CliffordAlgebra.even.algHom_ext Q₂
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro u v
    change f₁ (f₂ ((CliffordAlgebra.even.ι Q₂).bilin u v)) = (CliffordAlgebra.even.ι Q₂).bilin u v
    rw [CliffordAlgebra.even.lift_ι]
    change f₁ ((CliffordAlgebra.even.ι Q₁).bilin (fun i => e.symm (u i)) (fun i => e.symm (v i))) = _
    rw [CliffordAlgebra.even.lift_ι]
    change (CliffordAlgebra.even.ι Q₂).bilin (fun i => e (e.symm (u i))) (fun i => e (e.symm (v i))) = _
    simp
  exact
    { toFun := f₁
      invFun := f₂
      left_inv := fun x => congrArg (fun g : C₁ →ₐ[K₁] C₁ => g x) hleft
      right_inv := fun x => congrArg (fun g : C₂ →ₐ[K₂] C₂ => g x) hright
      map_mul' := f₁.map_mul'
      map_add' := f₁.map_add' }

private structure FieldStage (n : ℕ) where
  K : Type
  instField : Field K
  instCharZero : CharZero K
  a : Fin (2 * n + 1) → K

private def stageEquiv {n : ℕ} {S₁ S₂ : FieldStage n} (h : S₁ = S₂) :
    letI : Field S₁.K := S₁.instField
    letI : Field S₂.K := S₂.instField
    S₁.K ≃+* S₂.K := by
  subst h
  letI : Field S₁.K := S₁.instField
  exact RingEquiv.refl S₁.K

private lemma stageEquiv_a {n : ℕ} {S₁ S₂ : FieldStage n} (h : S₁ = S₂) (j : Fin (2 * n + 1)) :
    stageEquiv h (S₁.a j) = S₂.a j := by
  subst h
  rfl

private lemma quadric_step_of_equiv {n : ℕ} {K₁ K₂ K₁' K₂' : Type}
    [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    (e1 : K₁' ≃+* K₁) (e2 : K₂' ≃+* K₂)
    (f : K₁ →+* K₂) (f' : K₁' →+* K₂')
    (hcomm : ∀ x : K₁', e2 (f' x) = f (e1 x))
    (b : Fin (2 * n + 2) → K₁)
    (hb_an : ∀ y : Fin (2 * n + 2) → K₁, (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0)
    (e : K₂ ≃+* QuadraticAlgebra (FractionRing (MvPolynomial (Fin (2 * n)) K₁))
      (- (algebraMap K₁ (FractionRing (MvPolynomial (Fin (2 * n)) K₁))
          (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
        (algebraMap K₁ (FractionRing (MvPolynomial (Fin (2 * n)) K₁)) (b (Fin.last (2 * n + 1))) +
          ∑ k : Fin (2 * n),
            algebraMap K₁ (FractionRing (MvPolynomial (Fin (2 * n)) K₁)) (b k.castSucc.castSucc) *
              (algebraMap (MvPolynomial (Fin (2 * n)) K₁)
                (FractionRing (MvPolynomial (Fin (2 * n)) K₁)) (MvPolynomial.X k)) ^ 2)) 0)
    (he : ∀ x : K₁, e (f x) = algebraMap K₁ _ x) :
    ∃ (b' : Fin (2 * n + 2) → K₁'),
      (∀ y : Fin (2 * n + 2) → K₁', (∑ j : Fin (2 * n + 2), b' j * y j ^ 2) = 0 → y = 0) ∧
      let R := MvPolynomial (Fin (2 * n)) K₁'
      let L := FractionRing R
      let δ : L := - (algebraMap K₁' L (b' (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
        (algebraMap K₁' L (b' (Fin.last (2 * n + 1))) +
          ∑ k : Fin (2 * n), algebraMap K₁' L (b' k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∃ e' : K₂' ≃+* Q, ∀ x : K₁', e' (f' x) = algebraMap K₁' Q x := by
  let b' : Fin (2 * n + 2) → K₁' := fun j => e1.symm (b j)
  have hb'_an : ∀ y : Fin (2 * n + 2) → K₁', (∑ j : Fin (2 * n + 2), b' j * y j ^ 2) = 0 → y = 0 := by
    intro y hy
    have hpre : (∑ j : Fin (2 * n + 2), b j * (e1 (y j)) ^ 2) = 0 := by
      have hmap := congrArg e1 hy
      rw [map_sum, map_zero] at hmap
      have hterm : ∀ j, e1 (b' j * y j ^ 2) = b j * (e1 (y j)) ^ 2 := by
        intro j; rw [map_mul, map_pow]; simp [b']
      simpa only [hterm] using hmap
    have h0 := hb_an (fun j => e1 (y j)) hpre
    funext j
    apply e1.injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun h0 j
  let eQ := quadricEquivOfRingEquiv e1.symm rfl b
  refine ⟨b', hb'_an, (e2.trans e).trans eQ, fun x => ?_⟩
  change eQ (e (e2 (f' x))) = _
  rw [hcomm x, he (e1 x), quadricEquivOfRingEquiv_algebraMap, RingEquiv.symm_apply_apply]
  rfl

private lemma stage_transport {n : ℕ} (P : FieldStage n → Prop) {S₁ S₂ : FieldStage n}
    (h : S₁ = S₂) (h2 : P S₂) : P S₁ :=
  h ▸ h2

set_option maxHeartbeats 800000 in
private lemma collapse_tower (hH2 : H2) (n : ℕ) (hn : 2 ≤ n) :
    ∀ (s : ℕ) (K : Fin (s + 1) → Type) [∀ i : Fin (s + 1), Field (K i)]
      [CharZero (K 0)]
      (f : ∀ t : Fin s, K t.castSucc →+* K t.succ)
      (a : ∀ i : Fin (s + 1), Fin (2 * n + 1) → K i),
      (∀ j : Fin (2 * n + 1), a 0 j ≠ 0) →
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K 0) (a 0))) →
      (∀ (t : Fin s) (j : Fin (2 * n + 1)), a t.succ j = f t (a t.castSucc j)) →
      (∀ t : Fin s,
        Function.Bijective (f t) ∨
        ∃ (b : Fin (2 * n + 2) → K t.castSucc),
          (∀ y : Fin (2 * n + 2) → K t.castSucc,
            (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (2 * n)) (K t.castSucc)
          let L := FractionRing R
          let δ : L := - (algebraMap (K t.castSucc) L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
            (algebraMap (K t.castSucc) L (b (Fin.last (2 * n + 1))) +
              ∑ k : Fin (2 * n), algebraMap (K t.castSucc) L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K t.succ ≃+* Q,
            ∀ x : K t.castSucc, e (f t x) = algebraMap (K t.castSucc) Q x) →
      ∃ (s' : ℕ) (K' : Fin (s' + 1) → Type) (_ : ∀ i : Fin (s' + 1), Field (K' i))
        (_ : ∀ i : Fin (s' + 1), CharZero (K' i))
        (f' : ∀ t : Fin s', K' t.castSucc →+* K' t.succ)
        (a' : ∀ i : Fin (s' + 1), Fin (2 * n + 1) → K' i)
        (ψ : K (Fin.last s) ≃+* K' (Fin.last s')),
        (∀ j : Fin (2 * n + 1), a' 0 j ≠ 0) ∧
        NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K' 0) (a' 0))) ∧
        (∀ (t : Fin s') (j : Fin (2 * n + 1)), a' t.succ j = f' t (a' t.castSucc j)) ∧
        (∀ t : Fin s',
          ∃ (b : Fin (2 * n + 2) → K' t.castSucc),
            (∀ y : Fin (2 * n + 2) → K' t.castSucc,
              (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0) ∧
            let R := MvPolynomial (Fin (2 * n)) (K' t.castSucc)
            let L := FractionRing R
            let δ : L := - (algebraMap (K' t.castSucc) L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
              (algebraMap (K' t.castSucc) L (b (Fin.last (2 * n + 1))) +
                ∑ k : Fin (2 * n), algebraMap (K' t.castSucc) L (b k.castSucc.castSucc) *
                  (algebraMap R L (MvPolynomial.X k)) ^ 2)
            let Q := QuadraticAlgebra L δ 0
            ∃ e : K' t.succ ≃+* Q,
              ∀ x : K' t.castSucc, e (f' t x) = algebraMap (K' t.castSucc) Q x) ∧
        (∀ i : Fin (s' + 1),
          NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K' i) (a' i))) ∨
          ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra (K' i) D)
            (_ : Module.Finite (K' i) D) (_ : NoZeroDivisors D),
            Module.finrank (K' i) D = 4 ^ (n - 1) ∧
            Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K' i) (a' i)) ≃ₐ[K' i]
              Matrix (Fin 2) (Fin 2) D)) ∧
        (∀ j : Fin (2 * n + 1), ψ (a (Fin.last s) j) = a' (Fin.last s') j) := by
  intro s
  induction s with
  | zero =>
    intro K _ hCZ0 f a ha0_nz hC0 ha_succ _
    refine ⟨0, K, inferInstance, fun i => by fin_cases i; exact hCZ0,
      f, a, RingEquiv.refl (K 0), ha0_nz, hC0, ha_succ, fun t => Fin.elim0 t, ?_, fun _ => rfl⟩
    intro i
    fin_cases i
    exact Or.inl hC0
  | succ s ih =>
    intro K _ hCZ0 f a ha0_nz hC0 ha_succ hstep
    haveI : CharZero (K (Fin.castSucc (0 : Fin (s + 1)))) := hCZ0
    obtain ⟨s', K', hF', hCZ', f', a', ψ, ha0_nz', hC0', ha_succ', hstep', hidx', hψ_a⟩ :=
      ih (fun i : Fin (s + 1) => K i.castSucc)
        (fun t : Fin s => f t.castSucc)
        (fun i : Fin (s + 1) => a i.castSucc)
        ha0_nz hC0 (fun t j => ha_succ t.castSucc j) (fun t => hstep t.castSucc)
    letI : ∀ i : Fin (s' + 1), Field (K' i) := hF'
    letI : ∀ i : Fin (s' + 1), CharZero (K' i) := hCZ'
    rcases hstep (Fin.last s) with hbij | ⟨b, hb_an, e, he⟩
    · let eLast : K (Fin.last s).castSucc ≃+* K (Fin.last (s + 1)) :=
        RingEquiv.ofBijective (f (Fin.last s)) hbij
      refine ⟨s', K', hF', hCZ', f', a', eLast.symm.trans ψ,
        ha0_nz', hC0', ha_succ', hstep', hidx', ?_⟩
      intro j
      change ψ (eLast.symm (a (Fin.last s).succ j)) = a' (Fin.last s') j
      rw [ha_succ (Fin.last s) j]
      have hinv : eLast.symm (f (Fin.last s) (a (Fin.last s).castSucc j)) =
          a (Fin.last s).castSucc j := eLast.symm_apply_apply _
      rw [hinv]
      exact hψ_a j
    · let b' : Fin (2 * n + 2) → K' (Fin.last s') := fun j => ψ (b j)
      have hb'_an : ∀ y : Fin (2 * n + 2) → K' (Fin.last s'),
          (∑ j : Fin (2 * n + 2), b' j * y j ^ 2) = 0 → y = 0 := by
        intro y hy
        have hpre : (∑ j : Fin (2 * n + 2), b j * (ψ.symm (y j)) ^ 2) = 0 := by
          apply ψ.injective
          rw [map_sum, map_zero]
          have hterm : ∀ j, ψ (b j * (ψ.symm (y j)) ^ 2) = b' j * y j ^ 2 := by
            intro j
            rw [map_mul, map_pow, RingEquiv.apply_symm_apply]
          simpa only [hterm] using hy
        have h0 := hb_an (fun j => ψ.symm (y j)) hpre
        funext j
        apply ψ.symm.injective
        rw [Pi.zero_apply, map_zero]
        exact congrFun h0 j
      have hb'_nz : ∀ j : Fin (2 * n + 2), b' j ≠ 0 := anisotropic_coeff_ne_zero b' hb'_an
      let R' := MvPolynomial (Fin (2 * n)) (K' (Fin.last s'))
      let L' := FractionRing R'
      let δ' : L' := - (algebraMap (K' (Fin.last s')) L' (b' (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
        (algebraMap (K' (Fin.last s')) L' (b' (Fin.last (2 * n + 1))) +
          ∑ k : Fin (2 * n), algebraMap (K' (Fin.last s')) L' (b' k.castSucc.castSucc) *
            (algebraMap R' L' (MvPolynomial.X k)) ^ 2)
      let Q' := QuadraticAlgebra L' δ' 0
      let gLast : K' (Fin.last s') →+* Q' := algebraMap (K' (Fin.last s')) Q'
      have hFactQ' : Fact (∀ r : L', r ^ 2 ≠ δ' + 0 * r) :=
        ⟨quadric_radicand_not_sq_even n (by omega) b' hb'_nz⟩
      let hFQ' : Field Q' :=
        letI : Fact (∀ r : L', r ^ 2 ≠ δ' + 0 * r) := hFactQ'
        inferInstance
      have hCZQ' : CharZero Q' :=
        charZero_of_ringHom gLast (fun x y h =>
          (algebraMap (K' (Fin.last s')) L').injective (congrArg QuadraticAlgebra.re h))
      have ha'_last_nz : ∀ j : Fin (2 * n + 1), a' (Fin.last s') j ≠ 0 := by
        have hnz_all : ∀ i : Fin (s' + 1), ∀ j : Fin (2 * n + 1), a' i j ≠ 0 := by
          intro i
          refine Fin.induction ha0_nz' (fun t iht j => ?_) i
          rw [ha_succ' t j]
          exact map_ne_zero_iff (f' t) (f' t).injective |>.mpr (iht j)
        exact hnz_all (Fin.last s')
      have hidxQ' :=
        hH2 n hn (K' (Fin.last s')) (a' (Fin.last s')) ha'_last_nz (hidx' (Fin.last s')) b' hb'_an
      let S : Fin (s' + 1) → FieldStage n := fun i => ⟨K' i, hF' i, hCZ' i, a' i⟩
      let Slast : FieldStage n := ⟨Q', hFQ', hCZQ', fun j => gLast (a' (Fin.last s') j)⟩
      let S'' : Fin (s' + 2) → FieldStage n := Fin.snoc S Slast
      let K'' : Fin (s' + 2) → Type := fun i => (S'' i).K
      let hF'' : ∀ i : Fin (s' + 2), Field (K'' i) := fun i => (S'' i).instField
      have hCZ'' : ∀ i : Fin (s' + 2), CharZero (K'' i) := fun i => (S'' i).instCharZero
      letI : ∀ i : Fin (s' + 2), Field (K'' i) := hF''
      letI : ∀ i : Fin (s' + 2), CharZero (K'' i) := hCZ''
      let a'' : ∀ i : Fin (s' + 2), Fin (2 * n + 1) → K'' i := fun i => (S'' i).a
      have hCast (i : Fin (s' + 1)) : S'' i.castSucc = S i := by simp [S'']
      have hLast : S'' (Fin.last (s' + 1)) = Slast := by simp [S'']
      let eCast (i : Fin (s' + 1)) : K'' i.castSucc ≃+* K' i :=
        stageEquiv (S₁ := S'' i.castSucc) (S₂ := S i) (hCast i)
      let eLast : K'' (Fin.last (s' + 1)) ≃+* Q' :=
        stageEquiv (S₁ := S'' (Fin.last (s' + 1))) (S₂ := Slast) hLast
      let f'' : ∀ t : Fin (s' + 1), K'' t.castSucc →+* K'' t.succ :=
        Fin.lastCases (motive := fun t : Fin (s' + 1) => K'' t.castSucc →+* K'' t.succ)
          (eLast.symm.toRingHom.comp (gLast.comp (eCast (Fin.last s')).toRingHom))
          (fun t' : Fin s' =>
            (eCast t'.succ).symm.toRingHom.comp ((f' t').comp (eCast t'.castSucc).toRingHom))
      let eQ : _ ≃+* Q' := quadricEquivOfRingEquiv ψ rfl b
      let ψ' : K (Fin.last (s + 1)) ≃+* K'' (Fin.last (s' + 1)) := (e.trans eQ).trans eLast.symm
      have hS0 : S'' 0 = S 0 := hCast 0
      have ha0_nz'' : ∀ j : Fin (2 * n + 1), a'' 0 j ≠ 0 :=
        stage_transport (fun st : FieldStage n =>
          letI : Field st.K := st.instField
          ∀ j : Fin (2 * n + 1), st.a j ≠ 0) hS0 ha0_nz'
      have hC0'' : NoZeroDivisors (CliffordAlgebra.even
          (QuadraticMap.weightedSumSquares (K'' 0) (a'' 0))) :=
        stage_transport (fun st : FieldStage n =>
          letI : Field st.K := st.instField
          NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares st.K st.a))) hS0 hC0'
      have ha_succ'' : ∀ (t : Fin (s' + 1)) (j : Fin (2 * n + 1)),
          a'' t.succ j = f'' t (a'' t.castSucc j) := by
        intro t j
        refine Fin.lastCases (motive := fun t : Fin (s' + 1) => a'' t.succ j = f'' t (a'' t.castSucc j))
          ?_ (fun t' => ?_) t
        · apply eLast.injective
          dsimp only [f'']
          rw [Fin.lastCases_last]
          change eLast (a'' (Fin.last (s' + 1)) j) =
            eLast (eLast.symm (gLast (eCast (Fin.last s') (a'' (Fin.last s').castSucc j))))
          rw [RingEquiv.apply_symm_apply]
          exact (stageEquiv_a hLast j).trans
            (congrArg gLast (stageEquiv_a (hCast (Fin.last s')) j).symm)
        · apply (eCast t'.succ).injective
          dsimp only [f'']
          rw [Fin.lastCases_castSucc]
          change eCast t'.succ (a'' t'.castSucc.succ j) =
            eCast t'.succ ((eCast t'.succ).symm (f' t' (eCast t'.castSucc (a'' t'.castSucc.castSucc j))))
          rw [RingEquiv.apply_symm_apply]
          rw [show eCast t'.succ (a'' t'.castSucc.succ j) = a' t'.succ j from
            stageEquiv_a (hCast t'.succ) j]
          rw [show eCast t'.castSucc (a'' t'.castSucc.castSucc j) = a' t'.castSucc j from
            stageEquiv_a (hCast t'.castSucc) j]
          exact ha_succ' t' j
      have hstep'' : ∀ t : Fin (s' + 1),
          ∃ (b : Fin (2 * n + 2) → K'' t.castSucc),
            (∀ y : Fin (2 * n + 2) → K'' t.castSucc,
              (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0) ∧
            let R := MvPolynomial (Fin (2 * n)) (K'' t.castSucc)
            let L := FractionRing R
            let δ : L := - (algebraMap (K'' t.castSucc) L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
              (algebraMap (K'' t.castSucc) L (b (Fin.last (2 * n + 1))) +
                ∑ k : Fin (2 * n), algebraMap (K'' t.castSucc) L (b k.castSucc.castSucc) *
                  (algebraMap R L (MvPolynomial.X k)) ^ 2)
            let Q := QuadraticAlgebra L δ 0
            ∃ e : K'' t.succ ≃+* Q,
              ∀ x : K'' t.castSucc, e (f'' t x) = algebraMap (K'' t.castSucc) Q x := by
        intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · exact quadric_step_of_equiv (eCast (Fin.last s')) eLast gLast (f'' (Fin.last s'))
            (fun x => by
              dsimp only [f'']
              rw [Fin.lastCases_last]
              exact RingEquiv.apply_symm_apply eLast _)
            b' hb'_an (RingEquiv.refl Q') (fun _ => rfl)
        · rcases hstep' t' with ⟨bt, hbt_an, et, het⟩
          exact quadric_step_of_equiv (eCast t'.castSucc) (eCast t'.succ) (f' t') (f'' t'.castSucc)
            (fun x => by
              dsimp only [f'']
              rw [Fin.lastCases_castSucc]
              exact RingEquiv.apply_symm_apply (eCast t'.succ) _)
            bt hbt_an et het
      have hidx'' : ∀ i : Fin (s' + 2),
          NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K'' i) (a'' i))) ∨
          ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra (K'' i) D)
            (_ : Module.Finite (K'' i) D) (_ : NoZeroDivisors D),
            Module.finrank (K'' i) D = 4 ^ (n - 1) ∧
            Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K'' i) (a'' i)) ≃ₐ[K'' i]
              Matrix (Fin 2) (Fin 2) D) := by
        intro i
        let PIdx : FieldStage n → Prop := fun st =>
          letI : Field st.K := st.instField
          NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares st.K st.a)) ∨
          ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra st.K D)
            (_ : Module.Finite st.K D) (_ : NoZeroDivisors D),
            Module.finrank st.K D = 4 ^ (n - 1) ∧
            Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares st.K st.a) ≃ₐ[st.K]
              Matrix (Fin 2) (Fin 2) D)
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · exact stage_transport PIdx hLast hidxQ'
        · exact stage_transport PIdx (hCast i') (hidx' i')
      have hψ_a'' : ∀ j : Fin (2 * n + 1),
          ψ' (a (Fin.last (s + 1)) j) = a'' (Fin.last (s' + 1)) j := by
        intro j
        apply eLast.injective
        change eLast (eLast.symm (eQ (e (a (Fin.last s).succ j)))) =
          eLast (a'' (Fin.last (s' + 1)) j)
        rw [RingEquiv.apply_symm_apply,
          show eLast (a'' (Fin.last (s' + 1)) j) = gLast (a' (Fin.last s') j) from
            stageEquiv_a hLast j]
        rw [ha_succ (Fin.last s) j, he (a (Fin.last s).castSucc j),
          quadricEquivOfRingEquiv_algebraMap, hψ_a j]
        rfl
      exact ⟨s' + 1, K'', hF'', hCZ'', f'', a'', ψ', ha0_nz'', hC0'', ha_succ'', hstep'', hidx'', hψ_a''⟩

theorem main : H1 → H2 → H3 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.H3 := by
  intro hH1 hH2 hH3 m hm_odd hm_ge hm3 hm5 s K hFK e₀ f a ha0 ha_succ hstep x hx
  letI : ∀ i : Fin (s + 1), Field (K i) := hFK
  let n : ℕ := (m + 1) / 2
  have hm_eq : m = 2 * n - 1 := by
    rcases hm_odd with ⟨k, rfl⟩
    dsimp [n]
    omega
  have hn_ge : 4 ≤ n := by omega
  have hm1 : m + 1 = 2 * n := by omega
  have hm2 : m + 2 = 2 * n + 1 := by omega
  have hm3' : m + 3 = 2 * n + 2 := by omega
  have hn1 : ∀ r : ℕ, 2 ^ r ≠ n + 1 := by
    intro r hr
    apply hm3 (r + 1)
    rw [pow_succ]
    omega
  have hn2 : ∀ r : ℕ, 2 ^ r ≠ n + 2 := by
    intro r hr
    apply hm5 (r + 1)
    rw [pow_succ]
    omega
  let e₀' : FractionRing (MvPolynomial (Fin (2 * n + 1)) ℚ) ≃+* K 0 :=
    (fracMvPolyRingEquiv (RingEquiv.refl ℚ) hm2.symm).trans e₀
  have hCZ0 : CharZero (K 0) := charZero_of_ringHom e₀'.toRingHom e₀'.injective
  let a_std : ∀ i : Fin (s + 1), Fin (2 * n + 1) → K i :=
    fun i j => a i (j.cast hm2.symm)
  have ha0_std : ∀ j : Fin (2 * n + 1),
      a_std 0 j = e₀' (algebraMap (MvPolynomial (Fin (2 * n + 1)) ℚ)
        (FractionRing (MvPolynomial (Fin (2 * n + 1)) ℚ)) (MvPolynomial.X j)) := by
    intro j
    dsimp [a_std, e₀']
    rw [ha0 (j.cast hm2.symm), fracMvPolyRingEquiv_algebraMap_poly, mvPolyRingEquiv_X]
  have ha0_nz : ∀ j : Fin (2 * n + 1), a_std 0 j ≠ 0 := by
    intro j
    rw [ha0_std j]
    intro h0
    have hX0 : algebraMap (MvPolynomial (Fin (2 * n + 1)) ℚ)
        (FractionRing (MvPolynomial (Fin (2 * n + 1)) ℚ)) (MvPolynomial.X j) = 0 :=
      e₀'.injective (h0.trans (map_zero e₀').symm)
    exact MvPolynomial.X_ne_zero j (IsFractionRing.injective _ _ (hX0.trans (map_zero _).symm))
  have hC0_gen : NoZeroDivisors (CliffordAlgebra.even
      (QuadraticMap.weightedSumSquares (FractionRing (MvPolynomial (Fin (2 * n + 1)) ℚ))
        (fun j => algebraMap (MvPolynomial (Fin (2 * n + 1)) ℚ) _ (MvPolynomial.X j)))) :=
    hH1 n (by omega)
  have hC0_0 : NoZeroDivisors (CliffordAlgebra.even
      (QuadraticMap.weightedSumSquares (K 0) (a_std 0))) := by
    have haeq : a_std 0 = fun j => e₀' (algebraMap (MvPolynomial (Fin (2 * n + 1)) ℚ) _
        (MvPolynomial.X j)) := funext ha0_std
    rw [haeq]
    let eC := cliffordEvenRingEquiv e₀'
      (fun j => algebraMap (MvPolynomial (Fin (2 * n + 1)) ℚ) _ (MvPolynomial.X j))
    exact Function.Injective.noZeroDivisors eC.symm eC.symm.injective (map_zero _) (map_mul _)
  have ha_succ_std : ∀ (t : Fin s) (j : Fin (2 * n + 1)),
      a_std t.succ j = f t (a_std t.castSucc j) := fun t j => ha_succ t (j.cast hm2.symm)
  have hstep_std : ∀ t : Fin s,
      Function.Bijective (f t) ∨
      ∃ (b : Fin (2 * n + 2) → K t.castSucc),
        (∀ y : Fin (2 * n + 2) → K t.castSucc,
          (∑ j : Fin (2 * n + 2), b j * y j ^ 2) = 0 → y = 0) ∧
        let R := MvPolynomial (Fin (2 * n)) (K t.castSucc)
        let L := FractionRing R
        let δ : L := - (algebraMap (K t.castSucc) L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
          (algebraMap (K t.castSucc) L (b (Fin.last (2 * n + 1))) +
            ∑ k : Fin (2 * n), algebraMap (K t.castSucc) L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        ∃ e : K t.succ ≃+* Q,
          ∀ x : K t.castSucc, e (f t x) = algebraMap (K t.castSucc) Q x := by
    intro t
    rcases hstep t with hbij | ⟨b, hb_an, e, he⟩
    · exact Or.inl hbij
    · right
      let b' : Fin (2 * n + 2) → K t.castSucc := fun j => b (j.cast hm3'.symm)
      have hb'_an : ∀ y : Fin (2 * n + 2) → K t.castSucc,
          (∑ j : Fin (2 * n + 2), b' j * y j ^ 2) = 0 → y = 0 := by
        intro y hy
        let y0 : Fin (m + 3) → K t.castSucc := fun j => y (j.cast hm3')
        have hy0 : (∑ j : Fin (m + 3), b j * y0 j ^ 2) = 0 := by
          rw [← hy]
          refine Fintype.sum_equiv (finCongr hm3') _ _ (fun j => ?_)
          simp [b', y0]
        have h0 := hb_an y0 hy0
        funext j
        have := congrFun h0 (j.cast hm3'.symm)
        simpa [y0] using this
      let eQ := quadricEquivOfRingEquiv (RingEquiv.refl (K t.castSucc)) hm1 b
      refine ⟨b', hb'_an, e.trans eQ, fun z => ?_⟩
      change eQ (e (f t z)) = algebraMap (K t.castSucc) _ z
      rw [he z, quadricEquivOfRingEquiv_algebraMap]
      rfl
  obtain ⟨s', K', hF', hCZ', f', a', ψ, ha0_nz', hC0', ha_succ', hstep', hidx', hψ_a⟩ :=
    collapse_tower hH2 n (by omega) s K f a_std ha0_nz hC0_0 ha_succ_std hstep_std
  letI : ∀ i : Fin (s' + 1), Field (K' i) := hF'
  letI : ∀ i : Fin (s' + 1), CharZero (K' i) := hCZ'
  let x' : Fin (2 * n + 1) → K' (Fin.last s') := fun j => ψ (x (j.cast hm2.symm))
  have hx' : (∑ j : Fin (2 * n + 1), a' (Fin.last s') j * x' j ^ 2) = 0 := by
    have hsum_std : (∑ j : Fin (2 * n + 1), a_std (Fin.last s) j * (x (j.cast hm2.symm)) ^ 2) = 0 := by
      rw [← hx]
      refine (Fintype.sum_equiv (finCongr hm2) _ _ (fun j => ?_)).symm
      simp [a_std]
    have hmap := congrArg ψ hsum_std
    rw [map_sum, map_zero] at hmap
    have hterm : ∀ j, ψ (a_std (Fin.last s) j * (x (j.cast hm2.symm)) ^ 2) =
        a' (Fin.last s') j * x' j ^ 2 := by
      intro j
      rw [map_mul, map_pow, hψ_a j]
    simpa only [hterm] using hmap
  have hx'_zero : x' = 0 :=
    hH3 n hn_ge hn1 hn2 s' K' f' a' ha0_nz' hC0' ha_succ' hstep' hidx' x' hx'
  funext j
  apply ψ.injective
  rw [Pi.zero_apply, map_zero]
  have := congrFun hx'_zero (j.cast hm2)
  simpa [x'] using this

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1
