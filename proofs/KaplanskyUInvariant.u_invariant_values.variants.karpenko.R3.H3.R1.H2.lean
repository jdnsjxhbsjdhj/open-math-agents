import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2`.

Single-step preservation of Karpenko's condition (7.1) (`ind C₀(a) ≥ 2^(n - 1)`, expressed as
either `NoZeroDivisors C₀(a)` or `C₀(a) ≃ₐ[K] M₂(D)` with `NoZeroDivisors D` and
`finrank K D = 4^(n - 1)`) across the explicit affine quadric function field `Q` of any
anisotropic diagonal `(2 * n + 2)`-form `b` (`n ≥ 2`).

Architecture:
1. Base change `C₀(a_E) ≃ₐ[E] E ⊗[K] C₀(a)` via `CliffordAlgebra.even.lift`.
2. Explicit `4^n`-element basis of `C₀(a)` from anticommuting generators `g_k = ι(e_0) * ι(e_{k+1})`,
   giving `finrank K C₀(a) = 4^n` and centrality `Z(L ⊗[K] C₀(a)) = L`.
3. Iterated rational function field isomorphism `FractionRing (MvPolynomial (Fin k) K) ≃ₐ[K] iterRatFunc k K`,
   preserving `NoZeroDivisors` under purely transcendental base change.
4. Branch 1 (`NoZeroDivisors C₀(a)`): if `Q ⊗[L] B` (`B = L ⊗[K] C₀(a)`) has a zero divisor,
   extract `c ∈ B` with `c^2 = δ`, produce an anticommuting `j = c * z - z * c ≠ 0` from `Z(B) = L`,
   and construct the explicit `Q`-algebra isomorphism `Matrix (Fin 2) (Fin 2) D ≃ₐ[Q] Q ⊗[L] B`
   over the centralizer `D = {x ∈ B | x * c = c * x}` of `Q`-dimension `4^(n - 1)`.
5. Branch 2 (`C₀(a) ≃ₐ[K] M₂(D)` with `finrank K D = 4^(n - 1) < 2^(2 * n)`): apply Merkurjev's
   polynomial lattice straightening (`pencil_induction`) over `iterRatFunc (2 * n) K` to rule out
   square roots of `δ` in `L ⊗[K] D`, yielding `NoZeroDivisors (Q ⊗[K] D)` and `C₀(a_Q) ≃ₐ[Q] M₂(Q ⊗[K] D)`.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H2

open scoped BigOperators TensorProduct
open Polynomial
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3

/- --- Section 1: Base Change of CliffordAlgebra.even --- -/

private lemma clifford_iota_anticomm {K : Type*} [Field K] {d : ℕ} (a : Fin d → K)
    {i j : Fin d} (hij : i ≠ j) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single j 1) =
    - (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single j 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single i 1)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := QuadraticMap.weightedSumSquares K a)
    (Pi.single i 1) (Pi.single j 1)
  have hpol : QuadraticMap.polar (QuadraticMap.weightedSumSquares K a)
      (Pi.single i 1) (Pi.single j 1) = 0 := by
    simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [hpol, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma weightedSumSquares_single {K : Type*} [CommRing K] {d : ℕ} (a : Fin d → K) (i : Fin d) :
    QuadraticMap.weightedSumSquares K a (Pi.single i 1) = a i := by
  rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private noncomputable def evenGen {K : Type*} [CommRing K] {d : ℕ} (a : Fin d → K)
    (i j : Fin d) : CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) :=
  (CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares K a)).bilin
    (Pi.single i 1) (Pi.single j 1)

private lemma evenGen_diag {K : Type*} [CommRing K] {d : ℕ} (a : Fin d → K) (i : Fin d) :
    evenGen a i i = algebraMap K _ (a i) := by
  dsimp [evenGen]
  rw [(CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares K a)).contract,
    weightedSumSquares_single]

private lemma evenGen_add_swap {K : Type*} [Field K] {d : ℕ} (a : Fin d → K)
    {i j : Fin d} (hij : i ≠ j) :
    evenGen a i j + evenGen a j i = 0 := by
  apply Subtype.ext
  change CliffordAlgebra.ι _ (Pi.single i 1) * CliffordAlgebra.ι _ (Pi.single j 1) +
    CliffordAlgebra.ι _ (Pi.single j 1) * CliffordAlgebra.ι _ (Pi.single i 1) = 0
  rw [clifford_iota_anticomm a hij, neg_add_cancel]

private lemma evenGen_mul_diag {K : Type*} [CommRing K] {d : ℕ} (a : Fin d → K)
    (i j l : Fin d) :
    evenGen a i j * evenGen a j l = a j • evenGen a i l := by
  dsimp [evenGen]
  rw [(CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares K a)).contract_mid,
    weightedSumSquares_single]

private lemma evenGen_mul_add_swap {K : Type*} [Field K] {d : ℕ} (a : Fin d → K)
    (i l : Fin d) {j k : Fin d} (hjk : j ≠ k) :
    evenGen a i j * evenGen a k l + evenGen a i k * evenGen a j l = 0 := by
  apply Subtype.ext
  change (CliffordAlgebra.ι _ (Pi.single i 1) * CliffordAlgebra.ι _ (Pi.single j 1)) *
      (CliffordAlgebra.ι _ (Pi.single k 1) * CliffordAlgebra.ι _ (Pi.single l 1)) +
    (CliffordAlgebra.ι _ (Pi.single i 1) * CliffordAlgebra.ι _ (Pi.single k 1)) *
      (CliffordAlgebra.ι _ (Pi.single j 1) * CliffordAlgebra.ι _ (Pi.single l 1)) = 0
  have hanti := clifford_iota_anticomm a hjk
  calc (CliffordAlgebra.ι _ (Pi.single i 1) * CliffordAlgebra.ι _ (Pi.single j 1)) *
        (CliffordAlgebra.ι _ (Pi.single k 1) * CliffordAlgebra.ι _ (Pi.single l 1)) +
      (CliffordAlgebra.ι _ (Pi.single i 1) * CliffordAlgebra.ι _ (Pi.single k 1)) *
        (CliffordAlgebra.ι _ (Pi.single j 1) * CliffordAlgebra.ι _ (Pi.single l 1))
      = CliffordAlgebra.ι _ (Pi.single i 1) *
          (CliffordAlgebra.ι _ (Pi.single j 1) * CliffordAlgebra.ι _ (Pi.single k 1) +
            CliffordAlgebra.ι _ (Pi.single k 1) * CliffordAlgebra.ι _ (Pi.single j 1)) *
          CliffordAlgebra.ι _ (Pi.single l 1) := by
          simp only [mul_add, add_mul, mul_assoc]
    _ = 0 := by rw [hanti, neg_add_cancel, mul_zero, zero_mul]

private noncomputable def cliffordEvenBaseChange_ehTo {K E : Type*} [Field K] [NeZero (2 : K)]
    [Field E] [Algebra K E] {d : ℕ} (a : Fin d → K) :
    CliffordAlgebra.EvenHom
      (QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i)))
      (E ⊗[K] CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) := by
  let QK := QuadraticMap.weightedSumSquares K a
  let QE := QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i))
  let CK := CliffordAlgebra.even QK
  have h2E : (2 : E) ≠ 0 := by
    intro h
    exact NeZero.ne (2 : K) ((algebraMap K E).injective (by rw [map_ofNat, map_zero]; exact h))
  let bilinTo : (Fin d → E) →ₗ[E] (Fin d → E) →ₗ[E] E ⊗[K] CK :=
    LinearMap.mk₂ E
      (fun u v => ∑ i : Fin d, ∑ j : Fin d, (u i * v j) ⊗ₜ[K] evenGen a i j)
      (fun u₁ u₂ v => by
        simp only [Pi.add_apply, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun c u v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul])
      (fun u v₁ v₂ => by
        simp only [Pi.add_apply, mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun c u v => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_left_comm])
  exact
    { bilin := bilinTo
      contract := fun v => by
        let S : E ⊗[K] CK := ∑ i : Fin d, ∑ j : Fin d, (v i * v j) ⊗ₜ[K] evenGen a i j
        let R : E ⊗[K] CK := algebraMap E (E ⊗[K] CK) (QE v)
        change S = R
        have h2 : (2 : E) • S = (2 : E) • R := by
          rw [two_smul]
          have hswap : S = ∑ i : Fin d, ∑ j : Fin d, (v j * v i) ⊗ₜ[K] evenGen a j i :=
            Finset.sum_comm
          calc S + S
              = (∑ i : Fin d, ∑ j : Fin d, (v i * v j) ⊗ₜ[K] evenGen a i j) +
                (∑ i : Fin d, ∑ j : Fin d, (v j * v i) ⊗ₜ[K] evenGen a j i) := by
                conv_rhs => rw [← hswap]
            _ = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) ⊗ₜ[K] (evenGen a i j + evenGen a j i) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [mul_comm (v j) (v i), TensorProduct.tmul_add]
            _ = ∑ i : Fin d, (2 : E) • ((algebraMap K E (a i) * (v i * v i)) ⊗ₜ[K] (1 : CK)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · rw [evenGen_diag, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_add,
                    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, two_smul]
                · intro j _ hji
                  rw [evenGen_add_swap a hji.symm, TensorProduct.tmul_zero]
                · intro h; exact absurd (Finset.mem_univ i) h
            _ = (2 : E) • R := by
                rw [← Finset.smul_sum]
                congr 1
                change ∑ i : Fin d, ((algebraMap K E (a i) * (v i * v i)) ⊗ₜ[K] (1 : CK)) =
                  (QE v) ⊗ₜ[K] (1 : CK)
                simp only [QE, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
                  TensorProduct.sum_tmul]
        calc S = (2 : E)⁻¹ • ((2 : E) • S) := by rw [smul_smul, inv_mul_cancel₀ h2E, one_smul]
          _ = (2 : E)⁻¹ • ((2 : E) • R) := by rw [h2]
          _ = R := by rw [smul_smul, inv_mul_cancel₀ h2E, one_smul]
      contract_mid := fun u v w => by
        let LHS := bilinTo u v * bilinTo v w
        let RHS := QE v • bilinTo u w
        change LHS = RHS
        have h2 : (2 : E) • LHS = (2 : E) • RHS := by
          have hexp : LHS = ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l) := by
            dsimp [LHS, bilinTo]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            have h1 : ∀ j : Fin d,
                (u i * v j) ⊗ₜ[K] evenGen a i j *
                  ∑ k : Fin d, ∑ l : Fin d, (v k * w l) ⊗ₜ[K] evenGen a k l =
                ∑ l : Fin d, ∑ k : Fin d,
                  (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l) := by
              intro j
              rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Algebra.TensorProduct.tmul_mul_tmul]
              congr 1; ring
            have h2sum : (∑ j : Fin d, (u i * v j) ⊗ₜ[K] evenGen a i j *
                  ∑ k : Fin d, ∑ l : Fin d, (v k * w l) ⊗ₜ[K] evenGen a k l) =
                ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
                  (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l) :=
              Finset.sum_congr rfl fun j _ => h1 j
            exact h2sum.trans Finset.sum_comm
          rw [two_smul, hexp]
          have hpair : ∀ i l : Fin d,
              (∑ j : Fin d, ∑ k : Fin d,
                (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l)) +
              (∑ j : Fin d, ∑ k : Fin d,
                (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l)) =
              (2 : E) • ((QE v * (u i * w l)) ⊗ₜ[K] evenGen a i l) := by
            intro i l
            have hswap : (∑ j : Fin d, ∑ k : Fin d,
                (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l)) =
              ∑ j : Fin d, ∑ k : Fin d,
                (u i * w l * (v k * v j)) ⊗ₜ[K] (evenGen a i k * evenGen a j l) := Finset.sum_comm
            calc _ = (∑ j : Fin d, ∑ k : Fin d,
                    (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l)) +
                  (∑ j : Fin d, ∑ k : Fin d,
                    (u i * w l * (v k * v j)) ⊗ₜ[K] (evenGen a i k * evenGen a j l)) := by
                  conv_rhs => rw [← hswap]
              _ = ∑ j : Fin d, ∑ k : Fin d,
                    (u i * w l * (v j * v k)) ⊗ₜ[K]
                      (evenGen a i j * evenGen a k l + evenGen a i k * evenGen a j l) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [mul_comm (v k) (v j), TensorProduct.tmul_add]
              _ = ∑ j : Fin d, (2 : E) •
                    ((algebraMap K E (a j) * (v j * v j) * (u i * w l)) ⊗ₜ[K] evenGen a i l) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_eq_single j]
                  · rw [evenGen_mul_diag, TensorProduct.tmul_add, TensorProduct.tmul_smul,
                      TensorProduct.smul_tmul', Algebra.smul_def, two_smul]
                    have heq : (algebraMap K E (a j) * (u i * w l * (v j * v j))) =
                        algebraMap K E (a j) * (v j * v j) * (u i * w l) := by ring
                    rw [heq]
                  · intro k _ hkj
                    rw [evenGen_mul_add_swap a i l hkj.symm, TensorProduct.tmul_zero]
                  · intro h; exact absurd (Finset.mem_univ j) h
              _ = (2 : E) • ((QE v * (u i * w l)) ⊗ₜ[K] evenGen a i l) := by
                  rw [← Finset.smul_sum]
                  congr 1
                  simp only [QE, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
                    Finset.sum_mul, TensorProduct.sum_tmul]
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin d, ((∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
                  (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l)) +
                (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
                  (u i * w l * (v j * v k)) ⊗ₜ[K] (evenGen a i j * evenGen a k l)))
              = ∑ i : Fin d, ∑ l : Fin d, (2 : E) • ((QE v * (u i * w l)) ⊗ₜ[K] evenGen a i l) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun l _ => hpair i l
            _ = (2 : E) • RHS := by
                simp only [RHS, bilinTo, LinearMap.mk₂_apply, Finset.smul_sum,
                  TensorProduct.smul_tmul', smul_eq_mul]
        calc LHS = (2 : E)⁻¹ • ((2 : E) • LHS) := by rw [smul_smul, inv_mul_cancel₀ h2E, one_smul]
          _ = (2 : E)⁻¹ • ((2 : E) • RHS) := by rw [h2]
          _ = RHS := by rw [smul_smul, inv_mul_cancel₀ h2E, one_smul] }

private noncomputable def cliffordEvenBaseChange_ehFrom {K E : Type*} [Field K]
    [Field E] [Algebra K E] {d : ℕ} (a : Fin d → K) :
    CliffordAlgebra.EvenHom
      (QuadraticMap.weightedSumSquares K a)
      (CliffordAlgebra.even (QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i)))) := by
  let QK := QuadraticMap.weightedSumSquares K a
  let QE := QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i))
  let CE := CliffordAlgebra.even QE
  exact
    { bilin :=
        LinearMap.mk₂ K
          (fun u v => (CliffordAlgebra.even.ι QE).bilin
            (fun i => algebraMap K E (u i)) (fun i => algebraMap K E (v i)))
          (fun u₁ u₂ v => by
            have hadd : (fun i => algebraMap K E ((u₁ + u₂) i)) =
                (fun i => algebraMap K E (u₁ i)) + (fun i => algebraMap K E (u₂ i)) := by
              funext i; exact map_add _ _ _
            rw [hadd, map_add, LinearMap.add_apply])
          (fun r u v => by
            have hsm : (fun i => algebraMap K E ((r • u) i)) =
                (algebraMap K E r) • (fun i => algebraMap K E (u i)) := by
              funext i; exact map_mul _ _ _
            rw [hsm, map_smul, LinearMap.smul_apply, algebraMap_smul])
          (fun u v₁ v₂ => by
            have hadd : (fun i => algebraMap K E ((v₁ + v₂) i)) =
                (fun i => algebraMap K E (v₁ i)) + (fun i => algebraMap K E (v₂ i)) := by
              funext i; exact map_add _ _ _
            rw [hadd, map_add])
          (fun r u v => by
            have hsm : (fun i => algebraMap K E ((r • v) i)) =
                (algebraMap K E r) • (fun i => algebraMap K E (v i)) := by
              funext i; exact map_mul _ _ _
            rw [hsm, map_smul, algebraMap_smul])
      contract := fun v => by
        change (CliffordAlgebra.even.ι QE).bilin (fun i => algebraMap K E (v i))
          (fun i => algebraMap K E (v i)) = algebraMap K CE (QK v)
        rw [(CliffordAlgebra.even.ι QE).contract]
        have hQ : QE (fun i => algebraMap K E (v i)) = algebraMap K E (QK v) := by
          simp [QE, QK, QuadraticMap.weightedSumSquares_apply, map_sum, map_mul]
        rw [hQ, IsScalarTower.algebraMap_apply K E CE]
      contract_mid := fun u v w => by
        change (CliffordAlgebra.even.ι QE).bilin (fun i => algebraMap K E (u i))
            (fun i => algebraMap K E (v i)) *
          (CliffordAlgebra.even.ι QE).bilin (fun i => algebraMap K E (v i))
            (fun i => algebraMap K E (w i)) =
          QK v • (CliffordAlgebra.even.ι QE).bilin (fun i => algebraMap K E (u i))
            (fun i => algebraMap K E (w i))
        rw [(CliffordAlgebra.even.ι QE).contract_mid]
        have hQ : QE (fun i => algebraMap K E (v i)) = algebraMap K E (QK v) := by
          simp [QE, QK, QuadraticMap.weightedSumSquares_apply, map_sum, map_mul]
        rw [hQ, algebraMap_smul] }

private noncomputable def cliffordEvenBaseChange {K E : Type*} [Field K] [NeZero (2 : K)]
    [Field E] [Algebra K E] {d : ℕ} (a : Fin d → K) :
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i))) ≃ₐ[E]
      E ⊗[K] CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) := by
  let QK := QuadraticMap.weightedSumSquares K a
  let QE := QuadraticMap.weightedSumSquares E (fun i => algebraMap K E (a i))
  let CK := CliffordAlgebra.even QK
  let CE := CliffordAlgebra.even QE
  let ehTo := cliffordEvenBaseChange_ehTo (E := E) a
  let ehFrom := cliffordEvenBaseChange_ehFrom (E := E) a
  let toT : CE →ₐ[E] E ⊗[K] CK := CliffordAlgebra.even.lift QE ehTo
  let fromK : CK →ₐ[K] CE := CliffordAlgebra.even.lift QK ehFrom
  let ofT : E ⊗[K] CK →ₐ[E] CE :=
    Algebra.TensorProduct.lift (Algebra.ofId E CE) fromK (fun _ _ => Algebra.commutes _ _)
  have hleft : ofT.comp toT = AlgHom.id E CE := by
    apply CliffordAlgebra.even.algHom_ext QE
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro u v
    change ofT (toT ((CliffordAlgebra.even.ι QE).bilin u v)) = (CliffordAlgebra.even.ι QE).bilin u v
    rw [CliffordAlgebra.even.lift_ι]
    change ofT (∑ i : Fin d, ∑ j : Fin d, (u i * v j) ⊗ₜ[K] evenGen a i j) = _
    rw [map_sum]
    have hterm : ∀ i : Fin d, ofT (∑ j : Fin d, (u i * v j) ⊗ₜ[K] evenGen a i j) =
        ∑ j : Fin d, (u i * v j) •
          (CliffordAlgebra.even.ι QE).bilin (Pi.single i 1) (Pi.single j 1) := by
      intro i
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change algebraMap E CE (u i * v j) * fromK (evenGen a i j) = _
      rw [← Algebra.smul_def]
      congr 1
      dsimp [fromK, evenGen]
      rw [CliffordAlgebra.even.lift_ι]
      change (CliffordAlgebra.even.ι QE).bilin
        (fun k => algebraMap K E (Pi.single (M := fun _ : Fin d => K) i (1 : K) k))
        (fun k => algebraMap K E (Pi.single (M := fun _ : Fin d => K) j (1 : K) k)) = _
      have hsing : ∀ idx : Fin d,
          (fun k => algebraMap K E (Pi.single (M := fun _ : Fin d => K) idx (1 : K) k)) =
            Pi.single idx (1 : E) := by
        intro idx; funext k
        by_cases hk : k = idx
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [hsing i, hsing j]
    simp_rw [hterm]
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : E) := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : E) := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_rhs => rw [hu, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [map_smul, LinearMap.smul_apply, hv, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul]
  have hright : toT.comp ofT = AlgHom.id E (E ⊗[K] CK) := by
    apply Algebra.TensorProduct.ext (by ext)
    apply CliffordAlgebra.even.algHom_ext QK
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro u v
    change toT (ofT ((1 : E) ⊗ₜ[K] (CliffordAlgebra.even.ι QK).bilin u v)) =
      (1 : E) ⊗ₜ[K] (CliffordAlgebra.even.ι QK).bilin u v
    have hof : ofT ((1 : E) ⊗ₜ[K] (CliffordAlgebra.even.ι QK).bilin u v) =
        (CliffordAlgebra.even.ι QE).bilin
          (fun i => algebraMap K E (u i)) (fun i => algebraMap K E (v i)) := by
      change algebraMap E CE 1 * fromK ((CliffordAlgebra.even.ι QK).bilin u v) = _
      rw [map_one, one_mul]
      exact CliffordAlgebra.even.lift_ι QK ehFrom u v
    rw [hof, CliffordAlgebra.even.lift_ι]
    change ∑ i : Fin d, ∑ j : Fin d,
      (algebraMap K E (u i) * algebraMap K E (v j)) ⊗ₜ[K] evenGen a i j = _
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : K) := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : K) := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_rhs => rw [hu, map_sum, LinearMap.sum_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs =>
      rw [map_smul, LinearMap.smul_apply, hv, map_sum, TensorProduct.tmul_smul,
        TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  exact AlgEquiv.ofAlgHom toT ofT hright hleft

/- --- Section 2: Basis, Finrank, and Center of CliffordAlgebra.even --- -/

private lemma even_erasure_parity_injective {I : Type*} [Fintype I] [DecidableEq I]
    (ev : Fintype.card I % 2 = 0) :
    Function.Injective (fun S : Finset I => fun k => (S.erase k).card % 2) := by
  intro S T eq
  have relation (k : I) := congrFun eq k
  have info (U : Finset I) (k : I) :
      (U.erase k).card + (if k ∈ U then 1 else 0) = U.card := by
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · simp [Finset.erase_eq_of_notMem h]
  by_cases par : S.card % 2 = T.card % 2
  · ext k
    have a := info S k
    have b := info T k
    have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all <;> omega
  · have comp : S = Tᶜ := by
      ext k
      have a := info S k
      have b := info T k
      have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
      by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all
      all_goals omega
    have sum : S.card + T.card = Fintype.card I := by rw [comp, Finset.card_compl_add_card]
    omega

private lemma pow_card_le_finrank_of_anticommuting {K A I : Type*} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (g : I → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * g j = -(g j * (g i : A) : A)) :
    2 ^ Fintype.card I ≤ Module.finrank K A := by
  classical
  let flip (k : I) (l : List I) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Finset I) := m.toList
  let word (l : List I) := (l.map g).prod
  have move (k : I) (l : List I) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip, word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j :: l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc
          _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc, anti k j (Ne.symm eq), neg_mul, mul_assoc, ih]
        cases flip k l <;> simp [eq, mul_assoc]
  let v (m : Finset I) : A := word (letters m)
  let T (k : I) : A →ₗ[K] A :=
    { toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
      map_add' := fun _ _ => by simp [mul_add, add_mul]
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let χ (m : Finset I) (k : I) : K := if flip k (letters m) then -1 else 1
  have eig (m : Finset I) (k : I) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]
    cases h : flip k (letters m) <;> simp [χ, v, h, mul_assoc, neg_mul]
  have count (k : I) (l : List I) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e, ih]
      · cases h : flip k l <;> simp [e, h] at ih ⊢ <;> omega
  have erase (k : I) (m : Finset I) : (if flip k (letters m) then 1 else 0 : ℕ) =
      (m.erase k).card % 2 := by
    rw [count]
    have c := m.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset, Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have sep {a b : Finset I} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := by
        intro bad
        exact NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ, ha, hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ, ha, hb] using eq))
      · rfl
    apply ne (even_erasure_parity_injective ev ?_)
    funext k
    change (a.erase k).card % 2 = (b.erase k).card % 2
    rw [← erase k a, ← erase k b]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  simpa using indep.fintype_card_le_finrank

private lemma no_frame_below_pow {K A I : Type*} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (bound : Module.finrank K A < 2 ^ Fintype.card I)
    (w : I → K) (nz : ∀ i, w i ≠ 0) :
    ¬ ∃ x : I → A, (∀ i, x i ^ 2 = algebraMap K A (w i)) ∧
        ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
  rintro ⟨x, sq, anti⟩
  have unit (i : I) : IsUnit (x i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map (algebraMap K A)
  exact (not_le_of_gt bound) (pow_card_le_finrank_of_anticommuting (K := K) ev
    (fun i => (unit i).unit) (fun i j ne => by simpa using anti i j ne))

set_option maxHeartbeats 800000 in
private lemma cliffordEven_finrank_and_center {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (a : Fin (2 * n + 1) → K) (ha : ∀ i, a i ≠ 0) :
    let C0 := CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)
    Module.Finite K C0 ∧ Module.finrank K C0 = 4 ^ n ∧
    (∀ x : C0, (∀ y : C0, x * y = y * x) → ∃ r : K, x = algebraMap K C0 r) := by
  classical
  dsimp only
  let Q := QuadraticMap.weightedSumSquares K a
  let C0 := CliffordAlgebra.even Q
  let g (k : Fin (2 * n)) : C0 := evenGen a 0 k.succ
  have hg_sq (k : Fin (2 * n)) : g k * g k = algebraMap K C0 (- (a 0 * a k.succ)) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single k.succ 1)) *
        (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single k.succ 1)) =
      algebraMap K (CliffordAlgebra Q) (- (a 0 * a k.succ))
    have h0k : (0 : Fin (2 * n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have hanti := clifford_iota_anticomm a h0k.symm
    calc (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single k.succ 1)) *
          (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single k.succ 1))
        = CliffordAlgebra.ι Q (Pi.single 0 1) *
            (CliffordAlgebra.ι Q (Pi.single k.succ 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
            CliffordAlgebra.ι Q (Pi.single k.succ 1) := by simp only [mul_assoc]
      _ = - ((CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
            (CliffordAlgebra.ι Q (Pi.single k.succ 1) * CliffordAlgebra.ι Q (Pi.single k.succ 1))) := by
            rw [hanti]; simp only [mul_neg, neg_mul, mul_assoc]; rfl
      _ = algebraMap K (CliffordAlgebra Q) (- (a 0 * a k.succ)) := by
            rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar,
              weightedSumSquares_single, weightedSumSquares_single, ← map_mul, ← map_neg]
  have hg_anti (i j : Fin (2 * n)) (hij : i ≠ j) : g i * g j = - (g j * g i) := by
    apply Subtype.ext
    change (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single i.succ 1)) *
        (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single j.succ 1)) =
      - ((CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single j.succ 1)) *
        (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single i.succ 1)))
    have h0i : (0 : Fin (2 * n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have h0j : (0 : Fin (2 * n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    have h1 := clifford_iota_anticomm a h0i.symm
    have h2 := clifford_iota_anticomm a h0j.symm
    have h3 := clifford_iota_anticomm a hij'
    calc (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single i.succ 1)) *
          (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single j.succ 1))
        = CliffordAlgebra.ι Q (Pi.single 0 1) *
            (CliffordAlgebra.ι Q (Pi.single i.succ 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
            CliffordAlgebra.ι Q (Pi.single j.succ 1) := by simp only [mul_assoc]
      _ = - ((CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
            (CliffordAlgebra.ι Q (Pi.single i.succ 1) * CliffordAlgebra.ι Q (Pi.single j.succ 1))) := by
            rw [h1]; simp only [mul_neg, neg_mul, mul_assoc]; rfl
      _ = (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
            (CliffordAlgebra.ι Q (Pi.single j.succ 1) * CliffordAlgebra.ι Q (Pi.single i.succ 1)) := by
            rw [h3]; simp only [mul_neg, neg_neg]; rfl
      _ = - (CliffordAlgebra.ι Q (Pi.single 0 1) *
            (CliffordAlgebra.ι Q (Pi.single j.succ 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
            CliffordAlgebra.ι Q (Pi.single i.succ 1)) := by
            rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]; rfl
      _ = _ := by simp only [mul_assoc]
  have hunit (k : Fin (2 * n)) : IsUnit (g k) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq, hg_sq]
    exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (ha 0) (ha k.succ)))).map _
  let gU (k : Fin (2 * n)) : C0ˣ := (hunit k).unit
  have hgU_val (k : Fin (2 * n)) : (gU k : C0) = g k := rfl
  let flip (k : Fin (2 * n)) (l : List (Fin (2 * n))) :=
    l.foldr (fun j b => if j = k then b else !b) false
  let word (l : List (Fin (2 * n))) : C0ˣ := (l.map gU).prod
  have move (k : Fin (2 * n)) (l : List (Fin (2 * n))) :
      g k * (word l : C0) = if flip k l then -((word l : C0) * g k) else (word l : C0) * g k := by
    induction l with
    | nil => simp [flip, word]
    | cons j l ih =>
      change g k * (g j * (word l : C0)) = _
      have split : flip k (j :: l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change g k * (g j * (word l : C0)) =
        if _ then -(g j * (word l : C0) * g k) else g j * (word l : C0) * g k
      by_cases eq : j = k
      · subst j
        calc g k * (g k * (word l : C0))
            = g k * (if flip k l then -((word l : C0) * g k) else (word l : C0) * g k) :=
              congrArg (fun z : C0 => g k * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc, hg_anti k j (Ne.symm eq), neg_mul, mul_assoc, ih]
        cases flip k l <;> simp [eq, mul_assoc]
  let v (S : Finset (Fin (2 * n))) : C0 := word S.toList
  let T (k : Fin (2 * n)) : C0 →ₗ[K] C0 :=
    { toFun := fun x => g k * x * ((gU k)⁻¹ : C0ˣ)
      map_add' := fun _ _ => by simp [mul_add, add_mul]
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let χ (S : Finset (Fin (2 * n))) (k : Fin (2 * n)) : K := if flip k S.toList then -1 else 1
  have eig (S : Finset (Fin (2 * n))) (k : Fin (2 * n)) : T k (v S) = χ S k • v S := by
    change (g k * (word S.toList : C0)) * ((gU k)⁻¹ : C0ˣ) = _
    rw [move]
    cases h : flip k S.toList <;> simp [χ, v, h, mul_assoc, neg_mul, ← hgU_val]
  have count (k : Fin (2 * n)) (l : List (Fin (2 * n))) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e, ih]
      · cases h : flip k l <;> simp [e, h] at ih ⊢ <;> omega
  have erase (k : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
      (if flip k S.toList then 1 else 0 : ℕ) = (S.erase k).card % 2 := by
    rw [count]
    have c := S.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset, Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have diff : (-1 : K) ≠ 1 := fun bad => NeZero.ne (2 : K) (by linear_combination -bad)
  have sep {S₁ S₂ : Finset (Fin (2 * n))} (hne : S₁ ≠ S₂) : ∃ k, χ S₁ k ≠ χ S₂ k := by
    by_contra! same
    have flags : (fun k => flip k S₁.toList) = (fun k => flip k S₂.toList) := by
      funext k
      have eq := same k
      cases ha : flip k S₁.toList <;> cases hb : flip k S₂.toList
      · rfl
      · exact False.elim (diff (by simpa [χ, ha, hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ, ha, hb] using eq))
      · rfl
    apply hne (even_erasure_parity_injective (by simp) ?_)
    funext k
    change (S₁.erase k).card % 2 = (S₂.erase k).card % 2
    rw [← erase k S₁, ← erase k S₂]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have h1ne : (1 : C0) ≠ 0 := by
    intro h
    have hcl : (1 : CliffordAlgebra Q) = 0 := congrArg Subtype.val h
    haveI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
    exact one_ne_zero hcl
  haveI : Nontrivial C0 := nontrivial_of_ne 1 0 h1ne
  have hindep : LinearIndependent K v :=
    independent_of_profiles v (fun S => (word S.toList).ne_zero) T χ eig sep
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    let W := Submodule.span K (Set.range v)
    have hmem_mul_g : ∀ (k : Fin (2 * n)) (S : Finset (Fin (2 * n))), g k * v S ∈ W := by
      intro k S
      have hlist : ∀ (l : List (Fin (2 * n))), l.Nodup →
          ∃ c : K, g k * (word l : C0) = c • v (if k ∈ l then l.toFinset.erase k else insert k l.toFinset) := by
        intro l
        induction l with
        | nil =>
          intro _
          refine ⟨1, ?_⟩
          simp [v, word]
          exact (hgU_val k).symm
        | cons j t ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          obtain ⟨hjt, ht⟩ := hnd
          have hword_cons : (word (j :: t) : C0) = g j * (word t : C0) := rfl
          rw [hword_cons]
          by_cases hkj : k = j
          · subst hkj
            rw [← mul_assoc, hg_sq, ← Algebra.smul_def]
            have hset : (if k ∈ k :: t then (k :: t).toFinset.erase k else insert k (k :: t).toFinset) = t.toFinset := by
              rw [if_pos List.mem_cons_self, List.toFinset_cons, Finset.erase_insert]
              simpa using hjt
            rw [hset]
            have hperm : ∃ s : K, (word t : C0) = s • v t.toFinset := by
              have hnodup_both : ∀ (l₁ l₂ : List (Fin (2 * n))), l₁.Perm l₂ →
                  ∃ s : K, (word l₁ : C0) = s • (word l₂ : C0) := by
                intro l₁ l₂ hp
                induction hp with
                | nil => exact ⟨1, by simp [word]⟩
                | cons x _ ihp =>
                  obtain ⟨s, hs⟩ := ihp
                  exact ⟨s, by change g x * (word _ : C0) = _; rw [hs, mul_smul_comm]; rfl⟩
                | swap x y l =>
                  by_cases hxy : x = y
                  · subst hxy; exact ⟨1, by simp⟩
                  · refine ⟨-1, ?_⟩
                    change g y * (g x * (word l : C0)) = (-1 : K) • (g x * (g y * (word l : C0)))
                    rw [← mul_assoc, hg_anti y x (Ne.symm hxy), neg_mul, mul_assoc, neg_one_smul]
                | trans _ _ ih₁ ih₂ =>
                  obtain ⟨s₁, hs₁⟩ := ih₁
                  obtain ⟨s₂, hs₂⟩ := ih₂
                  exact ⟨s₁ * s₂, by rw [hs₁, hs₂, smul_smul]⟩
              have hp : t.Perm t.toFinset.toList :=
                (List.perm_ext_iff_of_nodup ht (Finset.nodup_toList _)).mpr (fun x => by simp)
              exact hnodup_both t t.toFinset.toList hp
            obtain ⟨s, hs⟩ := hperm
            exact ⟨-(a 0 * a k.succ) * s, by rw [hs, smul_smul]⟩
          · rw [← mul_assoc, hg_anti k j hkj, neg_mul, mul_assoc]
            obtain ⟨c, hc⟩ := ih ht
            rw [hc, mul_smul_comm, ← neg_smul]
            have hperm : ∀ (l₁ l₂ : List (Fin (2 * n))), l₁.Perm l₂ →
                ∃ s : K, (word l₁ : C0) = s • (word l₂ : C0) := by
              intro l₁ l₂ hp
              induction hp with
              | nil => exact ⟨1, by simp [word]⟩
              | cons x _ ihp =>
                obtain ⟨s, hs⟩ := ihp
                exact ⟨s, by change g x * (word _ : C0) = _; rw [hs, mul_smul_comm]; rfl⟩
              | swap x y l =>
                by_cases hxy : x = y
                · subst hxy; exact ⟨1, by simp⟩
                · refine ⟨-1, ?_⟩
                  change g y * (g x * (word l : C0)) = (-1 : K) • (g x * (g y * (word l : C0)))
                  rw [← mul_assoc, hg_anti y x (Ne.symm hxy), neg_mul, mul_assoc, neg_one_smul]
              | trans _ _ ih₁ ih₂ =>
                obtain ⟨s₁, hs₁⟩ := ih₁
                obtain ⟨s₂, hs₂⟩ := ih₂
                exact ⟨s₁ * s₂, by rw [hs₁, hs₂, smul_smul]⟩
            let S₁ := if k ∈ t then t.toFinset.erase k else insert k t.toFinset
            let S₂ := if k ∈ j :: t then (j :: t).toFinset.erase k else insert k (j :: t).toFinset
            have hj_not_S1 : j ∉ S₁ := by
              dsimp [S₁]
              split_ifs <;> simp [hjt, Ne.symm hkj]
            have hS2_eq : S₂ = insert j S₁ := by
              dsimp [S₁, S₂]
              by_cases hkt : k ∈ t
              · rw [if_pos (List.mem_cons_of_mem j hkt), if_pos hkt, List.toFinset_cons,
                  Finset.erase_insert_of_ne (Ne.symm hkj)]
              · have hkn : k ∉ j :: t := by simp [hkj, hkt]
                rw [if_neg hkn, if_neg hkt, List.toFinset_cons, Finset.insert_comm]
            have hp : (j :: S₁.toList).Perm S₂.toList := by
              have hnd1 : (j :: S₁.toList).Nodup :=
                List.nodup_cons.mpr ⟨by simpa using hj_not_S1, Finset.nodup_toList S₁⟩
              exact (List.perm_ext_iff_of_nodup hnd1 (Finset.nodup_toList S₂)).mpr (fun x => by
                simp [hS2_eq])
            obtain ⟨s, hs⟩ := hperm (j :: S₁.toList) S₂.toList hp
            refine ⟨-c * s, ?_⟩
            change (-c) • (g j * (word S₁.toList : C0)) = _
            have hstep : g j * (word S₁.toList : C0) = (word (j :: S₁.toList) : C0) := rfl
            rw [hstep, hs, smul_smul]
      obtain ⟨c, hc⟩ := hlist S.toList (Finset.nodup_toList S)
      rw [hc]
      exact Submodule.smul_mem W c (Submodule.subset_span ⟨_, rfl⟩)
    have hmul_g : ∀ (k : Fin (2 * n)) (x : C0), x ∈ W → g k * x ∈ W := by
      intro k x hx
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨S, rfl⟩ := hy; exact hmem_mul_g k S
      | zero => simp
      | add y z _ _ ihy ihz => rw [mul_add]; exact W.add_mem ihy ihz
      | smul r y _ ihy => rw [mul_smul_comm]; exact W.smul_mem r ihy
    have h1W : (1 : C0) ∈ W := by
      have hv0 : v ∅ = 1 := by simp [v, word]
      rw [← hv0]
      exact Submodule.subset_span ⟨∅, rfl⟩
    have hevenGen_mul : ∀ (i j : Fin (2 * n + 1)) (x : C0), x ∈ W → evenGen a i j * x ∈ W := by
      intro i j x hx
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [evenGen_diag, ← Algebra.smul_def]; exact W.smul_mem _ hx
      · exact hmul_g j' x hx
      · rw [show evenGen a i'.succ 0 = - g i' from eq_neg_of_add_eq_zero_left
          (evenGen_add_swap a (Fin.succ_ne_zero i')), neg_mul]
        exact W.neg_mem (hmul_g i' x hx)
      · by_cases hij : i' = j'
        · subst hij
          rw [evenGen_diag, ← Algebra.smul_def]
          exact W.smul_mem _ hx
        · have hprod : g i' * g j' = (- a 0) • evenGen a i'.succ j'.succ := by
            apply Subtype.ext
            change (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single i'.succ 1)) *
                (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single j'.succ 1)) =
              (- a 0) • (CliffordAlgebra.ι Q (Pi.single i'.succ 1) * CliffordAlgebra.ι Q (Pi.single j'.succ 1))
            have h1 := clifford_iota_anticomm a (Fin.succ_ne_zero i')
            calc (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single i'.succ 1)) *
                  (CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single j'.succ 1))
                = CliffordAlgebra.ι Q (Pi.single 0 1) *
                    (CliffordAlgebra.ι Q (Pi.single i'.succ 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
                    CliffordAlgebra.ι Q (Pi.single j'.succ 1) := by simp only [mul_assoc]
              _ = - ((CliffordAlgebra.ι Q (Pi.single 0 1) * CliffordAlgebra.ι Q (Pi.single 0 1)) *
                    (CliffordAlgebra.ι Q (Pi.single i'.succ 1) * CliffordAlgebra.ι Q (Pi.single j'.succ 1))) := by
                    rw [h1]; simp only [mul_neg, neg_mul, mul_assoc]; rfl
              _ = _ := by
                    rw [CliffordAlgebra.ι_sq_scalar, weightedSumSquares_single,
                      ← Algebra.smul_def, ← neg_smul]
          have heq : evenGen a i'.succ j'.succ = (-(a 0))⁻¹ • (g i' * g j') := by
            rw [hprod, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (ha 0)), one_smul]
          rw [heq, smul_mul_assoc, mul_assoc]
          exact W.smul_mem _ (hmul_g i' _ (hmul_g j' x hx))
    have hbilin_mul : ∀ (u w : Fin (2 * n + 1) → K) (x : C0), x ∈ W →
        (CliffordAlgebra.even.ι Q).bilin u w * x ∈ W := by
      intro u w x hx
      have hu : u = ∑ i : Fin (2 * n + 1), u i • Pi.single i (1 : K) := by
        ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hw : w = ∑ j : Fin (2 * n + 1), w j • Pi.single j (1 : K) := by
        ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hu, map_sum, LinearMap.sum_apply, Finset.sum_mul]
      refine W.sum_mem fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, hw, map_sum, Finset.smul_sum, Finset.sum_mul]
      refine W.sum_mem fun j _ => ?_
      rw [map_smul, smul_smul, smul_mul_assoc]
      exact W.smul_mem _ (hevenGen_mul i j x hx)
    have hmemW : ∀ x : C0, x ∈ W := by
      rintro ⟨x, hx⟩
      induction x, hx using CliffordAlgebra.even_induction Q with
      | algebraMap r =>
        have : (⟨algebraMap K (CliffordAlgebra Q) r, Subalgebra.algebraMap_mem C0 r⟩ : C0) =
            r • (1 : C0) := by
          apply Subtype.ext
          change algebraMap K (CliffordAlgebra Q) r = r • (1 : CliffordAlgebra Q)
          rw [Algebra.algebraMap_eq_smul_one]
        rw [this]
        exact W.smul_mem r h1W
      | add x y hx hy ihx ihy =>
        exact W.add_mem ihx ihy
      | ι_mul_ι_mul u w x hx ih =>
        exact hbilin_mul u w ⟨x, hx⟩ ih
    exact top_unique fun x _ => hmemW x
  let bC0 : Module.Basis (Finset (Fin (2 * n))) K C0 := Module.Basis.mk hindep (le_of_eq hspan.symm)
  have hFin : Module.Finite K C0 := Module.Finite.of_basis bC0
  have hRank : Module.finrank K C0 = 4 ^ n := by
    rw [Module.finrank_eq_card_basis bC0, Fintype.card_finset, Fintype.card_fin,
      show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hbC0 (S : Finset (Fin (2 * n))) : bC0 S = v S := Module.Basis.mk_apply hindep _ S
  refine ⟨hFin, hRank, ?_⟩
  intro x hcomm
  refine ⟨bC0.repr x ∅, ?_⟩
  have hrepr := (bC0.sum_repr x).symm
  conv_lhs => rw [hrepr]
  rw [Finset.sum_eq_single ∅]
  · rw [hbC0 ∅]
    have hv0 : v ∅ = 1 := by simp [v, word]
    rw [hv0, Algebra.algebraMap_eq_smul_one]
  · intro S _ hSne
    have hcoeff0 : bC0.repr x S = 0 := by
      obtain ⟨k, hk⟩ := sep hSne
      have hTx : T k x = x := by
        dsimp [T]
        rw [← hcomm (g k), mul_assoc, ← hgU_val, Units.mul_inv, mul_one]
      have hTx_repr : bC0.repr (T k x) S = χ S k * bC0.repr x S := by
        conv_lhs => rw [hrepr]
        rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single S]
        · rw [map_smul, hbC0 S, eig S k, ← hbC0 S, map_smul, map_smul, bC0.repr_self]
          simp [mul_comm]
        · intro S' _ hS'
          rw [map_smul, hbC0 S', eig S' k, ← hbC0 S', map_smul, map_smul, bC0.repr_self]
          simp [Finsupp.single_apply, hS']
        · intro h; exact absurd (Finset.mem_univ S) h
      have hχ0 : χ ∅ k = 1 := by simp [χ, flip]
      rw [hχ0] at hk
      rw [hTx] at hTx_repr
      have hdiff : (χ S k - 1) * bC0.repr x S = 0 := by linear_combination -hTx_repr
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hk)
    rw [hcoeff0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ ∅) h

/- --- Section 3: Quadratic Extension Matrix Decomposition --- -/

private lemma quadratic_pair_criterion {D : Type*} [DivisionRing D] (δ : D) :
    (∀ a b c d : D, a * c + b * δ * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ↔ (∀ u : D, u * u ≠ δ) := by
  constructor
  · intro nozero u square
    have first : -u * u + 1 * δ * 1 = 0 := by simp [square]
    have second : -u * 1 + 1 * u = 0 := by simp
    rcases nozero (-u) 1 u 1 first second with zero | zero <;> exact one_ne_zero zero.2
  · intro nosquare a b c d hre him
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, rfl⟩
      · right
        exact ⟨(mul_eq_zero.mp (by simpa using hre)).resolve_left ha,
          (mul_eq_zero.mp (by simpa using him)).resolve_left ha⟩
    let u := b⁻¹ * a
    have bu : b * u = a := by simp [u, hb]
    have real : u * c + δ * d = 0 := by
      apply (mul_eq_zero.mp (show b * (u * c + δ * d) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using hre)).resolve_left hb
    have imag : u * d + c = 0 := by
      apply (mul_eq_zero.mp (show b * (u * d + c) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using him)).resolve_left hb
    have ceq : c = -(u * d) := (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using imag))
    have cancel : (δ - u * u) * d = 0 := by
      rw [ceq, mul_neg, ← mul_assoc] at real
      rw [sub_mul, sub_eq_neg_add]
      exact real
    have dz : d = 0 := (mul_eq_zero.mp cancel).resolve_left
      (sub_ne_zero.mpr (nosquare u).symm)
    exact Or.inr ⟨by simpa [dz] using ceq, dz⟩

private lemma nosquare_iff_quadratic_tensor {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (δ : K) :
    NoZeroDivisors (QuadraticAlgebra K δ 0 ⊗[K] D) ↔
      ∀ u : D, u * u ≠ algebraMap K D δ := by
  let Q := QuadraticAlgebra K δ 0
  let w : Q := QuadraticAlgebra.omega
  let pair (a b : D) : Q ⊗[K] D := (1 : Q) ⊗ₜ[K] a + w ⊗ₜ[K] b
  let re : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
  let im : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
  have parts (a b : D) : re (pair a b) = a ∧ im (pair a b) = b := by
    have re1 : (1 : Q).re = 1 := rfl
    have im1 : (1 : Q).im = 0 := rfl
    simp [pair, re, im, w, re1, im1]
  have zero (a b : D) : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      exact ⟨(parts a b).1.symm.trans ((congrArg re h).trans (map_zero re)),
        (parts a b).2.symm.trans ((congrArg im h).trans (map_zero im))⟩
    · rintro ⟨rfl, rfl⟩
      simp [pair]
  have decompose (x : Q ⊗[K] D) : ∃ a b, x = pair a b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, ((zero 0 0).2 ⟨rfl, rfl⟩).symm⟩
    | tmul v d =>
      obtain ⟨r, s⟩ := v
      refine ⟨r • d, s • d, ?_⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
      simp [pair, w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by simp only [pair, TensorProduct.tmul_add]; abel⟩
  have product (a b c d : D) :
      pair a b * pair c d = pair (a * c + b * algebraMap K D δ * d) (a * d + b * c) := by
    have ww : w * w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    have scalar : b * algebraMap K D δ * d = δ • (b * d) := by
      rw [← Algebra.commutes δ b, ← Algebra.smul_def, smul_mul_assoc]
    simp only [pair, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ww, scalar, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  rw [← quadratic_pair_criterion]
  constructor
  · intro domain a b c d hre him
    have z : pair a b * pair c d = 0 := (product a b c d).trans ((zero _ _).2 ⟨hre, him⟩)
    exact (domain.eq_zero_or_eq_zero_of_mul_eq_zero z).imp (zero a b).mp (zero c d).mp
  · intro criterion
    constructor
    intro x y h
    obtain ⟨a, b, rfl⟩ := decompose x
    obtain ⟨c, d, rfl⟩ := decompose y
    obtain ⟨hre, him⟩ := (zero _ _).mp ((product a b c d).symm.trans h)
    exact (criterion a b c d hre him).imp (zero a b).mpr (zero c d).mpr

set_option maxHeartbeats 800000 in
private lemma quad_tensor_div_or_m2 {L B : Type} [Field L] [NeZero (2 : L)]
    [Ring B] [Nontrivial B] [Algebra L B] [FiniteDimensional L B] [NoZeroDivisors B]
    {n : ℕ} (hn : 1 ≤ n) (hrank : Module.finrank L B = 4 ^ n)
    (hZ : ∀ x : B, (∀ y : B, x * y = y * x) → ∃ r : L, x = algebraMap L B r)
    (δ : L) (hnsq : ∀ r : L, r ^ 2 ≠ δ + 0 * r) :
    let Q := QuadraticAlgebra L δ 0
    NoZeroDivisors (Q ⊗[L] B) ∨
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra Q D)
      (_ : Module.Finite Q D) (_ : NoZeroDivisors D),
      Module.finrank Q D = 4 ^ (n - 1) ∧
      Nonempty ((Q ⊗[L] B) ≃ₐ[Q] Matrix (Fin 2) (Fin 2) D) := by
  classical
  dsimp only
  let Q := QuadraticAlgebra L δ 0
  letI : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨hnsq⟩
  letI : Field Q := inferInstance
  letI : IsDomain B := NoZeroDivisors.to_isDomain B
  letI : DivisionRing B := divisionRingOfFiniteDimensional L B
  by_cases hno : ∀ c : B, c * c ≠ algebraMap L B δ
  · exact Or.inl ((nosquare_iff_quadratic_tensor δ).mpr hno)
  · right
    push Not at hno
    obtain ⟨c, hc⟩ := hno
    have hδ0 : δ ≠ 0 := by
      intro h0
      exact hnsq 0 (by simp [h0])
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc
      exact hδ0 ((algebraMap L B).injective (hc.symm.trans (map_zero _).symm))
    have hc_not_cent : ∃ z : B, c * z ≠ z * c := by
      by_contra h
      push Not at h
      obtain ⟨r, hr⟩ := hZ c h
      have hsq : r ^ 2 = δ := by
        apply (algebraMap L B).injective
        rw [sq, map_mul, ← hr, hc]
      exact hnsq r (by simpa using hsq)
    obtain ⟨z, hz⟩ := hc_not_cent
    let j : B := c * z - z * c
    have hj0 : j ≠ 0 := sub_ne_zero.mpr hz
    have hcj : c * j = - (j * c) := by
      dsimp [j]
      have hsum : c * (c * z - z * c) + (c * z - z * c) * c = 0 := by
        calc c * (c * z - z * c) + (c * z - z * c) * c
            = (c * c) * z - z * (c * c) := by noncomm_ring
          _ = algebraMap L B δ * z - z * algebraMap L B δ := by rw [hc]
          _ = 0 := by rw [Algebra.commutes, sub_self]
      exact eq_neg_of_add_eq_zero_left hsum
    have hcj_inv : c * j⁻¹ = - (j⁻¹ * c) := by
      apply mul_left_cancel₀ hj0
      apply mul_right_cancel₀ hj0
      calc j * (c * j⁻¹) * j = j * c * (j⁻¹ * j) := by simp only [mul_assoc]
        _ = j * c := by rw [inv_mul_cancel₀ hj0, mul_one]
        _ = - (c * j) := by rw [hcj, neg_neg]
        _ = j * (-(j⁻¹ * c)) * j := by
            simp only [mul_neg, neg_mul, ← mul_assoc, mul_inv_cancel₀ hj0, one_mul]
    have hc_inv_j : c⁻¹ * j = - (j * c⁻¹) := by
      apply mul_left_cancel₀ hc0
      apply mul_right_cancel₀ hc0
      calc c * (c⁻¹ * j) * c = (c * c⁻¹) * j * c := by simp only [mul_assoc]
        _ = j * c := by rw [mul_inv_cancel₀ hc0, one_mul]
        _ = - (c * j) := by rw [hcj, neg_neg]
        _ = c * (-(j * c⁻¹)) * c := by
            simp only [mul_neg, neg_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    let Dsub : Subalgebra L B :=
      { carrier := {x : B | x * c = c * x}
        mul_mem' := fun hx hy => by
          change _ * c = c * _
          rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        one_mem' := by simp
        add_mem' := fun hx hy => by
          change (_ + _) * c = c * (_ + _)
          rw [add_mul, mul_add, hx, hy]
        zero_mem' := by simp
        algebraMap_mem' := fun r => Algebra.commutes r c }
    let D := ↥Dsub
    have hD_nzd : NoZeroDivisors D := inferInstance
    have hD_nontriv : Nontrivial D := inferInstance
    let cD : D := ⟨c, rfl⟩
    let toD : Q →+* D :=
      { toFun := fun q =>
          ⟨algebraMap L B q.re + algebraMap L B q.im * c, by
            change (algebraMap L B q.re + algebraMap L B q.im * c) * c =
              c * (algebraMap L B q.re + algebraMap L B q.im * c)
            rw [add_mul, mul_add, Algebra.commutes q.re c, mul_assoc, ← mul_assoc c,
              ← Algebra.commutes q.im c, mul_assoc]⟩
        map_one' := Subtype.ext (by
          change algebraMap L B 1 + algebraMap L B 0 * c = 1
          simp)
        map_zero' := Subtype.ext (by
          change algebraMap L B 0 + algebraMap L B 0 * c = 0
          simp)
        map_add' := fun x y => Subtype.ext (by
          change algebraMap L B (x.re + y.re) + algebraMap L B (x.im + y.im) * c =
            (algebraMap L B x.re + algebraMap L B x.im * c) +
              (algebraMap L B y.re + algebraMap L B y.im * c)
          simp only [map_add, add_mul]; abel)
        map_mul' := fun x y => Subtype.ext (by
          change algebraMap L B (x * y).re + algebraMap L B (x * y).im * c =
            (algebraMap L B x.re + algebraMap L B x.im * c) *
              (algebraMap L B y.re + algebraMap L B y.im * c)
          have hre : (x * y).re = x.re * y.re + δ * (x.im * y.im) := by
            simp [Q, QuadraticAlgebra.re_mul, mul_assoc]
          have him : (x * y).im = x.re * y.im + x.im * y.re := by
            simp [Q, QuadraticAlgebra.im_mul]
          rw [hre, him]
          simp only [map_add, map_mul, add_mul, mul_add]
          have h1 : algebraMap L B x.im * c * algebraMap L B y.re =
              algebraMap L B x.im * algebraMap L B y.re * c := by
            rw [mul_assoc, ← Algebra.commutes, ← mul_assoc]
          have h2 : algebraMap L B x.im * c * (algebraMap L B y.im * c) =
              algebraMap L B δ * (algebraMap L B x.im * algebraMap L B y.im) := by
            calc algebraMap L B x.im * c * (algebraMap L B y.im * c)
                = algebraMap L B x.im * (c * algebraMap L B y.im) * c := by simp only [mul_assoc]
              _ = algebraMap L B x.im * (algebraMap L B y.im * c) * c := by
                    rw [← Algebra.commutes]
              _ = (algebraMap L B x.im * algebraMap L B y.im) * (c * c) := by simp only [mul_assoc]
              _ = algebraMap L B δ * (algebraMap L B x.im * algebraMap L B y.im) := by
                    rw [hc, ← Algebra.commutes]
          rw [h1, h2]
          have h3 : algebraMap L B x.re * (algebraMap L B y.im * c) =
              algebraMap L B x.re * algebraMap L B y.im * c := by simp only [mul_assoc]
          rw [h3]
          abel) }
    have htoD_comm : ∀ (q : Q) (d : D), toD q * d = d * toD q := by
      intro q d
      apply Subtype.ext
      change (algebraMap L B q.re + algebraMap L B q.im * c) * (d : B) =
        (d : B) * (algebraMap L B q.re + algebraMap L B q.im * c)
      rw [add_mul, mul_add, Algebra.commutes, mul_assoc, d.2.symm, ← mul_assoc,
        Algebra.commutes q.im (d : B), mul_assoc]
    letI algQD : Algebra Q D := toD.toAlgebra' htoD_comm
    haveI towerLQD : IsScalarTower L Q D := IsScalarTower.of_algebraMap_eq (fun r => by
      apply Subtype.ext
      change algebraMap L B r = algebraMap L B r + algebraMap L B 0 * c
      simp)
    have h2L : (2 : L) ≠ 0 := NeZero.ne (2 : L)
    let splitB : B ≃ₗ[L] D × D :=
      { toFun := fun x =>
          (⟨(2 : L)⁻¹ • (x + c⁻¹ * x * c), by
            change ((2 : L)⁻¹ • (x + c⁻¹ * x * c)) * c = c * ((2 : L)⁻¹ • (x + c⁻¹ * x * c))
            rw [smul_mul_assoc, mul_smul_comm]
            congr 1
            calc (x + c⁻¹ * x * c) * c = x * c + c⁻¹ * x * (c * c) := by
                  rw [add_mul, mul_assoc]
              _ = x * c + c⁻¹ * x * algebraMap L B δ := by rw [hc]
              _ = x * c + c⁻¹ * (algebraMap L B δ * x) := by
                  rw [mul_assoc, ← Algebra.commutes]
              _ = x * c + (c⁻¹ * c) * c * x := by rw [← hc]; simp only [mul_assoc]
              _ = c * (x + c⁻¹ * x * c) := by
                  rw [inv_mul_cancel₀ hc0, one_mul, mul_add]
                  have hcx : c * (c⁻¹ * x * c) = x * c := by
                    calc c * (c⁻¹ * x * c) = (c * c⁻¹) * x * c := by simp only [mul_assoc]
                      _ = x * c := by rw [mul_inv_cancel₀ hc0, one_mul]
                  rw [hcx, add_comm]⟩,
           ⟨(2 : L)⁻¹ • ((x - c⁻¹ * x * c) * j⁻¹), by
            change ((2 : L)⁻¹ • ((x - c⁻¹ * x * c) * j⁻¹)) * c =
              c * ((2 : L)⁻¹ • ((x - c⁻¹ * x * c) * j⁻¹))
            rw [smul_mul_assoc, mul_smul_comm]
            congr 1
            have hconj : c * (x - c⁻¹ * x * c) = - ((x - c⁻¹ * x * c) * c) := by
              have hcc : c⁻¹ * x * (c * c) = c * x := by
                calc c⁻¹ * x * (c * c) = c⁻¹ * (x * algebraMap L B δ) := by rw [hc, mul_assoc]
                  _ = c⁻¹ * (algebraMap L B δ * x) := by rw [Algebra.commutes]
                  _ = (c⁻¹ * c) * c * x := by rw [← hc]; simp only [mul_assoc]
                  _ = c * x := by rw [inv_mul_cancel₀ hc0, one_mul]
              calc c * (x - c⁻¹ * x * c) = c * x - (c * c⁻¹) * x * c := by
                    rw [mul_sub]; simp only [mul_assoc]
                _ = c * x - x * c := by rw [mul_inv_cancel₀ hc0, one_mul]
                _ = - (x * c - c⁻¹ * x * (c * c)) := by rw [hcc, neg_sub]
                _ = - ((x - c⁻¹ * x * c) * c) := by rw [sub_mul]; simp only [mul_assoc]
            have hjc_inv : j⁻¹ * c = - (c * j⁻¹) := by rw [hcj_inv, neg_neg]
            calc (x - c⁻¹ * x * c) * j⁻¹ * c = (x - c⁻¹ * x * c) * (j⁻¹ * c) := by rw [mul_assoc]
              _ = - ((x - c⁻¹ * x * c) * (c * j⁻¹)) := by rw [hjc_inv, mul_neg]
              _ = - (((x - c⁻¹ * x * c) * c) * j⁻¹) := by simp only [mul_assoc]
              _ = (- ((x - c⁻¹ * x * c) * c)) * j⁻¹ := by rw [neg_mul]
              _ = c * (x - c⁻¹ * x * c) * j⁻¹ := by rw [← hconj]
              _ = c * ((x - c⁻¹ * x * c) * j⁻¹) := by rw [mul_assoc]⟩)
        invFun := fun p => (p.1 : B) + (p.2 : B) * j
        map_add' := fun x y => by
          ext
          · change (2 : L)⁻¹ • (x + y + c⁻¹ * (x + y) * c) =
              (2 : L)⁻¹ • (x + c⁻¹ * x * c) + (2 : L)⁻¹ • (y + c⁻¹ * y * c)
            rw [← smul_add, mul_add, add_mul]; congr 1; abel
          · change (2 : L)⁻¹ • ((x + y - c⁻¹ * (x + y) * c) * j⁻¹) =
              (2 : L)⁻¹ • ((x - c⁻¹ * x * c) * j⁻¹) + (2 : L)⁻¹ • ((y - c⁻¹ * y * c) * j⁻¹)
            rw [← smul_add, ← add_mul, mul_add, add_mul]; congr 1; congr 1; abel
        map_smul' := fun r x => by
          ext
          · change (2 : L)⁻¹ • (r • x + c⁻¹ * (r • x) * c) = r • ((2 : L)⁻¹ • (x + c⁻¹ * x * c))
            rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
          · change (2 : L)⁻¹ • ((r • x - c⁻¹ * (r • x) * c) * j⁻¹) =
              r • ((2 : L)⁻¹ • ((x - c⁻¹ * x * c) * j⁻¹))
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, smul_comm]
        left_inv := fun x => by
          change (2 : L)⁻¹ • (x + c⁻¹ * x * c) + ((2 : L)⁻¹ • ((x - c⁻¹ * x * c) * j⁻¹)) * j = x
          rw [smul_mul_assoc, mul_assoc _ j⁻¹ j, inv_mul_cancel₀ hj0, mul_one, ← smul_add]
          have hsum : (x + c⁻¹ * x * c) + (x - c⁻¹ * x * c) = (2 : L) • x := by
            rw [two_smul]; abel
          rw [hsum, smul_smul, inv_mul_cancel₀ h2L, one_smul]
        right_inv := fun ⟨u, v⟩ => by
          ext
          · change (2 : L)⁻¹ • (((u : B) + (v : B) * j) + c⁻¹ * ((u : B) + (v : B) * j) * c) = (u : B)
            have hu : c⁻¹ * (u : B) * c = (u : B) := by
              rw [mul_assoc, u.2, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
            have hv : c⁻¹ * ((v : B) * j) * c = - ((v : B) * j) := by
              calc c⁻¹ * ((v : B) * j) * c = (c⁻¹ * (v : B)) * (j * c) := by simp only [mul_assoc]
                _ = (c⁻¹ * (v : B)) * (- (c * j)) := by rw [hcj, neg_neg]
                _ = - ((c⁻¹ * ((v : B) * c)) * j) := by simp only [mul_neg, mul_assoc]
                _ = - ((c⁻¹ * (c * (v : B))) * j) := by rw [v.2]
                _ = - ((v : B) * j) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
            rw [mul_add, add_mul, hu, hv]
            have hsum : ((u : B) + (v : B) * j) + ((u : B) + -((v : B) * j)) = (2 : L) • (u : B) := by
              rw [two_smul]; abel
            rw [hsum, smul_smul, inv_mul_cancel₀ h2L, one_smul]
          · change (2 : L)⁻¹ • ((((u : B) + (v : B) * j) - c⁻¹ * ((u : B) + (v : B) * j) * c) * j⁻¹) =
              (v : B)
            have hu : c⁻¹ * (u : B) * c = (u : B) := by
              rw [mul_assoc, u.2, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
            have hv : c⁻¹ * ((v : B) * j) * c = - ((v : B) * j) := by
              calc c⁻¹ * ((v : B) * j) * c = (c⁻¹ * (v : B)) * (j * c) := by simp only [mul_assoc]
                _ = (c⁻¹ * (v : B)) * (- (c * j)) := by rw [hcj, neg_neg]
                _ = - ((c⁻¹ * ((v : B) * c)) * j) := by simp only [mul_neg, mul_assoc]
                _ = - ((c⁻¹ * (c * (v : B))) * j) := by rw [v.2]
                _ = - ((v : B) * j) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
            rw [mul_add, add_mul, hu, hv]
            have hsub : ((u : B) + (v : B) * j) - ((u : B) + -((v : B) * j)) =
                (2 : L) • ((v : B) * j) := by rw [two_smul]; abel
            rw [hsub, smul_mul_assoc, smul_smul, inv_mul_cancel₀ h2L, one_smul, mul_assoc,
              mul_inv_cancel₀ hj0, mul_one] }
    have hFinLD : Module.Finite L D := by
      haveI : Module.Finite L (D × D) := Module.Finite.equiv splitB
      exact Module.Finite.of_surjective (LinearMap.fst L D D) Prod.fst_surjective
    haveI : Module.Finite L D := hFinLD
    have hFinQD : Module.Finite Q D := Module.Finite.of_restrictScalars_finite L Q D
    have hrankLD : 2 * Module.finrank L D = 4 ^ n := by
      have h1 := splitB.finrank_eq
      rw [Module.finrank_prod, hrank] at h1
      omega
    have hrankLQ : Module.finrank L Q = 2 := by
      let eqQ : Q ≃ₗ[L] L × L :=
        { toFun := fun q => (q.re, q.im)
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun q => by cases q; rfl
          right_inv := fun p => by cases p; rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eqQ.finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hrankQD : Module.finrank Q D = 4 ^ (n - 1) := by
      have hmul := Module.finrank_mul_finrank L Q D
      rw [hrankLQ] at hmul
      have h4 : 4 * Module.finrank Q D = 4 ^ n := by omega
      have hpow : 4 ^ n = 4 * 4 ^ (n - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp [pow_succ, mul_comm]
      omega
    let w : Q := QuadraticAlgebra.omega
    have hw_sq : w * w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    let e00 : Q ⊗[L] B := (2 : L)⁻¹ • ((1 : Q) ⊗ₜ[L] (1 : B) + w ⊗ₜ[L] c⁻¹)
    let jT : Q ⊗[L] B := (1 : Q) ⊗ₜ[L] j
    let jInvT : Q ⊗[L] B := (1 : Q) ⊗ₜ[L] j⁻¹
    let ιD (d : D) : Q ⊗[L] B := (1 : Q) ⊗ₜ[L] (d : B)
    have hιD_mul (d₁ d₂ : D) : ιD (d₁ * d₂) = ιD d₁ * ιD d₂ := by
      simp [ιD, Algebra.TensorProduct.tmul_mul_tmul]; rfl
    have hιD_add (d₁ d₂ : D) : ιD (d₁ + d₂) = ιD d₁ + ιD d₂ := by
      dsimp [ιD]
      rw [Subalgebra.coe_add, TensorProduct.tmul_add]
    have hιD_one : ιD 1 = 1 := rfl
    have he00_sq : e00 * e00 = e00 := by
      dsimp [e00]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, one_mul, one_mul, one_mul, mul_one, mul_one, hw_sq, TensorProduct.smul_tmul]
      have hδc : δ • (c⁻¹ * c⁻¹) = (1 : B) := by
        rw [Algebra.smul_def, ← hc]
        calc (c * c) * (c⁻¹ * c⁻¹) = c * (c * c⁻¹) * c⁻¹ := by simp only [mul_assoc]
          _ = 1 := by rw [mul_inv_cancel₀ hc0, mul_one, mul_inv_cancel₀ hc0]
      rw [hδc]
      have h2eq : (1 : Q) ⊗ₜ[L] (1 : B) + w ⊗ₜ[L] c⁻¹ + (w ⊗ₜ[L] c⁻¹ + (1 : Q) ⊗ₜ[L] (1 : B)) =
          (2 : L) • ((1 : Q) ⊗ₜ[L] (1 : B) + w ⊗ₜ[L] c⁻¹) := by
        rw [two_smul]; abel
      rw [h2eq, smul_smul]
      have hscal : ((2 : L)⁻¹ * (2 : L)⁻¹) * (2 : L) = (2 : L)⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ h2L, mul_one]
      rw [hscal]
    have he00_comm_D (d : D) : ιD d * e00 = e00 * ιD d := by
      dsimp [ιD, e00]
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      rw [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one, one_mul]
      have hdc : (d : B) * c⁻¹ = c⁻¹ * (d : B) := by
        apply mul_left_cancel₀ hc0
        apply mul_right_cancel₀ hc0
        calc c * ((d : B) * c⁻¹) * c = c * (d : B) * (c⁻¹ * c) := by simp only [mul_assoc]
          _ = c * (d : B) := by rw [inv_mul_cancel₀ hc0, mul_one]
          _ = (d : B) * c := d.2.symm
          _ = c * (c⁻¹ * (d : B)) * c := by
              rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rw [hdc]
    have hj_e00 : jT * e00 = (1 - e00) * jT := by
      dsimp [jT, e00]
      rw [mul_smul_comm, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul,
        show j * c⁻¹ = - (c⁻¹ * j) from by rw [hc_inv_j, neg_neg], TensorProduct.tmul_neg]
      have h1e : (1 : Q ⊗[L] B) - (2 : L)⁻¹ • ((1 : Q) ⊗ₜ[L] (1 : B) + w ⊗ₜ[L] c⁻¹) =
          (2 : L)⁻¹ • ((1 : Q) ⊗ₜ[L] (1 : B) - w ⊗ₜ[L] c⁻¹) := by
        apply_fun ((2 : L) • ·) using fun a b hab => by
          have := congrArg ((2 : L)⁻¹ • ·) hab
          simpa only [smul_smul, inv_mul_cancel₀ h2L, one_smul] using this
        dsimp only
        rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ h2L, one_smul, one_smul, two_smul]
        change (1 : Q) ⊗ₜ[L] (1 : B) + (1 : Q) ⊗ₜ[L] (1 : B) - _ = _
        abel
      rw [h1e, smul_mul_assoc, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, sub_eq_add_neg]
    have hjInv_e00 : jInvT * e00 = (1 - e00) * jInvT := by
      have hjj : jInvT * jT = 1 := by
        simp [jInvT, jT, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hj0]; rfl
      have hjj' : jT * jInvT = 1 := by
        simp [jInvT, jT, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hj0]; rfl
      have hstep : jInvT * e00 * jT = (1 - e00) := by
        calc jInvT * e00 * jT = jInvT * (e00 * jT) := by rw [mul_assoc]
          _ = jInvT * (jT * (1 - e00)) := by
              have hrev : e00 * jT = jT * (1 - e00) := by
                calc e00 * jT = jT - (1 - e00) * jT := by rw [sub_mul, one_mul, sub_sub_cancel]
                  _ = jT - jT * e00 := by rw [← hj_e00]
                  _ = jT * (1 - e00) := by rw [mul_sub, mul_one]
              rw [hrev]
          _ = 1 - e00 := by rw [← mul_assoc, hjj, one_mul]
      calc jInvT * e00 = (jInvT * e00 * jT) * jInvT := by rw [mul_assoc, hjj', mul_one]
        _ = (1 - e00) * jInvT := by rw [hstep]
    have he00_j_e00 : e00 * jT * e00 = 0 := by
      rw [mul_assoc, hj_e00, ← mul_assoc, mul_sub, mul_one, he00_sq, sub_self, zero_mul]
    have he00_jInv_e00 : e00 * jInvT * e00 = 0 := by
      rw [mul_assoc, hjInv_e00, ← mul_assoc, mul_sub, mul_one, he00_sq, sub_self, zero_mul]
    have hjj : jT * jInvT = 1 := by
      simp [jT, jInvT, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hj0]; rfl
    have hjj' : jInvT * jT = 1 := by
      simp [jT, jInvT, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hj0]; rfl
    have hjInv_e00_j : jInvT * e00 * jT = 1 - e00 := by
      rw [hjInv_e00, mul_assoc, hjj', mul_one]
    have hq_e00 (q : Q) : ιD (algebraMap Q D q) * e00 = algebraMap Q (Q ⊗[L] B) q * e00 := by
      have hq : q = algebraMap L Q q.re + q.im • w :=
        QuadraticAlgebra.mk_eq_add_smul_omega q.re q.im
      have hιq : ιD (algebraMap Q D q) =
          q.re • (1 : Q ⊗[L] B) + q.im • ((1 : Q) ⊗ₜ[L] c) := by
        change (1 : Q) ⊗ₜ[L] (algebraMap L B q.re + algebraMap L B q.im * c) = _
        rw [TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          ← Algebra.smul_def, TensorProduct.tmul_smul]
        rfl
      have hce00 : ((1 : Q) ⊗ₜ[L] c) * e00 = (w ⊗ₜ[L] (1 : B)) * e00 := by
        dsimp [e00]
        rw [mul_smul_comm, mul_smul_comm]
        congr 1
        rw [mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, one_mul, mul_one, mul_one,
          one_mul, mul_inv_cancel₀ hc0, hw_sq, TensorProduct.smul_tmul]
        have hδc : δ • c⁻¹ = c := by
          rw [Algebra.smul_def, ← hc, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
        rw [hδc, add_comm]
      rw [hιq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hce00]
      have halg : algebraMap Q (Q ⊗[L] B) q =
          q.re • (1 : Q ⊗[L] B) + q.im • (w ⊗ₜ[L] (1 : B)) := by
        change q ⊗ₜ[L] (1 : B) = _
        conv_lhs => rw [hq]
        rw [TensorProduct.add_tmul, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul']
        rfl
      rw [halg, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    let φFun : Matrix (Fin 2) (Fin 2) D → Q ⊗[L] B := fun M =>
      ιD (M 0 0) * e00 + ιD (M 0 1) * e00 * jT +
      jInvT * ιD (M 1 0) * e00 + jInvT * ιD (M 1 1) * e00 * jT
    let φ : Matrix (Fin 2) (Fin 2) D →ₐ[Q] Q ⊗[L] B :=
      { toFun := φFun
        map_one' := by
          dsimp [φFun]
          have h0 : ιD (0 : D) = 0 := by simp [ιD]
          simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), hιD_one, h0, zero_mul, mul_zero,
            one_mul, mul_one, add_zero, hjInv_e00_j]
          abel
        map_zero' := by
          dsimp [φFun]
          have h0 : ιD (0 : D) = 0 := by simp [ιD]
          simp [h0]
        map_add' := fun M N => by
          dsimp [φFun]
          simp only [Matrix.add_apply, hιD_add, add_mul, mul_add]
          abel
        map_mul' := fun M N => by
          dsimp [φFun]
          have h00_00 (a b : D) : (ιD a * e00) * (ιD b * e00) = ιD (a * b) * e00 := by
            rw [mul_assoc, ← mul_assoc e00, ← he00_comm_D b, mul_assoc, he00_sq, ← mul_assoc, hιD_mul]
          have h00_01 (a b : D) : (ιD a * e00) * (ιD b * e00 * jT) = ιD (a * b) * e00 * jT := by
            rw [← mul_assoc _ _ jT, h00_00]
          have h00_10 (a b : D) : (ιD a * e00) * (jInvT * ιD b * e00) = 0 := by
            calc (ιD a * e00) * (jInvT * ιD b * e00)
                = ιD a * (e00 * jInvT * (ιD b * e00)) := by simp only [mul_assoc]
              _ = ιD a * (e00 * jInvT * (e00 * ιD b)) := by rw [he00_comm_D b]
              _ = ιD a * ((e00 * jInvT * e00) * ιD b) := by simp only [mul_assoc]
              _ = 0 := by rw [he00_jInv_e00, zero_mul, mul_zero]
          have h00_11 (a b : D) : (ιD a * e00) * (jInvT * ιD b * e00 * jT) = 0 := by
            rw [← mul_assoc _ _ jT, h00_10, zero_mul]
          have h01_00 (a b : D) : (ιD a * e00 * jT) * (ιD b * e00) = 0 := by
            calc (ιD a * e00 * jT) * (ιD b * e00)
                = ιD a * (e00 * jT * (e00 * ιD b)) := by rw [he00_comm_D b]; simp only [mul_assoc]
              _ = ιD a * ((e00 * jT * e00) * ιD b) := by simp only [mul_assoc]
              _ = 0 := by rw [he00_j_e00, zero_mul, mul_zero]
          have h01_01 (a b : D) : (ιD a * e00 * jT) * (ιD b * e00 * jT) = 0 := by
            rw [← mul_assoc _ _ jT, h01_00, zero_mul]
          have h01_10 (a b : D) : (ιD a * e00 * jT) * (jInvT * ιD b * e00) = ιD (a * b) * e00 := by
            calc (ιD a * e00 * jT) * (jInvT * ιD b * e00)
                = ιD a * e00 * (jT * jInvT) * (ιD b * e00) := by simp only [mul_assoc]
              _ = (ιD a * e00) * (ιD b * e00) := by rw [hjj, mul_one]
              _ = ιD (a * b) * e00 := h00_00 a b
          have h01_11 (a b : D) : (ιD a * e00 * jT) * (jInvT * ιD b * e00 * jT) =
              ιD (a * b) * e00 * jT := by
            rw [← mul_assoc _ _ jT, h01_10]
          have h10_00 (a b : D) : (jInvT * ιD a * e00) * (ιD b * e00) = jInvT * ιD (a * b) * e00 := by
            rw [mul_assoc jInvT, mul_assoc jInvT, h00_00, ← mul_assoc]
          have h10_01 (a b : D) : (jInvT * ιD a * e00) * (ιD b * e00 * jT) =
              jInvT * ιD (a * b) * e00 * jT := by
            rw [← mul_assoc _ _ jT, h10_00]
          have h10_10 (a b : D) : (jInvT * ιD a * e00) * (jInvT * ιD b * e00) = 0 := by
            rw [mul_assoc jInvT, mul_assoc jInvT, h00_10, mul_zero]
          have h10_11 (a b : D) : (jInvT * ιD a * e00) * (jInvT * ιD b * e00 * jT) = 0 := by
            rw [← mul_assoc _ _ jT, h10_10, zero_mul]
          have h11_00 (a b : D) : (jInvT * ιD a * e00 * jT) * (ιD b * e00) = 0 := by
            calc (jInvT * ιD a * e00 * jT) * (ιD b * e00)
                = jInvT * ((ιD a * e00 * jT) * (ιD b * e00)) := by simp only [mul_assoc]
              _ = 0 := by rw [h01_00, mul_zero]
          have h11_01 (a b : D) : (jInvT * ιD a * e00 * jT) * (ιD b * e00 * jT) = 0 := by
            rw [← mul_assoc _ _ jT, h11_00, zero_mul]
          have h11_10 (a b : D) : (jInvT * ιD a * e00 * jT) * (jInvT * ιD b * e00) =
              jInvT * ιD (a * b) * e00 := by
            calc (jInvT * ιD a * e00 * jT) * (jInvT * ιD b * e00)
                = jInvT * ((ιD a * e00 * jT) * (jInvT * ιD b * e00)) := by simp only [mul_assoc]
              _ = jInvT * (ιD (a * b) * e00) := by rw [h01_10]
              _ = jInvT * ιD (a * b) * e00 := by rw [mul_assoc]
          have h11_11 (a b : D) : (jInvT * ιD a * e00 * jT) * (jInvT * ιD b * e00 * jT) =
              jInvT * ιD (a * b) * e00 * jT := by
            rw [← mul_assoc _ _ jT, h11_10]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, hιD_add, add_mul, mul_add,
            h00_00, h00_01, h00_10, h00_11, h01_00, h01_01, h01_10, h01_11,
            h10_00, h10_01, h10_10, h10_11, h11_00, h11_01, h11_10, h11_11,
            add_zero, zero_add]
          abel
        commutes' := fun q => by
          dsimp [φFun]
          have h0 : ιD (0 : D) = 0 := by simp [ιD]
          have hmat : ∀ i k : Fin 2,
              algebraMap Q (Matrix (Fin 2) (Fin 2) D) q i k =
                if i = k then algebraMap Q D q else 0 := by
            intro i k
            simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
          simp only [hmat, ↓reduceIte, (by decide : ¬ ((0 : Fin 2) = 1)),
            (by decide : ¬ ((1 : Fin 2) = 0)), h0, zero_mul, mul_zero, add_zero, zero_add]
          rw [mul_assoc jInvT, hq_e00, ← mul_assoc, ← Algebra.commutes q jInvT,
            mul_assoc ((algebraMap Q (Q ⊗[L] B)) q), mul_assoc ((algebraMap Q (Q ⊗[L] B)) q),
            hjInv_e00_j, ← mul_add]
          have : e00 + (1 - e00) = 1 := by abel
          rw [this, mul_one]; rfl }
    have hιD_e00_inj : ∀ d : D, ιD d * e00 = 0 → d = 0 := by
      intro d hd
      let re : Q ⊗[L] B →ₗ[L] B :=
        (TensorProduct.lid L B).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor B)
      have hre := congrArg re hd
      rw [map_zero] at hre
      dsimp [ιD, e00] at hre
      rw [mul_smul_comm, map_smul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, map_add] at hre
      have hre1 : re ((1 : Q) ⊗ₜ[L] (d : B)) = (d : B) := by
        change (1 : Q).re • (d : B) = (d : B); simp [show (1 : Q).re = 1 from rfl]
      have hre2 : re (w ⊗ₜ[L] ((d : B) * c⁻¹)) = 0 := by
        change w.re • ((d : B) * c⁻¹) = 0; simp [w]
      rw [hre1, hre2, add_zero] at hre
      apply Subtype.ext
      exact (smul_eq_zero.mp hre).resolve_left (inv_ne_zero h2L)
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro M hM
      have h00 : ιD (M 0 0) * e00 = 0 := by
        have h := congrArg (fun x => e00 * x * e00) hM
        rw [mul_zero, zero_mul] at h
        dsimp [φ, φFun] at h
        have hc1 : e00 * (ιD (M 0 0) * e00) * e00 = ιD (M 0 0) * e00 := by
          rw [← mul_assoc, ← he00_comm_D, mul_assoc, he00_sq, mul_assoc, he00_sq]
        have hc2 : e00 * (ιD (M 0 1) * e00 * jT) * e00 = 0 := by
          rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc e00 jT e00, he00_j_e00, mul_zero, mul_zero]
        have hc3 : e00 * (jInvT * ιD (M 1 0) * e00) * e00 = 0 := by
          calc e00 * (jInvT * ιD (M 1 0) * e00) * e00
              = e00 * jInvT * (ιD (M 1 0) * e00) * e00 := by simp only [mul_assoc]
            _ = (e00 * jInvT * e00) * ιD (M 1 0) * e00 := by rw [he00_comm_D]; simp only [mul_assoc]
            _ = 0 := by rw [he00_jInv_e00, zero_mul, zero_mul]
        have hc4 : e00 * (jInvT * ιD (M 1 1) * e00 * jT) * e00 = 0 := by
          rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc e00 jT e00, he00_j_e00,
            mul_zero, mul_zero, mul_zero]
        simp only [mul_add, add_mul, hc1, hc2, hc3, hc4, add_zero] at h
        exact h
      have h01 : ιD (M 0 1) * e00 = 0 := by
        have h := congrArg (fun x => e00 * x * jInvT * e00) hM
        rw [mul_zero, zero_mul, zero_mul] at h
        dsimp [φ, φFun] at h
        have hc1 : e00 * (ιD (M 0 0) * e00) * jInvT * e00 = 0 := by
          rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc e00 jInvT e00, he00_jInv_e00,
            mul_zero, mul_zero]
        have hc2 : e00 * (ιD (M 0 1) * e00 * jT) * jInvT * e00 = ιD (M 0 1) * e00 := by
          calc e00 * (ιD (M 0 1) * e00 * jT) * jInvT * e00
              = e00 * ιD (M 0 1) * e00 * (jT * jInvT) * e00 := by simp only [mul_assoc]
            _ = ιD (M 0 1) * e00 := by
                rw [hjj, mul_one, ← he00_comm_D, mul_assoc, he00_sq, mul_assoc, he00_sq]
        have hc3 : e00 * (jInvT * ιD (M 1 0) * e00) * jInvT * e00 = 0 := by
          rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc e00 jInvT e00, he00_jInv_e00,
            mul_zero, mul_zero, mul_zero]
        have hc4 : e00 * (jInvT * ιD (M 1 1) * e00 * jT) * jInvT * e00 = 0 := by
          calc e00 * (jInvT * ιD (M 1 1) * e00 * jT) * jInvT * e00
              = e00 * jInvT * (ιD (M 1 1) * e00) * (jT * jInvT) * e00 := by simp only [mul_assoc]
            _ = (e00 * jInvT * e00) * ιD (M 1 1) * e00 := by
                rw [hjj, mul_one, he00_comm_D]; simp only [mul_assoc]
            _ = 0 := by rw [he00_jInv_e00, zero_mul, zero_mul]
        simp only [mul_add, add_mul, hc1, hc2, hc3, hc4, add_zero, zero_add] at h
        exact h
      have h10 : ιD (M 1 0) * e00 = 0 := by
        have h := congrArg (fun x => e00 * jT * x * e00) hM
        rw [mul_zero, zero_mul] at h
        dsimp [φ, φFun] at h
        have hc1 : e00 * jT * (ιD (M 0 0) * e00) * e00 = 0 := by
          calc e00 * jT * (ιD (M 0 0) * e00) * e00
              = (e00 * jT * e00) * ιD (M 0 0) * e00 := by rw [he00_comm_D]; simp only [mul_assoc]
            _ = 0 := by rw [he00_j_e00, zero_mul, zero_mul]
        have hc2 : e00 * jT * (ιD (M 0 1) * e00 * jT) * e00 = 0 := by
          calc e00 * jT * (ιD (M 0 1) * e00 * jT) * e00
              = e00 * jT * ιD (M 0 1) * (e00 * jT * e00) := by simp only [mul_assoc]
            _ = 0 := by rw [he00_j_e00, mul_zero]
        have hc3 : e00 * jT * (jInvT * ιD (M 1 0) * e00) * e00 = ιD (M 1 0) * e00 := by
          calc e00 * jT * (jInvT * ιD (M 1 0) * e00) * e00
              = e00 * (jT * jInvT) * ιD (M 1 0) * e00 * e00 := by simp only [mul_assoc]
            _ = ιD (M 1 0) * e00 := by
                rw [hjj, mul_one, ← he00_comm_D, mul_assoc, he00_sq, mul_assoc, he00_sq]
        have hc4 : e00 * jT * (jInvT * ιD (M 1 1) * e00 * jT) * e00 = 0 := by
          calc e00 * jT * (jInvT * ιD (M 1 1) * e00 * jT) * e00
              = e00 * jT * jInvT * ιD (M 1 1) * (e00 * jT * e00) := by simp only [mul_assoc]
            _ = 0 := by rw [he00_j_e00, mul_zero]
        simp only [mul_add, add_mul, hc1, hc2, hc3, hc4, add_zero, zero_add] at h
        exact h
      have h11 : ιD (M 1 1) * e00 = 0 := by
        have h := congrArg (fun x => e00 * jT * x * jInvT * e00) hM
        rw [mul_zero, zero_mul, zero_mul] at h
        dsimp [φ, φFun] at h
        have hc1 : e00 * jT * (ιD (M 0 0) * e00) * jInvT * e00 = 0 := by
          calc e00 * jT * (ιD (M 0 0) * e00) * jInvT * e00
              = e00 * jT * ιD (M 0 0) * (e00 * jInvT * e00) := by simp only [mul_assoc]
            _ = 0 := by rw [he00_jInv_e00, mul_zero]
        have hc2 : e00 * jT * (ιD (M 0 1) * e00 * jT) * jInvT * e00 = 0 := by
          calc e00 * jT * (ιD (M 0 1) * e00 * jT) * jInvT * e00
              = e00 * jT * (ιD (M 0 1) * e00) * (jT * jInvT) * e00 := by simp only [mul_assoc]
            _ = (e00 * jT * e00) * ιD (M 0 1) * e00 := by
                rw [hjj, mul_one, he00_comm_D]; simp only [mul_assoc]
            _ = 0 := by rw [he00_j_e00, zero_mul, zero_mul]
        have hc3 : e00 * jT * (jInvT * ιD (M 1 0) * e00) * jInvT * e00 = 0 := by
          calc e00 * jT * (jInvT * ιD (M 1 0) * e00) * jInvT * e00
              = e00 * jT * jInvT * ιD (M 1 0) * (e00 * jInvT * e00) := by simp only [mul_assoc]
            _ = 0 := by rw [he00_jInv_e00, mul_zero]
        have hc4 : e00 * jT * (jInvT * ιD (M 1 1) * e00 * jT) * jInvT * e00 = ιD (M 1 1) * e00 := by
          calc e00 * jT * (jInvT * ιD (M 1 1) * e00 * jT) * jInvT * e00
              = e00 * (jT * jInvT) * ιD (M 1 1) * e00 * (jT * jInvT) * e00 := by
                simp only [mul_assoc]
            _ = ιD (M 1 1) * e00 := by
                rw [hjj, mul_one, mul_one, ← he00_comm_D, mul_assoc, he00_sq, mul_assoc, he00_sq]
        simp only [mul_add, add_mul, hc1, hc2, hc3, hc4, add_zero, zero_add] at h
        exact h
      ext i k
      fin_cases i <;> fin_cases k
      · simpa using hιD_e00_inj _ h00
      · simpa using hιD_e00_inj _ h01
      · simpa using hιD_e00_inj _ h10
      · simpa using hιD_e00_inj _ h11
    have hdim_eq : Module.finrank Q (Matrix (Fin 2) (Fin 2) D) = Module.finrank Q (Q ⊗[L] B) := by
      rw [Module.finrank_matrix, Fintype.card_fin, hrankQD, Module.finrank_baseChange, hrank]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ, mul_comm, mul_assoc]
    haveI : FiniteDimensional Q (Matrix (Fin 2) (Fin 2) D) := inferInstance
    haveI : FiniteDimensional Q (Q ⊗[L] B) := inferInstance
    have hφ_surj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hdim_eq).mp hφ_inj
    let eMat : Matrix (Fin 2) (Fin 2) D ≃ₐ[Q] Q ⊗[L] B := AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    exact ⟨D, inferInstance, hD_nontriv, algQD, hFinQD, hD_nzd, hrankQD, ⟨eMat.symm⟩⟩

/- --- Section 4: Merkurjev Polynomial Straightening and Iterated RatFunc --- -/

private noncomputable def polynomialImage (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    A[X] →ₐ[K] RatFunc K ⊗[K] A :=
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  f.comp e.toAlgHom

private lemma polynomialImage_injective (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Function.Injective (polynomialImage K A) := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) s.toLinearMap (RatFunc.algebraMap_injective K)
  exact hf.comp e.injective

private lemma polynomialImage_C (K A : Type*) [Field K] [Ring A] [Algebra K A] (a : A) :
    polynomialImage K A (C a) = (1 : RatFunc K) ⊗ₜ[K] a := by
  simp [polynomialImage, Algebra.TensorProduct.includeLeft_apply]

private lemma polynomialImage_map (K A : Type*) [Field K] [Ring A] [Algebra K A] (p : K[X]) :
    polynomialImage K A (p.map (algebraMap K A)) =
      (algebraMap K[X] (RatFunc K) p) ⊗ₜ[K] (1 : A) := by
  have h : polyEquivTensor K A (p.map (algebraMap K A)) = (1 : A) ⊗ₜ[K] p := by
    apply (polyEquivTensor K A).symm.injective
    rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
  simp [polynomialImage, h]

private lemma polynomialImage_clear (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (xs : List (RatFunc K ⊗[K] A)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q =
      algebraMap (RatFunc K) _ (algebraMap K[X] (RatFunc K) p) * x := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let j := polynomialImage K A
  have mult (p : K[X]) (u : A[X]) : j (p.map (algebraMap K A) * u) = s p • j u := by
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * j u) (polynomialImage_map K A p)
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : A[X]), p ≠ 0 ∧ j b = s p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num.map (algebraMap K A) * C d, r.denom_ne_zero, ?_⟩
      have den : s r.denom * r = s r.num := by
        have nz : s r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [mult, show j (C d) = _ from polynomialImage_C K A d, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, den]
    | add a b ha hb =>
      obtain ⟨p, u, hp, hu⟩ := ha
      obtain ⟨q, v, hq, hv⟩ := hb
      refine ⟨p * q, q.map (algebraMap K A) * u + p.map (algebraMap K A) * v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, mult, mult, hu, hv, smul_smul, smul_smul, mul_comm (s q), map_mul, smul_add]
  suffices ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], j q = s p • x by
    obtain ⟨p, hp, h⟩ := this
    refine ⟨p, hp, fun x hx => ?_⟩
    obtain ⟨q, hq⟩ := h x hx
    exact ⟨q, by rw [show polynomialImage K A q = s p • x from hq, Algebra.smul_def]; rfl⟩
  induction xs with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons x xs ih =>
    obtain ⟨p, u, hp, hu⟩ := clear x
    obtain ⟨q, hq, htail⟩ := ih
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨q.map (algebraMap K A) * u, by rw [mult, hu, smul_smul, mul_comm (s q), map_mul]⟩
    · obtain ⟨v, hv⟩ := htail y hy
      exact ⟨p.map (algebraMap K A) * v, by rw [mult, hv, smul_smul, map_mul]⟩

private lemma polynomialImage_clear_central (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] (xs : List (RatFunc K ⊗[K] A)) :
    ∃ z : RatFunc K ⊗[K] A, z ≠ 0 ∧ (∀ x, Commute z x) ∧
      (∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q = z * x) ∧
      ∃ p : K[X], polynomialImage K A (p.map (algebraMap K A)) = z := by
  obtain ⟨p, hp, h⟩ := polynomialImage_clear K A xs
  let z := algebraMap (RatFunc K) (RatFunc K ⊗[K] A) (algebraMap K[X] (RatFunc K) p)
  have eq : polynomialImage K A (p.map (algebraMap K A)) = z := polynomialImage_map K A p
  have nz : z ≠ 0 := by
    intro hz
    have zeroP := polynomialImage_injective K A (eq.trans (hz.trans (map_zero _).symm))
    apply hp
    exact Polynomial.map_injective (algebraMap K A) (algebraMap K A).injective
      (zeroP.trans (Polynomial.map_zero _).symm)
  exact ⟨z, nz, Algebra.commutes _, h, p, eq⟩

private lemma ratFunc_noZeroDivisors (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [NoZeroDivisors A] : NoZeroDivisors (RatFunc K ⊗[K] A) := by
  classical
  let j : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f : K[X] ⊗[K] A →ₐ[K] RatFunc K ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap (RatFunc.algebraMap_injective K)
  let eqv := (Algebra.TensorProduct.comm K K[X] A).trans (polyEquivTensor K A).symm
  let _ : NoZeroDivisors (K[X] ⊗[K] A) :=
    Function.Injective.noZeroDivisors eqv eqv.injective (map_zero _) (map_mul _)
  have scal (p : K[X]) (a : K[X] ⊗[K] A) : f (p • a) = j p • f a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul q d =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, f, Algebra.TensorProduct.map_tmul,
        map_mul, AlgHom.id_apply]
    | add _ _ ih ih' => rw [smul_add, map_add, ih, ih', map_add, smul_add]
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : K[X] ⊗[K] A), p ≠ 0 ∧ f b = j p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num ⊗ₜ[K] d, r.denom_ne_zero, ?_⟩
      have den : j r.denom * r = j r.num := by
        have nz : j r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [TensorProduct.smul_tmul', smul_eq_mul, den]; rfl
    | add a b ha hb =>
      obtain ⟨p, u, hp, hu⟩ := ha
      obtain ⟨q, v, hq, hv⟩ := hb
      refine ⟨p * q, q • u + p • v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, scal, scal, hu, hv, smul_smul, smul_smul, mul_comm (j q), map_mul, smul_add]
  constructor
  intro x y xy
  obtain ⟨p, u, hp, hu⟩ := clear x
  obtain ⟨q, v, hq, hv⟩ := clear y
  have uv : u * v = 0 := hf (by
    rw [map_mul, hu, hv, map_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, xy,
      smul_zero, smul_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero uv with h | h
  · exact Or.inl ((smul_eq_zero.mp (hu.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hp))
  · exact Or.inr ((smul_eq_zero.mp (hv.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hq))

private lemma polynomial_right_principal {D : Type*} [DivisionRing D] (I : AddSubgroup D[X])
    (nonzero : ∃ p ∈ I, p ≠ 0) (right : ∀ p ∈ I, ∀ q : D[X], p * q ∈ I) :
    ∃ u ∈ I, u.Monic ∧ ∀ p ∈ I, ∃ q, p = u * q := by
  classical
  let property (n : ℕ) := ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n
  have inhabited : ∃ n, property n := by
    obtain ⟨p, hp, notzero⟩ := nonzero
    exact ⟨p.natDegree, p, hp, notzero, rfl⟩
  obtain ⟨p, hp, np, degr⟩ := Nat.find_spec inhabited
  let u := p * C p.leadingCoeff⁻¹
  have mon : u.Monic := monic_mul_leadingCoeff_inv np
  have inI : u ∈ I := right p hp _
  have du : u.natDegree = Nat.find inhabited := by
    dsimp [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr np)), degr]
  refine ⟨u, inI, mon, ?_⟩
  intro v hv
  have sum := modByMonic_add_div v u
  have inside : v %ₘ u ∈ I := by
    have h := I.sub_mem hv (right u inI (v /ₘ u))
    rw [eq_sub_of_add_eq sum]; exact h
  have zero : v %ₘ u = 0 := by
    by_contra ne
    have low := natDegree_lt_natDegree ne (degree_modByMonic_lt v mon)
    have high : Nat.find inhabited ≤ (v %ₘ u).natDegree :=
      Nat.find_min' inhabited ⟨v %ₘ u, inside, ne, rfl⟩
    omega
  exact ⟨v /ₘ u, by simpa [zero] using sum.symm⟩

private lemma principal_fractional_lattice {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x * j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c * x) :
    ∃ u ∈ L, u ≠ 0 ∧ ∀ x ∈ L, ∃ p : D[X], x = u * j p := by
  classical
  obtain ⟨c, hc, denom⟩ := clear
  let I : AddSubgroup D[X] :=
    { carrier := {p | c⁻¹ * j p ∈ L}
      zero_mem' := by simp
      add_mem' := fun hx hy => by
        change c⁻¹ * j (_ + _) ∈ L
        simpa only [map_add, mul_add] using L.add_mem hx hy
      neg_mem' := fun hx => by
        change c⁻¹ * j (-_) ∈ L
        simpa only [map_neg, mul_neg] using L.neg_mem hx }
  have stable (p : D[X]) (hp : p ∈ I) (q : D[X]) : p * q ∈ I := by
    change c⁻¹ * j (p * q) ∈ L
    rw [map_mul, ← mul_assoc]
    exact right _ hp _
  have inhabited : ∃ p ∈ I, p ≠ 0 := by
    obtain ⟨x, hx, xne⟩ := nonzero
    obtain ⟨a, ha⟩ := denom _ hx
    refine ⟨a, ?_, ?_⟩
    · change c⁻¹ * j a ∈ L; rwa [ha, inv_mul_cancel_left₀ hc]
    · intro az; rw [az, map_zero] at ha; exact (mul_ne_zero hc xne) ha.symm
  obtain ⟨p, hp, mon, gen⟩ := polynomial_right_principal I inhabited stable
  have nonzeroP : j p ≠ 0 := fun h => mon.ne_zero (inj ((map_zero j).symm ▸ h))
  refine ⟨c⁻¹ * j p, hp, mul_ne_zero (inv_ne_zero hc) nonzeroP, ?_⟩
  intro x hx
  obtain ⟨v, hv⟩ := denom x hx
  have eq : c⁻¹ * j v = x := by rw [hv, inv_mul_cancel_left₀ hc]
  have mem : v ∈ I := by change c⁻¹ * j v ∈ L; rwa [eq]
  obtain ⟨q, hq⟩ := gen v mem
  exact ⟨q, by rw [← eq, hq, map_mul, mul_assoc]⟩

private lemma simultaneous_polynomial {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x * j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c * x)
    (Y : Set E) (stable : ∀ y ∈ Y, ∀ x ∈ L, y * x ∈ L) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ Y, ∃ p : D[X], j p = u⁻¹ * y * u := by
  obtain ⟨u, hu, une, gen⟩ := principal_fractional_lattice j inj L nonzero right clear
  refine ⟨u, une, ?_⟩
  intro y hy
  obtain ⟨p, eq⟩ := gen (y * u) (stable y hy u hu)
  exact ⟨p, by rw [mul_assoc, eq, inv_mul_cancel_left₀ une]⟩

private lemma stable_words {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (ys : List E) (anti : ys.Pairwise fun a b => b * a = -(a * b))
    (square : ∀ y ∈ ys, ∃ c : R, y * y = algebraMap R E c) :
    ∃ words : List E, 1 ∈ words ∧ ∀ y ∈ ys, ∀ u ∈ words,
      ∃ v ∈ words, ∃ c : R, y * u = v * algebraMap R E c := by
  induction ys with
  | nil => exact ⟨[1], by simp, by simp⟩
  | cons a ys ih =>
    obtain ⟨comm, rest⟩ := List.pairwise_cons.mp anti
    obtain ⟨tail, one, stable⟩ := ih rest (fun _ h => square _ (List.mem_cons_of_mem _ h))
    let all := tail ++ tail.map (fun v => a * v)
    have old {v : E} (h : v ∈ tail) : v ∈ all := List.mem_append_left _ h
    have new {v : E} (h : v ∈ tail) : a * v ∈ all := List.mem_append_right _ (List.mem_map.mpr ⟨v, h, rfl⟩)
    refine ⟨all, old one, ?_⟩
    intro y hy u hu
    have hu' := List.mem_append.mp hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hu' with h | h
      · exact ⟨y * u, new h, 1, by simp⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        obtain ⟨c, hc⟩ := square y (List.mem_cons_self)
        exact ⟨v, old hv, c, by rw [← mul_assoc, hc, Algebra.commutes]⟩
    · rcases hu' with h | h
      · obtain ⟨v, hv, c, hc⟩ := stable y hy u h
        exact ⟨v, old hv, c, hc⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        obtain ⟨w, hw, c, hc⟩ := stable y hy v hv
        exact ⟨a * w, new hw, -c, by rw [← mul_assoc, comm y hy, neg_mul, mul_assoc, hc, ← mul_assoc, map_neg, mul_neg]⟩

private lemma stable_lattice {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : Polynomial D →+* E) (as_poly : ∀ r : R, ∃ p, j p = algebraMap R E r)
    (clear : ∀ w : List E, ∃ c : E, c ≠ 0 ∧ ∀ v ∈ w, ∃ p, j p = c * v)
    (ys : List E) (anti : ys.Pairwise fun a b => b * a = -(a * b))
    (square : ∀ y ∈ ys, ∃ c : R, y * y = algebraMap R E c) :
    ∃ L : AddSubgroup E, (1 : E) ∈ L ∧
      (∀ x ∈ L, ∀ p : Polynomial D, x * j p ∈ L) ∧
      (∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c * x) ∧
      ∀ y ∈ ys, ∀ x ∈ L, y * x ∈ L := by
  classical
  obtain ⟨words, one, stable⟩ := stable_words ys anti square
  let A : Set E := {x | ∃ v ∈ words, ∃ p : Polynomial D, x = v * j p}
  let L := AddSubgroup.closure A
  have term (v : E) (hv : v ∈ words) (p : Polynomial D) : v * j p ∈ L :=
    AddSubgroup.subset_closure ⟨v, hv, p, rfl⟩
  obtain ⟨c, nz, clears⟩ := clear words
  refine ⟨L, by simpa using term 1 one 1, ?_, ⟨c, nz, ?_⟩, ?_⟩
  · intro x hx p
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨v, hv, q, rfl⟩ := hx; simpa [map_mul, mul_assoc] using term v hv (q * p)
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
    | neg _ _ hx => rw [neg_mul]; exact L.neg_mem hx
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, hv, q, rfl⟩ := hx
      obtain ⟨p, hp⟩ := clears v hv
      exact ⟨p * q, by rw [map_mul, hp, mul_assoc]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq, mul_add]⟩
    | neg _ _ hx => obtain ⟨p, hp⟩ := hx; exact ⟨-p, by rw [map_neg, hp, mul_neg]⟩
  · intro y hy x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, hv, q, rfl⟩ := hx
      obtain ⟨w, hw, b, hb⟩ := stable y hy v hv
      obtain ⟨p, hp⟩ := as_poly b
      rw [← mul_assoc, hb, ← hp, mul_assoc, ← map_mul]
      exact term w hw _
    | zero => simp
    | add _ _ _ _ hx hz => rw [mul_add]; exact L.add_mem hx hz
    | neg _ _ hx => rw [mul_neg]; exact L.neg_mem hx

private lemma constant_of_square {D : Type*} [DivisionRing D] (q : D[X]) (a : D)
    (h : q * q = C a) : q = C (q.coeff 0) := by
  by_cases q0 : q = 0
  · simp [q0]
  have deg := natDegree_mul q0 q0
  rw [h, natDegree_C] at deg
  exact eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 700000 in
private lemma components_of_square {D : Type*} [DivisionRing D] (p : D[X]) (u v : D)
    (h : p * p = C u * X ^ 2 + C v) :
    p.coeff 1 * p.coeff 1 = u ∧ p.coeff 0 * p.coeff 0 = v ∧
      p.coeff 1 * p.coeff 0 = -(p.coeff 0 * p.coeff 1) := by
  have le : p.natDegree ≤ 1 := by
    by_cases p0 : p = 0
    · simp [p0]
    have hd := natDegree_mul p0 p0
    have bound : (C u * X ^ 2 + C v).natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_X_pow_le u 2) (by rw [natDegree_C]; omega))
    rw [← h, hd] at bound
    omega
  have hi : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have first := congrArg (fun z : D[X] => z.coeff 0) h
  have second := congrArg (fun z : D[X] => z.coeff 1) h
  have third := congrArg (fun z : D[X] => z.coeff 2) h
  simp only [coeff_add, C_mul_X_pow_eq_monomial] at first second third
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_range_succ] at third
  change p.coeff 0 * p.coeff 2 + p.coeff 1 * p.coeff 1 + p.coeff 2 * p.coeff 0 = u at third
  simp [hi] at third
  simp [mul_coeff_one, coeff_monomial] at second
  simp [coeff_monomial] at first
  exact ⟨third, first, eq_neg_of_add_eq_zero_left (by rwa [add_comm])⟩

private lemma straight_step {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : D[X] →+* E) (inj : Function.Injective j)
    (as_poly : ∀ r : R, ∃ p, j p = algebraMap R E r)
    (clear : ∀ w : List E, ∃ c : E, c ≠ 0 ∧ ∀ v ∈ w, ∃ p, j p = c * v)
    {m : ℕ} (a : Fin m → D) (u v : D) (old : Fin m → E) (y : E)
    (scalar : ∀ i, ∃ c : R, j (C (a i)) = algebraMap R E c)
    (curScalar : ∃ c : R, j (C u * X ^ 2 + C v) = algebraMap R E c)
    (osq : ∀ i, old i * old i = j (C (a i))) (ysq : y * y = j (C u * X ^ 2 + C v))
    (anti : ∀ i k, i ≠ k → old i * old k = -(old k * old i)) (cross : ∀ i, old i * y = -(y * old i)) :
    ∃ g : Fin m → D, ∃ b c : D, (∀ i, g i * g i = a i) ∧ b * b = u ∧ c * c = v ∧ b * c = -(c * b) ∧
      (∀ i k, i ≠ k → g i * g k = -(g k * g i)) ∧ (∀ i, g i * b = -(b * g i)) ∧ (∀ i, g i * c = -(c * g i)) := by
  classical
  let ys := y :: List.ofFn old
  have hanti : ys.Pairwise fun a b => b * a = -(a * b) := List.pairwise_cons.mpr ⟨by
    intro w hw; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact cross i,
    List.pairwise_ofFn.mpr fun {_ _} h => anti _ _ h.ne'⟩
  have hsquare (w : E) (hw : w ∈ ys) : ∃ r : R, w * w = algebraMap R E r := by
    rcases List.mem_cons.mp hw with rfl | ht
    · rwa [ysq]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; rw [osq]; exact scalar i
  obtain ⟨L, one, closed, den, stable⟩ := stable_lattice j as_poly clear ys hanti hsquare
  obtain ⟨k, k0, hk⟩ := simultaneous_polynomial j inj L ⟨1, one, one_ne_zero⟩ closed den {z | z ∈ ys} stable
  let conj (z : E) := k⁻¹ * z * k
  have mul (x z : E) : conj x * conj z = conj (x * z) := by simp [conj, mul_assoc, k0]
  have neg (x : E) : conj (-x) = -conj x := by simp [conj]
  have center (p : D[X]) (hp : ∃ c : R, j p = algebraMap R E c) : conj (j p) = j p := by
    obtain ⟨c, hc⟩ := hp
    rw [hc]
    change k⁻¹ * algebraMap R E c * k = _
    rw [mul_assoc, Algebra.commutes, ← mul_assoc, inv_mul_cancel₀ k0, one_mul]
  obtain ⟨Y, hY⟩ := hk y List.mem_cons_self
  choose Q hQ using fun i => hk (old i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have Qsq (i : Fin m) : Q i * Q i = C (a i) := by
    apply inj; rw [map_mul, hQ]
    exact (mul _ _).trans ((congrArg conj (osq i)).trans (center _ (scalar i)))
  have Ysq : Y * Y = C u * X ^ 2 + C v := by
    apply inj; rw [map_mul, hY]
    exact (mul _ _).trans ((congrArg conj ysq).trans (center _ curScalar))
  let g (i : Fin m) := (Q i).coeff 0
  have Qc (i : Fin m) : Q i = C (g i) := constant_of_square _ _ (Qsq i)
  have lifted {p q : D[X]} {x z : E} (hp : j p = conj x) (hq : j q = conj z) (xz : x * z = -(z * x)) :
      p * q = -(q * p) := by
    apply inj; rw [map_neg, map_mul, map_mul, hp, hq, mul, mul, xz, neg]
  obtain ⟨b2, c2, bc⟩ := components_of_square Y u v Ysq
  refine ⟨g, Y.coeff 1, Y.coeff 0, fun i => ?_, b2, c2, bc, ?_, ?_, ?_⟩
  · simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (Qsq i)
  · intro i l hil
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) (hQ l) (anti i l hil))
  · intro i
    have eqn := lifted (hQ i) hY (cross i)
    rw [Qc] at eqn
    simpa using congrArg (fun p : D[X] => p.coeff 1) eqn
  · intro i
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) hY (cross i))

private abbrev Frame {K A : Type} [Field K] [Ring A] [Algebra K A] {m : ℕ} (c : Fin m → K) :=
  ∃ g : Fin m → A, (∀ i, g i * g i = algebraMap K A (c i)) ∧
    ∀ i j, i ≠ j → g i * g j = -(g j * g i)

private lemma frame_step (K A : Type) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] {m : ℕ} (a b : K) (c : Fin m → K) :
    Frame (A := RatFunc K ⊗[K] A)
      (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X ^ 2 + algebraMap K (RatFunc K) a)
        (fun i => algebraMap K (RatFunc K) (c i))) →
    Frame (A := A) (Fin.cons a (Fin.cons b c)) := by
  rintro ⟨g, sqs, anti⟩
  letI := NoZeroDivisors.to_isDomain A
  letI := divisionRingOfFiniteDimensional K A
  let E := RatFunc K ⊗[K] A
  let j := (polynomialImage K A).toRingHom
  let f := (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K))
  letI : Algebra K[X] E := f.toAlgebra' (fun p z => Algebra.commutes _ _)
  have central (p : K[X]) : j (p.map (algebraMap K A)) = algebraMap K[X] E p :=
    polynomialImage_map K A p
  have i1 (k : K) : j (C (algebraMap K A k)) = algebraMap (RatFunc K) E (RatFunc.C k) := by
    have h := central (C k)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C] using h
  have i2 : j (C (algebraMap K A b) * X ^ 2 + C (algebraMap K A a)) =
      algebraMap (RatFunc K) E (RatFunc.C b * RatFunc.X ^ 2 + RatFunc.C a) := by
    have h := central (C b * X ^ 2 + C a)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have one_ne : (1 : E) ≠ 0 := fun h => one_ne_zero
    (polynomialImage_injective K A (((map_one j).trans h).trans (map_zero j).symm))
  letI : Nontrivial E := nontrivial_of_ne 1 0 one_ne
  letI : NoZeroDivisors E := ratFunc_noZeroDivisors K A
  letI : IsDomain E := NoZeroDivisors.to_isDomain E
  letI : DivisionRing E := divisionRingOfFiniteDimensional (RatFunc K) E
  obtain ⟨h, v, u, hh, hv, hu, pair, ha, hy, hz⟩ := straight_step (R := K[X]) j
    (polynomialImage_injective K A) (fun p => ⟨_, central p⟩)
    (fun words => by obtain ⟨z, nz, _, mem, _, _⟩ := polynomialImage_clear_central K A words; exact ⟨z, nz, mem⟩)
    (fun i => algebraMap K A (c i)) (algebraMap K A b) (algebraMap K A a)
    (fun i => g i.succ) (g 0)
    (fun i => ⟨C (c i), by simpa using central (C (c i))⟩)
    ⟨C b * X ^ 2 + C a, by
      rw [i2]; change _ = algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) _)
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]⟩
    (fun i => (sqs i.succ).trans (i1 _).symm)
    ((sqs 0).trans i2.symm)
    (fun i k ne => anti i.succ k.succ (fun h => ne (Fin.succ_injective m h)))
    (fun i => anti i.succ 0 i.succ_ne_zero)
  let h1 : Fin (m + 1) → A := Fin.cons v h
  refine ⟨Fin.cons u h1, Fin.cases hu (Fin.cases hv hh), ?_⟩
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h0; exact False.elim (h0 rfl)
  · intro _
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (neg_neg _).symm.trans (congrArg Neg.neg pair).symm
    · exact (neg_neg _).symm.trans (congrArg Neg.neg (hz j)).symm
  · intro _
    refine Fin.cases ?_ (fun i => ?_) i
    · exact pair
    · exact hz i
  · intro hne
    have hne' : i ≠ j := fun h => hne (congrArg Fin.succ h)
    revert hne'
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h0; exact False.elim (h0 rfl)
    · intro _; exact (neg_neg _).symm.trans (congrArg Neg.neg (hy j)).symm
    · intro _; exact hy i
    · intro hne'; exact ha i j (fun h => hne' (congrArg Fin.succ h))

private noncomputable def splitMvPolyZero (k : ℕ) (K : Type) [Field K] :
    MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin k) K[X] := by
  let toF : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin k) K[X] :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i))
  let ofPoly : K[X] →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin (k + 1)))
  let ofFRing : MvPolynomial (Fin k) K[X] →+* MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.eval₂Hom ofPoly.toRingHom (fun i : Fin k => MvPolynomial.X i.succ)
  let ofF : MvPolynomial (Fin k) K[X] →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    { toRingHom := ofFRing
      commutes' := fun c => by
        change ofFRing (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c
        simp [ofFRing, ofPoly] }
  have hleft : ofF.comp toF = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [toF, ofF, ofFRing, ofPoly]
    · simp [toF, ofF, ofFRing]
  have hright : toF.comp ofF = AlgHom.id K _ := by
    apply AlgHom.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C q =>
      change toF (ofFRing (MvPolynomial.C q)) = MvPolynomial.C q
      rw [show ofFRing (MvPolynomial.C q) = ofPoly q from MvPolynomial.eval₂Hom_C _ _ q]
      induction q using Polynomial.induction_on with
      | C c => simp [ofPoly, toF]
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | monomial m c ih =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih, map_mul,
          show ofPoly Polynomial.X = MvPolynomial.X 0 from by simp [ofPoly],
          show toF (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X from by simp [toF],
          ← map_mul, ← map_mul]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, map_mul, ih]
      congr 1
      change toF (ofFRing (MvPolynomial.X i)) = MvPolynomial.X i
      simp [ofFRing, toF]
  exact AlgEquiv.ofAlgHom toF ofF hright hleft

private noncomputable def fracMvPolySuccEmb (k : ℕ) (K : Type) [Field K] :
    MvPolynomial (Fin (k + 1)) K →ₐ[K] FractionRing (MvPolynomial (Fin k) (RatFunc K)) :=
  let jPoly : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let mapR23 : MvPolynomial (Fin k) K[X] →ₐ[K] MvPolynomial (Fin k) (RatFunc K) :=
    MvPolynomial.mapAlgHom jPoly
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin k) (RatFunc K))
    (FractionRing (MvPolynomial (Fin k) (RatFunc K)))).comp (mapR23.comp (splitMvPolyZero k K).toAlgHom)

private lemma fracMvPolySuccEmb_injective (k : ℕ) (K : Type) [Field K] :
    Function.Injective (fracMvPolySuccEmb k K) := by
  let jPoly : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  have hmap_inj : Function.Injective (MvPolynomial.mapAlgHom jPoly :
      MvPolynomial (Fin k) K[X] →ₐ[K] MvPolynomial (Fin k) (RatFunc K)) :=
    fun x y h => MvPolynomial.map_injective jPoly.toRingHom (RatFunc.algebraMap_injective K) h
  exact (IsFractionRing.injective (MvPolynomial (Fin k) (RatFunc K))
    (FractionRing (MvPolynomial (Fin k) (RatFunc K)))).comp
    (hmap_inj.comp (splitMvPolyZero k K).injective)

private noncomputable def fracMvPolySuccHom (k : ℕ) (K : Type) [Field K] :
    FractionRing (MvPolynomial (Fin (k + 1)) K) →ₐ[K]
      FractionRing (MvPolynomial (Fin k) (RatFunc K)) :=
  { toRingHom := IsFractionRing.lift (fracMvPolySuccEmb_injective k K)
    commutes' := fun c => by
      change IsFractionRing.lift (fracMvPolySuccEmb_injective k K)
        (algebraMap (MvPolynomial (Fin (k + 1)) K) _ (MvPolynomial.C c)) = _
      rw [IsFractionRing.lift_algebraMap]
      exact (fracMvPolySuccEmb k K).commutes c }

private noncomputable def fracMvPolySuccEquiv (k : ℕ) (K : Type) [Field K] :
    FractionRing (MvPolynomial (Fin (k + 1)) K) ≃ₐ[K]
      FractionRing (MvPolynomial (Fin k) (RatFunc K)) := by
  let e0 := splitMvPolyZero k K
  let R1 := MvPolynomial (Fin (k + 1)) K
  let R2 := MvPolynomial (Fin k) K[X]
  let R3 := MvPolynomial (Fin k) (RatFunc K)
  let F1 := FractionRing R1
  let F3 := FractionRing R3
  let jPoly : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let mapR23 : R2 →ₐ[K] R3 := MvPolynomial.mapAlgHom jPoly
  let liftAlg : F1 →ₐ[K] F3 := fracMvPolySuccHom k K
  have hlift_surj : Function.Surjective liftAlg := by
    intro z
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R3) z
    have hclear : ∀ f : R3, ∃ d : K[X], d ≠ 0 ∧ ∃ g : R2,
        mapR23 g = MvPolynomial.C (algebraMap K[X] (RatFunc K) d) * f := by
      intro f
      classical
      induction f using MvPolynomial.induction_on with
      | C r =>
        refine ⟨r.denom, r.denom_ne_zero, MvPolynomial.C r.num, ?_⟩
        rw [show mapR23 (MvPolynomial.C r.num) = MvPolynomial.C (algebraMap K[X] (RatFunc K) r.num)
          from MvPolynomial.map_C _ _]
        rw [← map_mul]
        congr 1
        have nz : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm).symm.trans (mul_comm _ _)
      | add f₁ f₂ ih₁ ih₂ =>
        obtain ⟨d₁, hd₁, g₁, hg₁⟩ := ih₁
        obtain ⟨d₂, hd₂, g₂, hg₂⟩ := ih₂
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, MvPolynomial.C d₂ * g₁ + MvPolynomial.C d₁ * g₂, ?_⟩
        rw [map_add, map_mul, map_mul, hg₁, hg₂, mul_add]
        have hC : ∀ s : K[X], mapR23 (MvPolynomial.C s) =
            MvPolynomial.C (algebraMap K[X] (RatFunc K) s) := fun _ => MvPolynomial.map_C _ _
        rw [hC, hC, map_mul, map_mul]
        ring
      | mul_X f i ih =>
        obtain ⟨d, hd, g, hg⟩ := ih
        refine ⟨d, hd, g * MvPolynomial.X i, ?_⟩
        rw [map_mul, hg, show mapR23 (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _,
          mul_assoc]
    obtain ⟨dp, hdp, gp, hgp⟩ := hclear p
    obtain ⟨dq, hdq, gq, hgq⟩ := hclear (q : R3)
    let p1 : R1 := e0.symm (MvPolynomial.C dq * gp)
    let q1 : R1 := e0.symm (MvPolynomial.C dp * gq)
    have hq1_ne : q1 ≠ 0 := by
      intro h0
      have h0' : MvPolynomial.C dp * gq = 0 := by
        simpa [q1] using congrArg e0 h0
      have h1 : mapR23 (MvPolynomial.C dp * gq) = 0 := by rw [h0', map_zero]
      rw [map_mul, show mapR23 (MvPolynomial.C dp) = MvPolynomial.C (algebraMap K[X] (RatFunc K) dp)
        from MvPolynomial.map_C _ _, hgq] at h1
      have hne1 : MvPolynomial.C (algebraMap K[X] (RatFunc K) dp) ≠ (0 : R3) := by
        intro hc
        exact RatFunc.algebraMap_ne_zero hdp ((MvPolynomial.C_eq_zero).mp hc)
      have hne2 : MvPolynomial.C (algebraMap K[X] (RatFunc K) dq) ≠ (0 : R3) := by
        intro hc
        exact RatFunc.algebraMap_ne_zero hdq ((MvPolynomial.C_eq_zero).mp hc)
      exact mul_ne_zero (mul_ne_zero hne1 hne2) (nonZeroDivisors.ne_zero q.2) (by
        rw [← mul_assoc] at h1; exact h1)
    refine ⟨algebraMap R1 F1 p1 / algebraMap R1 F1 q1, ?_⟩
    let dpdq : R3 := MvPolynomial.C (algebraMap K[X] (RatFunc K) (dp * dq))
    have hmap_p1 : liftAlg (algebraMap R1 F1 p1) = algebraMap R3 F3 dpdq * algebraMap R3 F3 p := by
      change IsFractionRing.lift (fracMvPolySuccEmb_injective k K) (algebraMap R1 F1 p1) = _
      rw [IsFractionRing.lift_algebraMap]
      dsimp [fracMvPolySuccEmb, p1, dpdq]
      have hgp' : MvPolynomial.map (IsScalarTower.toAlgHom K K[X] (RatFunc K) : K[X] →+* RatFunc K) gp =
          MvPolynomial.C (algebraMap K[X] (RatFunc K) dp) * p := hgp
      rw [AlgEquiv.apply_symm_apply, map_mul, MvPolynomial.map_C, hgp', ← map_mul]
      congr 1
      change MvPolynomial.C (algebraMap K[X] (RatFunc K) dq) *
          (MvPolynomial.C (algebraMap K[X] (RatFunc K) dp) * p) =
        MvPolynomial.C (algebraMap K[X] (RatFunc K) (dp * dq)) * p
      simp only [map_mul]
      ring
    have hmap_q1 : liftAlg (algebraMap R1 F1 q1) =
        algebraMap R3 F3 dpdq * algebraMap R3 F3 (q : R3) := by
      change IsFractionRing.lift (fracMvPolySuccEmb_injective k K) (algebraMap R1 F1 q1) = _
      rw [IsFractionRing.lift_algebraMap]
      dsimp [fracMvPolySuccEmb, q1, dpdq]
      have hgq' : MvPolynomial.map (IsScalarTower.toAlgHom K K[X] (RatFunc K) : K[X] →+* RatFunc K) gq =
          MvPolynomial.C (algebraMap K[X] (RatFunc K) dq) * (q : R3) := hgq
      rw [AlgEquiv.apply_symm_apply, map_mul, MvPolynomial.map_C, hgq', ← map_mul]
      congr 1
      change MvPolynomial.C (algebraMap K[X] (RatFunc K) dp) *
          (MvPolynomial.C (algebraMap K[X] (RatFunc K) dq) * (q : R3)) =
        MvPolynomial.C (algebraMap K[X] (RatFunc K) (dp * dq)) * (q : R3)
      simp only [map_mul]
      ring
    have hq1F_ne : liftAlg (algebraMap R1 F1 q1) ≠ 0 :=
      (map_ne_zero_iff liftAlg liftAlg.injective).mpr (by
        intro h; exact hq1_ne (IsFractionRing.injective R1 F1 (h.trans (map_zero _).symm)))
    rw [map_div₀, div_eq_iff hq1F_ne, hmap_p1, hmap_q1, ← hpq]
    ring
  exact AlgEquiv.ofBijective liftAlg ⟨liftAlg.injective, hlift_surj⟩

private lemma fracMvPolySuccEquiv_X_zero (k : ℕ) (K : Type) [Field K] :
    fracMvPolySuccEquiv k K (algebraMap (MvPolynomial (Fin (k + 1)) K) _ (MvPolynomial.X 0)) =
      algebraMap (RatFunc K) _ RatFunc.X := by
  change IsFractionRing.lift (fracMvPolySuccEmb_injective k K)
    (algebraMap (MvPolynomial (Fin (k + 1)) K) _ (MvPolynomial.X 0)) = _
  rw [IsFractionRing.lift_algebraMap]
  simp [fracMvPolySuccEmb, splitMvPolyZero, RatFunc.algebraMap_X]
  rfl

private lemma fracMvPolySuccEquiv_X_succ (k : ℕ) (K : Type) [Field K] (i : Fin k) :
    fracMvPolySuccEquiv k K (algebraMap (MvPolynomial (Fin (k + 1)) K) _ (MvPolynomial.X i.succ)) =
      algebraMap (MvPolynomial (Fin k) (RatFunc K)) _ (MvPolynomial.X i) := by
  change IsFractionRing.lift (fracMvPolySuccEmb_injective k K)
    (algebraMap (MvPolynomial (Fin (k + 1)) K) _ (MvPolynomial.X i.succ)) = _
  rw [IsFractionRing.lift_algebraMap]
  simp [fracMvPolySuccEmb, splitMvPolyZero]

private lemma mvPoly_pencil_induction (k : ℕ) :
    ∀ (K A : Type) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
      [FiniteDimensional K A] [NoZeroDivisors A] (a : K) (c : Fin k → K),
      let R := MvPolynomial (Fin k) K
      let L := FractionRing R
      let δ : L := algebraMap K L a +
        ∑ i : Fin k, algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2
      NoZeroDivisors (L ⊗[K] A) ∧
      (∀ x : L ⊗[K] A, x * x = algebraMap L (L ⊗[K] A) δ → Frame (A := A) (Fin.cons a c)) := by
  induction k with
  | zero =>
    intro K A _ _ _ _ _ _ a c
    dsimp only
    let R := MvPolynomial (Fin 0) K
    let L := FractionRing R
    have hK_eq : Function.Bijective (algebraMap K L) := by
      refine ⟨(algebraMap K L).injective, fun z => ?_⟩
      obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) z
      let e0 := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
      have hp : p = MvPolynomial.C (e0 p) := by
        apply e0.injective
        change e0 p = e0 (algebraMap K R (e0 p))
        rw [AlgEquiv.commutes]; rfl
      have hq : (q : R) = MvPolynomial.C (e0 q) := by
        apply e0.injective
        change e0 q = e0 (algebraMap K R (e0 q))
        rw [AlgEquiv.commutes]; rfl
      have hq0 : e0 q ≠ 0 := by
        intro h0
        apply nonZeroDivisors.ne_zero q.2
        rw [hq, h0, map_zero]
      refine ⟨e0 p / e0 q, ?_⟩
      rw [map_div₀, div_eq_iff ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hq0)]
      change algebraMap R L (MvPolynomial.C (e0 p)) = z * algebraMap R L (MvPolynomial.C (e0 q))
      rw [← hq, ← hp, hpq]
    let eKL : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L) hK_eq
    let eT : L ⊗[K] A ≃ₐ[K] A :=
      (Algebra.TensorProduct.congr eKL.symm (AlgEquiv.refl : A ≃ₐ[K] A)).trans
        (Algebra.TensorProduct.lid K A)
    refine ⟨Function.Injective.noZeroDivisors eT eT.injective (map_zero _) (map_mul _), ?_⟩
    intro x hx
    refine ⟨fun _ => eT x, fun i => ?_, fun i j h => (h (Fin.ext (by omega))).elim⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    change eT x * eT x = algebraMap K A a
    rw [← map_mul, hx]
    have hδ : (algebraMap K L a + ∑ i : Fin 0, algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2) =
        algebraMap K L a := by simp
    rw [hδ, ← IsScalarTower.algebraMap_apply K L (L ⊗[K] A), eT.commutes]
  | succ k ih =>
    intro K A _ _ _ _ _ _ a c
    dsimp only
    let S := RatFunc K
    let B := S ⊗[K] A
    letI : NoZeroDivisors B := ratFunc_noZeroDivisors K A
    letI : Nontrivial B :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K S A
        (algebraMap K S).injective
    let a' : S := algebraMap K S (c 0) * RatFunc.X ^ 2 + algebraMap K S a
    let c' : Fin k → S := fun i => algebraMap K S (c i.succ)
    obtain ⟨hnzd_B, hlift_B⟩ := ih S B a' c'
    let Rk := MvPolynomial (Fin k) S
    let Lk := FractionRing Rk
    let R := MvPolynomial (Fin (k + 1)) K
    let L := FractionRing R
    let eL : L ≃ₐ[K] Lk := fracMvPolySuccEquiv k K
    letI : IsScalarTower K S Lk := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let eCancel : Lk ⊗[K] A ≃ₐ[Lk] Lk ⊗[S] B :=
      AlgEquiv.ofLinearEquiv
        (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K S Lk Lk A).symm
        (by simp [B, Algebra.TensorProduct.one_def])
        (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp [B])
    let eFull : L ⊗[K] A ≃ₐ[K] Lk ⊗[S] B :=
      (Algebra.TensorProduct.congr eL (AlgEquiv.refl : A ≃ₐ[K] A)).trans
        (eCancel.restrictScalars K)
    refine ⟨Function.Injective.noZeroDivisors eFull eFull.injective (map_zero _) (map_mul _), ?_⟩
    intro x hx
    have hδ_map : eL (algebraMap K L a +
        ∑ i : Fin (k + 1), algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2) =
      algebraMap S Lk a' +
        ∑ i : Fin k, algebraMap S Lk (c' i) * (algebraMap Rk Lk (MvPolynomial.X i)) ^ 2 := by
      rw [Fin.sum_univ_succ, map_add, map_add, map_sum, eL.commutes, map_mul, map_pow,
        eL.commutes, fracMvPolySuccEquiv_X_zero]
      have htail : ∀ i : Fin k,
          eL (algebraMap K L (c i.succ) * (algebraMap R L (MvPolynomial.X i.succ)) ^ 2) =
            algebraMap S Lk (c' i) * (algebraMap Rk Lk (MvPolynomial.X i)) ^ 2 := by
        intro i
        rw [map_mul, map_pow, eL.commutes, fracMvPolySuccEquiv_X_succ]
        rfl
      simp_rw [htail]
      simp only [a', map_add, map_mul, map_pow]
      change algebraMap K Lk a + (algebraMap K Lk (c 0) * algebraMap S Lk RatFunc.X ^ 2 + _) =
        algebraMap S Lk (algebraMap K S (c 0)) * algebraMap S Lk RatFunc.X ^ 2 +
          algebraMap S Lk (algebraMap K S a) + _
      simp only [← IsScalarTower.algebraMap_apply K S Lk]
      ring
    have heFull_alg (r : L) : eFull (algebraMap L (L ⊗[K] A) r) =
        algebraMap Lk (Lk ⊗[S] B) (eL r) := by
      change eCancel (algebraMap Lk (Lk ⊗[K] A) (eL r)) = algebraMap Lk (Lk ⊗[S] B) (eL r)
      exact eCancel.commutes (eL r)
    have hx' : eFull x * eFull x = algebraMap Lk (Lk ⊗[S] B)
        (algebraMap S Lk a' +
          ∑ i : Fin k, algebraMap S Lk (c' i) * (algebraMap Rk Lk (MvPolynomial.X i)) ^ 2) := by
      rw [← map_mul, hx, heFull_alg, hδ_map]
    have hframeB := hlift_B (eFull x) hx'
    have hdesc := frame_step K A a (c 0) (fun i => c i.succ) hframeB
    have hcons : Fin.cons (c 0) (fun i => c i.succ) = c := Fin.cons_self_tail c
    rwa [hcons] at hdesc

private lemma mvPoly_noZeroDivisors (k : ℕ) (K A : Type) [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A] :
    NoZeroDivisors (FractionRing (MvPolynomial (Fin k) K) ⊗[K] A) :=
  (mvPoly_pencil_induction k K A 0 (fun _ => 0)).1

private noncomputable def matrixTensorEquiv (K Q D : Type*) [Field K] [Field Q] [Algebra K Q]
    [Ring D] [Algebra K D] :
    Q ⊗[K] Matrix (Fin 2) (Fin 2) D ≃ₐ[Q] Matrix (Fin 2) (Fin 2) (Q ⊗[K] D) := by
  let toM : Q ⊗[K] Matrix (Fin 2) (Fin 2) D →ₐ[Q] Matrix (Fin 2) (Fin 2) (Q ⊗[K] D) :=
    Algebra.TensorProduct.lift (Algebra.ofId Q _)
      { toFun := fun M => Matrix.of (fun i j => (1 : Q) ⊗ₜ[K] M i j)
        map_one' := by
          ext i j
          by_cases h : i = j
          · subst h; simp [Algebra.TensorProduct.one_def]
          · simp [h]
        map_mul' := fun M N => by
          ext i j
          simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, TensorProduct.tmul_add,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        map_zero' := by ext i j; simp
        map_add' := fun M N => by ext i j; simp [Matrix.add_apply, TensorProduct.tmul_add]
        commutes' := fun r => by
          ext i j
          by_cases h : i = j
          · subst h
            simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
              Matrix.one_apply_eq, TensorProduct.tmul_smul]
            rfl
          · simp [Algebra.algebraMap_eq_smul_one, h] }
      (fun q M => by
        ext i j
        simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_two, TensorProduct.smul_tmul'])
  let fromM : Matrix (Fin 2) (Fin 2) (Q ⊗[K] D) →ₗ[Q] Q ⊗[K] Matrix (Fin 2) (Fin 2) D :=
    { toFun := fun M =>
        ∑ i : Fin 2, ∑ j : Fin 2,
          TensorProduct.map (LinearMap.id : Q →ₗ[K] Q)
            { toFun := fun d => Matrix.single i j d
              map_add' := fun _ _ => Matrix.single_add _ _ _ _
              map_smul' := fun r d => by
                ext a b
                simp only [Matrix.smul_apply, Matrix.single, Matrix.of_apply, RingHom.id_apply]
                split_ifs <;> simp } (M i j)
      map_add' := fun M N => by
        simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun q M => by
        simp only [Matrix.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        induction M i j using TensorProduct.induction_on with
        | zero => simp
        | tmul r d =>
          change TensorProduct.map _ _ ((q * r) ⊗ₜ[K] d) = q • (r ⊗ₜ[K] Matrix.single i j d)
          simp [TensorProduct.smul_tmul']
        | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy] }
  have hleft : ∀ x, fromM (toM x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q M =>
      have hto : toM (q ⊗ₜ[K] M) = fun i j => q ⊗ₜ[K] M i j := by
        ext i j
        change (algebraMap Q (Matrix (Fin 2) (Fin 2) (Q ⊗[K] D)) q *
          Matrix.of (fun i j => (1 : Q) ⊗ₜ[K] M i j)) i j = _
        simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.one_apply,
          TensorProduct.smul_tmul']
      rw [hto]
      dsimp [fromM]
      simp only [← TensorProduct.tmul_sum]
      congr 1
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · rw [Matrix.sum_apply, Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'; simp [Matrix.single, hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun j' _ => by simp [Matrix.single, hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  have hright : ∀ M, toM (fromM M) = M := by
    intro M
    ext i j
    dsimp [fromM]
    rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single j]
      · induction M i j using TensorProduct.induction_on with
        | zero => simp
        | tmul q d =>
          change toM (q ⊗ₜ[K] Matrix.single i j d) i j = q ⊗ₜ[K] d
          have hto : toM (q ⊗ₜ[K] Matrix.single i j d) = fun a b => q ⊗ₜ[K] Matrix.single i j d a b := by
            ext a b
            change (algebraMap Q (Matrix (Fin 2) (Fin 2) (Q ⊗[K] D)) q *
              Matrix.of (fun a b => (1 : Q) ⊗ₜ[K] Matrix.single i j d a b)) a b = _
            simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.one_apply,
              TensorProduct.smul_tmul']
          rw [hto]
          simp [Matrix.single]
        | add x y ihx ihy => rw [map_add, map_add, Matrix.add_apply, ihx, ihy]
      · intro j' _ hj'
        induction M i j' using TensorProduct.induction_on with
        | zero => simp
        | tmul q d =>
          change toM (q ⊗ₜ[K] Matrix.single i j' d) i j = 0
          have hto : toM (q ⊗ₜ[K] Matrix.single i j' d) = fun a b => q ⊗ₜ[K] Matrix.single i j' d a b := by
            ext a b
            change (algebraMap Q (Matrix (Fin 2) (Fin 2) (Q ⊗[K] D)) q *
              Matrix.of (fun a b => (1 : Q) ⊗ₜ[K] Matrix.single i j' d a b)) a b = _
            simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.one_apply,
              TensorProduct.smul_tmul']
          rw [hto]
          simp [Matrix.single, hj']
        | add x y ihx ihy => rw [map_add, map_add, Matrix.add_apply, ihx, ihy, add_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun j' _ => ?_
      induction M i' j' using TensorProduct.induction_on with
      | zero => simp
      | tmul q d =>
        change toM (q ⊗ₜ[K] Matrix.single i' j' d) i j = 0
        have hto : toM (q ⊗ₜ[K] Matrix.single i' j' d) = fun a b => q ⊗ₜ[K] Matrix.single i' j' d a b := by
          ext a b
          change (algebraMap Q (Matrix (Fin 2) (Fin 2) (Q ⊗[K] D)) q *
            Matrix.of (fun a b => (1 : Q) ⊗ₜ[K] Matrix.single i' j' d a b)) a b = _
          simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.one_apply,
            TensorProduct.smul_tmul']
        rw [hto]
        simp [Matrix.single, hi']
      | add x y ihx ihy => rw [map_add, map_add, Matrix.add_apply, ihx, ihy, add_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact AlgEquiv.ofBijective toM ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩

/- --- Section 5: Proof of H2 --- -/

private lemma main_H2_div_case {K L : Type} [Field K] [NeZero (2 : K)]
    [Field L] [NeZero (2 : L)] [Algebra K L] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n + 1) → K) (ha_nz : ∀ i : Fin (2 * n + 1), a i ≠ 0)
    (hB_nzd : NoZeroDivisors (L ⊗[K] CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)))
    (δ : L) (hnsq : ∀ r : L, r ^ 2 ≠ δ + 0 * r) :
    let Q := QuadraticAlgebra L δ 0
    let aQ : Fin (2 * n + 1) → Q := fun i => algebraMap K Q (a i)
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ)) ∨
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra Q D)
      (_ : Module.Finite Q D) (_ : NoZeroDivisors D),
      Module.finrank Q D = 4 ^ (n - 1) ∧
      Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ) ≃ₐ[Q]
        Matrix (Fin 2) (Fin 2) D) := by
  dsimp only
  let Q := QuadraticAlgebra L δ 0
  letI : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨hnsq⟩
  letI : Field Q := inferInstance
  let aQ : Fin (2 * n + 1) → Q := fun i => algebraMap K Q (a i)
  let C0 := CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)
  obtain ⟨hFinC0, hRankC0, _⟩ := cliffordEven_finrank_and_center a ha_nz
  letI : Module.Finite K C0 := hFinC0
  haveI : Nontrivial C0 := Module.nontrivial_of_finrank_pos (R := K) (by rw [hRankC0]; positivity)
  let B := L ⊗[K] C0
  haveI : NoZeroDivisors B := hB_nzd
  have hRankB : Module.finrank L B = 4 ^ n := by rw [Module.finrank_baseChange, hRankC0]
  haveI : Nontrivial B := Module.nontrivial_of_finrank_pos (R := L) (by rw [hRankB]; positivity)
  let eBL : CliffordAlgebra.even (QuadraticMap.weightedSumSquares L (fun i => algebraMap K L (a i))) ≃ₐ[L] B :=
    cliffordEvenBaseChange a
  have haL_nz : ∀ i, algebraMap K L (a i) ≠ 0 :=
    fun i => (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (ha_nz i)
  have hZB : ∀ x : B, (∀ y : B, x * y = y * x) → ∃ r : L, x = algebraMap L B r := by
    intro x hx
    obtain ⟨_, _, hZCL⟩ := cliffordEven_finrank_and_center (fun i => algebraMap K L (a i)) haL_nz
    obtain ⟨r, hr⟩ := hZCL (eBL.symm x) (fun y => by
      apply eBL.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      exact hx (eBL y))
    refine ⟨r, ?_⟩
    have := congrArg eBL hr
    rw [AlgEquiv.apply_symm_apply, eBL.commutes] at this
    exact this
  let eBC : CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ) ≃ₐ[Q] Q ⊗[K] C0 :=
    cliffordEvenBaseChange a
  let eCancel : Q ⊗[K] C0 ≃ₐ[Q] Q ⊗[L] B :=
    AlgEquiv.ofLinearEquiv
      (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L Q Q C0).symm
      (by simp [B, Algebra.TensorProduct.one_def])
      (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp [B])
  let eTot : CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ) ≃ₐ[Q] Q ⊗[L] B :=
    eBC.trans eCancel
  rcases quad_tensor_div_or_m2 (L := L) (B := B) hn hRankB hZB δ hnsq with hQnzd |
      ⟨D, hRingD, hNontrivD, hAlgD, hFinD, hNzdD, hrankD, ⟨eQM⟩⟩
  · left
    exact Function.Injective.noZeroDivisors eTot eTot.injective (map_zero _) (map_mul _)
  · right
    exact ⟨D, hRingD, hNontrivD, hAlgD, hFinD, hNzdD, hrankD, ⟨eTot.trans eQM⟩⟩

set_option maxHeartbeats 800000 in
private theorem main_H2 :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1.H2 := by
  intro n hn K _ _ a ha_nz hIdx b hb_an
  dsimp only
  have hb_nz : ∀ j : Fin (2 * n + 2), b j ≠ 0 := anisotropic_coeff_ne_zero b hb_an
  let R := MvPolynomial (Fin (2 * n)) K
  let L := FractionRing R
  let idx1 : Fin (2 * n + 2) := Fin.castSucc (Fin.last (2 * n))
  let idx2 : Fin (2 * n + 2) := Fin.last (2 * n + 1)
  let δ : L := - (algebraMap K L (b idx1))⁻¹ *
    (algebraMap K L (b idx2) +
      ∑ k : Fin (2 * n), algebraMap K L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
  let Q := QuadraticAlgebra L δ 0
  have hnsq : ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    have hgen := quadric_radicand_not_sq_gen m (fun j : Fin (m + 3) => b (j.cast (by omega)))
      (fun j => hb_nz _)
    let Rm := MvPolynomial (Fin (m + 1)) K
    let Lm := FractionRing Rm
    let eR : R ≃+* Rm := (MvPolynomial.renameEquiv K (finCongr hm)).toRingEquiv
    have heR_inj : Function.Injective ((algebraMap Rm Lm).comp eR.toRingHom) :=
      (IsFractionRing.injective Rm Lm).comp eR.injective
    let eL : L →+* Lm := IsFractionRing.lift heR_inj
    intro r hr
    have hC : ∀ c : K, eL (algebraMap K L c) = algebraMap K Lm c := by
      intro c
      change IsFractionRing.lift heR_inj (algebraMap R L (MvPolynomial.C c)) =
        algebraMap Rm Lm (MvPolynomial.C c)
      rw [IsFractionRing.lift_algebraMap]
      exact congrArg (algebraMap Rm Lm) ((MvPolynomial.renameEquiv K (finCongr hm)).commutes c)
    have hX : ∀ k : Fin (2 * n), eL (algebraMap R L (MvPolynomial.X k)) =
        algebraMap Rm Lm (MvPolynomial.X (finCongr hm k)) := by
      intro k
      change IsFractionRing.lift heR_inj (algebraMap R L (MvPolynomial.X k)) = _
      rw [IsFractionRing.lift_algebraMap]
      exact congrArg (algebraMap Rm Lm) (MvPolynomial.rename_X (finCongr hm) k)
    have hc1 : (Fin.castSucc (Fin.last (m + 1))).cast (by omega : m + 3 = 2 * n + 2) = idx1 := by
      ext; simp [idx1, hm]
    have hc2 : (Fin.last (m + 2)).cast (by omega : m + 3 = 2 * n + 2) = idx2 := by
      ext; simp [idx2, hm]
    apply hgen (eL r)
    rw [← map_pow, hr]
    dsimp only [δ]
    rw [zero_mul, add_zero, zero_mul, add_zero, map_mul, map_neg, map_inv₀, hC, map_add, hC,
      map_sum, hc1, hc2]
    congr 1
    congr 1
    refine Fintype.sum_equiv (finCongr hm) _ _ (fun k => ?_)
    rw [map_mul, map_pow, hC, hX]
    have hck : ((finCongr hm k).castSucc.castSucc).cast (by omega : m + 3 = 2 * n + 2) =
        k.castSucc.castSucc := by ext; simp
    rw [hck]
  haveI : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap K L).injective
  rcases hIdx with hC0_nzd | ⟨D, hRingD, hNontrivD, hAlgD, hFinD, hNzdD, hrankD, ⟨eMatD⟩⟩
  · let C0 := CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)
    obtain ⟨hFinC0, hRankC0, _⟩ := cliffordEven_finrank_and_center a ha_nz
    letI : Module.Finite K C0 := hFinC0
    haveI : Nontrivial C0 := Module.nontrivial_of_finrank_pos (R := K) (by rw [hRankC0]; positivity)
    have hBnzd : NoZeroDivisors (L ⊗[K] C0) := mvPoly_noZeroDivisors (2 * n) K C0
    exact main_H2_div_case (L := L) (by omega : 1 ≤ n) a ha_nz hBnzd δ hnsq
  · right
    letI : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨hnsq⟩
    letI : Field Q := inferInstance
    let aQ : Fin (2 * n + 1) → Q := fun i => algebraMap K Q (a i)
    let eBC : CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q aQ) ≃ₐ[Q]
        Q ⊗[K] CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) :=
      cliffordEvenBaseChange a
    letI : Ring D := hRingD
    letI : Nontrivial D := hNontrivD
    letI : Algebra K D := hAlgD
    letI : Module.Finite K D := hFinD
    letI : NoZeroDivisors D := hNzdD
    let aP : K := - (b idx1)⁻¹ * b idx2
    let cP : Fin (2 * n) → K := fun k => - (b idx1)⁻¹ * b k.castSucc.castSucc
    have haP_nz : aP ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb_nz idx1))) (hb_nz idx2)
    have hcP_nz : ∀ k : Fin (2 * n), cP k ≠ 0 :=
      fun k => mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb_nz idx1))) (hb_nz _)
    have hδ_eq : δ = algebraMap K L aP +
        ∑ k : Fin (2 * n), algebraMap K L (cP k) * (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
      dsimp [δ, aP, cP]
      rw [mul_add, Finset.mul_sum, map_mul, map_neg, map_inv₀]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_neg, map_inv₀, mul_assoc]
    obtain ⟨hLD_nzd, hLD_lift⟩ := mvPoly_pencil_induction (2 * n) K D aP cP
    letI : NoZeroDivisors (L ⊗[K] D) := hLD_nzd
    have hRankLD : Module.finrank L (L ⊗[K] D) = 4 ^ (n - 1) := by
      rw [Module.finrank_baseChange, hrankD]
    haveI : Nontrivial (L ⊗[K] D) :=
      Module.nontrivial_of_finrank_pos (R := L) (by rw [hRankLD]; positivity)
    letI : IsDomain (L ⊗[K] D) := NoZeroDivisors.to_isDomain _
    letI : DivisionRing (L ⊗[K] D) := divisionRingOfFiniteDimensional L (L ⊗[K] D)
    have hnoSq : ∀ x : L ⊗[K] D, x * x ≠ algebraMap L (L ⊗[K] D) δ := by
      intro x hx
      rw [hδ_eq] at hx
      obtain ⟨g, hsq, hanti⟩ := hLD_lift x hx
      have hbound : Module.finrank K D < 2 ^ Fintype.card (Fin (2 * n)) := by
        rw [hrankD, Fintype.card_fin, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      apply no_frame_below_pow (K := K) (A := D) (I := Fin (2 * n))
        (by rw [Fintype.card_fin]; omega) hbound cP hcP_nz
      refine ⟨fun k => g k.succ, fun k => by simpa [sq] using hsq k.succ,
        fun i j hij => hanti i.succ j.succ (fun h => hij (Fin.succ_injective _ h))⟩
    haveI : NoZeroDivisors (Q ⊗[L] (L ⊗[K] D)) :=
      (nosquare_iff_quadratic_tensor δ).mpr hnoSq
    let eCancelD : Q ⊗[K] D ≃ₐ[Q] Q ⊗[L] (L ⊗[K] D) :=
      AlgEquiv.ofLinearEquiv
        (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L Q Q D).symm
        (by simp [Algebra.TensorProduct.one_def])
        (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)
    haveI : NoZeroDivisors (Q ⊗[K] D) :=
      Function.Injective.noZeroDivisors eCancelD eCancelD.injective (map_zero _) (map_mul _)
    have hRankQD : Module.finrank Q (Q ⊗[K] D) = 4 ^ (n - 1) := by
      rw [Module.finrank_baseChange, hrankD]
    haveI : Nontrivial (Q ⊗[K] D) :=
      Module.nontrivial_of_finrank_pos (R := Q) (by rw [hRankQD]; positivity)
    let rMat := (Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[K] Q) eMatD).toRingEquiv
    let eQMat : Q ⊗[K] CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[Q]
        Matrix (Fin 2) (Fin 2) (Q ⊗[K] D) :=
      ({ rMat with
         commutes' := fun q => by
           change (Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[K] Q) eMatD) (q ⊗ₜ[K] 1) = _
           simp [Algebra.TensorProduct.algebraMap_apply] } :
        Q ⊗[K] CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[Q]
          Q ⊗[K] Matrix (Fin 2) (Fin 2) D).trans (matrixTensorEquiv K Q D)
    exact ⟨Q ⊗[K] D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hRankQD, ⟨eBC.trans eQMat⟩⟩

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H2

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1.H2 :=
  OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H2.main_H2
