import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1

open scoped BigOperators MonomialOrder
open MvPolynomial
private def value {S : Type*} [CommRing S] {d : ℕ} (a x : Fin d → S) : S :=
  ∑ j, a j * x j ^ 2

private def pairing {S : Type*} [CommRing S] {d : ℕ} (a x y : Fin d → S) : S :=
  ∑ j, a j * x j * y j

private def HasPair {S : Type*} [CommRing S] {d : ℕ} (a : Fin d → S) (p : S) : Prop :=
  ∃ u v, value a u = p * value a v ∧ pairing a u v = 0 ∧ value a v ≠ 0

private structure Stage where
  K : Type
  field : Field K
  a : Fin 9 → K

local instance (A : Stage) : Field A.K := A.field

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev L (K : Type) [Field K] := FractionRing (R K)
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private def anisotropic {K : Type} [Field K] {d : ℕ} (b : Fin d → K) : Prop :=
  ∀ x, value b x = 0 → x = 0

private abbrev evenClifford (A : Stage) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares A.K A.a)

private def matrixTwo (A : Stage) : Prop :=
  ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra A.K D)
    (_ : Module.Finite A.K D) (_ : NoZeroDivisors D),
    Module.finrank A.K D = 4 ^ (4 - 1 : ℕ) ∧
    Nonempty (evenClifford A ≃ₐ[A.K] Matrix (Fin 2) (Fin 2) D)

private noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) : L K :=
  -(algebraMap K (L K) (b pivot))⁻¹ *
    (algebraMap K (L K) (b (Fin.last 9)) + ∑ k : Fin 8,
      algebraMap K (L K) (b k.castSucc.castSucc) *
        algebraMap (R K) (L K) (X k) ^ 2)

private abbrev Quadric {K : Type} [Field K] (b : Fin 10 → K) :=
  QuadraticAlgebra (L K) (radicand b) 0

private def step (A B : Stage) : Prop :=
  ∃ f : A.K →+* B.K, B.a = (fun j => f (A.a j)) ∧
    ∃ b : Fin 10 → A.K, anisotropic b ∧
      ∃ e : B.K ≃+* Quadric b, ∀ x, e (f x) = algebraMap A.K _ x

private inductive Prefix : Stage → Prop
  | start {A} : CharZero A.K → (∀ j, A.a j ≠ 0) → NoZeroDivisors (evenClifford A) → Prefix A
  | extend {A B} : Prefix A → step A B → matrixTwo B → anisotropic B.a → Prefix B

private theorem Prefix.charZero {A : Stage} (h : Prefix A) : CharZero A.K := by
  induction h with
  | start hc _ _ => exact hc
  | extend _ hs _ _ ih =>
    obtain ⟨f, -, -⟩ := hs
    let _ := ih
    exact ⟨fun a b h => Nat.cast_injective (f.injective (by simpa only [map_natCast] using h))⟩
private theorem division_anisotropic {A : Stage} [CharZero A.K]
    (ha : ∀ j, A.a j ≠ 0) (hD : NoZeroDivisors (evenClifford A)) : anisotropic A.a := by
  classical
  intro x hx
  let _ : Invertible (2 : A.K) := invertibleOfNonzero (by norm_num)
  let q := QuadraticMap.weightedSumSquares A.K A.a
  let j : Fin 9 := ⟨0, by omega⟩
  let y : Fin 9 → A.K := Pi.single j 1
  have hy : q y ≠ 0 := by
    simpa [q, y, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, ← pow_two]
      using ha j
  have hxq : q x = 0 := by
    simpa [q, QuadraticMap.weightedSumSquares_apply, ← pow_two, value] using hx
  let u := (CliffordAlgebra.even.ι q).bilin y x
  let v := (CliffordAlgebra.even.ι q).bilin x y
  have huv : u * v = 0 := by
    apply Subtype.ext
    change (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) *
      (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) = 0
    rw [mul_assoc, ← mul_assoc (CliffordAlgebra.ι q x),
      CliffordAlgebra.ι_sq_scalar, hxq, map_zero, zero_mul, mul_zero]
  have hι : CliffordAlgebra.ι q x = 0 := by
    have : NoZeroDivisors (CliffordAlgebra.even q) := hD
    rcases eq_zero_or_eq_zero_of_mul_eq_zero huv with hu | hv
    · have h := congrArg (fun w : CliffordAlgebra.even q => CliffordAlgebra.ι q y * w.val) hu
      change CliffordAlgebra.ι q y * (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) = _ at h
      rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def] at h
      exact (smul_eq_zero.mp (by simpa using h)).resolve_left hy
    · have h := congrArg (fun w : CliffordAlgebra.even q => w.val * CliffordAlgebra.ι q y) hv
      change (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) * CliffordAlgebra.ι q y = _ at h
      rw [mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def] at h
      exact (smul_eq_zero.mp (by simpa using h)).resolve_left hy
  have h := congrArg (CliffordAlgebra.equivExterior q) hι
  rw [map_zero] at h
  exact (ExteriorAlgebra.ι_eq_zero_iff (R := A.K) x).mp
    (by simpa only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_ι] using h)

private theorem Prefix.anisotropic {A : Stage} (h : Prefix A) : anisotropic A.a := by
  cases h with
  | start hc hCoeff hDiv =>
    let _ := hc
    exact division_anisotropic hCoeff hDiv
  | extend _ _ _ hAn => exact hAn

private def chartWeights {K : Type} [Field K] (b : Fin 10 → K) (i : Fin 8) : K :=
  (b pivot)⁻¹ * b i.castSucc.castSucc

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  C ((b pivot)⁻¹ * b (Fin.last 9)) +
    ∑ k : Fin 8, C (chartWeights b k) * X k ^ 2

/-- Common denominator for both vectors and all their coordinates. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (a : Fin 9 → K) (p : R K),
    HasPair (algebraMap K (L K) ∘ a) (algebraMap (R K) (L K) p) →
    HasPair (C ∘ a) p

/-- Restrict to a line. Each nonzero value on the homogeneous part of the
chart must be the ratio of an orthogonal binary form in the base field. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (a : Fin 9 → K),
    (∀ x, value a x = 0 → x = 0) →
    ∀ (c0 : K) (c : Fin 8 → K),
      HasPair (C ∘ a) (C c0 + ∑ k, C (c k) * X k ^ 2) →
      ∀ w, value c w ≠ 0 → HasPair a (value c w)

/-- The remaining obstruction only concerns charts that pass every line test. -/
def H3 : Prop :=
  ∀ (A : Stage), Prefix A → ∀ (b : Fin 10 → A.K),
    anisotropic b →
    (∀ w, value (chartWeights b) w ≠ 0 → HasPair A.a (value (chartWeights b) w)) →
    ¬ HasPair (C ∘ A.a) (chartPolynomial b)

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1.H3 := by
  intro hClear hLeading hObstruction A hA
  let lift (S : type_of% A) : Stage := by
    cases S with
    | mk K f a => exact ⟨K, f, a⟩
  have hPrefix : Prefix (lift A) := by
    induction hA with
    | start hc hCoeff hDiv =>
      rename_i S
      cases S
      exact Prefix.start hc hCoeff hDiv
    | @extend S T hPrev hStep hMatrix hAn ih =>
      cases S
      cases T
      exact Prefix.extend ih hStep hMatrix hAn
  cases A with
  | mk K f a =>
    let _ : Field K := f
    intro b hb hPair
    let B : Stage := ⟨K, f, a⟩
    have hReady : Prefix B := hPrefix
    let _ : CharZero K := hReady.charZero
    have hP : algebraMap (R K) (L K) (chartPolynomial b) = -radicand b := by
      change algebraMap (R K) (L K) (chartPolynomial b) =
        -(-(algebraMap K (L K) (b pivot))⁻¹ *
          (algebraMap K (L K) (b (Fin.last 9)) +
            ∑ k : Fin 8, algebraMap K (L K) (b k.castSucc.castSucc) *
              algebraMap (R K) (L K) (X k) ^ 2))
      rw [neg_mul, neg_neg, mul_add, Finset.mul_sum]
      simp only [chartPolynomial, chartWeights, map_mul, map_add, map_sum, map_pow]
      have hC (c : K) : algebraMap (R K) (L K) (C c) = algebraMap K (L K) c := rfl
      simp only [hC, map_inv₀, mul_assoc]
    have hFrac : HasPair (algebraMap K (L K) ∘ a) (algebraMap (R K) (L K) (chartPolynomial b)) := by
      rw [hP]
      exact hPair
    have hPoly := hClear K a (chartPolynomial b) hFrac
    have hBinary := hLeading K a hReady.anisotropic
      ((b pivot)⁻¹ * b (Fin.last 9)) (chartWeights b) hPoly
    exact False.elim (hObstruction B hReady b hb hBinary hPoly)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1
