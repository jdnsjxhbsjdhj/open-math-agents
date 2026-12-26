import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1

open scoped BigOperators

private def Anisotropic {K : Type*} [Field K] {d : ℕ} (a : Fin d → K) : Prop :=
  ∀ x : Fin d → K, (∑ j, a j * x j ^ 2) = 0 → x = 0

private structure Stage (n : ℕ) where
  K : Type
  field : Field K
  a : Fin (2 * n + 1) → K

local instance {n : ℕ} (A : Stage n) : Field A.K := A.field

private abbrev Stage.Clifford {n : ℕ} (A : Stage n) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares A.K A.a)

private def Stage.Division {n : ℕ} (A : Stage n) : Prop :=
  NoZeroDivisors A.Clifford

private def Stage.MatrixTwo {n : ℕ} (A : Stage n) : Prop :=
  ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra A.K D)
    (_ : Module.Finite A.K D) (_ : NoZeroDivisors D),
    Module.finrank A.K D = 4 ^ (n - 1) ∧
    Nonempty (A.Clifford ≃ₐ[A.K] Matrix (Fin 2) (Fin 2) D)

private abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin (2 * n)) K
private abbrev Frac (n : ℕ) (K : Type) [Field K] := FractionRing (Poly n K)

private noncomputable def radicand {n : ℕ} {K : Type} [Field K] (b : Fin (2 * n + 2) → K) :
    Frac n K :=
  -(algebraMap K (Frac n K) (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
    (algebraMap K (Frac n K) (b (Fin.last (2 * n + 1))) +
      ∑ k : Fin (2 * n), algebraMap K (Frac n K) (b k.castSucc.castSucc) *
        (algebraMap (Poly n K) (Frac n K) (MvPolynomial.X k)) ^ 2)

private abbrev Quadric {n : ℕ} {K : Type} [Field K] (b : Fin (2 * n + 2) → K) :=
  QuadraticAlgebra (Frac n K) (radicand b) 0

private def QuadricStep {n : ℕ} (A B : Stage n) : Prop :=
  ∃ f : A.K →+* B.K, B.a = (fun j => f (A.a j)) ∧
    ∃ b : Fin (2 * n + 2) → A.K, Anisotropic b ∧
      ∃ e : B.K ≃+* Quadric b, ∀ x, e (f x) = algebraMap A.K _ x

/-- A prefix starts at a division stage. Each later stage is anisotropic
and has even Clifford algebra a two by two matrix algebra over a division algebra. -/
private inductive Ready {n : ℕ} : Stage n → Prop
  | start {A} : CharZero A.K → (∀ j, A.a j ≠ 0) → A.Division → Ready A
  | extend {A B} : Ready A → QuadricStep A B → B.MatrixTwo → Anisotropic B.a → Ready B

private theorem Ready.charZero {n : ℕ} {A : Stage n} (h : Ready A) : CharZero A.K := by
  induction h with
  | start hChar _ _ => exact hChar
  | extend _ hStep _ _ ih =>
    obtain ⟨f, -, -⟩ := hStep
    let _ := ih
    exact ⟨fun a b h => Nat.cast_injective (f.injective (by simpa only [map_natCast] using h))⟩

private def PairEquations {n : ℕ} (A : Stage n) (b : Fin (2 * n + 2) → A.K)
    (u v : Fin (2 * n + 1) → Frac n A.K) : Prop :=
  (∑ j, algebraMap A.K (Frac n A.K) (A.a j) * u j ^ 2) =
    -radicand b * (∑ j, algebraMap A.K (Frac n A.K) (A.a j) * v j ^ 2) ∧
  (∑ j, algebraMap A.K (Frac n A.K) (A.a j) * u j * v j) = 0 ∧
  (∑ j, algebraMap A.K (Frac n A.K) (A.a j) * v j ^ 2) ≠ 0

private def AffinePair {n : ℕ} (A : Stage n) (u v : Fin (2 * n + 1) → Frac n A.K) : Prop :=
  ∃ (c w : Fin (2 * n + 1) → A.K) (m : Fin (2 * n) → Fin (2 * n + 1) → A.K),
    (∀ j, u j = algebraMap A.K (Frac n A.K) (c j) + ∑ k : Fin (2 * n),
      algebraMap A.K (Frac n A.K) (m k j) *
        algebraMap (Poly n A.K) (Frac n A.K) (MvPolynomial.X k)) ∧
    (∀ j, v j = algebraMap A.K (Frac n A.K) (w j))

/-- Anisotropy survives extension to a purely transcendental field. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (a : Fin d → K),
    (∀ x : Fin d → K, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    let L := FractionRing (MvPolynomial (Fin (2 * n)) K)
    ∀ x : Fin d → L, (∑ j, algebraMap K L (a j) * x j ^ 2) = 0 → x = 0

/-- An affine vector and a constant vector cannot satisfy the terminal equations. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (a : Fin (2 * n + 1) → K)
    (b : Fin (2 * n + 2) → K), (∀ y : Fin (2 * n + 2) → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin (2 * n)) K
    let L := FractionRing R
    let δ : L := -(algebraMap K L (b (Fin.castSucc (Fin.last (2 * n)))))⁻¹ *
      (algebraMap K L (b (Fin.last (2 * n + 1))) + ∑ k : Fin (2 * n),
        algebraMap K L (b k.castSucc.castSucc) * (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ (u v : Fin (2 * n + 1) → L) (c w : Fin (2 * n + 1) → K)
      (m : Fin (2 * n) → Fin (2 * n + 1) → K),
      (∑ j, algebraMap K L (a j) * u j ^ 2) = -δ * (∑ j, algebraMap K L (a j) * v j ^ 2) →
      (∑ j, algebraMap K L (a j) * u j * v j) = 0 →
      (∑ j, algebraMap K L (a j) * v j ^ 2) ≠ 0 →
      (∀ j, u j = algebraMap K L (c j) + ∑ k : Fin (2 * n),
        algebraMap K L (m k j) * algebraMap R L (MvPolynomial.X k)) →
      (∀ j, v j = algebraMap K L (w j)) → False

/-- Terminal witness normalization in dimension nine. A witness can be replaced
by one whose first vector is affine and whose second vector is constant. -/
def H3 : Prop :=
  ∀ (A : Stage 4), Ready A → ∀ b : Fin 10 → A.K, Anisotropic b →
    (∃ u v, PairEquations A b u v) → ∃ u v, PairEquations A b u v ∧ AffinePair A u v

/-- The same terminal witness normalization in higher admissible dimensions. -/
def H4 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → (∀ r : ℕ, 2 ^ r ≠ n + 1) → (∀ r : ℕ, 2 ^ r ≠ n + 2) →
    ∀ (A : Stage n), Ready A → ∀ b : Fin (2 * n + 2) → A.K, Anisotropic b →
      (∃ u v, PairEquations A b u v) → ∃ u v, PairEquations A b u v ∧ AffinePair A u v

section

private theorem division_anisotropic {n : ℕ} {A : Stage n} [CharZero A.K]
    (ha : ∀ j, A.a j ≠ 0) (hD : A.Division) : Anisotropic A.a := by
  classical
  intro x hx
  let _ : Invertible (2 : A.K) := invertibleOfNonzero (by norm_num)
  let q := QuadraticMap.weightedSumSquares A.K A.a
  let j : Fin (2 * n + 1) := ⟨0, by omega⟩
  let y : Fin (2 * n + 1) → A.K := Pi.single j 1
  have hy : q y ≠ 0 := by
    simpa [q, y, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, ← pow_two]
      using ha j
  have hxq : q x = 0 := by
    simpa [q, QuadraticMap.weightedSumSquares_apply, ← pow_two] using hx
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

private theorem Ready.anisotropic {n : ℕ} {A : Stage n} (h : Ready A) : Anisotropic A.a := by
  cases h with
  | start hChar hCoeff hDiv =>
    let _ := hChar
    exact division_anisotropic hCoeff hDiv
  | extend _ _ _ hAn => exact hAn

private theorem binaryPair_of_isotropy {n : ℕ} {A : Stage n} [CharZero A.K]
    (hTrans : H1) (ha : Anisotropic A.a) (b : Fin (2 * n + 2) → A.K)
    (z : Fin (2 * n + 1) → Quadric b) (hz : z ≠ 0)
    (hSum : (∑ j, algebraMap A.K (Quadric b) (A.a j) * z j ^ 2) = 0) :
    ∃ u v, PairEquations A b u v := by
  let L := Frac n A.K
  let δ := radicand b
  let q : (Fin (2 * n + 1) → L) → L :=
    fun w => ∑ j, algebraMap A.K L (A.a j) * w j ^ 2
  let u : Fin (2 * n + 1) → L := fun j => (z j).re
  let v : Fin (2 * n + 1) → L := fun j => (z j).im
  have hAn : ∀ w, q w = 0 → w = 0 := hTrans n _ A.K A.a ha
  have hRe : q u + δ * q v = 0 := by
    have h := congrArg (QuadraticAlgebra.reₗ δ 0) hSum
    rw [map_sum, map_zero] at h
    have hTerm (j : Fin (2 * n + 1)) :
        QuadraticAlgebra.reₗ δ 0 (algebraMap A.K (Quadric b) (A.a j) * z j ^ 2) =
          algebraMap A.K L (A.a j) * u j ^ 2 +
            δ * (algebraMap A.K L (A.a j) * v j ^ 2) := by
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap A.K L (A.a j)) * z j ^ 2).re = _
      simp only [u, v, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero, add_zero]
      ring
    simpa only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  have hIm : (∑ j, algebraMap A.K L (A.a j) * u j * v j) = 0 := by
    have h := congrArg (QuadraticAlgebra.imₗ δ 0) hSum
    rw [map_sum, map_zero] at h
    have hTerm (j : Fin (2 * n + 1)) :
        QuadraticAlgebra.imₗ δ 0 (algebraMap A.K (Quadric b) (A.a j) * z j ^ 2) =
          2 * (algebraMap A.K L (A.a j) * u j * v j) := by
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap A.K L (A.a j)) * z j ^ 2).im = _
      simp only [u, v, pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero, add_zero]
      ring
    have heq : 2 * (∑ j, algebraMap A.K L (A.a j) * u j * v j) = 0 := by
      simpa only [hTerm, ← Finset.mul_sum] using h
    exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
  have hv : q v ≠ 0 := by
    intro hqv
    have hv := hAn v hqv
    have hu := hAn u (by simpa [hqv] using hRe)
    apply hz
    funext j
    exact QuadraticAlgebra.ext (congrFun hu j) (congrFun hv j)
  exact ⟨u, v, by change q u = -δ * q v; linear_combination hRe, hIm, hv⟩

private theorem anisotropic_of_step {n : ℕ} (hTrans : H1) {A B : Stage n} (hA : Ready A)
    (hObs : ∀ b, Anisotropic b → ¬ ∃ u v, PairEquations A b u v) (hStep : QuadricStep A B) :
    Anisotropic B.a := by
  let _ := hA.charZero
  obtain ⟨f, ha, b, hb, e, he⟩ := hStep
  intro x hx
  by_contra hne
  let z : Fin (2 * n + 1) → Quadric b := fun j => e (x j)
  have hz : z ≠ 0 := by
    intro h0
    apply hne
    funext j
    apply e.injective
    simpa [z] using congrFun h0 j
  have hSum := congrArg e hx
  rw [map_sum, map_zero] at hSum
  simp only [ha, map_mul, map_pow, he] at hSum
  exact hObs b hb (binaryPair_of_isotropy hTrans hA.anisotropic b z hz hSum)

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2.H1 := by
  classical
  intro hTrans hAffine hNine hHigher n hn hn1 hn2
  have hObs : ∀ (A : Stage n), Ready A → ∀ b : Fin (2 * n + 2) → A.K,
      Anisotropic b → ¬ ∃ u v, PairEquations A b u v := by
    intro A hA b hb hPair
    have hNormalized : ∃ u v, PairEquations A b u v ∧ AffinePair A u v := by
      by_cases h : n = 4
      · subst n
        exact hNine A hA b hb hPair
      · exact hHigher n (by omega) hn1 hn2 A hA b hb hPair
    obtain ⟨u, v, hEq, hAff⟩ := hNormalized
    obtain ⟨hSquare, hOrth, hValue⟩ := hEq
    obtain ⟨c, w, m, hu, hv⟩ := hAff
    exact hAffine n A.K A.a b hb u v c w m hSquare hOrth hValue hu hv
  let F (K : Type) [f : Field K] (a : Fin (2 * n + 1) → K) : Stage n := ⟨K, f, a⟩
  let good (B : Stage n) : Prop := B.Division ∨ ∃ A, Ready A ∧ QuadricStep A B
  refine ⟨fun K f a => ¬good (@F K f a), ?_, ?_, ?_⟩
  · intro K _ _ a _ hD hNot
    exact hNot (Or.inl hD)
  · intro K f _ a _ hNotDiv x hx hSum hGood
    rcases hGood with hDiv | ⟨A, hA, hStep⟩
    · exact hNotDiv hDiv
    · exact hx (anisotropic_of_step hTrans hA (hObs A hA) hStep x hSum)
  · intro K L fK fL hK hL f a ha hIndex hQuad hTarget hSource
    let A := @F K fK a
    let B := @F L fL (fun j => f (a j))
    have hStep : QuadricStep A B := ⟨f, rfl, hQuad⟩
    have hReady : Ready A := by
      by_cases hD : A.Division
      · exact Ready.start hK ha hD
      · have hGood : good A := Classical.not_not.mp hSource
        have hMatrix : A.MatrixTwo := hIndex.resolve_left hD
        obtain ⟨C, hC, hPrev⟩ := hGood.resolve_left hD
        exact Ready.extend hC hPrev hMatrix (anisotropic_of_step hTrans hC (hObs C hC) hPrev)
    exact (hTarget (Or.inr ⟨A, hReady, hStep⟩)).elim

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1
