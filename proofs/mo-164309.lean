import OMAStatements.S_mo_164309

/-!
# The unitary plus Hermitian splitting in Donaldson's lemma

Source: https://mathoverflow.net/questions/164309
Credit: @Kay0k1

In Donaldson's lemma a flat connection D on a bundle with Hermitian metric H
is split as D = d_H + Psi, with d_H unitary for H and Psi self-adjoint for H,
and the definition of d_H via the metric agrees with the pullback of the
canonical connection of GL(n,C)/U(n) along the equivariant map. Pointwise
this is the Cartan decomposition gl = u(H) + p(H). main states, for a
positive definite H: every matrix A splits uniquely as S + P with S
H-skew and P H-Hermitian; P = (A + H^-1 A^* H)/2; and the splitting is
natural under a change of frame g (H to g^* H g, A to g^-1 A g), which is
exactly why pulling back gives the same object. Pointwise linear algebra
only; the analytic statements of the lemma are not formalized.
-/

open OMA.S_mo_164309

open OMA.S_mo_164309 Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_164309.main := by
  intro n H hH
  have hHh : Hᴴ = H := hH.1
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).1 hH.isUnit
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hiH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  -- formula for the Hermitian part
  have formula : ∀ A S P : Matrix (Fin n) (Fin n) ℂ, Skew H S → Herm H P → S + P = A →
      P = (1 / 2 : ℂ) • (A + H⁻¹ * Aᴴ * H) := by
    intro A S P hS hP hA
    have hS' : S = A - P := by rw [← hA]; abel
    rw [hS'] at hS
    unfold Skew at hS
    unfold Herm at hP
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hP] at hS
    have h2 : (2 : ℂ) • (H * P) = Aᴴ * H + H * A := by
      rw [two_smul]
      have := hS
      calc H * P + H * P = H * P + H * P + 0 := by rw [add_zero]
        _ = H * P + H * P + (Aᴴ * H - H * P + (H * A - H * P)) := by rw [hS]
        _ = Aᴴ * H + H * A := by abel
    have h3 : (2 : ℂ) • P = H⁻¹ * Aᴴ * H + A := by
      have := congrArg (fun M => H⁻¹ * M) h2
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hiH, Matrix.one_mul,
        Matrix.mul_add] at this
      rw [this]
    rw [add_comm A, ← h3, smul_smul]
    norm_num
  refine ⟨?_, formula, ?_⟩
  · intro A
    set P := (1 / 2 : ℂ) • (A + H⁻¹ * Aᴴ * H) with hPdef
    have hHP : H * P = (1 / 2 : ℂ) • (H * A + Aᴴ * H) := by
      rw [hPdef, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHi,
        Matrix.one_mul]
    have hPH : Pᴴ * H = (1 / 2 : ℂ) • (H * A + Aᴴ * H) := by
      rw [hPdef, conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hHh]
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul H hdet,
        Matrix.mul_one]
      congr 1
      · simp
      · abel
    refine ⟨(A - P, P), ⟨?_, ?_, ?_⟩, ?_⟩
    · show (A - P)ᴴ * H + H * (A - P) = 0
      rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hPH, hHP]
      have : (1 / 2 : ℂ) • (H * A + Aᴴ * H) + (1 / 2 : ℂ) • (H * A + Aᴴ * H) =
          H * A + Aᴴ * H := by rw [← add_smul]; norm_num
      calc Aᴴ * H - (1 / 2 : ℂ) • (H * A + Aᴴ * H) + (H * A - (1 / 2 : ℂ) • (H * A + Aᴴ * H))
          = (H * A + Aᴴ * H) - ((1 / 2 : ℂ) • (H * A + Aᴴ * H) +
              (1 / 2 : ℂ) • (H * A + Aᴴ * H)) := by abel
        _ = 0 := by rw [this, sub_self]
    · show Pᴴ * H = H * P
      rw [hPH, hHP]
    · show A - P + P = A
      abel
    · rintro ⟨S', P'⟩ ⟨hS, hP, hA⟩
      have hP' := formula A S' P' hS hP hA
      have hS' : S' = A - P := by rw [← hA, hP']; abel
      rw [hS', hP']
  · intro g S P hg hS hP
    have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
    have hgi' : (g⁻¹)ᴴ * gᴴ = 1 := by rw [← conjTranspose_mul, hgi, conjTranspose_one]
    constructor
    · unfold Skew at hS ⊢
      have e1 : (g⁻¹ * S * g)ᴴ * (gᴴ * H * g) = gᴴ * (Sᴴ * H) * g := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g⁻¹)ᴴ gᴴ, hgi', Matrix.one_mul]
      have e2 : gᴴ * H * g * (g⁻¹ * S * g) = gᴴ * (H * S) * g := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g g⁻¹, hgi, Matrix.one_mul]
      rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hS, Matrix.mul_zero, Matrix.zero_mul]
    · unfold Herm at hP ⊢
      have e1 : (g⁻¹ * P * g)ᴴ * (gᴴ * H * g) = gᴴ * (Pᴴ * H) * g := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g⁻¹)ᴴ gᴴ, hgi', Matrix.one_mul]
      have e2 : gᴴ * H * g * (g⁻¹ * P * g) = gᴴ * (H * P) * g := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g g⁻¹, hgi, Matrix.one_mul]
      rw [e1, e2, hP]
