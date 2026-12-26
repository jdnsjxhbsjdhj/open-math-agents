import OMAStatements.S_mo_334635
import Mathlib

open OMA.S_mo_334635
open scoped TensorProduct

namespace OMAMo334635Proof

private lemma heis_mul (R : Type) [CommRing R] (a b c a' b' c' : R) :
    heisMat R a b c * heisMat R a' b' c' = heisMat R (a + a') (b + b') (c + c' + a * b') := by
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases s <;> dsimp only [heisMat, Matrix.of_apply] <;> ring

private lemma heis_part (R : Type) [CommRing R] :
    (∀ a b c a' b' c' : R,
      heisMat R a b c * heisMat R a' b' c' = heisMat R (a + a') (b + b') (c + c' + a * b') ∧
      heisMat R a b c * heisMat R (-a) (-b) (a * b - c) = 1 ∧
      (heisMat R a b c).det = 1 ∧
      heisMat R a b c * heisMat R a' b' c' * heisMat R (-a) (-b) (a * b - c) *
        heisMat R (-a') (-b') (a' * b' - c') = heisMat R 0 0 (a * b' - a' * b)) ∧
    (∀ a b c : R,
      (∀ a' b' c' : R, heisMat R a b c * heisMat R a' b' c' = heisMat R a' b' c' * heisMat R a b c) ↔
        a = 0 ∧ b = 0) := by
  constructor
  · intro a b c a' b' c'
    refine ⟨heis_mul R a b c a' b' c', ?_, ?_, ?_⟩
    · rw [heis_mul]
      ext r s; fin_cases r <;> fin_cases s <;> simp [heisMat]
    · rw [Matrix.det_fin_three]; simp [heisMat]
    · simp only [heis_mul]
      congr 1 <;> ring
  · intro a b c
    constructor
    · intro h
      have h1 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 2) (h 0 1 0)
      have h2 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 2) (h 1 0 0)
      rw [heis_mul, heis_mul] at h1 h2
      dsimp only [heisMat, Matrix.of_apply] at h1 h2
      exact ⟨by linear_combination h1, by linear_combination -h2⟩
    · rintro ⟨rfl, rfl⟩ a' b' c'
      rw [heis_mul, heis_mul]; congr 1 <;> ring

private lemma hopf_part (R : Type) [CommRing R] :
    ∃ (Δ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R ⊗[R] MvPolynomial (Fin 3) R)
      (ε : MvPolynomial (Fin 3) R →ₐ[R] R)
      (S : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R),
      Δ (MvPolynomial.X 0) = MvPolynomial.X 0 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] MvPolynomial.X 0 ∧
      Δ (MvPolynomial.X 1) = MvPolynomial.X 1 ⊗ₜ[R] 1 + 1 ⊗ₜ[R] MvPolynomial.X 1 ∧
      Δ (MvPolynomial.X 2) = MvPolynomial.X 2 ⊗ₜ[R] 1 + MvPolynomial.X 0 ⊗ₜ[R] MvPolynomial.X 1 + 1 ⊗ₜ[R] MvPolynomial.X 2 ∧
      ε (MvPolynomial.X 0) = 0 ∧ ε (MvPolynomial.X 1) = 0 ∧ ε (MvPolynomial.X 2) = 0 ∧
      S (MvPolynomial.X 0) = -MvPolynomial.X 0 ∧ S (MvPolynomial.X 1) = -MvPolynomial.X 1 ∧
      S (MvPolynomial.X 2) = MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ∧
      (∀ p : MvPolynomial (Fin 3) R,
        TensorProduct.assoc R _ _ _ ((Algebra.TensorProduct.map Δ (AlgHom.id R _)) (Δ p)) =
          (Algebra.TensorProduct.map (AlgHom.id R _) Δ) (Δ p)) ∧
      (∀ p : MvPolynomial (Fin 3) R,
        Algebra.TensorProduct.lid R _ ((Algebra.TensorProduct.map ε (AlgHom.id R _)) (Δ p)) = p ∧
        Algebra.TensorProduct.rid R R _ ((Algebra.TensorProduct.map (AlgHom.id R _) ε) (Δ p)) = p) ∧
      (∀ p : MvPolynomial (Fin 3) R,
        Algebra.TensorProduct.lmul' R ((Algebra.TensorProduct.map S (AlgHom.id R _)) (Δ p)) =
          algebraMap R _ (ε p)) := by
  let P := MvPolynomial (Fin 3) R
  let x : P := MvPolynomial.X 0
  let y : P := MvPolynomial.X 1
  let z : P := MvPolynomial.X 2
  let Δ : P →ₐ[R] P ⊗[R] P := MvPolynomial.aeval fun i : Fin 3 =>
    match i with
    | 0 => x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x
    | 1 => y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y
    | 2 => z ⊗ₜ[R] 1 + x ⊗ₜ[R] y + 1 ⊗ₜ[R] z
  let ε : P →ₐ[R] R := MvPolynomial.aeval fun _ : Fin 3 => (0 : R)
  let S : P →ₐ[R] P := MvPolynomial.aeval fun i : Fin 3 =>
    match i with | 0 => -x | 1 => -y | 2 => x * y - z
  have hΔ0 : Δ x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x := MvPolynomial.aeval_X _ 0
  have hΔ1 : Δ y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y := MvPolynomial.aeval_X _ 1
  have hΔ2 : Δ z = z ⊗ₜ[R] 1 + x ⊗ₜ[R] y + 1 ⊗ₜ[R] z := MvPolynomial.aeval_X _ 2
  have hε0 : ε x = 0 := MvPolynomial.aeval_X _ 0
  have hε1 : ε y = 0 := MvPolynomial.aeval_X _ 1
  have hε2 : ε z = 0 := MvPolynomial.aeval_X _ 2
  have hS0 : S x = -x := MvPolynomial.aeval_X _ 0
  have hS1 : S y = -y := MvPolynomial.aeval_X _ 1
  have hS2 : S z = x * y - z := MvPolynomial.aeval_X _ 2
  refine ⟨Δ, ε, S, hΔ0, hΔ1, hΔ2, hε0, hε1, hε2, hS0, hS1, hS2, ?_, ?_, ?_⟩
  · have hco :
        (Algebra.TensorProduct.assoc R R R P P P).toAlgHom.comp
          ((Algebra.TensorProduct.map Δ (AlgHom.id R P)).comp Δ) =
        (Algebra.TensorProduct.map (AlgHom.id R P) Δ).comp Δ := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases i
      · change Algebra.TensorProduct.assoc R R R P P P (Algebra.TensorProduct.map Δ (AlgHom.id R P) (Δ x)) =
          Algebra.TensorProduct.map (AlgHom.id R P) Δ (Δ x)
        simp only [hΔ0, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
          Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      · change Algebra.TensorProduct.assoc R R R P P P (Algebra.TensorProduct.map Δ (AlgHom.id R P) (Δ y)) =
          Algebra.TensorProduct.map (AlgHom.id R P) Δ (Δ y)
        simp only [hΔ1, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
          Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      · change Algebra.TensorProduct.assoc R R R P P P (Algebra.TensorProduct.map Δ (AlgHom.id R P) (Δ z)) =
          Algebra.TensorProduct.map (AlgHom.id R P) Δ (Δ z)
        simp only [hΔ2, hΔ0, hΔ1, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
          Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
    intro p; exact AlgHom.congr_fun hco p
  · have hL : (Algebra.TensorProduct.lid R P).toAlgHom.comp
        ((Algebra.TensorProduct.map ε (AlgHom.id R P)).comp Δ) = AlgHom.id R P := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change Algebra.TensorProduct.lid R P (Algebra.TensorProduct.map ε (AlgHom.id R P) (Δ x)) = x
        simp [hΔ0, hε0]
      · change Algebra.TensorProduct.lid R P (Algebra.TensorProduct.map ε (AlgHom.id R P) (Δ y)) = y
        simp [hΔ1, hε1]
      · change Algebra.TensorProduct.lid R P (Algebra.TensorProduct.map ε (AlgHom.id R P) (Δ z)) = z
        simp [hΔ2, hε0, hε2]
    have hR : (Algebra.TensorProduct.rid R R P).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R P) ε).comp Δ) = AlgHom.id R P := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change Algebra.TensorProduct.rid R R P (Algebra.TensorProduct.map (AlgHom.id R P) ε (Δ x)) = x
        simp [hΔ0, hε0]
      · change Algebra.TensorProduct.rid R R P (Algebra.TensorProduct.map (AlgHom.id R P) ε (Δ y)) = y
        simp [hΔ1, hε1]
      · change Algebra.TensorProduct.rid R R P (Algebra.TensorProduct.map (AlgHom.id R P) ε (Δ z)) = z
        simp [hΔ2, hε1, hε2]
    intro p; exact ⟨AlgHom.congr_fun hL p, AlgHom.congr_fun hR p⟩
  · have hA : (Algebra.TensorProduct.lmul' R (S := P)).comp
        ((Algebra.TensorProduct.map S (AlgHom.id R P)).comp Δ) =
        (Algebra.ofId R P).comp ε := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map S (AlgHom.id R P) (Δ x)) = algebraMap R P (ε x)
        simp [hΔ0, hS0, hε0]
      · change Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map S (AlgHom.id R P) (Δ y)) = algebraMap R P (ε y)
        simp [hΔ1, hS1, hε1]
      · change Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map S (AlgHom.id R P) (Δ z)) = algebraMap R P (ε z)
        simp only [hΔ2, map_add, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, map_one, Algebra.TensorProduct.lmul'_apply_tmul, hS0, hS2, hε2,
          map_zero, one_mul, mul_one]; ring
    intro p; exact AlgHom.congr_fun hA p

end OMAMo334635Proof

theorem OMA.solution : type_of% @OMA.S_mo_334635.main := by
  intro R _
  obtain ⟨h1, h2⟩ := OMAMo334635Proof.heis_part R
  refine ⟨h1, h2, ?_, OMAMo334635Proof.hopf_part R, ?_, ?_⟩
  · intro μ p q; dsimp only; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  · intro k _ u v hu hv hv1 huv1 hu1
    have h2 : mutA2 (mutA2 (u, v)) = ((1 + v) / u, (1 + u + v) / (u * v)) := by
      simp only [mutA2]; ext
      · rfl
      · field_simp [hu, hv]; ring
    have h3 : mutA2 (mutA2 (mutA2 (u, v))) = ((1 + u + v) / (u * v), (1 + u) / v) := by
      rw [h2]; simp only [mutA2]; ext
      · rfl
      · field_simp [hu, hv, hv1]; ring
    have h4 : mutA2 (mutA2 (mutA2 (mutA2 (u, v)))) = ((1 + u) / v, u) := by
      rw [h3]; simp only [mutA2]; ext
      · rfl
      · field_simp [hu, hv, huv1]; ring
    have h5 : mutA2 (mutA2 (mutA2 (mutA2 (mutA2 (u, v))))) = (u, v) := by
      rw [h4]; simp only [mutA2]; ext
      · rfl
      · field_simp [hv, hu1]
    exact ⟨rfl, h2, h3, h4, h5⟩
  · intro k _ x y hx hxy
    simp only [wallTheta, pow_zero, pow_one, mul_one, one_mul, div_one]
    ext
    · field_simp [hx, hxy]; ring
    · field_simp [hx, hxy]; ring
