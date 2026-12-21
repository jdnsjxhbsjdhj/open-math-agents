import OMAStatements.S_mo_76036

open OMA.S_mo_76036

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_76036.main := by
  intro M l h
  rw [Matrix.charpoly_fin_two] at h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  simp [mul_sub, sub_mul] at h0 h1
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at *
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.prod_pair (by decide)]
  simp [Matrix.det_fin_two]
  have e11 : M 1 1 = l 0 + l 1 - M 0 0 := by linear_combination -h1
  rw [e11]
  have e01 : M 0 1 * M 1 0 = M 0 0 * (l 0 + l 1 - M 0 0) - l 0 * l 1 := by
    rw [← e11]; linear_combination -h0
  rw [e01]
  ring

namespace OMA.S_mo_76036.Orbit

open MvPolynomial
variable {n : ℕ} {R : Type*} [CommRing R]

theorem symmetric (p : MvPolynomial (Fin n) R) : IsSymmetric (orbit p) := by
  intro e
  unfold orbit
  rw [map_prod]
  simp only [rename_rename]
  exact Equiv.prod_comp (Equiv.mulLeft e) (fun σ : Equiv.Perm (Fin n) => rename σ p)

/-- Express the orbit product in the elementary symmetric generators. -/
noncomputable def formula (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm ⟨orbit p, symmetric p⟩

theorem expand (p : MvPolynomial (Fin n) R) :
    aeval (fun i : Fin n => esymm (Fin n) R (i.val+1)) (formula p) = orbit p := by
  rw [← esymmAlgHom_apply]
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).apply_symm_apply
    ⟨orbit p, symmetric p⟩)

theorem evaluate (p : MvPolynomial (Fin n) R) (l : Fin n → R) :
    aeval (fun i : Fin n => (Finset.univ.val.map l).esymm (i.val+1)) (formula p) =
      ∏ σ : Equiv.Perm (Fin n), aeval (l ∘ σ) p := by
  let e := fun i : Fin n => esymm (Fin n) R (i.val+1)
  have h : (aeval (R := R) l).comp (aeval e) =
      aeval (R := R) (fun i : Fin n => (Finset.univ.val.map l).esymm (i.val+1)) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, e, aeval_esymm_eq_multiset_esymm]
  rw [← h, AlgHom.comp_apply]
  unfold e
  rw [expand, orbit, map_prod]
  simp only [aeval_rename]

theorem data_eq (M : Matrix (Fin n) (Fin n) R) (l : Fin n → R)
    (h : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i))) :
    data M = fun i : Fin n => (Finset.univ.val.map l).esymm (i.val+1) := by
  funext i
  let s := Finset.univ.val.map l
  have hs : s.card = n := by simp [s]
  have hc := s.prod_X_sub_C_coeff (k := n-(i.val+1)) (by omega)
  rw [hs, Nat.sub_sub_self (by omega : i.val+1 ≤ n)] at hc
  have he : M.charpoly = (s.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [h]
    unfold s
    rw [Multiset.map_map, Finset.prod_map_val]
    rfl
  rw [data, he, hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem eval_det (M : Matrix (Fin n) (Fin n) R) (l : Fin n → R) :
    aeval l (detPoly M) = (M - Matrix.diagonal l).det := by
  rw [detPoly, AlgHom.map_det]
  congr 1
  ext i j
  change aeval l (M.map C i j - Matrix.diagonal X i j) = M i j - Matrix.diagonal l i j
  by_cases h : i = j <;> simp [h]

/-- A formula in matrix entries only, for all sizes, including repeated roots.
The hypothesis is an arbitrary splitting with multiplicities. -/
theorem product_eq (M : Matrix (Fin n) (Fin n) R) (l : Fin n → R)
    (h : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i))) :
    (∏ σ : Equiv.Perm (Fin n), (M - Matrix.diagonal (fun i => l (σ i))).det) =
      aeval (data M) (formula (detPoly M)) := by
  rw [data_eq M l h, evaluate]
  simp only [eval_det, Function.comp_def]

end OMA.S_mo_76036.Orbit
