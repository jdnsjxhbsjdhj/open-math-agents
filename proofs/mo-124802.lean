import OMAStatements.S_mo_124802
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

open OMA.S_mo_124802 Matrix

namespace PolarizationProof

variable {p g r : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (D : PPAVDecomposition p g r A B)

private lemma total : ∑ i, D.endElem i = 1 := by
  apply Subtype.ext
  change D.EndSub.subtype (∑ i, D.endElem i) = D.EndSub.subtype 1
  rw [map_sum, map_one]
  ext x
  let ev : AddMonoid.End A →+ A := ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i, D.EndSub.subtype (D.endElem i)) = ev 1
  rw [map_sum]
  change ∑ i, D.phiL.symm (D.phiN i x) = x
  rw [← map_sum, D.phi_sum, AddEquiv.symm_apply_apply]

open MvPolynomial

private lemma integral (m : Fin (r + 1) →₀ ℕ) :
    ∃ z : ℤ, (z : ℚ) = coeff m (D.P ^ 2) := by
  let Q : MvPolynomial (Fin (r + 1)) ℤ :=
    (∑ i, (X i : MvPolynomial (Fin (r + 1)) ℤ) • (D.rho (D.endElem i)).map
      (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℤ)).det
  have h : MvPolynomial.map (Int.castRingHom ℚ) Q = D.P ^ 2 := by
    unfold Q
    rw [D.riemann_roch, RingHom.map_det]
    congr 1
    ext a b
    simp [Matrix.sum_apply, PPAVDecomposition.endElem]
  exact ⟨coeff m Q, by rw [← h, coeff_map]; rfl⟩

private lemma singleTerm :
    ∃ d ∈ D.P.support, D.P ^ 2 = monomial (d + d) 1 := by
  classical
  have hne : D.P ≠ 0 := by
    intro h
    simpa [h] using D.P_eval_one
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hne)
  let Q := D.P ^ 2
  have hsum : ∑ m ∈ Q.support, coeff m Q = 1 := by
    have h : eval (fun _ => (1 : ℚ)) Q = 1 := by simp [Q, D.P_eval_one]
    simpa [eval_eq'] using h
  have hn (m) : 0 ≤ coeff m Q := by
    unfold Q
    rw [sq, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (D.P_nonneg _) (D.P_nonneg _)
  have hp : 0 < coeff (d + d) Q := by
    unfold Q
    rw [sq, coeff_mul]
    refine Finset.sum_pos' (fun x _ => mul_nonneg (D.P_nonneg _) (D.P_nonneg _)) ?_
    have h : 0 < coeff d D.P := (D.P_nonneg d).lt_of_ne (mem_support_iff.mp hd).symm
    exact ⟨(d,d), Finset.mem_antidiagonal.mpr rfl, mul_pos h h⟩
  have hge : 1 ≤ coeff (d + d) Q := by
    obtain ⟨z, hz⟩ := integral D (d + d)
    change (z : ℚ) = coeff (d + d) Q at hz
    rw [← hz] at hp ⊢
    have hz' : 0 < z := by exact_mod_cast hp
    exact_mod_cast (show 1 ≤ z by omega)
  have hm := mem_support_iff.mpr hp.ne'
  rw [← Finset.add_sum_erase _ _ hm] at hsum
  have he : 0 ≤ ∑ m ∈ Q.support.erase (d+d), coeff m Q :=
    Finset.sum_nonneg fun m _ => hn m
  have hc : coeff (d+d) Q = 1 := by linarith
  have hz : ∑ m ∈ Q.support.erase (d+d), coeff m Q = 0 := by linarith
  refine ⟨d, hd, ?_⟩
  change Q = _
  ext m
  rw [coeff_monomial]
  split_ifs with h
  · subst m
    exact hc
  by_cases hm' : m ∈ Q.support
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hn m)).mp hz m
      (Finset.mem_erase.mpr ⟨Ne.symm h, hm'⟩)
  · exact notMem_support_iff.mp hm'

private noncomputable def rep :
    D.EndSub →+* Matrix (Fin (2*g)) (Fin (2*g)) ℚ :=
  (Int.castRingHom ℚ).mapMatrix.comp D.rho

private lemma faithful : Function.Injective (rep D) := by
  intro x y h
  apply D.rho_injective
  ext a b
  apply Int.cast_injective (α := ℚ)
  exact congrArg (fun M : Matrix (Fin (2*g)) (Fin (2*g)) ℚ => M a b) h

private lemma sumRep : ∑ i, rep D (D.endElem i) = 1 := by
  rw [← map_sum, total, map_one]

private lemma factors :
    ∃ d : Fin (r+1) → ℕ, ∑ i, d i = g ∧
      ∀ i, (rep D (D.endElem i)).charpoly =
        Polynomial.X ^ (2*g - 2*d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2*d i) := by
  obtain ⟨d,hd,hq⟩ := singleTerm D
  refine ⟨fun i => d i, D.P_homog d hd, ?_⟩
  intro i
  let t : Fin (r+1) → Polynomial ℚ := fun j =>
    if j = i then Polynomial.X - 1 else Polynomial.X
  let F := eval₂Hom Polynomial.C t
  have hdet : F (D.P ^ 2) = (rep D (D.endElem i)).charpoly := by
    rw [D.riemann_roch, RingHom.map_det, Matrix.charpoly]
    congr 1
    apply Matrix.ext
    intro a b
    have hs : ∑ j, rep D (D.endElem j) a b = (1 : Matrix (Fin (2*g)) (Fin (2*g)) ℚ) a b := by
      rw [← Matrix.sum_apply, sumRep]
    have ht (j) : t j * Polynomial.C (rep D (D.endElem j) a b) =
        Polynomial.X * Polynomial.C (rep D (D.endElem j) a b) -
        (if j = i then Polynomial.C (rep D (D.endElem j) a b) else 0) := by
      unfold t
      split <;> simp [sub_mul]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, charmatrix_apply]
    have hf (j) : F (X j) = t j := by simp [F]
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hf, Matrix.map_apply, map_intCast]
    change ∑ j, t j * (↑(D.rho (D.endElem j) a b) : Polynomial ℚ) = _
    have hcast (j) : (↑(D.rho (D.endElem j) a b) : Polynomial ℚ) =
        Polynomial.C (rep D (D.endElem j) a b) := by
      change _ = Polynomial.C (↑(D.rho (D.endElem j) a b) : ℚ)
      rw [map_intCast]
    simp_rw [hcast, ht]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, hs]
    simp [Matrix.one_apply, Matrix.diagonal_apply, apply_ite]
  rw [← hdet, hq]
  change eval₂ Polynomial.C t _ = _
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, (d + d) j = 2*g - 2*d i := by
    have h := Finset.sum_erase_add _ (fun j => (d+d) j) (Finset.mem_univ i)
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, D.P_homog d hd] at h ⊢
    omega
  rw [← he, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [t, (Finset.mem_erase.mp hj).1]
  · simp [t, two_mul]

private lemma positive (v : Fin (2*g) → ℚ) (hv : v ≠ 0) :
    0 < dotProduct v (D.G *ᵥ v) := by
  simpa only [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using D.G_posdef v hv

private lemma move (M : Matrix (Fin (2*g)) (Fin (2*g)) ℚ) (h : D.G * M = Mᵀ * D.G)
    (x y : Fin (2*g) → ℚ) :
    dotProduct (M *ᵥ x) (D.G *ᵥ y) = dotProduct x (D.G *ᵥ (M *ᵥ y)) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

private lemma nilZero (M : Matrix (Fin (2*g)) (Fin (2*g)) ℚ) (h : D.G * M = Mᵀ * D.G)
    (k : ℕ) (hk : M ^ (k+1) = 0) : M = 0 := by
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec, pow_succ']
    rw [pow_succ', pow_succ' M k] at hk
    rw [← mulVec_mulVec]
    by_contra hn
    have hp := positive D _ hn
    rw [move D M h, mulVec_mulVec _ M (M ^ k),
      mulVec_mulVec _ M (M * M ^ k), hk, zero_mulVec, mulVec_zero, dotProduct_zero] at hp
    exact lt_irrefl _ hp

private lemma projection (M : Matrix (Fin (2*g)) (Fin (2*g)) ℚ)
    (h : D.G * M = Mᵀ * D.G) (a b : ℕ)
    (hc : M.charpoly = Polynomial.X ^ a * (Polynomial.X - 1) ^ b) : M * M = M := by
  have ha := Matrix.aeval_self_charpoly M
  rw [hc, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_X, map_one] at ha
  have hs : D.G * (M * (M - 1)) = (M * (M - 1))ᵀ * D.G := by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, mul_sub, sub_mul,
      ← Matrix.mul_assoc, h, Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hn : (M * (M - 1)) ^ (b + a + 1) = 0 := by
    have hcomm : Commute M (M - 1) := by
      simp [Commute, SemiconjBy, mul_sub, sub_mul]
    rw [pow_succ, hcomm.mul_pow, pow_add, pow_add (M - 1),
      Matrix.mul_assoc (M ^ b), ← Matrix.mul_assoc (M ^ a), ha]
    simp
  have hz := nilZero D _ hs (b+a) hn
  rwa [mul_sub, mul_one, sub_eq_zero] at hz

private lemma orthogonal (E : Fin (r+1) → Matrix (Fin (2*g)) (Fin (2*g)) ℚ)
    (hs : ∑ i, E i = 1) (hm : ∀ i, D.G * E i = (E i)ᵀ * D.G)
    (hi : ∀ i, E i * E i = E i)
    (i j : Fin (r+1)) (hij : i ≠ j) : E j * E i = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [zero_mulVec, ← mulVec_mulVec]
  let v := E i *ᵥ Pi.single a 1
  have hv : E i *ᵥ v = v := by
    unfold v
    rw [mulVec_mulVec, hi]
  let f := fun k => dotProduct v (D.G *ᵥ (E k *ᵥ v))
  have hf (k) : f k = dotProduct (E k *ᵥ v) (D.G *ᵥ (E k *ᵥ v)) := by
    rw [move D _ (hm k), mulVec_mulVec _ (E k) (E k), hi]
  have hn (k) : 0 ≤ f k := by
    rw [hf]
    by_cases h : E k *ᵥ v = 0
    · simp [h]
    · exact (positive D _ h).le
  have hsum : ∑ k, f k = f i := by
    unfold f
    rw [← dotProduct_sum, ← mulVec_sum, ← sum_mulVec, hs, one_mulVec, hv]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_left] at hsum
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hsum j
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  rw [hf] at hz
  by_contra h
  exact (positive D _ h).ne' hz

private lemma relations :
    (∀ i, D.endElem i * D.endElem i = D.endElem i) ∧
    (∀ i j, i ≠ j → D.endElem j * D.endElem i = 0) := by
  obtain ⟨d, _, hd⟩ := factors D
  let E := fun i => rep D (D.endElem i)
  have hm : ∀ i, D.G * E i = (E i)ᵀ * D.G := D.E_rosati_symm
  have hi : ∀ i, E i * E i = E i := fun i => projection D _ (hm i) _ _ (hd i)
  constructor
  · intro i
    apply faithful D
    rw [map_mul]
    exact hi i
  · intro i j hij
    apply faithful D
    rw [map_mul, map_zero]
    exact orthogonal D E (sumRep D) hm hi i j hij

private lemma dual : Function.Bijective D.dualProdMap := by
  obtain ⟨hi, ho⟩ := relations D
  have recover (y : ∀ i, (D.phiN i).range) (j : Fin (r+1)) :
      D.phiN j (D.phiL.symm (D.dualProdMap y)) = (y j : B) := by
    change D.phiN j (D.phiL.symm (∑ i, (y i : B))) = _
    rw [map_sum, map_sum, Finset.sum_eq_single j]
    · obtain ⟨x, hx⟩ := (y j).property
      rw [← hx]
      apply D.phiL.symm.injective
      exact congrArg (fun f : D.EndSub => (f : AddMonoid.End A) x) (hi j)
    · intro i _ hij
      obtain ⟨x, hx⟩ := (y i).property
      rw [← hx]
      apply D.phiL.symm.injective
      rw [map_zero]
      exact congrArg (fun f : D.EndSub => (f : AddMonoid.End A) x) (ho i j hij)
    · simp
  constructor
  · intro y z h
    funext j
    apply Subtype.ext
    rw [← recover y j, ← recover z j, h]
  · intro z
    refine ⟨fun i => ⟨D.phiN i (D.phiL.symm z), ⟨_, rfl⟩⟩, ?_⟩
    change ∑ i, D.phiN i (D.phiL.symm z) = z
    rw [D.phi_sum, AddEquiv.apply_symm_apply]

private lemma product :
    Function.Bijective D.prodMap ∧
    (∃ phiBar : ∀ i, (A ⧸ (D.phiN i).ker) ≃+ (D.phiN i).range,
      (∀ i x, (phiBar i (D.proj i x) : B) = D.phiN i x) ∧
      (∀ x, D.dualProdMap (fun i => phiBar i (D.prodMap x i)) = D.phiL x)) := by
  let e := fun i => QuotientAddGroup.quotientKerEquivRange (D.phiN i)
  let F := fun y : (∀ i, A ⧸ (D.phiN i).ker) => D.dualProdMap (fun i => e i (y i))
  have hF (x) : F (D.prodMap x) = D.phiL x := D.phi_sum x
  refine ⟨⟨?_, ?_⟩, e, fun _ _ => rfl, hF⟩
  · intro x y h
    apply D.phiL.injective
    rw [← hF, ← hF, h]
  · intro y
    refine ⟨D.phiL.symm (F y), ?_⟩
    have h : F (D.prodMap (D.phiL.symm (F y))) = F y := by
      rw [hF, AddEquiv.apply_symm_apply]
    have he := (dual D).injective h
    funext i
    exact (e i).injective (congrFun he i)

end PolarizationProof

open PolarizationProof

theorem OMA.solution : type_of% @OMA.S_mo_124802.main := by
  intro p g r A B _ _ D
  obtain ⟨hp, he⟩ := product D
  obtain ⟨hi, ho⟩ := relations D
  exact ⟨hp, dual D, he, hi, ho, factors D⟩
