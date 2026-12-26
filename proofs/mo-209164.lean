import OMAStatements.S_mo_209164

namespace OMA.P_mo_209164

open OMA.S_mo_209164 Polynomial

universe u

section Part1_BorderedUnion

variable {R : Type u} [CommRing R]

lemma borderedMat_det_mul_det {α : Type u} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (u v : α → R) (c : R) :
    A.det * (borderedMat A u v c).det =
    A.det * (c * A.det - ∑ i : α, ∑ j : α, v i * A.adjugate i j * u j) := by
  let L : Matrix (α ⊕ Unit) (α ⊕ Unit) R :=
    Matrix.fromBlocks (1 : Matrix α α R) 0
      (Matrix.of fun (_ : Unit) j => -(∑ i : α, v i * A.adjugate i j))
      (Matrix.of fun _ _ => A.det)
  have hLdet : L.det = A.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_unique]
    rfl
  have hLM :
      L * borderedMat A u v c =
      Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => u i) 0
        (Matrix.of fun (_ : Unit) (_ : Unit) =>
          c * A.det - ∑ i : α, ∑ j : α, v i * A.adjugate i j * u j) := by
    unfold L borderedMat
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · ext ⟨⟩ j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        Fintype.sum_unique]
      have hadj : ∀ k : α, (∑ x : α, A.adjugate k x * A x j) = if k = j then A.det else 0 := by
        intro k
        have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
      calc
        (∑ x : α, -(∑ i : α, v i * A.adjugate i x) * A x j) + A.det * v j
          = -(∑ x : α, ∑ i : α, v i * A.adjugate i x * A x j) + A.det * v j := by
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        _ = -(∑ i : α, v i * ∑ x : α, A.adjugate i x * A x j) + A.det * v j := by
            rw [Finset.sum_comm]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = -(∑ i : α, v i * (if i = j then A.det else 0)) + A.det * v j := by
            simp_rw [hadj]
        _ = -(v j * A.det) + A.det * v j := by
            simp
        _ = 0 := by ring
    · ext ⟨⟩ ⟨⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        Fintype.sum_unique]
      calc
        (∑ x : α, -(∑ i : α, v i * A.adjugate i x) * u x) + A.det * c
          = -(∑ x : α, ∑ i : α, v i * A.adjugate i x * u x) + A.det * c := by
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        _ = -(∑ i : α, ∑ x : α, v i * A.adjugate i x * u x) + A.det * c := by
            rw [Finset.sum_comm]
        _ = c * A.det - ∑ i : α, ∑ j : α, v i * A.adjugate i j * u j := by ring
  have hdet := congrArg Matrix.det hLM
  rw [Matrix.det_mul, hLdet, Matrix.det_fromBlocks_zero₂₁] at hdet
  have hunit : (Matrix.of fun (_ : Unit) (_ : Unit) =>
      c * A.det - ∑ i : α, ∑ j : α, v i * A.adjugate i j * u j).det =
      c * A.det - ∑ i : α, ∑ j : α, v i * A.adjugate i j * u j := by
    rw [Matrix.det_unique]; rfl
  rw [hunit] at hdet
  exact hdet

lemma borderedMat_det {α : Type u} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (u v : α → R) (c : R) :
    (borderedMat A u v c).det =
    c * A.det - ∑ i : α, ∑ j : α, v i * A.adjugate i j * u j := by
  let AX : Matrix α α (Polynomial R) :=
    (Polynomial.X : Polynomial R) • (1 : Matrix α α (Polynomial R)) + A.map Polynomial.C
  have hAX_det_monic : AX.det.Monic := by
    have hEq : AX = (-A).charmatrix := by
      ext i j
      simp only [AX, Matrix.charmatrix, Matrix.scalar_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.neg_apply,
        Matrix.diagonal_apply, smul_eq_mul, mul_one, mul_zero, map_neg, sub_neg_eq_add]
      split_ifs <;> simp
    rw [hEq]
    exact Matrix.charpoly_monic (-A)
  have hpoly := borderedMat_det_mul_det AX (Polynomial.C ∘ u) (Polynomial.C ∘ v) (Polynomial.C c)
  have hpoly' :
      (borderedMat AX (Polynomial.C ∘ u) (Polynomial.C ∘ v) (Polynomial.C c)).det =
      Polynomial.C c * AX.det -
      ∑ i : α, ∑ j : α, Polynomial.C (v i) * AX.adjugate i j * Polynomial.C (u j) :=
    hAX_det_monic.isRegular.left hpoly
  have hev := congrArg (Polynomial.evalRingHom (0 : R)) hpoly'
  have hAX_ev : AX.map (Polynomial.evalRingHom (0 : R)) = A := by
    ext i j
    simp [AX, Matrix.one_apply]
    split_ifs <;> simp
  have hBM_ev :
      (borderedMat AX (Polynomial.C ∘ u) (Polynomial.C ∘ v) (Polynomial.C c)).map
        (Polynomial.evalRingHom (0 : R)) = borderedMat A u v c := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simpa [borderedMat] using congrFun (congrFun hAX_ev i) j
    · simp [borderedMat]
    · simp [borderedMat]
    · simp [borderedMat]
  have hdet_ev : (Polynomial.evalRingHom (0 : R)) AX.det = A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hAX_ev]
  have hadj_ev : ∀ i j : α,
      (Polynomial.evalRingHom (0 : R)) (AX.adjugate i j) = A.adjugate i j := by
    intro i j
    have h := RingHom.map_adjugate (Polynomial.evalRingHom (0 : R)) AX
    simp only [RingHom.mapMatrix_apply, hAX_ev] at h
    exact congrFun (congrFun h i) j
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hBM_ev] at hev
  simp only [map_sub, map_mul, map_sum, hdet_ev, hadj_ev] at hev
  simpa using hev

lemma adjugate_fromBlocks_diag {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A₁ : Matrix α α R) (A₂ : Matrix β β R) :
    (Matrix.fromBlocks A₁ (0 : Matrix α β R) (0 : Matrix β α R) A₂).adjugate =
    Matrix.fromBlocks (A₂.det • A₁.adjugate) 0 0 (A₁.det • A₂.adjugate) := by
  have hmul : ∀ (S : Type u) [CommRing S] (M₁ : Matrix α α S) (M₂ : Matrix β β S),
      (M₁.det * M₂.det) •
        (Matrix.fromBlocks M₁ (0 : Matrix α β S) (0 : Matrix β α S) M₂).adjugate =
      (M₁.det * M₂.det) •
        Matrix.fromBlocks (M₂.det • M₁.adjugate) 0 0 (M₁.det • M₂.adjugate) := by
    intro S _ M₁ M₂
    let D := Matrix.fromBlocks M₁ (0 : Matrix α β S) (0 : Matrix β α S) M₂
    let B := Matrix.fromBlocks (M₂.det • M₁.adjugate) (0 : Matrix α β S)
               (0 : Matrix β α S) (M₁.det • M₂.adjugate)
    have hDdet : D.det = M₁.det * M₂.det := Matrix.det_fromBlocks_zero₁₂ M₁ 0 M₂
    have hDB : D * B = (M₁.det * M₂.det) • (1 : Matrix (α ⊕ β) (α ⊕ β) S) := by
      unfold D B
      rw [Matrix.fromBlocks_multiply]
      ext (i | i) (j | j)
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_zero, add_zero, Matrix.mul_smul,
          Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, smul_eq_mul]
        split_ifs <;> ring
      · simp [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply]
      · simp [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, zero_add, Matrix.mul_smul,
          Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, smul_eq_mul]
        split_ifs <;> ring
    have hDadj : D * D.adjugate = (M₁.det * M₂.det) • (1 : Matrix (α ⊕ β) (α ⊕ β) S) := by
      rw [Matrix.mul_adjugate, hDdet]
    have hEq := congrArg (fun X => D.adjugate * X) (hDadj.trans hDB.symm)
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, hDdet, Matrix.smul_mul, Matrix.one_mul] at hEq
    exact hEq
  let A₁X : Matrix α α (Polynomial R) :=
    (Polynomial.X : Polynomial R) • (1 : Matrix α α (Polynomial R)) + A₁.map Polynomial.C
  let A₂X : Matrix β β (Polynomial R) :=
    (Polynomial.X : Polynomial R) • (1 : Matrix β β (Polynomial R)) + A₂.map Polynomial.C
  have h1m : A₁X.det.Monic := by
    have hEq : A₁X = (-A₁).charmatrix := by
      ext i j
      simp only [A₁X, Matrix.charmatrix, Matrix.scalar_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.neg_apply,
        Matrix.diagonal_apply, smul_eq_mul, map_neg, sub_neg_eq_add]
      split_ifs <;> simp
    rw [hEq]; exact Matrix.charpoly_monic (-A₁)
  have h2m : A₂X.det.Monic := by
    have hEq : A₂X = (-A₂).charmatrix := by
      ext i j
      simp only [A₂X, Matrix.charmatrix, Matrix.scalar_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.neg_apply,
        Matrix.diagonal_apply, smul_eq_mul, map_neg, sub_neg_eq_add]
      split_ifs <;> simp
    rw [hEq]; exact Matrix.charpoly_monic (-A₂)
  have h12m : (A₁X.det * A₂X.det).Monic := h1m.mul h2m
  have hpoly := hmul (Polynomial R) A₁X A₂X
  have hpoly' :
      (Matrix.fromBlocks A₁X (0 : Matrix α β (Polynomial R))
        (0 : Matrix β α (Polynomial R)) A₂X).adjugate =
      Matrix.fromBlocks (A₂X.det • A₁X.adjugate) 0 0 (A₁X.det • A₂X.adjugate) := by
    apply Matrix.ext; intro i j
    have hij := congrFun (congrFun hpoly i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact h12m.isRegular.left hij
  have hA₁_ev : A₁X.map (Polynomial.evalRingHom (0 : R)) = A₁ := by
    ext i j
    simp [A₁X, Matrix.one_apply]
    split_ifs <;> simp
  have hA₂_ev : A₂X.map (Polynomial.evalRingHom (0 : R)) = A₂ := by
    ext i j
    simp [A₂X, Matrix.one_apply]
    split_ifs <;> simp
  have hev := congrArg (Matrix.map · (Polynomial.evalRingHom (0 : R))) hpoly'
  have hLHS :
      (Matrix.fromBlocks A₁X (0 : Matrix α β (Polynomial R))
        (0 : Matrix β α (Polynomial R)) A₂X).map (Polynomial.evalRingHom (0 : R)) =
      Matrix.fromBlocks A₁ 0 0 A₂ := by
    ext (i | i) (j | j)
    · simpa using congrFun (congrFun hA₁_ev i) j
    · simp
    · simp
    · simpa using congrFun (congrFun hA₂_ev i) j
  have h1det : (Polynomial.evalRingHom (0 : R)) A₁X.det = A₁.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA₁_ev]
  have h2det : (Polynomial.evalRingHom (0 : R)) A₂X.det = A₂.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA₂_ev]
  have h1adj : ∀ i j, (Polynomial.evalRingHom (0 : R)) (A₁X.adjugate i j) = A₁.adjugate i j := by
    intro i j
    have h := RingHom.map_adjugate (Polynomial.evalRingHom (0 : R)) A₁X
    simp only [RingHom.mapMatrix_apply, hA₁_ev] at h
    exact congrFun (congrFun h i) j
  have h2adj : ∀ i j, (Polynomial.evalRingHom (0 : R)) (A₂X.adjugate i j) = A₂.adjugate i j := by
    intro i j
    have h := RingHom.map_adjugate (Polynomial.evalRingHom (0 : R)) A₂X
    simp only [RingHom.mapMatrix_apply, hA₂_ev] at h
    exact congrFun (congrFun h i) j
  have hmap :
      (Matrix.fromBlocks A₁ 0 0 A₂).adjugate =
      (Matrix.fromBlocks A₁X (0 : Matrix α β (Polynomial R))
        (0 : Matrix β α (Polynomial R)) A₂X).adjugate.map (Polynomial.evalRingHom (0 : R)) := by
    rw [← hLHS]
    exact (RingHom.map_adjugate (Polynomial.evalRingHom (0 : R)) _).symm
  rw [hmap, hev]
  ext (i | i) (j | j)
  · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
      map_mul, h2det, h1adj]
  · simp [Matrix.fromBlocks_apply₁₂]
  · simp [Matrix.fromBlocks_apply₂₁]
  · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
      map_mul, h1det, h2adj]

lemma unionMat_det {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A₁ : Matrix α α R) (A₂ : Matrix β β R)
    (u₁ v₁ : α → R) (u₂ v₂ : β → R) (c : R) :
    (unionMat A₁ A₂ u₁ v₁ u₂ v₂ c).det =
    c * A₁.det * A₂.det -
    A₂.det * (∑ i : α, ∑ j : α, v₁ i * A₁.adjugate i j * u₁ j) -
    A₁.det * (∑ i : β, ∑ j : β, v₂ i * A₂.adjugate i j * u₂ j) := by
  unfold unionMat
  rw [borderedMat_det, Matrix.det_fromBlocks_zero₁₂, adjugate_fromBlocks_diag]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
  have h1 :
      (∑ i : α, ∑ j : α, v₁ i * (A₂.det * A₁.adjugate i j) * u₁ j) =
      ∑ i : α, ∑ j : α, A₂.det * (v₁ i * A₁.adjugate i j * u₁ j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 :
      (∑ i : β, ∑ j : β, v₂ i * (A₁.det * A₂.adjugate i j) * u₂ j) =
      ∑ i : β, ∑ j : β, A₁.det * (v₂ i * A₂.adjugate i j * u₂ j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

end Part1_BorderedUnion

section Part2_DivisibilityAndCounterexample

lemma unionMat_dvd {R : Type u} [CommRing R] {α β : Type u} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A₁ : Matrix α α R) (A₂ : Matrix β β R)
    (u₁ v₁ : α → R) (u₂ v₂ : β → R) (c d : R)
    (h1 : d ∣ A₁.det) (h2 : d ∣ A₂.det) :
    d ∣ (unionMat A₁ A₂ u₁ v₁ u₂ v₂ c).det := by
  rw [unionMat_det]
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  rw [hk₁, hk₂]
  refine ⟨c * k₁ * (d * k₂) - k₂ * (∑ i, ∑ j, v₁ i * A₁.adjugate i j * u₁ j) -
          k₁ * (∑ i, ∑ j, v₂ i * A₂.adjugate i j * u₂ j), ?_⟩
  ring

lemma cyclicUnionMat_det {R : Type u} [CommRing R] (Δ₁ Δ₂ u₁ v₁ u₂ v₂ c : R) :
    (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c).det =
    c * Δ₁ * Δ₂ - Δ₂ * u₁ * v₁ - Δ₁ * u₂ * v₂ := by
  rw [Matrix.det_fin_three]
  simp [cyclicUnionMat]
  ring

lemma counterexample_question2 :
    ∃ u₁ v₁ u₂ v₂ c : Polynomial ℤ,
      let Δ := (cyclicUnionMat alex3_1 alex4_1 u₁ v₁ u₂ v₂ c).det
      u₁ ≠ 0 ∧ v₁ ≠ 0 ∧
      IsPalindromic 4 Δ ∧
      (Δ.eval 1 = 1 ∨ Δ.eval 1 = -1) ∧
      ¬ Irreducible Δ := by
  refine ⟨X - 1, -(X - 1), 0, 0, 1, ?_⟩
  dsimp only
  have hdet :
      (cyclicUnionMat alex3_1 alex4_1 (X - 1) (-(X - 1)) 0 0 1).det =
      alex4_1 * (2 * X ^ 2 - 3 * X + 2) := by
    rw [cyclicUnionMat_det]
    unfold alex3_1 alex4_1
    ring
  have hX1 : (X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  refine ⟨hX1, neg_ne_zero.mpr hX1, ?_, ?_, ?_⟩
  · -- IsPalindromic 4
    have hexp :
        (cyclicUnionMat alex3_1 alex4_1 (X - 1) (-(X - 1)) 0 0 1).det =
        2 * X ^ 4 - 9 * X ^ 3 + 13 * X ^ 2 - 9 * X + 2 := by
      rw [hdet]; unfold alex4_1; ring
    rw [hexp]
    have hdeg : (2 * X ^ 4 - 9 * X ^ 3 + 13 * X ^ 2 - 9 * X + 2 : Polynomial ℤ).natDegree = 4 := by
      compute_degree!
    refine ⟨hdeg, fun i hi => ?_⟩
    interval_cases i <;>
      simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  · -- eval 1 = -1
    right
    rw [hdet]; unfold alex4_1
    simp [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  · -- ¬ Irreducible
    rw [hdet]
    intro hirr
    have hunit := hirr.isUnit_or_isUnit rfl
    rcases hunit with hu | hu
    · have h0 : alex4_1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : alex4_1.natDegree = 2 := by unfold alex4_1; compute_degree!
      omega
    · have h0 : (2 * X ^ 2 - 3 * X + 2 : Polynomial ℤ).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : (2 * X ^ 2 - 3 * X + 2 : Polynomial ℤ).natDegree = 2 := by compute_degree!
      omega

end Part2_DivisibilityAndCounterexample

section Part3_Knot9_38

/-- Any primitive quadratic polynomial `a X² + b X + c ∈ ℤ[X]` with `a ≠ 0` and negative
discriminant `b² - 4ac < 0` is irreducible in `ℤ[X]`. -/
lemma irreducible_quadratic_int (a b c : ℤ) (ha : a ≠ 0)
    (hprim : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d)
    (hdisc : b ^ 2 - 4 * a * c < 0) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  set f : Polynomial ℤ := C a * X ^ 2 + C b * X + C c
  have hdeg : f.natDegree = 2 := by
    have h1 : (C a * X ^ 2 : Polynomial ℤ).natDegree = 2 := by
      rw [natDegree_C_mul_X_pow 2 a ha]
    have hbx : (C b * X : Polynomial ℤ).natDegree ≤ 1 := by
      calc (C b * X : Polynomial ℤ).natDegree
          ≤ (C b).natDegree + X.natDegree := natDegree_mul_le
        _ = 1 := by simp
    have h2 : (C b * X + C c : Polynomial ℤ).natDegree < 2 := by
      calc (C b * X + C c).natDegree
          ≤ max (C b * X).natDegree (C c).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max hbx (by simp)
        _ < 2 := by norm_num
    have hadd : f = C a * X ^ 2 + (C b * X + C c) := by ring
    rw [hadd, natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0] at hdeg; norm_num at hdeg
  have hnotunit : ¬ IsUnit f := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => hf_ne (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hf_ne (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hcoeff_quad : ∀ (x y z : ℤ),
      (C x * X ^ 2 + C y * X + C z).coeff 2 = x ∧
      (C x * X ^ 2 + C y * X + C z).coeff 1 = y ∧
      (C x * X ^ 2 + C y * X + C z).coeff 0 = z := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] <;>
      norm_num
  have hdvd_const : ∀ (r s : Polynomial ℤ), r.natDegree = 0 → f = r * s → IsUnit r := by
    intro r s hr0 hrs
    have hrc : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hr0
    rw [hrc] at hrs ⊢
    apply isUnit_C.mpr
    obtain ⟨hc2, hc1, hc0⟩ := hcoeff_quad a b c
    change f.coeff 2 = a at hc2
    change f.coeff 1 = b at hc1
    change f.coeff 0 = c at hc0
    refine hprim (r.coeff 0) ?_ ?_ ?_
    · exact ⟨s.coeff 2, by rw [← hc2, hrs, coeff_C_mul]⟩
    · exact ⟨s.coeff 1, by rw [← hc1, hrs, coeff_C_mul]⟩
    · exact ⟨s.coeff 0, by rw [← hc0, hrs, coeff_C_mul]⟩
  have hcases : p.natDegree = 0 ∨ q.natDegree = 0 ∨ (p.natDegree = 1 ∧ q.natDegree = 1) := by
    omega
  rcases hcases with hp | hq | ⟨hp1, hq1⟩
  · exact Or.inl (hdvd_const p q hp hpq)
  · exact Or.inr (hdvd_const q p hq (by rw [mul_comm, ← hpq]))
  · exfalso
    set p1 : ℤ := p.coeff 1
    set p0 : ℤ := p.coeff 0
    set q1 : ℤ := q.coeff 1
    set q0 : ℤ := q.coeff 0
    have hp_eq : p = C p1 * X + C p0 := by
      ext n
      rcases n with _ | _ | n
      · simp only [coeff_add, coeff_C_mul_X, coeff_C, p0]; norm_num
      · simp only [coeff_add, coeff_C_mul_X, coeff_C, p1]; norm_num
      · have hlt : p.natDegree < n + 2 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt]
        simp only [coeff_add, coeff_C_mul_X, coeff_C]
        split_ifs <;> first | contradiction | omega
    have hq_eq : q = C q1 * X + C q0 := by
      ext n
      rcases n with _ | _ | n
      · simp only [coeff_add, coeff_C_mul_X, coeff_C, q0]; norm_num
      · simp only [coeff_add, coeff_C_mul_X, coeff_C, q1]; norm_num
      · have hlt : q.natDegree < n + 2 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt]
        simp only [coeff_add, coeff_C_mul_X, coeff_C]
        split_ifs <;> first | contradiction | omega
    have hprod :
        f = C (p1 * q1) * X ^ 2 + C (p1 * q0 + p0 * q1) * X + C (p0 * q0) := by
      rw [hpq, hp_eq, hq_eq]
      simp only [map_mul, map_add]
      ring
    obtain ⟨hf2, hf1, hf0⟩ := hcoeff_quad a b c
    obtain ⟨hp2, hp1c, hp0c⟩ := hcoeff_quad (p1 * q1) (p1 * q0 + p0 * q1) (p0 * q0)
    have ha_eq : p1 * q1 = a := by rw [← hp2, ← hprod, hf2]
    have hb_eq : p1 * q0 + p0 * q1 = b := by rw [← hp1c, ← hprod, hf1]
    have hc_eq : p0 * q0 = c := by rw [← hp0c, ← hprod, hf0]
    have hsq : (p1 * q0 - p0 * q1) ^ 2 = b ^ 2 - 4 * a * c := by
      rw [← ha_eq, ← hb_eq, ← hc_eq]; ring
    linarith [sq_nonneg (p1 * q0 - p0 * q1)]

lemma alex9_38_factor : alex9_38 = alex3_1 * cofactor9_38 := by
  unfold alex9_38 alex3_1 cofactor9_38
  ring

lemma alex3_1_irreducible : Irreducible alex3_1 := by
  have hEq : alex3_1 = C 1 * X ^ 2 + C (-1) * X + C 1 := by
    unfold alex3_1; simp [sub_eq_add_neg]
  rw [hEq]
  refine irreducible_quadratic_int 1 (-1) 1 (by norm_num) ?_ (by norm_num)
  intro d hd1 _ _
  exact isUnit_of_dvd_one hd1

lemma cofactor9_38_irreducible : Irreducible cofactor9_38 := by
  have hEq : cofactor9_38 = C 5 * X ^ 2 + C (-9) * X + C 5 := by
    unfold cofactor9_38; simp [sub_eq_add_neg]
  rw [hEq]
  refine irreducible_quadratic_int 5 (-9) 5 (by norm_num) ?_ (by norm_num)
  intro d hd5 hd9 _
  have h1 : d ∣ 2 * 5 + (-9) := dvd_add (dvd_mul_of_dvd_right hd5 2) hd9
  norm_num at h1
  exact isUnit_of_dvd_one h1

lemma alex9_38_not_sq_div : ¬ (alex3_1 ^ 2 ∣ alex9_38) := by
  rintro ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval (-1 : ℤ)) hq
  have h938 : alex9_38.eval (-1 : ℤ) = 57 := by
    unfold alex9_38
    norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  have h31 : alex3_1.eval (-1 : ℤ) = 3 := by
    unfold alex3_1
    norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  simp only [eval_mul, eval_pow, h938, h31] at hev
  omega

lemma alex9_38_no_symmetric_union (p : Polynomial ℤ) (k : ℕ) :
    alex9_38 ≠ X ^ k * p ^ 2 ∧ alex9_38 ≠ -(X ^ k * p ^ 2) := by
  have h938 : alex9_38.eval (-1 : ℤ) = 57 := by
    unfold alex9_38
    norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  have h57_not_sq : ∀ m : ℤ, m ^ 2 ≠ 57 ∧ m ^ 2 ≠ -57 := by
    intro m
    constructor
    · intro hm
      have hlo : -7 ≤ m := by nlinarith
      have hhi : m ≤ 7 := by nlinarith
      interval_cases m <;> norm_num at hm
    · nlinarith [sq_nonneg m]
  constructor
  · intro heq
    have hev := congrArg (Polynomial.eval (-1 : ℤ)) heq
    simp only [h938, eval_mul, eval_pow, eval_X] at hev
    rcases neg_one_pow_eq_or ℤ k with hk | hk
    · rw [hk, one_mul] at hev
      exact (h57_not_sq (p.eval (-1))).1 hev.symm
    · rw [hk, neg_one_mul] at hev
      exact (h57_not_sq (p.eval (-1))).2 (by omega)
  · intro heq
    have hev := congrArg (Polynomial.eval (-1 : ℤ)) heq
    simp only [h938, eval_neg, eval_mul, eval_pow, eval_X] at hev
    rcases neg_one_pow_eq_or ℤ k with hk | hk
    · rw [hk, one_mul] at hev
      exact (h57_not_sq (p.eval (-1))).2 (by omega)
    · rw [hk, neg_one_mul, neg_neg] at hev
      exact (h57_not_sq (p.eval (-1))).1 hev.symm

end Part3_Knot9_38

section Part4_MinorObstruction

lemma cyclicUnionMat_minor2x2_dvd_iff {R : Type u} [CommRing R]
    (Δ₁ Δ₂ u₁ v₁ u₂ v₂ c d : R) (h1 : d ∣ Δ₁) (h2 : d ∣ Δ₂) :
    (∀ r s : Fin 3, d ∣ minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) r s) ↔
    (d ∣ u₁ * v₁ ∧ d ∣ u₂ * v₂ ∧ d ∣ u₁ * v₂ ∧ d ∣ u₂ * v₁) := by
  have h00 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 0 0 = Δ₂ * c - u₂ * v₂ := by
    rw [minor2x2, Matrix.det_fin_two]; change Δ₂ * c - u₂ * v₂ = _; ring
  have h01 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 0 1 = -(u₂ * v₁) := by
    rw [minor2x2, Matrix.det_fin_two]; change 0 * c - u₂ * v₁ = _; ring
  have h02 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 0 2 = -(Δ₂ * v₁) := by
    rw [minor2x2, Matrix.det_fin_two]; change 0 * v₂ - Δ₂ * v₁ = _; ring
  have h10 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 1 0 = -(u₁ * v₂) := by
    rw [minor2x2, Matrix.det_fin_two]; change 0 * c - u₁ * v₂ = _; ring
  have h11 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 1 1 = Δ₁ * c - u₁ * v₁ := by
    rw [minor2x2, Matrix.det_fin_two]; change Δ₁ * c - u₁ * v₁ = _; ring
  have h12 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 1 2 = Δ₁ * v₂ := by
    rw [minor2x2, Matrix.det_fin_two]; change Δ₁ * v₂ - 0 * v₁ = _; ring
  have h20 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 2 0 = -(u₁ * Δ₂) := by
    rw [minor2x2, Matrix.det_fin_two]; change 0 * u₂ - u₁ * Δ₂ = _; ring
  have h21 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 2 1 = Δ₁ * u₂ := by
    rw [minor2x2, Matrix.det_fin_two]; change Δ₁ * u₂ - u₁ * 0 = _; ring
  have h22 : minor2x2 (cyclicUnionMat Δ₁ Δ₂ u₁ v₁ u₂ v₂ c) 2 2 = Δ₁ * Δ₂ := by
    rw [minor2x2, Matrix.det_fin_two]; change Δ₁ * Δ₂ - 0 * 0 = _; ring
  constructor
  · intro hall
    have m00 := hall 0 0; rw [h00] at m00
    have m01 := hall 0 1; rw [h01] at m01
    have m10 := hall 1 0; rw [h10] at m10
    have m11 := hall 1 1; rw [h11] at m11
    refine ⟨?_, ?_, dvd_neg.mp m10, dvd_neg.mp m01⟩
    · have := dvd_sub (dvd_mul_of_dvd_left h1 c) m11
      simpa using this
    · have := dvd_sub (dvd_mul_of_dvd_left h2 c) m00
      simpa using this
  · rintro ⟨h11d, h22d, h12d, h21d⟩ r s
    fin_cases r <;> fin_cases s
    · simpa [h00] using dvd_sub (dvd_mul_of_dvd_left h2 c) h22d
    · simpa [h01] using dvd_neg.mpr h21d
    · simpa [h02] using dvd_neg.mpr (dvd_mul_of_dvd_left h2 v₁)
    · simpa [h10] using dvd_neg.mpr h12d
    · simpa [h11] using dvd_sub (dvd_mul_of_dvd_left h1 c) h11d
    · simpa [h12] using dvd_mul_of_dvd_left h1 v₂
    · simpa [h20] using dvd_neg.mpr (dvd_mul_of_dvd_right h2 u₁)
    · simpa [h21] using dvd_mul_of_dvd_left h1 u₂
    · simpa [h22] using dvd_mul_of_dvd_left h1 Δ₂

end Part4_MinorObstruction

end OMA.P_mo_209164

open OMA.S_mo_209164 OMA.P_mo_209164

theorem OMA.solution : type_of% @OMA.S_mo_209164.main :=
  ⟨fun _ _ _ _ _ _ _ _ A₁ A₂ u₁ v₁ u₂ v₂ c => unionMat_det A₁ A₂ u₁ v₁ u₂ v₂ c,
   fun _ _ _ _ _ _ _ _ A₁ A₂ u₁ v₁ u₂ v₂ c d h1 h2 => unionMat_dvd A₁ A₂ u₁ v₁ u₂ v₂ c d h1 h2,
   counterexample_question2,
   ⟨alex9_38_factor,
    alex3_1_irreducible,
    cofactor9_38_irreducible,
    alex9_38_not_sq_div,
    alex9_38_no_symmetric_union⟩,
   fun _ _ Δ₁ Δ₂ u₁ v₁ u₂ v₂ c d h1 h2 =>
     cyclicUnionMat_minor2x2_dvd_iff Δ₁ Δ₂ u₁ v₁ u₂ v₂ c d h1 h2⟩
