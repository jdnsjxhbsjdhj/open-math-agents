import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MvPolynomial

namespace TypeCCartanSeparation

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

private abbrev Coord (K I : Type) [Field K] := MvPolynomial (I × I) K

private noncomputable def coordinates : Matrix I I (Coord K I) :=
  fun i j => X (i, j)

private noncomputable def right (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => ((coordinates : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) ij.1 ij.2

private noncomputable def left (A : Matrix I I K) : Derivation K (Coord K I) (Coord K I) :=
  mkDerivation K fun ij => (A.map (C : K →+* Coord K I) * (coordinates : Matrix I I (Coord K I))) ij.1 ij.2

private theorem right_X (A : Matrix I I K) (i j : I) :
    right A (X (i, j)) = ((coordinates : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) i j := mkDerivation_X _ _ _

private theorem left_X (A : Matrix I I K) (i j : I) :
    left A (X (i, j)) = (A.map (C : K →+* Coord K I) * (coordinates : Matrix I I (Coord K I))) i j := mkDerivation_X _ _ _

private theorem right_matrix (A B : Matrix I I K) (M : Matrix I I (Coord K I))
    (hM : ∀ i j, M i j = X (i, j)) (i j : I) :
    right A ((M * B.map (C : K →+* Coord K I)) i j) = (((coordinates : Matrix I I (Coord K I)) * A.map (C : K →+* Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
  simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, zero_mul, mul_zero, add_zero, zero_add, hM, right_X, Matrix.mul_apply,
    mul_comm]

private theorem right_commutator (A B : Matrix I I K) :
    ⁅right A, right B⁆ = right (A * B - B * A) := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  rw [Derivation.commutator_apply, right_X, right_matrix A B coordinates (fun _ _ => rfl),
    right_X, right_matrix B A coordinates (fun _ _ => rfl), right_X,
    Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.sub_apply]
  exact map_sub C

private theorem left_right_commutator (A B : Matrix I I K) :
    ⁅left A, right B⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  rintro ⟨i,j⟩
  have h₁ : left A (right B (X (i,j))) = (A.map (C : K →+* Coord K I) * (coordinates : Matrix I I (Coord K I)) * B.map (C : K →+* Coord K I)) i j := by
    rw [right_X, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    simp only [coordinates, Matrix.of_apply, Derivation.leibniz, Matrix.map_apply,
      ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, smul_eq_mul, left_X, zero_mul, mul_zero, add_zero, zero_add, mul_comm]
  have h₂ : right B (left A (X (i,j))) = (A.map (C : K →+* Coord K I) * ((coordinates : Matrix I I (Coord K I)) * B.map (C : K →+* Coord K I))) i j := by
    rw [left_X, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    simp only [coordinates, Matrix.of_apply, Derivation.leibniz, Matrix.map_apply,
      ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, smul_eq_mul, right_X, zero_mul, mul_zero, add_zero, zero_add, mul_comm]
  rw [Derivation.commutator_apply, h₁, h₂, Matrix.mul_assoc, sub_self]
  rfl

private noncomputable def rightEnd {n : ℕ} :
    letI : LieRing (Module.End K (Coord K (Fin n ⊕ Fin n))) := LieRing.ofAssociativeRing
    LieAlgebra.Symplectic.sp (Fin n) K →ₗ⁅K⁆ Module.End K (Coord K (Fin n ⊕ Fin n)) := by
  letI : LieRing (Module.End K (Coord K (Fin n ⊕ Fin n))) := LieRing.ofAssociativeRing
  refine
    { toFun := fun x => (right x.val).toLinearMap
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro x y
    have h : right (x.val + y.val) = right x.val + right y.val := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      simp only [right_X, Derivation.add_apply, Matrix.map_add _ (map_add C), Matrix.mul_add, Matrix.add_apply]
    exact congrArg Derivation.toLinearMap h
  · intro c x
    have h : right (c • x.val) = c • right x.val := by
      apply MvPolynomial.derivation_ext
      rintro ⟨i,j⟩
      have hentry (a b : Fin n ⊕ Fin n) :
          (c • x.val : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) a b = c * x.val a b := rfl
      rw [right_X, Derivation.smul_apply, right_X, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, hentry, map_mul]
      simp only [Algebra.smul_def, ← algebraMap_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact congrArg Derivation.toLinearMap h
  · intro x y
    exact (congrArg Derivation.toLinearMap (right_commutator x.val y.val)).symm.trans
      Derivation.commutator_coe_linear_map

private theorem eval_left_eq_right (A : Matrix I I K) (p : Coord K I) :
    eval (fun ij : I × I => (1 : Matrix I I K) ij.1 ij.2) (left A p) =
      eval (fun ij : I × I => (1 : Matrix I I K) ij.1 ij.2) (right A p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p ij hp =>
    have hx : eval (fun ij : I × I => (1 : Matrix I I K) ij.1 ij.2) (left A (X ij)) =
        eval (fun ij : I × I => (1 : Matrix I I K) ij.1 ij.2) (right A (X ij)) := by
      rcases ij with ⟨i,j⟩
      simp [left_X, right_X, Matrix.mul_apply, Matrix.one_apply, coordinates, ite_mul, mul_ite]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hx]

end TypeCCartanSeparation

namespace TypeCCartanSeparation

open scoped Matrix

variable {K R J : Type} [Field K] [CommRing R] [Algebra K R]
variable [Fintype J] [DecidableEq J] [LinearOrder J]

private def derivationPair (D : Derivation K R R) : R →ₐ[K] TrivSqZeroExt R R where
  toFun r := ⟨r, D r⟩
  map_one' := TrivSqZeroExt.ext rfl (by simp)
  map_zero' := TrivSqZeroExt.ext rfl (by simp)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    change D (x * y) = x * D y + D x * y
    rw [D.leibniz]
    simp [smul_eq_mul, mul_comm])
  map_add' x y := TrivSqZeroExt.ext rfl (D.map_add x y)
  commutes' r := TrivSqZeroExt.ext rfl (D.map_algebraMap r)

private theorem det_right_derivation (D : Derivation K R R)
    (M B : Matrix J J R) (hB : B.IsUpperTriangular)
    (hD : ∀ i j, D (M i j) = (M * B) i j) :
    D M.det = (∑ i, B i i) * M.det := by
  let S := TrivSqZeroExt R R
  let F : R →+* S := TrivSqZeroExt.inlHom R R
  let Q : Matrix J J S := fun i j => (1 : Matrix J J S) i j + TrivSqZeroExt.inr (B i j)
  have hFfst (a : R) : (F a).fst = a := rfl
  have hFsnd (a : R) : (F a).snd = 0 := rfl
  have hQfst (i j : J) : (Q i j).fst = if i = j then 1 else 0 := by
    change ((1 : Matrix J J S) i j).fst + 0 = _
    rw [add_zero, Matrix.one_apply]
    split <;> rfl
  have hQsnd (i j : J) : (Q i j).snd = B i j := by
    change ((1 : Matrix J J S) i j).snd + B i j = B i j
    rw [Matrix.one_apply]
    split <;> exact zero_add _
  have hM : M.map (derivationPair D) = M.map F * Q := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · change M i j = (TrivSqZeroExt.fstHom R R R) (∑ k, F (M i k) * Q k j)
      rw [map_sum]
      change M i j = ∑ k, (F (M i k) * Q k j).fst
      calc
        M i j = ∑ k : J, if k = j then M i k else 0 := by simp
        _ = ∑ k : J, (F (M i k) * Q k j).fst := by
          apply Finset.sum_congr rfl
          intro k _
          have heq (a : R) :
              (F a * Q k j).fst = a * (if k = j then 1 else 0) := by
            rw [TrivSqZeroExt.fst_mul, hFfst, hQfst]
          rw [heq (M i k), mul_ite, mul_one, mul_zero]
    · change D (M i j) = (TrivSqZeroExt.sndHom R R) (∑ k, F (M i k) * Q k j)
      rw [map_sum, hD]
      change (∑ k, M i k * B k j) = ∑ k, (F (M i k) * Q k j).snd
      apply Finset.sum_congr rfl
      intro k _
      have heq (a : R) : (F a * Q k j).snd = a * B k j := by
        rw [TrivSqZeroExt.snd_mul, hFfst, hFsnd, hQsnd, op_smul_eq_smul,
          smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      exact (heq (M i k)).symm
  have htri : Q.IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    simp [Q, Matrix.one_apply, hij'.ne', hB hij]
  have hder : Q.det.snd = ∑ i, B i i := by
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag (i : J) : (Q i i).fst = 1 := (hQfst i i).trans (if_pos rfl)
    have hsnd (i : J) : (Q i i).snd = B i i := hQsnd i i
    have hp (s : Finset J) : (∏ i ∈ s, Q i i).fst = 1 ∧
        (∏ i ∈ s, Q i i).snd = ∑ i ∈ s, B i i := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.snd_mul, hdiag, hsnd, ih.1, ih.2]
        simp [add_comm]
    exact (hp Finset.univ).2
  have h := congrArg Matrix.det hM
  change ((derivationPair D).toRingHom.mapMatrix M).det = (F.mapMatrix M * Q).det at h
  rw [← (derivationPair D).toRingHom.map_det, Matrix.det_mul, ← F.map_det] at h
  have hs := congrArg TrivSqZeroExt.snd h
  change D M.det = (F M.det * Q.det).snd at hs
  rw [hs, TrivSqZeroExt.snd_mul, hFfst, hFsnd, hder, op_smul_eq_smul]
  simp [smul_eq_mul, mul_comm]

private theorem det_left_derivation (D : Derivation K R R)
    (M B : Matrix J J R) (hB : B.IsLowerTriangular)
    (hD : ∀ i j, D (M i j) = (B * M) i j) :
    D M.det = (∑ i, B i i) * M.det := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    det_right_derivation D Mᵀ Bᵀ hB.transpose (by
      intro i j
      rw [Matrix.transpose_apply, hD, ← Matrix.transpose_mul]
      rfl)

end TypeCCartanSeparation

namespace TypeCCartanSeparation

open MvPolynomial
open scoped Matrix

variable {K : Type} [Field K] {n : ℕ}

private abbrev Index (n : ℕ) := Fin n ⊕ Fin n
private abbrev Prefix (k : Fin n) := {i : Fin n // i ≤ k}

private noncomputable def minor (k : Fin n) : Matrix (Prefix k) (Prefix k) (Coord K (Index n)) :=
  fun i j => X (.inl i.val, .inl j.val)

private theorem right_minor (A : Matrix (Index n) (Index n) K)
    (hup : ∀ i j : Fin n, j < i → A (.inl i) (.inl j) = 0)
    (hcross : ∀ i j : Fin n, A (.inr i) (.inl j) = 0)
    (k : Fin n) :
    right A (minor (K := K) k).det =
      (∑ i : Prefix k, C (A (.inl i.val) (.inl i.val))) * (minor (K := K) k).det := by
  classical
  let B : Matrix (Prefix k) (Prefix k) (Coord K (Index n)) :=
    fun i j => C (A (.inl i.val) (.inl j.val))
  have hB : B.IsUpperTriangular := by
    intro i j hij
    change C (A (.inl i.val) (.inl j.val)) = 0
    rw [hup i.val j.val (show j.val < i.val from hij), map_zero]
  apply det_right_derivation (right A) (minor k) B hB
  intro i j
  change right A (X (.inl i.val, .inl j.val)) = _
  rw [right_X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
  simp only [Matrix.map_apply, hcross, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  let f (a : Fin n) : Coord K (Index n) := coordinates (Sum.inl i.val) (Sum.inl a) * C (A (.inl a) (.inl j.val))
  change (∑ a : Fin n, f a) = ∑ a : Prefix k, f a.val
  rw [← Finset.sum_subtype (p := (· ≤ k)) (Finset.univ.filter (· ≤ k)) (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t _ ht
  have hk : k < t := lt_of_not_ge (fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  unfold f
  rw [hup t j.val (j.property.trans_lt hk), map_zero, mul_zero]

private theorem left_minor (A : Matrix (Index n) (Index n) K)
    (hlo : ∀ i j : Fin n, i < j → A (.inl i) (.inl j) = 0)
    (hcross : ∀ i j : Fin n, A (.inl i) (.inr j) = 0)
    (k : Fin n) :
    left A (minor (K := K) k).det =
      (∑ i : Prefix k, C (A (.inl i.val) (.inl i.val))) * (minor (K := K) k).det := by
  classical
  let B : Matrix (Prefix k) (Prefix k) (Coord K (Index n)) :=
    fun i j => C (A (.inl i.val) (.inl j.val))
  have hB : B.IsLowerTriangular := by
    intro i j hij
    change C (A (.inl i.val) (.inl j.val)) = 0
    rw [hlo i.val j.val (show i.val < j.val from hij), map_zero]
  apply det_left_derivation (left A) (minor k) B hB
  intro i j
  change left A (X (.inl i.val, .inl j.val)) = _
  rw [left_X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
  simp only [Matrix.map_apply, hcross, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  let f (a : Fin n) : Coord K (Index n) := C (A (.inl i.val) (.inl a)) * coordinates (Sum.inl a) (Sum.inl j.val)
  change (∑ a : Fin n, f a) = ∑ a : Prefix k, f a.val
  rw [← Finset.sum_subtype (p := (· ≤ k)) (Finset.univ.filter (· ≤ k)) (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t _ ht
  have hk : k < t := lt_of_not_ge (fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  unfold f
  rw [hlo i.val t (i.property.trans_lt hk), map_zero, zero_mul]

private noncomputable def highest (m : Fin n → ℕ) : Coord K (Index n) :=
  ∏ k : Fin n, (minor k).det ^ m k

private theorem highest_eval (m : Fin n → ℕ) :
    eval (fun ij : Index n × Index n => (1 : Matrix (Index n) (Index n) K) ij.1 ij.2)
      (highest m) = 1 := by
  let ev := eval (fun ij : Index n × Index n => (1 : Matrix (Index n) (Index n) K) ij.1 ij.2)
  change ev (∏ k, (minor k).det ^ m k) = 1
  rw [map_prod]
  apply Finset.prod_eq_one
  intro k _
  rw [map_pow, RingHom.map_det]
  have hm : (minor (K := K) k).map ev = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [ev, minor, Matrix.one_apply]
    · have h' : i.val ≠ j.val := fun hval => h (Subtype.ext hval)
      simp [ev, minor, Matrix.one_apply, h, h']
  change ((minor (K := K) k).map ev).det ^ m k = 1
  rw [hm, Matrix.det_one, one_pow]

private theorem derivation_prod_pow_eigen {A T : Type} [CommRing A] [Algebra K A] [Fintype T]
    (D : Derivation K A A) (f d : T → A) (m : T → ℕ) (hd : ∀ i, D (f i) = d i * f i) :
    D (∏ i, f i ^ m i) = (∑ i, (m i : A) * d i) * ∏ i, f i ^ m i := by
  classical
  have hpow (i : T) (r : ℕ) : D (f i ^ r) = (r : A) * d i * f i ^ r := by
    induction r with
    | zero => simp
    | succ r hr =>
      rw [pow_succ, D.leibniz, hd i, hr, Nat.cast_succ]
      simp only [smul_eq_mul]
      ring
  suffices h : ∀ s : Finset T, D (∏ i ∈ s, f i ^ m i) =
      (∑ i ∈ s, (m i : A) * d i) * ∏ i ∈ s, f i ^ m i by exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, ih, hpow]
    simp only [smul_eq_mul]
    ring

end TypeCCartanSeparation

namespace TypeCCartanSeparation

open MvPolynomial
open scoped Matrix

private theorem vanishes_natCone {K : Type} [Field K] [CharZero K] {n : ℕ}
    (ρ : Fin n → K) (p : MvPolynomial (Fin n) K)
    (hp : ∀ m : Fin n → ℕ, eval
      (fun i => (∑ k, if i ≤ k then (m k : K) else 0) + ρ i) p = 0) : p = 0 := by
  let A : Matrix (Fin n) (Fin n) K := fun i j => if i ≤ j then 1 else 0
  let f (i : Fin n) : MvPolynomial (Fin n) K := (∑ k, C (A i k) * X k) + C (ρ i)
  let q := aeval f p
  have change_eval (v : Fin n → K) : eval v q = eval (A *ᵥ v + ρ) p := by
    change (aeval v : MvPolynomial (Fin n) K →ₐ[K] K) (aeval f p) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    change eval (fun i => eval v (f i)) p = eval (A *ᵥ v + ρ) p
    apply congrArg (fun t => eval t p)
    funext i
    simp [f, Matrix.mulVec, dotProduct]
  have hq : q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun m : ℕ => (m : K)))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro v hv
    choose m hm using fun i => hv i (Set.mem_univ i)
    have hv' : v = fun i => (m i : K) := funext fun i => (hm i).symm
    rw [hv']
    rw [map_zero, change_eval]
    have hweight : A *ᵥ (fun i => (m i : K)) + ρ =
        fun i => (∑ k, if i ≤ k then (m k : K) else 0) + ρ i := by
      funext i
      change (∑ k, A i k * (m k : K)) + ρ i = _
      simp [A, ite_mul]
    rw [hweight]
    exact hp m
  have hA : IsUnit A.det := by
    have htri : A.IsUpperTriangular := fun i j h => if_neg (not_le_of_gt h)
    rw [Matrix.det_of_isUpperTriangular htri]
    simpa [A]
  apply MvPolynomial.funext
  intro v
  let w := A⁻¹ *ᵥ (v - ρ)
  have hw : A *ᵥ w + ρ = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec, sub_add_cancel]
  rw [← hw, ← change_eval, hq, map_zero, map_zero]

variable {K : Type} [Field K] {n : ℕ}

private theorem left_commutes_lift (A : Matrix (Index n) (Index n) K) :
    letI : LieRing (Module.End K (Coord K (Index n))) := LieRing.ofAssociativeRing
    ∀ u : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K),
      Commute (left A).toLinearMap (UniversalEnvelopingAlgebra.lift K (rightEnd (K := K)) u) := by
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  let V := Coord K (Index n)
  letI : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  let r := UniversalEnvelopingAlgebra.lift K (rightEnd (K := K) (n := n))
  intro u
  obtain ⟨z, rfl⟩ := Quotient.exists_rep u
  change Commute (left A).toLinearMap (r (UniversalEnvelopingAlgebra.mkAlgHom K L z))
  induction z using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  | ι x =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply']
    have hz := left_right_commutator A x.val
    have h (p : V) : left A (right x.val p) - right x.val (left A p) = 0 := by
      simpa only [Derivation.commutator_apply, Derivation.zero_apply] using
        congrArg (fun d : Derivation K V V => d p) hz
    show _ * _ = _ * _
    apply LinearMap.ext
    intro p
    exact sub_eq_zero.mp (h p)
  | mul a b ha hb => simpa only [map_mul] using ha.mul_right hb
  | add a b ha hb => simpa only [map_add] using ha.add_right hb

private theorem separation [CharZero K]
    (h : Fin n → LieAlgebra.Symplectic.sp (Fin n) K)
    (hh : ∀ i, (h i).val = Matrix.diagonal (Sum.elim
      (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)))
    (e : MvPolynomial (Fin n) K →ₐ[K]
      UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))
    (he : ∀ i, e (X i) = UniversalEnvelopingAlgebra.ι K (h i) +
      algebraMap K (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))
        ((n : K) - i.val)) :
    let L := LieAlgebra.Symplectic.sp (Fin n) K
    let U := UniversalEnvelopingAlgebra K L
    let I := Submodule.span K
      ({z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inl i) (.inr j) = 0)) ∧
          z = UniversalEnvelopingAlgebra.ι K x * u} ∪
       {z : U | ∃ (x : L) (u : U),
          ((∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0) ∧
           (∀ i j : Fin n, x.val (.inr i) (.inl j) = 0)) ∧
          z = u * UniversalEnvelopingAlgebra.ι K x})
    ∀ p, e p ∈ I → p = 0 := by
  dsimp only
  classical
  let L := LieAlgebra.Symplectic.sp (Fin n) K
  let U := UniversalEnvelopingAlgebra K L
  let V := Coord K (Index n)
  letI : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  let r := UniversalEnvelopingAlgebra.lift K (rightEnd (K := K) (n := n))
  intro p hp
  apply vanishes_natCone (fun i => (n : K) - i.val) p
  intro m
  let F : V := highest m
  let ev : V →ₐ[K] K := aeval (fun ij : Index n × Index n => (1 : Matrix (Index n) (Index n) K) ij.1 ij.2)
  let weight₀ (i : Fin n) : K := ∑ k, if i ≤ k then (m k : K) else 0
  let weight (i : Fin n) : K := weight₀ i + ((n : K) - i.val)
  have rι (x : L) (f : V) : r (UniversalEnvelopingAlgebra.ι K x) f = right x.val f := by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have highPos (x : L)
      (hx₁ : ∀ i j : Fin n, j ≤ i → x.val (.inl i) (.inl j) = 0)
      (hx₂ : ∀ i j : Fin n, x.val (.inr i) (.inl j) = 0) :
      right x.val F = 0 := by
    change right x.val (∏ k, (minor k).det ^ m k) = 0
    rw [derivation_prod_pow_eigen (right x.val) (fun k => (minor k).det) (fun _ => 0) m]
    · simp
    · intro k
      rw [right_minor x.val (fun i j h => hx₁ i j h.le) hx₂]
      simp [hx₁]
  have highNeg (x : L)
      (hx₁ : ∀ i j : Fin n, i ≤ j → x.val (.inl i) (.inl j) = 0)
      (hx₂ : ∀ i j : Fin n, x.val (.inl i) (.inr j) = 0) :
      left x.val F = 0 := by
    change left x.val (∏ k, (minor k).det ^ m k) = 0
    rw [derivation_prod_pow_eigen (left x.val) (fun k => (minor k).det) (fun _ => 0) m]
    · simp
    · intro k
      rw [left_minor x.val (fun i j h => hx₁ i j h.le) hx₂]
      simp [hx₁]
  have eigenCartan (i : Fin n) : right (h i).val F = C (weight₀ i) * F := by
    change right (h i).val (∏ k, (minor k).det ^ m k) = _
    rw [derivation_prod_pow_eigen (right (h i).val) (fun k => (minor k).det)
      (fun k => C (if i ≤ k then 1 else 0 : K)) m]
    · congr 1
      change (∑ k, (m k : V) * C (if i ≤ k then 1 else 0 : K)) =
        C (∑ k, if i ≤ k then (m k : K) else 0)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    · intro k
      rw [right_minor (h i).val (fun a b hab => by simp [hh i, Matrix.diagonal_apply, hab.ne'])
        (fun a b => by simp [hh i, Matrix.diagonal_apply])]
      congr 1
      simp only [hh i, Matrix.diagonal_apply_eq, Sum.elim_inl]
      by_cases hik : i ≤ k
      · rw [if_pos hik, Finset.sum_eq_single (⟨i, hik⟩ : Prefix k)]
        · simp
        · intro j _ hj
          simp [show i ≠ j.val from fun hval => hj (Subtype.ext hval.symm)]
        · simp
      · rw [if_neg hik, map_zero]
        apply Finset.sum_eq_zero
        intro j _
        simp [show i ≠ j.val from fun hval => hik (hval ▸ j.property)]
  have eigenX (i : Fin n) : r (e (X i)) F = weight i • F := by
    rw [he, map_add, AlgHom.commutes]
    change r (UniversalEnvelopingAlgebra.ι K (h i)) F +
      (algebraMap K (Module.End K V) ((n : K) - i.val)) F = _
    rw [rι, eigenCartan, Algebra.algebraMap_eq_smul_one]
    change C (weight₀ i) * F + ((n : K) - i.val) • F = weight i • F
    rw [← algebraMap_eq, ← Algebra.smul_def, ← add_smul]
  have eigen (q : MvPolynomial (Fin n) K) : r (e q) F = eval weight q • F := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      simp
    | add q t hq ht =>
      simp [map_add, hq, ht, add_smul]
    | mul_X q i hq =>
      simp [map_mul, Module.End.mul_apply, eigenX, map_smul, hq, smul_smul, mul_comm]
  let test : U →ₗ[K] K := ev.toLinearMap.comp ((LinearMap.applyₗ (R := K) (M := V) (M₂ := V) F).comp r.toLinearMap)
  have ht : test (e p) = 0 := by
    exact Submodule.span_induction (p := fun u _ => test u = 0) (by
      rintro _ (⟨x, u, hx, rfl⟩ | ⟨x, u, hx, rfl⟩)
      · change ev (r (UniversalEnvelopingAlgebra.ι K x * u) F) = 0
        rw [map_mul, Module.End.mul_apply, rι]
        rw [show ev (right x.val (r u F)) = ev (left x.val (r u F)) from
          (eval_left_eq_right x.val (r u F)).symm]
        have hcomm := (left_commutes_lift x.val u).eq
        have hswap := congrArg (fun t : Module.End K V => t F) hcomm
        change left x.val (r u F) = r u (left x.val F) at hswap
        rw [hswap, highNeg x hx.1 hx.2, map_zero, map_zero]
      · change ev (r (u * UniversalEnvelopingAlgebra.ι K x) F) = 0
        rw [map_mul, Module.End.mul_apply, rι, highPos x hx.1 hx.2, map_zero, map_zero])
      (map_zero test) (by intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero])
      (by intro c u _ hu; rw [map_smul, hu, smul_zero]) hp
  change ev (r (e p) F) = 0 at ht
  rw [eigen, map_smul, show ev F = 1 from highest_eval m, smul_eq_mul, mul_one] at ht
  exact ht

end TypeCCartanSeparation

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1.H1 := by
  intro K _ _ _ n hn
  dsimp only
  intro e he
  choose h hh using he
  exact TypeCCartanSeparation.separation h (fun i => (hh i).1) e (fun i => (hh i).2)
