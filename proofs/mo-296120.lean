import OMAStatements.S_mo_296120
import Mathlib
-- Credit: @pankajarm
-- Disproof: on a trivial rank-4 bundle over R^7 with two explicit affine connections,
-- the degree-7 coefficient of the ordinary transgression is 1/72 while the super
-- transgression integrand vanishes identically (its block curvature matrix is nilpotent).

open Bundle Matrix OMA.S_mo_296120
open scoped Manifold ContDiff Matrix.Norms.Elementwise

universe u v w z

namespace X208W5


noncomputable instance ulNF : NormedField (ULift.{u} ℝ) :=
  { ULift.field, ULift.normedCommRing with
    norm_mul := fun a b => by
      show ‖(a * b).down‖ = ‖a.down‖ * ‖b.down‖
      exact norm_mul a.down b.down }

noncomputable instance ulDNF : DenselyNormedField (ULift.{u} ℝ) :=
  { ulNF with
    lt_norm_lt := fun r₁ r₂ h0 h => by
      obtain ⟨x, hx⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) r₁ r₂ h0 h
      exact ⟨ULift.up x, hx⟩ }

instance ulStar : StarRing (ULift.{u} ℝ) where
  star := id
  star_involutive := fun _ => rfl
  star_mul := fun a b => mul_comm a b
  star_add := fun _ _ => rfl

noncomputable instance ulRC : RCLike (ULift.{u} ℝ) where
  re := ⟨⟨ULift.down, rfl⟩, fun _ _ => rfl⟩
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax := fun z => by
    ext; simp [Algebra.algebraMap_eq_smul_one]
  ofReal_re_ax := fun r => by simp [Algebra.algebraMap_eq_smul_one]
  ofReal_im_ax := fun r => rfl
  mul_re_ax := fun z w => by simp
  mul_im_ax := fun z w => by simp
  conj_re_ax := fun z => rfl
  conj_im_ax := fun z => by simp
  conj_I_ax := by ext; simp
  norm_sq_eq_def_ax := fun z => by
    simp
    show ‖z.down‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, sq]
  mul_im_I_ax := fun z => by simp
  le_iff_re_im := fun {z w} => by simp


section bun
variable (K : Type*) [NontriviallyNormedField K] (B : Type v) [TopologicalSpace B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace K F]
  {G : Type w} [TopologicalSpace G] [AddCommGroup G] [Module K G] (L : G ≃L[K] F)

abbrev LE (_ : G ≃L[K] F) : B → Type w := fun _ => G

instance leTop : TopologicalSpace (TotalSpace F (LE K B L)) :=
  TopologicalSpace.induced (fun p => ((p.proj, L p.2) : B × F)) inferInstance

def leHomeo : TotalSpace F (LE K B L) ≃ₜ B × F where
  toFun p := (p.proj, L p.2)
  invFun q := ⟨q.1, L.symm q.2⟩
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    have : (fun p : TotalSpace F (LE K B L) => ((p.proj, L p.2) : B × F)) ∘
      (fun q : B × F => (⟨q.1, L.symm q.2⟩ : TotalSpace F (LE K B L))) = id := by
      funext q; simp
    rw [this]; exact continuous_id

def leTriv : Trivialization F (π F (LE K B L)) where
  toOpenPartialHomeomorph := (leHomeo K B L).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

instance leFB : FiberBundle F (LE K B L) where
  trivializationAtlas' := {leTriv K B L}
  trivializationAt' _ := leTriv K B L
  mem_baseSet_trivializationAt' := Set.mem_univ
  trivialization_mem_atlas' _ := Set.mem_singleton _
  totalSpaceMk_isInducing' b := by
    rw [← (leHomeo K B L).isInducing.of_comp_iff]
    have : (leHomeo K B L) ∘ (TotalSpace.mk b : LE K B L b → _) = (fun x => (b, x)) ∘ L := rfl
    rw [this]
    exact (Topology.isInducing_const_prod.2 .id).comp L.toHomeomorph.isInducing

instance leLin : (leTriv K B L).IsLinear K where
  linear _ _ := ⟨fun x y => by simp [leTriv, leHomeo], fun c x => by simp [leTriv, leHomeo]⟩

theorem le_coordChange (b : B) :
    (leTriv K B L).coordChangeL K (leTriv K B L) b = ContinuousLinearEquiv.refl K F := by
  ext v
  rw [Trivialization.coordChangeL_apply']
  · simp [leTriv, leHomeo]
  · exact ⟨Set.mem_univ _, Set.mem_univ _⟩

theorem le_eq (e : Trivialization F (π F (LE K B L))) [i : MemTrivializationAtlas e] :
    e = leTriv K B L := i.out

instance leVB : VectorBundle K F (LE K B L) where
  trivialization_linear' e he := by
    rw [le_eq K B L e]
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain rfl := le_eq K B L e
    obtain rfl := le_eq K B L e'
    simp only [le_coordChange]
    exact continuous_const.continuousOn

end bun



section core
variable {K : Type*} [RCLike K]


lemma emb_id (f : Fin 7 ↪o Fin 7) (i : Fin 7) : f i = i := by
  have hs : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
  have h1 : Set.range (f : Fin 7 → Fin 7) = Set.range id := by
    rw [hs.range_eq, Set.range_id]
  have := (StrictMono.range_inj f.strictMono strictMono_id).mp h1
  exact congrFun this i

lemma kappa : coefficient (K := K) (Finset.univ : Finset (Fin 7))
    (dx 0 * dx 1 * dx 2 * dx 3 * dx 4 * dx 5 * dx 6) = 1 := by
  have hc : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  have h := ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun K (Fin 7)) hc
  unfold coefficient
  rw [show (dx 0 * dx 1 * dx 2 * dx 3 * dx 4 * dx 5 * dx 6 : Forms 7 K) =
    (Pi.basisFun K (Fin 7)).ExteriorAlgebra Finset.univ from ?_]
  · simp
  rw [h]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, dx, mul_assoc, emb_id, Matrix.vecTail]


noncomputable def affC (C : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) : ConnectionMatrix 7 4 K :=
  fun x j => C j + ∑ k, x k • D k j

lemma affC_entry (C : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) (j : Fin 7) (a b : Fin 4) :
    (fun x => affC C D x j a b) = fun x => C j a b +
      (∑ k, (ContinuousLinearMap.proj k : Coordinates 7 →L[ℝ] ℝ).smulRight (D k j a b)) x := by
  funext x
  simp [affC, Matrix.sum_apply]

lemma fderiv_affC (C : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) (j : Fin 7) (a b : Fin 4)
    (y v : Coordinates 7) :
    fderiv ℝ (fun x => affC C D x j a b) y v = ∑ k, v k • D k j a b := by
  rw [affC_entry, fderiv_const_add, ContinuousLinearMap.fderiv]
  simp

lemma affC_contDiff (C : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) (j : Fin 7) :
    ContDiff ℝ ∞ (fun y => affC C D y j) := by
  unfold affC
  apply contDiff_const.add
  apply ContDiff.sum
  intro k _
  exact (contDiff_apply ℝ ℝ k).smul contDiff_const

lemma curv_affC (C : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) :
    curvature (affC C D) 0 = Matrix.of (fun a b => ∑ i, ∑ j, D i j a b • (dx i * dx j)) +
      oneForm (affC C D) 0 * oneForm (affC C D) 0 := by
  unfold curvature
  congr 1
  ext a b
  simp only [Matrix.of_apply, fderiv_affC, evec, Pi.basisFun_apply]
  simp [Pi.single_apply]

lemma oneForm_affC (C : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) :
    oneForm (affC C D) 0 = fun a b => ∑ i, C i a b • dx i := by
  ext a b
  simp [oneForm, affC]

lemma affC_comb (C₁ C₂ : Fin 7 → Matrix (Fin 4) (Fin 4) K)
    (D₁ D₂ : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) (s : ℝ) :
    (fun x => (1 - s) • affC C₁ D₁ x + s • affC C₂ D₂ x) =
      affC ((1 - s) • C₁ + s • C₂) ((1 - s) • D₁ + s • D₂) := by
  funext x j
  simp only [affC, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib]
  simp only [smul_comm (x _) (1 - s), smul_comm (x _) s]
  abel


noncomputable def C1 : Fin 7 → Matrix (Fin 4) (Fin 4) K := fun i => if i = 0 then single 0 1 1 else 0
noncomputable def C2 : Fin 7 → Matrix (Fin 4) (Fin 4) K := 0
noncomputable def D1 : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K := fun i j =>
  if i = 1 ∧ j = 2 then single 1 2 1 else if i = 5 ∧ j = 6 then single 3 0 1 else 0
noncomputable def D2 : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K := fun i j =>
  if i = 3 ∧ j = 4 then single 2 3 1 else 0

lemma oneForm_comb (c d : ℝ) (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K) :
    oneForm (affC (c • C1 + d • C2) D) 0 = single 0 1 ((c : K) • dx 0) := by
  rw [oneForm_affC]
  ext a b
  simp [C1, C2, Fin.sum_univ_succ, single_apply, RCLike.real_smul_eq_coe_mul]

lemma dpart_comb (c d : ℝ) :
    Matrix.of (fun a b => ∑ i, ∑ j, ((c • D1 + d • D2 : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) K)) i j a b • (dx i * dx j)) =
      single 1 2 ((c : K) • (dx 1 * dx 2 : Forms 7 K)) + single 3 0 ((c : K) • (dx 5 * dx 6 : Forms 7 K)) +
        single 2 3 ((d : K) • (dx 3 * dx 4 : Forms 7 K)) := by
  ext a b
  simp [D1, D2, Fin.sum_univ_succ, single_apply, RCLike.real_smul_eq_coe_mul]
  abel


section walk
variable (x y z : Forms 7 K)

lemma w1 (p : Forms 7 K) : (single 0 1 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) =
    single 0 2 (p * x) := by
  simp [mul_add]
lemma w2 (p : Forms 7 K) : (single 0 2 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) =
    single 0 3 (p * y) := by
  simp [mul_add]
lemma w3 (p : Forms 7 K) : (single 0 3 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) =
    single 0 0 (p * z) := by
  simp [mul_add]
lemma w4 (p : Forms 7 K) : (single 0 0 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) =
    0 := by
  simp [mul_add]

lemma walk_pow (p : Forms 7 K) (k : ℕ) :
    (single 0 1 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) ^ (k + 4) = 0 := by
  induction k with
  | zero =>
    simp only [pow_succ, ← mul_assoc, pow_zero, mul_one, w1, w2, w3, w4]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, zero_mul]

lemma trace_walk_gen (P F : MatrixForms 7 4 K) (q : Forms 7 K) (h0 : Matrix.trace P = 0)
    (h1 : Matrix.trace (P * F ^ 1) = 0) (h2 : Matrix.trace (P * F ^ 2) = 0)
    (h3 : Matrix.trace (P * F ^ 3) = q)
    (h4 : P * F ^ 4 = 0) (h5 : P * F ^ 5 = 0) (h6 : P * F ^ 6 = 0) (h7 : P * F ^ 7 = 0) :
    Matrix.trace (P * expNeg (K := K) 7 F) = -((6 : K)⁻¹ • q) := by
  have hneg : ∀ j : ℕ, (-F) ^ j = ((-1 : K) ^ j) • F ^ j := by
    intro j; rw [← smul_pow, neg_one_smul]
  simp only [expNeg, hneg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [mul_add, mul_smul_comm, h4, h5, h6, h7, smul_zero, add_zero, Matrix.trace_add,
    Matrix.trace_smul, pow_zero, mul_one, h0, h1, h2, h3]
  simp only [smul_zero, zero_add, smul_smul]
  rw [← neg_smul]
  congr 1
  norm_num [Nat.factorial]

lemma trace_walk (p : Forms 7 K) :
    Matrix.trace ((single 0 1 p : MatrixForms 7 4 K) *
      expNeg (K := K) 7 (single 1 2 x + single 3 0 z + single 2 3 y)) = -((6 : K)⁻¹ • (p * x * y * z)) := by
  have e1 : (single 0 1 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) ^ 1 =
      single 0 2 (p * x) := by rw [pow_one, w1]
  have e2 : (single 0 1 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) ^ 2 =
      single 0 3 (p * x * y) := by rw [pow_succ, ← mul_assoc, e1, w2]
  have e3 : (single 0 1 p : MatrixForms 7 4 K) * (single 1 2 x + single 3 0 z + single 2 3 y) ^ 3 =
      single 0 0 (p * x * y * z) := by rw [pow_succ, ← mul_assoc, e2, w3]
  apply trace_walk_gen
  · exact Matrix.trace_single_eq_of_ne _ _ _ (by decide)
  · rw [e1]; exact Matrix.trace_single_eq_of_ne _ _ _ (by decide)
  · rw [e2]; exact Matrix.trace_single_eq_of_ne _ _ _ (by decide)
  · rw [e3]; exact Matrix.trace_single_eq_same _ _
  · exact walk_pow x y z p 0
  · exact walk_pow x y z p 1
  · exact walk_pow x y z p 2
  · exact walk_pow x y z p 3
end walk


noncomputable def A1 : ConnectionMatrix 7 4 K := affC C1 D1
noncomputable def A2 : ConnectionMatrix 7 4 K := affC C2 D2

lemma oneForm_A1 : oneForm (A1 (K := K)) 0 = single 0 1 (dx 0) := by
  rw [A1, oneForm_affC]
  ext a b
  simp [C1, Fin.sum_univ_succ, single_apply]

lemma oneForm_A2 : oneForm (A2 (K := K)) 0 = 0 := by
  rw [A2, oneForm_affC]
  ext a b
  simp [C2]

lemma curv_s (s : ℝ) : curvature (fun x => (1 - s) • A1 (K := K) x + s • A2 x) 0 =
    single 1 2 (((1 - s : ℝ) : K) • (dx 1 * dx 2 : Forms 7 K)) +
      single 3 0 (((1 - s : ℝ) : K) • (dx 5 * dx 6 : Forms 7 K)) +
        single 2 3 (((s : ℝ) : K) • (dx 3 * dx 4 : Forms 7 K)) := by
  rw [A1, A2, affC_comb, curv_affC, oneForm_comb, dpart_comb]
  simp

lemma coeff_smul (S : Finset (Fin 7)) (c : K) (w : Forms 7 K) :
    coefficient S (c • w) = c * coefficient S w := by
  simp [coefficient]

lemma coeff_neg (S : Finset (Fin 7)) (w : Forms 7 K) :
    coefficient S (-w) = -coefficient S w := by
  simp [coefficient]

lemma ord_integrand (s : ℝ) :
    coefficient Finset.univ (Matrix.trace ((oneForm (A2 (K := K)) 0 - oneForm A1 0) *
      expNeg (K := K) 7 (curvature (fun x => (1 - s) • A1 (K := K) x + s • A2 x) 0))) =
      (((1 - s) ^ 2 * s / 6 : ℝ) : K) := by
  rw [curv_s, oneForm_A1, oneForm_A2, zero_sub, neg_mul, Matrix.trace_neg, trace_walk]
  simp only [neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, coeff_smul]
  rw [show (dx 0 * (dx 1 * dx 2) * (dx 3 * dx 4) * (dx 5 * dx 6) : Forms 7 K) =
    dx 0 * dx 1 * dx 2 * dx 3 * dx 4 * dx 5 * dx 6 by simp only [mul_assoc], kappa]
  push_cast
  ring


lemma ordinary_val : ordinaryTransgression (A1 (K := K)) A2 0 Finset.univ = ((1 / 72 : ℝ) : K) := by
  unfold ordinaryTransgression
  simp only [ord_integrand]
  rw [RCLike.intervalIntegral_ofReal]
  congr 1
  have : (fun s : ℝ => (1 - s) ^ 2 * s / 6) = fun s => s / 6 - 2 * s ^ 2 / 6 + s ^ 3 / 6 := by
    funext s; ring
  rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

section super
variable (x z y g : Forms 7 K)

lemma Qsq : (!![single 1 2 x + single 3 0 z, single 0 1 g; single 0 1 g, single 2 3 y] :
    Matrix (Fin 2) (Fin 2) (MatrixForms 7 4 K)) ^ 2 =
      !![0, single 3 1 (z * g); single 0 2 (g * x), 0] := by
  rw [sq]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul]

lemma Qcube (k : ℕ) : (!![single 1 2 x + single 3 0 z, single 0 1 g; single 0 1 g, single 2 3 y] :
    Matrix (Fin 2) (Fin 2) (MatrixForms 7 4 K)) ^ (k + 3) = 0 := by
  induction k with
  | zero =>
    rw [pow_succ, Qsq]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul]
  | succ k ih => rw [pow_succ, ih, zero_mul]


lemma trace_off (Q : Matrix (Fin 2) (Fin 2) (MatrixForms 7 4 K))
    (h1 : Matrix.trace (Q 0 1) = 0) (h1' : Matrix.trace (Q 1 0) = 0)
    (h2 : Matrix.trace ((Q ^ 2) 0 1) = 0) (h2' : Matrix.trace ((Q ^ 2) 1 0) = 0)
    (h3 : ∀ k, Q ^ (k + 3) = 0) :
    Matrix.trace ((expNeg (K := K) 7 Q) 0 1 + (expNeg (K := K) 7 Q) 1 0) = 0 := by
  have hneg : ∀ j : ℕ, (-Q) ^ j = ((-1 : K) ^ j) • Q ^ j := by
    intro j; rw [← smul_pow, neg_one_smul]
  have e3 := h3 0
  have e4 := h3 1
  have e5 := h3 2
  have e6 := h3 3
  have e7 := h3 4
  simp only [zero_add, Nat.reduceAdd] at e3 e4 e5 e6 e7
  simp only [expNeg, hneg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e3, e4, e5, e6, e7,
    smul_zero, add_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul,
    pow_one, pow_zero, h1, h1', h2, h2']
  simp

end super


lemma curv_A1 : curvature (A1 (K := K)) 0 =
    single 1 2 (dx 1 * dx 2 : Forms 7 K) + single 3 0 (dx 5 * dx 6 : Forms 7 K) + single 2 3 0 := by
  have h := curv_s (K := K) 0
  have e : (fun x => (1 - (0:ℝ)) • A1 (K := K) x + (0:ℝ) • A2 x) = A1 := by funext x; simp
  rw [e] at h
  rw [h]; simp

lemma curv_A2 : curvature (A2 (K := K)) 0 = single 2 3 (dx 3 * dx 4 : Forms 7 K) := by
  have h := curv_s (K := K) 1
  have e : (fun x => (1 - (1:ℝ)) • A1 (K := K) x + (1:ℝ) • A2 x) = A2 := by funext x; simp
  rw [e] at h
  rw [h]; simp

lemma super_val : superTransgression (A1 (K := K)) A2 0 Finset.univ = 0 := by
  unfold superTransgression
  have : ∀ t : ℝ, (let B := (RCLike.ofReal (K := K) (Real.sqrt t)) • (oneForm A1 0 - oneForm A2 0)
    let Q : Matrix (Fin 2) (Fin 2) (MatrixForms 7 4 K) :=
      !![curvature A1 0, B; B, curvature A2 0]
    let e := expNeg (K := K) 7 Q
    (Real.exp (-t) / (2 * Real.sqrt t)) •
      coefficient Finset.univ (Matrix.trace (e 0 1 + e 1 0))) = 0 := by
    intro t
    simp only []
    rw [oneForm_A1, oneForm_A2, sub_zero, smul_single, curv_A1, curv_A2, single_zero, add_zero]
    rw [trace_off]
    · simp [coefficient]
    · simp [Matrix.trace_single_eq_of_ne]
    · simp [Matrix.trace_single_eq_of_ne]
    · rw [Qsq]; simp [Matrix.trace_single_eq_of_ne]
    · rw [Qsq]; simp [Matrix.trace_single_eq_of_ne]
    · exact Qcube _ _ _ _
  simp only [this]
  simp


end core

noncomputable def ulChart : OpenPartialHomeomorph (ULift.{v} (Coordinates 7)) (Coordinates 7) :=
  Homeomorph.ulift.toOpenPartialHomeomorph

lemma ulChart_source : (ulChart.{v}).source = Set.univ := rfl

noncomputable instance ulCS : ChartedSpace (Coordinates 7) (ULift.{v} (Coordinates 7)) :=
  ulChart.singletonChartedSpace ulChart_source

instance ulMan : IsManifold 𝓘(ℝ, Coordinates 7) ∞ (ULift.{v} (Coordinates 7)) := by
  have : HasGroupoid (ULift.{v} (Coordinates 7)) (contDiffGroupoid ∞ 𝓘(ℝ, Coordinates 7)) :=
    ulChart.singleton_hasGroupoid ulChart_source _
  exact IsManifold.mk' _ _ _

noncomputable instance ulModR : Module (ULift.{u} ℝ) ℝ :=
  Module.compHom ℝ (ULift.ringEquiv.{0, u} (R := ℝ)).toRingHom

noncomputable def e1 : ULift.{w} ℝ ≃L[ULift.{u} ℝ] ULift.{u} ℝ :=
  { toFun := fun x => ULift.up x.down
    invFun := fun y => ULift.up y.down
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_uliftUp.comp continuous_uliftDown
    continuous_invFun := continuous_uliftUp.comp continuous_uliftDown }

noncomputable def Geq : (Fin 4 → ULift.{w} ℝ) ≃L[ULift.{u} ℝ] (Fin 4 → ULift.{u} ℝ) :=
  ContinuousLinearEquiv.piCongrRight (fun _ => e1.{u, w})

noncomputable def bchart : BundleChart 7 4 (ULift.{u} ℝ) (ULift.{v} (Coordinates 7))
    (LE (ULift.{u} ℝ) (ULift.{v} (Coordinates 7)) Geq.{u, w}) where
  base := ulChart
  base_mem := Set.mem_singleton _
  frame := leTriv _ _ Geq
  frame_mem := ⟨Set.mem_singleton _⟩

lemma bchart_dom : (bchart.{u, v, w}).domain = Set.univ := by
  simp [BundleChart.domain, bchart, ulChart, leTriv]

lemma bchart_frameChange : (bchart.{u, v, w}).frameChange bchart = fun _ => 1 := by
  funext y
  unfold BundleChart.frameChange
  erw [le_coordChange]
  simp only [LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_id


lemma A_smooth (C : Fin 7 → Matrix (Fin 4) (Fin 4) (ULift.{u} ℝ))
    (D : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) (ULift.{u} ℝ)) (j : Fin 7) :
    ContDiff ℝ ∞ (fun y => affC C D y j) := affC_contDiff C D j

noncomputable def mkConn (A : ConnectionMatrix 7 4 (ULift.{u} ℝ))
    (hA : ∀ j, ContDiff ℝ ∞ (fun y => A y j)) :
    Connection (fun _ : PUnit.{z+1} => bchart.{u, v, w}) where
  matrix _ := A
  smooth _ j := (hA j).contDiffOn
  compatible i j y hy hy' v := by
    simp only []
    rw [bchart_frameChange]
    have hc : ((bchart.{u, v, w}).base ∘ (bchart.{u, v, w}).base.symm) = id := rfl
    simp [hc]
    rfl

theorem helper : ¬ (type_of% @OMA.S_mo_296120.main.{u, v, w, z}) := by
  intro h
  have key := h (K := ULift.{u} ℝ) (ULift.{v} (Coordinates 7))
    (LE (ULift.{u} ℝ) (ULift.{v} (Coordinates 7)) Geq.{u, w})
    (fun _ : PUnit.{z+1} => bchart) (fun x => ⟨PUnit.unit, Set.mem_univ _, Set.mem_univ _⟩)
    (fun i j => by rw [bchart_frameChange]; exact contDiffOn_const)
    (mkConn (A1 (K := ULift.{u} ℝ)) (A_smooth C1 D1)) (mkConn A2 (A_smooth C2 D2)) ?_
    PUnit.unit 0 (by rw [bchart_dom]; trivial) Finset.univ
  · have e1' : ordinaryTransgression (A1 (K := ULift.{u} ℝ)) A2 0 Finset.univ = ((1 / 72 : ℝ) : ULift.{u} ℝ) :=
      ordinary_val
    have e2' : superTransgression (A1 (K := ULift.{u} ℝ)) A2 0 Finset.univ = 0 := super_val
    change ordinaryTransgression (A1 (K := ULift.{u} ℝ)) A2 0 Finset.univ =
      superTransgression (A1 (K := ULift.{u} ℝ)) A2 0 Finset.univ at key
    rw [e1', e2'] at key
    norm_num at key
  · refine ⟨PUnit.unit, 0, by rw [bchart_dom]; trivial, ?_⟩
    intro hEq
    have := congrFun (congrFun (congrFun hEq 0) 0) 1
    simp [mkConn, A1, A2, affC, C1, C2] at this

end X208W5

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296120.main) := X208W5.helper
