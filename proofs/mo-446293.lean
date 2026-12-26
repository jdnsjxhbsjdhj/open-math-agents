import OMAStatements.S_mo_446293
import Mathlib

open Matrix OMA.S_mo_446293

namespace OMA_Helpers

variable {K W V : Type} [Field K] [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

def cyc {n : ℕ} (L : Fin (n + 1) → Matrix W W K) : K :=
  ∑ g : Fin (n + 1) → W, ∏ j, L j (g (j + 1)) (g j)

lemma path (n : ℕ) : ∀ (A : Fin n → Matrix W W K) (f : W → W → K),
    ∑ g : Fin (n + 1) → W, (∏ j : Fin n, A j (g j.castSucc) (g j.succ)) * f (g 0) (g (Fin.last n))
      = ∑ a, ∑ b, (List.ofFn A).prod a b * f a b := by
  induction n with
  | zero =>
    intro A f
    rw [← (Equiv.funUnique (Fin 1) W).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ n ih =>
    intro A f
    rw [← (Fin.consEquiv (fun _ => W)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := ih (fun j => A j.succ) (fun a b => A 0 x a * f x b)
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (this.trans ?_)
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
        ← Fin.succ_castSucc, ← Fin.succ_last]
      ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring

lemma cyc_eq {n : ℕ} (L : Fin (n + 1) → Matrix W W K) :
    cyc L = trace (List.ofFn (fun j => (L j)ᵀ)).prod := by
  have := path n (fun j => (L j.castSucc)ᵀ) (fun a b => L (Fin.last n) a b)
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp only [trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp [Fin.coeSucc_eq_succ, Fin.last_add_one]

lemma cyc_perm {n : ℕ} (L : Fin (n + 1) → Matrix W W K)
    (h : ∀ i j, i ≠ j → L i * L j = L j * L i) (π : Equiv.Perm (Fin (n + 1))) :
    cyc (L ∘ π) = cyc L := by
  rw [cyc_eq, cyc_eq]
  congr 1
  refine List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm π (fun j => (L j)ᵀ)) ?_
  rw [List.pairwise_ofFn]
  intro i j hij
  change (L (π i))ᵀ * (L (π j))ᵀ = (L (π j))ᵀ * (L (π i))ᵀ
  rw [← transpose_mul, ← transpose_mul, h _ _ (fun e => hij.ne (π.injective e))]

lemma prod_conj {M : Type} [Monoid M] (u : Mˣ) (n : ℕ) : ∀ f : Fin n → M,
    (List.ofFn (fun j => (u : M) * f j * (↑u⁻¹ : M))).prod = u * (List.ofFn f).prod * (↑u⁻¹ : M) := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih (fun j => f j.succ)]
    simp [mul_assoc]

lemma cyc_conj {n : ℕ} (L M : Fin (n + 1) → Matrix W W K) (A : Matrix W W K) (hA : IsUnit A)
    (h : ∀ j, A * L j = M j * A) : cyc L = cyc M := by
  rw [cyc_eq, cyc_eq]
  have hA' : IsUnit Aᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hA
  obtain ⟨u, hu⟩ := hA'
  have e : (fun j => (L j)ᵀ) = fun j => (u : Matrix W W K) * (M j)ᵀ * (↑u⁻¹ : Matrix W W K) := by
    funext j
    have := congrArg transpose (h j)
    rw [transpose_mul, transpose_mul, ← hu] at this
    rw [← this, Units.mul_inv_cancel_right]
  rw [e, prod_conj, Matrix.trace_units_conj]

def T (R : K → Matrix (V × V) (V × V) K) {n : ℕ} (w : Fin (n + 1) → K) (z : K) :
    Matrix (Fin (n + 1) → V) (Fin (n + 1) → V) K :=
  fun s t => ∑ h : Fin (n + 1) → V, ∏ j, R (z / w j) (h (j + 1), s j) (h j, t j)

lemma torus_eq (R : K → Matrix (V × V) (V × V) K) {m n : ℕ} (z : Fin (m + 1) → K)
    (w : Fin (n + 1) → K) : torus R z w = cyc (fun i => T R w (z i)) := by
  unfold torus cyc T
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

def blk (X : Matrix (V × V × V) (V × V × V) K) (a b : V) : Matrix (V × V) (V × V) K :=
  fun s t => X (s.1, s.2, a) (t.1, t.2, b)

lemma TT (R : K → Matrix (V × V) (V × V) K) {n : ℕ} (w : Fin (n + 1) → K) (z z' : K)
    (s t : Fin (n + 1) → V) : (T R w z * T R w z') s t =
      cyc (fun j => blk (r13 (R (z / w j)) * r23 (R (z' / w j))) (s j) (t j)) := by
  unfold cyc
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => V) (fun _ => V)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, T, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp only [← Finset.prod_mul_distrib]
  have : ∀ j, blk (r13 (R (z / w j)) * r23 (R (z' / w j))) (s j) (t j) (h (j + 1), h' (j + 1)) (h j, h' j)
      = ∑ u, R (z / w j) (h (j + 1), s j) (h j, u) * R (z' / w j) (h' (j + 1), u) (h' j, t j) := by
    intro j
    simp [blk, Matrix.mul_apply, r13, r23, Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, this]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma TT' (R : K → Matrix (V × V) (V × V) K) {n : ℕ} (w : Fin (n + 1) → K) (z z' : K)
    (s t : Fin (n + 1) → V) : (T R w z' * T R w z) s t =
      cyc (fun j => blk (r23 (R (z' / w j)) * r13 (R (z / w j))) (s j) (t j)) := by
  unfold cyc
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => V) (fun _ => V)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, T, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [← Finset.prod_mul_distrib]
  have : ∀ j, blk (r23 (R (z' / w j)) * r13 (R (z / w j))) (s j) (t j) (h (j + 1), h' (j + 1)) (h j, h' j)
      = ∑ u, R (z' / w j) (h' (j + 1), s j) (h' j, u) * R (z / w j) (h (j + 1), u) (h j, t j) := by
    intro j
    simp [blk, Matrix.mul_apply, r13, r23, Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, this]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma blk_l (A : Matrix (V × V) (V × V) K) (X : Matrix (V × V × V) (V × V × V) K) (a b : V) :
    blk (r12 A * X) a b = A * blk X a b := by
  ext s t
  simp [blk, Matrix.mul_apply, r12, Fintype.sum_prod_type]

lemma blk_r (A : Matrix (V × V) (V × V) K) (X : Matrix (V × V × V) (V × V × V) K) (a b : V) :
    blk (X * r12 A) a b = blk X a b * A := by
  ext s t
  simp [blk, Matrix.mul_apply, r12, Fintype.sum_prod_type]

lemma T_comm (R : K → Matrix (V × V) (V × V) K) (hR : YangBaxter R) {n : ℕ} (w : Fin (n + 1) → K)
    (hw : ∀ j, w j ≠ 0) (z z' : K) (hz : z ≠ 0) (hz' : z' ≠ 0) (hu : IsUnit (R (z / z'))) :
    T R w z * T R w z' = T R w z' * T R w z := by
  ext s t
  rw [TT, TT']
  refine cyc_conj _ _ _ hu fun j => ?_
  have := hR (z / z') (z' / w j) (div_ne_zero hz hz') (div_ne_zero hz' (hw j))
  rw [div_mul_div_cancel₀ hz', Matrix.mul_assoc] at this
  rw [← blk_l, ← blk_r, this]

lemma perm_z (R : K → Matrix (V × V) (V × V) K) (hR : YangBaxter R) {m n : ℕ}
    (z : Fin (m + 1) → K) (w : Fin (n + 1) → K) (hz : ∀ i, z i ≠ 0) (hw : ∀ j, w j ≠ 0)
    (hu : ∀ i i', i ≠ i' → IsUnit (R (z i / z i'))) (π : Equiv.Perm (Fin (m + 1))) :
    torus R (z ∘ π) w = torus R z w := by
  rw [torus_eq, torus_eq]
  exact cyc_perm (fun i => T R w (z i))
    (fun i j hij => T_comm R hR w hw _ _ (hz i) (hz j) (hu i j hij)) π

def flip (R : K → Matrix (V × V) (V × V) K) : K → Matrix (V × V) (V × V) K :=
  fun x => (R x⁻¹).submatrix Prod.swap Prod.swap

lemma torus_flip (R : K → Matrix (V × V) (V × V) K) {m n : ℕ} (z : Fin (m + 1) → K)
    (w : Fin (n + 1) → K) : torus R z w = torus (flip R) w z := by
  unfold torus
  rw [Finset.sum_comm, ← (Equiv.piComm (fun (_ : Fin (n + 1)) (_ : Fin (m + 1)) => V)).sum_comp]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← (Equiv.piComm (fun (_ : Fin (n + 1)) (_ : Fin (m + 1)) => V)).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_comm]
  simp [flip, Equiv.piComm]

def rev : V × V × V ≃ V × V × V where
  toFun s := (s.2.2, s.2.1, s.1)
  invFun s := (s.2.2, s.2.1, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma flip_yb (R : K → Matrix (V × V) (V × V) K) (hR : YangBaxter R) : YangBaxter (flip R) := by
  intro z w hz hw
  have h := hR w⁻¹ z⁻¹ (inv_ne_zero hw) (inv_ne_zero hz)
  have e12 : ∀ x, r12 (flip R x) = (r23 (R x⁻¹)).submatrix rev rev := fun x => rfl
  have e13 : ∀ x, r13 (flip R x) = (r13 (R x⁻¹)).submatrix rev rev := fun x => rfl
  have e23 : ∀ x, r23 (flip R x) = (r12 (R x⁻¹)).submatrix rev rev := fun x => rfl
  rw [e12, e13, e23]
  simp only [Matrix.submatrix_mul_equiv]
  rw [_root_.mul_inv_rev, ← h]

lemma flip_unit (R : K → Matrix (V × V) (V × V) K) (x : K) (h : IsUnit (R x⁻¹)) :
    IsUnit (flip R x) := by
  have : flip R x = (R x⁻¹).submatrix (Equiv.prodComm V V) (Equiv.prodComm V V) := rfl
  rw [this, Matrix.isUnit_submatrix_equiv]
  exact h

lemma six_det (q z : K) : (six q z).det = (1 - q ^ 2 * z) ^ 3 * (q ^ 2 - z) := by
  rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm]
  have : (six q z).submatrix (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm =
     !![1 - q ^ 2 * z, 0, 0, 0; 0, q * (1 - z), 1 - q ^ 2, 0; 0, z * (1 - q ^ 2), q * (1 - z), 0;
        0, 0, 0, 1 - q ^ 2 * z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [six, finProdFinEquiv, Fin.divNat, Fin.modNat, Prod.ext_iff]
  rw [this]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

set_option maxHeartbeats 4000000 in
lemma six_yb (q : K) : YangBaxter (six q) := by
  intro z w _ _
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, r12, r13, r23, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [six, Fin.sum_univ_two] <;> ring

lemma sum_one (f : (Fin (0 + 1) → Fin (0 + 1) → V) → K) :
    ∑ h, f h = ∑ a : V, f (fun _ _ => a) :=
  Fintype.sum_equiv ((Equiv.funUnique (Fin 1) (Fin 1 → V)).trans (Equiv.funUnique (Fin 1) V)) _ _
    (fun h => congrArg f (by
      funext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      rfl))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_446293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ R hR m n z w hz hw huz huw π ρ
    rw [perm_z R hR z (w ∘ ρ) hz (fun j => hw _) huz π, torus_flip, torus_flip R z w]
    refine perm_z (flip R) (flip_yb R hR) w z hw hz (fun i j hij => flip_unit R _ ?_) ρ
    rw [inv_div]
    exact huw j i hij.symm
  · intro K _ q
    refine ⟨six_yb q, fun z => ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, six_det, isUnit_iff_ne_zero, mul_ne_zero_iff,
      pow_ne_zero_iff (by norm_num), sub_ne_zero, sub_ne_zero]
    exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
  · intro K _ q z w
    unfold torus
    simp only [sum_one]
    simp [six, Fin.sum_univ_two]
    ring
