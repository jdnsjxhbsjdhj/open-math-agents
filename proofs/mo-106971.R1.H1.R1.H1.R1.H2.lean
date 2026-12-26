import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

open OMA.S_mo_106971
open scoped Topology unitInterval Matrix

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H2

noncomputable section

abbrev S3 := {v : E // ∑ i : Fin 4, v i ^ 2 = 1}
abbrev SO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

def qone : E := fun i => if i = 0 then 1 else 0

def s0 : S3 := ⟨qone, by simp [qone]⟩

def qnormSq (v : E) : ℝ := ∑ i : Fin 4, v i ^ 2

lemma qnormSq_eq (v : E) : qnormSq v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [qnormSq, Fin.sum_univ_four]

def qmul (p q : E) : E :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

def qconj (p : E) : E := ![p 0, -p 1, -p 2, -p 3]

lemma qnormSq_qmul (p q : E) : qnormSq (qmul p q) = qnormSq p * qnormSq q := by
  simp [qnormSq_eq, qmul]
  ring

lemma qnormSq_qconj (p : E) : qnormSq (qconj p) = qnormSq p := by
  simp [qnormSq_eq, qconj]

lemma qmul_qone (p : E) : qmul p qone = p := by
  ext i
  fin_cases i <;> simp [qmul, qone]

lemma qone_qmul (p : E) : qmul qone p = p := by
  ext i
  fin_cases i <;> simp [qmul, qone]

lemma qconj_qone : qconj qone = qone := by
  ext i
  fin_cases i <;> simp [qconj, qone]

lemma qmul_qconj_self (p : E) (hp : qnormSq p = 1) : qmul p (qconj p) = qone := by
  rw [qnormSq_eq] at hp
  ext i
  fin_cases i <;> simp [qmul, qconj, qone] <;> linarith

lemma qconj_qmul_self (p : E) (hp : qnormSq p = 1) : qmul (qconj p) p = qone := by
  rw [qnormSq_eq] at hp
  ext i
  fin_cases i <;> simp [qmul, qconj, qone] <;> linarith

lemma continuous_qmul : Continuous (fun pq : E × E => qmul pq.1 pq.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [qmul] <;> fun_prop

lemma continuous_qconj : Continuous qconj := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [qconj] <;> fun_prop

def s3Mul (p q : S3) : S3 :=
  ⟨qmul p.val q.val, by
    change qnormSq (qmul p.val q.val) = 1
    rw [qnormSq_qmul]
    have hp : qnormSq p.val = 1 := p.property
    have hq : qnormSq q.val = 1 := q.property
    rw [hp, hq, one_mul]⟩

def pairMul (a b : S3 × S3) : S3 × S3 := (s3Mul a.1 b.1, s3Mul a.2 b.2)

lemma continuous_s3Mul : Continuous (fun pq : S3 × S3 => s3Mul pq.1 pq.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_qmul.comp (continuous_subtype_val.prodMap continuous_subtype_val)

lemma continuous_pairMul : Continuous (fun ab : (S3 × S3) × (S3 × S3) => pairMul ab.1 ab.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_s3Mul.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  · exact continuous_s3Mul.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

def phiMat (p q : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => qmul (qmul p (fun k => if k = j then 1 else 0)) (qconj q) i

lemma phiMat_mul (p₁ p₂ q₁ q₂ : E) :
    phiMat (qmul p₁ p₂) (qmul q₁ q₂) = phiMat p₁ q₁ * phiMat p₂ q₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiMat, Matrix.mul_apply, Fin.sum_univ_four, qmul, qconj] <;> ring

lemma phiMat_one : phiMat qone qone = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phiMat, qmul, qconj, qone]

lemma phiMat_transpose (p q : E) : (phiMat p q)ᵀ = phiMat (qconj p) (qconj q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phiMat, qmul, qconj] <;> ring

lemma phiMat_det_left (p : E) : (phiMat p qone).det = (qnormSq p) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp [phiMat, qmul, qconj, qone, qnormSq_eq, Fin.succAbove]
  ring

lemma phiMat_det_right (q : E) : (phiMat qone q).det = (qnormSq q) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp [phiMat, qmul, qconj, qone, qnormSq_eq, Fin.succAbove]
  ring

lemma phiMat_det (p q : E) : (phiMat p q).det = (qnormSq p) ^ 2 * (qnormSq q) ^ 2 := by
  have h : phiMat p q = phiMat p qone * phiMat qone q := by
    rw [← phiMat_mul, qmul_qone, qone_qmul]
  rw [h, Matrix.det_mul, phiMat_det_left, phiMat_det_right]

lemma phiMat_mem_SO4 (p q : S3) : phiMat p.val q.val ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  have hp : qnormSq p.val = 1 := p.property
  have hq : qnormSq q.val = 1 := q.property
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    rw [phiMat_transpose, ← phiMat_mul, qmul_qconj_self _ hp, qmul_qconj_self _ hq, phiMat_one]
  · rw [phiMat_det, hp, hq]
    norm_num

def phi (pq : S3 × S3) : SO4 := ⟨phiMat pq.1.val pq.2.val, phiMat_mem_SO4 pq.1 pq.2⟩

lemma phi_one : phi (s0, s0) = 1 := by
  ext i j
  exact congrFun (congrFun phiMat_one i) j

lemma phi_pairMul (a b : S3 × S3) : phi (pairMul a b) = phi a * phi b := by
  ext i j
  exact congrFun (congrFun (phiMat_mul a.1.val b.1.val a.2.val b.2.val) i) j

lemma continuous_phi : Continuous phi := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun pq : S3 × S3 => qmul pq.1.val (fun k => if k = j then 1 else 0) :=
    continuous_qmul.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const (y := (fun k : Fin 4 => if k = j then (1 : ℝ) else 0))))
  have h2 : Continuous fun pq : S3 × S3 => qconj pq.2.val :=
    continuous_qconj.comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_apply i).comp (continuous_qmul.comp (h1.prodMk h2))

lemma phi_eq_one_cases (pq : S3 × S3) (h : phi pq = 1) :
    (pq.1.val 0 = 1 ∧ pq = (s0, s0)) ∨ pq.1.val 0 = -1 := by
  have hmat : phiMat pq.1.val pq.2.val = 1 := congrArg Subtype.val h
  have hp : qnormSq pq.1.val = 1 := pq.1.property
  have hq : qnormSq pq.2.val = 1 := pq.2.property
  have hcol0 : qmul pq.1.val (qconj pq.2.val) = qone := by
    ext i
    have hi := congrFun (congrFun hmat i) 0
    have hq1 : (fun k : Fin 4 => if k = (0 : Fin 4) then (1 : ℝ) else 0) = qone := rfl
    simp only [phiMat, Matrix.of_apply, hq1, qmul_qone] at hi
    simpa [qone, Matrix.one_apply] using hi
  have hpq : pq.1.val = pq.2.val := by
    have h1 : qmul (qmul pq.1.val (qconj pq.2.val)) pq.2.val = qmul qone pq.2.val :=
      congrArg (fun v => qmul v pq.2.val) hcol0
    rw [qone_qmul] at h1
    have h2 : qmul (qmul pq.1.val (qconj pq.2.val)) pq.2.val = pq.1.val := by
      have hassoc : qmul (qmul pq.1.val (qconj pq.2.val)) pq.2.val =
          qmul pq.1.val (qmul (qconj pq.2.val) pq.2.val) := by
        ext i; fin_cases i <;> simp [qmul] <;> ring
      rw [hassoc, qconj_qmul_self _ hq, qmul_qone]
    exact h2.symm.trans h1
  have hd1 := congrFun (congrFun hmat 1) 1
  have hd2 := congrFun (congrFun hmat 2) 2
  have hd3 := congrFun (congrFun hmat 3) 3
  rw [hpq] at hd1 hd2 hd3 hp
  simp [phiMat, qmul, qconj] at hd1 hd2 hd3
  rw [qnormSq_eq] at hp
  have h1 : pq.2.val 1 ^ 2 = 0 := by nlinarith
  have h2 : pq.2.val 2 ^ 2 = 0 := by nlinarith
  have h3 : pq.2.val 3 ^ 2 = 0 := by nlinarith
  have h0 : pq.2.val 0 ^ 2 = 1 := by nlinarith
  have hv1 : pq.2.val 1 = 0 := sq_eq_zero_iff.mp h1
  have hv2 : pq.2.val 2 = 0 := sq_eq_zero_iff.mp h2
  have hv3 : pq.2.val 3 = 0 := sq_eq_zero_iff.mp h3
  have hv0 : pq.2.val 0 = 1 ∨ pq.2.val 0 = -1 := sq_eq_one_iff.mp h0
  rcases hv0 with hpos | hneg
  · left
    have hq_eq : pq.2.val = qone := by
      ext i; fin_cases i <;> simp [qone, hpos, hv1, hv2, hv3]
    have hp_eq : pq.1.val = qone := hpq.trans hq_eq
    refine ⟨by rw [hp_eq]; simp [qone], ?_⟩
    exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)
  · right
    rw [hpq]
    exact hneg

-- Local Rodrigues section near 1 in SO(4)

def col0 (M : SO4) : E := fun i => M.val i 0

lemma qnormSq_col0 (M : SO4) : qnormSq (col0 M) = 1 := by
  have hM : M.valᵀ * M.val = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp M.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have h00 := congrFun (congrFun hM 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
  simpa [qnormSq, col0, sq] using h00

def rotMat (M : SO4) : Matrix (Fin 4) (Fin 4) ℝ :=
  phiMat (qconj (col0 M)) qone * M.val

lemma rotMat_mem_SO4 (M : SO4) : rotMat M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have hu : qnormSq (qconj (col0 M)) = 1 := by rw [qnormSq_qconj, qnormSq_col0]
  have hL : phiMat (qconj (col0 M)) qone ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    phiMat_mem_SO4 ⟨qconj (col0 M), hu⟩ s0
  exact Submonoid.mul_mem _ hL M.property

lemma rotMat_col0 (M : SO4) (i : Fin 4) : rotMat M i 0 = if i = 0 then 1 else 0 := by
  have h := qconj_qmul_self (col0 M) (qnormSq_col0 M)
  have hi := congrFun h i
  have hcalc : rotMat M i 0 = qmul (qconj (col0 M)) (col0 M) i := by
    fin_cases i <;>
      simp [rotMat, phiMat, col0, Matrix.mul_apply, Fin.sum_univ_four, qmul, qconj, qone] <;> ring
  rw [hcalc, hi]
  rfl

lemma rotMat_row0 (M : SO4) (j : Fin 4) : rotMat M 0 j = if j = 0 then 1 else 0 := by
  have hR : rotMat M * (rotMat M)ᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (rotMat_mem_SO4 M).1
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have h00 := congrFun (congrFun hR 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_four] at h00
  have h00' : rotMat M 0 0 = 1 := by simpa using rotMat_col0 M 0
  rw [h00'] at h00
  have hsq : rotMat M 0 1 ^ 2 + rotMat M 0 2 ^ 2 + rotMat M 0 3 ^ 2 = 0 := by nlinarith
  have h1 : rotMat M 0 1 = 0 := by nlinarith [sq_nonneg (rotMat M 0 1), sq_nonneg (rotMat M 0 2), sq_nonneg (rotMat M 0 3)]
  have h2 : rotMat M 0 2 = 0 := by nlinarith [sq_nonneg (rotMat M 0 1), sq_nonneg (rotMat M 0 2), sq_nonneg (rotMat M 0 3)]
  have h3 : rotMat M 0 3 = 0 := by nlinarith [sq_nonneg (rotMat M 0 1), sq_nonneg (rotMat M 0 2), sq_nonneg (rotMat M 0 3)]
  fin_cases j <;> simp [h00', h1, h2, h3]

def sub3 (M : SO4) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => rotMat M i.succ j.succ

lemma sub3_mul_transpose (M : SO4) : sub3 M * (sub3 M)ᵀ = 1 := by
  have hR : rotMat M * (rotMat M)ᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp (rotMat_mem_SO4 M).1
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  ext i j
  have hij := congrFun (congrFun hR i.succ) j.succ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, rotMat_col0] at hij
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sub3]
  have hi0 : (if i.succ = 0 then (1 : ℝ) else 0) = 0 := by simp
  rw [hi0, zero_mul, zero_add] at hij
  rw [Fin.sum_univ_three]
  simpa [Matrix.one_apply, add_assoc] using hij

lemma sub3_transpose_mul (M : SO4) : (sub3 M)ᵀ * sub3 M = 1 := by
  have hR : (rotMat M)ᵀ * rotMat M = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp (rotMat_mem_SO4 M).1
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  ext i j
  have hij := congrFun (congrFun hR i.succ) j.succ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, rotMat_row0] at hij
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sub3]
  have hi0 : (if i.succ = 0 then (1 : ℝ) else 0) = 0 := by simp
  rw [hi0, zero_mul, zero_add] at hij
  rw [Fin.sum_univ_three]
  simpa [Matrix.one_apply, add_assoc] using hij

lemma sub3_det (M : SO4) : (sub3 M).det = 1 := by
  have hdet : (rotMat M).det = 1 := (rotMat_mem_SO4 M).2
  rw [Matrix.det_succ_row_zero] at hdet
  rw [Fin.sum_univ_succ] at hdet
  have h00 : rotMat M 0 0 = 1 := by simpa using rotMat_row0 M 0
  have hrest : ∑ x : Fin 3, (-1 : ℝ) ^ (x.succ : ℕ) * rotMat M 0 x.succ *
      ((rotMat M).submatrix Fin.succ x.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : rotMat M 0 x.succ = 0 := by simpa using rotMat_row0 M x.succ
    simp [hx]
  rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul] at hdet
  have hsub : (rotMat M).submatrix Fin.succ (Fin.succAbove (0 : Fin 4)) = sub3 M := by
    ext i j
    simp [sub3, Fin.succAbove_zero]
  rwa [hsub] at hdet

def adj3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![R 1 1 * R 2 2 - R 1 2 * R 2 1, -(R 0 1 * R 2 2 - R 0 2 * R 2 1), R 0 1 * R 1 2 - R 0 2 * R 1 1;
     -(R 1 0 * R 2 2 - R 1 2 * R 2 0), R 0 0 * R 2 2 - R 0 2 * R 2 0, -(R 0 0 * R 1 2 - R 0 2 * R 1 0);
     R 1 0 * R 2 1 - R 1 1 * R 2 0, -(R 0 0 * R 2 1 - R 0 1 * R 2 0), R 0 0 * R 1 1 - R 0 1 * R 1 0]

lemma mul_adj3 (R : Matrix (Fin 3) (Fin 3) ℝ) : R * adj3 R = R.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

lemma adj3_sub3 (M : SO4) : adj3 (sub3 M) = (sub3 M)ᵀ := by
  calc adj3 (sub3 M)
      = 1 * adj3 (sub3 M) := (Matrix.one_mul _).symm
    _ = ((sub3 M)ᵀ * sub3 M) * adj3 (sub3 M) := by rw [sub3_transpose_mul]
    _ = (sub3 M)ᵀ * (sub3 M * adj3 (sub3 M)) := Matrix.mul_assoc _ _ _
    _ = (sub3 M)ᵀ * ((sub3 M).det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [mul_adj3]
    _ = (sub3 M)ᵀ := by rw [sub3_det, one_smul, Matrix.mul_one]

def trPlus (M : SO4) : ℝ := 1 + rotMat M 1 1 + rotMat M 2 2 + rotMat M 3 3

lemma trPlus_one : trPlus 1 = 4 := by
  have h1 : col0 (1 : SO4) = qone := by
    ext i; fin_cases i <;> simp [col0, qone]
  have hrot : rotMat (1 : SO4) = 1 := by
    simp only [rotMat, h1, qconj_qone, phiMat_one, Matrix.one_mul]
    rfl
  simp [trPlus, hrot]
  norm_num

lemma continuous_rotMat_entry (i j : Fin 4) : Continuous (fun M : SO4 => rotMat M i j) := by
  have hval : Continuous (fun M : SO4 => M.val) := continuous_subtype_val
  have hcol : Continuous col0 := continuous_pi fun k =>
    ((continuous_apply 0).comp ((continuous_apply k).comp hval))
  have hL : Continuous fun M : SO4 => phiMat (qconj (col0 M)) qone := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have h1 : Continuous fun M : SO4 => qmul (qconj (col0 M)) (fun k => if k = b then 1 else 0) :=
      continuous_qmul.comp ((continuous_qconj.comp hcol).prodMk (continuous_const (y := (fun k : Fin 4 => if k = b then (1 : ℝ) else 0))))
    exact (continuous_apply a).comp (continuous_qmul.comp (h1.prodMk (continuous_const (y := qconj qone))))
  change Continuous fun M : SO4 => ∑ k : Fin 4, phiMat (qconj (col0 M)) qone i k * M.val k j
  refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ ?_
  · exact (continuous_apply k).comp ((continuous_apply i).comp hL)
  · exact (continuous_apply j).comp ((continuous_apply k).comp hval)

lemma continuous_trPlus : Continuous trPlus := by
  unfold trPlus
  exact ((continuous_const.add (continuous_rotMat_entry 1 1)).add
    (continuous_rotMat_entry 2 2)).add (continuous_rotMat_entry 3 3)

def secQ (M : SO4) : E :=
  let s := Real.sqrt (trPlus M)
  ![s / 2,
    (rotMat M 3 2 - rotMat M 2 3) / (2 * s),
    (rotMat M 1 3 - rotMat M 3 1) / (2 * s),
    (rotMat M 2 1 - rotMat M 1 2) / (2 * s)]

def secP (M : SO4) : E := qmul (col0 M) (secQ M)

-- Clean algebraic helper lemmas for sub3 entries (with explicit Fin 4 numerals)

private lemma succ2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl

private lemma rrt_diag0 (M : SO4) :
    rotMat M 1 1 ^ 2 + rotMat M 1 2 ^ 2 + rotMat M 1 3 ^ 2 - 1 = 0 := by
  have h := congrFun (congrFun (sub3_mul_transpose M) 0) 0
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  nlinarith

private lemma rrt_diag1 (M : SO4) :
    rotMat M 2 1 ^ 2 + rotMat M 2 2 ^ 2 + rotMat M 2 3 ^ 2 - 1 = 0 := by
  have h := congrFun (congrFun (sub3_mul_transpose M) 1) 1
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  nlinarith

private lemma rrt_diag2 (M : SO4) :
    rotMat M 3 1 ^ 2 + rotMat M 3 2 ^ 2 + rotMat M 3 3 ^ 2 - 1 = 0 := by
  have h := congrFun (congrFun (sub3_mul_transpose M) 2) 2
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  nlinarith

private lemma rtr_diag0 (M : SO4) :
    rotMat M 1 1 ^ 2 + rotMat M 2 1 ^ 2 + rotMat M 3 1 ^ 2 - 1 = 0 := by
  have h := congrFun (congrFun (sub3_transpose_mul M) 0) 0
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  nlinarith

private lemma rtr_diag1 (M : SO4) :
    rotMat M 1 2 ^ 2 + rotMat M 2 2 ^ 2 + rotMat M 3 2 ^ 2 - 1 = 0 := by
  have h := congrFun (congrFun (sub3_transpose_mul M) 1) 1
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  nlinarith

private lemma rtr_diag2 (M : SO4) :
    rotMat M 1 3 ^ 2 + rotMat M 2 3 ^ 2 + rotMat M 3 3 ^ 2 - 1 = 0 := by
  have h := congrFun (congrFun (sub3_transpose_mul M) 2) 2
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  nlinarith

private lemma rrt_01 (M : SO4) :
    rotMat M 1 1 * rotMat M 2 1 + rotMat M 1 2 * rotMat M 2 2 + rotMat M 1 3 * rotMat M 2 3 = 0 := by
  have h := congrFun (congrFun (sub3_mul_transpose M) 0) 1
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  linarith

private lemma rrt_02 (M : SO4) :
    rotMat M 1 1 * rotMat M 3 1 + rotMat M 1 2 * rotMat M 3 2 + rotMat M 1 3 * rotMat M 3 3 = 0 := by
  have h := congrFun (congrFun (sub3_mul_transpose M) 0) 2
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  linarith

private lemma rrt_12 (M : SO4) :
    rotMat M 2 1 * rotMat M 3 1 + rotMat M 2 2 * rotMat M 3 2 + rotMat M 2 3 * rotMat M 3 3 = 0 := by
  have h := congrFun (congrFun (sub3_mul_transpose M) 1) 2
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  linarith

private lemma rtr_01 (M : SO4) :
    rotMat M 1 1 * rotMat M 1 2 + rotMat M 2 1 * rotMat M 2 2 + rotMat M 3 1 * rotMat M 3 2 = 0 := by
  have h := congrFun (congrFun (sub3_transpose_mul M) 0) 1
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  linarith

private lemma rtr_02 (M : SO4) :
    rotMat M 1 1 * rotMat M 1 3 + rotMat M 2 1 * rotMat M 2 3 + rotMat M 3 1 * rotMat M 3 3 = 0 := by
  have h := congrFun (congrFun (sub3_transpose_mul M) 0) 2
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  linarith

private lemma rtr_12 (M : SO4) :
    rotMat M 1 2 * rotMat M 1 3 + rotMat M 2 2 * rotMat M 2 3 + rotMat M 3 2 * rotMat M 3 3 = 0 := by
  have h := congrFun (congrFun (sub3_transpose_mul M) 1) 2
  simp [sub3, Matrix.mul_apply, Fin.sum_univ_three, succ2] at h
  linarith

private lemma cof_diag0 (M : SO4) :
    rotMat M 2 2 * rotMat M 3 3 - rotMat M 2 3 * rotMat M 3 2 - rotMat M 1 1 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 0) 0
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_diag1 (M : SO4) :
    rotMat M 1 1 * rotMat M 3 3 - rotMat M 1 3 * rotMat M 3 1 - rotMat M 2 2 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 1) 1
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_diag2 (M : SO4) :
    rotMat M 1 1 * rotMat M 2 2 - rotMat M 1 2 * rotMat M 2 1 - rotMat M 3 3 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 2) 2
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_01 (M : SO4) :
    -(rotMat M 2 1 * rotMat M 3 3 - rotMat M 2 3 * rotMat M 3 1) - rotMat M 1 2 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 1) 0
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_02 (M : SO4) :
    rotMat M 2 1 * rotMat M 3 2 - rotMat M 2 2 * rotMat M 3 1 - rotMat M 1 3 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 2) 0
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_10 (M : SO4) :
    -(rotMat M 1 2 * rotMat M 3 3 - rotMat M 1 3 * rotMat M 3 2) - rotMat M 2 1 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 0) 1
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_12 (M : SO4) :
    -(rotMat M 1 1 * rotMat M 3 2 - rotMat M 1 2 * rotMat M 3 1) - rotMat M 2 3 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 2) 1
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_20 (M : SO4) :
    rotMat M 1 2 * rotMat M 2 3 - rotMat M 1 3 * rotMat M 2 2 - rotMat M 3 1 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 0) 2
  simp [adj3, sub3, succ2] at h
  linarith

private lemma cof_21 (M : SO4) :
    -(rotMat M 1 1 * rotMat M 2 3 - rotMat M 1 3 * rotMat M 2 1) - rotMat M 3 2 = 0 := by
  have h := congrFun (congrFun (adj3_sub3 M) 1) 2
  simp [adj3, sub3, succ2] at h
  linarith

lemma qnormSq_secQ (M : SO4) (hM : 0 < trPlus M) : qnormSq (secQ M) = 1 := by
  have hsqrt_pos : 0 < Real.sqrt (trPlus M) := Real.sqrt_pos.mpr hM
  have hne : Real.sqrt (trPlus M) ≠ 0 := hsqrt_pos.ne'
  have hsq : Real.sqrt (trPlus M) ^ 2 = trPlus M := Real.sq_sqrt hM.le
  have hsq4 : Real.sqrt (trPlus M) ^ 4 = trPlus M ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  rw [qnormSq_eq]
  simp [secQ]
  field_simp
  rw [hsq4, hsq]
  unfold trPlus
  linear_combination rrt_diag0 M + rrt_diag1 M + rrt_diag2 M +
    2 * cof_diag0 M + 2 * cof_diag1 M + 2 * cof_diag2 M

lemma qnormSq_secP (M : SO4) (hM : 0 < trPlus M) : qnormSq (secP M) = 1 := by
  unfold secP
  rw [qnormSq_qmul, qnormSq_col0, qnormSq_secQ M hM, one_mul]

private lemma phiMat_secQ_row1 (M : SO4) (hM : 0 < trPlus M) (j : Fin 3) :
    phiMat (secQ M) (secQ M) 1 j.succ = rotMat M 1 j.succ := by
  have hne : Real.sqrt (trPlus M) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hsq : Real.sqrt (trPlus M) ^ 2 = trPlus M := Real.sq_sqrt hM.le
  have hsq4 : Real.sqrt (trPlus M) ^ 4 = trPlus M ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  fin_cases j
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq4, hsq]; unfold trPlus
    linear_combination -rrt_diag0 M - 2 * rtr_diag0 M + rrt_diag1 M + rrt_diag2 M +
      2 * cof_diag0 M - 2 * cof_diag1 M - 2 * cof_diag2 M
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq]; unfold trPlus
    linear_combination -2 * rrt_01 M - 2 * rtr_01 M + 2 * cof_01 M + 2 * cof_10 M
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq]; unfold trPlus
    linear_combination -2 * rrt_02 M - 2 * rtr_02 M + 2 * cof_02 M + 2 * cof_20 M

private lemma phiMat_secQ_row2 (M : SO4) (hM : 0 < trPlus M) (j : Fin 3) :
    phiMat (secQ M) (secQ M) 2 j.succ = rotMat M 2 j.succ := by
  have hne : Real.sqrt (trPlus M) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hsq : Real.sqrt (trPlus M) ^ 2 = trPlus M := Real.sq_sqrt hM.le
  have hsq4 : Real.sqrt (trPlus M) ^ 4 = trPlus M ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  fin_cases j
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq]; unfold trPlus
    linear_combination -2 * rrt_01 M - 2 * rtr_01 M + 2 * cof_01 M + 2 * cof_10 M
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq4, hsq]; unfold trPlus
    linear_combination rrt_diag0 M - rrt_diag1 M - 2 * rtr_diag1 M + rrt_diag2 M -
      2 * cof_diag0 M + 2 * cof_diag1 M - 2 * cof_diag2 M
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq]; unfold trPlus
    linear_combination -2 * rrt_12 M - 2 * rtr_12 M + 2 * cof_12 M + 2 * cof_21 M

private lemma phiMat_secQ_row3 (M : SO4) (hM : 0 < trPlus M) (j : Fin 3) :
    phiMat (secQ M) (secQ M) 3 j.succ = rotMat M 3 j.succ := by
  have hne : Real.sqrt (trPlus M) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hsq : Real.sqrt (trPlus M) ^ 2 = trPlus M := Real.sq_sqrt hM.le
  have hsq4 : Real.sqrt (trPlus M) ^ 4 = trPlus M ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  fin_cases j
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq]; unfold trPlus
    linear_combination -2 * rrt_02 M - 2 * rtr_02 M + 2 * cof_02 M + 2 * cof_20 M
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq]; unfold trPlus
    linear_combination -2 * rrt_12 M - 2 * rtr_12 M + 2 * cof_12 M + 2 * cof_21 M
  · simp [phiMat, qmul, qconj, secQ]
    field_simp; rw [hsq4, hsq]; unfold trPlus
    linear_combination rrt_diag0 M + rrt_diag1 M - rrt_diag2 M - 2 * rtr_diag2 M -
      2 * cof_diag0 M - 2 * cof_diag1 M + 2 * cof_diag2 M

lemma phiMat_secQ_secQ (M : SO4) (hM : 0 < trPlus M) : phiMat (secQ M) (secQ M) = rotMat M := by
  have hnorm : qnormSq (secQ M) = 1 := qnormSq_secQ M hM
  ext i j
  fin_cases i <;> fin_cases j
  · change phiMat (secQ M) (secQ M) 0 0 = rotMat M 0 0
    rw [rotMat_row0]; rw [qnormSq_eq] at hnorm; simp [phiMat, qmul, qconj]; linarith
  · change phiMat (secQ M) (secQ M) 0 1 = rotMat M 0 1
    rw [rotMat_row0]; simp [phiMat, qmul, qconj]; ring
  · change phiMat (secQ M) (secQ M) 0 2 = rotMat M 0 2
    rw [rotMat_row0]; simp [phiMat, qmul, qconj]; ring
  · change phiMat (secQ M) (secQ M) 0 3 = rotMat M 0 3
    rw [rotMat_row0]; simp [phiMat, qmul, qconj]; ring
  · change phiMat (secQ M) (secQ M) 1 0 = rotMat M 1 0
    rw [rotMat_col0]; simp [phiMat, qmul, qconj]; ring
  · exact phiMat_secQ_row1 M hM 0
  · exact phiMat_secQ_row1 M hM 1
  · exact phiMat_secQ_row1 M hM 2
  · change phiMat (secQ M) (secQ M) 2 0 = rotMat M 2 0
    rw [rotMat_col0]; simp [phiMat, qmul, qconj]; ring
  · exact phiMat_secQ_row2 M hM 0
  · exact phiMat_secQ_row2 M hM 1
  · exact phiMat_secQ_row2 M hM 2
  · change phiMat (secQ M) (secQ M) 3 0 = rotMat M 3 0
    rw [rotMat_col0]; simp [phiMat, qmul, qconj]; ring
  · exact phiMat_secQ_row3 M hM 0
  · exact phiMat_secQ_row3 M hM 1
  · exact phiMat_secQ_row3 M hM 2

lemma phiMat_sec (M : SO4) (hM : 0 < trPlus M) : phiMat (secP M) (secQ M) = M.val := by
  unfold secP
  have hmul : phiMat (qmul (col0 M) (secQ M)) (secQ M) =
      phiMat (col0 M) qone * phiMat (secQ M) (secQ M) := by
    rw [← phiMat_mul, qone_qmul]
  rw [hmul, phiMat_secQ_secQ M hM, rotMat, ← Matrix.mul_assoc, ← phiMat_mul,
    qmul_qconj_self _ (qnormSq_col0 M), qmul_qone, phiMat_one, Matrix.one_mul]

lemma sec_one : secP 1 = qone ∧ secQ 1 = qone := by
  have h1 : col0 (1 : SO4) = qone := by
    ext i; fin_cases i <;> simp [col0, qone]
  have hrot : rotMat (1 : SO4) = 1 := by
    simp only [rotMat, h1, qconj_qone, phiMat_one, Matrix.one_mul]
    rfl
  have htr : trPlus 1 = 4 := trPlus_one
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : secQ 1 = qone := by
    ext i
    fin_cases i <;> simp [secQ, htr, hrot, hsqrt, qone]
  refine ⟨?_, hq⟩
  rw [secP, h1, hq, qmul_qone]

lemma continuousOn_secQ : ContinuousOn secQ {M : SO4 | 0 < trPlus M} := by
  rw [continuousOn_pi]
  intro i
  have hs : Continuous fun M : SO4 => Real.sqrt (trPlus M) :=
    Real.continuous_sqrt.comp continuous_trPlus
  have hq0 : Continuous fun M : SO4 => Real.sqrt (trPlus M) / 2 := hs.div_const 2
  have hdenom : Continuous fun M : SO4 => 2 * Real.sqrt (trPlus M) := continuous_const.mul hs
  have hne : ∀ M ∈ {M : SO4 | 0 < trPlus M}, 2 * Real.sqrt (trPlus M) ≠ 0 := by
    intro M hM
    have hsp : 0 < Real.sqrt (trPlus M) := Real.sqrt_pos.mpr hM
    positivity
  fin_cases i
  · exact hq0.continuousOn
  · exact ((continuous_rotMat_entry 3 2).sub (continuous_rotMat_entry 2 3)).continuousOn.div
      hdenom.continuousOn hne
  · exact ((continuous_rotMat_entry 1 3).sub (continuous_rotMat_entry 3 1)).continuousOn.div
      hdenom.continuousOn hne
  · exact ((continuous_rotMat_entry 2 1).sub (continuous_rotMat_entry 1 2)).continuousOn.div
      hdenom.continuousOn hne

lemma continuousOn_secP : ContinuousOn secP {M : SO4 | 0 < trPlus M} := by
  have hval : Continuous (fun M : SO4 => M.val) := continuous_subtype_val
  have hcol : Continuous col0 := continuous_pi fun k =>
    ((continuous_apply 0).comp ((continuous_apply k).comp hval))
  have hpair : ContinuousOn (fun M : SO4 => (col0 M, secQ M)) {M : SO4 | 0 < trPlus M} :=
    hcol.continuousOn.prodMk continuousOn_secQ
  change ContinuousOn ((fun pq : E × E => qmul pq.1 pq.2) ∘ fun M : SO4 => (col0 M, secQ M)) _
  exact continuous_qmul.comp_continuousOn hpair

lemma continuous_so4_mul : Continuous (fun ab : SO4 × SO4 => ab.1 * ab.2) := by
  have hval : Continuous (fun M : SO4 => M.val) := continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun ab : SO4 × SO4 => ∑ k : Fin 4, ab.1.val i k * ab.2.val k j
  refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ ?_
  · exact (continuous_apply k).comp ((continuous_apply i).comp (hval.comp continuous_fst))
  · exact (continuous_apply j).comp ((continuous_apply k).comp (hval.comp continuous_snd))

lemma continuous_so4_inv : Continuous (fun M : SO4 => M⁻¹) := by
  have hval : Continuous (fun M : SO4 => M.val) := continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun M : SO4 => star M.val i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
  exact (continuous_apply i).comp ((continuous_apply j).comp hval)

-- Boundary connectedness via two straight-line segments and IVT

private lemma boundary_const_one {n : ℕ} (hn : 4 ≤ n) (g : (I^Fin n) → ℝ) (hg : Continuous g)
    (hval : ∀ t ∈ Cube.boundary (Fin n), g t = 1 ∨ g t = -1)
    (h0 : g (fun _ => 0) = 1) :
    ∀ t ∈ Cube.boundary (Fin n), g t = 1 := by
  have hseg : ∀ (γ : I → I^Fin n), Continuous γ → (∀ s, γ s ∈ Cube.boundary (Fin n)) →
      g (γ 0) = 1 → g (γ 1) = 1 := by
    intro γ hγ hbd hstart
    rcases hval (γ 1) (hbd 1) with h1 | hm1
    · exact h1
    · exfalso
      let ψ : ℝ → ℝ := fun s => g (γ (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      have hψ : ContinuousOn ψ (Set.Icc 0 1) :=
        (hg.comp (hγ.comp continuous_projIcc)).continuousOn
      have h0' : ψ 0 = 1 := by
        change g (γ (Set.projIcc (0 : ℝ) 1 zero_le_one 0)) = 1
        simpa [Set.projIcc_left] using hstart
      have h1' : ψ 1 = -1 := by
        change g (γ (Set.projIcc (0 : ℝ) 1 zero_le_one 1)) = -1
        simpa [Set.projIcc_right] using hm1
      have hmem : (0 : ℝ) ∈ Set.Icc (ψ 1) (ψ 0) := by rw [h0', h1']; norm_num
      obtain ⟨s, _, hψs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hψ hmem
      have hbd_s := hval (γ (Set.projIcc (0 : ℝ) 1 zero_le_one s))
        (hbd (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      rcases hbd_s with hpos | hneg <;> linarith
  intro t ht
  obtain ⟨i, hi⟩ := ht
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hji : j ≠ i := by
    intro heq
    have hval_eq : (i.val + 1) % n = i.val := congrArg Fin.val heq
    have hi_lt : i.val < n := i.isLt
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self] at hval_eq
      omega
    · have hlt : i.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval_eq
      omega
  let p1 : I^Fin n := fun k => if k = i then t i else 0
  let γ1 : I → I^Fin n := fun s k => if k = i then s * t i else 0
  have hγ1_cont : Continuous γ1 := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = i
    · simp only [γ1, hk, ↓reduceIte]
      exact continuous_id.mul continuous_const
    · simp only [γ1, hk, ↓reduceIte]
      exact continuous_const
  have hγ1_bd : ∀ s, γ1 s ∈ Cube.boundary (Fin n) := by
    intro s
    exact ⟨j, Or.inl (by simp [γ1, hji])⟩
  have hγ1_0 : γ1 0 = fun _ => 0 := by
    ext k; by_cases hk : k = i <;> simp [γ1, hk]
  have hγ1_1 : γ1 1 = p1 := by
    ext k; by_cases hk : k = i <;> simp [γ1, p1, hk]
  have hp1 : g p1 = 1 := by
    rw [← hγ1_1]
    exact hseg γ1 hγ1_cont hγ1_bd (by rw [hγ1_0]; exact h0)
  let γ2 : I → I^Fin n := fun s k => if k = i then t i else s * t k
  have hγ2_cont : Continuous γ2 := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = i
    · simp only [γ2, hk, ↓reduceIte]
      exact continuous_const
    · simp only [γ2, hk, ↓reduceIte]
      exact continuous_id.mul continuous_const
  have hγ2_bd : ∀ s, γ2 s ∈ Cube.boundary (Fin n) := by
    intro s
    exact ⟨i, by simpa [γ2] using hi⟩
  have hγ2_0 : γ2 0 = p1 := by
    ext k; by_cases hk : k = i <;> simp [γ2, p1, hk]
  have hγ2_1 : γ2 1 = t := by
    ext k; by_cases hk : k = i <;> simp [γ2, hk]
  rw [← hγ2_1]
  exact hseg γ2 hγ2_cont hγ2_bd (by rw [hγ2_0]; exact hp1)

-- Explicit compactness step lemma decoupled from SO(4)

private def gridPt (N k : ℕ) : I :=
  ⟨min ((k : ℝ) / N) 1, ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩⟩

private lemma gridPt_val {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (gridPt N k).val = (k : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact min_eq_left ((div_le_one hNpos).mpr (by exact_mod_cast hk))

private lemma gridPt_zero {N : ℕ} (hN : 0 < N) : gridPt N 0 = 0 := by
  apply Subtype.ext
  simpa using gridPt_val hN (Nat.zero_le N)

private lemma gridPt_N {N : ℕ} (hN : 0 < N) : gridPt N N = 1 := by
  apply Subtype.ext
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [gridPt_val hN le_rfl, div_self hNpos.ne']
  rfl

private lemma exists_grid_steps {n : ℕ} (F : I × I × (I^Fin n) → ℝ) (hF : Continuous F)
    (hdiag : ∀ s t, F (s, s, t) = 4) :
    ∃ N : ℕ, 0 < N ∧ ∀ k < N, ∀ t : I^Fin n, 0 < F (gridPt N k, gridPt N (k + 1), t) := by
  have hFunif : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hFunif 1 zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨m + 1, Nat.succ_pos m, fun k hk t => ?_⟩
  have hN : 0 < m + 1 := Nat.succ_pos m
  have hlt_δ : (1 : ℝ) / (m + 1 : ℕ) < δ := by simpa using hm
  have hdist : dist (gridPt (m + 1) k, gridPt (m + 1) (k + 1), t)
      (gridPt (m + 1) k, gridPt (m + 1) k, t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Subtype.dist_eq, Real.dist_eq,
      gridPt_val hN (by omega), gridPt_val hN (by omega)]
    have hsub : ((k + 1 : ℕ) : ℝ) / (m + 1 : ℕ) - (k : ℝ) / (m + 1 : ℕ) =
        1 / (m + 1 : ℕ) := by
      push_cast
      ring
    rw [hsub, abs_of_pos (by positivity)]
    exact hlt_δ
  have hclose := hδ hdist
  rw [Real.dist_eq, hdiag] at hclose
  linarith [(abs_lt.mp hclose).1]

-- Explicit loop lifting for phi : S3 × S3 → SO4

private lemma continuous_foldl_pairMul {α : Type*} [TopologicalSpace α]
    (l : List (α → S3 × S3)) (hl : ∀ f ∈ l, Continuous f)
    (init : α → S3 × S3) (hinit : Continuous init) :
    Continuous (fun x => l.foldl (fun acc f => pairMul acc (f x)) (init x)) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons f fs ih =>
    simp only [List.foldl_cons]
    refine ih (fun g hg => hl g (List.mem_cons_of_mem f hg))
      (fun x => pairMul (init x) (f x)) ?_
    exact continuous_pairMul.comp (hinit.prodMk (hl f List.mem_cons_self))

private lemma phi_foldl_pairMul (l : List (S3 × S3)) (init : S3 × S3) :
    phi (l.foldl pairMul init) = l.foldl (fun acc x => acc * phi x) (phi init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, phi_pairMul]

private lemma foldl_telescoping {G : Type*} [Group G] :
    ∀ (m : ℕ) (g : ℕ → G),
      ((List.range m).foldl (fun acc k => acc * ((g k)⁻¹ * g (k + 1))) (1 : G)) = (g 0)⁻¹ * g m := by
  intro m
  induction m with
  | zero => intro g; simp
  | succ m ih =>
    intro g
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    group

private lemma lift_loop {n : ℕ} (hn : 4 ≤ n) (f : GenLoop (Fin n) SO4 1) :
    ∃ w : GenLoop (Fin n) (S3 × S3) (s0, s0),
      (⟨phi, continuous_phi⟩ : C(S3 × S3, SO4)).comp w.val = f.val := by
  let scale : I → (I^Fin n) → (I^Fin n) := fun s t i => s * t i
  have hscale : Continuous (fun p : I × (I^Fin n) => scale p.1 p.2) :=
    continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  let stepM : I → I → (I^Fin n) → SO4 := fun s₁ s₂ t =>
    (f.val (scale s₁ t))⁻¹ * f.val (scale s₂ t)
  have hstepM : Continuous (fun p : I × I × (I^Fin n) => stepM p.1 p.2.1 p.2.2) := by
    have h1 : Continuous fun p : I × I × (I^Fin n) => f.val (scale p.1 p.2.2) :=
      f.val.continuous.comp (hscale.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have h2 : Continuous fun p : I × I × (I^Fin n) => f.val (scale p.2.1 p.2.2) :=
      f.val.continuous.comp (hscale.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
    exact continuous_so4_mul.comp ((continuous_so4_inv.comp h1).prodMk h2)
  have hF_cont : Continuous (fun p : I × I × (I^Fin n) => trPlus (stepM p.1 p.2.1 p.2.2)) :=
    continuous_trPlus.comp hstepM
  have hF_diag : ∀ s t, trPlus (stepM s s t) = 4 := by
    intro s t
    change trPlus ((f.val (scale s t))⁻¹ * f.val (scale s t)) = 4
    rw [inv_mul_cancel, trPlus_one]
  obtain ⟨N, hN_pos, hpos_step⟩ := exists_grid_steps
    (fun p : I × I × (I^Fin n) => trPlus (stepM p.1 p.2.1 p.2.2)) hF_cont hF_diag
  let stepS : ℕ → (I^Fin n) → S3 × S3 := fun k t =>
    if hk : k < N then
      (⟨secP (stepM (gridPt N k) (gridPt N (k + 1)) t), qnormSq_secP _ (hpos_step k hk t)⟩,
       ⟨secQ (stepM (gridPt N k) (gridPt N (k + 1)) t), qnormSq_secQ _ (hpos_step k hk t)⟩)
    else (s0, s0)
  have hstepS_cont : ∀ k < N, Continuous (stepS k) := by
    intro k hk
    have hM_cont : Continuous (fun t : I^Fin n => stepM (gridPt N k) (gridPt N (k + 1)) t) := by
      have h1 : Continuous fun t : I^Fin n => f.val (scale (gridPt N k) t) :=
        f.val.continuous.comp (hscale.comp ((continuous_const (y := gridPt N k)).prodMk continuous_id))
      have h2 : Continuous fun t : I^Fin n => f.val (scale (gridPt N (k + 1)) t) :=
        f.val.continuous.comp (hscale.comp ((continuous_const (y := gridPt N (k + 1))).prodMk continuous_id))
      exact continuous_so4_mul.comp ((continuous_so4_inv.comp h1).prodMk h2)
    have hP : Continuous (fun t : I^Fin n => secP (stepM (gridPt N k) (gridPt N (k + 1)) t)) :=
      continuousOn_secP.comp_continuous hM_cont (fun t => hpos_step k hk t)
    have hQ : Continuous (fun t : I^Fin n => secQ (stepM (gridPt N k) (gridPt N (k + 1)) t)) :=
      continuousOn_secQ.comp_continuous hM_cont (fun t => hpos_step k hk t)
    have heq : stepS k = fun t =>
        (⟨secP (stepM (gridPt N k) (gridPt N (k + 1)) t), qnormSq_secP _ (hpos_step k hk t)⟩,
         ⟨secQ (stepM (gridPt N k) (gridPt N (k + 1)) t), qnormSq_secQ _ (hpos_step k hk t)⟩) := by
      funext t; simp [stepS, hk]
    rw [heq]
    exact (hP.subtype_mk _).prodMk (hQ.subtype_mk _)
  let liftFun : (I^Fin n) → S3 × S3 := fun t =>
    (List.range N).foldl (fun acc k => pairMul acc (stepS k t)) (s0, s0)
  have hlift_cont : Continuous liftFun := by
    have heq : liftFun = fun t =>
        ((List.range N).map stepS).foldl (fun acc fn => pairMul acc (fn t)) (s0, s0) := by
      funext t
      simp [liftFun, List.foldl_map]
    rw [heq]
    refine continuous_foldl_pairMul ((List.range N).map stepS) ?_ (fun _ => (s0, s0)) continuous_const
    intro fn hfn
    rw [List.mem_map] at hfn
    obtain ⟨k, hk, rfl⟩ := hfn
    rw [List.mem_range] at hk
    exact hstepS_cont k hk
  have hlift_proj : ∀ t : I^Fin n, phi (liftFun t) = f.val t := by
    intro t
    have hmap : liftFun t = ((List.range N).map (fun k => stepS k t)).foldl pairMul (s0, s0) := by
      simp [liftFun, List.foldl_map]
    rw [hmap, phi_foldl_pairMul, phi_one, List.foldl_map]
    have hstep_phi : ∀ k ∈ List.range N,
        phi (stepS k t) = (f.val (scale (gridPt N k) t))⁻¹ * f.val (scale (gridPt N (k + 1)) t) := by
      intro k hk
      rw [List.mem_range] at hk
      apply Subtype.ext
      change phiMat (stepS k t).1.val (stepS k t).2.val = (stepM (gridPt N k) (gridPt N (k + 1)) t).val
      simp only [stepS, hk, ↓reduceDIte]
      exact phiMat_sec _ (hpos_step k hk t)
    have hfold_eq : (List.range N).foldl (fun acc k => acc * phi (stepS k t)) (1 : SO4) =
        (List.range N).foldl (fun acc k => acc * ((f.val (scale (gridPt N k) t))⁻¹ * f.val (scale (gridPt N (k + 1)) t))) (1 : SO4) := by
      have hgen : ∀ (l : List ℕ) (init : SO4),
          (∀ k ∈ l, phi (stepS k t) = (f.val (scale (gridPt N k) t))⁻¹ * f.val (scale (gridPt N (k + 1)) t)) →
          l.foldl (fun acc k => acc * phi (stepS k t)) init =
          l.foldl (fun acc k => acc * ((f.val (scale (gridPt N k) t))⁻¹ * f.val (scale (gridPt N (k + 1)) t))) init := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons a as ih =>
          intro init hall
          simp only [List.foldl_cons]
          rw [hall a List.mem_cons_self]
          exact ih _ fun k hk => hall k (List.mem_cons_of_mem a hk)
      exact hgen (List.range N) 1 hstep_phi
    rw [hfold_eq, foldl_telescoping N (fun k => f.val (scale (gridPt N k) t))]
    have hscale0 : scale (gridPt N 0) t = fun _ => 0 := by
      ext i; simp [scale, gridPt_zero hN_pos]
    have hscaleN : scale (gridPt N N) t = t := by
      ext i; simp [scale, gridPt_N hN_pos]
    have h0_mem : (fun _ : Fin n => (0 : I)) ∈ Cube.boundary (Fin n) :=
      ⟨⟨0, by omega⟩, Or.inl rfl⟩
    have hf0 : f.val (fun _ => 0) = 1 := GenLoop.boundary f _ h0_mem
    rw [hscale0, hscaleN, hf0, inv_one, one_mul]
  have hlift_zero : liftFun (fun _ => 0) = (s0, s0) := by
    have hstep0 : ∀ k ∈ List.range N, stepS k (fun _ => 0) = (s0, s0) := by
      intro k hk
      rw [List.mem_range] at hk
      have hsc : ∀ s : I, scale s (fun _ : Fin n => (0 : I)) = fun _ => 0 := by
        intro s; ext i; simp [scale]
      have hM1 : stepM (gridPt N k) (gridPt N (k + 1)) (fun _ => 0) = 1 := by
        simp [stepM, hsc]
      simp only [stepS, hk, ↓reduceDIte]
      apply Prod.ext
      · apply Subtype.ext
        change secP (stepM (gridPt N k) (gridPt N (k + 1)) (fun _ => 0)) = qone
        rw [hM1]
        exact sec_one.1
      · apply Subtype.ext
        change secQ (stepM (gridPt N k) (gridPt N (k + 1)) (fun _ => 0)) = qone
        rw [hM1]
        exact sec_one.2
    have hgen : ∀ (l : List ℕ), (∀ k ∈ l, stepS k (fun _ => 0) = (s0, s0)) →
        l.foldl (fun acc k => pairMul acc (stepS k (fun _ => 0))) (s0, s0) = (s0, s0) := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons a as ih =>
        intro hall
        simp only [List.foldl_cons, hall a List.mem_cons_self]
        have hpm : pairMul (s0, s0) (s0, s0) = (s0, s0) := by
          apply Prod.ext <;> apply Subtype.ext <;> exact qmul_qone qone
        rw [hpm]
        exact ih fun k hk => hall k (List.mem_cons_of_mem a hk)
    exact hgen (List.range N) hstep0
  have hlift_bd : ∀ t ∈ Cube.boundary (Fin n), liftFun t = (s0, s0) := by
    let g : (I^Fin n) → ℝ := fun t => (liftFun t).1.val 0
    have hg : Continuous g :=
      (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_fst.comp hlift_cont))
    have hval : ∀ t ∈ Cube.boundary (Fin n), g t = 1 ∨ g t = -1 := by
      intro t ht
      have h1 : phi (liftFun t) = 1 := (hlift_proj t).trans (GenLoop.boundary f t ht)
      rcases phi_eq_one_cases (liftFun t) h1 with ⟨hp, _⟩ | hm
      · exact Or.inl hp
      · exact Or.inr hm
    have hg0 : g (fun _ => 0) = 1 := by
      simp [g, hlift_zero, s0, qone]
    have hall1 := boundary_const_one hn g hg hval hg0
    intro t ht
    have h1 : phi (liftFun t) = 1 := (hlift_proj t).trans (GenLoop.boundary f t ht)
    have hgt : (liftFun t).1.val 0 = 1 := hall1 t ht
    rcases phi_eq_one_cases (liftFun t) h1 with ⟨_, heq⟩ | hm
    · exact heq
    · linarith
  refine ⟨⟨⟨liftFun, hlift_cont⟩, hlift_bd⟩, ?_⟩
  apply ContinuousMap.ext
  intro t
  exact hlift_proj t

-- Product of homotopy groups

private lemma finite_pi_prod {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (hX : Finite (HomotopyGroup.Pi n X x)) (hY : Finite (HomotopyGroup.Pi n Y y)) :
    Finite (HomotopyGroup.Pi n (X × Y) (x, y)) := by
  let fstC : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
  let sndC : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  let fstLoop : GenLoop (Fin n) (X × Y) (x, y) → GenLoop (Fin n) X x := fun w =>
    ⟨fstC.comp w.val, fun t ht => congrArg Prod.fst (GenLoop.boundary w t ht)⟩
  let sndLoop : GenLoop (Fin n) (X × Y) (x, y) → GenLoop (Fin n) Y y := fun w =>
    ⟨sndC.comp w.val, fun t ht => congrArg Prod.snd (GenLoop.boundary w t ht)⟩
  let splitMap : HomotopyGroup.Pi n (X × Y) (x, y) →
      HomotopyGroup.Pi n X x × HomotopyGroup.Pi n Y y :=
    Quotient.lift (fun w => (⟦fstLoop w⟧, ⟦sndLoop w⟧)) (fun _ _ hab =>
      Prod.ext (Quotient.sound (hab.comp_continuousMap fstC))
        (Quotient.sound (hab.comp_continuousMap sndC)))
  have hinj : Function.Injective splitMap := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun w₁ w₂ h => ?_) hab
    have h1 : GenLoop.Homotopic (fstLoop w₁) (fstLoop w₂) :=
      Quotient.exact (congrArg Prod.fst h)
    have h2 : GenLoop.Homotopic (sndLoop w₁) (sndLoop w₂) :=
      Quotient.exact (congrArg Prod.snd h)
    obtain ⟨F1⟩ := h1
    obtain ⟨F2⟩ := h2
    apply Quotient.sound
    let H : C(I × (I^Fin n), X × Y) :=
      ⟨fun p => (F1 p, F2 p), F1.continuous.prodMk F2.continuous⟩
    refine ⟨{ toHomotopy := ⟨H, ?_, ?_⟩, prop' := ?_ }⟩
    · intro t; exact Prod.ext (F1.apply_zero t) (F2.apply_zero t)
    · intro t; exact Prod.ext (F1.apply_one t) (F2.apply_one t)
    · intro s t ht; exact Prod.ext (F1.prop' s t ht) (F2.prop' s t ht)
  have := hX
  have := hY
  exact Finite.of_injective splitMap hinj

end

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1.H2
  dsimp only
  intro n hn hfinS3
  have hfinProd : Finite (HomotopyGroup.Pi n
      (OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3 × OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3)
      (OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.s0, OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.s0)) :=
    OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.finite_pi_prod hfinS3 hfinS3
  let phiC : C(OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3 × OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3,
      OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.SO4) :=
    ⟨OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.phi, OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.continuous_phi⟩
  let phiLoop : GenLoop (Fin n)
      (OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3 × OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3)
      (OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.s0, OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.s0) →
      GenLoop (Fin n) OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.SO4 1 := fun w =>
    ⟨phiC.comp w.val, fun t ht =>
      (congrArg OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.phi (GenLoop.boundary w t ht)).trans
        OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.phi_one⟩
  let phiMap : HomotopyGroup.Pi n
      (OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3 × OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.S3)
      (OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.s0, OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.s0) →
      HomotopyGroup.Pi n OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.SO4 1 :=
    Quotient.lift (fun w => ⟦phiLoop w⟧) (fun _ _ hab => Quotient.sound (hab.comp_continuousMap phiC))
  have hsurj : Function.Surjective phiMap := by
    intro y
    refine Quotient.inductionOn y fun f => ?_
    obtain ⟨w, hw⟩ := OMA.P_mo_106971_R1_H1_R1_H1_R1_H2.lift_loop hn f
    refine ⟨⟦w⟧, ?_⟩
    change ⟦phiLoop w⟧ = ⟦f⟧
    apply congrArg Quotient.mk'
    exact Subtype.ext hw
  exact @Finite.of_surjective _ _ hfinProd phiMap hsurj
