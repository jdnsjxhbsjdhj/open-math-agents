import OMAStatements.S_mo_369383
import Mathlib

namespace OMA.P_mo_369383

open OMA.S_mo_369383

private lemma qa_re_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  rw [QuaternionAlgebra.re_mul]; ring
private lemma qa_imI_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  rw [QuaternionAlgebra.imI_mul]; ring
private lemma qa_imJ_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  rw [QuaternionAlgebra.imJ_mul]; ring
private lemma qa_imK_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  rw [QuaternionAlgebra.imK_mul]; ring
private lemma q_re_mul (a b : Quaternion ℝ) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := qa_re_mul_ a b
private lemma q_imI_mul (a b : Quaternion ℝ) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := qa_imI_mul_ a b
private lemma q_imJ_mul (a b : Quaternion ℝ) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := qa_imJ_mul_ a b
private lemma q_imK_mul (a b : Quaternion ℝ) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := qa_imK_mul_ a b
private lemma q_re_star (a : Quaternion ℝ) : (star a).re = a.re := by simp
private lemma q_imI_star (a : Quaternion ℝ) : (star a).imI = -a.imI := by simp
private lemma q_imJ_star (a : Quaternion ℝ) : (star a).imJ = -a.imJ := by simp
private lemma q_imK_star (a : Quaternion ℝ) : (star a).imK = -a.imK := by simp
private lemma q_re_neg (a : Quaternion ℝ) : (-a).re = -a.re := rfl
private lemma q_imI_neg (a : Quaternion ℝ) : (-a).imI = -a.imI := rfl
private lemma q_imJ_neg (a : Quaternion ℝ) : (-a).imJ = -a.imJ := rfl
private lemma q_imK_neg (a : Quaternion ℝ) : (-a).imK = -a.imK := rfl
private lemma q_re_add (a b : Quaternion ℝ) : (a + b).re = a.re + b.re := rfl
private lemma q_imI_add (a b : Quaternion ℝ) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_imJ_add (a b : Quaternion ℝ) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_imK_add (a b : Quaternion ℝ) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_re_sub (a b : Quaternion ℝ) : (a - b).re = a.re - b.re := rfl
private lemma q_imI_sub (a b : Quaternion ℝ) : (a - b).imI = a.imI - b.imI := rfl
private lemma q_imJ_sub (a b : Quaternion ℝ) : (a - b).imJ = a.imJ - b.imJ := rfl
private lemma q_imK_sub (a b : Quaternion ℝ) : (a - b).imK = a.imK - b.imK := rfl
private lemma q_re_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).re = r * a.re := rfl
private lemma q_imI_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).imI = r * a.imI := rfl
private lemma q_imJ_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).imJ = r * a.imJ := rfl
private lemma q_imK_smul (r : ℝ) (a : Quaternion ℝ) : (r • a).imK = r * a.imK := rfl
private lemma q_re_one : (1 : Quaternion ℝ).re = 1 := rfl
private lemma q_imI_one : (1 : Quaternion ℝ).imI = 0 := rfl
private lemma q_imJ_one : (1 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_imK_one : (1 : Quaternion ℝ).imK = 0 := rfl
private lemma q_re_zero : (0 : Quaternion ℝ).re = 0 := rfl
private lemma q_imI_zero : (0 : Quaternion ℝ).imI = 0 := rfl
private lemma q_imJ_zero : (0 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_imK_zero : (0 : Quaternion ℝ).imK = 0 := rfl

private def hOfReal (r : ℝ) : H := ⟨r, 0, 0, 0⟩
private lemma hOfReal_re (r : ℝ) : (hOfReal r).re = r := rfl
private lemma hOfReal_imI (r : ℝ) : (hOfReal r).imI = 0 := rfl
private lemma hOfReal_imJ (r : ℝ) : (hOfReal r).imJ = 0 := rfl
private lemma hOfReal_imK (r : ℝ) : (hOfReal r).imK = 0 := rfl
private lemma hOfReal_add (r t : ℝ) : hOfReal r + hOfReal t = hOfReal (r + t) :=
  QuaternionAlgebra.ext (by simp [q_re_add, hOfReal_re]) (by simp [q_imI_add, hOfReal_imI])
    (by simp [q_imJ_add, hOfReal_imJ]) (by simp [q_imK_add, hOfReal_imK])
private lemma hOfReal_one : hOfReal 1 = (1 : H) :=
  QuaternionAlgebra.ext (by simp [hOfReal_re, q_re_one]) (by simp [hOfReal_imI, q_imI_one])
    (by simp [hOfReal_imJ, q_imJ_one]) (by simp [hOfReal_imK, q_imK_one])
private lemma h_mul_hOfReal (q : H) (r : ℝ) : q * hOfReal r = r • q :=
  QuaternionAlgebra.ext
    (by simp only [q_re_mul, q_re_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
    (by simp only [q_imI_mul, q_imI_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
    (by simp only [q_imJ_mul, q_imJ_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
    (by simp only [q_imK_mul, q_imK_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
private lemma hOfReal_mul_h (r : ℝ) (q : H) : hOfReal r * q = r • q :=
  QuaternionAlgebra.ext
    (by simp only [q_re_mul, q_re_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
    (by simp only [q_imI_mul, q_imI_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
    (by simp only [q_imJ_mul, q_imJ_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
    (by simp only [q_imK_mul, q_imK_smul, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring)
private lemma h_ext {p q : QuaternionAlgebra ℝ (-1) 0 (-1)}
    (h0 : p.re = q.re) (h1 : p.imI = q.imI) (h2 : p.imJ = q.imJ) (h3 : p.imK = q.imK) :
    p = q :=
  QuaternionAlgebra.ext h0 h1 h2 h3

private lemma hNormSq_eq_mul_star (q : H) :
    q * star q = ⟨hNormSq q, 0, 0, 0⟩ := by
  refine h_ext ?_ ?_ ?_ ?_ <;>
    (simp only [hNormSq, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
       q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring)

private lemma star_mul_h (q : H) :
    star q * q = ⟨hNormSq q, 0, 0, 0⟩ := by
  refine h_ext ?_ ?_ ?_ ?_ <;>
    (simp only [hNormSq, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
       q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring)

private lemma hNormSq_mul (p q : H) : hNormSq (p * q) = hNormSq p * hNormSq q := by
  simp only [hNormSq, q_re_mul, q_imI_mul,
    q_imJ_mul, q_imK_mul]
  ring

private lemma hNormSq_star (q : H) : hNormSq (star q) = hNormSq q := by
  set a := q.re; set b := q.imI; set c := q.imJ; set d := q.imK
  simp only [hNormSq, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg,
    q_imI_neg, q_imJ_neg, q_imK_neg]
  ring

private lemma hNormSq_eq_zero (q : H) : hNormSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    dsimp only [hNormSq] at h
    exact h_ext
      (by change q.re = 0; nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
      (by change q.imI = 0; nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
      (by change q.imJ = 0; nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
      (by change q.imK = 0; nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
  · rintro rfl; simp [hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]

private lemma hNormSq_nonneg (q : H) : 0 ≤ hNormSq q := by
  unfold hNormSq; positivity
private lemma oNormSq_nonneg (x : O) : 0 ≤ oNormSq x :=
  add_nonneg (hNormSq_nonneg x.1) (hNormSq_nonneg x.2)

private lemma oNormSq_mul (x y : O) : oNormSq (oMul x y) = oNormSq x * oNormSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [oNormSq, oMul, hNormSq, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
    q_re_sub, q_imI_sub, q_imJ_sub, q_imK_sub,
    q_re_add, q_imI_add, q_imJ_add, q_imK_add,
    q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul]
  ring

private lemma oNormSq_conj (x : O) : oNormSq (oConj x) = oNormSq x := by
  rcases x with ⟨a, b⟩
  simp only [oNormSq, oConj, hNormSq_star, hNormSq, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg]; ring

private lemma oNormSq_eq_zero (x : O) : oNormSq x = 0 ↔ x = (0, 0) := by
  rcases x with ⟨a, b⟩
  simp only [oNormSq, Prod.mk.injEq]
  constructor
  · intro h
    have ha : hNormSq a = 0 := by linarith [hNormSq_nonneg a, hNormSq_nonneg b]
    have hb : hNormSq b = 0 := by linarith [hNormSq_nonneg a, hNormSq_nonneg b]
    exact ⟨(hNormSq_eq_zero a).mp ha, (hNormSq_eq_zero b).mp hb⟩
  · rintro ⟨rfl, rfl⟩; simp [hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]

private lemma h_unit_mul_star {q : H} (hq : hNormSq q = 1) : q * star q = 1 := by
  have := hNormSq_eq_mul_star q; rw [hq] at this; exact this

private lemma h_unit_star_mul {q : H} (hq : hNormSq q = 1) : star q * q = 1 := by
  have := star_mul_h q; rw [hq] at this; exact this

private lemma qRotVec_eq_pair (z : ℂ × ℂ) :
    qRotVec (pairToH z) ⟨0, 1, 0, 0⟩ = s2ToPureH (hC z) := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  let p : H := pairToH (⟨a, b⟩, ⟨c, d⟩)
  let qi : H := ⟨0, 1, 0, 0⟩
  have hp : p.re = a ∧ p.imI = -b ∧ p.imJ = -d ∧ p.imK = c := ⟨rfl, rfl, rfl, rfl⟩
  have hi : qi.re = 0 ∧ qi.imI = 1 ∧ qi.imJ = 0 ∧ qi.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  change qRotVec p qi = s2ToPureH (hC (⟨a, b⟩, ⟨c, d⟩))
  refine h_ext ?_ ?_ ?_ ?_ <;>
    (simp only [qRotVec, s2ToPureH, hC, Complex.normSq_apply,
       Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
       Complex.im_ofNat, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
       q_re_star, q_imI_star, q_imJ_star, q_imK_star,
       hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]; ring)

private lemma qRotMat_so3 (q : H) (hq : hNormSq q = 1) :
    (qRotMat q).transpose * qRotMat q = 1 ∧ (qRotMat q).det = 1 ∧
    (qRotMat q = 1 ↔ q = 1 ∨ q = -1) := by
  set a := q.re
  set b := q.imI
  set c := q.imJ
  set d := q.imK
  have hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := hq
  have hrot : ∀ v : H,
      (qRotVec q v).imI = (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * v.imI + 2 * (b * c - a * d) * v.imJ + 2 * (b * d + a * c) * v.imK + 0 * v.re ∧
      (qRotVec q v).imJ = 2 * (b * c + a * d) * v.imI + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * v.imJ + 2 * (c * d - a * b) * v.imK + 0 * v.re ∧
      (qRotVec q v).imK = 2 * (b * d - a * c) * v.imI + 2 * (c * d + a * b) * v.imJ + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * v.imK + 0 * v.re := fun v =>
    ⟨by simp only [qRotVec, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring,
     by simp only [qRotVec, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring,
     by simp only [qRotVec, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring⟩
  have hent :
      qRotMat q =
        Matrix.of ![![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c)],
                    ![2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b)],
                    ![2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]] := by
    let b0 : H := ⟨0, 1, 0, 0⟩; let b1 : H := ⟨0, 0, 1, 0⟩; let b2 : H := ⟨0, 0, 0, 1⟩
    have hb0 : b0.re = 0 ∧ b0.imI = 1 ∧ b0.imJ = 0 ∧ b0.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hb1 : b1.re = 0 ∧ b1.imI = 0 ∧ b1.imJ = 1 ∧ b1.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hb2 : b2.re = 0 ∧ b2.imI = 0 ∧ b2.imJ = 0 ∧ b2.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j
    · change (qRotVec q b0).imI = _; have h := (hrot b0).1; simp only [hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b1).imI = _; have h := (hrot b1).1; simp only [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b2).imI = _; have h := (hrot b2).1; simp only [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b0).imJ = _; have h := (hrot b0).2.1; simp only [hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b1).imJ = _; have h := (hrot b1).2.1; simp only [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b2).imJ = _; have h := (hrot b2).2.1; simp only [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b0).imK = _; have h := (hrot b0).2.2; simp only [hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b1).imK = _; have h := (hrot b1).2.2; simp only [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
    · change (qRotVec q b2).imK = _; have h := (hrot b2).2.2; simp only [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; rw [h]; ring
  rw [hent]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
         Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.head_cons, Matrix.tail_cons, if_true, if_false, zero_ne_one, one_ne_zero];
       try simp;
       try (norm_num; linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) * (hn));
       try (ring_nf; try linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) * hn))
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hdet_eq : (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * ((a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) *
        (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) - 2 * (c * d - a * b) * (2 * (c * d + a * b))) -
      2 * (b * c - a * d) * (2 * (b * c + a * d) * (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) -
        2 * (c * d - a * b) * (2 * (b * d - a * c))) +
      2 * (b * d + a * c) * (2 * (b * c + a * d) * (2 * (c * d + a * b)) -
        (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * (2 * (b * d - a * c))) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 3 := by ring
    linear_combination hdet_eq + ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 1) * hn
  · constructor
    · intro h1
      have h00 := congrFun (congrFun h1 0) 0
      have h11 := congrFun (congrFun h1 1) 1
      have h22 := congrFun (congrFun h1 2) 2
      simp only [Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, if_true] at h00 h11 h22
      have hb0 : b = 0 := by nlinarith
      have hc0 : c = 0 := by nlinarith
      have hd0 : d = 0 := by nlinarith
      have ha2 : a ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp ha2 with ha1 | ham1
      · left; exact h_ext (by simpa [q_re_one] using ha1) (by simpa [q_imI_one] using hb0) (by simpa [q_imJ_one] using hc0) (by simpa [q_imK_one] using hd0)
      · right; exact h_ext (by simpa [q_re_neg, q_re_one] using ham1) (by simpa [q_imI_neg, q_imI_one] using hb0) (by simpa [q_imJ_neg, q_imJ_one] using hc0) (by simpa [q_imK_neg, q_imK_one] using hd0)
    · rintro (h | h)
      · have ha : a = 1 := congrArg QuaternionAlgebra.re h
        have hb : b = 0 := congrArg QuaternionAlgebra.imI h
        have hc : c = 0 := congrArg QuaternionAlgebra.imJ h
        have hd : d = 0 := congrArg QuaternionAlgebra.imK h
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, ha, hb, hc, hd]
      · have ha : a = -1 := by simpa [q_re_neg, q_re_one] using congrArg QuaternionAlgebra.re h
        have hb : b = 0 := by simpa [q_imI_neg, q_imI_one] using congrArg QuaternionAlgebra.imI h
        have hc : c = 0 := by simpa [q_imJ_neg, q_imJ_one] using congrArg QuaternionAlgebra.imJ h
        have hd : d = 0 := by simpa [q_imK_neg, q_imK_one] using congrArg QuaternionAlgebra.imK h
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, ha, hb, hc, hd]

end OMA.P_mo_369383

open OMA.P_mo_369383 OMA.S_mo_369383 in
theorem OMA.solution : type_of% @OMA.S_mo_369383.main := by
  refine ⟨⟨?_, ?_, ?_, qRotMat_so3, qRotVec_eq_pair, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨oNormSq_mul, ?_, ?_, ?_, ?_⟩⟩
  · intro ⟨z0, z1⟩ hz
    simp only [hC, map_mul, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofNat]
    linear_combination (Complex.normSq z0 + Complex.normSq z1 + 1) * hz
  · intro u hu ⟨z0, z1⟩
    simp only [hC, map_mul, Complex.normSq_mul, hu, one_mul, star_mul']
    refine Prod.ext rfl ?_
    have huu : u * star u = 1 := by
      have := Complex.mul_conj u; rw [hu, Complex.ofReal_one] at this; exact this
    calc 2 * (star u * star z0) * (u * z1)
        = 2 * star z0 * z1 * (u * star u) := by ring
      _ = 2 * star z0 * z1 := by rw [huu, mul_one]
  · intro ⟨z0, z1⟩ ⟨w0, w1⟩ hz hw heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [hC] at h1 h2
    have hz0n : Complex.normSq z0 = Complex.normSq w0 := by linarith
    have hz1n : Complex.normSq z1 = Complex.normSq w1 := by linarith
    have hmul : w0 * star z0 + w1 * star z1 = w0 * star z0 + w1 * star z1 := rfl
    have hz01 : star z0 * z1 = star w0 * w1 := by linear_combination (1 / 2 : ℂ) * h2
    by_cases h0 : z0 ≠ 0
    · let u : ℂ := w0 / z0
      have hns : Complex.normSq z0 ≠ 0 := by intro h; exact h0 (Complex.normSq_eq_zero.mp h)
      have hw0_ne : w0 ≠ 0 := fun h => hns (by rw [hz0n, h, map_zero])
      have hu_norm : Complex.normSq u = 1 := by
        simp [u, map_div₀, hz0n, hw0_ne]
      refine ⟨u, hu_norm, Prod.ext ?_ ?_⟩
      · simp [u, div_mul_cancel₀ _ h0]
      · have hw0 : w0 = u * z0 := by simp [u, div_mul_cancel₀ _ h0]
        have huu : u * star u = 1 := by
          have := Complex.mul_conj u; rw [hu_norm, Complex.ofReal_one] at this; exact this
        have hstep : star w0 * w1 = star w0 * (u * z1) := by
          rw [← hz01, hw0, star_mul']
          calc star z0 * z1 = star z0 * z1 * (u * star u) := by rw [huu, mul_one]
            _ = (star u * star z0) * (u * z1) := by ring
        have hw0_ne : star w0 ≠ 0 := by
          intro h; have hw0z : w0 = 0 := by simpa using congrArg star h
          exact hns (by rw [hz0n, hw0z, map_zero])
        exact mul_left_cancel₀ hw0_ne hstep
    · push Not at h0; subst h0
      have hw0 : w0 = 0 := by
        rw [map_zero] at hz0n; exact Complex.normSq_eq_zero.mp hz0n.symm
      subst hw0
      have hz1_ne : z1 ≠ 0 := fun h => by subst h; simp at hz
      let u : ℂ := w1 / z1
      have hns : Complex.normSq z1 ≠ 0 := by intro h; exact hz1_ne (Complex.normSq_eq_zero.mp h)
      have hw1_ne : w1 ≠ 0 := fun h => hns (by rw [hz1n, h, map_zero])
      exact ⟨u, by simp [u, map_div₀, hz1n, hw1_ne],
        Prod.ext (by simp) (by simp [u, div_mul_cancel₀ _ hz1_ne])⟩
  · intro z
    funext i
    have hv := qRotVec_eq_pair z
    have h0 := congrArg QuaternionAlgebra.imI hv
    have h1 := congrArg QuaternionAlgebra.imJ hv
    have h2 := congrArg QuaternionAlgebra.imK hv
    fin_cases i <;>
      simp [qRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, s2ToPureH] at h0 h1 h2 ⊢
    · exact h0
    · exact h1
    · exact h2
  · intro ⟨p, q⟩ hpq
    simp only [hH]
    have hsm : hNormSq ((2 : ℝ) • (p * star q)) = 4 * hNormSq p * hNormSq q := by
      rw [← hOfReal_mul_h 2 (p * star q), hNormSq_mul, hNormSq_mul, hNormSq_star]
      simp only [hNormSq, hOfReal_re, hOfReal_imI, hOfReal_imJ, hOfReal_imK]; ring
    rw [hsm]; linear_combination (hNormSq p + hNormSq q + 1) * hpq
  · intro u hu ⟨p, q⟩
    simp only [hH, hNormSq_mul, hu, mul_one, star_mul']
    apply congrArg (Prod.mk _)
    apply congrArg ((2 : ℝ) • ·)
    have hsmul : star (q * u) = star u * star q :=
      h_ext (by simp only [q_re_star, q_re_mul, q_imI_star, q_imJ_star, q_imK_star]; ring)
            (by simp only [q_imI_star, q_imI_mul, q_re_star, q_imJ_star, q_imK_star]; ring)
            (by simp only [q_imJ_star, q_imJ_mul, q_re_star, q_imI_star, q_imK_star]; ring)
            (by simp only [q_imK_star, q_imK_mul, q_re_star, q_imI_star, q_imJ_star]; ring)
    calc p * u * star (q * u)
        = p * u * (star u * star q) := by rw [hsmul]
      _ = p * (u * star u) * star q := by simp [mul_assoc]
      _ = p * star q := by rw [h_unit_mul_star hu, mul_one]
  · intro ⟨p, q⟩ ⟨r, s⟩ hpq hrs heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [hH] at h1 h2
    have hpr : hNormSq p = hNormSq r := by linarith
    have hqs : hNormSq q = hNormSq s := by linarith
    have hpqr : p * star q = r * star s := by
      have h := congrArg (fun w : H => (2⁻¹ : ℝ) • w) h2
      simpa [smul_smul] using h
    have hsm_norm : ∀ (a : ℝ) (w : H), hNormSq (a • w) = a ^ 2 * hNormSq w := fun a w => by
      simp [hNormSq, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; ring
    by_cases hp0 : p = 0
    · subst hp0
      have hr0 : r = 0 := (hNormSq_eq_zero r).mp (by simpa [hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero] using hpr.symm)
      subst hr0
      have hq1 : hNormSq q = 1 := by simpa [hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero] using hpq
      have hs1 : hNormSq s = 1 := by simpa [hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero] using hrs
      refine ⟨star q * s, by rw [hNormSq_mul, hNormSq_star, hq1, hs1, one_mul],
        Prod.ext (by simp) ?_⟩
      dsimp only
      rw [← mul_assoc, h_unit_mul_star hq1, one_mul]
    · have hnp_pos : 0 < hNormSq p :=
        lt_of_le_of_ne (hNormSq_nonneg p) (Ne.symm fun h => hp0 ((hNormSq_eq_zero p).mp h))
      have hnp_ne : hNormSq p ≠ 0 := ne_of_gt hnp_pos
      let u : H := (hNormSq p)⁻¹ • (star p * r)
      have hu_norm : hNormSq u = 1 := by
        dsimp only [u]
        rw [hsm_norm, hNormSq_mul, hNormSq_star, ← hpr]
        field_simp [hnp_ne]
      have hpu : p * u = r := by
        dsimp only [u]
        rw [mul_smul_comm, ← mul_assoc, hNormSq_eq_mul_star p]
        change (hNormSq p)⁻¹ • (hOfReal (hNormSq p) * r) = r
        rw [hOfReal_mul_h, smul_smul, inv_mul_cancel₀ hnp_ne, one_smul]
      have hqu : q * u = s := by
        dsimp only [u]
        have hst : q * star p = s * star r := by
          have := congrArg star hpqr; simpa [star_mul'] using this
        rw [mul_smul_comm, ← mul_assoc, hst, mul_assoc, star_mul_h r, ← hpr]
        change (hNormSq p)⁻¹ • (s * hOfReal (hNormSq p)) = s
        rw [h_mul_hOfReal, smul_smul, inv_mul_cancel₀ hnp_ne, one_smul]
      exact ⟨u, hu_norm, Prod.ext hpu.symm hqu.symm⟩
  · intro v hv
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, hProj, Matrix.of_apply]
      calc ∑ k : Fin 3, (v i * star (v k)) * (v k * star (v j))
          = ∑ k : Fin 3, v i * (star (v k) * v k) * star (v j) := by
              apply Finset.sum_congr rfl; intro k _; simp [mul_assoc]
        _ = v i * (∑ k : Fin 3, star (v k) * v k) * star (v j) := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = v i * 1 * star (v j) := by
              congr 2
              have hsum : ∑ k : Fin 3, star (v k) * v k = hOfReal (∑ k : Fin 3, hNormSq (v k)) := by
                have hstar : ∀ k : Fin 3, star (v k) * v k = hOfReal (hNormSq (v k)) := fun k => star_mul_h (v k)
                simp_rw [hstar]
                rw [Fin.sum_univ_three, Fin.sum_univ_three, hOfReal_add, hOfReal_add]
              rw [hsum, hv]; rfl
        _ = v i * star (v j) := by rw [mul_one]
    · intro i j; simp [hProj, star_mul']
    · simp only [hProj, Matrix.of_apply]
      have hsum : ∑ i : Fin 3, v i * star (v i) = hOfReal (∑ i : Fin 3, hNormSq (v i)) := by
        have hmul : ∀ i : Fin 3, v i * star (v i) = hOfReal (hNormSq (v i)) := fun i => hNormSq_eq_mul_star (v i)
        simp_rw [hmul]
        rw [Fin.sum_univ_three, Fin.sum_univ_three, hOfReal_add, hOfReal_add]
      rw [hsum, hv]; rfl
  · intro ⟨x, y⟩ hxy
    simp only [hO]
    have hsm : oNormSq (((2 : ℝ) • (oMul x (oConj y)).1, (2 : ℝ) • (oMul x (oConj y)).2)) =
        4 * oNormSq x * oNormSq y := by
      have h2 : ∀ z : O, oNormSq ((2 : ℝ) • z.1, (2 : ℝ) • z.2) = 4 * oNormSq z := by
        rintro ⟨a, b⟩; simp [oNormSq, hNormSq, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; ring
      rw [h2, oNormSq_mul, oNormSq_conj]; ring
    rw [hsm]; linear_combination (oNormSq x + oNormSq y + 1) * hxy
  · intro u hu x
    exact ⟨by rw [oNormSq_mul, hu, one_mul], by rw [oNormSq_mul, hu, mul_one]⟩
  · intro ⟨x, y⟩ hxy
    constructor
    · constructor
      · intro h
        have h1 := congrArg Prod.fst h
        simp only [hO] at h1
        have hy0 : oNormSq y = 0 := by linarith [oNormSq_nonneg x, oNormSq_nonneg y]
        exact ⟨(oNormSq_eq_zero y).mp hy0, by linarith⟩
      · rintro ⟨rfl, hx1⟩
        simp only [hO, oConj, oMul, oNormSq, hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero,
          star_zero, neg_zero, mul_zero, zero_mul, sub_zero, add_zero, smul_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx1 ⊢
        exact Prod.ext (by linarith) rfl
    · constructor
      · intro h
        have h1 := congrArg Prod.fst h
        simp only [hO] at h1
        have hx0 : oNormSq x = 0 := by linarith [oNormSq_nonneg x, oNormSq_nonneg y]
        exact ⟨(oNormSq_eq_zero x).mp hx0, by linarith⟩
      · rintro ⟨rfl, hy1⟩
        simp only [hO, oConj, oMul, oNormSq, hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero,
          star_zero, neg_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, smul_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hy1 ⊢
        exact Prod.ext (by linarith) rfl
  · let iH : H := ⟨0, 1, 0, 0⟩
    let jH : H := ⟨0, 0, 1, 0⟩
    let o0 : H := 0
    let o1 : H := 1
    have hiH : iH.re = 0 ∧ iH.imI = 1 ∧ iH.imJ = 0 ∧ iH.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hjH : jH.re = 0 ∧ jH.imI = 0 ∧ jH.imJ = 1 ∧ jH.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have ho0 : o0.re = 0 ∧ o0.imI = 0 ∧ o0.imJ = 0 ∧ o0.imK = 0 := ⟨q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero⟩
    have ho1 : o1.re = 1 ∧ o1.imI = 0 ∧ o1.imJ = 0 ∧ o1.imK = 0 := ⟨q_re_one, q_imI_one, q_imJ_one, q_imK_one⟩
    have he1 : e1O = (iH, o0) := rfl
    have he2 : e2O = (jH, o0) := rfl
    have he4 : e4O = (o0, o1) := rfl
    refine ⟨?_, ?_⟩
    · rw [he1, he2, he4]
      apply Prod.ext <;> refine h_ext ?_ ?_ ?_ ?_ <;>
        (simp only [oMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
          q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
          q_re_sub, q_imI_sub, q_imJ_sub, q_imK_sub,
          q_re_add, q_imI_add, q_imJ_add, q_imK_add,
          q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
          hiH.1, hiH.2.1, hiH.2.2.1, hiH.2.2.2,
          hjH.1, hjH.2.1, hjH.2.2.1, hjH.2.2.2,
          ho0.1, ho0.2.1, ho0.2.2.1, ho0.2.2.2,
          ho1.1, ho1.2.1, ho1.2.2.1, ho1.2.2.2]; norm_num)
    · intro h
      rw [he1, he2, he4] at h
      have h1 := congrArg (fun x : O => x.2.imK) h
      simp only [oMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
        q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
        q_re_sub, q_imI_sub, q_imJ_sub, q_imK_sub,
        q_re_add, q_imI_add, q_imJ_add, q_imK_add,
        q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg,
        hiH.1, hiH.2.1, hiH.2.2.1, hiH.2.2.2,
        hjH.1, hjH.2.1, hjH.2.2.1, hjH.2.2.2,
        ho0.1, ho0.2.1, ho0.2.2.1, ho0.2.2.2,
        ho1.1, ho1.2.1, ho1.2.2.1, ho1.2.2.2] at h1
      norm_num at h1
