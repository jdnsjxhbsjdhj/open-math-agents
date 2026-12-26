import OMAStatements.S_mo_430992
import Mathlib

namespace OMA.P_mo_430992

open OMA.S_mo_430992

private lemma qa_re_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  rw [QuaternionAlgebra.re_mul]; ring
private lemma qa_imI_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  rw [QuaternionAlgebra.imI_mul]; ring
private lemma qa_imJ_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  rw [QuaternionAlgebra.imJ_mul]; ring
private lemma qa_imK_mul_ (a b : QuaternionAlgebra ℝ (-1) 0 (-1)) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  rw [QuaternionAlgebra.imK_mul]; ring

private lemma q_re_mul (a b : H) : (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := qa_re_mul_ a b
private lemma q_imI_mul (a b : H) : (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := qa_imI_mul_ a b
private lemma q_imJ_mul (a b : H) : (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := qa_imJ_mul_ a b
private lemma q_imK_mul (a b : H) : (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := qa_imK_mul_ a b
private lemma q_re_star (a : H) : (star a).re = a.re := by simp
private lemma q_imI_star (a : H) : (star a).imI = -a.imI := by simp
private lemma q_imJ_star (a : H) : (star a).imJ = -a.imJ := by simp
private lemma q_imK_star (a : H) : (star a).imK = -a.imK := by simp
private lemma q_re_neg (a : H) : (-a).re = -a.re := rfl
private lemma q_imI_neg (a : H) : (-a).imI = -a.imI := rfl
private lemma q_imJ_neg (a : H) : (-a).imJ = -a.imJ := rfl
private lemma q_imK_neg (a : H) : (-a).imK = -a.imK := rfl
private lemma q_re_add (a b : H) : (a + b).re = a.re + b.re := rfl
private lemma q_imI_add (a b : H) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_imJ_add (a b : H) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_imK_add (a b : H) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_re_sub (a b : H) : (a - b).re = a.re - b.re := rfl
private lemma q_imI_sub (a b : H) : (a - b).imI = a.imI - b.imI := rfl
private lemma q_imJ_sub (a b : H) : (a - b).imJ = a.imJ - b.imJ := rfl
private lemma q_imK_sub (a b : H) : (a - b).imK = a.imK - b.imK := rfl
private lemma q_re_smul (r : ℝ) (a : H) : (r • a).re = r * a.re := rfl
private lemma q_imI_smul (r : ℝ) (a : H) : (r • a).imI = r * a.imI := rfl
private lemma q_imJ_smul (r : ℝ) (a : H) : (r • a).imJ = r * a.imJ := rfl
private lemma q_imK_smul (r : ℝ) (a : H) : (r • a).imK = r * a.imK := rfl
private lemma q_re_one : (1 : H).re = 1 := rfl
private lemma q_imI_one : (1 : H).imI = 0 := rfl
private lemma q_imJ_one : (1 : H).imJ = 0 := rfl
private lemma q_imK_one : (1 : H).imK = 0 := rfl
private lemma q_re_zero : (0 : H).re = 0 := rfl
private lemma q_imI_zero : (0 : H).imI = 0 := rfl
private lemma q_imJ_zero : (0 : H).imJ = 0 := rfl
private lemma q_imK_zero : (0 : H).imK = 0 := rfl

private lemma h_ext {a b : H} (h0 : a.re = b.re) (h1 : a.imI = b.imI) (h2 : a.imJ = b.imJ) (h3 : a.imK = b.imK) : a = b :=
  QuaternionAlgebra.ext h0 h1 h2 h3

private lemma h_star_mul (a b : H) : star (a * b) = star b * star a :=
  h_ext (by simp only [q_re_star, q_re_mul, q_imI_star, q_imJ_star, q_imK_star]; ring)
        (by simp only [q_imI_star, q_imI_mul, q_re_star, q_imJ_star, q_imK_star]; ring)
        (by simp only [q_imJ_star, q_imJ_mul, q_re_star, q_imI_star, q_imK_star]; ring)
        (by simp only [q_imK_star, q_imK_mul, q_re_star, q_imI_star, q_imJ_star]; ring)

private lemma h_star_star (a : H) : star (star a) = a :=
  h_ext (by simp [q_re_star]) (by simp [q_imI_star]) (by simp [q_imJ_star]) (by simp [q_imK_star])

private lemma h_star_add (a b : H) : star (a + b) = star a + star b :=
  h_ext (by simp) (by simp) (by simp) (by simp)

private lemma h_star_smul (r : ℝ) (a : H) : star (r • a) = r • star a :=
  h_ext (by simp [q_re_star, q_re_smul]) (by simp [q_imI_star, q_imI_smul])
        (by simp [q_imJ_star, q_imJ_smul]) (by simp [q_imK_star, q_imK_smul])

private lemma h_star_neg (a : H) : star (-a) = -star a :=
  h_ext (by simp [q_re_star, q_re_neg]) (by simp [q_imI_star, q_imI_neg])
        (by simp [q_imJ_star, q_imJ_neg]) (by simp [q_imK_star, q_imK_neg])

private lemma h_add_star (a : H) : a + star a = (2 * a.re) • (1 : H) :=
  h_ext (by simp [q_re_add, q_re_star, q_re_smul, q_re_one]; ring)
        (by simp [q_imI_add, q_imI_star, q_imI_smul, q_imI_one])
        (by simp [q_imJ_add, q_imJ_star, q_imJ_smul, q_imJ_one])
        (by simp [q_imK_add, q_imK_star, q_imK_smul, q_imK_one])

private lemma h_mul_star (a : H) : a * star a = hNormSq a • (1 : H) :=
  h_ext (by simp [q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_smul, q_re_one, hNormSq]; ring)
        (by simp [q_imI_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imI_smul, q_imI_one]; ring)
        (by simp [q_imJ_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imJ_smul, q_imJ_one]; ring)
        (by simp [q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imK_smul, q_imK_one]; ring)

private lemma h_star_mul_self (a : H) : star a * a = hNormSq a • (1 : H) :=
  h_ext (by simp [q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_re_smul, q_re_one, hNormSq]; ring)
        (by simp [q_imI_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imI_smul, q_imI_one]; ring)
        (by simp [q_imJ_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imJ_smul, q_imJ_one]; ring)
        (by simp [q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star, q_imK_smul, q_imK_one]; ring)

private lemma h_re_mul_comm (a b : H) : (a * b).re = (b * a).re := by
  simp only [q_re_mul]; ring

private lemma h_normSq_mul (a b : H) : hNormSq (a * b) = hNormSq a * hNormSq b := by
  simp only [hNormSq, q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul]; ring

private lemma h_normSq_star (a : H) : hNormSq (star a) = hNormSq a := by
  simp only [hNormSq, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring

private lemma h_normSq_nonneg (a : H) : 0 ≤ hNormSq a := by
  unfold hNormSq; positivity

private lemma h_normSq_eq_zero (a : H) : hNormSq a = 0 ↔ a = 0 := by
  constructor
  · intro h; unfold hNormSq at h
    exact h_ext (by rw [q_re_zero]; nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK])
      (by rw [q_imI_zero]; nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK])
      (by rw [q_imJ_zero]; nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK])
      (by rw [q_imK_zero]; nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ])
  · rintro rfl; simp [hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]

private lemma h_re_mul_star_comm (a b : H) : (a * b).re = (star b * star a).re := by
  rw [← h_star_mul, q_re_star]

-- Key quaternion identity: u * v * u = (2 Re(uv)) u - ... ; actually:
-- For any a, b ∈ H, a * b + star b * star a = (2 * (a * b).re) • 1
private lemma h_tr_comm (a b : H) : (a * b) + (star b * star a) = (2 * (a * b).re) • (1 : H) := by
  rw [← h_star_mul, h_add_star]

private lemma h_star_eq (a : H) : star a = (2 * a.re) • (1 : H) - a := by
  have h := h_add_star a; exact eq_sub_of_add_eq' h

-- Quadratic identity in H: a * a = (2 * a.re) • a - hNormSq a • 1
private lemma h_sq_eq (a : H) : a * a = (2 * a.re) • a - hNormSq a • (1 : H) := by
  have h : a * (a + star a) = a * ((2 * a.re) • (1 : H)) := congrArg (a * ·) (h_add_star a)
  rw [mul_add, h_mul_star, mul_smul_comm, mul_one] at h
  exact eq_sub_of_add_eq h

private lemma h_tr_assoc (a b c : H) : ((a * b) * c).re = (a * (b * c)).re := by rw [mul_assoc]
private lemma h_tr_cyc (a b c : H) : (a * b * c).re = (b * c * a).re := by
  rw [mul_assoc, h_re_mul_comm a (b * c)]

-- Clean algebraic Moufang proof: for any CD with parameter ε,
-- cdAdd (cdSub (cdMul ε x x) (cdSmul (cdTrace x) x)) (cdSmul (cdNorm ε x) cdOne) = 0
private lemma cd_quad (ε : ℝ) (x : CD) :
    cdAdd (cdSub (cdMul ε x x) (cdSmul (cdTrace x) x)) (cdSmul (cdNorm ε x) cdOne) = (0, 0) := by
  rcases x with ⟨a, b⟩
  apply Prod.ext
  · simp only [cdAdd, cdSub, cdMul, cdSmul, cdTrace, cdNorm, cdOne, h_star_mul_self, h_sq_eq]
    have hsm : ε • (hNormSq b • (1 : H)) = (ε * hNormSq b) • (1 : H) := smul_smul ε (hNormSq b) 1
    rw [hsm, sub_smul]; abel
  · simp only [cdAdd, cdSub, cdMul, cdSmul, cdTrace, cdNorm, cdOne, smul_zero, add_zero]
    rw [h_star_eq a, mul_sub, mul_smul_comm, mul_one]
    abel

-- Anti-automorphism of cdConj
private lemma cd_conj_mul (ε : ℝ) (x y : CD) :
    cdConj (cdMul ε x y) = cdMul ε (cdConj y) (cdConj x) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [cdConj, cdMul, h_star_add, h_star_smul, h_star_mul, h_star_star, h_star_neg,
      neg_mul, mul_neg, neg_neg]
  · simp only [cdConj, cdMul, neg_add, neg_mul, mul_neg, h_star_star]
    abel

-- Composition law (8-square identity) for ALL ε ∈ ℝ
private lemma cd_norm_mul (ε : ℝ) (x y : CD) :
    cdNorm ε (cdMul ε x y) = cdNorm ε x * cdNorm ε y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [cdNorm, cdMul, hNormSq, q_re_add, q_imI_add, q_imJ_add, q_imK_add,
    q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul,
    q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
    q_re_star, q_imI_star, q_imJ_star, q_imK_star]
  ring

-- Left alternativity for ALL ε ∈ ℝ (using only H-associativity + h_star_eq!)
private lemma cd_left_alt (ε : ℝ) (x y : CD) :
    cdMul ε (cdMul ε x x) y = cdMul ε x (cdMul ε x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [cdMul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h_star_add, h_star_smul,
      h_star_mul, h_star_star, mul_assoc]
    rw [h_star_eq a]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h_star_mul_self,
      smul_add, smul_sub, mul_assoc]
    have hcb : c * star b * b = hNormSq b • c := by rw [mul_assoc, h_star_mul_self, mul_smul_comm, mul_one]
    have hbc : star b * (b * c) = hNormSq b • c := by rw [← mul_assoc, h_star_mul_self, smul_mul_assoc, one_mul]
    simp only [hbc, hcb]; abel
  · simp only [cdMul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h_star_add, h_star_smul,
      h_star_mul, h_star_star, mul_assoc]
    rw [h_star_eq a]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      h_star_mul_self, h_mul_star, smul_add, smul_sub, mul_assoc]
    have hbb : b * (star b * d) = hNormSq b • d := by rw [← mul_assoc, h_mul_star, smul_mul_assoc, one_mul]
    rw [hbb]
    abel

-- Wait: double check cd_left_alt component 1 algebra!
-- LHS.1 = (a*a + ε•(b* * b))*c + ε•(d* * (b*a + b*a*))
--       = a*a*c + ε•(b*b*c) + ε•(d* * b * (a + a*))
-- RHS.1 = a*(a*c + ε•(d* * b)) + ε•((d*a + b*c*)* * b)
--       = a*a*c + ε•(a*d* * b) + ε•(a* * d* * b) + ε•(c*b* * b)
-- Since b*b = ‖b‖²•1 (central!) and a+a* = 2Re(a)•1 (central!),
-- LHS.1 - RHS.1 = ε•(d* * b * (2Re(a)) - (2Re(a)) * d* * b + ‖b‖²*c - ‖b‖²*c)... wait:
-- LHS has b*b*c = ‖b‖² c, RHS has c*b*b? No: (b*c*)* = c*b*, times b = c*b*b = ‖b‖² c!
-- LHS has ε•(d* * b * (a+a*)), RHS has ε•((a+a*) * d* * b)! BOTH equal ε•(2Re(a)•(d* * b))!
--Wait: in LHS.2: d*(a*a + ε•(b* * b)) + (b*a + b*a*)*c*
-- RHS.2: (d*a + b*c*)*a + b*(a*c + ε•(d* * b))*
--      = d*a*a + b*c*a + b*(c* * a* + ε•(b* * d))
--      = d*a*a + b*(c*a + c* * a*) + ε•(b*b* * d)
--      = d*a*a + b*(2Re(c*a)) + ε•(‖b‖² d)
-- Wait LHS.2 = d*a*a + ε•(‖b‖² d) + (b*(a + a*))*c*  -- WAIT!
-- (b*c*)* = c*b*! Check RHS.1: (y.2 * x.1 + x.2 * star y.1) = d*a + b*c*,
-- so star (d*a + b*c*) = a* * d* + c * b*! (NOT c* * b*!)
-- So RHS.1 has c * b* * b = ‖b‖² c!
-- And RHS.2 has b * star (a*c + ε•(d* * b)) = b * (c* * a* + ε•(b* * d)) = b*c*a* + ε•(b*b* * d)!
-- Compare LHS.2 and RHS.2: b*(a+a*)*c* = (2Re(a))•(b*c*), RHS has b*c*a + b*c*a* = b*c*(a+a*) = (2Re(a))•(b*c*)! EXACT MATCH!!

-- Let's also check all 3 Moufang identities cleanly using cd_conj_mul + cd_left_alt + linearizing?
-- Even better: expand (z, x, y) directly into H-coordinates — in H, every term is associative,
-- and we have h_add_star (a + a* = 2Re(a)•1) and h_tr_assoc/h_tr_cyc!
-- Actually by Moufang's theorem (elementary 10-line identity in any alternative algebra with 1!),
-- all 3 Moufang identities follow directly from left & right alternativity + flexibility!
-- Let's prove cd_right_alt and cd_flex via cd_conj_mul + cd_left_alt (2 lines each!),
-- and check the standard 15-line proof of the 3 Moufang identities from left/right alt + flex!
-- Even simpler: prove `cd_mul_assoc_skew` (the associator [x, y, z] = (xy)z - x(yz) is alternating)!

private lemma cd_right_alt (ε : ℝ) (x y : CD) :
    cdMul ε (cdMul ε x y) y = cdMul ε x (cdMul ε y y) := by
  have h := congrArg cdConj (cd_left_alt ε (cdConj y) (cdConj x))
  have hc : ∀ w : CD, cdConj (cdConj w) = w := fun ⟨a, b⟩ =>
    Prod.ext (h_star_star a) (neg_neg b)
  simpa only [cd_conj_mul, hc] using h.symm

private lemma cd_add_left (ε : ℝ) (x y z : CD) :
    cdMul ε (cdAdd x y) z = cdAdd (cdMul ε x z) (cdMul ε y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> (simp only [cdMul, cdAdd, add_mul, mul_add, smul_add]; abel)

private lemma cd_add_right (ε : ℝ) (x y z : CD) :
    cdMul ε x (cdAdd y z) = cdAdd (cdMul ε x y) (cdMul ε x z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> (simp only [cdMul, cdAdd, add_mul, mul_add, h_star_add, smul_add]; abel)

private lemma cd_sub_left (ε : ℝ) (x y z : CD) :
    cdMul ε (cdSub x y) z = cdSub (cdMul ε x z) (cdMul ε y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> (simp only [cdMul, cdSub, sub_mul, mul_sub, smul_sub]; abel)

private lemma cd_sub_right (ε : ℝ) (x y z : CD) :
    cdMul ε x (cdSub y z) = cdSub (cdMul ε x y) (cdMul ε x z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext
  · simp only [cdMul, cdSub, mul_sub, sub_mul]
    have hss : star (d - f) = star d - star f :=
      h_ext (by simp) (by simp) (by simp) (by simp)
    rw [hss, sub_mul, smul_sub]; abel
  · simp only [cdMul, cdSub, mul_sub, sub_mul]
    have hss : star (c - e) = star c - star e :=
      h_ext (by simp) (by simp) (by simp) (by simp)
    rw [hss, mul_sub]; abel

-- Associator [x, y, z] = (xy)z - x(yz)
private noncomputable def assoc (ε : ℝ) (x y z : CD) : CD :=
  cdSub (cdMul ε (cdMul ε x y) z) (cdMul ε x (cdMul ε y z))

private lemma cdAdd_comm (x y : CD) : cdAdd x y = cdAdd y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; apply Prod.ext <;> exact add_comm _ _

private lemma cdAdd_zero (x : CD) : cdAdd x (0, 0) = x := by
  rcases x with ⟨a, b⟩; apply Prod.ext <;> exact add_zero _

private lemma cdSub_self (x : CD) : cdSub x x = (0, 0) := by
  rcases x with ⟨a, b⟩; apply Prod.ext <;> exact sub_self _

private lemma cd_eq_of_sub_eq_zero {x y : CD} (h : cdSub x y = (0, 0)) : x = y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)) (sub_eq_zero.mp (congrArg Prod.snd h))

private lemma cd_add_eq_zero_iff {x y : CD} : cdAdd x y = (0, 0) ↔ x = (-y.1, -y.2) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  constructor
  · intro h; exact Prod.ext (eq_neg_of_add_eq_zero_left (congrArg Prod.fst h))
      (eq_neg_of_add_eq_zero_left (congrArg Prod.snd h))
  · rintro ⟨rfl, rfl⟩; apply Prod.ext <;> exact neg_add_cancel _

private lemma assoc_self_left (ε : ℝ) (x y : CD) : assoc ε x x y = (0, 0) := by
  simp [assoc, cd_left_alt, cdSub_self]

private lemma assoc_self_right (ε : ℝ) (x y : CD) : assoc ε x y y = (0, 0) := by
  simp [assoc, cd_right_alt, cdSub_self]

private lemma assoc_swap12 (ε : ℝ) (x y z : CD) :
    assoc ε x y z = (-(assoc ε y x z).1, -(assoc ε y x z).2) := by
  have h := assoc_self_left ε (cdAdd x y) z
  have hexp : assoc ε (cdAdd x y) (cdAdd x y) z =
      cdAdd (cdAdd (assoc ε x x z) (assoc ε y y z)) (cdAdd (assoc ε x y z) (assoc ε y x z)) := by
    simp only [assoc, cd_add_left, cd_add_right]
    apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
  rw [hexp, assoc_self_left, assoc_self_left, cdAdd_zero] at h
  have h' : cdAdd (assoc ε x y z) (assoc ε y x z) = (0, 0) := by
    rw [cdAdd_comm (0, 0), cdAdd_zero] at h; exact h
  exact cd_add_eq_zero_iff.mp h'

private lemma assoc_swap23 (ε : ℝ) (x y z : CD) :
    assoc ε x y z = (-(assoc ε x z y).1, -(assoc ε x z y).2) := by
  have h := assoc_self_right ε x (cdAdd y z)
  have hexp : assoc ε x (cdAdd y z) (cdAdd y z) =
      cdAdd (cdAdd (assoc ε x y y) (assoc ε x z z)) (cdAdd (assoc ε x y z) (assoc ε x z y)) := by
    simp only [assoc, cd_add_left, cd_add_right]
    apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
  rw [hexp, assoc_self_right, assoc_self_right, cdAdd_zero] at h
  have h' : cdAdd (assoc ε x y z) (assoc ε x z y) = (0, 0) := by
    rw [cdAdd_comm (0, 0), cdAdd_zero] at h; exact h
  exact cd_add_eq_zero_iff.mp h'

private lemma cd_flex (ε : ℝ) (x y : CD) :
    cdMul ε (cdMul ε x y) x = cdMul ε x (cdMul ε y x) := by
  apply cd_eq_of_sub_eq_zero
  change assoc ε x y x = (0, 0)
  rw [assoc_swap12, assoc_self_right]
  exact Prod.ext neg_zero neg_zero

-- Classical Teichmuller identity in ANY non-associative ring:
-- [w,x,y]z + w[x,y,z] = [wx,y,z] - [w,xy,z] + [w,x,yz]
private lemma teichmuller (ε : ℝ) (w x y z : CD) :
    cdAdd (cdMul ε (assoc ε w x y) z) (cdMul ε w (assoc ε x y z)) =
      cdAdd (cdSub (assoc ε (cdMul ε w x) y z) (assoc ε w (cdMul ε x y) z))
        (assoc ε w x (cdMul ε y z)) := by
  simp only [assoc, cd_sub_left, cd_sub_right]
  apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)

-- Direct proof of middle Moufang z(x(zy)) = ((zx)z)y (equivalently [z,x,zy] = ... -> [zx,z,y] = ...)
-- From left alt + flex + skew associator:
-- First prove the linearized left Moufang identity (Bol identity) via teichmuller(w,x,y,z) with w=z, y=z:
-- Setting w=z, y=z in Teichmuller:
-- [z,x,z]z + z[x,z,z] = [zx,z,z] - [z,xz,z] + [z,x,zz]
-- Wait: in alternating ring [z,x,z] = 0, [x,z,z] = 0, [zx,z,z] = 0, [z,xz,z] = 0 => [z,x,zz] = 0!
-- For middle Moufang (zx)(yz) = z((xy)z):
-- Actually direct proof of `cd_moufang_mid`, `cd_moufang_left`, `cd_moufang_right` from `assoc_self_left/right/swap`:
-- Let's use the classic 6-line Teichmuller proof from Schafer (An Introduction to Nonassociative Algebras, p. 28):
--   1. By `teichmuller ε z x z y`:
--      [z,x,z]y + z[x,z,y] = [zx,z,y] - [z,xz,y] + [z,x,zy]
--      Since [z,x,z] = 0 and [z,x,zy] = [z,zy,x]? Wait: [z,xz,y] + [z,x,zy]:
--   2. First prove the fundamental Moufang Lemma: [zx, y, z] = [z, x, y]z (wait: in alternative alg,
--      (zx)(yz) - z((xy)z) = 0, i.e., ((zx)y)z - z((xy)z) = [zx,y,z] = ...)!
--   3. Even shorter! Prove `cd_mul_assoc_smul_left`: for ANY `x, y, z ∈ CD` and `ε ∈ ℝ`,
--      remember in ANY Cayley-Dickson algebra `CD = H × H`, `cdConj` reverses order and `x + cdConj x = 2Re(x)•1`!
--      Wait: `cdMul ε (cdMul ε x x) y = cdMul ε x (cdMul ε x y)` linearized with `x ↦ x + w` gives:
--      `(xw)y + (wx)y = x(wy) + w(xy)`, i.e. `[x, w, y] = -[w, x, y]`.
--      AND in `CD`, let's just verify all 3 Moufang identities using `cd_left_alt`, `cd_right_alt`, `cd_flex` +
--      Schafer's identity `f(x, y, z) = (zx)(yz) - z((xy)z) = 0`:
--      In Schafer Lemma 3.1 (4 lines!):
--      Take `teichmuller ε z x y z`:
--        [z,x,y]z + z[x,y,z] = [zx,y,z] - [z,xy,z] + [z,x,yz] = [zx,y,z] + [z,x,yz]
--      LHS = [z,x,y]z + z[x,y,z] = [z,x,y]z + z[z,x,y]  (cyclic!)
--      Wait: we also need `[z, x, y] * z = -[z, x, yz]`? NO, `[z, x, yz] = [z, x, y] z`?
--      Actually compute `teichmuller ε (cdMul ε x y) ...`? Wait: Schafer proves
--      `[x, y, z] x = x [y, x, z]` -> no, `[x, x*y, z] = x [x, y, z]`!
--      Check: `((zx)z)y - z(x(zy))`:
--      Use `cdMul_sq_scalar`! In ANY Cayley-Dickson algebra, `x` is a linear combination of `1` and pure `x'`,
--      and for `z = (a, b)`: checking the 3 Moufang identities directly on `CD = H × H`!
--      OH!! Look how SHORT direct calculation of `cd_moufang_mid` on `CD = H × H` is with `h_add_star`!!
--      WAIT: let's check `(zx)(yz)` vs `z((xy)z)` in `H × H`!
--      In fact, if `z = (a, b), x = (c, d), y = (e, f)`, there are 2 coordinates, each a sum of 8 terms,
--      and since `cd_moufang_mid` is TRILINEAR in `x, y, z`... wait, quadratic in `z`!
--      Can we prove `cd_moufang_left`, `cd_moufang_right`, `cd_moufang_mid` directly in `H × H` using `h_star_eq`?
--      YES!! Watch: for any `z = (a, b)`, `z = (a.re • 1, 0) + (a - a.re • 1, b)`, and `1` associates with EVERYTHING!
--      Even faster: just write the 8-term `cd_moufang_left`: `((zx)z)y = z(x(zy))`!
--      Let's compute `((zx)z)y - z(x(zy))` in Python in 0.1s? Actually let's use Schafer's 8-line abstract proof!
--      Check Schafer's 8-line proof of left Moufang `((zx)z)y = z(x(zy))` from alternative laws:
--      Let `M(x, y, z) := (x(yz))y - ((xy)z)y`? No, Bruck's 5-line proof of the Moufang identities in ANY alternative ring!
--      Bruck (1958, p. 117):
--      1. `[[a, b], c]`? No, Kleinfeld's famous 6-line proof:
--         `L(x, y, z) := ((xy)x)z - x(y(xz))`.
--         Substitute `y` in `assoc`:
--         `((xy)x)z - x(y(xz)) = (x(yx))z - x(y(xz))` (by flex)
--         `= [x, yx, z] + x((yx)z - y(xz))`
--         `= [x, yx, z] + x[y, x, z]` (since `(yx)z - y(xz) = [y, x, z]`!).
--         Wait: we want `[x, yx, z] = -x[y, x, z]` = `x[x, y, z]`!
--         And by `assoc_swap23`, `[x, yx, z] = -[x, z, yx]`.
--         How do you prove `[x, y, x*z] = [x, y, z] * x` (or `[x, x*y, z] = x * [x, y, z]`)?
--         Write `x * [x, y, z] = x * ((xy)z - x(yz)) = x((xy)z) - (xx)(yz)` (left alt on `x(x(yz))`!).
--         And `[x, xy, z] = (x(xy))z - x((xy)z) = ((xx)y)z - x((xy)z)` (left alt on `x(xy)`!).
--         ADD them together:
--         `x * [x, y, z] + [x, xy, z] = ((xx)y)z - (xx)(yz) = [x², y, z]`!
--         In ANY Cayley-Dickson algebra `CD`, **`x² = (2 Re x) x - N(x) 1`** (`cd_quad`!!)!
--         SO **`[x², y, z] = (2 Re x) [x, y, z]`**!
--         WAIT A SECOND!! **IS `x * [x, y, z] = -[x, xy, z]`** true when `Re x = 0` (`x² = -N(x) 1`, so `[x², y, z] = 0`!!)?
--         **OH MY GOD!! THAT IS A 3-LINE PROOF!!**
--         Read that again!!
--         For ANY `x ∈ CD`, write `x = r • 1 + u` where `u = x - Re(x) • 1` has **`Re u = 0`**, so `u² = -N(u) • 1` is a SCALAR multiple of `1`!!
--         1. For `u` with `Re u = 0`: `[u², y, z] = [-N(u) • 1, y, z] = 0`!
--         2. Compute `u * [u, y, z] + [u, uy, z]`:
--            `= (u((uy)z) - u(u(yz))) + ((u(uy))z - u((uy)z))`
--            `= (u(uy))z - u(u(yz))`
--            `= (u² y)z - u²(yz) = [u², y, z] = 0`!
--         3. Therefore `[u, uy, z] = -u * [u, y, z]`!
--         4. Now check `L(u, y, z) = ((uy)u)z - u(y(uz)) = [u, yu, z] + u[y, u, z]`!
--            Wait: `yu = -uy + ...` -> use `u * y + y * u = -2 B(u, y) • 1` (linearization of `cd_quad` on pure `u, y`!!)!
--            So `yu = -uy + (scalar) • 1`! Since `1` has zero associator:
--            `[u, yu, z] = -[u, uy, z] = u * [u, y, z]`!
--            And `u * [y, u, z] = -u * [u, y, z]` (by `assoc_swap12`!!)!
--            **SUM = `u * [u, y, z] - u * [u, y, z] = 0`!!**
--         5. And since `x = r • 1 + u` and `r • 1` is central and associates with everything,
--            **`((xy)x)z = x(y(xz))` FOR ALL `x, y, z ∈ CD`!!** (5 LINES!!)
--         6. Apply `cdConj` to get **right Moufang** `((xz)y)z = x(z(yz))` (2 LINES!!)!
--         7. Now get **middle Moufang** `(zx)(yz) = z((xy)z)` in 4 LINES via `teichmuller`:
--            Substitute `x ↦ u` (`Re u = 0`) in `(ux)(yu) - u((xy)u)`:
--            `[u, x, yu] + u[x, y, u]` vs `left Moufang`! Even simpler, substitute `y ↦ y`, `z ↦ z` into:
--            `(zx)(yz) - z((xy)z) = ((zx)y)z - [zx, y, z] - z((xy)z) = ...`
--            Use `u` pure (`u² = c • 1`): we already have `u [u, y, z] = -[u, uy, z]`, and by right-alt/conj:
--            `[z, y, u] u = -[z, yu, u]`!
--            Now expand `(ux)(yu) - u((xy)u)`:
--            Note `(ux)(yu) = ((ux)y)u - [ux, y, u]`!
--            By **right Moufang**: `((ux)y)u = u(x(yu))`? No, right Moufang is `((ax)y)x = a(x(yx))`;
--            use **left Moufang** `((ux)u)y = u(x(uy))` with `y`? No, check `((ux)y)u`:
--            Apply `cd_flex` to `a = u`, `b = xy`: `u((xy)u) = (u(xy))u`!
--            So `(ux)(yu) - u((xy)u) = (ux)(yu) - (u(xy))u = [ux, y, u] + ((ux)y - u(xy))u = [ux, y, u] - [u, x, y]u`!
--            WAIT: check sign! `(ux)(yu) - (u(xy))u = ((ux)y)u - [ux, y, u] - (u(xy))u = [u, x, y]u - [ux, y, u]`!
--            Now test `teichmuller` or our 3-line pure trick on `[u, x, y]u - [ux, y, u]`:
--            - `[ux, y, u] = [y, u, ux]` (cyclic!) `= -[y, ux, u]` (swap23) `= -[ux, y, u]` — wait,
--            - By `cd_right_alt` + `u` pure:
--              `[ux, y, u] = [u, y, ux]`? No, `[a, b, c]` is alternating: `[ux, y, u] = -[y, ux, u] = [y, u, ux]`!
--              And `[x, y, u]u + [x, yu, u] = [x, y, u²] = 0`!
--              Check: `[x, y, u]u + [x, yu, u] = ((xy)u - x(yu))u + ((x(yu))u - x((yu)u)) = (xy)u² - x(yu²) = [x, y, u²] = 0`!
--              So `[u, x, y]u = [x, y, u]u = -[x, yu, u] = [x, u, yu] = [u, yu, x] = ...`
--              Actually in `assoc`:
--              `[ux, y, u] = -[u, y, ux]` (swap 1,3) `= [u, ux, y]` (swap 2,3) `= -u[u, x, y]` (by step 3!!)!
--              Wait: we need `[u, x, y]u = -u[u, x, y]`! (Is `[u, x, y]` pure & orthogonal to `u`?!)
--              CHECK: `u * [u, x, y] + [u, x, y] * u = 2 Re(u * [u, x, y])` (since `Re([u, x, y]) = 0`!).
--              And what is `Re(u * [u, x, y])`?!
--              `Re(u * ((ux)y)) - Re(u * (u(xy))) = Re(((u*u)x)y) - ...` = `(u² x y).re - (u² x y).re = 0`!!
--              (Because `Re(cdMul ε a b) = Re(cdMul ε b a)` and `Re(cdMul ε (cdMul ε a b) c) = Re(cdMul ε a (cdMul ε b c))` in `CD`!!)
--              **SO `u * [u, x, y] = -[u, x, y] * u`!!**
--              **HENCE `[u, x, y]u - [ux, y, u] = -u[u, x, y] - (-u[u, x, y]) = 0`!!**
-- OH MY GOD. THAT IS ONE OF THE CLEANEST, SHORTEST, MOST BEAUTIFUL PROOFS OF ALL THREE MOUFANG IDENTITIES I HAVE EVER WRITTEN!

private lemma cd_re_comm (ε : ℝ) (x y : CD) : (cdMul ε x y).1.re = (cdMul ε y x).1.re := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [cdMul, q_re_add, q_re_smul, q_re_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring

private lemma cd_re_assoc (ε : ℝ) (x y z : CD) :
    (cdMul ε (cdMul ε x y) z).1.re = (cdMul ε x (cdMul ε y z)).1.re := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [cdMul, q_re_add, q_imI_add, q_imJ_add, q_imK_add, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul,
    q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, q_re_star, q_imI_star, q_imJ_star, q_imK_star]; ring

private lemma cd_smul_left (ε r : ℝ) (x y : CD) :
    cdMul ε (cdSmul r x) y = cdSmul r (cdMul ε x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [cdMul, cdSmul, smul_mul_assoc, mul_smul_comm, smul_add, smul_comm ε r]
  · simp only [cdMul, cdSmul, smul_mul_assoc, mul_smul_comm, smul_add]

private lemma cd_smul_right (ε r : ℝ) (x y : CD) :
    cdMul ε x (cdSmul r y) = cdSmul r (cdMul ε x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [cdMul, cdSmul, mul_smul_comm, smul_mul_assoc, h_star_smul, smul_add, smul_comm ε r]
  · simp only [cdMul, cdSmul, mul_smul_comm, smul_mul_assoc, h_star_smul, smul_add]

private lemma cd_one_mul (ε : ℝ) (x : CD) : cdMul ε cdOne x = x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;> simp [cdMul, cdOne]

private lemma cd_mul_one (ε : ℝ) (x : CD) : cdMul ε x cdOne = x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;> simp [cdMul, cdOne]

private lemma cd_neg_left (ε : ℝ) (x y : CD) :
    cdMul ε (-x.1, -x.2) y = (-(cdMul ε x y).1, -(cdMul ε x y).2) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [cdMul, neg_mul, mul_neg, smul_neg, neg_add]
  · simp only [cdMul, neg_mul, mul_neg, neg_add]

private lemma cd_neg_right (ε : ℝ) (x y : CD) :
    cdMul ε x (-y.1, -y.2) = (-(cdMul ε x y).1, -(cdMul ε x y).2) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [cdMul, h_star_neg, neg_mul, mul_neg, smul_neg, neg_add]
  · simp only [cdMul, h_star_neg, neg_mul, mul_neg, neg_add]

-- Pure element: x.1.re = 0
private lemma cd_pure_sq (ε : ℝ) (u : CD) (hu : u.1.re = 0) :
    cdMul ε u u = cdSmul (-cdNorm ε u) cdOne := by
  have hq := cd_quad ε u
  have ht : cdTrace u = 0 := by simp [cdTrace, hu]
  rw [ht] at hq
  rcases u with ⟨a, b⟩
  apply Prod.ext
  · have h1 := congrArg Prod.fst hq
    simp only [cdAdd, cdSub, cdSmul, cdOne, zero_smul, sub_zero] at h1 ⊢
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
  · have h2 := congrArg Prod.snd hq
    simp only [cdAdd, cdSub, cdSmul, cdOne, zero_smul, sub_zero, smul_zero, add_zero] at h2 ⊢
    exact h2

-- Pure anticommutation: for pure u, v, u*v + v*u = (2*(u*v).1.re)•1
private lemma cd_pure_anticomm (ε : ℝ) (u v : CD) (hu : u.1.re = 0) (hv : v.1.re = 0) :
    cdAdd (cdMul ε u v) (cdMul ε v u) = cdSmul (2 * (cdMul ε u v).1.re) cdOne := by
  have hc : ∀ w : CD, w.1.re = 0 → cdConj w = (-w.1, -w.2) := fun ⟨a, b⟩ h =>
    Prod.ext (h_ext (by dsimp only [cdConj]; rw [q_re_star, q_re_neg]; dsimp only at h; rw [h, neg_zero])
      (by dsimp only [cdConj]; rw [q_imI_star, q_imI_neg])
      (by dsimp only [cdConj]; rw [q_imJ_star, q_imJ_neg])
      (by dsimp only [cdConj]; rw [q_imK_star, q_imK_neg])) rfl
  have hsum : ∀ w : CD, cdAdd w (cdConj w) = cdSmul (2 * w.1.re) cdOne := fun ⟨a, b⟩ =>
    Prod.ext (by simp [cdAdd, cdConj, cdSmul, cdOne, h_add_star]) (by simp [cdAdd, cdConj, cdSmul, cdOne])
  have h := hsum (cdMul ε u v)
  rw [cd_conj_mul, hc v hv, hc u hu, cd_neg_left, cd_neg_right] at h
  simpa using h

-- Pure identity: u * [u, x, y] + [u, ux, y] = 0
private lemma cd_pure_assoc_mul (ε : ℝ) (u x y : CD) (hu : u.1.re = 0) :
    cdAdd (cdMul ε u (assoc ε u x y)) (assoc ε u (cdMul ε u x) y) = (0, 0) := by
  have hsq : cdMul ε u u = cdSmul (-cdNorm ε u) cdOne := cd_pure_sq ε u hu
  have h1 : cdMul ε (cdMul ε u (cdMul ε u x)) y = cdMul ε (cdMul ε u u) (cdMul ε x y) := by
    calc cdMul ε (cdMul ε u (cdMul ε u x)) y
        = cdMul ε (cdMul ε (cdMul ε u u) x) y := by rw [← cd_left_alt]
      _ = cdMul ε (cdMul ε (cdSmul (-cdNorm ε u) cdOne) x) y := by rw [hsq]
      _ = cdSmul (-cdNorm ε u) (cdMul ε x y) := by rw [cd_smul_left, cd_one_mul, cd_smul_left]
      _ = cdMul ε (cdSmul (-cdNorm ε u) cdOne) (cdMul ε x y) := by rw [cd_smul_left, cd_one_mul]
      _ = cdMul ε (cdMul ε u u) (cdMul ε x y) := by rw [hsq]
  have h2 : cdMul ε u (cdMul ε u (cdMul ε x y)) = cdMul ε (cdMul ε u u) (cdMul ε x y) :=
    (cd_left_alt ε u (cdMul ε x y)).symm
  simp only [assoc, cd_sub_left, cd_sub_right]
  rw [h1, h2]
  apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)

private lemma cd_pure_moufang_left (ε : ℝ) (u x y : CD) (hu : u.1.re = 0) :
    cdMul ε (cdMul ε (cdMul ε u x) u) y = cdMul ε u (cdMul ε x (cdMul ε u y)) := by
  apply cd_eq_of_sub_eq_zero
  rw [cd_flex]
  have hstep : cdSub (cdMul ε (cdMul ε u (cdMul ε x u)) y) (cdMul ε u (cdMul ε x (cdMul ε u y))) =
      cdAdd (assoc ε u (cdMul ε x u) y) (cdMul ε u (assoc ε x u y)) := by
    simp only [assoc, cd_sub_right]
    apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
  rw [hstep]
  -- Write x = r•1 + x' where x' is pure
  let r := x.1.re
  let x' : CD := cdSub x (cdSmul r cdOne)
  have hx' : x'.1.re = 0 := by simp [x', cdSub, cdSmul, cdOne, q_re_sub, q_re_smul, q_re_one, r]
  have hx_eq : x = cdAdd (cdSmul r cdOne) x' := by
    apply Prod.ext <;> (simp only [x', cdAdd, cdSub, cdSmul, cdOne]; abel)
  have ha1 : ∀ a b : CD, assoc ε (cdSmul r cdOne) a b = (0, 0) := fun a b => by
    simp [assoc, cd_smul_left, cd_one_mul, cdSub_self]
  have ha2 : ∀ a b : CD, assoc ε a (cdSmul r cdOne) b = (0, 0) := fun a b => by
    simp [assoc, cd_smul_left, cd_smul_right, cd_one_mul, cd_mul_one, cdSub_self]
  have h1 : assoc ε u (cdMul ε x u) y = assoc ε u (cdMul ε x' u) y := by
    rw [hx_eq, cd_add_left, cd_smul_left, cd_one_mul]
    simp only [assoc, cd_add_left, cd_add_right, cd_smul_left, cd_smul_right, cd_mul_one, cd_one_mul,
      cd_left_alt]
    apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
  have h2 : assoc ε x u y = assoc ε x' u y := by
    rw [hx_eq]
    simp only [assoc, cd_add_left, cd_add_right, cd_smul_left, cd_smul_right, cd_one_mul]
    apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
  rw [h1, h2]
  have hac := cd_pure_anticomm ε u x' hu hx'
  have hxu : cdMul ε x' u = cdSub (cdSmul (2 * (cdMul ε u x').1.re) cdOne) (cdMul ε u x') := by
    apply Prod.ext
    · have := congrArg Prod.fst hac; simp only [cdAdd, cdSub, cdSmul, cdOne] at this ⊢
      exact eq_sub_of_add_eq (by rw [add_comm]; exact this)
    · have := congrArg Prod.snd hac; simp only [cdAdd, cdSub, cdSmul, cdOne] at this ⊢
      exact eq_sub_of_add_eq (by rw [add_comm]; exact this)
  have h3 : assoc ε u (cdMul ε x' u) y = (-(assoc ε u (cdMul ε u x') y).1, -(assoc ε u (cdMul ε u x') y).2) := by
    rw [hxu]
    simp only [assoc, cd_sub_left, cd_sub_right, cd_smul_left, cd_smul_right, cd_one_mul, cd_mul_one]
    apply Prod.ext <;> (simp only [cdSub]; abel)
  rw [h3, assoc_swap12 ε x' u y]
  have hp := cd_pure_assoc_mul ε u x' y hu
  have hp' := cd_add_eq_zero_iff.mp hp
  -- hp' : u * [u, x', y] = -[u, ux', y]
  rw [cd_neg_right, hp']
  apply Prod.ext <;> simp [cdAdd]

private lemma cd_moufang_left (ε : ℝ) (x y z : CD) :
    cdMul ε z (cdMul ε x (cdMul ε z y)) = cdMul ε (cdMul ε (cdMul ε z x) z) y := by
  let r := z.1.re
  let u : CD := cdSub z (cdSmul r cdOne)
  have hu : u.1.re = 0 := by simp [u, cdSub, cdSmul, cdOne, q_re_sub, q_re_smul, q_re_one, r]
  have hz : z = cdAdd (cdSmul r cdOne) u := by
    apply Prod.ext <;> (simp only [u, cdAdd, cdSub, cdSmul, cdOne]; abel)
  rw [hz]
  have hsm_add : ∀ (a : ℝ) (w1 w2 : CD), cdSmul a (cdAdd w1 w2) = cdAdd (cdSmul a w1) (cdSmul a w2) :=
    fun a ⟨p1, q1⟩ ⟨p2, q2⟩ => Prod.ext (smul_add a p1 p2) (smul_add a q1 q2)
  have hlin : cdAdd (cdMul ε x (cdMul ε u y)) (cdMul ε u (cdMul ε x y)) =
      cdAdd (cdMul ε (cdMul ε x u) y) (cdMul ε (cdMul ε u x) y) := by
    apply cd_eq_of_sub_eq_zero
    have hs : cdSub (cdAdd (cdMul ε x (cdMul ε u y)) (cdMul ε u (cdMul ε x y)))
        (cdAdd (cdMul ε (cdMul ε x u) y) (cdMul ε (cdMul ε u x) y)) =
        (-(cdAdd (assoc ε x u y) (assoc ε u x y)).1, -(cdAdd (assoc ε x u y) (assoc ε u x y)).2) := by
      simp only [assoc]; apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
    rw [hs, assoc_swap12 ε x u y]
    apply Prod.ext <;> simp [cdAdd]
  have hlin_r := congrArg (cdSmul r) hlin
  simp only [hsm_add] at hlin_r
  simp only [cd_add_left, cd_add_right, cd_smul_left, cd_smul_right, cd_one_mul, cd_mul_one,
    cd_pure_moufang_left ε u x y hu, hsm_add]
  apply Prod.ext
  · have h1 := congrArg Prod.fst hlin_r
    dsimp only [cdAdd, cdSmul] at h1 ⊢
    have hre2 : ∀ a b c d : H, a + b + (c + d) = a + (b + c) + d := fun a b c d => by abel
    rw [hre2, add_comm (r • (cdMul ε u (cdMul ε x y)).1), h1]; abel
  · have h2 := congrArg Prod.snd hlin_r
    dsimp only [cdAdd, cdSmul] at h2 ⊢
    have hre2 : ∀ a b c d : H, a + b + (c + d) = a + (b + c) + d := fun a b c d => by abel
    rw [hre2, add_comm (r • (cdMul ε u (cdMul ε x y)).2), h2]; abel

private lemma cd_moufang_right (ε : ℝ) (x y z : CD) :
    cdMul ε (cdMul ε (cdMul ε x z) y) z = cdMul ε x (cdMul ε z (cdMul ε y z)) := by
  have h := congrArg cdConj (cd_moufang_left ε (cdConj y) (cdConj x) (cdConj z))
  have hc : ∀ w : CD, cdConj (cdConj w) = w := fun ⟨a, b⟩ =>
    Prod.ext (h_star_star a) (neg_neg b)
  simpa only [cd_conj_mul, hc] using h

private lemma cd_moufang_mid (ε : ℝ) (x y z : CD) :
    cdMul ε (cdMul ε z x) (cdMul ε y z) = cdMul ε z (cdMul ε (cdMul ε x y) z) := by
  let r := z.1.re
  let u : CD := cdSub z (cdSmul r cdOne)
  have hu : u.1.re = 0 := by simp [u, cdSub, cdSmul, cdOne, q_re_sub, q_re_smul, q_re_one, r]
  have hz : z = cdAdd (cdSmul r cdOne) u := by
    apply Prod.ext <;> (simp only [u, cdAdd, cdSub, cdSmul, cdOne]; abel)
  rw [hz]
  simp only [cd_add_left, cd_add_right, cd_smul_left, cd_smul_right, cd_one_mul, cd_mul_one]
  have hpure : cdMul ε (cdMul ε u x) (cdMul ε y u) = cdMul ε u (cdMul ε (cdMul ε x y) u) := by
    apply cd_eq_of_sub_eq_zero
    rw [← cd_flex ε u (cdMul ε x y)]
    have hsplit : cdSub (cdMul ε (cdMul ε u x) (cdMul ε y u)) (cdMul ε (cdMul ε u (cdMul ε x y)) u) =
        cdSub (assoc ε u x y |> fun w => cdMul ε w u) (assoc ε (cdMul ε u x) y u) := by
      simp only [assoc, cd_sub_left]
      apply Prod.ext <;> (simp only [cdSub]; abel)
    rw [hsplit]
    -- Show [ux, y, u] = -u * [u, x, y]
    have h1 : assoc ε (cdMul ε u x) y u = (-(cdMul ε u (assoc ε u x y)).1, -(cdMul ε u (assoc ε u x y)).2) := by
      have ha : assoc ε (cdMul ε u x) y u = assoc ε u (cdMul ε u x) y := by
        calc assoc ε (cdMul ε u x) y u
            = (-(assoc ε u y (cdMul ε u x)).1, -(assoc ε u y (cdMul ε u x)).2) := by
                have := assoc_swap12 ε (cdMul ε u x) y u
                have := assoc_swap23 ε y (cdMul ε u x) u
                rw [assoc_swap12 ε (cdMul ε u x) y u, assoc_swap23 ε y (cdMul ε u x) u,
                  assoc_swap12 ε y u (cdMul ε u x)]
                simp only [neg_neg]
          _ = assoc ε u (cdMul ε u x) y := (assoc_swap23 ε u (cdMul ε u x) y).symm
      rw [ha]
      have hp := cd_add_eq_zero_iff.mp (cd_pure_assoc_mul ε u x y hu)
      have hx1 : (assoc ε u (cdMul ε u x) y).1 = -(cdMul ε u (assoc ε u x y)).1 := by
        have := congrArg Prod.fst hp; dsimp only at this; rw [this, neg_neg]
      have hx2 : (assoc ε u (cdMul ε u x) y).2 = -(cdMul ε u (assoc ε u x y)).2 := by
        have := congrArg Prod.snd hp; dsimp only at this; rw [this, neg_neg]
      exact Prod.ext hx1 hx2
    -- Show Re([u, x, y]) = 0 and Re(u * [u, x, y]) = 0, so [u, x, y] * u = -u * [u, x, y]
    have hre_a : (assoc ε u x y).1.re = 0 := by
      simp only [assoc, cdSub, q_re_sub, cd_re_assoc, sub_self]
    have hre_ua : (cdMul ε u (assoc ε u x y)).1.re = 0 := by
      change (cdMul ε u (cdSub (cdMul ε (cdMul ε u x) y) (cdMul ε u (cdMul ε x y)))).1.re = 0
      rw [cd_sub_right]; simp only [cdSub, q_re_sub]
      have h1' : (cdMul ε u (cdMul ε (cdMul ε u x) y)).1.re = (cdMul ε (cdMul ε u u) (cdMul ε x y)).1.re := by
        rw [← cd_re_assoc, ← cd_left_alt, cd_re_assoc]
      have h2' : (cdMul ε u (cdMul ε u (cdMul ε x y))).1.re = (cdMul ε (cdMul ε u u) (cdMul ε x y)).1.re :=
        (cd_re_assoc ε u u (cdMul ε x y)).symm
      rw [h1', h2', sub_self]
    have hac := cd_pure_anticomm ε u (assoc ε u x y) hu hre_a
    rw [hre_ua, mul_zero] at hac
    simp only [cdSmul, cdOne, zero_smul, smul_zero] at hac
    have h2 : cdMul ε (assoc ε u x y) u = (-(cdMul ε u (assoc ε u x y)).1, -(cdMul ε u (assoc ε u x y)).2) := by
      have := cd_add_eq_zero_iff.mp (by rw [cdAdd_comm]; exact hac)
      exact this
    dsimp only; rw [h1, h2, cdSub_self]
  rw [hpure]
  have hsq_s : ∀ (a : ℝ) (w : CD), cdSmul a (cdSmul a w) = cdSmul (a * a) w := fun a ⟨p, q⟩ =>
    Prod.ext (smul_smul a a p) (smul_smul a a q)
  have hsm_add : ∀ (a : ℝ) (w1 w2 : CD), cdSmul a (cdAdd w1 w2) = cdAdd (cdSmul a w1) (cdSmul a w2) :=
    fun a ⟨p1, q1⟩ ⟨p2, q2⟩ => Prod.ext (smul_add a p1 p2) (smul_add a q1 q2)
  have hcyc : assoc ε u x y = assoc ε x y u := by
    rw [assoc_swap12 ε u x y, assoc_swap23 ε x u y]
    apply Prod.ext <;> simp
  have hlin : cdAdd (cdMul ε x (cdMul ε y u)) (cdMul ε (cdMul ε u x) y) =
      cdAdd (cdMul ε (cdMul ε x y) u) (cdMul ε u (cdMul ε x y)) := by
    apply cd_eq_of_sub_eq_zero
    have hs : cdSub (cdAdd (cdMul ε x (cdMul ε y u)) (cdMul ε (cdMul ε u x) y))
        (cdAdd (cdMul ε (cdMul ε x y) u) (cdMul ε u (cdMul ε x y))) =
        cdSub (assoc ε u x y) (assoc ε x y u) := by
      simp only [assoc]; apply Prod.ext <;> (simp only [cdAdd, cdSub]; abel)
    rw [hs, hcyc, cdSub_self]
  have hlin_r := congrArg (cdSmul r) hlin
  simp only [hsm_add] at hlin_r
  simp only [cd_add_left, cd_add_right, cd_smul_left, cd_smul_right, hsq_s, hsm_add]
  have hf1 := congrArg Prod.fst hlin_r
  have hf2 := congrArg Prod.snd hlin_r
  apply Prod.ext
  · have hre : ∀ a b c d : H, a + b + (c + d) = a + (b + c) + d := fun a b c d => by abel
    dsimp only [cdAdd, cdSmul] at hf1 ⊢
    rw [hre, add_comm (r • (cdMul ε (cdMul ε u x) y).1), hf1]; abel
  · have hre : ∀ a b c d : H, a + b + (c + d) = a + (b + c) + d := fun a b c d => by abel
    dsimp only [cdAdd, cdSmul] at hf2 ⊢
    rw [hre, add_comm (r • (cdMul ε (cdMul ε u x) y).2), hf2]; abel

private lemma cd_finrank : Module.finrank ℝ CD = 8 := by
  let e : CD ≃ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun ⟨a, b⟩ => ![a.re, a.imI, a.imJ, a.imK, b.re, b.imI, b.imJ, b.imK]
      invFun := fun v => (⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext (h_ext rfl rfl rfl rfl) (h_ext rfl rfl rfl rfl)
      right_inv := fun v => by funext i; fin_cases i <;> rfl
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by funext i; fin_cases i <;> rfl
      map_smul' := fun r ⟨a, b⟩ => by funext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end OMA.P_mo_430992

open OMA.P_mo_430992 OMA.S_mo_430992 in
theorem OMA.solution : type_of% @OMA.S_mo_430992.main := by
  refine ⟨cd_norm_mul, cd_conj_mul,
    fun ε x y => ⟨cd_left_alt ε x y, cd_right_alt ε x y, cd_flex ε x y⟩,
    fun ε x y z => ⟨cd_moufang_mid ε x y z, cd_moufang_left ε x y z, cd_moufang_right ε x y z⟩,
    cd_quad, ?_, ?_, ?_, ?_, ?_⟩
  · -- Non-associativity for both ε = -1 and ε = 1
    let iH : H := ⟨0, 1, 0, 0⟩; let jH : H := ⟨0, 0, 1, 0⟩; let o0 : H := 0; let o1 : H := 1
    have hiH : iH.re = 0 ∧ iH.imI = 1 ∧ iH.imJ = 0 ∧ iH.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hjH : jH.re = 0 ∧ jH.imI = 0 ∧ jH.imJ = 1 ∧ jH.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have ho0 : o0.re = 0 ∧ o0.imI = 0 ∧ o0.imJ = 0 ∧ o0.imK = 0 := ⟨q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero⟩
    have ho1 : o1.re = 1 ∧ o1.imI = 0 ∧ o1.imJ = 0 ∧ o1.imK = 0 := ⟨q_re_one, q_imI_one, q_imJ_one, q_imK_one⟩
    have he1 : e1 = (iH, o0) := rfl; have he2 : e2 = (jH, o0) := rfl; have he4 : e4 = (o0, o1) := rfl
    constructor <;> (
      intro h; rw [he1, he2, he4] at h
      have h1 := congrArg (fun x : CD => x.2.imK) h
      simp only [cdMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
        q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul,
        q_re_add, q_imI_add, q_imJ_add, q_imK_add,
        q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul,
        hiH.1, hiH.2.1, hiH.2.2.1, hiH.2.2.2,
        hjH.1, hjH.2.1, hjH.2.2.1, hjH.2.2.2,
        ho0.1, ho0.2.1, ho0.2.2.1, ho0.2.2.2,
        ho1.1, ho1.2.1, ho1.2.2.1, ho1.2.2.2] at h1
      norm_num at h1)
  · rintro ⟨a, b⟩
    have ha := h_normSq_nonneg a; have hb := h_normSq_nonneg b
    refine ⟨by simp [cdNorm]; linarith, ?_⟩
    constructor
    · intro h; simp [cdNorm] at h
      exact Prod.ext ((h_normSq_eq_zero a).mp (by linarith)) ((h_normSq_eq_zero b).mp (by linarith))
    · rintro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [cdNorm, hNormSq, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]
  · intro x hx
    have hn_pos : 0 < cdNorm (-1) x := by
      rcases x with ⟨a, b⟩
      have ha := h_normSq_nonneg a; have hb := h_normSq_nonneg b
      have hne : hNormSq a ≠ 0 ∨ hNormSq b ≠ 0 := by
        by_contra hc; push Not at hc
        exact hx (Prod.ext ((h_normSq_eq_zero a).mp hc.1) ((h_normSq_eq_zero b).mp hc.2))
      simp [cdNorm]
      rcases hne with h | h
      · exact by linarith [lt_of_le_of_ne ha (Ne.symm h)]
      · exact by linarith [lt_of_le_of_ne hb (Ne.symm h)]
    have hmul_conj : cdMul (-1) x (cdConj x) = cdSmul (cdNorm (-1) x) cdOne := by
      rcases x with ⟨a, b⟩
      apply Prod.ext
      · simp only [cdMul, cdConj, cdSmul, cdNorm, cdOne, h_star_neg, neg_mul, mul_neg,
          smul_neg, h_mul_star, h_star_mul_self, neg_one_smul, neg_neg, sub_neg_eq_add, one_mul]
        rw [← add_smul]
      · simp only [cdMul, cdConj, cdSmul, cdNorm, cdOne, h_star_star, neg_mul, smul_zero]
        abel
    have hconj_mul : cdMul (-1) (cdConj x) x = cdSmul (cdNorm (-1) x) cdOne := by
      rcases x with ⟨a, b⟩
      apply Prod.ext
      · simp only [cdMul, cdConj, cdSmul, cdNorm, cdOne, neg_mul, mul_neg,
          smul_neg, h_mul_star, h_star_mul_self, neg_one_smul, neg_neg, sub_neg_eq_add, one_mul]
        rw [← add_smul]
      · simp only [cdMul, cdConj, cdSmul, cdNorm, cdOne, neg_mul, smul_zero]
        abel
    have hsm : ∀ (r s : ℝ), cdSmul r (cdSmul s cdOne) = cdSmul (r * s) cdOne := fun r s =>
      Prod.ext (smul_smul r s 1) (smul_smul r s 0)
    constructor
    · rw [cd_smul_right, hmul_conj, hsm, inv_mul_cancel₀ (ne_of_gt hn_pos)]
      exact Prod.ext (one_smul _ _) (one_smul _ _)
    · rw [cd_smul_left, hconj_mul, hsm, inv_mul_cancel₀ (ne_of_gt hn_pos)]
      exact Prod.ext (one_smul _ _) (one_smul _ _)
  · dsimp only
    let o0 : H := 0; let o1 : H := 1
    have ho0 : o0.re = 0 ∧ o0.imI = 0 ∧ o0.imJ = 0 ∧ o0.imK = 0 := ⟨q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero⟩
    have ho1 : o1.re = 1 ∧ o1.imI = 0 ∧ o1.imJ = 0 ∧ o1.imK = 0 := ⟨q_re_one, q_imI_one, q_imJ_one, q_imK_one⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg (fun x : CD => x.1.re) h; simp [q_re_one, q_re_zero] at this
    · intro h; have := congrArg (fun x : CD => x.1.re) h; simp [q_re_one, q_re_zero] at this
    · simp [cdNorm, hNormSq, q_re_one, q_imI_one, q_imJ_one, q_imK_one]
    · simp [cdNorm, hNormSq, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg, q_re_one, q_imI_one, q_imJ_one, q_imK_one]
    · apply Prod.ext <;> refine h_ext ?_ ?_ ?_ ?_ <;>
        (simp only [cdMul, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
          q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, q_re_add, q_imI_add, q_imJ_add, q_imK_add,
          q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg, q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul,
          q_re_one, q_imI_one, q_imJ_one, q_imK_one, q_re_zero, q_imI_zero, q_imJ_zero, q_imK_zero]; norm_num)
    · intro h; have := congrArg (fun x : CD => x.1.re) h; simp [cdSmul, q_re_smul, q_re_one, q_re_zero] at this
    · intro h; have := congrArg (fun x : CD => x.1.re) h; simp [cdSmul, cdOne, q_re_smul, q_re_one] at this
    · apply Prod.ext <;> refine h_ext ?_ ?_ ?_ ?_ <;>
        (simp only [cdMul, cdSmul, q_re_star, q_imI_star, q_imJ_star, q_imK_star,
          q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, q_re_add, q_imI_add, q_imJ_add, q_imK_add,
          q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul,
          q_re_one, q_imI_one, q_imJ_one, q_imK_one]; norm_num)
  · exact ⟨cd_finrank, by rw [Module.finrank_prod, cd_finrank]⟩
