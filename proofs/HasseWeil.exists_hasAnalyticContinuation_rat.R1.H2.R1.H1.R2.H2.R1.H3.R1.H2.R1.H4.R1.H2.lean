import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Residual Frobenius polynomials of elliptic curves

Use the addition law on abscissae to establish the quadratic
degree formula, the torsion count in characteristic zero and the
characteristic polynomial of Frobenius over a finite field. In the
scalar case, compare the kernel sizes for two integer lifts of the
same residue class.

A finite Galois field contains all the torsion coordinates. At each
good prime away from the torsion order, the inverse abscissa of an
nth multiple has leading coefficient n squared at the origin. This
excludes nonzero torsion in the kernel of reduction. Specialisation
intertwines each Frobenius lift with the finite-field map, so the
trace and determinant follow in the chosen basis.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/49322380f1b697a7addb00dd053a68d9a40288f9/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean

open NumberField WeierstrassCurve
open scoped Classical
noncomputable section
namespace ResidualCurve

section
open Polynomial Filter

/-! ## The symmetric square of the projective line -/

section
variable {R : Type} [CommRing R]

def sym (v w : R × R) : R × R × R :=
  (v.1*w.1, v.1*w.2+v.2*w.1, v.2*w.2)

def bi (W : Affine R) (v : R × R × R) : R × R × R :=
  let s := v.1
  let t := v.2.1
  let u := v.2.2
  (s^2-W.b₄*s*u-W.b₆*t*u-W.b₈*u^2,
    2*t*s+W.b₂*s*u+W.b₄*t*u+W.b₆*u^2, t^2-4*s*u)

lemma sym_smul (a b : R) (v w : R × R) :
    sym (a • v) (b • w) = (a*b) • sym v w := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,Prod.smul_mk]
  congr 1 <;> first | ring1 | congr 1 <;> ring1

lemma bi_smul (W : Affine R) (a : R) (v : R × R × R) :
    bi W (a • v) = a^2 • bi W v := by
  simp only [bi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,Prod.smul_mk]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

lemma bi_nonzero (W : Affine R) [W.IsElliptic] [IsReduced R] (v : R × R × R) (hv : v ≠ 0) :
    bi W v ≠ 0 := by
  have hx : ![v.1,v.2.1,v.2.2] ≠ 0 := by
    intro h
    apply hv
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  intro he
  apply W.addSubMap_ne_zero hx
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun v : R × R × R => v.2.1) he
  have h₃ := congrArg (fun v : R × R × R => v.2.2) he
  simp only [bi,Prod.fst_zero,Prod.snd_zero] at h₁ h₂ h₃
  funext i
  fin_cases i <;> simp [addSubMap,h₁,h₂,h₃]

def vec {W : Affine R} (P : W.Point) : R × R := (P.xRep 0, P.xRep 1)

@[simp] lemma vec_zero {W : Affine R} : vec (0 : W.Point) = (1,0) := rfl
@[simp] lemma vec_some {W : Affine R} {x y : R} (h : W.Nonsingular x y) :
    vec (Affine.Point.some x y h) = (x,1) := rfl
@[simp] lemma vec_neg {W : Affine R} (P : W.Point) : vec (-P) = vec P := by
  simp only [vec,Affine.Point.xRep_neg]

end

section
variable {K : Type} [Field K] (W : Affine K)

def core (x u : K) : K :=
  x*u*(x+u)+2*W.a₂*x*u+W.a₄*(x+u)+2*W.a₆

def num (x u y v : K) : K :=
  core W x u - (2*y*v+(W.a₁*x+W.a₃)*v+(W.a₁*u+W.a₃)*y)

lemma ee_num {x u y v : K} (hy : W.Equation x y) (hv : W.Equation u v) (hx : x ≠ u) :
    (x-u)^2 * W.addX x u (W.slope x u y v) = num W x u y v := by
  rw [Affine.addX, Affine.slope_of_X_ne hx]
  rw [Affine.equation_iff] at hy hv
  unfold num core
  have h := sub_ne_zero.mpr hx
  field_simp
  linear_combination hy + hv

lemma ee_num_sum (x u y v : K) :
    num W x u y v + num W x u y (W.negY u v) =
      2*(x+u)*(x*u)+W.b₂*(x*u)+W.b₄*(x+u)+W.b₆ := by
  unfold num core Affine.negY b₂ b₄ b₆
  ring

set_option maxHeartbeats 650000 in
lemma ee_num_mul {x u y v : K} (hy : W.Equation x y) (hv : W.Equation u v) :
    num W x u y v * num W x u y (W.negY u v) =
      (x-u)^2 * ((x*u)^2-W.b₄*(x*u)-W.b₆*(x+u)-W.b₈) := by
  let t := W.a₁*x+W.a₃
  let l := W.a₁*u+W.a₃
  let z := core W x u
  have he : num W x u y v * num W x u y (W.negY u v) =
      z*(z+t*l) - (4*(y^2+t*y)*(v^2+l*v)+l^2*(y^2+t*y)+t^2*(v^2+l*v)) := by
    change (z - (2*y*v+t*v+l*y)) * (z - (2*y*W.negY u v+t*W.negY u v+l*y)) = _
    rw [show W.negY u v = -v-l by dsimp only [l,Affine.negY]; ring]
    ring
  rw [he, show y^2+t*y = x^3+W.a₂*x^2+W.a₄*x+W.a₆ by
      dsimp only [t]; rw [add_mul,← add_assoc]; exact (Affine.equation_iff ..).mp hy]
  rw [show v^2+l*v = u^3+W.a₂*u^2+W.a₄*u+W.a₆ by
      dsimp only [l]; rw [add_mul,← add_assoc]; exact (Affine.equation_iff ..).mp hv]
  unfold z core t l b₄ b₆ b₈
  ring
end

section
variable {K : Type} [Field K] (W : Affine K)

lemma ee_double_den {x y : K} (hy : W.Equation x y) :
    (y-W.negY x y)^2 = 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ := by
  rw [Affine.equation_iff] at hy
  unfold Affine.negY b₂ b₄ b₆
  linear_combination 4*hy

lemma ee_double_num {x y : K} (hy : W.Equation x y) (hn : y ≠ W.negY x y) :
    (y-W.negY x y)^2 * W.addX x x (W.slope x x y y) =
      x^4-W.b₄*x^2-2*W.b₆*x-W.b₈ := by
  rw [Affine.addX,Affine.slope_of_Y_ne rfl hn]
  have h := sub_ne_zero.mpr hn
  field_simp
  rw [Affine.equation_iff] at hy
  unfold Affine.negY b₄ b₆ b₈
  linear_combination -(W.a₁^2 + 4*(W.a₂+2*x))*hy
end

section
variable {K : Type} [Field K] (W : Affine K)
open Affine.Point

lemma ee_sum_diff {x u y v : K} (hy : W.Nonsingular x y) (hv : W.Nonsingular u v)
    (hx : x ≠ u) :
    let P := Affine.Point.some _ _ hy
    let Q := Affine.Point.some _ _ hv
    bi W (sym (vec P) (vec Q)) = (x-u)^2 • sym (vec (P+Q)) (vec (P-Q)) := by
  intro P Q
  have ha := ee_num W hy.1 hv.1 hx
  have hb := ee_num W hy.1 ((W.equation_neg u v).mpr hv.1) hx
  have he := ee_num_mul W hy.1 hv.1
  have hs := ee_num_sum W x u y v
  rw [← ha,← hb] at he hs
  have h₀ := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  rw [sub_eq_add_neg P Q]
  dsimp only [P,Q]
  rw [neg_some,add_of_X_ne hx,add_of_X_ne hx]
  simp only [vec_some,sym,bi,mul_one,one_mul,one_pow,Prod.smul_mk,smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply mul_left_cancel₀ h₀
    dsimp only
    linear_combination -he
  · dsimp only
    linear_combination -hs
  · dsimp only
    ring

lemma ee_dup [W.IsElliptic] (P : W.Point) :
    ∃ r : K, r ≠ 0 ∧ bi W (sym (vec P) (vec P)) = r • sym (vec (P+P)) (vec (P-P)) := by
  rw [sub_self,vec_zero]
  cases P with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    simp [← zero_def,bi,sym]
  | some x y h =>
    have hd := ee_double_den W h.1
    by_cases hn : y = W.negY x y
    · let r := x^4-W.b₄*x^2-2*W.b₆*x-W.b₈
      have he : bi W (sym (x,1) (x,1)) = (r,0,0) := by
        rw [sub_eq_zero.mpr hn,zero_pow (by decide : (2:ℕ) ≠ 0)] at hd
        dsimp only [bi,sym,r]
        exact Prod.ext (by dsimp only; ring)
          (Prod.ext (by dsimp only; linear_combination -hd) (by dsimp only; ring))
      have hr : r ≠ 0 := by
        intro hz
        apply bi_nonzero W (sym (x,1) (x,1)) (by simp [sym])
        rw [he,hz]; rfl
      refine ⟨r,hr,?_⟩
      rw [add_self_of_Y_eq hn,vec_some,vec_zero,he]
      simp [sym]
    · refine ⟨(y-W.negY x y)^2,pow_ne_zero 2 (sub_ne_zero.mpr hn),?_⟩
      have he := ee_double_num W h.1 hn
      rw [add_self_of_Y_ne hn]
      simp only [vec_some,sym,bi,Prod.smul_mk,smul_eq_mul]
      exact Prod.ext (by dsimp only; linear_combination -he)
        (Prod.ext (by dsimp only; linear_combination -hd) (by dsimp only; ring))
end

lemma ee_addition {K : Type} [Field K] {W : Affine K} [W.IsElliptic] (P Q : W.Point) :
    ∃ r : K, r ≠ 0 ∧ bi W (sym (vec P) (vec Q)) = r • sym (vec (P+Q)) (vec (P-Q)) := by
  rcases eq_or_ne P Q with he|he
  · subst Q
    exact ee_dup W P
  by_cases hn : P = -Q
  · subst P
    obtain ⟨r,hr,h⟩ := ee_dup W Q
    refine ⟨r,hr,?_⟩
    rw [vec_neg,h,sub_self,neg_add_cancel,show -Q-Q = -(Q+Q) by abel,vec_neg]
    simp [sym,mul_comm,add_comm]
  cases P with
  | zero =>
    cases Q <;> refine ⟨1,one_ne_zero,?_⟩ <;>
      simp [← Affine.Point.zero_def,bi,sym] <;> ring_nf <;> simp
  | some x y hy =>
    cases Q with
    | zero =>
      refine ⟨1,one_ne_zero,?_⟩
      simp [← Affine.Point.zero_def,bi,sym]
      ring_nf
      simp
    | some u v hv =>
      have hx : x ≠ u := by
        intro hx
        subst u
        rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with h|h
        · subst y; exact he rfl
        · subst y; exact hn rfl
      exact ⟨(x-u)^2,pow_ne_zero 2 (sub_ne_zero.mpr hx),ee_sum_diff W hy hv hx⟩

/-! ## Degrees and leading coefficients -/

/-- A degree bound together with the coefficient at that bound. -/
structure AtDeg {K : Type} [Field K] (p : K[X]) (d : ℕ) (a : K) : Prop where
  le : p.natDegree ≤ d
  val : p.coeff d = a

section
variable {K : Type} [Field K] {p q : K[X]} {n m : ℕ} {x y : K}

namespace AtDeg

lemma add (h : AtDeg p n x) (g : AtDeg q n y) : AtDeg (p+q) n (x+y) :=
  ⟨(natDegree_add_le ..).trans (max_le h.le g.le),by rw [coeff_add,h.val,g.val]⟩

lemma sub (h : AtDeg p n x) (g : AtDeg q n y) : AtDeg (p-q) n (x-y) :=
  ⟨(natDegree_sub_le ..).trans (max_le h.le g.le),by rw [coeff_sub,h.val,g.val]⟩

lemma scale (a : K) (h : AtDeg p n x) : AtDeg (C a * p) n (a*x) :=
  ⟨(natDegree_C_mul_le ..).trans h.le,by rw [coeff_C_mul,h.val]⟩

lemma mul (h : AtDeg p n x) (g : AtDeg q m y) : AtDeg (p*q) (n+m) (x*y) :=
  ⟨(natDegree_mul_le).trans (Nat.add_le_add h.le g.le),by
    rw [coeff_mul_add_eq_of_natDegree_le h.le g.le,h.val,g.val]⟩

lemma nonzero (h : AtDeg p n x) (he : x ≠ 0) : p ≠ 0 := by
  intro e
  exact he (h.val.symm.trans (by rw [e,coeff_zero]))

lemma degree (h : AtDeg p n x) (he : x ≠ 0) : p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero h.le (h.val.symm ▸ he)

lemma cancel (hp : AtDeg p n 1) (hm : AtDeg (p*q) (n+m) x) : AtDeg q m x := by
  have hq : q.natDegree ≤ m := by
    by_cases hq : q = 0
    · simp [hq]
    have h := hm.le
    rw [natDegree_mul (hp.nonzero one_ne_zero) hq,hp.degree one_ne_zero] at h
    omega
  exact ⟨hq,by simpa only [coeff_mul_add_eq_of_natDegree_le hp.le hq,hp.val,one_mul] using hm.val⟩

end AtDeg

end

section
variable {K : Type} [Field K]

structure PairAt (v : K[X] × K[X]) (n : ℕ) (x : K) : Prop where
  a : AtDeg v.1 n 1
  b : AtDeg v.2 n 0
  w : AtDeg (X*v.2) n x

structure TripleAt (v : K[X] × K[X] × K[X]) (n : ℕ) (x : K) : Prop where
  s : AtDeg v.1 n 1
  t : AtDeg v.2.1 n 0
  u : AtDeg v.2.2 n 0
  w : AtDeg (X*v.2.1) n x
  z : AtDeg (X*v.2.2) n 0

lemma PairAt.symm {v w : K[X] × K[X]} {m n : ℕ} {a b : K} (hv : PairAt v m a)
    (hw : PairAt w n b) : TripleAt (sym v w) (m+n) (a+b) := by
  dsimp only [sym]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [one_mul] using hv.a.mul hw.a
  · simpa only [zero_mul,one_mul,zero_add] using (hv.a.mul hw.b).add (hv.b.mul hw.a)
  · simpa only [zero_mul] using hv.b.mul hw.b
  · rw [mul_add,mul_left_comm X v.1,← mul_assoc X v.2]
    simpa only [one_mul,mul_one,add_comm b a] using (hv.a.mul hw.w).add (hv.w.mul hw.a)
  · rw [← mul_assoc X v.2]
    simpa only [mul_zero] using hv.w.mul hw.b

lemma TripleAt.take {v w : K[X] × K[X]} {m n : ℕ} {a b : K} (hv : PairAt v m a)
    (ht : TripleAt (sym v w) (m+n) b) : PairAt w n (b-a) := by
  have h₁ := hv.a.cancel ht.s
  refine ⟨h₁,hv.a.cancel ?_,hv.a.cancel ?_⟩
  · have h := ht.t.sub (hv.b.mul h₁)
    dsimp only [sym] at h
    simpa only [add_sub_cancel_right,zero_mul,sub_zero] using h
  · have h := ht.w.sub (hv.w.mul h₁)
    dsimp only [sym] at h
    rw [mul_add,mul_left_comm X v.1,← mul_assoc X v.2,add_sub_cancel_right,mul_one] at h
    exact h

end

section
variable {K : Type} [Field K]

set_option maxHeartbeats 650000 in
lemma TripleAt.quad (W : Affine K) {v : K[X] × K[X] × K[X]} {n : ℕ} {a : K}
    (h : TripleAt v n a) :
    TripleAt (bi (W.map (C : K →+* K[X])) v) (2*n) (2*a) := by
  have trans (p q : K[X]) (a : K) (hp : AtDeg p (n+n) a) (he : p = q) : AtDeg q (n+n) a := he ▸ hp
  rw [two_mul n]
  dsimp only [bi]
  simp only [map_b₂,map_b₄,map_b₆,map_b₈]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [sq,mul_assoc,zero_mul,mul_zero,one_mul,sub_zero] using
      (((h.s.mul h.s).sub ((h.s.mul h.u).scale W.b₄)).sub
        ((h.t.mul h.u).scale W.b₆)).sub ((h.u.mul h.u).scale W.b₈)
  · simpa only [sq,mul_assoc,zero_mul,mul_zero,one_mul,add_zero,map_ofNat] using
      ((((h.t.mul h.s).scale 2).add ((h.s.mul h.u).scale W.b₂)).add
        ((h.t.mul h.u).scale W.b₄)).add ((h.u.mul h.u).scale W.b₆)
  · simpa only [sq,mul_assoc,zero_mul,mul_zero,sub_zero,map_ofNat] using
      (h.t.mul h.t).sub ((h.s.mul h.u).scale 4)
  · have hh := ((((h.w.mul h.s).scale 2).add ((h.s.mul h.z).scale W.b₂)).add
      ((h.t.mul h.z).scale W.b₄)).add ((h.u.mul h.z).scale W.b₆)
    simp only [map_ofNat,mul_one,mul_zero,add_zero] at hh
    exact trans _ _ _ hh (by ring)
  · have hh := (h.w.mul h.t).sub ((h.s.mul h.z).scale 4)
    simp only [map_ofNat,mul_zero,sub_zero] at hh
    exact trans _ _ _ hh (by ring)

end

section
variable {R : Type} [CommRing R]

def recover (r j : R) (v : R × R) (t : R × R × R) : R × R :=
  ((r^2*v.1+2*r*j*v.2)*t.1+j^2*(v.2*t.2.1-v.1*t.2.2),
   (j^2*v.2+2*r*j*v.1)*t.2.2+r^2*(v.1*t.2.1-v.2*t.1))

lemma sym_comm (v w : R × R) : sym v w = sym w v := by
  dsimp only [sym]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

lemma ee_recover {r j : R} (v w : R × R) (h : r*v.1+j*v.2 = 1) :
    recover r j v (sym v w) = w := by
  calc
    _ = ((r*v.1+j*v.2)^2) • w := by
      simp only [recover,sym]
      exact Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; ring)
        (by simp only [Prod.smul_snd, smul_eq_mul]; ring)
    _ = w := by rw [h,one_pow,one_smul]

end

section
variable {K : Type} [Field K]

def e₂ (x : K) (v : K[X] × K[X]) := (v.1.eval x,v.2.eval x)
def e₃ (x : K) (v : K[X] × K[X] × K[X]) := (v.1.eval x,v.2.1.eval x,v.2.2.eval x)

lemma eval_sym (x : K) (v w : K[X] × K[X]) : e₃ x (sym v w) = sym (e₂ x v) (e₂ x w) := by
  simp [sym,e₂,e₃]

lemma eval_recover (x : K) (r j : K[X]) (v : K[X] × K[X]) (t : K[X] × K[X] × K[X]) :
    e₂ x (recover r j v t) = recover (r.eval x) (j.eval x) (e₂ x v) (e₃ x t) := by
  simp [recover,e₂,e₃]

lemma eval_bi (W : Affine K) (x : K) (v : K[X] × K[X] × K[X]) :
    e₃ x (bi (W.map (C : K →+* K[X])) v) = bi W (e₃ x v) := by
  simp [bi,e₃]

end

/-! ## The two points over a generic abscissa -/

lemma ee_has_y {K : Type} [Field K] [IsAlgClosed K] (W : Affine K) [W.IsElliptic]
    (x : K) : ∃ y : K, W.Nonsingular x y := by
  have hd : (W.polynomial.map (evalRingHom x)).degree ≠ 0 := by
    rw [Monic.degree_map Affine.monic_polynomial, Affine.degree_polynomial]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨y, Affine.equation_iff_nonsingular.mp ?_⟩
  change evalRingHom x (W.polynomial.eval (C y)) = 0
  rw [← eval_map_apply, coe_evalRingHom, eval_C]
  exact hy

lemma ee_two_y {K : Type} [Field K] [IsAlgClosed K] (W : Affine K) [W.IsElliptic] :
    ∀ᶠ x in (cofinite : Filter K), ∀ y : K, W.Nonsingular x y → y ≠ W.negY x y := by
  have hn : W.Ψ₂Sq ≠ 0 := by
    intro h
    rw [Ψ₂Sq_eq, Cubic.toPoly_eq_zero_iff] at h
    have h4 : (4 : K) = 0 := congrArg Cubic.a h
    have hb₂ : W.b₂ = 0 := congrArg Cubic.b h
    have hb₆ : W.b₆ = 0 := congrArg Cubic.d h
    have h8 : (8 : K) = 0 := by linear_combination 2 * h4
    apply W.isUnit_Δ.ne_zero
    simp [Δ, hb₂, hb₆, h8]
  filter_upwards [(Polynomial.finite_setOfPred_isRoot hn).eventually_cofinite_notMem] with x hx
  intro y hy he
  apply hx
  change W.Ψ₂Sq.eval x = 0
  have hw : W.Equation x y := hy.1
  rw [Affine.equation_iff'] at hw
  rw [Affine.negY] at he
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_C, eval_pow, eval_X, b₂, b₄, b₆]
  linear_combination (2 * y + W.a₁ * x + W.a₃) * he - 4 * hw

section
variable {K : Type} [Field K]

def Sound (v : K[X] × K[X]) : Prop := ∀ x : K, e₂ x v ≠ 0

lemma Sound.coprime [IsAlgClosed K] {v : K[X] × K[X]} (h : Sound v) :
    IsCoprime v.1 v.2 := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K v.1 v.2).mpr
  intro x
  refine not_and_or.mp ?_
  rintro ⟨ha,hb⟩
  apply h x
  simp only [coe_aeval_eq_eval] at ha hb
  exact Prod.ext ha hb

lemma sym_ne_zero {v w : K × K} (hv : v ≠ 0) (hw : w ≠ 0) : sym v w ≠ 0 := by
  intro h
  have h₁ : v.1*w.1 = 0 := congrArg Prod.fst h
  have h₂ : v.1*w.2+v.2*w.1 = 0 := congrArg (fun u => u.2.1) h
  have h₃ : v.2*w.2 = 0 := congrArg (fun u => u.2.2) h
  rcases mul_eq_zero.mp h₁ with ha|ha
  · have hb : v.2 ≠ 0 := fun h => hv (Prod.ext ha h)
    rw [ha,zero_mul,zero_add] at h₂
    exact hw (Prod.ext ((mul_eq_zero.mp h₂).resolve_left hb) ((mul_eq_zero.mp h₃).resolve_left hb))
  · have hb : w.2 ≠ 0 := fun h => hw (Prod.ext ha h)
    rw [ha,mul_zero,add_zero] at h₂
    exact hv (Prod.ext ((mul_eq_zero.mp h₂).resolve_right hb) ((mul_eq_zero.mp h₃).resolve_right hb))

lemma e₃_eq [Infinite K] (v w : K[X] × K[X] × K[X])
    (h : ∀ᶠ x in (cofinite : Filter K), e₃ x v = e₃ x w) : v = w := by
  have he (p q : K[X]) (hh : ∀ᶠ x in (cofinite : Filter K), p.eval x = q.eval x) : p = q :=
    Polynomial.eq_of_infinite_eval_eq p q (Set.infinite_of_finite_compl (mem_cofinite.mp hh))
  exact Prod.ext (he _ _ (h.mono fun _ a => congrArg Prod.fst a))
    (Prod.ext (he _ _ (h.mono fun _ a => congrArg (fun v => v.2.1) a))
      (he _ _ (h.mono fun _ a => congrArg (fun v => v.2.2) a)))

variable {W : Affine K}

def Represents (f : W.Point →+ W.Point) (v : K[X] × K[X]) : Prop :=
  ∀ᶠ x in (cofinite : Filter K), ∀ (y : K) (h : W.Nonsingular x y),
    ∃ c : K, c ≠ 0 ∧ e₂ x v = c • vec (f (Affine.Point.some x y h))

def Degree (f : W.Point →+ W.Point) (d : ℤ) (w : K) : Prop :=
  ∃ (n : ℕ) (v : K[X] × K[X]), d = n ∧ PairAt v n w ∧ Sound v ∧ Represents f v
end

/-! ## The parallelogram identity -/

section
variable {K : Type} [Field K] [IsAlgClosed K] {W : Affine K} [W.IsElliptic]
  {f g : W.Point →+ W.Point}

private lemma ee_proportional {a b v : K[X] × K[X]}
    (ha : Represents f a) (hb : Represents g b) (hv : Represents (f-g) v) :
    ∀ᶠ x in (cofinite : Filter K), ∀ (y : K) (h : W.Nonsingular x y),
    ∃ c : K, c ≠ 0 ∧ e₃ x (bi (W.map (C : K →+* K[X])) (sym a b)) =
      sym (e₂ x v) (c • vec ((f+g) (Affine.Point.some x y h))) := by
  filter_upwards [ha,hb,hv] with x haa hbb hvv
  intro y h
  let P := Affine.Point.some _ _ h
  obtain ⟨r,hr,he⟩ := ee_addition (f P) (g P)
  obtain ⟨u,hu,eu⟩ := haa y h
  obtain ⟨s,hs,es⟩ := hbb y h
  obtain ⟨t,ht,et⟩ := hvv y h
  refine ⟨(u*s)^2*r/t,div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hu hs)) hr) ht,?_⟩
  rw [eval_bi,eval_sym,eu,es,et,sym_smul,bi_smul,sym_smul,mul_div_cancel₀ _ ht]
  change (u*s)^2 • bi W (sym (vec (f P)) (vec (g P))) =
    ((u*s)^2*r) • sym (vec (f P - g P)) (vec (f P + g P))
  rw [he,smul_smul,sym_comm]

private lemma ee_factor {a b v : K[X] × K[X]}
    (ha : Represents f a) (hb : Represents g b) (hv : Represents (f-g) v)
    (sa : Sound a) (sb : Sound b) (sv : Sound v) :
    ∃ w, Represents (f+g) w ∧ Sound w ∧
      sym v w = bi (W.map (C : K →+* K[X])) (sym a b) := by
  let T := bi (W.map (C : K →+* K[X])) (sym a b)
  obtain ⟨r,j,hr⟩ := sv.coprime
  let w := recover r j v T
  have hh (x : K) : r.eval x * (e₂ x v).1 + j.eval x * (e₂ x v).2 = 1 := by
    simpa only [e₂,eval_add,eval_mul,eval_one] using congrArg (Polynomial.eval x) hr
  have hx (x : K) (z : K × K) (h : e₃ x T = sym (e₂ x v) z) : e₂ x w = z := by
    unfold w
    rw [eval_recover,h,ee_recover _ _ (hh x)]
  have he : sym v w = T := by
    apply e₃_eq
    filter_upwards [ee_proportional ha hb hv] with x hg
    obtain ⟨y,hy⟩ := ee_has_y W x
    obtain ⟨c,_,ec⟩ := hg y hy
    rw [eval_sym,hx x _ ec]
    exact ec.symm
  refine ⟨w,?_,?_,he⟩
  · filter_upwards [ee_proportional ha hb hv] with x hg
    intro y h
    obtain ⟨c,hc,ec⟩ := hg y h
    exact ⟨c,hc,hx x _ ec⟩
  · intro x hz
    apply bi_nonzero W _ (sym_ne_zero (sa x) (sb x))
    rw [← eval_sym,← eval_bi]
    change e₃ x T = 0
    rw [← he,eval_sym,hz]
    simp [sym]

lemma Degree.add {d e r : ℤ} {a b c : K} (hf : Degree f d a) (hg : Degree g e b)
    (hh : Degree (f-g) r c) : Degree (f+g) (2*(d+e)-r) (2*(a+b)-c) := by
  obtain ⟨m,v,rfl,hv,sv,fv⟩ := hf
  obtain ⟨n,w,rfl,hw,sw,gw⟩ := hg
  obtain ⟨l,u,rfl,hu,su,du⟩ := hh
  obtain ⟨t,ht,st,et⟩ := ee_factor fv gw du sv sw su
  have h := (hv.symm hw).quad W
  rw [← et] at h
  have hlt : (u.1*t.1).natDegree = 2*(m+n) := h.s.degree one_ne_zero
  have hu' : u.1*t.1 ≠ 0 := h.s.nonzero one_ne_zero
  rw [natDegree_mul (hu.a.nonzero one_ne_zero) (right_ne_zero_of_mul hu'),
    hu.a.degree one_ne_zero] at hlt
  refine ⟨t.1.natDegree,t,by omega,TripleAt.take hu ?_,st,ht⟩
  rwa [hlt]
end

section
variable {K : Type} [Field K] {W : Affine K}

lemma ee_zero (W : Affine K) : Degree (0 : W.Point →+ W.Point) 0 0 := by
  refine ⟨0,(1,0),by simp,?_,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> simp [coeff_one]
  · intro x
    simp [e₂]
  · exact Eventually.of_forall fun x y h => ⟨1,one_ne_zero,by simp [e₂]⟩

lemma ee_id (W : Affine K) : Degree (AddMonoidHom.id W.Point) 1 1 := by
  refine ⟨1,(X,1),by simp,?_,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> simp [coeff_one]
  · intro x
    simp [e₂]
  · exact Eventually.of_forall fun x y h => ⟨1,one_ne_zero,by simp [e₂]⟩

lemma Degree.neg {f : W.Point →+ W.Point} {n : ℤ} {w : K} (h : Degree f n w) :
    Degree (-f) n w := by
  obtain ⟨m,v,hn,hv,hs,hr⟩ := h
  refine ⟨m,v,hn,hv,hs,?_⟩
  filter_upwards [hr] with x hx
  intro y hy
  simpa only [AddMonoidHom.neg_apply,vec_neg] using hx y hy

lemma Degree.sub [IsAlgClosed K] [W.IsElliptic] {f g : W.Point →+ W.Point}
    {d e r : ℤ} {a b c : K} (hf : Degree f d a) (hg : Degree g e b)
    (hh : Degree (f+g) r c) : Degree (f-g) (2*(d+e)-r) (2*(a+b)-c) := by
  rw [sub_eq_add_neg f g]
  exact hf.add hg.neg (by rw [sub_neg_eq_add]; exact hh)
end

/-! ## The number of distinct roots -/

lemma ee_generic {K : Type} [Field K] [IsAlgClosed K] (A B : K[X]) (h : IsCoprime A B)
    (hd : B.natDegree < A.natDegree) (hw : derivative A * B - A * derivative B ≠ 0) :
    ∀ᶠ z in (cofinite : Filter K), (A - C z * B).Separable ∧
      (A - C z * B).natDegree = A.natDegree := by
  let W := derivative A * B - A * derivative B
  let bad := W.roots.toFinset.image (fun x : K => aeval x A / aeval x B)
  filter_upwards [bad.finite_toSet.compl_mem_cofinite] with z hz
  change z ∉ bad at hz
  refine ⟨?_, natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le z B).trans_lt hd)⟩
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (A - C z * B) (derivative (A - C z * B))).mpr
  intro x
  refine not_and_or.mp ?_
  rintro ⟨hx, hdx⟩
  rw [map_sub, map_mul, aeval_C, sub_eq_zero] at hx
  rw [map_sub, derivative_C_mul, map_sub, map_mul, aeval_C, sub_eq_zero] at hdx
  change aeval x A = z * aeval x B at hx
  change aeval x (derivative A) = z * aeval x (derivative B) at hdx
  have hb : aeval x B ≠ 0 := by
    intro h0
    have hn := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K A B).mp h x
    exact hn.elim (fun h1 => h1 (by rw [hx, h0, mul_zero])) (fun h1 => h1 h0)
  have hxW : x ∈ W.roots := by
    apply (mem_roots_iff_aeval_eq_zero hw).mpr
    rw [map_sub, map_mul, map_mul, hdx, hx]
    ring
  apply hz
  exact Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr hxW, (div_eq_iff hb).mpr hx⟩

section
variable {K : Type} [Field K] [IsAlgClosed K] {v : K[X] × K[X]} {d : ℕ} {w : K}

lemma ee_separable (h : PairAt v d w) (hw : w ≠ 0) (hc : Sound v) :
    0 < d ∧ ∀ᶠ z in (cofinite : Filter K), (v.1-C z*v.2).Separable ∧
      (v.1-C z*v.2).natDegree = d := by
  have ha := h.a.degree one_ne_zero
  have hb := h.w.degree hw
  have hn : v.2 ≠ 0 := right_ne_zero_of_mul (h.w.nonzero hw)
  rw [natDegree_X_mul hn] at hb
  refine ⟨by omega,?_⟩
  have hd : v.2.natDegree < v.1.natDegree := by omega
  suffices hs : derivative v.1 * v.2 - v.1 * derivative v.2 ≠ 0 by
    simpa only [ha] using ee_generic v.1 v.2 hc.coprime hd hs
  intro he
  have eq := sub_eq_zero.mp he
  have hda : derivative v.1 = 0 :=
    dvd_derivative_iff.mp (hc.coprime.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right _ _))
  have hdb : derivative v.2 = 0 :=
    dvd_derivative_iff.mp (hc.coprime.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _))
  rw [← hb] at h
  have hz := coeff_derivative v.1 v.2.natDegree
  rw [hda,coeff_zero,h.a.val,one_mul] at hz
  have hw' := h.w.val
  rw [coeff_X_mul] at hw'
  generalize v.2.natDegree = n at hz hw'
  cases n with
  | zero => simp at hz
  | succ n =>
    have hz' := coeff_derivative v.2 n
    rw [hdb,coeff_zero,hw'] at hz'
    have h₀ := (mul_eq_zero.mp hz'.symm).resolve_left hw
    simp [h₀] at hz

lemma ee_roots (h : PairAt v d w) (hw : w ≠ 0) (hc : Sound v) :
    ∀ᶠ z in (cofinite : Filter K), Nat.card {x : K // v.1.eval x = z*v.2.eval x} = d := by
  obtain ⟨hd,hs⟩ := ee_separable h hw hc
  filter_upwards [hs] with z hz
  let p := v.1-C z*v.2
  have hn : p ≠ 0 := by
    intro he
    have hm : p.natDegree = d := hz.2
    rw [he,natDegree_zero] at hm
    omega
  have hmem (x : K) : v.1.eval x = z*v.2.eval x ↔ x ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [p,sub_eq_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem),Nat.card_eq_fintype_card,
    Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hz.1),
    IsAlgClosed.card_roots_eq_natDegree,hz.2]
end

/-! ## Counting a fibre of an endomorphism -/

section
variable {K : Type} [Field K] {W : Affine K}

def xx (P : W.Point) := (vec P).1

@[simp] lemma xx_neg (P : W.Point) : xx (-P) = xx P := by simp [xx]
@[simp] lemma xx_some {x y : K} (h : W.Nonsingular x y) :
    xx (Affine.Point.some x y h) = x := rfl

lemma ee_same {P Q : W.Point} (hp : P ≠ 0) (hq : Q ≠ 0) :
    xx P = xx Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some a b g => exact Affine.Point.X_eq_iff

lemma ee_vec_snd (P : W.Point) : (vec P).2 = 0 ↔ P = 0 := by
  cases P with
  | zero => exact iff_of_true rfl rfl
  | some x y h => simp [Affine.Point.some_ne_zero h]

variable (W) [IsAlgClosed K] [W.IsElliptic]

lemma ee_infinite : Infinite W.Point := by
  apply Infinite.of_surjective (xx (W := W))
  intro x
  obtain ⟨y,hy⟩ := ee_has_y W x
  exact ⟨Affine.Point.some x y hy,rfl⟩

lemma ee_tendsto : Tendsto (xx (W := W)) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro x
  obtain ⟨y,hy⟩ := ee_has_y W x
  let Q := Affine.Point.some x y hy
  suffices hs : (xx (W := W) ⁻¹' {x}).Finite from hs.to_subtype
  apply (Set.finite_singleton (-Q) |>.insert Q |>.insert 0).subset
  intro P hp
  by_cases h : P = 0
  · exact h.symm ▸ Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ((ee_same h (Affine.Point.some_ne_zero hy)).mp hp)
end

section
variable {K : Type} [Field K] {W : Affine K} [IsAlgClosed K] [W.IsElliptic]
  {f : W.Point →+ W.Point} {v : K[X] × K[X]}

def Good (f : W.Point →+ W.Point) (v : K[X] × K[X]) (x : K) : Prop :=
  ∀ P : W.Point, P ≠ 0 → xx P = x → ∀ z : K,
    v.1.eval x = z*v.2.eval x ↔ f P ≠ 0 ∧ xx (f P) = z

lemma ee_good (h : Represents f v) : ∀ᶠ x in (cofinite : Filter K), Good f v x := by
  filter_upwards [h] with x hx
  intro P hp he z
  cases P with
  | zero => exact (hp rfl).elim
  | some a b g =>
    rw [xx_some] at he
    subst a
    obtain ⟨c,hc,ec⟩ := hx b g
    change (e₂ x v).1 = z*(e₂ x v).2 ↔ _
    rw [ec,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,mul_left_comm z c,
      mul_right_inj' hc]
    cases f (Affine.Point.some x b g) with
    | zero => simp [← Affine.Point.zero_def]
    | some i j hh => simp [Affine.Point.some_ne_zero hh]

lemma ee_avoid {A B : Type} {F : A → B} {p : A → Prop}
    (h : ∀ᶠ a in (cofinite : Filter A), p a) :
    ∀ᶠ b in (cofinite : Filter B), ∀ a, F a = b → p a := by
  filter_upwards [((mem_cofinite.mp h).image F).eventually_cofinite_notMem] with b hb
  rintro a rfl
  exact by_contra (fun hn => hb ⟨a,hn,rfl⟩)

lemma ee_regular (h : Represents f v) (hs : Sound v) :
    ∀ᶠ z in (cofinite : Filter K),
      ∀ P : W.Point, P ≠ 0 →
        (v.1.eval (xx P) = z*v.2.eval (xx P) ↔ f P ≠ 0 ∧ xx (f P) = z) := by
  have h₁ := ee_avoid (F := fun x => v.1.eval x/v.2.eval x) (ee_good h)
  have h₂ := ee_avoid (F := fun P => xx (f P)) ((ee_tendsto W).eventually (ee_good h))
  filter_upwards [h₁,h₂] with z hz hq
  intro P hp
  constructor
  · intro e
    have hn : v.2.eval (xx P) ≠ 0 := by
      intro hh
      apply hs (xx P)
      exact Prod.ext (e.trans (show z*v.2.eval (xx P) = 0 by rw [hh,mul_zero])) hh
    exact (hz _ ((div_eq_iff hn).mpr e) P hp rfl z).mp e
  · intro he
    exact (hq P he.2 P hp rfl z).mpr he

lemma Degree.zero {w : K} (hf : Degree f 0 w) : f = 0 := by
  obtain ⟨d,v,hd,hv,_,hr⟩ := hf
  have he : v.2 = 0 := by
    by_contra h
    have hh := hv.w.le
    rw [natDegree_X_mul h] at hh
    omega
  have hz : ∀ᶠ P in (cofinite : Filter W.Point), f P = 0 := by
    filter_upwards [(ee_tendsto W).eventually hr] with P h
    cases P with
    | zero => exact map_zero _
    | some x y hy =>
      obtain ⟨c,hc,ec⟩ := h y hy
      have hh := congrArg Prod.snd ec
      simp only [e₂,he,eval_zero,Prod.smul_snd,smul_eq_mul] at hh
      exact (ee_vec_snd _).mp ((mul_eq_zero.mp hh.symm).resolve_left hc)
  haveI := ee_infinite W
  ext P
  have hi : Function.Injective (fun Q : W.Point => P + Q) := fun _ _ => add_left_cancel
  obtain ⟨Q,hq,hq'⟩ := (hz.and (hi.tendsto_cofinite.eventually hz)).exists
  change f (P + Q) = 0 at hq'
  rwa [map_add,hq,add_zero] at hq'
end

section
variable {K : Type} [Field K] {W : Affine K} [IsAlgClosed K] [W.IsElliptic]
  {f : W.Point →+ W.Point} {v : K[X] × K[X]}

lemma ee_fibre_card {Q : W.Point} (hq : Q ≠ 0) (h₂ : Q ≠ -Q) (z : K) (he : xx Q = z)
    (hreg : ∀ P : W.Point, P ≠ 0 →
        (v.1.eval (xx P) = z*v.2.eval (xx P) ↔ f P ≠ 0 ∧ xx (f P) = z)) :
    Nat.card {P : W.Point // f P = Q} = Nat.card {x : K // v.1.eval x = z*v.2.eval x} := by
  have hn {P : W.Point} (hp : f P = Q) : P ≠ 0 :=
    fun e => hq (hp.symm.trans (e.symm ▸ map_zero f))
  let F : {P : W.Point // f P = Q} → {x : K // v.1.eval x = z*v.2.eval x} :=
    fun P => ⟨xx P.val,(hreg P.val (hn P.property)).mpr (by rw [P.property]; exact ⟨hq,he⟩)⟩
  apply Nat.card_congr
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro P R e
    rcases (ee_same (hn P.property) (hn R.property)).mp (congrArg Subtype.val e) with h|h
    · exact Subtype.ext h
    · have hh := congrArg f h
      rw [map_neg,P.property,R.property] at hh
      exact (h₂ hh).elim
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := ee_has_y W x
    let P := Affine.Point.some x y hy
    obtain ⟨hp,ha⟩ := (hreg P (Affine.Point.some_ne_zero hy)).mp hx
    rcases (ee_same hp hq).mp (ha.trans he.symm) with h|h
    · exact ⟨⟨P,h⟩,Subtype.ext rfl⟩
    · refine ⟨⟨-P,by rw [map_neg,h,neg_neg]⟩,Subtype.ext ?_⟩
      exact xx_neg P

lemma ee_ker_trans {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (Q : H) (P : G) (hp : f P = Q) :
    Nat.card f.ker = Nat.card {R : G // f R = Q} := by
  apply Nat.card_congr
  refine ⟨fun R => ⟨R.val + P,?_⟩,fun S => ⟨S.val - P,?_⟩,?_,?_⟩
  · rw [map_add,hp,AddMonoidHom.mem_ker.mp R.property,zero_add]
  · exact AddMonoidHom.mem_ker.mpr (by rw [map_sub,S.property,hp,sub_self])
  · intro R
    exact Subtype.ext (add_sub_cancel_right _ _)
  · intro S
    exact Subtype.ext (sub_add_cancel _ _)

theorem Degree.card {n : ℤ} {w : K} (h : Degree f n w) (hw : w ≠ 0) :
    0 < n ∧ (Nat.card f.ker : ℤ) = n := by
  obtain ⟨d,u,rfl,hp,hs,hr⟩ := h
  have hd := (ee_separable hp hw hs).1
  refine ⟨by omega,?_⟩
  obtain ⟨z,hr₁,hr₂,hr₃⟩ := ((ee_roots hp hw hs).and
    ((ee_regular hr hs).and (ee_two_y W))).exists
  obtain ⟨y,hy⟩ := ee_has_y W z
  let Q := Affine.Point.some z y hy
  have h₂ : Q ≠ -Q := fun e => hr₃ y hy (Affine.Point.some.inj e).2
  have hh := (ee_fibre_card (Affine.Point.some_ne_zero hy) h₂ z rfl hr₂).trans hr₁
  have hh' : 0 < Nat.card {P : W.Point // f P = Q} := hh.symm ▸ hd
  obtain ⟨P,hP⟩ := (Nat.card_pos_iff.mp hh').1.some
  rw [ee_ker_trans f Q P hP,hh]
end

/-! ## The quadratic degree formula -/

section
variable {K : Type} [Field K] [IsAlgClosed K] {W : Affine K} [W.IsElliptic]
  {f g : W.Point →+ W.Point}

lemma Degree.line {a b c : ℤ} {u v t : K} (hf : Degree f a u) (hg : Degree g b v)
    (hm : Degree (f-g) (a+b-c) (u+v-t)) (n : ℤ) :
    Degree (f+n • g) (a+n*c+n^2*b) (u+(n:K)*t+(n:K)^2*v) := by
  let D (j : ℤ) := Degree (f+j • g) (a+j*c+j^2*b) (u+(j:K)*t+(j:K)^2*v)
  have step (j : ℤ) (h : D j) (h' : D (j-1)) : D (j+1) := by
    dsimp only [D] at h h' ⊢
    rw [sub_smul,one_smul,← add_sub_assoc] at h'
    rw [add_zsmul,one_zsmul,← add_assoc]
    convert h.add hg h' using 1 <;> push_cast <;> ring
  have back (j : ℤ) (h : D j) (h' : D (j+1)) : D (j-1) := by
    dsimp only [D] at h h' ⊢
    rw [add_zsmul,one_zsmul,← add_assoc] at h'
    rw [sub_smul,one_smul,← add_sub_assoc]
    convert h.sub hg h' using 1 <;> push_cast <;> ring
  suffices D n ∧ D (n-1) from this.1
  induction n using Int.induction_on with
  | zero =>
    constructor
    · simpa [D] using hf
    · simpa [D,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hm
  | succ i ih => exact ⟨step i ih.1 ih.2,by simpa using ih.1⟩
  | pred i ih =>
    refine ⟨ih.2,back _ ih.2 ?_⟩
    rw [sub_add_cancel]
    exact ih.1

lemma Degree.smul {a : ℤ} {u : K} (hf : Degree f a u) (n : ℤ) :
    Degree (n • f) (n^2*a) ((n:K)^2*u) := by
  have h := (ee_zero W).line (c := 0) (t := 0) hf (by simpa using hf.neg) n
  simpa using h

lemma Degree.grid {a b c : ℤ} {u v t : K} (hf : Degree f a u) (hg : Degree g b v)
    (hm : Degree (f-g) (a+b-c) (u+v-t)) (m n : ℤ) :
    Degree (m • f + n • g) (m^2*a + m*n*c + n^2*b)
      ((m:K)^2*u + (m:K)*(n:K)*t + (n:K)^2*v) := by
  have h : Degree (m • f - g) (m^2*a+b-m*c) ((m:K)^2*u+v-(m:K)*t) := by
    have he := hg.neg.line (c := -c) (t := -t) hf
      (by
        rw [show -g-f = -(f+g) by abel]
        convert (hf.add hg hm).neg using 1 <;> ring) m
    rw [sub_eq_add_neg,add_comm]
    convert he using 1 <;> ring
  convert (hf.smul m).line (c := m*c) (t := (m:K)*t) hg h n using 1 <;> ring

lemma ee_mul (W : Affine K) [W.IsElliptic] (n : ℤ) :
    Degree (n • AddMonoidHom.id W.Point) (n^2) ((n:K)^2) := by
  simpa only [mul_one] using (ee_id W).smul n
end

/-! ## Composition by homogeneous substitution -/

section

variable {K : Type} [Field K] {C D : K[X]} {n m : ℕ}

private lemma ee_den_pow (hd : AtDeg D m 0) (j : ℕ) :
    AtDeg (D^(j+1)) ((j+1)*m) 0 := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    simpa only [zero_mul] using ih.mul hd

lemma ee_homog (A : K[X]) (h : A.natDegree ≤ n) (hc : AtDeg C m 1) (hd : AtDeg D m 0) :
    ∃ F : K[X], AtDeg F (n*m) (A.coeff n) ∧ ∀ x : K,
      F.eval x = if D.eval x = 0 then A.coeff n * C.eval x ^ n
        else (D.eval x)^n * A.eval (C.eval x / D.eval x) := by
  induction n generalizing A with
  | zero =>
    refine ⟨A, by rw [Nat.zero_mul]; exact ⟨h,rfl⟩, ?_⟩
    have ha : A.natDegree = 0 := le_antisymm h (Nat.zero_le _)
    have he (y : K) : A.eval y = A.coeff 0 := by
      have he' := congrArg (eval y) (eq_C_of_natDegree_eq_zero ha)
      rwa [eval_C] at he'
    intro x
    simp only [he, pow_zero, one_mul, mul_one, ite_self]
  | succ n ih =>
    have hdiv : A.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    obtain ⟨F,hF,hx⟩ := ih A.divX hdiv
    refine ⟨F*C + Polynomial.C (A.coeff 0) * D^(n+1), ?_, ?_⟩
    · have ht := ee_den_pow hd n
      rw [Nat.succ_mul] at ht ⊢
      simpa only [coeff_divX, mul_one, mul_zero, add_zero] using
        (hF.mul hc).add (ht.scale (A.coeff 0))
    · intro x
      rw [eval_add, eval_mul, eval_mul, eval_C, eval_pow, hx, coeff_divX]
      by_cases hz : D.eval x = 0
      · have hz' : (D.eval x)^(n+1) = 0 := by rw [hz, pow_succ, mul_zero]
        rw [if_pos hz, if_pos hz, hz', mul_zero, add_zero, pow_succ, mul_assoc]
      · have he := congrArg (eval (C.eval x / D.eval x)) (divX_mul_X_add A)
        rw [eval_add, eval_mul, eval_X, eval_C] at he
        rw [if_neg hz, if_neg hz, ← he, pow_succ]
        field_simp <;> ring

end

section
variable {K : Type} [Field K] {v : K[X] × K[X]} {d : ℕ}

lemma ee_weight (ha : AtDeg v.1 d 1) (hb : AtDeg v.2 d 0) :
    ∃ w, PairAt v d w := by
  refine ⟨_,ha,hb,?_,rfl⟩
  by_cases hn : v.2 = 0
  · simp [hn]
  rw [natDegree_X_mul hn]
  have hh := hb.le
  have hne : v.2.natDegree ≠ d := by
    intro he
    apply (leadingCoeff_ne_zero.mpr hn)
    rw [leadingCoeff,he,hb.val]
  omega

lemma ee_preimage {p : K → Prop} {w : K} (hv : PairAt v d w)
    (h : ∀ᶠ a in (cofinite : Filter K), p a) :
    ∀ᶠ x in (cofinite : Filter K), ∀ a, v.1.eval x = a*v.2.eval x → p a := by
  let s := {a : K | p a}ᶜ
  have hs : s.Finite := mem_cofinite.mp h
  let t := fun a : K => {x : K | IsRoot (v.1-C a*v.2) x}
  have ht (a : K) : (t a).Finite := by
    apply Polynomial.finite_setOfPred_isRoot
    apply (hv.a.sub (hv.b.scale a)).nonzero
    simp
  filter_upwards [(hs.biUnion (fun a _ => ht a)).eventually_cofinite_notMem] with x hx
  intro a ha
  by_contra hn
  apply hx
  refine Set.mem_biUnion hn ?_
  change (v.1-C a*v.2).eval x = 0
  simp [ha]

variable {W : Affine K} [IsAlgClosed K] [W.IsElliptic]
  {f g : W.Point →+ W.Point}

lemma Degree.comp {a b : ℤ} {u v : K} (hf : Degree f a u) (hg : Degree g b v) :
    ∃ w, Degree (f.comp g) (a*b) w := by
  obtain ⟨n,s,rfl,hs,ss,rs⟩ := hf
  obtain ⟨m,t,rfl,ht,st,rt⟩ := hg
  obtain ⟨A,ha,ea⟩ := ee_homog _ hs.a.le ht.a ht.b
  obtain ⟨B,hb,eb⟩ := ee_homog _ hs.b.le ht.a ht.b
  rw [hs.a.val] at ha
  rw [hs.b.val] at hb
  obtain ⟨w,hw⟩ := ee_weight (v := (A,B)) ha hb
  have e (x : K) : e₂ x (A,B) =
      if t.2.eval x = 0 then (t.1.eval x ^ n,0)
      else t.2.eval x ^ n • e₂ (t.1.eval x / t.2.eval x) s := by
    simp only [e₂,ea,eb,hs.a.val,hs.b.val,one_mul,zero_mul,Prod.smul_mk,smul_eq_mul]
    split <;> rfl
  have hn (x : K) (h : t.2.eval x = 0) : t.1.eval x ≠ 0 :=
    fun he => st x (Prod.ext he h)
  refine ⟨w,n*m,(A,B),by push_cast; rfl,hw,?_,?_⟩
  · intro x
    rw [e]
    split
    next h => exact fun he => pow_ne_zero n (hn x h) (congrArg Prod.fst he)
    next h => exact smul_ne_zero (pow_ne_zero _ h) (ss _)
  · filter_upwards [rt,ee_preimage ht rs] with x hx he
    intro y h
    obtain ⟨c,hc,ec⟩ := hx y h
    rw [AddMonoidHom.comp_apply,e]
    cases hh : g (Affine.Point.some x y h) with
    | zero =>
      rw [hh,← Affine.Point.zero_def,vec_zero] at ec
      have h₀ : t.2.eval x = 0 := by
        simpa only [e₂,Prod.smul_snd,smul_eq_mul,mul_zero] using congrArg Prod.snd ec
      refine ⟨t.1.eval x^n,pow_ne_zero _ (hn x h₀),?_⟩
      simp [h₀,← Affine.Point.zero_def]
    | some a b h' =>
      rw [hh,vec_some] at ec
      have h₁ : t.1.eval x = c*a := congrArg Prod.fst ec
      have h₂ : t.2.eval x = c := by
        simpa only [e₂,Prod.smul_snd,smul_eq_mul,mul_one] using congrArg Prod.snd ec
      have ha' : t.1.eval x = a*t.2.eval x := by rw [h₁,h₂,mul_comm]
      obtain ⟨k,hk,ek⟩ := he a ha' b h'
      refine ⟨c^n*k,mul_ne_zero (pow_ne_zero _ hc) hk,?_⟩
      rw [ha',h₂,if_neg hc,mul_div_cancel_right₀ _ hc,ek,smul_smul]
end

/-! ## Cancellation of common roots -/

section
variable {K : Type} [Field K] {W : Affine K} {f : W.Point →+ W.Point}

lemma ee_cancel {v : K[X] × K[X]} {n : ℕ} {w : K} (hv : PairAt v n w)
    (hr : Represents f v) : ∃ d, Degree f d w := by
  induction n generalizing v with
  | zero =>
    refine ⟨0,0,v,by simp,hv,?_,hr⟩
    intro x hx
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hv.a.le)
    have hz : v.1.eval x = 0 := congrArg Prod.fst hx
    rw [he,eval_C,hv.a.val] at hz
    exact one_ne_zero hz
  | succ n ih =>
    by_cases hs : Sound v
    · exact ⟨_,_,_,rfl,hv,hs,hr⟩
    unfold Sound at hs
    push Not at hs
    obtain ⟨a,ha⟩ := hs
    obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr (show IsRoot v.1 a from congrArg Prod.fst ha)
    obtain ⟨t,ht⟩ := dvd_iff_isRoot.mpr (show IsRoot v.2 a from congrArg Prod.snd ha)
    have h₁ : AtDeg (X-C a) 1 1 := ⟨by simp,by simp⟩
    have h₂ := hv.a
    have h₃ := hv.b
    have h₄ := hv.w
    rw [hs,Nat.add_comm n 1] at h₂
    rw [ht,Nat.add_comm n 1] at h₃
    rw [ht,mul_left_comm,Nat.add_comm n 1] at h₄
    apply ih (v := (s,t)) ⟨h₁.cancel h₂,h₁.cancel h₃,h₁.cancel h₄⟩
    filter_upwards [hr,(Set.finite_singleton a).eventually_cofinite_notMem] with x hx hxa
    intro y h
    obtain ⟨c,hc,ec⟩ := hx y h
    have hn := sub_ne_zero.mpr (show x ≠ a from hxa)
    refine ⟨c/(x-a),div_ne_zero hc hn,?_⟩
    apply smul_right_injective _ hn
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ hn,← ec]
    simp [e₂,hs,ht]
end

/-! ## The difference of Frobenius and the identity -/

lemma ee_power {K : Type} [Field K] (W : Affine K) (n : ℕ) :
    ∃ A B : K[X], 2*A.natDegree ≤ 3*n ∧ (B = 0 ∨ 2*B.natDegree + 3 ≤ 3*n) ∧
      ∀ x y : K, W.Equation x y → y^n = A.eval x + B.eval x * y := by
  induction n with
  | zero =>
    refine ⟨1, 0, by simp, Or.inl rfl, ?_⟩
    intro x y _
    simp
  | succ n ih =>
    obtain ⟨A, B, hA, hB, heval⟩ := ih
    let P : K[X] := X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆
    let L : K[X] := C W.a₁ * X + C W.a₃
    refine ⟨B*P, A-B*L, ?_, Or.inr ?_, ?_⟩
    · rcases hB with rfl | hB
      · simp
      have hp : P.natDegree ≤ 3 := by unfold P; compute_degree
      have hm : (B*P).natDegree ≤ B.natDegree + P.natDegree := natDegree_mul_le
      omega
    · rcases hB with rfl | hB
      · rw [zero_mul, sub_zero]
        omega
      have hl : L.natDegree ≤ 1 := by unfold L; compute_degree
      have hm : (B*L).natDegree ≤ B.natDegree + L.natDegree := natDegree_mul_le
      have hs := natDegree_sub_le A (B*L)
      omega
    · intro x y h
      rw [pow_succ, heval x y h]
      simp only [P, L, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
      have he := (WeierstrassCurve.Affine.equation_iff x y).mp h
      linear_combination B.eval x * he

section
variable {K : Type} [Field K] (W : Affine K)

def ee_second (p : ℕ) (A B : K[X]) : K[X] :=
  let T := C W.a₁*X+C W.a₃
  let U := C W.a₁*X^p+C W.a₃
  let R := X^3 + C W.a₂*X^2 + C W.a₄*X + C W.a₆
  X^(p+2) + C (2*W.a₂)*X^(p+1) + C W.a₄*(X+X^p) + C (2*W.a₆) +
    C 2*B*R + T*A + T*U

lemma ee_second_bound {p : ℕ} (hp : 2 ≤ p) (A B : K[X])
    (ha : 2*A.natDegree ≤ 3*p) (hb : B = 0 ∨ 2*B.natDegree+3 ≤ 3*p) :
    (ee_second W p A B).natDegree ≤ 2*p := by
  have hb' : B.natDegree+3 ≤ 2*p := by
    rcases hb with rfl|h
    · rw [natDegree_zero]; omega
    · omega
  dsimp only [ee_second]
  compute_degree <;> omega

lemma ee_second_eval {p : ℕ} (A B : K[X]) (h : ∀ x y : K, W.Equation x y →
    y^p = A.eval x + B.eval x*y) {x y : K} (he : W.Equation x y)
    (hn : (W.negY x y)^p = W.negY (x^p) (y^p)) :
    (X^(2*p+1) + ee_second W p A B).eval x = num W x (x^p) y (W.negY (x^p) (y^p)) := by
  rw [h x _ ((W.equation_neg ..).mpr he),h x _ he] at hn
  rw [h x _ he]
  rw [Affine.equation_iff] at he
  simp only [ee_second,eval_add,eval_mul,eval_pow,eval_C,eval_X,two_mul p,pow_add,
    pow_two,pow_one,num,core,Affine.negY]
  unfold Affine.negY at hn
  linear_combination -y*hn - 2*B.eval x*he

lemma ee_top {d : ℕ} {A : K[X]} (ha : A.natDegree ≤ d) :
    AtDeg (X^(d+1)+A) (d+1) 1 := by
  refine ⟨(natDegree_add_le ..).trans (max_le (by simp) (by omega)),?_⟩
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show A.natDegree < d+1 by omega),
    coeff_X_pow_self,add_zero]
end

section
variable {K : Type} [Field K] {W : Affine K} {p : ℕ}
  {f : W.Point →+ W.Point}

def Frobenius (f : W.Point →+ W.Point) (p : ℕ) : Prop :=
  ∀ (x y : K) (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (x^p) (y^p),
    f (Affine.Point.some x y h) = Affine.Point.some _ _ h'

lemma Frobenius.neg (hf : Frobenius f p) {x y : K} (h : W.Nonsingular x y) :
    (W.negY x y)^p = W.negY (x^p) (y^p) := by
  obtain ⟨a,ha⟩ := hf x y h
  obtain ⟨b,hb⟩ := hf x _ ((W.nonsingular_neg ..).mpr h)
  have he := map_neg f (Affine.Point.some _ _ h)
  rw [Affine.Point.neg_some,hb,ha,Affine.Point.neg_some] at he
  exact (Affine.Point.some.inj he).2

lemma Frobenius.degree (hf : Frobenius f p) (hp : 2 ≤ p) :
    Degree f p 0 := by
  refine ⟨p,(X^p,1),rfl,?_,?_,?_⟩
  · have h : AtDeg (1 : K[X]) p 0 :=
      ⟨by simp,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; omega)⟩
    refine ⟨⟨by simp,coeff_X_pow_self _⟩,h,?_⟩
    change AtDeg (X*1 : K[X]) p 0
    rw [mul_one]
    exact ⟨by simp; omega,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X]; omega)⟩
  · intro x
    simp [e₂]
  · refine Eventually.of_forall fun x y h => ?_
    obtain ⟨a,he⟩ := hf _ _ h
    exact ⟨1,one_ne_zero,by simp [e₂,he]⟩

lemma ee_den (hp : 2 ≤ p) : AtDeg ((X - X^p)^2 : K[X]) (2*p) 1 := by
  have hs : AtDeg (X-X^p : K[X]) p (-1) := by
    have h : AtDeg (X : K[X]) p 0 :=
      ⟨by simp; omega,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X]; omega)⟩
    simpa using h.sub (show AtDeg (X^p) p (1 : K) from ⟨by simp,coeff_X_pow_self _⟩)
  simpa only [two_mul,pow_two,neg_mul_neg,one_mul] using hs.mul hs

lemma Frobenius.minus [IsAlgClosed K] [W.IsElliptic] (hf : Frobenius f p) (hp : 2 ≤ p) :
    ∃ d, Degree (f-AddMonoidHom.id W.Point) d 1 := by
  obtain ⟨A,B,ha,hb,h⟩ := ee_power W p
  let D : K[X] := (X-X^p)^2
  let N := X^(2*p+1) + ee_second W p A B
  have hd : AtDeg D (2*p) 1 := ee_den hp
  have hx : AtDeg (X : K[X]) 1 1 := ⟨by simp,by simp⟩
  have hv : PairAt (N,D) (2*p+1) 1 := by
    refine ⟨ee_top (ee_second_bound W hp A B ha hb),?_,?_⟩
    · exact ⟨hd.le.trans (Nat.le_succ _),coeff_eq_zero_of_natDegree_lt
        (hd.le.trans_lt (Nat.lt_succ_self _))⟩
    · simpa only [Nat.add_comm 1,one_mul] using hx.mul hd
  suffices he : Represents (AddMonoidHom.id W.Point - f) (N,D) by
    obtain ⟨d,hg⟩ := ee_cancel hv he
    exact ⟨d,by simpa only [neg_sub] using hg.neg⟩
  have hn := hd.nonzero one_ne_zero
  filter_upwards [(Polynomial.finite_setOfPred_isRoot hn).eventually_cofinite_notMem] with x hx'
  intro y hy
  have hD : D.eval x ≠ 0 := hx'
  have hd' : D.eval x = (x-x^p)^2 := by simp [D]
  have hne : x ≠ x^p := fun e => hD (by rw [hd',sub_eq_zero.mpr e]; simp)
  obtain ⟨ht,ht'⟩ := hf _ _ hy
  refine ⟨D.eval x,hD,?_⟩
  rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,ht',sub_eq_add_neg,
    Affine.Point.neg_some,Affine.Point.add_of_X_ne hne,vec_some]
  refine Prod.ext ?_ (show D.eval x = D.eval x*1 from (mul_one _).symm)
  change N.eval x = D.eval x*_
  rw [hd',ee_num W hy.1 ((W.equation_neg ..).mpr ht.1) hne]
  exact ee_second_eval W A B h hy.1 (hf.neg hy)
end

/-! ## Rational points as fixed points -/

lemma ee_fixed {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    [Algebra (ZMod p) K] (W : Affine (ZMod p)) [W.IsElliptic]
    (f : (W.baseChange K).Point →+ (W.baseChange K).Point)
    (hf : ∀ (x y : K) (h : (W.baseChange K).Nonsingular x y),
      ∃ h' : (W.baseChange K).Nonsingular (x^p) (y^p),
        f (Affine.Point.some x y h) = Affine.Point.some _ _ h') :
    Nat.card (f - AddMonoidHom.id _).ker = Nat.card W.Point := by
  let ι := algebraMap (ZMod p) K
  have hpow (a : ZMod p) : (ι a)^p = ι a := by rw [← map_pow, ZMod.pow_card]
  have hpre (x : K) (hx : x^p = x) : ∃ a : ZMod p, ι a = x := by
    apply RingHom.mem_fieldRange.mp
    exact (bot_le : (⊥ : Subfield K) ≤ ι.fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hx)
  let j : W.Point →+ (W.baseChange K).Point :=
    Affine.Point.map (W' := W) (Algebra.ofId (ZMod p) K)
  have hj : Function.Injective j :=
    Affine.Point.map_injective (W' := W) (Algebra.ofId (ZMod p) K)
  have hns (x y : ZMod p) (h : W.Nonsingular x y) :
      (W.baseChange K).Nonsingular (ι x) (ι y) :=
    (W.map_nonsingular ι.injective x y).mpr h
  have hsome (x y : ZMod p) (h : W.Nonsingular x y) :
      j (Affine.Point.some x y h) =
        Affine.Point.some (ι x) (ι y) (hns x y h) := rfl
  have hker (Q : (W.baseChange K).Point) :
      Q ∈ (f - AddMonoidHom.id _).ker ↔ f Q = Q := by
    rw [AddMonoidHom.mem_ker]
    change f Q - Q = 0 ↔ f Q = Q
    exact sub_eq_zero
  have hfix (P : W.Point) : j P ∈ (f - AddMonoidHom.id _).ker := by
    rw [hker]
    cases P with
    | zero => exact map_zero f
    | some x y h =>
      rw [hsome]
      obtain ⟨h', he⟩ := hf (ι x) (ι y) (hns x y h)
      exact he.trans (by rw [Affine.Point.some.injEq]; exact ⟨hpow x, hpow y⟩)
  let g : W.Point → (f - AddMonoidHom.id _).ker := fun P => ⟨j P, hfix P⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨fun _ _ e => hj (congrArg Subtype.val e), ?_⟩
  rintro ⟨Q, hQ⟩
  rw [hker] at hQ
  cases Q with
  | zero => exact ⟨0, Subtype.ext rfl⟩
  | some x y h =>
    obtain ⟨h', he⟩ := hf x y h
    have hxy := Affine.Point.some.inj (he.symm.trans hQ)
    obtain ⟨a, rfl⟩ := hpre x hxy.1
    obtain ⟨b, rfl⟩ := hpre y hxy.2
    exact ⟨Affine.Point.some a b ((W.map_nonsingular ι.injective a b).mp h),
      Subtype.ext rfl⟩

/-! ## Trace and determinant on torsion -/

lemma ee_matrix {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (h : A * A - a • A + b • (1 : Matrix (Fin 2) (Fin 2) K) = 0)
    (hs : ∀ t : K, A = t • (1 : Matrix (Fin 2) (Fin 2) K) → 2*t = a) :
    A.trace = a ∧ A.det = b := by
  have entry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) h
  have h00 := entry 0 0
  have h01 := entry 0 1
  have h10 := entry 1 0
  have h11 := entry 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have ht : A 0 0 + A 1 1 = a := by
    by_contra he
    have hcancel (t : K) (ht : (A 0 0 + A 1 1 - a) * t = 0) : t = 0 :=
      (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr he)
    have hy := hcancel (A 0 1) (by linear_combination h01)
    have hz := hcancel (A 1 0) (by linear_combination h10)
    have hd := sub_eq_zero.mp (hcancel (A 0 0 - A 1 1) (by linear_combination h00 - h11))
    apply he
    rw [hd, ← two_mul]
    apply hs
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hd, hy, hz]
  refine ⟨ht, ?_⟩
  linear_combination (A 0 0) * ht - h00

section
variable {K : Type} [Field K] [IsAlgClosed K] {W : Affine K} [W.IsElliptic]
  {f : W.Point →+ W.Point} {p a : ℤ}

lemma ee_linear (hf : Degree f p 0)
    (h : Degree (f - AddMonoidHom.id W.Point) (p+1-a) 1) (r : ℤ) :
    Degree (f-r • AddMonoidHom.id W.Point) (p-r*a+r^2) ((r : K)^2) := by
  have hi := hf.line (c := a) (t := 0) (ee_id W) (by simpa using h) (-r)
  rw [neg_smul,← sub_eq_add_neg] at hi
  convert hi using 1 <;> push_cast <;> ring

lemma ee_ann (hf : Degree f p 0)
    (h : Degree (f - AddMonoidHom.id W.Point) (p+1-a) 1) (r : ℤ) (P : W.Point) :
    (r*(r-a)) • (f (f P) - a • f P + p • P) = 0 := by
  let I := AddMonoidHom.id W.Point
  let d := r*(r-a)
  let α := f.comp (f-a • I)
  obtain ⟨u,hu⟩ := hf.comp (ee_linear hf h a)
  have hα : Degree α (p^2) u := by convert hu using 1 <;> ring
  obtain ⟨v,hv⟩ := (ee_linear hf h r).comp (ee_linear hf h (a-r))
  have he : (f-r • I).comp (f-(a-r) • I) = α - d • I := by
    ext x
    simp only [α,I,d,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,AddMonoidHom.id_apply,map_sub,map_zsmul]
    module
  have hm : Degree (α-d • I) (p^2+d^2-(-2*p*d)) (u+(d:K)^2-(u+(d:K)^2-v)) := by
    rw [← he]
    unfold d
    convert hv using 1 <;> ring
  have hs := hα.grid (c := -2*p*d) (t := u+(d:K)^2-v) (ee_mul W d) hm d p
  rw [show d^2*p^2+d*p*(-2*p*d)+p^2*d^2 = 0 by ring] at hs
  have hh := DFunLike.congr_fun hs.zero P
  simp only [α,I,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply,AddMonoidHom.id_apply,AddMonoidHom.zero_apply,map_sub,map_zsmul] at hh
  change d • _ = _
  rw [smul_add,← mul_smul d p P,mul_comm d p,mul_smul p d P]
  exact hh

lemma ee_twice (hf : Degree f p 0)
    (h : Degree (f - AddMonoidHom.id W.Point) (p+1-a) 1) (P : W.Point) :
    (2 : ℤ) • (f (f P) - a • f P + p • P) = 0 := by
  rw [show (2:ℤ) = 1*(1-a)+(-1)*(-1-a) by ring,add_smul,ee_ann hf h 1,
    ee_ann hf h (-1),zero_add]
end

section
variable {K : Type} [Field K] [IsAlgClosed K] {W : Affine K} [W.IsElliptic]
  {f : W.Point →+ W.Point} {a : ℤ} {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {j : (Fin 2 → ZMod ℓ) →+ W.Point}

lemma ee_div (hf : Degree f p 0)
    (h : Degree (f - AddMonoidHom.id W.Point) ((p:ℤ)+1-a) 1)
    (hj : Function.Injective j) (n : ℤ) (hn : (n : K) ≠ 0)
    (ht : ∀ v, f (j v) = n • j v) : (ℓ:ℤ)^2 ∣ (p:ℤ)-n*a+n^2 := by
  let g := f - n • AddMonoidHom.id W.Point
  have he : (Nat.card g.ker : ℤ) = (p:ℤ)-n*a+n^2 :=
    ((ee_linear hf h n).card (pow_ne_zero 2 hn)).2
  have hm (v : Fin 2 → ZMod ℓ) : j v ∈ g.ker :=
    AddMonoidHom.mem_ker.mpr (sub_eq_zero.mpr (ht v))
  let u : (Fin 2 → ZMod ℓ) →+ g.ker := j.codRestrict g.ker hm
  have hu : Function.Injective u := fun _ _ hv => hj (congrArg Subtype.val hv)
  have hd := AddSubgroup.card_dvd_of_injective u hu
  have hc : Nat.card (Fin 2 → ZMod ℓ) = ℓ^2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [hc] at hd
  rw [← he]
  exact_mod_cast hd

lemma ee_scalar [CharP K p] (hne : ℓ ≠ p) (hf : Degree f p 0)
    (h : Degree (f - AddMonoidHom.id W.Point) ((p:ℤ)+1-a) 1)
    (hj : Function.Injective j) (t : ZMod ℓ)
    (ht : ∀ v, f (j v) = j (t • v)) : 2*t = (a : ZMod ℓ) := by
  have hp := Fact.out (p := p.Prime)
  have hl := Fact.out (p := ℓ.Prime)
  have hℓ : (ℓ : K) ≠ 0 := fun e =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hl).mp ((CharP.cast_eq_zero_iff K p ℓ).mp e)).symm
  have hp' : (p : ZMod ℓ) ≠ 0 := fun e =>
    hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ p).mp e))
  obtain ⟨n,hn,ht'⟩ : ∃ n : ℤ, (n : K) ≠ 0 ∧ (n : ZMod ℓ) = t := by
    by_cases e : (t.val : K) = 0
    · exact ⟨(t.val : ℤ)+ℓ,by push_cast; rwa [e,zero_add],by simp⟩
    · exact ⟨t.val,by simpa using e,by simp⟩
  have hd (m : ℤ) (hm : (m : K) ≠ 0) (e : (m : ZMod ℓ) = t) :
      (ℓ:ℤ)^2 ∣ (p:ℤ)-m*a+m^2 := by
    apply ee_div hf h hj m hm
    intro v
    rw [ht,← e,Int.cast_smul_eq_zsmul,map_zsmul]
  have hn' : ((n+(p:ℤ)*ℓ : ℤ) : K) ≠ 0 := by
    push_cast
    rwa [CharP.cast_eq_zero K p,zero_mul,add_zero]
  obtain ⟨z,hz⟩ := dvd_sub (hd (n+(p:ℤ)*ℓ) hn' (by simp [ht'])) (hd n hn ht')
  have hz' : (p:ℤ)*(2*n-a+(p:ℤ)*ℓ) = (ℓ:ℤ)*z := by
    apply mul_left_cancel₀ (show (ℓ : ℤ) ≠ 0 by exact_mod_cast hl.ne_zero)
    linear_combination hz
  have hz'' := congrArg (Int.castRingHom (ZMod ℓ)) hz'
  have h₀ : (p : ZMod ℓ) * (2*t-(a : ZMod ℓ)) = 0 := by simpa [ht'] using hz''
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hp')
end

lemma ee_relation {K : Type} [Field K] [IsAlgClosed K] {W : Affine K} [W.IsElliptic]
    {f : W.Point →+ W.Point} {p a : ℤ} {ℓ : ℕ} [Fact ℓ.Prime] (hl : 5 ≤ ℓ)
    (hf : Degree f p 0) (h : Degree (f - AddMonoidHom.id W.Point) (p+1-a) 1)
    {j : (Fin 2 → ZMod ℓ) →+ W.Point} (hj : Function.Injective j)
    (A : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) (he : ∀ v, f (j v) = j (A.mulVec v)) :
    A * A - (a : ZMod ℓ) • A + (p : ZMod ℓ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 := by
  have h₂ : ((2 : ℤ) : ZMod ℓ) ≠ 0 := by
    have hg : ((2 : ℕ) : ZMod ℓ) ≠ 0 :=
      fun e => (show ¬ ℓ ≤ 2 by omega) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 2).mp e))
    simpa using hg
  have hm (v : Fin 2 → ZMod ℓ) :
      A.mulVec (A.mulVec v) - a • A.mulVec v + p • v = 0 := by
    apply (smul_eq_zero.mp (show ((2 : ℤ) : ZMod ℓ) •
      (A.mulVec (A.mulVec v) - a • A.mulVec v + p • v) = 0 from ?_)).resolve_left h₂
    rw [Int.cast_smul_eq_zsmul]
    apply hj
    simp only [map_zsmul,map_add,map_sub,map_zero,← he]
    exact ee_twice hf h (j v)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.add_mulVec,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.zero_mulVec,Int.cast_smul_eq_zsmul,
    Int.cast_smul_eq_zsmul]
  exact hm _

set_option maxHeartbeats 900000 in
theorem ee_finite_field :
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p)), E.Δ ≠ 0 →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 ≤ ℓ → ℓ ≠ p →
    let k := AlgebraicClosure (ZMod p)
    ∀ j : (Fin 2 → ZMod ℓ) →+ (E.baseChange k).toAffine.Point, Function.Injective j →
    ∀ A : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      (∀ v, WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
        (FiniteField.frobeniusAlgHom (ZMod p) k) (j v) = j (A.mulVec v)) →
      A.trace = (((p : ℤ)+1-Nat.card E.toAffine.Point : ℤ) : ZMod ℓ) ∧ A.det = (p : ZMod ℓ) := by
  intro p hp E hd ℓ hℓ h5 hne k j hj A he
  letI : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  letI : (E.toAffine.baseChange k).IsElliptic := by
    change (E.map (algebraMap (ZMod p) k)).IsElliptic
    infer_instance
  let f := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) k)
  have hf : Frobenius f p := by
    intro x y hy
    let φ := FiniteField.frobeniusAlgHom (ZMod p) k
    have hpow (z : k) : φ z = z^p := by
      rw [show φ z = z^Fintype.card (ZMod p) from rfl,ZMod.card]
    have hh := Affine.Point.map_some (W' := E.toAffine) φ hy
    have hn := (E.toAffine.baseChange_nonsingular φ.injective x y).mpr hy
    refine ⟨by rw [← hpow x,← hpow y]; exact hn,?_⟩
    exact hh.trans (by rw [Affine.Point.some.injEq]; exact ⟨hpow x,hpow y⟩)
  let a : ℤ := (p:ℤ)+1-Nat.card E.toAffine.Point
  have hdeg := hf.degree hp.out.two_le
  obtain ⟨d,hd'⟩ := hf.minus hp.out.two_le
  have hfix := (hd'.card one_ne_zero).2
  rw [ee_fixed E.toAffine f hf] at hfix
  have hsub : Degree (f - AddMonoidHom.id _) ((p:ℤ)+1-a) 1 := by
    unfold a
    rw [sub_sub_cancel,hfix]
    exact hd'
  apply ee_matrix A (a : ZMod ℓ) p
  · simpa using ee_relation h5 hdeg hsub hj A he
  · rintro t rfl
    apply ee_scalar hne hdeg hsub hj t
    intro v
    rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]

/-! ## Torsion over algebraically closed fields -/

section
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime]

include hd in
lemma ee_tor_count :
    Nat.card (ℓ • AddMonoidHom.id (W.baseChange K).toAffine.Point).ker = ℓ^2 := by
  let E := W.baseChange K
  have hne : E.Δ ≠ 0 := by
    rw [show E.Δ = algebraMap ℤ K W.Δ from W.map_Δ _]
    simpa using (show (W.Δ : K) ≠ 0 by exact_mod_cast hd)
  letI : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hne⟩
  have hℓ := (Fact.out (p := ℓ.Prime)).ne_zero
  have hn : ((ℓ : ℤ) : K)^2 ≠ 0 :=
    pow_ne_zero _ (by simpa using (Nat.cast_ne_zero (R := K)).mpr hℓ)
  have h := ((ee_mul E.toAffine (ℓ : ℤ)).card hn).2
  rw [natCast_zsmul] at h
  exact_mod_cast h
end

private lemma ee_coordinates {ℓ : ℕ} [Fact ℓ.Prime] (T : Type) [AddCommGroup T]
    [Module (ZMod ℓ) T] [Finite T] (hc : Nat.card T = ℓ^2) :
    ∃ e : (Fin 2 → ZMod ℓ) →+ T, Function.Injective e := by
  letI : Module.Finite (ZMod ℓ) T := Module.Finite.of_finite
  have hd : Module.finrank (ZMod ℓ) T = 2 := by
    apply Nat.pow_right_injective (Fact.out (p := ℓ.Prime)).two_le
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod] at hc
    exact hc
  let e : (Fin 2 → ZMod ℓ) ≃ₗ[ZMod ℓ] T :=
    (Module.finBasisOfFinrankEq (ZMod ℓ) T hd).equivFun.symm
  exact ⟨e.toLinearMap.toAddMonoidHom,e.injective⟩

lemma ee_rank {ℓ : ℕ} [Fact ℓ.Prime] (V : Type) [AddCommGroup V]
    (hc : Nat.card (ℓ • AddMonoidHom.id V).ker = ℓ^2) :
    ∃ e : (Fin 2 → ZMod ℓ) →+ V, Function.Injective e := by
  let T := (ℓ • AddMonoidHom.id V).ker
  have hp := Fact.out (p := ℓ.Prime)
  have hpos : 0 < Nat.card T := by rw [show Nat.card T = ℓ^2 from hc]; exact pow_pos hp.pos _
  letI : Finite T := (Nat.card_pos_iff.mp hpos).2
  have ht (x : T) : ℓ • x = 0 := by
    apply Subtype.ext
    exact AddMonoidHom.mem_ker.mp x.property
  letI : Module (ZMod ℓ) T := AddCommGroup.zmodModule ht
  obtain ⟨e,he⟩ := ee_coordinates (ℓ := ℓ) T hc
  exact ⟨T.subtype.comp e,Subtype.val_injective.comp he⟩

lemma ee_full {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V]
    (hc : Nat.card (ℓ • AddMonoidHom.id V).ker = ℓ^2)
    (f : (Fin 2 → ZMod ℓ) →+ V) (hf : Function.Injective f) (P : V) :
    ℓ • P = 0 ↔ ∃ v, f v = P := by
  let T := (ℓ • AddMonoidHom.id V).ker
  have hv (v : Fin 2 → ZMod ℓ) : ℓ • f v = 0 := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ℓ),ZMod.natCast_self,zero_smul,map_zero]
  let g : (Fin 2 → ZMod ℓ) → T := fun v => ⟨f v,AddMonoidHom.mem_ker.mpr (hv v)⟩
  have hg : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  have hh : Nat.card (Fin 2 → ZMod ℓ) = Nat.card T := by
    rw [show Nat.card T = ℓ^2 from hc]
    simp [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]
  have hpos : 0 < Nat.card T := by rw [← hh]; exact Nat.card_pos
  letI : Finite T := (Nat.card_pos_iff.mp hpos).2
  have hs := (Nat.bijective_iff_injective_and_card g).mpr ⟨hg,hh⟩
  constructor
  · intro he
    obtain ⟨v,hv⟩ := hs.2 ⟨P,AddMonoidHom.mem_ker.mpr he⟩
    exact ⟨v,congrArg Subtype.val hv⟩
  · rintro ⟨v,rfl⟩
    exact hv v

/-! ## Descent to a finite Galois extension -/

private lemma ee_closure_alg (a : Algebra ℚ (AlgebraicClosure ℚ)) :
    @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ a := by
  rw [Subsingleton.elim a (AlgebraicClosure.instAlgebra (k := ℚ) (R := ℚ))]
  exact AlgebraicClosure.isAlgebraic ℚ

lemma ee_field {I : Type} [Finite I] (φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (x y : I → AlgebraicClosure ℚ) :
    ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L),
      ∀ i, φ (x i) ∈ L ∧ φ (y i) ∈ L := by
  letI : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, ee_closure_alg _⟩
  letI : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois _ _
  let S := Set.range x ∪ Set.range y
  letI : Finite S := ((Set.finite_range x).union (Set.finite_range y)).to_subtype
  let E := FiniteGaloisIntermediateField.adjoin ℚ S
  letI : IsGalois ℚ E := by
    convert E.isGalois using 1 <;> exact Subsingleton.elim _ _
  let L : Subfield ℂ := (E.toIntermediateField.map φ).toSubfield
  let f : E ≃+* L := (E.toIntermediateField.equivMap φ).toRingEquiv
  let e : E ≃ₐ[ℚ] L := f.toRatAlgEquiv
  letI : FiniteDimensional ℚ L := Module.Finite.equiv e.toLinearEquiv
  have hN : NumberField L := NumberField.of_module_finite ℚ L
  have hG : IsGalois ℚ L := IsGalois.of_algEquiv e
  have hmem (a : AlgebraicClosure ℚ) (ha : a ∈ S) : φ a ∈ L := by
    change φ a ∈ E.toIntermediateField.map φ
    exact (E.toIntermediateField.map_mem_map φ).mpr
      (FiniteGaloisIntermediateField.subset_adjoin ℚ S ha)
  exact ⟨L, hN, hG, fun i =>
    ⟨hmem (x i) (Or.inl ⟨i, rfl⟩), hmem (y i) (Or.inr ⟨i, rfl⟩)⟩⟩

def yy {K : Type} [Field K] {E : Affine K} : E.Point → K
  | .zero => 0
  | .some _ y _ => y

theorem ee_torsion :
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 ≤ ℓ →
    ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
      (e : (Fin 2 → ZMod ℓ) →+ (W.baseChange L).toAffine.Point),
      Function.Injective e ∧
        ∀ P : (W.baseChange L).toAffine.Point, ℓ • P = 0 ↔ ∃ v, e v = P := by
  intro W hd ℓ hℓ _
  let A := AlgebraicClosure ℚ
  letI : Algebra.IsAlgebraic ℚ A := ee_closure_alg _
  let φ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨e,he⟩ := ee_rank _ (ee_tor_count (K := A) W hd ℓ)
  obtain ⟨L,hL,hG,hm⟩ := ee_field φ (fun v => xx (e v)) (fun v => yy (e v))
  let i := IsScalarTower.toAlgHom ℚ L ℂ
  let f := (Affine.Point.map (W' := W.toAffine) φ).comp e
  have hf : Function.Injective f := (Affine.Point.map_injective (W' := W.toAffine) φ).comp he
  let ι := Affine.Point.map (W' := W.toAffine) i
  have hi : Function.Injective ι := Affine.Point.map_injective (W' := W.toAffine) i
  have hp (v) : ∃ Q, ι Q = f v := by
    obtain ⟨hx,hy⟩ := hm v
    change ∃ Q, ι Q = Affine.Point.map (W' := W.toAffine) φ (e v)
    cases h : e v with
    | zero => exact ⟨0,rfl⟩
    | some x y hy' =>
      rw [h,xx_some] at hx
      rw [h] at hy
      let x' : L := ⟨φ x,hx⟩
      let y' : L := ⟨φ y,hy⟩
      have hn : (W.baseChange L).toAffine.Nonsingular x' y' :=
        (W.toAffine.baseChange_nonsingular i.injective x' y').mp
          ((W.toAffine.baseChange_nonsingular φ.injective x y).mpr hy')
      exact ⟨Affine.Point.some x' y' hn,rfl⟩
  choose g hg using hp
  let w : (Fin 2 → ZMod ℓ) →+ (W.baseChange L).toAffine.Point :=
    { toFun := g
      map_zero' := by apply hi; rw [hg,map_zero,map_zero]
      map_add' := by
        intro u v
        apply hi
        rw [hg,map_add,map_add,hg,hg] }
  have hw (v) : ι (w v) = f v := hg v
  refine ⟨L,hL,hG,w,fun u v h => hf ?_,?_⟩
  · rw [← hw,← hw,h]
  intro P
  have h := ee_full (ee_tor_count (K := ℂ) W hd ℓ) f hf (ι P)
  constructor
  · intro hP
    obtain ⟨v,hv⟩ := h.mp (by rw [← map_nsmul,hP,map_zero])
    exact ⟨v,hi ((hw v).trans hv)⟩
  · rintro ⟨v,rfl⟩
    apply hi
    rw [map_nsmul,map_zero]
    exact h.mpr ⟨v,(hw v).symm⟩

end

/-! ## Reduction and the point at infinity -/

section
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k) {V : Affine K} {E : Affine k}

/-- A pair of points with common integral coordinates, including the origin. -/
inductive Red (i : R →+* K) (r : R →+* k) {V : Affine K} {E : Affine k} : V.Point → E.Point → Prop where
  | zero : Red i r (V := V) (E := E) 0 0
  | some (x y : R) (h : V.Nonsingular (i x) (i y)) (g : E.Nonsingular (r x) (r y)) :
      Red i r (Affine.Point.some _ _ h) (Affine.Point.some _ _ g)

def IntPt (P : V.Point) := ∃ x : R × R, (i x.1,i x.2) = vec P
end

/-! ## The first term of the inverse abscissa -/

section
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k)

def Patch {V : Affine K} (T c : R) (P : V.Point) :=
  ∃ a : K, a ≠ 0 ∧ (1,i (T*c)) = a • vec P

lemma gr_coeff (W : Affine R) {T : R} (ht : r T = 0) (c : R) :
    ∃ A B : R, r A = 1 ∧ r B = 2*(1+r c) ∧
      let v := bi (W.map i) (sym (1,i (T*c)) (1,i (T*1)))
      v.1 = i A ∧ v.2.1 = i (T*B) := by
  let A := 1-W.b₄*(T*c*T)-W.b₆*(T+T*c)*(T*c*T)-W.b₈*(T*c*T)^2
  let B := 2*(1+c)+W.b₂*(c*T)+W.b₄*(T+T*c)*(c*T)+W.b₆*T*(c*T)^2
  refine ⟨A,B,by simp [A,ht],by simp [B,ht,map_ofNat],?_⟩
  dsimp only [bi,sym,A,B]
  simp only [map_b₂,map_b₄,map_b₆,map_b₈,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat]
  constructor <;> ring

lemma gr_pair {V : Affine K} (hu : ∀ a, r a ≠ 0 → IsUnit a)
    {T A B d : R} (ha : r A = 1) {P Q : V.Point}
    (hd : Patch i T d Q) (z : K) (hz : z ≠ 0)
    (hs : z * ((vec P).1*(vec Q).1) = i A)
    (ht : z * ((vec P).1*(vec Q).2+(vec P).2*(vec Q).1) = i (T*B)) :
    ∃ e, r e = r B - r d ∧ Patch i T e P := by
  obtain ⟨u,hu'⟩ := hu A (by rw [ha]; exact one_ne_zero)
  obtain ⟨q,hq,hqq⟩ := hd
  have he := congrArg Prod.fst hqq
  have hf := congrArg Prod.snd hqq
  change 1 = q * (vec Q).1 at he
  change i (T*d) = q * (vec Q).2 at hf
  have hy : (vec Q).2 = (vec Q).1 * i (T*d) := by
    rw [hf,← mul_assoc,mul_comm _ q,← he,one_mul]
  have hv : i A ≠ 0 := by rw [← hu']; exact (u.isUnit.map i).ne_zero
  have hx : (vec P).1 ≠ 0 := by
    intro h
    apply hv
    simp [← hs,h]
  have hw : (vec Q).1 ≠ 0 := by
    intro h
    apply hv
    simp [← hs,h]
  let e := B*(↑(u⁻¹) : R) - d
  have hru : r (↑(u⁻¹) : R) = 1 := by
    have h := congrArg r u.mul_inv
    rwa [map_mul,hu',ha,one_mul,map_one] at h
  have hbe : B = A*(e+d) := by
    dsimp only [e]
    rw [sub_add_cancel,← hu',mul_left_comm,u.mul_inv,mul_one]
  have hp : (vec P).2 = (vec P).1 * i (T*e) := by
    rw [hy,hbe] at ht
    apply mul_right_cancel₀ hw
    apply mul_left_cancel₀ hz
    simp only [map_mul,map_add,← hs] at ht ⊢
    linear_combination ht
  refine ⟨e,by simp [e,hru],(vec P).1⁻¹,inv_ne_zero hx,?_⟩
  exact Prod.ext (inv_mul_cancel₀ hx).symm (by
    change i (T*e) = (vec P).1⁻¹ * (vec P).2
    rw [hp,inv_mul_cancel_left₀ hx])
end

/-! ## The inverse abscissa of a multiple -/

section
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k) (W : Affine R) [(W.map i).IsElliptic]

lemma gr_step (hu : ∀ a, r a ≠ 0 → IsUnit a)
    {T c d : R} (ht : r T = 0) {P Q : (W.map i).toAffine.Point}
    (hp : Patch i T c P) (hq : Patch i T 1 Q) (hd : Patch i T d (P-Q)) :
    ∃ e, r e = 2*(1+r c)-r d ∧ Patch i T e (P+Q) := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  obtain ⟨z,hz,ez⟩ := ee_addition P Q
  obtain ⟨A,B,hA,hB,hs,hm⟩ := gr_coeff i r W ht c
  rw [ea,eb,sym_smul,bi_smul,ez,smul_smul] at hs hm
  rw [← hB]
  exact gr_pair i r hu hA hd ((a*b)^2*z)
    (mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb)) hz) hs hm

lemma gr_mul (hu : ∀ a, r a ≠ 0 → IsUnit a)
    {T : R} (ht : r T = 0) {Q : (W.map i).toAffine.Point}
    (hq : Patch i T 1 Q) (n : ℕ) :
    ∃ c, r c = (n:k)^2 ∧ Patch i T c (n • Q) := by
  let D (m : ℕ) := ∃ c, r c = (m:k)^2 ∧ Patch i T c (m • Q)
  suffices D n ∧ D (n+1) from this.1
  induction n with
  | zero =>
    constructor
    · exact ⟨0,by simp,1,one_ne_zero,by simp⟩
    · exact ⟨1,by simp,by simpa using hq⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨d,hd,ed⟩ := ih.1
    obtain ⟨c,hc,ec⟩ := ih.2
    have hsub : Patch i T d ((n+1) • Q - Q) := by rwa [succ_nsmul,add_sub_cancel_right]
    obtain ⟨e,he,ee⟩ := gr_step i r W hu ht ec hq hsub
    refine ⟨e,?_,by rw [succ_nsmul]; exact ee⟩
    rw [he,hd,hc]
    push_cast
    ring

lemma gr_at_zero (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hi : Function.Injective i) {T : R} (ht : r T = 0)
    {Q : (W.map i).toAffine.Point} (hq : Patch i T 1 Q)
    {n : ℕ} (hn : (n : k) ≠ 0) (ho : n • Q = 0) : T = 0 := by
  obtain ⟨c,hc,a,ha,he⟩ := gr_mul i r W hu ht hq n
  rw [ho,vec_zero] at he
  have hm : i T * i c = 0 := by
    rw [← map_mul]
    simpa using congrArg Prod.snd he
  have hne : i c ≠ 0 := fun h => pow_ne_zero 2 hn (hc.symm.trans (by
    rw [(map_eq_zero_iff i hi).mp h,map_zero]))
  exact (map_eq_zero_iff i hi).mp ((mul_eq_zero.mp hm).resolve_right hne)
end

/-! ## Integral coordinates -/

lemma gr_y {K : Type} [Field K] (R : Subring K) (hv : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R)
    (W : WeierstrassCurve ℤ) {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : x ∈ R) : y ∈ R := by
  rcases hv y with hy | hi
  · exact hy
  by_cases hy : y = 0
  · rw [hy]
    exact R.zero_mem
  have he : (y + (W.a₁ : K) * x + (W.a₃ : K)) * y =
      x^3 + (W.a₂ : K) * x^2 + (W.a₄ : K) * x + (W.a₆ : K) := by
    rw [add_mul, add_mul, ← sq y]
    exact (WeierstrassCurve.Affine.equation_iff x y).mp h
  have hr : x^3 + (W.a₂ : K) * x^2 + (W.a₄ : K) * x + (W.a₆ : K) ∈ R :=
    R.add_mem (R.add_mem (R.add_mem (R.pow_mem hx 3)
      (R.mul_mem (intCast_mem R W.a₂) (R.pow_mem hx 2)))
      (R.mul_mem (intCast_mem R W.a₄) hx)) (intCast_mem R W.a₆)
  have hs := R.mul_mem hr hi
  rw [← he, mul_inv_cancel_right₀ hy] at hs
  simpa only [add_sub_cancel_right] using
    R.sub_mem (R.sub_mem hs (intCast_mem R W.a₃)) (R.mul_mem (intCast_mem R W.a₁) hx)

/-! ## Compatibility with addition -/

section
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  {i : R →+* K} {r : R →+* k} {V : Affine K} {E : Affine k}
  {P Q : V.Point} {A B : E.Point}

lemma Red.integral (h : Red i r P A) : IntPt i P := by
  cases h with
  | zero => exact ⟨(1,0),by simp⟩
  | some x y _ _ => exact ⟨(x,1),by simp⟩

lemma Red.congr (hi : Function.Injective i) (h : Red i r P A)
    (g : Red i r Q B) (he : P = Q) : A = B := by
  cases h <;> cases g
  · rfl
  · contradiction
  · contradiction
  · obtain ⟨hx,hy⟩ := Affine.Point.some.inj he
    simp only [Affine.Point.some.injEq,hi hx,hi hy,and_self]

lemma Red.zero_iff (h : Red i r P A) : A = 0 ↔ P = 0 := by
  cases h with
  | zero => exact iff_of_true rfl rfl
  | some _ _ a b => exact iff_of_false (Affine.Point.some_ne_zero b) (Affine.Point.some_ne_zero a)

lemma gr_some {x y : K} {u v : k} (ha : V.Nonsingular x y) (hb : E.Nonsingular u v)
    (X Y : R) (hx : i X = x) (hy : i Y = y) (hu : r X = u) (hv : r Y = v) :
    Red i r (Affine.Point.some x y ha) (Affine.Point.some u v hb) := by
  subst x y u v
  exact .some X Y ha hb

lemma gr_div (hu : ∀ a, r a ≠ 0 → IsUnit a) (i : R →+* K)
    (a d : R) (hd : r d ≠ 0) : ∃ z, i z = i a / i d ∧ r z = r a / r d := by
  obtain ⟨w,rfl⟩ := hu d hd
  refine ⟨a*(↑(w⁻¹) : R),?_,?_⟩
  · apply (eq_div_iff (w.isUnit.map i).ne_zero).mpr
    rw [← map_mul,mul_assoc,w.inv_mul,mul_one]
  · apply (eq_div_iff hd).mpr
    rw [← map_mul,mul_assoc,w.inv_mul,mul_one]
end

section
open Affine.Point
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k) (W : Affine R)

lemma gr_add_slope {x y u v : R}
    (h : (W.map i).toAffine.Nonsingular (i x) (i y))
    (g : (W.map i).toAffine.Nonsingular (i u) (i v))
    (h' : (W.map r).toAffine.Nonsingular (r x) (r y))
    (g' : (W.map r).toAffine.Nonsingular (r u) (r v))
    (he : ¬(i x = i u ∧ i y = (W.map i).toAffine.negY (i u) (i v)))
    (he' : ¬(r x = r u ∧ r y = (W.map r).toAffine.negY (r u) (r v)))
    (t : R) (ht : i t = (W.map i).toAffine.slope (i x) (i u) (i y) (i v))
    (ht' : r t = (W.map r).toAffine.slope (r x) (r u) (r y) (r v)) :
    Red i r (Affine.Point.some _ _ h + Affine.Point.some _ _ g)
      (Affine.Point.some _ _ h' + Affine.Point.some _ _ g') := by
  rw [add_some he,add_some he']
  refine gr_some _ _ (W.addX x u t) (W.addY x u y t) ?_ ?_ ?_ ?_
  · rw [← Affine.map_addX,ht]
  · rw [← Affine.map_addY,ht]
  · rw [← Affine.map_addX,ht']
  · rw [← Affine.map_addY,ht']
end

lemma gr_unit {R K k : Type} [CommRing R] [Field K] [Field k]
    (i : R →+* K) (r : R →+* k) (hi : Function.Injective i)
    (W : Affine R) [(W.map r).IsElliptic] (x u d : R)
    {P Q : (W.map i).toAffine.Point} (hP : IntPt i P) (hQ : IntPt i Q)
    (he : bi (W.map i) (sym (i x,1) (i u,1)) = (i d)^2 • sym (vec P) (vec Q)) :
    r d ≠ 0 := by
  obtain ⟨p,hp⟩ := hP
  obtain ⟨q,hq⟩ := hQ
  rw [← hp, ← hq] at he
  let f := fun v : R × R × R => (i v.1, i v.2.1, i v.2.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (hi (congrArg Prod.fst h))
      (Prod.ext (hi (congrArg (fun v : K × K × K => v.2.1) h))
        (hi (congrArg (fun v : K × K × K => v.2.2) h)))
  have h : bi W (sym (x,1) (u,1)) = d^2 • sym p q := by
    apply hf
    simpa [f, bi, sym, Prod.smul_mk, smul_eq_mul, map_ofNat] using he
  intro hd
  have hv : sym (r x,1) (r u,1) ≠ 0 := by
    intro h0
    simpa [sym] using congrArg (fun v : k × k × k => v.2.2) h0
  apply bi_nonzero (W.map r) _ hv
  change bi (W.map r) (sym (r x,1) (r u,1)) = (0,0,0)
  have hr := congrArg (fun v : R × R × R => (r v.1, r v.2.1, r v.2.2)) h
  simpa [bi, sym, Prod.smul_mk, smul_eq_mul, map_ofNat, hd] using hr

section
open Affine.Point
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k) (W : Affine R) [(W.map r).IsElliptic]

lemma gr_dbl {V : Affine K} {x y : K} (h : V.Nonsingular x y) (hn : y ≠ V.negY x y) :
    let P := Affine.Point.some x y h
    bi V (sym (x,1) (x,1)) = (y-V.negY x y)^2 • sym (vec (P+P)) (vec (P-P)) := by
  intro P
  have hd := ee_double_den V h.1
  have he := ee_double_num V h.1 hn
  dsimp only [P]
  rw [sub_self,vec_zero,add_self_of_Y_ne hn]
  simp only [vec_some,sym,bi,Prod.smul_mk,smul_eq_mul]
  exact Prod.ext (by dsimp only; linear_combination -he)
    (Prod.ext (by dsimp only; linear_combination -hd) (by dsimp only; ring))

set_option maxHeartbeats 650000 in
lemma gr_plus (hi : Function.Injective i) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    {P Q : (W.map i).toAffine.Point} {A B : (W.map r).toAffine.Point}
    (hP : Red i r P A) (hQ : Red i r Q B)
    (hplus : IntPt i (P+Q)) (hminus : IntPt i (P-Q)) :
    Red i r (P+Q) (A+B) := by
  cases hP with
  | zero => simpa using hQ
  | some x y h h' =>
    cases hQ with
    | zero => simpa using Red.some (i := i) (r := r) x y h h'
    | some u v g g' =>
      by_cases he : i x = i u
      · have ex := hi he
        subst u
        by_cases hn : i y = (W.map i).toAffine.negY (i x) (i v)
        · rw [Affine.map_negY] at hn
          have e : r y = (W.map r).toAffine.negY (r x) (r v) := by
            rw [Affine.map_negY,hi hn]
          rw [add_of_Y_eq rfl (show i y = (W.map i).toAffine.negY (i x) (i v) by
            rw [Affine.map_negY,hn]),add_of_Y_eq rfl e]
          exact .zero
        have hyy := (Affine.Y_eq_of_X_eq h.1 g.1 rfl).resolve_right hn
        have ey := hi hyy
        subst v
        let d := y - W.negY x y
        let a := 3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y
        have hd := gr_unit i r hi W x x d hplus hminus
          (by dsimp only [d]; rw [map_sub,← Affine.map_negY]; exact gr_dbl h hn)
        have hn' : r y ≠ (W.map r).toAffine.negY (r x) (r y) := by
          rw [Affine.map_negY]
          apply sub_ne_zero.mp
          rw [← map_sub]
          exact hd
        obtain ⟨t,ht,ht'⟩ := gr_div hu i a d hd
        apply gr_add_slope i r W h h h' h' (fun e => hn e.2) (fun e => hn' e.2) t
        · rw [ht,Affine.slope_of_Y_ne rfl hn,Affine.map_negY]
          simp [a,d,map_ofNat]
        · rw [ht',Affine.slope_of_Y_ne rfl hn',Affine.map_negY]
          simp [a,d,map_ofNat]
      · have hd := gr_unit i r hi W x u (x-u) hplus hminus
          (by rw [map_sub]; exact ee_sum_diff _ h g he)
        rw [map_sub] at hd
        have he' := sub_ne_zero.mp hd
        obtain ⟨t,ht,ht'⟩ := gr_div hu i (y-v) (x-u) (by rw [map_sub]; exact hd)
        apply gr_add_slope i r W h g h' g' (fun e => he e.1) (fun e => he' e.1) t
        · rw [ht,map_sub,map_sub,Affine.slope_of_X_ne he]
        · rw [ht',map_sub,map_sub,Affine.slope_of_X_ne he']
end

/-! ## Specialisation on torsion -/

section
variable {K k : Type} [Field K] [Field k] (R : Subring K) (r : R →+* k)

lemma gr_x (W : Affine R) [(W.map R.subtype).IsElliptic]
    (hv : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    {x y : K} (h : (W.map R.subtype).toAffine.Nonsingular x y)
    {n : ℕ} (hn : (n : k) ≠ 0) (ho : n • Affine.Point.some _ _ h = 0) :
    x ∈ R := by
  by_contra hx
  have hx' : x ≠ 0 := fun e => hx (e.symm ▸ R.zero_mem)
  let T : R := ⟨x⁻¹,(hv x).resolve_left hx⟩
  have ht : r T = 0 := by
    by_contra he
    obtain ⟨u,hu'⟩ := hu T he
    have h1 := congrArg R.subtype u.inv_mul
    rw [map_mul,map_one,hu'] at h1
    have h2 : R.subtype (↑(u⁻¹) : R) = x := by
      apply mul_right_cancel₀ (inv_ne_zero hx')
      rw [mul_inv_cancel₀ hx']
      exact h1
    exact hx (h2 ▸ (↑(u⁻¹) : R).property)
  have hq : Patch R.subtype T 1 (Affine.Point.some _ _ h) := by
    refine ⟨x⁻¹,inv_ne_zero hx',?_⟩
    rw [vec_some,mul_one]
    exact Prod.ext (inv_mul_cancel₀ hx').symm (mul_one _).symm
  have hz := gr_at_zero R.subtype r W hu Subtype.val_injective ht hq hn ho
  exact inv_ne_zero hx' (congrArg R.subtype hz)

lemma gr_exists_aux (W : Affine R) [(W.map R.subtype).IsElliptic] [(W.map r).IsElliptic]
    (hv : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hy : ∀ x y : K, (W.map R.subtype).toAffine.Equation x y → x ∈ R → y ∈ R)
    {n : ℕ} (hn : (n : k) ≠ 0) (P : (W.map R.subtype).toAffine.Point) (ho : n • P = 0) :
    ∃ A : (W.map r).toAffine.Point, Red R.subtype r P A := by
  cases P with
  | zero => exact ⟨0,.zero⟩
  | some x y h =>
    have hx := gr_x R r W hv hu h hn ho
    let X : R := ⟨x,hx⟩
    let Y : R := ⟨y,hy x y h.1 hx⟩
    have he : W.Equation X Y :=
      (W.map_equation (f := R.subtype) Subtype.val_injective X Y).mp h.1
    have hs : (W.map r).toAffine.Nonsingular (r X) (r Y) :=
      (Affine.equation_iff_nonsingular).mp (he.map r)
    exact ⟨Affine.Point.some _ _ hs,.some X Y h hs⟩

lemma gr_group {V : Affine K} {E : Affine k} [V.IsElliptic] [E.IsElliptic]
    (W : Affine R) (hvW : W.map R.subtype = V) (heW : W.map r = E)
    (hv : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hy : ∀ x y : K, V.Equation x y → x ∈ R → y ∈ R)
    {n : ℕ} (hn : (n : k) ≠ 0) {G : Type} [AddCommGroup G]
    (e : G →+ V.Point) (he : Function.Injective e) (hG : ∀ v, n • e v = 0) :
    ∃ j : G →+ E.Point, Function.Injective j ∧ ∀ v, Red R.subtype r (e v) (j v) := by
  subst V E
  have hi : Function.Injective R.subtype := Subtype.val_injective
  choose g hg using fun v => gr_exists_aux R r W hv hu hy hn (e v) (hG v)
  let j : G →+ (W.map r).toAffine.Point :=
    { toFun := g
      map_zero' := (hg 0).zero_iff.mpr (map_zero e)
      map_add' := by
        intro u v
        have ha := (hg (u+v)).integral
        have hs := (hg (u-v)).integral
        rw [map_add] at ha
        rw [map_sub] at hs
        exact Red.congr hi (hg (u+v))
          (gr_plus R.subtype r W hi hu (hg u) (hg v) ha hs) (map_add e u v) }
  refine ⟨j,?_,hg⟩
  intro u v h
  have h0 : j (u-v) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (he (((hg (u-v)).zero_iff.mp h0).trans (map_zero e).symm))
lemma gr_group_dec [d : DecidableEq K] {V : Affine K} {E : Affine k} [V.IsElliptic] [E.IsElliptic]
    (W : Affine R) (hvW : W.map R.subtype = V) (heW : W.map r = E)
    (hv : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hy : ∀ x y : K, V.Equation x y → x ∈ R → y ∈ R)
    {n : ℕ} (hn : (n : k) ≠ 0) {G : Type} [AddCommGroup G]
    (e : G →+ V.Point) (he : Function.Injective e) (hG : ∀ v, n • e v = 0) :
    ∃ j : G →+ E.Point, Function.Injective j ∧ ∀ v, Red R.subtype r (e v) (j v) := by
  have hh : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  exact gr_group R r W hvW heW hv hu hy hn e he hG
end

/-! ## Reduction at a prime of the ring of integers -/

lemma gr_local (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) [NumberField L]
    (P : Ideal (𝓞 L)) (hm : P.IsMaximal) (hp : (p : 𝓞 L) ∈ P) :
    ∃ (R : Subring L) (r : R →+* AlgebraicClosure (ZMod p)),
      (∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) ∧
      (∀ x : R, r x ≠ 0 → IsUnit x) ∧
      (∀ x : 𝓞 L, ∃ y : R, (y : L) = x ∧ (r y = 0 ↔ x ∈ P)) ∧
      (∀ x : R, ∃ a b : 𝓞 L, b ∉ P ∧ (x : L) * (b : L) = (a : L)) := by
  letI : P.IsMaximal := hm
  letI : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  letI : CharP (𝓞 L ⧸ P) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    have h : Ideal.Quotient.mk P (p : 𝓞 L) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rwa [map_natCast] at h
  letI : Algebra (ZMod p) (𝓞 L ⧸ P) := ZMod.algebra _ _
  letI : Algebra.IsAlgebraic (ZMod p) (𝓞 L ⧸ P) := Algebra.IsAlgebraic.of_finite _ _
  let j : (𝓞 L ⧸ P) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let f := j.toRingHom.comp (Ideal.Quotient.mk P)
  have hf (a : 𝓞 L) : f a = 0 ↔ a ∈ P := by
    change j (Ideal.Quotient.mk P a) = 0 ↔ a ∈ P
    rw [map_eq_zero_iff j j.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hunit (b : P.primeCompl) : IsUnit (f b) :=
    isUnit_iff_ne_zero.mpr (fun h => b.property ((hf b).mp h))
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨P, hm.isPrime, (P.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'⟩
  let V := v.valuationSubringAtPrime L
  letI : IsLocalization P.primeCompl V := by
    change IsLocalization v.asIdeal.primeCompl (v.valuationSubringAtPrime L)
    exact Localization.subalgebra.isLocalization_ofField L v.asIdeal.primeCompl
      v.asIdeal.primeCompl_le_nonZeroDivisors
  let r : V →+* AlgebraicClosure (ZMod p) := IsLocalization.lift (S := V) hunit
  have hz (a : 𝓞 L) : r (algebraMap (𝓞 L) V a) = 0 ↔ a ∈ P := by
    dsimp only [r]
    rw [IsLocalization.lift_eq, hf]
  have hu (x : V) (hx : r x ≠ 0) : IsUnit x := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl x
    change x * algebraMap (𝓞 L) V b = algebraMap (𝓞 L) V a at hab
    have ha : a ∉ P := by
      intro h
      have h0 := (hz a).mpr h
      rw [← hab, map_mul] at h0
      exact (mul_ne_zero hx ((hz b).not.mpr b.property)) h0
    apply isUnit_of_mul_isUnit_left (y := algebraMap (𝓞 L) V b)
    rw [hab]
    exact IsLocalization.map_units V (⟨a, ha⟩ : P.primeCompl)
  have hd (x : V) : ∃ a b : 𝓞 L, b ∉ P ∧ (x : L) * (b : L) = (a : L) := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl x
    exact ⟨a, b, b.property, congrArg (fun z : V => (z : L)) hab⟩
  exact ⟨V.toSubring, r, V.mem_or_inv_mem, hu,
    fun a => ⟨algebraMap (𝓞 L) V a, rfl, hz a⟩, hd⟩

/-! ## Frobenius on coordinates -/

lemma gr_frob (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (P : Ideal (𝓞 L)) (σ : L ≃ₐ[ℚ] L) (hσ : ∀ x : 𝓞 L, σ • x - x^p ∈ P)
    (R : Subring L) (r : R →+* AlgebraicClosure (ZMod p))
    (hker : ∀ x : 𝓞 L, ∃ y : R, (y : L) = x ∧ (r y = 0 ↔ x ∈ P))
    (hfrac : ∀ x : R, ∃ a b : 𝓞 L, b ∉ P ∧ (x : L) * (b : L) = (a : L))
    (x y : R) (hy : (y : L) = σ (x : L)) : r y = (r x)^p := by
  have hlift (a : 𝓞 L) : ∃ u v : R, (u : L) = a ∧ (v : L) = σ (a : L) ∧
      (r u = 0 ↔ a ∈ P) ∧ r v = (r u)^p := by
    obtain ⟨u, hu, hu₀⟩ := hker a
    obtain ⟨v, hv, _⟩ := hker (σ • a)
    obtain ⟨z, hz, hz₀⟩ := hker (σ • a - a^p)
    have hv' : (v : L) = σ (a : L) := hv
    refine ⟨u, v, hu, hv', hu₀, ?_⟩
    have he : z = v - u^p := by
      apply Subtype.ext
      change (z : L) = (v : L) - (u : L)^p
      rw [hv', hu]
      exact hz
    have hzero := hz₀.mpr (hσ a)
    rwa [he, map_sub, map_pow, sub_eq_zero] at hzero
  obtain ⟨a, b, hb, hab⟩ := hfrac x
  obtain ⟨A, A', hA, hA', _, hrA⟩ := hlift a
  obtain ⟨B, B', hB, hB', hrB₀, hrB⟩ := hlift b
  have hxB : x * B = A := by
    apply Subtype.ext
    change (x : L) * (B : L) = (A : L)
    rw [hB, hA]
    exact hab
  have hyB : y * B' = A' := by
    apply Subtype.ext
    change (y : L) * (B' : L) = (A' : L)
    rw [hy, hB', hA', ← map_mul, hab]
  have h := congrArg r hyB
  rw [map_mul, hrB, hrA, ← hxB, map_mul, mul_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero p (mt hrB₀.mp hb)) h

lemma gr_action (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) (σ : L ≃ₐ[ℚ] L)
    (R : Subring L) (r : R →+* AlgebraicClosure (ZMod p))
    (hs : ∀ x y : R, (y : L) = σ (x : L) → r y = (r x)^p)
    (W : WeierstrassCurve ℤ) (E : WeierstrassCurve (ZMod p))
    {P Q : (W.baseChange L).toAffine.Point}
    {A B : (E.baseChange (AlgebraicClosure (ZMod p))).toAffine.Point}
    (hp : Red R.subtype r P A) (hq : Red R.subtype r Q B)
    (he : Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = Q) :
    Affine.Point.map (W' := E.toAffine)
      (FiniteField.frobeniusAlgHom (ZMod p) (AlgebraicClosure (ZMod p))) A = B := by
  let k := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) k
  have hpow (z : k) : φ z = z^p := by
    rw [show φ z = z^Fintype.card (ZMod p) from rfl,ZMod.card]
  cases hp <;> cases hq
  · rfl
  · rw [map_zero] at he
    contradiction
  · rw [Affine.Point.map_some] at he
    contradiction
  · rw [Affine.Point.map_some,Affine.Point.some.injEq] at he ⊢
    exact ⟨(hpow _).trans (hs _ _ he.1.symm).symm,
      (hpow _).trans (hs _ _ he.2.symm).symm⟩

set_option maxHeartbeats 1000000 in
theorem gr_reduction :
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime],
    let E := W.map (Int.castRingHom (ZMod p))
    E.Δ ≠ 0 →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
    ∀ (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
      (P : Ideal (𝓞 L)), P.IsMaximal → (p : 𝓞 L) ∈ P →
    ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x^p ∈ P) →
    ∀ e : (Fin 2 → ZMod ℓ) →+ (W.baseChange L).toAffine.Point, Function.Injective e →
    let k := AlgebraicClosure (ZMod p)
    ∃ j : (Fin 2 → ZMod ℓ) →+ (E.baseChange k).toAffine.Point, Function.Injective j ∧
      ∀ v w, WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom (e v) = e w →
        WeierstrassCurve.Affine.Point.map (W' := E.toAffine)
          (FiniteField.frobeniusAlgHom (ZMod p) k) (j v) = j w := by
  intro W p hp E hd ℓ hℓ hne L hL hG P hP hpP σ hσ e he k
  obtain ⟨R,r,hv,hu,hker,hfrac⟩ := gr_local p L P hP hpP
  let U := W.baseChange R
  have hi : U.map R.subtype = W.baseChange L := by
    rw [show U.map R.subtype = W.map (R.subtype.comp (algebraMap ℤ R)) from rfl]
    exact congrArg W.map (Subsingleton.elim _ _)
  have hr : U.map r = E.baseChange k := by
    change W.map (r.comp (algebraMap ℤ R)) =
      W.map ((algebraMap (ZMod p) k).comp (Int.castRingHom (ZMod p)))
    exact congrArg W.map (Subsingleton.elim _ _)
  have hd0 : W.Δ ≠ 0 := fun h => hd (by
    rw [show E.Δ = Int.castRingHom (ZMod p) W.Δ from W.map_Δ _,h,map_zero])
  have hdL : (W.baseChange L).Δ ≠ 0 := by
    rw [show (W.baseChange L).Δ = algebraMap ℤ L W.Δ from W.map_Δ _]
    simpa using (show (W.Δ : L) ≠ 0 by exact_mod_cast hd0)
  letI : (W.baseChange L).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hdL⟩
  letI : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  letI : (E.baseChange k).IsElliptic := by
    change (E.map (algebraMap (ZMod p) k)).IsElliptic
    infer_instance
  have hn : (ℓ : k) ≠ 0 := fun h => hne
    ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h)).symm
  have ht (v : Fin 2 → ZMod ℓ) : ℓ • e v = 0 := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ℓ),ZMod.natCast_self,zero_smul,map_zero]
  obtain ⟨j,hj,hj'⟩ := gr_group_dec R r (G := Fin 2 → ZMod ℓ) (n := ℓ)
    (V := (W.baseChange L).toAffine) (E := (E.baseChange k).toAffine) U.toAffine hi hr hv hu
    (fun _ _ => gr_y R hv W) hn e he ht
  exact ⟨j,hj,fun v w =>
    gr_action p L σ R r (gr_frob p L P σ hσ R r hker hfrac) W E (hj' v) (hj' w)⟩

/-! ## Matrices of the Galois action -/

theorem rc_action :
  ∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : (Fin 2 → ZMod ℓ) →+ V), Function.Injective e →
    (∀ P : V, ℓ • P = 0 ↔ ∃ v, e v = P) →
    ∀ T : G → V →+ V, (∀ x, T 1 x = x) → (∀ g h x, T (g*h) x = T g (T h x)) →
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure (ZMod ℓ)),
      ∀ g : G, ∃ A : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
        (∀ v, T g (e v) = e (A.mulVec v)) ∧
        (ρ g).val = A.map (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))) := by
  intro G _ V _ ℓ _ e he ht T h1 hm
  have htor (g : G) (v : Fin 2 → ZMod ℓ) : ∃ w, e w = T g (e v) := by
    rw [← ht,← map_nsmul,(ht (e v)).mpr ⟨v,rfl⟩,map_zero]
  choose u hu using htor
  have hsm (a : ZMod ℓ) (v : Fin 2 → ZMod ℓ) : e (a • v) = a.val • e v := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ℓ),ZMod.natCast_zmod_val]
  let A (g : G) : Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
    Matrix.of fun i j => if j = 0 then u g ![1,0] i else u g ![0,1] i
  have ha (g : G) (v : Fin 2 → ZMod ℓ) : e ((A g).mulVec v) = T g (e v) := by
    have hv : v = v 0 • ![1,0] + v 1 • ![0,1] := by
      ext i
      fin_cases i <;> simp
    have hv' : (A g).mulVec v = v 0 • u g ![1,0] + v 1 • u g ![0,1] := by
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hv',map_add,hsm,hsm,hu,hu]
    conv_rhs => rw [hv,map_add,hsm,hsm,map_add,map_nsmul,map_nsmul]
  let B : G →* Matrix (Fin 2) (Fin 2) (ZMod ℓ) := {
    toFun := A
    map_one' := by
      apply Matrix.ext_of_mulVec_single
      intro i
      apply he
      rw [Matrix.one_mulVec,ha,h1]
    map_mul' := by
      intro g h
      apply Matrix.ext_of_mulVec_single
      intro i
      apply he
      rw [← Matrix.mulVec_mulVec,ha,ha,ha,hm] }
  let r := algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))
  let m : Matrix (Fin 2) (Fin 2) (ZMod ℓ) →+*
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod ℓ)) := r.mapMatrix
  exact ⟨(m.toMonoidHom.comp B).toHomUnits,fun g => ⟨A g,fun v => (ha g v).symm,rfl⟩⟩

/-! ## The good Frobenius polynomial -/

set_option maxHeartbeats 1200000 in
theorem main : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro W hd _ N ap ℓ hℓ h5
  obtain ⟨L,hL,hg,e,he,htors⟩ := ee_torsion W hd ℓ h5
  let T (σ : L ≃ₐ[ℚ] L) := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom
  have h1 (x : (W.baseChange L).toAffine.Point) : T 1 x = x := by cases x <;> rfl
  have hmul (g h : L ≃ₐ[ℚ] L) (x : (W.baseChange L).toAffine.Point) :
      T (g*h) x = T g (T h x) := by cases x <;> rfl
  obtain ⟨ρ,hρ⟩ := rc_action _ _ ℓ e he htors T h1 hmul
  refine ⟨L,hL,hg,ρ,?_⟩
  intro p hp hn P hP hpP σ hσ
  letI : Fact p.Prime := ⟨hp⟩
  have hne : ℓ ≠ p := fun e => hn (dvd_mul_of_dvd_left (dvd_of_eq e.symm) _)
  let E := W.map (Int.castRingHom (ZMod p))
  have hgood : E.Δ ≠ 0 := by
    intro hz
    rw [show E.Δ = (W.Δ : ZMod p) from W.map_Δ _,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hz
    have hm : p ∈ W.Δ.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,hz,Int.natAbs_ne_zero.mpr hd⟩
    have hpN : p ∣ N := Finset.dvd_prod_of_mem (fun q => q) hm
    exact hn (dvd_mul_of_dvd_right hpN _)
  obtain ⟨A,hA,eq⟩ := hρ σ
  obtain ⟨j,hj,hred⟩ := gr_reduction W p hgood ℓ hne L P hP hpP σ hσ e he
  obtain ⟨htr,hd₁⟩ := ee_finite_field p E hgood ℓ h5 hne j hj A (fun v => hred v _ (hA v))
  let i := algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))
  rw [eq]
  constructor
  · have h := congrArg i htr
    rw [Matrix.trace_fin_two,map_add,map_intCast] at h
    rw [Matrix.trace_fin_two]
    exact h
  · have h := congrArg i hd₁
    rw [i.map_det,map_natCast] at h
    exact h

end ResidualCurve
end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1.H2 := ResidualCurve.main
