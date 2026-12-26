import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Frobenius at a multiplicative prime via the nodal cubic

Use the same torsion basis for good primes and for the given
multiplicative prime. On the nodal cubic the parameter of a smooth
point is the ratio of its two tangent coordinates. Integral
multiplication polynomials lift a point whose parameter is a
primitive root of unity.

Reduction of its abscissa identifies a Frobenius eigenvector up to
sign. A secant with the original point fixes the sign, which depends
on whether Frobenius exchanges the tangents. The determinant at this
prime follows from the action on roots of unity and a count of primes
of degree one in intermediate fields.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/49322380f1b697a7addb00dd053a68d9a40288f9/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16d5f0ea6f7abf20acdba5464c456db7c3d6315b/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2efc1c30fd05b7c8e31f2299cd897ba027c6330/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.lean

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
      (ζ : L) (_ : IsPrimitiveRoot ζ ℓ) (e : (Fin 2 → ZMod ℓ) →+ (W.baseChange L).toAffine.Point),
      Function.Injective e ∧
        ∀ P : (W.baseChange L).toAffine.Point, ℓ • P = 0 ↔ ∃ v, e v = P := by
  intro W hd ℓ hℓ _
  let A := AlgebraicClosure ℚ
  letI : Algebra.IsAlgebraic ℚ A := ee_closure_alg _
  let φ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨e,he⟩ := ee_rank _ (ee_tor_count (K := A) W hd ℓ)
  letI : NeZero (ℓ : A) := ⟨by exact_mod_cast hℓ.out.ne_zero⟩
  obtain ⟨ω,hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A ℓ
  let X' : Option (Fin 2 → ZMod ℓ) → A := fun j => j.elim ω (fun v => xx (e v))
  let Y' : Option (Fin 2 → ZMod ℓ) → A := fun j => j.elim ω (fun v => yy (e v))
  obtain ⟨L,hL,hG,h0⟩ := ee_field φ X' Y'
  let ζ : L := ⟨φ ω,(h0 none).1⟩
  have hz : IsPrimitiveRoot ζ ℓ := by
    have hζ : IsPrimitiveRoot (L.subtype ζ) ℓ := hω.map_of_injective φ.injective
    exact hζ.of_map_of_injective L.subtype.injective
  have hm (v) : φ (xx (e v)) ∈ L ∧ φ (yy (e v)) ∈ L := h0 (some v)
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
  refine ⟨L,hL,hG,ζ,hz,w,fun u v h => hf ?_,?_⟩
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

/-! ## The singular point on the reduced model -/

private lemma sg_sing_at_zero {F : Type} [Field F] (W : WeierstrassCurve F)
    (h : W.Δ = 0) (hc : W.c₄ ≠ 0) (hn : 18 * W.b₆ - W.b₂ * W.b₄ = 0) :
    ∃ y : F, y^2 + W.a₃*y = W.a₆ ∧ W.a₁*y = W.a₄ ∧ 2*y + W.a₃ = 0 := by
  rw [Δ] at h
  have h4 : W.b₄ * W.c₄^2 = 0 := by
    rw [c₄]
    linear_combination -72 * h - 18 * W.b₂^2 * W.b_relation -
      (W.b₂ * (W.b₂^2 - 24 * W.b₄) + 6 * (18 * W.b₆ - W.b₂ * W.b₄)) * hn
  have hb4 := (mul_eq_zero.mp h4).resolve_right (pow_ne_zero 2 hc)
  have hb2 : W.b₂ ≠ 0 := by
    intro ha
    apply hc
    rw [c₄, hb4, ha, mul_zero, sub_zero, sq, zero_mul]
  have br := W.b_relation
  rw [hb4] at h hn br
  have h6 : W.b₂^3 * W.b₆ = 0 := by
    linear_combination -4 * h - W.b₂^2 * br - 6 * W.b₆ * hn
  have hb6 := (mul_eq_zero.mp h6).resolve_left (pow_ne_zero 3 hb2)
  rw [hb6] at h
  have h8 : W.b₂^2 * W.b₈ = 0 := by linear_combination -h
  have hb8 := (mul_eq_zero.mp h8).resolve_left (pow_ne_zero 2 hb2)
  -- Solve both linear equations using b₂, including in characteristic two.
  let y := (W.a₁ * W.a₄ - 2 * W.a₂ * W.a₃) / W.b₂
  have hy : y * W.b₂ = W.a₁ * W.a₄ - 2 * W.a₂ * W.a₃ := div_mul_cancel₀ _ hb2
  rw [b₂] at hy
  rw [b₄] at hb4
  have hyx : W.a₁*y = W.a₄ := by
    apply mul_left_cancel₀ hb2
    rw [b₂]
    linear_combination W.a₁ * hy - 2 * W.a₂ * hb4
  have hyy : 2*y + W.a₃ = 0 := by
    apply mul_left_cancel₀ hb2
    rw [b₂]
    linear_combination 2 * hy + W.a₁ * hb4
  refine ⟨y, ?_, hyx, hyy⟩
  apply mul_left_cancel₀ hb2
  rw [b₂]
  rw [b₈, ← hyx] at hb8
  linear_combination -hb8 + W.a₂ * (2*y + W.a₃) * hyy

lemma sg_sing {F : Type} [Field F] (E : WeierstrassCurve F) (h : E.Δ = 0) (hc : E.c₄ ≠ 0) :
    ∃ x y : F, E.toAffine.Equation x y ∧ E.a₁*y = 3*x^2 + 2*E.a₂*x + E.a₄ ∧
      2*y + E.a₁*x + E.a₃ = 0 := by
  let x := (18 * E.b₆ - E.b₂ * E.b₄) / E.c₄
  let W := VariableChange.mk 1 x 0 0 • E
  have hw : W.Δ = 0 := by simp only [W, variableChange_Δ, h, mul_zero]
  have hwc : W.c₄ ≠ 0 := by
    simpa only [W, variableChange_c₄, inv_one, Units.val_one, one_pow, one_mul] using hc
  have hn : 18 * W.b₆ - W.b₂ * W.b₄ = 0 := by
    have hx : x * E.c₄ = 18 * E.b₆ - E.b₂ * E.b₄ := div_mul_cancel₀ _ hc
    rw [c₄] at hx
    simp only [W, variableChange_b₆, variableChange_b₂, variableChange_b₄,
      inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hx
  obtain ⟨y, hy, hyx, hyy⟩ := sg_sing_at_zero W hw hwc hn
  simp only [W, variableChange_a₁, variableChange_a₃, variableChange_a₄, variableChange_a₆,
    inv_one, Units.val_one, one_pow, one_mul, mul_zero, zero_mul, add_zero, sub_zero]
    at hy hyx hyy
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [Affine.equation_iff]
    linear_combination hy
  · linear_combination hyx
  · linear_combination hyy

lemma sg_invs {K : Type} [Field K] (E : Affine K) (x y : K) (he : E.Equation x y)
    (hx : E.a₁*y = 3*x^2 + 2*E.a₂*x + E.a₄) (hy : 2*y + E.a₁*x + E.a₃ = 0)
    (D : K) (hD : D = E.b₂ + 12*x) :
    E.b₂ = D - 12*x ∧ E.b₄ = 6*x^2 - D*x ∧ E.b₆ = D*x^2 - 4*x^3 ∧
      E.b₈ = 3*x^4 - D*x^3 ∧ E.c₄ = D^2 := by
  rw [Affine.equation_iff] at he
  have ha3 : E.a₃ = -(2*y + E.a₁*x) := by linear_combination hy
  have ha4 : E.a₄ = E.a₁*y - 3*x^2 - 2*E.a₂*x := by linear_combination -hx
  have ha6 : E.a₆ = y^2 + E.a₁*x*y + E.a₃*y - (x^3 + E.a₂*x^2 + E.a₄*x) := by
    linear_combination -he
  have hb2 : E.b₂ = D - 12*x := by rw [hD, add_sub_cancel_right]
  have hb4 : E.b₄ = 6*x^2 - D*x := by
    rw [hD, b₄, b₂, ha4, ha3]
    ring
  refine ⟨hb2, hb4, ?_, ?_, ?_⟩
  · rw [hD, b₆, b₂, ha6, ha4, ha3]
    ring
  · rw [hD, b₈, b₂, ha6, ha4, ha3]
    ring
  · rw [c₄, hb2, hb4]
    ring

/-! ## The two tangent directions -/

section
variable {K : Type} [Field K]

def sgF (t : K) := t/(t-1)^2
def sgM (a b t : K) := b - (a-b)/(t-1)
def sgX (x D t : K) := x + D * sgF t
def sgY (x y a b t : K) := y + sgM a b t * (sgX x ((a-b)^2) t - x)
end

private lemma sg_point_shift {K : Type} [Field K] (E : Affine K) (x y d m n : K)
    (he : E.Equation x y) (hx : E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄)
    (hy : 2*y+E.a₁*x+E.a₃ = 0) (hd : d ≠ 0) (hmn : m ≠ n)
    (hs : m+n = -E.a₁) (hm : m^2+E.a₁*m-(3*x+E.a₂) = d) :
    E.Equation (x+d) (y+m*d) ∧ y+m*d ≠ E.negY (x+d) (y+m*d) ∧
      y+n*d = E.negY (x+d) (y+m*d) := by
  have hn : y+n*d = E.negY (x+d) (y+m*d) := by
    rw [Affine.negY]
    linear_combination hy + d * hs
  refine ⟨?_, ?_, hn⟩
  · rw [Affine.equation_iff] at he ⊢
    linear_combination he + d * hx + m * d * hy + d^2 * hm
  · rw [← hn]
    exact fun h => hmn (mul_right_cancel₀ hd (add_left_cancel h))

lemma sg_point {K : Type} [Field K] (E : Affine K) (x y a b t : K)
    (he : E.Equation x y) (hx : E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄)
    (hy : 2*y+E.a₁*x+E.a₃ = 0) (hs : a+b = -E.a₁) (hm : a*b = -(3*x+E.a₂))
    (hab : a ≠ b) (ht : t ≠ 0) (ht2 : t^2 ≠ 1) :
    let X := sgX x ((a-b)^2) t
    let Y := sgY x y a b t
    E.Equation X Y ∧ Y ≠ E.negY X Y ∧ sgY x y b a t = E.negY X Y := by
  have htt : (t-1)*(t+1) ≠ 0 := by
    rw [show (t-1)*(t+1) = t^2-1 by ring]
    exact sub_ne_zero.mpr ht2
  have ht₁ := left_ne_zero_of_mul htt
  have ht₂ := right_ne_zero_of_mul htt
  have ha := sub_ne_zero.mpr hab
  dsimp only [sgY, sgX]
  rw [show (b-a)^2 = (a-b)^2 by ring]
  simp only [add_sub_cancel_left]
  refine sg_point_shift E x y ((a-b)^2 * sgF t) (sgM a b t) (sgM b a t) he hx hy ?_ ?_ ?_ ?_
  · exact mul_ne_zero (pow_ne_zero 2 ha) (div_ne_zero ht (pow_ne_zero 2 ht₁))
  · apply sub_ne_zero.mp
    have hdiff : sgM a b t - sgM b a t = -(a-b)*(t+1)/(t-1) := by
      unfold sgM
      field_simp
      ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) ht₂) ht₁
  · rw [← hs]
    unfold sgM
    ring
  · have hd : (sgM a b t - a)*(sgM a b t - b) = (a-b)^2 * sgF t := by
      unfold sgM sgF
      field_simp
      ring
    linear_combination hd + sgM a b t * hs - hm

section
open WeierstrassCurve
variable {K : Type} [Field K]

private lemma sg_secant_F {t : K} (h : t ≠ 1) :
    sgF t = (t - 1)⁻¹ * ((t - 1)⁻¹ + 1) := by
  have ht := sub_ne_zero.mpr h
  unfold sgF
  field_simp <;> ring

/-- In the reciprocal parameter the two secants through the node have
slopes `b - (a-b)*r` and `b - (a-b)*s`. The chord between the two
smooth points uses the parameter `r+s-w`, where `w` comes from `t*u`. -/
lemma sg_secant [DecidableEq K] (E : Affine K) (x y a b t u : K)
    (hs : a+b = -E.a₁) (hm : a*b = -(3*x+E.a₂))
    (ht : t ≠ 1) (hu : u ≠ 1) (hv : t*u ≠ 1)
    (hne : sgX x ((a-b)^2) t ≠ sgX x ((a-b)^2) u) :
    let X := sgX x ((a-b)^2)
    let Y := sgY x y a b
    E.addX (X t) (X u) (E.slope (X t) (X u) (Y t) (Y u)) = X (t*u) := by
  dsimp only
  let r := (t-1)⁻¹
  let s := (u-1)⁻¹
  let w := (t*u-1)⁻¹
  let L := r+s-w
  have hrs : r*s = w*(r+s+1) := by
    have ht' := sub_ne_zero.mpr ht
    have hu' := sub_ne_zero.mpr hu
    have hv' := sub_ne_zero.mpr hv
    dsimp only [r,s,w]
    field_simp <;> ring
  have hr : sgF t = r*(r+1) := sg_secant_F ht
  have hfu : sgF u = s*(s+1) := sg_secant_F hu
  have hw : sgF (t*u) = w*(w+1) := sg_secant_F hv
  have hdiff : r*sgF t - s*sgF u = L*(sgF t - sgF u) := by
    rw [hr,hfu]
    unfold L
    linear_combination (s-r)*hrs
  have hsum : L*(L+1) = sgF t + sgF u + sgF (t*u) := by
    rw [hr,hfu,hw]
    unfold L
    linear_combination 2*hrs
  let m := b-(a-b)*L
  have hline : E.slope (sgX x ((a-b)^2) t) (sgX x ((a-b)^2) u)
      (sgY x y a b t) (sgY x y a b u) = m := by
    rw [Affine.slope_of_X_ne hne]
    apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    have mt : sgM a b t = b-(a-b)*r := by rw [sgM,div_eq_mul_inv]
    have mu : sgM a b u = b-(a-b)*s := by rw [sgM,div_eq_mul_inv]
    simp only [sgY,mt,mu,sgX,m]
    linear_combination -(a-b)^3 * hdiff
  have hquad : m^2 + E.a₁*m - (3*x+E.a₂) =
      (a-b)^2 * (sgF t + sgF u + sgF (t*u)) := by
    rw [← hsum]
    unfold m
    linear_combination (b-(a-b)*L)*hs - hm
  rw [hline,Affine.addX]
  simp only [sgX]
  linear_combination hquad
end

/-! ## The symmetric addition law at the node -/

def sgS {K : Type} [Field K] (x D t : K) : K × K :=
  (x*(t-1)^2+D*t,(t-1)^2)

section
variable {K : Type} [Field K]

private def sg_cov (x D : K) (v : K × K × K) : K × K × K :=
  (D^2*v.1+x*D*v.2.1+x^2*v.2.2, D*v.2.1+2*x*v.2.2, v.2.2)

private def sg_core (v : K × K × K) : K × K × K :=
  (v.1^2, 2*v.2.1*v.1+v.1*v.2.2, v.2.1^2-4*v.1*v.2.2)

private lemma sg_cov_sym (x D t u r s : K) :
    sym (x*r+D*t,r) (x*s+D*u,s) = sg_cov x D (sym (t,r) (u,s)) := by
  simp only [sym,sg_cov]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) rfl)

set_option maxHeartbeats 450000 in
private lemma sg_cov_bi (E : Affine K) (x D : K)
    (h2 : E.b₂ = D-12*x) (h4 : E.b₄ = 6*x^2-D*x)
    (h6 : E.b₆ = D*x^2-4*x^3) (h8 : E.b₈ = 3*x^4-D*x^3) (v : K × K × K) :
    bi E (sg_cov x D v) = D^2 • sg_cov x D (sg_core v) := by
  simp only [bi,sg_cov,sg_core,h2,h4,h6,h8,Prod.smul_mk,smul_eq_mul]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

private lemma sg_core_sym (t u : K) :
    sg_core (sym (t,(t-1)^2) (u,(u-1)^2)) =
      sym (t*u,(t*u-1)^2) (t*u,(t-u)^2) := by
  simp only [sg_core,sym]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

private lemma sg_div_pair (x D t u : K) (hu : u ≠ 0) :
    u^2 • sgS x D (t/u) = (x*(t-u)^2+D*(t*u),(t-u)^2) := by
  have he : u*(t/u-1) = t-u := by rw [mul_sub,mul_div_cancel₀ _ hu,mul_one]
  have h1 : u^2*(t/u-1)^2 = (t-u)^2 := by rw [← mul_pow,he]
  have h2 : u^2*(t/u) = t*u := by rw [sq,mul_assoc,mul_div_cancel₀ _ hu,mul_comm]
  simp only [sgS, Prod.smul_mk, smul_eq_mul]
  rw [mul_add,mul_left_comm (u^2) x,mul_left_comm (u^2) D,h1,h2]

lemma sg_bi (E : Affine K) (x D : K)
    (h2 : E.b₂ = D-12*x) (h4 : E.b₄ = 6*x^2-D*x)
    (h6 : E.b₆ = D*x^2-4*x^3) (h8 : E.b₈ = 3*x^4-D*x^3)
    (t u : K) (hu : u ≠ 0) :
    bi E (sym (sgS x D t) (sgS x D u)) =
      (D*u)^2 • sym (sgS x D (t*u)) (sgS x D (t/u)) := by
  calc
    _ = D^2 • sym (sgS x D (t*u)) (x*(t-u)^2+D*(t*u),(t-u)^2) := by
      unfold sgS
      rw [sg_cov_sym,sg_cov_bi E x D h2 h4 h6 h8,sg_core_sym,← sg_cov_sym]
    _ = _ := by
      have hsym : sym (sgS x D (t*u)) (u^2 • sgS x D (t/u)) =
          u^2 • sym (sgS x D (t*u)) (sgS x D (t/u)) := by
        simpa only [one_smul,one_mul] using
          sym_smul (1:K) (u^2) (sgS x D (t*u)) (sgS x D (t/u))
      rw [← sg_div_pair x D t u hu,hsym,smul_smul,mul_pow]

end

/-! ## Integral multiplication polynomials -/

section
open Polynomial
variable {R K : Type} [CommRing R] [Field K]

structure Sequence (V : Affine K) (x : K) (v : ℕ → K × K) : Prop where
  zero : ∃ a : K, a ≠ 0 ∧ (1,0) = a • v 0
  one : ∃ a : K, a ≠ 0 ∧ (x,1) = a • v 1
  law : ∀ m n : ℕ, n ≤ m → ∃ a : K, a ≠ 0 ∧
    bi V (sym (v m) (v n)) = a • sym (v (m+n)) (v (m-n))

def sgSelect (d : ℕ) (x : R) (v : R × R × R) : R × R :=
  if d = 0 then (v.1,v.2.1) else (v.2.1-x*v.2.2,v.2.2)

lemma sg_select {V : Affine K} {x : K} {v : ℕ → K × K} (h : Sequence V x v)
    {m n : ℕ} (hl : n ≤ m) (hu : m ≤ n+1) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ sgSelect (m-n) x (bi V (sym (a • v m) (b • v n))) =
      d • v (m+n) := by
  obtain ⟨c,hc,e⟩ := h.law m n hl
  have hw : ∃ q : K, q ≠ 0 ∧
      (if m-n = 0 then ((1,0) : K × K) else (x,1)) = q • v (m-n) := by
    rcases (show m-n = 0 ∨ m-n = 1 by omega) with h0|h1
    · simpa only [h0,if_true] using h.zero
    · simpa only [h1,one_ne_zero,if_false] using h.one
  obtain ⟨q,hq,eq⟩ := hw
  let z := (a*b)^2*c/q
  refine ⟨z,div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb)) hc) hq,?_⟩
  have he : bi V (sym (a • v m) (b • v n)) =
      sym (z • v (m+n)) (if m-n = 0 then ((1,0) : K × K) else (x,1)) := by
    rw [sym_smul,bi_smul,e,smul_smul,eq,sym_smul,show z*q = (a*b)^2*c by
      exact div_mul_cancel₀ _ hq]
  rw [he]
  by_cases hd : m-n = 0 <;> apply Prod.ext <;> simp [sgSelect,hd,sym,mul_comm]

def MultPair (W : Affine R) (n : ℕ) (w : R[X] × R[X]) : Prop :=
  ∀ (K : Type) [Field K] (f : R →+* K) (x : K) (v : ℕ → K × K),
    Sequence (W.map f) x v → ∃ a : K, a ≠ 0 ∧
      ((w.1.map f).eval x,(w.2.map f).eval x) = a • v n

lemma sg_pair_step {W : Affine R} {m n : ℕ} (hl : n ≤ m) (hu : m ≤ n+1)
    {u w : R[X] × R[X]} (hm : MultPair W m u) (hn : MultPair W n w) :
    MultPair W (m+n) (sgSelect (m-n) X (bi (W.map C) (sym u w))) := by
  intro K _ f x v h
  obtain ⟨a,ha,ea⟩ := hm K f x v h
  obtain ⟨b,hb,eb⟩ := hn K f x v h
  obtain ⟨d,hd,e⟩ := sg_select h hl hu ha hb
  refine ⟨d,hd,?_⟩
  rw [← e,← ea,← eb]
  by_cases h0 : m-n = 0 <;> simp [sgSelect,h0,bi,sym]

lemma sg_pair (W : Affine R) (n : ℕ) : ∃ w, MultPair W n w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      refine ⟨(1,0),?_⟩
      intro K _ f x v h
      simpa using h.zero
    by_cases h1 : n = 1
    · subst n
      refine ⟨(X,1),?_⟩
      intro K _ f x v h
      simpa using h.one
    obtain ⟨u,hu⟩ := ih (n-n/2) (by omega)
    obtain ⟨w,hw⟩ := ih (n/2) (by omega)
    have h := sg_pair_step (by omega) (by omega) hu hw
    rw [Nat.sub_add_cancel (by omega : n/2 ≤ n)] at h
    exact ⟨_,h⟩
end

section
variable {K : Type} [Field K]

lemma sg_point_seq {V : Affine K} [V.IsElliptic] {x y : K} (h : V.Nonsingular x y) :
    Sequence V x (fun n => vec (n • Affine.Point.some _ _ h)) where
  zero := ⟨1,one_ne_zero,by simp⟩
  one := ⟨1,one_ne_zero,by simp⟩
  law m n hmn := by
    have hu : (m-n) • Affine.Point.some _ _ h =
        m • Affine.Point.some _ _ h - n • Affine.Point.some _ _ h := by
      rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel hmn]
    rw [add_smul,hu]
    exact ee_addition _ _

structure Nodal (V : Affine K) (x D : K) : Prop where
  ne : D ≠ 0
  h2 : V.b₂ = D-12*x
  h4 : V.b₄ = 6*x^2-D*x
  h6 : V.b₆ = D*x^2-4*x^3
  h8 : V.b₈ = 3*x^4-D*x^3

lemma sg_vec {x D t : K} (ht : t ≠ 1) :
    sgS x D t = (t-1)^2 • (sgX x D t,1) := by
  have hn := pow_ne_zero 2 (sub_ne_zero.mpr ht)
  refine Prod.ext ?_ ?_
  · dsimp only [sgS,sgX,sgF,Prod.smul_fst,smul_eq_mul]
    rw [mul_add,mul_left_comm _ D,mul_div_cancel₀ _ hn]
    ring
  · simp [sgS]

lemma sg_node_seq {V : Affine K} {x D t : K} (h : Nodal V x D)
    (ht : t ≠ 0) (ht1 : t ≠ 1) :
    Sequence V (sgX x D t) (fun m => sgS x D (t^m)) where
  zero := ⟨D⁻¹,inv_ne_zero h.ne,by simp [sgS,h.ne]⟩
  one := ⟨((t-1)^2)⁻¹,inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ht1)),by
    rw [pow_one,sg_vec ht1,inv_smul_smul₀ (pow_ne_zero 2 (sub_ne_zero.mpr ht1))]⟩
  law m n hmn := by
    have hu := pow_ne_zero n ht
    refine ⟨(D*t^n)^2,pow_ne_zero _ (mul_ne_zero h.ne hu),?_⟩
    rw [pow_add,pow_sub₀ _ ht hmn,← div_eq_mul_inv]
    exact sg_bi V x D h.h2 h.h4 h.h6 h.h8 _ _ hu
end

section
open Polynomial
variable {R K k : Type} [CommRing R] [Field K] [Field k] {W : Affine R}
  {w : R[X] × R[X]} {n : ℕ}

lemma MultPair.point (h : MultPair W n w) (i : R →+* K)
    {V : Affine K} [V.IsElliptic] (hV : W.map i = V)
    {x y : K} (he : V.Nonsingular x y) :
    ∃ a : K, a ≠ 0 ∧ ((w.1.map i).eval x,(w.2.map i).eval x) =
      a • vec (n • Affine.Point.some _ _ he) := by
  subst V
  exact h K i x _ (sg_point_seq he)

lemma MultPair.root (h : MultPair W n w) (i : R →+* K)
    {V : Affine K} [V.IsElliptic] (hV : W.map i = V)
    {x y : K} (he : V.Nonsingular x y) :
    (w.2.map i).eval x = 0 ↔ n • Affine.Point.some _ _ he = 0 := by
  obtain ⟨a,ha,e⟩ := h.point i hV he
  have hs := congrArg Prod.snd e
  change (w.2.map i).eval x = a * (vec (n • Affine.Point.some _ _ he)).2 at hs
  rw [hs,mul_eq_zero,or_iff_right ha,ee_vec_snd]

lemma MultPair.node (h : MultPair W n w) (r : R →+* k)
    {V : Affine k} (hV : W.map r = V) {x D t : k} (hD : Nodal V x D)
    (ht : t ≠ 0) (ht1 : t ≠ 1) :
    ∃ a : k, a ≠ 0 ∧ ((w.1.map r).eval (sgX x D t),(w.2.map r).eval (sgX x D t)) =
      a • sgS x D (t^n) := by
  subst V
  exact h k r _ _ (sg_node_seq hD ht ht1)

lemma MultPair.at_node (h : MultPair W n w) (r : R →+* k)
    {V : Affine k} (hV : W.map r = V) {x D t : k} (hD : Nodal V x D)
    (ht : t ≠ 0) (ht1 : t ≠ 1) :
    (w.2.map r).eval (sgX x D t) = 0 ↔ t^n = 1 := by
  obtain ⟨a,ha,e⟩ := h.node r hV hD ht ht1
  have hs := congrArg Prod.snd e
  change (w.2.map r).eval (sgX x D t) = a * (t^n-1)^2 at hs
  rw [hs,mul_eq_zero,or_iff_right ha,sq_eq_zero_iff,sub_eq_zero]

lemma MultPair.not_zero (h : MultPair W n w) (r : R →+* k) [IsAlgClosed k]
    {V : Affine k} (hV : W.map r = V) {x D : k} (hD : Nodal V x D)
    (hn : 1 < n) (hn' : (n : k) ≠ 0) : w.2.map r ≠ 0 := by
  letI : NeZero (n : k) := ⟨hn'⟩
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n^2)
  have hn2 : n < n^2 := by nlinarith
  have ht0 := (ht.isUnit (by omega : n^2 ≠ 0)).ne_zero
  intro hz
  apply ht.pow_ne_one_of_pos_of_lt (show n ≠ 0 by omega) hn2
  exact (h.at_node r hV hD ht0 (ht.ne_one (by omega))).mp (by rw [hz,eval_zero])
end

/-! ## Lifting a smooth torsion point -/

lemma sg_lift {R K k : Type} [CommRing R] [Field K] [Field k]
    (i : R →+* K) (r : R →+* k) (hi : Function.Injective i) (f : Polynomial R)
    (h : (f.map i).Splits)
    (hint : ∀ x : K, (f.map i).eval x = 0 → ∃ z, i z = x)
    (hne : f.map r ≠ 0) {x : k} (hx : (f.map r).eval x = 0) :
    ∃ z, r z = x ∧ f.eval z = 0 := by
  letI : IsDomain R := hi.isDomain i
  have hf : f.Splits := by
    refine h.of_splits_map_of_injective hi ?_
    intro a ha
    exact hint a (Polynomial.isRoot_of_mem_roots ha)
  have hroot : x ∈ (f.map r).roots := (Polynomial.mem_roots hne).mpr hx
  rw [hf.roots_map_of_ne_zero hne, Multiset.mem_map] at hroot
  obtain ⟨z, hz, hzx⟩ := hroot
  exact ⟨z, hzx, Polynomial.isRoot_of_mem_roots hz⟩

section
open Polynomial
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k) {V : Affine K} {E : Affine k}

def Coords (P : V.Point) (u v : R) : Prop :=
  ∃ he : V.Nonsingular (i u) (i v), P = Affine.Point.some _ _ he

lemma Coord_vec {P : V.Point} {u v : R} (h : Coords i P u v) : vec P = (i u,1) := by
  obtain ⟨he,rfl⟩ := h
  exact vec_some he

lemma sg_coords (L : Subring K) (r : L →+* k) (W : Affine L) [V.IsElliptic]
    (hV : W.map L.subtype = V)
    (hv : ∀ x : K, x ∈ L ∨ x⁻¹ ∈ L) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hy : ∀ x y : K, V.Equation x y → x ∈ L → y ∈ L)
    {n : ℕ} (hn : (n : k) ≠ 0)
    (P : V.Point) (ho : n • P = 0) (hp : P ≠ 0) :
    ∃ x y, Coords L.subtype P x y := by
  subst V
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have hx := gr_x L r W hv hu h hn ho
    exact ⟨⟨x,hx⟩,⟨y,hy x y h.1 hx⟩,h,rfl⟩

lemma sg_int {n : ℕ} (intg : ∀ P : V.Point, n • P = 0 → P ≠ 0 → ∃ x y, Coords i P x y)
    {P : V.Point} (ht : n • P = 0) : IntPt i P := by
  by_cases h : P = 0
  · exact ⟨(1,0),by simp [h]⟩
  obtain ⟨x,y,hxy⟩ := intg P ht h
  exact ⟨(x,1),by rw [Coord_vec i hxy];simp⟩

lemma sg_mult_x [V.IsElliptic] (hi : Function.Injective i) (W : Affine R)
    (hV : W.map i = V) (hE : W.map r = E)
    {P : V.Point} {u v : R} (h : Coords i P u v)
    {x D t : k} (hD : Nodal E x D)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (hx : r u = sgX x D t)
    (m : ℕ) (hm : t^m ≠ 1) {z : R} (hz : vec (m • P) = (i z,1)) :
    r z = sgX x D (t^m) := by
  obtain ⟨he,rfl⟩ := h
  obtain ⟨w,hw⟩ := sg_pair W m
  obtain ⟨a,_,ha⟩ := hw.point i hV he
  rw [hz,eval_map_apply,eval_map_apply] at ha
  have hwz : w.1.eval u = w.2.eval u * z := by
    apply hi
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    change i (w.1.eval u) = a * i z at h1
    change i (w.2.eval u) = a * 1 at h2
    rw [map_mul,h1,h2,mul_one]
  obtain ⟨b,hb,eb⟩ := hw.node r hE hD ht ht1
  rw [← hx,eval_map_apply,eval_map_apply,hwz,map_mul,sg_vec hm,smul_smul] at eb
  have h1 := congrArg Prod.fst eb
  have h2 := congrArg Prod.snd eb
  change r (w.2.eval u) * r z = b * (t^m-1)^2 * sgX x D (t^m) at h1
  change r (w.2.eval u) = b * (t^m-1)^2 * 1 at h2
  rw [h2,mul_one] at h1
  exact mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero _ (sub_ne_zero.mpr hm))) h1
end

section
open Polynomial
variable {R K k : Type} [CommRing R] [Field K] [Field k] [IsAlgClosed k]
  (i : R →+* K) (r : R →+* k) (ι : K →+* ℂ)
  {V : Affine K} [V.IsElliptic] {E : Affine k} {U : Affine ℂ} [U.IsElliptic]

lemma sg_find (hi : Function.Injective i) (W : Affine R) (hV : W.map i = V)
    (hE : W.map r = E) (hU : W.map (ι.comp i) = U)
    {ℓ : ℕ} (hℓ : 1 < ℓ) (hn : (ℓ : k) ≠ 0)
    (intg : ∀ P : V.Point, ℓ • P = 0 → P ≠ 0 → ∃ x y, Coords i P x y)
    (hall : ∀ z a : ℂ, ∀ h : U.Nonsingular z a, ℓ • Affine.Point.some _ _ h = 0 →
      ∃ Q : V.Point, ℓ • Q = 0 ∧ Q ≠ 0 ∧ ι (vec Q).1 = z)
    {x D t b : k} (hD : Nodal E x D) (ht : IsPrimitiveRoot t ℓ)
    (hb : E.Equation (sgX x D t) b) :
    ∃ (P : V.Point) (u v : R), ℓ • P = 0 ∧ Coords i P u v ∧ r u = sgX x D t ∧ r v = b := by
  obtain ⟨w,hw⟩ := sg_pair W ℓ
  have ht0 := (ht.isUnit (by omega : ℓ ≠ 0)).ne_zero
  have hdr := hw.not_zero r hE hD hℓ hn
  have hrt := (hw.at_node r hE hD ht0 (ht.ne_one hℓ)).mpr ht.pow_eq_one
  have lift (z : ℂ) (hz : (w.2.map (ι.comp i)).eval z = 0) :
      ∃ (Q : V.Point) (u v : R), ℓ • Q = 0 ∧ Coords i Q u v ∧ ι (i u) = z := by
    obtain ⟨a,ha⟩ := ee_has_y U z
    obtain ⟨Q,hQ,hq,ex⟩ := hall z a ha ((hw.root (ι.comp i) hU ha).mp hz)
    obtain ⟨u,v,hc⟩ := intg Q hQ hq
    rw [Coord_vec i hc] at ex
    exact ⟨Q,u,v,hQ,hc,ex⟩
  have hint (z : ℂ) (hz : (w.2.map (ι.comp i)).eval z = 0) : ∃ u, ι.comp i u = z := by
    obtain ⟨_,u,_,_,_,e⟩ := lift z hz
    exact ⟨u,e⟩
  obtain ⟨a,hr,ha⟩ := sg_lift (ι.comp i) r (ι.injective.comp hi) w.2
    (IsAlgClosed.splits _) hint hdr hrt
  obtain ⟨P,u,v,hP,hu,he⟩ := lift ((ι.comp i) a) (by rw [eval_map_apply,ha,map_zero])
  have hru : r u = sgX x D t := (congrArg r (hi (ι.injective he))).trans hr
  obtain ⟨g,rfl⟩ := hu
  have hw' : W.Equation u v := (W.map_equation hi u v).mp (hV.symm ▸ g.1)
  have hrv : E.Equation (r u) (r v) := hE ▸ hw'.map r
  rcases Affine.Y_eq_of_X_eq hb hrv hru.symm with e|e
  · exact ⟨_,u,v,hP,⟨g,rfl⟩,hru,e.symm⟩
  · have hv' : i (W.negY u v) = V.negY (i u) (i v) := by
      rw [← Affine.map_negY,hV]
    have hr' : r (W.negY u v) = b := by rw [← Affine.map_negY,hE,← e]
    refine ⟨-Affine.Point.some _ _ g,u,W.negY u v,by rw [smul_neg,hP,neg_zero],?_,hru,hr'⟩
    unfold Coords
    rw [hv',Affine.Point.neg_some]
    exact ⟨_,rfl⟩
end

/-! ## Separating a point from its negative -/

section
variable {R K k : Type} [CommRing R] [Field K] [Field k]
  (i : R →+* K) (r : R →+* k) {V : Affine K} {E : Affine k}

/-- Points with the same smooth reduced abscissa coincide up to sign
when both their sum and their difference have integral vectors. -/
lemma sg_pm (hi : Function.Injective i) (W : Affine R) (hV : W.map i = V) (hE : W.map r = E)
    {P Q : V.Point} {x y u v : R} (hx : Coords i P x y) (hu : Coords i Q u v)
    (hs : IntPt i (P+Q)) (ht : IntPt i (P-Q)) (he : r x = r u)
    (hn : r y ≠ E.negY (r x) (r y)) : P = Q ∨ P = -Q := by
  obtain ⟨hy,rfl⟩ := hx
  obtain ⟨hv,rfl⟩ := hu
  by_cases e : i x = i u
  · exact Affine.Point.X_eq_iff.mp e
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  have hz := ee_sum_diff V hy hv e
  dsimp only at hz
  rw [← hs,← ht,vec_some,vec_some] at hz
  have ha : (bi W (sym (x,1) (u,1))).2.1 =
      (x-u)^2 * (s.1*t.2+s.2*t.1) := by
    apply hi
    rw [← hV] at hz
    simpa only [bi,sym,map_b₂,map_b₄,map_b₆,map_mul,map_add,map_ofNat,map_pow,map_one,
      map_sub,Prod.smul_mk,smul_eq_mul] using congrArg (fun w : K × K × K => w.2.1) hz
  have hb : (bi E (sym (r x,1) (r x,1))).2.1 = 0 := by
    rw [← hE]
    simpa [bi,sym,← he,map_ofNat] using congrArg r ha
  have hw : W.Equation x y := (W.map_equation hi x y).mp (hV.symm ▸ hy.1)
  have hg : E.Equation (r x) (r y) := hE ▸ hw.map r
  have hd := ee_double_den E hg
  apply (pow_ne_zero 2 (sub_ne_zero.mpr hn) ?_).elim
  dsimp only [bi,sym] at hb
  linear_combination hd + hb

lemma sg_secant_mod (hi : Function.Injective i) (W : Affine R) (hV : W.map i = V)
    (hE : W.map r = E) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    {P Q : V.Point} {x y u v : R} (hx : Coords i P x y) (hv : Coords i Q u v)
    (hne : r x ≠ r u) :
    ∃ z, vec (P+Q) = (i z,1) ∧
      r z = E.addX (r x) (r u) (E.slope (r x) (r u) (r y) (r v)) := by
  obtain ⟨hy,rfl⟩ := hx
  obtain ⟨hw,rfl⟩ := hv
  have he : i x ≠ i u := fun h => hne (congrArg r (hi h))
  obtain ⟨t,ht,ht'⟩ := gr_div hu i (y-v) (x-u) (by rw [map_sub]; exact sub_ne_zero.mpr hne)
  refine ⟨W.addX x u t,?_,?_⟩
  · rw [Affine.Point.add_of_X_ne he,vec_some,← Affine.map_addX,hV]
    simp only [ht,map_sub,Affine.slope_of_X_ne he]
  · rw [← Affine.map_addX,hE,ht',map_sub,map_sub,Affine.slope_of_X_ne hne]
end

section
variable {K : Type} [Field K] {k : Type} [Field k]

lemma sg_x_ne {x D t : k} (hd : D ≠ 0) {ℓ : ℕ} (ht : IsPrimitiveRoot t ℓ)
    {m n : ℕ} (hm : 0 < m) (hn : m < n) (hℓ : m+n < ℓ) :
    sgX x D (t^m) ≠ sgX x D (t^n) := by
  have hu := ht.pow_ne_one_of_pos_of_lt (show m ≠ 0 by omega) (by omega)
  have hv := ht.pow_ne_one_of_pos_of_lt (show n ≠ 0 by omega) (by omega)
  have hne : t^m ≠ t^n := fun e => hn.ne (ht.pow_inj (by omega) (by omega) e)
  have hprod : t^m*t^n ≠ 1 := by
    rw [← pow_add]
    exact ht.pow_ne_one_of_pos_of_lt (by omega) hℓ
  intro h
  apply mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hprod)
  have hF := mul_left_cancel₀ hd (add_left_cancel (show x + D * sgF (t^m) =
    x + D * sgF (t^n) from h))
  rw [sgF,sgF,div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hu))
    (pow_ne_zero 2 (sub_ne_zero.mpr hv))] at hF
  linear_combination -hF

set_option maxHeartbeats 1200000 in
lemma sg_orientation {R : Type} [CommRing R] (i : R →+* K) (r : R →+* k)
    {V : Affine K} [V.IsElliptic] {E : Affine k} (hi : Function.Injective i)
    (hu : ∀ a, r a ≠ 0 → IsUnit a) (W : Affine R) (hV : W.map i = V) (hE : W.map r = E)
    {ℓ p : ℕ} (hp : 1 < p) (hℓ : 2*(p+1) < ℓ)
    (intg : ∀ P : V.Point, ℓ • P = 0 → P ≠ 0 → ∃ x y, Coords i P x y)
    {x y a b t : k} (hD : Nodal E x ((a-b)^2)) (ht : IsPrimitiveRoot t ℓ)
    (hs : a+b = -E.a₁) (hm : a*b = -(3*x+E.a₂))
    {P Q : V.Point} (hP : ℓ • P = 0) (hQ : ℓ • Q = 0)
    {z w u v : R} (hz : Coords i P z w) (hU : Coords i Q u v)
    (hx : r z = sgX x ((a-b)^2) t) (hy : r w = sgY x y a b t)
    (hx' : r u = sgX x ((a-b)^2) (t^p)) (hy' : r v = sgY x y a b (t^p))
    (hne : r v ≠ E.negY (r u) (r v)) : Q = p • P := by
  have ht0 := (ht.isUnit (by omega : ℓ ≠ 0)).ne_zero
  have ht1 := ht.ne_one (by omega)
  have hp1 := ht.pow_ne_one_of_pos_of_lt (show p ≠ 0 by omega) (by omega)
  have hu1 : t*t^p ≠ 1 := by
    rw [← pow_succ']
    exact ht.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hd : sgX x ((a-b)^2) t ≠ sgX x ((a-b)^2) (t^p) := by
    simpa only [pow_one] using sg_x_ne (x := x) hD.ne ht (m := 1) (by decide) hp (by omega)
  have hu' : ℓ • (p • P) = 0 := by rw [smul_comm,hP,smul_zero]
  have hn : p • P ≠ 0 := by
    intro h
    obtain ⟨g,rfl⟩ := hz
    obtain ⟨f,hf⟩ := sg_pair W p
    have he := (hf.root i hV g).mpr h
    rw [Polynomial.eval_map_apply,map_eq_zero_iff i hi] at he
    apply hp1
    apply (hf.at_node r hE hD ht0 ht1).mp
    rw [← hx,Polynomial.eval_map_apply,he,map_zero]
  obtain ⟨s,l,hsl⟩ := intg _ hu' hn
  have hxs := sg_mult_x i r hi W hV hE hz hD ht0 ht1 hx p hp1 (Coord_vec i hsl)
  have eq := sg_pm i r hi W hV hE hU hsl
    (sg_int i intg (by rw [smul_add,hQ,hu',add_zero]))
    (sg_int i intg (by rw [smul_sub,hQ,hu',sub_zero])) (hx'.trans hxs.symm) hne
  refine eq.resolve_right fun h => ?_
  obtain ⟨q,hq,hr⟩ := sg_secant_mod i r hi W hV hE hu hz hU (by rw [hx,hx']; exact hd)
  rw [hx,hx',hy,hy'] at hr
  have hsum := sg_secant E x y a b t (t^p) hs hm ht1 hp1 hu1 hd
  have hpos : r q = sgX x ((a-b)^2) (t^(p+1)) := by rw [pow_succ' t p]; exact hr.trans hsum
  rw [h,show P + -(p • P) = -((p-1) • P) by
    have he : (p-1) • P + P = p • P := by
      rw [← succ_nsmul,Nat.sub_add_cancel hp.le]
    rw [← he]; abel,vec_neg] at hq
  have hneg := sg_mult_x i r hi W hV hE hz hD ht0 ht1 hx (p-1)
    (ht.pow_ne_one_of_pos_of_lt (by omega) (by omega)) hq
  exact sg_x_ne hD.ne ht (by omega : 0 < p-1) (by omega : p-1 < p+1)
    (by omega) (hneg.symm.trans hpos)
end

/-! ## The action on the tangent directions -/

section
open Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma sg_ab (c d : ZMod p) :
    let k := AlgebraicClosure (ZMod p)
    let j := algebraMap (ZMod p) k
    ∃ a b : k, a+b = -j c ∧ a*b = -(j d) ∧
      ((∃ m : ZMod p, m^2+c*m=d) ∧ a^p = a ∧ b^p = b ∨
       (¬ ∃ m : ZMod p, m^2+c*m=d) ∧ a^p = b ∧ b^p = a) := by
  intro k j
  let φ := frobenius k p
  have hf (x : ZMod p) : φ (j x) = j x := by
    change (j x)^p = j x
    rw [← map_pow,ZMod.pow_card]
  have hr (a : k) (ha : a^2+j c*a = j d) :
      ∃ b : k, a+b = -j c ∧ a*b = -j d := by
    refine ⟨-j c-a,by ring,?_⟩
    linear_combination -ha
  have hg (x : ZMod p) (hx : x^2+c*x = d) : (j x)^2+j c*j x = j d := by
    rw [← map_pow,← map_mul,← map_add,hx]
  by_cases h : ∃ m : ZMod p, m^2+c*m=d
  · obtain ⟨m,hm⟩ := h
    obtain ⟨b,hs,hb⟩ := hr _ (hg m hm)
    refine ⟨j m,b,hs,hb,Or.inl ⟨⟨m,hm⟩,hf m,?_⟩⟩
    have he : b = -j c-j m := by linear_combination hs
    change φ b = b
    rw [he,map_sub,map_neg,hf,hf]
  let f : k[X] := X^2+C (j c)*X-C (j d)
  have hd : f.degree = 2 := by unfold f; compute_degree <;> simp
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (by rw [hd]; decide)
  have hq : a^2+j c*a = j d := by
    simpa only [IsRoot,f,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,sub_eq_zero] using ha
  obtain ⟨b,hs,hb⟩ := hr a hq
  have hfa := congrArg φ hq
  rw [map_add,map_pow,map_mul,hf,hf] at hfa
  have hab : φ a = b := by
    have hprod : (φ a-a)*(φ a-b) = 0 := by
      linear_combination hfa - φ a * hs + hb
    rcases mul_eq_zero.mp hprod with he|he
    · have hva : a^p = a := sub_eq_zero.mp he
      obtain ⟨m,hm⟩ : ∃ m, j m = a := by
        apply RingHom.mem_fieldRange.mp
        exact (bot_le : (⊥ : Subfield k) ≤ j.fieldRange)
          ((Subfield.mem_bot_iff_pow_eq_self k p).mpr hva)
      apply (h ⟨m,j.injective ?_⟩).elim
      rw [map_add,map_pow,map_mul,hm,hq]
    · exact sub_eq_zero.mp he
  refine ⟨a,b,hs,hb,Or.inr ⟨h,hab,?_⟩⟩
  have he := congrArg φ hs
  rw [map_add,map_neg,hf,hab] at he
  change φ b = a
  linear_combination he - hs

lemma sg_pow_coords {K : Type} [Field K] [CharP K p] (x y a b t : K)
    (hx : x^p = x) (hy : y^p = y) (hd : ((a-b)^2)^p = (a-b)^2) :
    (sgX x ((a-b)^2) t)^p = sgX x ((a-b)^2) (t^p) ∧
    (sgY x y a b t)^p = sgY x y (a^p) (b^p) (t^p) := by
  let φ := frobenius K p
  have hx' : φ x = x := hx
  have hy' : φ y = y := hy
  have hX : φ (sgX x ((a-b)^2) t) = sgX x (((φ a)-(φ b))^2) (φ t) := by
    simp only [sgX,sgF,map_add,map_mul,map_div₀,map_sub,map_pow,map_one,hx']
  have hY : φ (sgY x y a b t) = sgY x y (φ a) (φ b) (φ t) := by
    simp only [sgY,sgM,map_add,map_mul,map_div₀,map_sub,map_pow,map_one,hx',hy',hX]
  refine ⟨?_,hY⟩
  change φ (sgX x ((a-b)^2) t) = sgX x ((a-b)^2) (φ t)
  rw [hX]
  exact congrArg (fun d => sgX x d (φ t)) (by
    rw [← map_sub,← map_pow]
    exact hd)
end

/-! ## The Frobenius eigenvector -/

section
open Polynomial
variable {R K k : Type} [CommRing R] [Field K] [Field k] [IsAlgClosed k]
  (i : R →+* K) (r : R →+* k) (ι : K →+* ℂ)
  {V : Affine K} [V.IsElliptic] {E : Affine k} {U : Affine ℂ} [U.IsElliptic]

set_option maxHeartbeats 1400000 in
lemma sg_local_action (hi : Function.Injective i) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (W : Affine R) (hV : W.map i = V) (hE : W.map r = E) (hU : W.map (ι.comp i) = U)
    {ℓ p : ℕ} [Fact p.Prime] [CharP k p] (hℓ : 2*(p+1) < ℓ) (hn : (ℓ : k) ≠ 0)
    (intg : ∀ P : V.Point, ℓ • P = 0 → P ≠ 0 → ∃ x y, Coords i P x y)
    (hall : ∀ z a : ℂ, ∀ h : U.Nonsingular z a, ℓ • Affine.Point.some _ _ h = 0 →
      ∃ Q : V.Point, ℓ • Q = 0 ∧ Q ≠ 0 ∧ ι (vec Q).1 = z)
    (S : V.Point →+ V.Point) (hS : Function.Injective S)
    (hσ : ∀ (P : V.Point) (z w u v : R), Coords i P z w → Coords i (S P) u v →
      r u = (r z)^p ∧ r v = (r w)^p)
    (x y a b : k) (ε : ℤ) (he : E.Equation x y)
    (hx : E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄) (hy : 2*y+E.a₁*x+E.a₃=0)
    (hs : a+b = -E.a₁) (hm : a*b = -(3*x+E.a₂)) (hc : E.c₄ ≠ 0)
    (hxp : x^p = x) (hyp : y^p = y)
    (hε : ε = 1 ∧ a^p = a ∧ b^p = b ∨ ε = -1 ∧ a^p = b ∧ b^p = a) :
    ∃ P : V.Point, ℓ • P = 0 ∧ P ≠ 0 ∧ S P = ε • (p • P) := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  let D := (a-b)^2
  have hd : D = E.b₂+12*x := by
    unfold D b₂
    linear_combination (a+b-E.a₁)*hs - 4*hm
  obtain ⟨h2,h4,h6,h8,hc'⟩ := sg_invs E x y he hx hy D hd
  have hd0 : D ≠ 0 := fun e => hc (by rw [hc',e];simp)
  have hD : Nodal E x ((a-b)^2) := ⟨hd0,h2,h4,h6,h8⟩
  have hab : a ≠ b := fun e => hd0 (by simp [D,e])
  have hd' : ((a-b)^2)^p = (a-b)^2 := by
    have hf : (a-b)^p = a^p-b^p := map_sub (frobenius k p) a b
    rw [pow_right_comm,hf]
    rcases hε with ⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;> rw [ha,hb] <;> ring
  letI : NeZero (ℓ : k) := ⟨hn⟩
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  have ht0 := (ht.isUnit (by omega : ℓ ≠ 0)).ne_zero
  have ht2 := ht.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by omega)
  have htp : (t^p)^2 ≠ 1 := by
    rw [← pow_mul]
    exact ht.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hpt := sg_point E x y a b t he hx hy hs hm hab ht0 ht2
  obtain ⟨P,z,w,hP,hz,hrz,hrw⟩ :=
    sg_find i r ι hi W hV hE hU (by omega) hn intg hall hD ht hpt.1
  have hp0 : P ≠ 0 := by
    obtain ⟨g,hg⟩ := hz
    rw [hg]
    exact Affine.Point.some_ne_zero g
  refine ⟨P,hP,hp0,?_⟩
  have hq : ℓ • S P = 0 := by rw [← map_nsmul,hP,map_zero]
  have hq0 : S P ≠ 0 := fun h => hp0 (hS (h.trans (map_zero S).symm))
  obtain ⟨u,v,hcQ⟩ := intg _ hq hq0
  obtain ⟨ex,ey⟩ := hσ P z w u v hz hcQ
  obtain ⟨hX,hY⟩ := sg_pow_coords (p := p) x y a b t hxp hyp hd'
  rw [hrz,hX] at ex
  rw [hrw,hY] at ey
  obtain ⟨_,hny,hswap⟩ := sg_point E x y a b (t^p) he hx hy hs hm hab (pow_ne_zero _ ht0) htp
  rcases hε with ⟨e,ha,hb⟩|⟨e,ha,hb⟩
  · rw [e,one_smul]
    rw [ha,hb] at ey
    exact sg_orientation i r hi hu W hV hE hp hℓ intg hD ht hs hm hP hq hz hcQ hrz hrw
      ex ey (by rw [ex,ey]; exact hny)
  · rw [e,neg_smul,one_smul,← neg_eq_iff_eq_neg]
    rw [ha,hb,hswap] at ey
    have hv : Coords i (-(S P)) u (W.negY u v) := by
      obtain ⟨g,hg⟩ := hcQ
      unfold Coords
      rw [hg,Affine.Point.neg_some,← Affine.map_negY,hV]
      exact ⟨_,rfl⟩
    have ey' : r (W.negY u v) = sgY x y a b (t^p) := by
      rw [← Affine.map_negY,hE,ex,ey,Affine.negY_negY]
    exact sg_orientation i r hi hu W hV hE hp hℓ intg hD ht hs hm hP
      (by rw [smul_neg,hq,neg_zero]) hz hv hrz hrw ex ey' (by rw [ex,ey']; exact hny)

lemma sg_local_action_dec (hi : Function.Injective i) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (W : Affine R) (hV : W.map i = V) (hE : W.map r = E) (hU : W.map (ι.comp i) = U)
    {ℓ p : ℕ} [Fact p.Prime] [CharP k p] (hℓ : 2*(p+1) < ℓ) (hn : (ℓ : k) ≠ 0)
    (intg : ∀ P : V.Point, ℓ • P = 0 → P ≠ 0 → ∃ x y, Coords i P x y)
    [d : DecidableEq K]
    (hall : ∀ z a : ℂ, ∀ h : U.Nonsingular z a, ℓ • Affine.Point.some _ _ h = 0 →
      ∃ Q : V.Point, ℓ • Q = 0 ∧ Q ≠ 0 ∧ ι (vec Q).1 = z)
    (S : V.Point →+ V.Point) (hS : Function.Injective S)
    (hσ : ∀ (P : V.Point) (z w u v : R), Coords i P z w → Coords i (S P) u v →
      r u = (r z)^p ∧ r v = (r w)^p)
    (x y a b : k) (ε : ℤ) (he : E.Equation x y)
    (hx : E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄) (hy : 2*y+E.a₁*x+E.a₃=0)
    (hs : a+b = -E.a₁) (hm : a*b = -(3*x+E.a₂)) (hc : E.c₄ ≠ 0)
    (hxp : x^p = x) (hyp : y^p = y)
    (hε : ε = 1 ∧ a^p = a ∧ b^p = b ∨ ε = -1 ∧ a^p = b ∧ b^p = a) :
    ∃ P : V.Point, ℓ • P = 0 ∧ P ≠ 0 ∧ S P = ε • (p • P) := by
  have hh : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  exact sg_local_action i r ι hi hu W hV hE hU hℓ hn intg hall S hS hσ x y a b ε
    he hx hy hs hm hc hxp hyp hε
end

/-! ## Descent of the torsion -/

def FullX (W : WeierstrassCurve ℤ) (ℓ : ℕ) (L : Subfield ℂ) : Prop :=
  ∀ z a : ℂ, ∀ h : (W.baseChange ℂ).toAffine.Nonsingular z a,
    ℓ • Affine.Point.some _ _ h = 0 →
      ∃ Q : (W.baseChange L).toAffine.Point, ℓ • Q = 0 ∧ Q ≠ 0 ∧ L.subtype (vec Q).1 = z

lemma sg_full {W : WeierstrassCurve ℤ} {ℓ : ℕ} [Fact ℓ.Prime] (hd : W.Δ ≠ 0)
    (L : Subfield ℂ) (e : (Fin 2 → ZMod ℓ) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) : FullX W ℓ L := by
  let i := IsScalarTower.toAlgHom ℚ L ℂ
  let f := (Affine.Point.map (W' := W.toAffine) i).comp e
  have hf : Function.Injective f := (Affine.Point.map_injective (W' := W.toAffine) i).comp he
  intro z a h ht
  obtain ⟨v,hv⟩ := (ee_full (ee_tor_count (K := ℂ) W hd ℓ) f hf _).mp ht
  have htor : ℓ • e v = 0 := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ℓ),ZMod.natCast_self,zero_smul,map_zero]
  refine ⟨e v,htor,?_⟩
  change Affine.Point.map (W' := W.toAffine) i (e v) = Affine.Point.some _ _ h at hv
  generalize e v = P at hv ⊢
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero] at hv
    contradiction
  | some x y g =>
    rw [Affine.Point.map_some] at hv
    exact ⟨Affine.Point.some_ne_zero g,(Affine.Point.some.inj hv).1⟩

lemma sg_Galois_coords (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (L : Subfield ℂ) (σ : L ≃ₐ[ℚ] L) (R : Subring L) (r : R →+* AlgebraicClosure (ZMod p))
    (hs : ∀ x y : R, (y : L) = σ (x : L) → r y = (r x)^p)
    (P : (W.baseChange L).toAffine.Point) (z w u v : R) (hz : Coords R.subtype P z w)
    (hu : Coords R.subtype (Affine.Point.map (W' := W.toAffine) σ.toAlgHom P) u v) :
    r u = (r z)^p ∧ r v = (r w)^p := by
  obtain ⟨hy,rfl⟩ := hz
  obtain ⟨hv,he⟩ := hu
  rw [Affine.Point.map_some,Affine.Point.some.injEq] at he
  exact ⟨hs _ _ he.1.symm,hs _ _ he.2.symm⟩

set_option maxHeartbeats 1700000 in
lemma sg_at_prime (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0)
    (p : ℕ) [Fact p.Prime] (x y : ZMod p)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 2*(p+1) < ℓ)
    (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L] (hall : FullX W ℓ L)
    (P : Ideal (𝓞 L)) (hP : P.IsMaximal) (hpP : (p : 𝓞 L) ∈ P)
    (σ : L ≃ₐ[ℚ] L) (hσ : ∀ z : 𝓞 L, σ • z - z^p ∈ P) :
    let E := W.map (Int.castRingHom (ZMod p))
    let ε : ℤ := if ∃ m : ZMod p, m^2+E.a₁*m = 3*x+E.a₂ then 1 else -1
    E.c₄ ≠ 0 → E.toAffine.Equation x y →
    E.a₁*y = 3*x^2+2*E.a₂*x+E.a₄ → 2*y+E.a₁*x+E.a₃ = 0 →
    ∃ Q : (W.baseChange L).toAffine.Point, ℓ • Q = 0 ∧ Q ≠ 0 ∧
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom Q = ε • (p • Q) := by
  intro E ε hc he hx hy
  let k := AlgebraicClosure (ZMod p)
  let j := algebraMap (ZMod p) k
  have hf (x : ZMod p) : (j x)^p = j x := by rw [← map_pow,ZMod.pow_card]
  obtain ⟨R,r,hv,hu,hker,hfrac⟩ := gr_local p L P hP hpP
  let U := W.baseChange R
  have hi : U.map R.subtype = W.baseChange L := congrArg W.map
    (Subsingleton.elim (R.subtype.comp (algebraMap ℤ R)) (algebraMap ℤ L))
  have hr : U.map r = E.map j := congrArg W.map
    (Subsingleton.elim (r.comp (algebraMap ℤ R)) (j.comp (Int.castRingHom (ZMod p))))
  have hi' : U.map (L.subtype.comp R.subtype) = W.baseChange ℂ := congrArg W.map
    (Subsingleton.elim ((L.subtype.comp R.subtype).comp (algebraMap ℤ R)) (algebraMap ℤ ℂ))
  have good (F : Type) [Field F] [CharZero F] : (W.baseChange F).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [show (W.baseChange F).Δ = algebraMap ℤ F W.Δ from W.map_Δ _]
    simpa using (show (W.Δ : F) ≠ 0 by exact_mod_cast hd)
  letI := good L
  letI := good ℂ
  have hn : (ℓ : k) ≠ 0 := fun h =>
    (show p ≠ ℓ by omega) ((Nat.prime_dvd_prime_iff_eq
      (Fact.out (p := p.Prime)) (Fact.out (p := ℓ.Prime))).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h))
  have intg := sg_coords R r U.toAffine hi hv hu (fun _ _ => gr_y R hv W) hn
  obtain ⟨a,b,hs,hm,hab⟩ := sg_ab E.a₁ (3*x+E.a₂)
  let S := Affine.Point.map (W' := W.toAffine) σ.toAlgHom
  have hS : Function.Injective S := Affine.Point.map_injective (W' := W.toAffine) σ.toAlgHom
  have hsr := sg_Galois_coords W p L σ R r (gr_frob p L P σ hσ R r hker hfrac)
  refine sg_local_action_dec R.subtype r L.subtype Subtype.val_injective hu U.toAffine
    hi hr hi' hℓ hn intg hall S hS hsr (j x) (j y) a b ε (he.map j)
    ?_ ?_ hs ?_ ?_ (hf x) (hf y) ?_
  · simpa only [map_mul,map_add,map_pow,map_ofNat,map_a₁,map_a₂,map_a₄] using congrArg j hx
  · simpa only [map_mul,map_add,map_zero,map_ofNat,map_a₁,map_a₃] using congrArg j hy
  · simpa only [map_add,map_mul,map_ofNat,map_a₂] using hm
  · rw [map_c₄]
    exact (map_ne_zero_iff j j.injective).mpr hc
  · rcases hab with ⟨h,ha,hb⟩|⟨h,ha,hb⟩
    · exact Or.inl ⟨if_pos h,ha,hb⟩
    · exact Or.inr ⟨if_neg h,ha,hb⟩

/-! ## The trace from one eigenvector -/

lemma sg_eig {F : Type} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (p ε : F)
    (hp : p ≠ 0) (he : ε^2 = 1) (hd : A.det = p) (v : Fin 2 → F) (hv : v ≠ 0)
    (h : A.mulVec v = (ε*p) • v) : A.trace = ε*(p+1) := by
  have hz : (A - (ε*p) • (1 : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]
  have hε : ε ≠ 0 := by
    intro h0
    simp [h0] at he
  apply mul_left_cancel₀ (mul_ne_zero hε hp)
  rw [Matrix.trace_fin_two]
  rw [Matrix.det_fin_two] at hd
  simp [Matrix.det_fin_two, Matrix.one_apply] at hz
  linear_combination hd - hz - p * he

lemma sg_trace (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (hp : p.Prime) (hℓ : p < ℓ)
    (V : Type) [AddCommGroup V] (e : (Fin 2 → ZMod ℓ) →+ V) (he : Function.Injective e)
    (ht : ∀ P, ℓ • P = 0 ↔ ∃ v, e v = P)
    (A : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) (S : V →+ V) (hS : ∀ v, S (e v) = e (A.mulVec v))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h : ∃ P : V, ℓ • P = 0 ∧ P ≠ 0 ∧ S P = ε • (p • P))
    (B : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod ℓ)))
    (hb : B = A.map (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)))) (hd : B.det = p) :
    B.trace = (ε : AlgebraicClosure (ZMod ℓ))*((p : AlgebraicClosure (ZMod ℓ))+1) := by
  obtain ⟨P,hP,hp0,hs⟩ := h
  obtain ⟨v,rfl⟩ := (ht P).mp hP
  have hv : v ≠ 0 := fun e' => hp0 (by rw [e',map_zero])
  have hmv : A.mulVec v = ((ε : ZMod ℓ)*(p : ZMod ℓ)) • v := by
    apply he
    rw [← hS,hs,mul_smul,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul,map_zsmul,map_nsmul]
  let j := algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))
  have hne : (p : ZMod ℓ) ≠ 0 := fun hx => hℓ.not_ge
    (Nat.le_of_dvd hp.pos ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ p).mp hx))
  have he2 : (ε : ZMod ℓ)^2 = 1 := by rcases hε with rfl|rfl <;> simp
  have hd' : A.det = (p : ZMod ℓ) := by
    apply j.injective
    rw [j.map_det,map_natCast]
    rwa [hb] at hd
  have htr := congrArg j (sg_eig A (p : ZMod ℓ) (ε : ZMod ℓ) hne he2 hd' v hv hmv)
  rw [Matrix.trace_fin_two,map_add,map_mul,map_intCast,map_add,map_natCast,map_one] at htr
  rw [hb,Matrix.trace_fin_two]
  exact htr

section
open Filter Polynomial
open scoped Topology nonZeroDivisors

/-! ## Frobenius generators from prime counts -/

open UniqueFactorizationMonoid

abbrev RP (K : Type) [Field K] [NumberField K] := {P : Ideal (𝓞 K) // P.IsMaximal}
abbrev rn {K : Type} [Field K] [NumberField K] (P : RP K) := Ideal.absNorm P.1

lemma ray_norm_ge {K : Type} [Field K] [NumberField K] (P : RP K) : 2 ≤ rn P := by
  haveI : P.1.IsMaximal := P.2
  obtain ⟨p,n,hn,_,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change 2 ≤ Ideal.absNorm P.1
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hn.ne' p)

lemma ray_pos {K : Type} [Field K] [NumberField K] (P : RP K) : 0 < rn P :=
  Nat.lt_of_lt_of_le (by decide) (ray_norm_ge P)

private lemma ray_fiber_prime {K : Type} [Field K] [NumberField K] (P : RP K) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P.1 ∧ p ≤ rn P ∧
      (¬ (rn P).Prime → p ^ 2 ≤ rn P) := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨p, e, he, hmem, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change rn P = p ^ e at hnorm
  refine ⟨p, hp, hmem, ?_, ?_⟩
  · rw [hnorm]
    exact Nat.le_self_pow he.ne' p
  · intro hn
    have he1 : e ≠ 1 := by
      intro heq
      apply hn
      rwa [hnorm, heq, pow_one]
    rw [hnorm]
    exact Nat.pow_le_pow_right hp.pos (by omega)

-- A product of distinct maximal ideals containing p divides the principal ideal (p).
private lemma ray_fiber_size {K : Type} [Field K] [NumberField K]
    (v : Finset (RP K)) (p : ℕ) (hp : p.Prime)
    (hm : ∀ P ∈ v, (p : 𝓞 K) ∈ P.1) (hl : ∀ P ∈ v, p ≤ rn P) :
    v.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hd : (∏ P ∈ v, P.1) ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P _ Q _ hne
      letI : P.1.IsMaximal := P.2
      letI : Q.1.IsMaximal := Q.2
      exact Ideal.isCoprime_of_isMaximal (fun he => hne (Subtype.ext he))
    · intro P hP
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hm P hP))
  have hn := map_dvd Ideal.absNorm hd
  rw [map_prod, Ideal.absNorm_span_natCast] at hn
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  calc
    p ^ v.card = ∏ _P ∈ v, p := by rw [Finset.prod_const]
    _ ≤ ∏ P ∈ v, rn P := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hl
    _ ≤ p ^ Module.finrank ℤ (𝓞 K) := Nat.le_of_dvd (pow_pos hp.pos _) hn

private lemma ray_fiber_majorant {K : Type} [Field K] [NumberField K]
    (f : RP K → ℝ) (g : ℕ → ℝ) (hf : ∀ P, 0 ≤ f P) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable g)
    (hbound : ∀ (P : RP K) (p : ℕ), p.Prime → p ≤ rn P →
      (¬ (rn P).Prime → p ^ 2 ≤ rn P) → f P ≤ g p) : Summable f := by
  choose p hp using ray_fiber_prime (K := K)
  let d := Module.finrank ℤ (𝓞 K)
  refine summable_of_sum_le (c := ∑' n : ℕ, (d : ℝ) * g n) hf ?_
  intro u
  have hu : ∀ P ∈ u, p P ∈ u.image p := fun _ hP => Finset.mem_image_of_mem p hP
  rw [← Finset.sum_fiberwise_of_maps_to hu f]
  refine le_trans (Finset.sum_le_sum ?_) ((hs.mul_left (d : ℝ)).sum_le_tsum
    (u.image p) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (hg n)))
  intro q hq
  obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hq
  let v := u.filter fun P => p P = p Q
  have he (P : RP K) (hP : P ∈ v) : p P = p Q := (Finset.mem_filter.mp hP).2
  have hv : v.card ≤ d := by
    refine ray_fiber_size v (p Q) (hp Q).1 ?_ ?_
    · intro P hP
      rw [← he P hP]
      exact (hp P).2.1
    · intro P hP
      rw [← he P hP]
      exact (hp P).2.2.1
  calc
    ∑ P ∈ v, f P ≤ ∑ _P ∈ v, g (p Q) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← he P hP]
      exact hbound P (p P) (hp P).1 (hp P).2.2.1 (hp P).2.2.2
    _ = (v.card : ℝ) * g (p Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * g (p Q) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (hg _)

lemma ray_ps (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun P : RP K => (rn P : ℝ) ^ (-s)) := by
  refine ray_fiber_majorant (K := K) (fun P => (rn P : ℝ) ^ (-s))
    (fun n : ℕ => (n : ℝ) ^ (-s))
    (fun _ => by positivity) (fun _ => by positivity)
    (Real.summable_nat_rpow.mpr (neg_lt_neg hs)) ?_
  intro P p hp hl _
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hl)
    (neg_nonpos.mpr (zero_le_one.trans hs.le))

lemma ray_composite (K : Type) [Field K] [NumberField K] :
    Summable (fun P : RP K => if (rn P).Prime then (0 : ℝ) else (rn P : ℝ)⁻¹) := by
  refine ray_fiber_majorant (K := K)
    (fun P => if (rn P).Prime then (0 : ℝ) else (rn P : ℝ)⁻¹)
    (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)
    ?_ (fun _ => by positivity) (Real.summable_nat_pow_inv.mpr (by decide)) ?_
  · intro P
    split
    · exact le_rfl
    · positivity
  · intro P p hp _ hs
    by_cases h : (rn P).Prime
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
      exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hp.pos) 2) (by exact_mod_cast hs h)

private lemma rayPfinite (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {P : RP K | rn P ≤ X}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) X).preimage
    (show Function.Injective (fun P : RP K => P.1) from Subtype.val_injective).injOn

lemma ray_exclusions (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K))
    (hf : f ≠ ⊥) (m : ℕ) (hm : m ≠ 0) :
    Summable (fun P : RP K =>
      if (rn P).Prime ∧ ¬ rn P ∣ m ∧ IsCoprime P.1 f then (0 : ℝ) else (rn P : ℝ)⁻¹) := by
  let X := max m (Ideal.absNorm f)
  let e : RP K → ℝ := fun P => if rn P ≤ X then (rn P : ℝ)⁻¹ else 0
  have he : Summable e := by
    apply summable_of_ne_finset_zero (s := (rayPfinite K X).toFinset)
    intro P hP
    exact if_neg (fun h => hP ((rayPfinite K X).mem_toFinset.mpr h))
  refine Summable.of_nonneg_of_le ?_ ?_ ((ray_composite K).add he)
  · intro P
    split <;> positivity
  intro P
  have he' : 0 ≤ e P := by dsimp [e]; split <;> positivity
  have hP : 0 ≤ (rn P : ℝ)⁻¹ := by positivity
  by_cases hp : (rn P).Prime
  · rw [if_pos hp, zero_add]
    split
    · exact he'
    rename_i hn
    have hx : rn P ≤ X := by
      by_cases hd : rn P ∣ m
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd).trans (le_max_left _ _)
      have hnc : ¬ IsCoprime P.1 f := fun hc => hn ⟨hp,hd,hc⟩
      have hle : f ≤ P.1 := by
        by_contra h
        apply hnc
        apply Ideal.isCoprime_iff_sup_eq.mpr
        exact (Ideal.isMaximal_def.mp P.2).2 _ (lt_of_le_of_ne le_sup_left (fun e => h (le_sup_right.trans e.ge)))
      have hnorm : 0 < Ideal.absNorm f := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hf)
      exact (Nat.le_of_dvd hnorm (Ideal.absNorm_dvd_absNorm_of_le hle)).trans (le_max_right _ _)
    exact le_of_eq (if_pos hx).symm
  · simp only [hp, false_and, if_false]
    exact le_add_of_nonneg_right he'

lemma hecke_sum (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s)) := by
  let C := fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hC (n : ℕ) : 0 ≤ C n := Nat.cast_nonneg _
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, C k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [C, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hL : LSeriesSummable (fun n => (C n : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ hC zero_le_one hs
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using hlim)
  unfold LSeriesSummable at hL
  let F := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)
  have hF : Summable F := by
    refine (summable_partition (f := F)
      (s := fun n : ℕ => {I : Ideal (𝓞 K) | Ideal.absNorm I = n})
      (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun I => ⟨Ideal.absNorm I, rfl, fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · intro n
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · refine hL.norm.congr fun n => ?_
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      trans (∑' _ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (n : ℝ) ^ (-s))
      · rw [LSeries.norm_term_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hC n),
          Complex.ofReal_re, tsum_const, nsmul_eq_mul, Real.rpow_neg (Nat.cast_nonneg n)]
        by_cases hn : n = 0
        · simp [hn, Real.zero_rpow (show s ≠ 0 from (zero_lt_one.trans hs).ne')]
        · simp only [if_neg hn, div_eq_mul_inv, C]
      · refine tsum_congr fun I => ?_
        change (n : ℝ) ^ (-s) = (Ideal.absNorm I.1 : ℝ) ^ (-s)
        rw [I.2]
  exact hF.subtype (fun I => I ∈ (Ideal (𝓞 K))⁰)

private def he_sieve {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  if ∀ P ∈ S, ¬ I.1 ≤ P.1 then g I.1 else 0

private lemma he_bound {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) (I : (Ideal (𝓞 K))⁰) :
    ‖he_sieve g S I‖ ≤ ‖g I.1‖ := by
  unfold he_sieve
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private lemma he_insert {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J, g (I * J) = g I * g J)
    (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1))
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal})
    (P : {P : Ideal (𝓞 K) // P.IsMaximal}) (hP : P ∉ S) :
    (∑' I, he_sieve g (insert P S) I) = (1 - g P.1) * (∑' I, he_sieve g S I) := by
  haveI : P.1.IsMaximal := P.2
  have hP0 : P.1 ≠ 0 := Ideal.IsMaximal.ne_bot_of_isIntegral_int P.1
  let t : (Ideal (𝓞 K))⁰ → (Ideal (𝓞 K))⁰ :=
    fun I => ⟨P.1 * I.1, mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero hP0 (nonZeroDivisors.coe_ne_zero I))⟩
  have ht : Function.Injective t := by
    intro I J h
    apply Subtype.ext
    exact mul_left_cancel₀ hP0 (congrArg (fun X : (Ideal (𝓞 K))⁰ => X.1) h)
  let f := fun I : (Ideal (𝓞 K))⁰ => he_sieve g S I - he_sieve g (insert P S) I
  have hreindex : (∑' I, f (t I)) = ∑' I, f I := by
    apply ht.tsum_eq (f := f)
    intro I hi
    change f I ≠ 0 at hi
    have hle : I.1 ≤ P.1 := by
      by_contra hn
      apply hi
      simp only [f, he_sieve, Finset.forall_mem_insert, hn, not_false_eq_true,
        true_and, sub_self]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJ0 : J ≠ 0 := by
      intro he
      apply nonZeroDivisors.coe_ne_zero I
      rw [hJ, he, mul_zero]
    exact ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Subtype.ext hJ.symm⟩
  have hcomp (I : (Ideal (𝓞 K))⁰) : f (t I) = g P.1 * he_sieve g S I := by
    have hbad : ¬ ∀ Q ∈ insert P S, ¬ (t I).1 ≤ Q.1 := by
      intro h
      exact h P (Finset.mem_insert_self _ _) Ideal.mul_le_left
    have hgood : (∀ Q ∈ S, ¬ (t I).1 ≤ Q.1) ↔ ∀ Q ∈ S, ¬ I.1 ≤ Q.1 := by
      constructor
      · intro h Q hQ hle
        exact h Q hQ (Ideal.mul_le_right.trans hle)
      · intro h Q hQ hle
        change P.1 * I.1 ≤ Q.1 at hle
        rcases Q.2.isPrime.mul_le.mp hle with hle' | hle'
        · have he : P = Q := Subtype.ext (P.2.eq_of_le Q.2.ne_top hle')
          exact hP (he.symm ▸ hQ)
        · exact h Q hQ hle'
    simp only [f, he_sieve, if_neg hbad, sub_zero, hgood]
    split
    · exact hm _ _
    · rw [mul_zero]
  have hsum (T : Finset {Q : Ideal (𝓞 K) // Q.IsMaximal}) : Summable (he_sieve g T) :=
    Summable.of_norm_bounded (summable_norm_iff.mpr hs) (he_bound g T)
  have he : (∑' I, he_sieve g S I) - (∑' I, he_sieve g (insert P S) I) =
      g P.1 * (∑' I, he_sieve g S I) := by
    rw [← (hsum S).tsum_sub (hsum (insert P S)), ← tsum_mul_left]
    exact hreindex.symm.trans (tsum_congr hcomp)
  linear_combination -he

private lemma he_limit {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (h1 : g 1 = 1) (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1)) :
    Tendsto (fun S => ∑' I, he_sieve g S I) atTop (𝓝 1) := by
  let F := fun I : (Ideal (𝓞 K))⁰ => if I = 1 then (1 : ℂ) else 0
  have hF : (∑' I, F I) = 1 := by simp [F]
  rw [← hF]
  refine tendsto_tsum_of_dominated_convergence (f := he_sieve g) (g := F)
    (summable_norm_iff.mpr hs) ?_ (Eventually.of_forall (he_bound g))
  intro I
  apply tendsto_const_nhds.congr'
  by_cases hi : I = 1
  · subst I
    refine Eventually.of_forall fun S => ?_
    have hone : ∀ P ∈ S, ¬ (1 : (Ideal (𝓞 K))⁰).1 ≤ P.1 := by
      intro P _ h
      change (1 : Ideal (𝓞 K)) ≤ P.1 at h
      rw [Ideal.one_eq_top] at h
      exact P.2.ne_top (top_unique h)
    change F 1 = he_sieve g S 1
    rw [he_sieve, if_pos hone]
    simpa only [F, if_pos rfl] using! h1.symm
  · have htop : I.1 ≠ ⊤ := by
      intro h
      apply hi
      apply Subtype.ext
      exact h.trans Ideal.one_eq_top.symm
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I.1 htop
    let Q : {P : Ideal (𝓞 K) // P.IsMaximal} := ⟨P, hP⟩
    filter_upwards [eventually_finset_mem_atTop Q] with S hS
    have hbad : ¬ ∀ R ∈ S, ¬ I.1 ≤ R.1 := fun h => h Q hS hle
    simp only [F, if_neg hi, he_sieve, if_neg hbad]

lemma hecke_euler (K : Type) [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (h1 : g 1 = 1) (hm : ∀ I J, g (I * J) = g I * g J)
    (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1)) :
    ∃ E : ℂ, HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => 1 - g P.1) E ∧
      (∑' I : (Ideal (𝓞 K))⁰, g I.1) * E = 1 := by
  let z := ∑' I : (Ideal (𝓞 K))⁰, g I.1
  let W := fun S : Finset {P : Ideal (𝓞 K) // P.IsMaximal} => ∏ P ∈ S, (1 - g P.1)
  have hprod (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) :
      (∑' I, he_sieve g S I) = z * W S := by
    induction S using Finset.induction_on with
    | empty => simp [he_sieve, z, W]
    | @insert P S hP ih =>
      rw [he_insert g hm hs S P hP, ih]
      unfold W
      rw [Finset.prod_insert hP]
      ring
  have hl : Tendsto (fun S => z * W S) atTop (𝓝 1) :=
    (he_limit g h1 hs).congr' (Eventually.of_forall hprod)
  have hz : z ≠ 0 := by
    intro h
    have hzero : Tendsto (fun S => z * W S) atTop (𝓝 0) := by
      simp only [h, zero_mul]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique hzero hl)
  refine ⟨z⁻¹, ?_, mul_inv_cancel₀ hz⟩
  change Tendsto W atTop (𝓝 z⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one] using hl.const_mul z⁻¹

lemma wf_zeta (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    dedekindZeta K s * (∏' P : RP K, (1 - (((rn P : ℝ) ^ (-s) : ℝ) : ℂ))) = 1 := by
  let g (I : Ideal (𝓞 K)) := (((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ)
  have h1 : g 1 = 1 := by simp [g]
  have hm (I J : Ideal (𝓞 K)) : g (I*J) = g I * g J := by
    simp only [g, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_mul]
  have hsum : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1) :=
    (Complex.ofRealCLM.hasSum (hecke_sum K s hs).hasSum).summable
  obtain ⟨E, hE, he⟩ := hecke_euler K g h1 hm hsum
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  have hn : Function.support g ⊆ (↑(Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hi
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    rintro rfl
    exact hi (by simp [g, Real.zero_rpow (show -s ≠ 0 by linarith)])
  have hfull : HasSum g (∑' I : (Ideal (𝓞 K))⁰, g I.1) :=
    (hasSum_subtype_iff_of_support_subset hn).mp hsum.hasSum
  have hz : dedekindZeta K s = (∑' I : (Ideal (𝓞 K))⁰, g I.1) := by
    refine Eq.trans ?_ (hfull.tsum_fiberwise Ideal.absNorm).tsum_eq
    unfold dedekindZeta LSeries
    refine tsum_congr fun n => ?_
    let T := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
    let : Finite T := Ideal.finite_setOfPred_absNorm_eq n
    trans ∑' _I : T, (((n : ℝ)^(-s) : ℝ) : ℂ)
    · rw [LSeries.term_of_ne_zero' h0, tsum_const, nsmul_eq_mul, Complex.ofReal_cpow
        (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg, Complex.ofReal_natCast,
        div_eq_mul_inv]
    · refine tsum_congr fun I => ?_
      unfold g
      rw [I.2]
  rw [hz]
  change _ * (∏' P : RP K, (1 - g P.1)) = 1
  exact (congrArg ((∑' I : (Ideal (𝓞 K))⁰, g I.1) * ·) hE.tprod_eq).trans he

lemma ray_neg_log (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hn : ‖-z‖ < 1 := by
    rw [norm_neg]
    exact hz.trans_lt one_half_lt_one
  have hb := Complex.norm_log_one_add_sub_self_le hn
  rw [norm_neg] at hb
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (show 0 < 1 - ‖z‖ by linarith)]
    linarith
  have he : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by
    rw [sub_eq_add_neg (1 : ℂ) z]
    ring
  rw [he, norm_neg]
  calc
    _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
    _ ≤ ‖z‖ ^ 2 * 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
    _ = ‖z‖ ^ 2 := by ring
    _ ≤ 2 * ‖z‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

lemma ray_log_cont (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ContinuousAt Complex.log (1 - z) := by
  apply continuousAt_clog
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg]
  exact hz.trans_lt one_half_lt_one

lemma wf_prime_log (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, Tendsto (fun s : ℝ => (∑' P : RP K, (rn P : ℝ) ^ (-s)) + Real.log (s-1))
      (𝓝[>] 1) (𝓝 c) := by
  let ι := RP K
  let q : ι → ℕ := rn
  let χ : ι → ℂ := fun _ => 1
  have hχ (i : ι) : ‖χ i‖ ≤ 1 := (norm_one (α := ℂ)).le
  have hq (i : ι) : 2 ≤ q i := ray_norm_ge i
  have hs := ray_ps K
  let z : ι → ℝ → ℂ := fun i s => χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ)
  let L : ι → ℝ → ℂ := fun i s => Complex.log (1-z i s)
  let R : ι → ℝ → ℂ := fun i s => -L i s - z i s
  have h2 (i : ι) : 2 ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hp (i : ι) : 0 < (q i : ℝ) := lt_of_lt_of_le (by norm_num) (h2 i)
  have hz (i : ι) (s t : ℝ) (h : t ≤ s) : ‖z i s‖ ≤ (q i : ℝ) ^ (-t) := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (hp i).le _)]
    exact (mul_le_of_le_one_left (by positivity) (hχ i)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (h2 i)) (neg_le_neg h))
  have hhalf (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖z i s‖ ≤ 1/2 := by
    refine (hz i s 1 h).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) (h2 i)
  have hzc (i : ι) : Continuous (z i) := by
    dsimp [z]
    fun_prop (disch := exact (hp i).ne')
  have hLc (i : ι) : ContinuousOn (L i) (Set.Ici 1) := by
    intro s h
    exact ((ray_log_cont _ (hhalf i s h)).comp (f := fun t => 1 - z i t)
      (continuousAt_const.sub (hzc i).continuousAt)).continuousWithinAt
  have hRb (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖R i s‖ ≤ 2 * (q i : ℝ) ^ (-(2 : ℝ)) := by
    refine (ray_neg_log _ (hhalf i s h)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hz' := hz i s 1 h
    rw [Real.rpow_neg_one] at hz'
    rw [Real.rpow_neg (hp i).le, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' _
  have hRc : ContinuousOn (fun s => ∑' i, R i s) (Set.Ici 1) :=
    continuousOn_tsum (fun i => (hLc i).neg.sub (hzc i).continuousOn)
      ((hs 2 one_lt_two).mul_left 2) hRb
  have hsum (s : ℝ) (h : 1 < s) : Summable (fun i => z i s) :=
    .of_norm_bounded (hs s h) (fun i => hz i s s le_rfl)
  have hLs (s : ℝ) (h : 1 < s) : Summable (fun i => L i s) := by
    simpa only [L, sub_eq_add_neg] using
      Complex.summable_log_one_add_of_summable (hsum s h).neg
  have hrel (s : ℝ) (h : 1 < s) :
      (∑' i, L i s) = -(∑' i, R i s) - ∑' i, z i s := by
    dsimp only [R]
    rw [((hLs s h).neg).tsum_sub (hsum s h),tsum_neg]
    ring
  have hr : Tendsto (fun s => ∑' i, R i s) (𝓝[>] 1) (𝓝 (∑' i, R i 1)) :=
    (hRc 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hlim := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.log
    (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)))
  refine ⟨_, (hlim.sub (Complex.continuous_re.continuousAt.tendsto.comp hr)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have ht : 1 < s := hs'
  have hexp : dedekindZeta K s * Complex.exp (∑' i, L i s) = 1 := by
    have he := Complex.cexp_tsum_eq_tprod (f := fun i => 1 - z i s)
      (fun i => sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; exact ne_of_gt ((hhalf i s ht.le).trans_lt one_half_lt_one)))) (hLs s ht)
    rw [show (∑' i, L i s) = ∑' i, Complex.log (1 - z i s) from rfl, he]
    simpa only [z, χ, q, one_mul] using wf_zeta K s ht
  have hx : dedekindZeta K s = (Complex.exp (∑' i, L i s))⁻¹ :=
    eq_inv_of_mul_eq_one_left hexp
  change Real.log ‖((s : ℂ) - 1) * dedekindZeta K s‖ - (∑' i, R i s).re = _
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr ht).le, hx, norm_inv, Complex.norm_exp,
    Real.log_mul (sub_pos.mpr ht).ne' (by positivity), Real.log_inv, Real.log_exp,
    hrel s ht, Complex.sub_re, Complex.neg_re, Complex.re_tsum (hsum s ht)]
  simp only [z, χ, q, one_mul, Complex.ofReal_re]
  ring

private def wf_cut {G : Type} [Group G] (H : Subgroup G)
    (S : Finset (Subgroup G)) (u : G) : Prop :=
  u ∈ H ∧ ∀ J ∈ S, u ∉ J

private lemma wf_cut_insert {G : Type} [Group G] (H J : Subgroup G)
    (S : Finset (Subgroup G)) (u : G) (w : ℝ) :
    (if wf_cut H (insert J S) u then w else 0) =
      (if wf_cut H S u then w else 0) - (if wf_cut (H ⊓ J) S u then w else 0) := by
  have h1 : wf_cut H (insert J S) u ↔ wf_cut H S u ∧ u ∉ J := by
    simp only [wf_cut, Finset.forall_mem_insert]
    tauto
  have h2 : wf_cut (H ⊓ J) S u ↔ wf_cut H S u ∧ u ∈ J := by
    simp only [wf_cut, Subgroup.mem_inf]
    tauto
  by_cases h : wf_cut H S u <;> by_cases j : u ∈ J <;> simp [h1, h2, h, j]

private lemma wf_cut_limit {X G : Type} [Group G] [Fintype G]
    (τ : X → G) (W : ℝ → X → ℝ) (hs : ∀ s : ℝ, 1 < s → Summable (W s))
    (hh : ∀ H : Subgroup G, ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' x, if τ x ∈ H then W s x else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c))
    (S : Finset (Subgroup G)) (H : Subgroup G) :
    ∃ c : ℝ, Tendsto (fun s : ℝ =>
      (∑' x, if wf_cut H S (τ x) then W s x else 0) +
      (∑ u : G, if wf_cut H S u then (1 : ℝ) else 0) * Real.log (s - 1))
      (𝓝[>] 1) (𝓝 c) := by
  have hsum (A : Subgroup G) (U : Finset (Subgroup G)) (s : ℝ) (ht : 1 < s) :
      Summable (fun x => if wf_cut A U (τ x) then W s x else 0) := by
    apply (hs s ht).summable_of_eq_zero_or_self
    intro x
    split <;> simp
  induction S using Finset.induction_on generalizing H with
  | empty =>
    have hc : (∑ u : G, if u ∈ H then (1 : ℝ) else 0) = (Nat.card H : ℝ) := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card]
      exact congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_subtype (fun u : G => u ∈ H)).symm
    have hcut (u : G) (w : ℝ) :
        (if wf_cut H ∅ u then w else 0) = (if u ∈ H then w else 0) := by
      simp [wf_cut]
    simpa only [hcut, hc] using hh H
  | @insert J S _ ih =>
    obtain ⟨a, ha⟩ := ih H
    obtain ⟨b, hb⟩ := ih (H ⊓ J)
    refine ⟨a - b, (ha.sub hb).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s ht
    simp only [wf_cut_insert H J S, Finset.sum_sub_distrib,
      (hsum H S s ht).tsum_sub (hsum (H ⊓ J) S s ht)]
    ring

lemma wf_generator {X G : Type} [Group G] [Finite G]
    (τ : X → G) (W : ℝ → X → ℝ) (hs : ∀ s : ℝ, 1 < s → Summable (W s))
    (hh : ∀ H : Subgroup G, ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' x, if τ x ∈ H then W s x else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c))
    (g : G) : ∃ x : X, Subgroup.zpowers (τ x) = Subgroup.zpowers g ∧
      ∃ s : ℝ, 1 < s ∧ W s x ≠ 0 := by
  letI := Fintype.ofFinite G
  let H := Subgroup.zpowers g
  let S := (Finset.univ.image (fun u : G => Subgroup.zpowers u)).filter (fun J => J < H)
  have hg : wf_cut H S g := by
    refine ⟨Subgroup.mem_zpowers _, ?_⟩
    intro J hJ hgJ
    exact (Finset.mem_filter.mp hJ).2.not_ge (Subgroup.zpowers_le.mpr hgJ)
  let d := ∑ u : G, if wf_cut H S u then (1 : ℝ) else 0
  have hd : 0 < d := by
    unfold d
    refine Finset.sum_pos' (fun _ _ => by split <;> simp) ?_
    exact ⟨g, Finset.mem_univ _, by rw [if_pos hg]; exact zero_lt_one⟩
  by_contra hn
  have hz (s : ℝ) (ht : 1 < s) (x : X) : (if wf_cut H S (τ x) then W s x else 0) = 0 := by
    split
    · rename_i hx
      by_contra hne
      refine hn ⟨x, ?_, s, ht, hne⟩
      have hle : Subgroup.zpowers (τ x) ≤ H := Subgroup.zpowers_le.mpr hx.1
      by_contra he
      have hmem : Subgroup.zpowers (τ x) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (τ x)), lt_of_le_of_ne hle he⟩
      exact hx.2 _ hmem (Subgroup.mem_zpowers _)
    · rfl
  obtain ⟨c, hc⟩ := wf_cut_limit τ W hs hh S H
  have hfin : Tendsto (fun s : ℝ => d * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c) := by
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ht
    simp only [hz s ht, tsum_zero, zero_add, d]
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_self] using hi.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s ht
      exact sub_pos.mpr (show (1 : ℝ) < s from ht)
  have hneg : Tendsto (fun s : ℝ => d * Real.log (s - 1)) (𝓝[>] 1) atBot :=
    (tendsto_const_mul_atBot_of_pos hd).mpr (Real.tendsto_log_nhdsGT_zero.comp hsub)
  exact not_tendsto_nhds_of_tendsto_atBot hneg c hfin

def wfTerm {K : Type} [Field K] [NumberField K] (d : ℕ) (s : ℝ) (P : RP K) : ℝ :=
  if (rn P).Prime ∧ ¬ rn P ∣ d then (rn P : ℝ)^(-s) else 0

lemma wf_sum (K : Type) [Field K] [NumberField K] (d : ℕ) (s : ℝ) (hs : 1 < s) :
    Summable (wfTerm (K := K) d s) := by
  apply (ray_ps K s hs).summable_of_eq_zero_or_self
  intro i
  unfold wfTerm
  split <;> simp

lemma wf_deg (K : Type) [Field K] [NumberField K] (d : ℕ) (hd : d ≠ 0) :
    ∃ c : ℝ, Tendsto (fun s : ℝ => (∑' P : RP K, wfTerm d s P) + Real.log (s-1))
      (𝓝[>] 1) (𝓝 c) := by
  let T (P : RP K) := (rn P).Prime ∧ ¬ rn P ∣ d
  let W (s : ℝ) (P : RP K) := if T P then 0 else (rn P : ℝ)^(-s)
  have hmaj : Summable (W 1) := by
    have hc (I : Ideal (𝓞 K)) : IsCoprime I (⊤ : Ideal (𝓞 K)) :=
      Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq I)
    simpa only [W, T, hc, and_true, Real.rpow_neg_one] using
      ray_exclusions K ⊤ top_ne_bot d hd
  have hpt (P : RP K) : Continuous (fun s => W s P) := by
    unfold W
    by_cases h : T P
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact continuous_const.rpow continuous_id.neg (fun _ => Or.inl
        (Nat.cast_ne_zero.mpr (ray_pos P).ne'))
  have hdom (P : RP K) (s : ℝ) (hs : s ∈ Set.Ici (1 : ℝ)) : ‖W s P‖ ≤ W 1 P := by
    unfold W
    split
    · simp
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ray_pos P)
        (neg_le_neg (show 1 ≤ s from hs))
  have hcont : ContinuousOn (fun s => ∑' P, W s P) (Set.Ici 1) :=
    continuousOn_tsum (fun P => (hpt P).continuousOn) hmaj hdom
  obtain ⟨c, hc⟩ := wf_prime_log K
  have hlim : Tendsto (fun s => ∑' P, W s P) (𝓝[>] 1) (𝓝 (∑' P, W 1 P)) :=
    (hcont 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  refine ⟨_, (hc.sub hlim).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he (P : RP K) : wfTerm d s P = (rn P : ℝ)^(-s) - W s P := by
    unfold wfTerm W T
    split <;> simp
  have hw : Summable (W s) := .of_norm_bounded hmaj (fun P => hdom P s (show 1 ≤ s from le_of_lt hs))
  simp_rw [he, (ray_ps K s hs).tsum_sub hw]
  ring

private def wf_fiber_equiv {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    {P // π P = Q} ≃ Q.1.primesOver (𝓞 E) := by
  letI : Q.1.IsMaximal := Q.2
  exact
    { toFun := fun P => ⟨P.1.1, ⟨P.1.2.isPrime,
        ⟨(congrArg Subtype.val P.2.symm).trans (hπ P.1)⟩⟩⟩
      invFun := fun P => ⟨⟨P.1, Ideal.primesOver.isMaximal P⟩,
        Subtype.ext ((hπ ⟨P.1, Ideal.primesOver.isMaximal P⟩).trans P.2.2.over.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma wf_finite {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    Finite {P // π P = Q} := by
  letI : Q.1.IsMaximal := Q.2
  exact Finite.of_injective _ (wf_fiber_equiv π hπ Q).injective

lemma wf_count {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (e : RP E → ℕ) (Q : RP K)
    (h : ∀ P : RP E, π P = Q →
      P.1.ramificationIdx (𝓞 K) = 1 ∧ P.1.inertiaDeg (𝓞 K) = e P) :
    (∑' P : {P // π P = Q}, (e P.val : ℝ)) = (Module.finrank K E : ℝ) := by
  letI : Q.1.IsMaximal := Q.2
  let f := fun P : Q.1.primesOver (𝓞 E) =>
    ((P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
  calc
    _ = ∑' P : {P // π P = Q}, f (wf_fiber_equiv π hπ Q P) := by
      refine tsum_congr fun P => ?_
      change (e P.1 : ℝ) =
        ((P.1.1.ramificationIdx (𝓞 K) * P.1.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
      rw [(h P.1 P.2).1, (h P.1 P.2).2, one_mul]
    _ = ∑' P, f P := (wf_fiber_equiv π hπ Q).tsum_eq f
    _ = (Module.finrank K E : ℝ) := by
      unfold f
      rw [tsum_fintype, ← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank,
        ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]


lemma wf_small {K : Type} [Field K] [NumberField K] (Q : RP K) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 K) ∈ Q.1) (h : ∀ x : 𝓞 K, x - x ^ p ∈ Q.1) :
    rn Q = p := by
  haveI : Q.1.IsMaximal := Q.2
  letI := Ideal.Quotient.field Q.1
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (𝓞 K ⧸ Q.1) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hbot : ∀ y : 𝓞 K ⧸ Q.1, y ∈ (⊥ : Subfield (𝓞 K ⧸ Q.1)) := by
    intro y
    apply (Subfield.mem_bot_iff_pow_eq_self (𝓞 K ⧸ Q.1) p).mpr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx := Ideal.Quotient.eq.mpr (h x)
    rw [map_pow] at hx
    exact hx.symm
  calc
    rn Q = Nat.card (𝓞 K ⧸ Q.1) := rfl
    _ = Nat.card (⊥ : Subfield (𝓞 K ⧸ Q.1)) :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv hbot)).symm
    _ = p := Subfield.card_bot (𝓞 K ⧸ Q.1) p

lemma wf_prime_eq {K : Type} [Field K] [NumberField K] (Q : RP K) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 K) ∈ Q.1) (h : (rn Q).Prime) :
    rn Q = p := by
  haveI : Q.1.IsMaximal := Q.2
  letI := Ideal.Quotient.field Q.1
  have hp0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr Q.1.absNorm_mem
  rw [map_natCast] at hp0 hq0
  exact (CharP.ringChar_of_prime_eq_zero h hq0).symm.trans
    (CharP.ringChar_of_prime_eq_zero hp hp0)

lemma wf_unram_abs {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs) :
    letI : P.1.IsPrime := P.2.isPrime
    Algebra.IsUnramifiedAt ℤ P.1 := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hd' : ¬ (p : ℤ) ∣ NumberField.discr E := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) hp').mp hd' P.1 P.2.isPrime
    (by simpa only [Int.cast_natCast] using hm)

lemma wf_unram {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (P : RP E) (Q : RP K)
    (hQ : Q.1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (p e : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (hq : rn Q = p) (he : rn P = p^e) :
    P.1.ramificationIdx (𝓞 K) = 1 ∧ P.1.inertiaDeg (𝓞 K) = e := by
  letI : P.1.IsMaximal := P.2
  letI : P.1.LiesOver Q.1 := ⟨hQ⟩
  letI : Algebra.IsUnramifiedAt ℤ P.1 := wf_unram_abs P p hp hm hd
  letI : Algebra.IsUnramifiedAt (𝓞 K) P.1 :=
    Algebra.IsUnramifiedAt.of_restrictScalars ℤ P.1
  refine ⟨Ideal.ramificationIdx_eq_one P.1 (𝓞 K), ?_⟩
  have hn : rn Q ^ P.1.inertiaDeg (𝓞 K) = rn P := Ideal.absNorm_pow_inertiaDeg Q.1 P.1
  rw [hq, he] at hn
  exact Nat.pow_right_injective hp.two_le hn

lemma wf_char {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) :
    Nat.card (ℤ ⧸ P.1.under ℤ) = p := by
  have hI : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff P.2.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hm)
  rw [← hI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma wf_choose (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (P : RP E) :
    ∃ (p e : ℕ) (τ : E ≃ₐ[ℚ] E), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧
    rn P = p ^ e ∧ ∀ x : 𝓞 E, τ • x - x ^ p ∈ P.1 := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨p,e,_,hm,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (E ≃ₐ[ℚ] E) P.1
  refine ⟨p,e,τ,hp,hm,hn,fun x => ?_⟩
  have h : τ • x - x ^ Nat.card (ℤ ⧸ P.1.under ℤ) ∈ P.1 := hτ x
  rwa [wf_char P p hp hm] at h

set_option maxHeartbeats 1000000 in
private lemma wf_relative {L : Type} [Field L] [NumberField L]
    (C : Subgroup (L ≃ₐ[ℚ] L)) (P : RP L) :
    ∃ a : C, ∀ x : 𝓞 L, a • x -
      x ^ Ideal.absNorm (P.1.under (𝓞 (IntermediateField.fixedField C))) ∈ P.1 := by
  let K := IntermediateField.fixedField C
  let ι := algebraMap (𝓞 K) (𝓞 L)
  have fixed (x : 𝓞 K) (a : C) : a • ι x = ι x := by
    apply RingOfIntegers.ext
    exact (IntermediateField.mem_fixedField_iff _ _).mp (x : K).property a.1 a.2
  letI : SMulCommClass C (𝓞 K) (𝓞 L) := by
    constructor
    intro a x y
    change a • (ι x * y) = ι x * (a • y)
    rw [smul_mul', fixed]
  letI : Algebra.IsInvariant (𝓞 K) (𝓞 L) C := by
    constructor
    intro y hy
    have hyK : (y : L) ∈ K := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro g hg
      exact congrArg (fun z : 𝓞 L => (z : L)) (hy ⟨g,hg⟩)
    let x : K := ⟨(y : L),hyK⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
      exact y.isIntegral_coe
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : P.1.IsMaximal := P.2
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) C P.1
  exact ⟨a,fun x => ha x⟩

lemma wf_unique {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (σ τ : E ≃ₐ[ℚ] E) (hσ : ∀ x : 𝓞 E, σ • x - x^p ∈ P.1)
    (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1) : σ = τ := by
  letI : P.1.IsMaximal := P.2
  letI : Algebra.IsUnramifiedAt ℤ P.1 := wf_unram_abs P p hp hm hd
  let F (g : E ≃ₐ[ℚ] E) := (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toIntAlgHom
  have H (g : E ≃ₐ[ℚ] E) (h : ∀ x : 𝓞 E, g • x - x^p ∈ P.1) :
      (F g).IsArithFrobAt P.1 := by
    intro x
    rw [wf_char P p hp hm]
    exact h x
  have he := (H σ hσ).eq_of_isUnramifiedAt (H τ hτ) P.1.primeCompl_le_nonZeroDivisors
  have hr : σ.toRingEquiv.toRingHom = τ.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 E)
    intro x
    exact congrArg (fun φ : (𝓞 E) →ₐ[ℤ] (𝓞 E) => (φ x : E)) he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hr x

lemma wf_below {E : Type} [Field E] [NumberField E] (H : Subgroup (E ≃ₐ[ℚ] E))
    (P : RP E) (Q : RP (IntermediateField.fixedField H))
    (hQ : Q.1 = P.1.under (𝓞 (IntermediateField.fixedField H))) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1) :
    τ ∈ H ↔ rn Q = p := by
  let K := IntermediateField.fixedField H
  let i := algebraMap (𝓞 K) (𝓞 E)
  constructor
  · intro h
    refine wf_small Q p hp ?_ ?_
    · rw [hQ, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hm
    · intro x
      have hf : τ • i x = i x := by
        exact RingOfIntegers.ext ((IntermediateField.mem_fixedField_iff _ _).mp
          (x : K).property τ h)
      rw [hQ, Ideal.under_def, Ideal.mem_comap, map_sub, map_pow]
      simpa only [hf] using hτ (i x)
  · intro h
    obtain ⟨a, ha⟩ := wf_relative H P
    have hv : Ideal.absNorm (P.1.under (𝓞 K)) = p := by rw [← hQ]; exact h
    rw [hv] at ha
    exact (wf_unique P p hp hm hd τ a.val hτ ha).symm ▸ a.property

def wfWeight {E : Type} [Field E] [NumberField E] (d : ℕ) (p e : RP E → ℕ)
    (s : ℝ) (P : RP E) : ℝ :=
  if p P ∣ d then 0 else (e P : ℝ) * (p P : ℝ) ^ (-s)

set_option maxHeartbeats 1500000 in
lemma wf_fibres {E : Type} [Field E] [NumberField E] (d : ℕ)
    (hd : (NumberField.discr E).natAbs ∣ d)
    (p e : RP E → ℕ) (τ : RP E → (E ≃ₐ[ℚ] E))
    (h : ∀ P, (p P).Prime ∧ (p P : 𝓞 E) ∈ P.1 ∧ rn P = p P ^ e P ∧
      ∀ x : 𝓞 E, τ P • x - x ^ p P ∈ P.1)
    (H : Subgroup (E ≃ₐ[ℚ] E)) (s : ℝ) (hs : 1 < s) :
    Summable (fun P => if τ P ∈ H then wfWeight d p e s P else 0) ∧
    (∑' P, if τ P ∈ H then wfWeight d p e s P else 0) =
      (Nat.card H : ℝ) * ∑' Q : RP (IntermediateField.fixedField H), wfTerm d s Q := by
  let K := IntermediateField.fixedField H
  let π (P : RP E) : RP K := by
    haveI : P.1.IsMaximal := P.2
    exact ⟨P.1.under (𝓞 K), Ideal.IsMaximal.under _ _⟩
  have hπ (P : RP E) : (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E)) := rfl
  let F (P : RP E) := if τ P ∈ H then wfWeight d p e s P else 0
  have fib (Q : RP K) :
      (∑' P : {P // π P = Q}, F P.val) = (Nat.card H : ℝ) * wfTerm d s Q := by
    have hQ (P : RP E) (hP : π P = Q) : Q.1 = P.1.under (𝓞 K) :=
      congrArg Subtype.val hP.symm
    have hmem (P : RP E) (hP : π P = Q) : (p P : 𝓞 K) ∈ Q.1 := by
      rw [hQ P hP, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact (h P).2.1
    have hiff (P : RP E) (hP : π P = Q) (hpd : ¬ p P ∣ d) :
        τ P ∈ H ↔ rn Q = p P :=
      wf_below H P Q (hQ P hP) (p P) (h P).1 (h P).2.1
        (fun h' => hpd (dvd_trans h' hd)) (τ P) (h P).2.2.2
    unfold wfTerm
    split
    · rename_i hq
      have he (P : RP E) (hP : π P = Q) : rn Q = p P :=
        wf_prime_eq Q _ (h P).1 (hmem P hP) hq.1
      have hn (P : RP E) (hP : π P = Q) : ¬ p P ∣ d := (he P hP) ▸ hq.2
      have hc := wf_count π hπ e Q (fun P hP => wf_unram P Q (hQ P hP) _ _
        (h P).1 (h P).2.1 (fun h' => hn P hP (dvd_trans h' hd)) (he P hP) (h P).2.2.1)
      rw [← IntermediateField.finrank_fixedField_eq_card H, ← hc, ← tsum_mul_right]
      refine tsum_congr fun P => ?_
      unfold F wfWeight
      rw [if_pos ((hiff P.1 P.2 (hn _ P.2)).mpr (he _ P.2)), if_neg (hn _ P.2), he _ P.2]
    · rename_i hq
      rw [mul_zero]
      trans (∑' _P : {P // π P = Q}, (0 : ℝ))
      swap
      · simp
      refine tsum_congr fun P => ?_
      unfold F wfWeight
      split
      · rename_i hτ
        split
        · rfl
        · rename_i hn
          exact (hq (by rw [(hiff P.1 P.2 hn).mp hτ]; exact ⟨(h P.1).1,hn⟩)).elim
      · rfl
  have hf : Summable F := by
    refine (summable_partition (f := F) (s := fun Q : RP K => {P | π P = Q})
      (fun P => ?_) (fun P => ⟨π P,rfl,fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · unfold F wfWeight
      split_ifs <;> positivity
    · intro Q
      letI : Finite {P : RP E | π P = Q} := wf_finite π hπ Q
      exact Summable.of_finite
    · exact ((wf_sum K d s hs).mul_left (Nat.card H : ℝ)).congr fun Q => (fib Q).symm
  refine ⟨hf, ?_⟩
  rw [← (hf.hasSum.tsum_fiberwise π).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fib

/- Weak Frobenius for a cyclic subgroup. The exclusions include the
discriminant, so every surviving Frobenius lift is unique at its prime. -/
set_option maxHeartbeats 1200000 in
lemma wf_weak (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (g : E ≃ₐ[ℚ] E) (m : ℕ) (hm : m ≠ 0) :
    ∃ (P : RP E) (p k : ℕ), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧ ¬ p ∣ m ∧
      k.Coprime (orderOf g) ∧ ∀ x : 𝓞 E, (g^k) • x - x ^ p ∈ P.1 := by
  let d := m * (NumberField.discr E).natAbs
  have hd : d ≠ 0 := mul_ne_zero hm (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E))
  choose p e τ h using wf_choose E
  let W := wfWeight d p e
  have hv := wf_fibres d (dvd_mul_left _ _) p e τ h
  have hsum (s : ℝ) (hs : 1 < s) : Summable (W s) := by
    simpa only [Subgroup.mem_top, if_true] using (hv ⊤ s hs).1
  have hlim (H : Subgroup (E ≃ₐ[ℚ] E)) : ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' P, if τ P ∈ H then W s P else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c) := by
    obtain ⟨c, hc⟩ := wf_deg (IntermediateField.fixedField H) d hd
    refine ⟨_, (hc.const_mul (Nat.card H : ℝ)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold W
    rw [(hv H s hs).2, mul_add]
  obtain ⟨P,hp,s,_,hn⟩ := wf_generator τ W hsum hlim g
  have ht : τ P ∈ Subgroup.zpowers g := hp ▸ Subgroup.mem_zpowers (τ P)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, g^k = τ P := mem_powers_iff_mem_zpowers.mpr ht
  refine ⟨P, p P, k, (h P).1, (h P).2.1, ?_, ?_, ?_⟩
  · intro hpm
    exact hn (if_pos (dvd_mul_of_dvd_left hpm _))
  · apply mem_zpowers_pow_iff.mp
    rw [hk, hp]
    exact Subgroup.mem_zpowers _
  · rw [hk]
    exact (h P).2.2.2

/-! ## Determining the determinant at a ramified prime -/

lemma sg_cyclo (L : Subfield ℂ) [NumberField L] (ℓ : ℕ) [Fact ℓ.Prime] (ζ : L)
    (hz : IsPrimitiveRoot ζ ℓ) (p : ℕ) (hp : p.Prime) (hne : p ≠ ℓ)
    (P : Ideal (𝓞 L)) (hP : P.IsMaximal) (hpP : (p : 𝓞 L) ∈ P)
    (σ : L ≃ₐ[ℚ] L) (hσ : ∀ z : 𝓞 L, σ • z - z^p ∈ P) : σ ζ = ζ^p := by
  have hc : p.Coprime ℓ := (Nat.coprime_primes hp Fact.out).mpr hne
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using hpP)
  have hN : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hP.ne_top
  have hNc : (Ideal.absNorm P).Coprime ℓ := by
    rw [Ideal.absNorm_eq_pow_inertiaDeg' P hp]
    exact hc.pow_left _
  have hs : IsPrimitiveRoot (σ ζ) ℓ := hz.map_of_injective σ.injective
  have ht := hz.pow_of_coprime p hc
  have he : hs.toInteger_isPrimitiveRoot.toRootsOfUnity =
      ht.toInteger_isPrimitiveRoot.toRootsOfUnity := by
    apply Ideal.rootsOfUnityMapQuot_injective ℓ hN hNc
    apply Units.ext
    change Ideal.Quotient.mk P (σ • hz.toInteger) = Ideal.Quotient.mk P (hz.toInteger^p)
    exact Ideal.Quotient.eq.mpr (hσ hz.toInteger)
  exact congrArg (fun u : rootsOfUnity ℓ (𝓞 L) => (u.val.val : L)) he

lemma sg_det (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (ℓ : ℕ) [Fact ℓ.Prime] (ζ : L) (hz : IsPrimitiveRoot ζ ℓ)
    (N : ℕ) (hN : 0 < N)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure (ZMod ℓ)))
    (hρ : ∀ q : ℕ, q.Prime → ¬ q ∣ ℓ*N →
      ∀ Q : Ideal (𝓞 L), Q.IsMaximal → (q : 𝓞 L) ∈ Q →
      ∀ τ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, τ • z - z^q ∈ Q) →
        (ρ τ).val.det = (q : AlgebraicClosure (ZMod ℓ)))
    (p : ℕ) (hp : p.Prime) (hne : p ≠ ℓ)
    (P : Ideal (𝓞 L)) (hP : P.IsMaximal) (hpP : (p : 𝓞 L) ∈ P)
    (σ : L ≃ₐ[ℚ] L) (hσ : ∀ z : 𝓞 L, σ • z - z^p ∈ P) :
    (ρ σ).val.det = (p : AlgebraicClosure (ZMod ℓ)) := by
  obtain ⟨Q, q, k, hq, hqQ, hqN, hk, hτ⟩ :=
    wf_weak L σ (ℓ*N) (mul_ne_zero (NeZero.ne ℓ) hN.ne')
  have hqℓ : q ≠ ℓ := by
    intro e
    apply hqN
    rw [e]
    exact dvd_mul_right _ _
  have hdet := hρ q hq hqN Q.1 Q.2 hqQ (σ^k) hτ
  have hζq := sg_cyclo L ℓ ζ hz q hq hqℓ Q.1 Q.2 hqQ (σ^k) hτ
  have hζp := sg_cyclo L ℓ ζ hz p hp hne P hP hpP σ hσ
  have hgen : σ ∈ Subgroup.zpowers (σ^k) := mem_zpowers_pow_iff.mpr hk
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (σ^k)^v = σ := mem_powers_iff_mem_zpowers.mpr hgen
  have hit (n : ℕ) : ((σ^k)^n) ζ = ζ^(q^n) := by
    induction n with
    | zero => rw [pow_zero, AlgEquiv.one_apply, pow_zero, pow_one]
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hζq, map_pow, ih, ← pow_mul, pow_succ]
  have he := hit v
  rw [hv, hζp] at he
  have hc : ((q^v : ℕ) : ZMod ℓ) = (p : ZMod ℓ) := by
    rw [ZMod.natCast_eq_natCast_iff', hz.eq_orderOf]
    exact (hz.isOfFinOrder (NeZero.ne ℓ)).pow_inj_mod.mp he.symm
  rw [← hv, map_pow, Units.val_pow_eq_pow_val, Matrix.det_pow, hdet, ← Nat.cast_pow]
  simpa only [map_natCast] using congrArg (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))) hc

end

/-! ## The local trace and the global representation -/

set_option maxHeartbeats 1900000 in
theorem main : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro W hd hc N p₀ hp₀ hpN E₀
  have hpd : p₀ ∣ W.Δ.natAbs := dvd_trans hpN (Nat.prod_primeFactors_dvd _)
  have hd₀ : E₀.Δ = 0 := by
    rw [show E₀.Δ = (W.Δ : ZMod p₀) from W.map_Δ _,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hpd
  have hc₀ : E₀.c₄ ≠ 0 := by
    have hcop : IsCoprime E₀.c₄ E₀.Δ := by
      rw [show E₀.c₄ = (Int.castRingHom (ZMod p₀)) W.c₄ from W.map_c₄ _,
        show E₀.Δ = (Int.castRingHom (ZMod p₀)) W.Δ from W.map_Δ _]
      exact hc.map _
    intro e
    obtain ⟨a,b,h⟩ := hcop
    rw [e,hd₀,mul_zero,mul_zero,zero_add] at h
    exact zero_ne_one h
  obtain ⟨x,y,heq,hx,hy⟩ := sg_sing E₀ hd₀ hc₀
  refine ⟨x,y,hc₀,heq,hx,hy,?_⟩
  intro ε ℓ hℓ hl F
  have hε : ε = 1 ∨ ε = -1 := by unfold ε; split <;> simp
  have h5 : 5 ≤ ℓ := by have := hp₀.out.two_le; omega
  have hN : 0 < N := Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  obtain ⟨L,hL,hg,ζ,hζ,e,he,htors⟩ := ee_torsion W hd ℓ h5
  let T (σ : L ≃ₐ[ℚ] L) := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom
  have h1 (x : (W.baseChange L).toAffine.Point) : T 1 x = x := by cases x <;> rfl
  have hmul (g h : L ≃ₐ[ℚ] L) (x : (W.baseChange L).toAffine.Point) :
      T (g*h) x = T g (T h x) := by cases x <;> rfl
  obtain ⟨ρ,hρ⟩ := rc_action _ _ ℓ e he htors T h1 hmul
  refine ⟨L,hL,hg,ρ,?_⟩
  suffices hgds : ∀ q : ℕ, q.Prime → ¬ q ∣ ℓ*N →
      ∀ (P : Ideal (𝓞 L)), P.IsMaximal → (q : 𝓞 L) ∈ P →
      ∀ σ : L ≃ₐ[ℚ] L, (∀ z : 𝓞 L, σ • z - z^q ∈ P) →
        (ρ σ).val.trace = (((q : ℤ)+1-Nat.card
          (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : F) ∧ (ρ σ).val.det = (q : F) by
    refine ⟨hgds,?_⟩
    intro P hP hpP σ hσ
    have hdσ := sg_det L ℓ ζ hζ N hN ρ
      (fun q hq hn Q hQ hqQ τ hτ => (hgds q hq hn Q hQ hqQ τ hτ).2)
      p₀ hp₀.out (by omega) P hP hpP σ hσ
    have hbad := sg_at_prime W hd p₀ x y ℓ hl L (sg_full hd L e he) P hP hpP σ hσ
      hc₀ heq hx hy
    obtain ⟨A,hA,hmap⟩ := hρ σ
    exact sg_trace ℓ p₀ hp₀.out (by omega) _ e he htors A (T σ) hA ε hε hbad _ hmap hdσ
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

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := ResidualCurve.main
