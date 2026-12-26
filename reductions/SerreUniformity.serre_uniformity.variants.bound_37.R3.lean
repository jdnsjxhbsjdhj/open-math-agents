import FormalConjectures.Paper.SerreUniformity

/-!
# A degree criterion for Serre uniformity

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: P. Lemos, Serre's uniformity conjecture for elliptic curves with
rational cyclic isogenies, introduction. https://arxiv.org/pdf/1702.01985#page=1

First, an elementary bound valid for all characteristic-zero fields:
there are at most p² points killed by an odd prime p. For a point P,
use T = 1/x(P) and write T x(nP) = A(T)/B(T) after cross multiplication.
The polynomials have degree at most 3n²-2 and B(0) = n² A(0) ≠ 0.
For p = 2m+1, compare n = m and n = m+1. A nonzero polynomial
of degree below 3p²/2 vanishes at the relevant T. Opposite points
share an x-coordinate. This rules out dimension three or more.

Next, let a nontrivial equivariant alternating multiplicative pairing be given.
It supplies the lower bound on dimension and the cyclotomic action.
An invariant line would give low degree x-coordinates. A subgroup
orbit of size divisible by p supplies an element of order p
in the image, hence shears in two independent directions. Together these
facts give the full image without invoking a subgroup classification.

The remaining geometric step is existence of a nontrivial equivariant
alternating pairing (H1). The arithmetic steps H2 through H4 involve no
torsion groups or curve models. They test finite lists of algebraic numbers
depending just on j, hence simultaneously treat all twists. For
p = 2m+1, use r = j/(j-1728) and the normalized coordinate
(c₄/c₆)(12x+b₂). The list consists of the normalized coordinates of
the first m+1 multiples of a nonzero p-torsion point. The first entry
determines the rest by a second-order recurrence. The last two entries
coincide. Conversely any valid list has this origin, by point_of_seq.
No extraneous solutions arise from clearing denominators.

H2 rules out invariant lines. H3 and H4 ask for a subgroup orbit,
not necessarily the orbit of the full absolute Galois group. The
normalized first term is changed by an invertible affine map to put
the nodal limit at zero. A subgroup orbit of size divisible by p
excludes normalizers of nonsplit Cartan subgroups, of order prime to p.

H4 is accessible by a local argument. For a prime q dividing the
denominator of j with multiplicity prime to p, take d=1/(j-1728)
and use |t|^p = |d| at q. The separate proof constructs a collision
on that sphere and uses the orbit under the local decomposition group.
The remaining denominator in H3 is a p-th power, including 1.
This file is a reduction only.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3

namespace TorsionPlanes
noncomputable section

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma tangent_identity {x y : K} (h : W.toAffine.Nonsingular x y)
    (hn : y ≠ W.toAffine.negY x y) :
    W.toAffine.addX x x (W.toAffine.slope x x y y) *
      (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  have eq := (equation_iff _ _).mp h.1
  have he : 4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ = (y - W.toAffine.negY x y)^2 := by
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
    linear_combination -4 * eq
  rw [he, slope_of_Y_ne rfl hn, addX]
  field_simp [sub_ne_zero.mpr hn]
  simp only [WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,negY]
  linear_combination -(8*x + W.a₁^2 + 4*W.a₂) * eq

lemma secant_identity {x y z w : K} (h : W.toAffine.Nonsingular x y)
    (k : W.toAffine.Nonsingular z w) (hn : x ≠ z) :
    (W.toAffine.addX x z (W.toAffine.slope x z y w) +
      W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  have eq := (equation_iff _ _).mp h.1
  have eq' := (equation_iff _ _).mp k.1
  rw [slope_of_X_ne hn, slope_of_X_ne hn, addX, addX]
  field_simp [sub_ne_zero.mpr hn]
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
  linear_combination 2 * eq + 2 * eq'

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma double_identity (P : W.toAffine.Point) (hp : P ≠ 0) (h2 : P + P ≠ 0) :
    let x := P.xRep 0
    (P+P).xRep 0 * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have hn : y ≠ W.toAffine.negY x y := fun he => h2 (Point.add_self_of_Y_eq he)
    rw [Point.add_self_of_Y_ne hn]
    exact tangent_identity h hn

lemma both_identity (P Q : W.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P + Q ≠ 0) (hd : P - Q ≠ 0) :
    let x := P.xRep 0
    let z := Q.xRep 0
    ((P+Q).xRep 0 + (P-Q).xRep 0) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w k =>
      have hn : x ≠ z := by
        intro h'
        rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp h' with he | he
        · exact hd (sub_eq_zero.mpr he)
        · exact hs (eq_neg_iff_add_eq_zero.mp he)
      rw [Point.add_of_X_ne hn,sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hn]
      exact secant_identity h k hn

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma even_relation (x y t a b : K)
    (he : a = t*x*b)
    (hd : y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈) :
    a^4 - W.b₄*t^2*a^2*b^2 - 2*W.b₆*t^3*a*b^3 - W.b₈*t^4*b^4 =
    t*y*(4*a^3*b + W.b₂*t*a^2*b^2 + 2*W.b₄*t^2*a*b^3 + W.b₆*t^3*b^4) := by
  subst a
  linear_combination -(t^4*b^4)*hd

lemma odd_relation (x z y t a b c d : K)
    (he : a = t*x*b) (hf : c = t*z*d)
    (hd : (y + t⁻¹) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) (ht : t ≠ 0) :
    2*a*c*(a*d+b*c)+W.b₂*t*a*c*b*d+W.b₄*t^2*(a*d+b*c)*b*d+
      W.b₆*t^3*(b*d)^2-(a*d-b*c)^2 = t*y*(a*d-b*c)^2 := by
  subst a c
  have h : (t*y+1)*(x-z)^2 = t*(2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) := by
    rw [← hd, ← mul_assoc, mul_add, mul_inv_cancel₀ ht]
  linear_combination -(t^2*b^2*d^2)*h

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma even_polys (W : WeierstrassCurve K) (A B : K[X]) (m : ℕ)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) (n : ℕ)
    (h0 : A.eval 0 ≠ 0) (h1 : B.eval 0 = (n : K)^2 * A.eval 0) :
    ∃ U V : K[X], U.natDegree ≤ 4*m+4 ∧ V.natDegree ≤ 4*m+4 ∧
      U.eval 0 ≠ 0 ∧ V.eval 0 = (↑(2*n) : K)^2 * U.eval 0 ∧
      ∀ x y t : K, A.eval t = t*x*B.eval t →
        y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) = x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ →
          U.eval t = t*y*V.eval t := by
  refine ⟨A^4-C W.b₄*X^2*A^2*B^2-2*C W.b₆*X^3*A*B^3-C W.b₈*X^4*B^4,
    4*A^3*B+C W.b₂*X*A^2*B^2+2*C W.b₄*X^2*A*B^3+C W.b₆*X^3*B^4, ?_,?_,?_,?_,?_⟩
  · compute_degree
    omega
  · compute_degree
    omega
  · simp [h0]
  · simp [h1]
    ring
  · intro x y t hx hy
    simpa only [eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add] using
      even_relation (W := W) x y t _ _ hx hy

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma odd_polys (W : WeierstrassCurve K) (A B D F : K[X]) (m l : ℕ)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m)
    (hd : D.natDegree ≤ l) (hf : F.natDegree ≤ l) (n : ℕ)
    (h0 : A.eval 0 ≠ 0) (h1 : B.eval 0 = (n : K)^2 * A.eval 0)
    (h2 : D.eval 0 ≠ 0) (h3 : F.eval 0 = (↑(n+1) : K)^2 * D.eval 0) :
    ∃ U V : K[X], U.natDegree ≤ 2*m+2*l+3 ∧ V.natDegree ≤ 2*m+2*l+3 ∧
      U.eval 0 ≠ 0 ∧ V.eval 0 = (↑(2*n+1) : K)^2 * U.eval 0 ∧
      ∀ x z y t : K, A.eval t = t*x*B.eval t → D.eval t = t*z*F.eval t →
        (y + t⁻¹) * (x-z)^2 = 2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ →
          t ≠ 0 → U.eval t = t*y*V.eval t := by
  let U := 2*A*D*(A*F+B*D)+C W.b₂*X*A*D*B*F+C W.b₄*X^2*(A*F+B*D)*B*F+
    C W.b₆*X^3*(B*F)^2-(A*F-B*D)^2
  have hu : U.eval 0 = A.eval 0 ^ 2 * D.eval 0 ^ 2 := by
    simp [U,h1,h3]
    ring
  refine ⟨U,(A*F-B*D)^2, ?_,?_,?_,?_,?_⟩
  · unfold U
    compute_degree
    omega
  · compute_degree
    omega
  · rw [hu]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h2)
  · simp [hu,h1,h3]
    ring
  · intro x z y t hx hz hy ht
    simpa only [U,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add] using
      odd_relation (W := W) x z y t _ _ _ _ hx hz hy ht

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma odd_multiples (P : W.toAffine.Point) (n : ℕ) (hn : 0 < n)
    (h : ∀ i : ℕ, 0 < i → i ≤ 2*n+1 → i • P ≠ 0) :
    let x := (n • P).xRep 0
    let z := ((n+1) • P).xRep 0
    (((2*n+1) • P).xRep 0 + P.xRep 0) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  have h₁ : n • P + (n+1) • P = (2*n+1) • P := by
    rw [← add_smul,show n+(n+1) = 2*n+1 by omega]
  have h₂ : n • P - (n+1) • P = -P := by rw [succ_nsmul]; abel
  have r := both_identity (n • P) ((n+1) • P)
    (h _ hn (by omega)) (h _ (by omega) (by omega))
    (by rw [h₁]; exact h _ (by omega) le_rfl)
    (by rw [h₂,neg_ne_zero]; simpa using h 1 (by decide) (by omega))
  rw [h₁,h₂,Point.xRep_neg] at r
  exact r

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- Multiplication on reciprocal coordinates, with slack in the degree bound.
The normalization at zero certifies that different positive multiples
are distinguished identically in characteristic zero. -/
lemma polys_for_multiples (W : WeierstrassCurve K) (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : K[X], A.natDegree ≤ 3*n^2-2 ∧ B.natDegree ≤ 3*n^2-2 ∧
      A.eval 0 ≠ 0 ∧ B.eval 0 = (n : K)^2 * A.eval 0 ∧
      ∀ (P : W.toAffine.Point), (∀ i : ℕ, 0 < i → i ≤ n → i • P ≠ 0) →
        ∀ t : K, t ≠ 0 → t⁻¹ = P.xRep 0 →
          A.eval t = t*(n • P).xRep 0*B.eval t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨1,1,by simp,by simp,by simp,by simp,?_⟩
      intro P _ t ht he
      rw [one_smul,← he,mul_inv_cancel₀ ht,one_mul]
    rcases (show ∃ k : ℕ, 1 ≤ k ∧ (n = 2*k ∨ n = 2*k+1) from ⟨n/2,by omega,by omega⟩)
      with ⟨k,hk,he⟩
    obtain ⟨A,B,ha,hb,ha0,hb0,hr⟩ := ih k (by omega) hk
    rcases he with rfl | rfl
    · obtain ⟨U,V,hu,hv,hu0,hv0,huv⟩ := even_polys W A B _ ha hb k ha0 hb0
      have hd : 4*(3*k^2-2)+4 ≤ 3*(2*k)^2-2 := by
        rw [mul_pow]
        have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
        omega
      refine ⟨U,V,hu.trans hd,hv.trans hd,hu0,hv0,?_⟩
      intro P h t ht he
      have h' := h k hk (by omega)
      rw [mul_smul,two_smul]
      exact huv _ _ _ (hr P (fun i hi hil => h i hi (by omega)) t ht he)
        (double_identity _ h' (by simpa only [mul_smul,two_smul] using h (2*k) (by omega) le_rfl))
    · obtain ⟨D,F,hd,hf,hd0,hf0,hr'⟩ := ih (k+1) (by omega) (by omega)
      obtain ⟨U,V,hu,hv,hu0,hv0,huv⟩ := odd_polys W A B D F _ _ ha hb hd hf k ha0 hb0 hd0 hf0
      have hbnd : 2*(3*k^2-2)+2*(3*(k+1)^2-2)+3 ≤ 3*(2*k+1)^2-2 := by
        rw [add_sq,add_sq,mul_pow]
        have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
        omega
      refine ⟨U,V,hu.trans hbnd,hv.trans hbnd,hu0,hv0,?_⟩
      intro P h t ht he
      exact huv _ _ _ _ (hr P (fun i hi hil => h i hi (by omega)) t ht he)
        (hr' P (fun i hi hil => h i hi (by omega)) t ht he)
        (by rw [he]; exact odd_multiples P k hk h) ht

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- A polynomial of degree less than 3p²/2 vanishes at all reciprocal
nonzero x-coordinates of nonzero p-torsion, for odd prime p. -/
lemma collision_poly [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ f : K[X], f ≠ 0 ∧ 2*f.natDegree+5 ≤ 3*p^2 ∧
      ∀ P : W.toAffine.Point, P ≠ 0 → p • P = 0 → P.xRep 0 ≠ 0 →
        f.eval (P.xRep 0)⁻¹ = 0 := by
  obtain ⟨n,rfl⟩ := hp.odd_of_ne_two (by omega)
  have hn : 1 ≤ n := by omega
  obtain ⟨A,B,ha,hb,ha0,hb0,hr⟩ := polys_for_multiples W n hn
  obtain ⟨D,F,hd,hf,hd0,hf0,hs⟩ := polys_for_multiples W (n+1) (by omega)
  refine ⟨A*F-D*B,?_,?_,?_⟩
  · intro he
    have hh := congrArg (eval 0) he
    have h0 : ((2:K)*n+1)*A.eval 0*D.eval 0 = 0 := by
      simp only [eval_sub,eval_mul,hb0,hf0,eval_zero,Nat.cast_add,Nat.cast_one] at hh
      linear_combination hh
    have hne : (2:K)*n+1 ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hne ha0) hd0 h0
  · have hle : (A*F-D*B).natDegree ≤ (3*n^2-2)+(3*(n+1)^2-2) :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le ha hf)
        (by rw [add_comm]; exact natDegree_mul_le_of_le hd hb))
    rw [add_sq, mul_pow]
    rw [add_sq] at hle
    have : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    omega
  · intro P hP hpP hx
    have : Fact (2*n+1).Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime hpP hP
    have hl (i : ℕ) (hi : 0 < i) (hi' : i ≤ n+1) : i • P ≠ 0 := by
      rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
      exact Nat.not_dvd_of_pos_of_lt hi (by omega)
    have he : (n+1) • P = -(n • P) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← add_smul,show n+1+n = 2*n+1 by omega,hpP]
    rw [eval_sub,eval_mul,eval_mul,
      hr P (fun i hi hi' => hl i hi (by omega)) _ (inv_ne_zero hx) (inv_inv _),
      hs P hl _ (inv_ne_zero hx) (inv_inv _),he,Point.xRep_neg]
    ring

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

omit [Field K] in
omit [Field K] in
lemma signed_fibers {A : Type} [AddCommGroup A] (S : Set K) (hs : S.Finite)
    (g : A → K) (hg : ∀ x, x ≠ 0 → g x ∈ S)
    (hinj : ∀ x y, x ≠ 0 → y ≠ 0 → g x = g y → x = y ∨ x = -y) :
    Finite A ∧ Nat.card A ≤ 2*S.ncard + 1 := by
  let := hs.fintype
  let : LinearOrder A := IsWellOrder.linearOrder WellOrderingRel
  let f : A → Option (Bool × S) :=
    fun a => if h : a = 0 then none else some (decide (a ≤ -a),⟨g a,hg a h⟩)
  have hi : Function.Injective f := by
    intro x y h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp [f,hx,hy] at h
    by_cases hy : y = 0
    · simp [f,hx,hy] at h
    simp only [f,dif_neg hx,dif_neg hy,Option.some.injEq,Prod.mk.injEq] at h
    rcases hinj x y hx hy (congrArg Subtype.val h.2) with he | he
    · exact he
    subst x
    have h' : -y ≤ y ↔ y ≤ -y := by simpa using h.1
    rcases le_total y (-y) with ha | ha
    · exact le_antisymm (h'.mpr ha) ha
    · exact le_antisymm ha (h'.mp ha)
  refine ⟨Finite.of_injective _ hi,?_⟩
  have h := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option, Fintype.card_prod,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  exact h

lemma opposite_of_x {P Q : W.toAffine.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some a b ha => exact Point.X_eq_iff.mp h

lemma no_third_direction [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T < p^3 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  obtain ⟨f,hf,hd,hr⟩ := collision_poly W p hp hp2
  have h : ∀ P : T, P ≠ 0 → (P.val.xRep 0)⁻¹ ∈ insert 0 (f.rootSet K) := by
    intro P hP
    by_cases hx : P.val.xRep 0 = 0
    · simp [hx]
    refine Set.mem_insert_of_mem _ ((mem_rootSet_of_ne hf).mpr ?_)
    simpa using hr P.val (fun hz => hP (Subtype.ext hz))
      (AddSubgroup.torsionBy.nsmul_iff.mp P.property) hx
  obtain ⟨hfi,hc⟩ := signed_fibers _ ((f.rootSet_finite K).insert 0)
    (fun P : T => (P.val.xRep 0)⁻¹) h (by
      intro P Q hP hQ he
      exact (opposite_of_x (fun hz => hP (Subtype.ext hz)) (fun hz => hQ (Subtype.ext hz))
        (inv_injective he)).imp Subtype.ext (fun e => Subtype.ext e))
  refine ⟨hfi,?_⟩
  have hi := Set.ncard_insert_le (0 : K) (f.rootSet K)
  have hj := f.ncard_rootSet_le K
  have ht : 3*p^2 ≤ p^3 := by simpa only [pow_succ' p 2] using Nat.mul_le_mul_right (p^2) (show 3 ≤ p by omega)
  change Nat.card T < _
  omega

end

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma plane_coords (hc : Nat.card V = p^2)
    (hi : LinearIndependent (ZMod p) ![v,w]) (x : V) :
    ∃ a b : ZMod p, a • v + b • w = x := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  let f : ZMod p × ZMod p → V := fun z => z.1 • v + z.2 • w
  have h : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩ (he : a • v + b • w = c • v + d • w)
      have h := LinearIndependent.pair_iff.mp hi (a-c) (b-d) (by
        rw [sub_smul, sub_smul]
        calc
          _ = a • v + b • w - (c • v + d • w) := by abel
          _ = 0 := sub_eq_zero.mpr he)
      exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
    · rw [Nat.card_prod, Nat.card_zmod, hc, sq]
  obtain ⟨⟨a,b⟩,ha⟩ := h.surjective x
  exact ⟨a,b,ha⟩

lemma plane_ext (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,w])
    {f g : V ≃ₗ[ZMod p] V} (h : f v = g v) (k : f w = g w) : f = g := by
  ext x
  obtain ⟨a,b,rfl⟩ := plane_coords hc hi x
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, k]

lemma fixed_axis (hc : Nat.card V = p^2)
    (f : V ≃ₗ[ZMod p] V) (hf : orderOf f = p) : ∃ x : V, x ≠ 0 ∧ f x = x := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  have h : IsPGroup p (Subgroup.zpowers f) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hf, pow_one])
  obtain ⟨x,hx,h0⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point V
    (by rw [hc,sq]; exact dvd_mul_right _ _) (a := 0)
    (fun g => show (g.val : V ≃ₗ[ZMod p] V) 0 = 0 from map_zero _)
  exact ⟨x,Ne.symm h0,hx ⟨f,Subgroup.mem_zpowers f⟩⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- Powers of an element of order p fixing v give every shear along v. -/
lemma all_shears (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,w])
    (f : V ≃ₗ[ZMod p] V) (hf : orderOf f = p) (hv : f v = v) (c : ZMod p) :
    ∃ n : ℕ, (f ^ n) v = v ∧ (f ^ n) w = w + c • v := by
  obtain ⟨a,b,he⟩ := plane_coords hc hi (f w)
  have hpow (n : ℕ) : ∃ t : ZMod p, (f ^ n) w = t • v + b ^ n • w := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t + b^n * a, ?_⟩
      rw [pow_succ', LinearEquiv.mul_apply, ht, map_add, map_smul, map_smul, hv, ← he,
        smul_add, smul_smul, smul_smul, add_smul, pow_succ, add_assoc]
  obtain ⟨t, ht⟩ := hpow p
  have hfp : f ^ p = 1 := by simpa only [hf] using pow_orderOf_eq_one f
  rw [hfp, ZMod.pow_card] at ht
  have hb : b = 1 := by
    have r := LinearIndependent.pair_iff.mp hi t (b - 1) (by
      rw [sub_smul, one_smul, ← add_sub_assoc]
      exact sub_eq_zero.mpr ht.symm)
    exact sub_eq_zero.mp r.2
  rw [hb, one_smul, add_comm] at he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    have r : f = 1 := plane_ext hc hi hv he.symm
    rw [r,orderOf_one] at hf
    exact hp.out.ne_one hf.symm
  have h (n : ℕ) : (f ^ n) v = v ∧ (f ^ n) w = w + ((n : ZMod p)*a) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih.1, hv, ih.2,
        map_add, map_smul, hv, ← he, Nat.cast_succ, add_mul, one_mul, add_smul]
      exact ⟨rfl, by abel⟩
  refine ⟨(c/a).val, ?_⟩
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha] using h (c/a).val

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma finite_linear_aut [Finite V] : Finite (V ≃ₗ[ZMod p] V) :=
  Finite.of_injective (fun f : V ≃ₗ[ZMod p] V => (f : V → V))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

lemma shear_pair (hc : Nat.card V = p^2) (G : Subgroup (V ≃ₗ[ZMod p] V))
    (hd : p ∣ Nat.card G) (hl : ∀ x : V, x ≠ 0 → ∃ g ∈ G, ∀ t : ZMod p, t • x ≠ g x) :
    ∃ v w : V, LinearIndependent (ZMod p) ![v,w] ∧
      (∀ c : ZMod p, ∃ g ∈ G, g v = v ∧ g w = w + c • v) ∧
      (∀ c : ZMod p, ∃ g ∈ G, g w = w ∧ g v = v + c • w) := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  have := finite_linear_aut (p := p) (V := V)
  obtain ⟨f,hf'⟩ := exists_prime_orderOf_dvd_card' p hd
  have hf := (Subgroup.orderOf_coe f).trans hf'
  obtain ⟨v,hv,hfix⟩ := fixed_axis hc f.val hf
  obtain ⟨g,hg,hg'⟩ := hl v hv
  have hi := (LinearIndependent.pair_iff' hv).mpr hg'
  refine ⟨v,g v,hi,?_,?_⟩
  · intro c
    obtain ⟨n,h,k⟩ := all_shears hc hi _ hf hfix c
    exact ⟨_,G.pow_mem f.property n,h,k⟩
  · intro c
    have hj : LinearIndependent (ZMod p) ![g v,v] :=
      linearIndependent_fin2.mpr ⟨hv,hg'⟩
    have ho : orderOf (g * f.val * g⁻¹) = p := ((MulAut.conj g).orderOf_eq f.val).trans hf
    have hx : (g * f.val * g⁻¹) (g v) = g v := by
      change g (f.val (g.symm (g v))) = g v
      rw [LinearEquiv.symm_apply_apply, hfix]
    obtain ⟨n,h,k⟩ := all_shears hc hj _ ho hx c
    exact ⟨_,G.pow_mem (G.mul_mem (G.mul_mem hg f.property) (G.inv_mem hg)) n,h,k⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- On the right, the two families of elementary matrices suffice to
prescribe the first vector of a moving frame. -/
lemma move_first (R : V → V → Prop)
    (h₁ : ∀ x y, R x y → ∀ c : ZMod p, R (x + c • y) y)
    (h₂ : ∀ x y, R x y → ∀ c : ZMod p, R x (y + c • x))
    (h : R v w) (a b : ZMod p) (hne : a • v + b • w ≠ 0) :
    ∃ y, R (a • v + b • w) y := by
  by_cases hb : b = 0
  · subst b
    rw [zero_smul,add_zero] at hne ⊢
    have ha : a ≠ 0 := by intro hz; simp [hz] at hne
    have h' := h₁ _ _ (h₂ _ _ (h₁ _ _ h 1) (a⁻¹-1)) (-a)
    have he : v + (1 : ZMod p) • w + (-a) • (w + (a⁻¹-1) • (v + (1 : ZMod p) • w)) = a • v := by
      rw [smul_add, smul_smul, mul_sub, neg_mul, mul_inv_cancel₀ ha, mul_one]
      module
    rw [he] at h'
    exact ⟨_,h'⟩
  · have h' := h₁ _ _ (h₂ _ _ h ((a-1)/b)) b
    have he : v + b • (w + ((a-1)/b) • v) = a • v + b • w := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hb, sub_smul, one_smul]
      abel
    rw [he] at h'
    exact ⟨_,h'⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma pair_map (hi : LinearIndependent (ZMod p) ![v,w]) (f : V ≃ₗ[ZMod p] V) :
    LinearIndependent (ZMod p) ![f v,f w] := by
  refine LinearIndependent.pair_iff.mpr fun a b h => LinearIndependent.pair_iff.mp hi a b ?_
  apply f.injective
  rw [map_add, map_smul, map_smul, h, map_zero]

/-- A pairing whose fibers at nonzero vectors are affine lines plays
the role of the determinant. -/
lemma full_plane (hc : Nat.card V = p^2) (G : Subgroup (V ≃ₗ[ZMod p] V))
    (hd : p ∣ Nat.card G) (hl : ∀ x : V, x ≠ 0 → ∃ g ∈ G, ∀ t : ZMod p, t • x ≠ g x)
    {K : Type} (e : V → V → K)
    (h₁ : ∀ x y (c : ZMod p), e (x + c • y) y = e x y)
    (h₂ : ∀ x y (c : ZMod p), e x (y + c • x) = e x y)
    (h₃ : ∀ x y z, x ≠ 0 → e x y = e x z → ∃ t : ZMod p, y = z + t • x)
    (hs : ∀ x y u z, LinearIndependent (ZMod p) ![x,y] → LinearIndependent (ZMod p) ![u,z] →
      ∃ g ∈ G, e (g x) (g y) = e u z)
    (f : V ≃ₗ[ZMod p] V) : f ∈ G := by
  obtain ⟨v,w,hi,hv,hw⟩ := shear_pair hc G hd hl
  obtain ⟨g,hg,he⟩ := hs _ _ _ _ hi (pair_map hi f)
  let R : V → V → Prop := fun x y => (∃ k ∈ G, k v = x ∧ k w = y) ∧ e x y = e (f v) (f w)
  have ra : ∀ x y, R x y → ∀ c : ZMod p, R (x + c • y) y := by
    rintro _ _ ⟨⟨k,hk,rfl,rfl⟩,he'⟩ c
    obtain ⟨u,hu,huw,huv⟩ := hw c
    refine ⟨⟨k*u,G.mul_mem hk hu,?_,?_⟩,(h₁ _ _ c).trans he'⟩
    · rw [LinearEquiv.mul_apply, huv, map_add, map_smul]
    · rw [LinearEquiv.mul_apply, huw]
  have rb : ∀ x y, R x y → ∀ c : ZMod p, R x (y + c • x) := by
    rintro _ _ ⟨⟨k,hk,rfl,rfl⟩,he'⟩ c
    obtain ⟨u,hu,huv,huw⟩ := hv c
    refine ⟨⟨k*u,G.mul_mem hk hu,?_,?_⟩,(h₂ _ _ c).trans he'⟩
    · rw [LinearEquiv.mul_apply, huv]
    · rw [LinearEquiv.mul_apply, huw, map_add, map_smul]
  have hf : f v ≠ 0 := (f.map_eq_zero_iff).not.mpr (hi.ne_zero 0)
  obtain ⟨a,b,hab⟩ := plane_coords hc (pair_map hi g) (f v)
  have h := move_first R ra rb (v := g v) (w := g w) ⟨⟨g,hg,rfl,rfl⟩,he⟩ a b
    (by rwa [hab])
  rw [hab] at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨t,ht⟩ := h₃ _ _ _ hf hy.2.symm
  obtain ⟨k,hk,hkv,hkw⟩ := (rb _ _ hy t).1
  exact plane_ext hc hi hkv (hkw.trans ht.symm) ▸ hk

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- Nontrivial alternating pairings in dimension two detect every basis.
No choice of generator of the group of roots of unity is required. -/
lemma alt_facts (hc : Nat.card V = p^2) (e : V → V → (AlgebraicClosure ℚ))
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z)
    (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1) :
    (∀ x y (c : ZMod p), e (x + c • y) y = e x y) ∧
    (∀ x y (c : ZMod p), e x (y + c • x) = e x y) ∧
    (∀ x y z, x ≠ 0 → e x y = e x z → ∃ t : ZMod p, y = z + t • x) ∧
    (∀ x y, LinearIndependent (ZMod p) ![x,y] → IsPrimitiveRoot (e x y) p) := by
  have alt (x y : V) : e x y * e y x = 1 := by
    have h := ha (x+y)
    rw [h₁, h₂, h₂, ha, ha, one_mul, mul_one] at h
    exact h
  have hne (x y : V) := left_ne_zero_of_mul_eq_one (alt x y)
  have zero₁ (x : V) : e 0 x = 1 := by
    apply mul_left_cancel₀ (hne x x)
    rw [← h₁,add_zero,mul_one]
  have zero₂ (x : V) : e x 0 = 1 := by
    apply mul_left_cancel₀ (hne x x)
    rw [← h₂,add_zero,mul_one]
  have nat₁ (x y : V) (n : ℕ) : e (n • x) y = e x y ^ n := by
    induction n with
    | zero => rw [zero_smul,zero₁,pow_zero]
    | succ n ih => rw [succ_nsmul,h₁,ih,pow_succ]
  have nat₂ (x y : V) (n : ℕ) : e x (n • y) = e x y ^ n := by
    induction n with
    | zero => rw [zero_smul,zero₂,pow_zero]
    | succ n ih => rw [succ_nsmul,h₂,ih,pow_succ]
  have sm₁ (x y : V) (c : ZMod p) : e (c • x) y = e x y ^ c.val := by
    rw [← nat₁, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have sm₂ (x y : V) (c : ZMod p) : e x (c • y) = e x y ^ c.val := by
    rw [← nat₂, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have det (x y : V) (hi : LinearIndependent (ZMod p) ![x,y]) : e x y ≠ 1 := by
    intro he
    have hy := alt x y
    rw [he,one_mul] at hy
    obtain ⟨u,z,hu⟩ := hn
    obtain ⟨a,b,rfl⟩ := plane_coords hc hi u
    obtain ⟨c,d,rfl⟩ := plane_coords hc hi z
    exact hu (by simp only [h₁,h₂,sm₁,sm₂,ha,he,hy,one_pow,one_mul])
  refine ⟨fun x y c => ?_,fun x y c => ?_,?_,?_⟩
  · rw [h₁,sm₁,ha,one_pow,mul_one]
  · rw [h₂,sm₂,ha,one_pow,mul_one]
  · intro x y z hx he
    by_contra! h
    have hi := (LinearIndependent.pair_iff' hx (y := y-z)).mpr (fun c hc' =>
      h c (by rw [hc']; abel))
    apply det x _ hi
    apply mul_right_cancel₀ (hne x z)
    rw [← h₂, sub_add_cancel, one_mul, he]
  · intro x y hi
    apply IsPrimitiveRoot.iff_orderOf.mpr
    refine orderOf_eq_prime ?_ (det x y hi)
    rw [← nat₁, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,zero_smul,zero₁]

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma alg_rat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.isAlgebraic ℚ using 1
  rfl
  exact Subsingleton.elim _ _

lemma orbit_poly (x : (AlgebraicClosure ℚ)) :
    MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x = (minpoly ℚ x).rootSet (AlgebraicClosure ℚ) := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  ext y
  rw [← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x),
    IsConjRoot.comm, isConjRoot_iff_exists_algEquiv]
  rfl

lemma orbit_size (x : (AlgebraicClosure ℚ)) :
    (MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x).ncard = (minpoly ℚ x).natDegree := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  classical
  rw [orbit_poly, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree
    (Algebra.IsSeparable.isSeparable ℚ x) (IsAlgClosed.splits _)

lemma degree_dvd_image {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (x : (AlgebraicClosure ℚ)) (hx : ∀ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ρ σ = 1 → σ x = x) :
    (minpoly ℚ x).natDegree ∣ Nat.card ρ.range := by
  rw [← orbit_size, ← MulAction.index_stabilizer, ← Subgroup.index_ker]
  exact Subgroup.index_dvd_of_le (fun σ hσ => hx σ hσ)

lemma primitive_move {x y : (AlgebraicClosure ℚ)} (hx : IsPrimitiveRoot x p) (hy : IsPrimitiveRoot y p) :
    ∃ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), σ x = y := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  apply isConjRoot_iff_exists_algEquiv.mp
  exact (hy.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat
    hp.out.pos)).symm.trans (hx.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos))

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- If the line is invariant, its nonzero points occur in opposite
pairs with the same coordinate, bounding every coordinate degree. -/
lemma line_degree (hp2 : 2 < p) (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V)) (X : V → (AlgebraicClosure ℚ))
    (hs : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x, σ (X x) = X (ρ σ x)) (hn : ∀ x, X (-x) = X x)
    (hv : v ≠ 0) (hl : ∀ g ∈ ρ.range, ∃ t : ZMod p, t • v = g v) :
    2 * (minpoly ℚ (X v)).natDegree ≤ p-1 := by
  have h : ∀ y : MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (X v), ∃ t : (ZMod p)ˣ, X ((t : ZMod p) • v) = y.val := by
    intro y
    obtain ⟨σ,he⟩ := MulAction.mem_orbit_iff.mp y.property
    obtain ⟨t,ht⟩ := hl _ (MonoidHom.mem_range.mpr ⟨σ,rfl⟩)
    have ht0 : t ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at ht
      exact hv ((ρ σ).map_eq_zero_iff.mp ht.symm)
    exact ⟨Units.mk0 t ht0, (congrArg X ht).trans ((hs σ v).symm.trans he)⟩
  choose t ht using h
  let f : Bool × MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (X v) → (ZMod p)ˣ :=
    fun z => if z.1 then -t z.2 else t z.2
  have hf (b : Bool) (y : MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (X v)) :
      X ((f (b,y) : ZMod p) • v) = y.val := by
    cases b <;> simp [f,neg_smul,hn,ht]
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hinj : Function.Injective f := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have he' : y = z := Subtype.ext (by rw [← hf b y,← hf c z,he])
    subst z
    have ht' : -t y ≠ t y := by
      intro hh
      have h0 : -(t y : ZMod p) = (t y : ZMod p) := congrArg Units.val hh
      apply (mul_ne_zero h2 (t y).ne_zero)
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact h0
    cases b <;> cases c <;> simp_all only [f, Bool.false_eq_true, ↓reduceIte, Ne.symm ht']
  have hb := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod,Nat.card_units,Nat.card_zmod,Nat.card_coe_set_eq,orbit_size,
    Nat.card_eq_fintype_card,Fintype.card_bool] at hb
  exact hb

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- A criterion wholly in terms of the degrees of algebraic numbers,
once the basic geometry supplies the pairing and the point count. -/
lemma full_of_size (hp2 : 2 < p) (hc : Nat.card V = p^2)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V))
    (e : V → V → (AlgebraicClosure ℚ)) (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z)
    (he : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x y, σ (e x y) = e (ρ σ x) (ρ σ y))
    (X : V → (AlgebraicClosure ℚ))
    (hs : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x, σ (X x) = X (ρ σ x)) (hneg : ∀ x, X (-x) = X x)
    (hl : ∀ x, x ≠ 0 → p ≤ 2 * (minpoly ℚ (X x)).natDegree)
    (hcard : p ∣ Nat.card ρ.range) :
    Function.Surjective ρ := by
  have hir : ∀ x : V, x ≠ 0 → ∃ g ∈ ρ.range, ∀ t : ZMod p, t • x ≠ g x := by
    intro u hu
    by_contra! h
    have hle := line_degree hp2 ρ X hs hneg hu h
    have hge := hl u hu
    omega
  obtain ⟨a,b,c,d⟩ := alt_facts hc e h₁ h₂ ha hn
  intro f
  apply MonoidHom.mem_range.mp
  refine full_plane hc _ hcard hir e a b c ?_ f
  intro u z i j huz hij
  obtain ⟨σ,hσ⟩ := primitive_move (d _ _ huz) (d _ _ hij)
  exact ⟨ρ σ,⟨σ,rfl⟩,(he σ u z).symm.trans hσ⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma torsion_action (E : WeierstrassCurve ℚ) (n : ℕ) :
    letI : Module (ZMod n) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ((AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) ≃ₗ[ZMod n] (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)), ∀ σ P,
      (ρ σ P).val = Point.map (W' := E) σ.toAlgHom P.val := by
  let : Module (ZMod n) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
  let F (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) →+ (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) :=
    { toFun := fun x => ⟨Point.map (W' := E) σ.toAlgHom x.val,
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero (Point.map (W' := E) σ.toAlgHom))
      map_add' := fun x y => Subtype.ext (map_add (Point.map (W' := E) σ.toAlgHom) x.val y.val) }
  have one (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F 1 x = x := by
    apply Subtype.ext
    change Point.map (W' := E) (1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)).toAlgHom x.val = x.val
    cases x.val with
    | zero => rfl
    | some a b h => rfl
  have mul (σ τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F (σ*τ) x = F σ (F τ x) := by
    apply Subtype.ext
    exact (Point.map_map (W' := E) τ.toAlgHom σ.toAlgHom x.val).symm
  have inv (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F σ⁻¹ (F σ x) = x := by rw [← mul, inv_mul_cancel, one]
  have inv' (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F σ (F σ⁻¹ x) = x := by rw [← mul, mul_inv_cancel, one]
  let A (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) ≃+ (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) :=
    { F σ with invFun := F σ⁻¹, left_inv := inv σ, right_inv := inv' σ }
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ((AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) ≃ₗ[ZMod n] (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) :=
    { toFun := fun σ => (A σ).toLinearEquiv (ZMod.map_smul (A σ))
      map_one' := LinearEquiv.ext one
      map_mul' := fun σ τ => LinearEquiv.ext (mul σ τ) }
  exact ⟨ρ,fun _ _ => rfl⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open scoped Classical

lemma rank_le_two [Finite V] (h : Nat.card V < p^3) :
    Module.finrank (ZMod p) V ≤ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    pow_lt_pow_iff_right₀ hp.out.one_lt] at h
  omega

lemma points_le_sq {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (hp2 : 2 < p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T ≤ p^2 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  obtain ⟨hf,hc⟩ := no_third_direction W p hp.out hp2
  refine ⟨hf,?_⟩
  have h := rank_le_two (p := p) (V := T) hc
  change Nat.card T ≤ _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos h

lemma card_from_pairing [Finite V] (hc : Nat.card V ≤ p^2) (e : V → V → (AlgebraicClosure ℚ))
    (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z) :
    Nat.card V = p^2 := by
  obtain ⟨x,y,hxy⟩ := hn
  have he (z : V) : e 0 z = 1 ∧ e z 0 = 1 := by
    constructor
    · have h := h₁ z 0 z
      simpa [ha] using h.symm
    · have h := h₂ z z 0
      simpa [ha] using h.symm
  have hx : x ≠ 0 := fun hz => hxy (hz.symm ▸ (he y).1)
  have hi : LinearIndependent (ZMod p) ![x,y] := by
    apply (LinearIndependent.pair_iff' hx).mpr
    intro a h
    apply hxy
    rw [← h,← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    induction a.val with
    | zero => rw [zero_smul,(he x).2]
    | succ n ih => rw [succ_nsmul,h₂,ha,ih,mul_one]
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  refine le_antisymm hc ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos h

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma xrep_galois (E : WeierstrassCurve ℚ) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :
    σ (P.xRep 0) = (Point.map (W' := E) σ.toAlgHom P).xRep 0 := by
  cases P with
  | zero => exact map_one σ
  | some x y h => rfl

end

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- Normalize the x line to depend only on j. -/
lemma cubic_identity (W : WeierstrassCurve K) (x s : K) :
    (s*(12*x+W.b₂))^3 - 3*(s^2*W.c₄)*(s*(12*x+W.b₂)) - 2*(s^3*W.c₆) =
      432*s^3*(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) := by
  rw [WeierstrassCurve.c₄,WeierstrassCurve.c₆]
  ring

lemma double_normal (s r x y : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r)
    (he : y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈) :
    let a := s*(12*x+W.b₂)
    let b := s*(12*y+W.b₂)
    4*(a^3-3*r*a-2*r)*(b+2*a) = 9*(a^2-r)^2 := by
  dsimp only
  have h := cubic_identity W x s
  rw [h4,h6] at h
  rw [h,← h4,WeierstrassCurve.c₄]
  linear_combination 20736*s^4*he - 5184*s^4*W.b_relation

lemma both_normal (s r x z y w : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r)
    (he : (y+w) * (x-z)^2 = 2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) :
    let a := s*(12*x+W.b₂)
    let b := s*(12*z+W.b₂)
    let c := s*(12*y+W.b₂)
    let d := s*(12*w+W.b₂)
    (c+d)*(a-b)^2 = 2*a*b*(a+b)-6*r*(a+b)-8*r := by
  dsimp only
  have h : s^3 * W.c₆ = s^2*W.c₄ := h6.trans h4.symm
  rw [← h4,← h]
  rw [WeierstrassCurve.c₆]
  rw [WeierstrassCurve.c₄,WeierstrassCurve.c₆] at h
  linear_combination 1728*s^3*he + 6*(s*(12*x+W.b₂)+s*(12*z+W.b₂))*h

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma j_scale [W.IsElliptic] (h0 : W.j ≠ 0) (h1 : W.j ≠ 1728) :
    let s := W.c₄/W.c₆
    let r := W.j/(W.j-1728)
    s ≠ 0 ∧ s^2*W.c₄ = r ∧ s^3*W.c₆ = r := by
  have h4 := mt W.j_eq_zero h0
  have hd : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  have he : W.j * W.Δ = W.c₄^3 := by
    rw [j, mul_comm _ W.Δ,← mul_assoc, ← W.coe_Δ',Units.mul_inv,one_mul]
  have hf : (W.j-1728)*W.Δ = W.c₆^2 := by
    rw [sub_mul,he,W.c_relation]
    ring
  have h6 : W.c₆ ≠ 0 := by
    intro h
    exact mul_ne_zero (sub_ne_zero.mpr h1) hd (by rw [hf,h]; ring)
  have he' : W.j/(W.j-1728) = W.c₄^3 / W.c₆^2 := by
    rw [← he,← hf,mul_div_mul_right _ _ hd]
  dsimp only
  rw [he']
  exact ⟨div_ne_zero h4 h6, by field_simp, by field_simp⟩

lemma normalized_nonzero [CharZero K] (s r x y : K)
    (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (h : W.toAffine.Nonsingular x y) :
    let a := s*(12*x+W.b₂)
    a^3-3*r*a-2*r ≠ 0 ↔ y ≠ W.toAffine.negY x y := by
  have hc := cubic_identity W x s
  rw [h4,h6] at hc
  have he : 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ = (y-W.toAffine.negY x y)^2 := by
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
    linear_combination -4 * (equation_iff _ _).mp h.1
  dsimp only
  rw [hc,he]
  simp [hs, sub_eq_zero]

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma norm_double [CharZero K] (s r : K)
    (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (P : W.toAffine.Point) (hp : P ≠ 0) :
    let v := fun Q : W.toAffine.Point => s*(12*Q.xRep 0+W.b₂)
    ((v P)^3-3*r*v P-2*r ≠ 0 ↔ P + P ≠ 0) ∧
    (P + P ≠ 0 → 4*((v P)^3-3*r*v P-2*r)*(v (P+P)+2*v P) = 9*((v P)^2-r)^2) := by
  refine ⟨?_,fun h => double_normal _ _ _ _ h4 h6 (double_identity P hp h)⟩
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    refine (normalized_nonzero _ _ _ _ h4 h6 hs h).trans ?_
    rw [ne_eq,ne_eq,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq]
    simp

lemma norm_same [CharZero K] {s : K} (hs : s ≠ 0)
    {P Q : W.toAffine.Point} (hp : P ≠ 0) (hq : Q ≠ 0) :
    s*(12*P.xRep 0+W.b₂) = s*(12*Q.xRep 0+W.b₂) ↔ P = Q ∨ P = -Q := by
  rw [mul_right_inj' hs,add_left_inj,mul_right_inj' (by norm_num : (12 : K) ≠ 0)]
  refine ⟨opposite_of_x hp hq,?_⟩
  rintro (rfl|rfl)
  · rfl
  · rw [Point.xRep_neg]

lemma norm_realize [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {s : K} (hs : s ≠ 0) (a : K) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ s*(12*P.xRep 0+W.b₂) = a := by
  let x := (a/s-W.b₂)/12
  let l := W.a₁*x+W.a₃
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (l^2+4*(x^3+W.a₂*x^2+W.a₄*x+W.a₆)) (n := 2) (by decide)
  have h : W.toAffine.Nonsingular x ((y-l)/2) := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    unfold l at *
    linear_combination hy / 4
  refine ⟨Point.some _ _ h,Point.some_ne_zero h,?_⟩
  change s*(12*x+W.b₂) = a
  dsimp only [x]
  field_simp
  ring

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma norm_next (s r : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r)
    (P : W.toAffine.Point) (hp : P ≠ 0) (i : ℕ) (hi : 2 ≤ i)
    (h : i • P ≠ 0) (h' : (i+1) • P ≠ 0) (h'' : (i-1) • P ≠ 0) :
    let u := fun n : ℕ => s*(12*(n • P).xRep 0+W.b₂)
    (u (i+1) + u (i-1)) * (u i - u 1)^2 =
      2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r := by
  have he : i • P - P = (i-1) • P := by
    apply sub_eq_iff_eq_add.mpr; rw [← succ_nsmul, show (i-1)+1 = i by omega]
  rw [succ_nsmul] at h'
  have k := both_normal _ _ _ _ _ _ h4 h6
    (both_identity _ _ h hp h' (by rwa [he]))
  dsimp only at k ⊢
  rw [he] at k
  rw [one_smul,succ_nsmul]
  exact k

lemma seq_of_point [CharZero K] (s r : K) (h4 : s^2*W.c₄ = r)
    (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (hpr : (2*m+1).Prime)
    (P : W.toAffine.Point) (hp : P ≠ 0) (hk : (2*m+1) • P = 0) :
    let u := fun n : ℕ => s*(12*(n • P).xRep 0+W.b₂)
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  have : Fact (2*m+1).Prime := ⟨hpr⟩
  have ho := addOrderOf_eq_prime hk hp
  have hn (i : ℕ) (hi : 0 < i) (hi' : i ≤ m+1) : i • P ≠ 0 := by
    rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
    exact Nat.not_dvd_of_pos_of_lt hi (by omega)
  have hd : P+P ≠ 0 := by simpa only [two_smul] using hn 2 (by omega) (by omega)
  obtain ⟨h₁,h₂⟩ := norm_double s r h4 h6 hs P hp
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [one_smul]
    exact h₁.mpr hd
  · rw [one_smul,two_smul]
    exact h₂ hd
  · intro i hi hi'
    have ha := hn i (by omega) (by omega)
    have hb := hn (i+1) (by omega) (by omega)
    have hc := hn (i-1) (by omega) (by omega)
    refine ⟨?_,norm_next s r h4 h6 P hp i hi ha hb hc⟩
    rw [one_smul,ne_eq,norm_same hs ha hp]
    rintro (he|he)
    · exact hc (by
        apply add_right_cancel (b := P)
        rw [← succ_nsmul,show (i-1)+1 = i by omega,he,zero_add])
    · exact hb (by rw [succ_nsmul,he,neg_add_cancel])
  · apply (norm_same hs (hn _ (by omega) (by omega)) (hn _ (by omega) (by omega))).mpr
    right
    rw [eq_neg_iff_add_eq_zero,← add_smul,show m+1+m = 2*m+1 by omega,hk]

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma point_of_seq [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (s r : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (u : ℕ → K) (hu :
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2*m+1) • P = 0 ∧ s*(12*P.xRep 0+W.b₂) = u 1 := by
  obtain ⟨P,hP,hx⟩ := norm_realize (W := W) hs (u 1)
  obtain ⟨hzero,hdup,hstep,hcol⟩ := hu
  let v := fun i : ℕ => s*(12*(i • P).xRep 0+W.b₂)
  have hv : v 1 = u 1 := by simpa [v] using hx
  obtain ⟨h1,h2⟩ := norm_double s r h4 h6 hs P hP
  dsimp only at h1 h2
  rw [hx] at h1 h2
  have hd := h1.mp hzero
  have h (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ m+1) : n • P ≠ 0 ∧ v n = u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 1
      · subst n
        rw [one_smul]
        exact ⟨hP,hv⟩
      by_cases he' : n = 2
      · subst n
        simp only [v,two_smul]
        refine ⟨hd,add_right_cancel (b := 2*u 1) ?_⟩
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hzero) ((h2 hd).trans hdup.symm)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      obtain ⟨ha,hb⟩ := ih i (by omega) (by omega) (by omega)
      obtain ⟨hc,hf⟩ := ih (i-1) (by omega) (by omega) (by omega)
      obtain ⟨hne,hs'⟩ := hstep i (by omega) (by omega)
      have hg : (i+1) • P ≠ 0 := by
        rw [succ_nsmul, ne_eq, ← eq_neg_iff_add_eq_zero]
        intro hneg
        exact hne (hb.symm.trans (((norm_same hs ha hP).mpr (Or.inr hneg)).trans hx))
      have hr := norm_next s r h4 h6 P hP i (by omega) ha hg hc
      change (v (i+1) + v (i-1)) * (v i - v 1)^2 =
        2*v i*v 1*(v i+v 1) - 6*r*(v i+v 1) - 8*r at hr
      rw [hv,hb,hf] at hr
      refine ⟨hg,?_⟩
      exact add_right_cancel (mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hne))
        (hr.trans hs'.symm))
  obtain ⟨hb,hb'⟩ := h m (by omega) (by omega)
  obtain ⟨hc,hc'⟩ := h (m+1) (by omega) le_rfl
  refine ⟨P,hP,?_,hx⟩
  rcases (norm_same hs hc hb).mp (hc'.trans (hcol.trans hb'.symm)) with he|he
  · exact (hP (by simpa [succ_nsmul] using he)).elim
  · rw [show 2*m+1 = m+1+m by omega,add_smul,he,neg_add_cancel]

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma rational_normalization (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ cmJInvariants) :
    let W := E.baseChange (AlgebraicClosure ℚ)
    let r := algebraMap ℚ (AlgebraicClosure ℚ) E.j / (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)
    ∃ s : (AlgebraicClosure ℚ), s ≠ 0 ∧ s^2*W.c₄ = r ∧ s^3*W.c₆ = r ∧
      ∀ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), σ s = s ∧ σ W.b₂ = W.b₂ := by
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  have h0 : E.j ≠ 0 := fun h => hj (by rw [h]; simp [cmJInvariants])
  have h1 : E.j ≠ 1728 := fun h => hj (by rw [h]; simp [cmJInvariants])
  have he : W.j = algebraMap ℚ (AlgebraicClosure ℚ) E.j := E.map_j _
  have h0' : W.j ≠ 0 := by rw [he]; exact (map_ne_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr h0
  have h1' : W.j ≠ 1728 := by
    intro hz
    apply h1
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [← he,hz,map_ofNat]
  obtain ⟨hs,h4,h6⟩ := j_scale h0' h1'
  rw [he] at h4 h6
  refine ⟨_,hs,h4,h6,fun σ => ?_⟩
  have h₄ : W.c₄ = algebraMap ℚ (AlgebraicClosure ℚ) E.c₄ := E.map_c₄ _
  have h₆ : W.c₆ = algebraMap ℚ (AlgebraicClosure ℚ) E.c₆ := E.map_c₆ _
  have h₂ : W.b₂ = algebraMap ℚ (AlgebraicClosure ℚ) E.b₂ := E.map_b₂ _
  change σ (W.c₄ / W.c₆) = _ ∧ σ W.b₂ = W.b₂
  rw [h₄,h₆,h₂,map_div₀,σ.commutes,σ.commutes,σ.commutes]
  exact ⟨rfl,rfl⟩

lemma orbit_dvd_image {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G) (x : (AlgebraicClosure ℚ))
    (h : ∀ σ, ρ σ = 1 → σ x = x) (H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :
    (MulAction.orbit H x).ncard ∣ Nat.card ρ.range := by
  let f := ρ.comp H.subtype
  have h1 : f.ker ≤ MulAction.stabilizer H x := fun σ hσ => h σ.val hσ
  have h2 : f.range ≤ ρ.range := by
    rintro a ⟨σ,rfl⟩
    exact ⟨σ.val,rfl⟩
  rw [← MulAction.index_stabilizer]
  exact (Subgroup.index_dvd_of_le h1).trans (by rw [Subgroup.index_ker]; exact Subgroup.card_dvd_of_le h2)

lemma reduce_by_orbit
    (geometry :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime → 37 < p →
    ∃ e : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AlgebraicClosure ℚ),
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) P Q (P' Q' : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q')
    (small :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∀ u : ℕ → (AlgebraicClosure ℚ), valid u → 2*m+1 ≤ 2 * (minpoly ℚ (u 1)).natDegree)
    (exceptional :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∃ a : ℕ, j.den = a^(2*m+1)) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u : ℕ → (AlgebraicClosure ℚ), valid u ∧ ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      2*m+1 ∣ (MulAction.orbit H (-(u 1 + 1) / 12)).ncard)
    (ordinary :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∀ a : ℕ, j.den ≠ a^(2*m+1)) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u : ℕ → (AlgebraicClosure ℚ), valid u ∧ ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      2*m+1 ∣ (MulAction.orbit H (-(u 1 + 1) / 12)).ncard)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j ∉ cmJInvariants)
    (p : ℕ) (hp : p.Prime) (hp2 : 37 < p) :
    HasFullTorsionAction E p := by
  obtain ⟨m,rfl⟩ := hp.odd_of_ne_two (by omega)
  have hm : 2 ≤ m := by omega
  let p := 2*m+1
  have : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  let r := algebraMap ℚ (AlgebraicClosure ℚ) E.j / (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)
  obtain ⟨s,hs,h4,h6,hfix⟩ := rational_normalization E hj
  let X := fun P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) => s*(12*P.val.xRep 0+W.b₂)
  obtain ⟨ρ,hρ⟩ := torsion_action E p
  obtain ⟨e,ha,hn,h₁,h₂,he⟩ := geometry E p hp hp2
  obtain ⟨hfin,hbound⟩ := points_le_sq (p := p) W (by unfold p; omega)
  have hc := card_from_pairing (p := p) hbound e ha hn h₁ h₂
  have surj : Function.Surjective ρ := by
    refine full_of_size (by unfold p; omega) hc ρ e ha hn h₁ h₂
      (fun σ P Q => he σ P Q _ _ (hρ _ _) (hρ _ _)) X ?_ ?_ ?_ ?_
    · intro σ P
      dsimp only [X]
      rw [map_mul,map_add,map_mul,map_ofNat,(hfix σ).1,(hfix σ).2,
        xrep_galois E σ,hρ]
    · intro P
      dsimp only [X]
      rw [AddSubgroup.coe_neg,Point.xRep_neg]
    · intro P hP
      have h := seq_of_point s r h4 h6 hs m hm hp P.val
        (fun hz => hP (Subtype.ext hz)) (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
      have hl := small E.j hj m hp hp2 (fun i => s*(12*(i • P.val).xRep 0+W.b₂)) h
      rw [one_smul] at hl
      exact hl
    · have hh : ∃ u : ℕ → (AlgebraicClosure ℚ),
          (u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
           4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
           (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
             (u (i+1) + u (i-1)) * (u i - u 1)^2 =
               2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
           u (m+1) = u m) ∧
          ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), p ∣ (MulAction.orbit H (-(u 1 + 1)/12)).ncard := by
        by_cases h : ∃ a : ℕ, E.j.den = a^(2*m+1)
        · exact exceptional E.j hj m hp hp2 h
        · exact ordinary E.j hj m hp hp2 (not_exists.mp h)
      obtain ⟨u,hu,H,hd⟩ := hh
      obtain ⟨P,_,hP,hx⟩ := point_of_seq s r h4 h6 hs m hm u hu
      refine hd.trans (orbit_dvd_image ρ _ ?_ H)
      intro σ hσ
      have hk := hρ σ ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩
      rw [hσ] at hk
      change P = Point.map (W' := E) σ.toAlgHom P at hk
      rw [← hx,map_div₀,map_neg,map_add,map_one,map_ofNat,map_mul,map_add,map_mul,map_ofNat,
        (hfix σ).1,(hfix σ).2,xrep_galois E σ,← hk]
  intro f
  obtain ⟨σ,hσ⟩ := surj (f.toLinearEquiv (ZMod.map_smul f))
  refine ⟨σ,fun P => ?_⟩
  rw [← hρ, hσ]
  rfl

end

end
end TorsionPlanes

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

/-- Existence of a nontrivial alternating equivariant multiplicative pairing.
For instance, the classical Weil pairing has these properties. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime → 37 < p →
    ∃ e : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AlgebraicClosure ℚ),
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) P Q (P' Q' : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q'

/-- No short orbit of a first term. -/
def H2 : Prop :=
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∀ u : ℕ → (AlgebraicClosure ℚ), valid u → 2*m+1 ≤ 2 * (minpoly ℚ (u 1)).natDegree

/-- A p-divisible orbit on the normalized line in the remaining case of
a perfect p-th power denominator, including integral j. -/
def H3 : Prop :=
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∃ a : ℕ, j.den = a^(2*m+1)) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u : ℕ → (AlgebraicClosure ℚ), valid u ∧ ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      2*m+1 ∣ (MulAction.orbit H (-(u 1 + 1) / 12)).ncard

/-- A p-divisible orbit on the normalized line when the denominator
has some valuation prime to p. A local proof is available. -/
def H4 : Prop :=
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∀ a : ℕ, j.den ≠ a^(2*m+1)) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u : ℕ → (AlgebraicClosure ℚ), valid u ∧ ∃ H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      2*m+1 ∣ (MulAction.orbit H (-(u 1 + 1) / 12)).ncard

theorem main : H1 → H2 → H3 → H4 → type_of% @SerreUniformity.serre_uniformity.variants.bound_37 :=
  fun h₁ h₂ h₃ h₄ E _ hj p hp h => TorsionPlanes.reduce_by_orbit h₁ h₂ h₃ h₄ E hj p hp h

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3
