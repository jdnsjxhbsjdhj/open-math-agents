import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3

/-!
# Counting geometric torsion points and constructing a pairing by finite differences

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source for the application: P. Lemos, introduction, https://arxiv.org/pdf/1702.01985#page=1
The argument below uses only elementary formulas for the group law and polynomials.

For an elliptic curve over an algebraically closed field of characteristic zero
we count E[p] for every odd prime. For the upper bound we compare the two middle
multiples of a point, on reciprocal coordinates. For the lower bound, let d_n
be the larger of the degrees of a reduced numerator and denominator for x(nP).
The biquadratic relation for x((n±1)P) gives d_(n+1)+d_(n-1) ≥ 2d_n+2.
Smoothness excludes common zeros of all three coefficients. Starting with
d_1 = 1 and d_2 = 4 gives d_n ≥ n². A general fiber is separable and, after
choosing signs and translating, injects into the n-torsion.

To construct an alternating pairing, use additive notation for the group of units.
For a torsion point v, let L_v be the product of X-x(iv) over all nonzero
residues i modulo p. Evaluate away from E[p]. Write a_v(X) for the ratio of
its values at X+v and X. The defect a_v(X+w) a_w(X) / a_(v+w)(X)
has vanishing second differences, by symmetry of the biquadratic relation.
Multiplying over an entire orbit makes its values roots of unity. Divisibility
on the curve then implies the defect is constant in X. Its antisymmetrization
is an alternating multiplicative pairing, equivariant by construction.

If the pairing were trivial, reflection and odd order would force the defects
to be one. On a general orbit we could then divide all L_v by the same function,
making each invariant along v. A linear dependence among the p+1 polynomials,
one per direction and each of degree p-1, would force all terms in the relation
to be constant after division, by summation along parallel lines. Two distinct
directions would give proportional polynomials, impossible by their roots.

The final lemma supplies the exact pairing properties for Serre uniformity,
without making any assertion about the surjectivity of the Galois action.
-/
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
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}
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
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma mostly {A B : Type} {f : A → B}
    (h : ∀ y, ∀ᶠ x in cofinite, f x ≠ y) {P : B → Prop}
    (hp : ∀ᶠ y in cofinite, P y) : ∀ᶠ x in cofinite, P (f x) := by
  have he : ∀ᶠ x in cofinite, ∀ y ∈ {z | ¬P z}, f x ≠ y :=
    (eventually_all_finite (eventually_cofinite.mp hp)).mpr (fun y _ => h y)
  filter_upwards [he] with x hx
  exact by_contra fun hf => hx _ hf rfl

lemma mostly_x (a : K) : ∀ᶠ P : W.toAffine.Point in cofinite, P.xRep 0 ≠ a := by
  by_cases h : ∃ P : W.toAffine.Point, P ≠ 0 ∧ P.xRep 0 = a
  · obtain ⟨Q,hQ,rfl⟩ := h
    filter_upwards [eventually_cofinite_ne 0,eventually_cofinite_ne Q,
      eventually_cofinite_ne (-Q)] with P h0 h1 h2
    exact fun he => (opposite_of_x h0 hQ he).elim h1 h2
  filter_upwards [eventually_cofinite_ne 0] with P hp
  exact fun he => h ⟨P,hp,he⟩

lemma mostly_eval {f : K[X]} (hf : f ≠ 0) :
    ∀ᶠ x in cofinite, f.eval x ≠ 0 := by
  rw [eventually_cofinite]
  simpa [IsRoot] using f.finite_setOfPred_isRoot hf

lemma mostly_inv (y : K) : ∀ᶠ x in cofinite, x⁻¹ ≠ y := by
  filter_upwards [eventually_cofinite_ne y⁻¹] with x hx
  exact fun h => hx (by rw [← h,inv_inv])

lemma mostly_two [CharZero K] (W : WeierstrassCurve K) :
    ∀ᶠ P : W.toAffine.Point in cofinite, (2 : ℕ) • P ≠ 0 := by
  let f : K[X] := 4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆
  have hf : f ≠ 0 := by
    intro he
    have h := congrArg (fun g : K[X] => g.coeff 3) he
    simp [f,coeff_mul_X] at h
  filter_upwards [mostly (mostly_x (W := W)) (mostly_eval hf),
    eventually_cofinite_ne 0] with P hp h0
  rw [two_smul,ne_eq,← eq_neg_iff_add_eq_zero]
  intro h
  cases P with
  | zero => exact h0 rfl
  | some x y h' =>
    rw [Point.neg_some,Point.some.injEq] at h
    have eq := (equation_iff _ _).mp h'.1
    apply hp
    change f.eval x = 0
    simp only [f,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_ofNat,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
    have he : y - W.toAffine.negY x y = 0 := sub_eq_zero.mpr h.2
    simp only [negY] at he
    linear_combination -4 * eq + (y - (-y - W.toAffine.a₁ * x - W.toAffine.a₃)) * he

lemma mostly_nzero [CharZero K] (W : WeierstrassCurve K) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ P : W.toAffine.Point in cofinite, n • P ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · rw [h1]; simpa only [one_smul] using (eventually_cofinite_ne (0 : W.toAffine.Point))
    by_cases h2 : n = 2
    · rw [h2]; exact mostly_two W
    let m := n-1
    have hm : 1 < m := by unfold m; omega
    obtain ⟨A,B,_,_,ha,hb,he⟩ := polys_for_multiples W m (by omega)
    have h : A - B ≠ 0 := by
      intro h
      have h0 := congrArg (eval 0) (sub_eq_zero.mp h)
      rw [hb] at h0
      apply (ne_of_lt (show 1 < m^2 by nlinarith))
      have h1 : (1 : K) = (m : K)^2 := mul_right_cancel₀ ha (by rwa [one_mul])
      exact_mod_cast h1
    have ht : ∀ᶠ P : W.toAffine.Point in cofinite,
        ∀ i ∈ Finset.Ico 1 n, i • P ≠ 0 :=
      (eventually_all_finset _).mpr fun i hi =>
        ih i (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hi).1
    have hS := mostly (mostly_x (W := W)) (mostly mostly_inv (mostly_eval h))
    filter_upwards [ht,hS,mostly_x 0] with P hP hS hx
    intro eq
    have hd : m • P = -P := by
      rw [eq_neg_iff_add_eq_zero,← succ_nsmul,show m+1=n by unfold m;omega,eq]
    have e := he P (fun i hi hi' => hP i (Finset.mem_Ico.mpr ⟨hi,by unfold m at hi';omega⟩))
      _ (inv_ne_zero hx) (inv_inv _)
    rw [hd,Point.xRep_neg,inv_mul_cancel₀ hx,one_mul] at e
    exact hS (by rw [eval_sub,e,sub_self])

lemma mostly_mul [CharZero K] (n : ℕ) (hn : 0 < n) (Q : W.toAffine.Point) :
    ∀ᶠ P : W.toAffine.Point in cofinite, n • P ≠ Q := by
  by_cases h : ∃ P, n • P = Q
  · obtain ⟨R,rfl⟩ := h
    have he : ∀ᶠ P : W.toAffine.Point in cofinite, n • (P-R) ≠ 0 := by
      refine mostly (f := fun P => P-R) ?_ (mostly_nzero W n hn)
      intro y
      filter_upwards [eventually_cofinite_ne (y+R)] with P hp
      exact fun h => hp (sub_eq_iff_eq_add.mp h)
    simpa only [smul_sub,sub_ne_zero] using he
  exact Eventually.of_forall (not_exists.mp h)

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma mostly_values [IsAlgClosed K] (A B : K[X]) (ha : A.eval 0 ≠ 0) (hb : B.eval 0 = 0)
    (hB : B ≠ 0) {P : K → Prop} (hP : ∀ᶠ t in cofinite, P t) :
    ∀ᶠ y in cofinite, ∃ t : K, P t ∧ B.eval t ≠ 0 ∧ A.eval t = y * B.eval t := by
  let g := GCDMonoid.gcd A B
  let a := A/g
  let b := B/g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hB
  have ea : g*a=A := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have eb : g*b=B := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hg0 : g.eval 0 ≠ 0 := by
    intro h
    exact ha (by rw [← ea,eval_mul,h,zero_mul])
  have hb0 : b.eval 0 = 0 := by
    rw [← eb,eval_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left hg0
  have bn : b ≠ 0 := fun h => hB (by rw [← eb,h,mul_zero])
  obtain ⟨i,hi⟩ : ∃ i, b.coeff i ≠ 0 := by
    by_contra! h
    exact bn (by ext i; rw [h,coeff_zero])
  have hi0 : i ≠ 0 := by
    intro h
    exact hi (by rw [h,coeff_zero_eq_eval_zero,hb0])
  have hh := eventually_cofinite.mp (hP.and (mostly_eval hg))
  have good : ∀ᶠ y in cofinite, ∀ t ∈ {x | ¬(P x ∧ g.eval x ≠ 0)}, y ≠ a.eval t / b.eval t :=
    (eventually_all_finite hh).mpr fun t _ => eventually_cofinite_ne _
  filter_upwards [good,eventually_cofinite_ne (a.coeff i / b.coeff i)] with y hy hy'
  have hf : (a-C y*b).degree ≠ 0 := by
    intro h
    have h' := congrArg (fun f : K[X] => f.coeff i)
      (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (natDegree_le_of_degree_le (by simpa using h.le))))
    simp only [coeff_sub,coeff_C_mul,coeff_C,if_neg hi0] at h'
    exact hy' ((eq_div_iff hi).mpr (sub_eq_zero.mp h').symm)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hf
  rw [IsRoot,eval_sub,eval_mul,eval_C,sub_eq_zero] at ht
  have hbt : b.eval t ≠ 0 := by
    intro he
    obtain ⟨u,v,h⟩ : IsCoprime a b := isCoprime_div_gcd_div_gcd hB
    have hz := congrArg (eval t) h
    rw [eval_add,eval_mul,eval_mul,ht,he,mul_zero,mul_zero,mul_zero,zero_add,eval_one] at hz
    exact zero_ne_one hz
  have ht' : P t ∧ g.eval t ≠ 0 :=
    by_contra fun hn => hy t hn ((eq_div_iff hbt).mpr ht.symm)
  refine ⟨t,ht'.1,?_,?_⟩
  · rw [← eb,eval_mul]
    exact mul_ne_zero ht'.2 hbt
  · rw [← ea,← eb,eval_mul,eval_mul,ht,mul_left_comm]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma mostly_trans {G : Type} [AddGroup G] (x : G) (y : G) :
    ∀ᶠ z in cofinite, x + z ≠ y := by
  filter_upwards [eventually_cofinite_ne (-x+y)] with z hz
  exact fun h => hz (by rw [←h,neg_add_cancel_left])

lemma x_onto [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (t : K) : ∃ P : W.toAffine.Point, P ≠ 0 ∧ P.xRep 0 = t := by
  obtain ⟨P,hP,h⟩ := norm_realize (W := W) one_ne_zero (12*t+W.b₂)
  rw [one_mul,add_left_inj,mul_right_inj' (by norm_num : (12:K) ≠ 0)] at h
  exact ⟨P,hP,h⟩

lemma infinite_points [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic] :
    Infinite W.toAffine.Point :=
  Infinite.of_surjective (fun P : W.toAffine.Point => P.xRep 0)
    (fun t => (x_onto W t).imp fun _ h => h.2)

lemma divisible_points [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (hn : 0 < n) (R : W.toAffine.Point) : ∃ P : W.toAffine.Point, n • P = R := by
  have := infinite_points W
  obtain ⟨A,B,_,_,ha,hb,he⟩ := polys_for_multiples W n hn
  have hB : X*B ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    intro h
    rw [h,eval_zero] at hb
    exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hn.ne')) ha hb.symm
  let good := fun P : W.toAffine.Point => ∀ i ∈ Finset.Icc 1 n, i • P ≠ 0
  have hs : ∀ᶠ P in cofinite, good P :=
    (eventually_all_finset _).mpr fun i hi => mostly_nzero W i (Finset.mem_Icc.mp hi).1
  have hu := (eventually_cofinite.mp hs).image (fun P => (P.xRep 0)⁻¹)
  have h := mostly_values A (X*B) ha (by simp) hB
    (show ∀ᶠ t in cofinite, t ∉ (fun P : W.toAffine.Point => (P.xRep 0)⁻¹) '' {x | ¬good x} from eventually_cofinite.mpr (by simp only [not_not];exact hu))
  have cover : ∀ᶠ S : W.toAffine.Point in cofinite, ∃ P : W.toAffine.Point, n • P = S := by
    filter_upwards [mostly (mostly_x (W := W)) h,eventually_cofinite_ne 0] with S hS hs
    obtain ⟨t,ht,hb,hy⟩ := hS
    rw [eval_mul,eval_X] at hb hy
    obtain ⟨P,_,hp⟩ := x_onto W t⁻¹
    have hgp : good P := by
      by_contra h
      exact ht ⟨P,h,by dsimp;rw [hp,inv_inv]⟩
    have e := he P (fun i hi hi' => hgp i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)) t
      (left_ne_zero_of_mul hb) hp.symm
    rw [hy,mul_comm t ((n • P).xRep 0),mul_assoc,mul_left_inj' hb] at e
    rcases opposite_of_x hs (hgp _ (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)) e with h | h
    · exact ⟨P,h.symm⟩
    · exact ⟨-P,by rw [smul_neg,← h]⟩
  obtain ⟨S,⟨P,hP⟩,Q,hQ⟩ := (cover.and (mostly (mostly_trans R) cover)).exists
  exact ⟨Q-P,by rw [smul_sub,hQ,hP,add_sub_cancel_right]⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {G M : Type} [AddCommGroup G] [AddCommGroup M]

lemma affine_path {b : G → M} {ok : G → Prop}
    (law : ∀ x s, ok x → ok (x+s) → ok (x-s) → b (x+s) + b (x-s) = b x + b x)
    (n : ℕ) (x s : G) (h : ∀ i : ℕ, i ≤ n → ok (x+i • s)) :
    b (x + n • s) = b x + n • (b (x+s)-b x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    have a := ih fun i hi => h i (by omega)
    have d := ih' fun i hi => h i (by omega)
    have h1 := h (n+2) le_rfl
    rw [succ_nsmul,← add_assoc] at h1
    have h2 : x+(n+1) • s-s = x+n • s := by rw [succ_nsmul,← add_assoc,add_sub_cancel_right]
    have e := law (x+(n+1) • s) s (h _ (by omega)) h1 (by rw [h2];exact h _ (by omega))
    rw [h2,a,d] at e
    rw [succ_nsmul,← add_assoc,eq_sub_of_add_eq e]
    simp only [succ_nsmul]
    abel

lemma constant_affine [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {b : W.toAffine.Point → M} {ok : W.toAffine.Point → Prop}
    (hok : ∀ᶠ x in cofinite, ok x)
    (law : ∀ x s, ok x → ok (x+s) → ok (x-s) → b (x+s) + b (x-s) = b x + b x)
    (n : ℕ) (hn : 0 < n) (ht : ∀ x, ok x → n • b x = 0)
    (x y : W.toAffine.Point) (hx : ok x) (hy : ok y) : b x = b y := by
  have := infinite_points W
  have he (a : W.toAffine.Point) (ha : ok a) :
      ∀ᶠ s in cofinite, b (a + n • s) = b a := by
    have hu : ∀ᶠ s in cofinite, ∀ i ∈ Finset.Icc 1 n, ok (a + i • s) :=
      (eventually_all_finset _).mpr fun i hi =>
        mostly (mostly_mul i (Finset.mem_Icc.mp hi).1) (mostly (mostly_trans a) hok)
    filter_upwards [hu] with s hs
    have h1 := hs 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
    rw [one_smul] at h1
    rw [affine_path law n a s,smul_sub,ht _ h1,ht _ ha,sub_zero,add_zero]
    intro i hi
    by_cases hz : i = 0
    · simpa [hz]
    exact hs _ (Finset.mem_Icc.mpr ⟨by omega,hi⟩)
  obtain ⟨t,ht'⟩ := divisible_points W n hn (x-y)
  obtain ⟨s,hx',hy'⟩ := ((he x hx).and (mostly (mostly_trans t) (he y hy))).exists
  rw [smul_add,ht',← add_assoc,add_sub_cancel] at hy'
  exact hx'.symm.trans hy'

end
end TorsionPlanes
namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma delta_y {x y : K} (h : W.toAffine.Nonsingular x y) :
    (y - W.toAffine.negY x y)^2 = 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ := by
  have eq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
  linear_combination 4*eq

lemma both_difference (P Q : W.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P + Q ≠ 0) (hd : P - Q ≠ 0) :
    let x := P.xRep 0
    let z := Q.xRep 0
    (((P+Q).xRep 0 - (P-Q).xRep 0) * (x-z)^2)^2 =
      (4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆)*(4*z^3+W.b₂*z^2+2*W.b₄*z+W.b₆) := by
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
      rw [Point.add_of_X_ne hn,sub_eq_add_neg (Point.some x y h),Point.neg_some,Point.add_of_X_ne hn]
      have hx :
          (W.toAffine.addX x z (W.toAffine.slope x z y w) -
          W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))) * (x-z)^2 =
          -((y - W.toAffine.negY x y)*(w - W.toAffine.negY z w)) := by
        rw [slope_of_X_ne hn, slope_of_X_ne hn, addX, addX]
        field_simp [sub_ne_zero.mpr hn]
        simp only [negY]
        ring
      dsimp only [Point.xRep,Matrix.cons_val_zero]
      rw [hx,neg_sq,mul_pow,delta_y h,delta_y k]

lemma cross_product_calc (x z u a b l m n : K)
    (h : (a+b)*(x-z)^2 = 2*x*z*(x+z)+l*x*z+m*(x+z)+n)
    (k : ((a-b)*(x-z)^2)^2 = (4*x^3+l*x^2+2*m*x+n)*(4*z^3+l*z^2+2*m*z+n)) :
    4*(x-z)^2*((a-u)*(b-u)*(x-z)^2) =
    (x-z)^2*(4*x^2*z^2-4*m*x*z-4*n*(x+z)+m^2-l*n -
      4*u*(2*x*z*(x+z)+l*x*z+m*(x+z)+n)+4*u^2*(x-z)^2) := by
  linear_combination ((a+b)*(x-z)^2 + (2*x*z*(x+z)+l*x*z+m*(x+z)+n)-4*u*(x-z)^2)*h-k

lemma cross_product [CharZero K] (P Q : W.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P + Q ≠ 0) (hd : P - Q ≠ 0) (u : K) :
    let x := P.xRep 0
    let z := Q.xRep 0
    4*(((P+Q).xRep 0-u)*((P-Q).xRep 0-u)*(x-z)^2) =
    4*x^2*z^2-4*W.b₄*x*z-4*W.b₆*(x+z)+W.b₄^2-W.b₂*W.b₆ -
      4*u*(2*x*z*(x+z)+W.b₂*x*z+W.b₄*(x+z)+W.b₆)+4*u^2*(x-z)^2 := by
  have hx : P.xRep 0 ≠ Q.xRep 0 := fun h => (opposite_of_x hp hq h).elim
    (fun e => hd (sub_eq_zero.mpr e)) (fun e => hs (eq_neg_iff_add_eq_zero.mp e))
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
  rw [← mul_assoc,mul_comm _ 4]
  exact cross_product_calc _ _ _ _ _ _ _ _ (both_identity P Q hp hq hs hd)
    (both_difference P Q hp hq hs hd)

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

def logU (x : K) : Additive Kˣ :=
  if hx : x ≠ 0 then Additive.ofMul (Units.mk0 x hx) else 0

lemma logU_back {x : K} (hx : x ≠ 0) : ((logU x).toMul : K) = x := by
  rw [logU,dif_pos hx]; rfl

lemma logU_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    logU (x*y) = logU x + logU y := by
  rw [logU,dif_pos (mul_ne_zero hx hy),logU,dif_pos hx,logU,dif_pos hy]
  apply Additive.toMul.injective; apply Units.ext; rfl

def dx (x s : W.toAffine.Point) : Additive Kˣ :=
  if s = 0 then 0 else logU (x.xRep 0 - s.xRep 0)

lemma dx_diff {x s : W.toAffine.Point} (h : x ≠ 0) (hs : s ≠ 0)
    (hp : x+s ≠ 0) (hm : x-s ≠ 0) : x.xRep 0 - s.xRep 0 ≠ 0 :=
  sub_ne_zero.mpr fun he => (opposite_of_x h hs he).elim
    (fun e => hm (sub_eq_zero.mpr e)) (fun e => hp (eq_neg_iff_add_eq_zero.mp e))

lemma dx_cross [CharZero K] (x s t : W.toAffine.Point)
    (hx : x ≠ 0) (hs : x+s ≠ 0) (hs' : x-s ≠ 0)
    (ht : x+t ≠ 0) (ht' : x-t ≠ 0)
    (h₁ : x+s+t ≠ 0) (h₂ : x+s-t ≠ 0)
    (h₃ : x-s+t ≠ 0) (h₄ : x-s-t ≠ 0) :
    dx (x+s) t + dx (x-s) t - (dx x t + dx x t) =
    dx (x+t) s + dx (x-t) s - (dx x s + dx x s) := by
  by_cases h : s = 0
  · simp [h,dx]
  by_cases k : t = 0
  · simp [k,dx]
  have he :
      ((x+s).xRep 0-t.xRep 0)*((x-s).xRep 0-t.xRep 0)*(x.xRep 0-s.xRep 0)^2 =
      ((x+t).xRep 0-s.xRep 0)*((x-t).xRep 0-s.xRep 0)*(x.xRep 0-t.xRep 0)^2 := by
    apply mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)
    rw [cross_product x s hx h hs hs',cross_product x t hx k ht ht']
    ring
  have e := congrArg logU he
  have a := dx_diff hs k h₁ h₂
  have b := dx_diff hs' k h₃ h₄
  have c := dx_diff ht h (by rwa [add_right_comm]) (by rw [show x+t-s=x-s+t by abel];exact h₃)
  have d := dx_diff ht' h (by rw [show x-t+s=x+s-t by abel];exact h₂) (by rwa [sub_right_comm])
  have f := dx_diff hx h hs hs'
  have g := dx_diff hx k ht ht'
  rw [sq,sq, logU_mul (mul_ne_zero a b) (mul_ne_zero f f),
      logU_mul (mul_ne_zero c d) (mul_ne_zero g g),logU_mul a b,logU_mul f f,
      logU_mul c d,logU_mul g g] at e
  simp only [dx,if_neg h,if_neg k]
  exact sub_eq_sub_iff_add_eq_add.mpr e

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

def clearAt (f : V →+ W.toAffine.Point) (x : W.toAffine.Point) := ∀ v, x+f v ≠ 0

lemma clearAt.zero (h : clearAt f x) : x ≠ 0 := by simpa using h 0

lemma clearAt.shift (h : clearAt f x) (v : V) : clearAt f (x+f v) := by
  intro w
  simpa only [map_add,add_assoc] using h (v+w)

lemma clearAt.shift' (h : clearAt f x) (v : V) : clearAt f (x-f v) := by
  simpa only [map_neg,sub_eq_add_neg] using h.shift (-v)

lemma clearAt.neg (h : clearAt f x) : clearAt f (-x) := by
  intro w
  rw [show -x+f w = -(x-f w) by abel];exact neg_ne_zero.mpr (h.shift' w).zero

lemma mostly_clear [Finite V] (f : V →+ W.toAffine.Point) :
    ∀ᶠ x in cofinite, clearAt f x := by
  unfold clearAt
  rw [eventually_all]
  intro v
  filter_upwards [eventually_cofinite_ne (-(f v))] with x hx
  exact fun h => hx (eq_neg_iff_add_eq_zero.mpr h)

def lineSum (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (f : V →+ W.toAffine.Point) (v : V) (x : W.toAffine.Point) : Additive Kˣ :=
  ∑ i : ZMod p, dx x (f (i • v))

def stepU (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (f : V →+ W.toAffine.Point) (v : V) (x : W.toAffine.Point) :=
  lineSum p f v (x+f v) - lineSum p f v x

def diffU (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (f : V →+ W.toAffine.Point) (v w : V) (x : W.toAffine.Point) :=
  stepU p f v (x+f w) + stepU p f w x - stepU p f (v+w) x

lemma sum_cross [CharZero K] (s : W.toAffine.Point)
    (h : clearAt f x) (ha : clearAt f (x+s)) (hb : clearAt f (x-s)) (v : V) :
    lineSum p f v (x+s) + lineSum p f v (x-s) - (lineSum p f v x + lineSum p f v x) =
    (∑ i : ZMod p, dx (x+f (i • v)) s) + (∑ i : ZMod p, dx (x-f (i • v)) s)
      - (p • dx x s + p • dx x s) := by
  have e := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i (_ : i ∈ (Finset.univ : Finset (ZMod p))) =>
      dx_cross x s (f (i • v)) h.zero ha.zero hb.zero (h _) (h.shift' _).zero
        (ha _) (ha.shift' _).zero (hb _) (hb.shift' _).zero)
  simpa only [lineSum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,ZMod.card,smul_add] using e

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma step_cross [CharZero K] (s : W.toAffine.Point)
    (h : clearAt f x) (ha : clearAt f (x+s)) (hb : clearAt f (x-s)) (v : V) :
    stepU p f v (x+s) + stepU p f v (x-s) - (stepU p f v x + stepU p f v x) =
    (p • dx x s + p • dx x s) - (p • dx (x+f v) s + p • dx (x+f v) s) := by
  have he := sum_cross (p := p) s (h.shift v)
    (by rw [add_right_comm];exact ha.shift v)
    (by rw [show x+f v-s=x-s+f v by abel];exact hb.shift v) v
  have a : (∑ i : ZMod p, dx (x+f v+f (i • v)) s) = ∑ i : ZMod p, dx (x+f (i • v)) s := by
    apply Fintype.sum_equiv (Equiv.addLeft 1)
    intro i
    simp [add_smul,add_assoc]
  have b : (∑ i : ZMod p, dx (x+f v-f (i • v)) s) = ∑ i : ZMod p, dx (x-f (i • v)) s := by
    apply Fintype.sum_equiv (Equiv.subRight 1)
    intro i
    simp only [Equiv.subRight_apply,sub_smul,one_smul,map_sub]
    congr 1
    abel
  rw [a,b,add_right_comm x (f v) s,show x+f v-s=x-s+f v by abel] at he
  unfold stepU
  have e := sum_cross (p := p) s h ha hb v
  rw [show ∀ a b c d e f : Additive Kˣ, a-b+(c-d)-(e-f+(e-f)) =
    (a+c-(e+e))-(b+d-(f+f)) by intros;abel,he,e]
  abel

lemma diff_cross [CharZero K] (s : W.toAffine.Point)
    (h : clearAt f x) (ha : clearAt f (x+s)) (hb : clearAt f (x-s)) (v w : V) :
    diffU p f v w (x+s) + diffU p f v w (x-s) =
    diffU p f v w x + diffU p f v w x := by
  have he := step_cross (p := p) s (h.shift w)
    (by rw [add_right_comm];exact ha.shift w)
    (by rw [show x+f w-s=x-s+f w by abel];exact hb.shift w) v
  rw [add_right_comm x (f w) s,show x+f w-s=x-s+f w by abel,add_right_comm x (f w) (f v),
    add_assoc x (f v) (f w),← map_add] at he
  unfold diffU
  rw [← sub_eq_zero]
  have hw := step_cross (p := p) s h ha hb w
  have hv := step_cross (p := p) s h ha hb (v+w)
  rw [show ∀ a b c d e f g h i : Additive Kˣ,
    a+b-c+(d+e-f)-(g+h-i+(g+h-i)) = (a+d-(g+g))+(b+e-(h+h))-(c+f-(i+i))
    by intros;abel,he,hw,hv]
  abel

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma sum_step [Fintype V] (f : V →+ W.toAffine.Point) (x : W.toAffine.Point) (v w : V) :
    (∑ u, stepU p f v (x+f u+f w)) = 0 := by
  unfold stepU
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro i
  simp [Equiv.addRight]
  congr 1
  abel

lemma diff_order [Fintype V] [CharZero K] (h : clearAt f x) (v w : V) :
    (2 * Fintype.card V) • diffU p f v w x = 0 := by
  have H : ∑ u, diffU p f v w (x+f u) = 0 := by
    have e (t : V) : ∑ u, stepU p f t (x+f u) = 0 := by
      simpa only [map_zero,add_zero] using sum_step (p := p) f x t 0
    simp only [diffU,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_step,e,
      add_zero,sub_zero]
  have H' : ∑ u, diffU p f v w (x-f u) = 0 := by
    refine Eq.trans ?_ H
    exact Fintype.sum_equiv (Equiv.neg V) _ _ fun u => by
      simp only [Equiv.neg_apply, map_neg,sub_eq_add_neg]
  have eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    fun u (_ : u ∈ (Finset.univ : Finset V)) =>
      diff_cross (p := p) (f u) h (h.shift u) (h.shift' u) v w
  rw [Finset.sum_add_distrib,H,H',Finset.sum_const,Finset.card_univ,add_zero] at eq
  rw [mul_comm,mul_smul,two_smul,← eq]

lemma diff_constant [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {y : W.toAffine.Point} (h : clearAt f x) (k : clearAt f y) (v w : V) :
    diffU p f v w x = diffU p f v w y := by
  let := Fintype.ofFinite V
  exact constant_affine (mostly_clear f) (fun _ s a b c => diff_cross s a b c v w)
    (2*Fintype.card V) (by positivity) (fun _ e => diff_order e v w) _ _ h k
end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

def commU (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (f : V →+ W.toAffine.Point)
    (x : W.toAffine.Point) (v w : V) := diffU p f v w x - diffU p f w v x

lemma diff_cocycle [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (h : clearAt f x) (v w t : V) :
    diffU p f v w x + diffU p f (v+w) t x =
      diffU p f w t x + diffU p f v (w+t) x := by
  rw [diff_constant h (h.shift t) v w]
  unfold diffU
  rw [map_add,← add_assoc x (f w),add_right_comm x (f t) (f w),add_assoc v w t]
  abel

lemma comm_add [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (h : clearAt f x) (v w t : V) :
    commU p f x (v+w) t = commU p f x v t + commU p f x w t := by
  have a := diff_cocycle (p := p) h v w t
  have b := diff_cocycle (p := p) h t v w
  have c := diff_cocycle (p := p) h v t w
  rw [add_comm v t,add_comm t w] at c
  unfold commU
  rw [eq_sub_of_add_eq' a,← sub_eq_of_eq_add' b,← sub_eq_of_eq_add' c]
  abel

lemma comm_add' [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (h : clearAt f x) (v w t : V) :
    commU p f x v (w+t) = commU p f x v w + commU p f x v t := by
  have a (z : V) : commU p f x v z = -commU p f x z v := by
    unfold commU
    rw [neg_sub]
  rw [a,a w,a t,comm_add h,neg_add]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma diff_neg (f : V →+ W.toAffine.Point) (x : W.toAffine.Point) (v w : V) :
    diffU p f w v (-(x+f (v+w))) = -diffU p f v w x := by
  have he (z : W.toAffine.Point) (u : V) : lineSum p f u (-z) = lineSum p f u z := by
    simp only [lineSum,dx,Point.xRep_neg]
  unfold diffU stepU
  rw [map_add f v w,map_add f w v,
    show -(x+(f v+f w))+f v+f w = -x by abel,
    show -(x+(f v+f w))+f v = -(x+f w) by abel,
    show -(x+(f v+f w))+(f w+f v) = -x by abel,add_comm w v,add_assoc x (f w) (f v),
    add_comm (f w) (f v)]
  simp only [he]
  abel

lemma trivial_diff [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (h : clearAt f x) (hc : Nat.card V = p^2) (ho : Odd p)
    (v w : V) (e : commU p f x v w = 0) : diffU p f v w x = 0 := by
  have hd : (2:ℕ) • diffU p f v w x = 0 := by
    have he := (sub_eq_zero.mp e).trans ((diff_constant h (h.shift (v+w)).neg w v).trans
      (diff_neg f x v w))
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact he
  let := Fintype.ofFinite V
  have hh : (Fintype.card V) • diffU p f v w x = 0 := by
    rw [← Finset.card_univ,← Finset.sum_const]
    rw [Finset.sum_congr rfl (fun (u : V) _ => diff_constant h (h.shift u) v w)]
    have H (t : V) : ∑ u, stepU p f t (x+f u) = 0 := by
      simpa only [map_zero,add_zero] using sum_step (p := p) f x t 0
    simp only [diffU,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_step,H,
      add_zero,sub_zero]
  obtain ⟨k,hk⟩ := ho.pow (n := 2)
  rw [← Nat.card_eq_fintype_card,hc,hk,add_smul,mul_comm 2 k,mul_smul,hd,smul_zero,
    zero_add,one_smul] at hh
  exact hh

end
end TorsionPlanes
namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma many_polys {ι : Type} [Fintype ι] (a : ι → K[X]) (n : ℕ)
    (hc : n < Fintype.card ι) (hd : ∀ i, (a i).natDegree < n) :
    ∃ g : ι → K, (∑ i, g i • a i = 0) ∧ ∃ i, g i ≠ 0 := by
  let b : ι → degreeLT K n := fun i => ⟨a i, mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast hd i))⟩
  have h : ¬ LinearIndependent K b := by
    intro h
    have e := h.fintype_card_le_finrank
    rw [(degreeLTEquiv K n).finrank_eq,Module.finrank_pi,Fintype.card_fin] at e
    exact hc.not_ge e
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g,hg,i,hi⟩ := h
  refine ⟨g,?_,i,hi⟩
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,b]
    using congrArg Subtype.val hg

lemma directions [Finite V] (hc : Nat.card V = p^2) :
    ∃ d : Option (ZMod p) → V, (∀ i, d i ≠ 0) ∧
      ∀ i j, i ≠ j → LinearIndependent (ZMod p) ![d i,d j] := by
  have hf : Module.finrank (ZMod p) V = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod] at hc
    exact Nat.pow_right_injective hp.out.one_lt hc
  let b := Module.finBasisOfFinrankEq (ZMod p) V hf
  let u := b 0
  let v := b 1
  have hi : LinearIndependent (ZMod p) ![u,v] := by
    have e : ![u,v] = b := by funext i; fin_cases i <;> rfl
    rw [e]; exact b.linearIndependent
  let d : Option (ZMod p) → V := fun i => match i with
    | none => v
    | some a => u + a • v
  have hw := LinearIndependent.pair_iff.mp hi
  refine ⟨d,?_,fun i j hij => LinearIndependent.pair_iff.mpr ?_⟩
  · rintro (_|a) ha
    · exact b.ne_zero 1 ha
    exact one_ne_zero (hw 1 a (by simpa [d] using ha)).1
  intro s t h
  cases i <;> cases j
  · exact (hij rfl).elim
  · rename_i a
    change s • v + t • (u+a • v) = 0 at h
    rw [smul_add,smul_smul,add_left_comm,← add_smul] at h
    obtain ⟨rfl,h'⟩ := hw _ _ h
    exact ⟨by simpa using h',rfl⟩
  · rename_i a
    change s • (u+a • v) + t • v = 0 at h
    rw [smul_add,smul_smul,add_assoc,← add_smul] at h
    obtain ⟨rfl,h'⟩ := hw _ _ h
    exact ⟨rfl,by simpa using h'⟩
  · rename_i a c
    change s • (u+a • v) + t • (u+c • v) = 0 at h
    rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul] at h
    obtain ⟨h1,h2⟩ := hw _ _ h
    rw [eq_neg_of_add_eq_zero_right h1,neg_mul,← sub_eq_add_neg,← mul_sub] at h2
    have hs := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr fun h => hij (by rw [h]))
    exact ⟨hs,by simpa [hs] using h1⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma mean_line [CharZero K] {ι : Type} [Fintype ι] (d : ι → V)
    (hc : Nat.card V = p^2) (hi : ∀ i j, i ≠ j → LinearIndependent (ZMod p) ![d i,d j])
    (F : ι → V → K) (hF : ∀ i t, F i (t+d i) = F i t)
    (h : ∀ t, ∑ i, F i t = 0) (j : ι) (u : V) : F j u = F j 0 := by
  have ht (i : ι) (x : V) (a : ZMod p) : F i (x+a • d i) = F i x := by
    rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    induction a.val with
    | zero => simp
    | succ n ih => rw [succ_nsmul,← add_assoc,hF,ih]
  let D := fun i (a : ZMod p) => F i (u+a • d j) - F i (a • d j)
  have eq (i : ι) (hij : i ≠ j) : ∑ a : ZMod p, D i a = 0 := by
    obtain ⟨r,s,he⟩ := plane_coords hc (hi i j hij) u
    unfold D
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    apply Fintype.sum_equiv (Equiv.addLeft s)
    intro a
    change F i (u+a • d j) = F i ((s+a) • d j)
    rw [← he,add_assoc,add_comm (r • d i),ht,add_smul]
  have hh : (∑ i, ∑ a : ZMod p, D i a) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    simp only [D,Finset.sum_sub_distrib,h,sub_zero]
  rw [Finset.sum_eq_single j (fun i _ hij => eq i hij) (by simp)] at hh
  have hv (a : ZMod p) : F j (a • d j) = F j 0 := by simpa using ht j 0 a
  simp only [D,ht,hv,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hp.out.ne_zero))

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

def linePoly (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (f : V →+ W.toAffine.Point)
    (v : V) : K[X] := ∏ i ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (X - C ((f (i • v)).xRep 0))

lemma line_degree_lt (f : V →+ W.toAffine.Point) (v : V) :
    (linePoly p f v).natDegree < p := by
  apply (natDegree_prod_le _ _).trans_lt
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  exact Nat.sub_lt hp.out.pos Nat.one_pos

lemma line_root (f : V →+ W.toAffine.Point) (v : V) :
    (linePoly p f v).eval ((f v).xRep 0) = 0 := by
  rw [linePoly,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_univ _⟩)
  simp

lemma other_line (hf : Function.Injective f) {v w : V}
    (hi : LinearIndependent (ZMod p) ![v,w]) :
    (linePoly p f w).eval ((f v).xRep 0) ≠ 0 := by
  rw [linePoly,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i h => ?_
  have hi' := (Finset.mem_erase.mp h).1
  rw [eval_sub,eval_X,eval_C]
  have h0 : f v ≠ 0 := by
    rw [ne_eq,← map_zero f,hf.eq_iff]
    exact hi.ne_zero 0
  have h1 : f (i • w) ≠ 0 := by
    rw [ne_eq,← map_zero f,hf.eq_iff]
    exact smul_ne_zero hi' (hi.ne_zero 1)
  intro he
  apply one_ne_zero (α := ZMod p)
  obtain a|a := opposite_of_x h0 h1 (sub_eq_zero.mp he)
  · exact (LinearIndependent.pair_iff.mp hi 1 (-i)
      (by rw [one_smul,neg_smul,← sub_eq_add_neg,sub_eq_zero];exact hf a)).1
  rw [← map_neg] at a
  exact (LinearIndependent.pair_iff.mp hi 1 i
    (by rw [one_smul,← eq_neg_iff_add_eq_zero];exact hf a)).1

lemma line_value (hf : Function.Injective f) (h : clearAt f x)
    {v : V} (hv : v ≠ 0) :
    ((lineSum p f v x).toMul : K) = (linePoly p f v).eval (x.xRep 0) := by
  rw [linePoly,eval_prod,lineSum,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [zero_smul,map_zero,show dx x 0 = 0 by simp [dx],add_zero,
    toMul_sum,Units.coe_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h0 : f (i • v) ≠ 0 := by
    rw [ne_eq,← map_zero f,hf.eq_iff]
    exact smul_ne_zero (Finset.mem_erase.mp hi).1 hv
  rw [dx,if_neg h0,logU_back (dx_diff h.zero h0 (h _) (h.shift' _).zero),
    eval_sub,eval_X,eval_C]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma orbit_inj (hf : Function.Injective f) (h : clearAt f x) (hx : clearAt f (x+x)) :
    Function.Injective fun u => (x+f u).xRep 0 := by
  intro u v huv
  rcases opposite_of_x (h u) (h v) huv with he|he
  · exact hf (add_left_cancel he)
  · exact (hx (u+v) (by rw [map_add,add_add_add_comm];exact eq_neg_iff_add_eq_zero.mp he)).elim

lemma ratio_impossible [Finite V] (hf : Function.Injective f) (h : clearAt f x)
    (hx : clearAt f (x+x)) (hc : Nat.card V = p^2) {v w : V}
    (hi : LinearIndependent (ZMod p) ![v,w]) {c : K}
    (he : ∀ u, (linePoly p f w).eval ((x+f u).xRep 0) =
      c * (linePoly p f v).eval ((x+f u).xRep 0)) : False := by
  let := Fintype.ofFinite V
  have hh : p ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,hc]
    exact Nat.le_self_pow (by decide) p
  have e : linePoly p f w = c • linePoly p f v := by
    apply eq_of_degrees_lt_of_eval_index_eq _ (orbit_inj hf h hx).injOn
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast (line_degree_lt (p := p) f w).trans_le hh)
    · apply degree_le_natDegree.trans_lt
      have hh' := (natDegree_smul_le c (linePoly p f v)).trans_lt ((line_degree_lt f v).trans_le hh)
      exact_mod_cast hh'
    intro u _
    rw [eval_smul]
    exact he u
  apply other_line hf hi
  rw [e,eval_smul,line_root,smul_zero]

lemma normalized_line (f : V →+ W.toAffine.Point) (x : W.toAffine.Point)
    (hf : Function.Injective f) (h : clearAt f x)
    (he : ∀ v w, diffU p f v w x = 0) {v : V} (hv : v ≠ 0) (u : V) :
    (linePoly p f v).eval ((x+f (u+v)).xRep 0) / ((stepU p f (u+v) x).toMul : K) =
    (linePoly p f v).eval ((x+f u).xRep 0) / ((stepU p f u x).toMul : K) := by
  have e : lineSum p f v (x+f (u+v)) - stepU p f (u+v) x =
      lineSum p f v (x+f u) - stepU p f u x := by
    have h' := sub_eq_zero.mp (he v u)
    rw [add_comm v u] at h'
    rw [map_add,← add_assoc,← h']
    unfold stepU
    abel
  rw [← line_value hf (h.shift _) hv,← line_value hf (h.shift _) hv]
  simpa only [sub_eq_add_neg,toMul_add,toMul_neg,Units.val_mul,Units.val_inv_eq_inv_val,
    div_eq_mul_inv] using congrArg (fun t : Additive Kˣ => (t.toMul : K)) e

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma comm_ne [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (hf : Function.Injective f) (h : clearAt f x) (hx : clearAt f (x+x))
    (hc : Nat.card V = p^2) (ho : Odd p) : ∃ v w, commU p f x v w ≠ 0 := by
  by_contra! H
  have he (v w : V) := trivial_diff h hc ho v w (H v w)
  obtain ⟨d,hd,hi⟩ := directions (p := p) hc
  let P := fun i => linePoly p f (d i)
  obtain ⟨g,hg,i,hgi⟩ := many_polys P p (by simp [ZMod.card]) (fun _ => line_degree_lt _ _)
  let y := fun u => (x + f u).xRep 0
  let G := fun u => ((stepU p f u x).toMul : K)
  let F := fun j u => g j * ((P j).eval (y u) / G u)
  have hF (j u) : F j (u+d j) = F j u :=
    congrArg (g j * ·) (normalized_line f x hf h he (hd j) u)
  have hS (u : V) : ∑ j, F j u = 0 := by
    simp only [F,← mul_div_assoc,← Finset.sum_div]
    have h' := congrArg (eval (y u)) hg
    rw [eval_finsetSum,eval_zero] at h'
    simp only [eval_smul,smul_eq_mul] at h'
    rw [h',zero_div]
  have ha (j) (hj : g j ≠ 0) (u) : (P j).eval (y u) = ((P j).eval (y 0) / G 0) * G u := by
    have e := mul_left_cancel₀ hj (mean_line d hc hi F hF hS j u)
    exact (div_eq_iff (Units.ne_zero _)).mp e
  have h₀ : (P i).eval (y 0) / G 0 ≠ 0 := by
    apply div_ne_zero _ (Units.ne_zero _)
    exact (line_value (p := p) hf (h.shift 0) (hd i)) ▸ Units.ne_zero _
  obtain ⟨j,hji,hgj⟩ : ∃ j, j ≠ i ∧ g j ≠ 0 := by
    by_contra! hn
    have h' := hS 0
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [F,hn j hj]) (by simp)] at h'
    exact mul_ne_zero hgi h₀ h'
  refine ratio_impossible hf h hx hc (hi i j (Ne.symm hji))
    (c := ((P j).eval (y 0) / G 0) / ((P i).eval (y 0) / G 0)) (fun u => ?_)
  change (P j).eval (y u) = _ * (P i).eval (y u)
  rw [ha j hgj u,ha i hgi u,← mul_assoc,div_mul_cancel₀ _ h₀]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma comm_map [Finite V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (h : clearAt f x) (σ : K ≃+* K) (φ : W.toAffine.Point →+ W.toAffine.Point)
    (hφ : Function.Injective φ)
    (hx : ∀ z, σ (z.xRep 0) = (φ z).xRep 0)
    (r : V ≃ₗ[ZMod p] V) (hr : ∀ v, f (r v) = φ (f v)) (v w : V) :
    σ ((commU p f x v w).toMul : K) = ((commU p f x (r v) (r w)).toMul : K) := by
  let g : Additive Kˣ →+ Additive Kˣ := MonoidHom.toAdditive (Units.map σ.toMonoidHom)
  have ho : clearAt f (φ x) := by
    intro u
    obtain ⟨i,rfl⟩ := r.surjective u
    rw [hr,← map_add,ne_eq,← map_zero φ,hφ.eq_iff]
    exact h i
  have hd (y z) : g (dx y z) = dx (φ y) (φ z) := by
    by_cases hz : z = 0
    · simp [hz,dx]
    have hm := (map_ne_zero_iff φ hφ).mpr hz
    rw [dx,dx,if_neg hz,if_neg hm,← hx,← hx,← map_sub]
    by_cases he : y.xRep 0 - z.xRep 0 = 0
    · simp [he,logU]
    rw [logU,dif_pos he,logU,dif_pos ((map_ne_zero_iff σ σ.injective).mpr he)]
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  have hl (u y) : g (lineSum p f u y) = lineSum p f (r u) (φ y) := by
    unfold lineSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hd,← hr,map_smul]
  have hs (u y) : g (stepU p f u y) = stepU p f (r u) (φ y) := by
    unfold stepU
    rw [map_sub,hl,hl,map_add,hr]
  have he (u t) : g (diffU p f u t x) = diffU p f (r u) (r t) x := by
    rw [diff_constant h ho (r u) (r t)]
    unfold diffU
    rw [map_sub,map_add,hs,hs,hs,map_add,hr,map_add]
  have eq : g (commU p f x v w) = commU p f x (r v) (r w) := by
    unfold commU;rw [map_sub,he,he]
  exact congrArg (fun t : Additive Kˣ => (t.toMul : K)) eq

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma known_card_pairing (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ)
    (hp : p.Prime) (hp2 : 2 < p) (hc : Nat.card (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) = p^2) :
    ∃ e : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AlgebraicClosure ℚ),
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) P Q (P' Q' : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q' := by
  have : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  have := infinite_points W
  have := Nat.finite_of_card_ne_zero (α := (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)) (hc ▸ pow_ne_zero 2 hp.ne_zero)
  let f := (AddSubgroup.torsionBy W.toAffine.Point (p:ℤ)).subtype
  have hf : Function.Injective f := AddSubgroup.subtype_injective _
  obtain ⟨x,hx,h₂⟩ := ((mostly_clear f).and
    (mostly (mostly_mul 2 (by decide)) (mostly_clear f))).exists
  rw [two_smul] at h₂
  let e := commU p f x
  refine ⟨fun P Q => ((e P Q).toMul : (AlgebraicClosure ℚ)),?_,?_,?_,?_,?_⟩
  · intro P
    simp [e,commU]
  · obtain ⟨P,Q,he⟩ := comm_ne hf hx h₂ hc (hp.odd_of_ne_two (by omega))
    refine ⟨P,Q,fun h => he ?_⟩
    apply Additive.toMul.injective
    exact Units.ext h
  · intro P Q S
    dsimp only
    rw [show e (P+Q) S = e P S + e Q S from comm_add hx _ _ _,toMul_add,Units.val_mul]
  · intro P Q S
    dsimp only
    rw [show e P (Q+S) = e P Q + e P S from comm_add' hx _ _ _,toMul_add,Units.val_mul]
  · obtain ⟨ρ,hρ⟩ := torsion_action E p
    intro σ P Q P' Q' hP hQ
    rw [show P' = ρ σ P from Subtype.ext (hP.trans (hρ _ _).symm),
        show Q' = ρ σ Q from Subtype.ext (hQ.trans (hρ _ _).symm)]
    exact comm_map hx σ.toRingEquiv (Point.map (W' := E) σ.toAlgHom)
      (Point.map_injective _) (xrep_galois E σ) (ρ σ) (hρ σ) P Q

end
end TorsionPlanes
namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma no_common [IsAlgClosed K] {A B : K[X]}
    (h : ∀ z : K, A.eval z = 0 → B.eval z ≠ 0) : IsCoprime A B := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K A B]
  intro x
  simpa [← eval_map_algebraMap,or_iff_not_imp_left] using h x

lemma coprime_value {A B : K[X]} (h : IsCoprime A B) (z : K)
    (ha : A.eval z = 0) : B.eval z ≠ 0 := by
  intro hb
  obtain ⟨u,v,h⟩ := h
  have hh := congrArg (eval z) h
  rw [eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,add_zero,eval_one] at hh
  exact zero_ne_one hh

lemma branch_coprime [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] (x : K)
    (h : 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ = 0) :
    x^4-W.b₄*x^2-2*W.b₆*x-W.b₈ ≠ 0 := by
  let y := -(W.a₁*x+W.a₃)/2
  have e : W.toAffine.Equation x y := by
    rw [equation_iff]
    dsimp only [y]
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] at h
    linear_combination -h / 4
  have he := ((nonsingular_iff x y).mp (equation_iff_nonsingular.mp e)).2
  have hn := he.resolve_right (not_not.mpr (by dsimp only [y];ring))
  intro ht
  apply hn
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  dsimp only [y]
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈] at h ht
  linear_combination ht + (2*x+W.a₁^2/4+W.a₂)*h

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

def modelsX (W : WeierstrassCurve K) (n : ℕ) (A B : K[X]) : Prop :=
  IsCoprime A B ∧ B ≠ 0 ∧
  ∀ᶠ P : W.toAffine.Point in cofinite, A.eval (P.xRep 0) = B.eval (P.xRep 0) * (n • P).xRep 0

def sumForm (W : WeierstrassCurve K) (A B : K[X]) :=
  2*A*X*(A+B*X)+C W.b₂*A*X*B+C W.b₄*(A+B*X)*B+C W.b₆*B^2

def prodForm (W : WeierstrassCurve K) (A B : K[X]) :=
  (A*X)^2-C W.b₄*A*X*B-C W.b₆*(A+B*X)*B-C W.b₈*B^2

lemma model_reduce (W : WeierstrassCurve K) (n : ℕ) (A B : K[X]) (hb : B ≠ 0)
    (h : ∀ᶠ P : W.toAffine.Point in cofinite, A.eval (P.xRep 0) = B.eval (P.xRep 0) * (n • P).xRep 0) :
    ∃ U V, modelsX W n U V := by
  let g := GCDMonoid.gcd A B
  have hg : g ≠ 0 := gcd_ne_zero_of_right hb
  have ea : g*(A/g)=A := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have eb : g*(B/g)=B := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  refine ⟨A/g,B/g,isCoprime_div_gcd_div_gcd hb, right_div_gcd_ne_zero hb,?_⟩
  filter_upwards [h,mostly (mostly_x (W := W)) (mostly_eval hg)] with P hP hp
  apply mul_left_cancel₀ hp
  rw [← eval_mul,ea,hP,← mul_assoc,← eval_mul,eb]

lemma model_one (W : WeierstrassCurve K) : modelsX W 1 X 1 :=
  ⟨isCoprime_one_right,one_ne_zero,Eventually.of_forall fun P => by simp⟩

lemma model_two [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ A B, modelsX W 2 A B ∧ max A.natDegree B.natDegree = 4 := by
  let A : K[X] := X^4-C W.b₄*X^2-2*C W.b₆*X-C W.b₈
  let B : K[X] := 4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆
  have hc : IsCoprime B A := by
    apply no_common
    intro x
    simpa [A,B] using branch_coprime W x
  have hB : B ≠ 0 := by
    intro e
    have h := congrArg (fun f : K[X] => f.coeff 3) e
    simp [B,coeff_mul_X] at h
  refine ⟨A,B,⟨hc.symm,hB,?_⟩,?_⟩
  · filter_upwards [mostly_two W,eventually_cofinite_ne 0] with P hP h0
    rw [two_smul] at hP ⊢
    have e := double_identity P h0 hP
    dsimp only at e
    rw [mul_comm] at e;simpa only [A,B,eval_add,eval_mul,eval_ofNat,eval_sub,eval_C,eval_X,eval_pow] using e.symm
  · have h₁ : A.natDegree = 4 := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
      · unfold A;compute_degree
      · simp [A,coeff_mul_X]
    have h₂ : B.natDegree ≤ 4 := by unfold B;compute_degree;decide
    exact max_eq_left (h₂.trans h₁.ge) |>.trans h₁

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma product_identity [CharZero K] (P Q : W.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P+Q ≠ 0) (hd : P-Q ≠ 0) :
    let x := P.xRep 0
    let z := Q.xRep 0
    (P+Q).xRep 0 * (P-Q).xRep 0 * (x-z)^2 = (x*z)^2-W.b₄*x*z-W.b₆*(x+z)-W.b₈ := by
  have h := cross_product P Q hp hq hs hd 0
  dsimp only at h ⊢
  linear_combination h / 4 + W.b_relation / 4

lemma model_add [CharZero K] {n : ℕ} (hn : 2 ≤ n) {A B : K[X]} (h : modelsX W n A B) :
    ∀ᶠ P : W.toAffine.Point in cofinite,
    let x := P.xRep 0
    let y := ((n+1) • P).xRep 0
    let z := ((n-1) • P).xRep 0
    let D := ((A-B*X)^2).eval x
    D ≠ 0 ∧ (sumForm W A B).eval x = D*(y+z) ∧ (prodForm W A B).eval x = D*(y*z) := by
  filter_upwards [h.2.2,mostly (mostly_x (W := W)) (mostly_eval h.2.1),
    mostly_nzero W (n+1) (by omega), mostly_nzero W (n-1) (by omega),
    mostly_nzero W n (by omega),eventually_cofinite_ne 0] with P e hb hp hm h0 hP
  have em : (n-1) • P = n • P - P := by
    rw [eq_sub_iff_add_eq,← succ_nsmul,show n-1+1=n by omega]
  rw [succ_nsmul] at hp
  rw [em] at hm
  have h₁ := both_identity _ _ h0 hP hp hm
  have h₂ := product_identity _ _ h0 hP hp hm
  dsimp only at h₁ h₂ ⊢
  simp only [sumForm,prodForm,eval_sub,eval_pow,eval_add,eval_mul,eval_X,eval_C,
    eval_ofNat,e,em,succ_nsmul]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_sub]
    exact pow_ne_zero 2 (mul_ne_zero hb (dx_diff h0 hP hp hm))
  · linear_combination -((B.eval (P.xRep 0))^2)*h₁
  · linear_combination -((B.eval (P.xRep 0))^2)*h₂

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma model_next [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {n : ℕ} (hn : 2 ≤ n) {A B F G : K[X]} (h : modelsX W n A B)
    (h₁ : modelsX W (n-1) F G) : ∃ U V, modelsX W (n+1) U V := by
  have := infinite_points W
  let D := (A-B*X)^2
  have hd : D ≠ 0 := by
    obtain ⟨P,hP⟩ := (model_add hn h).exists
    exact fun he => hP.1 (by change D.eval _ = _;rw [he,eval_zero])
  apply model_reduce W (n+1) (sumForm W A B * G-D*F) (D*G) (mul_ne_zero hd h₁.2.1)
  filter_upwards [model_add hn h,h₁.2.2] with P hP he
  rw [eval_sub,eval_mul,eval_mul,eval_mul,hP.2.1,he]
  unfold D
  ring

lemma model_eq [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    {A B : K[X]} (h : ∀ᶠ P : W.toAffine.Point in cofinite,
      A.eval (P.xRep 0) = B.eval (P.xRep 0)) : A = B := by
  have := infinite_points W
  by_contra he
  obtain ⟨P,hP,h₀⟩ := (h.and (mostly (mostly_x (W := W))
    (mostly_eval (sub_ne_zero.mpr he)))).exists
  exact h₀ (by rw [eval_sub,hP,sub_self])

lemma model_relations [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {n : ℕ} (hn : 2 ≤ n) {A B F G U V : K[X]} (h : modelsX W n A B)
    (h₁ : modelsX W (n-1) F G) (h₂ : modelsX W (n+1) U V) :
    let D := (A-B*X)^2
    D*(F*V+U*G) = sumForm W A B * (G*V) ∧
    D*(F*U) = prodForm W A B * (G*V) := by
  constructor
  · apply model_eq W
    filter_upwards [model_add hn h,h₁.2.2,h₂.2.2] with P hP hf hu
    simp only [eval_mul,eval_add,hP.2.1,hf,hu]
    ring
  · apply model_eq W
    filter_upwards [model_add hn h,h₁.2.2,h₂.2.2] with P hP hf hu
    simp only [eval_mul,hP.2.2,hf,hu]
    ring

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma common_multiple [IsAlgClosed K] {D H J L : K[X]}
    (h : ∀ z, D.eval z = 0 → H.eval z = 0 → J.eval z ≠ 0)
    (a : D ∣ H*L) (b : D ∣ J*L) : D ∣ L := by
  have e : IsCoprime D (EuclideanDomain.gcd H J) := by
    refine no_common fun z hz hu => ?_
    exact h z hz (IsRoot.dvd hu (EuclideanDomain.gcd_dvd_left H J))
      (IsRoot.dvd hu (EuclideanDomain.gcd_dvd_right H J))
  apply e.dvd_of_dvd_mul_left
  rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm H,mul_right_comm J]
  exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)

lemma forms_clear [CharZero K] [W.IsElliptic] {A B : K[X]} (hc : IsCoprime A B)
    (z : K) (h : ((A-B*X)^2).eval z = 0) (hs : (sumForm W A B).eval z = 0) :
    (prodForm W A B).eval z ≠ 0 := by
  simp only [eval_pow,eval_sub,eval_mul,eval_X,sq_eq_zero_iff,sub_eq_zero] at h
  have hb : B.eval z ≠ 0 := by
    intro he
    exact coprime_value hc z (by rw [h,he,zero_mul]) he
  simp only [sumForm,eval_add,eval_pow,eval_mul,eval_X,eval_C,eval_ofNat,h] at hs
  have he : 4*z^3+W.b₂*z^2+2*W.b₄*z+W.b₆ = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    rw [mul_zero]
    linear_combination hs
  intro ht
  simp only [prodForm,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C,h] at ht
  apply branch_coprime W z he
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  rw [mul_zero]
  linear_combination ht

lemma prod_height (W : WeierstrassCurve K) (A B : K[X]) (ha : A ≠ 0)
    (h : B.natDegree ≤ A.natDegree) :
    (prodForm W A B).natDegree = 2*A.natDegree+2 := by
  have h1 : (C W.b₄*A*X*B).natDegree < 2*A.natDegree+2 := by
    have he := natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_C_mul_le W.b₄ A) (natDegree_X (R := K)).le) h
    exact he.trans_lt (by omega)
  have h2 : (C W.b₆*(A+B*X)*B).natDegree < 2*A.natDegree+2 := by
    have ht := natDegree_mul_le_of_le h (natDegree_X (R := K)).le
    have hs := natDegree_add_le A (B*X)
    have he := natDegree_mul_le_of_le ((natDegree_C_mul_le W.b₆ _).trans hs) h
    exact he.trans_lt (by omega)
  have h3 : (C W.b₈*B^2).natDegree < 2*A.natDegree+2 :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_pow]; omega)
  have h0 : ((A*X)^2).natDegree = 2*A.natDegree+2 := by
    rw [natDegree_pow,natDegree_mul_X ha]; omega
  have H1 := (natDegree_sub_eq_left_of_natDegree_lt (h1.trans_eq h0.symm)).trans h0
  have H2 := (natDegree_sub_eq_left_of_natDegree_lt (h2.trans_eq H1.symm)).trans H1
  exact (natDegree_sub_eq_left_of_natDegree_lt (h3.trans_eq H2.symm)).trans H2

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma model_height [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {n : ℕ} (hn : 2 ≤ n) {A B F G U V : K[X]} (h : modelsX W n A B)
    (h₁ : modelsX W (n-1) F G) (h₂ : modelsX W (n+1) U V)
    (h₀ : 0 < max A.natDegree B.natDegree) :
    2*max A.natDegree B.natDegree + 2 ≤
    max F.natDegree G.natDegree + max U.natDegree V.natDegree := by
  have := infinite_points W
  obtain ⟨e₁,e₂⟩ := model_relations hn h h₁ h₂
  have hg := mul_ne_zero h₁.2.1 h₂.2.1
  let D := (A-B*X)^2
  have hd : D ∣ G*V :=
    common_multiple (forms_clear (W := W) h.1) ⟨_,e₁.symm⟩ ⟨_,e₂.symm⟩
  have le := natDegree_le_of_dvd hd hg
  by_cases hle : A.natDegree < B.natDegree
  · have h' : A.natDegree < (B*X).natDegree := by rw [natDegree_mul_X h.2.1];omega
    unfold D at le
    rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt h',natDegree_mul_X h.2.1,
      natDegree_mul h₁.2.1 h₂.2.1] at le
    omega
  have ha : A ≠ 0 := by intro he;rw [he,natDegree_zero] at h₀ hle; omega
  have he := prod_height W A B ha (le_of_not_gt hle)
  have hp' : prodForm W A B ≠ 0 := by intro e;rw [e,natDegree_zero] at he;omega
  have ht : ((prodForm W A B)*(G*V)).natDegree ≤ D.natDegree + (F*U).natDegree := by
    rw [← e₂]
    exact natDegree_mul_le
  rw [natDegree_mul hp' hg,he] at ht
  have ht' : (F*U).natDegree ≤ F.natDegree + U.natDegree := natDegree_mul_le
  omega

lemma large_models [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (hn : 0 < n) : ∃ A B F G,
    modelsX W n A B ∧ modelsX W (n+1) F G ∧
    n^2 ≤ max A.natDegree B.natDegree ∧
    max A.natDegree B.natDegree + (2*n+1) ≤ max F.natDegree G.natDegree := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨A,B,h,h'⟩ := model_two W
    exact ⟨X,1,A,B,model_one W,h,by simp,by rw [h'];simp⟩
  | succ n hn ih =>
    obtain ⟨F,G,A,B,h₁,h,hl,hd⟩ := ih
    have he : modelsX W (n+1-1) F G := h₁
    obtain ⟨U,V,h₂⟩ := model_next (by omega) h he
    have hh := model_height (by omega) h he h₂ (by omega)
    refine ⟨A,B,U,V,h,h₂,?_,by omega⟩
    rw [add_sq];omega

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma wronskian_ne [CharZero K] {A B : K[X]} (h : IsCoprime A B)
    (hl : 0 < max A.natDegree B.natDegree) :
    derivative A * B - A * derivative B ≠ 0 := by
  intro he
  have e := sub_eq_zero.mp he
  have ha : derivative A = 0 := by
    by_contra hn
    have hd : A ∣ derivative A := h.dvd_of_dvd_mul_right ⟨_,e⟩
    exact (natDegree_derivative_lt (mt derivative_eq_zero.mpr hn)).not_ge
      (natDegree_le_of_dvd hd hn)
  have hb' : derivative B = 0 := by
    by_contra hn
    have hd : B ∣ derivative B := h.symm.dvd_of_dvd_mul_left (by rw [← e];exact dvd_mul_left _ _)
    exact (natDegree_derivative_lt (mt derivative_eq_zero.mpr hn)).not_ge
      (natDegree_le_of_dvd hd hn)
  rw [derivative_eq_zero.mp ha,derivative_eq_zero.mp hb'] at hl
  omega

lemma generic_height [Infinite K] (A B : K[X]) :
    ∀ᶠ y in cofinite, (A-C y*B).natDegree = max A.natDegree B.natDegree := by
  let d := max A.natDegree B.natDegree
  filter_upwards [eventually_cofinite_ne (A.coeff d/B.coeff d)] with y hy
  refine le_antisymm (natDegree_sub_le_of_le le_rfl (natDegree_C_mul_le _ _)) ?_
  by_cases hd : d = 0
  · exact hd.le.trans (Nat.zero_le _)
  apply le_natDegree_of_ne_zero
  rw [coeff_sub,coeff_C_mul]
  intro he
  by_cases h : B.coeff d = 0
  · have ha : A.coeff d = 0 := by rw [sub_eq_zero.mp he,h,mul_zero]
    rcases le_total A.natDegree B.natDegree with h'|h'
    · have e : d = B.natDegree := max_eq_right h'
      rw [e,← leadingCoeff,leadingCoeff_eq_zero] at h
      exact hd (by rw [e,h,natDegree_zero])
    · have e : d = A.natDegree := max_eq_left h'
      rw [e,← leadingCoeff,leadingCoeff_eq_zero] at ha
      exact hd (by rw [e,ha,natDegree_zero])
  exact hy ((eq_div_iff h).mpr (sub_eq_zero.mp he).symm)

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma distinct_fiber [CharZero K] [IsAlgClosed K] {A B : K[X]} (hc : IsCoprime A B)
    (hl : 0 < max A.natDegree B.natDegree) {P : K → Prop} (hp : ∀ᶠ x in cofinite, P x) :
    ∃ (y : K) (s : Finset K), s.card = max A.natDegree B.natDegree ∧
    ∀ x ∈ s, P x ∧ B.eval x ≠ 0 ∧ A.eval x = y*B.eval x := by
  let H := derivative A * B - A * derivative B
  have hf := eventually_cofinite.mp (hp.and (mostly_eval (wronskian_ne hc hl)))
  have ht : ∀ᶠ y in cofinite, ∀ x ∈ {z | ¬(P z ∧ H.eval z ≠ 0)}, y ≠ A.eval x / B.eval x :=
    (eventually_all_finite hf).mpr fun x _ => eventually_cofinite_ne _
  obtain ⟨y,hy,hd⟩ := (ht.and (generic_height A B)).exists
  let F := A-C y*B
  have hn : F ≠ 0 := by
    intro he
    change F.natDegree = _ at hd
    rw [he,natDegree_zero] at hd
    exact hl.ne hd
  have h (x : K) (hx : F.eval x = 0) :
      (P x ∧ H.eval x ≠ 0) ∧ B.eval x ≠ 0 ∧ A.eval x = y*B.eval x := by
    rw [show F = A-C y*B from rfl,eval_sub,eval_mul,eval_C,sub_eq_zero] at hx
    have hb : B.eval x ≠ 0 := fun he => coprime_value hc x (by rw [hx,he,mul_zero]) he
    exact ⟨by_contra fun he => hy x he ((eq_div_iff hb).mpr hx.symm),hb,hx⟩
  have hs : F.Separable := by
    rw [separable_def]
    apply no_common
    intro x hx he
    obtain ⟨⟨_,he₁⟩,_,he₂⟩ := h x hx
    apply he₁
    rw [show F = A-C y*B from rfl,derivative_sub,derivative_C_mul,eval_sub,eval_mul,eval_C,
      sub_eq_zero] at he
    unfold H
    rw [eval_sub,eval_mul,eval_mul,he,he₂]
    ring
  refine ⟨y,F.roots.toFinset,?_,fun x hx => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),IsAlgClosed.card_roots_eq_natDegree]
    exact hd
  · have hh := h x ((mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
    exact ⟨hh.1.1,hh.2⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma torsion_lower [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (n : ℕ) (hn : 0 < n) [Finite (AddSubgroup.torsionBy W.toAffine.Point (n:ℤ))] :
    n^2 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n:ℤ)) := by
  obtain ⟨A,B,_,_,h,_,hl,_⟩ := large_models W n hn
  let good := fun P : W.toAffine.Point =>
    A.eval (P.xRep 0) = B.eval (P.xRep 0) * (n • P).xRep 0 ∧ n • P ≠ 0
  let Xp := fun P : W.toAffine.Point => P.xRep 0
  let bad := Xp '' {x | ¬good x}
  have he : ∀ᶠ x in cofinite, x ∉ bad := by
    rw [eventually_cofinite]
    simp only [not_not]
    exact (eventually_cofinite.mp (h.2.2.and (mostly_nzero W n hn))).image Xp
  obtain ⟨y,s,hs,hf⟩ := distinct_fiber h.1 ((pow_pos hn 2).trans_le hl) he
  obtain ⟨R,hr,hy⟩ := x_onto W y
  have key (x : s) : ∃ P : W.toAffine.Point, n • P = R ∧ P.xRep 0 = x.val := by
    obtain ⟨hx,hb,ha⟩ := hf _ x.property
    obtain ⟨P,_,hp⟩ := x_onto W x.val
    have hP : good P := by_contra fun h' => hx ⟨P,h',hp⟩
    have h' := hP.1
    rw [hp,ha,mul_comm y,mul_right_inj' hb] at h'
    rcases opposite_of_x hr hP.2 (hy.trans h') with e|e
    · exact ⟨P,e.symm,hp⟩
    exact ⟨-P,by rw [smul_neg,← e],by rw [Point.xRep_neg,hp]⟩
  choose Q hQ hX using key
  obtain ⟨T,hT⟩ := divisible_points W n hn R
  let f : s → AddSubgroup.torsionBy W.toAffine.Point (n:ℤ) :=
    fun x => ⟨Q x - T,AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [smul_sub,hQ,hT,sub_self])⟩
  have hi : Function.Injective f := by
    intro a b he
    have hq : Q a-T = Q b-T := congrArg Subtype.val he
    have hh : Q a = Q b := sub_left_inj.mp hq
    exact Subtype.ext ((hX a).symm.trans ((congrArg Xp hh).trans (hX b)))
  have hle := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,hs] at hle
  exact hl.trans hle

lemma torsion_count [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p:ℤ)) = p^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf,hc⟩ := points_le_sq W hp2
  exact le_antisymm hc (torsion_lower W p hp.pos)

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open WeierstrassCurve Affine Polynomial Filter
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {f : V →+ W.toAffine.Point} {x : W.toAffine.Point}

lemma torsion_pairing (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ)
    (hp : p.Prime) (hp2 : 2 < p) :
    ∃ e : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AlgebraicClosure ℚ),
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) P Q (P' Q' : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q' := by
  have : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  exact known_card_pairing E p hp hp2 (torsion_count (E.baseChange (AlgebraicClosure ℚ)) p hp hp2)

end
end TorsionPlanes

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.H1 := by
  intro E h p hp hp2
  exact TorsionPlanes.torsion_pairing E p hp (by omega)
