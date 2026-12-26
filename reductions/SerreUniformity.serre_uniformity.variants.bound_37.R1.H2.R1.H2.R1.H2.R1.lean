import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1

/-!
# Power sums, joint degrees, and a test at each pole of j

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source for the explicit question: P. Lemos, introduction,
https://arxiv.org/pdf/1702.01985#page=1

For p = 2m+1 the recurrence describes x-coordinates of p-torsion
in a rational normalization which removes twists. The three tasks are

* H1: on a line, some power sum is irrational. The sum is over units
  modulo p. Indices a and p-a give the same entry in the recurrence.
  An invariant line would give rationality of every such sum.
* H2: two first entries together generate an extension of degree
  greater than 2(p²-1). This is needed only on a set of rational j
  cut down by explicit congruences and a perfect-power condition.
* H3: the local sieve for a prime-to-p image. I have a separate
  Lean proof, SerreKummer.lean at 33a5bea1d648e8dc7d6a7016c9990ec013e0b0da.
  It proves that j is a p-th power in every completion where j has a pole.

The argument accounts for the determinant using the alternating
pairing from differences of line products. It bounds the order of
prime-to-p subgroups by counting commuting pairs and centralizers.
An element of order p and a second direction give the shears needed
for surjectivity. The proof works throughout the interval regardless
of how the large cutoff is obtained.

This uses my coordinate lemmas from #374468 and the pairing and
centralizer arguments from #374774. The local proof is independent
of the Galois image classification and the pairing.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1_H2_R1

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

lemma dx_diff {x s : W.toAffine.Point} (h : x ≠ 0) (hs : s ≠ 0)
    (hp : x+s ≠ 0) (hm : x-s ≠ 0) : x.xRep 0 - s.xRep 0 ≠ 0 :=
  sub_ne_zero.mpr fun he => (opposite_of_x h hs he).elim
    (fun e => hm (sub_eq_zero.mpr e)) (fun e => hp (eq_neg_iff_add_eq_zero.mp e))

/- On any embedded torsion plane, finite differences of the line
polynomials give an alternating pairing. All constructions are local
to the fixed plane, so we need no additional assumptions on the curve. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma pair_core [Fintype V] [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (f : V →+ W.toAffine.Point) (hf : Function.Injective f)
    (hc : Nat.card V = p^2) (hp2 : 2 < p) :
    ∃ e : V → V → K,
      (∀ v, e v v = 1) ∧ (∃ v w, e v w ≠ 1) ∧
      (∀ v w t, e (v+w) t = e v t * e w t) ∧
      (∀ v w t, e v (w+t) = e v w * e v t) ∧
      ∀ (σ : K ≃+* K) (φ : W.toAffine.Point →+ W.toAffine.Point),
        Function.Injective φ → (∀ z, σ (z.xRep 0) = (φ z).xRep 0) →
        ∀ r : V ≃ₗ[ZMod p] V, (∀ v, f (r v) = φ (f v)) →
          ∀ v w, σ (e v w) = e (r v) (r w) := by
  have := infinite_points W

  let logU (x : K) : Additive Kˣ :=
    if hx : x ≠ 0 then Additive.ofMul (Units.mk0 x hx) else 0

  have logU_back {x : K} (hx : x ≠ 0) : ((logU x).toMul : K) = x := by
    unfold logU; rw [dif_pos hx]; rfl

  have logU_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
      logU (x*y) = logU x + logU y := by
    unfold logU; rw [dif_pos (mul_ne_zero hx hy),dif_pos hx,dif_pos hy]
    apply Additive.toMul.injective; apply Units.ext; rfl

  let dx (x s : W.toAffine.Point) : Additive Kˣ :=
    if s = 0 then 0 else logU (x.xRep 0 - s.xRep 0)

  have dx_cross (x s t : W.toAffine.Point)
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

  let clearAt (f : V →+ W.toAffine.Point) (x : W.toAffine.Point) := ∀ v, x+f v ≠ 0

  have clearZero {x : W.toAffine.Point} (h : clearAt f x) : x ≠ 0 := by simpa using h 0

  have clearPlus {x : W.toAffine.Point} (h : clearAt f x) (v : V) : clearAt f (x+f v) := by
    intro w
    simpa only [map_add,add_assoc] using h (v+w)

  have clearMinus {x : W.toAffine.Point} (h : clearAt f x) (v : V) : clearAt f (x-f v) := by
    simpa only [map_neg,sub_eq_add_neg] using clearPlus h (-v)

  have clearNeg {x : W.toAffine.Point} (h : clearAt f x) : clearAt f (-x) := by
    intro w
    rw [show -x+f w = -(x-f w) by abel];exact neg_ne_zero.mpr (clearZero (clearMinus h w))

  have mostly_clear (f : V →+ W.toAffine.Point) :
      ∀ᶠ x in cofinite, clearAt f x := by
    unfold clearAt
    rw [eventually_all]
    intro v
    filter_upwards [eventually_cofinite_ne (-(f v))] with x hx
    exact fun h => hx (eq_neg_iff_add_eq_zero.mpr h)

  let lineSum
      (f : V →+ W.toAffine.Point) (v : V) (x : W.toAffine.Point) : Additive Kˣ :=
    ∑ i : ZMod p, dx x (f (i • v))

  let stepU
      (f : V →+ W.toAffine.Point) (v : V) (x : W.toAffine.Point) :=
    lineSum f v (x+f v) - lineSum f v x

  let diffU
      (f : V →+ W.toAffine.Point) (v w : V) (x : W.toAffine.Point) :=
    stepU f v (x+f w) + stepU f w x - stepU f (v+w) x

  have sum_cross {x : W.toAffine.Point} (s : W.toAffine.Point)
      (h : clearAt f x) (ha : clearAt f (x+s)) (hb : clearAt f (x-s)) (v : V) :
      lineSum f v (x+s) + lineSum f v (x-s) - (lineSum f v x + lineSum f v x) =
      (∑ i : ZMod p, dx (x+f (i • v)) s) + (∑ i : ZMod p, dx (x-f (i • v)) s)
        - (p • dx x s + p • dx x s) := by
    have e := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i (_ : i ∈ (Finset.univ : Finset (ZMod p))) =>
        dx_cross x s (f (i • v)) (clearZero h) (clearZero ha) (clearZero hb) (h _) (clearZero (clearMinus h _))
          (ha _) (clearZero (clearMinus ha _)) (hb _) (clearZero (clearMinus hb _)))
    simpa only [lineSum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,ZMod.card,smul_add] using e

  have step_cross {x : W.toAffine.Point} (s : W.toAffine.Point)
      (h : clearAt f x) (ha : clearAt f (x+s)) (hb : clearAt f (x-s)) (v : V) :
      stepU f v (x+s) + stepU f v (x-s) - (stepU f v x + stepU f v x) =
      (p • dx x s + p • dx x s) - (p • dx (x+f v) s + p • dx (x+f v) s) := by
    have he := sum_cross s (clearPlus h v)
      (by rw [add_right_comm];exact clearPlus ha v)
      (by rw [show x+f v-s=x-s+f v by abel];exact clearPlus hb v) v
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
    have e := sum_cross s h ha hb v
    rw [show ∀ a b c d e f : Additive Kˣ, a-b+(c-d)-(e-f+(e-f)) =
      (a+c-(e+e))-(b+d-(f+f)) by intros;abel,he,e]
    abel

  have diff_cross {x : W.toAffine.Point} (s : W.toAffine.Point)
      (h : clearAt f x) (ha : clearAt f (x+s)) (hb : clearAt f (x-s)) (v w : V) :
      diffU f v w (x+s) + diffU f v w (x-s) =
      diffU f v w x + diffU f v w x := by
    have he := step_cross s (clearPlus h w)
      (by rw [add_right_comm];exact clearPlus ha w)
      (by rw [show x+f w-s=x-s+f w by abel];exact clearPlus hb w) v
    rw [add_right_comm x (f w) s,show x+f w-s=x-s+f w by abel,add_right_comm x (f w) (f v),
      add_assoc x (f v) (f w),← map_add] at he
    unfold diffU
    rw [← sub_eq_zero]
    have hw := step_cross s h ha hb w
    have hv := step_cross s h ha hb (v+w)
    rw [show ∀ a b c d e f g h i : Additive Kˣ,
      a+b-c+(d+e-f)-(g+h-i+(g+h-i)) = (a+d-(g+g))+(b+e-(h+h))-(c+f-(i+i))
      by intros;abel,he,hw,hv]
    abel

  have sum_step (f : V →+ W.toAffine.Point) (x : W.toAffine.Point) (v w : V) :
      (∑ u, stepU f v (x+f u+f w)) = 0 := by
    unfold stepU
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    apply Fintype.sum_equiv (Equiv.addRight v)
    intro i
    simp [Equiv.addRight]
    congr 1
    abel

  have diff_order {x : W.toAffine.Point} (h : clearAt f x) (v w : V) :
      (2 * Fintype.card V) • diffU f v w x = 0 := by
    have H : ∑ u, diffU f v w (x+f u) = 0 := by
      have e (t : V) : ∑ u, stepU f t (x+f u) = 0 := by
        simpa only [map_zero,add_zero] using sum_step f x t 0
      simp only [diffU,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_step,e,
        add_zero,sub_zero]
    have H' : ∑ u, diffU f v w (x-f u) = 0 := by
      refine Eq.trans ?_ H
      exact Fintype.sum_equiv (Equiv.neg V) _ _ fun u => by
        simp only [Equiv.neg_apply, map_neg,sub_eq_add_neg]
    have eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      fun u (_ : u ∈ (Finset.univ : Finset V)) =>
        diff_cross (f u) h (clearPlus h u) (clearMinus h u) v w
    rw [Finset.sum_add_distrib,H,H',Finset.sum_const,Finset.card_univ,add_zero] at eq
    rw [mul_comm,mul_smul,two_smul,← eq]

  have diff_constant {x : W.toAffine.Point}
      {y : W.toAffine.Point} (h : clearAt f x) (k : clearAt f y) (v w : V) :
      diffU f v w x = diffU f v w y := by
    exact constant_affine (mostly_clear f) (fun _ s a b c => diff_cross s a b c v w)
      (2*Fintype.card V) (by positivity) (fun _ e => diff_order e v w) _ _ h k

  let commU (f : V →+ W.toAffine.Point)
      (x : W.toAffine.Point) (v w : V) := diffU f v w x - diffU f w v x

  have diff_cocycle {x : W.toAffine.Point}
      (h : clearAt f x) (v w t : V) :
      diffU f v w x + diffU f (v+w) t x =
        diffU f w t x + diffU f v (w+t) x := by
    rw [diff_constant h (clearPlus h t) v w]
    unfold diffU
    rw [map_add,← add_assoc x (f w),add_right_comm x (f t) (f w),add_assoc v w t]
    abel

  have comm_add {x : W.toAffine.Point}
      (h : clearAt f x) (v w t : V) :
      commU f x (v+w) t = commU f x v t + commU f x w t := by
    have a := diff_cocycle h v w t
    have b := diff_cocycle h t v w
    have c := diff_cocycle h v t w
    rw [add_comm v t,add_comm t w] at c
    unfold commU
    rw [eq_sub_of_add_eq' a,← sub_eq_of_eq_add' b,← sub_eq_of_eq_add' c]
    abel

  have comm_add' {x : W.toAffine.Point}
      (h : clearAt f x) (v w t : V) :
      commU f x v (w+t) = commU f x v w + commU f x v t := by
    have a (z : V) : commU f x v z = -commU f x z v := by
      unfold commU
      rw [neg_sub]
    rw [a,a w,a t,comm_add h,neg_add]

  have diff_neg (f : V →+ W.toAffine.Point) (x : W.toAffine.Point) (v w : V) :
      diffU f w v (-(x+f (v+w))) = -diffU f v w x := by
    have he (z : W.toAffine.Point) (u : V) : lineSum f u (-z) = lineSum f u z := by
      simp only [lineSum,dx,Point.xRep_neg]
    unfold diffU stepU
    rw [map_add f v w,map_add f w v,
      show -(x+(f v+f w))+f v+f w = -x by abel,
      show -(x+(f v+f w))+f v = -(x+f w) by abel,
      show -(x+(f v+f w))+(f w+f v) = -x by abel,add_comm w v,add_assoc x (f w) (f v),
      add_comm (f w) (f v)]
    simp only [he]
    abel

  have trivial_diff {x : W.toAffine.Point}
      (h : clearAt f x) (hc : Nat.card V = p^2) (ho : Odd p)
      (v w : V) (e : commU f x v w = 0) : diffU f v w x = 0 := by
    have hd : (2:ℕ) • diffU f v w x = 0 := by
      have he := (sub_eq_zero.mp e).trans ((diff_constant h (clearNeg (clearPlus h (v+w))) w v).trans
        (diff_neg f x v w))
      rw [two_smul,← eq_neg_iff_add_eq_zero]; exact he
    have hh : (Fintype.card V) • diffU f v w x = 0 := by
      rw [← Finset.card_univ,← Finset.sum_const]
      rw [Finset.sum_congr rfl (fun (u : V) _ => diff_constant h (clearPlus h u) v w)]
      have H (t : V) : ∑ u, stepU f t (x+f u) = 0 := by
        simpa only [map_zero,add_zero] using sum_step f x t 0
      simp only [diffU,Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_step,H,
        add_zero,sub_zero]
    obtain ⟨k,hk⟩ := ho.pow (n := 2)
    rw [← Nat.card_eq_fintype_card,hc,hk,add_smul,mul_comm 2 k,mul_smul,hd,smul_zero,
      zero_add,one_smul] at hh
    exact hh

  let linePoly (f : V →+ W.toAffine.Point)
      (v : V) : K[X] := ∏ i ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (X - C ((f (i • v)).xRep 0))

  have line_degree_lt (f : V →+ W.toAffine.Point) (v : V) :
      (linePoly f v).natDegree < p := by
    apply (natDegree_prod_le _ _).trans_lt
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
    exact Nat.sub_lt hp.out.pos Nat.one_pos

  have line_root (f : V →+ W.toAffine.Point) (v : V) :
      (linePoly f v).eval ((f v).xRep 0) = 0 := by
    unfold linePoly; rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_univ _⟩)
    simp

  have other_line (hf : Function.Injective f) {v w : V}
      (hi : LinearIndependent (ZMod p) ![v,w]) :
      (linePoly f w).eval ((f v).xRep 0) ≠ 0 := by
    unfold linePoly; rw [eval_prod]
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

  have line_value {x : W.toAffine.Point} (hf : Function.Injective f) (h : clearAt f x)
      {v : V} (hv : v ≠ 0) :
      ((lineSum f v x).toMul : K) = (linePoly f v).eval (x.xRep 0) := by
    unfold linePoly lineSum; rw [eval_prod,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [zero_smul,map_zero,show dx x 0 = 0 by simp [dx],add_zero,
      toMul_sum,Units.coe_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h0 : f (i • v) ≠ 0 := by
      rw [ne_eq,← map_zero f,hf.eq_iff]
      exact smul_ne_zero (Finset.mem_erase.mp hi).1 hv
    unfold dx; rw [if_neg h0,logU_back (dx_diff (clearZero h) h0 (h _) (clearZero (clearMinus h _))),
      eval_sub,eval_X,eval_C]

  have orbit_inj {x : W.toAffine.Point} (hf : Function.Injective f) (h : clearAt f x) (hx : clearAt f (x+x)) :
      Function.Injective fun u => (x+f u).xRep 0 := by
    intro u v huv
    rcases opposite_of_x (h u) (h v) huv with he|he
    · exact hf (add_left_cancel he)
    · exact (hx (u+v) (by rw [map_add,add_add_add_comm];exact eq_neg_iff_add_eq_zero.mp he)).elim

  have ratio_impossible {x : W.toAffine.Point} (hf : Function.Injective f) (h : clearAt f x)
      (hx : clearAt f (x+x)) (hc : Nat.card V = p^2) {v w : V}
      (hi : LinearIndependent (ZMod p) ![v,w]) {c : K}
      (he : ∀ u, (linePoly f w).eval ((x+f u).xRep 0) =
        c * (linePoly f v).eval ((x+f u).xRep 0)) : False := by
    have hh : p ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ,← Nat.card_eq_fintype_card,hc]
      exact Nat.le_self_pow (by decide) p
    have e : linePoly f w = c • linePoly f v := by
      apply eq_of_degrees_lt_of_eval_index_eq _ (orbit_inj hf h hx).injOn
      · exact degree_le_natDegree.trans_lt (by exact_mod_cast (line_degree_lt f w).trans_le hh)
      · apply degree_le_natDegree.trans_lt
        have hh' := (natDegree_smul_le c (linePoly f v)).trans_lt ((line_degree_lt f v).trans_le hh)
        exact_mod_cast hh'
      intro u _
      rw [eval_smul]
      exact he u
    apply other_line hf hi
    rw [e,eval_smul,line_root,smul_zero]

  have normalized_line (x : W.toAffine.Point)
      (hf : Function.Injective f) (h : clearAt f x)
      (he : ∀ v w, diffU f v w x = 0) {v : V} (hv : v ≠ 0) (u : V) :
      (linePoly f v).eval ((x+f (u+v)).xRep 0) / ((stepU f (u+v) x).toMul : K) =
      (linePoly f v).eval ((x+f u).xRep 0) / ((stepU f u x).toMul : K) := by
    have e : lineSum f v (x+f (u+v)) - stepU f (u+v) x =
        lineSum f v (x+f u) - stepU f u x := by
      have h' := sub_eq_zero.mp (he v u)
      rw [add_comm v u] at h'
      rw [map_add,← add_assoc,← h']
      unfold stepU
      abel
    rw [← line_value hf (clearPlus h _) hv,← line_value hf (clearPlus h _) hv]
    simpa only [sub_eq_add_neg,toMul_add,toMul_neg,Units.val_mul,Units.val_inv_eq_inv_val,
      div_eq_mul_inv] using congrArg (fun t : Additive Kˣ => (t.toMul : K)) e

  have comm_ne {x : W.toAffine.Point}
      (hf : Function.Injective f) (h : clearAt f x) (hx : clearAt f (x+x))
      (hc : Nat.card V = p^2) (ho : Odd p) : ∃ v w, commU f x v w ≠ 0 := by
    by_contra! H
    have he (v w : V) := trivial_diff h hc ho v w (H v w)
    obtain ⟨d,hd,hi⟩ := directions (p := p) hc
    let P := fun i => linePoly f (d i)
    obtain ⟨g,hg,i,hgi⟩ := many_polys P p (by simp [ZMod.card]) (fun _ => line_degree_lt _ _)
    let y := fun u => (x + f u).xRep 0
    let G := fun u => ((stepU f u x).toMul : K)
    let F := fun j u => g j * ((P j).eval (y u) / G u)
    have hF (j u) : F j (u+d j) = F j u :=
      congrArg (g j * ·) (normalized_line x hf h he (hd j) u)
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
      exact (line_value hf (clearPlus h 0) (hd i)) ▸ Units.ne_zero _
    obtain ⟨j,hji,hgj⟩ : ∃ j, j ≠ i ∧ g j ≠ 0 := by
      by_contra! hn
      have h' := hS 0
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [F,hn j hj]) (by simp)] at h'
      exact mul_ne_zero hgi h₀ h'
    refine ratio_impossible hf h hx hc (hi i j (Ne.symm hji))
      (c := ((P j).eval (y 0) / G 0) / ((P i).eval (y 0) / G 0)) (fun u => ?_)
    change (P j).eval (y u) = _ * (P i).eval (y u)
    rw [ha j hgj u,ha i hgi u,← mul_assoc,div_mul_cancel₀ _ h₀]

  have comm_map {x : W.toAffine.Point}
      (h : clearAt f x) (σ : K ≃+* K) (φ : W.toAffine.Point →+ W.toAffine.Point)
      (hφ : Function.Injective φ)
      (hx : ∀ z, σ (z.xRep 0) = (φ z).xRep 0)
      (r : V ≃ₗ[ZMod p] V) (hr : ∀ v, f (r v) = φ (f v)) (v w : V) :
      σ ((commU f x v w).toMul : K) = ((commU f x (r v) (r w)).toMul : K) := by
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
      unfold dx; rw [if_neg hz,if_neg hm,← hx,← hx,← map_sub]
      by_cases he : y.xRep 0 - z.xRep 0 = 0
      · simp [he,logU]
      unfold logU; rw [dif_pos he,dif_pos ((map_ne_zero_iff σ σ.injective).mpr he)]
      apply Additive.toMul.injective
      apply Units.ext
      rfl
    have hl (u y) : g (lineSum f u y) = lineSum f (r u) (φ y) := by
      unfold lineSum
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hd,← hr,map_smul]
    have hs (u y) : g (stepU f u y) = stepU f (r u) (φ y) := by
      unfold stepU
      rw [map_sub,hl,hl,map_add,hr]
    have he (u t) : g (diffU f u t x) = diffU f (r u) (r t) x := by
      rw [diff_constant h ho (r u) (r t)]
      unfold diffU
      rw [map_sub,map_add,hs,hs,hs,map_add,hr,map_add]
    have eq : g (commU f x v w) = commU f x (r v) (r w) := by
      unfold commU;rw [map_sub,he,he]
    exact congrArg (fun t : Additive Kˣ => (t.toMul : K)) eq

  obtain ⟨x,hx,h₂⟩ := ((mostly_clear f).and
    (mostly (mostly_mul 2 (by decide)) (mostly_clear f))).exists
  rw [two_smul] at h₂
  let e := commU f x
  refine ⟨fun P Q => ((e P Q).toMul : K),?_,?_,?_,?_,?_⟩
  · intro P
    simp [e,commU]
  · obtain ⟨P,Q,he⟩ := comm_ne hf hx h₂ hc (hp.out.odd_of_ne_two (by omega))
    refine ⟨P,Q,fun h => he ?_⟩
    apply Additive.toMul.injective
    exact Units.ext h
  · intro P Q S
    dsimp only
    rw [show e (P+Q) S = e P S + e Q S from comm_add hx _ _ _,toMul_add,Units.val_mul]
  · intro P Q S
    dsimp only
    rw [show e P (Q+S) = e P Q + e P S from comm_add' hx _ _ _,toMul_add,Units.val_mul]
  · intro σ φ hφ hφ' r hr v w
    exact comm_map hx σ φ hφ hφ' r hr v w

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

set_option maxHeartbeats 450000 in
lemma central_weights {n z m : ℕ} (hz : 0 < z) (hm : 30*z ≤ m)
    (L : List ℕ) (hs : L.sum = 2*(n-z)) (hn : z ≤ n)
    (h : ∀ w ∈ L, ∃ a k, 2 ≤ a ∧ a*z ≤ m ∧ n = a*k ∧ w+k = n) :
    n ≤ 2*m := by
  by_contra! ht
  have hw : ∀ w ∈ L, n ≤ 2*w ∧ w+2*z < n ∧
      (2*w = n ∨ 3*w = 2*n ∨ 4*w = 3*n ∨ 5*w = 4*n ∨ 5*n ≤ 6*w) := by
    intro w he
    obtain ⟨a,k,ha,ha',e,hk⟩ := h w he
    have hb := Nat.mul_le_mul_right k ha
    have hh : 2*z < k := by
      by_contra! h'
      have h'' := Nat.mul_le_mul_left a h'
      rw [mul_left_comm] at h''
      omega
    refine ⟨by omega,by omega,?_⟩
    by_cases hc : 6 ≤ a
    · have h₁ := Nat.mul_le_mul_right k hc
      omega
    interval_cases a <;> omega
  have hlen : L.length*n ≤ 2*L.sum := by
    have general (s : List ℕ) (hs' : ∀ w ∈ s, n ≤ 2*w) : s.length*n ≤ 2*s.sum := by
      induction s with
      | nil => simp
      | cons x xs ih =>
        have e := ih fun w he => hs' w (by simp [he])
        have he := hs' x (by simp)
        rw [List.length_cons,add_mul,one_mul,List.sum_cons]
        omega
    exact general L fun w h' => (hw w h').1
  have h3 : L.length < 4 := by
    by_contra! h'
    have he := Nat.mul_le_mul_right n h'
    omega
  clear h hlen
  match L with
  | [] => simp at hs;omega
  | [a] => simp only [List.sum_cons,List.sum_nil,add_zero] at hs;have := hw a (by simp);omega
  | [a,b] =>
    simp only [List.sum_cons,List.sum_nil,add_zero] at hs
    have h1 := hw a (by simp)
    have h2 := hw b (by simp)
    omega
  | [a,b,c] =>
    simp only [List.sum_cons,List.sum_nil,add_zero] at hs
    have hhalf (t) (ht : t ∈ [a,b,c]) : 2*t = n ∨ 2*n ≤ 3*t := by
      have := hw t ht
      omega
    have e : 2*a = n ∨ 2*b = n ∨ 2*c = n := by
      have h1 := hhalf a (by simp)
      have h2 := hhalf b (by simp)
      have h3 := hhalf c (by simp)
      omega
    have H (u v : ℕ) (hu : u ∈ [a,b,c]) (hv : v ∈ [a,b,c])
        (h : 2*(u+v)+4*z=3*n) : False := by
      have he (t) (ht : t ∈ [a,b,c]) :
          2*t=n ∨ 3*t=2*n ∨ 3*n ≤ 4*t := by have := hw t ht; omega
      have u' := he u hu
      have v' := he v hv
      have hu' := (hw u hu).2.1
      have hv' := (hw v hv).2.1
      have hex : 3*u=2*n ∨ 3*v=2*n := by omega
      clear u' v' e
      rcases hex with eq | eq
      · have := hw v hv;omega
      · have := hw u hu;omega
    rcases e with e|e|e
    · exact H b c (by simp) (by simp) (by omega)
    · exact H a c (by simp) (by simp) (by omega)
    · exact H a b (by simp) (by simp) (by omega)
  | _::_::_::_::_ => simp at h3;omega

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {G : Type} [Group G]

lemma cj_comp (g t x : G) : MulAut.conj (g*t) x = MulAut.conj g (MulAut.conj t x) := by
  rw [map_mul];rfl

lemma cj_inv1 (g x : G) : MulAut.conj g⁻¹ (MulAut.conj g x) = x := by
  rw [← cj_comp,inv_mul_cancel,map_one];rfl

lemma cj_inv2 (g x : G) : MulAut.conj g (MulAut.conj g⁻¹ x) = x := by
  rw [← cj_comp,mul_inv_cancel,map_one];rfl

lemma noncentral_conj {x : G} (hx : x ∉ center G) (g : G) : MulAut.conj g x ∉ center G := by
  intro h
  apply hx
  rw [mem_center_iff] at h ⊢
  intro y
  apply (MulAut.conj g).injective
  rw [map_mul,map_mul,h]

lemma cen_move {x y : G} (g : G) (h : x ∈ centralizer {y}) :
    MulAut.conj g x ∈ centralizer {MulAut.conj g y} := by
  rw [mem_centralizer_singleton_iff] at h ⊢
  rw [← map_mul,← map_mul,h]

lemma cen_inv {x y : G} (g : G) (h : x ∈ centralizer {MulAut.conj g y}) :
    MulAut.conj g⁻¹ x ∈ centralizer {y} := by
  simpa only [cj_inv1] using cen_move g⁻¹ h

lemma cen_same
    (hab : ∀ x : G, x ∉ center G → ∀ y ∈ centralizer ({x} : Set G), ∀ z ∈ centralizer ({x} : Set G), y*z = z*y)
    {x y : G} (hx : x ∉ center G) (hy : y ∉ center G)
    (h : x ∈ centralizer {y}) : centralizer {x} = centralizer {y} := by
  ext z
  have hyx : y ∈ centralizer {x} :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp h).symm
  exact ⟨fun hz => mem_centralizer_singleton_iff.mpr (hab x hx z hz y hyx),
    fun hz => mem_centralizer_singleton_iff.mpr (hab y hy z hz x h)⟩

lemma centers_related
    (hab : ∀ x : G, x ∉ center G → ∀ y ∈ centralizer ({x} : Set G), ∀ z ∈ centralizer ({x} : Set G), y*z = z*y)
    {x y z : G} (hx : x ∉ center G) (hy : y ∉ center G)
    (h : ∃ g, y ∈ centralizer {MulAut.conj g x}) :
    (∃ g, z ∈ centralizer {MulAut.conj g x}) ↔
    (∃ g, z ∈ centralizer {MulAut.conj g y}) := by
  obtain ⟨g,hg⟩ := h
  have e := cen_same hab hy (noncentral_conj hx g) hg
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t*g⁻¹,?_⟩
    have k : MulAut.conj g (MulAut.conj t⁻¹ z) ∈ centralizer {y} := by
      rw [e]
      exact cen_move g (cen_inv t ht)
    simpa only [cj_comp,cj_inv1,cj_inv2] using cen_move (t*g⁻¹) k
  rintro ⟨t,ht⟩
  have k := cen_inv t ht
  rw [e] at k
  exact ⟨t*g,by simpa only [cj_comp,cj_inv1,cj_inv2] using cen_move t k⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {G : Type} [Group G]

lemma subgroup_count [Fintype G] (C : Subgroup G) :
    (Finset.univ.filter (fun x => x ∈ C)).card = Nat.card C := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma center_complement [Fintype G] (x : G) :
    (Finset.univ.filter fun y => y ∉ center G ∧ y ∈ centralizer ({x} : Set G)).card +
      Nat.card (center G) = Nat.card (centralizer ({x} : Set G)) := by
  let s := Finset.univ.filter (fun y => y ∈ center G)
  let t := Finset.univ.filter (fun y => y ∈ centralizer ({x} : Set G))
  have h : s ⊆ t := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,center_le_centralizer _ (Finset.mem_filter.mp hy).2⟩
  have e : Finset.univ.filter (fun y => y ∉ center G ∧ y ∈ centralizer ({x} : Set G)) = t \ s := by
    ext
    simp [s,t,and_comm]
  rw [e,Finset.card_sdiff_of_subset h,← subgroup_count,← subgroup_count]
  convert Nat.sub_add_cancel (Finset.card_le_card h) using 1; simp [t,s]
  apply congrArg Finset.card;ext; simp

lemma conj_count [Fintype G] {x y : G} (h : ∃ g, MulAut.conj g x = y) :
    (Finset.univ.filter (fun t => MulAut.conj t x = y)).card =
    Nat.card (centralizer ({x} : Set G)) := by
  obtain ⟨g,rfl⟩ := h
  rw [← subgroup_count]
  refine Finset.card_bij' (fun t _ => g⁻¹*t) (fun t _ => g*t) ?_ ?_
    (by intros;simp) (by intros;simp)
  · intro t ht
    have e := (Finset.mem_filter.mp ht).2
    have he : MulAut.conj (g⁻¹*t) x = x := by rw [cj_comp,e,cj_inv1]
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_centralizer_singleton_iff.mpr he⟩
  · intro t ht
    have e := mem_centralizer_singleton_iff.mp (Finset.mem_filter.mp ht).2
    have he : MulAut.conj t x = x := by rw [MulAut.conj_apply,e,mul_inv_cancel_right]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [cj_comp,he]⟩

lemma centralizer_order (x g : G) :
    Nat.card (centralizer ({MulAut.conj g x} : Set G)) =
    Nat.card (centralizer ({x} : Set G)) := by
  symm
  apply Nat.card_congr
  exact { toFun := fun y => ⟨_,cen_move g y.property⟩
          invFun := fun y => ⟨_,cen_inv g y.property⟩
          left_inv := fun y => Subtype.ext (cj_inv1 _ _)
          right_inv := fun y => Subtype.ext (cj_inv2 _ _) }

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {G : Type} [Group G]

lemma restricted_conj_count [Fintype G] {x : G} (s : Finset G) :
    (Finset.univ.filter fun g => MulAut.conj g x ∈ s).card =
    (s.filter fun z => ∃ g, MulAut.conj g x = z).card * Nat.card (centralizer ({x} : Set G)) := by
  let t := s.filter fun z => ∃ g, MulAut.conj g x = z
  have h (g : G) : MulAut.conj g x ∈ s ↔ MulAut.conj g x ∈ t :=
    ⟨fun h => Finset.mem_filter.mpr ⟨h,g,rfl⟩,fun h => (Finset.mem_filter.mp h).1⟩
  change _ = t.card * _
  have e : (Finset.univ.filter fun g => MulAut.conj g x ∈ s) =
      (Finset.univ.filter fun g => MulAut.conj g x ∈ t) := by
    ext g;rw [Finset.mem_filter,Finset.mem_filter,h]
  rw [e,← Finset.sum_card_fiberwise_eq_card_filter Finset.univ t (fun g => MulAut.conj g x)]
  refine Eq.trans (Finset.sum_congr rfl (g := fun _ => Nat.card (centralizer ({x} : Set G)))
    fun z hz => conj_count (Finset.mem_filter.mp hz).2) ?_
  rw [Finset.sum_const,smul_eq_mul]

lemma conj_at_center [Fintype G] {x y : G}
    (hab : ∀ x : G, x ∉ center G → ∀ y ∈ centralizer ({x} : Set G), ∀ z ∈ centralizer ({x} : Set G), y*z=z*y)
    (hx : x ∉ center G) (hy : y ∉ center G)
    (h : ∃ g, y ∈ centralizer {MulAut.conj g x}) :
    (Finset.univ.filter fun t => y ∈ centralizer {MulAut.conj t x}).card =
    (Finset.univ.filter fun t => x ∈ centralizer {MulAut.conj t x}).card := by
  obtain ⟨g,hg⟩ := h
  have e := cen_same hab hy (noncentral_conj hx g) hg
  have H (t a : G) (ha : a ∉ center G) :
      a ∈ centralizer {MulAut.conj t x} ↔ centralizer {a} = centralizer {MulAut.conj t x} :=
    ⟨cen_same hab ha (noncentral_conj hx t),fun h => by
      rw [← h];exact mem_centralizer_singleton_iff.mpr rfl⟩
  refine Finset.card_bij' (fun t _ => g⁻¹*t) (fun t _ => g*t) ?_ ?_
    (by intros;simp) (by intros;simp)
  · intro t ht
    have a := (H t y hy).mp (Finset.mem_filter.mp ht).2
    have b : MulAut.conj g x ∈ centralizer {MulAut.conj t x} := by
      rw [← a,e];exact mem_centralizer_singleton_iff.mpr rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [cj_comp,cj_inv1] using cen_move g⁻¹ b⟩
  · intro t ht
    have a := cen_move g (Finset.mem_filter.mp ht).2
    rw [← cj_comp] at a
    have b := cen_same hab (noncentral_conj hx g) (noncentral_conj hx (g*t)) a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(H _ _ hy).mpr (e.trans b)⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {G : Type} [Group G]

lemma conjugate_block [Fintype G] {x : G}
    (hab : ∀ x : G, x ∉ center G → ∀ y ∈ centralizer ({x} : Set G), ∀ z ∈ centralizer ({x} : Set G), y*z=z*y)
    (hx : x ∉ center G) :
    let s := Finset.univ.filter fun y : G => y ∉ center G ∧ ∃ g, y ∈ centralizer {MulAut.conj g x}
    let a := (Finset.univ.filter fun t => x ∈ centralizer {MulAut.conj t x}).card
    s.card * a = Nat.card G * (Nat.card (centralizer ({x} : Set G)) - Nat.card (center G)) := by
  intro s a
  have he (g : G) : (s.filter fun y => y ∈ centralizer {MulAut.conj g x}).card =
      Nat.card (centralizer ({x} : Set G)) - Nat.card (center G) := by
    have eq : (s.filter fun y => y ∈ centralizer {MulAut.conj g x}) =
        (Finset.univ.filter fun y => y ∉ center G ∧ y ∈ centralizer {MulAut.conj g x}) := by
      ext y
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,g,h.2⟩,h.2⟩⟩
    rw [eq,← centralizer_order x g,← center_complement,Nat.add_sub_cancel]
  have ht (y : G) (hy : y ∈ s) :
      (Finset.univ.filter fun t => y ∈ centralizer {MulAut.conj t x}).card = a :=
    conj_at_center hab hx (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2
  calc
    _ = ∑ y ∈ s, (Finset.univ.filter fun t => y ∈ centralizer {MulAut.conj t x}).card := by
      rw [Finset.sum_congr rfl ht,Finset.sum_const,smul_eq_mul]
    _ = ∑ t, (s.filter fun y => y ∈ centralizer {MulAut.conj t x}).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {G : Type} [Group G]

lemma count_one_two [Fintype G] {x : G}
    (hh : ∃ y, ∀ g, MulAut.conj g x ∈ centralizer {x} → MulAut.conj g x = x ∨ MulAut.conj g x = y) :
    let a := (Finset.univ.filter fun t => x ∈ centralizer {MulAut.conj t x}).card
    a = Nat.card (centralizer ({x} : Set G)) ∨ a = 2*Nat.card (centralizer ({x} : Set G)) := by
  let s := Finset.univ.filter (fun z => z ∈ centralizer ({x} : Set G))
  let r := s.filter (fun z => ∃ g, MulAut.conj g x = z)
  have eq : (Finset.univ.filter fun t => x ∈ centralizer {MulAut.conj t x}) =
      (Finset.univ.filter fun t => MulAut.conj t x ∈ s) := by
    ext
    simp [s,mem_centralizer_singleton_iff,eq_comm]
  have h : 0 < r.card := by
    apply Finset.card_pos.mpr
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,mem_centralizer_singleton_iff.mpr rfl⟩,1,by simp⟩⟩
  have h2 : r.card ≤ 2 := by
    obtain ⟨y,hy⟩ := hh
    apply le_trans _ (Finset.card_le_two (a:=x) (b:=y))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz,g,rfl⟩ := Finset.mem_filter.mp hz
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hy g (Finset.mem_filter.mp hz).2
  dsimp only
  rw [eq,restricted_conj_count]
  change r.card*_ = _ ∨ r.card*_ = _
  rcases (show r.card=1 ∨ r.card=2 by omega) with e|e
  · left;rw [e,one_mul]
  · right;rw [e]

lemma block_weights {z m n c r a : ℕ} (hz : 0 < z) (hn : z < c) (hc : c ≤ m)
    (d : z ∣ c) (d' : c ∣ n) (ha : r*a = n*(c-z)) (h : a = c ∨ a = 2*c) :
    ∃ L : List ℕ, L.sum = 2*r ∧
      ∀ w ∈ L, ∃ b k, 2 ≤ b ∧ b*z ≤ m ∧ n = b*k ∧ w+k = n := by
  obtain ⟨b,hb⟩ := d
  obtain ⟨t,ht⟩ := d'
  have hb' : 2 ≤ b := by
    by_contra! h'
    interval_cases b <;> simp_all
  have he : r*a = c*(t*(c-z)) := by rw [ha,ht,mul_assoc]
  have h1 : t*(c-z)+t*z=n := by
    rw [← mul_add,Nat.sub_add_cancel hn.le,mul_comm,ht]
  have key : ∃ i j, 2 ≤ i ∧ i*z ≤ m ∧ n=i*j ∧ t*(c-z)+j=n :=
    ⟨b,t*z,hb',by rw [mul_comm,← hb];exact hc,by rw [ht,hb];ring,h1⟩
  rcases h with rfl|rfl
  · have h' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) ((mul_comm a r).trans he)
    exact ⟨[r,r],by simp [two_mul],by simpa [h'] using key⟩
  · have e : c*(2*r) = c*(t*(c-z)) := by rw [← he];ring
    have h' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) e
    exact ⟨[t*(c-z)],by simp [h'],by simpa using key⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {G : Type} [Group G]

lemma class_weights [Fintype G] (m : ℕ)
    (hab : ∀ x : G, x ∉ center G → ∀ y ∈ centralizer ({x} : Set G), ∀ z ∈ centralizer ({x} : Set G), y*z=z*y)
    (hsize : ∀ x : G, x ∉ center G → Nat.card (centralizer ({x} : Set G)) ≤ m)
    (hpair : ∀ x : G, x ∉ center G → ∃ y, ∀ g, MulAut.conj g x ∈ centralizer {x} →
        MulAut.conj g x = x ∨ MulAut.conj g x = y)
    (s : Finset G) (hs : ∀ x ∈ s, x ∉ center G)
    (hst : ∀ x ∈ s, ∀ y, y ∉ center G → (∃ g, y ∈ centralizer {MulAut.conj g x}) → y ∈ s) :
    ∃ L : List ℕ, L.sum = 2*s.card ∧ ∀ w ∈ L,
    ∃ a k, 2 ≤ a ∧ a * Nat.card (center G) ≤ m ∧ Nat.card G = a*k ∧ w+k = Nat.card G := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨[],by simp,by simp⟩
    let t := Finset.univ.filter fun y : G => y ∉ center G ∧ ∃ g, y ∈ centralizer {MulAut.conj g x}
    have ht : t ⊆ s := by
      intro y hy
      exact hst x hx y (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2
    have hx' := hs x hx
    have hxt : x ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx',1,by
      rw [map_one,MulAut.one_apply,mem_centralizer_singleton_iff]⟩
    have hlt : Nat.card (center G) < Nat.card (centralizer ({x} : Set G)) := by
      by_contra! h
      exact hx' ((eq_of_le_of_card_ge (center_le_centralizer _) h).symm ▸
        (show x ∈ centralizer ({x} : Set G) from mem_centralizer_singleton_iff.mpr rfl))
    obtain ⟨L,hL,hL'⟩ := block_weights Nat.card_pos hlt (hsize x hx')
      (card_dvd_of_le (center_le_centralizer _)) (card_subgroup_dvd_card _)
      (conjugate_block hab hx') (count_one_two (hpair x hx'))
    obtain ⟨M,hM,hM'⟩ := ih _ (Finset.sdiff_ssubset ht ⟨x,hxt⟩)
      (fun y hy => hs y (Finset.mem_sdiff.mp hy).1) (by
        intro y hy z hz e
        obtain ⟨hy,ht'⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hst y hy z hz e,fun h => ht' ?_⟩
        have hz' := (Finset.mem_filter.mp h).2.2
        have a : ∃ g, y ∈ centralizer {MulAut.conj g z} :=
          (centers_related hab (hs y hy) hz e).mp ⟨1,by
            rw [map_one,MulAut.one_apply,mem_centralizer_singleton_iff]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs y hy,
          (centers_related hab hx' hz hz').mpr a⟩)
    change L.sum = 2*t.card at hL
    refine ⟨L++M,?_,fun w hw => (List.mem_append.mp hw).elim (hL' w) (hM' w)⟩
    rw [List.sum_append,hL,hM,Finset.card_sdiff_of_subset ht]
    have := Finset.card_le_card ht
    omega

lemma central_limit [Finite G] (m : ℕ)
    (hc : 30*Nat.card (center G) ≤ m)
    (hab : ∀ x : G, x ∉ center G → ∀ y ∈ centralizer ({x} : Set G), ∀ z ∈ centralizer ({x} : Set G), y*z=z*y)
    (hsize : ∀ x : G, x ∉ center G → Nat.card (centralizer ({x} : Set G)) ≤ m)
    (hpair : ∀ x : G, x ∉ center G → ∃ y, ∀ g, MulAut.conj g x ∈ centralizer {x} →
        MulAut.conj g x = x ∨ MulAut.conj g x = y) : Nat.card G ≤ 2*m := by
  let := Fintype.ofFinite G
  obtain ⟨L,hL,hL'⟩ := class_weights m hab hsize hpair (Finset.univ.filter fun x => x ∉ center G)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ y hy _ => Finset.mem_filter.mpr ⟨Finset.mem_univ y,hy⟩)
  have he : (Finset.univ.filter fun x => x ∉ center G) =
      Finset.univ \ (Finset.univ.filter fun x => x ∈ center G) := by ext;simp
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hL
  apply central_weights Nat.card_pos hc L _ (card_le_card_group _) hL'
  rw [hL,← subgroup_count]
  congr 3
  ext; simp

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {x y z : V ≃ₗ[ZMod p] V} {v : V}

lemma plane_formula (hc : Nat.card V = p^2)
    (hi : LinearIndependent (ZMod p) ![v,x v]) (h : y*x = x*y) :
    ∃ a b : ZMod p, ∀ u, y u = a • u + b • x u := by
  obtain ⟨a,b,he⟩ := plane_coords hc hi (y v)
  have he' : y (x v) = x (y v) := congrArg (fun t : V ≃ₗ[ZMod p] V => t v) h
  refine ⟨a,b,fun u => ?_⟩
  obtain ⟨c,d,rfl⟩ := plane_coords hc hi u
  simp only [map_add,map_smul,he',← he]
  module

lemma scalar_or_cyclic (x : V ≃ₗ[ZMod p] V) :
    (∃ a : ZMod p, ∀ u, x u = a • u) ∨
    ∃ v, LinearIndependent (ZMod p) ![v,x v] := by
  by_cases h : ∃ v, LinearIndependent (ZMod p) ![v,x v]
  · exact .inr h
  obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := x.toLinearMap) (not_exists.mp h)
  exact .inl ⟨a,fun u => DFunLike.congr_fun ha u⟩

lemma commuting_abelian (hc : Nat.card V = p^2)
    (hi : LinearIndependent (ZMod p) ![v,x v]) (h : y*x=x*y) (k : z*x=x*z) :
    y*z=z*y := by
  obtain ⟨a,b,e⟩ := plane_formula hc hi h
  ext u
  have he : z (x u) = x (z u) := congrArg (fun t : V ≃ₗ[ZMod p] V => t u) k
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,e,e,map_add,map_smul,map_smul,he]

lemma centralized_scalar {G : Subgroup (V ≃ₗ[ZMod p] V)} {g : G}
    (h : ∃ a : ZMod p, ∀ u, g.val u = a • u) : g ∈ center G := by
  obtain ⟨a,ha⟩ := h
  apply mem_center_iff.mpr
  intro y
  apply Subtype.ext
  change y.val*g.val = g.val*y.val
  ext u
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,ha,ha,map_smul]

lemma center_cyclic {G : Subgroup (V ≃ₗ[ZMod p] V)} {g : G} (h : g ∉ center G) :
    ∃ v, LinearIndependent (ZMod p) ![v,g.val v] :=
  (scalar_or_cyclic g.val).resolve_left (mt centralized_scalar h)

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {x y z : V ≃ₗ[ZMod p] V} {v : V}

lemma distinct_disc (hi : LinearIndependent (ZMod p) ![v,x v])
    (n : ℕ) (hn : ¬p ∣ n) (h : x^n = 1) (a b : ZMod p)
    (he : ∀ z, x (x z) = a • z + b • x z) (hp2 : 2 < p) :
    4*a+b^2 ≠ 0 := by
  intro hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  let t := b/2
  have hb : b = t+t := by unfold t;field_simp;ring
  have ha : a = -(t^2) := by
    rw [hb] at hd
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination hd
  let w := x v - t • v
  have hw : x w = t • w := by
    dsimp only [w]
    rw [map_sub,map_smul,he,ha,hb]
    module
  have hw' : w ≠ 0 := by
    intro he
    have e := (LinearIndependent.pair_iff.mp hi (-t) 1
      (by rw [neg_smul,one_smul,add_comm,← sub_eq_add_neg];exact he)).2
    exact one_ne_zero e
  have ht : t ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hw
    exact hw' (x.map_eq_zero_iff.mp hw)
  have form (i : ℕ) : (x^i) v = t^i • v + ((i : ZMod p) * t^i / t) • w := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',LinearEquiv.mul_apply,ih,map_add,map_smul,map_smul,hw,
        show x v = w+t • v by dsimp only [w];abel]
      rw [smul_smul,div_mul_cancel₀ _ ht, pow_succ,Nat.cast_succ,
        ← mul_assoc, mul_div_cancel_right₀ _ ht,smul_add,smul_smul]
      module
  have e := form n
  rw [h] at e
  let c := (n : ZMod p) * t^n / t
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (by rwa [ne_eq,ZMod.natCast_eq_zero_iff])
    (pow_ne_zero n ht)) ht
  apply hc
  refine (LinearIndependent.pair_iff.mp hi (t^n-c*t-1) c ?_).2
  change v = t^n • v + c • (x v - t • v) at e
  rw [show (t^n-c*t-1) • v + c • x v = t^n • v + c • (x v - t • v) - v by module,← e,sub_self]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {x y z : V ≃ₗ[ZMod p] V} {v : V}

lemma two_mates (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,x v])
    (hp2 : 2 < p) (a b : ZMod p) (he : ∀ z, x (x z) = a • z+b • x z) (hd : 4*a+b^2 ≠ 0)
    (h : y*x=x*y) (hy : ∀ z, y (y z) = a • z+b • y z)
    (hns : ¬∃ c : ZMod p, ∀ z, y z = c • z) :
    y = x ∨ ∀ z, y z = b • z - x z := by
  obtain ⟨c,d,hr⟩ := plane_formula hc hi h
  have hn : d ≠ 0 := by
    intro h
    apply hns
    exact ⟨c, fun z => by rw [hr,h,zero_smul,add_zero]⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have e : y (y v) - (a • v+b • y v) =
      (c^2+a*d^2-a-b*c) • v + (d*(2*c+b*d-b)) • x v := by
    simp only [hr,map_add,map_smul,he]
    module
  obtain ⟨e₁,e₂⟩ := LinearIndependent.pair_iff.mp hi _ _ (e.symm.trans (sub_eq_zero.mpr (hy v)))
  have eq := (mul_eq_zero.mp e₂).resolve_left hn
  have eu : (4*a+b^2)*((d-1)*(d+1)) = 0 := by
    linear_combination 4*e₁-(2*c-b-b*d)*eq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp eu).resolve_left hd) with h'|h'
  · left
    have ed := sub_eq_zero.mp h'
    rw [ed] at eq
    have ec : c = 0 := by apply mul_left_cancel₀ h2;linear_combination eq
    ext z;rw [hr,ec,ed,zero_smul,one_smul,zero_add]
  · right
    have ed := eq_neg_of_add_eq_zero_left h'
    rw [ed] at eq
    have ec : c = b := by apply mul_left_cancel₀ h2;linear_combination eq
    intro z;rw [hr,ec,ed,neg_one_smul,sub_eq_add_neg]

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {x y z : V ≃ₗ[ZMod p] V} {v : V}

lemma moving_bound {G : Subgroup (V ≃ₗ[ZMod p] V)}
    (hc : Nat.card V = p^2) (g : G)
    (hi : LinearIndependent (ZMod p) ![v,g.val v]) :
    Nat.card (centralizer ({g} : Set G)) ≤ p^2-1 := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ pow_ne_zero 2 hp.out.ne_zero)
  have hv : v ≠ 0 := hi.ne_zero 0
  let ϕ : centralizer ({g} : Set G) → ( {0}ᶜ : Set V) :=
    fun y => ⟨y.val.val v,show y.val.val v ≠ 0 from fun h => hv (y.val.val.map_eq_zero_iff.mp h)⟩
  have hi' : Function.Injective ϕ := by
    intro y z he
    have hv' : y.val.val v = z.val.val v := congrArg Subtype.val he
    have e (u : centralizer ({g} : Set G)) :
        u.val.val (g.val v) = g.val (u.val.val v) :=
      congrArg (fun t : G => t.val v) (mem_centralizer_singleton_iff.mp u.property)
    exact Subtype.ext (Subtype.ext (plane_ext hc hi hv' (by rw [e,e,hv'])))
  have h := Nat.card_le_card_of_injective ϕ hi'
  rw [Nat.card_coe_set_eq,Set.ncard_compl,hc,Set.ncard_singleton] at h
  exact h

lemma scalars_bound {G : Subgroup (V ≃ₗ[ZMod p] V)} (H : Subgroup G)
    (h : ∀ x ∈ H, ∃ a : ZMod p, ∀ u, x.val u = a • u) : Nat.card H ≤ p := by
  choose a ha using fun x : H => h x.val x.property
  have hi : Function.Injective a := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact LinearEquiv.ext (fun v => by rw [ha,ha,he])
  simpa only [Nat.card_zmod] using Nat.card_le_card_of_injective a hi

lemma plane_mates [Finite V] (hc : Nat.card V = p^2) (hp2 : 2 < p)
    {G : Subgroup (V ≃ₗ[ZMod p] V)} (ho : ¬p ∣ Nat.card G) (g : G) (hg : g ∉ center G) :
    ∃ y, ∀ t, MulAut.conj t g ∈ centralizer {g} →
      MulAut.conj t g = g ∨ MulAut.conj t g = y := by
  obtain ⟨v,hi⟩ := center_cyclic hg
  have hpow : g.val^(Nat.card G) = 1 := by
    exact congrArg Subtype.val (show g^Nat.card G=1 from pow_card_eq_one')
  obtain ⟨a,b,he⟩ := plane_formula hc hi (y := g.val*g.val) (mul_assoc _ _ _)
  simp only [LinearEquiv.mul_apply] at he
  have hd := distinct_disc hi _ ho hpow a b he hp2
  have h (t : G) (ht : MulAut.conj t g ∈ centralizer {g}) :
      MulAut.conj t g = g ∨ ∀ v, (MulAut.conj t g).val v = b • v - g.val v := by
    refine Or.imp_left (fun h => Subtype.ext h) (two_mates hc hi hp2 a b he hd
      (y := (MulAut.conj t g).val) (congrArg Subtype.val (mem_centralizer_singleton_iff.mp ht))
      ?_ (mt centralized_scalar (noncentral_conj hg t)))
    intro z
    obtain ⟨u,rfl⟩ := t.val.surjective z
    have e (w) : (MulAut.conj t g).val (t.val w) = t.val (g.val w) :=
      congrArg (fun s : G => s.val w) (show MulAut.conj t g * t = t*g by
        rw [MulAut.conj_apply,inv_mul_cancel_right])
    rw [e,e,he,map_add,map_smul,map_smul]
  by_cases hy : ∃ y : G, ∀ v, y.val v = b • v - g.val v
  · obtain ⟨y,hy⟩ := hy
    exact ⟨y,fun t ht => (h t ht).imp_right fun he =>
      Subtype.ext (LinearEquiv.ext fun v => (he v).trans (hy v).symm)⟩
  exact ⟨g,fun t ht => Or.inl ((h t ht).resolve_right (not_exists.mp hy _))⟩

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {x y z : V ≃ₗ[ZMod p] V} {v : V}

/-- The order bound in the prime-to-p case of the classification of
subgroups of GL₂. The proof counts commuting elements in each conjugacy
class. No assumption on the determinant or on irreducibility is needed. -/
lemma prime_free_bound (hp2 : 37 < p) (hc : Nat.card V = p^2)
    (G : Subgroup (V ≃ₗ[ZMod p] V)) (ho : ¬p ∣ Nat.card G) :
    Nat.card G ≤ 2*(p^2-1) := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ pow_ne_zero 2 hp.out.ne_zero)
  have := Nat.finite_of_card_ne_zero (α := G) (fun he => ho (by rw [he];exact dvd_zero _))
  by_cases h : ∀ g ∈ center G, ∃ a : ZMod p, ∀ u, g.val u = a • u
  · refine central_limit _ ?_ ?_ ?_ (plane_mates hc (by omega) ho)
    · have he := scalars_bound _ h
      have : 30*p+1 ≤ p^2 := by nlinarith
      omega
    · intro x hx y hy z hz
      obtain ⟨v,hi⟩ := center_cyclic hx
      exact Subtype.ext (commuting_abelian hc hi
        (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hy))
        (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hz)))
    · intro x hx
      obtain ⟨v,hi⟩ := center_cyclic hx
      exact moving_bound hc x hi
  push Not at h
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨v,hi⟩ := (scalar_or_cyclic g.val).resolve_left (by push Not; exact he)
  have hh := moving_bound hc g hi
  have eq : centralizer ({g} : Set G) = ⊤ :=
    eq_top_iff.mpr fun y _ => mem_centralizer_singleton_iff.mpr ((mem_center_iff.mp hg) y)
  rw [eq,card_top] at hh
  omega

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section
open scoped Classical

open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {x y z : V ≃ₗ[ZMod p] V} {v : V}

lemma joint_high [Finite V] (hp2 : 37 < p) (hb : Nat.card V ≤ p^2)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V)) (X : V → (AlgebraicClosure ℚ))
    (hs : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x, σ (X x) = X (ρ σ x))
    (u w : V) (n : ℕ)
    (hd : 2*(p^2-1) < (minpoly ℚ (X u + n * X w)).natDegree) :
    Nat.card V = p^2 ∧ p ∣ Nat.card ρ.range := by
  let t := X u + n * X w
  have hv (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : σ t = X (ρ σ u)+n*X (ρ σ w) := by
    dsimp only [t]
    rw [map_add,map_mul,map_natCast,hs,hs]
  have hcard : Nat.card V = p^2 := by
    apply le_antisymm hb
    by_contra! hlt
    have hle : Nat.card V ≤ p := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,
        pow_lt_pow_iff_right₀ hp.out.one_lt] at hlt
      rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
      exact (Nat.pow_le_pow_right hp.out.pos (show Module.finrank (ZMod p) V ≤ 1 by omega)).trans
        (pow_one _).le
    have h : ∀ a : MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) t, ∃ z : V × V, X z.1 + n*X z.2 = a.val := by
      intro a
      obtain ⟨σ,e⟩ := MulAction.mem_orbit_iff.mp a.property
      exact ⟨(ρ σ u,ρ σ w),(hv σ).symm.trans e⟩
    choose z hz using h
    have hi : Function.Injective z := by
      intro a b e
      exact Subtype.ext (by rw [← hz,← hz,e])
    have he := Nat.card_le_card_of_injective z hi
    rw [Nat.card_prod,Nat.card_coe_set_eq,orbit_size] at he
    have h' := he.trans (Nat.mul_le_mul hle hle)
    rw [← sq] at h'
    change 2*(p^2-1) < (minpoly ℚ t).natDegree at hd
    have : 2 ≤ p^2 := by nlinarith
    omega
  refine ⟨hcard,?_⟩
  have hfin : Finite (V ≃ₗ[ZMod p] V) :=
    Finite.of_injective (fun f : V ≃ₗ[ZMod p] V => (f : V → V))
      (fun f g h => LinearEquiv.ext (congrFun h))
  have hm := degree_dvd_image ρ t (fun σ h => by rw [hv,h];rfl)
  by_contra h
  exact hd.not_ge ((Nat.le_of_dvd Nat.card_pos hm).trans (prime_free_bound hp2 hcard _ h))

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}
open scoped Classical

lemma line_moments (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V)) (X : V → (AlgebraicClosure ℚ))
    (hs : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x, σ (X x) = X (ρ σ x)) (hn : ∀ x, X (-x) = X x)
    (hv : v ≠ 0) (hl : ∀ g ∈ ρ.range, ∃ t : ZMod p, t • v = g v) (k : ℕ) :
    (∑ a : (ZMod p)ˣ, X ((min a.val.val (p-a.val.val)) • v)^k) ∈
      Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  have hv' (a : ZMod p) : X (a.val • v) = X (a • v) := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hu (a : (ZMod p)ˣ) :
      X ((min a.val.val (p-a.val.val)) • v) = X (a.val • v) := by
    rcases le_total a.val.val (p-a.val.val) with h|h
    · rw [min_eq_left h,hv']
    have : NeZero a.val := ⟨a.ne_zero⟩
    rw [min_eq_right h,← ZMod.val_neg_of_ne_zero,hv',neg_smul,hn]
  simp_rw [hu]
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  obtain ⟨t,ht⟩ := hl _ (MonoidHom.mem_range.mpr ⟨σ,rfl⟩)
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at ht
    exact hv ((ρ σ).map_eq_zero_iff.mp ht.symm)
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight (Units.mk0 t ht0))
    (fun a : (ZMod p)ˣ => X (a.val • v)^k))
  apply Finset.sum_congr rfl
  intro a _
  rw [map_pow,hs,map_smul,← ht,smul_smul]
  rfl

lemma card_from_order [Finite V] (hbound : Nat.card V ≤ p^2)
    (G : Subgroup (V ≃ₗ[ZMod p] V)) (hd : p ∣ Nat.card G)
    (hir : ∀ v : V, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod p, a • v ≠ g v) :
    Nat.card V = p^2 := by
  have := finite_linear_aut (p := p) (V := V)
  obtain ⟨f,hf⟩ := exists_prime_orderOf_dvd_card' p hd
  have hx : ∃ x : V, x ≠ 0 := by
    by_contra! h
    have he : f = 1 := Subtype.ext (LinearEquiv.ext (fun v => by rw [h v,map_zero];rfl))
    rw [he,orderOf_one] at hf
    exact hp.out.ne_one hf.symm
  obtain ⟨x,hx⟩ := hx
  obtain ⟨g,hg,hg'⟩ := hir x hx
  have hi := (LinearIndependent.pair_iff' hx).mpr hg'
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  apply le_antisymm hbound
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos hh

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma moment_test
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
    ∀ u : ℕ → (AlgebraicClosure ℚ), valid u → ∃ k : ℕ,
      (∑ a : (ZMod (2*m+1))ˣ, u (min a.val.val (2*m+1-a.val.val)) ^ k)
        ∉ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)))
    (large :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∃ a : ℕ, j.den = a^(2*m+1)) →
    (2*m+1 ∣ j.den → (j.num : ZMod ((2*m+1)^2))^(2*m+1-1) = 1) →
    (∀ q : ℕ, q.Prime → q ∣ j.den → 2*m+1 ∣ q-1 →
      (j.num : ZMod q)^((q-1)/(2*m+1)) = 1) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u w : ℕ → (AlgebraicClosure ℚ), valid u ∧ valid w ∧ ∃ n : ℕ,
      2*((2*m+1)^2-1) < (minpoly ℚ (u 1 + n * w 1)).natDegree)
    (test :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
  ∀ p : ℕ, p.Prime → 37 < p →
  ∀ (G : Type) [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G),
    (∀ σ, ρ σ = 1 → ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), Point.map (W' := E) σ.toAlgHom P.val = P.val) →
    (¬p ∣ Nat.card ρ.range) →
    (∃ a : ℕ, E.j.den = a^p) ∧
    (p ∣ E.j.den → (E.j.num : ZMod (p^2))^(p-1) = 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ E.j.den → p ∣ q-1 →
      (E.j.num : ZMod q)^((q-1)/p) = 1))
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
  have hX (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)) : σ (X P) = X (ρ σ P) := by
    dsimp only [X]
    rw [map_mul,map_add,map_mul,map_ofNat,(hfix σ).1,(hfix σ).2,
      xrep_galois E σ,hρ]
  obtain ⟨hfin,hbound⟩ := points_le_sq (p := p) W (by unfold p;omega)
  have hir : ∀ x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), x ≠ 0 → ∃ g ∈ ρ.range, ∀ t : ZMod p, t • x ≠ g x := by
    intro P hP
    by_contra! hline
    have h := seq_of_point s r h4 h6 hs m hm hp P.val
      (fun hz => hP (Subtype.ext hz)) (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
    obtain ⟨k,hk⟩ := small E.j hj m hp hp2 (fun i => s*(12*(i • P.val).xRep 0+W.b₂)) h
    have hneg (Q : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)) : X (-Q) = X Q := by
      dsimp only [X]
      rw [AddSubgroup.coe_neg,Point.xRep_neg]
    have he := line_moments ρ X hX hneg hP hline k
    apply hk
    simpa only [X,AddSubgroup.coe_nsmul] using he
  have hord : p ∣ Nat.card ρ.range := by
    by_contra hno
    have hker (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (hσ : ρ σ = 1) (P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)) :
        Point.map (W' := E) σ.toAlgHom P.val = P.val := by
      rw [← hρ σ P,hσ]
      rfl
    obtain ⟨ha,hb,hc⟩ := test E hj p hp hp2 _ ρ hker hno
    obtain ⟨u,w,hu,hw,n,hn⟩ := large E.j hj m hp hp2 ha hb hc
    obtain ⟨P,_,hP,hx⟩ := point_of_seq s r h4 h6 hs m hm u hu
    obtain ⟨Q,_,hQ,hy⟩ := point_of_seq s r h4 h6 hs m hm w hw
    let A : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) := ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩
    let B : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) := ⟨Q,AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩
    rw [← hx,← hy] at hn
    exact hno (joint_high hp2 hbound ρ X hX A B n hn).2
  have hc := card_from_order hbound ρ.range hord hir
  let f := (AddSubgroup.torsionBy W.toAffine.Point (p:ℤ)).subtype
  let := Fintype.ofFinite (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)
  obtain ⟨e,ha,hn',h₁,h₂,he⟩ := pair_core (W := W) (p := p)
    f (AddSubgroup.subtype_injective _) hc (by unfold p;omega)
  have surj : Function.Surjective ρ := by
    obtain ⟨a,b,c,d⟩ := alt_facts hc e h₁ h₂ ha hn'
    intro f'
    apply MonoidHom.mem_range.mp
    refine full_plane hc _ hord hir e a b c ?_ f'
    intro u z i j huz hij
    obtain ⟨σ,hσ⟩ := primitive_move (d _ _ huz) (d _ _ hij)
    exact ⟨ρ σ,⟨σ,rfl⟩,(he σ.toRingEquiv (Point.map (W' := E) σ.toAlgHom)
      (Point.map_injective _) (xrep_galois E σ) (ρ σ) (hρ σ) u z).symm.trans hσ⟩
  intro f
  obtain ⟨σ,hσ⟩ := surj (f.toLinearEquiv (ZMod.map_smul f))
  refine ⟨σ,fun P => ?_⟩
  rw [← hρ, hσ]
  rfl

end
end TorsionPlanes

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

/-- On each cyclic subgroup at least one power sum is irrational. -/
def H1 : Prop :=
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∀ u : ℕ → (AlgebraicClosure ℚ), valid u → ∃ k : ℕ,
      (∑ a : (ZMod (2*m+1))ˣ, u (min a.val.val (2*m+1-a.val.val)) ^ k)
        ∉ Set.range (algebraMap ℚ (AlgebraicClosure ℚ))

/-- Large joint degree on the exceptional set left by the congruences.
The integer n allows one to take a primitive element for the pair. -/
def H2 : Prop :=
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    (∃ a : ℕ, j.den = a^(2*m+1)) →
    (2*m+1 ∣ j.den → (j.num : ZMod ((2*m+1)^2))^(2*m+1-1) = 1) →
    (∀ q : ℕ, q.Prime → q ∣ j.den → 2*m+1 ∣ q-1 →
      (j.num : ZMod q)^((q-1)/(2*m+1)) = 1) →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ u w : ℕ → (AlgebraicClosure ℚ), valid u ∧ valid w ∧ ∃ n : ℕ,
      2*((2*m+1)^2-1) < (minpoly ℚ (u 1 + n * w 1)).natDegree

/-- The local numerator tests on a prime-to-p image. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
  ∀ p : ℕ, p.Prime → 37 < p →
  ∀ (G : Type) [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G),
    (∀ σ, ρ σ = 1 → ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), Point.map (W' := E) σ.toAlgHom P.val = P.val) →
    (¬p ∣ Nat.card ρ.range) →
    (∃ a : ℕ, E.j.den = a^p) ∧
    (p ∣ E.j.den → (E.j.num : ZMod (p^2))^(p-1) = 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ E.j.den → p ∣ q-1 →
      (E.j.num : ZMod q)^((q-1)/p) = 1)

theorem main : H1 → H2 → H3 → OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ C _ _ E _ hj p hp h37 _
  exact TorsionPlanes.moment_test h₁ h₂ h₃ E hj p hp h37

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1_H2_R1
