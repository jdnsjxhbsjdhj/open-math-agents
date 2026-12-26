import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3

/-!
SPDX-License-Identifier: Apache-2.0

The argument for three-term factors and the Lean development in the
Trinomial namespace are adapted from Alessandro Baravelli's project
The unfair 0–1 polynomial conjecture for trinomial factors, version 3.
  https://hexagonmath.org/pdf/2611.00674v3
  https://github.com/esonde/unfair-polynomials-conjecture/tree/eb51634eb8a76db0957e257427493915fb85d206/lean/v3
Baravelli used OpenAI Codex to develop the proof and formalisation.
Changes for this file include combining the polynomial modules, adapting
them to Lean 4.33.1, using the coefficient bounds and integrality lemmas
in @altock's R3 reduction and connecting the result to its hypothesis H1.
The new finite coefficient argument in Trinomial.Direct replaces the
formal power series substitution, reciprocal and rigidity argument.
The normalised hypotheses identify the factors directly, and the R3
lemma zo_of_zo transfers binary coefficients to the other factor.
The Apache 2.0 licence for the original code appears below.
-/

/- # Binary products and their factors (Section 1) -/

namespace Trinomial

open Polynomial

def IsBinary {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  ∀ n, P.coeff n = 0 ∨ P.coeff n = 1

def NonnegativeCoeffs (P : ℝ[X]) : Prop := ∀ n, 0 ≤ P.coeff n

variable {A B : ℝ[X]}

theorem IsBinary.lifts_int (h : IsBinary A) : A ∈ lifts (algebraMap ℤ ℝ) := by
  apply (lifts_iff_coeff_lifts _).2
  intro n
  rcases h n with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

/-- Monic division over a subring computes the same cofactor after extension of scalars. -/
theorem cofactor_lifts {R : Type*} [CommRing R] (f : R →+* ℝ) (hf : Function.Injective f)
    (hm : A.Monic) (ha : A ∈ lifts f) (hc : A * B ∈ lifts f) : B ∈ lifts f := by
  obtain ⟨a, ea⟩ := (mem_lifts _).mp ha
  obtain ⟨c, ec⟩ := (mem_lifts _).mp hc
  have hma : a.Monic := hf.monic_map_iff.mpr (ea ▸ hm)
  exact (mem_lifts _).mpr ⟨c /ₘ a, by
    rw [map_divByMonic f hma, ea, ec, mul_divByMonic_cancel_left _ hm]⟩

end Trinomial

/- # The coefficient recurrence at integer indices -/

namespace Trinomial

open Polynomial

variable {R : Type*} [CommRing R]

/-- Coefficients indexed by integers, with zero extension to negative indices. -/
def coeffZ (P : R[X]) (n : ℤ) : R := if 0 ≤ n then P.coeff n.toNat else 0

@[simp] theorem coeffZ_natCast (P : R[X]) (n : ℕ) : coeffZ P n = P.coeff n := by
  simp [coeffZ]

theorem coeffZ_of_neg (P : R[X]) {n : ℤ} (hn : n < 0) : coeffZ P n = 0 := by
  simp [coeffZ, not_le_of_gt hn]

theorem IsBinary.coeffZ {P : R[X]} (h : IsBinary P) (n : ℤ) :
    coeffZ P n = 0 ∨ coeffZ P n = 1 := by
  unfold Trinomial.coeffZ
  split
  · exact h _
  · exact Or.inl rfl

theorem coeffZ_add (P Q : R[X]) (n : ℤ) :
    coeffZ (P+Q) n = coeffZ P n + coeffZ Q n := by
  simp only [coeffZ, coeff_add]
  split <;> simp

theorem coeffZ_C_mul (c : R) (P : R[X]) (n : ℤ) :
    coeffZ (C c * P) n = c * coeffZ P n := by
  simp only [coeffZ, coeff_C_mul]
  split <;> simp

theorem coeffZ_X_pow_mul (P : R[X]) (j : ℕ) (n : ℤ) :
    coeffZ (X ^ j * P) n = coeffZ P (n-j) := by
  simp only [coeffZ, coeff_X_pow_mul']
  split_ifs <;> first | rfl | (congr 1; omega)

noncomputable def tri (r m : ℕ) (a : R) : R[X] := trinomial 0 r m 1 a 1

theorem tri_eq (r m : ℕ) (a : R) : tri r m a = 1 + C a * X^r + X^m := by
  simp [tri, trinomial_def]

theorem recurrence (r m : ℕ) (a : R) (B : R[X]) (n : ℤ) :
    coeffZ (tri r m a * B) n = coeffZ B n + coeffZ B (n-m) + a * coeffZ B (n-r) := by
  rw [tri_eq, add_mul, add_mul, one_mul, mul_assoc]
  simp only [coeffZ_add, coeffZ_X_pow_mul, coeffZ_C_mul]
  abel

theorem tri_binary_one (r m : ℕ) (hr : 0 < r) (hm : r < m) : IsBinary (tri r m (1 : R)) := by
  intro n
  rw [tri_eq, coeff_add, coeff_add, C_1, one_mul, coeff_one, coeff_X_pow, coeff_X_pow]
  split_ifs <;> first | omega | simp

end Trinomial

/- # Reduction to a fractional coefficient and oriented exponents -/

namespace Trinomial

open Polynomial

/-- The data used by the local and global parts of the contradiction. -/
structure FractionalCase where
  r : ℕ
  m : ℕ
  r_pos : 0 < r
  oriented : 2*r < m
  a : ℝ
  a_pos : 0 < a
  a_lt_one : a < 1
  B : ℝ[X]
  monic : B.Monic
  nonnegative : NonnegativeCoeffs B
  constant_one : B.coeff 0 = 1
  binary : IsBinary (tri r m a * B)

private theorem orient {r m : ℕ} {a : ℝ} {B : ℝ[X]} (hr : 0 < r) (hm : r < m)
    (hne : m ≠ 2*r) (ha : 0 < a) (ha' : a < 1) (hB : B.Monic) (hn : NonnegativeCoeffs B)
    (h₀ : B.coeff 0 = 1) (hc : IsBinary (tri r m a * B)) : Nonempty FractionalCase := by
  by_cases h : 2*r < m
  · exact ⟨⟨r, m, hr, h, a, ha, ha', B, hB, hn, h₀, hc⟩⟩
  have ht : B.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by change B.coeff 0 ≠ 0; rw [h₀]; norm_num)
  have hmB : B.mirror.Monic := by
    rw [Monic, mirror_leadingCoeff, trailingCoeff, ht, h₀]
  have hrev : IsBinary (tri r m a * B).mirror := fun n => by
    rw [coeff_mirror]
    apply hc
  rw [mirror_mul_of_domain, tri, trinomial_mirror hr hm one_ne_zero one_ne_zero, Nat.add_zero] at hrev
  refine ⟨⟨m-r, m, by omega, by omega, a, ha, ha', B.mirror, hmB,
    fun i => by rw [coeff_mirror]; apply hn, ?_, hrev⟩⟩
  rw [coeff_mirror, ht, Nat.add_zero, revAt_le (Nat.zero_le _), Nat.sub_zero, hB.coeff_natDegree]

end Trinomial

/- # Reversing an integral factor (§1)

Reflection about a prescribed degree also works with leading zeroes.
This lets us use the same indexing for every term in the norm.
-/

noncomputable section
namespace Trinomial

open Polynomial Finset

private theorem middle (P : ℤ[X]) (n : ℕ) :
    (P * reflect n P).coeff n = ∑ i ∈ range (n+1), P.coeff i * P.coeff i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * (reflect n P).coeff j) n]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_reflect, revAt_le (Nat.sub_le ..), Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

private theorem at_one {P : ℤ[X]} {n : ℕ} (h : P.natDegree ≤ n) :
    P.eval 1 = ∑ i ∈ range (n+1), P.coeff i := by
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le h)]

/-- Filaseta's observation. Reversing either integer factor preserves binarity. -/
theorem binary_reflect_factor {N H : ℤ[X]} {d : ℕ} (hd : N.natDegree ≤ d)
    (hc : IsBinary (N * H)) : IsBinary (reflect d N * H) := by
  let J := reflect d N * H
  let n := d + H.natDegree
  have hr : (reflect d N).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  have hc' : (N * H).natDegree ≤ n := natDegree_mul_le.trans (Nat.add_le_add_right hd _)
  have hj : J.natDegree ≤ n := natDegree_mul_le.trans (Nat.add_le_add_right hr _)
  have hprod : J * reflect n J = N * H * reflect n (N * H) := by
    unfold J n
    rw [reflect_mul _ _ hr le_rfl, reflect_reflect, reflect_mul _ _ hd le_rfl]
    ring
  have hsum : (reflect d N).eval 1 = N.eval 1 := by
    rw [at_one hr, at_one hd, ← sum_range_reflect N.coeff (d+1)]
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_reflect, revAt_le (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.add_sub_cancel]
  have htotal : ∑ i ∈ range (n+1), (J.coeff i * J.coeff i - J.coeff i) = 0 := by
    rw [sum_sub_distrib, ← middle, hprod, middle, ← at_one hj]
    have he : J.eval 1 = (N*H).eval 1 := by simp only [J, eval_mul, hsum]
    rw [he, at_one hc', sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    rcases hc i with h | h <;> simp [h]
  intro i
  by_cases hi : i ≤ n
  · have hpos (j : ℕ) (_ : j ∈ range (n+1)) :
        0 ≤ J.coeff j * J.coeff j - J.coeff j := by
      rcases le_or_gt (J.coeff j) 0 with h | h
      · exact sub_nonneg.mpr (h.trans (mul_self_nonneg _))
      · nlinarith [show 1 ≤ J.coeff j by omega]
    have hi' := (sum_eq_zero_iff_of_nonneg hpos).mp htotal i
      (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at hi'
    exact hi'
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (hj.trans_lt (lt_of_not_ge hi)))

/-- The common binomial in the normalized trinomial and its reflection. -/
def U (m : ℕ) : ℤ[X] := 1 + X ^ m

/-- The homogeneous substitution U^d G(X^r / U). -/
def normFactor (m r d : ℕ) (g : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range (d+1), C (g i) * (X ^ (i*r) * U m ^ (d-i))

theorem U_zero {m : ℕ} (hm : 0 < m) : (U m).eval 0 = 1 := by
  simp [U, zero_pow hm.ne']

theorem normFactor_zero {m r d : ℕ} (hr : 0 < r) (hm : 0 < m) (g : ℕ → ℤ) :
    (normFactor m r d g).eval 0 = g 0 := by
  rw [normFactor, sum_range_succ', eval_add, eval_finsetSum]
  have hz : ∀ i : ℕ, (0 : ℤ) ^ ((i+1)*r) = 0 :=
    fun i => zero_pow (Nat.mul_pos (Nat.succ_pos _) hr).ne'
  simp [eval_mul, eval_pow, hz, U_zero hm]

private theorem U_degree (m n : ℕ) : (U m ^ n).natDegree ≤ n*m :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left n (natDegree_add_le_of_degree_le
    (by simp) (natDegree_X_pow m).le))

private theorem term_degree {r m d i : ℕ} (h : r ≤ m) (hi : i ≤ d) :
    ((X : ℤ[X]) ^ (i*r) * U m ^ (d-i)).natDegree ≤ d*m := by
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left i h) (U_degree ..)).trans
    (by rw [← Nat.add_mul, Nat.add_sub_of_le hi])

theorem normFactor_degree {r m d : ℕ} (h : r ≤ m) (g : ℕ → ℤ) :
    (normFactor m r d g).natDegree ≤ d*m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le ..).trans (term_degree h (Nat.le_of_lt_succ (mem_range.mp hi)))

private theorem reflect_U (m n : ℕ) : reflect (n*m) (U m ^ n) = U m ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (U_degree ..) (by simpa using U_degree m 1), ih]
    simp [U, reflect_add, reflect_one, reflect_monomial, revAt_le le_rfl, add_comm]

/-- Reflection exchanges r and s = m - r in the homogeneous substitution. -/
theorem reflect_normFactor {r s m d : ℕ} (hs : r + s = m) (g : ℕ → ℤ) :
    reflect (d*m) (normFactor m r d g) = normFactor m s d g := by
  have hsum (S : Finset ℕ) (f : ℕ → ℤ[X]) :
      reflect (d*m) (∑ i ∈ S, f i) = ∑ i ∈ S, reflect (d*m) (f i) := by
    induction S using Finset.induction_on with
    | empty => simp [reflect_zero]
    | @insert a S ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]
  unfold normFactor
  rw [hsum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : d*m = i*m + (d-i)*m := by rw [← Nat.add_mul, Nat.add_sub_of_le hi']
  have hir : i*r ≤ i*m := Nat.mul_le_mul_left i (by omega)
  rw [reflect_C_mul, e, reflect_mul _ _ (by rwa [natDegree_X_pow]) (U_degree ..),
    reflect_U, reflect_monomial, revAt_le hir, ← hs, Nat.mul_add i r s, Nat.add_sub_cancel_left]

end Trinomial

end

/- # The last coordinate of a divided difference (§2)

Let d = ℓ+1 and let L pick out the coefficient of t^ℓ. For deg f ≤ d the
last coordinate of (f(y)-f(t))/(y-t) is just the degree-d coefficient of f.
We use y = U/X^r and clear the denominators. Taking f to be the minimal
polynomial gives the quotient H. Taking f = z^(ℓ-h) gives the entry at hr.
-/

noncomputable section
namespace Trinomial.Projection

open Polynomial Finset

/-- Identify a polynomial with its finitely supported sequence of coefficients. -/
def coeffEquiv (R : Type*) [CommRing R] : R[X] ≃+ (ℕ →₀ R) :=
  (toFinsuppIso R).toAddEquiv.trans AddMonoidAlgebra.coeffAddEquiv

variable {R : Type*} [CommRing R] (L : R →ₗ[ℤ] ℤ)

/-- Apply L coefficientwise. -/
def project : R[X] →+ ℤ[X] :=
  (coeffEquiv ℤ).symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom L.toAddMonoidHom).comp (coeffEquiv R).toAddMonoidHom)

theorem coeff_project (B : R[X]) (n : ℕ) : (project L B).coeff n = L (B.coeff n) := rfl

private theorem project_mul (Q : ℤ[X]) (B : R[X]) :
    project L (Q.map (Int.castRingHom R) * B) = Q * project L B := by
  ext n
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_map, Int.coe_castRingHom, ← zsmul_eq_mul, map_smul, smul_eq_mul, coeff_project]

private theorem project_C (v : R) : project L (C v) = C (L v) := by
  ext n
  simp only [coeff_project, coeff_C]
  split <;> simp

/-- X^(dr) f(U/X^r), for deg f ≤ d. -/
def substitute (m r d : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (d+1), C (f.coeff i) * (X ^ ((d-i)*r) * U m ^ i)

private theorem substitute_eq (m r d : ℕ) (f : ℤ[X]) :
    substitute m r d f = normFactor m r d (fun i => f.coeff (d-i)) := by
  unfold substitute normFactor
  rw [← sum_range_reflect _ (d+1)]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

variable {t : R} {B : R[X]} {P : ℤ[X]} {r m ℓ : ℕ}
    (hprod : tri r m (-t) * B = P.map (Int.castRingHom R))
    (hL : ∀ i < ℓ, L (t^i) = 0) (h1 : L (t^ℓ) = 1)

include hprod hL h1 in
/-- In the divided difference of z^i, only the term t^ℓ can survive.
It occurs exactly when i = ℓ+1. -/
private theorem power_difference (i : ℕ) (hi : i ≤ ℓ+1) :
    U m ^ i * project L B - X ^ (i*r) * project L (C (t^i) * B) =
      if i = ℓ+1 then X ^ (ℓ*r) * P else 0 := by
  let u := (U m).map (Int.castRingHom R)
  let v := C t * X^r
  have ha : (u - v) * B = P.map (Int.castRingHom R) := by
    rw [← hprod, tri_eq]
    simp only [u, v, U, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_pow, map_X, map_neg]
    ring
  -- Multiply the difference of powers by B before taking the coordinate.
  have hd : (u^i - v^i) * B =
      ∑ j ∈ range i, (X ^ (j*r) * U m ^ (i-1-j) * P).map (Int.castRingHom R) * C (t^j) := by
    rw [← (Commute.all v u).mul_neg_geom_sum₂, mul_comm (u-v), mul_assoc, ha, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [v, u, Polynomial.map_mul, Polynomial.map_pow, map_X, map_pow,
      mul_pow, mul_comm j r, pow_mul]
    ring
  have e := congrArg (project L) hd
  rw [sub_mul, map_sub, show u^i = (U m ^ i).map (Int.castRingHom R) from
    (Polynomial.map_pow _ _).symm, project_mul,
    show v^i * B = (X ^ (i*r)).map (Int.castRingHom R) * (C (t^i) * B) by
      simp only [v, Polynomial.map_pow, map_X, map_pow, mul_pow, mul_comm i r, pow_mul]
      ring, project_mul, map_sum] at e
  rw [e]
  simp_rw [project_mul, project_C]
  have zeroes (n : ℕ) (hn : n ≤ ℓ) :
      ∑ j ∈ range n, X ^ (j*r) * U m ^ (i-1-j) * P * C (L (t^j)) = 0 := by
    exact sum_eq_zero fun j hj => by rw [hL j ((mem_range.mp hj).trans_le hn), C_0, mul_zero]
  split
  · rename_i h
    rw [h, sum_range_succ, ← h, zeroes ℓ le_rfl, h, h1]
    simp
  · exact zeroes i (by omega)

include hprod hL h1 in
/-- The divided-difference identity of §2 after multiplication by X^(ℓr).
For degree below ℓ+1 the right-hand side vanishes. -/
theorem divided_difference {f : ℤ[X]} (hf : f.natDegree ≤ ℓ+1) :
    substitute m r (ℓ+1) f * project L B -
      X ^ ((ℓ+1)*r) * project L (C (aeval t f) * B) =
      C (f.coeff (ℓ+1)) * (X ^ (ℓ*r) * P) := by
  have he : project L (C (aeval t f) * B) =
      ∑ i ∈ range (ℓ+1+1), C (f.coeff i) * project L (C (t^i) * B) := by
    ext n
    rw [coeff_project, coeff_C_mul, aeval_eq_sum_range' (Nat.lt_succ_of_le hf), sum_mul,
      map_sum, finsetSum_coeff]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, coeff_C_mul, coeff_project]
  rw [substitute, sum_mul, he, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range (ℓ+1+1), if i = ℓ+1 then C (f.coeff i) * (X ^ (ℓ*r) * P) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hil := Nat.le_of_lt_succ (mem_range.mp hi)
      have hp : (X : ℤ[X]) ^ ((ℓ+1)*r) = X ^ ((ℓ+1-i)*r) * X ^ (i*r) := by
        rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hil]
      rw [hp]
      calc
        _ = C (f.coeff i) * X ^ ((ℓ+1-i)*r) *
            (U m ^ i * project L B - X ^ (i*r) * project L (C (t^i) * B)) := by ring
        _ = _ := by
          rw [power_difference L hprod hL h1 i hil]
          split
          · subst i
            simp
          · rw [mul_zero]
    _ = _ := by rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_self _))]

private theorem coprime_X {N : ℤ[X]} (h : N.eval 0 = 1) : IsCoprime N X := by
  obtain ⟨Q, hQ⟩ := (X_dvd_iff (f := N - 1)).mpr (by simp [coeff_zero_eq_eval_zero, h])
  exact ⟨1, -Q, by rw [one_mul, neg_mul, mul_comm Q, ← hQ]; ring⟩

include hprod hL h1 in
/-- Take f = M. Since N(0) = 1, the quotient H is integral. -/
theorem norm_quotient {M : ℤ[X]} (hd : M.natDegree = ℓ+1)
    (hr : 0 < r) (hm : 0 < m) (hM : M.Monic) (ht : aeval t M = 0) :
    ∃ H : ℤ[X], P = normFactor m r (ℓ+1) (fun i => M.coeff (ℓ+1-i)) * H ∧
      project L B = X ^ (ℓ*r) * H := by
  let N := normFactor m r (ℓ+1) (fun i => M.coeff (ℓ+1-i))
  have htop : M.coeff (ℓ+1) = 1 := hd ▸ hM.coeff_natDegree
  have hN : N.eval 0 = 1 := (normFactor_zero hr hm _).trans htop
  have he : N * project L B = X ^ (ℓ*r) * P := by
    simpa only [substitute_eq, ht, C_0, zero_mul, map_zero, mul_zero, sub_zero, htop,
      C_1, one_mul] using divided_difference L hprod hL h1 hd.le
  have hdvd : N ∣ P := (coprime_X hN).pow_right.dvd_of_dvd_mul_left ⟨_, he.symm⟩
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨H, hH, ?_⟩
  have hn : N ≠ 0 := by intro h; simp [h] at hN
  apply mul_left_cancel₀ hn
  rw [he, hH, mul_left_comm]

include hprod hL h1 in
/-- Take f = z^(ℓ-h). We determine the whole projected polynomial. -/
theorem monomial_projection {H : ℤ[X]} (hH : project L B = X ^ (ℓ*r) * H)
    (h : ℕ) (hh : h ≤ ℓ) :
    project L (C (t^(ℓ-h)) * B) = X ^ (h*r) * (U m ^ (ℓ-h) * H) := by
  have hi : ℓ-h < ℓ+1 := by omega
  have hs : substitute m r (ℓ+1) (X^(ℓ-h)) = X ^ ((h+1)*r) * U m ^ (ℓ-h) := by
    simp [substitute, coeff_X_pow, apply_ite C, ite_mul, hi.le,
      show ℓ+1-(ℓ-h) = h+1 by omega]
  have e := divided_difference L hprod hL h1 (f := X^(ℓ-h)) (by rw [natDegree_X_pow]; omega)
  rw [hs, aeval_X_pow, coeff_X_pow, if_neg hi.ne', C_0, zero_mul, sub_eq_zero, hH] at e
  apply mul_left_cancel₀ (pow_ne_zero ((ℓ+1)*r) (X_ne_zero (R := ℤ)))
  rw [← e, Nat.succ_mul, Nat.succ_mul, pow_add, pow_add]
  ring

include hprod hL h1 in
/-- The coefficient of X^(hr) is one since both U and H have constant term one. -/
theorem progression_entry {H : ℤ[X]} (hH : project L B = X ^ (ℓ*r) * H)
    (hm : 0 < m) (h0 : H.eval 0 = 1) (h : ℕ) (hh : h ≤ ℓ) :
    L (t^(ℓ-h) * B.coeff (h*r)) = 1 := by
  have he := monomial_projection L hprod hL h1 hH h hh
  have hc : (U m ^ (ℓ-h) * H).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, U_zero hm, one_pow, h0, one_mul]
  rw [← coeff_C_mul, ← coeff_project, he]
  simpa only [zero_add, hc] using coeff_X_pow_mul (U m ^ (ℓ-h) * H) (h*r) 0

/-- Fix the last coordinate once for both choices of f. -/
theorem last_coordinate (b : PowerBasis ℤ R) {ℓ : ℕ} (hd : b.dim = ℓ+1) :
    ∃ L : R →ₗ[ℤ] ℤ, (∀ i < ℓ, L (b.gen^i) = 0) ∧ L (b.gen^ℓ) = 1 := by
  let j : Fin b.dim := ⟨ℓ, by omega⟩
  refine ⟨b.basis.coord j, ?_, ?_⟩
  · intro i hi
    let l : Fin b.dim := ⟨i, by omega⟩
    have hne : l ≠ j := ne_of_lt (show l < j from hi)
    rw [Module.Basis.coord_apply, ← b.basis_eq_pow l, b.basis.repr_self_apply]
    simp [hne]
  · rw [Module.Basis.coord_apply, ← b.basis_eq_pow j, b.basis.repr_self_apply]
    simp

end Trinomial.Projection

end

/- # The binary product and the support conditions of §3 -/

noncomputable section
namespace Trinomial

open Polynomial

/-- The two support conditions used in the coefficient comparison.
The integer indices include all zeroes on the left. -/
structure Rows (c : ℤ → ℤ) (r s : ℤ) (d : ℕ) : Prop where
  gap : c s = 0
  step : ∀ n, c (n-r) ≤ c n + c (n-(r+s))
  top : ∀ h : ℕ, h ≤ d → c (h*r) = 1
  bottom : ∀ h : ℕ, h < d → c (h*r+(r+s)) = 1

theorem IsBinary.bounds {P : ℤ[X]} (h : IsBinary P) (n : ℤ) :
    0 ≤ Trinomial.coeffZ P n ∧ Trinomial.coeffZ P n ≤ 1 := by
  rcases h.coeffZ n with e | e <;> omega

namespace FractionalCase

variable (f : FractionalCase)

theorem integral : IsIntegral ℤ f.a := by
  simpa only [tri, trinomial_middle_coeff f.r_pos (show f.r < f.m by linarith [f.oriented])]
    using OMA.R_Mathoverflow339137_mathoverflow_339137_R3.coeff_isIntegral (trinomial_monic (u := (1 : ℝ)) (v := f.a) f.r_pos
      (show f.r < f.m by linarith [f.oriented])) f.monic f.binary f.r

theorem degree_ge_two : 2 ≤ (minpoly ℤ (-f.a)).natDegree := by
  apply (minpoly.two_le_natDegree_iff f.integral.neg).mpr
  rintro ⟨z, hz⟩
  change (z : ℝ) = -f.a at hz
  have h₀ : z < 0 := by exact_mod_cast (show (z : ℝ) < 0 by linarith [f.a_pos])
  have h₁ : -1 < z := by exact_mod_cast (show -1 < (z : ℝ) by linarith [f.a_lt_one])
  omega

/-- Use one divided-difference identity for M and each z^(d-1-h).
The first choice gives the integral cofactor H used in the second. -/
theorem norm_and_progression {P : ℤ[X]}
    (hp : P.map (algebraMap ℤ ℝ) = tri f.r f.m f.a * f.B) :
    let M := minpoly ℤ (-f.a)
    let d := M.natDegree
    normFactor f.m f.r d (fun i => M.coeff (d-i)) ∣ P ∧
      ∀ h < d, f.B.coeff (h*f.r) ≠ 0 := by
  let S := Algebra.adjoin ℤ ({-f.a} : Set ℝ)
  let b : PowerBasis ℤ S := Algebra.adjoin.powerBasis' f.integral.neg
  let ι := S.val.toRingHom
  have hi : Function.Injective ι := fun _ _ h => Subtype.ext h
  have ht : ι b.gen = -f.a := by
    unfold b
    rw [Algebra.adjoin.powerBasis'_gen]
    rfl
  have ha : (tri f.r f.m (-b.gen)).map ι = tri f.r f.m f.a := by
    simp [tri_eq, ht]
  have hm : (tri f.r f.m f.a).Monic := trinomial_monic f.r_pos (by linarith [f.oriented])
  have hP : (P.map (Int.castRingHom S)).map ι = tri f.r f.m f.a * f.B := by
    rw [map_map, ← hp]
    congr 1
  obtain ⟨B, hB⟩ := (mem_lifts _).mp (cofactor_lifts ι hi hm
    ((mem_lifts _).mpr ⟨_, ha⟩) ((mem_lifts _).mpr ⟨_, hP⟩))
  have he : tri f.r f.m (-b.gen) * B = P.map (Int.castRingHom S) := by
    apply Polynomial.map_injective ι hi
    rw [Polynomial.map_mul, ha, hB, hP]
  let M := minpoly ℤ (-f.a)
  have heval : aeval b.gen M = 0 := by
    apply hi
    change S.val (aeval b.gen M) = S.val 0
    rw [← aeval_algHom_apply, map_zero]
    change aeval (ι b.gen) M = 0
    rw [ht]
    exact minpoly.aeval ..
  have hd : 2 ≤ M.natDegree := f.degree_ge_two
  have hm0 : 0 < f.m := by linarith [f.oriented]
  let ℓ := M.natDegree - 1
  have hdeg : M.natDegree = ℓ+1 := by unfold ℓ; omega
  obtain ⟨L,hL,h1⟩ := Projection.last_coordinate b (ℓ := ℓ) hdeg
  obtain ⟨H, hH, hproj⟩ := Projection.norm_quotient L he hL h1 hdeg f.r_pos hm0
    (minpoly.monic f.integral.neg) heval
  have hP0 : P.eval 0 = 1 := by
    have hb : f.B.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, f.constant_one]
    have hc := congrArg (fun Q : ℝ[X] => Q.coeff 0) hp
    simp [coeff_zero_eq_eval_zero, tri_eq, hb, zero_pow f.r_pos.ne',
      zero_pow hm0.ne'] at hc
    exact hc
  have h0 : H.eval 0 = 1 := by
    rw [hH, eval_mul, normFactor_zero f.r_pos hm0, Nat.sub_zero, ← hdeg,
      (minpoly.monic f.integral.neg).coeff_natDegree, one_mul] at hP0
    exact hP0
  constructor
  · exact ⟨H, by simpa only [← hdeg] using hH⟩
  · intro h hh
    change h < M.natDegree at hh
    have hentry := Projection.progression_entry L he hL h1 hproj hm0 h0 h (by omega)
    rw [← hB, coeff_map]
    intro hz
    have hb : B.coeff (h*f.r) = 0 := hi (hz.trans (map_zero ι).symm)
    simp [hb] at hentry

private theorem bounds (n : ℤ) : 0 ≤ coeffZ f.B n ∧ coeffZ f.B n ≤ 1 := by
  have h : 0 ≤ coeffZ f.B n := by unfold coeffZ; split; apply f.nonnegative; rfl
  have h' (i : ℤ) : 0 ≤ coeffZ f.B i := by unfold coeffZ; split; apply f.nonnegative; rfl
  refine ⟨h, ?_⟩
  have hu : coeffZ (tri f.r f.m f.a * f.B) n ≤ 1 := by
    rcases f.binary.coeffZ n with e | e <;> simp [e]
  rw [recurrence] at hu
  linarith [h' (n-f.m), mul_nonneg f.a_pos.le (h' (n-f.r))]

private theorem small (n : ℤ) : f.a * coeffZ f.B n < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (f.bounds n).2 f.a_pos.le)
    f.a_lt_one

theorem rows {P : ℤ[X]} {s d : ℕ} (hs : f.r + s = f.m)
    (hp : P.map (algebraMap ℤ ℝ) = tri f.r f.m f.a * f.B)
    (hnz : ∀ h < d, f.B.coeff (h*f.r) ≠ 0) : IsBinary P ∧ Rows (coeffZ P) f.r s d := by
  have hc : IsBinary P := by
    intro n
    have h := f.binary n
    rw [← hp, coeff_map] at h
    change (P.coeff n : ℝ) = 0 ∨ (P.coeff n : ℝ) = 1 at h
    exact_mod_cast h
  have eq (n : ℤ) : ((coeffZ P n : ℤ) : ℝ) =
      coeffZ f.B n + coeffZ f.B (n-(f.r+s)) + f.a * coeffZ f.B (n-f.r) := by
    have h := recurrence f.r f.m f.a f.B n
    rw [← hp, ← hs, Nat.cast_add] at h
    convert! h using 1
    simp only [coeffZ, coeff_map]
    split <;> simp
  have pos (n : ℤ) (h : 0 < ((coeffZ P n : ℤ) : ℝ)) : coeffZ P n = 1 :=
    (hc.coeffZ _).resolve_left (by intro hz; simp [hz] at h)
  have hzero (n : ℤ) (h : coeffZ P n = 0) :
      coeffZ f.B n = 0 ∧ coeffZ f.B (n-f.r) = 0 := by
    have e := eq n
    rw [h, Int.cast_zero] at e
    have h₁ := (f.bounds n).1
    have h₂ := (f.bounds (n-(f.r+s))).1
    have h₃ := (f.bounds (n-f.r)).1
    constructor
    · linarith [mul_nonneg f.a_pos.le h₃]
    · by_contra hn
      linarith [mul_pos f.a_pos (lt_of_le_of_ne h₃ (Ne.symm hn))]
  have hpos (h : ℕ) (hh : h < d) : 0 < coeffZ f.B (h*f.r) := by
    apply lt_of_le_of_ne (f.bounds _).1
    rw [← Nat.cast_mul, coeffZ_natCast]
    exact (hnz h hh).symm
  have hb : coeffZ f.B 0 = 1 := f.constant_one
  have hr := f.r_pos
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · have e := eq (f.r+s)
    rw [sub_self, add_sub_cancel_left, hb] at e
    have hu : ((coeffZ P (f.r+s) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (hc.bounds (f.r+s)).2
    have hz : coeffZ f.B s = 0 := by
      by_contra hn
      linarith [(f.bounds (f.r+s)).1, mul_pos f.a_pos
        (lt_of_le_of_ne (f.bounds s).1 (Ne.symm hn))]
    have e' := eq s
    rw [hz, coeffZ_of_neg f.B (show (s : ℤ) - (f.r+s) < 0 by omega)] at e'
    apply (hc.coeffZ _).resolve_right
    intro h
    rw [h, Int.cast_one] at e'
    linarith [f.small (s-f.r)]
  · intro n
    by_contra hn
    obtain ⟨h₁,h₂,h₃⟩ : coeffZ P n = 0 ∧ coeffZ P (n-(f.r+s)) = 0 ∧
        coeffZ P (n-f.r) = 1 := by
      have := hc.bounds (n-f.r)
      have := hc.bounds n
      have := hc.bounds (n-(f.r+s))
      omega
    have e := eq (n-f.r)
    rw [h₃, Int.cast_one, (hzero _ h₁).2, show n-f.r-(f.r+s) = n-(f.r+s)-f.r by ring,
      (hzero _ h₂).2] at e
    linarith [f.small (n-f.r-f.r)]
  · rintro (_|h) hh
    · simp only [Nat.cast_zero, zero_mul]
      apply pos
      rw [eq, hb]
      linarith [(f.bounds (0-(f.r+s))).1, mul_nonneg f.a_pos.le (f.bounds (0-f.r)).1]
    · apply pos
      rw [eq, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
      linarith [(f.bounds (h*f.r+f.r)).1, (f.bounds (h*f.r+f.r-(f.r+s))).1,
        mul_pos f.a_pos (hpos h hh)]
  · intro h hh
    apply pos
    rw [eq, add_sub_cancel_right]
    linarith [hpos h hh, (f.bounds (h*f.r+(f.r+s))).1,
      mul_nonneg f.a_pos.le (f.bounds (h*f.r+(f.r+s)-f.r)).1]

end FractionalCase
end Trinomial

end

/- # The two-column contradiction (§3)

Only four entries of the difference are needed after its first nonzero
column. The second column enters through one linear combination.
-/

namespace Trinomial

/-- Coefficients of the product by 1 + e (X^m - X^r). -/
def adjust (c : ℤ → ℤ) (m r e n : ℤ) : ℤ := c n + e * (c (n-m) - c (n-r))

def difference (c j : ℤ → ℤ) (r s e n : ℤ) : ℤ :=
  adjust j (r+s) s e n - adjust c (r+s) r e n

namespace Columns

variable {c j : ℤ → ℤ} {r s e : ℤ} {k d : ℕ}

/-- The bottom entry of column h, bounded using the two progressions of ones. -/
private theorem lower (rows : Rows c r s d) (hj : ∀ n, j n ≤ 1) (e : ℤ)
    (h : ℕ) (hl : 2 ≤ h) (hu : h ≤ d) :
    difference c j r s e (h*r+s) ≤ e * (j (h*r-r) - j (h*r)) := by
  have h₀ : (h : ℤ)*r+s = ((↑(h-1 : ℕ) : ℤ)*r+(r+s)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h₁ : (h : ℤ)*r+s-(r+s) = (↑(h-1 : ℕ) : ℤ)*r := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h₂ : (h : ℤ)*r+s-r = (↑(h-2 : ℕ) : ℤ)*r+(r+s) := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
  have htop : c (h*r+s) = 1 := h₀.symm ▸ rows.bottom (h-1) (by omega)
  unfold difference adjust
  rw [htop, h₂, rows.bottom _ (by omega), h₁, rows.top _ (by omega),
    show (↑(h-1 : ℕ) : ℤ)*r = h*r-r by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
    add_sub_cancel_right]
  linarith [hj (h*r+s)]

/-- Propagate zeros leftwards in steps of s. At each step the extra digit
belongs to the preceding progression, or has negative index. -/
private theorem backwards (hr : 0 < r) (hs : r < s) (hk : 2 ≤ k)
    (pos : ∀ n, 0 ≤ j n) (neg : ∀ n < 0, j n = 0)
    (start : ∀ h : ℕ, 1 ≤ h → h < k → j (h*r) = 0)
    (step : ∀ n, n+s < k*r → j n ≤ j (n+s) + j (n-r)) :
    j (k*r-(r+s)) = 0 ∧ j (k*r+s-k*s) ≤ j (k*r-s) := by
  have stair (h : ℕ) (hu : h < k) (l : ℕ) (hl : 0 < h ∨ 0 < l) :
      j (h*r-l*s) = 0 := by
    induction h generalizing l with
    | zero =>
      have : 0 < l := by omega
      apply neg
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      exact neg_neg_of_pos (mul_pos (by omega) (by omega))
    | succ h ih =>
      induction l with
      | zero => simpa using start (h+1) (by omega) hu
      | succ l il =>
        have a := il (Or.inl (by omega))
        have b := ih (by omega) (l+1) (Or.inr (by omega))
        let n : ℤ := (↑(h+1 : ℕ) : ℤ)*r - (↑(l+1 : ℕ) : ℤ)*s
        have en : n+s = (↑(h+1 : ℕ) : ℤ)*r - l*s := by unfold n; push_cast; ring
        have er : n-r = h*r - (↑(l+1 : ℕ) : ℤ)*s := by unfold n; push_cast; ring
        have hn : n+s < k*r := by
          rw [en]
          exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (by omega) (by omega)))
            (mul_lt_mul_of_pos_right (by omega) hr)
        have hstep := step n hn
        rw [en, er, a, b] at hstep
        exact le_antisymm (by simpa [n] using hstep) (pos _)
  have prev (l : ℕ) (hl : 0 < l) : j (k*r-l*s-r) = 0 := by
    rw [show (k : ℤ)*r-l*s-r = (↑(k-1 : ℕ) : ℤ)*r-l*s by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact stair _ (by omega) _ (Or.inr hl)
  have tail (l : ℕ) : j (k*r-(↑(l+1 : ℕ) : ℤ)*s) ≤ j (k*r-s) := by
    induction l with
    | zero => simp
    | succ l ih =>
      let n : ℤ := k*r - (↑(l+1+1 : ℕ) : ℤ)*s
      have en : n+s = k*r-(↑(l+1 : ℕ) : ℤ)*s := by unfold n; push_cast; ring
      have hn : n+s < k*r := by rw [en]; exact sub_lt_self _ (mul_pos (by omega) (by omega))
      have h := step n hn
      rw [en, show j (n-r) = 0 from prev (l+1+1) (by omega), add_zero] at h
      exact h.trans ih
  constructor
  · simpa [sub_add_eq_sub_sub_swap] using prev 1 (by decide)
  · rw [show (k : ℤ)*r+s-k*s = k*r-(↑(k-2+1 : ℕ) : ℤ)*s by
      rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_ofNat, Nat.cast_one]; ring]
    exact tail _

/-- The first column fixes the sign and rules out the borderline k = 2
when the trace is one. -/
private theorem sign (hr : 0 < r) (hs : r < s) (hk : 2 ≤ k) (hd : k < d)
    (rows : Rows c r s d) (hc : ∀ n, 0 ≤ c n) (hcneg : ∀ n < 0, c n = 0)
    (hj : ∀ n, j n = 0 ∨ j n = 1) (hjneg : ∀ n < 0, j n = 0)
    (he : e = 0 ∨ e = 1) (trace : j r = 1-e)
    (early : ∀ h : ℕ, 2 ≤ h → h < k → difference c j r s e (h*r+s) = 0)
    (before : ∀ n < k*r, 0 ≤ adjust j (r+s) s e n)
    {a : ℤ} (ha : a ≠ 0) (first : difference c j r s e (k*r) = -a)
    (second : difference c j r s e (k*r+s) = a * j (k*r+s-k*s)) :
    j (k*r) = 0 ∧ 1 ≤ a ∧ 1+e < k := by
  have jle (n : ℤ) : j n ≤ 1 := by rcases hj n with h|h <;> omega
  have jpos (n : ℤ) : 0 ≤ j n := by rcases hj n with h|h <;> omega
  unfold difference adjust at first
  rw [rows.top _ hd.le] at first
  rcases he with rfl | rfl
  · simp only [zero_mul, add_zero] at first
    rcases hj (k*r) with h|h <;> omega
  have starts (h : ℕ) (hl : 1 ≤ h) (hu : h < k) : j (h*r) = 0 := by
    induction h with
    | zero => omega
    | succ h ih =>
      by_cases hz : h = 0
      · subst h; simpa using trace
      have lb := lower rows jle 1 (h+1) (by omega) (by omega)
      rw [early _ (by omega) hu, show (↑(h+1 : ℕ) : ℤ)*r-r = h*r by push_cast; ring,
        ih (by omega) (by omega)] at lb
      have := jpos ((↑(h+1 : ℕ) : ℤ)*r)
      omega
  have step (n : ℤ) (hn : n+s < k*r) : j n ≤ j (n+s) + j (n-r) := by
    have h := before (n+s) hn
    unfold adjust at h
    rw [add_sub_cancel_right, show n+s-(r+s) = n-r by ring] at h
    omega
  obtain ⟨hz,hv⟩ := backwards hr hs hk jpos hjneg starts step
  have prev : j (k*r-r) = 0 := by
    rw [show (k : ℤ)*r-r = (↑(k-1 : ℕ) : ℤ)*r by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact starts _ (by omega) (by omega)
  have cp : c (k*r-r) = 1 := by
    rw [show (k : ℤ)*r-r = (↑(k-1 : ℕ) : ℤ)*r by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    exact rows.top _ (by omega)
  have lb := lower rows jle 1 k hk hd.le
  rw [second, prev] at lb
  have := hc (k*r-(r+s))
  have := jpos (k*r)
  have := jpos (k*r-s)
  rcases hj (k*r+s-k*s) with h | h <;> rw [h] at lb
  · refine ⟨by omega, by omega, ?_⟩
    by_contra hn
    have hk2 : k = 2 := by omega
    subst k
    norm_num at first h hz cp lb
    rw [show 2*r+s-2*s = 2*r-s by ring] at h
    rw [hcneg _ (by omega), h, hz, cp] at first
    have := jpos (2*r)
    omega
  · omega

/-- Eliminate the next coefficient by adding j_w times the upper entry
to the lower one. The resulting integer is simultaneously greater than
j_(w+s) and at most j_(w+s). -/
theorem exclude (hr : 0 < r) (hs : r < s) (hk : 2 ≤ k) (hd : k < d)
    (rows : Rows c r s d) (hc : ∀ n, 0 ≤ c n) (hcneg : ∀ n < 0, c n = 0)
    (hj : ∀ n, j n = 0 ∨ j n = 1) (hjneg : ∀ n < 0, j n = 0)
    (he : e = 0 ∨ e = 1) (trace : j r = 1-e)
    (early : ∀ h : ℕ, 2 ≤ h → h < k → difference c j r s e (h*r+s) = 0)
    (pre : ∀ n < k*r, difference c j r s e n = 0)
    {a : ℤ} (ha : a ≠ 0) (first : difference c j r s e (k*r) = -a)
    (second : difference c j r s e (k*r+s) = a * j (k*r+s-k*s))
    (last : let w := k*r+r-k*s
            difference c j r s e (k*r+(r+s)) + j w * difference c j r s e (k*r+r) =
              a * (k-1-e+j (w+s))) : False := by
  have before (n : ℤ) (hn : n < k*r) : 0 ≤ adjust j (r+s) s e n := by
    rw [show adjust j (r+s) s e n = adjust c (r+s) r e n from sub_eq_zero.mp (pre n hn)]
    unfold adjust
    rcases he with rfl | rfl
    · simpa using hc n
    · have := rows.step n
      omega
  obtain ⟨hu,ha',hke⟩ := sign hr hs hk hd rows hc hcneg hj hjneg he trace early before
    ha first second
  let w : ℤ := k*r+r-k*s
  have jl (n : ℤ) : j n ≤ 1 := by rcases hj n with h|h <;> omega
  have jp (n : ℤ) : 0 ≤ j n := by rcases hj n with h|h <;> omega
  have hks : r+s < k*s := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ k by omega) (show 0 ≤ s by omega)
    omega
  have hur : (k : ℤ)*r < k*s := mul_lt_mul_of_pos_left hs (by omega)
  have hlo : e*j w ≤ j (w+s) := by
    have h := before (w+s) (by unfold w; omega)
    unfold adjust at h
    rw [add_sub_cancel_right, hjneg (w+s-(r+s)) (by unfold w; omega)] at h
    linarith
  have lb := lower rows jl e (k+1) (by omega) hd
  rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right, hu, add_assoc] at lb
  have htop : c (k*r+r) = 1 := by
    simpa [add_mul] using rows.top (k+1) hd
  have hupper : difference c j r s e (k*r+(r+s)) + j w * difference c j r s e (k*r+r)
      ≤ e*j w := by
    have := jp (k*r+r)
    have := jl (k*r+r)
    have := jl (k*r+r-(r+s))
    have := jp (k*r+r-s)
    have := hc (k*r+r-(r+s))
    have hct := rows.top k hd.le
    rcases hj w with hw|hw <;> rw [hw]
    · rcases he with rfl | rfl <;> omega
    · unfold difference adjust
      rw [htop, add_sub_cancel_right ((k : ℤ)*r) r, hct]
      unfold difference adjust at lb
      rcases he with rfl | rfl <;> omega
  have hv : j (w+s) < a * (k-1-e+j (w+s)) := by
    have h₀ : j (w+s) < k-1-e+j (w+s) := by omega
    exact h₀.trans_le (le_mul_of_one_le_left ((jp _).trans h₀.le) ha')
  exact (not_lt_of_ge (hupper.trans hlo)) (last.symm ▸ hv)

end Columns
end Trinomial

/- # Direct coefficient comparison

For t = r or s, the two products share the same cofactor H. Multiplying
each by U - e X^t changes the homogeneous coefficients to the differences
g i - e * g (i-1). For the first index k where g k differs from e, all
terms of indices 1 through k-1 vanish. The term of index zero cancels
between the two products. The gap in the r-row then reduces the four
required entries to indices k and k+1 and coefficients of H up to degree m.
-/

namespace Trinomial.Direct

open Polynomial Finset

def delta (d : ℕ) (e : ℤ) (g : ℕ → ℤ) (i : ℕ) : ℤ :=
  (if i ≤ d then g i else 0) - e * g (i-1)

private lemma coeffZ_sum (f : ℕ → ℤ[X]) (s : Finset ℕ) (n : ℤ) :
    coeffZ (∑ i ∈ s, f i) n = ∑ i ∈ s, coeffZ (f i) n := by
  by_cases h : 0 ≤ n <;> simp [coeffZ,h]

private lemma norm_all (m t d : ℕ) (g : ℕ → ℤ) (H : ℤ[X]) (n : ℤ) :
    coeffZ (normFactor m t d g * H) n =
      ∑ i ∈ range (d+1), g i * coeffZ ((U m)^(d-i)*H) (n - (i:ℤ)*t) := by
  rw [normFactor, Finset.sum_mul, coeffZ_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_assoc, coeffZ_C_mul, coeffZ_X_pow_mul, Nat.cast_mul]

theorem norm_entry (m t d : ℕ) (g : ℕ → ℤ) (H : ℤ[X]) (n : ℤ) (hg : g 0 = 1) :
    coeffZ (normFactor m t d g * H) n = coeffZ ((U m)^d * H) n +
      ∑ i ∈ Ico 1 (d+1), g i * coeffZ ((U m)^(d-i)*H) (n - (i:ℤ)*t) := by
  rw [norm_all, sum_range_eq_add_Ico _ (Nat.succ_pos d)]
  simp only [hg, Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul]

theorem delta_entry (m t d : ℕ) (e : ℤ) (g : ℕ → ℤ) (H : ℤ[X]) (n : ℤ)
    (hg : g 0 = 1) :
    coeffZ (normFactor m t d g * H) n + coeffZ (normFactor m t d g * H) (n-m) -
        e * coeffZ (normFactor m t d g * H) (n-t) = coeffZ ((U m)^(d+1)*H) n +
      ∑ i ∈ Ico 1 (d+2), delta d e g i * coeffZ ((U m)^(d+1-i)*H) (n-(i:ℤ)*t) := by
  let b (i : ℕ) := coeffZ ((U m)^(d+1-i)*H) (n-(i:ℤ)*t)
  have h₁ : coeffZ (normFactor m t d g * H) n + coeffZ (normFactor m t d g * H) (n-m) =
      coeffZ ((U m)^(d+1)*H) n + ∑ i ∈ Ico 1 (d+2), (if i ≤ d then g i else 0) * b i := by
    have a : coeffZ (normFactor m t d g * (U m * H)) n =
        coeffZ (normFactor m t d g * H) n + coeffZ (normFactor m t d g * H) (n-m) := by
      rw [mul_left_comm, U, add_mul, one_mul, coeffZ_add, coeffZ_X_pow_mul]
    rw [← a, norm_entry m t d g _ n hg, ← mul_assoc, ← pow_succ,
      sum_Ico_succ_top (show 1 ≤ d+1 by omega)]
    simp only [Nat.not_succ_le_self, if_false, zero_mul, add_zero]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have le : i ≤ d := Nat.le_of_lt_succ (mem_Ico.mp hi).2
    unfold b
    rw [if_pos le, ← mul_assoc, ← pow_succ, show d-i+1 = d+1-i by omega]
  have h₂ : e * coeffZ (normFactor m t d g * H) (n-t) =
      ∑ i ∈ Ico 1 (d+2), (e * g (i-1)) * b i := by
    rw [norm_all, Finset.mul_sum, sum_Ico_eq_sum_range, show d+2-1=d+1 by omega]
    refine sum_congr rfl fun i _ => ?_
    unfold b
    rw [show 1+i-1=i by omega, show d+1-(1+i)=d-i by omega, mul_assoc,
      show n-((1+i:ℕ):ℤ)*t = n-t-(i:ℤ)*t by push_cast; ring]
  rw [h₁, h₂, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [delta, sub_mul, b]

variable {m r t d k : ℕ} {g : ℕ → ℤ} {H : ℤ[X]} {n : ℤ}

private theorem low (hn : n < m) (d : ℕ) (H : ℤ[X]) :
    coeffZ (U m ^ d * H) n = coeffZ H n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, show U m = 1 + X^m from rfl, add_mul, one_mul,
      coeffZ_add, coeffZ_X_pow_mul, coeffZ_of_neg _ (show n-↑m < 0 by omega), add_zero]
    exact ih

private theorem middle (hm : 0 < m) (d : ℕ) (h0 : coeffZ H 0 = 1) :
    coeffZ (U m ^ d * H) m = coeffZ H m + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, show U m = 1 + X^m from rfl, add_mul, one_mul,
      coeffZ_add, coeffZ_X_pow_mul, sub_self]
    change coeffZ (U m ^ d * H) m + coeffZ (U m ^ d * H) 0 = _
    rw [ih, low (by omega) d, h0]
    omega

/-- Contribution to one coefficient from terms of index at least k. -/
private noncomputable def tail (m t d k : ℕ) (g : ℕ → ℤ) (H : ℤ[X]) (n : ℤ) : ℤ :=
  ∑ i ∈ Ico k (d+1), g i * coeffZ (U m ^ (d-i) * H) (n-i*t)

private theorem tail_step (hk : k ≤ d) :
    tail m t d k g H n = g k * coeffZ (U m ^ (d-k) * H) (n-k*t) +
      tail m t d (k+1) g H n := sum_eq_sum_Ico_succ_bot (by omega : k < d+1) _

private theorem tail_zero (hn : n < k*t) : tail m t d k g H n = 0 := by
  apply sum_eq_zero
  intro i hi
  have h : (k:ℤ) * t ≤ i * t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hi).1) (by omega)
  rw [coeffZ_of_neg _ (by omega), mul_zero]

private theorem tail_first (hk : k ≤ d) (ht : t ≤ m) (hn : n < (k:ℤ)*t+t) :
    tail m t d k g H n = g k * coeffZ H (n-k*t) := by
  rw [tail_step hk, low (by omega) (d-k), tail_zero, add_zero]
  rw [Nat.cast_succ, add_mul, one_mul]
  exact hn

private theorem tail_skip (hk : 1 ≤ k) (hz : ∀ i, 1 ≤ i → i < k → g i = 0) :
    tail m t d 1 g H n = tail m t d k g H n := by
  symm
  apply sum_subset (Ico_subset_Ico_left hk)
  intro i hi h
  simp only [mem_Ico] at hi h
  rw [hz i hi.1 (by omega), zero_mul]

private theorem tail_gap {s : ℕ} {l : ℕ} (hr : 0 < r)
    (hg : ∀ i : ℕ, coeffZ H (s-i*r) = 0) (hl : l ≤ k) :
    tail (r+s) r d k g H (l*r+s) = 0 := by
  apply sum_eq_zero
  intro i hi
  have h : l ≤ i := hl.trans (mem_Ico.mp hi).1
  have h' : 0 ≤ ((i-l : ℕ) : ℤ) * r := by positivity
  rw [show (l:ℤ)*r+s-i*r = s-↑(i-l:ℕ)*r by rw [Nat.cast_sub h]; ring,
    low (by omega), hg, mul_zero]

/-- A zero below degree m propagates backwards along the r-row, first in the
binary product and then, by triangularity, in the common cofactor. -/
private theorem gaps {s : ℕ} {P : ℤ[X]} (hr : 0 < r) (hg : g 0 = 1)
    (prod : P = normFactor (r+s) r d g * H) (hp : IsBinary P)
    (rows : Rows (coeffZ P) r s d) (i : ℕ) : coeffZ H (s-i*r) = 0 := by
  have pg (j : ℕ) : coeffZ P (s-j*r) = 0 := by
    induction j with
    | zero => simpa using rows.gap
    | succ j ih =>
      have h := rows.step (s-j*r)
      have hr' : 0 ≤ (j:ℤ)*r := by positivity
      rw [ih, coeffZ_of_neg _ (show (s:ℤ)-j*r-(r+s) < 0 by omega)] at h
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact le_antisymm (by simpa using h) (hp.bounds _).1
  induction i using (measure fun j : ℕ => s+1-j*r).wf.induction with
  | h i ih =>
    by_cases hn : (s:ℤ)-i*r < 0
    · exact coeffZ_of_neg _ hn
    have hi : 0 ≤ (i:ℤ)*r := by positivity
    have h := pg i
    rw [prod, norm_entry _ _ _ _ _ _ hg, low (by omega)] at h
    have z : tail (r+s) r d 1 g H (s-i*r) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' : 0 < j := (mem_Ico.mp hj).1
      have lt := Nat.mul_pos hj' hr
      have hjr : 0 < (j:ℤ)*r := by positivity
      rw [low (by omega), show (s:ℤ)-i*r-j*r = s-↑(i+j:ℕ)*r by push_cast; ring,
        ih (i+j), mul_zero]
      change s+1-(i+j)*r < s+1-i*r
      rw [add_mul]
      have : i*r ≤ s := by exact_mod_cast (show (i:ℤ)*r ≤ s by omega)
      omega
    change coeffZ H (s-i*r) + tail (r+s) r d 1 g H (s-i*r) = 0 at h
    rwa [z, add_zero] at h

/-- Multiplying by U - e X^t kills every intermediate coefficient
up to the first index k where g differs from e. -/
private theorem adjusted {e : ℤ} {P : ℤ[X]} (hg : g 0 = 1)
    (prod : P = normFactor m t d g * H) (he : e = 0 ∨ e = 1) (hk : 1 ≤ k)
    (hz : ∀ i, 1 ≤ i → i < k → delta d e g i = 0) (n : ℤ) :
    adjust (coeffZ P) m t e n + (1-e)*adjust (coeffZ P) m t e (n-m) =
      coeffZ (U m ^ (d+1)*H) n + tail m t (d+1) k (delta d e g) H n := by
  rw [← tail_skip hk hz, prod]
  refine Eq.trans ?_ (delta_entry m t d e g H n hg)
  rcases he with rfl | rfl <;> unfold adjust <;> ring

private theorem before {s : ℕ} {e : ℤ} {P J : ℤ[X]} (hr : 0 < r) (hs : r < s)
    (rel : ∀ n, difference (coeffZ P) (coeffZ J) r s e n +
        (1-e)*difference (coeffZ P) (coeffZ J) r s e (n-(r+s)) =
        tail (r+s) s d k g H n - tail (r+s) r d k g H n)
    (n : ℤ) (hn : n < k*r) : difference (coeffZ P) (coeffZ J) r s e n = 0 := by
  induction n using (measure fun x : ℤ => (x+1).toNat).wf.induction with
  | h n ih =>
    by_cases neg : n < 0
    · simp only [difference, adjust, coeffZ_of_neg _ neg,
        coeffZ_of_neg _ (show n-(r+s) < 0 by omega),
        coeffZ_of_neg _ (show n-r < 0 by omega),
        coeffZ_of_neg _ (show n-s < 0 by omega), sub_self, mul_zero, add_zero]
    have hns : n < k*s := hn.trans_le (mul_le_mul_of_nonneg_left (by omega) (by omega))
    have h := rel n
    rw [tail_zero hns, tail_zero hn, ih (n-(r+s)) (by change (n-(r+s)+1).toNat < (n+1).toNat; omega)
        (by omega), mul_zero, add_zero, sub_self] at h
    exact h

/-- Compare the two finite products at the first nonconstant index.  The
terms of index k+1 survive in two entries, with a common coefficient,
and cancel in the final linear combination of the two columns. -/
theorem intermediate {r s d : ℕ} (hr : 0 < r) (hs : r < s)
    {g : ℕ → ℤ} (hg : g 0 = 1) {H P J : Polynomial ℤ}
    (prod : P = normFactor (r+s) r d g * H) (revprod : J = normFactor (r+s) s d g * H)
    (hp : IsBinary P) (hj : IsBinary J) (rows : Rows (coeffZ P) r s d) :
    let e := 1-coeffZ J r
    (e = 0 ∨ e = 1) ∧ ∀ i, 1 ≤ i → i < d → g i = e := by
  let e := 1-coeffZ J r
  have he : e = 0 ∨ e = 1 := by have := hj.coeffZ r; unfold e; omega
  refine ⟨he, ?_⟩
  by_cases hd : 0 < d
  swap
  · intro i _ hi
    omega
  have entry {t : ℕ} {A : ℤ[X]} (p : A = normFactor (r+s) t d g * H) (n : ℤ) :
      coeffZ A n = coeffZ (U (r+s) ^ d * H) n + tail (r+s) t d 1 g H n := by
    rw [p]
    exact norm_entry _ _ _ _ _ _ hg
  have small (n : ℤ) (hn : n < s) : coeffZ H n = coeffZ J n := by
    rw [entry revprod, low (by omega), tail_zero (by simpa using hn), add_zero]
  have h0 : coeffZ H 0 = 1 := by
    have h : coeffZ P 0 = 1 := by simpa using rows.top 0 (Nat.zero_le _)
    rwa [entry prod, low (by omega), tail_zero (by simp [hr]), add_zero] at h
  have trace : coeffZ J r = 1-e := by unfold e; omega
  have h1 : g 1 = e := by
    have h : coeffZ P r = 1 := by simpa using rows.top 1 hd
    rw [entry prod, low (by omega), tail_first hd (by omega) (by simp [hr]),
      Nat.cast_one, one_mul, sub_self, h0, mul_one, small _ (by omega), trace] at h
    linear_combination h
  have row := gaps hr hg prod hp rows
  have hm : coeffZ H (r+s) + d = 1 := by
    have h : coeffZ P ↑(r+s : ℕ) = 1 := by simpa using rows.bottom 0 hd
    have z : tail (r+s) r d 1 g H ↑(r+s : ℕ) = 0 := by
      simpa using (tail_gap (d := d) (g := g) (k := 1) (l := 1) hr row le_rfl)
    rw [entry prod, middle (by omega) d h0, z, add_zero, Nat.cast_add] at h
    exact h
  have idem : e*e = e := by rcases he with h | h <;> rw [h] <;> norm_num
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk kd
    by_cases h : k = 1
    · exact h ▸ h1
    have hk₂ : 2 ≤ k := by omega
    have hz (i : ℕ) (hi : 1 ≤ i) (hik : i < k) : delta d e g i = 0 := by
      rw [delta, if_pos (by omega), ih i hik hi (by omega)]
      by_cases hi' : i = 1
      · rw [hi', Nat.sub_self, hg, mul_one, sub_self]
      rw [ih (i-1) (by omega) (by omega) (by omega), idem, sub_self]
    by_contra bad
    have ha : delta d e g k ≠ 0 := by
      rw [delta, if_pos kd.le, ih (k-1) (by omega) (by omega) (by omega), idem]
      exact sub_ne_zero.mpr bad
    have rel (n : ℤ) : difference (coeffZ P) (coeffZ J) r s e n +
        (1-e)*difference (coeffZ P) (coeffZ J) r s e (n-(r+s)) =
        tail (r+s) s (d+1) k (delta d e g) H n -
          tail (r+s) r (d+1) k (delta d e g) H n := by
      have p := adjusted hg prod he hk hz n
      have q := adjusted hg revprod he hk hz n
      rw [Nat.cast_add] at p q
      unfold difference
      linear_combination q - p
    have pre := before hr hs rel
    have eval (n : ℤ) (hn : n < k*r+(r+s)) :
        difference (coeffZ P) (coeffZ J) r s e n =
          tail (r+s) s (d+1) k (delta d e g) H n -
            tail (r+s) r (d+1) k (delta d e g) H n := by
      have h := rel n
      rwa [pre (n-(r+s)) (by omega), mul_zero, add_zero] at h
    have krs : (k:ℤ)*r < k*s := mul_lt_mul_of_pos_left (by omega) (by omega)
    have first : difference (coeffZ P) (coeffZ J) r s e (k*r) = -delta d e g k := by
      rw [eval _ (by omega), tail_zero krs, tail_first (by omega) (by omega) (by omega),
        sub_self, h0, mul_one, zero_sub]
    refine Columns.exclude (by exact_mod_cast hr) (by exact_mod_cast hs) hk₂ kd rows
      (fun n => (hp.bounds n).1) (fun _ h => coeffZ_of_neg _ h) hj.coeffZ
      (fun _ h => coeffZ_of_neg _ h) he trace ?_ pre ha first ?_ ?_
    · intro i hi hi'
      have a : (i:ℤ)*r < i*s := mul_lt_mul_of_pos_left (by omega) (by omega)
      have b : ((i:ℤ)+1)*s ≤ k*s := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have c : (i:ℤ)*r ≤ k*r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [add_mul, one_mul] at b
      rw [eval _ (by omega), tail_zero (by omega), tail_gap hr row hi'.le, sub_self]
    · rw [eval _ (by omega), tail_gap hr row le_rfl,
        tail_first (by omega) (by omega) (by omega), small _ (by omega), sub_zero]
    · let w : ℤ := k*r+r-k*s
      have hw : w < r := by unfold w; omega
      have js : coeffZ H (w+s) = coeffZ J (w+s) - e*coeffZ J w := by
        rw [entry revprod, low (by omega), tail_first hd (by omega) (by simp; omega),
          Nat.cast_one, one_mul, add_sub_cancel_right, h1, small w (by omega), add_sub_cancel_right]
      have mid : coeffZ (U (r+s) ^ (d+1-k) * H) ((r:ℤ)+s) = 2-k := by
        rw [← Nat.cast_add, middle (by omega) _ h0, Nat.cast_add,
          Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        omega
      have gap' : tail (r+s) r (d+1) (k+1) (delta d e g) H (k*r+(r+s)) = 0 := by
        rw [show (k:ℤ)*r+(r+s) = ↑(k+1:ℕ)*r+s by push_cast; ring]
        exact tail_gap hr row le_rfl
      have top := eval (k*r+r) (by omega)
      rw [tail_first (by omega) (by omega) (by omega), tail_step (by omega),
        add_sub_cancel_left, low (by omega), small r (by omega), trace,
        tail_first (by omega) (by omega) (by rw [Nat.cast_succ, add_mul, one_mul]; omega),
        Nat.cast_succ, add_mul, one_mul, sub_self, h0, mul_one, small w (by omega)] at top
      have bot := rel (k*r+(r+s))
      rw [add_sub_cancel_right, first, tail_step (by omega),
        show (k:ℤ)*r+(r+s)-k*s = w+s by unfold w; ring, low (by omega), js,
        tail_first (by omega) (by omega) (by rw [Nat.cast_succ, add_mul, one_mul]; omega),
        show (k:ℤ)*r+(r+s)-↑(k+1:ℕ)*s = w by unfold w; push_cast; ring,
        small w (by omega), tail_step (by omega), gap', add_sub_cancel_left, mid] at bot
      change difference (coeffZ P) (coeffZ J) r s e (k*r+(r+s)) +
        coeffZ J w * difference (coeffZ P) (coeffZ J) r s e (k*r+r) =
          delta d e g k * (k-1-e+coeffZ J (w+s))
      rw [top]
      rcases hj.coeffZ w with h | h <;> rw [h] at bot ⊢ <;> linear_combination bot

end Trinomial.Direct

/- # The norm obstruction for a constant block of coefficients (§2) -/

noncomputable section
namespace Trinomial

open Polynomial Finset

/-- For e = 1, the alternating powers start at -a and the map y ↦ -a(1+y)
keeps them in [-a,0). For e = 0 only the leading power remains. -/
private theorem short_sum {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {e : ℤ} (he : e = 0 ∨ e = 1) (n : ℕ) :
    let x := (-a)^(n+1) + e * ∑ i ∈ range n, (-a)^(i+1)
    x ≠ 0 ∧ |x| ≤ a := by
  rcases he with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero, abs_pow, abs_neg, abs_of_pos ha]
    exact ⟨pow_ne_zero _ (neg_ne_zero.mpr ha.ne'), pow_le_of_le_one ha.le ha'.le (by omega)⟩
  let S (h : ℕ) := (-a)^(h+1) + ∑ i ∈ range h, (-a)^(i+1)
  have interval (h : ℕ) : -a ≤ S h ∧ S h < 0 := by
    induction h with
    | zero => simp [S, ha]
    | succ h ih =>
      have hs : S (h+1) = -a * (S h + 1) := by
        unfold S
        rw [sum_range_succ', mul_add, mul_add, mul_sum]
        simp only [pow_succ' (-a) (_+1)]
        ring
      rw [hs]
      constructor
      · nlinarith [mul_neg_of_pos_of_neg ha ih.2]
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith [ih.1, ha'])
  simp only [Int.cast_one, one_mul]
  exact ⟨(interval n).2.ne, abs_le.mpr ⟨(interval n).1, ((interval n).2.trans ha).le⟩⟩

/-- A monic integral polynomial with all intermediate coefficients equal
to the same binary digit cannot vanish in (-1,0). -/
theorem norm_obstruction {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {M : ℤ[X]} (hm : M.Monic) (ht : aeval (-a) M = 0) (hd : 0 < M.natDegree)
    {e : ℤ} (he : e = 0 ∨ e = 1)
    (flat : ∀ i, 1 ≤ i → i < M.natDegree → M.coeff (M.natDegree-i) = e) : False := by
  let n := M.natDegree - 1
  have hn : M.natDegree = n+1 := by unfold n; omega
  have htop : M.coeff (n+1) = 1 := hn ▸ hm.coeff_natDegree
  rw [aeval_eq_sum_range, hn, sum_range_succ, sum_range_succ', htop, one_smul,
    pow_zero, zsmul_eq_mul, mul_one] at ht
  have hsum : ∑ i ∈ range n, M.coeff (i+1) • (-a)^(i+1) =
      (e : ℝ) * ∑ i ∈ range n, (-a)^(i+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hc := flat (M.natDegree-(i+1)) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hc
    rw [hc, zsmul_eq_mul]
  rw [hsum] at ht
  have eq : (-a)^(n+1) + (e : ℝ) * ∑ i ∈ range n, (-a)^(i+1) = -(M.coeff 0 : ℝ) := by
    linarith
  have h := short_sum ha ha' he n
  dsimp only at h
  rw [eq, neg_ne_zero, abs_neg, ← Int.cast_abs] at h
  have h₀ : M.coeff 0 ≠ 0 := by exact_mod_cast h.1
  have h₁ : |M.coeff 0| < 1 := by exact_mod_cast h.2.trans_lt ha'
  exact (not_lt_of_ge (Int.one_le_abs h₀)) h₁

end Trinomial

end

/- # The unfair 0–1 polynomial conjecture for trinomial factors -/

noncomputable section
namespace Trinomial

open Polynomial

/-- Turn the normalized product into the two binary polynomials of §2,
then reduce the norm contradiction to the coefficient assertion of §3. -/
theorem FractionalCase.impossible (f : FractionalCase) : False := by
  obtain ⟨P,hP⟩ := (mem_lifts _).mp f.binary.lifts_int
  let M := minpoly ℤ (-f.a)
  let d := M.natDegree
  let g (i : ℕ) := M.coeff (d-i)
  let s := f.m-f.r
  have hr := f.r_pos
  have hm := f.oriented
  have hs : f.r+s = f.m := by unfold s; omega
  have hd : 2 ≤ d := f.degree_ge_two
  have hg : g 0 = 1 := (minpoly.monic f.integral.neg).coeff_natDegree
  obtain ⟨⟨H,hH⟩, hb⟩ := f.norm_and_progression hP
  obtain ⟨hc,rows⟩ := f.rows hs hP hb
  have prod : P = normFactor (f.r+s) f.r d g * H := by rw [hs]; exact hH
  let J := normFactor (f.r+s) s d g * H
  have hj : IsBinary J := by
    rw [prod] at hc
    have h := binary_reflect_factor (normFactor_degree (Nat.le_add_right f.r s) g) hc
    rw [reflect_normFactor (r := f.r) (s := s) rfl] at h
    exact h
  -- The norm obstruction leaves only the intermediate coefficients to determine.
  let e := 1 - coeffZ J f.r
  suffices (e = 0 ∨ e = 1) ∧ ∀ i, 1 ≤ i → i < d → g i = e from
    norm_obstruction f.a_pos f.a_lt_one (minpoly.monic f.integral.neg)
      (minpoly.aeval ..) (show 0 < d by omega) this.1 this.2
  exact Direct.intermediate hr (show f.r < s by omega) hg prod
    (show J = _ from rfl) hc hj rows

end Trinomial

end

open Polynomial
open OMA.R_Mathoverflow339137_mathoverflow_339137_R3

namespace Trinomial

/-- The unmatched exponent must lie strictly between the two unit
coefficients.  The three terms exhaust the support by the bound in H1. -/
private lemma small_factor {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : NonnegativeCoeffs P) (hq : NonnegativeCoeffs Q)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hasym : ∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree-k) = 0)
    (hcard : P.support.card ≤ 3) (hc : IsBinary (P*Q)) : IsBinary P := by
  obtain ⟨k,hk,hk',hrev⟩ := hasym
  have hk0 : k ≠ 0 := by
    intro e
    rw [e, Nat.sub_zero, hP.coeff_natDegree] at hrev
    exact one_ne_zero hrev
  have hkn : k ≠ P.natDegree := by
    intro e
    rw [e, Nat.sub_self, hp0] at hrev
    exact one_ne_zero hrev
  have hn0 : P.natDegree ≠ 0 := by omega
  have hsub : ({0,k,P.natDegree} : Finset ℕ) ⊆ P.support := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    apply mem_support_iff.mpr
    rcases hj with rfl | rfl | rfl
    · exact hp0.symm ▸ one_ne_zero
    · exact hk'
    · rw [hP.coeff_natDegree]
      exact one_ne_zero
  have hthree : ({0,k,P.natDegree} : Finset ℕ).card = 3 := by
    simp [Ne.symm hk0, Ne.symm hn0, hkn]
  have supp := Finset.eq_of_subset_of_card_le hsub (hcard.trans hthree.ge)
  have shape : P = tri k P.natDegree (P.coeff k) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow, ← supp]
    rw [Finset.sum_insert (by simp [Ne.symm hk0, Ne.symm hn0]),
      Finset.sum_insert (by simpa using hkn), Finset.sum_singleton,
      hp0, hP.coeff_natDegree, C_1, pow_zero, one_mul, one_mul, tri_eq, add_assoc]
  have hu := coeff_le_one hQ hp hq hc k
  rcases hu.eq_or_lt with h | h
  · rw [h] at shape
    rw [shape]
    exact tri_binary_one k P.natDegree (by omega) (by omega)
  have hne : P.natDegree ≠ 2*k := by
    intro e
    rw [show P.natDegree-k = k by omega] at hrev
    exact hk' hrev
  have hc' : IsBinary (tri k P.natDegree (P.coeff k) * Q) := by rw [← shape]; exact hc
  exact (orient (by omega) (by omega) hne (lt_of_le_of_ne (hp k) hk'.symm) h
    hQ hq hq0 hc').some.impossible.elim

end Trinomial

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R3.H1 := by
  intro P Q hP hQ hp hq hp0 hq0 hprod _ _ _ hPa hQa few
  have hbin : Trinomial.IsBinary (P*Q) := (isZeroOne_iff _).mp hprod
  apply (isZeroOne_iff _).mpr
  rcases few with h | h
  · exact Trinomial.small_factor hP hQ hp hq hp0 hq0 hPa h hbin
  · rw [mul_comm] at hbin
    exact zo_of_zo hq0 (Trinomial.small_factor hQ hP hq hp hq0 hp0 hQa h hbin) hp hbin


/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
