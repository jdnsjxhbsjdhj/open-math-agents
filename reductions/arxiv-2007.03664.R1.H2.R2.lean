import OMAReductions.R_arxiv_2007_03664_R1

-- Reduction arxiv-2007.03664.R1.H2.R2 of step arxiv-2007.03664.R1.H2
-- Credit: @marksbuild

/-!
# Nonperiodicity and quantitative parity bounds for the fifth-order f₁

For any d ≥ 1 we prove unconditionally

* at least d/23 odd coefficients through degree 16d^6,
* at least (d/23 - 1)/2 even coefficients through degree 16d^6+1,
* at least d/23 - h mismatches with the h-shift for 1 ≤ h ≤ d³.

In addition, for every starting index M and every proposed period h ≥ 1
there is a mismatch at some j ≥ M with j+h ≤ pentagonal(M+12h+8)+2.

Method. The lemma rogers proves a second Rogers-Ramanujan identity
over an arbitrary commutative ring with q^(N+1)=0. The key telescoping
certificate is (1-t)(1+t-at²), with t=q^n and a=q^(k+1). Apply the
identity modulo X^(N+1), use Euler's pentagonal theorem, and compare
coefficients. The parity sequence b solves a triangular binary recursion
whose input has exponents n(5n+3)/2 and (n+1)(5n+2)/2.

Long periodic stretches would give a short polynomial times the Euler
series, forcing pairs at distance two near late pentagonal indices. The
shifted quadratic support forbids this. For the counting estimate, each
leading input k must be charged to some nonzero coefficient n, giving
3(10k+3)² - 5y² = 120n+22. Points on this branch have distinct positive
steps. Grouping by floor((k+y)/d) bounds the charge at each n by 23d².

The two remaining limit estimates are one for adjacent ones and one for
cancellation in the difference recursion. No power series occur in the
hypotheses. The first is suggested by Wang's Theorem 5.1. Both estimates
remain hypotheses here. See arXiv:2007.03664, Conjecture 1.2.

The integer transport uses the credited LTS Wiki lemma and the field
generalization in thehalvo's PR 270757. The present reduction uses neither
of that PR's index-subsequence hypotheses.
-/

namespace OMA.R_arxiv_2007_03664_R1_H2_R2

open Finset Filter PowerSeries OMA.S_arxiv_2007_03664
open scoped Classical Topology

/-- Adjacent ones in the triangular pentagonal recursion have density zero. -/
def H1 : Prop :=
  let Q := fun N : ℕ => ∑ i ∈ range (N+1),
    ((if N = 5*i.choose 2 + 4*i then (1:ZMod 2) else 0) -
     (if N = 5*i.choose 2 + 4*i + (2*i+1) then 1 else 0))
  ∀ b : ℕ → ZMod 2, (∀ N : ℕ,
    (∑ k ∈ range (N+1), if k ∈ Set.range pentagonal then b (N-k) else 0) = Q N) →
    Tendsto (fun N => (((range N).filter
      (fun i => b i ≠ 0 ∧ b (i+1) ≠ 0)).card : ℝ) / ((N:ℝ)+1)) atTop (𝓝 0)

/-- Cancellation for the same triangular recursion driven by the
first difference of the sparse input. -/
def H2 : Prop :=
  let Q := fun N : ℕ => ∑ i ∈ range (N+1),
    ((if N = 5*i.choose 2 + 4*i then (1:ZMod 2) else 0) -
     (if N = 5*i.choose 2 + 4*i + (2*i+1) then 1 else 0))
  ∀ d : ℕ → ZMod 2, (∀ N : ℕ,
    (∑ k ∈ range (N+1), if k ∈ Set.range pentagonal then d (N-k) else 0) =
      Q N - (if 1 ≤ N then Q (N-1) else 0)) →
    Tendsto (fun N => (∑ i ∈ range N, if d (i+1)=0 then (1:ℝ) else -1) /
      ((N:ℝ)+1)) atTop (𝓝 0)

section Algebra

variable {R : Type*} [CommRing R]

lemma vanish {q : R} {n a : ℕ} (h : q^n = 0) (ha : n ≤ a) : q^a = 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add,h,zero_mul]

/-- Uniqueness by backward induction, with a constant tail. -/
lemma unique (A G : ℕ → R) (q : R) (N : ℕ)
    (a : ∀ k, A k = A (k+1)+q^(k+2)*A (k+2))
    (g : ∀ k, G k = G (k+1)+q^(k+2)*G (k+2))
    (tail : ∀ k, N ≤ k → A k = G k) : A 0 = G 0 := by
  suffices h : ∀ m k, N ≤ m+k → A k = G k from h N 0 le_rfl
  intro m
  induction m with
  | zero => intro k hk; exact tail k (by omega)
  | succ m ih =>
    intro k hk
    rw [a,g,ih (k+1) (by omega),ih (k+2) (by omega)]

lemma seriesStep (q : R) (N : ℕ) (zero : q^(N+1) = 0) (z : ℕ → R)
    (hz : ∀ i < N, z (i+1)*(1-q^(i+1)) = z i) (k : ℕ) :
    let A := fun m => ∑ i ∈ range (N+1), q^(i^2+(m+1)*i)*z i
    A k = A (k+1) + q^(k+2)*A (k+2) := by
  intro A
  rw [← sub_eq_iff_eq_add',show A k - A (k+1) =
      ∑ i ∈ range (N+1), q^(i^2+(k+1)*i)*z i*(1-q^i) by
        dsimp only [A]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [show i^2+(k+1+1)*i=i^2+(k+1)*i+i by ring,pow_add _ _ i]; ring]
  dsimp only [A]
  rw [sum_range_succ',pow_zero,sub_self,mul_zero,add_zero,sum_range_succ (n := N)
    (f := fun i => q^(i^2+(k+2+1)*i)*z i)]
  have he : N+1 ≤ k+2+(N^2+(k+2+1)*N) := by nlinarith
  rw [mul_add,← mul_assoc,← pow_add,vanish zero he,zero_mul,add_zero,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc,hz i (mem_range.mp hi),← mul_assoc,← pow_add]
  congr 2
  ring

/-- The factor 1-t supplies the vanishing lower boundary. -/
lemma polynomial (a t q u v w y : R)
    (hv : v = u*t^2*(1-a*t)) (hw : w = v*t^2*(1-a*q*t))
    (hy : y*(1-q*t) = -u*q^2*a^2*t^5*(1-a*t)) :
    u*(1-a*t^2) - v*(1-a*q*t^2) - a*q*(w*(1-a*q^2*t^2)) =
      u*(1-t)*(1+t-a*t^2) - y*(1-q*t)*(1+q*t-a*(q*t)^2) := by
  rw [hy,hw,hv]
  ring

lemma forward (q : R) (k n : ℕ) :
    let U := fun m j : ℕ => (-1:R)^j * q^(5*j.choose 2 + 4*j + 2*m*j) *
      ∏ i ∈ range m, (1-q^(j+i+1))
    U (k+1) n = U k n * (q^n)^2 * (1-q^(k+1)*q^n) := by
  intro U
  dsimp only [U]
  rw [prod_range_succ,← pow_mul,← pow_add q (k+1) n,
    show k+1+n = n+k+1 by omega,
    show 5*n.choose 2 + 4*n + 2*(k+1)*n = 5*n.choose 2 + 4*n + 2*k*n + n*2 by ring,
    pow_add _ _ (n*2)]
  ring

lemma shift (q : R) (k n : ℕ) :
    let U := fun m j : ℕ => (-1:R)^j * q^(5*j.choose 2 + 4*j + 2*m*j) *
      ∏ i ∈ range m, (1-q^(j+i+1))
    U k (n+1)*(1-q*q^n) = -U k n*q^2*(q^(k+1))^2*(q^n)^5*(1-q^(k+1)*q^n) := by
  intro U
  have prod : (∏ i ∈ range k, (1-q^(n+1+i+1))) * (1-q*q^n) =
      (∏ i ∈ range k, (1-q^(n+i+1))) * (1-q^(k+1)*q^n) := by
    calc
      _ = ∏ i ∈ range (k+1), (1-q^(n+i+1)) := by
        rw [prod_range_succ']
        congr 1
        · refine prod_congr rfl fun i _ => ?_
          rw [show n+1+i+1=n+(i+1)+1 by omega]
        · simp only [add_zero,pow_succ']
      _ = _ := by
        rw [prod_range_succ,← pow_add,show k+1+n=n+k+1 by omega]
  have choose : (n+1).choose 2 = n+n.choose 2 := by
    rw [Nat.choose_succ_succ,n.choose_one_right]
  have d : 5*(n+1).choose 2 + 4*(n+1) + 2*k*(n+1) =
      5*n.choose 2 + 4*n + 2*k*n + 2 + (k+1)*2 + n*5 := by rw [choose]; ring
  dsimp only [U]
  rw [mul_assoc (_ * _),prod,pow_succ (-1:R),d,pow_add _ _ (n*5),
    pow_add _ _ ((k+1)*2),pow_add _ _ 2,pow_mul q (k+1) 2,pow_mul q n 5]
  ring

lemma thetaStep (q : R) (N : ℕ) (zero : q^(N+1) = 0) (k : ℕ) :
    let U := fun m j : ℕ => (-1:R)^j * q^(5*j.choose 2 + 4*j + 2*m*j) *
      ∏ i ∈ range m, (1-q^(j+i+1))
    let G := fun m => ∑ j ∈ range (N+1), U m j*(1-q^(m+1)*(q^j)^2)
    G k = G (k+1) + q^(k+2)*G (k+2) := by
  intro U G
  let a := q^(k+1)
  let W := fun n : ℕ => U k n * (1-q^n) * (1+q^n-a*(q^n)^2)
  have w0 : W 0 = 0 := by simp [W]
  have wN : W (N+1) = 0 := by
    have e := vanish zero (a := 5*(N+1).choose 2 + 4*(N+1) + 2*k*(N+1)) (by omega)
    simp [W,U,e]
  have e1 : q^(k+1+1) = a*q := pow_succ _ _
  have e2 : q^(k+2+1) = a*q^2 := by
    dsimp [a]
    rw [← pow_add]
  have sum : G k-G (k+1)-q^(k+2)*G (k+2) = ∑ n ∈ range (N+1), (W n-W (n+1)) := by
    dsimp only [G]
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    have hw : U (k+2) n = U (k+1) n*(q^n)^2*(1-a*q*q^n) := by
      rw [← e1]; exact forward q (k+1) n
    dsimp only [W]
    rw [e2,show q^(k+2)=a*q from e1,pow_succ' q n]
    exact polynomial a (q^n) q _ _ _ _ (forward q k n) hw (shift q k n)
  rw [sum_range_sub',w0,wN,sub_zero,sub_eq_zero,sub_eq_iff_eq_add'] at sum
  exact sum

lemma prodStable (q : R) (N : ℕ) (zero : q^(N+1) = 0) (k : ℕ) (hk : N ≤ k) :
    (∏ i ∈ range k, (1-q^(i+1))) = ∏ i ∈ range N, (1-q^(i+1)) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [prod_range_succ,ih,vanish zero (show N+1 ≤ k+1 by omega),sub_zero,mul_one]

/-- Nilpotent form of the second Rogers-Ramanujan identity.
The normalized inverse products z need only satisfy the finite recursion.
There are no analytic convergence assumptions, even on the ambient ring. -/
theorem rogers (q : R) (N : ℕ) (zero : q^(N+1) = 0) (z : ℕ → R)
    (hz : ∀ i < N, z (i+1)*(1-q^(i+1)) = z i)
    (z0 : z 0 = ∏ i ∈ range N, (1-q^(i+1))) :
    (∑ n ∈ range (N+1), q^(n^2+n) * z n) =
      ∑ n ∈ range (N+1), (-1:R)^n * q^(5*n.choose 2 + 4*n)*(1-q^(2*n+1)) := by
  let A := fun m => ∑ i ∈ range (N+1), q^(i^2+(m+1)*i)*z i
  let U := fun m j : ℕ => (-1:R)^j * q^(5*j.choose 2 + 4*j + 2*m*j) *
      ∏ i ∈ range m, (1-q^(j+i+1))
  let G := fun m => ∑ j ∈ range (N+1), U m j*(1-q^(m+1)*(q^j)^2)
  have tail : ∀ k, N ≤ k → A k = G k := by
    intro k hk
    have left : A k = z 0 := by
      dsimp only [A]
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro i _ hi
        have h : N+1 ≤ i^2+(k+1)*i := by
          have := Nat.le_mul_of_pos_right (k+1) (show 0 < i by omega)
          omega
        rw [vanish zero h,zero_mul]
    have right : G k = ∏ i ∈ range N, (1-q^(i+1)) := by
      dsimp only [G]
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp [U,vanish zero (show N+1 ≤ k+1 by omega),prodStable q N zero k hk]
      · intro i _ hi
        have h : N+1 ≤ 5*i.choose 2 + 4*i + 2*k*i := by
          have := Nat.le_mul_of_pos_right (2*k) (show 0 < i by omega)
          omega
        simp [U,vanish zero h]
    rw [left,z0,right]
  calc
    _ = A 0 := by simp [A]
    _ = G 0 := unique A G q N (seriesStep q N zero z hz) (thetaStep q N zero) tail
    _ = _ := by
      refine sum_congr rfl fun n _ => ?_
      dsimp only [U]
      rw [show 2*n+1=1+n*2 by omega,pow_add _ 1 (n*2),pow_mul]
      simp

end Algebra

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84e33059f1552430a0ef9271bf2b2b9a9159f9d8/reductions/oeis-a290740.R1.lean#L1262-L1268 (via LTS Wiki)
-- Field generalization and comparison through integers as in thehalvo, PR 270757.
lemma mapInverse {K : Type} [Field K] (d : PowerSeries ℤ) (h : constantCoeff d = 1) :
    PowerSeries.map (Int.castRingHom K) (invOfUnit d 1) =
      (PowerSeries.map (Int.castRingHom K) d)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr
  · rw [← map_mul,invOfUnit_mul d 1 (by simpa using h),map_one]
  · rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,h,map_one]
    exact one_ne_zero

set_option maxHeartbeats 600000 in
lemma integralPair (n : ℕ) :
    ∃ z : ℤ, f1 n = z ∧
      coeff n (∑ i ∈ range (n+1), (X : PowerSeries (ZMod 2))^(i^2+i) *
        (∏ j ∈ Icc 1 i, (1+(X:PowerSeries (ZMod 2))^j))⁻¹) = z := by
  let D := fun i : ℕ => ∏ j ∈ Icc 1 i, (1+(X:PowerSeries ℤ)^j)
  let A := ∑ i ∈ range (n+1), (X:PowerSeries ℤ)^(i^2+i)*invOfUnit (D i) 1
  have hd : ∀ i, constantCoeff (D i) = 1 := by
    intro i
    dsimp only [D]
    rw [map_prod]
    refine prod_eq_one fun j hj => ?_
    have h : j ≠ 0 := ne_of_gt (mem_Icc.mp hj).1
    simp [h]
  have lift (K : Type) [Field K] :
      coeff n (∑ i ∈ range (n+1), (X : PowerSeries K)^(i^2+i) *
        (∏ j ∈ Icc 1 i, (1+(X:PowerSeries K)^j))⁻¹) = Int.castRingHom K (coeff n A) := by
    rw [← coeff_map]
    congr 1
    dsimp only [A]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,mapInverse _ (hd i)]
    simp only [D,map_pow,PowerSeries.map_X,map_prod,map_add,map_one]
  exact ⟨coeff n A,lift ℚ,lift (ZMod 2)⟩

lemma even_test (n : ℕ) :
    (∃ z : ℤ, f1 n = 2*z) ↔
      coeff n (∑ i ∈ range (n+1), (X : PowerSeries (ZMod 2))^(i^2+i) *
        (∏ j ∈ Icc 1 i, (1+(X:PowerSeries (ZMod 2))^j))⁻¹) = 0 := by
  obtain ⟨a,ha,he⟩ := integralPair n
  rw [ha,he,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  constructor <;> rintro ⟨z,hz⟩ <;> exact ⟨z,by exact_mod_cast hz⟩

lemma binary (x y : ZMod 2) (h : x = 0 ↔ y = 0) : x = y := by
  have pair : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact pair _ _ h

lemma plusMinus (q : PowerSeries (ZMod 2)) : 1+q = 1-q := by
  have h : -q = q := by
    ext i
    rw [map_neg]
    exact (by decide : ∀ z : ZMod 2, -z=z) _
  rw [sub_eq_add_neg,h]

lemma truncate {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (N : ℕ) :
    X^(N+1) ∣ F - ∑ i ∈ range (N+1), X^(i^2+i) * (∏ j ∈ Icc 1 i, (1-(X:PowerSeries (ZMod 2))^j))⁻¹ := by
  refine X_pow_dvd_iff.mpr fun n hn => ?_
  rw [map_sub,sub_eq_zero]
  have he := binary _ _ ((hF n).symm.trans (even_test n))
  simp_rw [plusMinus] at he
  rw [he,map_sum,map_sum]
  apply sum_subset (range_mono (by omega : n+1 ≤ N+1))
  intro i _ hi
  rw [mem_range] at hi
  rw [coeff_X_pow_mul',if_neg (by omega : ¬ i^2+i ≤ n)]

lemma eulerCut (K : Type) [Field K] (N : ℕ) :
    (X : PowerSeries K)^(N+1) ∣ pentagonalSeries K -
      ∏ i ∈ range N, (1-(X:PowerSeries K)^(i+1)) := by
  let I := Ideal.span ({(X:PowerSeries K)^(N+1)} : Set (PowerSeries K))
  let π := Ideal.Quotient.mk I
  have zero : π X ^ (N+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  refine X_pow_dvd_iff.mpr fun m hm => ?_
  have h := tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq K m)
  obtain ⟨k,hk,hkn⟩ := (h.and (eventually_ge_atTop N)).exists
  have aux : π (∏ i ∈ range k, (1-(X:PowerSeries K)^(i+1))) =
      π (∏ i ∈ range N, (1-(X:PowerSeries K)^(i+1))) := by
    simp only [map_prod,map_sub,map_one,map_pow]
    exact prodStable _ _ zero k hkn
  have t := (X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp aux))) m hm
  rw [map_sub] at t ⊢
  rw [← show coeff m _ = coeff m (pentagonalSeries K) from hk]
  exact t

lemma invStep (K : Type) [Field K] (i : ℕ) :
    let D := fun n : ℕ => ∏ j ∈ Icc 1 n, (1-(X:PowerSeries K)^j)
    (D (i+1))⁻¹ * (1-(X:PowerSeries K)^(i+1)) = (D i)⁻¹ := by
  intro D
  have c (n : ℕ) : constantCoeff (D n) ≠ 0 := by
    have e : constantCoeff (D n) = 1 := by
      dsimp only [D]
      rw [map_prod]
      refine prod_eq_one fun j hj => ?_
      have t : j ≠ 0 := ne_of_gt (mem_Icc.mp hj).1
      simp [t]
    rw [e]
    exact one_ne_zero
  apply (PowerSeries.eq_inv_iff_mul_eq_one (c i)).mpr
  rw [mul_assoc,mul_comm (1-X^(i+1)),show D i * (1-X^(i+1)) = D (i+1) by
    dsimp only [D]; rw [prod_Icc_succ_top (show 1 ≤ i+1 by omega)]]
  exact (PowerSeries.eq_inv_iff_mul_eq_one (c (i+1))).mp rfl

/-- Coefficientwise comparison via reduction modulo X^(N+1). -/
theorem convolution {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (N : ℕ) :
    coeff N (F * pentagonalSeries (ZMod 2)) =
      coeff N (∑ n ∈ range (N+1), (-1:PowerSeries (ZMod 2))^n *
        X^(5*n.choose 2 + 4*n)*(1-X^(2*n+1))) := by
  let I := Ideal.span ({(X:PowerSeries (ZMod 2))^(N+1)} : Set (PowerSeries (ZMod 2)))
  let π := Ideal.Quotient.mk I
  let q := π X
  have zero : q^(N+1) = 0 := by
    dsimp only [q]
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  let P := pentagonalSeries (ZMod 2)
  let D := fun n : ℕ => ∏ j ∈ Icc 1 n, (1-(X:PowerSeries (ZMod 2))^j)
  let z := fun n => π ((D n)⁻¹)*π P
  have hz : ∀ i < N, z (i+1)*(1-q^(i+1)) = z i := by
    intro i _
    have t := congrArg π (invStep (ZMod 2) i)
    dsimp only at t
    rw [map_mul,map_sub,map_one,map_pow] at t
    dsimp only [z,q,D]
    rw [mul_right_comm,t]
  have z0 : z 0 = ∏ i ∈ range N, (1-q^(i+1)) := by
    have h : π P = π (∏ i ∈ range N, (1-(X:PowerSeries (ZMod 2))^(i+1))) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (eulerCut _ N))
    simp only [map_prod,map_sub,map_one,map_pow] at h
    simpa [z,D,q] using h
  have cut : π F = π (∑ n ∈ range (N+1), (X:PowerSeries (ZMod 2))^(n^2+n)*(D n)⁻¹) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (truncate hF N))
  have eq : π (F*P) = π (∑ n ∈ range (N+1), (-1:PowerSeries (ZMod 2))^n *
        X^(5*n.choose 2 + 4*n)*(1-X^(2*n+1))) := by
    rw [map_mul,cut]
    simp only [map_sum,map_mul,map_sub,map_neg,map_one,map_pow,sum_mul,mul_assoc]
    simpa only [mul_assoc] using rogers q N zero z hz z0
  have t := (X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp eq))) N (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero] at t
  exact t

lemma minusOne : (-1:PowerSeries (ZMod 2)) = 1 := by
  ext n
  rw [map_neg]
  exact (by decide : ∀ a : ZMod 2, -a=a) _

/-- All parity coefficients are obtained by a triangular convolution
with only generalized pentagonal and two quadratic index sets. -/
theorem source {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (N : ℕ) :
    coeff N (F * pentagonalSeries (ZMod 2)) =
      ∑ i ∈ range (N+1),
        ((if N = 5*i.choose 2 + 4*i then (1:ZMod 2) else 0) -
         (if N = 5*i.choose 2 + 4*i + (2*i+1) then 1 else 0)) := by
  rw [convolution hF N,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [minusOne,one_pow,one_mul,mul_sub,mul_one,← pow_add,map_sub,coeff_X_pow,coeff_X_pow]

lemma support {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (N : ℕ)
    (h : coeff N (F * pentagonalSeries (ZMod 2)) ≠ 0) :
    ∃ i : ℕ, N = 5*i.choose 2 + 4*i ∨ N = 5*i.choose 2 + 4*i + (2*i+1) := by
  rw [source hF N] at h
  by_contra! h0
  apply h
  refine sum_eq_zero fun i _ => ?_
  rw [if_neg (h0 i).1,if_neg (h0 i).2,sub_zero]

lemma pentCoeff (n : ℕ) :
    coeff n (pentagonalSeries (ZMod 2)) = if n ∈ Set.range pentagonal then 1 else 0 := by
  split_ifs with h
  · exact binary _ _ (by rw [coeff_pentagonalSeries_eq_zero_iff]; simp [h])
  · exact coeff_pentagonalSeries_eq_zero _ h

theorem recurrence {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (N : ℕ) :
    (∑ k ∈ range (N+1), if k ∈ Set.range pentagonal then coeff (N-k) F else 0) =
      ∑ i ∈ range (N+1),
        ((if N = 5*i.choose 2 + 4*i then (1:ZMod 2) else 0) -
         (if N = 5*i.choose 2 + 4*i + (2*i+1) then 1 else 0)) := by
  rw [← source hF N,mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (pentagonalSeries (ZMod 2)) * coeff j F)]
  refine sum_congr rfl fun k _ => ?_
  simp [pentCoeff,ite_mul]

lemma gapQuadratic (i j x y : ℕ)
    (hi : x = 5*i.choose 2 + 4*i ∨ x = 5*i.choose 2 + 4*i + (2*i+1))
    (hj : y = 5*j.choose 2 + 4*j ∨ y = 5*j.choose 2 + 4*j + (2*j+1))
    (hxy : x < y) : x+(2*i+1) ≤ y := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · have := Nat.choose_le_choose 2 (show i+1 ≤ j from lt)
    rw [Nat.choose_succ_succ,Nat.choose_one_right] at this
    change i+i.choose 2 ≤ j.choose 2 at this
    omega
  · omega
  · have := Nat.choose_le_choose 2 (show j+1 ≤ i from gt)
    rw [Nat.choose_succ_succ,Nat.choose_one_right] at this
    change j+j.choose 2 ≤ i.choose 2 at this
    omega

lemma initial {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) :
    coeff 0 F ≠ 0 ∧ coeff 2 F ≠ 0 := by
  constructor
  · rw [ne_eq,← hF,even_test]
    simp
  · rw [ne_eq,← hF,even_test]
    simp only [sum_range_succ,map_add,coeff_X_pow_mul']
    norm_num [coeff_zero_eq_constantCoeff]

lemma far {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0)
    (x y b : ℕ) (hx : coeff x (F * pentagonalSeries (ZMod 2)) ≠ 0)
    (hy : coeff y (F * pentagonalSeries (ZMod 2)) ≠ 0)
    (h1 : 5*b.choose 2 + 6*b + 1 < x)
    (h2 : x < y) : x+b < y := by
  obtain ⟨i,hi⟩ := support hF x hx
  obtain ⟨j,hj⟩ := support hF y hy
  have bi : b < i := by
    by_contra! h
    have := Nat.choose_le_choose 2 h
    omega
  have := gapQuadratic i j x y hi hj h2
  omega

/-- At a positive pentagonal index the preceding gap is at least k
and the following gap is k. -/
lemma pentGap (k : ℕ) (hk : 0 < k) (v : ℕ) (hv : v ∈ Set.range pentagonal)
    (lo : pentagonal k < v+k) (hi : v < pentagonal k+k) :
    v = pentagonal k := by
  obtain ⟨j,rfl⟩ := hv
  have pos : 0 < (k:ℤ) := by omega
  have plus : pentagonal (-(k:ℤ)) = pentagonal k + k := by
    have a := two_mul_natCast_pentagonal_neg k
    have b := two_mul_natCast_pentagonal k
    have h : (pentagonal (-(k:ℤ)):ℤ) = pentagonal k + (k:ℤ) := by nlinarith
    exact_mod_cast h
  have prev : pentagonal (1-(k:ℤ)) + k ≤ pentagonal k := by
    have a := two_mul_natCast_pentagonal (1-k)
    have b := two_mul_natCast_pentagonal k
    have h : 2*((pentagonal (1-(k:ℤ)) : ℤ)+k) ≤ 2*(pentagonal k : ℤ) := by
      nlinarith
    omega
  rcases le_or_gt 0 j with hj|hj
  · rcases lt_trichotomy j (k:ℤ) with u|e|u
    · have h1 := pentagonal_strictMonoOn.monotoneOn
        (show j ∈ Set.Ici 0 from hj) (show (k:ℤ)-1 ∈ Set.Ici 0 by simp; omega)
        (show j ≤ (k:ℤ)-1 by omega)
      have h2 : pentagonal ((k:ℤ)-1) ≤ pentagonal (1-(k:ℤ)) := by
        rcases lt_or_eq_of_le (show 0 ≤ (k:ℤ)-1 by omega) with g|g
        · rw [show 1-(k:ℤ) = -((k:ℤ)-1) by omega]
          exact (pentagonal_lt_pentagonal_neg g).le
        · rw [show 1-(k:ℤ) = (k:ℤ)-1 by omega]
      omega
    · rw [e]
    · have h1 := pentagonal_neg_lt_pentagonal_add_one pos.le
      have h2 := pentagonal_strictMonoOn.monotoneOn
        (show (k:ℤ)+1 ∈ Set.Ici 0 by simp; omega) (show j ∈ Set.Ici 0 from hj)
        (show (k:ℤ)+1 ≤ j by omega)
      omega
  · by_cases s : j ≤ -(k:ℤ)
    · have h1 := pentagonal_strictAntiOn.antitoneOn (show j ∈ Set.Iic 0 from hj.le)
        (show -(k:ℤ) ∈ Set.Iic 0 by simp) s
      omega
    · have h1 := pentagonal_strictAntiOn.antitoneOn
        (show 1-(k:ℤ) ∈ Set.Iic 0 by simp; omega) (show j ∈ Set.Iic 0 from hj.le)
        (show 1-(k:ℤ) ≤ j by omega)
      omega

lemma pentLarge (k : ℕ) : k ≤ pentagonal k := by
  have b := two_mul_natCast_pentagonal k
  have : (k:ℤ) ≤ pentagonal k := by
    have p : 0 ≤ (k:ℤ)*(k-1:ℤ) := by
      by_cases h : k = 0
      · simp [h]
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  exact_mod_cast this

/-- A short initial polynomial times Euler's series has an isolated
copy of its coefficient pattern around each sufficiently late pentagonal. -/
lemma isolated (A : PowerSeries (ZMod 2)) (k d M : ℕ) (hk : M < k) (hd : d < k)
    (empty : ∀ i, M ≤ i → i ≤ pentagonal k+d → coeff i A = 0) :
    coeff (pentagonal k+d) (A * pentagonalSeries (ZMod 2)) = coeff d A := by
  let e := pentagonal k
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i A*coeff j (pentagonalSeries (ZMod 2)))]
  rw [sum_eq_single_of_mem d (by simp)]
  · rw [Nat.add_sub_cancel,pentCoeff,if_pos (Set.mem_range_self _),mul_one]
  · intro i hi hne
    have le : i ≤ e+d := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases large : M ≤ i
    · rw [empty i large le,zero_mul]
    have no : e+d-i ∉ Set.range pentagonal := by
      intro h
      have := pentGap k (by omega) (e+d-i) h (by dsimp only [e] at *; omega)
        (by dsimp only [e] at *; omega)
      dsimp only [e] at *
      omega
    rw [coeff_pentagonalSeries_eq_zero _ no,mul_zero]

lemma shifted (F : PowerSeries (ZMod 2)) (p x : ℕ) (hp : p ≤ x)
    (h : coeff x ((F-X^p*F)*pentagonalSeries (ZMod 2)) ≠ 0) :
    ∃ y, (y=x ∨ y+p=x) ∧ coeff y (F*pentagonalSeries (ZMod 2)) ≠ 0 := by
  rw [sub_mul,mul_assoc,map_sub,coeff_X_pow_mul',if_pos hp] at h
  by_cases a : coeff x (F*pentagonalSeries (ZMod 2)) = 0
  · exact ⟨x-p,Or.inr (by omega),by intro ht; rw [a,ht,sub_zero] at h; contradiction⟩
  · exact ⟨x,Or.inl rfl,a⟩

lemma highPent (k b : ℕ) (hk : 4*b ≤ k) (hb : 2 ≤ b) :
    5*b.choose 2 + 6*b + 1 + b < pentagonal k := by
  have h : b.choose 2 ≤ b*b := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left b (Nat.sub_le _ _))
  have p := two_mul_natCast_pentagonal k
  have l : (4:ℤ)*b ≤ k := by exact_mod_cast hk
  have t : (2:ℤ) ≤ b := by exact_mod_cast hb
  have u : 5*(b:ℤ)*b + 6*b + 1 + b < pentagonal k := by
    nlinarith [mul_le_mul l (show 12*(b:ℤ)-1 ≤ 3*k-1 by linarith)
      (by linarith) (by omega)]
  have l' : 5*(b*b)+6*b+1+b < pentagonal k := by
    rw [← mul_assoc]; exact_mod_cast u
  omega

/-- A quantitative obstruction to every eventual period.
Given M and the proposed period h, a disagreement already occurs by
the positive pentagonal index of M+12h+8, plus two. -/
theorem defects {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0)
    (M h : ℕ) (hh : 0 < h) :
    ∃ j ≥ M, j+h ≤ pentagonal ((M+12*h+8:ℕ):ℤ)+2 ∧ coeff j F ≠ coeff (j+h) F := by
  let k := M+12*h+8
  let e := pentagonal k
  let p := 3*h
  let A := F-X^p*F
  have p3 : 3 ≤ p := by dsimp [p]; omega
  have mid : M+p < k := by dsimp [k,p]; omega
  have top : p ≤ e := (show p ≤ k by omega).trans (pentLarge k)
  by_contra! hper
  change ∀ j ≥ M, j+h ≤ e+2 → coeff j F = coeff (j+h) F at hper
  have gap : ∀ i, M+p ≤ i → i ≤ e+2 → coeff i A = 0 := by
    intro i hm hi
    dsimp only [A]
    rw [map_sub,coeff_X_pow_mul',if_pos (by omega : p ≤ i),sub_eq_zero]
    symm
    rw [hper (i-p) (by omega) (by dsimp only [p] at *; omega)]
    rw [hper (i-p+h) (by omega) (by dsimp only [p] at *; omega)]
    rw [hper (i-p+h+h) (by omega) (by dsimp only [p] at *; omega)]
    rw [show i-p+h+h+h = i by dsimp only [p] at *; omega]
  have lift (d : ℕ) (hd : d=0 ∨ d=2) :
      ∃ y, (y=e+d ∨ y+p=e+d) ∧ coeff y (F*pentagonalSeries (ZMod 2)) ≠ 0 := by
    apply shifted F p (e+d) (by omega)
    have iso := isolated A k d (M+p) mid (by omega) (fun i l u => gap i l
      (u.trans (Nat.add_le_add_left (by omega : d ≤ 2) e)))
    change coeff (e+d) (A*pentagonalSeries (ZMod 2)) ≠ 0
    rw [iso]
    dsimp only [A]
    rw [map_sub,coeff_X_pow_mul',if_neg (by omega : ¬ p ≤ d),sub_zero]
    rcases hd with rfl|rfl
    · exact (initial hF).1
    · exact (initial hF).2
  obtain ⟨x,hx,cx⟩ := lift 0 (Or.inl rfl)
  obtain ⟨y,hy,cy⟩ := lift 2 (Or.inr rfl)
  have he : 5*(p+2).choose 2 + 6*(p+2)+1+(p+2) < e :=
    highPent k (p+2) (by dsimp [p,k]; omega) (by omega)
  rcases lt_or_ge x y with hxy|hyx
  · have := far hF x y (p+2) cx cy (by omega) hxy
    omega
  · have := far hF y x (p+2) cy cx (by omega) (by omega)
    omega

/-- On one branch of 3x²-5y²=C>0 a positive step in both
coordinates uniquely determines its starting abscissa. -/
lemma elimination (x y a b C : ℤ)
    (h : 3*x^2-5*y^2=C) (t : 3*(x+a)^2-5*(y+b)^2=C) :
    (5*b^2-3*a^2)*(12*x^2+12*a*x-(5*b^2-3*a^2)) = 20*b^2*C := by
  have eq : 10*b*y = 6*a*x-(5*b^2-3*a^2) := by linarith
  calc
    _ = 60*b^2*x^2-(6*a*x-(5*b^2-3*a^2))^2 := by ring
    _ = 60*b^2*x^2-(10*b*y)^2 := by rw [eq]
    _ = _ := by rw [← h]; ring

lemma uniqueStep (x y u v a b C : ℤ) (hx : 0 ≤ x) (hu : 0 ≤ u) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < C) (h : 3*x^2-5*y^2=C) (t : 3*(x+a)^2-5*(y+b)^2=C)
    (h' : 3*u^2-5*v^2=C) (t' : 3*(u+a)^2-5*(v+b)^2=C) : x = u := by
  have e := elimination x y a b C h t
  have f := elimination u v a b C h' t'
  have nz : 5*b^2-3*a^2 ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    have := mul_pos (mul_pos (by decide : (0:ℤ) < 20) (pow_pos hb 2)) hc
    omega
  have eq := mul_left_cancel₀ nz (e.trans f.symm)
  have he : (x-u)*(x+u+a) = 0 := by linarith
  have := (mul_eq_zero.mp he).resolve_right (by omega)
  omega

lemma aboveAxis (x y C : ℤ) (hx : 0 < x) (_hy : 0 ≤ y) (hc : 0 < C)
    (h : 3*x^2-5*y^2=C) : y < x := by
  by_contra! p
  nlinarith [mul_self_le_mul_self hx.le p]

lemma cellBound (d : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (key : ℕ → ℕ) (bound : ∀ i ∈ S, key i < 22*d^3)
    (unique : ∀ i ∈ S, ∀ j ∈ S, key i/d = key j/d → i = j) :
    S.card ≤ 22*d^2 := by
  have h : S.card ≤ (range (22*d^2)).card := by
    refine card_le_card_of_injOn (fun i => key i/d) ?_
      (fun a ha b hb eq => unique a ha b hb eq)
    intro i hi
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hd]
    convert bound i hi using 1
    ring
  simpa only [card_range] using h

lemma sameBlock (d x y : ℕ) (hd : 0 < d) (he : x/d=y/d) : y < x+d := by
  have t := Nat.lt_div_mul_add (a := y) hd
  rw [← he] at t
  exact t.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self x d) _)

/-- Partition the points by floor((i+y)/d). Last points of cells cost
one per cell. Every other point specifies a distinct short step. -/
lemma hyperbolaCount (d : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (bound : ∀ i ∈ S, i < 2*d^3) (y : ℕ → ℕ) (C : ℤ) (hc : 0 < C)
    (eq : ∀ i ∈ S, 3*(10*(i:ℤ)+3)^2 - 5*(y i:ℤ)^2 = C) : S.card ≤ 23*d^2 := by
  let key := fun i => i+y i
  have hk : ∀ i ∈ S, key i < 22*d^3 := by
    intro i hi
    have := aboveAxis _ _ C (by omega : 0 < 10*(i:ℤ)+3)
      (by omega : (0:ℤ) ≤ y i) hc (eq i hi)
    have := bound i hi
    dsimp only [key]
    omega
  have mono : ∀ i ∈ S, ∀ j ∈ S, i < j → y i < y j := by
    intro i hi j hj lt
    by_contra! h
    have t : (y j:ℤ)^2 ≤ (y i:ℤ)^2 := pow_le_pow_left₀ (by omega) (by omega) 2
    have u : (10*(i:ℤ)+3)^2 < (10*(j:ℤ)+3)^2 :=
      pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    linarith [eq i hi,eq j hj]
  let close := fun i => ∃ j ∈ S, i < j ∧ key i/d=key j/d
  let A := S.filter close
  let B := S.filter (fun i => ¬ close i)
  have last : B.card ≤ 22*d^2 := by
    apply cellBound d hd B key (fun i hi => hk i (mem_filter.mp hi).1)
    intro i hi j hj h
    obtain ⟨si,ni⟩ := mem_filter.mp hi
    obtain ⟨sj,nj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with u|u|u
    · exact False.elim (ni ⟨j,sj,u,h⟩)
    · exact u
    · exact False.elim (nj ⟨i,si,u,h.symm⟩)
  have hnext : ∀ i ∈ A, ∃ j ∈ S, i < j ∧ key i/d=key j/d :=
    fun i hi => (mem_filter.mp hi).2
  choose! f hf hlt hkey using hnext
  let delta := fun i => (f i-i,y (f i)-y i)
  have dx (i : ℕ) (hi : i ∈ A) : i < f i := hlt i hi
  have dy (i : ℕ) (hi : i ∈ A) : y i < y (f i) :=
    mono i (mem_filter.mp hi).1 (f i) (hf i hi) (dx i hi)
  have near (i : ℕ) (hi : i ∈ A) : delta i ∈ range d ×ˢ range d := by
    have he := sameBlock d _ _ hd (hkey i hi)
    have := dx i hi
    have := dy i hi
    dsimp only [key] at he
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [delta]; omega),
      mem_range.mpr (by dsimp only [delta]; omega)⟩
  have inj : Set.InjOn delta (A : Set ℕ) := by
    intro i hi j hj h
    have u := dx i hi
    have v := dy i hi
    have w := dx j hj
    have z := dy j hj
    simp only [delta,Prod.mk.injEq] at h
    let a : ℤ := 10*f i - 10*i
    let b : ℤ := y (f i) - (y i:ℤ)
    have e : (10*(i:ℤ)+3) = 10*(j:ℤ)+3 := by
      refine uniqueStep _ (y i) _ (y j) a b C (by omega) (by omega)
        (by dsimp only [a]; omega) (by dsimp only [b]; omega) hc (eq i (mem_filter.mp hi).1)
        ?_ (eq j (mem_filter.mp hj).1) ?_
      · rw [show 10*(i:ℤ)+3+a = 10*f i+3 by dsimp [a]; omega,
          show (y i:ℤ)+b = y (f i) by dsimp [b]; omega]
        exact eq _ (hf i hi)
      · rw [show 10*(j:ℤ)+3+a = 10*f j+3 by dsimp [a]; omega,
          show (y j:ℤ)+b = y (f j) by dsimp [b]; omega]
        exact eq _ (hf j hj)
    omega
  have size := card_le_card_of_injOn (s := A) (t := range d ×ˢ range d) delta near inj
  rw [card_product,card_range] at size
  have parts : A.card+B.card=S.card := card_filter_add_card_filter_not close
  rw [sq] at last ⊢
  omega

lemma before (i j : ℕ) (h : i < j) :
    5*i.choose 2 + 4*i + (2*i+1) + j < 5*j.choose 2 + 4*j := by
  have t := Nat.choose_le_choose 2 (show i+1 ≤ j from h)
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at t
  change i+i.choose 2 ≤ j.choose 2 at t
  omega

lemma leading {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (k : ℕ) :
    coeff (5*k.choose 2 + 4*k) (F*pentagonalSeries (ZMod 2)) = 1 := by
  rw [source hF,sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [if_pos rfl,if_neg (by omega),sub_zero]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · have := before j k h
      rw [if_neg (by omega),if_neg (by omega),sub_zero]
    · have := before k j h
      rw [if_neg (by omega),if_neg (by omega),sub_zero]

lemma preceding {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) (k h : ℕ) (hh : 0 < h) (le : h ≤ k) :
    coeff (5*k.choose 2 + 4*k-h) (F*pentagonalSeries (ZMod 2)) = 0 := by
  by_contra he
  obtain ⟨i,u⟩ := support hF _ he
  rcases lt_or_ge i k with l|l
  · have := before i k l
    omega
  · have := Nat.choose_le_choose 2 l
    omega

lemma twice (k : ℕ) : 2*k.choose 2+k=k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    change 2*(k+k.choose 2)+(k+1)=(k+1)^2
    linarith

lemma coeffWitness (A : PowerSeries (ZMod 2)) (k : ℕ)
    (hk : coeff (5*k.choose 2 + 4*k) (A * pentagonalSeries (ZMod 2)) ≠ 0) :
    ∃ n ≤ 5*k.choose 2 + 4*k, coeff n A ≠ 0 ∧
      ∃ y : ℕ, 3*(10*(k:ℤ)+3)^2 - 5*(y:ℤ)^2 = 120*n+22 := by
  let m := 5*k.choose 2 + 4*k
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i A*coeff j (pentagonalSeries (ZMod 2)))] at hk
  obtain ⟨n,hn,ne⟩ := exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨cn,en⟩ := mul_ne_zero_iff.mp ne
  have h : n ≤ m := Nat.le_of_lt_succ (mem_range.mp hn)
  have ex : m-n ∈ Set.range pentagonal := by
    by_contra he
    exact en (coeff_pentagonalSeries_eq_zero _ he)
  obtain ⟨i,hi⟩ := ex
  refine ⟨n,h,cn,(6*i-1).natAbs,?_⟩
  have hm : pentagonal i+n = 5*k.choose 2+4*k := by dsimp [m] at *; omega
  have ht : 2*(k.choose 2:ℤ)+(k:ℤ)=(k:ℤ)^2 := by exact_mod_cast twice k
  have hm' : (pentagonal i:ℤ)+n = 5*(k.choose 2:ℤ)+4*k := by exact_mod_cast hm
  rw [Int.natAbs_sq]
  linarith [two_mul_natCast_pentagonal i]

/-- At least d/23 nonzero coefficients up to index 16 d^6, as soon
as the product with Euler's series has the prescribed leading terms. -/
theorem supply (A : PowerSeries (ZMod 2)) (d : ℕ) (hd : 0 < d)
    (hit : ∀ k ∈ Ico (d^3) (2*d^3),
      coeff (5*k.choose 2+4*k) (A * pentagonalSeries (ZMod 2)) ≠ 0) :
    let T := (Iic (16*d^6)).filter fun i => coeff i A ≠ 0
    d ≤ 23*T.card := by
  intro T
  let S := Ico (d^3) (2*d^3)
  have occurs (k : ℕ) (hk : k ∈ S) :
      ∃ n ∈ T, ∃ y : ℕ, 3*(10*(k:ℤ)+3)^2 - 5*(y:ℤ)^2 = 120*n+22 := by
    obtain ⟨n,l,ne,u⟩ := coeffWitness A k (hit k hk)
    have bd := (mem_Ico.mp hk).2
    have low : 1 ≤ d^3 := pow_pos hd _
    have hs := pow_le_pow_left₀ (Nat.zero_le k) bd.le 2
    have m : n ≤ 16*d^6 := by nlinarith [twice k,Nat.le_mul_of_pos_right (d^3) low]
    exact ⟨n,mem_filter.mpr ⟨mem_Iic.mpr m,ne⟩,u⟩
  choose! f hf g hg using occurs
  have mass : S.card ≤ ∑ _n ∈ T, 23*d^2 := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := T) (f := f) hf]
    refine sum_le_sum fun n _ => ?_
    apply hyperbolaCount d hd _ (fun k hk => (mem_Ico.mp (mem_filter.mp hk).1).2)
      g (120*n+22) (by omega)
    intro k hk
    obtain ⟨sk,eq⟩ := mem_filter.mp hk
    rw [← eq]
    exact hg k sk
  rw [sum_const,smul_eq_mul] at mass
  have card : S.card = d^3 := by dsimp [S]; rw [Nat.card_Ico]; omega
  rw [card] at mass
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 from pow_pos hd 2)
  nlinarith

lemma realize :
    ∃ F : PowerSeries (ZMod 2), ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0 := by
  refine ⟨PowerSeries.mk (fun n => if ∃ z : ℤ, f1 n = 2*z then 0 else 1),?_⟩
  intro n
  rw [coeff_mk]
  split <;> simp_all

theorem oddSupply (d : ℕ) (hd : 0 < d) :
    d ≤ 23*((Iic (16*d^6)).filter fun n => ¬∃ z : ℤ, f1 n = 2*z).card := by
  obtain ⟨F,hF⟩ := realize
  have t := supply F d hd (fun k _ => by rw [leading hF k]; exact one_ne_zero)
  simp_rw [hF]
  exact t

theorem disagreements {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0)
    (d h : ℕ) (hd : 0 < d) (hh : 0 < h) (le : h ≤ d^3) :
    d ≤ 23*(h+((Iic (16*d^6)).filter fun i => coeff i F ≠ coeff (i+h) F).card) := by
  let A := F-X^h*F
  let T := (Iic (16*d^6)).filter fun i => coeff i A ≠ 0
  let S := (Iic (16*d^6)).filter fun i => coeff i F ≠ coeff (i+h) F
  have hit : ∀ k ∈ Ico (d^3) (2*d^3),
      coeff (5*k.choose 2+4*k) (A * pentagonalSeries (ZMod 2)) ≠ 0 := by
    intro k hk
    have l := le.trans (mem_Ico.mp hk).1
    dsimp only [A]
    rw [sub_mul,mul_assoc,map_sub,coeff_X_pow_mul',if_pos (by omega),
      leading hF k,preceding hF k h hh l,sub_zero]
    exact one_ne_zero
  have sub : T ⊆ range h ∪ S.image (· + h) := by
    intro i hi
    obtain ⟨l,v⟩ := mem_filter.mp hi
    by_cases t : i < h
    · exact mem_union_left _ (mem_range.mpr t)
    have e : i-h+h=i := Nat.sub_add_cancel (by omega)
    dsimp only [A] at v
    rw [map_sub,coeff_X_pow_mul',if_pos (by omega),sub_ne_zero] at v
    have := mem_Iic.mp l
    exact mem_union_right _ (mem_image.mpr ⟨i-h,mem_filter.mpr
      ⟨mem_Iic.mpr (by omega),by rw [e]; exact Ne.symm v⟩,e⟩)
  have bd := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  rw [card_range] at bd
  exact (supply A d hd hit).trans (Nat.mul_le_mul_left 23 bd)

theorem evenSupply (d : ℕ) (hd : 0 < d) :
    d ≤ 23*(1+2*((Iic (16*d^6+1)).filter fun n => ∃ z : ℤ, f1 n = 2*z).card) := by
  obtain ⟨F,hF⟩ := realize
  let E := (Iic (16*d^6+1)).filter fun n => ∃ z : ℤ, f1 n = 2*z
  let T := (Iic (16*d^6)).filter fun i => coeff i F ≠ coeff (i+1) F
  have sub : T ⊆ E ∪ E.image (· - 1) := by
    intro i hi
    obtain ⟨l,v⟩ := mem_filter.mp hi
    have b := mem_Iic.mp l
    by_cases h : coeff i F = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Iic.mpr (by omega),(hF i).mpr h⟩)
    have z : coeff (i+1) F = 0 := by
      by_contra ht
      exact v (binary _ _ (by simp [h,ht]))
    exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_filter.mpr
      ⟨mem_Iic.mpr (by omega),(hF (i+1)).mpr z⟩,by simp⟩)
  have bd := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  rw [← two_mul] at bd
  exact (disagreements hF d 1 hd (by decide) (pow_pos hd 3)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left bd _))

lemma adjacent (x y : ZMod 2) :
    (if y-x=0 then (1:ℝ) else -1) =
       2*(if x=0 then (1:ℝ) else 0)+2*(if y=0 then (1:ℝ) else 0)-3+
         4*(if x≠0 ∧ y≠0 then (1:ℝ) else 0) := by
  by_cases a : x=0
  · subst x
    by_cases b : y=0 <;> simp [b] <;> norm_num
  by_cases b : y=0
  · subst y
    simp [a]
    norm_num
  have t := binary x y (by simp [a,b])
  rw [← t]
  simp [a]
  norm_num

lemma runs (b : ℕ → ZMod 2) (N : ℕ) :
    let E := ((range (N+1)).filter fun i => b i = 0).card
    let A := ((range N).filter fun i => b i ≠ 0 ∧ b (i+1) ≠ 0).card
    let W := ∑ i ∈ range N, if b (i+1)-b i=0 then (1:ℝ) else -1
    W+3*N-4*A ≤ 4*E ∧ 4*(E:ℝ) ≤ W+3*N-4*A+4 := by
  intro E A W
  let v := fun i => if b i=0 then (1:ℝ) else 0
  have e : (E:ℝ) = ∑ i ∈ range (N+1), v i := (sum_boole _ _).symm
  have h := e
  rw [sum_range_succ] at e
  rw [sum_range_succ'] at h
  have eq : W = 2*(∑ i ∈ range N, v i)+2*(∑ i ∈ range N, v (i+1))-3*N+4*A := by
    dsimp only [W,v,A]
    simp_rw [adjacent]
    rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_const,card_range,nsmul_eq_mul]
    simp only [sum_boole]
    ring
  have bd (i) : 0 ≤ v i ∧ v i ≤ 1 := by dsimp [v]; split <;> norm_num
  constructor <;> linarith [(bd 0).1,(bd 0).2,(bd N).1,(bd N).2]

theorem balance (b : ℕ → ZMod 2)
    (overlap : Tendsto (fun N => (((range N).filter
      (fun i => b i ≠ 0 ∧ b (i+1) ≠ 0)).card : ℝ) / ((N:ℝ)+1)) atTop (𝓝 0))
    (cancel : Tendsto (fun N => (∑ i ∈ range N,
      if b (i+1)-b i=0 then (1:ℝ) else -1) / ((N:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun N => (((range (N+1)).filter fun i => b i = 0).card : ℝ)/((N:ℝ)+1))
      atTop (𝓝 (3/4:ℝ)) := by
  have lim : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop
  have low := (((cancel.add_const 3).sub (overlap.const_mul 4)).sub
    (lim.const_div_atTop 3)).div_const 4
  have up := (((cancel.add_const 3).sub (overlap.const_mul 4)).add
    (lim.const_div_atTop 1)).div_const 4
  norm_num only [zero_mul,mul_zero,zero_add,sub_zero,add_zero] at low up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low up ?_ ?_
  · intro N
    dsimp only
    have := (runs b N).1
    field_simp
    linarith
  · intro N
    dsimp only
    have := (runs b N).2
    field_simp
    linarith

lemma difference {F : PowerSeries (ZMod 2)}
    (hF : ∀ n : ℕ, (∃ z : ℤ, f1 n = 2*z) ↔ coeff n F = 0) :
  let Q := fun N : ℕ => ∑ i ∈ range (N+1),
    ((if N = 5*i.choose 2 + 4*i then (1:ZMod 2) else 0) -
     (if N = 5*i.choose 2 + 4*i + (2*i+1) then 1 else 0))
  ∀ N : ℕ, (∑ k ∈ range (N+1), if k ∈ Set.range pentagonal then
      coeff (N-k) (F-X^1*F) else 0) = Q N - (if 1 ≤ N then Q (N-1) else 0) := by
  intro Q N
  let D := F-X^1*F
  let P := pentagonalSeries (ZMod 2)
  calc
    _ = coeff N (D*P) := by
      rw [mul_comm D P,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i P*coeff j D)]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [P,D]
      simp [pentCoeff,ite_mul]
    _ = _ := by
      dsimp only [D,P]
      rw [sub_mul,mul_assoc,map_sub,coeff_X_pow_mul',source hF,source hF]

theorem main : H1 → H2 → OMA.R_arxiv_2007_03664_R1.H2 := by
  intro a d
  obtain ⟨F,hF⟩ := realize
  let b := fun n => coeff n F
  have ha := a b (recurrence hF)
  have hd := d (fun n => coeff n (F-X^1*F)) (difference hF)
  have shift : ∀ i, coeff (i+1) (F-X^1*F) = b (i+1)-b i := by
    intro i
    rw [map_sub,coeff_X_pow_mul]
  simp_rw [shift] at hd
  have v := balance b ha hd
  unfold OMA.R_arxiv_2007_03664_R1.H2 ParityType
  simp_rw [hF]
  exact v

end OMA.R_arxiv_2007_03664_R1_H2_R2
