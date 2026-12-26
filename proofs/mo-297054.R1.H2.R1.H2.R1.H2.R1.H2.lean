import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1_H2_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.BigOperators

-- Step mo-297054.R1.H2.R1.H2.R1.H2.R1.H2. Credit: @wanghaozong88.
-- Let P_j project onto the weighted circle monomial of degree j. The product,
-- in index order, of I+(z-1)P_j is unitary for every z on the circle. Its
-- normalized endpoint inner product is a disk polynomial; under the five-term
-- support hypothesis it has degree at most four. At each mass we bound the
-- required coefficient functional using finitely many symmetric circle samples.
-- The interpolation intervals, rational moments, and Bernstein coefficients
-- are all checked exactly. The proof permits arbitrary nonconsecutive gaps.
-- For earlier gap theorems see https://arxiv.org/abs/2610.23817 and
-- https://arxiv.org/abs/1311.7668 .

section

namespace KrzyzSeries

open Finset PowerSeries

noncomputable def moments (q : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => if k = 0 then 0 else q k)

noncomputable def weight (d : ℕ) : ℂ := (-2)^d / d.factorial

noncomputable def truncExp (Q : PowerSeries ℂ) : ℕ → PowerSeries ℂ
  | 0 => 1
  | d+1 => truncExp Q d + C (weight (d+1)) * Q^(d+1)

private theorem weight_next (d : ℕ) : weight (d+1)*(d+1) = -2 * weight d := by
  unfold weight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hd : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hf : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp

theorem derivative_trunc (Q : PowerSeries ℂ) (d : ℕ) :
    derivative ℂ (truncExp Q (d+1)) =
      truncExp Q d * (C (-2) * derivative ℂ Q) := by
  have term (j : ℕ) : derivative ℂ (C (weight (j+1))*Q^(j+1)) =
      C (weight j)*Q^j*(C (-2)*derivative ℂ Q) := by
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, derivative_pow]
    simp only [Nat.add_sub_cancel]
    have hw : C (R := ℂ) (weight (j+1)) * ((j+1 : ℕ) : PowerSeries ℂ) =
        C (-2)*C (weight j) := by
      rw [← map_natCast (C : ℂ →+* PowerSeries ℂ), ← map_mul, Nat.cast_succ,
        weight_next, map_mul]
    linear_combination Q^j * derivative ℂ Q * hw
  induction d with
  | zero => simp [truncExp, weight]
  | succ d ih =>
    rw [truncExp, map_add, ih, term, truncExp, add_mul]

theorem coeff_product (A B : PowerSeries ℂ) (n : ℕ) :
    coeff n (A*B) = ∑ i ∈ range (n+1), coeff i A * coeff (n-i) B := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

theorem coeff_trunc_step (q : ℕ → ℂ) (d n : ℕ) (hn : 0 < n) :
    (n:ℂ)*coeff n (truncExp (moments q) (d+1)) =
      ∑ i ∈ range n, ((n-i:ℕ):ℂ)*(-2*q (n-i))*coeff i (truncExp (moments q) d) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := congrArg (coeff k) (derivative_trunc (moments q) d)
  rw [coeff_derivative, coeff_product] at h
  rw [Nat.cast_succ, mul_comm, h]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa using mem_range.mp hi
  have hsub : k-i+1 = k+1-i := by omega
  have hc : ((k-i:ℕ):ℂ)+1 = ((k+1-i:ℕ):ℂ) := by exact_mod_cast hsub
  have hq : coeff (k-i+1) (moments q) = q (k+1-i) := by
    rw [moments, coeff_mk, if_neg (by omega), hsub]
  rw [coeff_C_mul, coeff_derivative, hq, hc]
  ring

private theorem coeff_zero_trunc (q : ℕ → ℂ) (d : ℕ) : coeff 0 (truncExp (moments q) d) = 1 := by
  induction d with
  | zero => simp [truncExp]
  | succ d ih =>
    rw [truncExp, map_add, ih, coeff_C_mul]
    have hzero : constantCoeff (moments q) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, moments, coeff_mk]; simp
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hzero, zero_pow (by omega), mul_zero, add_zero]

private theorem support {n : ℕ} (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ n →
      (k:ℂ)*b k = ∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) :
    ∀ k ≤ n, b k ≠ 0 → ∃ l : List ℕ, l.sum = k ∧ ∀ j ∈ l, 0 < j ∧ q j ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn hb
    by_cases hk : k = 0
    · exact ⟨[], by simp [hk], by simp⟩
    have hsum : (∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) ≠ 0 := by
      rw [← rec k (by omega) hkn]
      exact mul_ne_zero (by exact_mod_cast hk) hb
    obtain ⟨i, hi, ht⟩ := exists_ne_zero_of_sum_ne_zero hsum
    have hik := mem_range.mp hi
    have hq : q (k-i) ≠ 0 := by intro hz; simp [hz] at ht
    have hbi : b i ≠ 0 := by intro hz; simp [hz] at ht
    obtain ⟨l, hl, hal⟩ := ih i hik (by omega) hbi
    refine ⟨(k-i)::l, by simp [hl, Nat.sub_add_cancel hik.le], ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨by omega, hq⟩
    · exact hal j hj

/-- At any specified degree the longest active composition bounds the
number of terms of the scalar exponential series that enter the coefficient. -/
theorem sparse_coefficient {N : ℕ} (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ N →
      (k:ℂ)*b k = ∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) (d : ℕ) :
    ∀ n ≤ N, (∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ d) →
      b n = b 0 * coeff n (truncExp (moments q) d) := by
  induction d with
  | zero =>
    intro n hn hs
    by_cases hz : n=0
    · simp [hz, coeff_zero_trunc]
    simp only [truncExp, coeff_one, if_neg hz, mul_zero]
    by_contra h
    obtain ⟨l,he,ha⟩ := support b q rec n hn h
    have hempty : l = [] := List.length_eq_zero_iff.mp (by have := hs l he ha; omega)
    simp_all
  | succ d ih =>
    intro n hn hs
    by_cases hz : n=0
    · simp [hz, coeff_zero_trunc]
    apply mul_left_cancel₀ (by exact_mod_cast hz : (n:ℂ) ≠ 0)
    rw [rec n (by omega) hn, mul_left_comm, coeff_trunc_step q d n (by omega), mul_sum]
    apply sum_congr rfl
    intro i hi
    have hin := mem_range.mp hi
    by_cases hq : q (n-i) = 0
    · simp [hq]
    have small : ∀ l : List ℕ, l.sum = i → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ d := by
      intro l hl hal
      have hlen := hs ((n-i)::l) (by simp [hl, Nat.sub_add_cancel hin.le]) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨by omega, hq⟩
        · exact hal j hj)
      simp only [List.length_cons] at hlen
      omega
    rw [ih i (by omega) small]
    ring

end KrzyzSeries

end

section

namespace KrzyzTransfer
open Finset PowerSeries KrzyzSeries
open scoped ComplexConjugate InnerProductSpace

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Chronological product, applied to the left endpoint using the adjoints
of the ordered rank-one phase rotations. -/
def state (v : ℕ → H) (t : ℝ) (z : ℂ) : ℕ → H
  | 0 => v 0
  | j+1 =>
    let x := state v t z j
    let p := (inner ℂ (v (j+1)) x / (t : ℂ)) • v (j+1)
    (x-p) + (starRingEnd ℂ z) • p

private theorem state_norm (v : ℕ → H) (t : ℝ) (ht : 0<t) (z : ℂ) (hz : ‖z‖=1)
    (diag : ∀ j, inner ℂ (v j) (v j) = (t : ℂ)) :
    ∀ j, ‖state v t z j‖^2 = t := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  intro j
  induction j with
  | zero =>
    change ‖v 0‖^2=t
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),diag]
    exact Complex.ofReal_re t
  | succ j ih =>
    let x := state v t z j
    let p := (inner ℂ (v (j+1)) x / (t : ℂ)) • v (j+1)
    have member : inner ℂ (v (j+1)) p = inner ℂ (v (j+1)) x := by
      rw [show p = _ by rfl, inner_smul_right,diag,div_mul_cancel₀ _ hc]
    have orth : inner ℂ p (x-p) = 0 := by
      change inner ℂ ((_ : ℂ) • v (j+1)) (x-p) = 0
      rw [inner_smul_left, inner_sub_right, member, sub_self, mul_zero]
    have orth' : inner ℂ ((starRingEnd ℂ z) • p) (x-p) = 0 := by
      rw [inner_smul_left,orth,mul_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
    simp only [← sq] at h1
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth'
    rw [add_comm ((starRingEnd ℂ z) • p) (x-p)] at h2
    simp only [← sq, norm_smul, Complex.norm_conj, hz, one_mul] at h2
    change ‖(x-p) + (starRingEnd ℂ z) • p‖^2=t
    rw [h2,← h1,add_sub_cancel]
    exact ih

def endpoint (v : ℕ → H) (t : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  inner ℂ (state v t z (k-1)) (v k)

private theorem state_inner_step (v : ℕ → H) (t : ℝ) (z : ℂ) (j n : ℕ) :
    inner ℂ (state v t z (j+1)) (v n) = inner ℂ (state v t z j) (v n) +
      (z-1)/(t : ℂ)*endpoint v t z (j+1)*inner ℂ (v (j+1)) (v n) := by
  simp only [state, endpoint, Nat.add_sub_cancel, inner_add_left,inner_sub_left,inner_smul_left,
    map_div₀,Complex.conj_ofReal,inner_conj_symm,Complex.conj_conj]
  ring

theorem endpoint_rec (v : ℕ → H) (t : ℝ) (z : ℂ) (q : ℕ → ℂ)
    (ip : ∀ i j, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) (n : ℕ) (hn : 0<n) :
    endpoint v t z n = q n + (z-1)/(t : ℂ) *
      ∑ j ∈ Ico 1 n, endpoint v t z j * q (n-j) := by
  have aux (k : ℕ) (hk : k ≤ n) : inner ℂ (state v t z k) (v n) =
      q n + (z-1)/(t : ℂ) * ∑ j ∈ Ico 1 (k+1), endpoint v t z j * q (n-j) := by
    induction k with
    | zero => simpa [state] using ip 0 n (Nat.zero_le _)
    | succ k ih =>
      rw [state_inner_step, ih (by omega), ip _ _ hk,
        sum_Ico_succ_top (by omega : 1 ≤ k+1)]
      ring
  simpa [endpoint,show n-1+1=n by omega] using aux (n-1) (by omega)

def evaluated (q : ℕ → ℂ) (c : ℂ) (d n : ℕ) : ℂ :=
  ∑ k ∈ range d, c^k * coeff n ((moments q)^(k+1))

private theorem positive_convolution (q : ℕ → ℂ) (d n : ℕ) (hd : 0<d) (hn : 0<n) :
    coeff n ((moments q)^(d+1)) =
      ∑ j ∈ Ico 1 n, coeff j ((moments q)^d) * q (n-j) := by
  rw [pow_succ,coeff_product,sum_range_succ,Nat.sub_self]
  have zero : coeff 0 (moments q) = 0 := by simp [moments]
  have ze := zero
  rw [coeff_zero_eq_constantCoeff_apply] at ze
  rw [zero,mul_zero,add_zero,sum_range_eq_add_Ico _ hn,coeff_zero_eq_constantCoeff_apply,
    map_pow,ze,zero_pow hd.ne',zero_mul,zero_add]
  apply sum_congr rfl
  intro j hj
  rw [moments, coeff_mk, if_neg (by have := (mem_Ico.mp hj).2; omega)]

theorem evaluated_succ (q : ℕ → ℂ) (c : ℂ) (d n : ℕ) (hn : 0<n) :
    evaluated q c (d+1) n = q n + c * ∑ j ∈ Ico 1 n, evaluated q c d j * q (n-j) := by
  unfold evaluated
  have hc : coeff n (moments q) = q n := by rw [moments,coeff_mk,if_neg hn.ne']
  rw [sum_range_succ',pow_zero,one_mul,zero_add,pow_one,hc]
  rw [add_comm]
  congr 1
  simp_rw [positive_convolution q _ n (Nat.succ_pos _) hn, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pow_succ c j]
  ring

private theorem endpoint_support (b q : ℕ → ℂ) (c : ℂ)
    (rec : ∀ n, 0<n → b n = q n + c * ∑ j ∈ Ico 1 n, b j*q (n-j)) :
    ∀ n, 0<n → b n ≠ 0 → ∃ l : List ℕ, l.sum = n ∧ ∀ j ∈ l, 0<j ∧ q j ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hb
    by_cases hq : q n = 0
    · have hsum : (∑ j ∈ Ico 1 n, b j*q (n-j)) ≠ 0 := by
        intro hz
        rw [rec n hn,hq,hz,mul_zero,add_zero] at hb
        exact hb rfl
      obtain ⟨i,hi,hnz⟩ := exists_ne_zero_of_sum_ne_zero hsum
      obtain ⟨hi1,hin⟩ := mem_Ico.mp hi
      obtain ⟨hbi,hqi⟩ := mul_ne_zero_iff.mp hnz
      obtain ⟨l,hl,hm⟩ := ih i hin hi1 hbi
      refine ⟨(n-i)::l,by simp [hl,Nat.sub_add_cancel hin.le],?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|h
      · exact ⟨by omega,hqi⟩
      · exact hm k h
    · exact ⟨[n],by simp,by simpa using And.intro hn hq⟩

theorem sparse_transfer (b q : ℕ → ℂ) (c : ℂ)
    (rec : ∀ n, 0<n → b n = q n + c * ∑ j ∈ Ico 1 n, b j*q (n-j)) (d n : ℕ)
    (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length≤d) :
    b n = evaluated q c d n := by
  induction d generalizing n with
  | zero =>
    simp only [evaluated,range_zero,sum_empty]
    by_contra h
    obtain ⟨l,hl,hm⟩ := endpoint_support b q c rec n hn h
    have := hs l hl hm
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp_all
  | succ d ih =>
    rw [rec n hn,evaluated_succ q c d n hn]
    congr 2
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi1,hin⟩ := mem_Ico.mp hi
    by_cases hq : q (n-i) = 0
    · simp [hq]
    · congr 1
      apply ih i hi1
      intro l hl hm
      have hh := hs ((n-i)::l) (by simp [hl,Nat.sub_add_cancel hin.le]) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hh
        · exact ⟨by omega,hq⟩
        · exact hm j hh)
      simp only [List.length_cons] at hh
      omega

theorem circle_bound {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1) (ht : 0<t) (hm : ∑ i, w i=t)
    (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j)
    (d : ℕ) (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length≤d)
    (z : ℂ) (hz : ‖z‖=1) :
    ‖∑ k ∈ range d, ((z-1)^k/(t : ℂ)^(k+1)) * coeff n ((moments q)^(k+1))‖ ≤ 1 := by
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2
    (fun i => (Real.sqrt (w i) : ℂ)*u i^j)
  have ip (i j : ℕ) (h : i≤j) : inner ℂ (v i) (v j) = q (j-i) :=
    (KrzyzSparse.weighted_monomial_inner w u hw hu i j h).trans (hq _).symm
  have q0 : q 0 = t := by simp [hq, ←hm]
  have diag (i : ℕ) : inner ℂ (v i) (v i) = (t : ℂ) := by simpa [q0] using ip i i le_rfl
  have nv : ‖v n‖^2 = t := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),diag]
    exact Complex.ofReal_re t
  have normstate := state_norm v t ht z hz diag (n-1)
  have nel := norm_inner_le_norm (𝕜 := ℂ) (state v t z (n-1)) (v n)
  change ‖endpoint v t z n‖ ≤ _ at nel
  have hbound : ‖endpoint v t z n‖ ≤ t := by
    nlinarith only [nel,normstate,nv,sq_nonneg (‖state v t z (n-1)‖ - ‖v n‖)]
  have id := sparse_transfer _ q ((z-1)/(t : ℂ)) (endpoint_rec v t z q ip) d n hn hs
  rw [id] at hbound
  have he : (∑ k ∈ range d, ((z-1)^k/(t : ℂ)^(k+1)) * coeff n ((moments q)^(k+1))) =
      evaluated q ((z-1)/(t : ℂ)) d n / (t : ℂ) := by
    rw [evaluated,sum_div]
    apply sum_congr rfl
    intro k _
    rw [div_pow,pow_succ]
    ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_one ht]
  exact hbound

end
end KrzyzTransfer

end

section

namespace KrzyzTransfer
open Finset PowerSeries KrzyzSeries

abbrev FunctionalBound (d : ℕ) (t : ℝ) := ∀ a : ℕ → ℂ,
  (∀ z : ℂ, ‖z‖=1 → ‖∑ k ∈ range d, (z-1)^k*a k‖ ≤ 1) →
  ‖∑ k ∈ range d, ((t : ℂ)*(-2*(t : ℂ))^k/((k+1).factorial : ℂ))*a k‖ ≤ Real.exp (t-1)

/-- A finite complex measure on the unit circle supplies the coefficient
functional whenever its centered moments and total variation are certified. -/
theorem functional_of_atoms {ι : Type*} (s : Finset ι) (μ ζ : ι → ℂ) (d : ℕ) (t : ℝ)
    (hz : ∀ i ∈ s, ‖ζ i‖=1) (hsize : ∑ i ∈ s, ‖μ i‖ ≤ Real.exp (t-1))
    (hmom : ∀ k<d, ∑ i ∈ s, μ i*(ζ i-1)^k = (t : ℂ)*(-2*(t : ℂ))^k/((k+1).factorial : ℂ)) :
    FunctionalBound d t := by
  intro a ha
  have he : (∑ k ∈ range d, ((t : ℂ)*(-2*(t : ℂ))^k/((k+1).factorial : ℂ))*a k) =
      ∑ i ∈ s, μ i * (∑ k ∈ range d, (ζ i-1)^k*a k) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [← hmom k (mem_range.mp hk),sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hsize)
  intro i hi
  rw [norm_mul]
  simpa using mul_le_mul_of_nonneg_left (ha (ζ i) (hz i hi)) (norm_nonneg (μ i))

theorem coeff_trunc_as_sum (q : ℕ → ℂ) (d n : ℕ) (hn : 0<n) :
    coeff n (truncExp (moments q) d) =
      ∑ k ∈ range d, weight (k+1)*coeff n ((moments q)^(k+1)) := by
  induction d with
  | zero => simp [truncExp,coeff_one,hn.ne']
  | succ d ih => rw [truncExp,map_add,coeff_C_mul,ih,sum_range_succ]

theorem coefficient_bound_of_functional {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ)
    (t : ℝ) (q : ℕ → ℂ) (hw : ∀ i, 0≤w i) (hu : ∀ i, ‖u i‖=1)
    (ht : 0<t) (hm : ∑ i, w i=t) (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j)
    (d : ℕ) (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length≤d)
    (functional : FunctionalBound d t) :
    Real.exp (-t)*‖coeff n (truncExp (moments q) d)‖ ≤ 2/Real.exp 1 := by
  let a := fun k : ℕ => coeff n ((moments q)^(k+1))/(t : ℂ)^(k+1)
  have hcircle (z : ℂ) (hz : ‖z‖=1) : ‖∑ k ∈ range d, (z-1)^k*a k‖ ≤ 1 := by
    have h := circle_bound w u t q hw hu ht hm hq d hn hs z hz
    convert h using 2
    apply sum_congr rfl
    intro k _
    unfold a
    ring
  have hb := functional a hcircle
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : coeff n (truncExp (moments q) d) =
      (-2 : ℂ)*(∑ k ∈ range d, ((t : ℂ)*(-2*(t : ℂ))^k/((k+1).factorial : ℂ))*a k) := by
    rw [coeff_trunc_as_sum q d n hn, mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [a,weight,mul_pow,pow_succ]
    field_simp
  rw [he,norm_mul]
  norm_num only [norm_neg,Complex.norm_ofNat]
  calc
    _ ≤ Real.exp (-t)*(2*Real.exp (t-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) (Real.exp_pos _).le
    _ = 2/Real.exp 1 := by
      rw [mul_left_comm,← Real.exp_add,show -t+(t-1) = -1 by ring,Real.exp_neg,div_eq_mul_inv]

theorem five_from_functionals (bound : ∀ t : ℝ, 0<t → FunctionalBound 5 t)
    (n m : ℕ) (hn : 6 ≤ n) (_hm : m ≤ 2*n+1)
    (w : Fin m → ℝ) (u : Fin m → ℂ) (hw : ∀ i, 0≤w i) (hu : ∀ i, ‖u i‖=1) :
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum=n ∧ (∀ k ∈ l, 0<k ∧ q k ≠ 0) ∧ l.length=5) →
    (∀ l : List ℕ, l.sum=n → (∀ k ∈ l, 0<k ∧ q k ≠ 0) → l.length≤5) →
    Real.exp (-t)*‖coeff n (truncExp (moments q) 5)‖ ≤ 2/Real.exp 1 := by
  intro t q hmass _ hs
  have ht : 0<t := by
    have hnn : 0≤t := sum_nonneg (fun i _ => hw i)
    by_contra! hh
    rw [le_antisymm hh hnn,zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  exact coefficient_bound_of_functional w u t q hw hu ht rfl (fun _ => rfl) 5
    (by omega) hs (bound t ht)

end KrzyzTransfer

end

section

namespace KrzyzFive
open Finset

def Samples (x : ℕ → ℝ) : Prop :=
  ∀ ar ai er ei : ℝ, ar^2+ai^2 = 1 → er^2+ei^2 = 1 →
    ∑ k ∈ range 5, ((⟨er,ei⟩ : ℂ)*((⟨ar,ai⟩ : ℂ)-1)^k).re*x k ≤ 1

end KrzyzFive

end

section

namespace KrzyzFive
open Finset
theorem sample_39 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-2)*x 1 + 4*x 2 + (-8)*x 3 + 16*x 4 ≤ 1 := by
  have h := hx (-1) 0 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_100 (x : ℕ → ℝ) (hx : Samples x) :
    (-(5/13))*x 1 + (250/169)*x 2 + (-(9250/2197))*x 3 + (300000/28561)*x 4 ≤ 1 := by
  have h := hx (-(12/13)) (5/13) 0 1 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_102 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(1375/2353))*x 1 + (56400/30589)*x 2 + (-(1926250/397657))*x 3 + (59652500/5169541)*x 4 ≤ 1 := by
  have h := hx (-(12/13)) (5/13) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_108 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(275/221))*x 1 + (8550/2873)*x 2 + (-(248750/37349))*x 3 + (6880000/485537)*x 4 ≤ 1 := by
  have h := hx (-(12/13)) (5/13) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_118 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(2575/1313))*x 1 + (64400/17069)*x 2 + (-(1546250/221897))*x 3 + (35452500/2884661)*x 4 ≤ 1 := by
  have h := hx (-(12/13)) (5/13) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_134 (x : ℕ → ℝ) (hx : Samples x) :
    (-(51/149))*x 0 + (1800/16241)*x 1 + (1503600/1770269)*x 2 + (-(679920000/192959321))*x 3 + (206411040000/21032565989)*x 4 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) (-(51/149)) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_138 (x : ℕ → ℝ) (hx : Samples x) :
    (-(19/181))*x 0 + (-(7000/19729))*x 1 + (3628400/2150461)*x 2 + (-(1146160000/234400249))*x 3 + (300265760000/25549627141)*x 4 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) (-(19/181)) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_144 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(4200/4469))*x 1 + (1287600/487121)*x 2 + (-(331920000/53096189))*x 3 + (76628640000/5787484601)*x 4 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_158 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(21000/11009))*x 1 + (4083600/1199981)*x 2 + (-(717840000/130797929))*x 3 + (109091040000/14256974261)*x 4 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_159 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(200/109))*x 1 + (36400/11881)*x 2 + (-(5840000/1295029))*x 3 + (748960000/141158161)*x 4 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_164 (x : ℕ → ℝ) (hx : Samples x) :
    (-(12/13))*x 0 + (500/377)*x 1 + (-(15200/10933))*x 2 + (70000/317057)*x 3 + (37080000/9194653)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (-(12/13)) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_174 (x : ℕ → ℝ) (hx : Samples x) :
    (-(51/149))*x 0 + (-(250/4321))*x 1 + (172900/125309)*x 2 + (-(16565000/3633961))*x 3 + (1155090000/105384869)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (-(51/149)) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_176 (x : ℕ → ℝ) (hx : Samples x) :
    (-(9/41))*x 0 + (-(350/1189))*x 1 + (61100/34481)*x 2 + (-(5095000/999949))*x 3 + (332310000/28998521)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (-(9/41)) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_178 (x : ℕ → ℝ) (hx : Samples x) :
    (-(19/181))*x 0 + (-(2650/5249))*x 1 + (320100/152221)*x 2 + (-(24325000/4414409))*x 3 + (1504210000/128017861)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (-(19/181)) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_180 (x : ℕ → ℝ) (hx : Samples x) :
    (-(20/29))*x 1 + (2000/841)*x 2 + (-(142000/24389))*x 3 + (8400000/707281)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) 0 1 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_182 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(4550/5249))*x 1 + (399900/152221)*x 2 + (-(26795000/4414409))*x 3 + (1519790000/128017861)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_184 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(1250/1189))*x 1 + (98900/34481)*x 2 + (-(6265000/999949))*x 3 + (339690000/28998521)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_186 (x : ℕ → ℝ) (hx : Samples x) :
    (51/149)*x 0 + (-(5350/4321))*x 1 + (387100/125309)*x 2 + (-(23195000/3633961))*x 3 + (1196910000/105384869)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (51/149) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_188 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(700/493))*x 1 + (46800/14297)*x 2 + (-(2650000/414613))*x 3 + (129280000/12023777)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_196 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(700/377))*x 1 + (35200/10933)*x 2 + (-(1490000/317057))*x 3 + (46920000/9194653)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (12/13) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_198 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(5350/2929))*x 1 + (247900/84941)*x 2 + (-(9275000/2463289))*x 3 + (208590000/71435381)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_199 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(50/29))*x 1 + (2100/841)*x 2 + (-(65000/24389))*x 3 + (410000/707281)*x 4 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_205 (x : ℕ → ℝ) (hx : Samples x) :
    (-(91/109))*x 0 + (968/545)*x 1 + (-(8208/2725))*x 2 + (53888/13625)*x 3 + (-(205568/68125))*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(91/109)) (-(60/109)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_206 (x : ℕ → ℝ) (hx : Samples x) :
    (-(91/109))*x 0 + (488/545)*x 1 + (-(528/2725))*x 2 + (-(30592/13625))*x 3 + (531712/68125)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(91/109)) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_212 (x : ℕ → ℝ) (hx : Samples x) :
    (-(8/17))*x 0 + (4/85)*x 1 + (576/425)*x 2 + (-(9536/2125))*x 3 + (106496/10625)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(8/17)) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_216 (x : ℕ → ℝ) (hx : Samples x) :
    (-(9/41))*x 0 + (-(88/205))*x 1 + (2128/1025)*x 2 + (-(27008/5125))*x 3 + (261888/25625)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(9/41)) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_218 (x : ℕ → ℝ) (hx : Samples x) :
    (-(19/181))*x 0 + (-(568/905))*x 1 + (10608/4525)*x 2 + (-(124288/22625))*x 3 + (1139968/113125)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(19/181)) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_220 (x : ℕ → ℝ) (hx : Samples x) :
    (-(4/5))*x 1 + (64/25)*x 2 + (-(704/125))*x 3 + (6144/625)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) 0 1 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_222 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(872/905))*x 1 + (12432/4525)*x 2 + (-(129152/22625))*x 3 + (1071872/113125)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_224 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(232/205))*x 1 + (2992/1025)*x 2 + (-(29312/5125))*x 3 + (229632/25625)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_236 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(116/65))*x 1 + (896/325)*x 2 + (-(5056/1625))*x 3 + (9216/8125)*x 4 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (12/13) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_262 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(3175/3077))*x 1 + (142600/52309)*x 2 + (-(4431250/889253))*x 3 + (100352500/15117301)*x 4 ≤ 1 := by
  have h := hx (-(8/17)) (15/17) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_287 (x : ℕ → ℝ) (hx : Samples x) :
    (-(21/29))*x 0 + (7000/4321)*x 1 + (-(1548400/643829))*x 2 + (202160000/95930521)*x 3 + (11420640000/14293647629)*x 4 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) (-(21/29)) (-(20/29)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_298 (x : ℕ → ℝ) (hx : Samples x) :
    (-(19/181))*x 0 + (-(21400/26969))*x 1 + (9692400/4018381)*x 2 + (-(2601520000/598738769))*x 3 + (462940960000/89212076581)*x 4 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) (-(19/181)) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_300 (x : ℕ → ℝ) (hx : Samples x) :
    (-(140/149))*x 1 + (56000/22201)*x 2 + (-(14056000/3307949))*x 3 + (2284800000/492884401)*x 4 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) 0 1 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_302 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(29000/26969))*x 1 + (10467600/4018381)*x 2 + (-(2458640000/598738769))*x 3 + (359587040000/89212076581)*x 4 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_304 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(7400/6109))*x 1 + (2423600/910241)*x 2 + (-(528400000/135625909))*x 3 + (66913440000/20208260441)*x 4 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_319 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(200/149))*x 1 + (20400/22201)*x 2 + (3760000/3307949)*x 3 + (-(2719840000/492884401))*x 4 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_334 (x : ℕ → ℝ) (hx : Samples x) :
    (-(51/149))*x 0 + (-(3050/6109))*x 1 + (514100/250469)*x 2 + (-(38905000/10269229))*x 3 + (1782690000/421038389)*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (-(51/149)) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_336 (x : ℕ → ℝ) (hx : Samples x) :
    (-(9/41))*x 0 + (-(1150/1681))*x 1 + (151900/68921)*x 2 + (-(10475000/2825761))*x 3 + (424710000/115856201)*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (-(9/41)) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_340 (x : ℕ → ℝ) (hx : Samples x) :
    (-(40/41))*x 1 + (4000/1681)*x 2 + (-(236000/68921))*x 3 + (7200000/2825761)*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) 0 1 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_342 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(8150/7421))*x 1 + (737100/304261)*x 2 + (-(40295000/12474701))*x 3 + (1007390000/511462741)*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_344 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(50/41))*x 1 + (100/41)*x 2 + (-(5000/1681))*x 3 + (90000/68921)*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_346 (x : ℕ → ℝ) (hx : Samples x) :
    (51/149)*x 0 + (-(8150/6109))*x 1 + (605900/250469)*x 2 + (-(27175000/10269229))*x 3 + (233310000/421038389)*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (51/149) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_348 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(1000/697))*x 1 + (67200/28577)*x 2 + (-(2620000/1171657))*x 3 + (-(13520000/48037937))*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_350 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(62/41))*x 1 + (3740/1681)*x 2 + (-(119800/68921))*x 3 + (-(3354000/2825761))*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_352 (x : ℕ → ℝ) (hx : Samples x) :
    (21/29)*x 0 + (-(1850/1189))*x 1 + (98900/48749)*x 2 + (-(2305000/1998709))*x 3 + (-(174990000/81947069))*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) (21/29) (20/29) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_359 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(50/41))*x 1 + (900/1681)*x 2 + (115000/68921)*x 3 + (-(15190000/2825761))*x 4 ≤ 1 := by
  have h := hx (-(9/41)) (40/41) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_371 (x : ℕ → ℝ) (hx : Samples x) :
    (-(8/17))*x 0 + (4300/3077)*x 1 + (-(1140800/556937))*x 2 + (145000000/100805597)*x 3 + (24593920000/18245813057)*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (-(8/17)) (-(15/17)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_380 (x : ℕ → ℝ) (hx : Samples x) :
    (-(180/181))*x 1 + (72000/32761)*x 2 + (-(15768000/5929741))*x 3 + (1094400000/1073283121)*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) 0 1 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_382 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(200/181))*x 1 + (400/181)*x 2 + (-(80000/32761))*x 3 + (3040000/5929741)*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_384 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(9000/7421))*x 1 + (2948400/1343201)*x 2 + (-(527760000/243119381))*x 3 + (-(2360160000/44004607961))*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_386 (x : ℕ → ℝ) (hx : Samples x) :
    (51/149)*x 0 + (-(35400/26969))*x 1 + (10467600/4881389)*x 2 + (-(1624080000/883531409))*x 3 + (-(108222240000/159919185029))*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (51/149) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_387 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (1100/3077)*x 1 + (-(1019200/556937))*x 2 + (328040000/100805597)*x 3 + (-(57425920000/18245813057))*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (8/17) (-(15/17)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_388 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(4300/3077))*x 1 + (1140800/556937)*x 2 + (-(145000000/100805597))*x 3 + (-(24593920000/18245813057))*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_390 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(264/181))*x 1 + (62160/32761)*x 2 + (-(5750400/5929741))*x 3 + (-(2200224000/1073283121))*x 4 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_430 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(7/5))*x 1 + (8/5)*x 2 + (-(2/5))*x 3 + (-(12/5))*x 4 ≤ 1 := by
  have h := hx 0 1 (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_432 (x : ℕ → ℝ) (hx : Samples x) :
    (21/29)*x 0 + (-(41/29))*x 1 + (40/29)*x 2 + (2/29)*x 3 + (-(84/29))*x 4 ≤ 1 := by
  have h := hx 0 1 (21/29) (20/29) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_433 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (-(31/109))*x 1 + (-(120/109))*x 2 + (302/109)*x 3 + (-(364/109))*x 4 ≤ 1 := by
  have h := hx 0 1 (91/109) (-(60/109)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_439 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-1)*x 1 + 2*x 3 + (-4)*x 4 ≤ 1 := by
  have h := hx 0 1 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_468 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(3996/3077))*x 1 + (825552/556937)*x 2 + (-(33137424/100805597))*x 3 + (-(37677146112/18245813057))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_470 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(1206/905))*x 1 + (214812/163805)*x 2 + (1125576/29648705)*x 3 + (-(12962121552/5366415605))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_472 (x : ℕ → ℝ) (hx : Samples x) :
    (21/29)*x 0 + (-(7002/5249))*x 1 + (1037124/950069)*x 2 + (74597112/171962489)*x 3 + (-(84990564144/31125210509))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) (21/29) (20/29) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_474 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (-(25542/19729))*x 1 + (2939004/3570949)*x 2 + (545647752/646341769)*x 3 + (-(349144822224/116987860189))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) (91/109) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_475 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(1044/2353))*x 1 + (-(365472/425893))*x 2 + (179637264/77086633)*x 3 + (-(36769733568/13952680573))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) (12/13) (-(5/13)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_476 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(2844/2353))*x 1 + (217728/425893)*x 2 + (96239664/77086633)*x 3 + (-(43950091968/13952680573))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) (12/13) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_479 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(162/181))*x 1 + (-(6156/32761))*x 2 + (11494872/5929741)*x 3 + (-(3363326064/1073283121))*x 4 ≤ 1 := by
  have h := hx (19/181) (180/181) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_510 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(256/205))*x 1 + (8512/8405)*x 2 + (126976/344605)*x 3 + (-(30461952/14128805))*x 4 ≤ 1 := by
  have h := hx (9/41) (40/41) (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_512 (x : ℕ → ℝ) (hx : Samples x) :
    (21/29)*x 0 + (-(1472/1189))*x 1 + (39104/48749)*x 2 + (1359872/1998709)*x 3 + (-(189640704/81947069))*x 4 ≤ 1 := by
  have h := hx (9/41) (40/41) (21/29) (20/29) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_514 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (-(5312/4469))*x 1 + (101184/183229)*x 2 + (7462912/7512389)*x 3 + (-(743133184/308007949))*x 4 ≤ 1 := by
  have h := hx (9/41) (40/41) (91/109) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_516 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(584/533))*x 1 + (5888/21853)*x 2 + (1155584/895973)*x 3 + (-(89407488/36734893))*x 4 ≤ 1 := by
  have h := hx (9/41) (40/41) (12/13) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_518 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(3968/4141))*x 1 + (-(5824/169781))*x 2 + (10784768/6961021)*x 3 + (-(674942976/285401861))*x 4 ≤ 1 := by
  have h := hx (9/41) (40/41) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_519 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(32/41))*x 1 + (-(576/1681))*x 2 + (120832/68921)*x 3 + (-(6221824/2825761))*x 4 ≤ 1 := by
  have h := hx (9/41) (40/41) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_539 (x : ℕ → ℝ) (hx : Samples x) :
    (140/149)*x 1 + (-(27440/22201))*x 2 + (1289680/3307949)*x 3 + (548580480/492884401)*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) 0 (-1) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_546 (x : ℕ → ℝ) (hx : Samples x) :
    (51/149)*x 0 + (-(24598/22201))*x 1 + (3331804/3307949)*x 2 + (65326408/492884401)*x 3 + (-(110105979984/73439775749))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (51/149) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_549 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (266/745)*x 1 + (-(139748/111005))*x 2 + (19622344/16539745)*x 3 + (235221168/2464422005)*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (3/5) (-(4/5)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_550 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(854/745))*x 1 + (79772/111005)*x 2 + (9304904/16539745)*x 3 + (-(4153422672/2464422005))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_552 (x : ℕ → ℝ) (hx : Samples x) :
    (21/29)*x 0 + (-(4858/4321))*x 1 + (338884/643829)*x 2 + (75451768/95930521)*x 3 + (-(24685314864/14293647629))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (21/29) (20/29) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_554 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (-(17318/16241))*x 1 + (736764/2419909)*x 2 + (361349128/360566441)*x 3 + (-(92340884944/53724399709))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (91/109) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_556 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(1876/1937))*x 1 + (17248/288613)*x 2 + (51406096/43003337)*x 3 + (-(10579305408/6407497213))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (12/13) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_558 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(12502/15049))*x 1 + (-(440804/2242301))*x 2 + (451505992/334102849)*x 3 + (-(75621934416/49781324501))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_559 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(98/149))*x 1 + (-(9996/22201))*x 2 + (4821208/3307949)*x 3 + (-(653033584/492884401))*x 4 ≤ 1 := by
  have h := hx (51/149) (140/149) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_577 (x : ℕ → ℝ) (hx : Samples x) :
    (-(19/181))*x 0 + (2871/3077)*x 1 + (-(45864/52309))*x 2 + (-(52974/889253))*x 3 + (14987916/15117301)*x 4 ≤ 1 := by
  have h := hx (8/17) (15/17) (-(19/181)) (-(180/181)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_585 (x : ℕ → ℝ) (hx : Samples x) :
    (51/149)*x 0 + (1641/2533)*x 1 + (-(45144/43061))*x 2 + (310446/732037)*x 3 + (8226036/12444629)*x 4 ≤ 1 := by
  have h := hx (8/17) (15/17) (51/149) (-(140/149)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_587 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (9/17)*x 1 + (-(18/17))*x 2 + (162/289)*x 3 + (2592/4913)*x 4 ≤ 1 := by
  have h := hx (8/17) (15/17) (8/17) (-(15/17)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_591 (x : ℕ → ℝ) (hx : Samples x) :
    (21/29)*x 0 + (111/493)*x 1 + (-(8424/8381))*x 2 + (117666/142477)*x 3 + (459756/2422109)*x 4 ≤ 1 := by
  have h := hx (8/17) (15/17) (21/29) (-(20/29)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_593 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (81/1853)*x 1 + (-(29304/31501))*x 2 + (502686/535517)*x 3 + (-(81324/9103789))*x 4 ≤ 1 := by
  have h := hx (8/17) (15/17) (91/109) (-(60/109)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_598 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(1191/1717))*x 1 + (-(8856/29189))*x 2 + (523854/496213)*x 3 + (-(6719436/8435621))*x 4 ≤ 1 := by
  have h := hx (8/17) (15/17) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_606 (x : ℕ → ℝ) (hx : Samples x) :
    (-(91/109))*x 0 + (-(58/545))*x 1 + (2052/2725)*x 2 + (-(7048/13625))*x 3 + (-(12848/68125))*x 4 ≤ 1 := by
  have h := hx (3/5) (4/5) (-(91/109)) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_637 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(118/505))*x 1 + (-(1508/2525))*x 2 + (8392/12625)*x 3 + (-(3408/63125))*x 4 ≤ 1 := by
  have h := hx (3/5) (4/5) (99/101) (-(20/101)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_639 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(2/5))*x 1 + (-(12/25))*x 2 + (88/125)*x 3 + (-(112/625))*x 4 ≤ 1 := by
  have h := hx (3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_668 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(364/493))*x 1 + (2112/14297)*x 2 + (135104/414613)*x 3 + (-(3141632/12023777))*x 4 ≤ 1 := by
  have h := hx (21/29) (20/29) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_679 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(8/29))*x 1 + (-(336/841))*x 2 + (9088/24389)*x 3 + (10496/707281)*x 4 ≤ 1 := by
  have h := hx (21/29) (20/29) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_739 (x : ℕ → ℝ) (hx : Samples x) :
    (5/13)*x 1 + (-(10/169))*x 2 + (-(110/2197))*x 3 + (480/28561)*x 4 ≤ 1 := by
  have h := hx (12/13) (5/13) 0 (-1) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_799 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(2/101))*x 1 + (-(396/10201))*x 2 + (2392/1030301)*x 3 + (150416/104060401)*x 4 ≤ 1 := by
  have h := hx (99/101) (20/101) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_800 (x : ℕ → ℝ) (hx : Samples x) :
    (-1)*x 0 ≤ 1 := by
  have h := hx 1 0 (-1) 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_839 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 ≤ 1 := by
  have h := hx 1 0 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]
end KrzyzFive

end

section

namespace KrzyzFive
open Finset
set_option maxHeartbeats 8000000 in
theorem region_0 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 0 ≤ t) (hhi : t ≤ 1) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ ((t+3)/4)^4 := by
  have ha : 0 ≤ t-0 := by linarith
  have hb : 0 ≤ 1-t := by linarith
  let v0 : ℝ := (81/256)-(0)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; norm_num
  let v1 : ℝ := (513/1280)-((1/5)*x 0)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_839 x hx]
  let v2 : ℝ := (81/160)-((2/5)*x 0 + (-(1/10))*x 1)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_159 x hx, sample_319 x hx, sample_479 x hx, sample_679 x hx, sample_799 x hx]
  let v3 : ℝ := (51/80)-((3/5)*x 0 + (-(3/10))*x 1 + (1/15)*x 2)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_159 x hx, sample_359 x hx, sample_519 x hx, sample_679 x hx, sample_799 x hx]
  let v4 : ℝ := (4/5)-((4/5)*x 0 + (-(3/5))*x 1 + (4/15)*x 2 + (-(1/15))*x 3)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_159 x hx, sample_319 x hx, sample_479 x hx, sample_679 x hx, sample_799 x hx]
  let v5 : ℝ := 1-(1*x 0 + (-1)*x 1 + (2/3)*x 2 + (-(1/3))*x 3 + (2/15)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_159 x hx, sample_199 x hx, sample_519 x hx, sample_639 x hx, sample_679 x hx]
  have id : (((t+3)/4)^4)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = 1*(t-0)^0*(1-t)^5*v0 + 5*(t-0)^1*(1-t)^4*v1 + 10*(t-0)^2*(1-t)^3*v2 + 10*(t-0)^3*(1-t)^2*v3 + 5*(t-0)^4*(1-t)^1*v4 + 1*(t-0)^5*(1-t)^0*v5 := by
    dsimp only [v0, v1, v2, v3, v4, v5]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_1 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 1 ≤ t) (hhi : t ≤ (3/2)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 := by
  have ha : 0 ≤ t-1 := by linarith
  have hb : 0 ≤ (3/2)-t := by linarith
  let v0 : ℝ := 1-(1*x 0 + (-1)*x 1 + (2/3)*x 2 + (-(1/3))*x 3 + (2/15)*x 4)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_159 x hx, sample_199 x hx, sample_519 x hx, sample_639 x hx, sample_679 x hx]
  let v1 : ℝ := (19/18)-((19/18)*x 0 + (-(10/9))*x 1 + (7/9)*x 2 + (-(11/27))*x 3 + (23/135)*x 4)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_159 x hx, sample_199 x hx, sample_519 x hx, sample_639 x hx, sample_679 x hx]
  let v2 : ℝ := (107/96)-((10/9)*x 0 + (-(59/48))*x 1 + (65/72)*x 2 + (-(107/216))*x 3 + (13/60)*x 4)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_159 x hx, sample_199 x hx, sample_519 x hx, sample_559 x hx, sample_639 x hx]
  let v3 : ℝ := (4747/4032)-((7/6)*x 0 + (-(65/48))*x 1 + (1051/1008)*x 2 + (-(151/252))*x 3 + (691/2520)*x 4)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_159 x hx, sample_199 x hx, sample_519 x hx, sample_558 x hx, sample_559 x hx]
  let v4 : ℝ := (8599/6912)-((11/9)*x 0 + (-(107/72))*x 1 + (151/126)*x 2 + (-(623/864))*x 3 + (5221/15120)*x 4)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_159 x hx, sample_199 x hx, sample_518 x hx, sample_519 x hx, sample_558 x hx]
  let v5 : ℝ := (70699/53760)-((23/18)*x 0 + (-(13/8))*x 1 + (691/504)*x 2 + (-(5221/6048))*x 3 + (623/1440)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_159 x hx, sample_199 x hx, sample_518 x hx, sample_556 x hx, sample_558 x hx]
  let v6 : ℝ := (5383009/3870720)-((4/3)*x 0 + (-(85/48))*x 1 + (787/504)*x 2 + (-(691/672))*x 3 + (151/280)*x 4)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_159 x hx, sample_199 x hx, sample_518 x hx, sample_556 x hx, sample_558 x hx]
  let v7 : ℝ := (34168891/23224320)-((25/18)*x 0 + (-(277/144))*x 1 + (85/48)*x 2 + (-(39/32))*x 3 + (107/160)*x 4)
  have h7 : 0 ≤ v7 := by dsimp only [v7]; linarith only [sample_159 x hx, sample_198 x hx, sample_199 x hx, sample_516 x hx, sample_556 x hx]
  let v8 : ℝ := (48217579/30965760)-((13/9)*x 0 + (-(25/12))*x 1 + 2*x 2 + (-(23/16))*x 3 + (33/40)*x 4)
  have h8 : 0 ≤ v8 := by dsimp only [v8]; linarith only [sample_158 x hx, sample_198 x hx, sample_516 x hx, sample_554 x hx, sample_556 x hx]
  let v9 : ℝ := (306323443/185794560)-((3/2)*x 0 + (-(9/4))*x 1 + (9/4)*x 2 + (-(27/16))*x 3 + (81/80)*x 4)
  have h9 : 0 ≤ v9 := by dsimp only [v9]; linarith only [sample_158 x hx, sample_198 x hx, sample_516 x hx, sample_554 x hx, sample_556 x hx]
  have id : ((t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = 512*(t-1)^0*((3/2)-t)^9*v0 + 4608*(t-1)^1*((3/2)-t)^8*v1 + 18432*(t-1)^2*((3/2)-t)^7*v2 + 43008*(t-1)^3*((3/2)-t)^6*v3 + 64512*(t-1)^4*((3/2)-t)^5*v4 + 64512*(t-1)^5*((3/2)-t)^4*v5 + 43008*(t-1)^6*((3/2)-t)^3*v6 + 18432*(t-1)^7*((3/2)-t)^2*v7 + 4608*(t-1)^8*((3/2)-t)^1*v8 + 512*(t-1)^9*((3/2)-t)^0*v9 := by
    dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_2 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (3/2) ≤ t) (hhi : t ≤ 2) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 := by
  have ha : 0 ≤ t-(3/2) := by linarith
  have hb : 0 ≤ 2-t := by linarith
  let v0 : ℝ := (306323443/185794560)-((3/2)*x 0 + (-(9/4))*x 1 + (9/4)*x 2 + (-(27/16))*x 3 + (81/80)*x 4)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_158 x hx, sample_198 x hx, sample_516 x hx, sample_554 x hx, sample_556 x hx]
  let v1 : ℝ := (80835353/46448640)-((14/9)*x 0 + (-(29/12))*x 1 + (5/2)*x 2 + (-(31/16))*x 3 + (6/5)*x 4)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_158 x hx, sample_198 x hx, sample_476 x hx, sample_514 x hx, sample_554 x hx]
  let v2 : ℝ := (28451917/15482880)-((29/18)*x 0 + (-(373/144))*x 1 + (133/48)*x 2 + (-(71/32))*x 3 + (227/160)*x 4)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_158 x hx, sample_198 x hx, sample_514 x hx, sample_552 x hx, sample_554 x hx]
  let v3 : ℝ := (11270131/5806080)-((5/3)*x 0 + (-(133/48))*x 1 + (193/63)*x 2 + (-(1703/672))*x 3 + (937/560)*x 4)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_158 x hx, sample_198 x hx, sample_474 x hx, sample_514 x hx, sample_552 x hx]
  let v4 : ℝ := (680513/331776)-((31/18)*x 0 + (-(71/24))*x 1 + (1703/504)*x 2 + (-(17461/6048))*x 3 + (19841/10080)*x 4)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_158 x hx, sample_198 x hx, sample_474 x hx, sample_512 x hx, sample_552 x hx]
  let v5 : ℝ := (2098133/967680)-((16/9)*x 0 + (-(227/72))*x 1 + (937/252)*x 2 + (-(19841/6048))*x 3 + (17461/7560)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_158 x hx, sample_198 x hx, sample_474 x hx, sample_512 x hx, sample_552 x hx]
  let v6 : ℝ := (6656311/2903040)-((11/6)*x 0 + (-(161/48))*x 1 + (4115/1008)*x 2 + (-(937/252))*x 3 + (1703/630)*x 4)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_158 x hx, sample_198 x hx, sample_472 x hx, sample_512 x hx, sample_550 x hx]
  let v7 : ℝ := (440117/181440)-((17/9)*x 0 + (-(57/16))*x 1 + (161/36)*x 2 + (-(227/54))*x 3 + (142/45)*x 4)
  have h7 : 0 ≤ v7 := by dsimp only [v7]; linarith only [sample_158 x hx, sample_198 x hx, sample_472 x hx, sample_512 x hx, sample_550 x hx]
  let v8 : ℝ := (621073/241920)-((35/18)*x 0 + (-(34/9))*x 1 + (44/9)*x 2 + (-(128/27))*x 3 + (496/135)*x 4)
  have h8 : 0 ≤ v8 := by dsimp only [v8]; linarith only [sample_158 x hx, sample_236 x hx, sample_432 x hx, sample_472 x hx, sample_510 x hx]
  let v9 : ℝ := (98641/36288)-(2*x 0 + (-4)*x 1 + (16/3)*x 2 + (-(16/3))*x 3 + (64/15)*x 4)
  have h9 : 0 ≤ v9 := by dsimp only [v9]; linarith only [sample_118 x hx, sample_158 x hx, sample_432 x hx, sample_470 x hx, sample_510 x hx]
  have id : ((t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = 512*(t-(3/2))^0*(2-t)^9*v0 + 4608*(t-(3/2))^1*(2-t)^8*v1 + 18432*(t-(3/2))^2*(2-t)^7*v2 + 43008*(t-(3/2))^3*(2-t)^6*v3 + 64512*(t-(3/2))^4*(2-t)^5*v4 + 64512*(t-(3/2))^5*(2-t)^4*v5 + 43008*(t-(3/2))^6*(2-t)^3*v6 + 18432*(t-(3/2))^7*(2-t)^2*v7 + 4608*(t-(3/2))^8*(2-t)^1*v8 + 512*(t-(3/2))^9*(2-t)^0*v9 := by
    dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_3 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 2 ≤ t) (hhi : t ≤ 4) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 := by
  have ha : 0 ≤ t-2 := by linarith
  have hb : 0 ≤ 4-t := by linarith
  let v0 : ℝ := (98641/36288)-(2*x 0 + (-4)*x 1 + (16/3)*x 2 + (-(16/3))*x 3 + (64/15)*x 4)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_118 x hx, sample_158 x hx, sample_432 x hx, sample_470 x hx, sample_510 x hx]
  let v1 : ℝ := (301403/90720)-((20/9)*x 0 + (-(44/9))*x 1 + (64/9)*x 2 + (-(208/27))*x 3 + (896/135)*x 4)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_118 x hx, sample_196 x hx, sample_430 x hx, sample_468 x hx, sample_546 x hx]
  let v2 : ℝ := (739807/181440)-((22/9)*x 0 + (-(53/9))*x 1 + (28/3)*x 2 + (-(296/27))*x 3 + (1376/135)*x 4)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_39 x hx, sample_352 x hx, sample_388 x hx, sample_390 x hx, sample_839 x hx]
  let v3 : ℝ := (76003/15120)-((8/3)*x 0 + (-7)*x 1 + (760/63)*x 2 + (-(968/63))*x 3 + (4864/315)*x 4)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_39 x hx, sample_350 x hx, sample_386 x hx, sample_388 x hx, sample_839 x hx]
  let v4 : ℝ := (376643/60480)-((26/9)*x 0 + (-(74/9))*x 1 + (968/63)*x 2 + (-(1336/63))*x 3 + (7264/315)*x 4)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_39 x hx, sample_346 x hx, sample_348 x hx, sample_384 x hx, sample_839 x hx]
  let v5 : ℝ := (46919/6048)-((28/9)*x 0 + (-(86/9))*x 1 + (1216/63)*x 2 + (-(1816/63))*x 3 + (10688/315)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_39 x hx, sample_344 x hx, sample_380 x hx, sample_382 x hx, sample_839 x hx]
  let v6 : ℝ := (196027/20160)-((10/3)*x 0 + (-11)*x 1 + (1508/63)*x 2 + (-(2432/63))*x 3 + (15488/315)*x 4)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_39 x hx, sample_304 x hx, sample_340 x hx, sample_342 x hx, sample_839 x hx]
  let v7 : ℝ := (3866/315)-((32/9)*x 0 + (-(113/9))*x 1 + (88/3)*x 2 + (-(1376/27))*x 3 + (9472/135)*x 4)
  have h7 : 0 ≤ v7 := by dsimp only [v7]; linarith only [sample_39 x hx, sample_300 x hx, sample_302 x hx, sample_336 x hx, sample_839 x hx]
  let v8 : ℝ := (314837/20160)-((34/9)*x 0 + (-(128/9))*x 1 + (320/9)*x 2 + (-(1792/27))*x 3 + (13312/135)*x 4)
  have h8 : 0 ≤ v8 := by dsimp only [v8]; linarith only [sample_39 x hx, sample_262 x hx, sample_298 x hx, sample_334 x hx, sample_839 x hx]
  let v9 : ℝ := (22471/1120)-(4*x 0 + (-16)*x 1 + (128/3)*x 2 + (-(256/3))*x 3 + (2048/15)*x 4)
  have h9 : 0 ≤ v9 := by dsimp only [v9]; linarith only [sample_222 x hx, sample_224 x hx, sample_839 x hx]
  have id : ((t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = (1/512)*(t-2)^0*(4-t)^9*v0 + (9/512)*(t-2)^1*(4-t)^8*v1 + (9/128)*(t-2)^2*(4-t)^7*v2 + (21/128)*(t-2)^3*(4-t)^6*v3 + (63/256)*(t-2)^4*(4-t)^5*v4 + (63/256)*(t-2)^5*(4-t)^4*v5 + (21/128)*(t-2)^6*(4-t)^3*v6 + (9/128)*(t-2)^7*(4-t)^2*v7 + (9/512)*(t-2)^8*(4-t)^1*v8 + (1/512)*(t-2)^9*(4-t)^0*v9 := by
    dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_4 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 4 ≤ t) (hhi : t ≤ 8) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 := by
  have ha : 0 ≤ t-4 := by linarith
  have hb : 0 ≤ 8-t := by linarith
  let v0 : ℝ := (22471/1120)-(4*x 0 + (-16)*x 1 + (128/3)*x 2 + (-(256/3))*x 3 + (2048/15)*x 4)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_222 x hx, sample_224 x hx, sample_839 x hx]
  let v1 : ℝ := (7297/252)-((40/9)*x 0 + (-(176/9))*x 1 + (512/9)*x 2 + (-(3328/27))*x 3 + (28672/135)*x 4)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_186 x hx, sample_188 x hx, sample_220 x hx, sample_222 x hx, sample_577 x hx]
  let v2 : ℝ := (425977/10080)-((44/9)*x 0 + (-(212/9))*x 1 + (224/3)*x 2 + (-(4736/27))*x 3 + (44032/135)*x 4)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_186 x hx, sample_218 x hx, sample_539 x hx, sample_585 x hx, sample_587 x hx]
  let v3 : ℝ := (314689/5040)-((16/3)*x 0 + (-28)*x 1 + (6080/63)*x 2 + (-(15488/63))*x 3 + (155648/315)*x 4)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_182 x hx, sample_184 x hx, sample_216 x hx, sample_591 x hx, sample_637 x hx]
  let v4 : ℝ := (2827897/30240)-((52/9)*x 0 + (-(296/9))*x 1 + (7744/63)*x 2 + (-(21376/63))*x 3 + (232448/315)*x 4)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_178 x hx, sample_180 x hx, sample_212 x hx, sample_593 x hx, sample_637 x hx]
  let v5 : ℝ := (1074877/7560)-((56/9)*x 0 + (-(344/9))*x 1 + (9728/63)*x 2 + (-(29056/63))*x 3 + (342016/315)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_144 x hx, sample_174 x hx, sample_176 x hx, sample_549 x hx, sample_639 x hx]
  let v6 : ℝ := (1329211/6048)-((20/3)*x 0 + (-44)*x 1 + (12064/63)*x 2 + (-(38912/63))*x 3 + (495616/315)*x 4)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_108 x hx, sample_138 x hx, sample_206 x hx, sample_371 x hx, sample_800 x hx]
  let v7 : ℝ := (2241733/6480)-((64/9)*x 0 + (-(452/9))*x 1 + (704/3)*x 2 + (-(22016/27))*x 3 + (303104/135)*x 4)
  have h7 : 0 ≤ v7 := by dsimp only [v7]; linarith only [sample_39 x hx, sample_134 x hx, sample_287 x hx, sample_598 x hx, sample_668 x hx]
  let v8 : ℝ := (7197929/12960)-((68/9)*x 0 + (-(512/9))*x 1 + (2560/9)*x 2 + (-(28672/27))*x 3 + (425984/135)*x 4)
  have h8 : 0 ≤ v8 := by dsimp only [v8]; linarith only [sample_102 x hx, sample_164 x hx, sample_387 x hx, sample_433 x hx, sample_475 x hx]
  let v9 : ℝ := (737707/810)-(8*x 0 + (-64)*x 1 + (1024/3)*x 2 + (-(4096/3))*x 3 + (65536/15)*x 4)
  have h9 : 0 ≤ v9 := by dsimp only [v9]; linarith only [sample_39 x hx, sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_839 x hx]
  have id : ((t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = (1/262144)*(t-4)^0*(8-t)^9*v0 + (9/262144)*(t-4)^1*(8-t)^8*v1 + (9/65536)*(t-4)^2*(8-t)^7*v2 + (21/65536)*(t-4)^3*(8-t)^6*v3 + (63/131072)*(t-4)^4*(8-t)^5*v4 + (63/131072)*(t-4)^5*(8-t)^4*v5 + (21/65536)*(t-4)^6*(8-t)^3*v6 + (9/65536)*(t-4)^7*(8-t)^2*v7 + (9/262144)*(t-4)^8*(8-t)^1*v8 + (1/262144)*(t-4)^9*(8-t)^0*v9 := by
    dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_5 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 8 ≤ t) (hhi : t ≤ 16) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 := by
  have ha : 0 ≤ t-8 := by linarith
  have hb : 0 ≤ 16-t := by linarith
  let v0 : ℝ := (737707/810)-(8*x 0 + (-64)*x 1 + (1024/3)*x 2 + (-(4096/3))*x 3 + (65536/15)*x 4)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_39 x hx, sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_839 x hx]
  let v1 : ℝ := (10507039/6480)-((80/9)*x 0 + (-(704/9))*x 1 + (4096/9)*x 2 + (-(53248/27))*x 3 + (917504/135)*x 4)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v2 : ℝ := (9447131/3240)-((88/9)*x 0 + (-(848/9))*x 1 + (1792/3)*x 2 + (-(75776/27))*x 3 + (1409024/135)*x 4)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v3 : ℝ := (80056153/15120)-((32/3)*x 0 + (-112)*x 1 + (48640/63)*x 2 + (-(247808/63))*x 3 + (4980736/315)*x 4)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v4 : ℝ := (36688433/3780)-((104/9)*x 0 + (-(1184/9))*x 1 + (61952/63)*x 2 + (-(342016/63))*x 3 + (7438336/315)*x 4)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v5 : ℝ := (54295603/3024)-((112/9)*x 0 + (-(1376/9))*x 1 + (77824/63)*x 2 + (-(464896/63))*x 3 + (10944512/315)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v6 : ℝ := (16886347/504)-((40/3)*x 0 + (-176)*x 1 + (96512/63)*x 2 + (-(622592/63))*x 3 + (15859712/315)*x 4)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v7 : ℝ := (63544267/1008)-((128/9)*x 0 + (-(1808/9))*x 1 + (5632/3)*x 2 + (-(352256/27))*x 3 + (9699328/135)*x 4)
  have h7 : 0 ≤ v7 := by dsimp only [v7]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v8 : ℝ := (7531087/63)-((136/9)*x 0 + (-(2048/9))*x 1 + (20480/9)*x 2 + (-(458752/27))*x 3 + (13631488/135)*x 4)
  have h8 : 0 ≤ v8 := by dsimp only [v8]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v9 : ℝ := (25575517/112)-(16*x 0 + (-256)*x 1 + (8192/3)*x 2 + (-(65536/3))*x 3 + (2097152/15)*x 4)
  have h9 : 0 ≤ v9 := by dsimp only [v9]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  have id : ((t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = (1/134217728)*(t-8)^0*(16-t)^9*v0 + (9/134217728)*(t-8)^1*(16-t)^8*v1 + (9/33554432)*(t-8)^2*(16-t)^7*v2 + (21/33554432)*(t-8)^3*(16-t)^6*v3 + (63/67108864)*(t-8)^4*(16-t)^5*v4 + (63/67108864)*(t-8)^5*(16-t)^4*v5 + (21/33554432)*(t-8)^6*(16-t)^3*v6 + (9/33554432)*(t-8)^7*(16-t)^2*v7 + (9/134217728)*(t-8)^8*(16-t)^1*v8 + (1/134217728)*(t-8)^9*(16-t)^0*v9 := by
    dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_6 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 16 ≤ t) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 ≤ (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 := by
  have ha : 0 ≤ t-16 := by linarith
  let v0 : ℝ := (25575517/112)-(16*x 0 + (-256)*x 1 + (8192/3)*x 2 + (-(65536/3))*x 3 + (2097152/15)*x 4)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v1 : ℝ := (109682261/896)-(1*x 0 + (-32)*x 1 + 512*x 2 + (-(16384/3))*x 3 + (131072/3)*x 4)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v2 : ℝ := (3295571/112)-((-1)*x 1 + 32*x 2 + (-512)*x 3 + (16384/3)*x 4)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v3 : ℝ := (399181/96)-((2/3)*x 2 + (-(64/3))*x 3 + (1024/3)*x 4)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v4 : ℝ := (18257/48)-((-(1/3))*x 3 + (32/3)*x 4)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v5 : ℝ := (22403/960)-((2/15)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_100 x hx, sample_205 x hx, sample_439 x hx, sample_606 x hx, sample_739 x hx]
  let v6 : ℝ := (691/720)-(0)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; norm_num
  let v7 : ℝ := (257/10080)-(0)
  have h7 : 0 ≤ v7 := by dsimp only [v7]; norm_num
  let v8 : ℝ := (1/2520)-(0)
  have h8 : 0 ≤ v8 := by dsimp only [v8]; norm_num
  let v9 : ℝ := (1/362880)-(0)
  have h9 : 0 ≤ v9 := by dsimp only [v9]; norm_num
  have id : ((t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4) = 1*(t-16)^0*v0 + 1*(t-16)^1*v1 + 1*(t-16)^2*v2 + 1*(t-16)^3*v3 + 1*(t-16)^4*v4 + 1*(t-16)^5*v5 + 1*(t-16)^6*v6 + 1*(t-16)^7*v7 + 1*(t-16)^8*v8 + 1*(t-16)^9*v9 := by
    dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]; ring
  apply sub_nonneg.mp
  rw [id]
  positivity
end KrzyzFive

end

section

namespace KrzyzFive
open Finset
theorem small_budget (t : ℝ) (ht : 0<t) : ((t+3)/4)^4 ≤ Real.exp (t-1) := by
  have h : (t+3)/4 ≤ Real.exp ((t-1)/4) := by linarith only [Real.add_one_le_exp ((t-1)/4)]
  calc _ ≤ Real.exp ((t-1)/4)^4 := pow_le_pow_left₀ (by positivity) h _
       _ = _ := by rw [← Real.exp_nat_mul]; congr 1 <;> norm_num <;> ring

theorem taylor_budget (t : ℝ) (ht : 1 ≤ t) : (t-1)^0/1 + (t-1)^1/1 + (t-1)^2/2 + (t-1)^3/6 + (t-1)^4/24 + (t-1)^5/120 + (t-1)^6/720 + (t-1)^7/5040 + (t-1)^8/40320 + (t-1)^9/362880 ≤ Real.exp (t-1) := by
  have h := Real.sum_le_exp_of_nonneg (sub_nonneg.mpr ht) 10
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem real_bound (t : ℝ) (ht : 0<t) (x : ℕ → ℝ) (hx : Samples x) :
    ∑ k ∈ range 5, (t*(-2*t)^k/(k+1).factorial)*x k ≤ Real.exp (t-1) := by
  have ident : (∑ k ∈ range 5, (t*(-2*t)^k/(k+1).factorial)*x k) = 1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 := by
    norm_num [sum_range_succ, Nat.factorial] <;> ring
  rw [ident]
  by_cases h0 : t ≤ 1
  · exact (region_0 x hx t (by linarith) h0).trans (small_budget t ht)
  by_cases h1 : t ≤ (3/2)
  · exact (region_1 x hx t (by linarith) h1).trans (taylor_budget t (by linarith))
  by_cases h2 : t ≤ 2
  · exact (region_2 x hx t (by linarith) h2).trans (taylor_budget t (by linarith))
  by_cases h3 : t ≤ 4
  · exact (region_3 x hx t (by linarith) h3).trans (taylor_budget t (by linarith))
  by_cases h4 : t ≤ 8
  · exact (region_4 x hx t (by linarith) h4).trans (taylor_budget t (by linarith))
  by_cases h5 : t ≤ 16
  · exact (region_5 x hx t (by linarith) h5).trans (taylor_budget t (by linarith))
  exact (region_6 x hx t (by linarith)).trans (taylor_budget t (by linarith))
end KrzyzFive

end

section

namespace KrzyzFive
open Finset
open scoped ComplexConjugate

private theorem unit_mk (a b : ℝ) (h : a^2+b^2=1) : ‖(⟨a,b⟩ : ℂ)‖=1 := by
  have hs : ‖(⟨a,b⟩ : ℂ)‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [sq] using h
  nlinarith only [hs,norm_nonneg (⟨a,b⟩ : ℂ)]

private theorem sample_real_parts (a : ℕ → ℂ) (c : ℂ) (hc : ‖c‖=1)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖∑ k ∈ range 5, (z-1)^k*a k‖≤1) :
    Samples (fun k => (c*a k).re) := by
  have single (z e : ℂ) (hz : ‖z‖=1) (he : ‖e‖=1) :
      (∑ k ∈ range 5, ((e*(z-1)^k)*(c*a k)).re) ≤ 1 := by
    have id : ∑ k ∈ range 5, (e*(z-1)^k)*(c*a k) =
        (e*c)*(∑ k ∈ range 5, (z-1)^k*a k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [← Complex.re_sum,id]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,he,hc,one_mul,one_mul]
    exact hp z hz
  intro ar ai er ei haz hee
  let z : ℂ := ⟨ar,ai⟩
  let e : ℂ := ⟨er,ei⟩
  have hz : ‖z‖=1 := unit_mk ar ai haz
  have he : ‖e‖=1 := unit_mk er ei hee
  have h1 := single z e hz he
  have h2 := single (conj z) (conj e) (by simpa using hz) (by simpa using he)
  have id : 2*(∑ k ∈ range 5, (e*(z-1)^k).re*(c*a k).re) =
      (∑ k ∈ range 5, ((e*(z-1)^k)*(c*a k)).re) +
      (∑ k ∈ range 5, (((conj e)*(conj z-1)^k)*(c*a k)).re) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hh : (conj e)*(conj z-1)^k = conj (e*(z-1)^k) := by simp
    rw [hh]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  change (∑ k ∈ range 5, (e*(z-1)^k).re*(c*a k).re) ≤ 1
  linarith

theorem functional_of_real (t : ℝ) (_ht : 0<t)
    (real_bound : ∀ x : ℕ → ℝ, Samples x →
      (∑ k ∈ range 5, (t*(-2*t)^k/((k+1).factorial : ℝ))*x k) ≤ Real.exp (t-1)) :
    KrzyzTransfer.FunctionalBound 5 t := by
  intro a hp
  let r (k : ℕ) : ℝ := t*(-2*t)^k/((k+1).factorial : ℝ)
  have cast (k : ℕ) : (r k : ℂ) = (t : ℂ)*(-2*(t : ℂ))^k/((k+1).factorial : ℂ) := by
    dsimp [r]
    push_cast
    ring
  simp_rw [← cast]
  let value := ∑ k ∈ range 5, (r k : ℂ)*a k
  obtain ⟨c,hc,phase⟩ := Complex.exists_norm_eq_mul_self value
  have h := real_bound (fun k => (c*a k).re) (sample_real_parts a c hc hp)
  have eq : ‖value‖ = ∑ k ∈ range 5, r k * (c*a k).re := by
    have hh := congrArg Complex.re phase
    rw [Complex.ofReal_re] at hh
    rw [hh]
    dsimp [value]
    rw [mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change ‖value‖ ≤ _
  rw [eq]
  exact h

end KrzyzFive

end

theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n m hn hm w u hw hu t q hmass hex hs
  have h := KrzyzTransfer.five_from_functionals
    (fun t ht => KrzyzFive.functional_of_real t ht (KrzyzFive.real_bound t ht))
    n m hn hm w u hw hu hmass hex hs
  have eqn (Q : PowerSeries ℂ) (d : ℕ) : KrzyzSeries.truncExp Q d =
      ∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k/k.factorial)*Q^k := by
    induction d with
    | zero => simp [KrzyzSeries.truncExp]
    | succ d ih =>
      rw [KrzyzSeries.truncExp, ih]
      exact (Finset.sum_range_succ (fun k => PowerSeries.C ((-2:ℂ)^k/k.factorial)*Q^k) (d+1)).symm
  rw [eqn] at h
  exact h
