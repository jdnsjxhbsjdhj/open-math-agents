import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

-- Step mo-297054.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1. Credit: @wanghaozong88.
-- Every contributing word has length one or d. The chronological
-- disk polynomial can be evaluated at ±1. Its coefficient weights then
-- give a convex interpolation or a factorial-dominated extrapolation.
-- The estimates hold for arbitrary masses and arbitrary d ≥ 6.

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
    (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ d) :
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
    (d : ℕ) (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ d)
    (z : ℂ) (hz : ‖z‖=1) :
    ‖∑ k ∈ range d, ((z-1)^k/(t : ℂ)^(k+1)) * coeff n ((moments q)^(k+1))‖ ≤ 1 := by
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2
    (fun i => (Real.sqrt (w i) : ℂ)*u i^j)
  have ip (i j : ℕ) (h : i ≤ j) : inner ℂ (v i) (v j) = q (j-i) :=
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
    (t : ℝ) (q : ℕ → ℂ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1)
    (ht : 0<t) (hm : ∑ i, w i=t) (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j)
    (d : ℕ) (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ d)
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
    (w : Fin m → ℝ) (u : Fin m → ℂ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1) :
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum=n ∧ (∀ k ∈ l, 0<k ∧ q k ≠ 0) ∧ l.length=5) →
    (∀ l : List ℕ, l.sum=n → (∀ k ∈ l, 0<k ∧ q k ≠ 0) → l.length ≤ 5) →
    Real.exp (-t)*‖coeff n (truncExp (moments q) 5)‖ ≤ 2/Real.exp 1 := by
  intro t q hmass _ hs
  have ht : 0<t := by
    have hnn : 0 ≤ t := sum_nonneg (fun i _ => hw i)
    by_contra! hh
    rw [le_antisymm hh hnn,zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  exact coefficient_bound_of_functional w u t q hw hu ht rfl (fun _ => rfl) 5
    (by omega) hs (bound t ht)

end KrzyzTransfer

end

section

namespace KrzyzTwoLengths
open Finset PowerSeries KrzyzSeries KrzyzTransfer
noncomputable section

private theorem power_peak (d : ℕ) (hd : 0<d) (t : ℝ) (ht : 0 ≤ t) :
    t^d ≤ (d:ℝ)^d * Real.exp (t-d) := by
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have h : t/d ≤ Real.exp (t/d-1) := by linarith only [Real.add_one_le_exp (t/d-1)]
  have hp := pow_le_pow_left₀ (div_nonneg ht dp.le) h d
  rw [div_pow,← Real.exp_nat_mul,show (d:ℝ)*(t/d-1)=t-d by field_simp] at hp
  simpa [mul_comm] using (div_le_iff₀ (pow_pos dp d)).mp hp

private theorem factorial_peak (d : ℕ) (hd : 5 ≤ d) :
    2*(d:ℝ)^d ≤ (d.factorial:ℝ)*Real.exp (d-1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 9
    norm_num [sum_range_succ,Nat.factorial] at h ⊢
    linarith
  | succ d hd ih =>
    have hp := power_peak d (by omega) ((d:ℝ)+1) (by positivity)
    rw [show (d:ℝ)+1-d=1 by ring] at hp
    have hf := mul_le_mul_of_nonneg_right ih (Real.exp_pos 1).le
    simp only [mul_assoc] at hf
    rw [← Real.exp_add,show (d:ℝ)-1+1=d by ring] at hf
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,add_sub_cancel_right]
    calc 2*(((d:ℝ)+1)^d*((d:ℝ)+1)) ≤ (2*((d:ℝ)^d*Real.exp 1))*((d:ℝ)+1) := by
           nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (d:ℝ)+1 by positivity)]
         _ ≤ _ := by
           nlinarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem factorial_budget (d : ℕ) (hd : 5 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    2*t^d / d.factorial ≤ Real.exp (t-1) := by
  have hf : (0:ℝ)<d.factorial := by positivity
  have hp := power_peak d (by omega) t ht
  have h := mul_le_mul_of_nonneg_right (factorial_peak d hd) (Real.exp_pos (t-d)).le
  simp only [mul_assoc] at h
  rw [← Real.exp_add,show (d:ℝ)-1+(t-d)=t-1 by ring] at h
  apply (div_le_iff₀ hf).2
  linarith only [hp,h]

/-- Sampling at 1 and −1 suffices when the centered disk polynomial has
only its constant and its degree-d terms. -/
theorem two_samples (d : ℕ) (hd : 4 ≤ d) (t : ℝ) (ht : 0<t) (A B : ℂ)
    (h₀ : ‖A‖ ≤ 1) (h₁ : ‖A+(-2:ℂ)^d*B‖ ≤ 1) :
    ‖(t:ℂ)*A + ((t:ℂ)*(-2*(t:ℂ))^d/((d+1).factorial:ℂ))*B‖ ≤ Real.exp (t-1) := by
  let r := t^d/(d+1).factorial
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have id : (t:ℂ)*A + ((t:ℂ)*(-2*(t:ℂ))^d/((d+1).factorial:ℂ))*B =
      (t:ℂ)*(((1-r:ℝ):ℂ)*A + (r:ℂ)*(A+(-2:ℂ)^d*B)) := by
    simp only [r,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_one,mul_pow]
    ring
  rw [id,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hn := norm_add_le (((1-r:ℝ):ℂ)*A) ((r:ℂ)*(A+(-2:ℂ)^d*B))
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hr] at hn
  have h := hn.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg (1-r)))
    (mul_le_mul_of_nonneg_left h₁ hr))
  by_cases hsmall : r ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr hsmall)] at h
    have hh := mul_le_mul_of_nonneg_left h ht.le
    linarith only [hh,Real.add_one_le_exp (t-1)]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hsmall))] at h
    have hh := mul_le_mul_of_nonneg_left h ht.le
    have hb := factorial_budget (d+1) (by omega) t ht.le
    have heq : 2*t^(d+1)/(d+1).factorial = 2*t*r := by rw [pow_succ]; dsimp [r]; ring
    rw [heq] at hb
    linarith only [hh,hb,ht]

/-- A nonzero power-series coefficient is witnessed by an active
 composition of the specified length. -/
theorem power_witness (q : ℕ → ℂ) (k n : ℕ) (h : coeff n ((moments q)^k) ≠ 0) :
    ∃ l : List ℕ, l.sum=n ∧ l.length=k ∧ ∀ j ∈ l, 0<j ∧ q j ≠ 0 := by
  induction k generalizing n with
  | zero =>
    have hn : n=0 := by by_contra hn; simp [coeff_one,hn] at h
    exact ⟨[],by simp [hn],by simp,by simp⟩
  | succ k ih =>
    rw [pow_succ,coeff_product] at h
    obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
    have hle := mem_range.mp hi
    rw [moments,coeff_mk] at hb
    have hn : n-i ≠ 0 := by intro hz; simp [hz] at hb
    rw [if_neg hn] at hb
    obtain ⟨l,hs,hl,ha⟩ := ih i ha
    refine ⟨(n-i)::l,by simp [hs,Nat.sub_add_cancel (by omega : i ≤ n)],
      by simp [hl],?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨by omega,hb⟩
    · exact ha _ hj

theorem atomic_two_lengths {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ)
    (t : ℝ) (q : ℕ → ℂ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1)
    (ht : 0<t) (hm : ∑ i, w i=t) (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j)
    (d : ℕ) (hd : 4 ≤ d) (hn : 0<n)
    (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) →
      l.length=1 ∨ l.length=d+1) :
    Real.exp (-t)*‖coeff n (truncExp (moments q) (d+1))‖ ≤ 2/Real.exp 1 := by
  let a (k : ℕ) := coeff n ((moments q)^(k+1))/(t:ℂ)^(k+1)
  have two (f : ℕ → ℂ) : ∑ k ∈ range (d+1), f k*a k = f 0*a 0 + f d*a d := by
    rw [sum_range_succ]
    congr 1
    apply sum_eq_single 0
    · intro b hb hb₀
      have hb' := mem_range.mp hb
      have he : coeff n ((moments q)^(b+1)) = 0 := by
        by_contra h
        obtain ⟨l,hl,hlen,hmem⟩ := power_witness q (b+1) n h
        have := hs l hl hmem
        omega
      simp [a,he]
    · simp [show 0<d by omega]
  have circle (z : ℂ) (hz : ‖z‖=1) : ‖a 0+(z-1)^d*a d‖ ≤ 1 := by
    have hc := circle_bound w u t q hw hu ht hm hq (d+1) hn (fun l hl hq => by
      have := hs l hl hq; omega) z hz
    have he : (∑ k ∈ range (d+1), ((z-1)^k/(t:ℂ)^(k+1))*coeff n ((moments q)^(k+1))) =
        ∑ k ∈ range (d+1), (z-1)^k*a k := by
      apply sum_congr rfl
      intro k _
      dsimp [a]; ring
    simpa [he,two (fun k => (z-1)^k)] using hc
  have hc₀ : ‖a 0‖ ≤ 1 := by simpa [zero_pow (by omega : d ≠ 0)] using circle 1 (by simp)
  have hc₁ : ‖a 0+(-2:ℂ)^d*a d‖ ≤ 1 := by
    simpa [show (-1:ℂ)-1=-2 by norm_num] using circle (-1) (by simp)
  have hh := two_samples d hd t ht (a 0) (a d) hc₀ hc₁
  let f (k : ℕ) := (t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ)
  have hf : f 0=(t:ℂ) := by simp [f]
  have he : coeff n (truncExp (moments q) (d+1)) = (-2:ℂ)*(f 0*a 0+f d*a d) := by
    rw [← two f,coeff_trunc_as_sum q _ n hn,mul_sum]
    apply sum_congr rfl
    intro k _
    have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [f,a,weight,mul_pow,pow_succ]
    field_simp
  rw [he,hf,norm_mul]
  norm_num only [norm_neg,Complex.norm_ofNat]
  calc _ ≤ Real.exp (-t)*(2*Real.exp (t-1)) := by
         exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (Real.exp_pos _).le
       _ = _ := by
         rw [mul_left_comm,← Real.exp_add,show -t+(t-1) = -1 by ring,Real.exp_neg,div_eq_mul_inv]


end
end KrzyzTwoLengths

end

private theorem as_sum (Q : PowerSeries ℂ) (d : ℕ) : KrzyzSeries.truncExp Q d =
    ∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k/k.factorial)*Q^k := by
  induction d with
  | zero => simp [KrzyzSeries.truncExp]
  | succ d ih =>
    rw [KrzyzSeries.truncExp,ih]
    exact (Finset.sum_range_succ (fun k => PowerSeries.C ((-2:ℂ)^k/k.factorial)*Q^k) (d+1)).symm

theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n m hn _ w u hw hu t q Q hmass d hd _ hs
  have ht : 0<t := by
    have hnn : 0 ≤ t := Finset.sum_nonneg (fun i _ => hw i)
    by_contra! hh
    rw [le_antisymm hh hnn,zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := KrzyzTwoLengths.atomic_two_lengths w u t q hw hu ht rfl (fun _=>rfl)
    k (by omega) (by omega : 0<n) hs
  simpa only [as_sum,KrzyzSeries.moments] using h
