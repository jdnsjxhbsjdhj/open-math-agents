import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1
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

-- Step mo-297054.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2. Credit: @wanghaozong88.
-- For each rational center X choose a finite Taylor lower bound C for exp(X-1).
-- The budget C*(1+(t-X)/6)^6 fits the six-term coefficient degree.
-- The circle atoms, polynomial identities and control inequalities are checked by Lean.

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

namespace KrzyzSix
open Finset

def Samples (x : ℕ → ℝ) : Prop :=
  ∀ ar ai er ei : ℝ, ar^2+ai^2 = 1 → er^2+ei^2 = 1 →
    ∑ k ∈ range 6, ((⟨er,ei⟩ : ℂ)*((⟨ar,ai⟩ : ℂ)-1)^k).re*x k ≤ 1

end KrzyzSix

end

section

namespace KrzyzSix
open Finset
open scoped ComplexConjugate

private theorem unit_mk (a b : ℝ) (h : a^2+b^2=1) : ‖(⟨a,b⟩ : ℂ)‖=1 := by
  have hs : ‖(⟨a,b⟩ : ℂ)‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [sq] using h
  nlinarith only [hs,norm_nonneg (⟨a,b⟩ : ℂ)]

private theorem sample_real_parts (a : ℕ → ℂ) (c : ℂ) (hc : ‖c‖=1)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖∑ k ∈ range 6, (z-1)^k*a k‖ ≤ 1) :
    Samples (fun k => (c*a k).re) := by
  have single (z e : ℂ) (hz : ‖z‖=1) (he : ‖e‖=1) :
      (∑ k ∈ range 6, ((e*(z-1)^k)*(c*a k)).re) ≤ 1 := by
    have id : ∑ k ∈ range 6, (e*(z-1)^k)*(c*a k) =
        (e*c)*(∑ k ∈ range 6, (z-1)^k*a k) := by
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
  have id : 2*(∑ k ∈ range 6, (e*(z-1)^k).re*(c*a k).re) =
      (∑ k ∈ range 6, ((e*(z-1)^k)*(c*a k)).re) +
      (∑ k ∈ range 6, (((conj e)*(conj z-1)^k)*(c*a k)).re) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hh : (conj e)*(conj z-1)^k = conj (e*(z-1)^k) := by simp
    rw [hh]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  change (∑ k ∈ range 6, (e*(z-1)^k).re*(c*a k).re) ≤ 1
  linarith

noncomputable def functionalValue (t : ℝ) (a : ℕ → ℂ) : ℂ :=
  ∑ k ∈ range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k

theorem aligned_value_of_real (t : ℝ) (a : ℕ → ℂ)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖∑ k ∈ range 6, (z-1)^k*a k‖ ≤ 1)
    (real_bound : ∀ c : ℂ, ‖c‖=1 → (‖functionalValue t a‖:ℂ)=c*functionalValue t a →
      Samples (fun k => (c*a k).re) →
      (∑ k ∈ range 6, (t*(-2*t)^k/((k+1).factorial : ℝ))*(c*a k).re) ≤ Real.exp (t-1)) :
    ‖∑ k ∈ range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k‖ ≤ Real.exp (t-1) := by
  let r (k : ℕ) : ℝ := t*(-2*t)^k/((k+1).factorial : ℝ)
  have cast (k : ℕ) : (r k : ℂ) = (t : ℂ)*(-2*(t : ℂ))^k/((k+1).factorial : ℂ) := by
    dsimp [r]
    push_cast
    ring
  simp_rw [← cast]
  let value := ∑ k ∈ range 6, (r k : ℂ)*a k
  obtain ⟨c,hc,phase⟩ := Complex.exists_norm_eq_mul_self value
  have hv : functionalValue t a=value := by simp only [functionalValue,value,cast]
  have h := real_bound c hc (by simpa only [hv] using phase) (sample_real_parts a c hc hp)
  have eq : ‖value‖ = ∑ k ∈ range 6, r k * (c*a k).re := by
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

theorem value_of_real (t : ℝ) (a : ℕ → ℂ)
    (hp : ∀ z : ℂ, ‖z‖=1 → ‖∑ k ∈ range 6, (z-1)^k*a k‖ ≤ 1)
    (real_bound : ∀ c : ℂ, ‖c‖=1 → Samples (fun k => (c*a k).re) →
      (∑ k ∈ range 6, (t*(-2*t)^k/((k+1).factorial : ℝ))*(c*a k).re) ≤ Real.exp (t-1)) :
    ‖∑ k ∈ range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k‖ ≤ Real.exp (t-1) :=
  aligned_value_of_real t a hp (fun c hc _ => real_bound c hc)

theorem functional_of_real (t : ℝ) (_ht : 0<t)
    (real_bound : ∀ x : ℕ → ℝ, Samples x →
      (∑ k ∈ range 6, (t*(-2*t)^k/((k+1).factorial : ℝ))*x k) ≤ Real.exp (t-1)) :
    KrzyzTransfer.FunctionalBound 6 t :=
  fun a hp => value_of_real t a hp (fun _ _ hs => real_bound _ hs)

end KrzyzSix

end

section

namespace KrzyzSixLite
theorem centered_budget (t X C : ℝ) (_hC : 0 ≤ C) (hCX : C ≤ Real.exp (X-1))
    (ht : 0 ≤ (t-X+6)/6) : C*((t-X+6)/6)^6 ≤ Real.exp (t-1) := by
  have h : (t-X+6)/6 ≤ Real.exp ((t-X)/6) := by
    linarith only [Real.add_one_le_exp ((t-X)/6)]
  calc _ ≤ Real.exp (X-1)*Real.exp ((t-X)/6)^6 :=
         mul_le_mul hCX (pow_le_pow_left₀ ht h _) (pow_nonneg ht _) (Real.exp_pos _).le
       _ = _ := by
         rw [← Real.exp_nat_mul,← Real.exp_add]
         congr 1
         norm_num
         ring
end KrzyzSixLite

end

section

namespace KrzyzSixLite
open Finset

theorem center_0 : (1:ℝ) ≤ Real.exp (1-1) := by
  norm_num

theorem center_1 : ((373649/200000):ℝ) ≤ Real.exp ((13/8)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (13/8)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_2 : ((19191/8000):ℝ) ≤ Real.exp ((15/8)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (15/8)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_3 : ((4481689/1000000):ℝ) ≤ Real.exp ((5/2)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (5/2)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_4 : ((190351/15625):ℝ) ≤ Real.exp ((7/2)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (7/2)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_5 : ((10916641/200000):ℝ) ≤ Real.exp (5-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_6 : ((99966883/250000):ℝ) ≤ Real.exp (7-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_7 : ((2790781223/1000000):ℝ) ≤ Real.exp (9-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_8 : ((17435191651/1000000):ℝ) ≤ Real.exp (11-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 11-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_9 : ((10308780227/250000):ℝ) ≤ Real.exp (12-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 12-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_10 : ((34993004689/40000):ℝ) ≤ Real.exp (16-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 16-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_11 : ((44445533668143/500000):ℝ) ≤ Real.exp (24-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 24-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_12 : ((1081257/1000000):ℝ) ≤ Real.exp ((69/64)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (69/64)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_13 : ((1147401/1000000):ℝ) ≤ Real.exp ((91/80)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (91/80)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_14 : ((76639/50000):ℝ) ≤ Real.exp ((137/96)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (137/96)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_15 : ((319599/200000):ℝ) ≤ Real.exp ((47/32)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (47/32)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_16 : ((1327547/1000000):ℝ) ≤ Real.exp ((77/60)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (77/60)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_17 : ((124193/100000):ℝ) ≤ Real.exp ((73/60)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (73/60)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem center_18 : ((1419067/1000000):ℝ) ≤ Real.exp ((27/20)-1) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ (27/20)-1) 13
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith only [h]

end KrzyzSixLite

end

section

namespace KrzyzSixLite
open Finset KrzyzSix

theorem sample_0 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-2)*x 1 + 4*x 2 + (-8)*x 3 + 16*x 4 + (-32)*x 5 ≤ 1 := by
  have h := hx (-1) 0 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_8 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(2575/1313))*x 1 + (64400/17069)*x 2 + (-(1546250/221897))*x 3 + (35452500/2884661)*x 4 + (-(767562500/37500593))*x 5 ≤ 1 := by
  have h := hx (-(12/13)) (5/13) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_11 (x : ℕ → ℝ) (hx : Samples x) :
    (19/181)*x 0 + (-(200/181))*x 1 + (400/181)*x 2 + (-(80000/32761))*x 3 + (3040000/5929741)*x 4 + (4576000000/1073283121)*x 5 ≤ 1 := by
  have h := hx (-(19/181)) (180/181) (19/181) (180/181) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_18 (x : ℕ → ℝ) (hx : Samples x) :
    (-(12/13))*x 0 + (500/377)*x 1 + (-(15200/10933))*x 2 + (70000/317057)*x 3 + (37080000/9194653)*x 4 + (-(3911000000/266644937))*x 5 ≤ 1 := by
  have h := hx (-(21/29)) (20/29) (-(12/13)) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_31 (x : ℕ → ℝ) (hx : Samples x) :
    (143/145)*x 0 + (-(12663/7685))*x 1 + (823608/407305)*x 2 + (-(24699978/21587165))*x 3 + (-(3070101852/1144119745))*x 4 + (709430511132/60638346485)*x 5 ≤ 1 := by
  have h := hx (-(28/53)) (45/53) (143/145) (24/145) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_33 (x : ℕ → ℝ) (hx : Samples x) :
    (-(19/181))*x 0 + (872/905)*x 1 + (-(12432/4525))*x 2 + (129152/22625)*x 3 + (-(1071872/113125))*x 4 + (6817792/565625)*x 5 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(19/181)) (-(180/181)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_38 (x : ℕ → ℝ) (hx : Samples x) :
    (-(8/17))*x 0 + (4/85)*x 1 + (576/425)*x 2 + (-(9536/2125))*x 3 + (106496/10625)*x 4 + (-(941056/53125))*x 5 ≤ 1 := by
  have h := hx (-(3/5)) (4/5) (-(8/17)) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_45 (x : ℕ → ℝ) (hx : Samples x) :
    (-(3/5))*x 0 + (8/149)*x 1 + (32560/22201)*x 2 + (-(13500800/3307949))*x 3 + (3459744000/492884401)*x 4 + (-(579249920000/73439775749))*x 5 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) (-(3/5)) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_47 (x : ℕ → ℝ) (hx : Samples x) :
    (-(9/41))*x 0 + (-(3800/6109))*x 1 + (2056400/910241)*x 2 + (-(596080000/135625909))*x 3 + (115870560000/20208260441)*x 4 + (-(10821856000000/3011030805709))*x 5 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) (-(9/41)) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_49 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(200/149))*x 1 + (20400/22201)*x 2 + (3760000/3307949)*x 3 + (-(2719840000/492884401))*x 4 + (863840000000/73439775749)*x 5 ≤ 1 := by
  have h := hx (-(51/149)) (140/149) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_57 (x : ℕ → ℝ) (hx : Samples x) :
    (1295/1297)*x 0 + (-(3475872/2367025))*x 1 + (5767184448/4319820625)*x 2 + (2987445639168/7883672640625)*x 3 + (-(70049096819085312/14387702569140625))*x 4 + (334870892207097643008/26257557188681640625)*x 5 ≤ 1 := by
  have h := hx (-(767/1825)) (1656/1825) (1295/1297) (72/1297) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_69 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(825/697))*x 1 + (33600/11849)*x 2 + (-(978750/201433))*x 3 + (20377500/3424361)*x 4 + (-(186937500/58214137))*x 5 ≤ 1 := by
  have h := hx (-(8/17)) (15/17) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_82 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(200/109))*x 1 + (36400/11881)*x 2 + (-(5840000/1295029))*x 3 + (748960000/141158161)*x 4 + (-(44960000000/15386239549))*x 5 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_88 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(21000/11009))*x 1 + (4083600/1199981)*x 2 + (-(717840000/130797929))*x 3 + (109091040000/14256974261)*x 4 + (-(12338592000000/1554010194449))*x 5 ≤ 1 := by
  have h := hx (-(91/109)) (60/109) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_90 (x : ℕ → ℝ) (hx : Samples x) :
    (1295/1297)*x 0 + (-(385056/250321))*x 1 + (77829696/48311953)*x 2 + (-(2023999488/9324206929))*x 3 + (-(7486347939840/1799571937297))*x 4 + (4537140388429824/347317383898321)*x 5 ≤ 1 := by
  have h := hx (-(95/193)) (168/193) (1295/1297) (72/1297) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_91 (x : ℕ → ℝ) (hx : Samples x) :
    (143/145)*x 0 + (-(45216/27985))*x 1 + (10147392/5401105)*x 2 + (-(818325504/1042413265))*x 3 + (-(656709783552/201185760145))*x 4 + (469236444954624/38828851707985)*x 5 ≤ 1 := by
  have h := hx (-(95/193)) (168/193) (143/145) (24/145) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_106 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 ≤ 1 := by
  have h := hx 1 0 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_110 (x : ℕ → ℝ) (hx : Samples x) :
    (-(9/41))*x 0 + (-(5742/7421))*x 1 + (2388204/1343201)*x 2 + (-(437044248/243119381))*x 3 + (1548500976/44004607961)*x 4 + (25128308563488/7964834040941)*x 5 ≤ 1 := by
  have h := hx (19/181) (180/181) (-(9/41)) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_113 (x : ℕ → ℝ) (hx : Samples x) :
    (12/13)*x 0 + (-(2844/2353))*x 1 + (217728/425893)*x 2 + (96239664/77086633)*x 3 + (-(43950091968/13952680573))*x 4 + (8595950942016/2525435183713)*x 5 ≤ 1 := by
  have h := hx (19/181) (180/181) (12/13) (5/13) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_120 (x : ℕ → ℝ) (hx : Samples x) :
    (8/17)*x 0 + (-(3996/3077))*x 1 + (825552/556937)*x 2 + (-(33137424/100805597))*x 3 + (-(37677146112/18245813057))*x 4 + (14150706433344/3302492163317)*x 5 ≤ 1 := by
  have h := hx (19/181) (180/181) (8/17) (15/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_121 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (-(8658/7421))*x 1 + (2277396/1343201)*x 2 + (-(230136552/243119381))*x 3 + (-(58991368176/44004607961))*x 4 + (32609331244512/7964834040941)*x 5 ≤ 1 := by
  have h := hx (19/181) (180/181) (9/41) (40/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_127 (x : ℕ → ℝ) (hx : Samples x) :
    (1295/1297)*x 0 + (-(341902/577165))*x 1 + (-(113436532/256838425))*x 2 + (128542134248/114293099125)*x 3 + (-(37782432713872/50860429110625))*x 4 + (-(9398707440820192/22632890954228125))*x 5 ≤ 1 := by
  have h := hx (203/445) (396/445) (1295/1297) (72/1297) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_128 (x : ℕ → ℝ) (hx : Samples x) :
    (143/145)*x 0 + (-(8822/12905))*x 1 + (-(378004/1148545))*x 2 + (562970408/511102525)*x 3 + (-(191063175952/227440623625))*x 4 + (-(28777989314272/101211077513125))*x 5 ≤ 1 := by
  have h := hx (203/445) (396/445) (143/145) (24/145) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_132 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(8/29))*x 1 + (-(336/841))*x 2 + (9088/24389)*x 3 + (10496/707281)*x 4 + (-(4384768/20511149))*x 5 ≤ 1 := by
  have h := hx (21/29) (20/29) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_146 (x : ℕ → ℝ) (hx : Samples x) :
    (9/41)*x 0 + (142/205)*x 1 + (-(748/1025))*x 2 + (152/5125)*x 3 + (14352/25625)*x 4 + (-(60448/128125))*x 5 ≤ 1 := by
  have h := hx (3/5) (4/5) (9/41) (-(40/41)) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_151 (x : ℕ → ℝ) (hx : Samples x) :
    (299/349)*x 0 + (-(4552/4537))*x 1 + (10640/58981)*x 2 + (776576/766753)*x 3 + (-(14638336/9967789))*x 4 + (72685568/129581257)*x 5 ≤ 1 := by
  have h := hx (5/13) (12/13) (299/349) (180/349) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_154 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(98/149))*x 1 + (-(9996/22201))*x 2 + (4821208/3307949)*x 3 + (-(653033584/492884401))*x 4 + (-(12803975968/73439775749))*x 5 ≤ 1 := by
  have h := hx (51/149) (140/149) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_161 (x : ℕ → ℝ) (hx : Samples x) :
    (99/101)*x 0 + (-(12502/15049))*x 1 + (-(440804/2242301))*x 2 + (451505992/334102849)*x 3 + (-(75621934416/49781324501))*x 4 + (1636118155168/7417417350649)*x 5 ≤ 1 := by
  have h := hx (51/149) (140/149) (99/101) (20/101) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_163 (x : ℕ → ℝ) (hx : Samples x) :
    (15/17)*x 0 + (-(29118/31025))*x 1 + (3688188/56620625)*x 2 + (104640774792/103332640625)*x 3 + (-(235662555059472/188582069140625))*x 4 + (94570686491576352/344162276181640625)*x 5 ≤ 1 := by
  have h := hx (767/1825) (1656/1825) (15/17) (8/17) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_169 (x : ℕ → ℝ) (hx : Samples x) :
    (3/5)*x 0 + (-(87/85))*x 1 + (648/1445)*x 2 + (14958/24565)*x 3 + (-(467532/417605))*x 4 + (3838428/7099285)*x 5 ≤ 1 := by
  have h := hx (8/17) (15/17) (3/5) (4/5) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_170 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (-(1719/1853))*x 1 + (3096/31501)*x 2 + (470286/535517)*x 3 + (-(9412524/9103789))*x 4 + (25517916/154764413)*x 5 ≤ 1 := by
  have h := hx (8/17) (15/17) (91/109) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_177 (x : ℕ → ℝ) (hx : Samples x) :
    (51/149)*x 0 + (-(7232/6109))*x 1 + (329024/250469)*x 2 + (-(2080768/10269229))*x 3 + (-(730189824/421038389))*x 4 + (52192083968/17262573949)*x 5 ≤ 1 := by
  have h := hx (9/41) (40/41) (51/149) (140/149) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_180 (x : ℕ → ℝ) (hx : Samples x) :
    (91/109)*x 0 + (-(5312/4469))*x 1 + (101184/183229)*x 2 + (7462912/7512389)*x 3 + (-(743133184/308007949))*x 4 + (27977842688/12628325909)*x 5 ≤ 1 := by
  have h := hx (9/41) (40/41) (91/109) (60/109) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_185 (x : ℕ → ℝ) (hx : Samples x) :
    1*x 0 + (-(98/193))*x 1 + (-(18620/37249))*x 2 + (7356664/7189057)*x 3 + (-(737548784/1387488001))*x 4 + (-(133728324128/267785184193))*x 5 ≤ 1 := by
  have h := hx (95/193) (168/193) 1 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_188 (x : ℕ → ℝ) (hx : Samples x) :
    (323/325)*x 0 + (-(37702/62725))*x 1 + (-(4828852/12105925))*x 2 + (2372646248/2336443525)*x 3 + (-(282372851152/450933600325))*x 4 + (-(34407383443552/87030184862725))*x 5 ≤ 1 := by
  have h := hx (95/193) (168/193) (323/325) (36/325) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

theorem sample_189 (x : ℕ → ℝ) (hx : Samples x) :
    (40/41)*x 0 + (-(5432/7913))*x 1 + (-(448448/1527209))*x 2 + (293377504/294751337)*x 3 + (-(40538099840/56887008041))*x 4 + (-(3152416652672/10979192551913))*x 5 ≤ 1 := by
  have h := hx (95/193) (168/193) (40/41) (9/41) (by norm_num) (by norm_num)
  norm_num [sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
  linarith only [h]

end KrzyzSixLite

end

section

namespace KrzyzSixLite
open Finset KrzyzSix

set_option maxHeartbeats 8000000 in
theorem region_0 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 0 ≤ t) (hhi : t ≤ 1) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 1 1 (by norm_num) center_0 (by linarith))
  have ha : 0 ≤ t-0 := by linarith
  have hb : 0 ≤ 1-t := by linarith
  let v0 : ℝ := (15625/46656)-(0)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; norm_num
  let v1 : ℝ := (3125/7776)-((1/6)*x 0)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_106 x hx]
  let v2 : ℝ := (625/1296)-((1/3)*x 0 + (-(1/15))*x 1)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_33 x hx, sample_49 x hx, sample_106 x hx, sample_132 x hx, sample_146 x hx]
  let v3 : ℝ := (125/216)-((1/2)*x 0 + (-(1/5))*x 1 + (1/30)*x 2)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_33 x hx, sample_49 x hx, sample_106 x hx, sample_132 x hx, sample_146 x hx]
  let v4 : ℝ := (25/36)-((2/3)*x 0 + (-(2/5))*x 1 + (2/15)*x 2 + (-(1/45))*x 3)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_106 x hx, sample_132 x hx, sample_154 x hx]
  let v5 : ℝ := (5/6)-((5/6)*x 0 + (-(2/3))*x 1 + (1/3)*x 2 + (-(1/9))*x 3 + (1/45)*x 4)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_106 x hx, sample_132 x hx, sample_154 x hx]
  let v6 : ℝ := 1-(1*x 0 + (-1)*x 1 + (2/3)*x 2 + (-(1/3))*x 3 + (2/15)*x 4 + (-(2/45))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_132 x hx, sample_154 x hx, sample_185 x hx]
  have ident : (1*((t-1+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 1*(t-0)^0*(1-t)^6*v0 + 6*(t-0)^1*(1-t)^5*v1 + 15*(t-0)^2*(1-t)^4*v2 + 20*(t-0)^3*(1-t)^3*v3 + 15*(t-0)^4*(1-t)^2*v4 + 6*(t-0)^5*(1-t)^1*v5 + 1*(t-0)^6*(1-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_1 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 1 ≤ t) (hhi : t ≤ (33/32)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 1 1 (by norm_num) center_0 (by linarith))
  have ha : 0 ≤ t-1 := by linarith
  have hb : 0 ≤ (33/32)-t := by linarith
  let v0 : ℝ := 1-(1*x 0 + (-1)*x 1 + (2/3)*x 2 + (-(1/3))*x 3 + (2/15)*x 4 + (-(2/45))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_132 x hx, sample_154 x hx, sample_185 x hx]
  let v1 : ℝ := (193/192)-((193/192)*x 0 + (-(97/96))*x 1 + (65/96)*x 2 + (-(49/144))*x 3 + (197/1440)*x 4 + (-(11/240))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_132 x hx, sample_154 x hx, sample_185 x hx]
  let v2 : ℝ := (37249/36864)-((97/96)*x 0 + (-(5227/5120))*x 1 + (5281/7680)*x 2 + (-(8003/23040))*x 3 + (539/3840)*x 4 + (-(121/2560))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_132 x hx, sample_185 x hx]
  let v3 : ℝ := (7189057/7077888)-((65/64)*x 0 + (-(5281/5120))*x 1 + (137293/196608)*x 2 + (-(58091/163840))*x 3 + (4719/32768)*x 4 + (-(3993/81920))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_132 x hx, sample_185 x hx]
  let v4 : ℝ := (1387488001/1358954496)-((49/48)*x 0 + (-(8003/7680))*x 1 + (58091/81920)*x 2 + (-(1897401/5242880))*x 3 + (387321/2621440)*x 4 + (-(131769/2621440))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_132 x hx, sample_185 x hx]
  let v5 : ℝ := (267785184193/260919263232)-((197/192)*x 0 + (-(539/512))*x 1 + (23595/32768)*x 2 + (-(387321/1048576))*x 3 + (25431417/167772160)*x 4 + (-(4348377/83886080))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_132 x hx, sample_185 x hx]
  let v6 : ℝ := (51682540549249/50096498540544)-((33/32)*x 0 + (-(1089/1024))*x 1 + (11979/16384)*x 2 + (-(395307/1048576))*x 3 + (13045131/83886080)*x 4 + (-(143496441/2684354560))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_154 x hx, sample_185 x hx]
  have ident : (1*((t-1+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 1073741824*(t-1)^0*((33/32)-t)^6*v0 + 6442450944*(t-1)^1*((33/32)-t)^5*v1 + 16106127360*(t-1)^2*((33/32)-t)^4*v2 + 21474836480*(t-1)^3*((33/32)-t)^3*v3 + 16106127360*(t-1)^4*((33/32)-t)^2*v4 + 6442450944*(t-1)^5*((33/32)-t)^1*v5 + 1073741824*(t-1)^6*((33/32)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_2 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (3/2) ≤ t) (hhi : t ≤ (7/4)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (13/8) (373649/200000) (by norm_num) center_1 (by linarith))
  have ha : 0 ≤ t-(3/2) := by linarith
  have hb : 0 ≤ (7/4)-t := by linarith
  let v0 : ℝ := (4027643028465521/2446118092800000)-((3/2)*x 0 + (-(9/4))*x 1 + (9/4)*x 2 + (-(27/16))*x 3 + (81/80)*x 4 + (-(81/160))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_169 x hx, sample_170 x hx]
  let v1 : ℝ := (4199032093506607/2446118092800000)-((37/24)*x 0 + (-(19/8))*x 1 + (39/16)*x 2 + (-(15/8))*x 3 + (369/320)*x 4 + (-(189/320))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_151 x hx, sample_169 x hx, sample_180 x hx]
  let v2 : ℝ := (4377714310251569/2446118092800000)-((19/12)*x 0 + (-(601/240))*x 1 + (211/80)*x 2 + (-(333/160))*x 3 + (21/16)*x 4 + (-(441/640))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_151 x hx, sample_169 x hx, sample_180 x hx]
  let v3 : ℝ := (4564000025581423/2446118092800000)-((13/8)*x 0 + (-(211/80))*x 1 + (5473/1920)*x 2 + (-(1477/640))*x 3 + (1911/1280)*x 4 + (-(1029/1280))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_151 x hx, sample_169 x hx, sample_180 x hx]
  let v4 : ℝ := (4758212792627441/2446118092800000)-((5/3)*x 0 + (-(111/40))*x 1 + (1477/480)*x 2 + (-(29449/11520))*x 3 + (6517/3840)*x 4 + (-(2401/2560))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_151 x hx, sample_169 x hx, sample_180 x hx]
  let v5 : ℝ := (4960689932739247/2446118092800000)-((41/24)*x 0 + (-(35/12))*x 1 + (637/192)*x 2 + (-(6517/2304))*x 3 + (88837/46080)*x 4 + (-(16807/15360))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  let v6 : ℝ := (5171783121366449/2446118092800000)-((7/4)*x 0 + (-(49/16))*x 1 + (343/96)*x 2 + (-(2401/768))*x 3 + (16807/7680)*x 4 + (-(117649/92160))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  have ident : ((373649/200000)*((t-(13/8)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 4096*(t-(3/2))^0*((7/4)-t)^6*v0 + 24576*(t-(3/2))^1*((7/4)-t)^5*v1 + 61440*(t-(3/2))^2*((7/4)-t)^4*v2 + 81920*(t-(3/2))^3*((7/4)-t)^3*v3 + 61440*(t-(3/2))^4*((7/4)-t)^2*v4 + 24576*(t-(3/2))^5*((7/4)-t)^1*v5 + 4096*(t-(3/2))^6*((7/4)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_3 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (7/4) ≤ t) (hhi : t ≤ 2) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (15/8) (19191/8000) (by norm_num) center_2 (by linarith))
  have ha : 0 ≤ t-(7/4) := by linarith
  have hb : 0 ≤ 2-t := by linarith
  let v0 : ℝ := (68954640459613/32614907904000)-((7/4)*x 0 + (-(49/16))*x 1 + (343/96)*x 2 + (-(2401/768))*x 3 + (16807/7680)*x 4 + (-(117649/92160))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  let v1 : ℝ := (71888880479171/32614907904000)-((43/24)*x 0 + (-(77/24))*x 1 + (245/64)*x 2 + (-(7889/2304))*x 3 + (112847/46080)*x 4 + (-(16807/11520))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  let v2 : ℝ := (74947981776157/32614907904000)-((11/6)*x 0 + (-(403/120))*x 1 + (1967/480)*x 2 + (-(43169/11520))*x 3 + (7889/2880)*x 4 + (-(2401/1440))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  let v3 : ℝ := (78137257596419/32614907904000)-((15/8)*x 0 + (-(281/80))*x 1 + (561/128)*x 2 + (-(1967/480))*x 3 + (49/16)*x 4 + (-(343/180))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  let v4 : ℝ := (81462247281373/32614907904000)-((23/12)*x 0 + (-(881/240))*x 1 + (281/60)*x 2 + (-(403/90))*x 3 + (154/45)*x 4 + (-(98/45))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_120 x hx, sample_169 x hx, sample_180 x hx]
  let v5 : ℝ := (84928725889091/32614907904000)-((47/24)*x 0 + (-(23/6))*x 1 + 5*x 2 + (-(44/9))*x 3 + (172/45)*x 4 + (-(112/45))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_88 x hx, sample_91 x hx, sample_113 x hx, sample_120 x hx, sample_180 x hx]
  let v6 : ℝ := (88542714224797/32614907904000)-(2*x 0 + (-4)*x 1 + (16/3)*x 2 + (-(16/3))*x 3 + (64/15)*x 4 + (-(128/45))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_8 x hx, sample_88 x hx, sample_113 x hx, sample_120 x hx, sample_177 x hx, sample_180 x hx]
  have ident : ((19191/8000)*((t-(15/8)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 4096*(t-(7/4))^0*(2-t)^6*v0 + 24576*(t-(7/4))^1*(2-t)^5*v1 + 61440*(t-(7/4))^2*(2-t)^4*v2 + 81920*(t-(7/4))^3*(2-t)^3*v3 + 61440*(t-(7/4))^4*(2-t)^2*v4 + 24576*(t-(7/4))^5*(2-t)^1*v5 + 4096*(t-(7/4))^6*(2-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_4 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 2 ≤ t) (hhi : t ≤ 3) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (5/2) (4481689/1000000) (by norm_num) center_3 (by linarith))
  have ha : 0 ≤ t-2 := by linarith
  have hb : 0 ≤ 3-t := by linarith
  let v0 : ℝ := (7939585446529/2985984000000)-(2*x 0 + (-4)*x 1 + (16/3)*x 2 + (-(16/3))*x 3 + (64/15)*x 4 + (-(128/45))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_8 x hx, sample_88 x hx, sample_113 x hx, sample_120 x hx, sample_177 x hx, sample_180 x hx]
  let v1 : ℝ := (9383146436807/2985984000000)-((13/6)*x 0 + (-(14/3))*x 1 + (20/3)*x 2 + (-(64/9))*x 3 + (272/45)*x 4 + (-(64/15))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_8 x hx, sample_88 x hx, sample_106 x hx, sample_113 x hx, sample_120 x hx, sample_177 x hx]
  let v2 : ℝ := (11089173061681/2985984000000)-((7/3)*x 0 + (-(27/5))*x 1 + (124/15)*x 2 + (-(424/45))*x 3 + (128/15)*x 4 + (-(32/5))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_8 x hx, sample_88 x hx, sample_106 x hx, sample_120 x hx, sample_121 x hx, sample_177 x hx]
  let v3 : ℝ := (13105386345623/2985984000000)-((5/2)*x 0 + (-(31/5))*x 1 + (61/6)*x 2 + (-(62/5))*x 3 + 12*x 4 + (-(48/5))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_31 x hx, sample_88 x hx, sample_106 x hx, sample_120 x hx, sample_121 x hx]
  let v4 : ℝ := (15488183863009/2985984000000)-((8/3)*x 0 + (-(106/15))*x 1 + (62/5)*x 2 + (-(81/5))*x 3 + (84/5)*x 4 + (-(72/5))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_8 x hx, sample_11 x hx, sample_88 x hx, sample_106 x hx, sample_110 x hx, sample_121 x hx]
  let v5 : ℝ := (18304217292647/2985984000000)-((17/6)*x 0 + (-8)*x 1 + 15*x 2 + (-21)*x 3 + (117/5)*x 4 + (-(108/5))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_8 x hx, sample_11 x hx, sample_88 x hx, sample_106 x hx, sample_110 x hx, sample_121 x hx]
  let v6 : ℝ := (21632256800401/2985984000000)-(3*x 0 + (-9)*x 1 + 18*x 2 + (-27)*x 3 + (162/5)*x 4 + (-(162/5))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_8 x hx, sample_11 x hx, sample_69 x hx, sample_106 x hx, sample_110 x hx]
  have ident : ((4481689/1000000)*((t-(5/2)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 1*(t-2)^0*(3-t)^6*v0 + 6*(t-2)^1*(3-t)^5*v1 + 15*(t-2)^2*(3-t)^4*v2 + 20*(t-2)^3*(3-t)^3*v3 + 15*(t-2)^4*(3-t)^2*v4 + 6*(t-2)^5*(3-t)^1*v5 + 1*(t-2)^6*(3-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_5 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 3 ≤ t) (hhi : t ≤ 4) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (7/2) (190351/15625) (by norm_num) center_4 (by linarith))
  have ha : 0 ≤ t-3 := by linarith
  have hb : 0 ≤ 4-t := by linarith
  let v0 : ℝ := (337218407911/46656000000)-(3*x 0 + (-9)*x 1 + 18*x 2 + (-27)*x 3 + (162/5)*x 4 + (-(162/5))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_8 x hx, sample_11 x hx, sample_69 x hx, sample_106 x hx, sample_110 x hx]
  let v1 : ℝ := (398530845713/46656000000)-((19/6)*x 0 + (-10)*x 1 + 21*x 2 + (-33)*x 3 + (207/5)*x 4 + (-(216/5))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_11 x hx, sample_31 x hx, sample_69 x hx, sample_106 x hx, sample_146 x hx]
  let v2 : ℝ := (470990999479/46656000000)-((10/3)*x 0 + (-(166/15))*x 1 + (122/5)*x 2 + (-(201/5))*x 3 + (264/5)*x 4 + (-(288/5))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_11 x hx, sample_47 x hx, sample_69 x hx, sample_106 x hx, sample_146 x hx]
  let v3 : ℝ := (556625726657/46656000000)-((7/2)*x 0 + (-(61/5))*x 1 + (847/30)*x 2 + (-(244/5))*x 3 + (336/5)*x 4 + (-(384/5))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_11 x hx, sample_47 x hx, sample_69 x hx, sample_106 x hx, sample_146 x hx]
  let v4 : ℝ := (657830404231/46656000000)-((11/3)*x 0 + (-(67/5))*x 1 + (488/15)*x 2 + (-(2656/45))*x 3 + (256/3)*x 4 + (-(512/5))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_11 x hx, sample_47 x hx, sample_69 x hx, sample_106 x hx, sample_146 x hx]
  let v5 : ℝ := (777435932273/46656000000)-((23/6)*x 0 + (-(44/3))*x 1 + (112/3)*x 2 + (-(640/9))*x 3 + (4864/45)*x 4 + (-(2048/15))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_11 x hx, sample_47 x hx, sample_69 x hx, sample_132 x hx, sample_146 x hx]
  let v6 : ℝ := (918787919959/46656000000)-(4*x 0 + (-16)*x 1 + (128/3)*x 2 + (-(256/3))*x 3 + (2048/15)*x 4 + (-(8192/45))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_11 x hx, sample_47 x hx, sample_69 x hx, sample_132 x hx, sample_146 x hx]
  have ident : ((190351/15625)*((t-(7/2)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 1*(t-3)^0*(4-t)^6*v0 + 6*(t-3)^1*(4-t)^5*v1 + 15*(t-3)^2*(4-t)^4*v2 + 20*(t-3)^3*(4-t)^3*v3 + 15*(t-3)^4*(4-t)^2*v4 + 6*(t-3)^5*(4-t)^1*v5 + 1*(t-3)^6*(4-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_6 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 4 ≤ t) (hhi : t ≤ 6) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 5 (10916641/200000) (by norm_num) center_5 (by linarith))
  have ha : 0 ≤ t-4 := by linarith
  have hb : 0 ≤ 6-t := by linarith
  let v0 : ℝ := (54583205/2985984)-(4*x 0 + (-16)*x 1 + (128/3)*x 2 + (-(256/3))*x 3 + (2048/15)*x 4 + (-(8192/45))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_11 x hx, sample_47 x hx, sample_69 x hx, sample_132 x hx, sample_146 x hx]
  let v1 : ℝ := (76416487/2985984)-((13/3)*x 0 + (-(56/3))*x 1 + (160/3)*x 2 + (-(1024/9))*x 3 + (8704/45)*x 4 + (-(4096/15))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_45 x hx, sample_47 x hx, sample_69 x hx, sample_132 x hx, sample_146 x hx]
  let v2 : ℝ := (534915409/14929920)-((14/3)*x 0 + (-(108/5))*x 1 + (992/15)*x 2 + (-(6784/45))*x 3 + (4096/15)*x 4 + (-(2048/5))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_8 x hx, sample_45 x hx, sample_69 x hx, sample_132 x hx, sample_146 x hx]
  let v3 : ℝ := (3744407863/74649600)-(5*x 0 + (-(124/5))*x 1 + (244/3)*x 2 + (-(992/5))*x 3 + 384*x 4 + (-(3072/5))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_8 x hx, sample_38 x hx, sample_45 x hx, sample_132 x hx, sample_146 x hx]
  let v4 : ℝ := (26210855041/373248000)-((16/3)*x 0 + (-(424/15))*x 1 + (496/5)*x 2 + (-(1296/5))*x 3 + (2688/5)*x 4 + (-(4608/5))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_8 x hx, sample_38 x hx, sample_45 x hx, sample_88 x hx, sample_132 x hx, sample_185 x hx]
  let v5 : ℝ := (183475985287/1866240000)-((17/3)*x 0 + (-32)*x 1 + 120*x 2 + (-336)*x 3 + (3744/5)*x 4 + (-(6912/5))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_8 x hx, sample_38 x hx, sample_106 x hx, sample_132 x hx, sample_185 x hx]
  let v6 : ℝ := (1284331897009/9331200000)-(6*x 0 + (-36)*x 1 + 144*x 2 + (-432)*x 3 + (5184/5)*x 4 + (-(10368/5))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_154 x hx, sample_185 x hx]
  have ident : ((10916641/200000)*((t-5+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1/64)*(t-4)^0*(6-t)^6*v0 + (3/32)*(t-4)^1*(6-t)^5*v1 + (15/64)*(t-4)^2*(6-t)^4*v2 + (5/16)*(t-4)^3*(6-t)^3*v3 + (15/64)*(t-4)^4*(6-t)^2*v4 + (3/32)*(t-4)^5*(6-t)^1*v5 + (1/64)*(t-4)^6*(6-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_7 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 6 ≤ t) (hhi : t ≤ 8) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 7 (99966883/250000) (by norm_num) center_6 (by linarith))
  have ha : 0 ≤ t-6 := by linarith
  have hb : 0 ≤ 8-t := by linarith
  let v0 : ℝ := (99966883/746496)-(6*x 0 + (-36)*x 1 + 144*x 2 + (-432)*x 3 + (5184/5)*x 4 + (-(10368/5))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_154 x hx, sample_185 x hx]
  let v1 : ℝ := (699768181/3732480)-((19/3)*x 0 + (-40)*x 1 + 168*x 2 + (-528)*x 3 + (6624/5)*x 4 + (-(13824/5))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_154 x hx, sample_161 x hx]
  let v2 : ℝ := (4898377267/18662400)-((20/3)*x 0 + (-(664/15))*x 1 + (976/5)*x 2 + (-(3216/5))*x 3 + (8448/5)*x 4 + (-(18432/5))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_151 x hx, sample_161 x hx]
  let v3 : ℝ := (34288640869/93312000)-(7*x 0 + (-(244/5))*x 1 + (3388/15)*x 2 + (-(3904/5))*x 3 + (10752/5)*x 4 + (-(24576/5))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_151 x hx, sample_161 x hx]
  let v4 : ℝ := (240020486083/466560000)-((22/3)*x 0 + (-(268/5))*x 1 + (3904/15)*x 2 + (-(42496/45))*x 3 + (8192/3)*x 4 + (-(32768/5))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_151 x hx, sample_161 x hx]
  let v5 : ℝ := (1680143402581/2332800000)-((23/3)*x 0 + (-(176/3))*x 1 + (896/3)*x 2 + (-(10240/9))*x 3 + (155648/45)*x 4 + (-(131072/15))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_18 x hx, sample_38 x hx, sample_106 x hx, sample_151 x hx, sample_169 x hx]
  let v6 : ℝ := (11761003818067/11664000000)-(8*x 0 + (-64)*x 1 + (1024/3)*x 2 + (-(4096/3))*x 3 + (65536/15)*x 4 + (-(524288/45))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_106 x hx, sample_113 x hx, sample_154 x hx]
  have ident : ((99966883/250000)*((t-7+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1/64)*(t-6)^0*(8-t)^6*v0 + (3/32)*(t-6)^1*(8-t)^5*v1 + (15/64)*(t-6)^2*(8-t)^4*v2 + (5/16)*(t-6)^3*(8-t)^3*v3 + (15/64)*(t-6)^4*(8-t)^2*v4 + (3/32)*(t-6)^5*(8-t)^1*v5 + (1/64)*(t-6)^6*(8-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_8 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 8 ≤ t) (hhi : t ≤ 10) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 9 (2790781223/1000000) (by norm_num) center_7 (by linarith))
  have ha : 0 ≤ t-8 := by linarith
  have hb : 0 ≤ 10-t := by linarith
  let v0 : ℝ := (2790781223/2985984)-(8*x 0 + (-64)*x 1 + (1024/3)*x 2 + (-(4096/3))*x 3 + (65536/15)*x 4 + (-(524288/45))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_106 x hx, sample_113 x hx, sample_154 x hx]
  let v1 : ℝ := (19535468561/14929920)-((25/3)*x 0 + (-(208/3))*x 1 + 384*x 2 + (-(14336/9))*x 3 + (237568/45)*x 4 + (-(131072/9))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_106 x hx, sample_113 x hx, sample_177 x hx]
  let v2 : ℝ := (136748279927/74649600)-((26/3)*x 0 + (-(1124/15))*x 1 + (6464/15)*x 2 + (-(83456/45))*x 3 + (57344/9)*x 4 + (-(163840/9))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_106 x hx, sample_113 x hx, sample_177 x hx]
  let v3 : ℝ := (957237959489/373248000)-(9*x 0 + (-(404/5))*x 1 + (2412/5)*x 2 + (-(6464/3))*x 3 + 7680*x 4 + (-(204800/9))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_106 x hx, sample_120 x hx, sample_121 x hx]
  let v4 : ℝ := (6700665716423/1866240000)-((28/3)*x 0 + (-(1304/15))*x 1 + (1616/3)*x 2 + (-(22480/9))*x 3 + (83200/9)*x 4 + (-(256000/9))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_121 x hx, sample_169 x hx]
  let v5 : ℝ := (46904660014961/9331200000)-((29/3)*x 0 + (-(280/3))*x 1 + 600*x 2 + (-(26000/9))*x 3 + (100000/9)*x 4 + (-(320000/9))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v6 : ℝ := (328332620104727/46656000000)-(10*x 0 + (-100)*x 1 + (2000/3)*x 2 + (-(10000/3))*x 3 + (40000/3)*x 4 + (-(400000/9))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  have ident : ((2790781223/1000000)*((t-9+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1/64)*(t-8)^0*(10-t)^6*v0 + (3/32)*(t-8)^1*(10-t)^5*v1 + (15/64)*(t-8)^2*(10-t)^4*v2 + (5/16)*(t-8)^3*(10-t)^3*v3 + (15/64)*(t-8)^4*(10-t)^2*v4 + (3/32)*(t-8)^5*(10-t)^1*v5 + (1/64)*(t-8)^6*(10-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_9 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 10 ≤ t) (hhi : t ≤ 12) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 11 (17435191651/1000000) (by norm_num) center_8 (by linarith))
  have ha : 0 ≤ t-10 := by linarith
  have hb : 0 ≤ 12-t := by linarith
  let v0 : ℝ := (17435191651/2985984)-(10*x 0 + (-100)*x 1 + (2000/3)*x 2 + (-(10000/3))*x 3 + (40000/3)*x 4 + (-(400000/9))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v1 : ℝ := (122046341557/14929920)-((31/3)*x 0 + (-(320/3))*x 1 + (2200/3)*x 2 + (-(34000/9))*x 3 + (140000/9)*x 4 + (-(160000/3))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v2 : ℝ := (854324390899/74649600)-((32/3)*x 0 + (-(568/5))*x 1 + (2416/3)*x 2 + (-(38480/9))*x 3 + (54400/3)*x 4 + (-64000)*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v3 : ℝ := (5980270736293/373248000)-(11*x 0 + (-(604/5))*x 1 + (13244/15)*x 2 + (-4832)*x 3 + 21120*x 4 + (-76800)*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v4 : ℝ := (41861895154051/1866240000)-((34/3)*x 0 + (-(1924/15))*x 1 + (4832/5)*x 2 + (-(27264/5))*x 3 + 24576*x 4 + (-92160)*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v5 : ℝ := (293033266078357/9331200000)-((35/3)*x 0 + (-136)*x 1 + 1056*x 2 + (-6144)*x 3 + (142848/5)*x 4 + (-110592)*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v6 : ℝ := (2051232862548499/46656000000)-(12*x 0 + (-144)*x 1 + 1152*x 2 + (-6912)*x 3 + (165888/5)*x 4 + (-(663552/5))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  have ident : ((17435191651/1000000)*((t-11+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1/64)*(t-10)^0*(12-t)^6*v0 + (3/32)*(t-10)^1*(12-t)^5*v1 + (15/64)*(t-10)^2*(12-t)^4*v2 + (5/16)*(t-10)^3*(12-t)^3*v3 + (15/64)*(t-10)^4*(12-t)^2*v4 + (3/32)*(t-10)^5*(12-t)^1*v5 + (1/64)*(t-10)^6*(12-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_10 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 12 ≤ t) (hhi : t ≤ 16) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 12 (10308780227/250000) (by norm_num) center_9 (by linarith))
  have ha : 0 ≤ t-12 := by linarith
  have hb : 0 ≤ 16-t := by linarith
  let v0 : ℝ := (10308780227/250000)-(12*x 0 + (-144)*x 1 + 1152*x 2 + (-6912)*x 3 + (165888/5)*x 4 + (-(663552/5))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v1 : ℝ := (10308780227/150000)-((38/3)*x 0 + (-160)*x 1 + 1344*x 2 + (-8448)*x 3 + (211968/5)*x 4 + (-(884736/5))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v2 : ℝ := (10308780227/90000)-((40/3)*x 0 + (-(2656/15))*x 1 + (7808/5)*x 2 + (-(51456/5))*x 3 + (270336/5)*x 4 + (-(1179648/5))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v3 : ℝ := (10308780227/54000)-(14*x 0 + (-(976/5))*x 1 + (27104/15)*x 2 + (-(62464/5))*x 3 + (344064/5)*x 4 + (-(1572864/5))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v4 : ℝ := (10308780227/32400)-((44/3)*x 0 + (-(1072/5))*x 1 + (31232/15)*x 2 + (-(679936/45))*x 3 + (262144/3)*x 4 + (-(2097152/5))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v5 : ℝ := (10308780227/19440)-((46/3)*x 0 + (-(704/3))*x 1 + (7168/3)*x 2 + (-(163840/9))*x 3 + (4980736/45)*x 4 + (-(8388608/15))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v6 : ℝ := (10308780227/11664)-(16*x 0 + (-256)*x 1 + (8192/3)*x 2 + (-(65536/3))*x 3 + (2097152/15)*x 4 + (-(33554432/45))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  have ident : ((10308780227/250000)*((t-12+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1/4096)*(t-12)^0*(16-t)^6*v0 + (3/2048)*(t-12)^1*(16-t)^5*v1 + (15/4096)*(t-12)^2*(16-t)^4*v2 + (5/1024)*(t-12)^3*(16-t)^3*v3 + (15/4096)*(t-12)^4*(16-t)^2*v4 + (3/2048)*(t-12)^5*(16-t)^1*v5 + (1/4096)*(t-12)^6*(16-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_11 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 16 ≤ t) (hhi : t ≤ 24) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 16 (34993004689/40000) (by norm_num) center_10 (by linarith))
  have ha : 0 ≤ t-16 := by linarith
  have hb : 0 ≤ 24-t := by linarith
  let v0 : ℝ := (34993004689/40000)-(16*x 0 + (-256)*x 1 + (8192/3)*x 2 + (-(65536/3))*x 3 + (2097152/15)*x 4 + (-(33554432/45))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v1 : ℝ := (244951032823/120000)-((52/3)*x 0 + (-(896/3))*x 1 + (10240/3)*x 2 + (-(262144/9))*x 3 + (8912896/45)*x 4 + (-(16777216/15))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_146 x hx]
  let v2 : ℝ := (1714657229761/360000)-((56/3)*x 0 + (-(1728/5))*x 1 + (63488/15)*x 2 + (-(1736704/45))*x 3 + (4194304/15)*x 4 + (-(8388608/5))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v3 : ℝ := (12002600608327/1080000)-(20*x 0 + (-(1984/5))*x 1 + (15616/3)*x 2 + (-(253952/5))*x 3 + 393216*x 4 + (-(12582912/5))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v4 : ℝ := (84018204258289/3240000)-((64/3)*x 0 + (-(6784/15))*x 1 + (31744/5)*x 2 + (-(331776/5))*x 3 + (2752512/5)*x 4 + (-(18874368/5))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v5 : ℝ := (588127429808023/9720000)-((68/3)*x 0 + (-512)*x 1 + 7680*x 2 + (-86016)*x 3 + (3833856/5)*x 4 + (-(28311552/5))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v6 : ℝ := (4116892008656161/29160000)-(24*x 0 + (-576)*x 1 + 9216*x 2 + (-110592)*x 3 + (5308416/5)*x 4 + (-(42467328/5))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  have ident : ((34993004689/40000)*((t-16+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1/262144)*(t-16)^0*(24-t)^6*v0 + (3/131072)*(t-16)^1*(24-t)^5*v1 + (15/262144)*(t-16)^2*(24-t)^4*v2 + (5/65536)*(t-16)^3*(24-t)^3*v3 + (15/262144)*(t-16)^4*(24-t)^2*v4 + (3/131072)*(t-16)^5*(24-t)^1*v5 + (1/262144)*(t-16)^6*(24-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_12 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : 24 ≤ t) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t 24 (44445533668143/500000) (by norm_num) center_11 (by linarith))
  have ha : 0 ≤ t-24 := by linarith
  let v0 : ℝ := (44445533668143/500000)-(24*x 0 + (-576)*x 1 + 9216*x 2 + (-110592)*x 3 + (5308416/5)*x 4 + (-(42467328/5))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v1 : ℝ := (44445533668143/500000)-(1*x 0 + (-48)*x 1 + 1152*x 2 + (-18432)*x 3 + 221184*x 4 + (-(10616832/5))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v2 : ℝ := (14815177889381/400000)-((-1)*x 1 + 48*x 2 + (-1152)*x 3 + 18432*x 4 + (-221184)*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v3 : ℝ := (14815177889381/1800000)-((2/3)*x 2 + (-32)*x 3 + 768*x 4 + (-12288)*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_11 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v4 : ℝ := (14815177889381/14400000)-((-(1/3))*x 3 + 16*x 4 + (-384)*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_11 x hx, sample_18 x hx, sample_33 x hx, sample_110 x hx, sample_132 x hx, sample_169 x hx]
  let v5 : ℝ := (14815177889381/216000000)-((2/15)*x 4 + (-(32/5))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_11 x hx, sample_18 x hx, sample_33 x hx, sample_45 x hx, sample_132 x hx, sample_189 x hx]
  let v6 : ℝ := (14815177889381/7776000000)-((-(2/45))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_11 x hx, sample_18 x hx, sample_33 x hx, sample_45 x hx, sample_132 x hx, sample_189 x hx]
  have ident : ((44445533668143/500000)*((t-24+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 1*(t-24)^0*v0 + 1*(t-24)^1*v1 + 1*(t-24)^2*v2 + 1*(t-24)^3*v3 + 1*(t-24)^4*v4 + 1*(t-24)^5*v5 + 1*(t-24)^6*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_13 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (33/32) ≤ t) (hhi : t ≤ (9/8)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (69/64) (1081257/1000000) (by norm_num) center_12 (by linarith))
  have ha : 0 ≤ t-(33/32) := by linarith
  have hb : 0 ≤ (9/8)-t := by linarith
  let v0 : ℝ := (4536816960117884073/4398046511104000000)-((33/32)*x 0 + (-(1089/1024))*x 1 + (11979/16384)*x 2 + (-(395307/1048576))*x 3 + (13045131/83886080)*x 4 + (-(143496441/2684354560))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_154 x hx, sample_185 x hx]
  let v1 : ℝ := (4608262896497693271/4398046511104000000)-((67/64)*x 0 + (-(561/512))*x 1 + (25047/32768)*x 2 + (-(419265/1048576))*x 3 + (28066797/167772160)*x 4 + (-(39135393/671088640))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_90 x hx, sample_127 x hx, sample_185 x hx]
  let v2 : ℝ := (4680833965733877417/4398046511104000000)-((17/16)*x 0 + (-(2889/2560))*x 1 + (65439/81920)*x 2 + (-(2222649/5242880))*x 3 + (754677/4194304)*x 4 + (-(10673289/167772160))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_127 x hx, sample_185 x hx, sample_188 x hx]
  let v3 : ℝ := (4754547886454095959/4398046511104000000)-((69/64)*x 0 + (-(5949/5120))*x 1 + (273447/327680)*x 2 + (-(588951/1310720))*x 3 + (2028807/10485760)*x 4 + (-(2910897/41943040))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_127 x hx, sample_185 x hx, sample_188 x hx]
  let v4 : ℝ := (4829422656319514793/4398046511104000000)-((35/32)*x 0 + (-(6123/5120))*x 1 + (17847/20480)*x 2 + (-(78003/163840))*x 3 + (136323/655360)*x 4 + (-(793881/10485760))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_127 x hx, sample_128 x hx, sample_188 x hx]
  let v5 : ℝ := (4905476556419034711/4398046511104000000)-((71/64)*x 0 + (-(315/256))*x 1 + (1863/2048)*x 2 + (-(4131/8192))*x 3 + (146529/655360)*x 4 + (-(216513/2621440))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_127 x hx, sample_128 x hx, sample_188 x hx]
  let v6 : ℝ := (4982728155732720297/4398046511104000000)-((9/8)*x 0 + (-(81/64))*x 1 + (243/256)*x 2 + (-(2187/4096))*x 3 + (19683/81920)*x 4 + (-(59049/655360))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  have ident : ((1081257/1000000)*((t-(69/64)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (1073741824/729)*(t-(33/32))^0*((9/8)-t)^6*v0 + (2147483648/243)*(t-(33/32))^1*((9/8)-t)^5*v1 + (5368709120/243)*(t-(33/32))^2*((9/8)-t)^4*v2 + (21474836480/729)*(t-(33/32))^3*((9/8)-t)^3*v3 + (5368709120/243)*(t-(33/32))^4*((9/8)-t)^2*v4 + (2147483648/243)*(t-(33/32))^5*((9/8)-t)^1*v5 + (1073741824/729)*(t-(33/32))^6*((9/8)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_14 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (9/8) ≤ t) (hhi : t ≤ (23/20)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (91/80) (1147401/1000000) (by norm_num) center_13 (by linarith))
  have ha : 0 ≤ t-(9/8) := by linarith
  have hb : 0 ≤ (23/20)-t := by linarith
  let v0 : ℝ := (1539876158971163583169/1358954496000000000000)-((9/8)*x 0 + (-(81/64))*x 1 + (243/256)*x 2 + (-(2187/4096))*x 3 + (19683/81920)*x 4 + (-(59049/655360))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  let v1 : ℝ := (1546305704520103723391/1358954496000000000000)-((271/240)*x 0 + (-(51/40))*x 1 + (2457/2560)*x 2 + (-(11097/20480))*x 3 + (8019/32768)*x 4 + (-(150903/1638400))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  let v2 : ℝ := (1552762095770709584449/1358954496000000000000)-((17/15)*x 0 + (-(15413/12000))*x 1 + (31053/32000)*x 2 + (-(281529/512000))*x 3 + (255231/1024000)*x 4 + (-(385641/4096000))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  let v3 : ℝ := (1559245444813593549311/1358954496000000000000)-((91/80)*x 0 + (-(10351/8000))*x 1 + (1883791/1920000)*x 2 + (-(714219/1280000))*x 3 + (1299753/5120000)*x 4 + (-(985527/10240000))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  let v4 : ℝ := (1565755864207387259329/1358954496000000000000)-((137/120)*x 0 + (-(10427/8000))*x 1 + (238073/240000)*x 2 + (-(8153477/14400000))*x 3 + (206839/800000)*x 4 + (-(2518569/25600000))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  let v5 : ℝ := (1572293466980695765631/1358954496000000000000)-((55/48)*x 0 + (-(3151/2400))*x 1 + (48139/48000)*x 2 + (-(206839/360000))*x 3 + (75836911/288000000)*x 4 + (-(6436343/64000000))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_188 x hx, sample_189 x hx]
  let v6 : ℝ := (1578858366634059839809/1358954496000000000000)-((23/20)*x 0 + (-(529/400))*x 1 + (12167/12000)*x 2 + (-(279841/480000))*x 3 + (6436343/24000000)*x 4 + (-(148035889/1440000000))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_161 x hx, sample_189 x hx]
  have ident : ((1147401/1000000)*((t-(91/80)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 4096000000*(t-(9/8))^0*((23/20)-t)^6*v0 + 24576000000*(t-(9/8))^1*((23/20)-t)^5*v1 + 61440000000*(t-(9/8))^2*((23/20)-t)^4*v2 + 81920000000*(t-(9/8))^3*((23/20)-t)^3*v3 + 61440000000*(t-(9/8))^4*((23/20)-t)^2*v4 + 24576000000*(t-(9/8))^5*((23/20)-t)^1*v5 + 4096000000*(t-(9/8))^6*((23/20)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_15 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (17/12) ≤ t) (hhi : t ≤ (23/16)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (137/96) (76639/50000) (by norm_num) center_14 (by linarith))
  have ha : 0 ≤ t-(17/12) := by linarith
  have hb : 0 ≤ (23/16)-t := by linarith
  let v0 : ℝ := (886353320083671875/584325558976905216)-((17/12)*x 0 + (-(289/144))*x 1 + (4913/2592)*x 2 + (-(83521/62208))*x 3 + (1419857/1866240)*x 4 + (-(24137569/67184640))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_91 x hx, sample_113 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v1 : ℝ := (889436288153528125/584325558976905216)-((409/288)*x 0 + (-(3485/1728))*x 1 + (39593/20736)*x 2 + (-(506039/373248))*x 3 + (34494173/44789760)*x 4 + (-(32656711/89579520))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v2 : ℝ := (892529979590583875/584325558976905216)-((205/144)*x 0 + (-(23347/11520))*x 1 + (398837/207360)*x 2 + (-(10219907/7464960))*x 3 + (11638897/14929920)*x 4 + (-(44182609/119439360))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v3 : ℝ := (895634431693507645/584325558976905216)-((137/96)*x 0 + (-(23461/11520))*x 1 + (6428177/3317760)*x 2 + (-(9173251/6635520))*x 3 + (20944697/26542080)*x 4 + (-(59776471/159252480))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v4 : ℝ := (4493748409453512271/2921627794884526080)-((103/72)*x 0 + (-(35363/17280))*x 1 + (539603/276480)*x 2 + (-(12350563/8847360))*x 3 + (8480399/10616832)*x 4 + (-(80874049/212336640))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v5 : ℝ := (112734470967594633929/73040694872113152000)-((413/288)*x 0 + (-(2369/1152))*x 1 + (72473/36864)*x 2 + (-(2494235/1769472))*x 3 + (114454969/141557760)*x 4 + (-(109417831/283115520))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v6 : ℝ := (2828164771665308859871/1826017371802828800000)-((23/16)*x 0 + (-(529/256))*x 1 + (12167/6144)*x 2 + (-(279841/196608))*x 3 + (6436343/7864320)*x 4 + (-(148035889/377487360))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  have ident : ((76639/50000)*((t-(137/96)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 12230590464*(t-(17/12))^0*((23/16)-t)^6*v0 + 73383542784*(t-(17/12))^1*((23/16)-t)^5*v1 + 183458856960*(t-(17/12))^2*((23/16)-t)^4*v2 + 244611809280*(t-(17/12))^3*((23/16)-t)^3*v3 + 183458856960*(t-(17/12))^4*((23/16)-t)^2*v4 + 73383542784*(t-(17/12))^5*((23/16)-t)^1*v5 + 12230590464*(t-(17/12))^6*((23/16)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_16 (x : ℕ → ℝ) (hx : Samples x) (t : ℝ) (hlo : (23/16) ≤ t) (hhi : t ≤ (3/2)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (47/32) (319599/200000) (by norm_num) center_15 (by linarith))
  have ha : 0 ≤ t-(23/16) := by linarith
  have hb : 0 ≤ (3/2)-t := by linarith
  let v0 : ℝ := (574700865389251517/371085174374400000)-((23/16)*x 0 + (-(529/256))*x 1 + (12167/6144)*x 2 + (-(279841/196608))*x 3 + (6436343/7864320)*x 4 + (-(148035889/377487360))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v1 : ℝ := (580718675498039491/371085174374400000)-((139/96)*x 0 + (-(805/384))*x 1 + (24863/12288)*x 2 + (-(863857/589824))*x 3 + (40017263/47185920)*x 4 + (-(6436343/15728640))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v2 : ℝ := (586799499325244093/371085174374400000)-((35/24)*x 0 + (-(1361/640))*x 1 + (63503/30720)*x 2 + (-(4444129/2949120))*x 3 + (863857/983040)*x 4 + (-(279841/655360))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v3 : ℝ := (592943996700377539/371085174374400000)-((47/32)*x 0 + (-(2761/1280))*x 1 + (259487/122880)*x 2 + (-(63503/40960))*x 3 + (74589/81920)*x 4 + (-(36501/81920))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_163 x hx, sample_170 x hx]
  let v4 : ℝ := (599152834362161597/371085174374400000)-((71/48)*x 0 + (-(8401/3840))*x 1 + (2761/1280)*x 2 + (-(4083/2560))*x 3 + (483/512)*x 4 + (-(4761/10240))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_169 x hx, sample_170 x hx]
  let v5 : ℝ := (605426686030875331/371085174374400000)-((143/96)*x 0 + (-(71/32))*x 1 + (141/64)*x 2 + (-(105/64))*x 3 + (1251/1280)*x 4 + (-(621/1280))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_169 x hx, sample_170 x hx]
  let v6 : ℝ := (611766232481460413/371085174374400000)-((3/2)*x 0 + (-(9/4))*x 1 + (9/4)*x 2 + (-(27/16))*x 3 + (81/80)*x 4 + (-(81/160))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [sample_0 x hx, sample_31 x hx, sample_91 x hx, sample_151 x hx, sample_169 x hx, sample_170 x hx]
  have ident : ((319599/200000)*((t-(47/32)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = 16777216*(t-(23/16))^0*((3/2)-t)^6*v0 + 100663296*(t-(23/16))^1*((3/2)-t)^5*v1 + 251658240*(t-(23/16))^2*((3/2)-t)^4*v2 + 335544320*(t-(23/16))^3*((3/2)-t)^3*v3 + 251658240*(t-(23/16))^4*((3/2)-t)^2*v4 + 100663296*(t-(23/16))^5*((3/2)-t)^1*v5 + 16777216*(t-(23/16))^6*((3/2)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_17 (x : ℕ → ℝ) (hx : Samples x) (hface : -(9/100) ≤ x 1) (t : ℝ) (hlo : (23/20) ≤ t) (hhi : t ≤ (17/12)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (77/60) (1327547/1000000) (by norm_num) center_16 (by linarith))
  have ha : 0 ≤ t-(23/20) := by linarith
  have hb : 0 ≤ (17/12)-t := by linarith
  let v0 : ℝ := (150517151415488/129746337890625)-((23/20)*x 0 + (-(529/400))*x 1 + (12167/12000)*x 2 + (-(279841/480000))*x 3 + (6436343/24000000)*x 4 + (-(148035889/1440000000))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_154 x hx, sample_185 x hx]
  let v1 : ℝ := (157358840116192/129746337890625)-((43/36)*x 0 + (-(5129/3600))*x 1 + (40733/36000)*x 2 + (-(2907913/4320000))*x 3 + (69120727/216000000)*x 4 + (-(109417831/864000000))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_154 x hx, sample_185 x hx]
  let v2 : ℝ := (164511514666928/129746337890625)-((223/180)*x 0 + (-(82711/54000))*x 1 + (680363/540000)*x 2 + (-(5585711/7200000))*x 3 + (49434521/129600000)*x 4 + (-(80874049/518400000))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v3 : ℝ := (171989310788152/129746337890625)-((77/60)*x 0 + (-(29581/18000))*x 1 + (2267881/1620000)*x 2 + (-(11566171/12960000))*x 3 + (11771837/25920000)*x 4 + (-(59776471/311040000))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v4 : ℝ := (179807006733068/129746337890625)-((239/180)*x 0 + (-(10559/6000))*x 1 + (502877/324000)*x 2 + (-(23903479/23328000))*x 3 + (25198777/46656000)*x 4 + (-(44182609/186624000))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v5 : ℝ := (187980052493662/129746337890625)-((247/180)*x 0 + (-(4063/2160))*x 1 + (22253/12960)*x 2 + (-(1095599/933120))*x 3 + (3591403/5598720)*x 4 + (-(32656711/111974400))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v6 : ℝ := (196524600334283/129746337890625)-((17/12)*x 0 + (-(289/144))*x 1 + (4913/2592)*x 2 + (-(83521/62208))*x 3 + (1419857/1866240)*x 4 + (-(24137569/67184640))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  have ident : ((1327547/1000000)*((t-(77/60)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (11390625/4096)*(t-(23/20))^0*((17/12)-t)^6*v0 + (34171875/2048)*(t-(23/20))^1*((17/12)-t)^5*v1 + (170859375/4096)*(t-(23/20))^2*((17/12)-t)^4*v2 + (56953125/1024)*(t-(23/20))^3*((17/12)-t)^3*v3 + (170859375/4096)*(t-(23/20))^4*((17/12)-t)^2*v4 + (34171875/2048)*(t-(23/20))^5*((17/12)-t)^1*v5 + (11390625/4096)*(t-(23/20))^6*((17/12)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_18 (x : ℕ → ℝ) (hx : Samples x) (hface : -(4/25) ≤ x 2) (t : ℝ) (hlo : (23/20) ≤ t) (hhi : t ≤ (17/12)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (77/60) (1327547/1000000) (by norm_num) center_16 (by linarith))
  have ha : 0 ≤ t-(23/20) := by linarith
  have hb : 0 ≤ (17/12)-t := by linarith
  let v0 : ℝ := (150517151415488/129746337890625)-((23/20)*x 0 + (-(529/400))*x 1 + (12167/12000)*x 2 + (-(279841/480000))*x 3 + (6436343/24000000)*x 4 + (-(148035889/1440000000))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_90 x hx, sample_127 x hx, sample_154 x hx]
  let v1 : ℝ := (157358840116192/129746337890625)-((43/36)*x 0 + (-(5129/3600))*x 1 + (40733/36000)*x 2 + (-(2907913/4320000))*x 3 + (69120727/216000000)*x 4 + (-(109417831/864000000))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v2 : ℝ := (164511514666928/129746337890625)-((223/180)*x 0 + (-(82711/54000))*x 1 + (680363/540000)*x 2 + (-(5585711/7200000))*x 3 + (49434521/129600000)*x 4 + (-(80874049/518400000))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v3 : ℝ := (171989310788152/129746337890625)-((77/60)*x 0 + (-(29581/18000))*x 1 + (2267881/1620000)*x 2 + (-(11566171/12960000))*x 3 + (11771837/25920000)*x 4 + (-(59776471/311040000))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v4 : ℝ := (179807006733068/129746337890625)-((239/180)*x 0 + (-(10559/6000))*x 1 + (502877/324000)*x 2 + (-(23903479/23328000))*x 3 + (25198777/46656000)*x 4 + (-(44182609/186624000))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v5 : ℝ := (187980052493662/129746337890625)-((247/180)*x 0 + (-(4063/2160))*x 1 + (22253/12960)*x 2 + (-(1095599/933120))*x 3 + (3591403/5598720)*x 4 + (-(32656711/111974400))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v6 : ℝ := (196524600334283/129746337890625)-((17/12)*x 0 + (-(289/144))*x 1 + (4913/2592)*x 2 + (-(83521/62208))*x 3 + (1419857/1866240)*x 4 + (-(24137569/67184640))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [hface, sample_0 x hx, sample_49 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  have ident : ((1327547/1000000)*((t-(77/60)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (11390625/4096)*(t-(23/20))^0*((17/12)-t)^6*v0 + (34171875/2048)*(t-(23/20))^1*((17/12)-t)^5*v1 + (170859375/4096)*(t-(23/20))^2*((17/12)-t)^4*v2 + (56953125/1024)*(t-(23/20))^3*((17/12)-t)^3*v3 + (170859375/4096)*(t-(23/20))^4*((17/12)-t)^2*v4 + (34171875/2048)*(t-(23/20))^5*((17/12)-t)^1*v5 + (11390625/4096)*(t-(23/20))^6*((17/12)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_19 (x : ℕ → ℝ) (hx : Samples x) (hface : -(7/50) ≤ x 3) (t : ℝ) (hlo : (23/20) ≤ t) (hhi : t ≤ (17/12)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (77/60) (1327547/1000000) (by norm_num) center_16 (by linarith))
  have ha : 0 ≤ t-(23/20) := by linarith
  have hb : 0 ≤ (17/12)-t := by linarith
  let v0 : ℝ := (150517151415488/129746337890625)-((23/20)*x 0 + (-(529/400))*x 1 + (12167/12000)*x 2 + (-(279841/480000))*x 3 + (6436343/24000000)*x 4 + (-(148035889/1440000000))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [hface, sample_0 x hx, sample_57 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v1 : ℝ := (157358840116192/129746337890625)-((43/36)*x 0 + (-(5129/3600))*x 1 + (40733/36000)*x 2 + (-(2907913/4320000))*x 3 + (69120727/216000000)*x 4 + (-(109417831/864000000))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hface, sample_0 x hx, sample_57 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v2 : ℝ := (164511514666928/129746337890625)-((223/180)*x 0 + (-(82711/54000))*x 1 + (680363/540000)*x 2 + (-(5585711/7200000))*x 3 + (49434521/129600000)*x 4 + (-(80874049/518400000))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [hface, sample_0 x hx, sample_57 x hx, sample_82 x hx, sample_154 x hx, sample_161 x hx]
  let v3 : ℝ := (171989310788152/129746337890625)-((77/60)*x 0 + (-(29581/18000))*x 1 + (2267881/1620000)*x 2 + (-(11566171/12960000))*x 3 + (11771837/25920000)*x 4 + (-(59776471/311040000))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [hface, sample_0 x hx, sample_57 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v4 : ℝ := (179807006733068/129746337890625)-((239/180)*x 0 + (-(10559/6000))*x 1 + (502877/324000)*x 2 + (-(23903479/23328000))*x 3 + (25198777/46656000)*x 4 + (-(44182609/186624000))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [hface, sample_0 x hx, sample_57 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx]
  let v5 : ℝ := (187980052493662/129746337890625)-((247/180)*x 0 + (-(4063/2160))*x 1 + (22253/12960)*x 2 + (-(1095599/933120))*x 3 + (3591403/5598720)*x 4 + (-(32656711/111974400))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  let v6 : ℝ := (196524600334283/129746337890625)-((17/12)*x 0 + (-(289/144))*x 1 + (4913/2592)*x 2 + (-(83521/62208))*x 3 + (1419857/1866240)*x 4 + (-(24137569/67184640))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  have ident : ((1327547/1000000)*((t-(77/60)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (11390625/4096)*(t-(23/20))^0*((17/12)-t)^6*v0 + (34171875/2048)*(t-(23/20))^1*((17/12)-t)^5*v1 + (170859375/4096)*(t-(23/20))^2*((17/12)-t)^4*v2 + (56953125/1024)*(t-(23/20))^3*((17/12)-t)^3*v3 + (170859375/4096)*(t-(23/20))^4*((17/12)-t)^2*v4 + (34171875/2048)*(t-(23/20))^5*((17/12)-t)^1*v5 + (11390625/4096)*(t-(23/20))^6*((17/12)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_20 (x : ℕ → ℝ) (hx : Samples x) (hface : -(1/16) ≤ x 4) (t : ℝ) (hlo : (23/20) ≤ t) (hhi : t ≤ (77/60)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (73/60) (124193/100000) (by norm_num) center_17 (by linarith))
  have ha : 0 ≤ t-(23/20) := by linarith
  have hb : 0 ≤ (77/60)-t := by linarith
  let v0 : ℝ := (61721597468319473/53144100000000000)-((23/20)*x 0 + (-(529/400))*x 1 + (12167/12000)*x 2 + (-(279841/480000))*x 3 + (6436343/24000000)*x 4 + (-(148035889/1440000000))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [hface, sample_0 x hx, sample_57 x hx, sample_90 x hx, sample_128 x hx, sample_161 x hx]
  let v1 : ℝ := (63108599658618787/53144100000000000)-((211/180)*x 0 + (-(989/720))*x 1 + (38617/36000)*x 2 + (-(2713241/4320000))*x 3 + (63523907/216000000)*x 4 + (-(495598411/4320000000))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_90 x hx, sample_128 x hx, sample_161 x hx]
  let v2 : ℝ := (64526770437464153/53144100000000000)-((43/36)*x 0 + (-(76999/54000))*x 1 + (612467/540000)*x 2 + (-(14607277/21600000))*x 3 + (208919557/648000000)*x 4 + (-(1659177289/12960000000))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_90 x hx, sample_128 x hx, sample_161 x hx]
  let v3 : ℝ := (65976810222575707/53144100000000000)-((73/60)*x 0 + (-(26629/18000))*x 1 + (1941581/1620000)*x 2 + (-(47159959/64800000))*x 3 + (228960193/648000000)*x 4 + (-(5554637011/38880000000))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_90 x hx, sample_128 x hx, sample_161 x hx]
  let v4 : ℝ := (67459435171397633/53144100000000000)-((223/180)*x 0 + (-(27613/18000))*x 1 + (2050433/1620000)*x 2 + (-(456527071/583200000))*x 3 + (451511137/1166400000)*x 4 + (-(18595958689/116640000000))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_90 x hx, sample_91 x hx, sample_161 x hx]
  let v5 : ℝ := (68975377534799827/53144100000000000)-((227/180)*x 0 + (-(17171/10800))*x 1 + (432817/324000)*x 2 + (-(19630919/23328000))*x 3 + (7417291651/17496000000)*x 4 + (-(62256035611/349920000000))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_91 x hx, sample_113 x hx, sample_161 x hx]
  let v6 : ℝ := (70525386018727913/53144100000000000)-((77/60)*x 0 + (-(5929/3600))*x 1 + (456533/324000)*x 2 + (-(35153041/38880000))*x 3 + (2706784157/5832000000)*x 4 + (-(208422380089/1049760000000))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_91 x hx, sample_113 x hx, sample_161 x hx]
  have ident : ((124193/100000)*((t-(73/60)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (11390625/64)*(t-(23/20))^0*((77/60)-t)^6*v0 + (34171875/32)*(t-(23/20))^1*((77/60)-t)^5*v1 + (170859375/64)*(t-(23/20))^2*((77/60)-t)^4*v2 + (56953125/16)*(t-(23/20))^3*((77/60)-t)^3*v3 + (170859375/64)*(t-(23/20))^4*((77/60)-t)^2*v4 + (34171875/32)*(t-(23/20))^5*((77/60)-t)^1*v5 + (11390625/64)*(t-(23/20))^6*((77/60)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

set_option maxHeartbeats 8000000 in
theorem region_21 (x : ℕ → ℝ) (hx : Samples x) (hface : -(1/16) ≤ x 4) (t : ℝ) (hlo : (77/60) ≤ t) (hhi : t ≤ (17/12)) :
    1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 ≤ Real.exp (t-1) := by
  apply le_trans ?_ (centered_budget t (27/20) (1419067/1000000) (by norm_num) center_18 (by linarith))
  have ha : 0 ≤ t-(77/60) := by linarith
  have hb : 0 ≤ (17/12)-t := by linarith
  let v0 : ℝ := (705249749620153387/531441000000000000)-((77/60)*x 0 + (-(5929/3600))*x 1 + (456533/324000)*x 2 + (-(35153041/38880000))*x 3 + (2706784157/5832000000)*x 4 + (-(208422380089/1049760000000))*x 5)
  have h0 : 0 ≤ v0 := by dsimp only [v0]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_91 x hx, sample_113 x hx, sample_161 x hx]
  let v1 : ℝ := (721098058600381553/531441000000000000)-((47/36)*x 0 + (-(18403/10800))*x 1 + (5929/4000)*x 2 + (-(112763651/116640000))*x 3 + (8823413291/17496000000)*x 4 + (-(46015330669/209952000000))*x 5)
  have h1 : 0 ≤ v1 := by dsimp only [v1]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  let v2 : ℝ := (737302509355446307/531441000000000000)-((239/180)*x 0 + (-(95159/54000))*x 1 + (2524753/1620000)*x 2 + (-(602617631/583200000))*x 3 + (1916982067/3499200000)*x 4 + (-(10159228849/41990400000))*x 5)
  have h2 : 0 ≤ v2 := by dsimp only [v2]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  let v3 : ℝ := (753871105071299033/531441000000000000)-((27/20)*x 0 + (-(32789/18000))*x 1 + (32757/20000)*x 2 + (-(42920801/38880000))*x 3 + (1713481/2880000)*x 4 + (-(2242946629/8398080000))*x 5)
  have h3 : 0 ≤ v3 := by dsimp only [v3]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  let v4 : ℝ := (770812028780766427/531441000000000000)-((247/180)*x 0 + (-(101639/54000))*x 1 + (557413/324000)*x 2 + (-(27500951/23328000))*x 3 + (90413939/139968000)*x 4 + (-(495196009/1679616000))*x 5)
  have h4 : 0 ≤ v4 := by dsimp only [v4]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  let v5 : ℝ := (788133647405053313/531441000000000000)-((251/180)*x 0 + (-(4199/2160))*x 1 + (289/160)*x 2 + (-(1174207/933120))*x 3 + (3925487/5598720)*x 4 + (-(109328989/335923200))*x 5)
  have h5 : 0 ≤ v5 := by dsimp only [v5]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  let v6 : ℝ := (805844515886065747/531441000000000000)-((17/12)*x 0 + (-(289/144))*x 1 + (4913/2592)*x 2 + (-(83521/62208))*x 3 + (1419857/1866240)*x 4 + (-(24137569/67184640))*x 5)
  have h6 : 0 ≤ v6 := by dsimp only [v6]; linarith only [hface, sample_0 x hx, sample_82 x hx, sample_113 x hx, sample_161 x hx, sample_163 x hx]
  have ident : ((1419067/1000000)*((t-(27/20)+6)/6)^6)-(1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5) = (11390625/64)*(t-(77/60))^0*((17/12)-t)^6*v0 + (34171875/32)*(t-(77/60))^1*((17/12)-t)^5*v1 + (170859375/64)*(t-(77/60))^2*((17/12)-t)^4*v2 + (56953125/16)*(t-(77/60))^3*((17/12)-t)^3*v3 + (170859375/64)*(t-(77/60))^4*((17/12)-t)^2*v4 + (34171875/32)*(t-(77/60))^5*((17/12)-t)^1*v5 + (11390625/64)*(t-(77/60))^6*((17/12)-t)^0*v6 := by
    dsimp only [v0,v1,v2,v3,v4,v5,v6]; ring
  apply sub_nonneg.mp
  rw [ident]
  positivity

end KrzyzSixLite

end

section

namespace KrzyzSixLite
open Finset KrzyzSix

private theorem as_real_sum (t : ℝ) (x : ℕ → ℝ) : (∑ k ∈ range 6, (t*(-2*t)^k/(k+1).factorial)*x k) = 1*t^1*x 0 + (-1)*t^2*x 1 + (2/3)*t^3*x 2 + (-(1/3))*t^4*x 3 + (2/15)*t^5*x 4 + (-(2/45))*t^6*x 5 := by
  norm_num [sum_range_succ, Nat.factorial]
  ring

theorem regular_bound (t : ℝ) (ht : 0<t) (hmass : t ≤ 23/20 ∨ 17/12 ≤ t) (x : ℕ → ℝ) (hx : Samples x) :
    ∑ k ∈ range 6, (t*(-2*t)^k/(k+1).factorial)*x k ≤ Real.exp (t-1) := by
  rw [as_real_sum]
  by_cases h0 : t ≤ 1
  · exact region_0 x hx t (by rcases hmass with h|h <;> linarith) h0
  by_cases h1 : t ≤ (33/32)
  · exact region_1 x hx t (by rcases hmass with h|h <;> linarith) h1
  by_cases h13 : t ≤ (9/8)
  · exact region_13 x hx t (by rcases hmass with h|h <;> linarith) h13
  by_cases h14 : t ≤ (23/20)
  · exact region_14 x hx t (by rcases hmass with h|h <;> linarith) h14
  by_cases h15 : t ≤ (23/16)
  · exact region_15 x hx t (by rcases hmass with h|h <;> linarith) h15
  by_cases h16 : t ≤ (3/2)
  · exact region_16 x hx t (by rcases hmass with h|h <;> linarith) h16
  by_cases h2 : t ≤ (7/4)
  · exact region_2 x hx t (by rcases hmass with h|h <;> linarith) h2
  by_cases h3 : t ≤ 2
  · exact region_3 x hx t (by rcases hmass with h|h <;> linarith) h3
  by_cases h4 : t ≤ 3
  · exact region_4 x hx t (by rcases hmass with h|h <;> linarith) h4
  by_cases h5 : t ≤ 4
  · exact region_5 x hx t (by rcases hmass with h|h <;> linarith) h5
  by_cases h6 : t ≤ 6
  · exact region_6 x hx t (by rcases hmass with h|h <;> linarith) h6
  by_cases h7 : t ≤ 8
  · exact region_7 x hx t (by rcases hmass with h|h <;> linarith) h7
  by_cases h8 : t ≤ 10
  · exact region_8 x hx t (by rcases hmass with h|h <;> linarith) h8
  by_cases h9 : t ≤ 12
  · exact region_9 x hx t (by rcases hmass with h|h <;> linarith) h9
  by_cases h10 : t ≤ 16
  · exact region_10 x hx t (by rcases hmass with h|h <;> linarith) h10
  by_cases h11 : t ≤ 24
  · exact region_11 x hx t (by rcases hmass with h|h <;> linarith) h11
  exact region_12 x hx t (by rcases hmass with h|h <;> linarith)

theorem face_bound (t : ℝ) (_ht : 0<t) (hmass : 23/20 ≤ t ∧ t ≤ 17/12) (x : ℕ → ℝ) (hx : Samples x)
    (hf : -9/100 ≤ x 1 ∨ -4/25 ≤ x 2 ∨ -7/50 ≤ x 3 ∨ -1/16 ≤ x 4) :
    ∑ k ∈ range 6, (t*(-2*t)^k/(k+1).factorial)*x k ≤ Real.exp (t-1) := by
  rw [as_real_sum]
  obtain ⟨lo,hi⟩ := hmass
  rcases hf with h|h|h|h
  · exact region_17 x hx (by simpa only [neg_div] using h) t (by linarith) (by linarith)
  · exact region_18 x hx (by simpa only [neg_div] using h) t (by linarith) (by linarith)
  · exact region_19 x hx (by simpa only [neg_div] using h) t (by linarith) (by linarith)
  · by_cases h20 : t ≤ (77/60)
    · exact region_20 x hx (by simpa only [neg_div] using h) t (by linarith) (by linarith)
    exact region_21 x hx (by simpa only [neg_div] using h) t (by linarith) (by linarith)

end KrzyzSixLite

end

section

namespace KrzyzSix
open Finset PowerSeries KrzyzSeries KrzyzTransfer

theorem six_on_refined_range {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ)
    (t : ℝ) (q : ℕ → ℂ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1)
    (ht : 0<t) (hm : ∑ i, w i=t) (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j)
    (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ 6)
    (hmass : t ≤ 23/20 ∨ 17/12 ≤ t) :
    Real.exp (-t)*‖coeff n (truncExp (moments q) 6)‖ ≤ 2/Real.exp 1 :=
  KrzyzTransfer.coefficient_bound_of_functional w u t q hw hu ht hm hq 6 hn hs
    (functional_of_real t ht (KrzyzSixLite.regular_bound t ht hmass))



theorem six_on_aligned_angular_face {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ)
    (t : ℝ) (q : ℕ → ℂ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1)
    (ht : 0<t) (hm : ∑ i, w i=t) (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j)
    (hn : 0<n) (hs : ∀ l : List ℕ, l.sum=n → (∀ j ∈ l, 0<j ∧ q j ≠ 0) → l.length ≤ 6)
    (hz : let a := fun k : ℕ => coeff n ((moments q)^(k+1))/(t:ℂ)^(k+1)
      ∀ c : ℂ, ‖c‖=1 → (‖functionalValue t a‖:ℂ)=c*functionalValue t a →
      -9/100 ≤ (c*(coeff n ((moments q)^2)/(t:ℂ)^2)).re ∨
      -4/25 ≤ (c*(coeff n ((moments q)^3)/(t:ℂ)^3)).re ∨
      -7/50 ≤ (c*(coeff n ((moments q)^4)/(t:ℂ)^4)).re ∨
      -1/16 ≤ (c*(coeff n ((moments q)^5)/(t:ℂ)^5)).re) :
    Real.exp (-t)*‖coeff n (truncExp (moments q) 6)‖ ≤ 2/Real.exp 1 := by
  by_cases mass : t ≤ 23/20 ∨ 17/12 ≤ t
  · exact six_on_refined_range w u t q hw hu ht hm hq hn hs mass
  push Not at mass
  let a (k : ℕ) := coeff n ((moments q)^(k+1))/(t:ℂ)^(k+1)
  have hc (z : ℂ) (hz : ‖z‖=1) : ‖∑ k ∈ range 6, (z-1)^k*a k‖ ≤ 1 := by
    convert circle_bound w u t q hw hu ht hm hq 6 hn hs z hz using 2
    apply sum_congr rfl
    intro k _
    dsimp [a]; ring
  have hh := aligned_value_of_real t a hc (by
    intro c hc phase hsample
    apply KrzyzSixLite.face_bound t ht ⟨mass.1.le,mass.2.le⟩ _ hsample
    exact hz c hc phase)
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : coeff n (truncExp (moments q) 6) =
      (-2:ℂ)*(∑ k ∈ range 6, ((t:ℂ)*(-2*(t:ℂ))^k/((k+1).factorial:ℂ))*a k) := by
    rw [coeff_trunc_as_sum q 6 n hn,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [a,weight,mul_pow,pow_succ]
    field_simp
  rw [he,norm_mul]
  norm_num only [norm_neg,Complex.norm_ofNat]
  calc _ ≤ Real.exp (-t)*(2*Real.exp (t-1)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (Real.exp_pos _).le
       _ = _ := by
         rw [mul_left_comm,← Real.exp_add,show -t+(t-1) = -1 by ring,Real.exp_neg,div_eq_mul_inv]



end KrzyzSix

end

private theorem as_sum (Q : PowerSeries ℂ) (d : ℕ) : KrzyzSeries.truncExp Q d =
    ∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k/k.factorial)*Q^k := by
  induction d with
  | zero => simp [KrzyzSeries.truncExp]
  | succ d ih =>
    rw [KrzyzSeries.truncExp,ih]
    exact (Finset.sum_range_succ (fun k => PowerSeries.C ((-2:ℂ)^k/k.factorial)*Q^k) (d+1)).symm

theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro n m hn _ w u hw hu t q Q a F hmass hs hg
  have ht : 0<t := by
    have hnn : 0 ≤ t := Finset.sum_nonneg (fun i _ => hw i)
    by_contra! hh
    rw [le_antisymm hh hnn,zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  have h : Real.exp (-t)*‖PowerSeries.coeff n (KrzyzSeries.truncExp (KrzyzSeries.moments q) 6)‖
 ≤ 2/Real.exp 1 := by
    rcases hg with lo|hi|face
    · exact KrzyzSix.six_on_refined_range w u t q hw hu ht rfl (fun _=>rfl) (by omega) hs (Or.inl lo)
    · exact KrzyzSix.six_on_refined_range w u t q hw hu ht rfl (fun _=>rfl) (by omega) hs (Or.inr hi)
    · exact KrzyzSix.six_on_aligned_angular_face w u t q hw hu ht rfl (fun _=>rfl) (by omega) hs face
  simpa only [as_sum,KrzyzSeries.moments] using h

