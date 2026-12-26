import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1_H2_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

-- Step mo-297054.R1.H2.R1.H2.R1.H2.R1.H1. Credit: @wanghaozong88.
-- Prior work on the Krzyż gap problem: https://arxiv.org/abs/2610.23817
-- (Instanes, Llinares and Vukotić, Theorem 2); https://arxiv.org/abs/1311.7668 .
-- Active paths of length at most four have three intermediate ranks. Powers
-- at each rank form an orthogonal family; the scalar coefficient is a bilinear
-- form of their projections. Splitting at the middle projection leaves two
-- symmetric 2 × 2 matrices with a common Gram bound. Finite polynomial
-- inequalities prove this bound at every positive mass. Only paths of length
-- at least five remain. For these the formal derivative of a truncated scalar
-- exponential replaces the jet recurrence by one power-series coefficient.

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

namespace KrzyzSeries
open Finset PowerSeries

private theorem positive_power (q : ℕ → ℂ) (d n : ℕ) (hd : 0 < d) :
    coeff n ((moments q)^(d+1)) =
      ∑ i ∈ Ico 1 n, q i * coeff (n-i) ((moments q)^d) := by
  rw [pow_succ', coeff_product, sum_range_succ, Nat.sub_self]
  have hzero : constantCoeff (moments q) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, moments, coeff_mk]; simp
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, hzero, zero_pow hd.ne', mul_zero, add_zero]
  by_cases hn : n = 0
  · simp [hn]
  rw [sum_range_eq_add_Ico _ (by omega)]
  have hc : coeff 0 (moments q) = 0 := by rw [moments, coeff_mk]; simp
  rw [hc, zero_mul, zero_add]
  apply sum_congr rfl
  intro i hi
  rw [moments, coeff_mk, if_neg (by have := (mem_Ico.mp hi).1; omega)]

private theorem quadratic (q : ℕ → ℂ) (n : ℕ) :
    coeff n ((moments q)^2) = ∑ i ∈ Ico 1 n, q i*q (n-i) := by
  rw [positive_power q 1 n (by decide)]
  apply sum_congr rfl
  intro i hi
  rw [pow_one, moments, coeff_mk, if_neg (by have := (mem_Ico.mp hi).2; omega)]

private theorem cubic (q : ℕ → ℂ) (n : ℕ) :
    coeff n ((moments q)^3) =
      ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j) := by
  rw [positive_power q 2 n (by decide)]
  simp only [quadratic, mul_sum, mul_assoc]

theorem quartic (q : ℕ → ℂ) (n : ℕ) :
    coeff n ((moments q)^4) =
      ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), ∑ k ∈ Ico 1 (n-i-j),
        q i*q j*q k*q (n-i-j-k) := by
  rw [positive_power q 3 n (by decide)]
  simp only [cubic, mul_sum, mul_assoc]

/-- The normalized logarithmic-jet recurrence at a degree with no active
composition longer than four is exactly the following quartic polynomial. -/
theorem quartic_jet {n : ℕ} (hn : 0 < n) (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ n →
      (k:ℂ)*b k = ∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i)
    (hs : ∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 4) :
    b n = b 0 * (-2*q n + 2*(∑ i ∈ Ico 1 n, q i*q (n-i)) -
      (4/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j)) +
      (2/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), ∑ k ∈ Ico 1 (n-i-j),
        q i*q j*q k*q (n-i-j-k))) := by
  rw [sparse_coefficient b q rec 4 n le_rfl hs]
  congr 1
  have hq : coeff n (moments q) = q n := by rw [moments, coeff_mk, if_neg hn.ne']
  simp only [truncExp, map_add, coeff_C_mul, coeff_one, if_neg hn.ne', weight]
  norm_num [Nat.factorial]
  rw [hq, quadratic, cubic, quartic]
  ring

end KrzyzSeries

end

section

namespace KrzyzFour
open Finset

def Rep (q : ℕ → ℂ) (r c : ℕ) : Prop :=
  ∃ l : List ℕ, l.sum = r ∧ l.length = c ∧ ∀ a ∈ l, 0 < a ∧ q a ≠ 0

abbrev Sparse4 (q : ℕ → ℂ) (n : ℕ) :=
  ∀ l : List ℕ, l.sum = n → (∀ a ∈ l, 0 < a ∧ q a ≠ 0) → l.length ≤ 4

theorem Rep.one {q : ℕ → ℂ} {k : ℕ} (hk : 0 < k) (hq : q k ≠ 0) : Rep q k 1 :=
  ⟨[k],by simp,by simp,by simpa using And.intro hk hq⟩

theorem Rep.add {q : ℕ → ℂ} {r s c d : ℕ} (hr : Rep q r c) (hs : Rep q s d) :
    Rep q (r+s) (c+d) := by
  obtain ⟨l,rfl,rfl,hl⟩ := hr
  obtain ⟨m,rfl,rfl,hm⟩ := hs
  exact ⟨l++m,by simp,by simp,fun k hk => (List.mem_append.mp hk).elim (hl k) (hm k)⟩

theorem Rep.le {q : ℕ → ℂ} {r c : ℕ} (h : Rep q r c) : c ≤ r := by
  obtain ⟨l,rfl,rfl,h⟩ := h
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := (h x (by simp)).1
    have hh := ih (fun k hk => h k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem Rep.pos {q : ℕ → ℂ} {r c : ℕ} (h : Rep q r c) (hr : 0 < r) : 0 < c := by
  obtain ⟨l,rfl,rfl,_⟩ := h
  cases l <;> simp_all

noncomputable def rank (q : ℕ → ℂ) (r : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Rep q r) r

theorem Rep.le_rank {q : ℕ → ℂ} {r c : ℕ} (h : Rep q r c) : c ≤ rank q r := by
  classical
  exact Nat.le_findGreatest h.le h

theorem Rep.rank {q : ℕ → ℂ} {r c : ℕ} (h : Rep q r c) : Rep q r (rank q r) := by
  classical
  exact Nat.findGreatest_spec h.le h

def Good (q : ℕ → ℂ) (n i : ℕ) : Prop :=
  (0 < i ∧ i < n) ∧ (∃ c, Rep q i c) ∧ (∃ d, Rep q (n-i) d)

theorem Good.bounds {q : ℕ → ℂ} {n i : ℕ} (h : Good q n i) (hs : Sparse4 q n) :
    1 ≤ rank q i ∧ rank q i ≤ 3 := by
  obtain ⟨⟨hi,hin⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := h
  have whole := hc.rank.add hd
  obtain ⟨l,hl,hlen,hm⟩ := whole
  have hb := hs l (by omega) hm
  have hp := hd.pos (by omega)
  exact ⟨hc.rank.pos hi, by omega⟩

theorem rank_step {q : ℕ → ℂ} {i j c : ℕ} (h : Rep q i c) (hij : i < j)
    (hedge : q (j-i) ≠ 0) : rank q i < rank q j := by
  have hh := h.rank.add (Rep.one (by omega : 0 < j-i) hedge)
  rw [Nat.add_sub_of_le hij.le] at hh
  exact hh.le_rank

noncomputable def layer (q : ℕ → ℂ) (n a : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 n).filter (fun i => Good q n i ∧ rank q i = a)

theorem mem_layer {q : ℕ → ℂ} {n a i : ℕ} : i ∈ layer q n a ↔ Good q n i ∧ rank q i = a := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · exact fun ⟨h,e⟩ => mem_filter.mpr ⟨mem_Ico.mpr h.1,h,e⟩

theorem layer_off {q : ℕ → ℂ} {n i j a b : ℕ}
    (hi : i ∈ layer q n a) (hj : j ∈ layer q n b) (hij : i < j) (hab : b ≤ a) :
    q (j-i) = 0 := by
  by_contra h
  obtain ⟨g1,r1⟩ := mem_layer.mp hi
  obtain ⟨_,r2⟩ := mem_layer.mp hj
  obtain ⟨_,hx⟩ := g1.2.1
  have hh := rank_step hx hij h
  omega

def edge (q : ℕ → ℂ) (i j : ℕ) : ℂ := if i < j then q (j-i) else 0

theorem edge_zero {q : ℕ → ℂ} {n i j a b : ℕ}
    (hi : i ∈ layer q n a) (hj : j ∈ layer q n b) (hab : b ≤ a) : edge q i j = 0 := by
  unfold edge
  split <;> first | apply layer_off hi hj ‹_› hab | rfl

theorem forward_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : ℕ → ℂ} {v : ℕ → H} (ip : ∀ i j : ℕ, i ≤ j → inner ℂ (v i) (v j) = q (j-i))
    {n i j a b : ℕ} (hi : i ∈ layer q n a) (hj : j ∈ layer q n b) (hab : a < b) :
    inner ℂ (v i) (v j) = edge q i j := by
  by_cases h : i < j
  · simp [edge,h,ip _ _ h.le]
  · rw [edge, if_neg h]
    rcases lt_or_eq_of_le (Nat.le_of_not_gt h) with h'|h'
    · rw [← inner_conj_symm (v i) (v j), ip _ _ h'.le, layer_off hj hi h' hab.le]
      simp
    · subst j
      have := (mem_layer.mp hi).2
      have := (mem_layer.mp hj).2
      omega

/-- Split any sum supported on admissible interior vertices into its three ranks. -/
theorem split_layers {q : ℕ → ℂ} {n : ℕ} (hs : Sparse4 q n) (f : ℕ → ℂ)
    (hf : ∀ i ∈ Ico 1 n, f i ≠ 0 → Good q n i) :
    ∑ i ∈ Ico 1 n, f i = (∑ a ∈ Icc 1 3, ∑ i ∈ layer q n a, f i) := by
  classical
  unfold layer
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases h : f i = 0
  · simp [h]
  have g := hf i hi h
  have hr := g.bounds hs
  simp [g,hr.1,hr.2]

end KrzyzFour

end

section

namespace KrzyzFour
open Finset

noncomputable section
open Classical in
private theorem over_base {s d : Finset ℕ} (h : s ⊆ d) (f : ℕ → ℂ) :
    (∑ i ∈ s, f i) = ∑ i ∈ d, if i ∈ s then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter]
  exact ⟨fun h' => ⟨h h',h'⟩,And.right⟩

private theorem contained (q : ℕ → ℂ) (n a : ℕ) : layer q n a ⊆ Ico 1 n :=
  fun _ h => mem_Ico.mpr (mem_layer.mp h).1.1

def single (q : ℕ → ℂ) (n a : ℕ) :=
  ∑ i ∈ layer q n a, q i*q (n-i)

def double (q : ℕ → ℂ) (n a b : ℕ) :=
  ∑ i ∈ layer q n a, ∑ j ∈ layer q n b, q i*edge q i j*q (n-j)

def triple (q : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ layer q n 1, ∑ j ∈ layer q n 2, ∑ k ∈ layer q n 3, q i*edge q i j*edge q j k*q (n-k)

theorem single_sum (q : ℕ → ℂ) (n : ℕ) (hs : Sparse4 q n) :
    single q n 1 + single q n 2 + single q n 3 = ∑ i ∈ Ico 1 n, q i*q (n-i) := by
  have dd := split_layers hs (fun i => q i*q (n-i)) (by
    intro i hi h
    have hi' := mem_Ico.mp hi
    simp only [mul_ne_zero_iff] at h
    exact ⟨hi',⟨1,Rep.one hi'.1 h.1⟩,⟨1,Rep.one (by omega) h.2⟩⟩)
  rw [dd]
  rw [show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
  simp [single,add_assoc]

private theorem path2_ranks {q : ℕ → ℂ} {n i j : ℕ} (_hs : Sparse4 q n)
    (hi : i ∈ Ico 1 n) (hj : j ∈ Ico 1 n) (h : q i*edge q i j*q (n-j) ≠ 0) :
    (Good q n i ∧ Good q n j) ∧ rank q i < rank q j := by
  have h1 := mem_Ico.mp hi
  have h2 := mem_Ico.mp hj
  simp only [mul_ne_zero_iff] at h
  have hij : i < j := by by_contra! h'; simp [edge,not_lt.mpr h'] at h
  have hh : q (j-i) ≠ 0 := by simpa [edge,hij] using h.1.2
  have a := Rep.one h1.1 h.1.1
  have b := Rep.one (by omega : 0 < j-i) hh
  have c := Rep.one (by omega : 0 < n-j) h.2
  have ab := a.add b
  have bc := b.add c
  rw [show i+(j-i)=j by omega] at ab
  rw [show j-i+(n-j)=n-i by omega] at bc
  exact ⟨⟨⟨h1,⟨_,a⟩,⟨_,bc⟩⟩,⟨h2,⟨_,ab⟩,⟨_,c⟩⟩⟩, rank_step a hij hh⟩

private theorem path3_ranks {q : ℕ → ℂ} {n i j k : ℕ} (hs : Sparse4 q n)
    (hi : i ∈ Ico 1 n) (hj : j ∈ Ico 1 n) (hk : k ∈ Ico 1 n)
    (h : q i*edge q i j*edge q j k*q (n-k) ≠ 0) :
    i ∈ layer q n 1 ∧ j ∈ layer q n 2 ∧ k ∈ layer q n 3 := by
  have h1 := mem_Ico.mp hi
  have h2 := mem_Ico.mp hj
  have h3 := mem_Ico.mp hk
  simp only [mul_ne_zero_iff] at h
  have hij : i < j := by by_contra! h'; simp [edge,not_lt.mpr h'] at h
  have hjk : j < k := by by_contra! h'; simp [edge,not_lt.mpr h'] at h
  have e1 : q (j-i) ≠ 0 := by simpa [edge,hij] using h.1.1.2
  have e2 : q (k-j) ≠ 0 := by simpa [edge,hjk] using h.1.2
  have a := Rep.one h1.1 h.1.1.1
  have b := Rep.one (by omega : 0 < j-i) e1
  have c := Rep.one (by omega : 0 < k-j) e2
  have d := Rep.one (by omega : 0 < n-k) h.2
  have ab := a.add b
  rw [show i+(j-i)=j by omega] at ab
  have abc := ab.add c
  rw [show j+(k-j)=k by omega] at abc
  have cd := c.add d
  rw [show k-j+(n-k)=n-j by omega] at cd
  have bcd := b.add cd
  rw [show j-i+(n-j)=n-i by omega] at bcd
  have g1 : Good q n i := ⟨h1,⟨_,a⟩,⟨_,bcd⟩⟩
  have g2 : Good q n j := ⟨h2,⟨_,ab⟩,⟨_,cd⟩⟩
  have g3 : Good q n k := ⟨h3,⟨_,abc⟩,⟨_,d⟩⟩
  have ba := g1.bounds hs
  have bc := g3.bounds hs
  have r1 := rank_step a hij e1
  have r2 := rank_step ab hjk e2
  exact ⟨mem_layer.mpr ⟨g1,by omega⟩,mem_layer.mpr ⟨g2,by omega⟩,mem_layer.mpr ⟨g3,by omega⟩⟩

private theorem double_base (q : ℕ → ℂ) (n a b : ℕ) :
    double q n a b = ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n,
      if i ∈ layer q n a ∧ j ∈ layer q n b then q i*edge q i j*q (n-j) else 0 := by
  classical
  unfold double
  rw [over_base (contained q n a)]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ layer q n a
  · simp only [h,true_and,if_true]
    exact over_base (contained q n b) _
  · simp [h]

theorem double_sum (q : ℕ → ℂ) (n : ℕ) (hs : Sparse4 q n) :
    double q n 1 2 + double q n 1 3 + double q n 2 3 =
    ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n, q i*edge q i j*q (n-j) := by
  classical
  simp_rw [double_base, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases h : q i*edge q i j*q (n-j) = 0
  · simp [h]
  obtain ⟨⟨gi,gj⟩,lt⟩ := path2_ranks hs hi hj h
  have bi := gi.bounds hs
  have bj := gj.bounds hs
  have cases : (rank q i=1 ∧ rank q j=2) ∨ (rank q i=1 ∧ rank q j=3) ∨
      (rank q i=2 ∧ rank q j=3) := by omega
  rcases cases with ⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [mem_layer,gi,gj,hl,hr]

theorem triple_sum (q : ℕ → ℂ) (n : ℕ) (hs : Sparse4 q n) :
    triple q n = ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n, ∑ k ∈ Ico 1 n,
      q i*edge q i j*edge q j k*q (n-k) := by
  classical
  unfold triple
  rw [over_base (contained q n 1)]
  apply sum_congr rfl
  intro i hi
  by_cases h1 : i ∈ layer q n 1
  · rw [if_pos h1, over_base (contained q n 2)]
    apply sum_congr rfl
    intro j hj
    by_cases h2 : j ∈ layer q n 2
    · rw [if_pos h2]
      apply sum_subset (contained q n 3)
      intro k hk h3
      by_contra h
      exact h3 (path3_ranks hs hi hj hk h).2.2
    · rw [if_neg h2]
      symm
      apply sum_eq_zero
      intro k hk
      by_contra h
      exact h2 (path3_ranks hs hi hj hk h).2.1
  · rw [if_neg h1]
    symm
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k hk
    by_contra h
    exact h1 (path3_ranks hs hi hj hk h).1

end
end KrzyzFour

end

section

namespace KrzyzFour
open Finset
open scoped ComplexConjugate InnerProductSpace

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def project (v : ℕ → H) (s : Finset ℕ) (t : ℝ) : H →ₗ[ℂ] H where
  toFun x := ∑ i ∈ s, (inner ℂ (v i) x / (t : ℂ)) • v i
  map_add' x y := by simp only [inner_add_right, add_div, add_smul, sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_smul, mul_div_assoc]

theorem project_apply (v : ℕ → H) (s : Finset ℕ) (t : ℝ) (x : H) :
    project v s t x = ∑ i ∈ s, (inner ℂ (v i) x / (t : ℂ)) • v i := rfl

theorem project_ortho {q : ℕ → ℂ} {n : ℕ} (v : ℕ → H) (t : ℝ) (ht : 0<t)
    (ip : ∀ i j : ℕ, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) (h0 : q 0 = t)
    (a : ℕ) (x y : H) :
    inner ℂ (project v (layer q n a) t x) (y-project v (layer q n a) t y) = 0 := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have off {i j : ℕ} (hi : i ∈ layer q n a) (hj : j ∈ layer q n a) (hij : i ≠ j) :
      inner ℂ (v i) (v j) = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [ip _ _ h.le, layer_off hi hj h le_rfl]
    · rw [← inner_conj_symm (v i) (v j), ip _ _ h.le, layer_off hj hi h le_rfl]
      simp
  have same {i : ℕ} (hi : i ∈ layer q n a) :
      inner ℂ (v i) (project v (layer q n a) t y) = inner ℂ (v i) y := by
    rw [project_apply, inner_sum, sum_eq_single i]
    · rw [inner_smul_right, ip _ _ le_rfl, Nat.sub_self, h0, div_mul_cancel₀ _ hc]
    · intro j hj hne
      rw [inner_smul_right, off hi hj hne.symm, mul_zero]
    · exact fun h => (h hi).elim
  rw [project_apply v _ t x, sum_inner]
  apply sum_eq_zero
  intro i hi
  rw [inner_smul_left, inner_sub_right, same hi, sub_self, mul_zero]

theorem proj_single_left {q : ℕ → ℂ} {n : ℕ} (v : ℕ → H) (t : ℝ) (ht : 0<t)
    (ip : ∀ i j : ℕ, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) (a : ℕ) :
    (t : ℂ) * inner ℂ (project v (layer q n a) t (v 0)) (v n) = single q n a := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [project_apply, sum_inner, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [inner_smul_left, map_div₀, inner_conj_symm, ip _ _ (Nat.zero_le _), Nat.sub_zero,
    Complex.conj_ofReal, ip _ _ (mem_layer.mp hi).1.1.2.le]
  field_simp

theorem proj_single_right {q : ℕ → ℂ} {n : ℕ} (v : ℕ → H) (t : ℝ) (ht : 0<t)
    (ip : ∀ i j : ℕ, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) (a : ℕ) :
    (t : ℂ) * inner ℂ (v 0) (project v (layer q n a) t (v n)) = single q n a := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [project_apply, inner_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [inner_smul_right, ip _ _ (mem_layer.mp hi).1.1.2.le, ip _ _ (Nat.zero_le _), Nat.sub_zero]
  field_simp

theorem proj_double {q : ℕ → ℂ} {n : ℕ} (v : ℕ → H) (t : ℝ) (ht : 0<t)
    (ip : ∀ i j : ℕ, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) (a b : ℕ) (hab : a<b) :
    (t : ℂ)^2 * inner ℂ (project v (layer q n a) t (v 0)) (project v (layer q n b) t (v n)) =
      double q n a b := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [project_apply, project_apply, sum_inner, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [inner_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [inner_smul_right, inner_smul_left, map_div₀, inner_conj_symm, ip _ _ (Nat.zero_le _),
    Nat.sub_zero, Complex.conj_ofReal,ip _ _ (mem_layer.mp hj).1.1.2.le,
    forward_inner ip hi hj hab]
  field_simp

theorem proj_triple {q : ℕ → ℂ} {n : ℕ} (v : ℕ → H) (t : ℝ) (ht : 0<t)
    (ip : ∀ i j : ℕ, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) :
    (t : ℂ)^3 * inner ℂ (project v (layer q n 1) t (v 0))
      (project v (layer q n 2) t (project v (layer q n 3) t (v n))) =
      triple q n := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [project_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    map_div₀, inner_conj_symm, Complex.conj_ofReal, sum_div, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  rw [ip _ _ (Nat.zero_le _), Nat.sub_zero, ip _ _ (mem_layer.mp hk).1.1.2.le,
    forward_inner ip hi hj (by decide), forward_inner ip hj hk (by decide)]
  field_simp

end
end KrzyzFour

end

section

namespace KrzyzFour
open Finset

theorem shift_sum (q : ℕ → ℂ) (n i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Ico 1 n, edge q i j * f j) = ∑ k ∈ Ico 1 (n-i), q k * f (i+k) := by
  classical
  simp only [edge,ite_mul,zero_mul]
  rw [← sum_filter]
  have cut : (Ico 1 n).filter (fun j => i < j) = Ico (i+1) n := by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  rw [cut]
  symm
  apply sum_bij' (fun k _ => i+k) (fun j _ => j-i)
  · intro k hk
    have h := mem_Ico.mp hk
    apply mem_Ico.mpr
    omega
  · intro j hj
    have h := mem_Ico.mp hj
    apply mem_Ico.mpr
    omega
  · intro k _; omega
  · intro j hj; have := mem_Ico.mp hj; omega
  · intro k _; rw [Nat.add_sub_cancel_left]

theorem double_increments (q : ℕ → ℂ) (n : ℕ) (hs : Sparse4 q n) :
    double q n 1 2 + double q n 1 3 + double q n 2 3 =
    ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j) := by
  rw [double_sum q n hs]
  apply sum_congr rfl
  intro i hi
  simp_rw [mul_assoc, ← mul_sum]
  rw [shift_sum q n i (fun j => q (n-j))]
  simp only [Nat.sub_add_eq]

theorem triple_increments (q : ℕ → ℂ) (n : ℕ) (hs : Sparse4 q n) :
    triple q n =
    ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), ∑ k ∈ Ico 1 (n-i-j), q i*q j*q k*q (n-i-j-k) := by
  rw [triple_sum q n hs]
  apply sum_congr rfl
  intro i hi
  simp_rw [mul_assoc, ← mul_sum]
  rw [shift_sum q n i (fun j => ∑ k ∈ Ico 1 n, edge q j k * q (n-k))]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [shift_sum q n (i+j) (fun k => q (n-k))]
  simp [Nat.sub_add_eq]

end KrzyzFour

end

section

namespace KrzyzFour
open Finset
open scoped ComplexConjugate InnerProductSpace

theorem quartic_of_bilinear {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (ht : 0 < t) (hmass : ∑ i, w i = t)
    (hq : ∀ j, q j = ∑ i, (w i : ℂ)*u i^j) (hs : Sparse4 q n)
    (bound : ∀ (x y p r : EuclideanSpace ℂ (Fin m))
      (Q : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)),
      ‖x‖^2 = t → ‖y‖^2 = t → inner ℂ p (x-p) = 0 → inner ℂ r (y-r) = 0 →
      (∀ z z', inner ℂ (Q z) (z'-Q z') = 0) →
      ‖inner ℂ x y - (t : ℂ)*(inner ℂ p y + inner ℂ x (Q y) + inner ℂ x r) +
        (2/3 : ℂ)*(t : ℂ)^2*(inner ℂ p (Q y) + inner ℂ p r + inner ℂ (Q x) r) -
        (1/3 : ℂ)*(t : ℂ)^3*inner ℂ p (Q r)‖ ≤ Real.exp (t-1)) :
    Real.exp (-t) * ‖-2*q n + 2*(∑ i ∈ Ico 1 n, q i*q (n-i)) -
      (4/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j)) +
      (2/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), ∑ k ∈ Ico 1 (n-i-j),
        q i*q j*q k*q (n-i-j-k))‖ ≤ 2/Real.exp 1 := by
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2
    (fun i => (Real.sqrt (w i) : ℂ) * u i ^ j)
  have ip (a b : ℕ) (hab : a ≤ b) : inner ℂ (v a) (v b) = q (b-a) :=
    (KrzyzSparse.weighted_monomial_inner w u hw hu a b hab).trans (hq _).symm
  have q0 : q 0 = t := by simp [hq, ← hmass]
  have nv (i : ℕ) : ‖v i‖^2 = t := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ip i i le_rfl, Nat.sub_self, q0]
    exact Complex.ofReal_re t
  let x := v 0
  let y := v n
  let p := project v (layer q n 1) t x
  let r := project v (layer q n 3) t y
  let Q := project v (layer q n 2) t
  have hh := bound x y p r Q (nv 0) (nv n)
    (project_ortho v t ht ip q0 1 x x) (project_ortho v t ht ip q0 3 y y)
    (project_ortho v t ht ip q0 2)
  have hq1 : inner ℂ x y = q n := by simpa [x,y] using ip 0 n (Nat.zero_le n)
  have hq2 : (t : ℂ)*(inner ℂ p y + inner ℂ x (Q y) + inner ℂ x r) =
      ∑ i ∈ Ico 1 n, q i*q (n-i) := by
    simp only [mul_add]
    exact (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (proj_single_left v t ht ip 1) (proj_single_right v t ht ip 2))
      (proj_single_right v t ht ip 3)).trans (single_sum q n hs)
  have hq3 : (t : ℂ)^2*(inner ℂ p (Q y) + inner ℂ p r + inner ℂ (Q x) r) =
      ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j) := by
    simp only [mul_add]
    exact (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (proj_double v t ht ip 1 2 (by decide)) (proj_double v t ht ip 1 3 (by decide)))
      (proj_double v t ht ip 2 3 (by decide))).trans (double_increments q n hs)
  have hq4 := (proj_triple v t ht ip (n := n)).trans (triple_increments q n hs)
  change (t : ℂ)^3*inner ℂ p (Q r) = _ at hq4
  let z := inner ℂ x y - (t : ℂ)*(inner ℂ p y + inner ℂ x (Q y) + inner ℂ x r) +
    (2/3 : ℂ)*(t : ℂ)^2*(inner ℂ p (Q y) + inner ℂ p r + inner ℂ (Q x) r) -
    (1/3 : ℂ)*(t : ℂ)^3*inner ℂ p (Q r)
  rw [← hq1, ← hq2, ← hq3, ← hq4]
  have eq : -2*inner ℂ x y + 2*((t : ℂ)*(inner ℂ p y + inner ℂ x (Q y) + inner ℂ x r)) -
      (4/3 : ℂ)*((t : ℂ)^2*(inner ℂ p (Q y) + inner ℂ p r + inner ℂ (Q x) r)) +
      (2/3 : ℂ)*((t : ℂ)^3*inner ℂ p (Q r)) = (-2 : ℂ)*z := by dsimp [z]; ring
  rw [eq,norm_mul]
  norm_num only [norm_neg,Complex.norm_ofNat]
  calc
    Real.exp (-t) * (2 * ‖z‖) ≤ Real.exp (-t) * (2 * Real.exp (t-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (Real.exp_pos _).le
    _ = 2 / Real.exp 1 := by
      rw [mul_left_comm, ← Real.exp_add, show -t+(t-1) = -1 by ring, Real.exp_neg, div_eq_mul_inv]

end KrzyzFour

end

section

namespace KrzyzFour

set_option maxHeartbeats 1800000 in
theorem small_gram_cert (x : ℝ) (hx : 0 ≤ x) (hupper : x ≤ 1) :
    0 ≤ ((1:ℝ)) + (1)*(1-x) ∧
    0 ≤ ((1:ℝ)) - (1)*(1-x) ∧
    0 ≤ (((1:ℝ)) + (1)*1) ∧
    0 ≤ (((1:ℝ)) + (1)*(1-2*(x)+2*(x)^2/3)) ∧
    0 ≤ (((1:ℝ)) + (1)*1)*(((1:ℝ)) + (1)*(1-2*(x)+2*(x)^2/3))-((1)*(1-x) + (1)*(1-(x)))^2 ∧
    0 ≤ (((1:ℝ)) - (1)*1) ∧
    0 ≤ (((1:ℝ)) - (1)*(1-2*(x)+2*(x)^2/3)) ∧
    0 ≤ (((1:ℝ)) - (1)*1)*(((1:ℝ)) - (1)*(1-2*(x)+2*(x)^2/3))-((1)*(1-x) - (1)*(1-(x)))^2 ∧
    0 ≤ (((1:ℝ)) + (1)*(1-(x))) ∧
    0 ≤ (((1:ℝ)) + (1)*(1-3*(x)+2*(x)^2-(x)^3/3)) ∧
    0 ≤ (((1:ℝ)) + (1)*(1-(x)))*(((1:ℝ)) + (1)*(1-3*(x)+2*(x)^2-(x)^3/3))-((1)*(1-x) + (1)*(1-2*(x)+2*(x)^2/3))^2 ∧
    0 ≤ (((1:ℝ)) - (1)*(1-(x))) ∧
    0 ≤ (((1:ℝ)) - (1)*(1-3*(x)+2*(x)^2-(x)^3/3)) ∧
    0 ≤ (((1:ℝ)) - (1)*(1-(x)))*(((1:ℝ)) - (1)*(1-3*(x)+2*(x)^2-(x)^3/3))-((1)*(1-x) - (1)*(1-2*(x)+2*(x)^2/3))^2 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · have hright : 0 ≤ 1-x := by linarith
    rw [show ((1:ℝ)) + (1)*(1-x) = 2*(1-x) + 1*x by ring]
    positivity
  · rw [show ((1:ℝ)) - (1)*(1-x) = 1*x by ring]
    positivity
  · rw [show (((1:ℝ)) + (1)*1) = 2 by ring]
    positivity
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) + (1)*(1-2*(x)+2*(x)^2/3)) = (6*(1-x)^2 + 6*x*(1-x) + 2*x^2) / 3 by ring]
    positivity
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) + (1)*1)*(((1:ℝ)) + (1)*(1-2*(x)+2*(x)^2/3))-((1)*(1-x) + (1)*(1-(x)))^2 = (12*x*(1-x) + 4*x^2) / 3 by ring]
    positivity
  · rw [show (((1:ℝ)) - (1)*1) = 0 by ring]
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) - (1)*(1-2*(x)+2*(x)^2/3)) = (6*x*(1-x) + 4*x^2) / 3 by ring]
    positivity
  · rw [show (((1:ℝ)) - (1)*1)*(((1:ℝ)) - (1)*(1-2*(x)+2*(x)^2/3))-((1)*(1-x) - (1)*(1-(x)))^2 = 0 by ring]
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) + (1)*(1-(x))) = 2*(1-x) + 1*x by ring]
    positivity
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) + (1)*(1-3*(x)+2*(x)^2-(x)^3/3)) = (6*(1-x)^3 + 9*x*(1-x)^2 + 6*x^2*(1-x) + 2*x^3) / 3 by ring]
    positivity
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) + (1)*(1-(x)))*(((1:ℝ)) + (1)*(1-3*(x)+2*(x)^2-(x)^3/3))-((1)*(1-x) + (1)*(1-2*(x)+2*(x)^2/3))^2 = (36*x*(1-x)^3 + 66*x^2*(1-x)^2 + 36*x^3*(1-x) + 5*x^4) / 9 by ring]
    positivity
  · rw [show (((1:ℝ)) - (1)*(1-(x))) = 1*x by ring]
    positivity
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) - (1)*(1-3*(x)+2*(x)^2-(x)^3/3)) = (9*x*(1-x)^2 + 12*x^2*(1-x) + 4*x^3) / 3 by ring]
    positivity
  · have hright : 0 ≤ 1-x := by linarith
    rw [show (((1:ℝ)) - (1)*(1-(x)))*(((1:ℝ)) - (1)*(1-3*(x)+2*(x)^2-(x)^3/3))-((1)*(1-x) - (1)*(1-2*(x)+2*(x)^2/3))^2 = (18*x^2*(1-x)^2 + 30*x^3*(1-x) + 11*x^4) / 9 by ring]
    positivity

set_option maxHeartbeats 1800000 in
theorem mid_gram_cert (x : ℝ) (hx : 0 ≤ x) (hupper : x ≤ 3) :
    0 ≤ (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(-x/3) ∧
    0 ≤ (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(-x/3) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*1) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3)) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*1)*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3))-((1+x)*(-x/3) + (1+x)*(1-(1+x)))^2 ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*1) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-2*(1+x)+2*(1+x)^2/3)) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*1)*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-2*(1+x)+2*(1+x)^2/3))-((1+x)*(-x/3) - (1+x)*(1-(1+x)))^2 ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-(1+x))) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3)) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-(1+x)))*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3))-((1+x)*(-x/3) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3))^2 ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-(1+x))) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3)) ∧
    0 ≤ ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-(1+x)))*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3))-((1+x)*(-x/3) - (1+x)*(1-2*(1+x)+2*(1+x)^2/3))^2 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · rw [show (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(-x/3) = (720 + 480*x + 120*x^2 + 120*x^3 + 30*x^4 + 6*x^5 + 1*x^6) / 720 by ring]
    positivity
  · rw [show (1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(-x/3) = (720 + 960*x + 600*x^2 + 120*x^3 + 30*x^4 + 6*x^5 + 1*x^6) / 720 by ring]
    positivity
  · rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*1) = (1440 + 1440*x + 360*x^2 + 120*x^3 + 30*x^4 + 6*x^5 + 1*x^6) / 720 by ring]
    positivity
  · rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3)) = (480 + 360*x^2 + 600*x^3 + 30*x^4 + 6*x^5 + 1*x^6) / 720 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*1)*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3))-((1+x)*(-x/3) + (1+x)*(1-(1+x)))^2 = (25600*(3-x)^12 + 384000*x*(3-x)^11 + 2457600*x^2*(3-x)^10 + 8684800*x^3*(3-x)^9 + 18648000*x^4*(3-x)^8 + 27823680*x^5*(3-x)^7 + 42614880*x^6*(3-x)^6 + 85793760*x^7*(3-x)^5 + 151894620*x^8*(3-x)^4 + 180845800*x^9*(3-x)^3 + 133738512*x^10*(3-x)^2 + 56231556*x^11*(3-x) + 10404067*x^12) / 10203667200 by ring]
    positivity
  · rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*1) = (360*x^2 + 120*x^3 + 30*x^4 + 6*x^5 + 1*x^6) / 720 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-2*(1+x)+2*(1+x)^2/3)) = (320*(3-x)^6 + 3360*x*(3-x)^5 + 13080*x^2*(3-x)^4 + 21880*x^3*(3-x)^3 + 16770*x^4*(3-x)^2 + 5826*x^5*(3-x) + 1139*x^6) / 174960 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*1)*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-2*(1+x)+2*(1+x)^2/3))-((1+x)*(-x/3) - (1+x)*(1-(1+x)))^2 = (12800*x^2*(3-x)^10 + 185600*x^3*(3-x)^9 + 1195200*x^4*(3-x)^8 + 4303680*x^5*(3-x)^7 + 9454560*x^6*(3-x)^6 + 13082400*x^7*(3-x)^5 + 11270580*x^8*(3-x)^4 + 5626680*x^9*(3-x)^3 + 1349424*x^10*(3-x)^2 + 136172*x^11*(3-x) + 58529*x^12) / 3401222400 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-(1+x))) = (80*(3-x)^6 + 480*x*(3-x)^5 + 840*x^2*(3-x)^4 + 520*x^3*(3-x)^3 + 390*x^4*(3-x)^2 + 822*x^5*(3-x) + 593*x^6) / 58320 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3)) = (160*(3-x)^6 + 1440*x*(3-x)^5 + 8040*x^2*(3-x)^4 + 26360*x^3*(3-x)^3 + 37170*x^4*(3-x)^2 + 21666*x^5*(3-x) + 4339*x^6) / 174960 by ring]
    positivity
  · by_cases h1 : x ≤ 1
    · have hright : 0 ≤ 1-x := by linarith
      rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-(1+x)))*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3))-((1+x)*(-x/3) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3))^2 = (288000*(1-x)^12 + 3340800*x*(1-x)^11 + 17308800*x^2*(1-x)^10 + 52790400*x^3*(1-x)^9 + 105285600*x^4*(1-x)^8 + 144684000*x^5*(1-x)^7 + 141628080*x^6*(1-x)^6 + 102269280*x^7*(1-x)^5 + 57518340*x^8*(1-x)^4 + 26785800*x^9*(1-x)^3 + 10180416*x^10*(1-x)^2 + 2677284*x^11*(1-x) + 338329*x^12) / 518400 by ring]
      positivity
    by_cases h2 : x ≤ 2
    · have hleft : 0 ≤ x-1 := by linarith
      have hright : 0 ≤ 2-x := by linarith
      rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-(1+x)))*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3))-((1+x)*(-x/3) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3))^2 = (338329*(2-x)^12 + 5442612*(x-1)*(2-x)^11 + 40599024*(x-1)^2*(2-x)^10 + 183279080*(x-1)^3*(2-x)^9 + 553399620*(x-1)^4*(2-x)^8 + 1172618976*(x-1)^5*(2-x)^7 + 1784509488*(x-1)^6*(2-x)^6 + 1963658976*(x-1)^7*(2-x)^5 + 1550292960*(x-1)^8*(2-x)^4 + 856327040*(x-1)^9*(2-x)^3 + 314084736*(x-1)^10*(2-x)^2 + 68656128*(x-1)^11*(2-x) + 6758656*(x-1)^12) / 518400 by ring]
      positivity
    have hleft : 0 ≤ x-2 := by linarith
    have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-(1+x)))*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) + (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3))-((1+x)*(-x/3) + (1+x)*(1-2*(1+x)+2*(1+x)^2/3))^2 = (6758656*(3-x)^12 + 93551616*(x-2)*(3-x)^11 + 587935104*(x-2)^2*(3-x)^10 + 2216254080*(x-2)^3*(3-x)^9 + 5574125280*(x-2)^4*(3-x)^8 + 9838303008*(x-2)^5*(3-x)^7 + 12466722288*(x-2)^6*(3-x)^6 + 11390503392*(x-2)^7*(3-x)^5 + 7411649220*(x-2)^8*(3-x)^4 + 3324177720*(x-2)^9*(3-x)^3 + 963027936*(x-2)^10*(3-x)^2 + 157917996*(x-2)^11*(3-x) + 10489329*(x-2)^12) / 518400 by ring]
    positivity
  · rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-(1+x))) = (720 + 1440*x + 1080*x^2 + 120*x^3 + 30*x^4 + 6*x^5 + 1*x^6) / 720 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3)) = (320*(3-x)^6 + 2880*x*(3-x)^5 + 8520*x^2*(3-x)^4 + 8440*x^3*(3-x)^3 + 5490*x^4*(3-x)^2 + 7746*x^5*(3-x) + 4979*x^6) / 174960 by ring]
    positivity
  · have hright : 0 ≤ 3-x := by linarith
    rw [show ((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-(1+x)))*((1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720) - (1+x)*(1-3*(1+x)+2*(1+x)^2-(1+x)^3/3))-((1+x)*(-x/3) - (1+x)*(1-2*(1+x)+2*(1+x)^2/3))^2 = (70400*(3-x)^12 + 1459200*x*(3-x)^11 + 13449600*x^2*(3-x)^10 + 72233600*x^3*(3-x)^9 + 249300000*x^4*(3-x)^8 + 575825760*x^5*(3-x)^7 + 904573200*x^6*(3-x)^6 + 972252000*x^7*(3-x)^5 + 724649220*x^8*(3-x)^4 + 398900600*x^9*(3-x)^3 + 187661136*x^10*(3-x)^2 + 76439628*x^11*(3-x) + 17466281*x^12) / 30611001600 by ring]
    positivity

set_option maxHeartbeats 1800000 in
theorem tail_gram_cert (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(-(x+3)/2) ∧
    0 ≤ (20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(-(x+3)/2) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*1) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3)) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*1)*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3))-((4+x)*(-(x+3)/2) + (4+x)*(1-(4+x)))^2 ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*1) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-2*(4+x)+2*(4+x)^2/3)) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*1)*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-2*(4+x)+2*(4+x)^2/3))-((4+x)*(-(x+3)/2) - (4+x)*(1-(4+x)))^2 ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-(4+x))) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3)) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-(4+x)))*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3))-((4+x)*(-(x+3)/2) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3))^2 ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-(4+x))) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3)) ∧
    0 ≤ ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-(4+x)))*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3))-((4+x)*(-(x+3)/2) - (4+x)*(1-2*(4+x)+2*(4+x)^2/3))^2 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · rw [show (20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(-(x+3)/2) = (84 + 99*x + 57*x^2 + 20*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show (20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(-(x+3)/2) = (156 + 141*x + 63*x^2 + 20*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*1) = (144 + 126*x + 60*x^2 + 20*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3)) = (208 + 222*x + 96*x^2 + 24*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*1)*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3))-((4+x)*(-(x+3)/2) + (4+x)*(1-(4+x)))^2 = (18288 + 44568*x + 48363*x^2 + 31898*x^3 + 14903*x^4 + 5100*x^5 + 1260*x^6 + 220*x^7 + 25*x^8) / 36 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*1) = (96 + 114*x + 60*x^2 + 20*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-2*(4+x)+2*(4+x)^2/3)) = (32 + 18*x + 24*x^2 + 16*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*1)*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-2*(4+x)+2*(4+x)^2/3))-((4+x)*(-(x+3)/2) - (4+x)*(1-(4+x)))^2 = (1776 + 3864*x + 5619*x^2 + 5866*x^3 + 4255*x^4 + 2100*x^5 + 740*x^6 + 180*x^7 + 25*x^8) / 36 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-(4+x))) = (48 + 78*x + 54*x^2 + 20*x^3 + 5*x^4) / 6 by ring]
    positivity
  · by_cases h1 : x ≤ 1
    · have hright : 0 ≤ 1-x := by linarith
      rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3)) = (112*(1-x)^4 + 494*x*(1-x)^3 + 804*x^2*(1-x)^2 + 574*x^3*(1-x) + 155*x^4) / 6 by ring]
      positivity
    by_cases h2 : x ≤ 2
    · have hleft : 0 ≤ x-1 := by linarith
      have hright : 0 ≤ 2-x := by linarith
      rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3)) = (155*(2-x)^4 + 666*(x-1)*(2-x)^3 + 1080*(x-1)^2*(2-x)^2 + 794*(x-1)^3*(2-x) + 228*(x-1)^4) / 6 by ring]
      positivity
    have hleft : 0 ≤ x-2 := by linarith
    rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3)) = (228 + 118*(x-2) + 66*(x-2)^2 + 24*(x-2)^3 + 3*(x-2)^4) / 6 by ring]
    positivity
  · by_cases h1 : x ≤ 1
    · have hright : 0 ≤ 1-x := by linarith
      rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-(4+x)))*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3))-((4+x)*(-(x+3)/2) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3))^2 = (2672*(1-x)^8 + 23896*x*(1-x)^7 + 91811*x^2*(1-x)^6 + 197176*x^3*(1-x)^5 + 257598*x^4*(1-x)^4 + 208204*x^5*(1-x)^3 + 100735*x^6*(1-x)^2 + 26400*x^7*(1-x) + 2875*x^8) / 36 by ring]
      positivity
    by_cases h2 : x ≤ 2
    · have hleft : 0 ≤ x-1 := by linarith
      have hright : 0 ≤ 2-x := by linarith
      rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-(4+x)))*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3))-((4+x)*(-(x+3)/2) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3))^2 = (2875*(2-x)^8 + 19600*(x-1)*(2-x)^7 + 53135*(x-1)^2*(2-x)^6 + 71016*(x-1)^3*(2-x)^5 + 47658*(x-1)^4*(2-x)^4 + 21048*(x-1)^5*(2-x)^3 + 22387*(x-1)^6*(2-x)^2 + 21972*(x-1)^7*(2-x) + 7596*(x-1)^8) / 36 by ring]
      positivity
    have hleft : 0 ≤ x-2 := by linarith
    rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-(4+x)))*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) + (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3))-((4+x)*(-(x+3)/2) + (4+x)*(1-2*(4+x)+2*(4+x)^2/3))^2 = (7596 + 38796*(x-2) + 81271*(x-2)^2 + 77238*(x-2)^3 + 40923*(x-2)^4 + 13232*(x-2)^5 + 2636*(x-2)^6 + 300*(x-2)^7 + 15*(x-2)^8) / 36 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-(4+x))) = (192 + 162*x + 66*x^2 + 20*x^3 + 5*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3)) = (128 + 194*x + 126*x^2 + 40*x^3 + 7*x^4) / 6 by ring]
    positivity
  · rw [show ((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-(4+x)))*((20*(1 + x + x^2/2 + x^3/6 + x^4/24)) - (4+x)*(1-3*(4+x)+2*(4+x)^2-(4+x)^3/3))-((4+x)*(-(x+3)/2) - (4+x)*(1-2*(4+x)+2*(4+x)^2/3))^2 = (9200 + 27480*x + 39267*x^2 + 32870*x^3 + 18155*x^4 + 6952*x^5 + 1876*x^6 + 340*x^7 + 35*x^8) / 36 by ring]
    positivity

end KrzyzFour

end

section

namespace KrzyzFour

private theorem lift_gram (w E M y a b d : ℝ) (hw : 0<w) (hE : E≤w*M)
    (ha : 0≤E+w*a) (hd : 0≤E+w*d) (hdet : 0≤(E+w*a)*(E+w*d)-(w*y+w*b)^2) :
    0≤M+a ∧ 0≤M+d ∧ (y+b)^2≤(M+a)*(M+d) := by
  have hl : E+w*a ≤ w*(M+a) := by linarith only [hE]
  have hr : E+w*d ≤ w*(M+d) := by linarith only [hE]
  have hleft := nonneg_of_mul_nonneg_right (ha.trans hl) hw
  have hright := nonneg_of_mul_nonneg_right (hd.trans hr) hw
  refine ⟨hleft, hright, ?_⟩
  apply le_of_mul_le_mul_left (a := w^2) _ (sq_pos_of_pos hw)
  nlinarith only [hdet, mul_le_mul hl hr hd (ha.trans hl)]

/-- Diagonal majorants may be increased simultaneously in all four matrices. -/
private theorem assemble (w E M y a b d : ℝ) (hw : 0<w) (hE : E≤w*M)
    (h : 0≤E+w*y ∧ 0≤E-w*y ∧
      0≤E+w*1 ∧ 0≤E+w*b ∧ 0≤(E+w*1)*(E+w*b)-(w*y+w*a)^2 ∧
      0≤E-w*1 ∧ 0≤E-w*b ∧ 0≤(E-w*1)*(E-w*b)-(w*y-w*a)^2 ∧
      0≤E+w*a ∧ 0≤E+w*d ∧ 0≤(E+w*a)*(E+w*d)-(w*y+w*b)^2 ∧
      0≤E-w*a ∧ 0≤E-w*d ∧ 0≤(E-w*a)*(E-w*d)-(w*y-w*b)^2) :
    let ok := fun a b d : ℝ => 0≤M+a ∧ 0≤M+d ∧ (y+b)^2≤(M+a)*(M+d) ∧
      0≤M-a ∧ 0≤M-d ∧ (y-b)^2≤(M-a)*(M-d)
    |y|≤M ∧ ok 1 a b ∧ ok a b d := by
  rcases h with ⟨yl,yu,c1,c2,c3,c4,c5,c6,d1,d2,d3,d4,d5,d6⟩
  have nc := lift_gram w E M y (-1) (-a) (-b) hw hE
  have nd := lift_gram w E M y (-a) (-b) (-d) hw hE
  simp only [mul_neg, ← sub_eq_add_neg, mul_one] at nc nd c4 c6
  obtain ⟨c7,c8,c9⟩ := lift_gram w E M y 1 a b hw hE c1 c2 c3
  obtain ⟨d7,d8,d9⟩ := lift_gram w E M y a b d hw hE d1 d2 d3
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ⟨c7,c8,c9,nc c4 c5 c6⟩, ⟨d7,d8,d9,nd d4 d5 d6⟩⟩
  · apply le_of_mul_le_mul_left (a := w) _ hw
    linarith only [yl,hE]
  · apply le_of_mul_le_mul_left (a := w) _ hw
    linarith only [yu,hE]

/-- A common Gram majorant for both real symmetric moment matrices. The
off-diagonal entry is explicit on the three mass intervals. -/
theorem gram_four (t : ℝ) (ht : 0<t) :
    let M := Real.exp (t-1)/t
    let c1 := 1-t
    let c2 := 1-2*t+2*t^2/3
    let c3 := 1-3*t+2*t^2-t^3/3
    let ok := fun a b d y : ℝ => 0≤M+a ∧ 0≤M+d ∧ (y+b)^2≤(M+a)*(M+d) ∧
      0≤M-a ∧ 0≤M-d ∧ (y-b)^2≤(M-a)*(M-d)
    ∃ y : ℝ, |y|≤M ∧ ok 1 c1 c2 y ∧ ok c1 c2 c3 y := by
  dsimp only
  have hmul : t*(Real.exp (t-1)/t) = Real.exp (t-1) := by field_simp
  by_cases hs : t≤1
  · refine ⟨1-t, assemble 1 1 _ _ _ _ _ (by norm_num) ?_ (small_gram_cert t ht.le hs)⟩
    rw [one_mul, le_div_iff₀ ht, one_mul]
    linarith only [Real.add_one_le_exp (t-1)]
  by_cases hm : t≤4
  · let x := t-1
    have hx : 0≤x := by dsimp [x]; linarith
    have hx' : x≤3 := by dsimp [x]; linarith
    have he := Real.sum_le_exp_of_nonneg hx 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    have cert := mid_gram_cert x hx hx'
    rw [show 1+x=t by dsimp [x]; ring] at cert
    refine ⟨-x/3, assemble t _ _ _ _ _ _ ht ?_ cert⟩
    rw [hmul]
    linarith only [he]
  · let x := t-4
    have hx : 0≤x := by dsimp [x]; linarith
    have he := Real.sum_le_exp_of_nonneg hx 5
    have hthree := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at he hthree
    have hex : Real.exp 3 * Real.exp x = Real.exp (t-1) := by
      rw [← Real.exp_add, show 3+x=t-1 by dsimp [x]; ring]
    have cert := tail_gram_cert x hx
    rw [show 4+x=t by dsimp [x]; ring] at cert
    refine ⟨-(x+3)/2, assemble t _ _ _ _ _ _ ht ?_ cert⟩
    rw [hmul, ← hex]
    apply le_trans (mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤20))
      (mul_le_mul_of_nonneg_right (by linarith only [hthree]) (Real.exp_pos x).le)
    linarith only [he]

end KrzyzFour

end

section

namespace KrzyzFour
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The sesquilinear form of a real symmetric two-by-two matrix on H ⊕ H. -/
noncomputable def gramForm (a b d : ℝ) (x u y v : H) : ℂ :=
  (a:ℂ)*inner ℂ x y + (b:ℂ)*(inner ℂ x v + inner ℂ u y) + (d:ℂ)*inner ℂ u v

private noncomputable def mixed (a b : ℝ) (x u : H) : H := (a:ℂ) • x + (b:ℂ) • u

private theorem gram_factor (a b d : ℝ) (x u y v : H) :
    (a:ℂ) * gramForm a b d x u y v =
      inner ℂ (mixed a b x u) (mixed a b y v) + ((a*d-b^2 : ℝ):ℂ)*inner ℂ u v := by
  simp only [mixed, gramForm, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_pow]
  ring

private theorem gram_self_factor (a b d : ℝ) (x u : H) :
    a*(gramForm a b d x u x u).re =
      ‖mixed a b x u‖^2 + (a*d-b^2)*‖u‖^2 := by
  have h := congrArg Complex.re (gram_factor a b d x u x u)
  have hx : (inner ℂ (mixed a b x u) (mixed a b x u)).re = ‖mixed a b x u‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hu : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, sub_zero, hx, hu] using h

private theorem inner_young (x y : H) : 2*‖inner ℂ x y‖ ≤ ‖x‖^2 + ‖y‖^2 := by
  nlinarith only [norm_inner_le_norm (𝕜 := ℂ) x y, sq_nonneg (‖x‖-‖y‖)]

private theorem gram_young (a b d : ℝ) (x u y v : H)
    (ha : 0≤a) (hd : 0≤d) (hdet : b^2≤a*d) :
    2*‖gramForm a b d x u y v‖ ≤ (gramForm a b d x u x u).re +
      (gramForm a b d y v y v).re := by
  by_cases az : a=0
  · subst a
    have bz : b=0 := by nlinarith [sq_nonneg b]
    subst b
    simp only [gramForm, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hu : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    have hv : (inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hu,hv]
    nlinarith only [mul_le_mul_of_nonneg_left (inner_young u v) hd]
  have apos : 0<a := lt_of_le_of_ne ha (Ne.symm az)
  have hq : 0≤a*d-b^2 := sub_nonneg.mpr hdet
  have h := norm_add_le (inner ℂ (mixed a b x u) (mixed a b y v))
      (((a*d-b^2 : ℝ):ℂ)*inner ℂ u v)
  rw [← gram_factor, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hq] at h
  apply le_of_mul_le_mul_left (a := a) _ apos
  nlinarith only [h, inner_young (mixed a b x u) (mixed a b y v),
    mul_le_mul_of_nonneg_left (inner_young u v) hq,
    gram_self_factor a b d x u, gram_self_factor a b d y v]

private theorem energies_sum (M z a b d : ℝ) (x u : H) :
    (gramForm (M+a) (z+b) (M+d) x u x u).re +
    (gramForm (M-a) (z-b) (M-d) x u x u).re = 2*(gramForm M z M x u x u).re := by
  simp only [gramForm, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- When both M ± C are positive semidefinite, the C-form is controlled
by the M-energies of its two arguments. The matrix M has equal diagonals. -/
theorem common_young (M z a b d : ℝ) (x u y v : H)
    (hp : 0≤M+a ∧ 0≤M+d ∧ (z+b)^2≤(M+a)*(M+d) ∧
      0≤M-a ∧ 0≤M-d ∧ (z-b)^2≤(M-a)*(M-d)) :
    2*‖gramForm a b d x u y v‖ ≤ (gramForm M z M x u x u).re +
      (gramForm M z M y v y v).re := by
  rcases hp with ⟨p1,p2,p3,m1,m2,m3⟩
  have fplus := gram_young (M+a) (z+b) (M+d) x u y v p1 p2 p3
  have fminus := gram_young (M-a) (z-b) (M-d) x u y v m1 m2 m3
  have h := norm_sub_le (gramForm (M+a) (z+b) (M+d) x u y v)
    (gramForm (M-a) (z-b) (M-d) x u y v)
  have he : gramForm (M+a) (z+b) (M+d) x u y v -
      gramForm (M-a) (z-b) (M-d) x u y v = (2:ℂ)*gramForm a b d x u y v := by
    simp only [gramForm, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [he, norm_mul, Complex.norm_ofNat] at h
  linarith only [h, fplus, fminus, energies_sum M z a b d x u, energies_sum M z a b d y v]

theorem split_inner (Q : H →ₗ[ℂ] H) (hQ : ∀ u v, inner ℂ (Q u) (v-Q v) = 0) (u v : H) :
    inner ℂ (u-Q u) (v-Q v) + inner ℂ (Q u) (Q v) = inner ℂ u v := by
  have hs : inner ℂ (u-Q u) (Q v) = 0 := inner_eq_zero_symm.mpr (hQ v u)
  calc
    _ = inner ℂ ((u-Q u)+Q u) ((v-Q v)+Q v) := by
      rw [inner_add_left, inner_add_right, inner_add_right, hs, hQ, add_zero, zero_add]
    _ = _ := by rw [sub_add_cancel, sub_add_cancel]

private theorem split_gram (Q : H →ₗ[ℂ] H) (hQ : ∀ u v, inner ℂ (Q u) (v-Q v) = 0)
    (a b d : ℝ) (x u y v : H) :
    gramForm a b d (x-Q x) (u-Q u) (y-Q y) (v-Q v) +
      gramForm a b d (Q x) (Q u) (Q y) (Q v) = gramForm a b d x u y v := by
  unfold gramForm
  linear_combination (a:ℂ)*split_inner Q hQ x y +
    (b:ℂ)*split_inner Q hQ x v + (b:ℂ)*split_inner Q hQ u y + (d:ℂ)*split_inner Q hQ u v

private theorem endpoint_energy (M z t : ℝ) (x p : H) (hx : ‖x‖^2=t)
    (ho : inner ℂ p (x-p)=0) :
    (gramForm M z M (x-p) p (x-p) p).re = M*t := by
  have hs : inner ℂ (x-p) p = 0 := inner_eq_zero_symm.mpr ho
  have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x-p) ho
  simp only [add_sub_cancel, ← sq, hx] at hsum
  have hx' : (inner ℂ (x-p) (x-p)).re = ‖x-p‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hp' : (inner ℂ p p).re = ‖p‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [gramForm, ho, hs, add_zero, mul_zero, Complex.add_re, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero, hx', hp']
  linear_combination -M*hsum

/-- The two channel energies add to the energy of the original orthogonal
endpoint pair. The common Gram correlation therefore cancels exactly. -/
theorem four_channels (t : ℝ) (ht : 0<t) (x y p r : H) (Q : H →ₗ[ℂ] H)
    (hx : ‖x‖^2=t) (hy : ‖y‖^2=t)
    (hpx : inner ℂ p (x-p) = 0) (hry : inner ℂ r (y-r) = 0)
    (hQ : ∀ u v, inner ℂ (Q u) (v-Q v) = 0) :
    let a := 1-t
    let b := 1-2*t+2*t^2/3
    let d := 1-3*t+2*t^2-t^3/3
    ‖gramForm 1 a b ((x-p)-Q (x-p)) (p-Q p) ((y-r)-Q (y-r)) (r-Q r) +
      gramForm a b d (Q (x-p)) (Q p) (Q (y-r)) (Q r)‖ ≤ Real.exp (t-1) := by
  intro a b d
  let M := Real.exp (t-1)/t
  obtain ⟨z,_,hc,hd⟩ := gram_four t ht
  have hl := common_young M z 1 a b ((x-p)-Q (x-p)) (p-Q p)
    ((y-r)-Q (y-r)) (r-Q r) hc
  have hr := common_young M z a b d (Q (x-p)) (Q p) (Q (y-r)) (Q r) hd
  have energy (u v : H) (hu : ‖u‖^2=t) (ho : inner ℂ v (u-v)=0) :
      (gramForm M z M ((u-v)-Q (u-v)) (v-Q v) ((u-v)-Q (u-v)) (v-Q v)).re +
      (gramForm M z M (Q (u-v)) (Q v) (Q (u-v)) (Q v)).re = Real.exp (t-1) := by
    rw [← Complex.add_re, split_gram Q hQ, endpoint_energy M z t u v hu ho]
    exact div_mul_cancel₀ _ ht.ne'
  have htri := norm_add_le (gramForm 1 a b ((x-p)-Q (x-p)) (p-Q p)
    ((y-r)-Q (y-r)) (r-Q r)) (gramForm a b d (Q (x-p)) (Q p) (Q (y-r)) (Q r))
  linarith only [htri,hl,hr,energy x p hx hpx,energy y r hy hry]

end KrzyzFour

end

section

namespace KrzyzFour
open scoped InnerProductSpace
open Finset

theorem channels_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℝ) (x y p r : H) (Q : H →ₗ[ℂ] H) (hQ : ∀ u v, inner ℂ (Q u) (v-Q v) = 0) :
    let a := 1-t
    let b := 1-2*t+2*t^2/3
    let d := 1-3*t+2*t^2-t^3/3
    gramForm 1 a b ((x-p)-Q (x-p)) (p-Q p) ((y-r)-Q (y-r)) (r-Q r) +
      gramForm a b d (Q (x-p)) (Q p) (Q (y-r)) (Q r) =
      inner ℂ x y - (t:ℂ)*(inner ℂ p y + inner ℂ x (Q y) + inner ℂ x r) +
        (2/3:ℂ)*(t:ℂ)^2*(inner ℂ p (Q y) + inner ℂ p r + inner ℂ (Q x) r) -
        (1/3:ℂ)*(t:ℂ)^3*inner ℂ p (Q r) := by
  intro a b d
  have compl (s v : H) : inner ℂ (s-Q s) (v-Q v) =
      inner ℂ s v - inner ℂ (Q s) (Q v) := eq_sub_of_add_eq (split_inner Q hQ s v)
  have leftQ (s v : H) : inner ℂ s (Q v) = inner ℂ (Q s) (Q v) := by
    have h := inner_eq_zero_symm.mpr (hQ v s)
    rwa [inner_sub_left, sub_eq_zero] at h
  have rightQ (s v : H) : inner ℂ (Q s) v = inner ℂ (Q s) (Q v) := by
    have h := hQ s v
    rwa [inner_sub_right, sub_eq_zero] at h
  rw [leftQ x y, leftQ p y, rightQ x r, leftQ p r]
  simp only [gramForm, compl]
  simp only [map_sub, inner_sub_left, inner_sub_right,
    a,b,d,Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem quartic_bound {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (ht : 0 < t) (hmass : ∑ i, w i = t)
    (hq : ∀ j, q j = ∑ i, (w i : ℂ)*u i^j) (hs : Sparse4 q n) :
    Real.exp (-t) * ‖-2*q n + 2*(∑ i ∈ Ico 1 n, q i*q (n-i)) -
      (4/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j)) +
      (2/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), ∑ k ∈ Ico 1 (n-i-j),
        q i*q j*q k*q (n-i-j-k))‖ ≤ 2/Real.exp 1 := by
  apply quartic_of_bilinear w u t q hw hu ht hmass hq hs
  intro x y p r Q hx hy hpx hry hQ
  rw [← channels_eq t x y p r Q hQ]
  exact four_channels t ht x y p r Q hx hy hpx hry hQ

end KrzyzFour

end

section

namespace KrzyzSeries
open Finset PowerSeries

theorem standard_four (n : ℕ) (q : ℕ → ℂ) (hn : 0 < n) :
    coeff n (∑ k ∈ range (4+1), C ((-2:ℂ)^k/k.factorial) *
      (PowerSeries.mk (fun j => if j=0 then 0 else q j))^k) =
    -2*q n + 2*(∑ i ∈ Ico 1 n, q i*q (n-i)) -
      (4/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), q i*q j*q (n-i-j)) +
      (2/3 : ℂ)*(∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 (n-i), ∑ k ∈ Ico 1 (n-i-j),
        q i*q j*q k*q (n-i-j-k)) := by
  change coeff n (∑ k ∈ range (4+1), C ((-2:ℂ)^k/k.factorial)*(moments q)^k) = _
  have hq : coeff n (moments q) = q n := by rw [moments, coeff_mk, if_neg hn.ne']
  simp only [sum_range_succ, sum_range_zero, zero_add, map_add, coeff_C_mul, pow_zero,
    coeff_one, if_neg hn.ne', pow_one]
  norm_num [Nat.factorial]
  rw [hq, quadratic, cubic, quartic]
  ring

end KrzyzSeries

theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m hn _ w u hw hu t q hmass _ hs
  have ht : 0 < t := by
    have hnn : 0 ≤ t := Finset.sum_nonneg (fun i _ => hw i)
    by_contra! hh
    have hz := le_antisymm hh hnn
    rw [hz, zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  rw [KrzyzSeries.standard_four n q (by omega)]
  exact KrzyzFour.quartic_bound w u t q hw hu ht rfl (fun _ => rfl) hs

end
