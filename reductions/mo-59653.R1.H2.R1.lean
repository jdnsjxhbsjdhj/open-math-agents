import OMAReductions.R_mo_59653_R1

-- Reduction mo-59653.R1.H2.R1 of step mo-59653.R1.H2
-- Credit: @winsid96

/-
# Count primes with a zero in one offset class

For each prime p > 3, Z p is the set of offsets d with 2d+2 < p and
vanishing residue in the formula of @UlteriorAI (mo-59653.R1).
Call p active if this set is nonempty. Both questions concern primes
up to x, with *no* prescribed value of N or of the offset within a class.

For a fixed N the relevant offset 2p-1-N is 1-N modulo 4 for every
eligible prime. Thus the two estimates give at most π(floor(2N/3))/7
bad primes. The elementary Chebyshev upper bound suffices to finish.

Heuristic only. Taking about p/2 independent trials of chance 1/p
would predict active fraction 1-exp(-1/2), about 0.393. A single class
would meet about (1-exp(-1/8))/(1-exp(-1/2)) ≈ 0.299 of active primes.
Both bounds below remain open.
-/

namespace OMA.R_mo_59653_R1_H2_R1
open Finset
open Filter Real

lemma upperPrimes : ∀ᶠ x : ℕ in atTop,
    (Nat.primeCounting x : ℝ) * log x ≤ 7/5 * x := by
  have h := Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1/100 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with x hx h2
  rw [Nat.floor_natCast] at hx
  have hlog : 0 < log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have h4 : log 4 + 1/100 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [log_two_lt_d9]
  exact ((le_div_iff₀ hlog).mp hx).trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg x))

lemma countTransfer (N x z : ℕ) (hn : 2^64 ≤ N)
    (hl : N ≤ 2*x) (hu : 3*x ≤ 2*N)
    (piUpper : (Nat.primeCounting x : ℝ) * log x ≤ 7/5 * x)
    (hz : 7*z ≤ Nat.primeCounting x) :
    z < 2 + N / (5 * Nat.log 2 N) := by
  let k := Nat.log 2 N
  have hk : 64 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hx : 0 < x := by omega
  have lowlog : 67/100 * (k:ℝ) ≤ log x := by
    have hpow : 2^k ≤ 2*x := (Nat.pow_log_le_self 2 (by omega : N ≠ 0)).trans hl
    have he := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
      (by exact_mod_cast hpow : (2:ℝ)^k ≤ 2*x)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at he
    linarith only [he, (show (64:ℝ) ≤ k by exact_mod_cast hk), log_two_lt_d9,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k)]
  have hg : (z:ℝ) * (5 * k) ≤ N := by
    have hzh : (7:ℝ)*z ≤ Nat.primeCounting x := by exact_mod_cast hz
    have hl' : 0 ≤ log x := Real.log_nonneg (by exact_mod_cast hx)
    have hu' : (3:ℝ)*x ≤ 2*N := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_right hzh hl',
      mul_le_mul_of_nonneg_left lowlog (Nat.cast_nonneg z), piUpper, hu',
      (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hd : z ≤ N / (5*k) := (Nat.le_div_iff_mul_le (by omega : 0 < 5*k)).mpr
    (by exact_mod_cast hg)
  change z < 2 + N / (5*k)
  omega

/-- At most three sevenths of the primes have any zero at an eligible offset. -/
def H1 : Prop :=
  let Z := fun p : ℕ => (range p).filter fun d => 2*d + 2 < p ∧
    ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ range d, (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹ = 0
  ∃ M : ℕ, ∀ x ≥ M,
    7 * ((Nat.primesLE x).filter fun p => 3 < p ∧ (Z p).Nonempty).card ≤
      3 * Nat.primeCounting x

/-- No one offset class modulo four meets more than a third of the active primes.
A prime can contribute to several classes. -/
def H2 : Prop :=
  let Z := fun p : ℕ => (range p).filter fun d => 2*d + 2 < p ∧
    ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ range d, (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹ = 0
  ∃ M : ℕ, ∀ x ≥ M, ∀ r : ℕ, r < 4 →
    3 * ((Nat.primesLE x).filter fun p => 3 < p ∧
      ((Z p).filter fun d => d % 4 = r).Nonempty).card ≤
      ((Nat.primesLE x).filter fun p => 3 < p ∧ (Z p).Nonempty).card

lemma classOfOffset (N p : ℕ) (hp : p.Prime) (h3 : 3 < p) (hl : N < 2*p) :
    (2*p-1-N) % 4 = (1 + 3*N) % 4 := by
  have := hp.eq_two_or_odd
  omega

theorem main : H1 → H2 → OMA.R_mo_59653_R1.H2 := by
  intro ha hb
  obtain ⟨M,hM⟩ := ha
  obtain ⟨L,hL⟩ := hb
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp upperPrimes
  refine ⟨2^64 + 3*(M+L+K), ?_⟩
  intro N hN
  let x := 2*N/3
  have hl : N ≤ 2*x := by unfold x; omega
  have hu : 3*x ≤ 2*N := by unfold x; omega
  let r := (1+3*N) % 4
  have hm := hM x (by omega)
  have hb' := hL x (by omega) r (Nat.mod_lt _ (by decide))
  apply countTransfer N x _ (by omega) hl hu (hK x (by omega))
  let Z := fun p : ℕ => (range p).filter fun d => 2*d + 2 < p ∧
    ((((3 : ℤ)^p - 3) / (p : ℤ) : ℤ) : ZMod p) +
      6 * ∑ i ∈ range d, (-4 * (3 : ZMod p)⁻¹)^(i + 1) *
        (((i + 1 : ℕ) : ZMod p) * (Nat.centralBinom (i + 1) : ZMod p))⁻¹ = 0
  let C := (Nat.primesLE x).filter fun p => 3 < p ∧
    ((Z p).filter fun d => d % 4 = r).Nonempty
  have hC : 7*C.card ≤ Nat.primeCounting x := by
    change 3 * C.card ≤ _ at hb'
    omega
  refine le_trans (Nat.mul_le_mul_left 7 (card_le_card ?_)) hC
  intro p hp
  obtain ⟨_, hpr, hlo, hhi, hz⟩ := mem_filter.mp hp
  have h3 : 3 < p := by omega
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by unfold x; omega, hpr⟩, h3,
    2*p-1-N, mem_filter.mpr ⟨?_,classOfOffset N p hpr h3 hlo⟩⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hz⟩

end OMA.R_mo_59653_R1_H2_R1
