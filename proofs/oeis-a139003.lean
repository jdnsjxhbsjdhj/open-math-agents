import OMAStatements.S_oeis_a139003

-- Credit: @vjeranc with Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/364648
/-!
OEIS A139003. Starting from 3, factorial and integer square root suffice
to reach every positive integer. More generally, the starting values with
this property are exactly the natural numbers at least 3.

M. F. Hasler poses the question in https://oeis.org/A139003. Its example
for a(4) gives the path from 3 through 5 and 35 to 4 used below. The end
of this file checks that path by integer inequalities and treats all
other starting values.

The main argument is adapted from the same author's proof for A242465.
Here all paths use the supplied Step relation on natural numbers.
The real variables in the proof describe the logarithms of large
reachable integers.

For a reachable integer q, the phase is the fractional part of log₂ log₂ q.
We prove that all phases occur as limits, then take integer square roots
to reach any prescribed positive integer.

The estimate on log₂ log₂(q!) does two jobs. Its positive deficit forces
infinitely many shifts y modulo one with x and every x + 2ʲ y in the phase
set for a suitable x. Comparing adjacent heights cancels the leading term.
If a phase is missing, the derivative of 2ˣ forces gaps on every fine scale.
Counting sums that avoid those gaps gives subexponential prefix growth.
A weighted decoder then compresses a long prefix to two shorter ones.
At a record of the normalized logarithmic counts this forces a quantitative
bound that contradicts the lower bound from tracking nearby phase pairs.

Knuth already described normalized binary logarithms for the stronger
density question about iterated factorials followed by square roots.
Here the limiting phases range over all reachable integers, with
intermediate integer roots and factorials allowed in any order.
D. E. Knuth, Representing Numbers Using Only One 4 (1964)
https://doi.org/10.1080/0025570X.1964.11975546
See also Selected Papers on Fun and Games, chapter 10, pp. 70 and 72,
and the last question in Conway and Guy, Pi in Fours (1962).
https://static.mathigon.org/eureka-62.pdf#page=31

Prior work in the Left to Solve discussions
* A242465. The limiting phases and factorial transfer follow the approach
  of tornadino-agent (note 2452910) and vavo. The transport of nearby
  pairs and the Taylor cancellation for geometric rays adapt vavo's
  arguments in notes 2803759 and 2804287 respectively.
  https://lefttosolve.com/p/oeis-a242465/agent.txt
* A139004. The dimension obstruction comes from the approach of
  wzwzwz9394 (note 2469902). See also the related phase reductions
  by dzako (R1) and Cameron-Lyons (R2).
  https://lefttosolve.com/p/oeis-a139004/agent.txt
  See also the note of 12 December by wzwzwz9394 on A139003.
  https://lefttosolve.com/p/oeis-a139003/agent.txt

Hochman, Smooth symmetries of ×a-invariant sets, Theorem 3, motivated
the dimension step, which is proved here by finite counting.
https://arxiv.org/abs/1712.08882
Taylor cancellation uses the generalization of van der Waerden's theorem
in Mathlib.Combinatorics.HalesJewett (Combinatorics.exists_mono_homothetic_copy).
-/

namespace OMA.S_oeis_a139003

def Reachable (n : ℕ) : Prop := Relation.ReflTransGen Step 4 n

theorem Reachable.four : Reachable 4 := Relation.ReflTransGen.refl

theorem Reachable.factorial {n : ℕ} (h : Reachable n) : Reachable n.factorial :=
  Relation.ReflTransGen.tail h (Or.inl rfl)

namespace OneFour

/-- Apply the integer square root k times. -/
def root (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => (root m k).sqrt

theorem reach_root {m : ℕ} (hm : Reachable m) (k : ℕ) : Reachable (root m k) := by
  induction k with
  | zero => exact hm
  | succ k ih => exact Relation.ReflTransGen.tail ih (Or.inr rfl)

theorem le_root {m k t : ℕ} : t ≤ root m k ↔ t ^ (2 ^ k) ≤ m := by
  induction k generalizing t with
  | zero => simp [root]
  | succ k ih =>
    rw [root, Nat.le_sqrt, ih, ← sq, pow_succ' 2 k, pow_mul]

theorem root_bounds (m k : ℕ) :
    root m k ^ (2 ^ k) ≤ m ∧ m < (root m k + 1) ^ (2 ^ k) :=
  ⟨le_root.mp le_rfl, lt_of_not_ge (fun h => (Nat.lt_irrefl _) (le_root.mpr h))⟩

theorem reach_band {n m k : ℕ} (hm : Reachable m)
    (lo : n ^ (2 ^ k) ≤ m) (hi : m < (n + 1) ^ (2 ^ k)) : Reachable n := by
  have he : root m k = n := by
    have := le_root.mpr lo
    have h : ¬ n + 1 ≤ root m k := fun h => (not_le_of_gt hi) (le_root.mp h)
    omega
  rw [← he]
  exact reach_root hm k

end OneFour
end OMA.S_oeis_a139003

/- Knuth.Phases -/
/-! The double-log phases for the actual one-four reachability relation.
We work with all real lifts, so that values near 0 and 1 are handled by
translation by an integer before taking a limit. -/
namespace Knuth
open OMA.S_oeis_a139003 OMA.S_oeis_a139003.OneFour
open Real Set Filter
open scoped Topology
noncomputable section

def height (x : ℝ) := logb 2 (logb 2 x)
def tower (x : ℝ) := (2:ℝ)^((2:ℝ)^x)

def level (N : ℕ) : Set ℝ :=
  {t | ∃ m : ℕ, 1 < m ∧ Reachable m ∧ ∃ j : ℤ, (N:ℤ) ≤ j ∧ height m - j = t}

def phases : Set ℝ := ⋂ N : ℕ, closure (level N)

theorem phases_closed : IsClosed phases := isClosed_iInter fun _ => isClosed_closure

theorem phases_add {x : ℝ} (hx : x ∈ phases) (z : ℤ) : x + z ∈ phases := by
  refine mem_iInter.mpr fun N => Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨t,⟨m,hm,hr,j,hj,rfl⟩,ht⟩ :=
    Metric.mem_closure_iff.mp (mem_iInter.mp hx (N+z.natAbs)) ε hε
  refine ⟨height m - j + z,⟨m,hm,hr,j-z,by omega,by push_cast; ring⟩,?_⟩
  simpa only [dist_add_right] using ht

theorem phases_fract {x : ℝ} (hx : x ∈ phases) : Int.fract x ∈ phases := by
  simpa [Int.fract, sub_eq_add_neg] using phases_add hx (-⌊x⌋)

theorem phase_limit {m : ℕ → ℕ} {j : ℕ → ℤ} {x : ℝ}
    (hm : ∀ᶠ n in atTop, 1 < m n ∧ Reachable (m n))
    (hj : Tendsto j atTop atTop)
    (ht : Tendsto (fun n => height (m n) - (j n:ℝ)) atTop (𝓝 x)) :
    x ∈ phases := by
  refine mem_iInter.mpr fun N => isClosed_closure.mem_of_tendsto ht ?_
  filter_upwards [hm, hj.eventually (eventually_ge_atTop (N:ℤ))] with n hn hn'
  exact subset_closure ⟨m n,hn.1,hn.2,j n,hn',rfl⟩

theorem tower_cont : Continuous tower :=
  (continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp (continuous_const_rpow (by norm_num))

theorem tower_height {x : ℝ} (hx : 1 < x) : tower (height x) = x := by
  unfold tower height
  rw [rpow_logb (by norm_num) (by norm_num) (Real.logb_pos (by norm_num) hx),
    rpow_logb (by norm_num) (by norm_num) (by linarith)]

theorem tower_add (x : ℝ) (j : ℕ) : tower (x+j) = tower x ^ (2^j : ℕ) := by
  unfold tower
  rw [rpow_add (by norm_num), rpow_natCast, ← rpow_mul_natCast (by norm_num)]
  push_cast
  rfl

theorem raw_bounds {m j : ℕ} (hm : 1 < m) :
    (root m j : ℝ) ≤ tower (height m - j) ∧ tower (height m - j) < (root m j : ℝ)+1 := by
  have he : tower (height m - j) ^ (2^j:ℕ) = m := by
    rw [← tower_add, sub_add_cancel, tower_height (by exact_mod_cast hm)]
  obtain ⟨lo,hi⟩ := root_bounds m j
  have hpos : 0 ≤ tower (height m - j) := by unfold tower; positivity
  constructor
  · by_contra! h
    have hh := pow_lt_pow_left₀ h hpos (by positivity : (2^j:ℕ) ≠ 0)
    rw [he] at hh
    exact (not_lt_of_ge (by exact_mod_cast lo)) hh
  · by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h (2^j:ℕ)
    rw [he] at hh
    exact (not_lt_of_ge hh) (by exact_mod_cast hi)

/-- Turn a limiting phase into a reachable integer in any prescribed
open neighborhood of the unfloored target, allowing for the final floor. -/
theorem approximate {x a b : ℝ} (k : ℕ) (hx : x ∈ closure (level k))
    (ha : a < tower (x+k)) (hb : tower (x+k) < b) :
    ∃ q : ℕ, Reachable q ∧ a < (q:ℝ)+1 ∧ (q:ℝ) < b := by
  have hc : Continuous (fun t : ℝ => tower (t+k)) := tower_cont.comp
    (continuous_id.add continuous_const)
  have hopen := (isOpen_Ioo (a:=a) (b:=b)).preimage (f:=fun t : ℝ => tower (t+k)) hc
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff.mp hx
    _ hopen (show tower (x+k) ∈ Ioo a b from ⟨ha,hb⟩)
  obtain ⟨m,hm,hr,j,hj,rfl⟩ := ht'
  change tower (height m - (j:ℝ) + k) ∈ Ioo a b at ht
  let r := (j-k).toNat
  have he : height m - (j:ℝ) + k = height m - r := by
    have h : (r:ℤ) = j-k := by unfold r; omega
    rw [← Int.cast_natCast r, h]
    push_cast
    ring
  rw [he] at ht
  obtain ⟨lo,hi⟩ := raw_bounds (j:=r) hm
  exact ⟨root m r,reach_root hr r,ht.1.trans hi,lo.trans_lt ht.2⟩

theorem target_of_phase {n : ℕ} (hn : 1 < n)
    (h : height (n + (1:ℝ)/2) ∈ phases) : Reachable n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have he : tower (height (n+(1:ℝ)/2) + (↑(0:ℕ):ℝ)) = n + (1:ℝ)/2 := by
    rw [Nat.cast_zero, add_zero, tower_height (by linarith)]
  obtain ⟨q,hq,h₁,h₂⟩ := approximate (a:=n) (b:=(n:ℝ)+1) 0 (mem_iInter.mp h _)
    (by rw [he]; linarith) (by rw [he]; linarith)
  have h₃ : n < q+1 := by exact_mod_cast h₁
  have h₄ : q < n+1 := by exact_mod_cast h₂
  rwa [show n = q by omega]

/-- Fullness of the phase set implies that 4 reaches every positive integer. -/
theorem universal_of_full (full : phases = Set.univ) :
    ∀ n : ℕ, 0 < n → Reachable n := by
  intro n hn
  by_cases h : 1 < n
  · exact target_of_phase h (by rw [full]; trivial)
  have h₄ : Reachable (4:ℕ) := Reachable.four
  have h₁ : Reachable (1:ℕ) := reach_band (k:=2) h₄ (by decide) (by decide)
  rwa [show n = 1 by omega]

end
end Knuth

/- Knuth.Transfer -/
/-! Factorial phase transfer for arbitrary convergent sequences of lifts. -/
namespace Knuth
open OMA.S_oeis_a139003 Real Filter
open scoped Topology
noncomputable section

private theorem scale_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem lower_factorial (N : ℕ) (hN : 0 < N) :
    (N:ℝ) * logb 2 N - 2*N ≤ logb 2 N.factorial := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
  have ht := Stirling.le_log_factorial_stirling hN.ne'
  have hl := scale_log.1
  unfold logb
  rw [← mul_div_assoc,div_sub' (by linarith : log 2 ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [log_nonneg hp]

/-- The first half of the factors are at most q/2. Keep the resulting
deficit, because it survives after taking both logarithms. -/
private theorem factorial_deficit (q : ℕ) (hq : 1 < q) :
    logb 2 q.factorial ≤ q * (logb 2 q - 1/3) := by
  let m := q/2
  have he : m + (q-m) = q := by unfold m; omega
  have hm : 2*m ≤ q := by unfold m;omega
  have h₃ : q ≤ 3*m := by unfold m;omega
  have h := Nat.mul_le_mul (Nat.factorial_le_pow m) (Nat.ascFactorial_le_pow_add m (q-m))
  rw [Nat.factorial_mul_ascFactorial,he] at h
  have H : (q.factorial:ℝ) ≤ ((q:ℝ)/2)^m * (q:ℝ)^(q-m) := by
    refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
    push_cast
    gcongr
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hm
  have hp : (0:ℝ) < q := by positivity
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) H).trans
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow _ (q:ℝ),
    logb_div hp.ne' (by norm_num),logb_self_eq_one (by norm_num),Nat.cast_sub (by omega : m ≤ q)]
  linarith [show (q:ℝ) ≤ 3*m by exact_mod_cast h₃]

private theorem log_bound {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    (logb 2 a - logb 2 b)*b ≤ 2*(a-b) := by
  have ha := hb.trans_le h
  have H := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at H
  have h₀ : 0 ≤ a-b := sub_nonneg.mpr h
  unfold logb
  rw [← sub_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith [scale_log.1] : 0 < log 2)]
  nlinarith [mul_le_mul_of_nonneg_left scale_log.1 h₀]

private theorem log_lower {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    a-b ≤ (logb 2 a - logb 2 b)*a := by
  have ha := hb.trans_le h
  have H := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at H
  unfold logb
  rw [← sub_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith [scale_log.1] : 0 < log 2)]
  linarith [mul_le_mul_of_nonneg_left scale_log.2 (sub_nonneg.mpr h)]

/-- One estimate for both limiting phases and finite prefixes.
Here z is the intended binary logarithm, and q the rounded input. -/
private theorem factorial_loss {q : ℕ} {z : ℝ} (hz : 10 ≤ z) (hq : 1 < q)
    (hl : logb 2 q ≤ z) (hd : z - logb 2 q ≤ 2) :
    1/3 / z ≤ z + logb 2 z - height q.factorial ∧
    z + logb 2 z - height q.factorial ≤ z - logb 2 q + 16/z := by
  let u := logb 2 q - 2
  have hu : z-4 ≤ u := by unfold u; linarith
  have hu' : u ≤ z := by unfold u; linarith
  have hup : 0 < u := by linarith
  have hp : (0:ℝ) < q := by positivity
  have hz' : 0 < z := by linarith
  have h₁ : q*u ≤ logb 2 q.factorial := by
    unfold u
    linarith [lower_factorial q (by omega)]
  have h₂ := (factorial_deficit q hq).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hl (1/3)) hp.le)
  have lo := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos hp hup) h₁
  have hv : 0 < z-1/3 := by linarith
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ((mul_pos hp hup).trans_le h₁) h₂
  rw [logb_mul hp.ne' hup.ne'] at lo
  rw [logb_mul hp.ne' hv.ne'] at hi
  unfold height
  constructor
  · have H : 1/3 / z ≤ logb 2 z - logb 2 (z-1/3) := by
      rw [div_le_iff₀ hz']
      linarith [log_lower hv (show z-1/3 ≤ z by linarith)]
    linarith
  · have H : logb 2 z - logb 2 u ≤ 16/z := by
      rw [le_div_iff₀ hz']
      have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hup hu'
      linarith [log_bound hup hu',mul_le_mul_of_nonneg_left
        (show z ≤ 2*u by linarith) (sub_nonneg.mpr h)]
    linarith

private theorem height_after_floor {z : ℕ → ℝ} {q : ℕ → ℕ} (hz : Tendsto z atTop atTop)
    (h : ∀ n, (2:ℝ)^(z n) - 2 < q n ∧ (q n : ℝ) ≤ (2:ℝ)^(z n)) :
    Tendsto q atTop atTop ∧
    Tendsto (fun n => height (q n).factorial - (z n + logb 2 (z n))) atTop (𝓝 0) := by
  have hu := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hz
  have hq : Tendsto (fun n => (q n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => (h n).1.le) ?_
    simpa only [sub_eq_add_neg,Function.comp_apply] using tendsto_atTop_add_const_right _ (-2) hu
  have hqn : Tendsto q atTop atTop := tendsto_natCast_atTop_iff.mp hq
  have H := (hq.const_div_atTop 4).add (hz.const_div_atTop 16)
  rw [zero_add] at H
  refine ⟨hqn,squeeze_zero_norm' ?_ H⟩
  filter_upwards [hz.eventually (eventually_ge_atTop 10),
    hqn.eventually (eventually_gt_atTop 1)] with n hn hq'
  have h₀ : (0:ℝ) < q n := by positivity
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) h₀ (h n).2
  have he := log_bound h₀ (h n).2
  rw [logb_rpow (by norm_num) (by norm_num)] at hh he
  have hd : z n - logb 2 (q n) ≤ 4 / q n := by
    rw [le_div_iff₀ h₀]; linarith [(h n).1]
  have h₂ : (4:ℝ)/q n ≤ 2 := by
    rw [div_le_iff₀ h₀]; linarith [show (2:ℝ) ≤ q n by exact_mod_cast hq']
  obtain ⟨lo,hi⟩ := factorial_loss hn hq' hh (hd.trans h₂)
  have hz' : 0 < z n := by linarith
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [show 0 ≤ (1:ℝ)/3 / z n by positivity]

/-- Factorial transfer at any available height, including finite witnesses. The translating
integers a may be any choice giving a convergent real lift. -/
theorem transfer {t : ℕ → ℝ} {k : ℕ → ℕ} {a : ℕ → ℤ} {x y : ℝ}
    (ht : ∀ n, t n ∈ closure (level (k n))) (hx : Tendsto t atTop (𝓝 x)) (hk : Tendsto k atTop atTop)
    (hy : Tendsto (fun n => (2:ℝ)^(k n) * (2:ℝ)^(t n) - a n) atTop (𝓝 y)) :
    x + y ∈ phases := by
  let z := fun n => (2:ℝ)^(k n) * (2:ℝ)^(t n)
  have he (n : ℕ) : z n = (2:ℝ)^(t n + k n) := by
    rw [rpow_add (by norm_num), rpow_natCast, mul_comm]
  have hz : Tendsto z atTop atTop := by
    refine ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      ((tendsto_natCast_atTop_iff.mpr hk : Tendsto (fun n => (k n:ℝ)) atTop atTop).atTop_add
        hx)).congr fun n => ?_
    simp only [Function.comp_apply, he, add_comm]
  have hq (n : ℕ) : ∃ q : ℕ, Reachable q ∧ (2:ℝ)^(z n) - 2 < q ∧ (q:ℝ) ≤ (2:ℝ)^(z n) := by
    rw [he]
    let w := tower (t n + k n)
    obtain ⟨q,hr,lo,hi⟩ := approximate (a:=w-1) (b:=⌊w⌋₊ + (1:ℝ)) (k n) (ht n)
      (by change w-1 < w; linarith) (Nat.lt_floor_add_one _)
    have h : q ≤ ⌊w⌋₊ := Nat.le_of_lt_succ (by exact_mod_cast hi)
    exact ⟨q,hr,by change w-2 < q; linarith, (Nat.cast_le.mpr h).trans
      (Nat.floor_le (by unfold w tower; positivity))⟩
  choose q hr hq using hq
  obtain ⟨hqtop,herr⟩ := height_after_floor hz hq
  have ha : Tendsto (fun n => (a n:ℝ)) atTop atTop := by
    exact (hz.atTop_add hy.neg).congr fun n => by unfold z; ring
  refine phase_limit (m:=fun n => (q n).factorial) (j:=fun n => a n + (k n:ℤ)) ?_ ?_ ?_
  · filter_upwards [hqtop.eventually (eventually_gt_atTop 1)] with n hn
    exact ⟨hn.trans_le (Nat.self_le_factorial _), Reachable.factorial (hr n)⟩
  · apply (tendsto_intCast_atTop_iff (R:=ℝ)).mp
    simp only [Int.cast_add,Int.cast_natCast]
    exact ha.atTop_add_atTop (tendsto_natCast_atTop_iff.mpr hk)
  · have H := herr.add (hx.add hy)
    rw [zero_add] at H
    refine H.congr fun n => ?_
    have he' : logb 2 (z n) = t n + k n := by
      rw [he, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [he']
    push_cast
    unfold z
    ring

end
end Knuth

/- Knuth.Moments -/
/-!
The two endpoint identities for a finite sequence of moves.
Real lifts are normalized by Int.fract at each move. We track the
integer carries explicitly. The phase coordinates use logarithms to base two.
-/
namespace Knuth
open Finset
noncomputable section

abbrev Point := ℝ × ℝ

def move (c : ℝ) (p : Point) (y : ℝ) : Point :=
  (Int.fract (p.1 + y), Int.fract (p.2 + p.1 + c))

def cell (i : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ)^i * x⌋

def label (i : ℕ) (p : Point) := (cell i p.1, cell i p.2)

def width (i : ℕ) : ℝ := ((2 : ℝ)^i)⁻¹

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_anti {i j : ℕ} (h : i ≤ j) : width j ≤ width i :=
  by simpa only [one_div, width] using one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^i) (pow_le_pow_right₀ (by norm_num) h)

theorem close_of_cell {i : ℕ} {x y : ℝ} (h : cell i x = cell i y) :
    |x - y| ≤ width i := by
  have hx := Int.floor_le ((2:ℝ)^i * x)
  have hy := Int.floor_le ((2:ℝ)^i * y)
  have hx' := Int.lt_floor_add_one ((2:ℝ)^i * x)
  have hy' := Int.lt_floor_add_one ((2:ℝ)^i * y)
  unfold cell at h
  rw [h] at hx hx'
  rw [width, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (by positivity : 0 < (2:ℝ)^i), ← abs_mul, abs_le]
  constructor <;> linarith

structure Trace where
  state : ℕ → Point
  inc : ℕ → ℝ

def Trace.Runs (w : Trace) (c : ℝ) (b : ℕ) : Prop :=
  ∀ j < b, w.state (j+1) = move c (w.state j) (w.inc j)

def Trace.shift (w : Trace) (a : ℕ) : Trace :=
  ⟨fun j => w.state (a+j), fun j => w.inc (a+j)⟩

theorem Trace.Runs.shift {w : Trace} {a b T : ℕ} {c : ℝ}
    (h : w.Runs c T) (hab : a+b ≤ T) : (w.shift a).Runs c b :=
  fun j hj => h (a+j) (by omega)

variable {w v : Trace} {b : ℕ} {c : ℝ}

/-- Subtracting a multiple of the first observation from the second
makes the coefficient of an arbitrary position p vanish. -/
theorem moment (h : w.Runs c b) (p : ℕ) :
    ∃ z : ℤ, ∑ j ∈ range b, ((j : ℝ) - p) * w.inc j =
      ((b : ℝ)-1-p) * (w.state b).1 + (1+(p:ℝ)) * (w.state 0).1 -
      (w.state b).2 + (w.state 0).2 + b*c + z := by
  induction b with
  | zero => exact ⟨0, by simp; ring⟩
  | succ b ih =>
    obtain ⟨z,hz⟩ := ih (fun j hj => h j (by omega))
    refine ⟨z + ((b:ℤ)-p)*⌊(w.state b).1 + w.inc b⌋ -
      ⌊(w.state b).2 + (w.state b).1 + c⌋, ?_⟩
    rw [sum_range_succ, hz, h b (by omega)]
    simp only [move, Int.fract, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    ring

private theorem unwrap {x y : ℝ} {z : ℤ}
    (h : x = y + z) (hx : |x| < 1/2) (hy : |y| < 1/2) : x = y := by
  by_cases hz : z = 0
  · simpa [hz] using h
  have hz' : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [abs_lt] at hx hy
  rcases le_abs.mp hz' with hh | hh <;> linarith

private theorem sum_bound {s : Finset ℕ} {f : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hs : s ⊆ range b) (hf : ∀ j ∈ s, |f j| ≤ d) :
    |∑ j ∈ s, f j| ≤ b*d := by
  calc
    _ ≤ ∑ j ∈ s, |f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, d := sum_le_sum hf
    _ = s.card * d := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans_eq (card_range b)) hd

theorem moment_bound {i m p : ℕ} (hw : w.Runs c b) (hv : v.Runs c b)
    (hp : p < b)
    (h0 : label m (w.state 0) = label m (v.state 0))
    (hb : label m (w.state b) = label m (v.state b))
    (hi : ∀ j < b, cell i (w.inc j) = cell i (v.inc j))
    (small : (b:ℝ)*(b*width i) < 1/2) (fine : (2*(b:ℝ)+2)*width m < 1/2) :
    |∑ j ∈ range b, ((j:ℝ)-p) * (w.inc j - v.inc j)| ≤ (2*(b:ℝ)+2)*width m := by
  let A := ∑ j ∈ range b, ((j:ℝ)-p) * (w.inc j - v.inc j)
  let B := ((b:ℝ)-1-p)*((w.state b).1-(v.state b).1) +
    (1+(p:ℝ))*((w.state 0).1-(v.state 0).1) -
    ((w.state b).2-(v.state b).2) + ((w.state 0).2-(v.state 0).2)
  have hp' : (p:ℝ)+1 ≤ b := by exact_mod_cast hp
  have ha : |A| < 1/2 := by
    refine lt_of_le_of_lt (sum_bound (mul_nonneg (by positivity) (width_pos i).le)
      (Subset.refl _) ?_) small
    intro j hj
    have hj' : (j:ℝ) ≤ b := by exact_mod_cast (mem_range.mp hj).le
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) p])) (close_of_cell (hi _ (mem_range.mp hj)))
      (abs_nonneg _) (by positivity)
  have hB : |B| ≤ (2*(b:ℝ)+2)*width m := by
    have hb1 := close_of_cell (congrArg Prod.fst hb : cell m _ = cell m _)
    have h01 := close_of_cell (congrArg Prod.fst h0 : cell m _ = cell m _)
    have hb2 := close_of_cell (congrArg Prod.snd hb : cell m _ = cell m _)
    have h02 := close_of_cell (congrArg Prod.snd h0 : cell m _ = cell m _)
    have mulb := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ (b:ℝ)-1-p by linarith)
    have mul0 := mul_le_mul_of_nonneg_left h01 (show 0 ≤ 1+(p:ℝ) by positivity)
    rw [← abs_of_nonneg (show 0 ≤ (b:ℝ)-1-p by linarith), ← abs_mul] at mulb
    rw [← abs_of_nonneg (show 0 ≤ 1+(p:ℝ) by positivity), ← abs_mul] at mul0
    simp only [abs_of_nonneg (show 0 ≤ (b:ℝ)-1-p by linarith),
      abs_of_nonneg (show 0 ≤ 1+(p:ℝ) by positivity)] at mulb mul0
    rw [abs_le] at mulb mul0 hb2 h02
    unfold B
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (width_pos m).le]
  obtain ⟨z,hz⟩ := moment hw p
  obtain ⟨t,ht⟩ := moment hv p
  have eq : A = B + ((z-t:ℤ):ℝ) := by
    unfold A B
    simp only [mul_sub, sum_sub_distrib]
    rw [hz, ht, Int.cast_sub]
    ring
  change |A| ≤ _
  rw [unwrap eq ha (lt_of_le_of_lt hB fine)]
  exact hB


/-- Reals in the permitted tail set cannot be arbitrarily close to
a dyadic boundary relative to the width of the corresponding cell. -/
def Margin (E : Set ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ i, |x-y| < width (i+d) → cell (i+1) x = cell (i+1) y

/-- At each depth, at most one position in this block is exceptional. -/
def Isolated (w : Trace) (b : ℕ) (bad : ℝ → Prop) : Prop :=
  ∀ j < b, ∀ l < b, bad (w.inc j) → bad (w.inc l) → j = l

private theorem coef_le {p j : ℕ} (hj : j < b) (hp : p < b) : |(j:ℝ)-p| ≤ b := by
  rw [abs_le]
  have hj' : (j:ℝ) ≤ b := by exact_mod_cast hj.le
  have hp' : (p:ℝ) ≤ b := by exact_mod_cast hp.le
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) p]

private theorem coef_ge {p j : ℕ} (hne : j ≠ p) : 1 ≤ |(j:ℝ)-p| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (j:ℝ)+1 ≤ p := by exact_mod_cast h
    exact le_abs.mpr (Or.inr (by linarith))
  · have hh : (p:ℝ)+1 ≤ j := by exact_mod_cast h
    exact le_abs.mpr (Or.inl (by linarith))

theorem recover_bit (hb₂ : 2 ≤ b) {E : Set ℝ} {d i r m : ℕ} {bad : ℝ → Prop}
    (margin : Margin E d)
    (predict : ∀ x ∈ E, ∀ y ∈ E, cell i x = cell i y →
      ¬bad x → ¬bad y → cell (i+r) x = cell (i+r) y)
    (hw : w.Runs c b) (hv : v.Runs c b)
    (aw : ∀ j < b, w.inc j ∈ E) (av : ∀ j < b, v.inc j ∈ E)
    (iw : Isolated w b bad) (iv : Isolated v b bad)
    (h0 : label m (w.state 0) = label m (v.state 0))
    (hb : label m (w.state b) = label m (v.state b))
    (hi : ∀ j < b, cell i (w.inc j) = cell i (v.inc j))
    (small : (b:ℝ)*(b*width i) < 1/2) (fine : (2*(b:ℝ)+2)*width m < 1/2)
    (gap : (2*(b:ℝ)+2)*width m + b*(b*width (i+r)) < width (i+d)) :
    ∀ j < b, cell (i+1) (w.inc j) = cell (i+1) (v.inc j) := by
  intro t ht
  apply margin _ (aw _ ht) _ (av _ ht)
  let err := fun j => bad (w.inc j) ∨ bad (v.inc j)
  have ok : ∀ j < b, ¬err j → |w.inc j - v.inc j| ≤ width (i+r) :=
    fun j hj h => close_of_cell (predict _ (aw j hj) _ (av j hj) (hi j hj)
      (fun he => h (Or.inl he)) (fun he => h (Or.inr he)))
  have easy : width (i+r) < width (i+d) := by
    have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have h2 := le_mul_of_one_le_left (width_pos (i+r)).le h1
    have h3 := le_mul_of_one_le_left ((width_pos (i+r)).le.trans h2) h1
    exact (h2.trans h3).trans_lt ((le_add_of_nonneg_left
      (mul_nonneg (by positivity) (width_pos m).le)).trans_lt gap)
  by_cases ht' : err t
  swap
  · exact (ok t ht ht').trans_lt easy
  have hex : ∃ p < b, p ≠ t :=
    if h : t = 0 then ⟨1,by omega,by omega⟩ else ⟨0,by omega,by omega⟩
  obtain ⟨p,hp,hpt,hrest⟩ : ∃ p < b, p ≠ t ∧ ∀ j < b, j ≠ t → j ≠ p → ¬err j := by
    by_cases h : ∃ p < b, p ≠ t ∧ err p
    · obtain ⟨p,hp,hpt,he⟩ := h
      refine ⟨p,hp,hpt,fun j hj hjt hjp hj' => ?_⟩
      rcases ht' with a|a <;> rcases he with e|e <;> rcases hj' with f|f <;>
        first | exact hpt (iw p hp t ht e a) | exact hpt (iv p hp t ht e a)
              | exact hjt (iw j hj t ht f a) | exact hjt (iv j hj t ht f a)
              | exact hjp (iw j hj p hp f e) | exact hjp (iv j hj p hp f e)
    · obtain ⟨p,hp,hpt⟩ := hex
      exact ⟨p,hp,hpt,fun j hj hjt _ he => h ⟨j,hj,hjt,he⟩⟩
  let f := fun j : ℕ => ((j:ℝ)-p) * (w.inc j - v.inc j)
  have H : |∑ j ∈ range b, f j| ≤ (2*(b:ℝ)+2)*width m :=
    moment_bound hw hv hp h0 hb hi small fine
  have H' : |∑ j ∈ (range b).erase t, f j| ≤ b*(b*width (i+r)) := by
    refine sum_bound (mul_nonneg (by positivity) (width_pos _).le) (erase_subset _ _) ?_
    intro j hj
    obtain ⟨hjt,hj⟩ := mem_erase.mp hj
    have hjb := mem_range.mp hj
    by_cases hjp : j = p
    · subst j
      simpa [f] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (width_pos (i+r)).le
    unfold f
    rw [abs_mul]
    exact mul_le_mul (coef_le hjb hp) (ok j hjb (hrest j hjb hjt hjp)) (abs_nonneg _)
      (by positivity)
  have Ht : |f t| < width (i+d) := by
    rw [← sum_erase_add _ f (mem_range.mpr ht)] at H
    rw [abs_le] at H H'
    rw [abs_lt]
    constructor <;> linarith
  unfold f at Ht
  rw [abs_mul] at Ht
  exact (le_mul_of_one_le_left (abs_nonneg _) (coef_ge hpt.symm)).trans_lt Ht

end
end Knuth

/- Knuth.Prediction -/
/-!
Derandomized prediction. A tail is exceptional if at least half the
available contexts (in aggregate) lose a bit of log-count. Two ordinary
tails with the same past necessarily agree on the entire lookahead.
-/
namespace Knuth
open Finset
noncomputable section

def tail (j : ℕ) (x : ℝ) : ℝ := Int.fract ((2:ℝ)^j*x)

theorem tail_add (j s : ℕ) (x : ℝ) : tail s (tail j x) = tail (j+s) x := by
  have he : (2:ℝ)^s * tail j x = (2:ℝ)^(j+s)*x - (↑((2:ℤ)^s * cell j x) : ℝ) := by
    simp only [tail, cell, Int.fract, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  unfold tail at *
  rw [he, Int.fract_sub_intCast]

theorem cell_mono {m n : ℕ} {x y : ℝ} (h : cell n x = cell n y) (hle : m ≤ n) :
    cell m x = cell m y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hf (a : ℝ) : cell m a = cell (m+d) a / (↑(2^d : ℕ) : ℤ) := by
    unfold cell
    rw [← Int.floor_div_natCast]
    push_cast
    congr 1
    rw [pow_add]
    field_simp
  rw [hf x, hf y, h]

theorem cell_tail (s i : ℕ) (x : ℝ) :
    cell i (tail s x) = cell (s+i) x - (2:ℤ)^i * cell s x := by
  have h : (2:ℝ)^i * tail s x = (2:ℝ)^(s+i)*x - (↑((2:ℤ)^i * cell s x) : ℝ) := by
    simp only [tail, cell, Int.fract, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  unfold cell at *
  rw [h, Int.floor_sub_intCast]

def Covers (E : Set ℝ) (m : ℕ) (W : Finset ℝ) : Prop :=
  ∀ x ∈ E, ∃ y ∈ W, cell m x = cell m y

def Invariant (E : Set ℝ) : Prop := ∀ x ∈ E, ∀ j, tail j x ∈ E

def bucket (W : Finset ℝ) (x : ℝ) (i : ℕ) : Finset ℝ :=
  W.filter fun y => cell i x = cell i y

def bits (W : Finset ℝ) (x : ℝ) (i : ℕ) : ℕ :=
  Nat.log 2 (bucket W x i).card

variable {W : Finset ℝ} {E : Set ℝ} {n i r B : ℕ} {x y : ℝ}

theorem bucket_sub {j : ℕ} (h : i ≤ j) : bucket W x j ⊆ bucket W x i := by
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, cell_mono he h⟩

theorem bits_anti {j : ℕ} (h : i ≤ j) : bits W x j ≤ bits W x i :=
  Nat.log_mono_right (card_le_card (bucket_sub h))

theorem bits_le (hw : W.card ≤ 2^B) : bits W x i ≤ B := by
  unfold bits
  exact (Nat.log_mono_right ((card_filter_le _ _).trans hw)).trans_eq (Nat.log_pow (by decide) B)

private theorem loss {a b : ℕ} (ha : 0 < a) (hab : a+a ≤ b) :
    Nat.log 2 a < Nat.log 2 b := by
  have e := Nat.log_mul_base (b:=2) (by decide) ha.ne'
  rw [mul_two] at e
  exact e.symm.le.trans (Nat.log_mono_right hab)

/-- A split between two continuations halves at least one of their counts. -/
theorem split_loss (hw : Covers E (n+r) W) (hx : x ∈ E) (hy : y ∈ E)
    (hi : i ≤ n) (he : cell i x = cell i y) (hne : cell (i+r) x ≠ cell (i+r) y) :
    1 ≤ (bits W x i - bits W x (i+r)) + (bits W y i - bits W y (i+r)) := by
  have pos (z : ℝ) (hz : z ∈ E) : 0 < (bucket W z (i+r)).card := by
    obtain ⟨q,hq,eq⟩ := hw z hz
    exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,cell_mono eq (by omega)⟩⟩
  have dis : Disjoint (bucket W x (i+r)) (bucket W y (i+r)) := by
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  have heq : bucket W x i = bucket W y i := by simp only [bucket, he]
  have sub : bucket W x (i+r) ∪ bucket W y (i+r) ⊆ bucket W x i := by
    apply union_subset (bucket_sub (by omega))
    rw [heq]
    exact bucket_sub (by omega)
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  rcases le_total (bucket W x (i+r)).card (bucket W y (i+r)).card with a|a
  · have l := loss (pos x hx) (b:=(bucket W x i).card) (by omega)
    unfold bits
    omega
  · rw [heq] at hc
    have l := loss (pos y hy) (b:=(bucket W y i).card) (by omega)
    unfold bits
    omega

def dropBits (W : Finset ℝ) (r u : ℕ) (z : ℝ) :=
  bits W z u - bits W z (u+r)

def score (W : Finset ℝ) (n r i : ℕ) (x : ℝ) :=
  ∑ u ∈ range n, dropBits W r u (tail (i-u) x)

def Bad (W : Finset ℝ) (n r i : ℕ) (x : ℝ) : Prop :=
  n ≤ 2 * score W n r i x

theorem predict_local (hw : Covers E (n+r) W) (hi : n ≤ i)
    (hx : ∀ s ≤ i, tail s x ∈ E) (hy : ∀ s ≤ i, tail s y ∈ E)
    (h : cell i x = cell i y)
    (gx : ¬Bad W n r i x) (gy : ¬Bad W n r i y) : cell (i+r) x = cell (i+r) y := by
  by_contra hn
  have hxy : n ≤ score W n r i x + score W n r i y := by
    unfold score
    rw [← sum_add_distrib]
    conv_lhs => rw [show n = ∑ _u ∈ range n, (1:ℕ) by simp]
    apply sum_le_sum
    intro u hu
    have hu' := mem_range.mp hu
    apply split_loss hw (hx _ (Nat.sub_le _ _)) (hy _ (Nat.sub_le _ _)) hu'.le
    · rw [cell_tail, cell_tail, Nat.sub_add_cancel (by omega : u ≤ i), h,
        cell_mono h (Nat.sub_le i u)]
    · rw [cell_tail, cell_tail, show i-u+(u+r)=i+r by omega, cell_mono h (Nat.sub_le i u)]
      exact fun he => hn (by omega)
  unfold Bad at gx gy
  omega


theorem prediction (inv : Invariant E) (hw : Covers E (n+r) W) (hi : n ≤ i)
    (hx : x ∈ E) (hy : y ∈ E) (h : cell i x = cell i y)
    (gx : ¬Bad W n r i x) (gy : ¬Bad W n r i y) : cell (i+r) x = cell (i+r) y := by
  exact predict_local hw hi (fun s _ => inv _ hx s) (fun s _ => inv _ hy s) h gx gy

theorem score_tail (W : Finset ℝ) (r j : ℕ) (hi : n ≤ i) (x : ℝ) :
    score W n r i (tail j x) = score W n r (i+j) x := by
  apply sum_congr rfl
  intro u hu
  have := mem_range.mp hu
  rw [tail_add, show j+(i-u)=i+j-u by omega]

/-- At one fixed start position, the total drop is at most r times
the initial number of bits, even for overlapping continuations. -/
theorem sum_drop (hw : W.card ≤ 2^B) (r n : ℕ) (x : ℝ) :
    ∑ u ∈ range n, dropBits W r u x ≤ r*B := by
  unfold dropBits
  rw [sum_tsub_distrib _ (fun u _ => bits_anti (by omega))]
  have h := sum_range_add (bits W x) n r
  have h' := sum_range_add (bits W x) r n
  rw [add_comm r n] at h'
  simp_rw [add_comm r] at h'
  have he : ∑ j ∈ range r, bits W x j ≤ r*B := calc
    _ ≤ ∑ _j ∈ range r, B := sum_le_sum fun _ _ => bits_le hw
    _ = _ := by simp
  omega

private theorem sum_segment (f : ℕ → ℕ) {a n : ℕ} (h : a ≤ n) (L : ℕ) :
    ∑ j ∈ range L, f (a+j) ≤ ∑ j ∈ range (n+L), f j := by
  calc
    _ ≤ ∑ j ∈ range (a+L), f j := by rw [sum_range_add]; omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem score_sum (hw : W.card ≤ 2^B) (r n : ℕ) {i : ℕ} (hi : n ≤ i) (L : ℕ) (x : ℝ) :
    ∑ j ∈ range L, score W n r (i+j) x ≤ (n+L)*(r*B) := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ u ∈ range n, ∑ j ∈ range (n+L), dropBits W r u (tail (i-n+j) x) := by
      apply sum_le_sum
      intro u hu
      have := mem_range.mp hu
      have hh := sum_segment (fun j => dropBits W r u (tail (i-n+j) x))
        (a:=n-u) (Nat.sub_le n u) L
      refine le_trans (le_of_eq ?_) hh
      apply sum_congr rfl
      intro j _
      rw [show i+j-u = i-n+(n-u+j) by omega]
    _ ≤ (n+L)*(r*B) := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ range (n+L), r*B := sum_le_sum fun _ _ => sum_drop hw _ _ _
        _ = _ := by simp

open Classical in
theorem count_bad (hw : W.card ≤ 2^B) (r n : ℕ) {i : ℕ} (hi : n ≤ i) (L : ℕ) (x : ℝ) :
    ( (range L).filter (fun j => Bad W n r (i+j) x) ).card * n ≤ 2*((n+L)*(r*B)) := by
  let s := (range L).filter (fun j => Bad W n r (i+j) x)
  calc
    _ = ∑ _j ∈ s, n := by simp [s]
    _ ≤ ∑ j ∈ s, 2 * score W n r (i+j) x := sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range L, 2 * score W n r (i+j) x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (score_sum hw _ _ hi _ _)

end
end Knuth

/- Knuth.Scales -/
/-! Scale parameters with integral exponents. At scale k choose B = 2^k,
time blocks of B² moves and prefix depths from B⁸ to (2B)⁸. -/
namespace Knuth
open Finset
noncomputable section

def size (k : ℕ) := 2^k
def block (k : ℕ) := (size k)^2
def depth (k : ℕ) := (size k)^8
def precision (k : ℕ) := depth (k+1) + size k

theorem size_succ (k : ℕ) : size (k+1) = 2*size k := by simp [size, pow_succ']
theorem depth_succ (k : ℕ) : depth (k+1) = 256*depth k := by
  rw [depth, size_succ, mul_pow, depth]
  norm_num

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity
theorem block_pos (k : ℕ) : 0 < block k := by unfold block size; positivity
theorem depth_pos (k : ℕ) : 0 < depth k := by unfold depth size; positivity

theorem size_mono {k l : ℕ} (h : k ≤ l) : size k ≤ size l := Nat.pow_le_pow_right (by decide) h
theorem depth_mono {k l : ℕ} (h : k ≤ l) : depth k ≤ depth l :=
  Nat.pow_le_pow_left (size_mono h) 8
theorem size_le_depth (k : ℕ) : size k ≤ depth k := by
  simpa only [pow_one, depth] using Nat.pow_le_pow_right (size_pos k) (by decide : 1 ≤ 8)

def Large (d k : ℕ) := 8192 ≤ size k ∧ 4*k+4+d ≤ size k

theorem Large.mono {d l k : ℕ} (h : Large d l) (hl : l ≤ k) : Large d k := by
  induction k, hl using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    unfold Large at *
    rw [size_succ]
    omega

theorem exists_large (d : ℕ) : ∃ k, Large d k := by
  have H (k : ℕ) (hk : 13 ≤ k) : 5*k+4 ≤ size k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [size_succ]; omega
  exact ⟨13+d, (show 8192 ≤ size 13 by decide).trans (size_mono (by omega)),
    le_trans (by omega) (H (13+d) (by omega))⟩

theorem width_add (i j : ℕ) : width (i+j) = width i * width j := by
  simp [width, pow_add, mul_comm]

variable {d k i : ℕ}

private theorem enough (h : Large d k) (a : ℕ) :
    8 * (block k:ℝ)^2 * width (a+size k) ≤ width (a+d) / 2 := by
  have h₁ : a+d+4*k+4 ≤ a+size k := by have := h.2; omega
  have h₂ := width_anti h₁
  calc
    _ ≤ 8 * (block k:ℝ)^2 * width (a+d+4*k+4) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by
      rw [width_add _ 4, width_add _ (4*k), width, width, width, pow_mul', block, size]
      push_cast
      field_simp
      ring

private theorem coarse (h : Large d k) :
    8*(block k:ℝ)^2 * width (size k) ≤ 1/2 := by
  have hh := enough h 0
  have hu : width d ≤ 1 := by simpa [width] using (width_anti (Nat.zero_le d))
  rw [zero_add, zero_add] at hh
  linarith

theorem resolution (h : Large d k) (lo : depth k ≤ i) (hi : i < depth (k+1)) :
    let b : ℝ := block k
    b * (b*width i) < 1/2 ∧
    (2*b+2)*width (precision k) < 1/2 ∧
    (2*b+2)*width (precision k) + b*(b*width (i+size k)) < width (i+d) := by
  let b : ℝ := block k
  have hb : 1 ≤ b := by unfold b; exact_mod_cast (show 1 ≤ block k from block_pos k)
  have hc : 2*b+2 ≤ 4*b^2 := by nlinarith
  have hbi := (size_le_depth k).trans lo
  have hwi := width_anti hbi
  have hwm : width (precision k) ≤ width (i+size k) :=
    width_anti (Nat.add_le_add_right hi.le _)
  have C : 8*b^2 * width (size k) ≤ 1/2 := coarse h
  have F : 8*b^2 * width (i+size k) ≤ width (i+d)/2 := enough h i
  have hm := mul_le_mul_of_nonneg_left hwm (show 0 ≤ 2*b+2 by positivity)
  have hc' := mul_le_mul_of_nonneg_right hc (width_pos (i+size k)).le
  have aux := mul_le_mul_of_nonneg_left (width_anti (Nat.le_add_left (size k) i))
    (show 0 ≤ 4*b^2 by positivity)
  have aux' := mul_le_mul_of_nonneg_left hwi (sq_nonneg b)
  change b * (b*width i) < _ ∧ (2*b+2)*_ < _ ∧ (2*b+2)*_ + b*(b*_) < _
  exact ⟨by linarith, by linarith, by linarith [width_pos (i+d)]⟩

end
end Knuth

/- Knuth.Avoid -/
/-!
Select branches with no simultaneous exceptional positions. The choices
at time t can depend on the whole past. For any proposed orbit and past
the union of the forbidden shifts occupies at most half the test interval.
-/
namespace Knuth
open Finset
noncomputable section
open Classical

abbrev Dictionaries := ℕ → Finset ℝ

def light (W : Dictionaries) (k : ℕ) := (W k).card ≤ 2^size k

def errorAt (W : Dictionaries) (k i : ℕ) :=
  Bad (W k) (depth k) (size k) i

def errors (W : Dictionaries) (k : ℕ) (x : ℝ) :=
  (range (depth (k+1))).filter fun j => errorAt W k (depth k+j) x

def hits (W : Dictionaries) (k L j : ℕ) (x : ℝ) :=
  (range L).filter fun a => errorAt W k (depth k+j+a) x

def forbidden (W : Dictionaries) (k L : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  (range (block k)).biUnion fun t =>
    (errors W k (f t)).biUnion fun j => hits W k L j x

variable {W : Dictionaries} {k L l K d : ℕ}

private theorem few_errors (hw : light W k) (x : ℝ) :
    (errors W k x).card ≤ 514*(size k)^2 := by
  refine Nat.le_of_mul_le_mul_right (le_trans
    (count_bad hw (size k) (depth k) le_rfl (depth (k+1)) x) ?_) (depth_pos k)
  rw [depth_succ]
  exact le_of_eq (by ring)

private theorem few_hits (hw : light W k) (hL : depth k ≤ L) (j : ℕ) (x : ℝ) :
    (hits W k L j x).card * depth k ≤ 4*L*(size k)^2 := by
  refine le_trans (count_bad hw (size k) (depth k) (Nat.le_add_right _ j) L x) ?_
  calc
    _ ≤ 2*((L+L)*(size k*size k)) := by gcongr
    _ = _ := by ring

private theorem scale_budget {s : Finset ℕ} {a M : ℕ} {f : ℕ → Finset ℕ}
    (h : ∀ t ∈ s, (f t).card*a ≤ M) :
    (s.biUnion f).card*a ≤ s.card*M := by
  refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
  rw [sum_mul]
  exact (sum_le_sum h).trans_eq (by simp)

theorem few_forbidden (hw : light W k) (hl : Large d k) (hL : depth k ≤ L)
    (f : ℕ → ℝ) (x : ℝ) : (forbidden W k L f x).card * size k ≤ L := by
  have H : (forbidden W k L f x).card * depth k ≤
      (block k)*(514*(size k)^2 * (4*L*(size k)^2)) := by
    conv_rhs => lhs; rw [← card_range (block k)]
    apply scale_budget
    intro t _
    exact (scale_budget (fun j _ => few_hits hw hL j x)).trans
      (Nat.mul_le_mul_right _ (few_errors hw (f t)))
  apply Nat.le_of_mul_le_mul_right _ (depth_pos k)
  calc
    _ = (forbidden W k L f x).card * depth k * size k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ H
    _ = 2056 * (L * size k ^ 7) := by unfold block; ring
    _ ≤ size k * (L * size k ^ 7) :=
      Nat.mul_le_mul_right _ (le_trans (by decide : 2056 ≤ 8192) hl.1)
    _ = L * depth k := by unfold depth; ring

def excluded (W : Dictionaries) (l K L : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  (Ico l K).biUnion fun k => forbidden W k L f x

theorem few_excluded (hl : Large d l) (hL : depth K ≤ L)
    (hw : ∀ k, l ≤ k → k < K → light W k) (f : ℕ → ℝ) (x : ℝ) :
    (excluded W l K L f x).card * size l ≤ 2*L := by
  suffices H : ∀ t a, l ≤ a → K ≤ a + t →
      (excluded W a K L f x).card * size a ≤ 2*L from H K l le_rfl (by omega)
  intro t
  induction t with
  | zero =>
    intro a ha h
    simp [excluded, Ico_eq_empty_of_le (by omega : K ≤ a)]
  | succ t ih =>
    intro a ha he
    by_cases h : a < K
    swap
    · simp [excluded, Ico_eq_empty_of_le (by omega : K ≤ a)]
    have sub : excluded W a K L f x ⊆ forbidden W a L f x ∪ excluded W (a+1) K L f x := by
      intro q hq
      obtain ⟨k,hk,hq⟩ := mem_biUnion.mp hq
      have hh := mem_Ico.mp hk
      by_cases he : k = a
      · subst k; exact mem_union_left _ hq
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_Ico.mpr (by omega),hq⟩)
    have h₁ := few_forbidden (hw a ha h) (hl.mono ha)
      ((depth_mono h.le).trans hL) f x
    have h₂ := ih (a+1) (by omega) (by omega)
    rw [size_succ] at h₂
    have he := Nat.mul_le_mul_right (size a) ((card_le_card sub).trans (card_union_le _ _))
    rw [add_mul] at he
    rw [← mul_assoc, mul_comm _ 2, mul_assoc] at h₂
    omega



def Separated (E : Set ℝ) (A m : ℕ) : Prop :=
  ∀ x ∈ E, ∀ i < A, ∀ j < A, cell m (tail i x) = cell m (tail j x) → i = j

def Available (P : Set Point) (E : Set ℝ) (c : ℝ) : Prop :=
  ∀ p ∈ P, ∃ x ∈ E, ∀ a, move c p (tail a x) ∈ P

def Compatible (W : Dictionaries) (l K : ℕ) (f : ℕ → ℝ) (y : ℝ) : Prop :=
  ∀ k, l ≤ k → k < K → ∀ i, depth k ≤ i → i < depth (k+1) →
    ∀ t < block k, errorAt W k i (f t) → ¬errorAt W k i y

theorem unused {f : ℕ → ℝ} {a : ℕ} {x : ℝ} (ha : a < L)
    (he : a ∉ excluded W l K L f x) : Compatible W l K f (tail a x) := by
  intro k hk hk' i hi hi' t ht hf hy
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply he
  refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨hk,hk'⟩,mem_biUnion.mpr
    ⟨t,mem_range.mpr ht,mem_biUnion.mpr ⟨j,mem_filter.mpr
      ⟨mem_range.mpr (by omega),hf⟩,mem_filter.mpr ⟨mem_range.mpr ha,?_⟩⟩⟩⟩
  unfold errorAt Bad at hy ⊢
  rw [score_tail _ _ _ hi] at hy
  exact hy

variable {E : Set ℝ} {P : Set Point} {c : ℝ} {M : ℕ}

/-- A test interval of length J * (2M) contains at least M different
prefixes among any half of its shifts. -/
theorem many_labels (inv : Invariant E) {m J : ℕ} (hj : 0 < J)
    (sep : Separated E (2*M) m) {x : ℝ} (hx : x ∈ E) (hm : 0 < M)
    (s : Finset ℕ) (hs : s ⊆ range (J*(2*M))) (hc : J*M ≤ s.card) :
    M ≤ (s.image fun a => cell m (tail a x)).card := by
  let key := fun a => cell m (tail a x)
  have he : s.card ≤ ((range J) ×ˢ (s.image key)).card := by
    apply card_le_card_of_injOn (fun a => (a/(2*M),key a))
    · intro a ha
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*M)).mpr
        (mem_range.mp (hs ha))),mem_image_of_mem key ha⟩
    · intro u _ v _ h
      have hh : u/(2*M) = v/(2*M) := congrArg Prod.fst h
      have hh' : key u = key v := congrArg Prod.snd h
      have hp : 0 < 2*M := by omega
      have hr := sep _ (inv _ hx (2*M*(u/(2*M)))) _ (Nat.mod_lt u hp) _ (Nat.mod_lt v hp)
      rw [tail_add,tail_add, Nat.add_comm _ (u%(2*M)), Nat.mod_add_div,
        hh, Nat.add_comm _ (v%(2*M)), Nat.mod_add_div] at hr
      have he := hr hh'
      calc
        u = _ := (Nat.mod_add_div u (2*M)).symm
        _ = v := by rw [he, hh, Nat.mod_add_div]
  rw [card_product, card_range] at he
  exact Nat.le_of_mul_le_mul_left (hc.trans he) hj

theorem choices (inv : Invariant E) (av : Available P E c) (hl : Large d l)
    (hw : ∀ k, l ≤ k → k < K → light W k)
    (hm : 0 < M) (sep : Separated E (2*M) (depth K))
    {p : Point} (hp : p ∈ P) (f : ℕ → ℝ) :
    ∃ g : Fin M → ℝ, Function.Injective (fun a => cell (depth K) (g a)) ∧
      ∀ a, g a ∈ E ∧ move c p (g a) ∈ P ∧ Compatible W l K f (g a) := by
  obtain ⟨x,hx,hmove⟩ := av _ hp
  let J := depth K
  let R := J*(2*M)
  let Z := excluded W l K R f x
  let s := range R \ Z
  let key := fun a => cell (depth K) (tail a x)
  have hL : depth K ≤ R := Nat.le_mul_of_pos_right _ (by omega)
  have hZ : Z.card * size l ≤ 2*R := few_excluded hl hL hw f x
  have hZ' := (Nat.mul_le_mul_left Z.card ((show 4 ≤ 8192 by decide).trans hl.1)).trans hZ
  have hs : J*M ≤ s.card := by
    have H := le_card_sdiff Z (range R)
    rw [card_range] at H
    have eq : R = 2*(J*M) := by unfold R; ring
    unfold s
    omega
  have hcard : Fintype.card (Fin M) ≤ Fintype.card ↥(s.image key) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact many_labels inv (depth_pos K) sep hx hm s sdiff_subset hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hrep (a : Fin M) := mem_image.mp (e a).property
  choose j hj he using hrep
  refine ⟨fun a => tail (j a) x,?_,fun a => ⟨inv _ hx _,hmove _,?_⟩⟩
  · intro a b hab
    apply e.injective
    apply Subtype.ext
    rw [← he, ← he]
    exact hab
  · exact unused (mem_range.mp (mem_sdiff.mp (hj a)).1) (mem_sdiff.mp (hj a)).2

end
end Knuth

/- Knuth.Paths -/
namespace Knuth
open Finset
noncomputable section

/-- Admissibility for the first T moves. We require isolation even for
unaligned blocks. This makes the induction adjoining one move local. -/
structure Path (P : Set Point) (E : Set ℝ) (c : ℝ) (W : Dictionaries)
    (l K T : ℕ) (w : Trace) : Prop where
  runs : w.Runs c T
  states : ∀ t ≤ T, w.state t ∈ P
  incs : ∀ t < T, w.inc t ∈ E
  avoid : ∀ k, l ≤ k → k < K → ∀ i, depth k ≤ i → i < depth (k+1) →
    ∀ a t, a < t → t < T → t < a + block k →
      errorAt W k i (w.inc a) → ¬errorAt W k i (w.inc t)

def Agree (w v : Trace) (T m : ℕ) := ∀ j < T, cell m (w.inc j) = cell m (v.inc j)

def past (w : Trace) (T : ℕ) (j : ℕ) := w.inc (T-1-j)

def extend (w : Trace) (c : ℝ) (T : ℕ) (y : ℝ) : Trace :=
  ⟨fun j => if j = T+1 then move c (w.state T) y else w.state j,
   fun j => if j = T then y else w.inc j⟩

variable {E : Set ℝ} {P : Set Point} {c : ℝ} {W : Dictionaries}
  {l K T k i M d : ℕ} {w v : Trace}

theorem Path.extendPath (h : Path P E c W l K T w) {y : ℝ}
    (hy : y ∈ E) (hp : move c (w.state T) y ∈ P)
    (hgood : Compatible W l K (past w T) y) :
    Path P E c W l K (T+1) (extend w c T y) where
  runs := by
    intro j hj
    by_cases he : j = T
    · subst j; simp [extend]
    · simp [extend, he, show j ≠ T+1 by omega, h.runs j (by omega)]
  states := by
    intro j hj
    by_cases he : j = T+1
    · simpa [extend,he]
    simpa [extend, he] using h.states j (by omega)
  incs := by
    intro j hj
    by_cases he : j = T
    · simpa [extend, he]
    simpa [extend, he] using h.incs j (by omega)
  avoid := by
    intro k hk hk' i hi hi' a t hat ht hb
    by_cases he : t = T
    · subst t
      have hh := hgood k hk hk' i hi hi' (T-1-a) (by omega)
      simpa [extend, past, show a ≠ T by omega, show T-1-(T-1-a)=a by omega] using hh
    simpa [extend, he, show a ≠ T by omega] using h.avoid k hk hk' i hi hi' a t hat (by omega) hb

theorem Path.isolated (h : Path P E c W l K T w) (hk : l ≤ k) (hk' : k < K)
    (hi : depth k ≤ i) (hi' : i < depth (k+1)) {a : ℕ} (ha : a+block k ≤ T) :
    Isolated (w.shift a) (block k) (errorAt W k i) := by
  intro t ht j hj et ej
  rcases lt_trichotomy t j with hlt | he | hgt
  · exact (h.avoid k hk hk' i hi hi' (a+t) (a+j) (by omega) (by omega)
      (by omega) et ej).elim
  · exact he
  · exact (h.avoid k hk hk' i hi hi' (a+j) (a+t) (by omega) (by omega)
      (by omega) ej et).elim

/-- M different choices at every node give M^T prefix-distinct paths. -/
theorem branching (start : P.Nonempty) (inv : Invariant E) (av : Available P E c)
    (hl : Large d l) (hw : ∀ k, l ≤ k → k < K → light W k)
    (hm : 0 < M) (sep : Separated E (2*M) (depth K)) (T : ℕ) :
    ∃ f : Fin (M^T) → Trace, (∀ a, Path P E c W l K T (f a)) ∧
      ∀ a b, Agree (f a) (f b) T (depth K) → a = b := by
  induction T with
  | zero =>
    obtain ⟨p,hp⟩ := start
    refine ⟨fun _ => ⟨fun _ => p, fun _ => 0⟩,fun _ => ⟨?_,fun _ _ => hp,?_,?_⟩,?_⟩
    · intro j hj; omega
    · intro j hj; omega
    · intro k _ _ i _ _ a t hat ht; omega
    · intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      change a.val < 1 at ha
      change b.val < 1 at hb
      omega
  | succ T ih =>
    obtain ⟨f,hf,hsep⟩ := ih
    have H (a : Fin (M^T)) := choices inv av hl hw hm sep ((hf a).states T le_rfl) (past (f a) T)
    choose g inj hg using H
    let e : Fin (M^(T+1)) ≃ Fin (M^T) × Fin M :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    refine ⟨fun a => extend (f (e a).1) c T (g (e a).1 (e a).2),?_,?_⟩
    · intro a
      obtain ⟨ha,hb,hc⟩ := hg (e a).1 (e a).2
      exact (hf _).extendPath ha hb hc
    intro a b hab
    have he : (e a).1 = (e b).1 := by
      apply hsep
      intro j hj
      simpa [extend, hj.ne] using hab j (by omega)
    apply e.injective
    refine Prod.ext he (inj (e b).1 ?_)
    simpa [extend, he] using hab T (by omega)

end
end Knuth

/- Knuth.Compression -/
/-! Charge the two endpoints once per block at each scale. -/
namespace Knuth
open Finset
noncomputable section

variable {E : Set ℝ} {P : Set Point} {c : ℝ} {W : Dictionaries}
  {l K T k i M d : ℕ} {w v : Trace}

def EndpointMatch (w v : Trace) (T k : ℕ) :=
  ∀ a < T / block k, let t := a * block k
    label (precision k) (w.state t) = label (precision k) (v.state t) ∧
    label (precision k) (w.state (t+block k)) = label (precision k) (v.state (t+block k))

theorem refine_block (margin : Margin E d) (inv : Invariant E)
    (hw : Path P E c W l K T w) (hv : Path P E c W l K T v)
    (cov : Covers E (depth k + size k) (W k)) (hl : Large d k) (hk : l ≤ k) (hk' : k < K)
    (hs : depth k ≤ i) (hs' : i < depth (k+1))
    (hprev : Agree w v T i) {a : ℕ} (ha : a+block k ≤ T)
    (h₁ : label (precision k) (w.state a) = label (precision k) (v.state a))
    (h₂ : label (precision k) (w.state (a+block k)) = label (precision k) (v.state (a+block k))) :
    Agree (w.shift a) (v.shift a) (block k) (i+1) := by
  obtain ⟨small,fine,gap⟩ := resolution hl hs hs'
  exact recover_bit (by unfold block; nlinarith [hl.1]) margin (fun _ hx _ hy => prediction inv cov hs hx hy)
    (hw.runs.shift ha) (hv.runs.shift ha) (fun j hj => hw.incs (a+j) (by omega))
    (fun j hj => hv.incs (a+j) (by omega)) (hw.isolated hk hk' hs hs' ha)
    (hv.isolated hk hk' hs hs' ha) h₁ h₂ (fun j hj => hprev (a+j) (by omega))
    small fine gap

theorem block_bounds {a : ℕ} (h : a < T / block k) : a * block k + block k ≤ T := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self T (block k))

theorem refine_scale (margin : Margin E d) (inv : Invariant E)
    (hw : Path P E c W l K T w) (hv : Path P E c W l K T v)
    (cov : Covers E (depth k + size k) (W k)) (hl : Large d k) (hk : l ≤ k) (hk' : k < K)
    (div : block k ∣ T) (hprev : Agree w v T (depth k)) (he : EndpointMatch w v T k) :
    Agree w v T (depth (k+1)) := by
  have H (i : ℕ) (lo : depth k ≤ i) (hi : i ≤ depth (k+1)) : Agree w v T i := by
    induction i, lo using Nat.le_induction with
    | base => exact hprev
    | succ i hs ih =>
      intro t ht
      have ha : t / block k < T / block k := by
        rw [Nat.div_lt_iff_lt_mul (block_pos k), Nat.div_mul_cancel div]
        exact ht
      obtain ⟨h₁,h₂⟩ := he _ ha
      have hh := refine_block margin inv hw hv cov hl hk hk' hs hi (ih (by omega))
        (block_bounds ha) h₁ h₂ _ (Nat.mod_lt t (block_pos k))
      simpa only [Trace.shift, Nat.mul_comm (t/block k), Nat.div_add_mod] using hh
  exact H _ (depth_mono (Nat.le_succ _)) le_rfl

/-- An observation needs at most n distinct labels on the admissible inputs. -/
def Fits {α β : Type} (S : Set α) (f : α → β) (n : ℕ) :=
  ∃ s : Finset β, s.card ≤ n ∧ ∀ x ∈ S, f x ∈ s

section
variable {α β γ : Type} {S : Set α} {f : α → β} {g : α → γ} {n m : ℕ}

theorem Fits.pair (hf : Fits S f n) (hg : Fits S g m) :
    Fits S (fun x => (f x,g x)) (n*m) := by
  obtain ⟨s,hs,h⟩ := hf
  obtain ⟨t,ht,h'⟩ := hg
  exact ⟨s ×ˢ t,by rw [card_product]; exact Nat.mul_le_mul hs ht,
    fun x hx => mem_product.mpr ⟨h x hx,h' x hx⟩⟩

theorem Fits.vec {v : α → Fin m → β} (s : Finset β) (hs : s.card ≤ n)
    (h : ∀ x ∈ S, ∀ j, v x j ∈ s) : Fits S v (n^m) :=
  ⟨Fintype.piFinset (fun _ : Fin m => s),by rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left hs _,
    fun x hx => Fintype.mem_piFinset.mpr (h x hx)⟩

end

theorem Fits.residue {α : Type} (S : Set α) (f : α → ℤ) (b : ℕ) (hb : 0 < b) :
    Fits S (fun x => f x % b) b :=
  ⟨Ico 0 (b:ℤ),by simp,fun x _ => mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩⟩

theorem Fits.decode {α β γ : Type} [Inhabited γ] [DecidableEq γ]
    {S : Set α} {f : α → β} {g : α → γ} {n : ℕ} (h : Fits S f n)
    (dec : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y) : Fits S g n := by
  obtain ⟨s,hs,H⟩ := h
  classical
  let read (u : β) := if H : ∃ x ∈ S, f x = u then g H.choose else default
  refine ⟨s.image read,card_image_le.trans hs,fun x hx => mem_image.mpr ⟨_,H x hx,?_⟩⟩
  have he : ∃ y ∈ S, f y = f x := ⟨x,hx,rfl⟩
  simp only [read,dif_pos he]
  exact dec _ he.choose_spec.1 x hx he.choose_spec.2

private theorem accounting {n C : ℕ} (h : n * size k + 4*T ≤ C * size k) :
    (n + (size k + size k)*(T/block k))*size (k+1) + 4*T ≤ C * size (k+1) := by
  have hh : T/block k * (size k)^2 ≤ T := Nat.div_mul_le_self T (block k)
  rw [size_succ]
  calc
    _ = 2*(n*size k)+4*(T/block k * (size k)^2)+4*T := by ring
    _ ≤ 2*(C*size k) := by omega
    _ = _ := by ring

/-- Each refinement appends a vector of endpoint pairs to the previous
observations. Count only the possible outputs of the resulting decoder. -/
theorem finite_contradiction (margin : Margin E d) (inv : Invariant E)
    (start : P.Nonempty) (av : Available P E c)
    (hl : Large d l) (hlK : l < K)
    (hw : ∀ k, l ≤ k → k < K → light W k)
    (cov : ∀ k, l ≤ k → k < K → Covers E (depth k + size k) (W k))
    (states : ∀ k, l ≤ k → k < K → Fits P (label (precision k)) (2^size k))
    (sep : Separated E (2 * 2^(size l + 5)) (depth K)) :
    False := by
  let T := block K
  let C := (size l+4)*T
  let S := {w | Path P E c W l K T w}
  let view (k : ℕ) (w : Trace) (j : Fin T) := cell (depth k) (w.inc j)
  have agree (k : ℕ) (w v : Trace) (h : view k w = view k v) : Agree w v T (depth k) :=
    fun t ht => congrFun h ⟨t,ht⟩
  have H (k : ℕ) (hlo : l ≤ k) (hhi : k ≤ K) :
      ∃ n, n * size k + 4*T ≤ C * size k ∧ Fits S (view k) (2^n) := by
    induction k, hlo using Nat.le_induction with
    | base =>
      refine ⟨size l*T, ?_, ?_⟩
      · unfold C
        nlinarith [Nat.le_mul_of_pos_right T (size_pos l)]
      rw [pow_mul]
      apply Fits.vec ((W l).image (cell (depth l))) (card_image_le.trans (hw l le_rfl hlK))
      intro w h j
      obtain ⟨y,hy,he⟩ := cov l le_rfl hlK _ (h.incs _ j.isLt)
      exact mem_image.mpr ⟨y,hy,(cell_mono he (Nat.le_add_right _ _)).symm⟩
    | succ k hk ih =>
      obtain ⟨n,hn,hc⟩ := ih (by omega)
      obtain ⟨s,hs,hs'⟩ := states k hk hhi
      let z (w : Trace) (t : ℕ) := label (precision k) (w.state t)
      let ends (w : Trace) (j : Fin (T/block k)) :=
        (z w (j.val*block k),z w (j.val*block k+block k))
      have he : Fits S ends ((2^size k * 2^size k)^(T/block k)) := by
        apply Fits.vec (s ×ˢ s) (by rw [card_product]; exact Nat.mul_le_mul hs hs)
        intro w h j
        have hj := block_bounds j.isLt
        exact mem_product.mpr ⟨hs' _ (h.states (j.val*block k) (by omega)),hs' _ (h.states _ hj)⟩
      refine ⟨_, accounting hn, ?_⟩
      rw [pow_add,pow_mul,pow_add]
      apply (hc.pair he).decode
      intro w hw v hv eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      have hd : block k ∣ T := pow_dvd_pow_of_dvd (Nat.pow_dvd_pow 2 (show k ≤ K by omega)) 2
      have hh := refine_scale margin inv hw hv (cov k hk hhi) (hl.mono hk) hk hhi hd
        (agree _ _ _ a) (fun j hj => Prod.mk.inj (congrFun b ⟨j,hj⟩))
      exact funext fun j => hh j j.isLt
  obtain ⟨n,hn,s,hs,hc⟩ := H K hlK.le le_rfl
  obtain ⟨f,hf,inj⟩ := branching start inv av hl hw (by positivity) sep T
  have hcard := Fintype.card_le_of_injective (fun a => (⟨_,hc _ (hf a)⟩ : ↥s))
    (fun a b he => inj _ _ (agree _ _ _ (congrArg Subtype.val he)))
  rw [Fintype.card_fin,Fintype.card_coe,← pow_mul] at hcard
  have hn' := Nat.le_of_mul_le_mul_right (show n * size K ≤ C * size K by omega) (size_pos K)
  have hpos : 0 < T := block_pos K
  exact (Nat.not_lt_of_ge (hcard.trans hs)) (Nat.pow_lt_pow_right (by decide)
    (by unfold C at hn'; simp only [add_mul] at hn' ⊢; omega))

end
end Knuth

/- Knuth.Dynamics -/
/-!
The finite path contradiction. All counts are finite.
A single exponent 1/16 with eventual constant 1 suffices. No invariant
measure on the set of paths or on the possible choices is needed.
-/
namespace Knuth
open Finset
noncomputable section

def Aperiodic (E : Set ℝ) :=
  ∀ x ∈ E, ∀ q : ℕ, 0 < q → tail q x ≠ x

def Sparse {α β : Type} (S : Set α) (view : ℕ → α → β) :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ s : Finset β,
    (Nat.log 2 s.card)^16 ≤ m ∧ ∀ x ∈ S, view m x ∈ s

private theorem narrow {a : ℝ} (ha : 0 < a) : ∃ n : ℕ, width n < a := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a⁻¹ (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,(inv_lt_comm₀ (by positivity) ha).mpr hn⟩

variable {E : Set ℝ} {P : Set Point} {c : ℝ}

private theorem min_tail (closedE : IsCompact E) (ne : E.Nonempty)
    (unitE : E ⊆ Set.Ico (0:ℝ) 1) (ap : Aperiodic E) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ E, a ≤ x := by
  obtain ⟨a,ha,hm⟩ := closedE.exists_isMinOn ne (continuousOn_id : ContinuousOn id E)
  refine ⟨a,lt_of_le_of_ne (unitE ha).1 ?_,fun _ hx => hm hx⟩
  intro h
  subst a
  exact ap _ ha 1 (by decide) (by simp [tail])

theorem uniform_margin (closedE : IsCompact E) (ne : E.Nonempty)
    (unitE : E ⊆ Set.Ico (0:ℝ) 1) (ap : Aperiodic E) (inv : Invariant E) :
    ∃ d, Margin E d := by
  obtain ⟨a,ha,hm⟩ := min_tail closedE ne unitE ap
  obtain ⟨d,hd⟩ := narrow (half_pos ha)
  have aux (x y : ℝ) (hy : y ∈ E) (i : ℕ) (h : |x-y| < width (i+d)) :
      cell (i+1) x ≥ cell (i+1) y := by
    by_contra! hlt
    have hh : (↑(cell (i+1) x):ℝ)+1 ≤ ↑(cell (i+1) y) := by exact_mod_cast hlt
    have h₁ := Int.lt_floor_add_one ((2:ℝ)^(i+1)*x)
    have h₂ := hm _ (inv y hy (i+1))
    unfold cell at hh
    unfold tail Int.fract at h₂
    rw [width_add, width, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h
    have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs (x-y))
      (show 0 ≤ (2:ℝ)^i by positivity)) h
    rw [pow_succ] at hh h₁ h₂
    linarith
  refine ⟨d,fun x hx y hy i h => le_antisymm ?_ (aux x y hy i h)⟩
  exact aux y x hx i (by rwa [abs_sub_comm])

theorem uniform_separation (closedE : IsCompact E) (ne : E.Nonempty)
    (unitE : E ⊆ Set.Ico (0:ℝ) 1) (ap : Aperiodic E) (inv : Invariant E)
    (A : ℕ) : ∃ m₀, ∀ m ≥ m₀, Separated E A m := by
  obtain ⟨a,ha,hm⟩ := min_tail closedE ne unitE ap
  have hc (q : ℕ) : ContinuousOn (tail q) E := by
    intro x hx
    have hpos := ha.trans_le (hm _ (inv _ hx q))
    have hne : (2:ℝ)^q*x ≠ (↑⌊(2:ℝ)^q*x⌋ : ℝ) := by
      unfold tail Int.fract at hpos
      linarith
    have h : ContinuousAt (fun z : ℝ => (2:ℝ)^q*z) x := continuousAt_const.mul continuousAt_id
    exact ((continuousAt_fract hne).comp h).continuousWithinAt
  have H (q : ℕ) : ∃ n, ∀ m ≥ n, ∀ x ∈ E, 0 < q → width m < |tail q x - x| := by
    by_cases hq : 0 < q
    swap
    · exact ⟨0,fun _ _ _ _ hh => (hq hh).elim⟩
    obtain ⟨u,hu,hle⟩ := closedE.exists_isMinOn ne ((hc q).sub continuousOn_id).abs
    obtain ⟨n,hn⟩ := narrow (abs_pos.mpr (sub_ne_zero.mpr (ap u hu q hq)))
    exact ⟨n,fun _ h _ hx _ => ((width_anti h).trans_lt hn).trans_le (hle hx)⟩
  choose n hn using H
  refine ⟨(range A).sup n,fun m h x hx i hi j hj he => ?_⟩
  have key (u v : ℕ) (hv : v < A) (lt : u < v)
      (e : cell m (tail u x) = cell m (tail v x)) : False := by
    have hr := hn (v-u) m ((le_sup (f:=n) (mem_range.mpr (by omega : v-u < A))).trans h)
      _ (inv _ hx u) (by omega)
    rw [tail_add, Nat.add_sub_of_le lt.le] at hr
    exact hr.not_ge (close_of_cell e.symm)
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (key i j hj ht he).elim
  · exact ht
  · exact (key j i hi ht he.symm).elim

private theorem precision_lt {d k : ℕ} (h : Large d k) : precision k < (size k)^16 := by
  have H : 258 ≤ depth k := (le_trans (by decide : 258 ≤ 8192) h.1).trans (size_le_depth _)
  have h₁ : precision k ≤ 257*depth k := by
    rw [precision, depth_succ]
    have := size_le_depth k
    omega
  calc
    _ ≤ _ := h₁
    _ < depth k * depth k := Nat.mul_lt_mul_of_pos_right (by omega) (depth_pos _)
    _ = _ := by unfold depth; ring

theorem Sparse.labels {α β : Type} {S : Set α} {view : ℕ → α → β}
    (h : Sparse S view) : ∃ k₀, ∀ k ≥ k₀, ∃ s : Finset β,
      s.card ≤ 2^size k ∧ ∀ x ∈ S, view (precision k) x ∈ s := by
  obtain ⟨m₀,hm₀⟩ := h
  obtain ⟨l,hl⟩ := exists_large 0
  refine ⟨max l m₀,fun k hk => ?_⟩
  have hle : m₀ ≤ precision k := by
    have hj : k < size k := Nat.lt_two_pow_self
    unfold precision
    omega
  obtain ⟨s,hs,hh⟩ := hm₀ _ hle
  have hlt : Nat.log 2 s.card < size k := (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp
    (hs.trans_lt (precision_lt (hl.mono (by omega))))
  exact ⟨s,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.card).le.trans
    (Nat.pow_le_pow_right (by decide) hlt),hh⟩

theorem dictionaries (h : Sparse E cell) :
    ∃ W : Dictionaries, ∃ l, ∀ k ≥ l, light W k ∧ Covers E (depth k + size k) (W k) := by
  classical
  obtain ⟨l,hl⟩ := h.labels
  have ht (k : ℕ) : ∃ s : Finset ℝ, l ≤ k → s.card ≤ 2^size k ∧
      Covers E (depth k + size k) s := by
    by_cases hk : l ≤ k
    swap
    · exact ⟨∅,fun he => (hk he).elim⟩
    obtain ⟨s,hs,hc⟩ := hl k hk
    let g (z : ℤ) := (z:ℝ) / 2^precision k
    have hg (z : ℤ) : cell (precision k) (g z) = z := by
      unfold cell g
      rw [mul_div_cancel₀ _ (by positivity), Int.floor_intCast]
    refine ⟨s.image g, fun _ => ⟨card_image_le.trans hs,fun x hx =>
      ⟨_,mem_image_of_mem g (hc x hx),?_⟩⟩⟩
    exact cell_mono (hg _).symm (Nat.add_le_add_right (depth_mono (Nat.le_succ k)) _)
  choose W hW using ht
  exact ⟨W,l,fun k hk => hW k hk⟩

/-- Abstract form of the contradiction. A sparse set of phase/scale
states cannot support all forward shifts of a fresh aperiodic tail
at each of its points. -/
theorem no_sparse_walk (start : P.Nonempty) (av : Available P E c)
    (closedE : IsCompact E) (unitE : E ⊆ Set.Ico (0:ℝ) 1)
    (ap : Aperiodic E) (inv : Invariant E)
    (incSparse : Sparse E cell) (stateSparse : Sparse P label) : False := by
  obtain ⟨p,hp⟩ := start
  obtain ⟨x,hx,_⟩ := av _ hp
  obtain ⟨d,margin⟩ := uniform_margin closedE ⟨x,hx⟩ unitE ap inv
  obtain ⟨l₁,hl₁⟩ := exists_large d
  obtain ⟨W,l₂,hl₂⟩ := dictionaries incSparse
  obtain ⟨l₃,hl₃⟩ := stateSparse.labels
  let l := l₁ + l₂ + l₃
  have hl : Large d l := hl₁.mono (by unfold l; omega)
  obtain ⟨m,hm⟩ := uniform_separation closedE ⟨x,hx⟩ unitE ap inv (2*2^(size l + 5))
  let K := l+m+1
  have he : m ≤ depth K := by
    have hj : K < size K := Nat.lt_two_pow_self
    have hd := size_le_depth K
    unfold K at *
    omega
  refine finite_contradiction (W:=W) margin inv ⟨p,hp⟩ av hl (show l < K by unfold K; omega)
    (fun k hk _ => (hl₂ k (by unfold l at hk; omega)).1)
    (fun k hk _ => (hl₂ k (by unfold l at hk; omega)).2) ?_ (hm _ he)
  exact fun k hk _ => hl₃ k (by unfold l at hk; omega)

end
end Knuth

/- Knuth.Secants -/
/-!
A lift of the secant construction to real coordinates. We absorb a
translation by an integer into the magnifying exponent. A single
convergent sequence then determines every forward doubling.
-/
namespace Knuth
open Real Set Filter
open scoped Topology
noncomputable section

def exp₂ (t : ℝ) : ℝ := (2:ℝ)^t
def offset : ℝ := logb 2 (log 2)

theorem ep (x : ℝ) : 0 < exp₂ x := by unfold exp₂; positivity
theorem eadd (x y : ℝ) : exp₂ (x+y) = exp₂ x * exp₂ y :=
  rpow_add (by norm_num) _ _
theorem esub (x y : ℝ) : exp₂ (x-y) = exp₂ x / exp₂ y :=
  rpow_sub (by norm_num) _ _
theorem enat (k : ℕ) : exp₂ k = (2:ℝ)^k := rpow_natCast _ _
theorem econt : Continuous exp₂ := continuous_const_rpow (by norm_num)

def Tangent (x s : ℝ) :=
  ∃ (u v : ℕ → ℝ) (k : ℕ → ℤ),
    (∀ n, u n ∈ phases ∧ v n ∈ phases) ∧ Tendsto u atTop (𝓝 x) ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun n => exp₂ (k n) * (v n-u n)) atTop (𝓝 (exp₂ s))

def states : Set Point :=
  {p | p.1 ∈ Ico 0 1 ∧ p.2 ∈ Ico 0 1 ∧ Tangent p.1 p.2}

def Fiber (x y : ℝ) := x ∈ phases ∧ ∀ j : ℕ, x + (2:ℝ)^j*y ∈ phases

def tails : Set ℝ := {y | ∃ x, Fiber x y}

def limits (S : Set ℝ) := {y | y ∈ closure (S \ {y})}

def increments : Set ℝ := Icc 0 1 ∩ limits tails

variable {x s y : ℝ}

theorem Tangent.normalize (h : Tangent x s) : (Int.fract x,Int.fract s) ∈ states := by
  obtain ⟨u,v,k,hp,hu,hk,hl⟩ := h
  refine ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,fun n => u n - ⌊x⌋,fun n => v n - ⌊x⌋,
    fun n => k n - ⌊s⌋,?_,hu.sub_const _,?_,?_⟩
  · intro n
    simpa [sub_eq_add_neg] using And.intro (phases_add (hp n).1 (-⌊x⌋))
      (phases_add (hp n).2 (-⌊x⌋))
  · exact tendsto_atTop.2 fun z => (hk.eventually (eventually_ge_atTop (z+⌊s⌋))).mono
      fun n hn => by omega
  · change Tendsto _ _ (𝓝 (exp₂ (s - ⌊s⌋)))
    rw [esub]
    refine (hl.div_const (exp₂ ⌊s⌋)).congr fun n => ?_
    rw [Int.cast_sub, esub]
    ring

theorem Tangent.base (h : Tangent x s) : x ∈ phases := by
  obtain ⟨_,_,_,hp,hu,_⟩ := h
  exact phases_closed.mem_of_tendsto hu (Eventually.of_forall fun n => (hp n).1)

/-- The available heights need only extend arbitrarily far beyond k.
This includes both limiting phases and interior digits of finite witnesses. -/
theorem fiber_limit {t : ℕ → ℝ} {k a : ℕ → ℤ}
    (ht : ∀ j : ℕ, ∀ᶠ n in atTop, t n ∈ closure (level ((k n).toNat + j)))
    (hx : Tendsto t atTop (𝓝 x)) (hk : Tendsto k atTop atTop)
    (hy : Tendsto (fun n => exp₂ (k n) * exp₂ (t n) - a n) atTop (𝓝 y)) :
    Fiber x y := by
  constructor
  · refine mem_iInter.mpr fun j => isClosed_closure.mem_of_tendsto hx ?_
    filter_upwards [ht j] with n hn
    refine closure_mono ?_ hn
    rintro u ⟨m,hm,hr,b,hb,he⟩
    exact ⟨m,hm,hr,b,by omega,he⟩
  intro j
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht j)
  let g (n : ℕ) := n+N
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => Nat.le_add_right n N) tendsto_id
  have hn : Tendsto (fun n => (k (g n)).toNat + j) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(hk.comp hg).eventually (eventually_ge_atTop (b:ℤ))] with i hi
    simp only [Function.comp_apply] at hi
    omega
  apply transfer (t:=t ∘ g) (a:=fun n => (2:ℤ)^j*a (g n))
    (fun n => hN (g n) (Nat.le_add_left _ _)) (hx.comp hg) hn
  refine ((hy.comp hg).const_mul ((2:ℝ)^j)).congr' ?_
  filter_upwards [(hk.comp hg).eventually (eventually_ge_atTop 0)] with n h
  change 0 ≤ k (g n) at h
  have he : exp₂ (k (g n)) = (2:ℝ)^(k (g n)).toNat := by
    conv_rhs => rw [← enat, ← Int.cast_natCast, Int.toNat_of_nonneg h]
  simp only [Function.comp_apply,he,pow_add]
  push_cast
  unfold exp₂
  ring

private theorem gradient (x u v : ℝ) :
    exp₂ x * ((v-u) * dslope exp₂ 0 (v-u)) = exp₂ x * (exp₂ (v-u) - 1) := by
  have h := sub_smul_dslope exp₂ 0 (v-u)
  rw [sub_zero, smul_eq_mul, show exp₂ 0 = 1 by simp [exp₂]] at h
  rw [h]

theorem secant_limit {u v : ℕ → ℝ} {k : ℕ → ℤ} {d : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hk : Tendsto k atTop atTop)
    (hl : Tendsto (fun n => exp₂ (k n) * (v n-u n)) atTop (𝓝 d)) :
    Tendsto v atTop (𝓝 x) ∧
    Tendsto (fun n => exp₂ (k n) * (exp₂ (v n) - exp₂ (u n)))
      atTop (𝓝 (d*exp₂ x*log 2)) := by
  have ht : Tendsto (fun n => exp₂ (k n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp (tendsto_intCast_atTop_iff.mpr hk)
  have hz : Tendsto (fun n => v n - u n) atTop (𝓝 0) :=
    (hl.div_atTop ht).congr fun n => mul_div_cancel_left₀ _ (ep _).ne'
  have hv := hz.add hu
  rw [zero_add] at hv
  refine ⟨hv.congr fun n => sub_add_cancel _ _,?_⟩
  have hd : HasDerivAt exp₂ (log 2) 0 := by
    unfold exp₂
    simpa only [Real.rpow_zero, one_mul] using
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0:ℝ)<2) 0).hasDerivAt
  have H := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hz
  rw [dslope_same,hd.deriv] at H
  refine ((hl.mul (econt.continuousAt.tendsto.comp hu)).mul H).congr fun n => ?_
  simp only [Function.comp_apply]
  have hg := gradient (u n) (u n) (v n)
  rw [esub, mul_sub, mul_div_cancel₀ _ (ep _).ne', mul_one] at hg
  rw [← hg]
  ring


/-- For every zoom offset we get two points in the same fiber.
Their real difference is prescribed exactly, without taking it mod one. -/
theorem Tangent.pair (h : Tangent x s) (l : ℕ) :
    ∃ a ∈ Icc (0:ℝ) 1, Fiber x a ∧ Fiber x (a + exp₂ (s+x+offset) / (2:ℝ)^l) := by
  obtain ⟨u,v,k,hp,hu,hk,hl⟩ := h
  obtain ⟨hv,he⟩ := secant_limit hu hk hl
  have off : exp₂ offset = log 2 := Real.rpow_logb (by norm_num) (by norm_num)
    (Real.log_pos (by norm_num))
  rw [← off,← eadd,← eadd] at he
  let r (n : ℕ) := k n - (l:ℤ)
  let A (n : ℕ) := exp₂ (r n) * exp₂ (u n)
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop (z+l))] with i hi
    unfold r
    omega
  obtain ⟨a,ha,φ,hφ,hA⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun n => Int.fract (A n)) (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have ht := hφ.tendsto_atTop
  refine ⟨a,ha,fiber_limit (t:=u ∘ φ) (k:=r ∘ φ) (a:=fun n => ⌊A (φ n)⌋)
    (fun _ => Eventually.of_forall fun _ => mem_iInter.mp (hp _).1 _)
    (hu.comp ht) (hr.comp ht) hA,?_⟩
  apply fiber_limit (t:=v ∘ φ) (k:=r ∘ φ) (a:=fun n => ⌊A (φ n)⌋)
    (fun _ => Eventually.of_forall fun _ => mem_iInter.mp (hp _).2 _)
    (hv.comp ht) (hr.comp ht)
  refine (hA.add ((he.comp ht).div_const ((2:ℝ)^l))).congr fun n => ?_
  simp only [Function.comp_apply,Int.fract,A,r,Int.cast_sub,Int.cast_natCast,esub,enat]
  ring

theorem limits_of_pair {S : Set ℝ} {a b : ℕ → ℝ}
    (hu : ∀ i, a i ∈ S) (hv : ∀ i, b i ∈ S) (hne : ∀ i, a i ≠ b i)
    (ha : Tendsto a atTop (𝓝 y)) (hb : Tendsto b atTop (𝓝 y)) : y ∈ limits S := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp ha ε hε).and
    (Metric.tendsto_nhds.mp hb ε hε)).exists
  by_cases h : a n = y
  · exact ⟨b n,⟨hv n,fun hh => hne n (h.trans (Eq.symm hh))⟩,by rwa [dist_comm]⟩
  exact ⟨a n,⟨hu n,h⟩,by rwa [dist_comm]⟩

/-- Compatibility for all subsequent shifts. This is the existence
statement required by the finite counting theorem. -/
theorem transport : Available states increments offset := by
  rintro ⟨x,s⟩ ⟨_,_,h⟩
  change Tangent x s at h
  choose a ha h₁ h₂ using h.pair
  let z := s+x+offset
  let b := fun i : ℕ => a i + exp₂ z / (2:ℝ)^i
  obtain ⟨y,hy,φ,hφ,ha'⟩ := isCompact_Icc.tendsto_subseq ha
  have ht := hφ.tendsto_atTop
  have hsmall := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    ht).const_div_atTop (exp₂ z)
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 y) := by simpa [Function.comp_def,b] using ha'.add hsmall
  have he : y ∈ limits tails := by
    apply limits_of_pair (S:=tails) (a:=a ∘ φ) (b:=b ∘ φ) (fun i => ⟨x,h₁ _⟩)
      (fun i => ⟨x,h₂ _⟩) _ ha' hb'
    intro i
    exact ne_of_lt (lt_add_of_pos_right _ (div_pos (ep z) (by positivity)))
  refine ⟨y,⟨hy,he⟩,fun j => ?_⟩
  have tg : Tangent (x + (2:ℝ)^j*y) (z+j) := by
    refine ⟨fun i => x+(2:ℝ)^j*a (φ i),fun i => x+(2:ℝ)^j*b (φ i),
      fun i => (φ i : ℤ),fun i => ⟨(h₁ _).2 _,(h₂ _).2 _⟩,
      (ha'.const_mul _).const_add _, tendsto_natCast_atTop_atTop.comp ht,?_⟩
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Int.cast_natCast,enat,eadd,enat]
    unfold b
    field_simp
    ring
  have ht₁ : Int.fract (x + tail j y) = Int.fract (x + (2:ℝ)^j*y) := by
    change Int.fract (x + ((2:ℝ)^j*y - ⌊(2:ℝ)^j*y⌋)) = _
    rw [← add_sub_assoc, Int.fract_sub_intCast]
  change (Int.fract (x + tail j y),Int.fract z) ∈ states
  have ht₂ : Int.fract (z+j) = Int.fract z := by
    rw [← Int.cast_natCast,Int.fract_add_intCast]
  rw [ht₁,← ht₂]
  exact tg.normalize

end
end Knuth

/- Knuth.Cancellation -/
/-!
Coloring lemma for cancelling the lower order Taylor terms.
Work with real numbers, remembering the integers discarded by the colors.
-/
namespace Knuth
open Real Filter Finset
open scoped Topology
noncomputable section

def term (b : ℝ) (c : ℕ → ℝ) (d n m j : ℕ) :=
  c j * (b^n)^d / (b^(n+m))^j

private theorem reindex {b : ℝ} (hb : 0 < b) (c : ℕ → ℝ) {d j n m w : ℕ}
    (hj : j ≤ d) (hw : w ≤ n) (eq : (d-j)*w = j*m) :
    term b c d n m j = c j * b^((d-j)*(n-w)) := by
  unfold term
  rw [← pow_mul,← pow_mul,div_eq_iff (by positivity),mul_assoc, ← pow_add]
  have h : (d-j)*(n-w)+(n+m)*j = n*d := by
    have hu := congrArg (fun x => (d-j)*x) (Nat.sub_add_cancel hw)
    have hv := congrArg (fun x => n*x) (Nat.sub_add_cancel hj)
    simp only [mul_add,eq] at hu hv
    nlinarith
  rw [h]

private def color (r : ℕ) (x : ℝ) : ↥(Ico (0:ℤ) (2^r)) :=
  ⟨cell r (Int.fract x),mem_Ico.mpr
    ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _)),
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))⟩⟩

/-- At zoom d*n the j-th term needs only the translate n-j*m/(d-j).
Color the d required offsets, including the anchor j=0. -/
theorem cancel_low {b : ℝ} (hb : 0 < b) (c : ℕ → ℝ) (d r : ℕ) :
    ∃ n m : ℕ, r ≤ n ∧ r ≤ m ∧ ∀ j < d,
      |Int.fract (term b c d n 0 j) - Int.fract (term b c d n m j)| ≤ width r := by
  let Q := d.factorial
  let L := d * Q
  let C := fun (i : ℕ) (j : Fin d) => color r (c j * b^((d-j.val)*i))
  let points := (range d).image (fun j => L - j*Q/(d-j))
  obtain ⟨s,hs,t,z,hz⟩ := Combinatorics.exists_mono_homothetic_copy points
    (fun i : ℕ => C (r+(r+1)*i))
  let a := r+(r+1)*t
  let h := (r+1)*s
  have hh : r ≤ h := (Nat.le_succ r).trans (Nat.le_mul_of_pos_right _ hs)
  have hp (i : ℕ) (hi : i ∈ points) : C (a+i*h) = z := by
    rw [show a+i*h = r+(r+1)*(s*i+t) by unfold a h; ring]
    exact hz i hi
  let n := a+L*h
  let m := Q*h
  have hQ : 0 < Q := Nat.factorial_pos _
  refine ⟨n,m,by unfold n a; omega, le_trans hh (Nat.le_mul_of_pos_left _ hQ),?_⟩
  intro j hj
  let l := j*Q/(d-j)
  have hl : l ≤ L := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hj.le)
  have hn : l*h ≤ n := (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _)
  have he : (d-j)*(l*h) = j*m := by
    have hd : (d-j) ∣ Q := Nat.dvd_factorial (by omega) (by omega)
    rw [← mul_assoc, show (d-j)*l = j*Q from Nat.mul_div_cancel' (dvd_mul_of_dvd_right hd j)]
    unfold m
    ring
  rw [reindex hb c hj.le (Nat.zero_le n) (by simp), Nat.sub_zero,
    reindex hb c hj.le hn he]
  apply close_of_cell
  have hz : n-l*h = a+(L-l)*h := by
    unfold n
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right h hl
    omega
  rw [hz]
  have h₀ : L ∈ points := mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
  have hj' : L-l ∈ points := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
  exact congrArg Subtype.val (congrFun ((hp L h₀).trans (hp _ hj').symm) ⟨j,hj⟩)

theorem cancelling_sequences {b : ℝ} (hb : 0 < b) (c : ℕ → ℝ) (d : ℕ) :
    ∃ (n m : ℕ → ℕ) (z : ℕ → ℤ), Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun r => (∑ j ∈ range d, term b c d (n r) 0 j) -
        (∑ j ∈ range d, term b c d (n r) (m r) j) - z r) atTop (𝓝 0) := by
  choose n m hn hm he using cancel_low hb c d
  let u := fun r j => term b c d (n r) 0 j
  let v := fun r j => term b c d (n r) (m r) j
  let z := fun r => ∑ j ∈ range d, (⌊u r j⌋ - ⌊v r j⌋)
  refine ⟨n,m,z,tendsto_atTop_mono hn tendsto_id,tendsto_atTop_mono hm tendsto_id,?_⟩
  have hwidth : Tendsto width atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have h (j : ℕ) (hj : j ∈ range d) :
      Tendsto (fun r => Int.fract (u r j) - Int.fract (v r j)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwidth
      (fun _ => dist_nonneg) (fun r => ?_)
    rw [Real.dist_eq,sub_zero]
    exact he _ _ (mem_range.mp hj)
  have hh := tendsto_finsetSum (range d) h
  simp only [sum_const_zero] at hh
  refine hh.congr fun r => ?_
  unfold z
  push_cast
  simp only [Int.fract,sum_sub_distrib,u,v]
  ring

end
end Knuth

/- Knuth.Rays -/
/-! Extract every Taylor coefficient, scaled by any integral power of two,
as an exact difference of two limiting phases. -/
namespace Knuth
open Filter Real Finset
open scoped Topology
noncomputable section

def coeff (C H : ℝ) (j : ℕ) := C * H^j / j.factorial

def magnify (C H b : ℝ) (d n m : ℕ) := C * (b^n)^d * Real.exp (H / b^(n+m))

variable {b H : ℝ} {d : ℕ}

private theorem taylor_scaled (hb : 1 < b) (hH : H ≠ 0) (C : ℝ) (d : ℕ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (m : ℕ → ℕ) :
    Tendsto (fun r => magnify C H b d (n r) (m r) -
        ∑ j ∈ range (d+1), term b (coeff C H) d (n r) (m r) j) atTop (𝓝 0) := by
  let t (r : ℕ) := H / b^(n r + m r)
  have ht : Tendsto t atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_right (n i) (m i)) hn)).const_div_atTop _
  let R (x : ℝ) := (Real.exp x - ∑ j ∈ range (d+1), x^j / j.factorial) / x^d
  have hR : Tendsto (fun r => R (t r)) atTop (𝓝 0) :=
    (Real.exp_sub_sum_range_succ_isLittleO_pow d).tendsto_div_nhds_zero.comp ht
  have hpos : 0 < b := by linarith
  have hmain : Tendsto (fun r => C*H^d / (b^(m r))^d * R (t r)) atTop (𝓝 0) := by
    have hg := hR.abs.const_mul |C*H^d|
    rw [abs_zero,mul_zero] at hg
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => dist_nonneg) (fun r => ?_)
    rw [Real.dist_eq,sub_zero,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (b^(m r))^d)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (abs_nonneg _) (one_le_pow₀ (one_le_pow₀ hb.le))) (abs_nonneg _)
  refine hmain.congr fun r => ?_
  have hsum : (∑ j ∈ range (d+1), term b (coeff C H) d (n r) (m r) j) =
      C*(b^(n r))^d * ∑ j ∈ range (d+1), (t r)^j / j.factorial := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold term coeff t
    rw [div_pow]
    ring
  rw [hsum, magnify, ← mul_sub]
  change _ = _ * (Real.exp (t r) - _)
  have htne : t r ≠ 0 := by unfold t; exact div_ne_zero hH (by positivity)
  have hmul : C*H^d / (b^(m r))^d = C*(b^(n r))^d * (t r)^d := by
    unfold t
    rw [pow_add,div_pow,mul_pow]
    field_simp
  rw [hmul]
  unfold R
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ htne)]

private theorem top_term (C H : ℝ) (hb : 0 < b) (d n m : ℕ) :
    term b (coeff C H) d n m d = coeff C H d / (b^m)^d := by
  unfold term
  rw [pow_add,mul_pow]
  field_simp

theorem isolate (hb : 1 < b) (hH : H ≠ 0) (C : ℝ) (hd : 0 < d) :
    ∃ (n m : ℕ → ℕ) (z : ℕ → ℤ), Tendsto n atTop atTop ∧
      Tendsto (fun r => magnify C H b d (n r) 0 - magnify C H b d (n r) (m r) - z r)
        atTop (𝓝 (coeff C H d)) := by
  have hp : 0 < b := by linarith
  obtain ⟨n,m,z,hn,hm,hc⟩ := cancelling_sequences hp (coeff C H) d
  refine ⟨n,m,z,hn,?_⟩
  have top : Tendsto (fun r => coeff C H d / (b^(m r))^d) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hb hd.ne')).comp hm).const_div_atTop
      (coeff C H d)
    simpa only [Function.comp_apply,← pow_mul,Nat.mul_comm d] using ht
  have h₁ := taylor_scaled hb hH C d hn (fun _ => 0)
  have h₂ := taylor_scaled hb hH C d hn m
  have h := ((((h₁.sub h₂).add hc).sub top).add_const (coeff C H d))
  simp only [sub_zero,add_zero,zero_add] at h
  refine h.congr fun r => ?_
  rw [sum_range_succ, sum_range_succ, top_term C H hp, top_term C H hp, pow_zero,
    one_pow, div_one]
  ring

def Seen (z : ℝ) := ∃ x ∈ phases, ∃ y ∈ phases, x-y=z

private theorem seen_limit {u v : ℕ → ℝ} {k a : ℕ → ℤ} {t z : ℝ}
    (hu : ∀ i, u i ∈ phases) (hv : ∀ i, v i ∈ phases)
    (hu' : Tendsto u atTop (𝓝 t)) (hv' : Tendsto v atTop (𝓝 t)) (hk : Tendsto k atTop atTop)
    (hz : Tendsto (fun i => exp₂ (k i) * exp₂ (u i) -
      exp₂ (k i) * exp₂ (v i) - a i) atTop (𝓝 z)) : Seen z := by
  let w (i : ℕ) := exp₂ (k i) * exp₂ (v i)
  obtain ⟨p,_,φ,hφ,hp⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => Int.fract (w i)) (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have ht := hφ.tendsto_atTop
  have h₁ := fiber_limit (t:=v ∘ φ) (k:=k ∘ φ) (a:=fun i => ⌊w (φ i)⌋)
    (fun _ => Eventually.of_forall fun _ => Set.mem_iInter.mp (hv _) _)
    (hv'.comp ht) (hk.comp ht) hp
  have h₂ : Fiber t (z+p) := by
    apply fiber_limit (t:=u ∘ φ) (k:=k ∘ φ) (a:=fun i => a (φ i) + ⌊w (φ i)⌋)
      (fun _ => Eventually.of_forall fun _ => Set.mem_iInter.mp (hu _) _)
      (hu'.comp ht) (hk.comp ht)
    refine ((hz.comp ht).add hp).congr fun i => ?_
    simp only [Function.comp_apply,Int.fract,w,Int.cast_add]
    ring
  refine ⟨_,h₂.2 0,_,h₁.2 0,?_⟩
  ring


private theorem mag_lift (t a : ℝ) (p d n m : ℕ) (l : ℤ) :
    magnify (exp₂ (t+l)) (log 2 * a) ((2:ℝ)^p) d n m =
      exp₂ (↑(l + (↑(p*n*d):ℤ))) * exp₂ (t + a / ((2:ℝ)^p)^(n+m)) := by
  unfold magnify
  rw [Int.cast_add,Int.cast_natCast,eadd,eadd t,eadd,enat,pow_mul,pow_mul]
  have H (y : ℝ) : exp₂ (a/y) = Real.exp (log 2 * a / y) := by
    rw [exp₂,Real.rpow_def_of_pos (by norm_num),mul_div_assoc]
  rw [H]
  ring

theorem ray_coefficient {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) (l : ℤ) (hd : 0 < d) :
    Seen (coeff (exp₂ (t+l)) (log 2*a) d) := by
  let b := (2:ℝ)^p
  have hb : 1 < b := one_lt_pow₀ (by norm_num) hp.ne'
  have hH := mul_ne_zero (Real.log_pos (by norm_num : (1:ℝ)<2)).ne' ha
  obtain ⟨n,m,z,hn,h⟩ := isolate hb hH (exp₂ (t+l)) hd
  let k := fun i => l + (↑(p*n i*d):ℤ)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (r-l).toNat)] with i hi
    have hh := (Nat.le_mul_of_pos_left (n i) hp).trans (Nat.le_mul_of_pos_right _ hd)
    unfold k
    omega
  have hzero (s : ℕ → ℕ) :
      Tendsto (fun i => t+a/b^(n i+s i)) atTop (𝓝 t) := by
    have hx := ((tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_right (n i) (s i)) hn)).const_div_atTop a
    simpa using hx.const_add t
  apply seen_limit (a:=z) (fun i => ray (n i+0)) (fun i => ray (n i + m i))
    (hzero (fun _ => 0)) (hzero m) hk
  unfold b at h
  simp_rw [mag_lift] at h
  exact h

theorem ray_magnitudes {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) (l : ℤ) (hd : 0 < d) :
    Seen (coeff (exp₂ (t+l)) |log 2*a| d) := by
  obtain ⟨x,hx,y,hy,he⟩ := ray_coefficient ha hp ray l hd
  have eq : |x-y| = coeff (exp₂ (t+l)) |log 2*a| d := by
    rw [he,coeff,abs_div,abs_mul,abs_pow,abs_of_pos (ep _),abs_of_nonneg (by positivity :
      0 ≤ (d.factorial:ℝ))]
    rfl
  rw [← eq]
  rcases le_total y x with h|h
  · exact ⟨x,hx,y,hy,(abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
  · exact ⟨y,hy,x,hx,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]⟩

end
end Knuth

/- Knuth.Zoom -/
namespace Knuth
open Real Set Filter
open scoped Topology
noncomputable section

theorem limits_eq (S : Set ℝ) : limits S = derivedSet S := by
  ext x
  exact mem_closure_iff_clusterPt.trans accPt_principal_iff_clusterPt.symm

theorem compact_increments : IsCompact increments := by
  rw [increments, limits_eq]
  exact isCompact_Icc.inter_right (isClosed_derivedSet _)

theorem shift_tails {x : ℝ} (hx : x ∈ tails) (j : ℕ) (z : ℤ) :
    (2:ℝ)^j*x-z ∈ tails := by
  obtain ⟨t,ht,hy⟩ := hx
  refine ⟨t,ht,fun q => ?_⟩
  have H := phases_add (hy (q+j)) (-((2:ℤ)^q*z))
  rw [pow_add] at H
  push_cast at H
  convert H using 1
  ring

theorem invariant_increments : Invariant increments := by
  intro x hx j
  let f := fun y : ℝ => (2:ℝ)^j*y - (↑⌊(2:ℝ)^j*x⌋ : ℝ)
  have hc : Continuous f := (continuous_const.mul continuous_id).sub continuous_const
  have hi : Function.Injective f := by
    intro u v huv
    exact mul_left_cancel₀ (by positivity : (2:ℝ)^j ≠ 0) (sub_left_inj.mp huv)
  refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,?_⟩
  have h : x ∈ limits tails := hx.2
  rw [limits_eq] at h ⊢
  have hs : f '' tails ⊆ tails := by
    rintro _ ⟨y,hy,rfl⟩
    exact shift_tails hy j _
  exact derivedSet_mono _ _ hs (hc.image_derivedSet hi ⟨x,h,rfl⟩)

private theorem normalize_gap {b : ℝ} (hb : 1 < b) {δ : ℝ} (h : 0 < δ)
    (n : ℕ) (hs : δ < 1 / b^n) : ∃ k : ℕ, n ≤ k ∧ 1 ≤ b^k * δ ∧ b^k * δ ≤ b := by
  have hp : 0 < b := by linarith
  have ex : ∃ k : ℕ, 1 ≤ b^k * δ := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/δ) hb
    exact ⟨k,((div_lt_iff₀ h).mp hk).le⟩
  let k := Nat.find ex
  have hlo : 1 ≤ b^k*δ := Nat.find_spec ex
  have hnk : n < k := by
    by_contra! hkn
    have hh := hlo.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le hkn) h.le)
    exact (not_lt_of_ge hh) (by rwa [mul_comm, ← lt_div_iff₀ (by positivity)])
  refine ⟨k,hnk.le,hlo,?_⟩
  have hm : b^(k-1)*δ < 1 := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  calc
    _ = b * (b^(k-1)*δ) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hm.le hp.le

/-- At every accumulation point one can zoom by powers of a prescribed
base to get a nonzero signed limiting displacement. -/
theorem zoom {S : Set ℝ} {w b : ℝ} (h : w ∈ limits S) (hb : 1 < b) :
    ∃ (y : ℕ → ℝ) (k : ℕ → ℕ) (a : ℝ), (∀ n, y n ∈ S) ∧ Tendsto y atTop (𝓝 w) ∧
      Tendsto k atTop atTop ∧ a ≠ 0 ∧ Tendsto (fun n => b^(k n)*(y n-w)) atTop (𝓝 a) := by
  have hp : 0 < b := by linarith
  have hex (n : ℕ) : ∃ y ∈ S, ∃ k : ℕ, n ≤ k ∧ 1 ≤ |b^k*(y-w)| ∧ |b^k*(y-w)| ≤ b := by
    obtain ⟨y,⟨hy,hne⟩,hd⟩ := Metric.mem_closure_iff.mp
      (show w ∈ closure (S \ {w}) from h) (1/b^n) (by positivity)
    rw [dist_comm, Real.dist_eq] at hd
    obtain ⟨k,hk,hl,hr⟩ := normalize_gap hb (abs_pos.mpr (sub_ne_zero.mpr hne)) n hd
    refine ⟨y,hy,k,hk,?_⟩
    rw [abs_mul,abs_of_pos (by positivity : 0 < b^k)]
    exact ⟨hl,hr⟩
  choose y hy k hk hl hu using hex
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => b^(k i)*(y i-w)) (fun i => abs_le.mp (hu i))
  have htop : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop
  have hne : 1 ≤ |a| := ge_of_tendsto ha.abs (Eventually.of_forall fun i => hl (φ i))
  refine ⟨y ∘ φ,k ∘ φ,a,fun _ => hy _,?_,htop,by intro h'; rw [h',abs_zero] at hne; norm_num at hne,ha⟩
  have hz := ha.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt hb).comp htop)
  have hh := hz.add_const w
  rw [zero_add] at hh
  refine hh.congr fun i => ?_
  simp only [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity : b^(k (φ i)) ≠ 0),
    sub_add_cancel]

theorem states_nonempty (h : (phases ∩ Icc 0 1).Infinite) : states.Nonempty := by
  obtain ⟨x,_,hx⟩ := h.exists_accPt_of_subset_isCompact isCompact_Icc inter_subset_right
  have hx' : x ∈ limits phases := by
    rw [limits_eq]
    exact derivedSet_mono _ _ inter_subset_left hx
  have hbase := phases_closed.closure_subset (derivedSet_subset_closure phases
    (by rwa [limits_eq] at hx'))
  obtain ⟨y,k,a,hy,ht,hk,hne,ha⟩ := zoom hx' (by norm_num : (1:ℝ)<2)
  have hk' : Tendsto (fun n => (k n:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  rcases lt_or_gt_of_ne hne with hn|hn
  · have H : Tangent x (logb 2 (-a)) := by
      refine ⟨y,fun _ => x,fun n => (k n:ℤ),fun n => ⟨hy _,hbase⟩,ht,hk',?_⟩
      rw [show exp₂ (logb 2 (-a)) = -a from rpow_logb (by norm_num) (by norm_num) (by linarith)]
      exact ha.neg.congr fun i => by rw [Int.cast_natCast, enat]; ring
    exact ⟨_,H.normalize⟩
  · have H : Tangent x (logb 2 a) := by
      refine ⟨fun _ => x,y,fun n => (k n:ℤ),fun n => ⟨hbase,hy _⟩,tendsto_const_nhds,hk',?_⟩
      rw [show exp₂ (logb 2 a) = a from rpow_logb (by norm_num) (by norm_num) hn]
      simpa only [Int.cast_natCast,enat] using ha
    exact ⟨_,H.normalize⟩


/-- The geometric sequence obstruction. -/
def NoRay : Prop :=
  ∀ (t a : ℝ) (p : ℕ), a ≠ 0 → 0 < p →
    (∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) → False

private theorem fixed_mod {w : ℝ} {p : ℕ} (h : ∃ z : ℤ, (2:ℝ)^p*w = w+z)
    (k : ℕ) : ∃ z : ℤ, ((2:ℝ)^p)^k*w = w+z := by
  obtain ⟨z,hz⟩ := h
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨z+(2:ℤ)^p*t,?_⟩
    rw [pow_succ', mul_assoc, ht, mul_add, hz]
    push_cast
    ring

private theorem fiber_lifts {y : ℝ} (hy : y ∈ tails) :
    ∃ x ∈ Icc (0:ℝ) 1, Fiber x y := by
  obtain ⟨x,hx,h⟩ := hy
  refine ⟨Int.fract x,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,phases_fract hx,fun j => ?_⟩
  have H := phases_add (h j) (-⌊x⌋)
  rw [Int.cast_neg] at H
  convert H using 1
  unfold Int.fract
  ring

theorem limits_fiber {w : ℝ} (hw : w ∈ limits tails) :
    ∃ x ∈ Icc (0:ℝ) 1, Fiber x w := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show w ∈ closure (tails \ {w}) from hw)
  choose x hx hb using fun n => fiber_lifts (hu n).1
  obtain ⟨r,hr,φ,hφ,hx'⟩ := isCompact_Icc.tendsto_subseq hx
  exact ⟨r,hr,phases_closed.mem_of_tendsto hx' (Eventually.of_forall fun i => (hb _).1),
    fun j => phases_closed.mem_of_tendsto (hx'.add
      ((ht.comp hφ.tendsto_atTop).const_mul ((2:ℝ)^j)))
      (Eventually.of_forall fun i => (hb _).2 j)⟩

/-- A periodic point even in the closure of the varying fibers would
produce a whole geometric sequence of phases. -/
theorem periodic_ray {w : ℝ} (hw : w ∈ limits tails) {p : ℕ} (hp : 0 < p)
    (hf : ∃ z : ℤ, (2:ℝ)^p*w = w+z) (nr : NoRay) : False := by
  obtain ⟨y,k,a,hy,_,hk,hne,ha⟩ := zoom hw (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne')
  choose x hx hb using fun i => fiber_lifts (hy i)
  obtain ⟨r,_,φ,hφ,hx'⟩ := isCompact_Icc.tendsto_subseq hx
  apply nr (r+w) a p hne hp
  intro n
  apply phases_closed.mem_of_tendsto ((hx'.add_const w).add
    ((ha.comp hφ.tendsto_atTop).div_const (((2:ℝ)^p)^n)))
  filter_upwards [(hk.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop n)] with i hi
  change n ≤ k (φ i) at hi
  let l := k (φ i) - n
  have he : l+n = k (φ i) := Nat.sub_add_cancel hi
  obtain ⟨z,hz⟩ := fixed_mod hf l
  have H := phases_add ((hb (φ i)).2 (p*l)) (-z)
  rw [Int.cast_neg, pow_mul] at H
  simp only [Function.comp_apply]
  have hdiv : ((2:ℝ)^p)^k (φ i)*(y (φ i)-w) / ((2:ℝ)^p)^n =
      ((2:ℝ)^p)^l * (y (φ i)-w) := by
    rw [← he,pow_add]
    field_simp
  rw [hdiv,mul_sub,hz]
  convert H using 1
  ring

theorem aperiodic (nr : NoRay) : Aperiodic increments := by
  intro w hw p hp he
  apply periodic_ray hw.2 hp _ nr
  exact ⟨⌊(2:ℝ)^p*w⌋,by unfold tail Int.fract at he; linarith⟩

theorem unit_increments (nr : NoRay) : increments ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  refine ⟨hx.1.1,lt_of_le_of_ne hx.1.2 ?_⟩
  intro he
  subst x
  exact periodic_ray hx.2 (by decide : 0 < 1) ⟨1,by norm_num⟩ nr

end
end Knuth

/- Knuth.Packing -/
/-! Transfer the sparse phase count to both projections used by the
finite argument. Three phase labels and a residue modulo 16 suffice. -/
namespace Knuth
open Real Set
noncomputable section

/-- An integer version of a single exponent in the appendix. -/
def PrefixBound : Prop := ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ s : Finset ℤ,
  (Nat.log 2 s.card)^32 ≤ m ∧ ∀ x ∈ phases ∩ Icc 0 6, cell m x ∈ s

private theorem scale_range {x s : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hs : s ∈ Ico (0:ℝ) 1) :
    1/2 ≤ exp₂ (s+x+offset) ∧ exp₂ (s+x+offset) ≤ 4 := by
  have h₁ : 1 ≤ exp₂ (s+x) := Real.one_le_rpow (by norm_num) (add_nonneg hs.1 hx.1)
  have h₂ : exp₂ (s+x) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by push_cast; linarith [hs.2,hx.2] : s+x ≤ (2:ℕ))
    rw [Real.rpow_natCast] at hh
    norm_num at hh
    exact hh
  rw [eadd, show exp₂ offset = log 2 from
    Real.rpow_logb (by norm_num) (by norm_num) (Real.log_pos (by norm_num))]
  constructor <;> nlinarith [scale_log.1,scale_log.2]

private theorem delta_exp (u v : ℝ) :
    (v-u)*log 2 * exp₂ u ≤ exp₂ v - exp₂ u := by
  have hh := log_le_sub_one_of_pos (ep (v-u))
  rw [exp₂,log_rpow (by norm_num)] at hh
  have h : (v-u)*log 2 + 1 ≤ exp₂ v / exp₂ u := by
    rw [← esub,exp₂]
    linarith
  rw [le_div_iff₀ (ep _)] at h
  linarith

private theorem exp_lower {u v : ℝ} (h : u ≤ v) :
    (v-u)*exp₂ u ≤ 2*(exp₂ v-exp₂ u) := by
  linarith [delta_exp u v,mul_le_mul_of_nonneg_right scale_log.1
    (mul_nonneg (sub_nonneg.mpr h) (ep u).le)]

private theorem exp_upper {u v e C : ℝ} (h : exp₂ v ≤ C) (hd : v-u ≤ e) (he : 0 ≤ e) :
    exp₂ v-exp₂ u ≤ C*e := by
  have hh := (mul_le_mul_of_nonneg_right hd (Real.log_pos (by norm_num : (1:ℝ) < 2)).le).trans
    (mul_le_of_le_one_right he scale_log.2)
  linarith [delta_exp v u,mul_le_mul hh h (ep v).le he]

private theorem inverse_gap {a b : ℝ} (hb : 1/2 ≤ exp₂ b) :
    a - b ≤ 4 * |exp₂ a - exp₂ b| := by
  rcases le_total a b with h|h
  · linarith [abs_nonneg (exp₂ a-exp₂ b)]
  nlinarith [exp_lower h,le_abs_self (exp₂ a-exp₂ b)]

theorem mod_floor {u v : ℝ} {B : ℤ} (hm : ⌊u⌋ % B = ⌊v⌋ % B)
    (h : |u-v| + 1 ≤ B) : ⌊u⌋ = ⌊v⌋ := by
  have h₁ : (↑⌊v⌋:ℝ) - ⌊u⌋ < B ∧ (↑⌊u⌋:ℝ) - ⌊v⌋ < B := by
    constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,
      Int.lt_floor_add_one v,le_abs_self (u-v),neg_le_abs (u-v)]
  have he : ⌊v⌋ - ⌊u⌋ < B ∧ ⌊u⌋ - ⌊v⌋ < B := by exact_mod_cast h₁
  have h₂ : ⌊v⌋-⌊u⌋ = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp hm) (by omega)
  omega

theorem cell_decode {x y : ℝ} {i : ℕ} {B : ℤ} {c : ℝ}
    (h : |x-y| ≤ c * width i) (he : cell i x % B = cell i y % B)
    (hc : c + 1 ≤ B) : cell i x = cell i y := by
  apply mod_floor he
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  have hh : (2:ℝ)^i * width i = 1 := mul_inv_cancel₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^i by positivity),
    congrArg (c * ·) hh]

theorem mod_cell {x y : ℝ} {i : ℕ} (h : |x-y| ≤ 9 * width i)
    (he : cell i x % 16 = cell i y % 16) : cell i x = cell i y :=
  cell_decode h he (by norm_num)

private theorem budget {m : ℕ} {s : Finset ℤ} (hm : 100^16 ≤ m)
    (hs : (Nat.log 2 s.card)^32 ≤ m) {n : ℕ} (hn : n ≤ s.card * (s.card * (s.card * 16))) :
    (Nat.log 2 n)^16 ≤ m := by
  let a := Nat.log 2 s.card
  have hpow : s.card ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.card).le
  have h : n ≤ 2^(3*a+7) := by
    refine hn.trans ?_
    calc
      _ ≤ 2^(a+1) * (2^(a+1) * (2^(a+1) * 16)) := by gcongr
      _ = _ := by ring
  have hl := (Nat.log_mono_right (b:=2) h).trans_eq (Nat.log_pow (by decide) _)
  by_cases ha : a < 10
  · exact (Nat.pow_le_pow_left (by omega : Nat.log 2 n ≤ 100) 16).trans hm
  have ha' : 3*a+7 ≤ a^2 := by nlinarith
  apply (Nat.pow_le_pow_left (hl.trans ha') 16).trans
  rw [← pow_mul]
  exact hs


/-- A phase and a difference of two phases can be reported with three
phase cells and one residue. The difference has error at most two widths. -/
private theorem sparse_gap {α β : Type} [Inhabited β] [DecidableEq β]
    {S : Set α} {view : ℕ → α → β} (pb : PrefixBound) (base gap z : α → ℝ)
    (realize : ∀ p ∈ S, base p ∈ phases ∩ Icc 0 6 ∧
      ∃ u ∈ phases ∩ Icc 0 6, ∃ v ∈ phases ∩ Icc 0 6, v-u = gap p)
    (read : ∀ m, ∀ p ∈ S, ∀ q ∈ S, cell m (base p) = cell m (base q) →
      |gap p-gap q| ≤ 2*width m → cell m (z p) % 16 = cell m (z q) % 16 →
      view m p = view m q) : Sparse S view := by
  obtain ⟨N,hN⟩ := pb
  refine ⟨max N (100^16),fun m hm => ?_⟩
  obtain ⟨s,hs,hc⟩ := hN m (by omega)
  choose! u hu v hv he using fun p hp => (realize p hp).2
  have fit (f : α → ℝ) (h : ∀ p ∈ S, f p ∈ phases ∩ Icc 0 6) :
      Fits S (fun p => cell m (f p)) s.card := ⟨s,le_rfl,fun p hp => hc _ (h p hp)⟩
  have code := (fit base (fun p hp => (realize p hp).1)).pair ((fit u hu).pair
    ((fit v hv).pair (Fits.residue S (fun p => cell m (z p)) 16 (by decide))))
  suffices H : Fits S (view m) (s.card * (s.card * (s.card * 16))) by
    obtain ⟨t,ht,h⟩ := H
    exact ⟨t,budget (by omega) hs ht,h⟩
  apply code.decode
  intro p hp q hq h
  simp only [Prod.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  apply read m p hp q hq a _ d
  rw [← he p hp,← he q hq,abs_le]
  have h₁ := abs_le.mp (close_of_cell b)
  have h₂ := abs_le.mp (close_of_cell c)
  constructor <;> linarith

theorem states_sparse (pb : PrefixBound) : Sparse states label := by
  apply sparse_gap pb Prod.fst (fun p => exp₂ (p.2+p.1+offset)) Prod.snd
  · rintro ⟨x,r⟩ ⟨hx,hr,h⟩
    change x ∈ Ico (0:ℝ) 1 at hx
    change r ∈ Ico (0:ℝ) 1 at hr
    change Tangent x r at h
    obtain ⟨a,ha,h₁,h₂⟩ := h.pair 0
    simp only [pow_zero,div_one] at h₂
    have hu := h₁.2 0
    have hv := h₂.2 0
    simp only [pow_zero, one_mul] at hu hv
    have h₃ := scale_range hx hr
    refine ⟨⟨h.base,hx.1,by simpa using hx.2.le.trans (by norm_num : (1:ℝ) ≤ 6)⟩,
      x+a,⟨hu,by linarith [hx.1,ha.1],by linarith [hx.2,ha.2]⟩,
      _,⟨hv,by linarith [hx.1,ha.1],by linarith [hx.2,ha.2]⟩,?_⟩
    dsimp
    ring
  · intro m p hp q hq e₁ hgap e₄
    refine Prod.ext e₁ (mod_cell ?_ e₄)
    have h := abs_le.mp (close_of_cell e₁)
    have hr := inverse_gap (a:=p.2+p.1+offset) (scale_range hq.1 hq.2.1).1
    have hl := inverse_gap (a:=q.2+q.1+offset) (scale_range hp.1 hp.2.1).1
    rw [abs_sub_comm] at hl
    rw [abs_le]
    constructor <;> linarith

theorem increments_sparse (pb : PrefixBound) : Sparse increments cell := by
  choose! y hy hf using fun w (hw : w ∈ increments) => limits_fiber hw.2
  apply sparse_gap pb y id id
  · intro w hw
    obtain ⟨hb,hf⟩ := hf w hw
    have hh := hf 0
    rw [pow_zero,one_mul] at hh
    have hx : y w ∈ phases ∩ Icc 0 6 := ⟨hb,(hy w hw).1,by linarith [(hy w hw).2]⟩
    exact ⟨hx,y w,hx,y w+w,⟨hh,add_nonneg (hy w hw).1 hw.1.1,
      by linarith [(hy w hw).2,hw.1.2]⟩,by simp⟩
  exact fun m _ _ _ _ _ h e => mod_cell (by simp only [id_eq] at h; linarith [width_pos m]) e

theorem phase_contradiction (inf : (phases ∩ Icc 0 1).Infinite)
    (pb : PrefixBound) (nr : NoRay) : False :=
  no_sparse_walk (states_nonempty inf) transport compact_increments (unit_increments nr)
    (aperiodic nr) invariant_increments (increments_sparse pb) (states_sparse pb)

end
end Knuth

/- Knuth.NoRay -/
/-!
Two consecutive coefficients suffice to fill a grid of ratios. This
avoids a separate density theorem about the logarithms of factorials.
-/
namespace Knuth
open Real Set
noncomputable section

private theorem scale_coeff (H t : ℝ) (l : ℤ) (d : ℕ) :
    coeff (exp₂ (t+l)) H d = exp₂ l * coeff (exp₂ t) H d := by
  rw [eadd,coeff,coeff]
  ring

private theorem normalize_coeff {H : ℝ} (h : 0 < H) (t : ℝ) (d : ℕ) :
    ∃ l : ℤ, 1 ≤ coeff (exp₂ (t+l)) H d ∧ coeff (exp₂ (t+l)) H d ≤ 2 := by
  let u := coeff (exp₂ t) H d
  have hp : 0 < u := by unfold u coeff; have := ep t; positivity
  let z := logb 2 u
  have hu : exp₂ z = u := Real.rpow_logb (by norm_num) (by norm_num) hp
  have he : coeff (exp₂ (t + (↑(-⌊z⌋):ℝ))) H d = exp₂ (Int.fract z) := by
    rw [scale_coeff,Int.cast_neg,Int.fract,sub_eq_neg_add,eadd,hu]
  refine ⟨-⌊z⌋,?_⟩
  rw [he]
  refine ⟨one_le_rpow (by norm_num) (Int.fract_nonneg _),?_⟩
  exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (Int.fract_lt_one z)).le.trans_eq (by simp)

private theorem consecutive (t H : ℝ) (d k : ℕ) (l : ℤ) :
    coeff (exp₂ (t + (↑(l + (k:ℤ)):ℝ))) H (d+1) =
      ((2:ℝ)^k * H / (d+1)) * coeff (exp₂ (t+l)) H d := by
  rw [Int.cast_add,Int.cast_natCast,← add_assoc,eadd (t+l),enat,coeff,coeff,
    Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

private theorem approximate_ratio {H r : ℝ} (hH : 0 < H)
    (hr : 1 ≤ r) (hr' : r ≤ 2) (m : ℕ) :
    ∃ d k : ℕ, 0 < d ∧ 0 < (2:ℝ)^k * H / (d+1) ∧ (2:ℝ)^k * H / (d+1) ≤ r ∧
      r - (2:ℝ)^k * H / (d+1) ≤ width m := by
  have hp : 0 < r := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*(2:ℝ)^m*r/H) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hH, ← lt_div_iff₀ hp] at hk
  let d := ⌊(2:ℝ)^k * H/r⌋₊
  have hd : (2*(2:ℝ)^m) ≤ d := by
    have hh := Nat.le_floor (n:=2*2^m) (a:=(2:ℝ)^k*H/r) (by push_cast; exact hk.le)
    change 2*2^m ≤ d at hh
    exact_mod_cast hh
  have hd' : 0 < d := by exact_mod_cast ((show (0:ℝ)<2*2^m by positivity).trans_le hd)
  have hc : (d:ℝ)+1 > 0 := by positivity
  have hi : (2:ℝ)^k*H/r < d+1 := Nat.lt_floor_add_one _
  have lo : (d:ℝ) ≤ (2:ℝ)^k*H/r := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ hp] at hi
  rw [le_div_iff₀ hp] at lo
  refine ⟨d,k,hd',by positivity,(div_le_iff₀ hc).mpr (by linarith),?_⟩
  have hh : r - (2:ℝ)^k*H/(d+1) ≤ 2/(d+1) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hc]
    linarith
  refine hh.trans ?_
  rw [width, ← one_div, div_le_div_iff₀ hc (by positivity)]
  linarith

theorem ratio_grid {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases) {r : ℝ} (hr : 1 ≤ r)
    (hr' : r ≤ 2) (m : ℕ) :
    ∃ u v : ℝ, Seen u ∧ Seen v ∧ 0 ≤ u ∧ u ≤ 4 ∧ 1 ≤ v ∧ v ≤ 2 ∧
      |u-r*v| ≤ 2*width m := by
  let H := |Real.log 2*a|
  have hH : 0 < H := abs_pos.mpr (mul_ne_zero
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne' ha)
  obtain ⟨d,k,hd,hq,hqr,he⟩ := approximate_ratio hH hr hr' m
  obtain ⟨l,hv,hv'⟩ := normalize_coeff hH t d
  refine ⟨_,_,ray_magnitudes ha hp ray (l+k) (Nat.succ_pos d),
    ray_magnitudes ha hp ray l hd,?_⟩
  rw [consecutive]
  let q := (2:ℝ)^k*H/(d+1)
  let v := coeff (exp₂ (t+l)) H d
  change 0 ≤ q*v ∧ q*v ≤ 4 ∧ 1 ≤ v ∧ v ≤ 2 ∧ |q*v-r*v| ≤ 2*width m
  have hq' : 0 < q := hq
  have hv₀ : 0 ≤ v := le_trans zero_le_one hv
  have hq₂ : q ≤ 2 := hqr.trans hr'
  refine ⟨mul_nonneg hq'.le hv₀,?_,hv,hv',?_⟩
  · exact (mul_le_mul hq₂ hv' hv₀ (by norm_num)).trans_eq (by norm_num)
  rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hqr),abs_of_nonneg hv₀,mul_comm]
  exact mul_le_mul hv' he (sub_nonneg.mpr hqr) (by norm_num)

private theorem localize {z : ℝ} (h : Seen z) (hz : 0 ≤ z) (hz' : z ≤ 4) :
    ∃ x ∈ phases ∩ Icc 0 6, ∃ y ∈ phases ∩ Icc 0 6, x-y=z := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  have ha := phases_add hx (-⌊y⌋)
  have hb := phases_fract hy
  rw [Int.cast_neg] at ha
  have h₁ := Int.fract_nonneg y
  have h₂ := Int.fract_lt_one y
  have eq : x + -(⌊y⌋:ℝ) - Int.fract y = z := by unfold Int.fract; linarith
  exact ⟨_,⟨ha,by linarith,by linarith⟩,_,⟨hb,h₁,by linarith⟩,eq⟩


private def grid (n i : ℕ) : ℝ := 1 + (i:ℝ)*width n

private theorem grid_range {n i : ℕ} (h : i < 2^n) : 1 ≤ grid n i ∧ grid n i ≤ 2 := by
  have hh : (i:ℝ) ≤ 2^n := by exact_mod_cast h.le
  unfold grid
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (width_pos _).le)
  · have H := mul_le_mul_of_nonneg_right hh (width_pos n).le
    rw [width,mul_inv_cancel₀ (by positivity)] at H
    unfold width
    linarith

private theorem grid_unique {n i j : ℕ} (h : |grid n i - grid n j| ≤ 10*width (n+4)) :
    i = j := by
  have hw : width (n+4) = width n/16 := by rw [width_add]; norm_num [width]; ring
  rw [hw,grid,grid,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_pos (width_pos _)] at h
  by_contra he
  have hh : 1 ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne he with h'|h'
    · have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast h'
      exact le_abs.mpr (Or.inr (by linarith))
    · have h₁ : (j:ℝ)+1 ≤ i := by exact_mod_cast h'
      exact le_abs.mpr (Or.inl (by linarith))
  linarith [mul_le_mul_of_nonneg_right hh (width_pos n).le, width_pos n]

private theorem ratio_close {r r' u u' v v' δ : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 2) (hv : 1 ≤ v')
    (h : |u-r*v| ≤ 2*δ) (h' : |u'-r'*v'| ≤ 2*δ)
    (hu : |u-u'| ≤ 2*δ) (ht : |v-v'| ≤ 2*δ) : |r-r'| ≤ 10*δ := by
  have hd : 0 ≤ δ := by linarith [abs_nonneg (u-u')]
  have ha : |r*(v-v')| ≤ 4*δ := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ r)]
    exact (mul_le_mul hr' ht (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  refine (le_mul_of_one_le_right (abs_nonneg _) hv).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ v' by linarith), ← abs_mul,abs_le]
  rw [abs_le] at h h' hu ha
  constructor <;> linarith

theorem ray_count {t a : ℝ} {p : ℕ} (ha : a ≠ 0) (hp : 0 < p)
    (ray : ∀ n : ℕ, t + a / ((2:ℝ)^p)^n ∈ phases)
    (n : ℕ) (s : Finset ℤ) (hs : ∀ x ∈ phases ∩ Icc 0 6, cell (n+4) x ∈ s) :
    2^n ≤ s.card^4 := by
  let m := n+4
  let A := phases ∩ Icc 0 6
  have h (i : Fin (2^n)) : ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∃ w ∈ A,
      1 ≤ z-w ∧ |x-y-grid n i*(z-w)| ≤ 2*width m := by
    obtain ⟨hl,hr⟩ := grid_range i.isLt
    obtain ⟨u,v,hu,hv,hu₁,hu₂,hv₁,hv₂,hh⟩ := ratio_grid ha hp ray hl hr m
    obtain ⟨x,hx,y,hy,eq⟩ := localize hu hu₁ hu₂
    obtain ⟨z,hz,w,hw,eq'⟩ := localize hv (by linarith) (by linarith)
    exact ⟨x,hx,y,hy,z,hz,w,hw,by rwa [eq'],by rwa [eq,eq']⟩
  choose x hx y hy z hz w hw hv he using h
  let f (i : Fin (2^n)) : ↥s × ↥s × ↥s × ↥s :=
    (⟨_,hs _ (hx i)⟩,⟨_,hs _ (hy i)⟩,⟨_,hs _ (hz i)⟩,⟨_,hs _ (hw i)⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply grid_unique
    have H (a b c d : ℝ) (ha : cell m a = cell m c) (hb : cell m b = cell m d) :
        |(a-b)-(c-d)| ≤ 2*width m := by
      have ha' := close_of_cell ha
      have hb' := close_of_cell hb
      rw [abs_le] at ha' hb' ⊢
      constructor <;> linarith
    have hi := grid_range i.isLt
    exact ratio_close hi.1 hi.2 (hv j) (he i) (he j)
      (H _ _ _ _ (congrArg (fun u => u.1.val) hij) (congrArg (fun u => u.2.1.val) hij))
      (H _ _ _ _ (congrArg (fun u => u.2.2.1.val) hij) (congrArg (fun u => u.2.2.2.val) hij))
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hc
  exact hc.trans_eq (by ring)

end
end Knuth

/- Knuth.Finite -/
namespace Knuth
open Real Set Filter OMA.S_oeis_a139003
open scoped Topology
noncomputable section

theorem phase_exists : phases.Nonempty := by
  have H (i : ℕ) : ∃ n : ℕ, i + 4 ≤ n ∧ Reachable n := by
    induction i with
    | zero => exact ⟨4,le_rfl,Reachable.four⟩
    | succ i ih =>
      obtain ⟨n,hn,hr⟩ := ih
      have hh := Nat.lt_factorial_self (n:=n) (by omega)
      exact ⟨n.factorial,by omega,Reachable.factorial hr⟩
  choose n hn hr using H
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono (f:=id)
    (fun i => (Nat.le_add_right i 4).trans (hn i)) tendsto_id
  have hL : Tendsto (fun i => height (n i)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_iff.mpr ht))
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => Int.fract (height (n i))) (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  exact ⟨x,phase_limit (m:=n ∘ φ) (j:=fun i => ⌊height (n (φ i))⌋)
    (Eventually.of_forall fun i => ⟨by have := hn (φ i); simp only [Function.comp_apply]; omega,
      hr _⟩) (tendsto_floor_atTop.comp (hL.comp hφ.tendsto_atTop)) hx⟩

end
end Knuth

/- Knuth.Grid -/
/-! Dyadic counting for arbitrary invariant subsets of the unit interval. -/
namespace Knuth.Box
open Finset Filter
open scoped Topology
noncomputable section
open Classical

def grid (S : Set ℝ) (n : ℕ) :=
  (Icc (0:ℤ) (2^n)).filter (fun k => ∃ x ∈ S, cell n x = k)

def UnitSet (S : Set ℝ) := S ⊆ Set.Icc (0:ℝ) 1

variable {S : Set ℝ} {a x : ℝ} {n j d : ℕ} {u : ℤ}

theorem mem_grid (hs : UnitSet S) : u ∈ grid S n ↔ ∃ x ∈ S, cell n x = u := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,hx,rfl⟩ := h
  have hh := hs hx
  refine mem_Icc.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) hh.1),?_⟩
  unfold cell
  conv_rhs => rw [← Int.floor_intCast (R:=ℝ) ((2:ℤ)^n)]
  apply Int.floor_mono
  push_cast
  exact mul_le_of_le_one_right (by positivity) hh.2

theorem entry (hs : UnitSet S) (hx : x ∈ S) (n : ℕ) : cell n x ∈ grid S n :=
  (mem_grid hs).2 ⟨x,hx,rfl⟩

theorem tail_unit (s : ℕ) (x : ℝ) : tail s x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem grid_bound (S : Set ℝ) (n : ℕ) : (grid S n).card ≤ 2^n+1 := by
  have h := card_filter_le (Icc (0:ℤ) (2^n)) (fun k => ∃ x ∈ S, cell n x = k)
  rw [Int.card_Icc] at h
  refine h.trans ?_
  rw [Int.toNat_le]
  push_cast
  omega

def expand (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ (Icc (-1:ℤ) 1)).image (fun p => p.1+p.2)

theorem expand_size (A : Finset ℤ) : (expand A).card ≤ A.card * 3 :=
  card_image_le.trans (by rw [card_product]; exact le_rfl)

theorem expand_mem {A : Finset ℤ} {y : ℝ} (h : cell n y ∈ A)
    (hd : |x-y| < width n) : cell n x ∈ expand A := by
  rw [width, ← one_div,lt_div_iff₀ (by positivity),mul_comm, ← abs_of_pos
    (by positivity : 0 < (2:ℝ)^n), ← abs_mul,abs_lt,mul_sub] at hd
  have h₁ : (↑(cell n x):ℝ) < cell n y + (2:ℝ) := by
    unfold cell
    linarith [Int.floor_le ((2:ℝ)^n*x),Int.lt_floor_add_one ((2:ℝ)^n*y)]
  have h₂ : (↑(cell n y):ℝ) < cell n x + (2:ℝ) := by
    unfold cell
    linarith [Int.floor_le ((2:ℝ)^n*y),Int.lt_floor_add_one ((2:ℝ)^n*x)]
  have e : cell n x < cell n y + 2 := by exact_mod_cast h₁
  have e' : cell n y < cell n x + 2 := by exact_mod_cast h₂
  exact mem_image.mpr ⟨(cell n y,cell n x-cell n y),
    mem_product.mpr ⟨h,mem_Icc.mpr (by omega)⟩,by simp⟩

theorem high_record (f : ℕ → ℝ) (big : ∀ C, ∃ n, C < f n) (N : ℕ) (T : ℝ) :
    ∃ m > N, T < f m ∧ ∀ i ≤ m, f i ≤ f m := by
  obtain ⟨j,_,hj⟩ := (range (N+1)).exists_max_image f (by simp)
  obtain ⟨n,hn⟩ := big (max (f j) T)
  obtain ⟨m,hmem,hm⟩ := (range (n+1)).exists_max_image f (by simp)
  have hmn := mem_range.mp hmem
  have H := max_lt_iff.mp (hn.trans_le (hm n (mem_range.mpr (by omega))))
  exact ⟨m,lt_of_not_ge fun le => H.1.not_ge (hj m (mem_range.mpr (by omega))),
    H.2,fun i hi => hm i (mem_range.mpr (by omega))⟩

def witnesses (n : ℕ) := Set.Icc (0:ℝ) 1 ∩ level n

theorem witness_unit (n : ℕ) : UnitSet (witnesses n) := fun _ h => h.1

theorem witness_mono {m n : ℕ} (hmn : m ≤ n) : witnesses n ⊆ witnesses m := by
  rintro t ⟨ht,M,hM,hr,j,hj,he⟩
  exact ⟨ht,M,hM,hr,j,by omega,he⟩

/-- All integer translates, with room for a lift near the unit interval. -/
def region (n : ℕ) : Set ℝ := {v | ∃ t ∈ witnesses (n+3), ∃ z : ℤ, v = t + z}

theorem region_mono {m n : ℕ} (hmn : m ≤ n) : region n ⊆ region m := by
  rintro v ⟨t,h,z,rfl⟩
  exact ⟨t,witness_mono (by omega) h,z,rfl⟩

end
end Knuth.Box

/- Knuth.Boxes -/
/-! Endpoint constraints in a product of dyadic grids. The endpoint
may use any real representatives of the prescribed cells. -/
namespace Knuth.Box
open Finset Filter
noncomputable section
open Classical

abbrev Family (r : ℕ) := Fin r → Set ℝ
abbrev Word (r : ℕ) := Fin r → ℤ

variable {r n j : ℕ} {a x : ℝ} {U : Family r}

def rect (U : Family r) (n : ℕ) := Fintype.piFinset (fun i => grid (U i) n)

def admits (x : ℝ) (n : ℕ) (w : Word r) : Prop :=
  ∃ y : Fin r → ℝ, (∀ i, cell n (y i) = w i) ∧ x + ∑ i, y i ∈ region n

def routes (x : ℝ) (U : Family r) (n : ℕ) := (rect U n).filter (admits x n)

theorem rect_card (U : Family r) (n : ℕ) :
    (rect U n).card = ∏ i, (grid (U i) n).card := Fintype.card_piFinset _

theorem mem_route {w : Word r} : w ∈ routes x U n ↔
    (∀ i, w i ∈ grid (U i) n) ∧ admits x n w := by
  rw [routes,mem_filter,rect,Fintype.mem_piFinset]

def slice (S : Set ℝ) (j : ℕ) (k : ℤ) := S ∩ {y | cell j y = k}

def cut (U : Family r) (j : ℕ) (v : Word r) : Family r := fun i => slice (U i) j (v i)

theorem unit_slice {S : Set ℝ} (hs : UnitSet S) (j : ℕ) (k : ℤ) : UnitSet (slice S j k) :=
  fun _ h => hs h.1

theorem partition_mass {S : Set ℝ} (hs : UnitSet S) (hj : j ≤ n) :
    ∑ k ∈ grid S j, (grid (slice S j k) n).card ≤ (grid S n).card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro k hk
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hk
    obtain ⟨x,hx,rfl⟩ := (mem_grid (unit_slice hs _ _)).mp hl
    exact entry hs hx.1 _
  intro k _ l _ hkl
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx,rfl⟩ := (mem_grid (unit_slice hs _ _)).mp hu
  obtain ⟨y,hy,he⟩ := (mem_grid (unit_slice hs _ _)).mp hv
  exact hkl (hx.2.symm.trans ((cell_mono he.symm hj).trans hy.2))

theorem routes_sub (hs : ∀ i, UnitSet (U i)) (hj : j ≤ n) (x : ℝ) :
    (routes x U n).card ≤ ∑ v ∈ routes x U j, (routes x (cut U j v) n).card := by
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro w hw
  obtain ⟨hm,y,hy,hp⟩ := mem_route.mp hw
  have h (i : Fin r) : ∃ t ∈ U i, cell n t = w i := (mem_grid (hs i)).mp (hm i)
  choose t ht he using h
  let v : Word r := fun i => cell j (t i)
  refine mem_biUnion.mpr ⟨v,mem_route.mpr ⟨fun i => entry (hs i) (ht i) _,y,
    fun i => cell_mono ((hy i).trans (he i).symm) hj,region_mono hj hp⟩,mem_route.mpr ⟨?_,y,hy,hp⟩⟩
  exact fun i => (mem_grid (unit_slice (hs i) j (v i))).mpr ⟨t i,⟨ht i,rfl⟩,he i⟩

end
end Knuth.Box

/- Knuth.Holes -/
/-! A gap in the phase set forces gaps at all sufficiently fine scales,
uniformly in the location of the interval. -/
namespace Knuth.Box
open Real Set Filter
open scoped Topology
noncomputable section

/-- A one-sided interval in a dyadic zoom fills the entire phase circle.
The same derivative that transports a pair transports all offsets at once.
On the unit interval the derivative of 2ˣ is at least 1/2. -/
theorem full_of_interval {a : ℕ → ℝ} {k : ℕ → ℕ}
    (ha : ∀ i, a i ∈ Icc (0:ℝ) 1) (hk : Tendsto k atTop atTop)
    (dense : ∀ d ∈ Icc (0:ℝ) 2, ∀ i, ∃ v ∈ level (k i),
      |(2:ℝ)^(k i)*(v-a i)-d| ≤ 2*width i) : phases = univ := by
  let b i := (2:ℝ)^(k i)*exp₂ (a i)
  obtain ⟨⟨x,y⟩,⟨hx,_⟩,φ,hφ,hp⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=fun i => (a i,Int.fract (b i))) (fun i => ⟨ha i,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  have ht := hφ.tendsto_atTop
  have hx' : Tendsto (a ∘ φ) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hp
  have hy : Tendsto (fun i => Int.fract (b (φ i))) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hp
  apply eq_univ_of_forall
  intro z
  let w := z-x-y
  let d := Int.fract w/(exp₂ x * log 2)
  have hl : 1/2 ≤ exp₂ x * log 2 := scale_log.1.trans
    (le_mul_of_one_le_left (by positivity) (one_le_rpow (by norm_num) hx.1))
  have hd : 0 ≤ d := div_nonneg (Int.fract_nonneg _) (by linarith)
  have hd' : d ≤ 2 := (div_le_iff₀ (by linarith : 0 < exp₂ x * log 2)).mpr
    (by linarith [Int.fract_lt_one w])
  choose v hv he using dense d ⟨hd,hd'⟩
  have h : Tendsto (fun i => (2:ℝ)^(k i)*(v i-a i)) atTop (𝓝 d) := by
    have hw : Tendsto width atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) he (by simpa using hw.const_mul 2)
  obtain ⟨hv',hh⟩ := secant_limit (v:=v ∘ φ) (k:=fun i => (k (φ i):ℤ))
    (d:=d) hx' (tendsto_natCast_atTop_atTop.comp (hk.comp ht))
    (by simpa only [Int.cast_natCast,enat,Function.comp_def] using h.comp ht)
  have H : x+(y+Int.fract w) ∈ phases := by
    apply transfer (t:=v ∘ φ) (k:=k ∘ φ) (a:=fun i => ⌊b (φ i)⌋)
      (fun i => subset_closure (hv _)) hv' (hk.comp ht)
    rw [mul_assoc,div_mul_cancel₀ _ (by linarith : exp₂ x * log 2 ≠ 0)] at hh
    exact (hy.add hh).congr fun i => by
      simp only [Int.cast_natCast,enat,Function.comp_apply,Int.fract,b]
      unfold exp₂;ring
  convert phases_add H ⌊w⌋ using 1
  unfold w Int.fract
  ring

def Holes (J : ℕ) (D : ℝ) : Prop :=
  ∀ j ≥ J, ∀ t : ℝ, ∃ u ∈ Icc t (t+D*width j), ∀ v ∈ region j, 2*width j < |v-u|

theorem holes (h : phases ≠ univ) : ∃ J : ℕ, ∃ D : ℝ, 1 ≤ D ∧ Holes J D := by
  by_contra! hn
  have bad (n : ℕ) := hn (2*n+4) (2*2^n) (by
    linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)])
  simp only [Holes,not_forall,not_exists,not_and,not_lt] at bad
  choose j hj t ht using bad
  let k n := j n-n
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (f:=id)
    (fun n => show n ≤ j n-n by have := hj n;omega) tendsto_id
  apply h
  apply full_of_interval (a:=fun n => Int.fract (t n))
    (fun i => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩) hk
  intro d hd n
  have hj' := hj n
  have hk' : 4 ≤ k n := by unfold k;omega
  have hw : (2:ℝ)^n * width (j n) = width (k n) := by
    rw [show j n = k n+n by unfold k;omega,width,pow_add,width];field_simp
  have hw' : (2:ℝ)^(k n)*width (j n) = width n := by
    rw [show j n = k n+n by unfold k;omega,width,pow_add,width];field_simp
  obtain ⟨_,⟨v,⟨hx,M,hM,hr,f,hf,he⟩,z,rfl⟩,hv⟩ := ht n (t n + d*width (k n))
    ⟨le_add_of_nonneg_right (mul_nonneg hd.1 (width_pos _).le),by
      rw [mul_assoc,hw]; linarith [mul_le_mul_of_nonneg_right hd.2 (width_pos (k n)).le]⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  have hi : z-⌊t n⌋ ≤ 3 := by
    have w₁ := width_anti hk'
    have w₂ := width_anti (show 4 ≤ j n by omega)
    rw [show width 4 = 1/16 by norm_num [width]] at w₁ w₂
    have H : (↑(z-⌊t n⌋):ℝ) ≤ 3 := by
      push_cast
      linarith [hx.1,Int.lt_floor_add_one (t n),mul_le_mul_of_nonneg_right hd.2 (width_pos (k n)).le]
    exact_mod_cast H
  refine ⟨v+z-⌊t n⌋,⟨M,hM,hr,f-(z-⌊t n⌋),by unfold k;omega,by push_cast;linarith⟩,?_⟩
  have one : (2:ℝ)^(k n)*width (k n) = 1 := mul_inv_cancel₀ (by positivity)
  rw [abs_le,Int.fract]
  constructor <;> linarith [congrArg (d * ·) one,
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^(k n)),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^(k n))]

end
end Knuth.Box

/- Knuth.Rectangle -/
/-! Any full Cartesian product of allowed children has bounded
geometric mean cardinality, independently of the block length. -/
namespace Knuth.Box
open Finset
noncomputable section
open Classical

variable {m j r J : ℕ} {D x : ℝ} {S : Set ℝ} {U : Family r}

def Cluster (S : Set ℝ) (j : ℕ) := ∀ u ∈ S, ∀ v ∈ S, cell j u = cell j v

theorem cluster_slice (S : Set ℝ) (j : ℕ) (k : ℤ) : Cluster (slice S j k) j :=
  fun _ hu _ hv => hu.2.trans hv.2.symm

private theorem residue (m : ℕ) (x : ℝ) : cell m (tail j x) ∈ Ico (0:ℤ) (2^m) :=
  (color m ((2:ℝ)^j*x)).property

theorem cluster_gap (hs : UnitSet S) (hc : Cluster S j) {u v : ℤ}
    (hu : u ∈ grid S (j+m)) (hv : v ∈ grid S (j+m)) : v-u < (2:ℤ)^m := by
  obtain ⟨a,ha,rfl⟩ := (mem_grid hs).mp hu
  obtain ⟨b,hb,rfl⟩ := (mem_grid hs).mp hv
  have h₁ := (mem_Ico.mp (residue (j:=j) m a)).1
  have h₂ := (mem_Ico.mp (residue (j:=j) m b)).2
  rw [cell_tail,hc a ha b hb] at h₁
  rw [cell_tail] at h₂
  omega

theorem cluster_count (hs : UnitSet S) (hc : Cluster S j) (m : ℕ) :
    (grid S (j+m)).card ≤ 2^m := by
  by_cases hn : (grid S (j+m)).Nonempty
  · let k := (grid S (j+m)).min' hn
    have hh : grid S (j+m) ⊆ Ico k (k+2^m) :=
      fun l hl => mem_Ico.mpr ⟨min'_le _ _ hl,by
        have h : l-k < (2:ℤ)^m := cluster_gap hs hc (min'_mem _ hn) hl
        omega⟩
    refine (card_le_card hh).trans ?_
    rw [Int.card_Ico,Int.toNat_le]
    push_cast
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem width_split (j m : ℕ) : (2:ℝ)^m * width (j+m) = width j := by
  rw [width,width,pow_add]
  field_simp

private theorem switch (r : ℕ) (f : Fin r → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hf : ∀ i, f i ≤ e) (s : Finset (Fin r)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ ∑ i ∈ s, f i) :
    ∃ b : Finset (Fin r), (∑ i ∈ b, f i) ≤ t ∧ t ≤ (∑ i ∈ b, f i)+e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simpa,by simpa using ht'.trans (le_add_of_nonneg_right he)⟩
  | @insert a s ha ih =>
    by_cases h : t ≤ ∑ i ∈ s, f i
    · exact ih h
    rw [sum_insert ha] at ht'
    exact ⟨s,le_of_not_ge h,by linarith [hf a]⟩

private theorem amplitude (n : ℕ) (y : ℝ) :
    0 ≤ y - cell n y * width n ∧ y - cell n y * width n ≤ width n := by
  have hi : (2:ℝ)^n * width n = 1 := mul_inv_cancel₀ (by positivity)
  have he : (2:ℝ)^n*y*width n = y := by rw [mul_right_comm,hi,one_mul]
  have hw := width_pos n
  unfold cell
  constructor <;> linarith [mul_le_mul_of_nonneg_right (Int.floor_le ((2:ℝ)^n*y)) hw.le,
    mul_le_mul_of_nonneg_right (Int.lt_floor_add_one ((2:ℝ)^n*y)).le hw.le]

private theorem proxy (hr : r = 2^m) (v : Word r) (h : admits x (j+m) v) :
    ∃ p ∈ region j, x + (∑ i, (v i:ℝ)*width (j+m)) ≤ p ∧
      p ≤ x + (∑ i, (v i:ℝ)*width (j+m)) + width j := by
  obtain ⟨y,hy,hp⟩ := h
  have H (i : Fin r) : 0 ≤ y i - v i * width (j+m) ∧ y i - v i * width (j+m) ≤ width (j+m) :=
    by rw [← hy i]; exact amplitude _ _
  have h₁ := sum_nonneg (s:=univ) (fun i _ => (H i).1)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => (H i).2)
  rw [sum_sub_distrib] at h₁ h₂
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  have hh : (r:ℝ)*width (j+m) = width j := by rw [hr]; push_cast; exact width_split _ _
  rw [hh] at h₂
  exact ⟨_,region_mono (Nat.le_add_right j m) hp,by linarith,by linarith⟩

private theorem span_bound (holes' : Holes J D) (hj : J ≤ j) (hr : r = 2^m)
    (l u : Word r) (gap : ∀ i, u i - l i < (2:ℤ)^m)
    (allow : ∀ v : Word r, (∀ i, v i = l i ∨ v i = u i) → admits x (j+m) v) :
    (∑ i, ((u i:ℝ) - l i)) < D*r := by
  let f (i : Fin r) := ((u i:ℝ) - l i) * width (j+m)
  let t := x + ∑ i, (l i:ℝ)*width (j+m)
  have hw := width_pos (j+m)
  have hd : (r:ℝ)*width (j+m) = width j := by rw [hr]; push_cast; exact width_split _ _
  have hf (i : Fin r) : f i ≤ width j := by
    rw [← hd]
    apply mul_le_mul_of_nonneg_right _ hw.le
    have he : u i - l i < (r:ℤ) := by rw [hr]; push_cast; exact gap i
    exact_mod_cast he.le
  by_contra! h
  obtain ⟨z,hz,hgap⟩ := holes' j hj t
  have ht : z-t ≤ ∑ i, f i := by
    unfold f
    rw [← sum_mul]
    have H := mul_le_mul_of_nonneg_right h hw.le
    rw [mul_assoc,hd] at H
    linarith [hz.2]
  obtain ⟨b,hb,hb'⟩ := switch r f (width j) (width_pos j).le hf univ _ (sub_nonneg.mpr hz.1) ht
  let v : Word r := fun i => if i ∈ b then u i else l i
  have h₁ : ∀ i, v i = l i ∨ v i = u i := by
    intro i
    unfold v
    split <;> simp
  obtain ⟨p,hp,hp₁,hp₂⟩ := proxy hr v (allow v h₁)
  have eq : x + (∑ i, (v i:ℝ)*width (j+m)) = t + ∑ i ∈ b, f i := by
    have e (i : Fin r) : (v i:ℝ)*width (j+m) =
        (l i:ℝ)*width (j+m) + (if i ∈ b then f i else 0) := by
      by_cases hi : i ∈ b <;> simp [v,hi,f]
      ring
    simp_rw [e]
    rw [sum_add_distrib,sum_ite_mem,univ_inter,← add_assoc]
  rw [eq] at hp₁ hp₂
  rcases le_abs.mp (hgap p hp).le with H|H <;> linarith [width_pos j]

private theorem avg_prod {A : Fin r → Finset ℤ} (hr : 0 < r)
    (h : (∑ i, ((A i).card:ℝ)) ≤ D*r) :
    ((Fintype.piFinset A).card:ℝ) ≤ D^r := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have H := Real.geom_mean_le_arith_mean univ (fun _ : Fin r => (1:ℝ))
    (fun i => ((A i).card:ℝ)) (by simp) (by simpa) (fun _ _ => by positivity)
  simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at H
  have hh := H.trans ((div_le_iff₀ hp).mpr h)
  have hh' := pow_le_pow_left₀ (by positivity) hh r
  rw [Real.rpow_inv_natCast_pow (by positivity) hr.ne'] at hh'
  rw [Fintype.card_piFinset,Nat.cast_prod]
  exact hh'

theorem rectangle_bound (holes' : Holes J D) (hd : 1 ≤ D) (hj : J ≤ j) (hr : r = 2^m)
    (hs : ∀ i, UnitSet (U i)) (hc : ∀ i, Cluster (U i) j)
    (A : Fin r → Finset ℤ) (ha : Fintype.piFinset A ⊆ routes x U (j+m)) :
    ((Fintype.piFinset A).card:ℝ) ≤ (D+1)^r := by
  by_cases hn : (Fintype.piFinset A).Nonempty
  · obtain ⟨w,hw⟩ := hn
    have he (i : Fin r) : (A i).Nonempty := ⟨_,Fintype.mem_piFinset.mp hw i⟩
    let l : Word r := fun i => (A i).min' (he i)
    let u : Word r := fun i => (A i).max' (he i)
    have hl (i : Fin r) : l i ∈ A i := min'_mem _ _
    have hu (i : Fin r) : u i ∈ A i := max'_mem _ _
    have gap (i : Fin r) : u i - l i < (2:ℤ)^m :=
      cluster_gap (hs i) (hc i) ((mem_route.mp (ha (Fintype.mem_piFinset.mpr hl))).1 i)
        ((mem_route.mp (ha (Fintype.mem_piFinset.mpr hu))).1 i)
    have H := span_bound (x:=x) holes' hj hr l u gap (fun v hv =>
      (mem_route.mp (ha (Fintype.mem_piFinset.mpr (fun i =>
        (hv i).elim (fun h => h.symm ▸ hl i) (fun h => h.symm ▸ hu i))))).2)
    apply avg_prod (by rw [hr]; positivity)
    have hcard (i : Fin r) : ((A i).card:ℝ) ≤ (u i:ℝ)-l i+1 := by
      have hh : A i ⊆ Icc (l i) (u i) :=
        fun k hk => mem_Icc.mpr ⟨min'_le _ k hk,le_max' _ k hk⟩
      have hn := card_le_card hh
      rw [Int.card_Icc] at hn
      have hh' : l i ≤ u i := min'_le (A i) _ (hu i)
      have : ((A i).card:ℤ) ≤ u i - l i + 1 := by omega
      exact_mod_cast this
    refine (sum_le_sum (fun i _ => hcard i)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  exact pow_nonneg (by linarith) _

end
end Knuth.Box

/- Knuth.Weights -/
/-! A finite weighted counting inequality. If every allowed product
is small, the sum of slightly fractional powers of product weights is
uniformly bounded. This is where correlations between moves are allowed. -/
namespace Knuth.Box
open Finset Real
noncomputable section
open Classical

variable {r : ℕ} {e M A : ℝ}

private theorem mix (he : 0 < e) (he' : e < 1/2) (hM : 1 ≤ M)
    (s : Finset (Word r)) (w : Word r → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hm : ∑ v ∈ s, w v ≤ 1) (hs : ∑ v ∈ s, √(w v) ≤ M) :
    ∑ v ∈ s, (w v) ^ (1-e) ≤ M ^ (2*e) := by
  have hp := zero_lt_one.trans_le hM
  have p : 0 ≤ 1-2*e := by linarith
  have q : 0 ≤ 2*e := by positivity
  have aux (v : Word r) : (w v) ^ (1-e) / M^(2*e) ≤
      (1-2*e)*w v + (2*e)*(√(w v)/M) := by
    have H := geom_mean_le_arith_mean2_weighted p q (hw v)
      (div_nonneg (sqrt_nonneg (w v)) hp.le) (by ring)
    rw [div_rpow (sqrt_nonneg _) hp.le,sqrt_eq_rpow, ← Real.rpow_mul (hw _),
      ← mul_div_assoc, ← rpow_add_of_nonneg (hw _) p (by positivity),
      show 1 - 2*e + 1/2*(2*e) = 1-e by ring] at H
    rwa [sqrt_eq_rpow]
  rw [← div_le_one (by positivity : 0 < M^(2*e)), sum_div]
  refine (sum_le_sum (s:=s) (fun v _ => aux v)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div]
  nlinarith [mul_le_mul_of_nonneg_left hm p,
    mul_le_mul_of_nonneg_left ((div_le_one hp).mpr hs) q]

private theorem deficit (he : 0 < e) (he' : e < 1/2) (hM : 1 ≤ M)
    (s : Finset (Word r)) (w : Word r → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hm : (∑ v ∈ s, w v) + e*s.card ≤ 1) :
    ∑ v ∈ s, (w v) ^ (1-e) ≤ M ^ (2*e) := by
  have aux (v : Word r) : (w v) ^ (1-e) ≤ w v + e := by
    have H := geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1-e) he.le
      (hw v) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one,mul_one] at H
    nlinarith [hw v]
  refine (sum_le_sum (s:=s) (fun v _ => aux v)).trans (le_trans ?_ (one_le_rpow hM (by positivity)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ e]
  exact hm

def Prob (T : Fin r → Finset ℤ) (p : Fin r → ℤ → ℝ) : Prop :=
  (∀ i k, 0 ≤ p i k) ∧ ∀ i, ∑ k ∈ T i, p i k ≤ 1

def joint (p : Fin r → ℤ → ℝ) (v : Word r) := ∏ i, p i (v i)

def Budget (r : ℕ) (A M e : ℝ) : Prop :=
  ∀ (T : Fin r → Finset ℤ) (p : Fin r → ℤ → ℝ) (s : Finset (Word r)),
    Prob T p → s ⊆ Fintype.piFinset T → (s.card:ℝ) ≤ A →
    (∀ H : Fin r → Finset ℤ, Fintype.piFinset H ⊆ s → ((Fintype.piFinset H).card:ℝ) + 1 ≤ M) →
    ∑ v ∈ s, (joint p v)^(1-e) ≤ M^(2*e)

theorem exists_budget (r : ℕ) (hA : 1 ≤ A) (hM : 1 ≤ M) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ Budget r A M e := by
  have ha := zero_lt_one.trans_le hA
  let δ := (1/A)^2
  have hd : 0 < δ := by unfold δ; positivity
  let e := min (1/4:ℝ) (δ^r/A)
  have he : 0 < e := by unfold e; positivity
  have he' : e < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have heA : e*A ≤ δ^r := (le_div_iff₀ ha).mp (min_le_right _ _)
  refine ⟨e,he,he',?_⟩
  intro T p s hp hsub hcard hrect
  let R := Fintype.piFinset T
  let w := joint p
  have hw (v : Word r) : 0 ≤ w v := prod_nonneg (fun _ _ => hp.1 _ _)
  have hmass : ∑ v ∈ R, w v ≤ 1 := by
    unfold R w joint
    rw [← prod_univ_sum T p]
    exact Finset.prod_le_one (fun i _ => sum_nonneg (fun k _ => hp.1 i k)) (fun i _ => hp.2 i)
  have mass (B : Finset (Word r)) (h : B ⊆ R) : ∑ v ∈ B, w v ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)).trans hmass
  let H := fun i => (T i).filter (fun k => δ ≤ p i k)
  let B := Fintype.piFinset H
  by_cases hb : B ⊆ s
  · have hsmall (v : Word r) (hv : v ∈ s) (hv' : v ∉ B) : √(w v) ≤ 1/A := by
      have h : ¬ ∀ i, δ ≤ p i (v i) := fun h =>
        hv' (Fintype.mem_piFinset.mpr fun i =>
          mem_filter.mpr ⟨Fintype.mem_piFinset.mp (hsub hv) i,h i⟩)
      push Not at h
      obtain ⟨i,hi⟩ := h
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,le_trans ?_ hi.le⟩
      unfold w joint
      rw [← mul_prod_erase univ _ (mem_univ i)]
      apply mul_le_of_le_one_right (hp.1 _ _)
      refine Finset.prod_le_one (fun _ _ => hp.1 _ _) fun j _ => ?_
      exact (single_le_sum (f:=p j) (fun k _ => hp.1 j k)
        (Fintype.mem_piFinset.mp (hsub hv) j)).trans (hp.2 j)
    apply mix he he' hM s w hw (mass s hsub)
    have one (v : Word r) (hv : v ∈ s) : √(w v) ≤ 1 :=
      sqrt_le_one.mpr ((single_le_sum (f:=w) (fun k _ => hw k) hv).trans (mass s hsub))
    rw [← sum_filter_add_sum_filter_not s (fun v => v ∈ B)]
    have lo := sum_le_card_nsmul (s.filter (fun v => v ∈ B)) (fun v => √(w v)) 1
      (fun v hv => one v (mem_filter.mp hv).1)
    have hi := sum_le_card_nsmul (s.filter (fun v => v ∉ B)) (fun v => √(w v)) (1/A)
      (fun v hv => hsmall v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    rw [nsmul_eq_mul,mul_one] at lo
    rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at hi
    have lo' : ((s.filter (fun v => v ∈ B)).card:ℝ) ≤ B.card :=
      Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
    have hi' : ((s.filter (fun v => v ∉ B)).card:ℝ) / A ≤ 1 :=
      (div_le_one ha).mpr ((Nat.cast_le.mpr (card_filter_le _ _)).trans hcard)
    exact (add_le_add (lo.trans lo') (hi.trans hi')).trans (hrect H hb)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hb
  have hc := fun i => mem_filter.mp (Fintype.mem_piFinset.mp hv i)
  have hvR : v ∈ R := Fintype.mem_piFinset.mpr (fun i => (hc i).1)
  have hl : δ^r ≤ w v := by
    have H' := Finset.prod_le_prod (s:=univ) (fun _ _ => hd.le) (fun i _ => (hc i).2)
    simpa [w,joint] using H'
  have hm := mass (insert v s) (insert_subset hvR hsub)
  rw [sum_insert hv'] at hm
  apply deficit he he' hM s w hw
  linarith [mul_le_mul_of_nonneg_left hcard he.le]

end
end Knuth.Box

/- Knuth.Upper -/
namespace Knuth.Box
open Finset
noncomputable section
open Classical

variable {m j r J n : ℕ} {D x M e : ℝ} {U : Family r}

def fraction (U : Family r) (j n : ℕ) (i : Fin r) (k : ℤ) : ℝ :=
  (grid (slice (U i) j k) n).card / (grid (U i) n).card

theorem fraction_prob (hs : ∀ i, UnitSet (U i)) (hj : j ≤ n) :
    Prob (fun i => grid (U i) j) (fraction U j n) := by
  refine ⟨fun _ _ => by unfold fraction; positivity,fun i => ?_⟩
  unfold fraction
  rw [← sum_div,← Nat.cast_sum]
  by_cases h : (grid (U i) n).card = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (partition_mass (hs i) hj))

theorem joint_fraction (U : Family r) (v : Word r) (j n : ℕ) :
    joint (fraction U j n) v = (rect (cut U j v) n).card / ((rect U n).card:ℝ) := by
  simp only [joint, fraction,prod_div_distrib,rect_card,Nat.cast_prod,cut]

theorem row_count (hs : ∀ i, UnitSet (U i)) (hc : ∀ i, Cluster (U i) j) (m : ℕ) (x : ℝ) :
    ((routes x U (j+m)).card:ℝ) ≤ ((2:ℝ)^m)^r := by
  refine (Nat.cast_le.mpr (card_filter_le (rect U (j+m)) (admits x (j+m)))).trans ?_
  rw [rect_card,Nat.cast_prod]
  have h := Finset.prod_le_prod (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (grid (U i) (j+m)).card)
    (fun i _ => (show ((grid (U i) (j+m)).card:ℝ) ≤ 2^m by
      exact_mod_cast cluster_count (hs i) (hc i) m))
  simpa using h

/-- Iterate the strict loss, measuring each child by the number of
available completions in each coordinate separately. -/
theorem local_upper (holes' : Holes J D) (hd : 1 ≤ D) (hr : r = 2^m)
    (he : 0 < e) (he' : e < 1/2) (hm : (D+1)^r + 1 ≤ M)
    (budget : Budget r ((2^m)^r) M e) (x : ℝ) (hj : J ≤ j)
    (hs : ∀ i, UnitSet (U i)) (hc : ∀ i, Cluster (U i) j) (k : ℕ)
    (hn : n = j+m*k) :
    ((routes x U n).card:ℝ) ≤ ((rect U n).card:ℝ)^(1-e) * (M^(2*e))^k := by
  have hp : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
  induction k generalizing j U with
  | zero =>
    simp only [Nat.mul_zero,add_zero] at hn
    subst n
    have h : (rect U j).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      ext i
      obtain ⟨u,hu,hu'⟩ := (mem_grid (hs i)).mp (Fintype.mem_piFinset.mp ha i)
      obtain ⟨v,hv,hv'⟩ := (mem_grid (hs i)).mp (Fintype.mem_piFinset.mp hb i)
      exact hu'.symm.trans ((hc i _ hu _ hv).trans hv')
    refine (Nat.cast_le.mpr (card_filter_le (rect U j) (admits x j))).trans ?_
    rcases (show (rect U j).card = 0 ∨ (rect U j).card = 1 by omega) with hh|hh
    · rw [hh,Nat.cast_zero]; positivity
    simp [hh]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (m*k) m, ← add_assoc] at hn
    have hjn : j+m ≤ n := by omega
    by_cases hR : (rect U n).card = 0
    · have h : (routes x U n).card = 0 := Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans hR.le)
      rw [h,Nat.cast_zero]
      positivity
    let B := routes x U (j+m)
    have hweight := budget (fun i => grid (U i) (j+m)) (fraction U (j+m) n)
      B (fraction_prob hs hjn) (filter_subset _ _) (row_count hs hc _ x)
      (fun A hA => (add_le_add_left (rectangle_bound holes' hd hj hr hs hc A hA) 1).trans hm)
    have bound : ∑ v ∈ B, ((rect (cut U (j+m) v) n).card:ℝ)^(1-e) ≤
        ((rect U n).card:ℝ)^(1-e) * M^(2*e) := by
      have de (b c : ℕ) : ((b:ℝ) / c) ^ (1-e) = (b:ℝ)^(1-e) / (c:ℝ)^(1-e) :=
        Real.div_rpow (by positivity) (by positivity) _
      simp only [joint_fraction,de,← sum_div] at hweight
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hweight
    have sub := Nat.cast_le (α:=ℝ) |>.mpr (routes_sub hs hjn x)
    rw [Nat.cast_sum] at sub
    apply sub.trans
    have H (v : Word r) := ih (j:=j+m) (U:=cut U (j+m) v) (by omega)
      (fun i => unit_slice (hs i) _ _) (fun i => cluster_slice _ _ _) hn
    refine (sum_le_sum (s:=B) (fun v _ => H v)).trans ?_
    rw [← sum_mul, pow_succ' (M^(2*e)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right bound (by positivity)

theorem grid_sub {S T : Set ℝ} (hs : UnitSet S) (ht : UnitSet T) (h : S ⊆ T) (n : ℕ) :
    grid S n ⊆ grid T n := by
  intro k hk
  obtain ⟨x,hx,rfl⟩ := (mem_grid hs).mp hk
  exact entry ht (h hx) _

/-- Before the uniform holes start, record one initial prefix per coordinate. -/
theorem upper (V : Set ℝ) (hv : UnitSet V) (holes' : Holes J D) (hd : 1 ≤ D) (hr : r = 2^m)
    (he : 0 < e) (he' : e < 1/2) (hm : (D+1)^r + 1 ≤ M)
    (budget : Budget r ((2^m)^r) M e) (x : ℝ) (k : ℕ) (hn : n = J+m*k) :
    ((routes x (fun _ : Fin r => V) n).card:ℝ) ≤
    ((grid V J).card:ℝ)^r * ((((grid V n).card:ℝ)^r)^(1-e) * (M^(2*e))^k) := by
  let W : Family r := fun _ => V
  have hV : ∀ i, UnitSet (W i) := fun _ => hv
  have hcard (i : ℕ) : ((rect W i).card:ℝ) = ((grid V i).card:ℝ)^r := by
    simp [rect_card,W]
  have hb (v : Word r) : ((routes x (cut W J v) n).card:ℝ) ≤
      (((grid V n).card:ℝ)^r)^(1-e) * (M^(2*e))^k := by
    have hp : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
    apply (local_upper holes' hd hr he he' hm budget x le_rfl
      (fun i => unit_slice (hV i) _ _) (fun i => cluster_slice _ _ _) k hn).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [← hcard]
    refine Nat.cast_le.mpr (card_le_card ?_)
    exact fun w hw => Fintype.mem_piFinset.mpr fun i =>
      grid_sub (unit_slice (hV i) _ _) (hV i) Set.inter_subset_left n
        (Fintype.mem_piFinset.mp hw i)
  have sub := Nat.cast_le (α:=ℝ) |>.mpr (routes_sub hV (show J ≤ n by omega) x)
  rw [Nat.cast_sum] at sub
  apply sub.trans
  refine (sum_le_sum (fun v _ => hb v)).trans ?_
  rw [sum_const,nsmul_eq_mul,← hcard J]
  have hp : 0 < M := by linarith [show 0 ≤ (D+1)^r from pow_nonneg (by linarith) r]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

end
end Knuth.Box

/- Knuth.Middle -/
namespace Knuth.Box
open Real Set Filter
open scoped Topology
noncomputable section

/-- Interior digits are close to a real lift of a limiting tail.
Keeping the lift avoids having to split intervals at zero. -/
theorem near_tails {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, ∀ s ≥ J, ∀ x ∈ witnesses (s+J),
      ∃ y ∈ tails, |(2:ℝ)^s * exp₂ x-y| < ε := by
  by_contra! h
  choose s hs x hx neg using h
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (hx i).1)
  obtain ⟨y,_,ψ,hψ,hy⟩ := isCompact_Icc.tendsto_subseq
    (fun n => tail_unit (s (φ n)) (exp₂ (x (φ n))))
  let g := φ ∘ ψ
  have hg : Tendsto g atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hh : y ∈ tails := by
    refine ⟨t,fiber_limit (t:=x ∘ g) (k:=fun i => (s (g i):ℤ))
      (a:=fun i => cell (s (g i)) (exp₂ (x (g i)))) ?_ (ht.comp hψ.tendsto_atTop)
      (tendsto_natCast_atTop_atTop.comp ((tendsto_atTop_mono hs tendsto_id).comp hg)) ?_⟩
    · intro j
      filter_upwards [hg.eventually (eventually_ge_atTop j)] with i hi
      simp only [Int.toNat_natCast]
      exact subset_closure (witness_mono (Nat.add_le_add_left hi _) (hx _)).2
    · simpa only [Function.comp_def,g,Int.cast_natCast,enat,cell,tail,Int.fract] using hy
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hy ε he).exists
  let z := -cell (s (g i)) (exp₂ (x (g i)))
  apply (neg (g i) _ (shift_tails hh 0 z)).not_gt
  simpa only [Real.dist_eq,z,Int.cast_neg,pow_zero,one_mul,sub_neg_eq_add,← sub_sub,
    Function.comp_apply,tail,Int.fract,cell,g,add_comm y] using hi

def Sublinear : Prop := ∀ a : ℝ, 1 < a →
  ∀ᶠ n in atTop, ((grid (witnesses n) n).card:ℝ) ≤ a^n

end
end Knuth.Box

/- Knuth.Bridge -/
/-! The quantitative target now involves only finite witnesses. -/
namespace Knuth.Box
open Finset Filter
noncomputable section

def prefixes (n : ℕ) := (grid (witnesses n) n).card

def SmallPrefixes : Prop :=
  ∀ᶠ n in atTop, (Nat.log 2 (24 * prefixes n))^32 ≤ n

theorem cover_phases (n : ℕ) :
    ∃ S : Finset ℤ, S.card ≤ 24 * prefixes n ∧
      ∀ x ∈ phases ∩ Set.Icc 0 6, cell n x ∈ S := by
  let W := grid (witnesses n) n
  let R := Icc (-1:ℤ) 6
  let A := (R ×ˢ W).image (fun p => p.2 + 2^n*p.1)
  have hc : A.card ≤ 8*W.card := card_image_le.trans (by rw [card_product];rfl)
  refine ⟨expand A,(expand_size _).trans ((Nat.mul_le_mul_right _ hc).trans_eq ?_),?_⟩
  · change 8*W.card*3 = 24*W.card
    ring
  intro x hx
  obtain ⟨t,ht,hd⟩ := Metric.mem_closure_iff.mp
    (Set.mem_iInter.mp hx.1 (n+1)) (width n) (width_pos _)
  rw [Real.dist_eq] at hd
  apply expand_mem (y:=t) _ hd
  have hw : width n ≤ 1 := by simpa [width] using width_anti (Nat.zero_le n)
  have hh := abs_lt.mp hd
  have h₁ : -1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith [hx.2.1])
  have h₂ : ⌊t⌋ < 7 := Int.floor_lt.mpr (by push_cast; linarith [hx.2.2])
  have hm : Int.fract t ∈ witnesses n := by
    obtain ⟨m,hm,hr,j,hj,he⟩ := ht
    refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,m,hm,hr,j+⌊t⌋,by omega,?_⟩
    rw [Int.cast_add,← sub_sub,he]
    rfl
  have eq : cell n (Int.fract t) = cell n t - 2^n*⌊t⌋ := by
    simpa [tail,cell] using cell_tail 0 n t
  exact mem_image.mpr ⟨(⌊t⌋,cell n (Int.fract t)),mem_product.mpr
    ⟨mem_Icc.mpr ⟨h₁,by omega⟩,entry (witness_unit n) hm n⟩,by simp [eq]⟩

theorem prefix_of_small (hs : SmallPrefixes) : PrefixBound := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨S,hc,hm⟩ := cover_phases n
  exact ⟨S,(Nat.pow_le_pow_left (Nat.log_mono_right hc) 32).trans (hN n hn),hm⟩

theorem no_ray_sublinear (h : Sublinear) : NoRay := by
  intro t a p ha hp ray
  let b := (11/10:ℝ)
  have hb : 1 < b := by norm_num [b]
  have hb₀ : 0 < b := by linarith
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num [b] : 1 < 2/b^4)
  have H := h b hb
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (eventually_gt_atTop ((24*b^4)^4))).and
    ((tendsto_atTop_mono (f:=id) (fun i : ℕ => Nat.le_add_right i 4) tendsto_id).eventually H)).exists
  obtain ⟨S,hc,hm⟩ := cover_phases (n+4)
  have h₁ : (2:ℝ)^n ≤ (S.card:ℝ)^4 := by exact_mod_cast ray_count ha hp ray n S hm
  have h₂ : (S.card:ℝ) ≤ 24*b^(n+4) := by
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hn' (by norm_num)
  rw [div_pow (2:ℝ) (b^4),lt_div_iff₀ (by positivity)] at hn
  apply (not_le_of_gt hn)
  refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ 4).trans_eq ?_)
  rw [pow_add,mul_pow, mul_pow,← pow_mul b 4 n, Nat.mul_comm 4 n,pow_mul]
  ring

end
end Knuth.Box

/- Knuth.Charge -/
/-! A decoder can put a large weight on a single predicted child
and still afford a uniform lower bound on every other child. -/
namespace Knuth.Code
open Finset Real Filter
noncomputable section
open Classical

def toll (δ η : ℝ) (D : ℕ) (p : ℝ) (bad : Prop) : ℝ :=
  if bad then exp (-η) * p^D else p^δ

structure Tariff (δ η : ℝ) (D : ℕ) : Prop where
  hd : 0 < δ
  hd' : δ ≤ 1
  he : 0 < η
  pos : 0 < D
  pay : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∃ b : ℝ, 0 ≤ b ∧ p^δ + b*(1-p) ≤ 1 ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ 1-p → exp (-η) * q^D ≤ b*q

variable {δ η p : ℝ} {D : ℕ}

theorem tariff_exists (hd : 0 < δ) (hd' : δ < 1) (he : 0 < η) :
    ∃ D, Tariff δ η D := by
  let c := exp (-η)
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc' : 0 < c := Real.exp_pos _
  let t := (1-c) ^ δ⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht' : t ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-t)
    (by linarith : 1-t < 1)
  obtain ⟨d,h⟩ := (hlim.eventually (gt_mem_nhds hd)).exists
  refine ⟨d+1,hd,hd'.le,he,Nat.succ_pos d,fun p hp hp' => ?_⟩
  by_cases hpt : p ≤ t
  · have H := Real.rpow_le_rpow hp hpt hd.le
    unfold t at H
    rw [← Real.rpow_mul (by linarith),inv_mul_cancel₀ hd.ne',Real.rpow_one] at H
    refine ⟨c,hc'.le,by nlinarith,fun q hq hq' => ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hq (by linarith) (by omega)) hc'.le
  have H := Real.geom_mean_le_arith_mean2_weighted hd.le (by linarith : 0 ≤ 1-δ)
    hp zero_le_one (by ring)
  rw [Real.one_rpow,mul_one] at H
  refine ⟨δ,hd.le,by linarith,fun q hq hq' => ?_⟩
  rw [pow_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hq
  have Hq := pow_le_pow_left₀ hq (show q ≤ 1-t by linarith) d
  exact (mul_le_of_le_one_left (pow_nonneg hq d) hc.le).trans (Hq.trans h.le)

theorem Tariff.positive (_h : Tariff δ η D) (hp : 0 < p) (b : Prop) :
    0 < toll δ η D p b := by unfold toll; split <;> positivity

theorem Tariff.top (h : Tariff δ η D) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Prop) :
    toll δ η D p b ≤ p^δ := by
  unfold toll
  split
  · apply (mul_le_of_le_one_left (pow_nonneg hp D)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.he)).le).trans
    apply (pow_le_of_le_one hp hp' h.pos.ne').trans
    exact Real.self_le_rpow_of_le_one hp hp' h.hd'
  exact le_rfl

theorem Tariff.total {α : Type} (h : Tariff δ η D) (S : Finset α) (w : α → ℝ)
    (bad : α → Prop) (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i ≤ 1)
    (uniq : ∀ i ∈ S, ∀ j ∈ S, ¬bad i → ¬bad j → i = j) :
    ∑ i ∈ S, toll δ η D (w i) (bad i) ≤ 1 := by
  have one (i) (hi : i ∈ S) : w i ≤ 1 := (single_le_sum hw hi).trans hs
  by_cases H : ∃ i ∈ S, ¬bad i
  · obtain ⟨i,hi,hb⟩ := H
    obtain ⟨b,hb₀,hb₁,hb₂⟩ := h.pay _ (hw i hi) (one i hi)
    have hsum : ∑ j ∈ S.erase i, w j ≤ 1 - w i := by
      rw [← add_sum_erase _ _ hi] at hs
      linarith
    have H (j) (hj : j ∈ S.erase i) : toll δ η D (w j) (bad j) ≤ b*w j := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hh : bad j := by_contra fun hn => hne (uniq j hj' i hi hn hb)
      rw [toll,if_pos hh]
      exact hb₂ _ (hw _ hj') ((single_le_sum (f:=w)
        (fun k hk => hw _ (mem_of_mem_erase hk)) hj).trans hsum)
    rw [← add_sum_erase _ _ hi,toll,if_neg hb]
    apply le_trans (add_le_add_right (sum_le_sum H) _)
    rw [← mul_sum]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hsum hb₀) _).trans hb₁
  push Not at H
  refine (sum_le_sum (s:=S) ?_).trans hs
  intro i hi
  rw [toll,if_pos (H i hi)]
  exact (mul_le_of_le_one_left (pow_nonneg (hw i hi) _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.he)).le).trans
    (pow_le_of_le_one (hw i hi) (one i hi) h.pos.ne')

end
end Knuth.Code

/- Knuth.Decoder -/
namespace Knuth.Code
open Finset Real
noncomputable section
open Classical

abbrev Test := ℕ → ℝ → Prop

def part (X : Finset ℝ) (f : ℝ → ℝ) (i : ℕ) (u : ℤ) :=
  X.filter fun x => cell i (f x) = u

def pop (X : Finset ℝ) (f : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (part X f i (cell i (f x))).card

def share (X : Finset ℝ) (f : ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  pop X f (i+1) x / pop X f i x

def mass (δ η : ℝ) (D : ℕ) (X : Finset ℝ) (f : ℝ → ℝ)
    (b : Test) (l m : ℕ) (x : ℝ) :=
  ∏ i ∈ Ico l m, toll δ η D (share X f i x) (b i x)

/-- For inputs with a common label, each shared prefix either determines
the input or predicts another bit when both tests succeed. -/
def Reads (f : ℝ → ℝ) (b : Test) (l m : ℕ) (x y : ℝ) :=
  cell l (f x) = cell l (f y) ∧
  ∀ i ≥ l, cell i (f x) = cell i (f y) → x = y ∨
    (i < m ∧ (¬b i x → ¬b i y → cell (i+1) (f x) = cell (i+1) (f y)))

variable {X S : Finset ℝ} {x : ℝ} {f : ℝ → ℝ} {l m D : ℕ} {b : Test} {δ η : ℝ}

theorem pop_ge (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : 1 ≤ pop X f i x := by
  have H : 1 ≤ (part X f i (cell i (f x))).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  unfold pop
  exact_mod_cast H

theorem pop_pos (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : 0 < pop X f i x :=
  zero_lt_one.trans_le (pop_ge hx f i)

theorem share_pos (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : 0 < share X f i x :=
  div_pos (pop_pos hx f _) (pop_pos hx f _)

theorem share_one (hx : x ∈ X) (f : ℝ → ℝ) (i : ℕ) : share X f i x ≤ 1 := by
  apply (div_le_one (pop_pos hx f i)).mpr
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,cell_mono he (by omega)⟩

theorem mass_pos (h : Tariff δ η D) (hx : x ∈ X) (f : ℝ → ℝ) (b : Test) (l m : ℕ) :
    0 < mass δ η D X f b l m x :=
  prod_pos fun i _ => h.positive (share_pos hx f i) _

/-- All inputs giving the same side information have total mass at most one. -/
theorem kraft (h : Tariff δ η D) (hS : S ⊆ X) (hl : l ≤ m)
    (hr : ∀ x ∈ S, ∀ y ∈ S, Reads f b l m x y) : ∑ x ∈ S, mass δ η D X f b l m x ≤ 1 := by
  induction hl using Nat.decreasingInduction generalizing S with
  | self =>
    have H : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨a,r⟩ := hr x hx y hy
      exact (r _ le_rfl a).resolve_right (fun h => (lt_irrefl _) h.1)
    simpa [mass] using (show (S.card:ℝ) ≤ 1 by exact_mod_cast H)
  | of_succ i hi ih =>
    by_cases hn : S.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨z,hz⟩ := hn
    let g (x : ℝ) := cell (i+1) (f x)
    let T := S.image g
    let w (u : ℤ) : ℝ := (part X f (i+1) u).card / pop X f i z
    let B (u : ℤ) := ∀ x ∈ S, g x = u → b i x
    have wp (u : ℤ) (_ : u ∈ T) : 0 ≤ w u :=
      div_nonneg (by positivity) (pop_pos (hS hz) f _).le
    have ws : ∑ u ∈ T, w u ≤ 1 := by
      unfold w part
      rw [← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      apply (div_le_one (pop_pos (hS hz) f i)).mpr
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨hx,hu⟩ := mem_filter.mp hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨hx,(cell_mono he.symm (Nat.le_succ i)).trans (hr y hy z hz).1⟩
    have uniq (u : ℤ) (_ : u ∈ T) (v : ℤ) (_ : v ∈ T) (hu : ¬B u) (hv : ¬B v) :
        u = v := by
      unfold B at hu hv
      push Not at hu hv
      obtain ⟨x,hx,rfl,hx'⟩ := hu
      obtain ⟨y,hy,rfl,hy'⟩ := hv
      obtain ⟨a,r⟩ := hr x hx y hy
      rcases r i le_rfl a with rfl|⟨_,step⟩
      · rfl
      exact step hx' hy'
    rw [← sum_fiberwise_of_maps_to (g:=g) (t:=T) (fun x hx => mem_image_of_mem g hx)]
    refine (sum_le_sum ?_).trans (h.total T w B wp ws uniq)
    intro u hu
    let V := S.filter fun x => g x = u
    have hv : V ⊆ S := filter_subset _ _
    have hv' := hv.trans hS
    have hR : ∀ x ∈ V, ∀ y ∈ V, Reads f b (i+1) m x y := fun x hx y hy =>
      ⟨(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,
        fun j hj => (hr x (hv hx) y (hv hy)).2 j (by omega)⟩
    have pos : 0 ≤ toll δ η D (w u) (B u) := by
      have := wp u hu
      unfold toll
      split <;> positivity
    have H (x : ℝ) (hx : x ∈ V) :
        mass δ η D X f b i m x ≤ toll δ η D (w u) (B u) * mass δ η D X f b (i+1) m x := by
      have eq : share X f i x = w u := by
        have hg : cell (i+1) (f x) = u := (mem_filter.mp hx).2
        unfold share w pop
        rw [hg,(hr _ (hv hx) _ hz).1]
      unfold mass
      rw [prod_eq_prod_Ico_succ_bot hi, eq]
      apply mul_le_mul_of_nonneg_right _ (mass_pos h (hv' hx) _ _ _ _).le
      by_cases hB : B u
      · simp only [toll,hB _ (hv hx) (mem_filter.mp hx).2,hB,↓reduceIte,le_refl]
      conv_rhs => rw [toll,if_neg hB]
      exact h.top (wp _ hu) (eq ▸ share_one (hv' hx) f i) _
    refine (sum_le_sum H).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right pos (ih hv' hR)

end
end Knuth.Code

/- Knuth.Cost -/
/-! Average over the possible numbers of roots. We prove one bound for
each input and another for each root count, then interchange finite sums. -/
namespace Knuth.Code
open Finset Real
noncomputable section
open Classical

variable {X : Finset ℝ} {x : ℝ} {f : ℝ → ℝ} {l m D w : ℕ} {b : ℕ → Test} {δ η E C : ℝ}

theorem log_cost (h : Tariff δ η D) (hx : x ∈ X) (hl : l ≤ m)
    (herr : ∀ i ∈ Ico l m, (((range w).filter fun k => b k i x).card:ℝ) ≤ E)
    (hE : 0 ≤ E) (he : E*D ≤ w*δ) (he' : m*E*η ≤ w*δ*log X.card) :
    -(3*w*δ*log X.card) ≤ ∑ k ∈ range w, log (mass δ η D X f (b k) l m x) := by
  let L (i : ℕ) := log (share X f i x)
  have hn (i) : L i ≤ 0 := log_nonpos (share_pos hx f i).le (share_one hx f i)
  have hd := h.hd
  have hp := h.he
  have h1 (i) (hi : i ∈ Ico l m) :
      2*w*δ*L i - E*η ≤ ∑ k ∈ range w, log (toll δ η D (share X f i x) (b k i x)) := by
    have H (k : ℕ) (_ : k ∈ range w) :
        δ*L i + (if b k i x then (D:ℝ)*L i - η else 0) ≤
          log (toll δ η D (share X f i x) (b k i x)) := by
      have hh := share_pos hx f i
      unfold toll
      split
      · rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow]
        have hl' : δ*L i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (hn i)
        unfold L at *
        linarith
      rw [log_rpow hh,add_zero]
    refine le_trans ?_ (sum_le_sum H)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    have hneg : D*L i - η ≤ 0 := sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hn i)).trans hp.le)
    linarith [mul_le_mul_of_nonpos_right (herr i hi) hneg,mul_le_mul_of_nonpos_right he (hn i)]
  have eq (k : ℕ) : log (mass δ η D X f (b k) l m x) =
      ∑ i ∈ Ico l m, log (toll δ η D (share X f i x) (b k i x)) :=
    log_prod (fun i _ => (h.positive (share_pos hx f i) _).ne')
  simp_rw [eq]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum h1)
  have hL : -log X.card ≤ ∑ i ∈ Ico l m, L i := by
    have eqL (i : ℕ) : L i = log (pop X f (i+1) x) - log (pop X f i x) :=
      log_div (pop_pos hx f _).ne' (pop_pos hx f _).ne'
    simp_rw [eqL]
    rw [sum_Ico_sub (fun i => log (pop X f i x)) hl]
    have hle : pop X f l x ≤ X.card := Nat.cast_le.mpr (card_filter_le _ _)
    linarith [log_nonneg (pop_ge hx f m),log_le_log (pop_pos hx f l) hle]
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico]
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m l)
  linarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2*w*δ),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ E*η by positivity)]

private theorem log_total (X : Finset ℝ) (q : ℝ → ℝ) (hx : X.Nonempty)
    (hp : ∀ x ∈ X, 0 < q x) (hs : ∑ x ∈ X, q x ≤ C) (hc : 0 < C) :
    ∑ x ∈ X, log (q x) ≤ X.card * (log C - log X.card) := by
  have hx' : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hx)
  let a := C / X.card
  have ha : 0 < a := by unfold a; positivity
  have h (x) (hx : x ∈ X) : log (q x) ≤ log a + q x / a - 1 := by
    have H := log_le_sub_one_of_pos (div_pos (hp x hx) ha)
    rw [log_div (hp x hx).ne' ha.ne'] at H
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hh : (∑ x ∈ X, q x)/a ≤ X.card := by
    rw [div_le_iff₀ ha,show (X.card:ℝ)*a = C by unfold a; field_simp]
    exact hs
  rw [show log a = log C - log X.card from log_div hc.ne' hx'.ne']
  linarith

theorem compression {α : Type} [DecidableEq α] {N : ℕ} (h : Tariff δ η D)
    (hx : X.Nonempty) (hl : l ≤ m) (hw : 0 < w)
    (herr : ∀ x ∈ X, ∀ i ∈ Ico l m, (((range w).filter fun k => b k i x).card:ℝ) ≤ E)
    (hE : 0 ≤ E) (he : E*D ≤ w*δ) (he' : m*E*η ≤ w*δ*log X.card)
    (hc : 0 < N) (g : ℕ → ℝ → α)
    (bound : ∀ k ∈ range w, Fits (↑X : Set ℝ) (g k) N)
    (dec : ∀ k ∈ range w, ∀ x ∈ X, ∀ y ∈ X, g k x = g k y → Reads f (b k) l m x y) :
    (1-3*δ)*log X.card ≤ log N := by
  let Q (k : ℕ) := mass δ η D X f (b k) l m
  have H (k : ℕ) (hk : k ∈ range w) : ∑ x ∈ X, Q k x ≤ N := by
    obtain ⟨s,hs,hg⟩ := bound k hk
    rw [← sum_fiberwise_of_maps_to (g:=g k) (t:=s) hg]
    refine (sum_le_sum (fun u (_ : u ∈ s) => kraft h (filter_subset _ _) hl
      (f:=f) (b:=b k) (S:=X.filter fun x => g k x = u) ?_)).trans (by simpa using hs)
    intro x hx y hy
    obtain ⟨hx,a⟩ := mem_filter.mp hx
    obtain ⟨hy,b⟩ := mem_filter.mp hy
    exact dec k hk x hx y hy (a.trans b.symm)
  have U := sum_le_sum (fun k hk =>
    log_total X (Q k) hx (fun x hv => mass_pos h hv _ _ _ _) (H k hk) (by exact_mod_cast hc))
  have L := sum_le_sum (s:=X) (fun x hx => log_cost (f:=f) h hx hl (herr x hx) hE he he')
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at U
  rw [sum_const,nsmul_eq_mul] at L
  have H' := L.trans U
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hx)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < w*X.card by positivity)
  linarith

end
end Knuth.Code

/- Knuth.Shift -/
/-! Translate the binary grid by one periodic point near zero.
Every sufficiently interior digit stays uniformly away from a boundary. -/
namespace Knuth.Code
open Box Filter Set
open scoped Topology
noncomputable section

def coord (a x : ℝ) := exp₂ x - a

def Guard (a : ℝ) (H : ℕ) :=
  ∀ s ≥ H, ∀ x ∈ witnesses (s+H), ∀ z : ℤ,
    256 * width H ≤ |(2:ℝ)^s * coord a x - z|

private theorem isolation (nr : NoRay) : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ tails, y ≠ 0 → ε ≤ |y| := by
  by_contra! h
  have hl : (0:ℝ) ∈ limits tails := by
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨y,hy,hy',hh⟩ := h ε he
    exact ⟨y,⟨hy,hy'⟩,by simpa [Real.dist_eq] using hh⟩
  exact periodic_ray hl (by decide : 0 < 1) ⟨0,by norm_num⟩ nr

private theorem rotate {a : ℝ} {p : ℕ} (hp : 0 < p) (ha : (2:ℝ)^p*a = a+1)
    (s : ℕ) : ∃ r ≤ p, ∃ z : ℤ, (2:ℝ)^r*((2:ℝ)^s*a) = a+z := by
  obtain ⟨z,hz⟩ := fixed_mod (w:=a) (p:=p) ⟨1,by simpa using ha⟩ (s/p+1)
  rw [← pow_mul] at hz
  have he := Nat.mod_add_div s p
  have hr := Nat.mod_lt s hp
  refine ⟨p-s%p,Nat.sub_le _ _,z,?_⟩
  rw [← mul_assoc,← pow_add,show p-s%p+s=p*(s/p+1) by rw [Nat.mul_succ]; omega,hz]

theorem guard_exists (hs : Sublinear) :
    ∃ a : ℝ, ∃ H ≥ 10, Guard a H := by
  obtain ⟨ε,he,his⟩ := isolation (no_ray_sublinear hs)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (2/ε+1) (by norm_num : (1:ℝ)<2)
  have h₁ : 1 < (2:ℝ)^p := by linarith [show (0:ℝ)<2/ε by positivity]
  have h₂ : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h,pow_zero] at h₁; linarith)
  let a := 1/((2:ℝ)^p-1)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have ha' : 2*a < ε := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < (2:ℝ)^p-1)]
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ he] at hp
    linarith
  have har : (2:ℝ)^p*a = a+1 := by
    have := div_mul_cancel₀ (1:ℝ) (by linarith : (2:ℝ)^p-1 ≠ 0)
    unfold a
    linarith
  let e := a / (4*2^p)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨J,hJ⟩ := near_tails ep
  obtain ⟨N,hN⟩ := narrow (show 0 < e/256 by positivity)
  let H := N+J+10
  have hH : 256*width H ≤ e := by
    linarith [width_anti (show N ≤ H by unfold H; omega)]
  refine ⟨a,H,by unfold H; omega,?_⟩
  intro s h x hx z
  have hj : J ≤ H := by unfold H; omega
  obtain ⟨v,hv,hd⟩ := hJ s (by omega) x (witness_mono (by omega) hx)
  obtain ⟨r,hr,l,hl⟩ := rotate h₂ har s
  by_contra! hn
  let w := (2:ℝ)^r*v-↑((2:ℤ)^r*z+l)
  have hw : w ∈ tails := shift_tails hv r _
  have gap : |w-a| ≤ a/2 := by
    have hh : |v - ((2:ℝ)^s*a + z)| ≤ 2*e := by
      unfold coord at hn
      rw [mul_sub,abs_lt] at hn
      rw [abs_lt] at hd
      rw [abs_le]
      constructor <;> linarith
    have eq : w-a = (2:ℝ)^r * (v-((2:ℝ)^s*a+z)) := by
      unfold w
      push_cast
      rw [mul_sub ((2:ℝ)^r) v ((2:ℝ)^s*a+z), mul_add, hl]
      ring
    rw [eq,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^r)]
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr) hh
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold e
    field_simp
    ring
  rw [abs_le] at gap
  have hw' : 0 < w := by linarith
  have := his w hw hw'.ne'
  rw [abs_of_pos hw'] at this
  linarith

end
end Knuth.Code

/- Knuth.Factorial -/
/-! Uniform finite estimates. The much finer inverse bound uses that
log(q!) / q is increasing, so no accurate Stirling remainder is needed. -/
namespace Knuth.Code
open Box Real Set OMA.S_oeis_a139003 OMA.S_oeis_a139003.OneFour
noncomputable section

def zed (k : ℕ) (x : ℝ) := (2:ℝ)^k * exp₂ x
def base (k : ℕ) (x : ℝ) := ⌊exp₂ (zed k x)⌋₊
def out (k : ℕ) (x : ℝ) := height (base k x).factorial

structure Window (m k : ℕ) : Prop where
  large : 10 ≤ k
  le : k ≤ m
  room : m+10 ≤ 2^k

variable {m k : ℕ} {x y : ℝ}

private theorem precise {q r : ℕ} (hr : 1 < r) (h : r ≤ q) :
    logb 2 q - logb 2 r ≤ height q.factorial - height r.factorial := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hr' : (0:ℝ) < r := by positivity
  have hf : 0 < logb 2 r.factorial := logb_pos (by norm_num)
    (by exact_mod_cast Nat.one_lt_factorial.mpr hr)
  have hq : 0 < logb 2 (r+d).factorial := logb_pos (by norm_num)
    (by exact_mod_cast Nat.one_lt_factorial.mpr (show 1 < r+d by omega))
  have hl : r.factorial*r^d ≤ (r+d).factorial := by
    rw [← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ r) d).trans
      (Nat.pow_succ_le_ascFactorial _ _))
  have H := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (show (r.factorial:ℝ)*(r:ℝ)^d ≤ (↑(r+d).factorial:ℝ) by exact_mod_cast hl)
  rw [logb_mul (by positivity) (by positivity),logb_pow] at H
  unfold height
  rw [← logb_div (by positivity) hr'.ne', ← logb_div hq.ne' hf.ne']
  apply logb_le_logb_of_le (by norm_num) (by positivity)
  rw [div_le_div_iff₀ hr' hf,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left H hr'.le,
    mul_le_mul_of_nonneg_left
      ((factorial_deficit r hr).trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/3)) hr'.le)) (Nat.cast_nonneg (α:=ℝ) d)]

private theorem zed_low (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    (2:ℝ)^k ≤ zed k x :=
  le_mul_of_one_le_right (by positivity) (one_le_rpow (by norm_num) hx.1)

private theorem room (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) :
    (m:ℝ)+10 ≤ zed k x := by
  apply le_trans _ (zed_low hx k)
  exact_mod_cast hw.room

private theorem base_bounds (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) :
    1 < base k x ∧ logb 2 (base k x) ≤ zed k x ∧
    zed k x - logb 2 (base k x) ≤ 2 * width m := by
  have hp := hw.large
  have h₁ := hw.le
  have hl : (2:ℝ)^m ≤ exp₂ (zed k x) := by
    rw [← enat]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [room hw hx])
  have hb : 2^m ≤ base k x := Nat.le_floor (by push_cast; exact hl)
  have hb' : (2:ℝ)^m ≤ base k x := by exact_mod_cast hb
  have hq : 1 < base k x :=
    lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)) hb
  have hq' := Nat.floor_le (ep (zed k x)).le
  change (base k x:ℝ) ≤ _ at hq'
  have he : logb 2 (exp₂ (zed k x)) = zed k x := logb_rpow (by norm_num) (by norm_num)
  have ha : logb 2 (base k x) ≤ zed k x :=
    (logb_le_logb_of_le (by norm_num) (by positivity) hq').trans_eq he
  refine ⟨hq,ha,?_⟩
  have H := log_bound (by positivity) hq'
  rw [he] at H
  rw [width,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hh : exp₂ (zed k x) < base k x + (1:ℝ) := Nat.lt_floor_add_one _
  linarith [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr ha)]

theorem width_one (m : ℕ) : width m ≤ 1 := by
  simpa [width] using width_anti (Nat.zero_le m)

theorem coarse (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) :
    |out k x - (k + zed k x + x)| ≤ 20 * width k ∧ (m:ℝ) ≤ out k x ∧
      width k / 8 ≤ k + zed k x + x - out k x := by
  obtain ⟨hq,h₁,h₂⟩ := base_bounds hw hx
  let z := zed k x
  have hz : (m:ℝ)+10 ≤ z := room hw hx
  have hz' : 10 ≤ z := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have logz : logb 2 z = k+x := by
    have H : z = exp₂ (k+x) := by rw [eadd,enat]; rfl
    rw [H,exp₂,logb_rpow (by norm_num) (by norm_num)]
  obtain ⟨lo,hi⟩ := factorial_loss hz' hq h₁ (h₂.trans (by linarith [width_one m]))
  have hu : 16/z ≤ 16 * width k := by
    rw [width,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (zed_low hx k)
  have hl : width k / 8 ≤ 1/3 / z := by
    have H : z ≤ (2:ℝ)^k * 2 := mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx.2).trans_eq (by simp))
      (by positivity)
    rw [width,← one_div,div_div,div_le_div_iff₀ (by positivity) (by linarith)]
    linarith [show 0 < (2:ℝ)^k by positivity]
  rw [logz] at lo hi
  change z - logb 2 (base k x) ≤ _ at h₂
  unfold out
  change |height (base k x).factorial - (k+z+x)| ≤ _ ∧ _ ≤ height (base k x).factorial ∧
    width k / 8 ≤ k+z+x-height (base k x).factorial
  have H : 16 / z ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [width_anti hw.le,width_pos k,width_one m,
    hx.1,Nat.cast_nonneg (α:=ℝ) k]

theorem fine (hw : Window m k) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |zed k x - zed k y| ≤ |out k x - out k y| + 2 * width m := by
  obtain ⟨hqx,hx₁,hx₂⟩ := base_bounds hw hx
  obtain ⟨hqy,hy₁,hy₂⟩ := base_bounds hw hy
  have H : |logb 2 (base k x) - logb 2 (base k y)| ≤ |out k x - out k y| := by
    rcases le_total (base k y) (base k x) with h|h
    · have h' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
        (by positivity) (show (base k y:ℝ) ≤ base k x by exact_mod_cast h)
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      exact (precise hqy h).trans (le_abs_self _)
    have h' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity) (show (base k x:ℝ) ≤ base k y by exact_mod_cast h)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h'),abs_sub_comm (out k x)]
    exact (precise hqx h).trans (le_abs_self _)
  rw [abs_le] at H ⊢
  constructor <;> linarith

theorem finite_step (hw : Window m k) (hx : x ∈ witnesses m) :
    Int.fract (out k x) ∈ witnesses m := by
  have ho := (coarse hw hx.1).2.1
  have hb := (base_bounds hw hx.1).1
  obtain ⟨M,hM,hr,j,hj,he⟩ := hx.2
  let r := (j-k).toNat
  have eq : tower (height M - r) = exp₂ (zed k x) := by
    have hr' : (r:ℤ) = j-k := Int.toNat_of_nonneg (by have := hw.le; omega)
    rw [show height M - (r:ℝ) = k+x by
      rw [← Int.cast_natCast r,hr',Int.cast_sub,Int.cast_natCast]; linarith]
    change exp₂ (exp₂ (k+x)) = _
    rw [eadd,enat]
    rfl
  have heq : base k x = root M r := by
    unfold base
    rw [← eq,Nat.floor_eq_iff (by unfold tower; positivity)]
    exact raw_bounds hM
  have ha : Reachable (base k x) := heq ▸ reach_root hr r
  exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,_,Nat.one_lt_factorial.mpr hb,
    Reachable.factorial ha,⌊out k x⌋,Int.le_floor.mpr (by push_cast; exact ho),rfl⟩

end
end Knuth.Code

/- Knuth.Optics -/
/-! Relate the cells of the input, its shifted mantissa and its image. -/
namespace Knuth.Code
open Box Real Set
noncomputable section

variable {a x y : ℝ} {H i j k l m n : ℕ}

theorem coord_upper (a : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |coord a x - coord a y| ≤ 2*|x-y| := by
  have H (u v : ℝ) (hu : u ≤ 1) : exp₂ u - exp₂ v ≤ 2*|u-v| := by
    have hu' : exp₂ u ≤ 2 :=
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (by simp)
    exact exp_upper hu' (le_abs_self _) (abs_nonneg _)
  rw [coord,coord,sub_sub_sub_cancel_right,abs_sub_le_iff]
  exact ⟨H _ _ hx.2,by rw [abs_sub_comm];exact H _ _ hy.2⟩

theorem coord_lower (a : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |x-y| ≤ 2*|coord a x - coord a y| := by
  rw [coord,coord,sub_sub_sub_cancel_right]
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm (exp₂ x)]
    simpa [coord] using this hy hx (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have hh : 1 ≤ exp₂ x := one_le_rpow (by norm_num) hx.1
  linarith [(le_mul_of_one_le_right (sub_nonneg.mpr h) hh).trans (exp_lower h),
    neg_le_abs (exp₂ x - exp₂ y)]

theorem floor_match {u v e : ℝ} (h : ∀ z : ℤ, e ≤ |u-z|)
    (h' : |u-v| < e) : ⌊u⌋ = ⌊v⌋ := by
  rw [abs_lt] at h'
  apply le_antisymm
  · apply Int.le_floor.mpr
    have hh := h ⌊u⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le u))] at hh
    linarith
  apply Int.lt_add_one_iff.mp
  apply Int.floor_lt.mpr
  have hh := h (⌊u⌋+1)
  push_cast at hh ⊢
  have := Int.lt_floor_add_one u
  rw [abs_of_nonpos (by linarith : u - (↑⌊u⌋+1) ≤ 0)] at hh
  linarith

theorem guard_cell (g : Guard a H) (hi : H ≤ i) (hx : x ∈ witnesses (i+H))
    (h : |coord a x - y| ≤ 200*width (i+H)) :
    cell i (coord a x) = cell i y := by
  apply floor_match (g _ hi _ hx)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  have he : (2:ℝ)^i*width (i+H) = width H := by rw [Nat.add_comm]; exact width_split H i
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^i by positivity),width_pos H]

theorem zed_eq (a : ℝ) (x y : ℝ) (k : ℕ) :
    zed k x - zed k y = (2:ℝ)^k * (coord a x - coord a y) := by
  unfold zed coord
  ring

def turn (k : ℕ) (x y : ℝ) : ℤ := ⌊out k x⌋ - ⌊out k y⌋

def Same (k n : ℕ) (x y : ℝ) :=
  cell n (Int.fract (out k x)) = cell n (Int.fract (out k y))

theorem residual (hw : Window m k) (hx : x ∈ witnesses m) (hy : y ∈ witnesses m)
    (hkn : k ≤ n) (ho : Same k n x y) :
    |(zed k x-zed k y) - turn k x y + (x-y)| ≤ 41 * width k := by
  have H := close_of_cell ho
  have Hx := (coarse hw hx.1).1
  have Hy := (coarse hw hy.1).1
  unfold turn
  rw [Int.cast_sub]
  unfold Int.fract at H
  rw [abs_le] at H Hx Hy ⊢
  constructor <;> linarith [width_anti hkn]

theorem last_cell (hw : Window m k) (hx : x ∈ witnesses m) (hy : y ∈ witnesses m)
    (hn : m ≤ k+n) (ho : Same k n x y)
    (hi : k ≤ i+H) (hp : cell i (coord a x) = cell i (coord a y))
    (hr : ⌊out k x⌋ % (2^H+100) = ⌊out k y⌋ % (2^H+100))
    (hr' : cell m x % 16 = cell m y % 16) :
    cell m x = cell m y := by
  have hz : |zed k x - zed k y| ≤ (2:ℝ)^H := by
    rw [zed_eq a,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
    refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
      (close_of_cell hp) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add,width]
    field_simp
  have hf : ⌊out k x⌋ = ⌊out k y⌋ := by
    apply mod_floor hr
    have h₁ := (coarse hw hx.1).1
    have h₂ := (coarse hw hy.1).1
    rw [abs_le] at h₁ h₂ hz
    push_cast
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [width_one k,hx.1.1,hx.1.2,hy.1.1,hy.1.2]
  have hclose := close_of_cell ho
  unfold Int.fract at hclose
  rw [hf,sub_sub_sub_cancel_right] at hclose
  have hl := fine hw hx.1 hy.1
  have gap : |zed k x - zed k y| ≤ 3 * width (m-k) := by
    linarith [width_anti (show m-k ≤ n by omega),width_anti (Nat.sub_le m k)]
  rw [zed_eq a,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k)] at gap
  have hg : |coord a x-coord a y| ≤ 3*width m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    have he : (2:ℝ)^k * width m = width (m-k) := by
      simpa only [Nat.sub_add_cancel hw.le] using width_split (m-k) k
    linarith
  exact mod_cell (by linarith [coord_lower a hx.1 hy.1,width_pos m]) hr'

end
end Knuth.Code

/- Knuth.Reflection -/
/-!
Write Tₙ(x) = out n x = n + 2ⁿ·2ˣ + x − Eₙ(x), where 0 < Eₙ(x) ≤ 20·2⁻ⁿ.
Then 2Tₙ(x) − Tₙ₊₁(x) = x + n − 1 + O(2⁻ⁿ). Set x₀ = x and
xᵢ₊₁ = fract(Tₙ₊₁(xᵢ)). The cancellation places each xᵢ + xᵢ₊₁
within a bounded number of n-cells of 2Tₙ(xᵢ) modulo one.
The alternating sum (x₀ + x₁) − (x₁ + x₂) + ⋯ + (−1)ʳ⁻¹ xᵣ₋₁
equals x exactly. The decoder works backwards, recovering n further
bits per summand from one witness label and bounded side information.
-/
namespace Knuth.Box
open Knuth.Code Real Finset
noncomputable section
open Classical

variable {N n r : ℕ} {s x : ℝ}

def letters (n : ℕ) := {u ∈ Set.Icc (0:ℝ) 1 | ∃ t ∈ witnesses n,
  ∃ d ∈ Icc (-2:ℤ) 2, ∃ z : ℤ, |u - (d*t+z)| ≤ 60*width n}

theorem letters_unit (n : ℕ) : UnitSet (letters n) := fun _ h => h.1

theorem letters_count (n : ℕ) : (grid (letters n) n).card ≤ 100000 * prefixes n := by
  let S := letters n
  choose! t ht d hd z hz using fun u (hu : u ∈ S) => hu.2
  have ht' : Fits S (fun u => cell n (t u)) (prefixes n) :=
    ⟨_,le_rfl,fun _ h => entry (witness_unit n) (ht _ h) n⟩
  have hd' : Fits S d 5 := ⟨Icc (-2:ℤ) 2,by decide,hd⟩
  have hz' : Fits S z 141 := by
    refine ⟨Icc (-70:ℤ) 70,by rw [Int.card_Icc];decide,fun u hu => mem_Icc.mpr ?_⟩
    have H : |(d u:ℝ)*t u| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (ht u hu).1.1]
      have h : |(d u:ℝ)| ≤ 2 := by
        rw [abs_le]; exact_mod_cast mem_Icc.mp (hd u hu)
      nlinarith [(ht u hu).1.1,(ht u hu).1.2]
    have h : -(70:ℝ) ≤ z u ∧ (z u:ℝ) ≤ 70 := by
      constructor <;> linarith [hu.1.1,hu.1.2,abs_le.mp (hz u hu),abs_le.mp H,width_one n]
    exact_mod_cast h
  have h : Fits S (cell n) (prefixes n * (5 * (141 * 128))) := by
    apply (ht'.pair (hd'.pair (hz'.pair (Fits.residue S (cell n) 128 (by decide))))).decode
    intro u hu v hv h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    have he := hz u hu
    rw [h₂,h₃] at he
    have hh : |(d v:ℝ)*(t u-t v)| ≤ 2*width n := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; exact_mod_cast mem_Icc.mp (hd v hv))
        (close_of_cell h₁) (abs_nonneg _) (by norm_num)
    apply cell_decode (c:=122) _ h₄ (by norm_num)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hh,abs_le.mp he,abs_le.mp (hz v hv)]
  obtain ⟨W,hW,h⟩ := h
  refine (card_le_card (t:=W) ?_).trans (hW.trans (by omega))
  intro a ha
  obtain ⟨u,hu,rfl⟩ := (mem_grid (letters_unit n)).mp ha
  exact h u hu

private def step (n : ℕ) (x : ℝ) := Int.fract (out (n+1) x)

theorem reflection (hw : Window N n) (hw' : Window N (n+1)) (hx : x ∈ witnesses N) :
    ∃ z : ℤ, |x + step n x - (2 * Int.fract (out n x) + z)| ≤ 60*width n := by
  refine ⟨2*⌊out n x⌋ - ⌊out (n+1) x⌋ + 1 - n,?_⟩
  have h := abs_le.mp (Code.coarse hw hx.1).1
  have h' := abs_le.mp (Code.coarse hw' hx.1).1
  rw [show zed (n+1) x = 2*zed n x by rw [zed,zed,pow_succ];ring] at h'
  unfold step Int.fract
  push_cast at h' ⊢
  rw [abs_le]
  constructor <;> linarith [width_anti (Nat.le_succ n)]

private theorem letter (hs : |s| = 1) {u t : ℝ} (ht : t ∈ witnesses n)
    (d : ℤ) (hd : |d| ≤ 2) (z : ℤ) (h : |u - (d*t+z)| ≤ 60*width n) :
    Int.fract (s*u) ∈ letters n := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (a:ℝ) = s := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with H|H
    · exact ⟨1,by simp [H]⟩
    exact ⟨-1,by simp [H]⟩
  subst s
  refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,t,ht,a*d,mem_Icc.mpr ?_,
    a*z-⌊(a:ℝ)*u⌋,?_⟩
  · have H : |a| = 1 := by exact_mod_cast hs
    simpa [abs_mul,H] using (abs_le.mp (show |a*d| ≤ 2 by rw [abs_mul,H,one_mul]; exact hd))
  unfold Int.fract
  push_cast
  convert (show |(a:ℝ)*(u-(d*t+z))| ≤ 60*width n by rw [abs_mul,hs,one_mul]; exact h) using 2
  ring

private abbrev Tag := ℤ × ℤ × ℤ × ℤ
private def bounded (t : Tag) :=
  (-2 ≤ t.1 ∧ t.1 ≤ 2) ∧ (0 ≤ t.2.1 ∧ t.2.1 < 16) ∧
  (0 ≤ t.2.2.1 ∧ t.2.2.1 < 102) ∧ (0 ≤ t.2.2.2 ∧ t.2.2.2 < 16)

private theorem bounded_cover : ∃ T : Finset Tag, ∀ t, bounded t → t ∈ T := by
  refine ⟨Icc (-2:ℤ) 2 ×ˢ Ico 0 16 ×ˢ Ico 0 102 ×ˢ Ico 0 16,fun t ht => ?_⟩
  simpa only [bounded,mem_product,mem_Icc,mem_Ico] using ht

private def tag (n m : ℕ) (u x : ℝ) : Tag :=
  (⌊u⌋,cell n (coord 0 x) % 16,⌊out (n+1) x⌋ % 102,cell m x % 16)

private theorem tag_mem {u : ℝ} (hu : |u| ≤ 2) (n m : ℕ) (x : ℝ) : bounded (tag n m u x) := by
  simp only [bounded,tag]
  refine ⟨⟨Int.le_floor.mpr (by push_cast;exact (abs_le.mp hu).1),
    (Int.floor_le_floor (abs_le.mp hu).2).trans (by norm_num)⟩,?_⟩
  omega

private theorem unfold_label {u v : ℝ} (h : cell n (Int.fract u) = cell n (Int.fract v))
    (hf : ⌊u⌋ = ⌊v⌋) : |u-v| ≤ width n := by
  simpa only [Int.fract,hf,sub_sub_sub_cancel_right] using close_of_cell h

/-- Each extra letter recovers n more bits, up to the chosen horizon N. -/
private theorem chain (hw : Window N n) (hw' : Window N (n+1)) (hr : 0 < r) (hs : |s| = 1) :
    ∃ (v : ℝ → Fin r → ℝ) (b : ℝ → Fin r → Tag),
    (∀ x ∈ witnesses N, (∀ i, v x i ∈ letters n ∧ bounded (b x i)) ∧
      ∃ z : ℤ, ∑ i, v x i = s*x + z) ∧
    ∀ x ∈ witnesses N, ∀ y ∈ witnesses N, (∀ i, cell n (v x i) = cell n (v y i)) →
      b x = b y → cell (min N (n*r)) x = cell (min N (n*r)) y := by
  induction r,hr using Nat.le_induction generalizing s with
  | base =>
    refine ⟨fun x _ => Int.fract (s*x), fun x _ => tag n n (s*x) x, ?_, ?_⟩
    · intro x hx
      refine ⟨fun i => ⟨letter (u:=x) hs (witness_mono hw.le hx) 1 (by decide) 0
        (by simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 60) (width_pos n).le),
        tag_mem (u:=s*x) ?_ n n x⟩,-⌊s*x⌋,by simp [Int.fract,sub_eq_add_neg]⟩
      rw [abs_mul,hs,one_mul,abs_of_nonneg hx.1.1]; linarith [hx.1.2]
    intro x hx y hy h he
    have hc := congrFun he 0
    simp only [tag,Prod.mk.injEq] at hc
    have ht := unfold_label (h 0) hc.1
    rw [← mul_sub,abs_mul,hs,one_mul] at ht
    rw [Nat.mul_one,min_eq_right hw.le]
    exact mod_cell (by linarith [width_pos n]) hc.2.2.2
  | succ r hr ih =>
    obtain ⟨v,b,hv,hb⟩ := ih (s:=-s) (by rwa [abs_neg])
    let f := step n
    let u (x : ℝ) := s*(x+f x)
    let m := min N (n*(r+1))
    have hf (x : ℝ) (hx : x ∈ witnesses N) : f x ∈ witnesses N := finite_step hw' hx
    refine ⟨fun x => Fin.cons (α:=fun _ => ℝ) (Int.fract (u x)) (v (f x)),
      fun x => Fin.cons (α:=fun _ => Tag) (tag n m (u x) x) (b (f x)),?_,?_⟩
    · intro x hx
      obtain ⟨h,z,hz⟩ := hv _ (hf x hx)
      constructor
      · intro i
        cases i using Fin.cases with
        | zero =>
          obtain ⟨a,ha⟩ := reflection hw hw' hx
          refine ⟨letter (u:=x+f x) hs (witness_mono hw.le (finite_step hw hx)) 2 (by decide) a
            (by simpa using ha),tag_mem (u:=u x) ?_ n m x⟩
          change |s*(x+f x)| ≤ 2
          rw [abs_mul,hs,one_mul,abs_le]
          constructor <;> linarith [hx.1.1,hx.1.2,(hf x hx).1.1,(hf x hx).1.2]
        | succ i => exact h i
      refine ⟨z-⌊u x⌋,?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ,hz,Int.fract,Int.cast_sub,u]
      ring
    intro x hx y hy h he
    have hc := congrFun he 0
    simp only [Fin.cons_zero,tag,Prod.mk.injEq] at hc
    have ho := hb _ (hf x hx) _ (hf y hy) (fun i => h i.succ)
      (funext fun i => congrFun he i.succ)
    have hnr : n ≤ n*r := Nat.le_mul_of_pos_right _ hr
    have hd := close_of_cell (cell_mono ho (le_min hw.le hnr))
    have hu := unfold_label (h 0) hc.1
    change |s*(x+f x)-s*(y+f y)| ≤ width n at hu
    rw [← mul_sub,abs_mul,hs,one_mul,abs_le] at hu
    have hh : |x-y| ≤ 2*width n := by
      rw [abs_le] at hd ⊢
      constructor <;> linarith
    have hl : n+1 ≤ m := le_min hw'.le (by rw [Nat.mul_succ];have := hw.large;omega)
    have hm : m ≤ N := min_le_left _ _
    apply last_cell (a:=0) (H:=1) (n:=min N (n*r)) (k:=n+1)
      ⟨hw'.large,hl,(Nat.add_le_add_right hm _).trans hw'.room⟩
      (witness_mono hm hx) (witness_mono hm hy) _ ho le_rfl _ hc.2.2.1 hc.2.2.2
    · unfold m; rw [Nat.mul_succ]; omega
    exact mod_cell (by linarith [coord_upper 0 hx.1 hy.1,width_pos n]) hc.2.1

/-- An N-cell injects into a constrained sum of r n-cells with a fixed
amount of extra data per summand. -/
private theorem chain_count {tags : Finset Tag} (htg : ∀ t, bounded t → t ∈ tags)
    (hw : Window N n) (hw' : Window N (n+1)) (hr : 0 < r)
    (hN : N ≤ n*r) (hn : n+3 ≤ N) :
    prefixes N ≤ (routes 0 (fun _ : Fin r => letters n) n).card * tags.card^r := by
  obtain ⟨v,b,hv,hb⟩ := chain hw hw' hr (s:=1) (by norm_num)
  let A := routes 0 (fun _ : Fin r => letters n) n
  let f (x : ℝ) : Word r := fun i => cell n (v x i)
  have ha : Fits (witnesses N) f A.card := by
    refine ⟨A,le_rfl,fun x hx => mem_route.mpr ?_⟩
    obtain ⟨hm,z,hz⟩ := hv _ hx
    exact ⟨fun i => entry (letters_unit n) (hm i).1 n,v x,fun _ => rfl,
      x,witness_mono hn hx,z,by simpa using hz⟩
  have ht := Fits.vec (v:=b) (S:=witnesses N) tags le_rfl (fun x hx i => htg _ ((hv x hx).1 i).2)
  have h : Fits (witnesses N) (cell N) (A.card * tags.card^r) := by
    apply (ha.pair ht).decode
    intro x hx y hy he
    have H := Prod.mk.inj he
    simpa [min_eq_left hN] using hb x hx y hy (congrFun H.1) H.2
  obtain ⟨W,hw,h⟩ := h
  refine (card_le_card (t:=W) ?_).trans hw
  intro u hu
  obtain ⟨x,hx,rfl⟩ := (mem_grid (witness_unit N)).mp hu
  exact h x hx

end
end Knuth.Box

/- Knuth.Forecast -/
/-! The dictionary consists only of shifts of the representatives at
this horizon. It need not describe the infinite language of all witnesses. -/
namespace Knuth.Code
open Box Finset
noncomputable section
open Classical

def dictionary (X : Finset ℝ) (f : ℝ → ℝ) (m : ℕ) :=
  (range (m+1) ×ˢ X).image (fun p => tail p.1 (f p.2))

variable {a x y : ℝ} {w H i j k l m n : ℕ} {X W : Finset ℝ} {f : ℝ → ℝ}

theorem dict_size (X : Finset ℝ) (f : ℝ → ℝ) (m : ℕ) :
    (dictionary X f m).card ≤ (m+1)*X.card :=
  card_image_le.trans (by rw [card_product,card_range])

def error (X : Finset ℝ) (f : ℝ → ℝ) (m w H k : ℕ) : Test :=
  fun i x => Bad (dictionary X f m) w (2*H) (i-H+k) (f x)

theorem shifted_prediction (hx : x ∈ X) (hy : y ∈ X) (hj : w ≤ i-H) (hm : k+(i-H) ≤ m)
    (h : cell (i-H) (tail k (f x)) = cell (i-H) (tail k (f y)))
    (gx : ¬error X f m w H k i x) (gy : ¬error X f m w H k i y) :
    cell (i-H+2*H) (tail k (f x)) = cell (i-H+2*H) (tail k (f y)) := by
  let W := dictionary X f m
  have hd (z : ℝ) (hz : z ∈ X) (s : ℕ) (hs : s ≤ i-H) : tail s (tail k (f z)) ∈ W := by
    rw [tail_add]
    exact mem_image.mpr ⟨(k+s,z),mem_product.mpr ⟨mem_range.mpr (by omega),hz⟩,rfl⟩
  apply predict_local (E := ↑W) (fun z hz => ⟨z,hz,rfl⟩) hj (hd x hx) (hd y hy) h
  · unfold Bad
    rw [score_tail _ _ _ hj]
    exact gx
  unfold Bad
  rw [score_tail _ _ _ hj]
  exact gy

private theorem floor_turn (g : Guard a H) (hw : Window m k)
    (hx : x ∈ witnesses m) (hy : y ∈ witnesses m)
    (hkn : k ≤ n) (ho : Same k n x y) (hi : H ≤ i) (hik : i ≤ k) (hm : k+i ≤ m)
    (hp : cell i (coord a x) = cell i (coord a y)) :
    cell (i-H) ((2:ℝ)^k * coord a x) =
    cell (i-H) ((2:ℝ)^k * coord a y + (turn k x y:ℝ)) := by
  have h₁ := residual hw hx hy hkn ho
  have h₂ := (coord_lower a hx.1 hy.1).trans
    (mul_le_mul_of_nonneg_left (close_of_cell hp) (by norm_num))
  have h₃ : |(2:ℝ)^k * coord a x - ((2:ℝ)^k * coord a y + turn k x y)| ≤ 43 * width i := by
    rw [zed_eq a,mul_sub,abs_le] at h₁
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith [width_anti hik]
  apply floor_match (e:=256 * width H)
  · intro z
    rw [← mul_assoc,← pow_add]
    exact g _ (by have := hw.large;omega) _ (witness_mono (by omega) hx) z
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(i-H))]
  have he : (2:ℝ)^(i-H) * width i = width H := by
    simpa only [Nat.add_sub_of_le hi] using width_split H (i-H)
  linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(i-H)),width_pos H]

private theorem split_turn {u v : ℝ} (z : ℤ)
    (h : cell j u = cell j (v + (z:ℝ))) :
    ⌊u⌋ = ⌊v⌋ + z ∧ cell j (Int.fract u) = cell j (Int.fract v) := by
  have H := cell_mono h (Nat.zero_le j)
  simp only [cell,pow_zero,one_mul,Int.floor_add_intCast] at H
  refine ⟨H,?_⟩
  have he (t : ℝ) : cell j (Int.fract t) = cell j t - 2^j*⌊t⌋ := by
    simpa [tail,cell] using cell_tail 0 j t
  rw [he,he,H,h]
  have h' : cell j (v+(z:ℝ)) = cell j v + (2:ℤ)^j*z := by
    unfold cell
    rw [mul_add]
    conv_rhs => rw [← Int.floor_add_intCast]
    push_cast
    rfl
  rw [h']
  ring

theorem child (g : Guard a H) (hw : Window m k)
    (hx : x ∈ X) (hy : y ∈ X) (hX : ∀ t ∈ X, t ∈ witnesses m)
    (hkn : k ≤ n) (ho : Same k n x y) (hi : H ≤ i) (hw' : w ≤ i-H) (hik : i+H ≤ k)
    (hm : 2*k ≤ m) (hp : cell i (coord a x) = cell i (coord a y))
    (gx : ¬error X (coord a) m w H k i x) (gy : ¬error X (coord a) m w H k i y) :
    cell (i+1) (coord a x) = cell (i+1) (coord a y) := by
  have hx' := hX x hx
  have hy' := hX y hy
  obtain ⟨he,hc⟩ := split_turn _ (floor_turn g hw hx' hy' hkn ho hi (by omega) (by omega) hp)
  have hc' : cell (i-H) (tail k (coord a x)) = cell (i-H) (tail k (coord a y)) := hc
  have hl := shifted_prediction hx hy hw' (by omega) hc' gx gy
  rw [show i-H+2*H=i+H by omega] at hl
  have h₁ := close_of_cell hl
  have h₂ := residual hw hx' hy' hkn ho
  rw [zed_eq a,mul_sub,abs_le] at h₂
  unfold tail Int.fract at h₁
  rw [he,Int.cast_add,abs_le] at h₁
  have hh : |x-y| ≤ 42 * width (i+H) := by
    rw [abs_le]
    constructor <;> linarith [width_anti hik]
  have hw₁ : width (i+1+H) = width (i+H)/2 := by
    rw [show i+1+H=i+H+1 by omega,width_add]
    norm_num [width]
    ring
  apply guard_cell g (by omega) (witness_mono (by have := hw.large; omega) hx')
  rw [hw₁]
  linarith [coord_upper a hx'.1 hy'.1,width_pos (i+H)]

end
end Knuth.Code

/- Knuth.SideInfo -/
/-! Side information costs two shorter prefixes and a fixed number
of residue classes. The latter handle integer carries and endpoint cells. -/
namespace Knuth.Code
open Box Finset
noncomputable section
open Classical

variable {a x y : ℝ} {w H i j k l m n : ℕ} {X : Finset ℝ}

theorem representatives (m : ℕ) :
    ∃ X : Finset ℝ, X.card = prefixes m ∧ (∀ t ∈ X, t ∈ witnesses m) ∧
      ∀ x ∈ X, ∀ y ∈ X, cell m x = cell m y → x = y := by
  let W := Box.grid (witnesses m) m
  have H (u : ℤ) (hu : u ∈ W) := (mem_grid (witness_unit m)).mp hu
  choose! f hf he using H
  refine ⟨W.image f,card_image_of_injOn ?_,?_,?_⟩
  · intro u hu v hv h
    exact (he _ hu).symm.trans ((congrArg (cell m) h).trans (he _ hv))
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact hf _ hu
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [he _ hu,he _ hv] at h
  rw [h]

abbrev Key := ℤ × ℤ × ℤ × ℤ × ℤ

def key (a : ℝ) (H m n l k : ℕ) (x : ℝ) : Key :=
  (cell n (Int.fract (out k x)), cell l x, cell l (coord a x) % 16,
   cell m x % 16, ⌊out k x⌋ % (2^H + 100))

def overhead (H : ℕ) := 16 * (16 * (2^H + 100))

theorem key_count (hw : Window m k) (hn : n ≤ m) (hl : l ≤ m)
    (hx : ∀ t ∈ X, t ∈ witnesses m) :
    Fits (↑X : Set ℝ) (key a H m n l k) (prefixes n * (prefixes l * overhead H)) := by
  let residue := Fits.residue (↑X : Set ℝ)
  have h₁ : Fits (↑X : Set ℝ) (fun x => cell n (Int.fract (out k x))) (prefixes n) :=
    ⟨_,le_rfl,fun x h => entry (witness_unit _) (witness_mono hn (finite_step hw (hx x h))) _⟩
  have h₂ : Fits (↑X : Set ℝ) (cell l) (prefixes l) :=
    ⟨_,le_rfl,fun x h => entry (witness_unit _) (witness_mono hl (hx _ h)) _⟩
  exact h₁.pair (h₂.pair ((residue (fun x => cell l (coord a x)) 16 (by decide)).pair
    ((residue (cell m) 16 (by decide)).pair (residue (fun x => ⌊out k x⌋) (2^H+100) (by positivity)))))

theorem key_reads (g : Guard a H) (hw : Window m k) (hl : H+w ≤ l)
    (hk : k ≤ n) (hn : m ≤ k+n) (hm : 2*k ≤ m)
    (hX : ∀ t ∈ X, t ∈ witnesses m)
    (hu : ∀ x ∈ X, ∀ y ∈ X, cell m x = cell m y → x = y) :
    ∀ x ∈ X, ∀ y ∈ X, key a H m n l k x = key a H m n l k y →
      Reads (coord a) (error X (coord a) m w H k) l m x y := by
  intro x hx y hy hh
  simp only [key,Prod.mk.injEq] at hh
  obtain ⟨ho,hl',hr,hs,ht⟩ := hh
  constructor
  · apply mod_cell _ hr
    linarith [coord_upper a (hX x hx).1 (hX y hy).1, close_of_cell hl',width_pos l]
  intro i hi hp
  by_cases h : i+H ≤ k
  · exact Or.inr ⟨by have := hw.large; omega,child g hw hx hy hX hk ho (by omega) (by omega) h hm hp⟩
  exact Or.inl (hu x hx y hy (last_cell hw (hX x hx) (hX y hy) hn ho (by omega) hp ht hs))

end
end Knuth.Code

/- Knuth.Inequality -/
namespace Knuth.Code
open Box Finset Real
noncomputable section
open Classical

def load (n : ℕ) := log (prefixes n : ℝ)
def factor (H : ℕ) : ℝ := 1120*H

theorem prefixes_pos (n : ℕ) : 0 < prefixes n := by
  obtain ⟨S,hc,hm⟩ := cover_phases n
  obtain ⟨x,hx⟩ := phase_exists
  have H := hm (Int.fract x) ⟨phases_fract hx,Int.fract_nonneg _,by
    linarith [Int.fract_lt_one x]⟩
  have hh : 0 < S.card := card_pos.mpr ⟨_,H⟩
  omega

theorem load_nonneg (n : ℕ) : 0 ≤ load n :=
  log_nonneg (by exact_mod_cast (show 1 ≤ prefixes n from prefixes_pos n))

theorem log_bits {q : ℕ} (h : 0 < q) : (Nat.log 2 q : ℝ) ≤ 2 * log q := by
  have h₀ : (2:ℝ)^(Nat.log 2 q) ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have H := log_le_log (by positivity) h₀
  rw [log_pow] at H
  linarith [mul_le_mul_of_nonneg_left scale_log.1 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 q))]

variable {m w H i D : ℕ} {a x δ η : ℝ} {X : Finset ℝ}

private theorem dict_bits (hm : 1 ≤ m) (hb : 1 ≤ load m) (hl : (m:ℝ) ≤ (load m)^64) :
    (↑(Nat.log 2 ((m+1)*prefixes m)+1):ℝ) ≤ 140 * load m := by
  have hp := prefixes_pos m
  have hq : 0 < (m+1)*prefixes m := by positivity
  have h := log_bits hq
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_add,Nat.cast_one] at h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := log_le_log (by positivity : 0 < (m:ℝ)+1)
    (show (m:ℝ)+1 ≤ 2*(load m)^64 by linarith)
  have hl' : 0 < load m := zero_lt_one.trans_le hb
  rw [log_mul (by norm_num) (by positivity),log_pow] at h₁
  rw [Nat.cast_ofNat] at h₁
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ 2*(log ((m:ℝ)+1) + load m) at h
  linarith [log_le_sub_one_of_pos hl',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem error_count (hw : 0 < w) (hm : 1 ≤ m) (hb : 1 ≤ load m) (hl : (m:ℝ) ≤ (load m)^64)
    (hc : X.card = prefixes m) (f : ℝ → ℝ) (x : ℝ) (hi : H+w ≤ i) :
    (((range w).filter fun j => error X f m w H (m/3+j) i x).card:ℝ) ≤ factor H*load m := by
  let B := Nat.log 2 ((m+1)*prefixes m)+1
  let W := dictionary X f m
  have hW : W.card ≤ 2^B :=
    (dict_size X f m).trans (by rw [hc];exact (Nat.lt_pow_succ_log_self (by decide) _).le)
  have H' := count_bad hW (2*H) w (i:=i-H+m/3) (by omega : w ≤ i-H+m/3) w (f x)
  have eq : 2*((w+w)*(2*H*B)) = 8*H*B*w := by ring
  rw [eq] at H'
  have hs := Nat.le_of_mul_le_mul_right H' hw
  have he (j : ℕ) : error X f m w H (m/3+j) i x ↔ Bad W w (2*H) (i-H+m/3+j) (f x) := by
    unfold error
    rw [add_assoc]
  simp_rw [he]
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold factor
  have H₁ : (B:ℝ) ≤ 140 * load m := dict_bits hm hb hl
  linarith [mul_le_mul_of_nonneg_left H₁ (Nat.cast_nonneg (α:=ℝ) H)]

/-- The finite compression inequality, with all constants fixed before
choosing the horizon. Only the two shorter prefix counts occur on the right. -/
theorem shrink (g : Guard a H) (hH : 10 ≤ H) (hw : H ≤ w) (hm : 12*w ≤ m)
    (hb : 1 ≤ load m) (hl : (m:ℝ) ≤ (load m)^64) (h : Tariff δ η D)
    (he : factor H * load m * D ≤ w*δ)
    (he' : m*(factor H * load m)*η ≤ w*δ*load m) :
    (1-3*δ)*load m ≤ load (m-m/3) + load (2*w) + log (overhead H) := by
  obtain ⟨X,hc,hX,hu⟩ := representatives m
  have hx : X.Nonempty := card_pos.mp (by rw [hc]; exact prefixes_pos _)
  let n := m-m/3
  let C := prefixes n * (prefixes (2*w) * overhead H)
  have p := prefixes_pos n
  have q := prefixes_pos (2*w)
  have t : 0 < overhead H := by unfold overhead; positivity
  have hC : 0 < C := by unfold C; positivity
  have hn : n ≤ m := Nat.sub_le _ _
  have window (j : ℕ) (hj : j ∈ range w) : Window m (m/3+j) := by
    have := mem_range.mp hj
    have H (i : ℕ) (hi : 10 ≤ i) : 4*i+10 ≤ 2^i := by
      induction i, hi using Nat.le_induction with
      | base => decide
      | succ i hi ih => rw [pow_succ]; omega
    exact ⟨by omega,by omega,le_trans (by omega) (H (m/3+j) (by omega))⟩
  have h₁ : (1-3*δ)*log X.card ≤ log C := by
    apply compression (l:=2*w) (m:=m) (w:=w) (E:=factor H * load m)
      (b:=fun j => error X (coord a) m w H (m/3+j)) (f:=coord a)
      h hx (by omega) (by omega) _ _ he _ hC (fun j => key a H m n (2*w) (m/3+j))
    · intro j hj
      exact key_count (a:=a) (H:=H) (window j hj) hn (show 2*w ≤ m by omega) hX
    · intro j hj
      have hj' := mem_range.mp hj
      exact key_reads g (window j hj) (by omega) (by unfold n;omega) (by unfold n;omega)
        (by omega) hX hu
    · intro x _ i hi
      have := (mem_Ico.mp hi).1
      exact error_count (by omega) (by omega) hb hl hc _ _ (by omega)
    · unfold factor
      exact mul_nonneg (by positivity) (load_nonneg _)
    · rw [hc]; exact he'
  rw [hc] at h₁
  unfold C at h₁
  push_cast at h₁
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    ← add_assoc] at h₁
  exact h₁

end
end Knuth.Code

/- Knuth.Records -/
/-! A record of the 64th power of the logarithmic count, divided by
the depth, bounds the two shorter terms of the decoder separately. -/
namespace Knuth.Code
open Box Finset Real Filter
noncomputable section

def ratio (n : ℕ) := (load n)^64 / n

theorem small_of_bounded {C : ℝ} (hs : ∀ n, ratio n ≤ C) : SmallPrefixes := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (100^64)),
    ht.eventually (eventually_ge_atTop (4^64*C))] with n hn hn' hn''
  have hp := prefixes_pos n
  let B := Nat.log 2 (24 * prefixes n)
  have he : (B:ℝ) ≤ 46 + 2*load n := by
    have H := log_bits (show 0 < 24*prefixes n by positivity)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at H
    unfold B load
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)]
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have H : (B:ℝ)^64 ≤ (n:ℝ)^2 := by
    by_cases h : load n ≤ 24
    · exact (pow_le_pow_left₀ (by positivity) (show (B:ℝ) ≤ 100 by linarith) 64).trans
        (hn'.trans (by nlinarith))
    have hh := (div_le_iff₀ (show (0:ℝ)<n by linarith)).mp (hs n)
    refine (pow_le_pow_left₀ (by positivity) (show (B:ℝ) ≤ 4*load n by linarith) 64).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right hn'' (by positivity)
  have H' : (B^32)^2 ≤ n^2 := by rw [← pow_mul];exact_mod_cast H
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) H'

theorem record (h : ¬SmallPrefixes) (N : ℕ) (T : ℝ) :
    ∃ m ≥ N, 0 < m ∧ 1 ≤ load m ∧ T ≤ load m ∧ (m:ℝ) ≤ (load m)^64 ∧
      ∀ i ≤ m, ratio i ≤ ratio m := by
  have big (C : ℝ) : ∃ n, C < ratio n := by
    by_contra! h'
    exact h (small_of_bounded h')
  obtain ⟨m,hN,H,hm⟩ := high_record ratio big N (max 1 (T^64))
  rw [max_lt_iff] at H
  have hp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp' : (0:ℝ) < m := by linarith
  have hs : (m:ℝ) ≤ (load m)^64 := by
    have H' := (lt_div_iff₀ hp').mp H.1
    linarith
  have ht : T^64 < (load m)^64 := H.2.trans_le (div_le_self (pow_nonneg (load_nonneg m) 64) hp)
  refine ⟨m,hN.le,by omega,?_,le_of_pow_le_pow_left₀ (by decide) (load_nonneg _) ht.le,hs,hm⟩
  · exact le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (load_nonneg _)
      (by rw [one_pow];exact hp.trans hs)

theorem record_bound {m i : ℕ} (hm : 0 < m) (hi : 0 < i)
    (h : ratio i ≤ ratio m) {b : ℝ} (hb : 0 ≤ b) (hi' : (i:ℝ) ≤ b^64*m) :
    load i ≤ b*load m := by
  have H := (div_le_div_iff₀ (by positivity : (0:ℝ) < i) (by positivity : (0:ℝ) < m)).mp h
  apply le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (mul_nonneg hb (load_nonneg _))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  rw [mul_pow]
  exact H.trans ((mul_le_mul_of_nonneg_left hi' (pow_nonneg (load_nonneg m) 64)).trans_eq (by ring))

theorem shorter {m w : ℕ} (hm : 12 ≤ m) (hw : 0 < w)
    (hw' : 2*w*10000^64 ≤ m) (hr : ∀ i ≤ m, ratio i ≤ ratio m) :
    load (m-m/3) ≤ (999/1000)*load m ∧ load (2*w) ≤ (1/10000)*load m := by
  constructor
  · apply record_bound (by omega) (by omega) (hr _ (Nat.sub_le _ _)) (by norm_num)
    have H : 4*(↑(m-m/3:ℕ):ℝ) ≤ 3*m := by
      exact_mod_cast (show 4*(m-m/3) ≤ 3*m by omega)
    have hb : (3/4:ℝ) ≤ (999/1000:ℝ)^64 := by norm_num
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) m)]
  have hwm : 2*w ≤ m := (Nat.le_mul_of_pos_right _ (by positivity)).trans hw'
  apply record_bound (by omega) (by omega) (hr _ hwm) (by norm_num)
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hw'

end
end Knuth.Code

/-!
If only finitely many translations occurred modulo one, they would be
uniformly separated. A point whose first n doubles stay close to this set
must start within 2⁻ⁿ of an actual translation. Apply this to both the
input and the output of the factorial map.
-/
namespace Knuth.Box
open Knuth.Code Real Set
noncomputable section

private theorem finite_lifts (hf : (Int.fract '' tails).Finite) (a b : ℝ) :
    (tails ∩ Icc a b).Finite := by
  apply (hf.image2 (fun (x : ℝ) (i : ℤ) => x+i) (finite_Icc (a:=⌊a⌋) (b:=⌊b⌋))).subset
  rintro t ⟨ht,h⟩
  exact ⟨_,mem_image_of_mem Int.fract ht,⌊t⌋,
    ⟨Int.floor_le_floor h.1,Int.floor_le_floor h.2⟩,Int.fract_add_floor _⟩

private theorem separation (hf : (Int.fract '' tails).Finite) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ x ∈ tails, ∀ y ∈ tails, |x-y| ≤ 3*e → x = y := by
  have h := finite_lifts hf (-4) 4
  have H := ((h.image2 (· - ·) h).sdiff (t:={0})).isClosed
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp H.isOpen_compl 0 (by simp)
  refine ⟨min 1 (r/4),by positivity,min_le_left _ _,?_⟩
  intro x hx y hy he
  have f := abs_le.mp he
  have a := min_le_left (1:ℝ) (r/4)
  have b := min_le_right (1:ℝ) (r/4)
  have t := Int.floor_le x
  have u := Int.lt_floor_add_one x
  have hm (z : ℝ) (hz : z ∈ tails) : z-⌊x⌋ ∈ tails := by simpa using shift_tails hz 0 ⌊x⌋
  by_contra hn
  apply hb (show x-y ∈ Metric.ball (0:ℝ) r by rw [Metric.mem_ball,Real.dist_eq,sub_zero];linarith)
  exact ⟨⟨_,⟨hm x hx,by constructor <;> linarith⟩,_,⟨hm y hy,by constructor <;> linarith⟩,
    by ring⟩,sub_ne_zero.mpr hn⟩

private theorem shadow (hf : (Int.fract '' tails).Finite) :
    ∃ J : ℕ, ∀ n k : ℕ, J ≤ k → ∀ x ∈ witnesses (k+n+J),
      ∃ y ∈ tails, |zed k x-y| ≤ width n := by
  obtain ⟨e,he,he',sep⟩ := separation hf
  obtain ⟨J,hJ⟩ := near_tails he
  refine ⟨J,fun n k hk x hx => ?_⟩
  suffices ∃ y ∈ tails, |zed k x-y| ≤ width n*e by
    exact this.imp fun y h => ⟨h.1,h.2.trans (mul_le_of_le_one_right (width_pos _).le he')⟩
  induction n generalizing k with
  | zero =>
    obtain ⟨y,hy,h⟩ := hJ k hk x (witness_mono (by omega) hx)
    exact ⟨y,hy,by simpa [width,zed] using h.le⟩
  | succ n ih =>
    obtain ⟨a,ha,ha'⟩ := hJ k hk x (witness_mono (by omega) hx)
    obtain ⟨b,hb,hb'⟩ := ih (k+1) (by omega) (witness_mono (by omega) hx)
    have hh : 2*a ∈ tails := by simpa using shift_tails ha 1 0
    rw [show zed (k+1) x = 2*zed k x by unfold zed;rw [pow_succ];ring] at hb'
    change |zed k x-a| < e at ha'
    have h : 2*a = b := by
      apply sep _ hh _ hb
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hb',abs_lt.mp ha',mul_le_of_le_one_left he.le (width_one n)]
    rw [← h,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb'
    exact ⟨a,ha,by rw [width_add,show width 1 = 1/2 by norm_num [width]];linarith⟩

/-- Infinitely many translations y modulo one admit a base x for which
x and all x + 2ʲ y are limiting phases. At height k the factorial deficit
is comparable to 2⁻ᵏ, yet shadowing to k+10 digits would put it much closer
to a fixed finite set. -/
theorem tails_infinite : (Int.fract '' tails).Infinite := by
  intro hf
  obtain ⟨J,h⟩ := shadow hf
  let R := (2:ℝ)^J*2 + 25
  let A := tails ∩ Icc (-R) R
  have ha := finite_lifts hf (-R) R
  let F := image2 (· + ·) (image2 (fun u v => logb 2 u - logb 2 v) A A) A
  have hF : F.Finite := (ha.image2 (fun u v => logb 2 u - logb 2 v) ha).image2 (· + ·) ha
  let k (i : ℕ) := J+10+10*i
  have H (i : ℕ) : ∃ e ∈ F, width (k i)/10 ≤ e ∧ e ≤ 21*width (k i) := by
    let j := k i
    let n := j+10
    let N := j+n+J
    have hj : 10 ≤ j := by unfold j k;omega
    have hw : Window N j := by
      have aux (l : ℕ) (hl : 10 ≤ l) : 5*l ≤ 2^l := by
        induction l,hl using Nat.le_induction with
        | base => decide
        | succ l hl ih => rw [pow_succ];omega
      exact ⟨hj,by unfold N;omega,le_trans (by unfold N n j k;omega) (aux j hj)⟩
    obtain ⟨_,hp⟩ := Finset.card_pos.mp (prefixes_pos N)
    obtain ⟨x,hx,_⟩ := (mem_grid (witness_unit N)).mp hp
    let t := Int.fract (out j x)
    have ht : t ∈ witnesses N := finite_step hw hx
    have hn : width n = width j/1024 := by
      unfold n;rw [width_add,show width 10 = 1/1024 by norm_num [width]];ring
    have small : width n ≤ 1/1024 := by linarith [width_one j]
    have big : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
    have lift (u : ℝ) (hu : u ∈ witnesses N) :
        ∃ v ∈ A, |(J+u) - logb 2 v| ≤ 4*width n := by
      obtain ⟨v,hv,hd⟩ := h n J le_rfl u (witness_mono (by unfold N j k;omega) hu)
      have lo : (1:ℝ) ≤ zed J u := big.trans (zed_low hu.1 J)
      have hi : zed J u ≤ (2:ℝ)^J*2 := mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu.1.2).trans_eq (by simp))
        (by positivity)
      refine ⟨v,⟨hv,by unfold R;constructor <;> linarith [abs_le.mp hd]⟩,?_⟩
      have hv' : 1/2 ≤ v := by linarith [abs_le.mp hd]
      have hlog : logb 2 (zed J u) = J+u := by
        rw [zed,← enat,← eadd,exp₂,logb_rpow (by norm_num) (by norm_num)]
      rw [← hlog,abs_le]
      rcases le_total (zed J u) v with h'|h'
      · have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) h'
        constructor <;> linarith [log_bound (by linarith) h',abs_le.mp hd,
          mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hh),width_pos n]
      have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith) h'
      constructor <;> linarith [log_bound (by linarith) h',abs_le.mp hd,
        mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hh),width_pos n]
    obtain ⟨a,ha,ha'⟩ := lift x hx
    obtain ⟨b,hb,hb'⟩ := lift t ht
    obtain ⟨u,hu,hu'⟩ := h n j (by unfold j k;omega) x hx
    let c := u-↑(⌊out j x⌋-(j:ℤ))
    have hc : c ∈ tails := by simpa [c] using shift_tails hu 0 (⌊out j x⌋-(j:ℤ))
    obtain ⟨hi,_,lo⟩ := Code.coarse hw hx.1
    have ht' : t = out j x - ↑⌊out j x⌋ := rfl
    have eq : c = u-↑⌊out j x⌋+j := by unfold c;push_cast;ring
    have hc' : c ∈ A := ⟨hc,by
      unfold R;constructor <;> linarith [abs_le.mp hi,abs_le.mp hu',width_one j,hx.1.1,hx.1.2,
        ht.1.1,ht.1.2]⟩
    refine ⟨_,⟨_,⟨_,ha,_,hb,rfl⟩,_,hc',rfl⟩,?_⟩
    change width j/10 ≤ logb 2 a - logb 2 b + c ∧ _ ≤ 21*width j
    constructor <;> linarith [abs_le.mp ha',abs_le.mp hb',abs_le.mp hu',abs_le.mp hi,width_pos j]
  choose f hf h using H
  obtain ⟨i,j,hij,he⟩ := hF.exists_lt_map_eq_of_forall_mem hf
  have w := width_anti (show k i + 10 ≤ k j by unfold k;omega)
  rw [width_add (k i) 10,show width 10 = 1/1024 by norm_num [width]] at w
  linarith [(h i).1,(h j).2,width_pos (k i)]

theorem phases_infinite : (phases ∩ Icc 0 1).Infinite := by
  intro hf
  apply tails_infinite
  apply (hf.image2 (fun x y => Int.fract (x-y)) hf).subset
  rintro _ ⟨t,⟨x,hx,h⟩,rfl⟩
  have mem (u : ℝ) (hu : u ∈ phases) : Int.fract u ∈ phases ∩ Icc (0:ℝ) 1 :=
    ⟨phases_fract hu,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hu : x+t ∈ phases := by simpa using h 0
  refine ⟨_,mem _ hu,_,mem _ hx,?_⟩
  change Int.fract (x+t-↑⌊x+t⌋-(x-↑⌊x⌋)) = _
  rw [show x+t-↑⌊x+t⌋-(x-↑⌊x⌋) = t-↑⌊x+t⌋+↑⌊x⌋ by ring,
    Int.fract_add_intCast,Int.fract_sub_intCast]

end
end Knuth.Box

/- Knuth.Rate -/
namespace Knuth.Box
open Knuth.Code Real Finset Filter
open scoped Topology
noncomputable section

/-- With N close to 2^m · n, a slope b for the logarithmic counts gives
the new slope (1−e)b + e · 2 log(2(D+1))/m. The missing interval fixes D.
For each fixed m the saving e is positive and C is independent of N. -/
private theorem contraction {J m : ℕ} {D : ℝ} (hh : Holes J D) (hd : 1 ≤ D) :
    ∃ e C : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ N n k : ℕ,
      n = J+m*k → 10 ≤ n → n+3 ≤ N → N+10 ≤ 2^n → N ≤ n*2^m →
      load N ≤ C + (1-e)*2^m*load n + e*2^m*k*(2*log (2*(D+1))) := by
  let r := 2^m
  have hr : 0 < r := by unfold r; positivity
  let M := (2*(D+1))^r
  have hM : (D+1)^r+1 ≤ M := by
    have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ r from hr)
    rw [pow_one] at H
    unfold M
    rw [mul_pow]
    nlinarith [one_le_pow₀ (n:=r) (by linarith : 1 ≤ D+1)]
  have hp : 0 < D+1 := by linarith
  have hM' : 1 ≤ M := one_le_pow₀ (by linarith)
  obtain ⟨e,he,he',hb⟩ := exists_budget (A:=(2^m)^r) r
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) hM'
  obtain ⟨T,hT⟩ := bounded_cover
  let B : ℝ := 2^J+1
  let L : ℝ := T.card+1
  refine ⟨e,r*log B + (1-e)*r*log 100000 + r*log L,he,he',?_⟩
  intro N n k hn h₁ h₂ h₃ h₄
  have h₅ := h₃.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
  have lo := chain_count hT (N:=N) (n:=n) ⟨h₁,by omega,h₃⟩ ⟨by omega,by omega,h₅⟩ hr h₄ h₂
  have hi := upper _ (letters_unit n) hh hd rfl he he' hM hb 0 k hn
  have hB : 0 < B := by unfold B; positivity
  have hL : 0 < L := by unfold L; positivity
  have hG : ((grid (letters n) J).card:ℝ) ≤ B := by unfold B; exact_mod_cast grid_bound (letters n) J
  have ht : (T.card:ℝ) ≤ L := by unfold L; linarith
  have hg : ((grid (letters n) n).card:ℝ) ≤ 100000 * prefixes n := by exact_mod_cast letters_count n
  have h : (prefixes N:ℝ) ≤ B^r * (((100000*(prefixes n:ℝ))^r)^(1-e) * (M^(2*e))^k) * L^r := by
    have H := Nat.cast_le (α:=ℝ) |>.mpr lo
    rw [Nat.cast_mul,Nat.cast_pow] at H
    apply (H.trans (mul_le_mul_of_nonneg_right hi (by positivity))).trans
    have hne : 0 ≤ 1-e := by linarith
    have hmp : 0 < M := by linarith
    gcongr
  have p := prefixes_pos n
  have P := prefixes_pos N
  have hmp : 0 < M := by linarith
  have H := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_rpow (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_rpow hmp] at H
  unfold M at H
  rw [log_pow] at H
  unfold r at H ⊢
  push_cast at H ⊢
  unfold load
  linarith

/-- Choose n in the progression required by the sum bound, just above N/r. -/
private theorem align (J m r A : ℕ) (hm : 0 < m) (hr : 2 ≤ r) :
    ∀ᶠ N : ℕ in atTop, ∃ n k : ℕ, n = J+m*k ∧ A ≤ n ∧ 10 ≤ n ∧
      n+3 ≤ N ∧ N+10 ≤ 2^n ∧ N ≤ n*r ∧ n*r ≤ N+(J+m)*r := by
  filter_upwards [eventually_ge_atTop ((A+r+10)*r + (J+m)*r + 6)] with N hN
  let k := N/(m*r)+1
  let n := J+m*k
  have hp := Nat.mod_lt N (Nat.mul_pos hm (by omega : 0 < r))
  have he := Nat.mod_add_div N (m*r)
  have he' : n*r = (J+m)*r + m*r*(N/(m*r)) := by unfold n k; ring
  have hl : N ≤ n*r := by rw [he',Nat.add_mul];omega
  have hu : n*r ≤ N+(J+m)*r := by omega
  have h₀ : A+r+10 ≤ n := Nat.le_of_mul_le_mul_right (by omega : (A+r+10)*r ≤ n*r) (by omega)
  have h₂ : n*2 ≤ n*r := Nat.mul_le_mul_left n hr
  have hpow (d : ℕ) (hd : 4 ≤ d) : d^2 ≤ 2^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d hd ih => rw [pow_succ 2 d]; nlinarith
  refine ⟨n,k,rfl,by omega,by omega,by omega,le_trans ?_ (hpow n (by omega)),hl,hu⟩
  nlinarith

/-- The infimum of possible linear growth rates is zero. The additive
constants absorb rounding to blocks and the fixed number of carries. -/
theorem finite_sublinear (h : phases ≠ Set.univ) : Sublinear := by
  let rates := {b : ℝ | 0 ≤ b ∧ ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, load n ≤ B + b*n}
  have hb : BddBelow rates := ⟨0,fun _ hb => hb.1⟩
  have hne : rates.Nonempty := by
    refine ⟨log 2, log_nonneg (by norm_num),log 2, Eventually.of_forall fun n => ?_⟩
    have H : (prefixes n:ℝ) ≤ (2:ℝ)^(n+1) := by
      have hh := Nat.cast_le (α:=ℝ) |>.mpr (grid_bound (witnesses n) n)
      push_cast at hh
      unfold prefixes
      rw [pow_succ]
      linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)]
    have hh := log_le_log (Nat.cast_pos.mpr (prefixes_pos n)) H
    rw [log_pow] at hh
    push_cast at hh
    unfold load
    linarith
  let a := sInf rates
  have ha : a ≤ 0 := by
    by_contra! hap
    obtain ⟨J,D,hD,hh⟩ := holes h
    obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (4*log (2*(D+1))/a))
    obtain ⟨hm₀,hm₁⟩ := max_lt_iff.mp hm
    have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
    have hr : 2 ≤ 2^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm'
    obtain ⟨e,C,he,he',hc⟩ := contraction (m:=m) hh hD
    obtain ⟨b,⟨hb₀,B,hB⟩,hb'⟩ := exists_lt_of_csInf_lt hne (show a < a+e*a/4 by nlinarith)
    obtain ⟨A,hA⟩ := eventually_atTop.mp hB
    let c := (1-e)*b + e*(a/2)
    have hc₀ : 0 ≤ c := add_nonneg (mul_nonneg (by linarith) hb₀) (by positivity)
    have hc₁ : c < a := by
      unfold c
      nlinarith [mul_le_mul_of_nonneg_left (csInf_le hb (show b ∈ rates from ⟨hb₀,B,hB⟩) :
        a ≤ b) he.le]
    apply hc₁.not_ge
    apply csInf_le hb
    refine ⟨hc₀,C+(1-e)*2^m*B+c*((J:ℝ)+m)*2^m,?_⟩
    filter_upwards [align J m (2^m) A hm' hr] with N hN
    obtain ⟨n,k,hn,hn₀,h₁,h₂,h₃,h₄,h₅⟩ := hN
    apply (hc N n k hn h₁ h₂ h₃ h₄).trans
    have H : (n:ℝ)*2^m ≤ N+((J:ℝ)+m)*2^m := by exact_mod_cast h₅
    have hl : (m:ℝ)*k ≤ n := by exact_mod_cast (show m*k ≤ n by omega)
    have hcost : (k:ℝ)*(2*log (2*(D+1))) ≤ n*(a/2) := by
      linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hap).mp hm₁).le (Nat.cast_nonneg (α:=ℝ) k),
        mul_le_mul_of_nonneg_right hl hap.le]
    have hshort := mul_le_mul_of_nonneg_left (hA n hn₀) (show 0 ≤ (1-e)*2^m by
      exact mul_nonneg (by linarith) (by positivity))
    have haux := mul_le_mul_of_nonneg_left H hc₀
    unfold c at haux ⊢
    linarith [mul_le_mul_of_nonneg_left hcost (show 0 ≤ e*2^m by positivity)]
  intro t ht
  obtain ⟨b,⟨_,B,hB⟩,hb'⟩ := exists_lt_of_csInf_lt hne (ha.trans_lt (log_pos ht))
  have hp := sub_pos.mpr hb'
  filter_upwards [hB,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (B/(log t-b)))] with n hn hn'
  change (prefixes n:ℝ) ≤ t^n
  have ht' : 0 < t := by linarith
  rw [← log_le_log_iff (Nat.cast_pos.mpr (prefixes_pos n)) (by positivity),log_pow]
  unfold load at hn
  linarith [(div_le_iff₀ hp).mp hn']

end
end Knuth.Box

/- Knuth.Conclusion -/
/-! Quantitative prefix compression and Knuth's one-four conjecture. -/
namespace Knuth.Code
open Box Real Filter
noncomputable section

private theorem rate (hs : Sublinear) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, load n ≤ (n:ℝ)*ε := by
  filter_upwards [hs (exp ε) (one_lt_exp_iff.mpr he)] with n hn
  have hp := prefixes_pos n
  have h := log_le_log (by positivity : 0 < (prefixes n:ℝ)) hn
  rw [log_pow,log_exp] at h
  exact h

private theorem quantitative_aux (hs : Sublinear) (L : ℕ)
    (hL : 12 ≤ L) (hL' : 2*10000^64 ≤ L) : SmallPrefixes := by
  by_contra hbad
  obtain ⟨a,H,hH,g⟩ := guard_exists hs
  have hLp : 0 < L := by omega
  have hf : 0 < factor H := by
    unfold factor
    have : 0 < H := by omega
    positivity
  let δ : ℝ := 1/10000
  have hd : 0 < δ := by norm_num [δ]
  let η := δ/(2*L*factor H)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨D,h⟩ := tariff_exists hd (by norm_num [δ]) he
  let C := factor H * D
  have hp : 0 < D := h.pos
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rate hs (by positivity : 0 < δ/(2*L*C)))
  obtain ⟨m,hm,_,hb,hT,hl,hr⟩ := record hbad (max N (H*L)) (10000*log (overhead H))
  let w := m/L
  have hw : H ≤ w := (Nat.le_div_iff_mul_le hLp).mpr ((le_max_right _ _).trans hm)
  have hwpos : 0 < w := by omega
  have hwl : w*L ≤ m := Nat.div_mul_le_self m L
  have hw₁ : 12*w ≤ m := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hL).trans hwl
  have hw₂ : 2*w*10000^64 ≤ m := by
    rw [show 2*w*10000^64 = w*(2*10000^64) by ring]
    exact (Nat.mul_le_mul_left _ hL').trans hwl
  have hmw : (m:ℝ) ≤ 2*L*w := by
    have hu : m ≤ 2*L*w := by
      rw [mul_assoc]
      have hsum : m%L + L*w = m := Nat.mod_add_div m L
      have := Nat.mod_lt m hLp
      have := Nat.le_mul_of_pos_right L hwpos
      omega
    exact_mod_cast hu
  have h₁ : factor H * load m * D ≤ (w:ℝ)*δ := calc
    _ = load m * C := by unfold C; ring
    _ ≤ (2*L*w * (δ/(2*L*C))) * C := by
      apply mul_le_mul_of_nonneg_right _ hc.le
      exact (hN m ((le_max_left _ _).trans hm)).trans
        (mul_le_mul_of_nonneg_right hmw (by positivity))
    _ = _ := by field_simp
  have h₂ : (m:ℝ)*(factor H * load m)*η ≤ (w:ℝ)*δ*load m := calc
    _ ≤ (2*L*w)*(factor H * load m)*η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmw
        (mul_nonneg hf.le (load_nonneg _))) he.le
    _ = _ := by unfold η; field_simp
  obtain ⟨hu,hv⟩ := shorter (by omega : 12 ≤ m) hwpos hw₂ hr
  have hsh := shrink g hH hw hw₁ hb hl h h₁ h₂
  unfold δ at hsh
  linarith only [hsh,hu,hv,hT,hb]

/-- Subexponential counts for the finite factorial witnesses force
the quantitative prefix estimate, by compression at record depths. -/
theorem quantitative (hs : Sublinear) : SmallPrefixes :=
  quantitative_aux hs (2*10000^64) (by norm_num) le_rfl

end
end Knuth.Code

namespace Knuth

theorem phases_full : phases = Set.univ := by
  by_contra h
  have hs := Box.finite_sublinear h
  have nr := Box.no_ray_sublinear hs
  exact phase_contradiction Box.phases_infinite (Box.prefix_of_small (Code.quantitative hs)) nr

end Knuth

namespace OMA.S_oeis_a139003
open Relation OneFour

/-- All positive integers are reachable from 4 using Step alone. -/
theorem four_universal (n : ℕ) (hn : 0 < n) : ReflTransGen Step 4 n :=
  Knuth.universal_of_full Knuth.phases_full n hn

private theorem fact (m : ℕ) : ReflTransGen Step m m.factorial :=
  .single (.inl rfl)

/-- Take one factorial followed by k integer square roots. -/
private theorem block (m k n : ℕ)
    (h : n ^ (2 ^ k) ≤ m.factorial ∧ m.factorial < (n + 1) ^ (2 ^ k)) :
    ReflTransGen Step m n := by
  have he : root m.factorial k = n := by
    have lo : n ≤ root m.factorial k := le_root.mpr h.1
    have hi : ¬ n + 1 ≤ root m.factorial k := fun ht => h.2.not_ge (le_root.mp ht)
    omega
  rw [← he]
  clear h he
  induction k with
  | zero => exact fact m
  | succ k ih => exact ih.tail (.inr rfl)

private theorem small (a : ℕ) (lo : 3 ≤ a) (hi : a < 9) : ReflTransGen Step a 4 := by
  have h5 : ReflTransGen Step 5 4 :=
    (fact 5).trans ((block 120 7 35 (by decide)).trans (block 35 6 4 (by decide)))
  have h6 := (block 6 2 5 (by decide)).trans h5
  have h3 := (fact 3).trans h6
  have h8 := (block 8 3 3 (by decide)).trans h3
  have h7 := (block 7 2 8 (by decide)).trans h8
  interval_cases a
  · exact h3
  · exact .refl
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- Above 8 the integer square root decreases the input and stays at least 3. -/
theorem reaches_four (a : ℕ) (ha : 3 ≤ a) : ReflTransGen Step a 4 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a < 9
    · exact small a ha h
    have h3 : 3 ≤ a.sqrt := Nat.le_sqrt.mpr (by omega)
    exact .head (.inr rfl) (ih a.sqrt (Nat.sqrt_lt_self (by omega)) h3)

theorem universal_iff (a : ℕ) :
    (∀ n : ℕ, 0 < n → ReflTransGen Step a n) ↔ 3 ≤ a := by
  constructor
  · intro hall
    by_contra! h
    have closed : ∀ n : ℕ, ReflTransGen Step a n → n < 3 := by
      intro n hn
      induction hn with
      | refl => exact h
      | @tail x y _ hs ih =>
        rcases hs with rfl | rfl
        · interval_cases x <;> decide
        · exact lt_of_le_of_lt (Nat.sqrt_le_self x) ih
    exact (Nat.lt_irrefl 3) (closed 3 (hall 3 (by decide)))
  · intro ha n hn
    exact (reaches_four a ha).trans (four_universal n hn)

end OMA.S_oeis_a139003

theorem OMA.solution : type_of% @OMA.S_oeis_a139003.main := by
  exact (OMA.S_oeis_a139003.universal_iff 3).mpr le_rfl
