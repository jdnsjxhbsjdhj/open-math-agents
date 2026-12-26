import OMAReductions.R_oeis_a286297_R1_H2_R1
-- Reduction oeis-a286297.R1.H2.R1.H1.R1 of step oeis-a286297.R1.H2.R1.H1
-- Credit: @LRC07

/-!
# Positive columns for colour one, conditional on two discrepancy estimates

Write s = √2. The first-diagonal label of cell (n,c) is x = n+c. In
nonpositive columns write d = -c. The two new goals concern the zero in
column -d and the sorted list of x's for ones with d ≥ 0. Both goals are
open. Neither goal mentions missing columns or the ordering of d for ones.

* If column -d has no one before an arbitrary cutoff, translate all
  farther marks by the label of its zero. There is only one possible
  exceptional input. Within five steps there is a spare output, even
  for a finite cutoff. This is a finite form of the parent's collision
  argument. A weighted count then gives a uniform lower bound on the
  sum over ANY m of these marks, with a gain k m at cost O(2^k).
* For all prefixes of length n ≤ N, order their holes by rank j.
  Set k = floor(log₄ N). A hole with m overtakers forces a cost of
  order m (k+j+1)^2 in squared discrepancy on the LAST m indices,
  up to an additive O(N). The reciprocal weights sum to O(1/k).
  If E denotes the squared discrepancy summed to N, all the windows
  have length O((E+N)/k²). Summing over n ≤ N bounds the cumulative
  excess of the distances over 0,...,n-1 by O(E²/k³+N²/k) = o(N²).
* If a positive column c were missed, the parent's tail identity for
  the two shifted outputs would give an integer boundary term. Split
  at c. One side forces positive logarithmic drift by the same weighted
  count. The other forces negative logarithmic drift in the average
  centered sums. Here we split each prefix into two shorter ones and
  sum over prefixes. Summation by parts controls the rounding errors
  in the split, and the distance estimate controls the rest. Either
  drift contradicts the second goal.

Related public discussion on oeis-a286297 includes the finite overtake
estimate in note #2896684 (BeiningWu), the rank criteria in #2809114
and #2809278 (qtyan0721), and the joint inversion accounting in #3140793
and #3140795 (vavo). The argument here uses the imported parent and
proves its finite estimates below, including for uncompleted overtakes.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

/- A uniform finite version of the crowded case in the parent reduction.
We apply it even when a column has only been passed over for a finite time. -/

lemma sharpen_linear (B : ℝ) (k : ℕ) :
    ∀ F : ℕ → ℝ, F 0 = 0 →
      (∀ n : ℕ, F n ≤ (n:ℝ)^2+n) →
      (∀ n : ℕ, ∃ p q : ℕ, p+q=n ∧ F n ≤ F p+F q-n+B) →
      ∀ n : ℕ, F n ≤ (B+1-k)*n+B*(2^k-1) := by
  induction k with
  | zero =>
    intro F h0 hf ht n
    simp only [Nat.cast_zero, sub_zero, add_zero, pow_zero, sub_self, mul_zero]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n:ℝ) ≤ B
      · nlinarith [hf n, Nat.cast_nonneg (α:=ℝ) n]
      obtain ⟨p,q,hpq,h⟩ := ht n
      have hp : p<n := by
        by_contra! he
        rw [show p=n by omega, show q=0 by omega, h0] at h
        linarith
      have hq : q<n := by
        by_contra! he
        rw [show p=0 by omega, show q=n by omega, h0] at h
        linarith
      have he : (p:ℝ)+q=n := by exact_mod_cast hpq
      linarith [ih p hp, ih q hq, congrArg (fun t => (B+1)*t) he]
  | succ k ih =>
    intro F h0 hf ht n
    obtain ⟨p,q,hpq,h⟩ := ht n
    specialize ih F h0 hf ht
    subst n
    push_cast at *
    rw [pow_succ]
    linarith [ih p,ih q]

lemma hinge_cost (C : ℕ) (L : ℝ) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ P : ℕ → ℕ, P 0 = 0 →
      (∀ n, P n ≤ n*n+n) →
      (∀ a d : ℕ, P (a+2*d) + (a+2*d) ≤ P (2*d) + P a + a*a + 2*d*d + C) →
      ∀ m : ℕ, ∀ A : ℝ, (∀ n : ℕ, 2*(m:ℝ)*n ≤ (P n:ℝ)+A) →
      Real.sqrt 2*m^2+(L+k)*m ≤ A+D*2^k := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  let B := (C:ℝ)+16
  obtain ⟨j,hj⟩ := exists_nat_gt (B+1+L)
  have hb : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B*2^j+2, by positivity, ?_⟩
  intro k P h0 hp hr m A ha
  have h := sharpen_linear B (j+k)
  let F (n : ℕ) := (P n:ℝ)-s/2*n^2
  have hF : ∀ n : ℕ, F n ≤ (B+1-((j+k:ℕ):ℝ))*n+B*(2^(j+k)-1) := by
    refine h F (by simp [F,h0]) ?_ ?_
    · intro n
      have hn : (P n:ℝ) ≤ (n:ℝ)*n+n := by exact_mod_cast hp n
      dsimp [F]
      nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sq_nonneg (n:ℝ))]
    intro n
    obtain ⟨a,d,h₀,h₁,h₂,_,_⟩ := rounding_Y n
    refine ⟨2*d,a, by omega, ?_⟩
    subst n
    have hi : (P (a+2*d):ℝ)+((a:ℝ)+2*d) ≤
        P (2*d)+(P a:ℝ)+(a:ℝ)*a+2*d*d+C := by exact_mod_cast hr a d
    change 0 ≤ (a:ℝ)-s*d at h₁
    change (a:ℝ)-s*d ≤ 4 at h₂
    have hs' : ((a:ℝ)-s*d)^2 ≤ 16 := by nlinarith
    have hq : s/2*(2*(d:ℝ))^2+s/2*a^2+(a:ℝ)^2+2*d^2 ≤
        s/2*((a:ℝ)+2*d)^2+16 := by
      linear_combination hs' - (d:ℝ)^2 * hs
    dsimp [F,B]
    push_cast
    linarith
  let n := ⌊s*m⌋₊
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hn : (n:ℝ) ≤ s*m := Nat.floor_le (by nlinarith)
  have hn' : s*m < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := Nat.le_floor (by nlinarith)
  have hnm : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hq : ((n:ℝ)-s*m)^2 ≤ 1 := by nlinarith
  have hq' : s*m^2+s/2*n^2 ≤ 2*(m:ℝ)*n+2 := by
    have hx : s/2*((n:ℝ)-s*m)^2 ≤ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hq)]
    linear_combination hx + ((n:ℝ)*m-s/2*m^2)*hs
  have hh := hF n
  dsimp [F] at hh
  rw [Nat.cast_add,pow_add] at hh
  change s*m^2+(L+k)*m ≤ A+(B*2^j+2)*2^k
  have hk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  linarith [ha n,mul_le_mul_of_nonneg_left hnm (show 0≤L+k by positivity),
    mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg (α:=ℝ) n)]

/-- If the total weighted cost of the inputs fits inside the two shifted
lists up to constant error, the mean excess of the input labels is arbitrarily
large. The constant is uniform over all lists with the same budget. -/
lemma expensive_subset (B : ℕ) (E : Finset ℕ) (he : 0 ∉ E)
    (L : ℝ) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ (U : ℕ → Prop) (f : ℕ → ℕ),
      (∀ i, U i → 0 < f i ∧ f i ∉ E) → Set.InjOn f {i | U i} →
      (∀ t, (∑ i ∈ (range t).filter U, (t-i)) ≤
        (∑ i ∈ (range t).filter U, (t-(i+f i)))+
        (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+E.card*t+B) →
      ∀ S : Finset ℕ, (∀ i ∈ S, U i) →
        Real.sqrt 2*S.card^2+(L+k)*S.card ≤ 2*(∑ i ∈ S, (i:ℝ))+D*2^k := by
  let C := 2*B+6*(∑ i ∈ E, i)
  obtain ⟨D,hd,h⟩ := hinge_cost C L hl
  refine ⟨D,hd,?_⟩
  intro k U f hp fi hw S hS
  let A (n : ℕ) := (range n).filter U
  let P (n : ℕ) := 2*(∑ i ∈ A n, (n-i))
  have ha : ∀ n i, i ∈ A n ↔ i<n ∧ i ∈ A (i+1) := by simp [A]
  have sub (n : ℕ) : ↑(A n) ⊆ {i | U i} := fun _ hi => (mem_filter.mp hi).2
  have cut := left_weight_Y A ha E he f (fun n i hi => hp i (sub n hi))
      (fun n => fi.mono (sub n))
  refine h k P (by simp [P,A]) (fun n => weight_cap_Y (A n) n) ?_ S.card _ ?_
  · intro a d
    have hc := cut (2*d) a 1
    simp only [one_mul, show 2*d+a=a+2*d by omega] at hc
    have hv := cut a d 2
    have hh := hw (a+2*d)
    change (∑ i ∈ A (a+2*d), (a+2*d-i)) ≤
      (∑ i ∈ A (a+2*d), (a+2*d-(i+f i)))+
      (∑ i ∈ A (a+2*d), (a+2*d-(i+2*f i)))+E.card*(a+2*d)+B at hh
    dsimp [P,C]
    rw [Nat.mul_add] at hh
    nlinarith
  intro n
  have hs : (∑ i ∈ S, (n-i)) ≤ ∑ i ∈ A n, (n-i) := by
    have hs' : S.filter (· < n) ⊆ A n := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr h₂,hS i h₁⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (f:=fun i => n-i) hs')
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩))
  have hn : (∑ _i ∈ S, n) ≤ ∑ i ∈ S, (n-i+i) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hn
  have hi : 2*S.card*n ≤ P n+2*(∑ i ∈ S, i) := by
    dsimp [P]
    rw [Nat.mul_assoc]
    omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hi
  push_cast at hc
  exact hc

/- A skipped nonpositive column. The argument below uses only the actual
greedy rule and the ordering of zeros already established in the parent. -/

lemma label_cell (s d : ℕ) :
    V (s+d) (-(d:ℤ)) = a ((s+d)*(s+d)+s) := by
  unfold V
  have e : ((s:ℤ)+d)^2+((s:ℤ)+d)+-(d:ℤ) =
      (((s+d)*(s+d)+s:ℕ):ℤ) := by push_cast; ring
  push_cast
  rw [e,Int.toNat_natCast]

lemma starts_at_zero (d : ℕ) : ∃ z : ℕ,
    V (z+d) (-(d:ℤ)) = 0 ∧
    (∀ x, x ≠ z → 1 ≤ a ((x+d)*(x+d)+x)) ∧
    (∀ s k, s < z+k → 1 ≤ a ((s+(d+k))*(s+(d+k))+s)) := by
  obtain ⟨z,hz,hl⟩ := zero_delay_Y d
  refine ⟨z,?_,hz,hl⟩
  obtain ⟨n,hn,h⟩ := all_zero_columns_Q (-(d:ℤ))
  rw [abs_le] at hn
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ n)
  subst n
  by_cases he : x=z
  · rwa [he] at h
  rw [label_cell] at h
  have := hz x he
  omega

lemma earlier_or_zero (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (d T z : ℕ) (miss : ∀ x, x<T → r x≠x+d)
    (hz : ∀ x, x≠z → 1 ≤ a ((x+d)*(x+d)+x))
    (x : ℕ) (hx : x<T) (hd : x+d<r x) (hne : x≠z) :
    ∃ i, i<x ∧ i+d<r i ∧ (r i=x+d ∨ 2*r i=x+2*d+i) := by
  obtain ⟨i,hi,h⟩ := earlier_Y r hr (x+d) x (by omega) hd (hz x hne)
  have hil : i<x := by omega
  have := miss i (by omega)
  exact ⟨i,hil,by omega,by omega⟩

lemma start_le (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (d T z : ℕ) (miss : ∀ x, x<T → r x≠x+d)
    (hz : ∀ x, x≠z → 1 ≤ a ((x+d)*(x+d)+x))
    (x : ℕ) (hx : x<T) (hd : x+d<r x) : z ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_contra! h
    obtain ⟨i,hi,h',_⟩ := earlier_or_zero r hr d T z miss hz x hx hd h.ne
    have := ih i hi (by omega) h'
    omega

set_option maxHeartbeats 800000 in
/-- As long as column -d has no one, translate the overtaking labels by
the label z of its zero. Either one of 0,1,2 is absent, or their distances are
1,2,3. In that case two projected labels coincide at 5. In either case we
can cancel the exceptional input at the origin at cost at most 5. -/
lemma short_loss (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (d T z : ℕ) (miss : ∀ x, x<T → r x≠x+d)
    (hz : ∀ x, x≠z → 1 ≤ a ((x+d)*(x+d)+x))
    (hl : ∀ s k, s < z+k → 1 ≤ a ((s+(d+k))*(s+(d+k))+s))
    (U : ℕ → Prop) (hu : ∀ i, U i ↔ z+i<T ∧ z+i+d<r (z+i))
    (f : ℕ → ℕ) (hf : ∀ i, U i → r (z+i)=z+i+d+f i) :
    ∃ w ≤ 5, ∀ t,
      (if U t then (1:ℕ) else 0)+(if t=w then 1 else 0) ≤
      (if ∃ i, U i ∧ i+f i=t then 1 else 0)+
      (if ∃ i, U i ∧ i+2*f i=t then 1 else 0)+(if t=0 then 1 else 0) := by
  have cover (t : ℕ) : (if U t then (1:ℕ) else 0) ≤
      (if ∃ i, U i ∧ i+f i=t then 1 else 0)+
      (if ∃ i, U i ∧ i+2*f i=t then 1 else 0)+(if t=0 then 1 else 0) := by
    by_cases h : U t
    · by_cases ht : t=0
      · rw [if_pos ht]
        split <;> omega
      obtain ⟨h₁,h₂⟩ := (hu t).mp h
      obtain ⟨i,hi,hi',he⟩ := earlier_or_zero r hr d T z miss hz (z+t) h₁ h₂ (by omega)
      have hi₀ := start_le r hr d T z miss hz i (by omega) hi'
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi₀
      subst i
      have uj : U j := (hu j).mpr ⟨by omega,hi'⟩
      have := hf j uj
      rw [if_pos h]
      rcases he with he|he
      · rw [if_pos (show ∃ i, U i ∧ i+f i=t from ⟨j,uj,by omega⟩)]
        omega
      rw [if_pos (show ∃ i, U i ∧ i+2*f i=t from ⟨j,uj,by omega⟩)]
      omega
    rw [if_neg h]
    omega
  have before (x : ℕ) (hx : x<z) (ht : x<T) : r x ≤ x+d := by
    by_contra! h
    have := start_le r hr d T z miss hz x ht h
    omega
  have extra : ∃ w ≤ 5,
      (if U w then (1:ℕ) else 0)+1 ≤
      (if ∃ i, U i ∧ i+f i=w then 1 else 0)+
      (if ∃ i, U i ∧ i+2*f i=w then 1 else 0)+(if w=0 then 1 else 0) := by
    by_cases h₀ : U 0
    swap
    · refine ⟨0,by omega,?_⟩
      rw [if_neg h₀,if_pos rfl]
      omega
    obtain ⟨t₀,r₀⟩ := (hu _).mp h₀
    simp only [add_zero] at t₀ r₀
    have a₀ := candidate_Y r hr z d 1 (hl _ _ (by omega))
      (fun i hi => by have := before i hi (by omega); omega)
    have f₀ := hf 0 h₀
    simp only [add_zero] at f₀
    by_cases h₁ : U 1
    swap
    · refine ⟨1,by omega,?_⟩
      rw [if_neg h₁,if_pos (show ∃ i, U i ∧ i+f i=1 from ⟨0,h₀,by omega⟩)]
      omega
    obtain ⟨_,r₁⟩ := (hu _).mp h₁
    have a₁ := candidate_Y r hr (z+1) d 2 (hl _ _ (by omega)) (by
      intro i hi
      rcases lt_or_ge i z with h|h
      · have := before i h (by omega)
        omega
      rw [show i=z by omega]
      omega)
    have n₁ : z+1+r z ≠ z+r (z+1) :=
      fun h => (show z+1 ≠ z by omega) (projection_inj_Y r hr _ _ (Or.inl h))
    have f₁ := hf 1 h₁
    by_cases h₂ : U 2
    swap
    · refine ⟨2,by omega,?_⟩
      rw [if_neg h₂,if_pos (show ∃ i, U i ∧ i+2*f i=2 from ⟨0,h₀,by omega⟩)]
      omega
    obtain ⟨_,r₂⟩ := (hu _).mp h₂
    have a₂ := candidate_Y r hr (z+2) d 3 (hl _ _ (by omega)) (by
      intro i hi
      rcases lt_or_ge i z with h|h
      · have := before i h (by omega)
        omega
      rcases (show i=z ∨ i=z+1 by omega) with h|h <;> rw [h] <;> omega)
    have n₂ : z+2+r z ≠ z+r (z+2) :=
      fun h => (show z+2 ≠ z by omega) (projection_inj_Y r hr _ _ (Or.inl h))
    have n₃ : z+2+r (z+1) ≠ z+1+r (z+2) :=
      fun h => (show z+2 ≠ z+1 by omega) (projection_inj_Y r hr _ _ (Or.inl h))
    have f₂ := hf 2 h₂
    refine ⟨5,le_rfl,?_⟩
    rw [if_pos (show ∃ i, U i ∧ i+f i=5 from ⟨2,h₂,by omega⟩),
      if_pos (show ∃ i, U i ∧ i+2*f i=5 from ⟨1,h₁,by omega⟩)]
    split <;> omega
  obtain ⟨w,hw,he⟩ := extra
  refine ⟨w,hw,fun t => ?_⟩
  by_cases h : t=w
  · subst t
    rwa [if_pos rfl]
  rw [if_neg h,add_zero]
  exact cover t

/-- The deficit of the first-diagonal label of the zero in column -j
from √2 j is at most (log₄ j)/4 + O(1). No upper bound is required. -/
def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j s : ℕ,
  V (s+j) (-(j:ℤ)) = 0 → Real.sqrt 2*j ≤ (s:ℝ)+C+(Nat.log 4 j:ℝ)/4

/-- In increasing order of first-diagonal labels of ones in nonpositive
columns, the mean square deviation from √2 i is o((log n)^(3/2)). This does
not prescribe the order in which the columns themselves occur. -/
def H2 : Prop := ∃ x : ℕ → ℕ, StrictMono x ∧
  (∀ s, (∃ i, x i=s) ↔ ∃ j : ℕ, V (s+j) (-(j:ℤ)) = 1) ∧
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
    (∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2)^2 ≤ (K+ε*(Nat.log 4 n:ℝ)^3)*n^2

lemma translated_budget (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (d T z : ℕ) (miss : ∀ x, x<T → r x≠x+d)
    (hz : ∀ x, x≠z → 1 ≤ a ((x+d)*(x+d)+x))
    (hl : ∀ s k, s < z+k → 1 ≤ a ((s+(d+k))*(s+(d+k))+s))
    (U : ℕ → Prop) (hu : ∀ i, U i ↔ z+i<T ∧ z+i+d<r (z+i))
    (f : ℕ → ℕ) (hf : ∀ i, U i → r (z+i)=z+i+d+f i) :
    ∀ t, (∑ i ∈ (range t).filter U, (t-i)) ≤
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+5 := by
  obtain ⟨w,hw,h⟩ := short_loss r hr d T z miss hz hl U hu f hf
  have ci : Set.InjOn (fun i => i+f i) {i | U i} := by
    intro i hi j hj he
    have h₁ := hf i hi
    have h₂ := hf j hj
    dsimp at he
    have := row_inj_Y r hr (show r (z+i)=r (z+j) by omega)
    omega
  have vi : Set.InjOn (fun i => i+2*f i) {i | U i} := by
    intro i hi j hj he
    have h₁ := hf i hi
    have h₂ := hf j hj
    dsimp at he
    have := projection_inj_Y r hr (z+i) (z+j) (Or.inr (by omega))
    omega
  intro t
  have b := charge_Y U f ∅ {0} {w} ci vi (by simpa only [mem_singleton] using h)
    (by simp) t
  simp only [card_empty, zero_mul, add_zero, sum_singleton] at b
  omega

/-- The cost applies to an arbitrary subset of the overtakers. Its
constant does not depend on the cutoff T or on the skipped column. -/
lemma passing_cost (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x : ℕ → ℕ) (xi : Function.Injective x) (L : ℝ) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k d T : ℕ, (∀ s, s<T → r s≠s+d) →
      ∃ z : ℕ, V (z+d) (-(d:ℤ)) = 0 ∧
      ∀ I : Finset ℕ, (∀ i ∈ I, x i<T ∧ x i+d<r (x i)) →
        Real.sqrt 2*I.card^2+(2*(z:ℝ)+L+k)*I.card ≤
          2*(∑ i ∈ I, (x i:ℝ))+D*2^k := by
  obtain ⟨D,hD,hd⟩ := expensive_subset 5 ∅ (notMem_empty _) L hl
  refine ⟨D,hD,?_⟩
  intro k d T miss
  obtain ⟨z,hz₀,hz,hz'⟩ := starts_at_zero d
  refine ⟨z,hz₀,?_⟩
  intro I hi
  let U (i : ℕ) := z+i<T ∧ z+i+d<r (z+i)
  let f (i : ℕ) := r (z+i)-(z+i+d)
  have hf (i : ℕ) (h : U i) : r (z+i) = z+i+d+f i := by
    dsimp [U] at h
    dsimp [f]
    omega
  have hp (i : ℕ) (h : U i) : 0 < f i ∧ f i ∉ (∅:Finset ℕ) := by
    dsimp [U] at h
    exact ⟨Nat.sub_pos_of_lt h.2, notMem_empty _⟩
  have fi : Set.InjOn f {i | U i} := by
    intro i hi j hj h
    have h₁ := hf i hi
    have h₂ := hf j hj
    have := projection_inj_Y r hr (z+i) (z+j) (Or.inl (by omega))
    omega
  have budget := translated_budget r hr d T z miss hz hz' U (fun _ => Iff.rfl) f hf
  let g (i : ℕ) := x i-z
  have ge (i : ℕ) (h : i ∈ I) : z+g i=x i := by
    obtain ⟨ht,h'⟩ := hi i h
    exact Nat.add_sub_of_le (start_le r hr d T z miss hz _ ht h')
  have gi : Set.InjOn g ↑I := by
    intro i hi j hj he
    exact xi (by rw [← ge i hi,← ge j hj,he])
  have sub (u : ℕ) (hu : u ∈ I.image g) : U u := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp hu
    dsimp [U]
    rw [ge i h]
    exact hi i h
  have hcost := hd k U f hp fi (by simpa using budget) (I.image g) sub
  rw [card_image_iff.mpr gi,sum_image gi] at hcost
  have hsum : (∑ i ∈ I, (x i:ℝ)) = (I.card:ℝ)*z+∑ i ∈ I, (g i:ℝ) := by
    have h := sum_congr (s₁:=I) (s₂:=I) (f:=fun i => (x i:ℝ))
      (g:=fun i => (z:ℝ)+g i) rfl (fun i hi => by exact_mod_cast (ge i hi).symm)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using h
  linarith

/- Finite ranks. For each missing distance d, let j count the smaller
missing distances and let m count the entries strictly farther than d.
Then n+j=d+m, and the sum of m over the missing distances equals the
excess over the least possible sum of distances. -/

lemma ranked_set (D : Finset ℕ) (j : ℕ → ℕ)
    (hj : ∀ d, j d=(D.filter (· < d)).card) :
    Set.InjOn j ↑D ∧ D.image j=range D.card := by
  have inc (u v : ℕ) (hu : u ∈ D) (h : u<v) : j u < j v := by
    rw [hj,hj]
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨hi,h'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,h'.trans h⟩
    intro h'
    have := (mem_filter.mp (h' (mem_filter.mpr ⟨hu,h⟩))).2
    omega
  have inj : Set.InjOn j ↑D := by
    intro u hu v hv h
    rcases lt_trichotomy u v with he|he|he
    · exact (ne_of_lt (inc _ _ hu he) h).elim
    · exact he
    exact (ne_of_gt (inc _ _ hv he) h).elim
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    rw [mem_range,hj]
    apply card_lt_card
    exact ⟨filter_subset _ _,fun h => (lt_irrefl u) (mem_filter.mp (h hu)).2⟩
  rw [card_range, card_image_iff.mpr inj]

lemma gaps_in_prefix (d : ℕ → ℕ) (di : Function.Injective d) (n : ℕ) :
    ∃ (D : Finset ℕ) (j : ℕ → ℕ),
      Set.InjOn j ↑D ∧ D.image j=range D.card ∧
      (∀ t ∈ D, (∀ i<n, d i ≠ t) ∧
         n+j t=t+((range n).filter (fun i => t<d i)).card) ∧
      (∑ i ∈ range n, d i) = (∑ i ∈ range n, i)+
        ∑ t ∈ D, ((range n).filter (fun i => t<d i)).card := by
  let S := (range n).image d
  let W := S.sup id+1
  let D := range W \ S
  let j (t : ℕ) := (D.filter (· < t)).card
  let m (t : ℕ) := ((range n).filter (fun i => t<d i)).card
  have hs : S ⊆ range W := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have cs : S.card = n := by simp [S,card_image_of_injective _ di]
  have hw : W=D.card+n := by
    have hl := card_le_card hs
    rw [card_range,cs] at hl
    dsimp [D]
    rw [card_sdiff_of_subset hs, card_range, cs]
    omega
  have hd (t : ℕ) (ht : t ∈ D) : (∀ i<n, d i ≠ t) ∧ n+j t=t+m t := by
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht
    have hne (i : ℕ) (hi : i<n) : d i ≠ t :=
      fun he => hn (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
    refine ⟨hne,?_⟩
    have he : D.filter (· < t) = range t \ S := by
      ext k
      have := mem_range.mp ht'
      simp only [D,mem_filter,mem_sdiff,mem_range]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans this,h.2⟩,h.1⟩⟩
    have hI : S ∩ range t = ((range n).filter (fun i => ¬t<d i)).image d := by
      ext k
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := mem_inter.mp h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,not_lt.mpr (mem_range.mp h₂).le⟩,rfl⟩
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i,h₁,rfl⟩,
        mem_range.mpr (by have := hne _ (mem_range.mp h₁); omega)⟩
    have h₁ := card_sdiff_add_card_inter (range t) S
    rw [inter_comm,hI,card_image_of_injective _ di,card_range,← he] at h₁
    have h₂ := card_filter_add_card_filter_not (s:=range n) (fun i => t<d i)
    rw [card_range] at h₂
    dsimp [m,j]
    omega
  obtain ⟨ji,jm⟩ := ranked_set D j (fun _ => rfl)
  refine ⟨D,j,ji,jm,hd,?_⟩
  have e := sum_congr (s₁:=D) (s₂:=D) (f:=fun t => n+j t)
    (g:=fun t => t+m t) rfl (fun t ht => (hd t ht).2)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← sum_image (f:=fun k => k) ji,jm] at e
  have hsum := sum_sdiff hs (f:=fun i => i)
  change (∑ t ∈ D, t)+(∑ t ∈ (range n).image d, t) = _ at hsum
  rw [sum_image di.injOn] at hsum
  have hW := twice_tri_Q W
  rw [hw] at hW
  rw [hw] at hsum
  change (∑ i ∈ range n, d i) = (∑ i ∈ range n, i)+∑ t ∈ D, m t
  nlinarith [twice_tri_Q n, twice_tri_Q D.card]

lemma upper_indices (n : ℕ) (I : Finset ℕ) (hi : I ⊆ range n) :
    2*(∑ i ∈ I, (i:ℝ))+(I.card:ℝ)^2 ≤ 2*(n:ℝ)*I.card := by
  let m := (range n \ I).card
  have hc : n=m+I.card := by
    have h := card_le_card hi
    rw [card_range] at h
    dsimp [m]
    rw [card_sdiff_of_subset hi,card_range]
    omega
  have hs := sum_sdiff hi (f:=fun i => i)
  have hm := set_low_Q (range n \ I) m rfl
  have ht := twice_tri_Q n
  have he : n*n = (m+I.card)*(m+I.card) := by rw [← hc]
  have h : 2*(∑ i ∈ I, i)+I.card^2 ≤ 2*n*I.card := by
    nlinarith [twice_tri_Q m]
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  exact h'

lemma sum_tail_weights (D : Finset ℕ) (j m : ℕ → ℕ)
    (ji : Set.InjOn j ↑D) (jm : D.image j=range D.card)
    (L B : ℝ) (hl : 0<L) (hb : 0≤B)
    (hh : ∀ t ∈ D, (m t:ℝ)*(L+j t+1)^2 ≤ B) :
    L * (∑ t ∈ D, (m t:ℝ)) ≤ B := by
  let g (k : ℕ) := B/(L+k)
  have h (t : ℕ) (ht : t ∈ D) : (m t:ℝ) ≤ g (j t) - g (j t+1) := by
    have h' : (m t:ℝ)*(L+j t)*(L+j t+1) ≤ B := by
      have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m t))
        (show 0≤L+j t+1 by positivity)
      nlinarith [hh t ht]
    dsimp [g]
    push_cast
    rw [← add_assoc]
    have h₁ : 0 < L+j t := by positivity
    have h₂ : 0 < L+j t+1 := by positivity
    field_simp
    linarith
  have hs := sum_le_sum h
  have he : (∑ t ∈ D, (g (j t)-g (j t+1))) = g 0 - g D.card := by
    have h₁ := sum_image (f:=fun i => g i-g (i+1)) ji
    rw [jm] at h₁
    rw [← h₁]
    exact sum_range_sub' g D.card
  rw [he] at hs
  have hn : 0 ≤ g D.card := by dsimp [g]; positivity
  have hi : (∑ t ∈ D, (m t:ℝ)) ≤ B/L := by
    have h₀ : g 0 = B/L := by simp [g]
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp hi

/-- Passing the j-th gap costs an extra multiple of j per overtaker.
A single quadratic budget covers all gaps using the summable weights
1/(L+j+1)^2. -/
lemma weighted_hole (x : ℕ → ℕ) (K D L : ℝ)
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (n d j : ℕ) (I : Finset ℕ) (hi : I ⊆ range n)
    (eq : n+j=d+I.card)
    (budget : (∑ i ∈ I, ((x i:ℝ)-Real.sqrt 2*i)^2) ≤ K)
    (cost : Real.sqrt 2*I.card^2+(2*Real.sqrt 2*d+(L+1))*I.card ≤
      2*(∑ i ∈ I, (x i:ℝ))+D) :
    (I.card:ℝ)*(L+j+1)^2 ≤ 8*K+4*D^2 := by
  by_cases empty : I.card=0
  · rw [empty, Nat.cast_zero, zero_mul]
    positivity
  let s := Real.sqrt 2
  let b := L+j+1
  let e (i : ℕ) := (x i:ℝ)-s*i
  have hs : 7/5 < s := sqrt_bounds_Q.1
  have hm : (1:ℝ) ≤ I.card := by exact_mod_cast Nat.pos_of_ne_zero empty
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he : (n:ℝ)+j=(d:ℝ)+I.card := by exact_mod_cast eq
  have low : b*I.card ≤ 2*(∑ i ∈ I, e i)+D := by
    dsimp [b,e]
    rw [sum_sub_distrib,← mul_sum]
    have hu := mul_le_mul_of_nonneg_left (upper_indices n I hi)
      (show 0 ≤ s by linarith)
    have hj : (j:ℝ)*I.card ≤ 2*s*j*I.card := by
      have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
        (Nat.cast_nonneg (α:=ℝ) I.card)
      linarith [mul_le_mul_of_nonneg_right hs.le h]
    change s*I.card^2+(2*s*d+(L+1))*I.card ≤ _ at cost
    linarith [congrArg (fun t => 2*s*t*I.card) he]
  have he₂ : (∑ i ∈ I, e i^2) ≤ K := budget
  have point : (∑ i ∈ I, 2*b*e i) ≤
      ∑ i ∈ I, (b^2/2+2*e i^2) :=
    sum_le_sum (fun i _ => by nlinarith [sq_nonneg (b-2*e i)])
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at point
  have hd : b*D ≤ (I.card:ℝ)*b^2/4+D^2 := by
    nlinarith [sq_nonneg (b-2*D), mul_le_mul_of_nonneg_right hm (sq_nonneg b)]
  change (I.card:ℝ)*b^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left low hb]

/-- A new record distance can exceed the previous record by at most two.
Of the first two test cells beyond the record, at most one can be zero. -/
lemma record_bound (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (i : ℕ) : d i < 2*(i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have pre (s : ℕ) (hs : s<x i) : r s < s+2*i := by
      by_cases hi : s ≤ r s
      · obtain ⟨j,rfl⟩ := listed s hi
        have hj := hx.lt_iff_lt.mp hs
        have := ih j hj
        rw [hd]
        omega
      omega
    have hv := hd i
    by_cases h : 1 ≤ a ((x i+(2*i+0))*(x i+(2*i+0))+x i)
    · have := candidate_Y r hr (x i) (2*i) 0 h (fun s hs => by simpa using pre s hs)
      omega
    have h' : 1 ≤ a ((x i+(2*i+1))*(x i+(2*i+1))+x i) := by
      by_contra! hc
      have he : a ((x i+(2*i+0))*(x i+(2*i+0))+x i) =
          a ((x i+(2*i+1))*(x i+(2*i+1))+x i) := by omega
      have := actual_left_injective (by omega : x i ≤ 2*(x i+(2*i+0)))
        (by omega : x i ≤ 2*(x i+(2*i+1))) he
      omega
    have := candidate_Y r hr (x i) (2*i) 1 h'
      (fun s hs => by have := pre s hs; omega)
    omega

lemma log_of_gap {d n : ℕ} (h : d < 2*n) :
    Nat.log 4 d ≤ Nat.log 4 n+1 := by
  by_cases hd : d=0
  · simp [hd]
  have h₁ := Nat.lt_pow_succ_log_self (by norm_num : 1<4) n
  have h₂ : d < 4^(Nat.log 4 n+2) := by
    rw [show Nat.log 4 n+2 = (Nat.log 4 n).succ+1 by omega,pow_succ]
    omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hd h₂)

lemma last_sum (x : ℕ → ℕ) (hx : StrictMono x) (n : ℕ) (I : Finset ℕ)
    (hI : I ⊆ range n) : (∑ i ∈ I, (x i:ℝ)) ≤
    ∑ i ∈ Ico (n-I.card) n, (x i:ℝ) := by
  let b := n-I.card
  let f (i : ℕ) := x i-x b
  have hb : b≤n := Nat.sub_le _ _
  have hc : (Ico b n).card=I.card := by
    have := card_le_card hI
    rw [card_range] at this
    rw [Nat.card_Ico]
    dsimp [b]
    omega
  have hl : (∑ i ∈ I, x i) ≤ ∑ i ∈ I, (x b+f i) :=
    sum_le_sum (fun i _ => by dsimp [f]; omega)
  have hn : (∑ i ∈ Ico b n, x i) = ∑ i ∈ Ico b n, (x b+f i) := by
    apply sum_congr rfl
    intro i hi
    exact (Nat.add_sub_of_le (hx.monotone (mem_Ico.mp hi).1)).symm
  have hs : (∑ i ∈ range n, f i) = ∑ i ∈ Ico b n, f i := by
    rw [← sum_range_add_sum_Ico f hb]
    have hz : (∑ i ∈ range b, f i)=0 := sum_eq_zero (fun i hi =>
      Nat.sub_eq_zero_of_le (hx (mem_range.mp hi)).le)
    rw [hz,zero_add]
  have h := sum_le_sum_of_subset (f:=f) hI
  rw [hs] at h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hl
  rw [sum_add_distrib,sum_const,smul_eq_mul,hc] at hn
  have hu : (∑ i ∈ I, x i) ≤ ∑ i ∈ Ico b n, x i := by omega
  exact_mod_cast hu

/- Use the last m indices to charge a hole with m overtakers.
This localizes the rank excess in a window whose length is determined by
the energy up to N and the squared logarithmic gain from passing_cost. -/

lemma energy_monotone (x : ℕ → ℕ) (E : ℕ → ℝ)
    (hE : ∀ n, E n=∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2) :
    Monotone E ∧ ∀ n, 0 ≤ E n := by
  constructor
  · intro m n h
    rw [hE,hE]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => sq_nonneg _)
  intro n
  rw [hE]
  positivity

lemma window_length (L B D : ℝ) (hl : 0<L)
    (n : ℕ) (E : ℕ → ℝ) (he : Monotone E) (h₀ : ∀ i, 0 ≤ E i) (hn : E n≤B)
    (m j : ℕ)
    (h : (m:ℝ)*(L+j+1)^2 ≤ 8*(E n-E (n-m))+4*D) :
    (m:ℝ)*(L+j+1)^2 ≤ 8*(E n-E (n-⌊(8*B+4*D)/L^2⌋₊))+4*D := by
  have hv : (m:ℝ)*L^2 ≤ 8*B+4*D := by
    have h₁ : L^2 ≤ (L+j+1)^2 := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) j, mul_nonneg hl.le (Nat.cast_nonneg (α:=ℝ) j)]
    linarith only [h,hn,h₀ (n-m),mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]
  have hm := Nat.le_floor ((le_div_iff₀ (show 0 < L^2 by positivity)).mpr hv)
  linarith only [h,he (Nat.sub_le_sub_left hm n)]

set_option maxHeartbeats 1200000 in
lemma localized_order (h₀ : H1) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x) (di : Function.Injective d)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (E Q : ℕ → ℝ)
    (hE : ∀ n, E n=∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2)
    (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, N≠0 →
      let L := (Nat.log 4 N:ℝ)/2+1
      let M := ⌊(8*E N+4*A*N)/L^2⌋₊
      ∀ n : ℕ, n≤N → 0 ≤ Q n ∧ L*Q n ≤ 16*(E n-E (n-M))+8*A*N := by
  obtain ⟨C,hc,lower⟩ := h₀
  obtain ⟨D,hD,cost⟩ := passing_cost r hr x hx.injective (2*C+3) (by positivity)
  refine ⟨D^2,sq_nonneg _,?_⟩
  intro N hN
  let k := Nat.log 4 N
  let L := (k:ℝ)/2+1
  let M := ⌊(8*E N+4*D^2*N)/L^2⌋₊
  change ∀ n : ℕ, n≤N → 0 ≤ Q n ∧ L*Q n ≤ 16*(E n-E (n-M))+8*D^2*N
  intro n hn
  have hl : 0<L := by dsimp [L]; positivity
  obtain ⟨mono,nn⟩ := energy_monotone x E hE
  have h₄ : ((2:ℝ)^k)^2 ≤ N := by
    rw [← pow_mul,mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact_mod_cast Nat.pow_log_le_self 4 hN
  obtain ⟨G,j,ji,jm,gaps,heq⟩ := gaps_in_prefix d di n
  let I (t : ℕ) := (range n).filter (fun i => t<d i)
  let m (t : ℕ) := (I t).card
  have h (t : ℕ) (ht : t ∈ G) :
      (m t:ℝ)*(L+j t+1)^2 ≤ 8*(E n-E (n-m t))+4*D^2*N := by
    by_cases hm : m t=0
    · rw [hm,Nat.cast_zero,zero_mul,Nat.sub_zero,sub_self]
      positivity
    obtain ⟨miss,eq⟩ := gaps t ht
    have miss' (s : ℕ) (hs : s<x n) : r s≠s+t := by
      intro he'
      obtain ⟨i,rfl⟩ := listed s (by omega)
      have := hd i
      exact miss i (hx.lt_iff_lt.mp hs) (by omega)
    obtain ⟨z,hz,price⟩ := cost k t (x n) miss'
    have hsub (i : ℕ) (hi : i ∈ I t) : x i<x n ∧ x i+t<r (x i) := by
      obtain ⟨hn',ht'⟩ := mem_filter.mp hi
      exact ⟨hx (mem_range.mp hn'),by rw [hd]; omega⟩
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hm : 0<(I t).card)
    obtain ⟨hin,hid⟩ := mem_filter.mp hi
    have hip := mem_range.mp hin
    have hir := record_bound r hr x d hx hd listed i
    have hg : (Nat.log 4 t:ℝ) ≤ (k:ℝ)+1 := by
      exact_mod_cast log_of_gap (n:=N) (show t<2*N by omega)
    have hlow : 2*Real.sqrt 2*t+(L+1) ≤ 2*(z:ℝ)+(2*C+3)+k := by
      dsimp [L]
      linarith only [lower t z hz,hg]
    let J := Ico (n-m t) n
    have hc₀ : J.card=m t := by
      have hu : m t≤n := by simpa using card_le_card (show I t ⊆ range n from filter_subset _ _)
      dsimp [J]
      rw [Nat.card_Ico]
      omega
    have hj₀ : J ⊆ range n := by
      intro a ha
      exact mem_range.mpr (mem_Ico.mp ha).2
    have hw : 0 ≤ E n-E (n-m t) := sub_nonneg.mpr (mono (Nat.sub_le _ _))
    have hb : (∑ i ∈ J, ((x i:ℝ)-Real.sqrt 2*i)^2) ≤ E n-E (n-m t) := by
      rw [hE,hE,← sum_range_add_sum_Ico _ (Nat.sub_le n (m t))]
      dsimp [J]
      linarith only
    have hcost : Real.sqrt 2*J.card^2+(2*Real.sqrt 2*t+(L+1))*J.card ≤
        2*(∑ i ∈ J, (x i:ℝ))+D*2^k := by
      have hs := last_sum x hx n (I t) (filter_subset _ _)
      rw [hc₀]
      dsimp [J,m]
      linarith only [price (I t) hsub,hs,
        mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α:=ℝ) (I t).card)]
    have hw' := weighted_hole x (E n-E (n-m t)) (D*2^k) L hw hl.le n t (j t) J
      hj₀ (by rwa [hc₀]) hb hcost
    rw [hc₀] at hw'
    linarith only [hw',mul_le_mul_of_nonneg_left h₄ (sq_nonneg D)]
  have hw (t : ℕ) (ht : t ∈ G) : (m t:ℝ)*(L+j t+1)^2 ≤
      8*(E n-E (n-M))+4*D^2*N := by
    have hh := window_length L (E N) (D^2*N) hl
      n E mono nn (mono hn) (m t) (j t) (by rw [← mul_assoc]; exact h t ht)
    simpa only [← mul_assoc] using hh
  have hnn : 0 ≤ E n-E (n-M) := sub_nonneg.mpr (mono (Nat.sub_le _ _))
  have ht := sum_tail_weights G j m ji jm L _ hl (by positivity) hw
  change (∑ i ∈ range n, d i) = (∑ i ∈ range n, i)+∑ t ∈ G, m t at heq
  have hd' := congrArg (fun a : ℕ => (a:ℝ)) heq
  have hi := congrArg (fun a : ℕ => (a:ℝ)) (twice_tri_Q n)
  push_cast at hd' hi
  have hq : Q n=2*(∑ t ∈ G, (m t:ℝ)) := by linarith only [hQ n,hd',hi]
  change 0 ≤ Q n ∧ L*Q n ≤ 16*(E n-E (n-M))+8*D^2*N
  rw [hq]
  refine ⟨mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => Nat.cast_nonneg _)),?_⟩
  linarith only [ht]

/- Summing the localized bound over all prefixes recovers a second
saving from the length of the window. -/

lemma sum_slides (f : ℕ → ℝ) (N M : ℕ) :
    (∑ n ∈ range N, (f (M+n)-f n)) =
    ∑ m ∈ range M, (f (N+m)-f m) := by
  have h := sum_range_add f M N
  have h' := sum_range_add f N M
  rw [Nat.add_comm M N] at h
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [h,h']

lemma sum_windows (N M : ℕ) (E : ℕ → ℝ) (he : Monotone E) (h₀ : ∀ i, 0 ≤ E i) :
    (∑ n ∈ range N, (E n-E (n-M))) ≤ (M:ℝ)*E N := by
  have h := sum_slides (fun n => E (n-M)) N M
  simp only [Nat.add_sub_cancel_left] at h
  rw [h]
  have h₁ : (∑ m ∈ range M, (E (N+m-M)-E (m-M))) ≤ ∑ _m ∈ range M, E N := by
    apply sum_le_sum
    intro m hm
    have := mem_range.mp hm
    exact (sub_le_self _ (h₀ (m-M))).trans (he (show N+m-M≤N by omega))
  simpa only [sum_const,card_range,nsmul_eq_mul] using h₁

lemma cubic_bound (N M : ℕ) (A L : ℝ) (E Q : ℕ → ℝ)
    (he : Monotone E) (h₀ : ∀ i, 0 ≤ E i) (hl : 1≤L)
    (hM : (M:ℝ)*L^2 ≤ 8*E N+4*A*N)
    (h : ∀ n : ℕ, n≤N → L*Q n ≤ 16*(E n-E (n-M))+8*A*N) :
    L^3*(∑ n ∈ range N, Q n) ≤
      160*(E N)^2+(32*A^2+8*A)*L^2*N^2 := by
  have hv := sum_le_sum (s:=range N) (fun i hi => h i (mem_range.mp hi).le)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hv
  have hs := sum_windows N M E he h₀
  have hx : L*(∑ n ∈ range N, Q n) ≤ 16*M*E N+8*A*N^2 := by
    linarith only [hs,hv]
  have h₁ := mul_le_mul_of_nonneg_right hM (h₀ N)
  have h₂ : (1:ℝ) ≤ L^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (A*N))
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg L),h₁,h₃,
    sq_nonneg (E N-A*N)]

lemma tiny_linear (a ε : ℝ) (ha : 0≤a) (he : 0<ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      a*(N:ℝ)^2 ≤ (Nat.log 4 N/2+1)*(ε*N^2+C) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*a/ε)
  have h := (div_lt_iff₀ he).mp hk
  refine ⟨a*((4:ℝ)^k)^2,by positivity,?_⟩
  intro N
  have h₀ := Nat.cast_nonneg (α:=ℝ) (Nat.log 4 N)
  by_cases hn : k ≤ Nat.log 4 N
  · have hl : (k:ℝ) ≤ Nat.log 4 N := by exact_mod_cast hn
    have h₁ := mul_le_mul_of_nonneg_right hl he.le
    have h₂ : a ≤ Nat.log 4 N/2*ε := by linarith only [h,h₁]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (N:ℝ)),
      show 0 ≤ ε*(N:ℝ)^2 by positivity,
      show 0 ≤ a*((4:ℝ)^k)^2 by positivity,
      show 0 ≤ (Nat.log 4 N:ℝ)*(a*((4:ℝ)^k)^2) by positivity]
  have hn₄ : (N:ℝ) ≤ 4^k := by
    exact_mod_cast le_trans (Nat.lt_pow_succ_log_self (by norm_num : 1<4) N).le
      (Nat.pow_le_pow_right (by norm_num : 0<4) (lt_of_not_ge hn))
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg (α:=ℝ) N) hn₄ 2) ha
  exact h₁.trans (le_trans (le_add_of_nonneg_left (by positivity))
    (le_mul_of_one_le_left (by positivity) (by linarith)))

lemma cost_of_order (h₀ : H1) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (x d : ℕ → ℕ) (hx : StrictMono x) (di : Function.Injective d)
    (hd : ∀ i, r (x i)=x i+d i)
    (listed : ∀ t, t ≤ r t → ∃ i, x i=t)
    (E Q : ℕ → ℝ)
    (hE : ∀ n, E n=∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2)
    (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2)
    (budget : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (E n)^2 ≤ (K+ε*(Nat.log 4 n:ℝ)^3)*n^2) :
    (∀ n, 0 ≤ Q n) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C := by
  obtain ⟨A,ha,localize⟩ := localized_order h₀ r hr x d hx di hd listed E Q hE hQ
  refine ⟨fun n => (localize (n+1) (Nat.succ_ne_zero n) n (by omega)).1,?_⟩
  intro ε he
  obtain ⟨K,hk,hb⟩ := budget (ε/2560) (by positivity)
  let R := 160*K+32*A^2+8*A
  obtain ⟨C,hc,hc'⟩ := tiny_linear R (ε/2) (by dsimp [R]; positivity) (by positivity)
  refine ⟨C,hc,?_⟩
  intro N
  by_cases hN : N=0
  · simpa [hN] using hc
  let L := (Nat.log 4 N:ℝ)/2+1
  let M := ⌊(8*E N+4*A*N)/L^2⌋₊
  have h₁ : 1≤L := by dsimp [L]; linarith only [Nat.cast_nonneg (α:=ℝ) (Nat.log 4 N)]
  have hl : 0<L := by linarith only [h₁]
  obtain ⟨mono,hf⟩ := energy_monotone x E hE
  have hM : (M:ℝ)*L^2 ≤ 8*E N+4*A*N := by
    have h := hf N
    exact (le_div_iff₀ (show 0<L^2 by positivity)).mp (Nat.floor_le (by positivity))
  have h := cubic_bound N M A L E Q mono hf h₁ hM
    (fun n hn => (localize N hN n hn).2)
  have h₂ : (Nat.log 4 N:ℝ)^3 ≤ 8*L^3 := by
    have h₃ : (Nat.log 4 N:ℝ) ≤ 2*L := by dsimp [L]; linarith only
    have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 4 N)) h₃ 3
    linarith only [h₄]
  have hs : 160*K*(N:ℝ)^2 ≤ 160*K*L^2*N^2 := by
    have h₃ : 1≤L^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0≤160*K*(N:ℝ)^2 by positivity)]
  have h₅ : R*(N:ℝ)^2 ≤ L*(ε/2*N^2+C) := hc' N
  dsimp [R] at h₅
  apply (mul_le_mul_iff_right₀ (show 0<L^3 by positivity)).mp
  linarith only [h,hs,hb N,mul_le_mul_of_nonneg_left h₅ (sq_nonneg L),
    mul_le_mul_of_nonneg_right h₂ (show 0≤ε*(N:ℝ)^2 by positivity)]

/- Sample sums along a staircase. With p(0)=0 and increments zero or
one, summation by parts bounds the sampling error by total variation.
The endpoint P=p(N) gives the precise factor N/P. -/

lemma staircase (F : ℕ → ℝ) (p : ℕ → ℕ) (a : ℝ)
    (hp : p 0=0) (ha : 1/3 ≤ a)
    (hs : ∀ i, p (i+1)=p i ∨ p (i+1)=p i+1)
    (he : ∀ i, |(p i:ℝ)-a*i| ≤ 1) (N : ℕ) (hN : 6≤N) :
    (∑ i ∈ range N, F (p i)) ≤
      (N:ℝ)*((∑ j ∈ range (p N), F j)/(p N:ℝ))+
        12*(∑ j ∈ range N, |F (j+1)-F j|) := by
  let A (n : ℕ) := ∑ j ∈ range n, F j
  let V (n : ℕ) := ∑ j ∈ range n, |F (j+1)-F j|
  let v := (N:ℝ)/(p N:ℝ)
  let g (i : ℕ) := (i:ℝ)-v*p i
  have h₁ : (6:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ := (abs_le.mp (he N)).1
  have h₃ : (N:ℝ) ≤ 6*(p N:ℝ) := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) N)]
  have hn : 0 < (p N:ℝ) := by linarith only [h₁,h₃]
  have h₄ : v*(p N:ℝ)=N := div_mul_cancel₀ _ hn.ne'
  have h₅ : g N=0 := by dsimp [g]; rw [h₄,sub_self]
  have h₇ (i : ℕ) (hi : i≤N) : |g i| ≤ 12 := by
    have h' : |g i| * (p N:ℝ) ≤ 2*N := by
      rw [← abs_of_nonneg hn.le,← abs_mul]
      have hgi : g i*(p N:ℝ) = (i:ℝ)*p N-(N:ℝ)*p i := by
        dsimp [g]
        rw [sub_mul,mul_right_comm v, h₄]
      rw [hgi]
      obtain ⟨h₈,h₉⟩ := abs_le.mp (he i)
      obtain ⟨h₁₀,h₁₁⟩ := abs_le.mp (he N)
      have hin : (i:ℝ)≤N := by exact_mod_cast hi
      have h₁₂ := Nat.cast_nonneg (α:=ℝ) i
      have h₁₃ := Nat.cast_nonneg (α:=ℝ) N
      rw [abs_le]
      constructor <;> linarith only [hin,mul_le_mul_of_nonneg_right h₈ h₁₃,
        mul_le_mul_of_nonneg_right h₉ h₁₃,mul_le_mul_of_nonneg_right h₁₀ h₁₂,
        mul_le_mul_of_nonneg_right h₁₁ h₁₂]
    apply (mul_le_mul_iff_left₀ hn).mp
    linarith only [h',h₃]
  let Z (i : ℕ) := v*A (p i)+g i*F (p i)+12*V (p i)
  have hstep (i : ℕ) (hi : i∈range N) : F (p i) ≤ Z (i+1)-Z i := by
    have h₈ : |g (i+1)| ≤ 12 := h₇ (i+1) (mem_range.mp hi)
    have h₉ := mul_le_mul_of_nonneg_right h₈ (abs_nonneg (F (p i+1)-F (p i)))
    rw [← abs_mul, abs_le] at h₉
    rcases hs i with h|h
    · dsimp [Z,g]
      rw [h]
      push_cast
      linarith only
    have h₁₀ : A (p i+1)=A (p i)+F (p i) := sum_range_succ _ _
    have h₁₁ : V (p i+1)=V (p i)+|F (p i+1)-F (p i)| := sum_range_succ _ _
    dsimp [Z,g] at h₉ ⊢
    rw [h,h₁₀,h₁₁]
    rw [h] at h₉
    push_cast at h₉ ⊢
    linarith only [h₉.1]
  have hb := sum_le_sum hstep
  rw [sum_range_sub Z] at hb
  have hZ : Z 0=0 := by simp [Z,A,V,g,hp]
  have hZ' : Z N=(N:ℝ)*(A (p N)/(p N:ℝ))+12*V (p N) := by
    dsimp [Z]
    rw [h₅,zero_mul,add_zero]
    dsimp [v]
    ring
  have pn : p N≤N := by
    suffices ∀ n, p n≤n from this N
    intro n
    induction n with
    | zero => omega
    | succ n ih => rcases hs n with h|h <;> omega
  have vv : V (p N) ≤ V N :=
    sum_le_sum_of_subset_of_nonneg (range_mono pn) (fun _ _ _ => abs_nonneg _)
  change _ ≤ (N:ℝ)*(A (p N)/(p N:ℝ))+12*V N
  linarith only [hb,hZ,hZ',vv]

lemma sampled_cost (Q : ℕ → ℝ) (p : ℕ → ℕ) (a : ℝ)
    (hn : ∀ n, 0 ≤ Q n) (hp : ∀ n, p n≤n) (ha : 1/3 ≤ a)
    (he : ∀ i, |(p i:ℝ)-a*i| ≤ 1) (N : ℕ) :
    (∑ i ∈ range N, Q (p i)) ≤ 10*(∑ j ∈ range (N+10), Q j) := by
  let A (i : ℕ) := ∑ j ∈ range i, Q j
  have hm : Monotone A :=
    fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hn i)
  have hl (i : ℕ) : p i+1 ≤ p (10+i) := by
    have h₁ := (abs_le.mp (he (10+i))).1
    have h₂ := (abs_le.mp (he i)).2
    push_cast at h₁
    have h₃ : (p i:ℝ) < p (10+i) := by linarith only [h₁,h₂,ha]
    exact_mod_cast h₃
  have h (i : ℕ) (_ : i∈range N) : Q (p i) ≤ A (p (10+i))-A (p i) := by
    have hh : A (p i+1) = A (p i)+Q (p i) := sum_range_succ _ _
    linarith only [hm (hl i),hh]
  have h' := sum_le_sum h
  rw [sum_slides (fun i => A (p i)) N 10] at h'
  have ht : (∑ i ∈ range 10, ((A ∘ p) (N+i)-(A ∘ p) i)) ≤
      ∑ _i ∈ range 10, A (N+10) := by
    apply sum_le_sum
    intro i hi
    have hh := mem_range.mp hi
    have hs : 0 ≤ A (p i) := sum_nonneg (fun j _ => hn j)
    exact (sub_le_self _ hs).trans (hm ((hp _).trans (by omega)))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at ht
  exact h'.trans ht

/- Total variation of the centered first sums on [0,n].
The mean-square hypothesis implies this is o(n log n). -/

lemma square_energy (w k n δ K : ℝ) (hn : 0≤n)
    (hd : 0<δ) (hK : 0≤K)
    (h : w^2 ≤ (K+δ^4*k^3)*n^2) :
    w ≤ (K+δ^2+1+δ^2*k^2)*n := by
  have h₁ : k^3 ≤ (1+k^2)^2 := by
    nlinarith [sq_nonneg (k^2-k),sq_nonneg (k^2)]
  have h₂ : K ≤ (K+1)^2 := by nlinarith
  have h₃ : K+δ^4*k^3 ≤ (K+δ^2+1+δ^2*k^2)^2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ δ^4 by positivity),
      show 0≤(K+1)*δ^2*(1+k^2) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg n)
  nlinarith only [h,h₄,show 0≤(K+δ^2+1+δ^2*k^2)*n by positivity]

lemma variation_small (x : ℕ → ℕ) (E F : ℕ → ℝ)
    (hE : ∀ n, E n=∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2)
    (hF : ∀ n, F n=2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2)
    (budget : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (E n)^2 ≤ (K+ε*(Nat.log 4 n:ℝ)^3)*n^2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n := by
  intro ε he
  let δ := ε/2
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨K,hk,h⟩ := budget (δ^4) (by positivity)
  refine ⟨K+δ^2+4,by positivity,?_⟩
  intro n
  let k := (Nat.log 4 n:ℝ)
  let t := δ*k+1
  have hk₀ : 0 ≤ k := Nat.cast_nonneg _
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : 1≤t := by dsimp [t]; linarith only [mul_nonneg hd.le hk₀]
  have hB := square_energy (E n) k n δ K
    (by positivity) hd hk (h n)
  have hp (i : ℕ) (_ : i∈range n) :
      t * |F (i+1)-F i| ≤ ((x i:ℝ)-Real.sqrt 2*i)^2+(t^2+2*t) := by
    have h₁ : F (i+1)-F i=2*((x i:ℝ)-Real.sqrt 2*i)-Real.sqrt 2 := by
      rw [hF,hF,sum_range_succ]
      push_cast
      ring
    rw [h₁]
    nth_rw 1 [← abs_of_pos ht]
    rw [← abs_mul,abs_le]
    have h₂ := mul_le_mul_of_nonneg_left sqrt_bounds_Q.2.le ht.le
    have h₃ := mul_le_mul_of_nonneg_left sqrt_bounds_Q.1.le ht.le
    constructor <;> linarith only [h₂,h₃,ht,
      sq_nonneg (t-((x i:ℝ)-Real.sqrt 2*i)),sq_nonneg (t+((x i:ℝ)-Real.sqrt 2*i))]
  have hs := sum_le_sum hp
  rw [← mul_sum,sum_add_distrib,← hE,sum_const,card_range,nsmul_eq_mul] at hs
  have h' : ε=2*δ := by dsimp [δ]; ring
  rw [h']
  change _ ≤ (K+δ^2+4+2*δ*k)*n
  apply (mul_le_mul_iff_right₀ ht).mp
  have hb := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (K+δ^2+1)*n by positivity)
  dsimp [t] at hs hb ⊢
  linarith only [hs,hB,hb,show 0≤δ*k*n by positivity]

lemma var_quadratic (F : ℕ → ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n)
    (ε : ℝ) (he : 0<ε) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ, (∑ i ∈ range n, |F (i+1)-F i|) ≤ ε*n^2+A := by
  obtain ⟨C,hc,h⟩ := hv (ε/2) (by positivity)
  refine ⟨C^2/(2*ε),by positivity,?_⟩
  intro n
  have h₁ : (Nat.log 4 n:ℝ)≤n := by exact_mod_cast Nat.log_le_self 4 n
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤ε*(n:ℝ) by positivity)
  have h₃ : C*(n:ℝ) ≤ ε/2*n^2+C^2/(2*ε) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0<2*ε)]
    linarith only [sq_nonneg (C-ε*n)]
  linarith only [h n,h₂,h₃]

lemma var_bound (F : ℕ → ℝ) (h₀ : F 0=0) (n N : ℕ) (hn : n≤N) :
    |F n| ≤ ∑ i ∈ range N, |F (i+1)-F i| := by
  have h := abs_sum_le_sum_abs (fun i => F (i+1)-F i) (range n)
  rw [sum_range_sub,h₀,sub_zero] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => abs_nonneg _))

lemma average_growth (F : ℕ → ℝ) (h₀ : F 0=0)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n)
    (ε : ℝ) (he : 0<ε) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ,
      |(∑ i ∈ range n, F i)/(n:ℝ)| ≤ (A+ε*Nat.log 4 n)*n := by
  obtain ⟨C,hc,h⟩ := hv ε he
  refine ⟨C,hc,?_⟩
  intro n
  by_cases hn : n=0
  · simp [hn]
  have h₁ : |∑ i ∈ range n, F i| ≤ ∑ _i ∈ range n, (C+ε*Nat.log 4 n)*n :=
    (abs_sum_le_sum_abs F (range n)).trans
      (sum_le_sum fun i hi => (var_bound F h₀ i n (mem_range.mp hi).le).trans (h n))
  rw [sum_const,card_range,nsmul_eq_mul] at h₁
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),div_le_iff₀ (by positivity)]
  rwa [mul_comm] at h₁

/- Exact covering beyond a finite prefix. The possible linear terms
in the weighted identity differ by integers. -/

lemma weighted_bounds (F : ℕ → ℕ) (H N : ℕ) :
    (∑ i ∈ range H, F i*(N-i)) ≤ (∑ i ∈ range H, F i)*N ∧
    (∑ i ∈ range H, F i)*N ≤
      (∑ i ∈ range H, F i*(N-i))+(∑ i ∈ range H, F i*i) := by
  rw [Finset.sum_mul]
  refine ⟨sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)),?_⟩
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))

lemma weighted_tail (F G : ℕ → ℕ) (H N : ℕ) (eq : ∀ i, H ≤ i → F i=G i) :
    (∑ i ∈ range N, F i*(N-i))+(∑ i ∈ range H, G i*(N-i)) =
    (∑ i ∈ range N, G i*(N-i))+(∑ i ∈ range H, F i*(N-i)) := by
  have h (J : ℕ → ℕ) : (∑ i ∈ range (N+H), J i*(N-i)) =
      ∑ i ∈ range N, J i*(N-i) := by
    rw [sum_range_add]
    simp
  rw [← h F,← h G,add_comm N H,sum_range_add,sum_range_add]
  have he : (∑ i ∈ range N, F (H+i)*(N-(H+i))) =
      ∑ i ∈ range N, G (H+i)*(N-(H+i)) :=
    sum_congr rfl (fun i _ => by rw [eq (H+i) (by omega)])
  omega

lemma integer_alternative (F G : ℕ → ℕ) (H : ℕ)
    (eq : ∀ i, H ≤ i → F i=G i) (C : ℕ) :
    (∃ B : ℕ, ∀ N : ℕ,
      (∑ i ∈ range N, F i*(N-i)) ≤ (∑ i ∈ range N, G i*(N-i))+C*N+B) ∨
    (∃ B : ℕ, ∀ N : ℕ,
      (∑ i ∈ range N, G i*(N-i))+(C+1)*N ≤ (∑ i ∈ range N, F i*(N-i))+B) := by
  rcases le_or_gt (∑ i ∈ range H, F i) ((∑ i ∈ range H, G i)+C) with h|h
  · refine Or.inl ⟨∑ i ∈ range H, G i*i, fun N => ?_⟩
    have ht := weighted_tail F G H N eq
    have h₁ := (weighted_bounds F H N).1
    have h₂ := (weighted_bounds G H N).2
    have h₃ := Nat.mul_le_mul_right N h
    rw [Nat.add_mul] at h₃
    omega
  refine Or.inr ⟨∑ i ∈ range H, F i*i, fun N => ?_⟩
  have ht := weighted_tail F G H N eq
  have h₁ := (weighted_bounds G H N).1
  have h₂ := (weighted_bounds F H N).2
  have hm : (∑ i ∈ range H, G i)+(C+1) ≤ ∑ i ∈ range H, F i := by omega
  have h₃ := Nat.mul_le_mul_right N hm
  rw [Nat.add_mul] at h₃
  omega

lemma weight_image_eq (U : ℕ → Prop) (g : ℕ → ℕ)
    (hg : ∀ i, i ≤ g i) (gi : Set.InjOn g {i | U i}) (N : ℕ) :
    (∑ t ∈ range N, (if ∃ i, U i ∧ g i=t then N-t else 0)) =
      ∑ i ∈ (range N).filter U, (N-g i) := by
  refine le_antisymm (weight_image_Y U g hg gi N) ?_
  have inj : Set.InjOn g ↑((range N).filter U) :=
    gi.mono (fun _ hi => (mem_filter.mp hi).2)
  rw [← sum_image (f:=fun t => N-t) inj,← sum_filter]
  let S := ((range N).filter U).image g
  have sub : S.filter (· < N) ⊆ (range N).filter (fun t => ∃ i, U i ∧ g i=t) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
    exact mem_filter.mpr ⟨mem_range.mpr h₂,i,(mem_filter.mp hi).2,rfl⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (f:=fun t => N-t) sub)
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn
  exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩))

lemma weight_alternative (U : ℕ → Prop) (f : ℕ → ℕ) (H C : ℕ)
    (ci : Set.InjOn (fun i => i+f i) {i | U i})
    (vi : Set.InjOn (fun i => i+2*f i) {i | U i})
    (tail : ∀ t, H≤t →
      (if U t then (1:ℕ) else 0) =
      (if ∃ i, U i ∧ i+f i=t then 1 else 0)+
      (if ∃ i, U i ∧ i+2*f i=t then 1 else 0)) :
    (∃ B : ℕ, ∀ t,
      (∑ i ∈ (range t).filter U, (t-i)) ≤
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+C*t+B) ∨
    (∃ B : ℕ, ∀ t,
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+(C+1)*t ≤
      (∑ i ∈ (range t).filter U, (t-i))+B) := by
  let F (t : ℕ) := if U t then (1:ℕ) else 0
  let G (t : ℕ) := (if ∃ i, U i ∧ i+f i=t then (1:ℕ) else 0)+
      (if ∃ i, U i ∧ i+2*f i=t then 1 else 0)
  have p (t : ℕ) : (∑ i ∈ range t, F i*(t-i)) = ∑ i ∈ (range t).filter U, (t-i) := by
    simp only [F,ite_mul,one_mul,zero_mul,sum_filter]
  have q (t : ℕ) : (∑ i ∈ range t, G i*(t-i)) =
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i))) := by
    simp only [G,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
    rw [weight_image_eq U (fun i => i+f i) (by intro i; omega) ci t,
        weight_image_eq U (fun i => i+2*f i) (by intro i; omega) vi t]
  rcases integer_alternative F G H tail C with ⟨B,h⟩|⟨B,h⟩
  · exact Or.inl ⟨B,fun t => by rw [← p,← q]; exact h t⟩
  exact Or.inr ⟨B,fun t => by rw [← p,← q]; exact h t⟩

lemma positive_tail (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (C : ℕ) (miss : ∀ t, r t+(C+1) ≠ t)
    (U : ℕ → Prop) (hu : ∀ i, U i ↔ i ≤ r i)
    (f : ℕ → ℕ) (hf : ∀ i, U i → i+f i=r i+(C+1)) :
    ∃ H, ∀ t, H≤t →
      (if U t then (1:ℕ) else 0) =
      (if ∃ i, U i ∧ i+f i=t then 1 else 0)+
      (if ∃ i, U i ∧ i+2*f i=t then 1 else 0) := by
  obtain ⟨H,h⟩ := shifted_tail_Y r hr 0 1 C (fun s => by have := miss s; omega)
  refine ⟨H+2*C,?_⟩
  intro t ht
  let b := t-2*C
  have ht' : b+2*C=t := by dsimp [b]; omega
  have h₀ : U t ↔ b+2*C+0 < r (b+2*C)+1 := by rw [ht',hu];omega
  have h₁ : (∃ i, U i ∧ i+f i=t) ↔
      ∃ i, i+0<r i+1 ∧ r i+1=b+C+0 := by
    constructor
    · rintro ⟨i,hi,hi'⟩
      have := hf i hi
      have := (hu i).mp hi
      exact ⟨i,by omega,by omega⟩
    rintro ⟨i,hi,hi'⟩
    have u := (hu i).mpr (by omega)
    exact ⟨i,u,by have := hf i u; omega⟩
  have h₂ : (∃ i, U i ∧ i+2*f i=t) ↔
      ∃ i, i+0<r i+1 ∧ 2*(r i+1)=b+2*0+i := by
    constructor
    · rintro ⟨i,hi,hi'⟩
      have := hf i hi
      have := (hu i).mp hi
      exact ⟨i,by omega,by omega⟩
    rintro ⟨i,hi,hi'⟩
    have u := (hu i).mpr (by omega)
    exact ⟨i,u,by have := hf i u; omega⟩
  rw [if_congr h₀ rfl rfl,if_congr h₁ rfl rfl,if_congr h₂ rfl rfl]
  exact h b (by omega)

lemma offset_error (F : ℕ → ℝ) (h₀ : F 0=0) (N c : ℕ) :
    (∑ i ∈ range N, F i) ≤ (∑ i ∈ range N, F (i+c))+
      2*c*(∑ i ∈ range (N+c), |F (i+1)-F i|) := by
  let V := ∑ i ∈ range (N+c), |F (i+1)-F i|
  have h₁ (i : ℕ) (hi : i∈range c) : -(2*V) ≤ F (N+i)-F i := by
    have hin := mem_range.mp hi
    have ha : |F (N+i)| ≤ V := var_bound F h₀ _ _ (by omega)
    have hb : |F i| ≤ V := var_bound F h₀ _ _ (by omega)
    linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2]
  have h₂ := sum_le_sum h₁
  rw [sum_const,card_range,nsmul_eq_mul,← sum_slides F N c,sum_sub_distrib] at h₂
  simp only [add_comm c] at h₂
  change _ ≤ _+2*c*V
  linarith only [h₂]

lemma small_shifts (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, f n ≤ ε*n^2+C)
    (c : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, f (n+c) ≤ ε*n^2+C := by
  obtain ⟨C,hc,hf⟩ := h (ε/2) (by positivity)
  refine ⟨C+ε*c^2,by positivity,?_⟩
  intro n
  have hs := hf (n+c)
  rw [Nat.cast_add] at hs
  linarith only [hs,mul_nonneg he.le (sq_nonneg ((n:ℝ)-c))]

lemma all_prefixes (G : ℕ → ℝ) (p q : ℕ → ℕ) (B : ℝ) (hb : 0≤B)
    (step : ∀ N : ℕ, 6≤N → G N ≤ G (p N)+G (q N)-N/8+B) :
    ∃ D : ℝ, 0≤D ∧ ∀ N : ℕ, G N ≤ G (p N)+G (q N)-N/8+D := by
  let H (N : ℕ) := G N-(G (p N)+G (q N)-N/8)
  let M := ∑ n ∈ range 6, |H n|
  have hm : 0≤M := by dsimp [M]; positivity
  refine ⟨M+B,by positivity,?_⟩
  intro N
  by_cases hn : 6≤N
  · linarith only [hm,step N hn]
  have hs : |H N| ≤ M :=
    single_le_sum (fun i _ => abs_nonneg (H i)) (mem_range.mpr (lt_of_not_ge hn))
  have h := (le_abs_self (H N)).trans hs
  dsimp [H] at h
  linarith only [hb,h]

set_option maxHeartbeats 800000 in
lemma averaged_split (F G Q : ℕ → ℝ) (h₀ : F 0=0)
    (hG : ∀ n, G n=(∑ i ∈ range n, F i)/(n:ℝ))
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n)
    (hq : ∀ n, 0 ≤ Q n)
    (budget : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C)
    (p q : ℕ → ℕ) (α β B : ℝ) (c : ℕ)
    (p₀ : p 0=0) (q₀ : q 0=0) (hα : 1/3≤α) (hβ : 1/3≤β) (hb : 0≤B)
    (ps : ∀ i, p (i+1)=p i ∨ p (i+1)=p i+1)
    (qs : ∀ i, q (i+1)=q i ∨ q (i+1)=q i+1)
    (pe : ∀ i, |(p i:ℝ)-α*i| ≤ 1) (qe : ∀ i, |(q i:ℝ)-β*i| ≤ 1)
    (pq : ∀ i, p i+q i=i)
    (step : ∀ i, F (i+c) ≤ F (p i)+F (q i)-(i:ℝ)/2+B+Q (p i)+2*Q (q i)) :
    ∃ D : ℝ, 0≤D ∧ ∀ N : ℕ, G N ≤ G (p N)+G (q N)-N/8+D := by
  let V (n : ℕ) := ∑ j ∈ range n, |F (j+1)-F j|
  let A (n : ℕ) := ∑ j ∈ range n, Q j
  let w := 54+2*(c:ℝ)
  let ε := 1/(8*w)
  have hw : 0<w := by dsimp [w]; positivity
  have he : 0<ε := by dsimp [ε]; positivity
  have hwε : w*ε=1/8 := by dsimp [ε]; field_simp
  obtain ⟨J,hj,hJ⟩ := small_shifts V (var_quadratic F hv) c ε he
  obtain ⟨K,hk,hK⟩ := small_shifts A budget 10 ε he
  let R := w*(J+K)
  have hr : 0≤R := by dsimp [R]; positivity
  refine all_prefixes G p q (B+1/4+R) (by positivity) ?_
  intro N hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hpn (i : ℕ) : p i ≤ i := by have := pq i; omega
  have hqn (i : ℕ) : q i ≤ i := by have := pq i; omega
  have hs := sum_le_sum (s:=range N) (fun i _ => step i)
  simp only [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,
    sum_const,card_range,nsmul_eq_mul] at hs
  have h₁ := staircase F p α p₀ hα ps pe N hN
  have h₂ := staircase F q β q₀ hβ qs qe N hN
  rw [← hG] at h₁ h₂
  have h₃ := sampled_cost Q p α hq hpn hα pe N
  have h₄ := sampled_cost Q q β hq hqn hβ qe N
  have h₅ : V N ≤ V (N+c) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
  have h₆ : 24*V N+2*c*V (N+c)+30*A (N+10) ≤ (N:ℝ)^2/8+R := by
    have h₇ := congrArg (fun z => z*(N:ℝ)^2) hwε
    dsimp [R,w] at h₇ ⊢
    linarith only [hJ N,hK N,h₅,h₇,hj,hk,
      mul_le_mul_of_nonneg_left (hJ N) (Nat.cast_nonneg (α:=ℝ) c),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) hk]
  have h₈ := congrArg (fun t : ℕ => (t:ℝ)) (twice_tri_Q N)
  push_cast at h₈
  have h₉ : (0:ℝ) < N := by linarith only [hn]
  rw [hG N,div_le_iff₀ h₉]
  dsimp [V,A] at h₆
  linarith only [hs,h₁,h₂,h₃,h₄,h₆,h₈,offset_error F h₀ N c,
    mul_le_mul_of_nonneg_right hn hr]

lemma averaged_contradiction (G : ℕ → ℝ) (p q : ℕ → ℕ) (B K : ℝ)
    (hb : 0≤B) (pq : ∀ i, p i+q i=i)
    (growth : ∀ n : ℕ, |G n| ≤ (K+1/64*Nat.log 4 n)*n)
    (split : ∀ n : ℕ, G n ≤ G (p n)+G (q n)-n/8+B) : False := by
  have step (N k : ℕ) : ∀ n : ℕ, n≤N →
      G n ≤ (K+1/64*Nat.log 4 N-(k:ℝ)/8)*n+B*(2^k-1) := by
    induction k with
    | zero =>
      intro n hn
      have h : (Nat.log 4 n:ℝ)≤Nat.log 4 N := by exact_mod_cast Nat.log_mono_right hn
      push_cast
      rw [pow_zero]
      linarith only [(abs_le.mp (growth n)).2,
        mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]
    | succ k ih =>
      intro n hn
      have h := pq n
      have h₁ := ih (p n) (by omega)
      have h₂ := ih (q n) (by omega)
      have h₃ : (p n:ℝ)+q n=n := by exact_mod_cast h
      rw [pow_succ,Nat.cast_succ]
      linarith only [h₁,h₂,split n,
        congrArg (fun t => (K+1/64*Nat.log 4 N-(k:ℝ)/8)*t) h₃]
  obtain ⟨k,hk⟩ := exists_nat_gt (32*K+16*B)
  have h₁ := step (4^k) k (4^k) le_rfl
  have h₂ := (abs_le.mp (growth (4^k))).1
  rw [Nat.log_pow (by norm_num : 1<4)] at h₁ h₂
  push_cast at h₁ h₂
  have h₃ : (2:ℝ)^k ≤ 4^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hb,hb,
    mul_lt_mul_of_pos_right hk (show (0:ℝ) < 4^k by positivity),
    show 0≤(k:ℝ)*4^k by positivity]

/- From the sparse case of the weighted dichotomy to a prefix recurrence. -/

lemma projection_cut (U : ℕ → Prop) (f x : ℕ → ℕ) (xi : Function.Injective x)
    (hu : ∀ i, U (x i)) (n k t : ℕ) :
    n*t ≤ (∑ i ∈ range n, x i)+k*(∑ i ∈ range n, f (x i))+
      ∑ i ∈ (range t).filter U, (t-(i+k*f i)) := by
  let S := (range n).image x
  have sub : S.filter (· < t) ⊆ (range t).filter U := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    exact mem_filter.mpr ⟨mem_range.mpr h₂,hu i⟩
  have h : (∑ i ∈ S, (t-(i+k*f i))) ≤
      ∑ i ∈ (range t).filter U, (t-(i+k*f i)) := by
    refine le_trans (le_of_eq ?_)
      (sum_le_sum_of_subset (f:=fun i => t-(i+k*f i)) sub)
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have : t ≤ i := not_lt.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    omega
  have hb : (∑ _i ∈ range n, t) ≤
      ∑ i ∈ range n, (x i+k*f (x i)+(t-(x i+k*f (x i)))) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_const,smul_eq_mul,card_range,sum_add_distrib,sum_add_distrib,← mul_sum] at hb
  dsimp [S] at h
  rw [sum_image xi.injOn] at h
  omega

lemma exact_cut (U : ℕ → Prop) (x : ℕ → ℕ) (hx : StrictMono x)
    (hu : ∀ i, U i ↔ ∃ j, x j=i) (n : ℕ) :
    (∑ i ∈ (range (x n)).filter U, (x n-i))+(∑ i ∈ range n, x i) = n*x n := by
  have he : (range (x n)).filter U=(range n).image x := by
    ext i
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨j,rfl⟩ := (hu _).mp h₂
      exact mem_image.mpr ⟨j,mem_range.mpr (hx.lt_iff_lt.mp (mem_range.mp h₁)),rfl⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (hx (mem_range.mp hj)),(hu _).mpr ⟨j,rfl⟩⟩
  rw [he,sum_image hx.injective.injOn,← sum_add_distrib]
  have h : (∑ i ∈ range n, (x n-x i+x i))=∑ _i ∈ range n, x n :=
    sum_congr rfl (fun i hi => Nat.sub_add_cancel (hx (mem_range.mp hi)).le)
  rw [h,sum_const,card_range,smul_eq_mul]

lemma sparse_prefix (U : ℕ → Prop) (f x : ℕ → ℕ) (hx : StrictMono x)
    (hu : ∀ i, U i ↔ ∃ j, x j=i) (C B : ℕ)
    (hs : ∀ t,
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+(C+1)*t ≤
      (∑ i ∈ (range t).filter U, (t-i))+B) (p q : ℕ) :
    (∑ i ∈ range (p+q+(C+1)), x i) ≤
      (∑ i ∈ range p, x i)+(∑ i ∈ range q, x i)+
      (∑ i ∈ range p, f (x i))+2*(∑ i ∈ range q, f (x i))+B := by
  let n := p+q+(C+1)
  have cut := projection_cut U f x hx.injective (fun i => (hu _).mpr ⟨i,rfl⟩)
  have hp := cut p 1 (x n)
  simp only [one_mul] at hp
  have hq := cut q 2 (x n)
  have h := hs (x n)
  have hc := exact_cut U x hx hu n
  have hn : n*x n = p*x n + q*x n+(C+1)*x n := by
    rw [← Nat.add_mul,← Nat.add_mul]
  change (∑ i ∈ range n, x i) ≤ _
  omega

lemma balanced_staircases :
    ∃ p q : ℕ → ℕ, p 0=0 ∧ q 0=0 ∧ (∀ i, p i+q i=i) ∧
      (∀ i, p (i+1)=p i ∨ p (i+1)=p i+1) ∧
      (∀ i, q (i+1)=q i ∨ q (i+1)=q i+1) ∧
      (∀ i, |(p i:ℝ)-(2-Real.sqrt 2)*i| ≤ 1) ∧
      (∀ i, |(q i:ℝ)-(Real.sqrt 2-1)*i| ≤ 1) ∧
      ∀ i, |(p i:ℝ)-Real.sqrt 2*q i| ≤ 3 := by
  let s := Real.sqrt 2
  let a := 2-s
  let p (i : ℕ) := ⌊a*i⌋₊
  let q (i : ℕ) := i-p i
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  have ha : 0≤a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hf (i : ℕ) : (p i:ℝ)≤a*i := Nat.floor_le (by positivity)
  have hf' (i : ℕ) : a*i<(p i:ℝ)+1 := Nat.lt_floor_add_one _
  have pq (i : ℕ) : p i+q i=i := by
    have hp : (p i:ℝ) ≤ i := (hf i).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) i) ha')
    exact Nat.add_sub_of_le (by exact_mod_cast hp)
  have ps (i : ℕ) : p (i+1)=p i ∨ p (i+1)=p i+1 := by
    have h₁ := hf (i+1)
    rw [Nat.cast_succ] at h₁
    have h₃ : p i≤p (i+1) := Nat.floor_mono (by rw [Nat.cast_succ]; linarith only [ha])
    have h₄ : (p (i+1):ℝ)<p i+2 := by linarith only [h₁,ha',hf' i]
    have h₅ : p (i+1)<p i+2 := by exact_mod_cast h₄
    omega
  refine ⟨p,q,by simp [p],by simp [q],pq,ps,?_,?_,?_,?_⟩
  · intro i
    have := ps i
    dsimp [q]
    omega
  · intro i
    change |(p i:ℝ)-a*i| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [hf i,hf' i]
  · intro i
    have h : (p i:ℝ)+q i=i := by exact_mod_cast pq i
    change |(q i:ℝ)-(s-1)*i| ≤ 1
    have h₁ := hf i
    have h₂ := hf' i
    dsimp [a] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h,h₁,h₂]
  intro i
  have h : (p i:ℝ)+q i=i := by exact_mod_cast pq i
  have h₁ : (p i:ℝ)-s*q i=(1+s)*((p i:ℝ)-a*i) := by
    dsimp [a]
    linear_combination -(i:ℝ)*hs-s*h
  change |(p i:ℝ)-s*q i| ≤ 3
  rw [h₁,abs_mul,abs_of_nonneg (show 0 ≤ 1+s by linarith)]
  have h₂ : |(p i:ℝ)-a*i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hf i,hf' i]
  exact (mul_le_of_le_one_right (by linarith : 0 ≤ 1+s) h₂).trans (by linarith)

/-- The integer shift c leaves a negative linear term. After summing
over prefixes, the rank cost and the staircase errors are lower order.
Iteration of the averaged inequality forces negative logarithmic drift. -/
lemma sparse_contradiction (F Q : ℕ → ℝ) (h₀ : F 0=0)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n)
    (hq : ∀ n, 0 ≤ Q n)
    (budget : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C)
    (B : ℝ) (C : ℕ) (hb : 0≤B)
    (split : ∀ p q : ℕ,
      F (p+q+(C+1)) + Real.sqrt 2 * ((p:ℝ)+q+(C+1))^2 ≤
      F p + Real.sqrt 2*p^2 + (F q + Real.sqrt 2*q^2) +
      (p:ℝ)^2+2*(q:ℝ)^2+(2*(C:ℝ)+1)*(p+2*q)+B+Q p+2*Q q) : False := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hs₁ : 7/5 < s := sqrt_bounds_Q.1
  have hs₂ : s < 3/2 := sqrt_bounds_Q.2
  obtain ⟨p,q,p₀,q₀,pq,ps,qs,pe,qe,bal⟩ := balanced_staircases
  let G (N : ℕ) := (∑ i ∈ range N, F i)/(N:ℝ)
  obtain ⟨K,_,growth⟩ := average_growth F h₀ hv (1/64) (by norm_num)
  suffices hh : ∀ i : ℕ, F (i+(C+1)) ≤ F (p i)+F (q i)-(i:ℝ)/2+
      (B+6*C+15)+Q (p i)+2*Q (q i) by
    obtain ⟨D,hd,h⟩ := averaged_split F G Q h₀ (fun _ => rfl) hv hq budget
      p q (2-s) (s-1) (B+6*C+15) (C+1) p₀ q₀ (by linarith)
      (by linarith) (by positivity) ps qs pe qe pq hh
    exact averaged_contradiction G p q D K hd pq growth h
  intro i
  have h := abs_le.mp (bal i)
  have ht : -3 ≤ (p i:ℝ)-s*q i := h.1
  have ht' : (p i:ℝ)-s*q i ≤ 3 := h.2
  have hx : ((p i:ℝ)-s*q i)^2 ≤ 9 := by nlinarith only [ht,ht']
  have he : (p i:ℝ)+2*q i ≤ s*((p i:ℝ)+q i)+3 := by
    have aux : (1-s)*((p i:ℝ)-s*q i) ≤ 3 := by nlinarith only [ht,ht',hs₁,hs₂]
    linear_combination aux - (q i:ℝ)*hs
  have hu := mul_le_mul_of_nonneg_left he (show 0≤2*(C:ℝ)+1 by positivity)
  have hp := split (p i) (q i)
  rw [pq] at hp
  change F _ + s*_ ≤ F _ + s*_ + (F _ + s*_) + _ + _ + _ + _ + _ + _ at hp
  have hi : (p i:ℝ)+q i=i := by exact_mod_cast pq i
  have hq' : ((p i:ℝ)+q i)^2*s=s*(p i:ℝ)^2+s*(q i:ℝ)^2+
      (p i:ℝ)^2+2*(q i:ℝ)^2-((p i:ℝ)-s*q i)^2 := by
    linear_combination (q i:ℝ)^2*hs
  linarith only [hx,hu,hp,hq',hi,show 0≤(C:ℝ) by positivity,
    mul_nonneg (show 0 ≤ s by linarith) (sq_nonneg ((C:ℝ)+1)),
    mul_le_mul_of_nonneg_right hs₁.le (show 0≤(p i:ℝ)+q i by positivity)]

lemma sparse_case (C B : ℕ) (x d f : ℕ → ℕ) (F Q : ℕ → ℝ)
    (hF : ∀ n, F n=2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2)
    (hQ : ∀ n, Q n=2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      (∑ i ∈ range n, |F (i+1)-F i|) ≤ (C+ε*Nat.log 4 n)*n)
    (hf : ∀ i, f (x i)=d i+(C+1))
    (hq : ∀ n, 0 ≤ Q n)
    (ho : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ i ∈ range n, Q i) ≤ ε*n^2+C)
    (split : ∀ p q : ℕ,
      (∑ i ∈ range (p+q+(C+1)), x i) ≤
      (∑ i ∈ range p, x i)+(∑ i ∈ range q, x i)+
      (∑ i ∈ range p, f (x i))+2*(∑ i ∈ range q, f (x i))+B) : False := by
  refine sparse_contradiction F Q (by simp [hF]) hv hq ho (2*B) C (by positivity) ?_
  intro p q
  have h' (n : ℕ) : (∑ i ∈ range n, f (x i)) = (∑ i ∈ range n, d i)+n*(C+1) := by
    simp only [hf,sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.mul_add]
  have h := split p q
  rw [h',h'] at h
  have hi := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [hF,hQ]
  push_cast at hi ⊢
  linarith only [hi]

lemma crowded_case (C B : ℕ) (U : ℕ → Prop) (x f : ℕ → ℕ)
    (K : ℝ)
    (budget : ∀ n : ℕ, 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2 ≤
      (K+1/8*Nat.log 4 n)*n)
    (xi : Function.Injective x) (hu : ∀ i, U (x i))
    (fi : Set.InjOn f {i | U i}) (hf : ∀ i, U i → C<f i)
    (hw : ∀ t, (∑ i ∈ (range t).filter U, (t-i)) ≤
      (∑ i ∈ (range t).filter U, (t-(i+f i)))+
      (∑ i ∈ (range t).filter U, (t-(i+2*f i)))+C*t+B) : False := by
  let E := Icc 1 C
  have he : 0 ∉ E := by simp [E]
  have ec : E.card=C := by simp [E,Nat.card_Icc]
  obtain ⟨D,hD,h⟩ := expensive_subset B E he 0 le_rfl
  obtain ⟨k,hk'⟩ := exists_nat_gt (2*(K+D+3))
  let n := 4^k
  have hp (i : ℕ) (hi : U i) : 0 < f i ∧ f i ∉ E := by
    have := hf i hi
    simp only [E,mem_Icc]
    omega
  have sub (i : ℕ) (hi : i ∈ (range n).image x) : U i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hu j
  have h' := h k U f hp fi (by rwa [ec]) ((range n).image x) sub
  rw [card_image_of_injective _ xi,card_range,sum_image xi.injOn] at h'
  have h₁ := budget n
  have h₂ : Nat.log 4 n = k := Nat.log_pow (by norm_num : 1<4) k
  rw [h₂] at h₁
  have h₃ : (2:ℝ)^k ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left (by norm_num : 2≤4) k
  have h₄ : (0:ℝ) < n := by dsimp [n]; positivity
  linarith only [h',h₁,mul_le_mul_of_nonneg_left h₃ hD,
    mul_lt_mul_of_pos_right hk' h₄,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h₄.le]

set_option maxHeartbeats 800000 in
lemma all_positive (h₀ : H1) (h₁ : H2) (r : ℕ → ℕ)
    (hr : ∀ s, s ≤ 2*r s ∧ a (r s*r s+s)=1)
    (C : ℕ) (miss : ∀ t, r t+(C+1) ≠ t) : False := by
  obtain ⟨x,hx,hlist,energy⟩ := h₁
  let F (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2
  let E (n : ℕ) := ∑ i ∈ range n, ((x i:ℝ)-Real.sqrt 2*i)^2
  have hv := variation_small x E F (fun _ => rfl) (fun _ => rfl) energy
  let U (i : ℕ) := i ≤ r i
  let f (i : ℕ) := r i-i+(C+1)
  let d (i : ℕ) := r (x i)-x i
  have hu (s : ℕ) : U s ↔ ∃ i, x i=s := by
    rw [hlist]
    constructor
    · intro h
      change s ≤ r s at h
      refine ⟨r s-s,?_⟩
      rw [label_cell,Nat.add_sub_of_le h]
      exact (hr s).2
    rintro ⟨j,h⟩
    rw [label_cell] at h
    have := actual_left_injective (hr s).1 (by omega : s ≤ 2*(s+j))
      ((hr s).2.trans h.symm)
    change s ≤ r s
    omega
  have ux (i : ℕ) : U (x i) := (hu _).mpr ⟨i,rfl⟩
  have hf (i : ℕ) (h : U i) : i+f i=r i+(C+1) := by
    dsimp [U] at h
    dsimp [f]
    omega
  have fi : Set.InjOn f {i | U i} := by
    intro i hi j hj he
    have := hf i hi
    have := hf j hj
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  have ci : Set.InjOn (fun i => i+f i) {i | U i} := by
    intro i hi j hj he
    have := hf i hi
    have := hf j hj
    dsimp at he
    exact row_inj_Y r hr (show r i=r j by omega)
  have vi : Set.InjOn (fun i => i+2*f i) {i | U i} := by
    intro i hi j hj he
    have := hf i hi
    have := hf j hj
    dsimp at he
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  obtain ⟨H,tail⟩ := positive_tail r hr C miss U (fun _ => Iff.rfl) f hf
  rcases weight_alternative U f H C ci vi tail with ⟨B,h⟩|⟨B,h⟩
  · obtain ⟨K,_,budget⟩ := hv (1/8) (by norm_num)
    refine crowded_case C B U x f K ?_ hx.injective ux fi
      (fun i _ => by dsimp [f]; omega) h
    intro n
    exact ((le_abs_self _).trans (var_bound F (by simp [F]) n n le_rfl)).trans (budget n)
  have di : Function.Injective d := by
    intro i j he
    exact hx.injective (fi (ux i) (ux j) (congrArg (fun t => t+(C+1)) he))
  have hd (i : ℕ) : r (x i)=x i+d i := (Nat.add_sub_of_le (ux i)).symm
  let Q (n : ℕ) := 2*(∑ i ∈ range n, (d i:ℝ))+n-(n:ℝ)^2
  obtain ⟨hq,order⟩ := cost_of_order h₀ r hr x d hx di hd
    (fun i => (hu i).mp) E Q (fun _ => rfl) (fun _ => rfl) energy
  exact sparse_case C B x d f F Q (fun _ => rfl) (fun _ => rfl) hv
    (fun _ => rfl) hq order (sparse_prefix U f x hx hu C B h)

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H1 := by
  intro h₀ h₁ c hc
  choose r hr using fun t => actual_left_rays t 1
  let C := c.toNat-1
  have hit : ∃ t, r t+(C+1)=t := by
    by_contra! miss
    exact all_positive h₀ h₁ r hr C miss
  obtain ⟨t,ht⟩ := hit
  exact occurs_at_Y r hr c t (by dsimp [C] at ht; omega)

end OMA.R_oeis_a286297_R1_H2_R1_H1_R1
