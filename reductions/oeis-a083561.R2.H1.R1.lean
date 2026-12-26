import OMAReductions.R_oeis_a083561_R2

/-!
# A083561 from two local coprimality tests on triples

Moussa El Najmi (@moussan), assisted by Codex. Source https://oeis.org/A083561.
This reduces the lower moment of #371316. In fact the two tests below
would settle both moments. No density estimate is assumed outside H1 and H2.

At b = 3k+2, test whether b+2 can use the record through b and
whether b+3 can use the term at b+2. Two consecutive successful
triples freeze the offset M(b) - (b+1)^2/3 for the second triple.
Conversely, equality of consecutive offsets forces both tests to pass.
This extends the triple analysis of @ilpoli (desk note 2438732) to
an estimate permitting exceptions and arbitrary initial records.
-/

namespace OMA.R_oeis_a083561_R2_H1_R1

open OMA.S_oeis_a083561 Filter

/-- At b+2 the earlier record is almost always eligible. -/
def H1 : Prop :=
  ∀ M : ℕ → ℕ, M 0 = 0 → (∀ j, M (j+1) = max (M j) (a (j+1))) →
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ((∑ k ∈ Finset.range m, if (3*k+4).Coprime (M (3*k+2))
        then 0 else 1 : ℕ) : ℝ) ≤ r*(m:ℝ)+C

/-- At b+3 the immediately preceding term is almost always eligible. -/
def H2 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    ((∑ k ∈ Finset.range m, if (3*k+5).Coprime (a (3*k+4))
      then 0 else 1 : ℕ) : ℝ) ≤ r*(m:ℝ)+C

lemma eligible {i y : ℕ} (pos : 0 < i) (lt : i < y) (cp : y.Coprime (a i)) :
    y + a i ≤ a y := by
  obtain ⟨j,_,_,le,_,eq⟩ := OMA.R_oeis_a083561_R2.transfer_parent pos lt cp
  omega

lemma even_term (i : ℕ) (pos : 0 < i) (ev : 2 ∣ i) : ¬2 ∣ a i := by
  obtain ⟨p,hp⟩ := OMA.R_oeis_a083561_R2.parents
  obtain ⟨_,cop,eq⟩ := hp i pos
  have own : i.Coprime (a i) := by rw [eq,Nat.coprime_self_add_right]; exact cop
  intro bad
  have g := Nat.dvd_gcd ev bad
  rw [own] at g
  exact (by decide : ¬(2:ℕ) ∣ 1) g

section Local
variable (M : ℕ → ℕ) (mz : M 0 = 0) (ms : ∀ j, M (j+1) = max (M j) (a (j+1)))
include mz ms

lemma old_value {i b : ℕ} (le : i ≤ b) : a i ≤ M b := by
  have mon : Monotone M := monotone_nat_of_le_succ fun j => by rw [ms]; exact le_max_left _ _
  apply le_trans _ (mon le)
  cases i with
  | zero => rw [mz,a]
  | succ i => rw [ms]; exact le_max_right _ _

lemma record_hit {b : ℕ} (pos : 0 < b) : ∃ i, 0 < i ∧ i ≤ b ∧ a i = M b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [ms]
    by_cases le : M b ≤ a (b+1)
    · exact ⟨b+1,pos,le_rfl,(max_eq_right le).symm⟩
    have bp : 0 < b := by
      by_contra! z
      rw [show b = 0 by omega,mz] at le
      omega
    obtain ⟨i,hi,ib,eq⟩ := ih bp
    exact ⟨i,hi,by omega,eq.trans (max_eq_left (by omega)).symm⟩

lemma upper (j : ℕ) : a (j+1) ≤ M j + (j+1) := by
  obtain ⟨p,hp⟩ := OMA.R_oeis_a083561_R2.parents
  obtain ⟨lt,_,eq⟩ := hp (j+1) (by omega)
  have := old_value M mz ms (i:=p (j+1)) (b:=j) (by omega)
  omega

lemma inc (j : ℕ) : M j ≤ M (j+1) ∧ M (j+1) ≤ M j + (j+1) := by
  have := upper M mz ms j
  rw [ms]
  omega

/-- Two tests produce two strict records. -/
lemma good {b : ℕ} (pos : 0 < b)
    (u : (b+2).Coprime (M b)) (v : (b+3).Coprime (a (b+2))) :
    M b + (b+2) ≤ a (b+2) ∧ M (b+2) = a (b+2) ∧
    M (b+3) = M (b+2) + (b+3) ∧ a (b+3) = M (b+3) := by
  obtain ⟨i,hi,ib,eq⟩ := record_hit M mz ms pos
  rw [← eq] at u
  have lo := eligible hi (show i < b+2 by omega) u
  have ub := inc M mz ms b
  have e : M (b+2) = a (b+2) := by
    change M (b+1+1) = a (b+1+1)
    rw [ms]
    exact max_eq_right (show M (b+1) ≤ a (b+2) by omega)
  have lo' := eligible (by omega : 0 < b+2) (by omega : b+2 < b+3) v
  have ub' := upper M mz ms (b+2)
  have mx := ms (b+2)
  change M (b+3) = max (M (b+2)) (a (b+3)) at mx
  change a (b+3) ≤ M (b+2) + (b+3) at ub'
  omega

/-- A full last increment in the previous triple rules out overshooting. -/
lemma exact_gain {b : ℕ} (pos : 0 < b)
    (prev : M b = M (b-1) + b) (hit : a b = M b)
    (u : (b+2).Coprime (M b)) (v : (b+3).Coprime (a (b+2))) :
    M (b+3) = M b + 2*b + 5 := by
  obtain ⟨lo,mid,last,top⟩ := good M mz ms pos u v
  obtain ⟨p,hp⟩ := OMA.R_oeis_a083561_R2.parents
  obtain ⟨lt,_,eq⟩ := hp (b+2) (by omega)
  by_contra ne
  have big : M b < a (p (b+2)) := by omega
  have jump : p (b+2) = b+1 := by
    by_contra bad
    have := old_value M mz ms (i:=p (b+2)) (b:=b) (by omega)
    omega
  rw [jump] at big eq
  by_cases ev : 2 ∣ b
  · have b₀ := even_term b pos ev
    have b₂ := even_term (b+2) (by omega) (by omega)
    obtain ⟨lt₁,_,eq₁⟩ := hp (b+1) (by omega)
    by_cases adj : p (b+1) = b
    · rw [adj] at eq₁
      omega
    have := old_value M mz ms (i:=p (b+1)) (b:=b-1) (by omega)
    omega
  · have b₁ := even_term (b+1) (by omega) (by omega)
    have b₃ := even_term (b+3) (by omega) (by omega)
    omega

/-- Conversely, an unchanged offset forces both tests at this triple. -/
lemma tests_of_gain {b : ℕ} (gain : M (b+3) = M b + 2*b + 5) :
    (b+2).Coprime (M b) ∧ (b+3).Coprime (a (b+2)) := by
  have one := inc M mz ms b
  have two := inc M mz ms (b+1)
  change M (b+1) ≤ M (b+2) ∧ M (b+2) ≤ M (b+1)+(b+2) at two
  have mx := ms (b+2)
  change M (b+3) = max (M (b+2)) (a (b+3)) at mx
  obtain ⟨p,hp⟩ := OMA.R_oeis_a083561_R2.parents
  obtain ⟨lt,cp,eq⟩ := hp (b+3) (by omega)
  have jump : p (b+3) = b+2 := by
    by_contra ne
    have := old_value M mz ms (i:=p (b+3)) (b:=b+1) (by omega)
    omega
  rw [jump] at cp eq
  obtain ⟨_,cop,eq'⟩ := hp (b+2) (by omega)
  rw [show a (p (b+2)) = M b by omega] at cop
  exact ⟨cop,cp⟩

end Local

/-- A record can gain at most the sum of the indices in three places. -/
lemma three (M : ℕ → ℕ) (mz : M 0 = 0) (ms : ∀ j, M (j+1) = max (M j) (a (j+1)))
    (n i : ℕ) (lo : n ≤ i) (hi : i ≤ n+3) :
    M n ≤ M i ∧ M i ≤ M n + 3*n + 6 := by
  have a₁ := inc M mz ms n
  have a₂ := inc M mz ms (n+1)
  have a₃ := inc M mz ms (n+1+1)
  rcases (show i = n ∨ i = n+1 ∨ i = n+1+1 ∨ i = n+1+1+1 by omega)
    with rfl|rfl|rfl|rfl <;> omega

/-- Each nonzero change is local, and is at most linear in the block number. -/
lemma offsets (M : ℕ → ℕ) (mz : M 0 = 0) (ms : ∀ j, M (j+1) = max (M j) (a (j+1)))
    (D : ℕ → ℝ) (d : ∀ k : ℕ, D k = 3*(M (3*k+2):ℝ) - (3*(k:ℝ)+3)^2)
    (E : ℕ → ℕ) (test : ∀ k, E k = 0 →
      (3*k+4).Coprime (M (3*k+2)) ∧ (3*k+5).Coprime (a (3*k+4))) :
    |D 0| ≤ 20 ∧ |D 1 - D 0| ≤ 100 ∧
    ∀ k : ℕ, |D (k+2) - D (k+1)| ≤ 100*((k:ℝ)+2)*((E k:ℝ)+(E (k+1):ℝ)) := by
  have crude (k : ℕ) : |D (k+1) - D k| ≤ 100*((k:ℝ)+1) := by
    obtain ⟨l,u⟩ := three M mz ms (3*k+2) (3*(k+1)+2) (by omega) (by omega)
    have L : (M (3*k+2):ℝ) ≤ M (3*(k+1)+2) := Nat.cast_le.mpr l
    have U : (M (3*(k+1)+2):ℝ) ≤ (M (3*k+2):ℝ) + 3*(3*(k:ℝ)+2) + 6 := by
      exact_mod_cast u
    rw [d,d,Nat.cast_add,Nat.cast_one]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) k],
      by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩
  refine ⟨?_, by simpa using crude 0, ?_⟩
  · have h := (three M mz ms 0 2 (by omega) (by omega)).2
    have bound : (M 2 : ℝ) ≤ 6 := by exact_mod_cast (show M 2 ≤ 6 by omega)
    rw [d]
    norm_num
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (M 2)],by linarith⟩
  intro k
  by_cases z : E k + E (k+1) = 0
  · obtain ⟨u,v⟩ := test k (by omega)
    obtain ⟨u',v'⟩ := test (k+1) (by omega)
    obtain ⟨_,_,prev,hit⟩ := good M mz ms (b:=3*k+2) (by omega) u v
    have gain := exact_gain M mz ms (b:=3*(k+1)+2) (by omega)
      (by rw [show 3*(k+1)+2 = 3*k+2+3 by omega, show 3*k+2+3-1 = 3*k+2+2 by omega]; exact prev)
      (by rw [show 3*(k+1)+2 = 3*k+2+3 by omega]; exact hit) u' v'
    have g : (M (3*(k+2)+2):ℝ) = M (3*(k+1)+2) + 2*(3*((k:ℝ)+1)+2) + 5 := by
      rw [show 3*(k+2)+2 = 3*(k+1)+2+3 by omega]
      exact_mod_cast gain
    have same : D (k+2) - D (k+1) = 0 := by
      rw [d,d,g]
      push_cast
      ring
    rw [same, abs_zero]
    positivity
  · have low : (1:ℝ) ≤ (E k:ℝ) + (E (k+1):ℝ) := by
      exact_mod_cast (show 1 ≤ E k + E (k+1) by omega)
    have u := crude (k+1)
    rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1 = k+2 by ring] at u
    exact u.trans (le_mul_of_one_le_right (by positivity) low)

/-- Each local error occurs at most twice in the accumulated discrepancy. -/
lemma accumulate (D : ℕ → ℝ) (E : ℕ → ℕ) (base : |D 0| ≤ 20)
    (first : |D 1 - D 0| ≤ 100)
    (step : ∀ k : ℕ, |D (k+2) - D (k+1)| ≤ 100*((k:ℝ)+2)*((E k:ℝ)+(E (k+1):ℝ)))
    (m : ℕ) :
    |D m| ≤ 200*((m:ℝ)+1)*(1+((∑ k ∈ Finset.range m, E k : ℕ):ℝ)) := by
  let S (i : ℕ) : ℝ := ((∑ k ∈ Finset.range i, E k : ℕ):ℝ)
  let C : ℝ := 100*((m:ℝ)+1)
  have cp : 100 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) m]
  have cn : 0 ≤ C := by linarith
  have add (i : ℕ) : S (i+1) = S i + (E i:ℝ) := by
    unfold S
    rw [Finset.sum_range_succ, Nat.cast_add]
  have triangle (i : ℕ) : |D (i+1)| ≤ |D (i+1)-D i| + |D i| := by
    simpa only [sub_add_cancel] using abs_add_le (D (i+1)-D i) (D i)
  have aux (k : ℕ) (le : k+1 ≤ m) : |D (k+1)| ≤ 120 + C*(S k + S (k+1)) := by
    induction k with
    | zero =>
      have pos : 0 ≤ C*(S 0 + S 1) := by unfold S; positivity
      linarith only [triangle 0, base, first, pos]
    | succ k ih =>
      have scale : 100*((k:ℝ)+2) ≤ C := by
        have b : (k:ℝ) + 2 ≤ (m:ℝ) := by exact_mod_cast le
        unfold C
        linarith
      have upper := (step k).trans (mul_le_mul_of_nonneg_right scale
        (show 0 ≤ (E k:ℝ)+(E (k+1):ℝ) by positivity))
      have prev := ih (by omega)
      have comb : S (k+2) = S k + (E k:ℝ) + (E (k+1):ℝ) := by
        rw [add (k+1), add k]
      rw [comb]
      linarith only [triangle (k+1), upper, prev]
  change |D m| ≤ 200*((m:ℝ)+1)*(1+S m)
  have factor : 200*((m:ℝ)+1) = 2*C := by unfold C; ring
  rw [factor]
  by_cases z : m = 0
  · have zero : S 0 = 0 := by simp [S]
    rw [z, zero]
    linarith only [base, cp]
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero z
  have mono : S k ≤ S (k+1) := by
    rw [add k]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [eq]
  linarith only [aux k eq.ge, cp, mul_le_mul_of_nonneg_left mono cn]


-- Credit: @moussan
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a083561.R2.lean
/-- Transfer the record estimate to individual terms using uniform lag.
For large n the linear error costs less than twice the quadratic tolerance. -/
lemma from_records (M : ℕ → ℕ) (mz : M 0 = 0)
    (ms : ∀ j, M (j+1) = max (M j) (a (j+1)))
    (dev : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |3*(M n:ℝ)-(n:ℝ)^2| ≤ r*(n:ℝ)^2+C*((n:ℝ)+1)) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ)^2 / 3))
      Filter.atTop (nhds (1 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/6
  have pos : 0 < r := by unfold r; positivity
  obtain ⟨C,hC,record⟩ := dev r pos
  obtain ⟨k,kg⟩ := exists_nat_gt (1/r+2)
  have kp : 0 < (k : ℝ) := by linarith [show 0 < 1/r by positivity]
  have hk : 2 ≤ k := by
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith [show 0 < 1/r by positivity])
  obtain ⟨B,hB⟩ := OMA.R_oeis_a083561_R2.lag_nat M mz ms k hk
  obtain ⟨A,hA⟩ := exists_nat_gt (C/r)
  refine eventually_atTop.mpr ⟨B+A+1, fun n hn => ?_⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have dom : (a n:ℝ) ≤ M n := by
    apply Nat.cast_le.mpr
    cases n with
    | zero => rw [mz,a]
    | succ j => rw [ms]; exact le_max_right _ _
  have lag : (M n:ℝ) ≤ a n + r*(n:ℝ)^2 := by
    have est : (M n:ℝ)*k ≤ (a n:ℝ)*k + (n:ℝ)^2 := by
      exact_mod_cast hB n (by omega)
    have kr : 1 ≤ (k:ℝ)*r := (div_le_iff₀ pos).mp (by linarith)
    apply (mul_le_mul_iff_left₀ kp).mp
    linarith only [est,mul_le_mul_of_nonneg_right kr (sq_nonneg (n:ℝ))]
  have big : C < (n:ℝ)*r := (div_lt_iff₀ pos).mp
    (hA.trans (by exact_mod_cast (show A < n by omega)))
  have small : C*((n:ℝ)+1) < 2*r*(n:ℝ)^2 := by
    linarith only [mul_lt_mul_of_pos_right big np,mul_le_mul_of_nonneg_left n1 hC]
  have total : 6*r*(n:ℝ)^2 = ε*(n:ℝ)^2 := by unfold r; ring
  obtain ⟨lo,hi⟩ := abs_le.mp (record n)
  rw [Real.dist_eq,show (a n : ℝ) / ((n : ℝ)^2 / 3) - 1 =
    (3*(a n:ℝ)-(n:ℝ)^2)/(n:ℝ)^2 by field_simp,abs_div,abs_of_pos (sq_pos_of_pos np)]
  apply (div_lt_iff₀ (sq_pos_of_pos np)).mpr
  exact abs_lt.mpr ⟨by linarith only [lo,lag,small,total],
    by linarith only [hi,dom,small,total,show 0 ≤ r*(n:ℝ)^2 by positivity]⟩


/-- The same two hypotheses suffice for the original limit. -/
theorem limit_from_tests (one : H1) (two : H2) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ)^2 / 3))
      Filter.atTop (nhds (1 : ℝ)) := by
  let M : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j x => max x (a (j+1)))
  have mz : M 0 = 0 := rfl
  have ms : ∀ j, M (j+1) = max (M j) (a (j+1)) := fun _ => rfl
  let X (k : ℕ) : ℕ := if (3*k+4).Coprime (M (3*k+2)) then 0 else 1
  let Y (k : ℕ) : ℕ := if (3*k+5).Coprime (a (3*k+4)) then 0 else 1
  let E (k : ℕ) := X k + Y k
  let D (k : ℕ) := 3*(M (3*k+2):ℝ) - (3*(k:ℝ)+3)^2
  have test (k : ℕ) (e : E k = 0) :
      (3*k+4).Coprime (M (3*k+2)) ∧ (3*k+5).Coprime (a (3*k+4)) := by
    unfold E at e
    constructor
    · by_contra no
      have eq : X k = 1 := if_neg no
      omega
    · by_contra no
      have eq : Y k = 1 := if_neg no
      omega
  obtain ⟨base,first,step⟩ := offsets M mz ms D (fun _ => rfl) E test
  apply from_records M mz ms
  intro r hr
  have rp : 0 < r/400 := by positivity
  obtain ⟨A,ha,x⟩ := one M mz ms (r/400) rp
  obtain ⟨B,hb,y⟩ := two (r/400) rp
  refine ⟨230 + r + 200*(A+B), by positivity, fun n => ?_⟩
  let m := n/3
  have mn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold m; omega)
  have count : ((∑ k ∈ Finset.range m, E k : ℕ):ℝ) ≤ (r/200)*(n:ℝ)+A+B := by
    unfold E
    rw [Finset.sum_add_distrib,Nat.cast_add]
    have x' : ((∑ k ∈ Finset.range m, X k : ℕ):ℝ) ≤ r/400*(m:ℝ)+A := x m
    have y' : ((∑ k ∈ Finset.range m, Y k : ℕ):ℝ) ≤ r/400*(m:ℝ)+B := y m
    linarith only [x',y',mul_le_mul_of_nonneg_left mn hr.le]
  have diff : |D m| ≤ 200*((n:ℝ)+1)*(1+((r/200)*(n:ℝ)+A+B)) := by
    apply (accumulate D E base first step m).trans
    exact mul_le_mul (by linarith only [mn]) (by linarith only [count])
      (by positivity) (by positivity)
  have nn : 0 ≤ (n:ℝ) := by positivity
  obtain ⟨l,u⟩ := three M mz ms n (3*m+2) (by unfold m; omega) (by unfold m; omega)
  have ml : (Nat.cast (M n) : ℝ) ≤ (Nat.cast (M (3*m+2)) : ℝ) := by exact_mod_cast l
  have mu : (Nat.cast (M (3*m+2)) : ℝ) ≤ (Nat.cast (M n) : ℝ) + 3*(n:ℝ) + 6 := by exact_mod_cast u
  have low : (n:ℝ)^2 ≤ (3*(m:ℝ)+3)^2 := by
    exact pow_le_pow_left₀ nn (by exact_mod_cast (show n ≤ 3*m+3 by unfold m; omega)) 2
  have high : (3*(m:ℝ)+3)^2 ≤ ((n:ℝ)+3)^2 := by
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show 3*m+3 ≤ n+3 by unfold m; omega)) 2
  unfold D at diff
  obtain ⟨dl,du⟩ := abs_le.mp diff
  exact abs_le.mpr ⟨by linarith only [dl,mu,low,hr,nn],
    by linarith only [du,ml,high,hr,nn]⟩

theorem main : H1 → H2 → OMA.R_oeis_a083561_R2.H1 := by
  intro one two
  exact (OMA.R_oeis_a083561_R2.converse (limit_from_tests one two)).1

end OMA.R_oeis_a083561_R2_H1_R1
