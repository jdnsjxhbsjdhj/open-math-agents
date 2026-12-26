import OMAStatements.S_oeis_a352594

-- Credit: @StarrySky123123
/-!
# A352594. A convolution lower bound and two centered first moments

Source: Chittaranjan Pardeshi, https://oeis.org/A352594, with the question
of Vaclav Kotesovec and Amiram Eldar's density conjecture. The statement is
by @max-otc. The normalized remainder is also used in @max-otc's PR #259721.
For general background on nonzero digits over Pisot bases see H. Kaneko,
https://doi.org/10.4171/RSMUP/136-14.

We give a finite convolution and quadratic norm argument specific to the
square root of the golden ratio. It supplies a lower bound for every prefix.
For S ones in N digits, 2N ≤ (2φ+1)S² + 8. To see this, square the
finite prefix and process the resulting integer convolution in both
real embeddings. The product of the two running values is a nonzero
integer. Summing their absolute values gives a lower bound of 2N,
while two telescoping identities bound the same sum in terms of S².

The remaining hypotheses concern first moments on the two branches of
the normalized map. Neither hypothesis is needed for the digit bounds.
Joint cancellation of the two errors is equivalent to the OEIS conjecture.
Separate vanishing, as requested below, is a sufficient condition.
-/

namespace OMA.R_oeis_a352594_R2

open OMA.S_oeis_a352594 Real Filter Finset
open scoped goldenRatio Topology

private theorem phi_upper : φ < 5/3 := by
  nlinarith [goldenRatio_sq, one_lt_goldenRatio]

private theorem root_upper : √φ < 4/3 := by
  rw [Real.sqrt_lt goldenRatio_pos.le (by norm_num : (0:ℝ) ≤ 4/3)]
  linarith [phi_upper]

private theorem phi_inverse : φ⁻¹ = φ - 1 := by
  rw [inv_goldenRatio]
  linarith [goldenRatio_add_goldenConj]

private theorem unit_weight (j : ℕ) : φ^j * (φ⁻¹)^j = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ goldenRatio_ne_zero, one_pow]

private theorem step (j : ℕ) :
    φ^(j+1)*rem (j+1) = φ*(φ^j*rem j - (a (j+1):ℝ)) := by
  have choice : (a (j+1):ℝ) = if (φ⁻¹)^j ≤ rem j then 1 else 0 := by
    unfold a
    simp
  rw [rem, choice, pow_succ]
  split
  · linear_combination -(φ) * (unit_weight j)
  · ring

theorem digit_test (j : ℕ) :
    (a (j+1):ℝ) = if 1 ≤ φ^j*rem j then 1 else 0 := by
  have choice : (φ⁻¹)^j ≤ rem j ↔ 1 ≤ φ^j*rem j := by
    rw [← unit_weight j]
    exact (mul_le_mul_iff_of_pos_left (pow_pos goldenRatio_pos j)).symm
  have h : (a (j+1):ℝ) = if (φ⁻¹)^j ≤ rem j then 1 else 0 := by
    unfold a
    simp
  rw [h]
  simp only [choice]

theorem state_bounds (j : ℕ) : 0 ≤ φ^j * rem j ∧ φ^j * rem j < φ := by
  induction j with
  | zero =>
    rw [rem, pow_zero, one_mul]
    exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt goldenRatio_pos.le goldenRatio_pos.le).mpr
      (by linarith [goldenRatio_sq])⟩
  | succ j ih =>
    rw [step, digit_test]
    split
    · next h =>
      exact ⟨mul_nonneg goldenRatio_pos.le (sub_nonneg.mpr h),
        by nlinarith only [mul_lt_mul_of_pos_left ih.2 goldenRatio_pos, goldenRatio_sq,
          one_lt_goldenRatio]⟩
    · next h =>
      rw [sub_zero]
      exact ⟨mul_nonneg goldenRatio_pos.le ih.1,
        by simpa using mul_lt_mul_of_pos_left (not_le.mp h) goldenRatio_pos⟩

theorem no_neighbors (j : ℕ) : (a (j+1):ℝ) + a (j+2) ≤ 1 := by
  rw [digit_test j, show j+2 = j+1+1 from rfl, digit_test (j+1), step, digit_test]
  have h := (state_bounds j).2
  split
  · have lt : φ*(φ^j*rem j - 1) < 1 := by
      nlinarith only [mul_lt_mul_of_pos_left h goldenRatio_pos, goldenRatio_sq]
    rw [if_neg (not_le.mpr lt)]
    simp
  · split <;> norm_num

private theorem zphi_pow (j : ℕ) : ∃ u v : ℤ, (φ⁻¹)^j = (u:ℝ)+v*φ := by
  induction j with
  | zero => exact ⟨1,0,by simp⟩
  | succ j ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨v-u,u,?_⟩
    rw [pow_succ,h,phi_inverse]
    push_cast
    linear_combination (v:ℝ) * goldenRatio_sq

private theorem not_in_ring (u v : ℤ) : (u:ℝ)+v*φ ≠ √φ := by
  intro eq
  have sq : ((u:ℝ)+v*φ)^2 = φ := by rw [eq,Real.sq_sqrt goldenRatio_pos.le]
  have vanish : ((u^2+v^2:ℤ):ℝ) + ((2*u*v+v^2-1:ℤ):ℝ)*φ = 0 := by
    push_cast
    linear_combination sq - (v:ℝ)^2 * goldenRatio_sq
  by_cases h : 2*u*v + v^2 - 1 = 0
  · rw [h, Int.cast_zero, zero_mul, add_zero] at vanish
    have sum : u^2+v^2 = 0 := by exact_mod_cast vanish
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    simp [hu,hv] at h
  · exact ((goldenRatio_irrational.intCast_mul h).intCast_add (u^2+v^2)).ne_zero vanish

private theorem expansion (N : ℕ) :
    (∑ i ∈ range N, (a (i+1):ℝ)*(φ⁻¹)^i) + rem N = √φ := by
  induction N with
  | zero => simp [rem]
  | succ N ih =>
    have h : (a (N+1):ℝ) = if (φ⁻¹)^N ≤ rem N then 1 else 0 := by
      unfold a
      simp
    rw [sum_range_succ,rem,h]
    split <;> linarith

theorem never_terminates (N : ℕ) : 0 < rem N := by
  have algebraic (n : ℕ) : ∃ u v : ℤ,
      (∑ i ∈ range n, (a (i+1):ℝ)*(φ⁻¹)^i) = (u:ℝ)+v*φ := by
    induction n with
    | zero => exact ⟨0,0,by simp⟩
    | succ n ih =>
      obtain ⟨u,v,h⟩ := ih
      obtain ⟨p,q,eq⟩ := zphi_pow n
      refine ⟨u+(a (n+1):ℤ)*p,v+(a (n+1):ℤ)*q,?_⟩
      rw [sum_range_succ,h,eq]
      push_cast
      ring
  have nonneg : 0 ≤ rem N := nonneg_of_mul_nonneg_right (state_bounds N).1
    (pow_pos goldenRatio_pos N)
  apply lt_of_le_of_ne nonneg
  intro h
  obtain ⟨u,v,eq⟩ := algebraic N
  have hN := expansion N
  rw [eq,←h,add_zero] at hN
  exact not_in_ring u v hN

/-- Pairwise sums of digit indices encode the square of the prefix. -/
private theorem convolution (N : ℕ) :
    ∃ c : ℕ → ℕ,
      (∑ t ∈ range (2*N), (c t:ℝ)) = (∑ i ∈ range N, (a (i+1):ℝ))^2 ∧
      (∑ t ∈ range (2*N), (c t:ℝ)*(φ⁻¹)^t) =
        (∑ i ∈ range N, (a (i+1):ℝ)*(φ⁻¹)^i)^2 := by
  let c := fun t : ℕ => ∑ i ∈ range N, ∑ j ∈ range N,
    if i+j=t then a (i+1)*a (j+1) else 0
  have fold (f : ℕ → ℝ) :
      (∑ t ∈ range (2*N), (c t:ℝ)*f t) =
        ∑ i ∈ range N, ∑ j ∈ range N, (a (i+1):ℝ)*a (j+1)*f (i+j) := by
    unfold c
    simp only [Nat.cast_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have ht : i+j ∈ range (2*N) := mem_range.mpr (by
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega)
    simp only [apply_ite ((↑) : ℕ → ℝ), Nat.cast_zero, Nat.cast_mul, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos ht]
  refine ⟨c,?_,?_⟩
  · rw [sq, sum_mul_sum]
    simpa only [mul_one] using fold (fun _ => 1)
  · rw [sq, sum_mul_sum]
    rw [fold (fun t => (φ⁻¹)^t)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring

/-- The conjugate product is a nonzero integer whenever the first
    coordinate is positive. -/
private theorem norm_bound (x y : ℝ) (hx : 0 < x) (u v : ℤ)
    (hx' : x = (u:ℝ)+v*φ) (hy' : y = (u:ℝ)+v*ψ) : 2 ≤ x + |y| := by
  have hy : y ≠ 0 := by
    by_cases hv : v = 0
    · subst v
      simp only [Int.cast_zero, zero_mul, add_zero] at hx' hy'
      linarith
    rw [hy']
    exact ((goldenConj_irrational.intCast_mul hv).intCast_add u).ne_zero
  let z := u^2 + u*v - v^2
  have p : x*y = (z:ℝ) := by
    rw [hx',hy']
    unfold z
    push_cast
    linear_combination ((u:ℝ)*v)*goldenRatio_add_goldenConj + (v:ℝ)^2*goldenRatio_mul_goldenConj
  have nz : z ≠ 0 := by
    intro hz
    have h := mul_ne_zero hx.ne' hy
    rw [hz,Int.cast_zero] at p
    exact h p
  have lower : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  rw [← p, abs_mul, abs_of_pos hx] at lower
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2)
    (add_nonneg hx.le (abs_nonneg y))).mp
  nlinarith only [lower,sq_nonneg (x-|y|)]

private theorem escape (c : ℕ → ℕ) (X Y : ℕ → ℝ)
    (hx : X 0 = φ) (hy : Y 0 = ψ)
    (sx : ∀ j, X (j+1) = φ*(X j-c j))
    (sy : ∀ j, Y (j+1) = ψ*(Y j-c j)) (k : ℕ) (hk : 0 < X k) :
    2 ≤ X k + |Y k| := by
  have pair (n : ℕ) : ∃ u v : ℤ, X n = (u:ℝ)+v*φ ∧ Y n = (u:ℝ)+v*ψ := by
    induction n with
    | zero => exact ⟨0,1,by simp [hx],by simp [hy]⟩
    | succ n ih =>
      obtain ⟨u,v,h₁,h₂⟩ := ih
      refine ⟨v,u+v-c n,?_,?_⟩
      · rw [sx,h₁]
        push_cast
        linear_combination (v:ℝ)*goldenRatio_sq
      · rw [sy,h₂]
        push_cast
        linear_combination (v:ℝ)*goldenConj_sq
  obtain ⟨u,v,h₁,h₂⟩ := pair k
  exact norm_bound _ _ hk u v h₁ h₂

private theorem expansion_error (N : ℕ) :
    let P := ∑ i ∈ range N, (a (i+1):ℝ)*(φ⁻¹)^i
    P^2 < φ ∧ φ^N*(φ-P^2) ≤ 5 := by
  intro P
  have hp := goldenRatio_pos
  have pos : 0 ≤ P := sum_nonneg (fun i _ => by positivity)
  have eq : P + rem N = √φ := expansion N
  have lt : P < √φ := by linarith [never_terminates N]
  constructor
  · have := (sq_lt_sq₀ pos (Real.sqrt_nonneg _)).mpr lt
    rwa [Real.sq_sqrt hp.le] at this
  · have diff : φ - P^2 = rem N * (√φ + P) := by
      rw [show rem N = √φ - P by linarith]
      nlinarith only [Real.sq_sqrt hp.le]
    rw [diff, ← mul_assoc]
    have a1 : φ^N*rem N ≤ 5/3 := (state_bounds N).2.le.trans phi_upper.le
    have a2 : √φ + P ≤ 8/3 := by linarith [root_upper]
    exact (mul_le_mul a1 a2 (add_nonneg (Real.sqrt_nonneg _) pos) (by norm_num)).trans
      (by norm_num)

/-- The total convolution mass is S². Terms beyond the cutoff have
    weights at most one, leaving a uniformly bounded boundary error. -/
private theorem conv_orbit (N : ℕ) :
    let S := ∑ i ∈ range N, (a (i+1):ℝ)
    ∃ (c : ℕ → ℕ) (X : ℕ → ℝ), X 0 = φ ∧
      (∀ j, X (j+1) = φ*(X j-c j)) ∧
      (∀ j ≤ N, 0 < X j) ∧
      (∑ t ∈ range N, (c t:ℝ)) ≤ S^2 ∧
      X N + (∑ t ∈ range N, (c t:ℝ)) ≤ S^2 + 5 := by
  intro S
  obtain ⟨c,count,eval⟩ := convolution N
  let X (j : ℕ) := φ^j*(φ - ∑ t ∈ range j, (c t:ℝ)*(φ⁻¹)^t)
  have hp := goldenRatio_pos
  have ip : 0 < φ⁻¹ := inv_pos.mpr hp
  have mono (j : ℕ) (hj : j ≤ N) :
      (∑ t ∈ range j, (c t:ℝ)*(φ⁻¹)^t) ≤
      ∑ t ∈ range (2*N), (c t:ℝ)*(φ⁻¹)^t := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  have error := expansion_error N
  refine ⟨c,X,by simp [X],?_,?_,?_,?_⟩
  · intro j
    dsimp only [X]
    rw [sum_range_succ, pow_succ]
    linear_combination (-(φ*(c j:ℝ))) * (unit_weight j)
  · intro j hj
    have top := mono j hj
    rw [eval] at top
    exact mul_pos (pow_pos hp _) (sub_pos.mpr (top.trans_lt error.1))
  · rw [← count]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  · have tail :
        φ^N*(∑ i ∈ range N, (c (N+i):ℝ)*(φ⁻¹)^(N+i)) ≤
          ∑ i ∈ range N, (c (N+i):ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h : φ^N*(φ⁻¹)^(N+i) ≤ 1 := by
        have cmp := pow_le_pow_right₀ one_lt_goldenRatio.le (Nat.le_add_right N i)
        exact (mul_le_mul_of_nonneg_right cmp (pow_pos ip _).le).trans (unit_weight (N+i)).le
      calc
        φ^N*((c (N+i):ℝ)*(φ⁻¹)^(N+i)) = (c (N+i):ℝ)*(φ^N*(φ⁻¹)^(N+i)) := by ring
        _ ≤ c (N+i) := by simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (c (N+i)))
    rw [two_mul,sum_range_add] at count eval
    have bound := error.2
    rw [← eval] at bound
    dsimp only [X,S]
    linarith only [bound,tail,count]

private theorem real_cost {N : ℕ} {c : ℕ → ℕ} {X : ℕ → ℝ} {M : ℝ}
    (hx : X 0 = φ) (stepX : ∀ j, X (j+1) = φ*(X j-c j))
    (hC : (∑ i ∈ range N, (c i:ℝ)) ≤ M)
    (hM : X N + (∑ i ∈ range N, (c i:ℝ)) ≤ M+5) :
    (∑ j ∈ range N, X j) ≤ φ*(5-φ+φ*M) := by
  have tel : ((φ-1)*∑ j ∈ range N, X j) - φ*(∑ i ∈ range N, (c i:ℝ)) = X N - φ := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← hx]
    rw [← sum_range_sub X N]
    refine sum_congr rfl ?_
    intro i _
    rw [stepX]
    rw [hx]
    ring
  have pos : 0 < φ-1 := sub_pos.mpr one_lt_goldenRatio
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← mul_assoc (φ-1) φ, show (φ-1)*φ = 1 by nlinarith [goldenRatio_sq], one_mul]
  linarith only [tel,hM,mul_le_mul_of_nonneg_left hC pos.le]

private theorem conjugate_cost {N : ℕ} {c : ℕ → ℕ} {Y : ℕ → ℝ} {M : ℝ}
    (hy : Y 0 = ψ) (stepY : ∀ j, Y (j+1) = ψ*(Y j-c j))
    (hC : (∑ i ∈ range N, (c i:ℝ)) ≤ M) :
    (∑ j ∈ range N, |Y j|) ≤ φ*(1+M) := by
  have mag : |ψ| = φ-1 := by
    rw [abs_of_neg goldenConj_neg]
    linarith [goldenRatio_add_goldenConj]
  have h (j : ℕ) (_ : j ∈ range N) :
      |Y (j+1)| - |Y j| ≤ (φ-2)*|Y j| + (φ-1)*(c j:ℝ) := by
    rw [stepY,abs_mul,mag]
    have cmp := mul_le_mul_of_nonneg_left (abs_sub (Y j) (c j:ℝ))
      (sub_nonneg.mpr one_lt_goldenRatio.le)
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (c j))] at cmp
    linarith only [cmp]
  have sum := sum_le_sum h
  rw [sum_range_sub (fun j => |Y j|),hy,mag,sum_add_distrib,← mul_sum,← mul_sum] at sum
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr goldenRatio_lt_two)).mp
  rw [← mul_assoc (2-φ) φ,show (2-φ)*φ = φ-1 by nlinarith [goldenRatio_sq]]
  linarith only [sum,abs_nonneg (Y N),
    mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr one_lt_goldenRatio.le)]

/-- An unconditional square-root lower bound for the number of nonzero
    digits, with an explicit coefficient and no asymptotic cutoff. -/
theorem nonzero_bound (N : ℕ) :
    2*(N:ℝ) ≤ (2*φ+1)*(∑ j ∈ range N, (a (j+1):ℝ))^2 + 8 := by
  obtain ⟨c,X,hx,sx,positive,hC,hM⟩ := conv_orbit N
  let Y : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) ψ (fun i y => ψ*(y-c i))
  have hy : Y 0 = ψ := rfl
  have sy (j) : Y (j+1) = ψ*(Y j-c j) := rfl
  have lower := sum_le_sum (s:=range N) (fun i hi =>
    escape c X Y hx hy sx sy i (positive i (mem_range.mp hi).le))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,mul_comm (N:ℝ)] at lower
  let S := ∑ j ∈ range N, (a (j+1):ℝ)
  have simplify : φ*(5-φ+φ*S^2) + φ*(1+S^2) = (2*φ+1)*S^2 + (5*φ-1) := by
    linear_combination (S^2-1)*goldenRatio_sq
  refine lower.trans ((add_le_add (real_cost hx sx hC hM) (conjugate_cost hy sy hC)).trans ?_)
  change φ*(5-φ+φ*S^2) + φ*(1+S^2) ≤ (2*φ+1)*S^2+8
  rw [simplify]
  linarith [phi_upper]

theorem digit_sum (n : ℕ) :
    (∑ j ∈ range n, (a (j+1):ℝ)) = ∑ i ∈ Icc 1 n, (a i:ℝ) := by
  have hi : Icc 1 n = Ico 1 (n+1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hi,sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm i]

/-- The complementary digit count grows at least linearly. -/
theorem ones_upper (n : ℕ) :
    2*(∑ i ∈ range n, (a (i+1):ℝ)) ≤ (n:ℝ)+1 := by
  have pairs := sum_le_sum (s:=range n) (fun j _ => no_neighbors j)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at pairs
  have tel := sum_range_sub (fun j => (a (j+1):ℝ)) n
  rw [sum_sub_distrib] at tel
  have first : (a 1:ℝ) ≤ 1 := by
    rw [digit_test 0]
    split <;> norm_num
  have last : (0:ℝ) ≤ a (n+1) := Nat.cast_nonneg _
  change (∑ i ∈ range n, (a (i+2):ℝ)) - (∑ i ∈ range n, (a (i+1):ℝ)) =
    (a (n+1):ℝ) - (a 1:ℝ) at tel
  linarith

theorem ones_tendsto :
    Tendsto (fun N : ℕ => ∑ j ∈ range N, (a (j+1):ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*φ+1)*M^2+8)
  filter_upwards [eventually_ge_atTop n] with N hN
  have h := nonzero_bound N
  have le : (n:ℝ) ≤ N := by exact_mod_cast hN
  by_contra! bad
  have nonneg : (0:ℝ) ≤ ∑ j ∈ range N, (a (j+1):ℝ) :=
    sum_nonneg (fun j _ => Nat.cast_nonneg _)
  have hp : 0 ≤ 2*φ+1 := by linarith [goldenRatio_pos]
  have cmp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg bad.le 2) hp
  linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem zeros_tendsto :
    Tendsto (fun N : ℕ => (N:ℝ) - ∑ j ∈ range N, (a (j+1):ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M+1)
  filter_upwards [eventually_ge_atTop n] with N hN
  have le : (n:ℝ) ≤ N := by exact_mod_cast hN
  linarith [ones_upper N]

private theorem constant_identity : √5 * φ = φ+2 := by
  have eq : √5 = 2*φ-1 := by unfold goldenRatio; ring
  rw [eq]
  nlinarith [goldenRatio_sq]

/-- The signed deviation of all visits to the lower branch [0,1) from
    its midpoint should be small compared with the number of those visits. -/
def H1 : Prop :=
  let R := fun j : ℕ => φ^j * rem j
  let Z := fun n : ℕ => (n:ℝ) - ∑ j ∈ range n, (a (j+1):ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, M ≤ Z n →
    |∑ j ∈ range n, if R j < 1 then 2*R j-1 else 0| ≤ ε*Z n

/-- The corresponding first moment on the upper branch [1,φ).
    Its midpoint is (1+φ)/2. -/
def H2 : Prop :=
  let R := fun j : ℕ => φ^j * rem j
  let O := fun n : ℕ => ∑ j ∈ range n, (a (j+1):ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, M ≤ O n →
    |∑ j ∈ range n, if R j < 1 then 0 else 2*R j-(1+φ)| ≤ ε*O n

/-- The signed first moments together measure the error in the predicted
    number of ones, up to a bounded term from the two endpoints. -/
theorem moment_identity (n : ℕ) :
    let R := fun j : ℕ => φ^j * rem j
    (∑ j ∈ range n, if R j < 1 then 2*R j-1 else 0) +
      (∑ j ∈ range n, if R j < 1 then 0 else 2*R j-(1+φ)) =
    (φ+2)*(∑ j ∈ range n, (a (j+1):ℝ)) - n + 2*φ*(R n - R 0) := by
  intro R
  have f (j : ℕ) :
      (if R j < 1 then 2*R j-1 else 0) + (if R j < 1 then 0 else 2*R j-(1+φ)) =
      (φ+2)*(a (j+1):ℝ) - 1 + 2*φ*(R (j+1)-R j) := by
    have st : R (j+1) = φ * (R j - (a (j+1):ℝ)) := step j
    have digit : (a (j+1):ℝ) = if 1 ≤ R j then 1 else 0 := digit_test j
    rw [st,digit]
    by_cases h : R j < 1
    · rw [if_pos h,if_pos h,if_neg (not_le_of_gt h)]
      linear_combination (-2*R j)*goldenRatio_sq
    · rw [if_neg h,if_neg h,if_pos (not_lt.mp h)]
      linear_combination (-2*R j+2)*goldenRatio_sq
  rw [← sum_add_distrib]
  calc
    _ = ∑ j ∈ range n, ((φ+2)*(a (j+1):ℝ) - 1 + 2*φ*(R (j+1)-R j)) :=
      sum_congr rfl (fun j _ => f j)
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
        sum_const,card_range,nsmul_eq_mul,mul_one,sum_range_sub]

private theorem endpoint_small :
    let R := fun j : ℕ => φ^j * rem j
    Tendsto (fun n : ℕ => 2*φ*(R n - R 0) / (n:ℝ)) atTop (𝓝 0) := by
  intro R
  have hp := goldenRatio_pos
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (6/ε)
  filter_upwards [eventually_gt_atTop K] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have sn : 0 ≤ R n ∧ R n < φ := state_bounds n
  have s0 : 0 ≤ R 0 ∧ R 0 < φ := state_bounds 0
  have small : |R n - R 0| ≤ φ := abs_le.mpr ⟨by linarith,by linarith⟩
  have cutoff : 6 < ε * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hK.trans (by exact_mod_cast hn))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos np,abs_mul,abs_of_pos (by positivity : 0 < 2*φ)]
  apply (div_lt_iff₀ np).mpr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (by positivity)) (by
    nlinarith only [cutoff, goldenRatio_sq, goldenRatio_lt_two])

/-- The exact limiting criterion permits cancellation between the two
    branches. Separate vanishing of their first moments suffices. -/
theorem cancellation :
    let R := fun j : ℕ => φ^j * rem j
    let D := fun n : ℕ =>
      (∑ j ∈ range n, if R j < 1 then 2*R j-1 else 0) +
      (∑ j ∈ range n, if R j < 1 then 0 else 2*R j-(1+φ))
    Tendsto (fun n : ℕ => D n / (n:ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (1/(n:ℝ)) * ∑ k ∈ Icc 1 n, (a k:ℝ)) atTop (𝓝 (1 / (√5 * φ))) := by
  intro R D
  let E (n : ℕ) := 2*φ*(R n - R 0) / (n:ℝ)
  let f (n : ℕ) := (1/(n:ℝ)) * ∑ k ∈ Icc 1 n, (a k:ℝ)
  have he : Tendsto E atTop (𝓝 0) := endpoint_small
  have hp : 0 < φ+2 := by linarith [goldenRatio_pos]
  have link (n : ℕ) (hn : 0 < n) : D n/(n:ℝ) = (φ+2)*f n - 1 + E n := by
    have iden : D n = (φ+2)*(∑ j ∈ range n, (a (j+1):ℝ)) - n + 2*φ*(R n - R 0) :=
      moment_identity n
    have np : (n:ℝ) ≠ 0 := by positivity
    unfold f E
    rw [iden,digit_sum n]
    field_simp
  rw [constant_identity]
  change Tendsto _ _ _ ↔ Tendsto f atTop (𝓝 (1/(φ+2)))
  constructor
  · intro h
    have t := ((h.sub he).add_const 1).div_const (φ+2)
    rw [sub_zero, zero_add] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [link n hn]
    field_simp
    ring
  · intro h
    have t := ((h.const_mul (φ+2)).sub_const 1).add he
    rw [mul_one_div_cancel hp.ne', sub_self, add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (link n hn).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352594.main := by
  intro low high
  apply cancellation.mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := low (ε/2) (half_pos hε)
  obtain ⟨K,hK⟩ := high (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0:ℕ), tendsto_atTop.mp zeros_tendsto M,
    tendsto_atTop.mp ones_tendsto K] with n hn hm hk
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos]
  apply (div_lt_iff₀ pos).mpr
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (hM n hm) (hK n hk))) ?_
  nlinarith only [mul_pos hε pos]

end OMA.R_oeis_a352594_R2
