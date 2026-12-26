import OMAReductions.R_mo_85863_R1
import Mathlib

-- Reduction mo-85863.R1.H2.R1 of step mo-85863.R1.H2
-- Credit: @Valdemar1703

/-!
# A finite Gaussian exchange for Zudilin's positivity problem

By @Valdemar1703. Source https://mathoverflow.net/questions/85863
The target is @masmt555's finite transfer in mo-85863.R1.
The coefficients are regrouped by the excess p of the inner index
above a rank variable. A weighted Vandermonde exchange is essential
for the resulting sums. All calculations take place in Z[X].

Independent positivity of these groups fails, as in desk note 3153378.
Use them only at the upper end. Theorem stable_edge computes their top
L+1 coefficients by a single signed sum independent of L. H1 asks for
its nonnegativity. H2 leaves the middle untouched so all cancellations
are still available there.
-/

namespace OMA.R_mo_85863_R1_H2_R1
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1

-- Rank recurrence and the swap of a triangular sum adapted from
-- @treybeathard-jpg, PR 337351. The rank recurrence goes back to @dogaozden.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/reductions/mo-85863.R3.H2.R1.H2.R1.lean (via LTS Wiki)
private theorem rank_peel (r m : ℕ) :
    qbinom (r+1) (m+1) * qPoch (m+1) =
      (1-X^(r+1)) * (qbinom r m * qPoch m) := by
  rw [q_cancel, q_cancel, prod_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  exact mul_comm _ _

private theorem rank_column (A r m : ℕ) (hm : m ≤ r) :
    X^((A+1-(m+1))*(r+1-(m+1))) * qbinom (r+1) (m+1) *
      (qbinom (A+1) (m+1) * qPoch (m+1)) =
    X^(r+1) * (X^((A-(m+1))*(r+1-(m+1))) * qbinom (r+1) (m+1) *
      (qbinom A (m+1) * qPoch (m+1))) +
    (1-X^(r+1)) * (X^((A-m)*(r-m)) * qbinom r m * (qbinom A m * qPoch m)) := by
  have step : qbinom (A+1) (m+1) = qbinom A m + X^(m+1) * qbinom A (m+1) := by
    rw [qbinom]
  simp only [Nat.succ_sub_succ_eq_sub, step]
  by_cases h : A ≤ m
  · rw [qzero (show A < m+1 by omega)]
    linear_combination X^((A-m)*(r-m)) * qbinom A m * rank_peel r m
  · have he : (A-m)*(r-m)+(m+1) = r+1+(A-(m+1))*(r-m) := by
      rw [show A-m = A-(m+1)+1 by omega, add_mul, one_mul]
      omega
    have hx := congrArg (fun i : ℕ => (X : ℤ[X])^i) he
    rw [pow_add, pow_add X (r+1)] at hx
    linear_combination X^((A-m)*(r-m)) * qbinom A m * rank_peel r m +
      qbinom (r+1) (m+1) * qbinom A (m+1) * qPoch (m+1) * hx

theorem rankMassAll (A r : ℕ) :
    (∑ m ∈ range (r+1), X^((A-m)*(r-m)) * qbinom r m * (qbinom A m * qPoch m)) = 1 := by
  induction A generalizing r with
  | zero =>
    rw [sum_range_succ']
    simp [qbinom, qPoch]
  | succ A ih =>
    cases r with
    | zero => simp [qbinom, qPoch]
    | succ r =>
      let w (D s m : ℕ) : ℤ[X] :=
        X^((D-m)*(s-m)) * qbinom s m * (qbinom D m * qPoch m)
      have step : ∀ m ∈ range (r+1), w (A+1) (r+1) (m+1) =
          X^(r+1) * w A (r+1) (m+1) + (1-X^(r+1)) * w A r m :=
        fun m hm => rank_column A r m (Nat.le_of_lt_succ (mem_range.mp hm))
      have base : w (A+1) (r+1) 0 = X^(r+1) * w A (r+1) 0 := by
        simp only [w, Nat.sub_zero, Nat.succ_mul, pow_add, qbinom]
        ring
      calc
        _ = X^(r+1) * (∑ m ∈ range (r+1+1), w A (r+1) m) +
              (1-X^(r+1)) * (∑ m ∈ range (r+1), w A r m) := by
          change (∑ m ∈ range (r+1+1), w (A+1) (r+1) m) = _
          rw [sum_range_succ', sum_range_succ' (w A (r+1)), sum_congr rfl step,
            base, sum_add_distrib, ← mul_sum, ← mul_sum]
          ring
        _ = 1 := by
          unfold w
          rw [ih, ih]
          ring

theorem triangle (n : ℕ) (w : ℕ → ℕ → ℤ[X]) :
    (∑ s ∈ range (n+1), ∑ v ∈ range (n-s+1), w s v) =
    ∑ v ∈ range (n+1), ∑ s ∈ range (n-v+1), w s v := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2, a.1⟩) (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,v⟩ h; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨v,s⟩ h; simp only [mem_sigma, mem_range] at *; omega
  · intros; rfl
  · intros; rfl
  · intros; rfl

-- Gaussian factorials and unrestricted Vandermonde adapted from
-- @dogaozden, PR 214128. Auxiliary definitions are local to the proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/proofs/mo-85863.R1.H1.lean#L86-L112 (via LTS Wiki)
theorem split_gaussian (n k j : ℕ) :
    (∑ a ∈ range (j+1), X^(a*(n-(j-a))) * qbinom k a * qbinom n (j-a)) =
    qbinom (n+k) j := by
  let vTerm (A B a c : ℕ) : ℤ[X] := X^(a*(A-c)) * qbinom B a * qbinom A c

  have vTerm_step (A B a c : ℕ) :
      vTerm (A+1) B a (c+1) = vTerm A B a c + X^(a+c+1) * vTerm A B a (c+1) := by
    by_cases hc : c+1 ≤ A
    · have ee : a*(A-c)+(c+1) = (a+c+1)+a*(A-(c+1)) := by
        rw [show A-c=A-(c+1)+1 by omega, mul_add, mul_one]
        omega
      simp only [vTerm, Nat.succ_sub_succ_eq_sub, qbinom]
      have he : (X : ℤ[X])^(a*(A-c))*X^(c+1) = X^(a+c+1)*X^(a*(A-(c+1))) := by
        rw [← pow_add, ← pow_add, ee]
      linear_combination qbinom B a * qbinom A (c+1) * he
    · simp [vTerm, qbinom, qzero (show A < c+1 by omega), Nat.succ_sub_succ_eq_sub]

  have vTerm_end (A B a : ℕ) : vTerm (A+1) B a 0 = X^a * vTerm A B a 0 := by
    simp [vTerm, qbinom, mul_add, pow_add]
    ring

  let vand (A B j : ℕ) : ℤ[X] := ∑ a ∈ range (j+1), vTerm A B a (j-a)

  have vand_eq (A B j : ℕ) : vand A B j = qbinom (A+B) j := by
    induction A generalizing j with
    | zero =>
      unfold vand
      rw [sum_range_succ]
      have hh : (∑ a ∈ range j, vTerm 0 B a (j-a)) = 0 := by
        apply sum_eq_zero
        intro a ha
        simp [vTerm, qzero (show 0 < j-a by have := mem_range.mp ha; omega)]
      rw [hh]
      simp [vTerm,qbinom]
    | succ A ih =>
      cases j with
      | zero => simp [vand,vTerm,qbinom]
      | succ j =>
        rw [show A+1+B=(A+B)+1 by omega,qbinom,← ih j,← ih (j+1)]
        unfold vand
        rw [sum_range_succ (n:=j+1),sum_range_succ (n:=j+1) (f:=fun a => vTerm A B a (j+1-a))]
        have hs : (∑ a ∈ range (j+1), vTerm (A+1) B a (j+1-a)) =
            ∑ a ∈ range (j+1), (vTerm A B a (j-a) + X^(j+1)*vTerm A B a (j+1-a)) := by
          apply sum_congr rfl
          intro a ha
          have ha' := mem_range.mp ha
          have h₁ : j+1-a=(j-a)+1 := by omega
          have h₂ : a+(j-a)+1=j+1 := by omega
          rw [h₁,vTerm_step,h₂]
        rw [hs,sum_add_distrib,← mul_sum, Nat.sub_self, vTerm_end]
        ring
  exact vand_eq n k j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/66133fdf2542e894b9f2490854d1f8662e0ff349/proofs/mo-85863.R1.H1.lean#L124-L127 (via LTS Wiki)
theorem qFactor {n k : ℕ} (h : k ≤ n) :
    qbinom n k * (qPoch k * qPoch (n-k)) = qPoch n := by
  rw [← mul_assoc, q_cancel]
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [prod_range_succ', Nat.succ_sub_succ_eq_sub, poch_end n]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [mul_right_comm, ih (n:=n) (by omega)]

theorem qFlag {B a m : ℕ} (hm : m ≤ a) :
    qbinom B a * qbinom a m = qbinom B m * qbinom (B-m) (a-m) := by
  by_cases ha : a ≤ B
  · let Q := qPoch m * qPoch (a-m) * qPoch (B-a)
    have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero (poch_ne _) (poch_ne _)) (poch_ne _)
    apply mul_right_cancel₀ hQ
    have hb : (B-m)-(a-m)=B-a := by omega
    have hma : m ≤ B := hm.trans ha
    calc
      _ = qbinom B a * (qbinom a m * (qPoch m * qPoch (a-m))) * qPoch (B-a) := by unfold Q; ring
      _ = qPoch B := by rw [qFactor hm, mul_assoc, qFactor ha]
      _ = qbinom B m * (qPoch m * qPoch (B-m)) := (qFactor hma).symm
      _ = qbinom B m * (qPoch m * (qbinom (B-m) (a-m) * (qPoch (a-m) * qPoch (B-a)))) := by
        rw [← hb,qFactor (by omega : a-m ≤ B-m)]
      _ = _ := by unfold Q; ring
  · rw [qzero (by omega : B < a), zero_mul]
    by_cases h : m ≤ B
    · rw [qzero (by omega : B-m < a-m), mul_zero]
    · rw [qzero (by omega : B < m), zero_mul]

/-- Newton expansion of a monomial in the Gaussian basis.
The index a serves as the new signed rank. -/
theorem rank_monomial (r s : ℕ) :
    (∑ a ∈ range (r+1), (-1:ℤ[X])^a * X^(a.choose 2) *
      qbinom r a * (qbinom s a * qPoch a)) = X^(r*s) := by
  let R (l a : ℕ) := (-1:ℤ[X])^a * X^(a.choose 2) *
    qbinom l a * (qbinom s a * qPoch a)
  change ∑ a ∈ range (r+1), R r a = _
  have step (l a : ℕ) :
      R (l+1) (a+1) = X^(a+1) * R l (a+1) + (X^s-X^a) * R l a := by
    have H : X^a * (qbinom s (a+1) * qPoch (a+1)) =
        (X^a-X^s) * (qbinom s a * qPoch a) := by
      by_cases h : a ≤ s
      · rw [q_cancel, q_cancel, prod_range_succ]
        have e : (X:ℤ[X])^a * X^(s-a) = X^s := by rw [← pow_add, Nat.add_sub_of_le h]
        linear_combination - (∏ i ∈ range a, (1-X^(s-i))) * e
      · rw [qzero (by omega : s < a+1), qzero (by omega : s < a)]
        ring
    unfold R
    rw [show qbinom (l+1) (a+1) = qbinom l a + X^(a+1) * qbinom l (a+1) from rfl, pow_succ (-1:ℤ[X]), Nat.choose_succ_succ a 1,
      Nat.choose_one_right, pow_add]
    linear_combination - ((-1:ℤ[X])^a * X^(a.choose 2) * qbinom l a) * H
  induction r with
  | zero => simp [R, qbinom, qPoch]
  | succ r ih =>
    have htop : R r (r+1) = 0 := by simp [R, qzero (by omega : r < r+1)]
    have hb : R (r+1) 0 = R r 0 := by simp [R, qbinom]
    let T (a : ℕ) := X^a * R r a
    have tel : (∑ a ∈ range (r+1), T (a+1)) + R r 0 = ∑ a ∈ range (r+1), T a := by
      have hh := sum_range_succ' (f:=T) (r+1)
      rw [sum_range_succ (n:=r+1)] at hh
      have ha : T (r+1) = 0 := by simp [T, htop]
      have h0 : T 0 = R r 0 := by simp [T]
      rw [ha, add_zero, h0] at hh
      exact hh.symm
    rw [sum_range_succ' (f:=R (r+1)), hb]
    simp_rw [step, sub_mul]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ih, Nat.succ_mul, pow_add]
    unfold T at tel
    linear_combination tel

/-- The a-th Gaussian moment of the rank distribution. -/
theorem rank_expectation (l t a : ℕ) :
    (∑ s ∈ range (t+1), X^((l-s)*(t-s)) * qbinom t s *
      (qbinom l s * qPoch s) * qbinom s a) =
      qbinom t a * (qbinom l a * qPoch a) := by
  let W (s : ℕ) := X^((l-s)*(t-s)) * qbinom t s *
      (qbinom l s * qPoch s) * qbinom s a
  change (∑ s ∈ range (t+1), W s) = _
  by_cases ha : a ≤ t
  swap
  · rw [qzero (by omega : t < a), zero_mul]
    exact sum_eq_zero fun s hs => by
      have := mem_range.mp hs
      simp [W, qzero (by omega : s < a)]
  have z : (∑ s ∈ range a, W s) = 0 := by
    exact sum_eq_zero fun s hs => by simp [W, qzero (mem_range.mp hs)]
  rw [← sum_range_add_sum_Ico W (by omega : a ≤ t+1), z, zero_add,
    sum_Ico_eq_sum_range, show t+1-a=t-a+1 by omega]
  have peel (n b : ℕ) :
      qbinom n (a+b)*qPoch (a+b) =
      (qbinom n a*qPoch a) * (qbinom (n-a) b*qPoch b) := by
    rw [q_cancel, q_cancel, q_cancel, prod_range_add]
    simp only [Nat.sub_sub]
  rw [← mul_one (qbinom t a * _), ← rankMassAll (l-a) (t-a), mul_sum]
  apply sum_congr rfl
  intro b _
  have f := qFlag (B:=t) (a:=a+b) (m:=a) (by omega)
  rw [Nat.add_sub_cancel_left] at f
  unfold W
  rw [peel, ← Nat.sub_sub, ← Nat.sub_sub]
  linear_combination
    X^( (l-a-b)*(t-a-b)) * (qbinom l a * qPoch a) * (qbinom (l-a) b * qPoch b) * f

theorem expectation (l t r : ℕ) :
    (∑ s ∈ range (t+1), X^((l-s)*(t-s)) * qbinom t s *
      (qbinom l s*qPoch s) * X^(r*s)) =
    ∑ a ∈ range (r+1), (-1:ℤ[X])^a * X^(a.choose 2) *
      qbinom r a * qPoch a * (qbinom t a * (qbinom l a*qPoch a)) := by
  simp_rw [← rank_monomial r, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← rank_expectation l t a, mul_sum]
  apply sum_congr rfl
  intro s _
  ring

/-- Split k additional letters out of the first alphabet and transfer
them to the second. The weight records their interaction with the
original letters. -/
theorem move_gaussian (l k j h : ℕ) :
    (∑ r ∈ range (j+1), X^(r^2+h*r) * qbinom (l+k) r *
        qbinom (l+h+j) (j-r)) =
    ∑ p ∈ range (j+1), X^(p^2+h*p) * qbinom l p *
        qbinom (l+h+j+k) (j-p) := by
  let W (b p : ℕ) := X^((p+b)^2+h*(p+b)) *
        (X^(b*(l-p)) * qbinom k b * qbinom l p) *
        qbinom (l+h+j) (j-(p+b))
  calc
    _ = ∑ r ∈ range (j+1), ∑ b ∈ range (r+1), W b (r-b) := by
      apply sum_congr rfl
      intro r _
      rw [← split_gaussian l k r, mul_sum, sum_mul]
      apply sum_congr rfl
      intro b hb
      have := mem_range.mp hb
      simp only [W, show r-b+b=r by omega]
    _ = ∑ p ∈ range (j+1), ∑ b ∈ range (j-p+1), W b p := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun a _ => ⟨a.1-a.2, a.2⟩) (fun a _ => ⟨a.1+a.2, a.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨r,b⟩ h; simp only [mem_sigma, mem_range] at *; omega
      · rintro ⟨p,b⟩ h; simp only [mem_sigma, mem_range] at *; omega
      · rintro ⟨r,b⟩ h
        simp only [mem_sigma, mem_range] at h
        simp only [show r-b+b = r by omega]
      · rintro ⟨p,b⟩ _
        simp
      · intros
        rfl
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [← split_gaussian (l+h+j) k (j-p), mul_sum]
      apply sum_congr rfl
      intro b hb
      by_cases hl : p ≤ l
      swap
      · simp [W, qzero (show l < p by omega)]
      have hp' := mem_range.mp hp
      have := mem_range.mp hb
      have e : (p+b)^2+h*(p+b)+b*(l-p)=p^2+h*p+b*(l+h+j-(j-p-b)) := by
        rw [show l+h+j-(j-p-b) = l+h+p+b by omega]
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
        rw [Nat.add_sub_cancel_left]
        ring
      have hx := congrArg (fun r : ℕ => (X:ℤ[X])^r) e
      rw [pow_add _ _ (b*(l-p)),pow_add _ _ (b*(l+h+j-(j-p-b)))] at hx
      unfold W
      rw [show j-(p+b) = j-p-b by omega]
      linear_combination qbinom k b * qbinom l p * qbinom (l+h+j) (j-p-b) * hx

/-- A rectangular sum with its lower triangular support. -/
theorem clipped (n t : ℕ) (w : ℕ → ℕ → ℤ[X]) :
    (∑ s ∈ range (t+1), if s ≤ n then ∑ j ∈ range (n-s+1), w s j else 0) =
    ∑ j ∈ range (n+1), ∑ s ∈ range (t+1), if s ≤ n-j then w s j else 0 := by
  rw [sum_comm (s:=range (n+1))]
  apply sum_congr rfl
  intro s _
  split_ifs with hs
  · have eq : ∑ j ∈ range (n-s+1), w s j =
        ∑ j ∈ range (n-s+1), if s ≤ n-j then w s j else 0 := by
      exact sum_congr rfl fun j hj => by
        have := mem_range.mp hj
        rw [if_pos (by omega)]
    rw [eq]
    apply sum_subset (range_mono (by omega))
    intro j hjn hj
    simp only [mem_range] at hjn hj
    rw [if_neg (by omega)]
  · symm
    exact sum_eq_zero fun j _ => if_neg (by omega)

theorem front_product (k s : ℕ) :
    (∏ i ∈ range s, (1 - X^(k+1+i))) = qbinom (k+s) k * qPoch s := by
  have K : (∏ i ∈ range s, (1 - (X:ℤ[X])^(k+1+i))) * qPoch k = qPoch (k+s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [prod_range_succ, mul_right_comm, ih, ← Nat.add_assoc, poch_end,
        show k+1+s=k+s+1 by omega]
  apply mul_right_cancel₀ (poch_ne k)
  rw [K, mul_assoc, mul_comm (qPoch s)]
  simpa only [Nat.add_sub_cancel_left] using (qFactor (Nat.le_add_right k s)).symm

theorem front (k s l : ℕ) :
    (∏ i ∈ range s, (1 - X^(k+1+i))) * qbinom (l+k) (k+s) =
    qbinom (l+k) k * (qbinom l s * qPoch s) := by
  rw [front_product]
  have f := qFlag (B:=l+k) (a:=k+s) (m:=k) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at f
  linear_combination qPoch s * f

/-- Transfer to one rectangular rank sum per entry in the positive base. -/
theorem transfer_rows (n k : ℕ) :
    (∑ s ∈ range (k+1), if s ≤ n then
      qbinom k s * X^((n-s)*(k-s)) * (∏ i ∈ range s, (1-X^(k+1+i))) *
      ∑ j ∈ range (n-s+1), X^(j^2+(k+s)*j)*qbinom (n-s+(k+s)-j) (k+s)*
        ∑ r ∈ range (j+1), X^(r^2+(k+s)*r)*qbinom (n-s+(k+s)-j) r*
          qbinom (n-s+(k+s)) (j-r) else 0) =
    ∑ j ∈ range (n+1), X^(j^2+2*k*j) * qbinom (n-j+k) k *
      ∑ r ∈ range (j+1), X^(r^2+k*r) * qbinom (n-j+k) r * qbinom (n+k) (j-r) *
        ∑ a ∈ range (r+1), (-1:ℤ[X])^a * X^(a.choose 2) *
          qbinom r a * qPoch a * (qbinom k a * (qbinom (n-j) a * qPoch a)) := by
  let W (s j : ℕ) :=
    qbinom k s * X^((n-s)*(k-s)) * (∏ i ∈ range s, (1-X^(k+1+i))) *
      (X^(j^2+(k+s)*j)*qbinom (n-s+(k+s)-j) (k+s)*
        ∑ r ∈ range (j+1), X^(r^2+(k+s)*r)*qbinom (n-s+(k+s)-j) r*
          qbinom (n-s+(k+s)) (j-r))
  simp_rw [← expectation, mul_sum]
  have L := clipped n k W
  unfold W at L
  simp_rw [mul_sum] at L
  rw [L]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [sum_comm (s:=range (j+1))]
  apply sum_congr rfl
  intro s hs
  have hsk := mem_range.mp hs
  by_cases h : s ≤ n-j
  swap
  · simp [if_neg h, qzero (show n-j < s by omega)]
  rw [if_pos h]
  apply sum_congr rfl
  intro r _
  rw [show n-s+(k+s) = n+k by omega, show n+k-j = n-j+k by omega]
  have he : (n-s)*(k-s)+(j^2+(k+s)*j)+(r^2+(k+s)*r) =
      (j^2+2*k*j)+(r^2+k*r)+(n-j-s)*(k-s)+r*s := by
    rw [show n-s=n-j-s+j by omega, show 2*k*j=(2*(k-s+s))*j by
      rw [Nat.sub_add_cancel (by omega : s ≤ k)]]
    nth_rw 1 [show k+s=k-s+s+s by omega]
    ring
  have hx : (X:ℤ[X])^((n-s)*(k-s)) * X^(j^2+(k+s)*j) * X^(r^2+(k+s)*r) =
      X^(j^2+2*k*j) * X^(r^2+k*r) * X^((n-j-s)*(k-s)) * X^(r*s) := by
    simp only [← pow_add]
    rw [he]
  calc
    _ = qbinom k s * qbinom (n-j+k) r * qbinom (n+k) (j-r) *
        (X^((n-s)*(k-s)) * X^(j^2+(k+s)*j) * X^(r^2+(k+s)*r)) *
        ((∏ i ∈ range s, (1-X^(k+1+i))) * qbinom (n-j+k) (k+s)) := by ring
    _ = _ := by rw [hx, front]; ring

/-- Reindex r=a+b. -/
theorem corner (j : ℕ) (f : ℕ → ℕ → ℤ[X]) :
    (∑ r ∈ range (j+1), ∑ a ∈ range (r+1), f r a) =
      ∑ a ∈ range (j+1), ∑ b ∈ range (j-a+1), f (a+b) a := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2, a.1-a.2⟩) (fun a _ => ⟨a.1+a.2, a.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,a⟩ h; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨a,b⟩ h; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨r,a⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [show a+(r-a) = r by omega]
  · rintro ⟨a,b⟩ _
    simp
  · rintro ⟨r,a⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [show a+(r-a) = r by omega]

theorem commute_flags (l k a : ℕ) :
    qbinom (l+k) k * qbinom l a = qbinom (l+k) a * qbinom (l+k-a) k := by
  have H (b c : ℕ) : qbinom (b+c) b = qbinom (b+c) c := by
    have e := qFactor (Nat.le_add_right b c)
    have f := qFactor (Nat.le_add_left c b)
    rw [Nat.add_sub_cancel_left] at e
    rw [Nat.add_sub_cancel, mul_comm (qPoch c)] at f
    exact mul_right_cancel₀ (mul_ne_zero (poch_ne _) (poch_ne _)) (e.trans f.symm)
  have e := qFlag (B:=l+k) (a:=k+a) (m:=k) (by omega)
  have d := qFlag (B:=l+k) (a:=k+a) (m:=a) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel, H k a] at e
  rw [Nat.add_sub_cancel] at d
  exact e.symm.trans d

/-- Insert the signed rank expansion, then use move_gaussian. -/
theorem signed_row (j l k : ℕ) :
    qbinom (l+k) k *
    (∑ r ∈ range (j+1), X^(r^2+k*r) * qbinom (l+k) r * qbinom (l+j+k) (j-r) *
        ∑ a ∈ range (r+1), (-1:ℤ[X])^a * X^(a.choose 2) *
          qbinom r a * qPoch a * (qbinom k a * (qbinom l a * qPoch a))) =
    ∑ a ∈ range (j+1), if a ≤ l then
      (-1:ℤ[X])^a * X^(a.choose 2) * X^(a^2+k*a) * qbinom k a *
      (qbinom (l+k) a * qPoch a)^2 * qbinom (l-a+k) k *
        ∑ p ∈ range (j-a+1), X^(p^2+(k+2*a)*p) * qbinom (l-a) p *
          qbinom (l+j+2*k) (j-a-p)
      else 0 := by
  simp_rw [mul_sum]
  rw [corner]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_range.mp ha
  by_cases h : a ≤ l
  swap
  · rw [if_neg h]
    simp [qzero (show l < a by omega)]
  rw [if_pos h]
  have E := move_gaussian (l-a) k (j-a) (k+2*a)
  rw [show l-a+(k+2*a)+(j-a)=l+j+k by omega,
    show l+j+k+k=l+j+2*k by omega] at E
  conv_rhs => rw [← mul_sum, ← E, mul_sum]
  apply sum_congr rfl
  intro b hb
  have f := qFlag (B:=l+k) (a:=a+b) (m:=a) (by omega)
  rw [Nat.add_sub_cancel_left, show l+k-a=l-a+k by omega] at f
  have g := commute_flags l k a
  rw [show l+k-a=l-a+k by omega] at g
  have e : (X:ℤ[X])^((a+b)^2+k*(a+b)) = X^(a^2+k*a)*X^(b^2+(k+2*a)*b) := by
    rw [← pow_add]; congr 1; ring
  rw [e, show j-(a+b)=j-a-b by omega]
  calc
    _ = (-1:ℤ[X])^a * X^(a.choose 2) * X^(a^2+k*a) * qbinom k a *
        qPoch a^2 * X^(b^2+(k+2*a)*b) * qbinom (l+j+k) (j-a-b) *
        (qbinom (l+k) (a+b) * qbinom (a+b) a) * (qbinom (l+k) k * qbinom l a) := by ring
    _ = _ := by rw [f,g]; ring

/-- Drop the zero entries outside the two slacks. -/
theorem sum_cap (j l : ℕ) (f : ℕ → ℤ[X]) :
    (∑ a ∈ range (j+1), if a ≤ l then f a else 0) =
      ∑ a ∈ range (min j l+1), f a := by
  have E : (∑ a ∈ range (min j l+1), if a ≤ l then f a else 0) =
      ∑ a ∈ range (min j l+1), f a := by
    exact sum_congr rfl fun a ha => if_pos (by have := mem_range.mp ha; omega)
  rw [← E]
  symm
  apply sum_subset (range_mono (by omega))
  intro a ha hl
  simp only [mem_range] at ha hl
  rw [if_neg (by omega)]

theorem cap_row (n k j : ℕ) (hj : j ≤ n) :
    X^(j^2+2*k*j) * qbinom (n-j+k) k *
    (∑ r ∈ range (j+1), X^(r^2+k*r) * qbinom (n-j+k) r * qbinom (n+k) (j-r) *
        ∑ a ∈ range (r+1), (-1:ℤ[X])^a * X^(a.choose 2) *
          qbinom r a * qPoch a * (qbinom k a * (qbinom (n-j) a * qPoch a))) =
    ∑ a ∈ range (min j (n-j)+1), ∑ p ∈ range (min (j-a) (n-j-a)+1),
      X^(j^2+2*k*j) * ((-1:ℤ[X])^a * X^(a.choose 2) * X^(a^2+k*a) *
        qbinom k a * (qbinom (n-j+k) a * qPoch a)^2 * qbinom (n-j-a+k) k *
        (X^(p^2+(k+2*a)*p) * qbinom (n-j-a) p * qbinom (n+2*k) (j-a-p))) := by
  have e := signed_row j (n-j) k
  rw [Nat.sub_add_cancel hj] at e
  rw [mul_assoc, e, sum_cap, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum]
  symm
  apply sum_subset (range_mono (by omega))
  intro p hp hx
  simp only [mem_range] at hp hx
  rw [qzero (by omega : n-j-a < p)]
  ring

/-- Reindex by p and u=j-p. Both slack inequalities matter. -/
theorem beyond_rank (n : ℕ) (w : ℕ → ℕ → ℕ → ℤ[X]) :
    (∑ j ∈ range (n+1), ∑ a ∈ range (min j (n-j)+1),
       ∑ p ∈ range (min (j-a) (n-j-a)+1), w j a p) =
    ∑ p ∈ range (n/2+1), ∑ u ∈ range ((n-2*p)+1),
       ∑ a ∈ range (min u (n-2*p-u)+1), w (u+p) a p := by
  simp_rw [sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.2, x.1-x.2.2, x.2.1⟩)
    (fun x _ => ⟨x.2.1+x.1, x.2.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,a,p⟩ h
    simp only [mem_sigma, mem_range] at *
    omega
  · rintro ⟨p,u,a⟩ h
    simp only [mem_sigma, mem_range] at *
    omega
  · rintro ⟨j,a,p⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [show j-p+p=j by omega]
  · rintro ⟨p,u,a⟩ _
    simp
  · rintro ⟨j,a,p⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [show j-p+p=j by omega]

/-- The diagonal of the finite transfer as sums with variable rank budget k.
At fixed p and L=n-2*p the alphabet size is L+2*(k+p). -/
theorem whole_exchange (n k : ℕ) :
    (∑ s ∈ range (k+1), if s ≤ n then
      qbinom k s * X^((n-s)*(k-s)) * (∏ i ∈ range s, (1-X^(k+1+i))) *
      ∑ j ∈ range (n-s+1), X^(j^2+(k+s)*j)*qbinom (n-s+(k+s)-j) (k+s)*
        ∑ r ∈ range (j+1), X^(r^2+(k+s)*r)*qbinom (n-s+(k+s)-j) r*
          qbinom (n-s+(k+s)) (j-r) else 0) =
    ∑ p ∈ range (n/2+1), X^(p*(2*p+3*k)) * qbinom (k+p) p *
      (∑ u ∈ range (n-2*p+1), ∑ a ∈ range (min u (n-2*p-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+(n-2*p)-u-a) (k+p) *
        (qbinom ((k+p)+(n-2*p)-u) a * qPoch a)^2 *
        qbinom ((n-2*p)+2*(k+p)) (u-a)) := by
  rw [transfer_rows, sum_congr rfl (fun j hj => cap_row n k j
    (Nat.le_of_lt_succ (mem_range.mp hj))), beyond_rank]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  simp only [mem_range] at hp hu ha
  have f : qbinom (n-(u+p)-a+k) k * qbinom (n-(u+p)-a) p =
      qbinom (k+p) p * qbinom ((k+p)+(n-2*p)-u-a) (k+p) := by
    have e := qFlag (B:=n-(u+p)-a+k) (a:=k+p) (m:=k) (by omega)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at e
    have h := qFactor (Nat.le_add_right k p)
    have h' := qFactor (Nat.le_add_left p k)
    rw [Nat.add_sub_cancel_left] at h
    rw [Nat.add_sub_cancel, mul_comm (qPoch p)] at h'
    have g : qbinom (k+p) k = qbinom (k+p) p :=
      mul_right_cancel₀ (mul_ne_zero (poch_ne _) (poch_ne _)) (h.trans h'.symm)
    rw [g, mul_comm, show n-(u+p)-a+k=(k+p)+(n-2*p)-u-a by omega] at e
    rw [show n-(u+p)-a+k=(k+p)+(n-2*p)-u-a by omega]
    exact e.symm
  have e : (X:ℤ[X])^((u+p)^2+2*k*(u+p)) * X^(a.choose 2) *
      X^(a^2+k*a) * X^(p^2+(k+2*a)*p) =
      X^(p*(2*p+3*k))*X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) := by
    simp only [← pow_add]
    congr 1
    ring
  rw [show n-(u+p)+k = (k+p)+(n-2*p)-u by omega,
      show u+p-a-p = u-a by omega, show n+2*k=(n-2*p)+2*(k+p) by omega]
  calc
    _ = (-1:ℤ[X])^a * qbinom k a * (qbinom ((k+p)+(n-2*p)-u) a * qPoch a)^2 *
        qbinom ((n-2*p)+2*(k+p)) (u-a) *
        (X^((u+p)^2+2*k*(u+p)) * X^(a.choose 2) * X^(a^2+k*a) * X^(p^2+(k+2*a)*p)) *
        (qbinom (n-(u+p)-a+k) k * qbinom (n-(u+p)-a) p) := by ring
    _ = _ := by rw [e,f]; ring

/- Reversal and stabilization. -/
theorem reflect_above (f : ℤ[X]) (d e : ℕ) (h : f.natDegree ≤ d) :
    reflect (d+e) f = reflect d f * X^e := by
  have E := reflect_mul f 1 h (show (1 : ℤ[X]).natDegree ≤ e by simp)
  rw [mul_one,reflect_one] at E
  exact E

theorem flip_gauss {n k : ℕ} (h : k ≤ n) :
    reflect (k*(n-k)) (qbinom n k) = qbinom n k := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    simp [qbinom,reflect_one]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qbinom,reflect_one]
    | succ k =>
      by_cases he : k=n
      · subst k
        simp [OMA.R_mo_85863_R1.diag, reflect_one]
      have h₁ : k ≤ n := by omega
      have h₂ : k+1 ≤ n := by omega
      have E : reflect ((k+1)*(n-k)) (qbinom n k) = qbinom n k * X^(n-k) := by
        rw [Nat.succ_mul, reflect_above _ _ _ (q_monic h₁).natDegree_eq.le, ih h₁]
      have F : reflect ((k+1)*(n-k)) (X^(k+1)*qbinom n (k+1)) = qbinom n (k+1) := by
        have eq : (k+1)*(n-k)=k+1+(k+1)*(n-(k+1)) := by
          rw [show n-k=1+(n-(k+1)) by omega, mul_add, mul_one]
        rw [eq, reflect_mul _ _ (natDegree_X_pow (R:=ℤ) (k+1)).le
          (q_monic h₂).natDegree_eq.le, reflect_monomial, ih h₂]
        simp
      rw [qbinom, Nat.succ_sub_succ_eq_sub, reflect_add, E, F]
      linear_combination lower_ratio n k

theorem poch_recip (a : ℕ) :
    (qPoch a ^ 2).natDegree ≤ a*(a+1) ∧
    reflect (a*(a+1)) (qPoch a ^ 2) = qPoch a ^ 2 := by
  induction a with
  | zero =>
    simp [qPoch,reflect_one]
  | succ a ih =>
    have h : (1-(X:ℤ[X])^(a+1)).natDegree ≤ a+1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have e : reflect (a+1) (1-(X:ℤ[X])^(a+1)) = -(1-X^(a+1)) := by
      rw [reflect_sub,reflect_one,reflect_monomial]
      simp
    rw [poch_end, mul_pow, show (a+1)*(a+1+1) = a*(a+1)+((a+1)+(a+1)) by ring]
    have hh := natDegree_mul_le_of_le h h
    rw [sq (1-(X:ℤ[X])^(a+1))]
    refine ⟨natDegree_mul_le_of_le ih.1 hh, ?_⟩
    rw [reflect_mul _ _ ih.1 hh, ih.2, reflect_mul _ _ h h, e]
    ring

/-- Gaussian rectangles agree through degree r once one side reaches r. -/
theorem stable_rect (m l r : ℕ) (h : r ≤ l) :
    (qbinom (m+l) m).coeff r = (qbinom (m+r) m).coeff r := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    cases m with
    | zero => simp [qbinom]
    | succ m =>
      have e : qbinom ((m+1+l)+1) (m+1) =
          qbinom (m+1+l) (m+1) + X^((m+1+l)-m) * qbinom (m+1+l) m := by
        rw [qbinom]
        linear_combination -(lower_ratio (m+1+l) m)
      rw [← Nat.add_assoc,e,coeff_add,coeff_X_pow_mul', if_neg (by omega), add_zero,ih]

theorem stable_product (m l s r : ℕ) (f : ℤ[X]) (hl : r ≤ l) (hs : r ≤ s) :
    (f * qbinom (m+l) m).coeff r = (f * qbinom (m+s) m).coeff r := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro z hz
  have he : z.1+z.2=r := HasAntidiagonal.mem_antidiagonal.mp hz
  rw [stable_rect m l _ (by omega : z.2 ≤ l), stable_rect m s _ (by omega : z.2 ≤ s)]

/-- Use a pair of statements to carry an upper bound and reciprocity. -/
theorem symmetric_mul {f g : ℤ[X]} {u v : ℕ}
    (hf : f.natDegree ≤ u ∧ reflect u f = f)
    (hg : g.natDegree ≤ v ∧ reflect v g = g) :
    (f*g).natDegree ≤ u+v ∧ reflect (u+v) (f*g) = f*g :=
  ⟨natDegree_mul_le_of_le hf.1 hg.1, by rw [reflect_mul _ _ hf.1 hg.1, hf.2, hg.2]⟩

theorem symmetric_gauss {n k : ℕ} (h : k ≤ n) :
    (qbinom n k).natDegree ≤ k*(n-k) ∧ reflect (k*(n-k)) (qbinom n k) = qbinom n k :=
  ⟨(q_monic h).natDegree_eq.le, flip_gauss h⟩

theorem symmetric_tail (m a : ℕ) :
    ((qbinom (m+a) a*qPoch a)^2).natDegree ≤ (a*m+a*m)+a*(a+1) ∧
    reflect ((a*m+a*m)+a*(a+1)) ((qbinom (m+a) a*qPoch a)^2) =
      (qbinom (m+a) a*qPoch a)^2 := by
  have g := symmetric_gauss (Nat.le_add_left a m)
  rw [Nat.add_sub_cancel] at g
  rw [mul_pow, sq (qbinom (m+a) a)]
  exact symmetric_mul (symmetric_mul g g) (poch_recip a)

theorem twice_choose (a : ℕ) : 2*a.choose 2 + a = a*a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ a 1, Nat.choose_one_right]
    nlinarith only [ih]

theorem gaussian_complement {a n : ℕ} (h : a ≤ n) :
    qbinom n (n-a) = qbinom n a := by
  have H := qFactor (Nat.sub_le n a)
  rw [Nat.sub_sub_self h, mul_comm (qPoch (n-a))] at H
  exact mul_right_cancel₀ (mul_ne_zero (poch_ne _) (poch_ne _)) (H.trans (qFactor h).symm)

theorem signed_reverse {E b v D r : ℕ} {f : ℤ[X]} (a : ℕ)
    (hf : f.natDegree ≤ v ∧ reflect v f = f)
    (hD : E+b+v = D) (hr : r ≤ D) :
    ((-1:ℤ[X])^a * X^E * f).coeff (D-r) = ((-1:ℤ[X])^a * X^b * f).coeff r := by
  have rot : reflect (E+b) ((X:ℤ[X])^E) = X^b := by
    rw [reflect_monomial, revAt_le (by omega), Nat.add_sub_cancel_left]
  have H : reflect D ((-1:ℤ[X])^a * X^E * f) = (-1:ℤ[X])^a * X^b * f := by
    rw [mul_assoc, ← map_one (C : ℤ →+* ℤ[X]), ← map_neg, ← map_pow,
        reflect_C_mul, ← hD,
        reflect_mul _ _ (show ((X:ℤ[X])^E).natDegree ≤ E+b by simp) hf.1,
        rot, hf.2, mul_assoc]
  rw [← H, coeff_reflect, revAt_le hr]

/-- Every off-boundary summand misses the last L+1 diagonals. -/
theorem off_boundary (k p L u a : ℕ) (hu : a ≤ u) (hl : u+a < L)
    (hk : a ≤ k) (hm : 0 < k+p) :
    ((-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).natDegree + L < L*(L+4*(k+p)) := by
  let d := L-u-a
  have hd : L = d+u+a := by unfold d; omega
  have h₀ : ((-1:ℤ[X])^a).natDegree ≤ 0 := by simp [natDegree_pow]
  have h₁ := (q_monic hk).natDegree_eq.le
  have h₂ := (q_monic (a:=(k+p)+L-u-a) (b:=k+p) (by omega)).natDegree_eq.le
  have h₃ := (q_monic (a:=(k+p)+L-u) (b:=a) (by omega)).natDegree_eq.le
  have h₄ := (q_monic (a:=L+2*(k+p)) (b:=u-a) (by omega)).natDegree_eq.le
  have h₅ := natDegree_mul_le_of_le h₃ (poch_bound a)
  have he := (natDegree_X_pow (R:=ℤ) (u*(u+2*(k+p))+a*(a+k+2*p)+a.choose 2)).le
  have bound := natDegree_mul_le_of_le
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le h₀ he) h₁) h₂)
        (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h₅))) h₄
  refine lt_of_le_of_lt (Nat.add_le_add_right bound L) ?_
  rw [show (k+p)+L-u-a-(k+p) = d by omega,
      show (k+p)+L-u-a = k+p+d by omega, show L+2*(k+p)-(u-a)=d+2*a+2*(k+p) by omega]
  have ch := Nat.choose_le_pow a 2
  have hh := Nat.mul_le_mul_right (L+3*(k+p)) (show 1 ≤ d by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
  rw [hd, hv, hs, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rw [hd, hv, hs] at hh
  rw [hs] at hm
  nlinarith only [hh, hm, ch, Nat.zero_le (a*(a+s+p))]

theorem shifted_rect (s v : ℤ[X]) (b j l r : ℕ) (hl : r-b ≤ l) :
    (s * X^b * (v * qbinom (j+l) j)).coeff r =
    (s * X^b * (v * qbinom (j+r) j)).coeff r := by
  rw [mul_comm s (X^b), mul_assoc, mul_assoc (X^b) s, coeff_X_pow_mul',
      coeff_X_pow_mul']
  split_ifs
  · rw [← mul_assoc, ← mul_assoc]
    exact stable_product j l r (r-b) (s*v) hl (Nat.sub_le r b)
  · rfl

/-- At the boundary, reversal gives a short polynomial independent of L. -/
theorem on_boundary (k p L u a r : ℕ) (hu : a ≤ u) (hl : u+a = L)
    (hk : a ≤ k) (hm : 0 < k+p) (hr : r ≤ L) :
    ((-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff (L*(L+4*(k+p))-r) =
    ((-1:ℤ[X])^a * X^(a*(2*(k+p)+a) + a.choose 2) *
      qbinom k a * (qbinom (k+p+a) a * qPoch a)^2 *
      qbinom (2*(k+p)+2*a+r) (2*(k+p)+2*a)).coeff r := by
  let m := k+p
  let E := u*(u+2*m) + a*(a+k+2*p) + a.choose 2
  let b := a*(2*m+a) + a.choose 2
  let j := 2*m+2*a
  let V := qbinom k a * (qbinom (m+a) a * qPoch a)^2
  have hb : 2*a ≤ b := by
    unfold b m
    nlinarith [Nat.mul_le_mul_right a hm, Nat.zero_le (a.choose 2)]
  have he : j+(u-a) = L+2*(k+p) := by unfold j m; omega
  have ga : qbinom (L+2*(k+p)) (u-a) = qbinom (j+(u-a)) j := by
    rw [← he]
    simpa only [Nat.add_sub_cancel_left] using
      gaussian_complement (Nat.le_add_right j (u-a))
  rw [show (k+p)+L-u-a = k+p by omega, OMA.R_mo_85863_R1.diag, mul_one,
    show (k+p)+L-u = k+p+a by omega, ga]
  have hs := symmetric_mul (symmetric_mul (symmetric_gauss hk) (symmetric_tail m a))
      (symmetric_gauss (Nat.le_add_right j (u-a)))
  have d : E+b+(a*(k-a)+(a*m+a*m+a*(a+1))+j*(j+(u-a)-j)) = L*(L+4*(k+p)) := by
    unfold E b j m
    rw [Nat.add_sub_cancel_left]
    have ch := twice_choose a
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
    rw [← hl, hv, hs, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    nlinarith only [ch]
  have hr' : r ≤ L*(L+4*(k+p)) := by nlinarith [Nat.mul_le_mul_left L hm]
  have R := signed_reverse a hs d hr'
  have H := shifted_rect ((-1:ℤ[X])^a) V b j (u-a) r (by omega)
  simpa only [V,E,m,b,j,mul_assoc] using R.trans H

/-- The finite degree near the top of an excess group has stabilized.
The right side no longer mentions the row length L. -/
theorem stable_edge (k p L r : ℕ) (hm : 0 < k+p) (hr : r ≤ L) :
    (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff (L*(L+4*(k+p))-r) =
    (∑ a ∈ range (k+1), (-1:ℤ[X])^a * X^(a*(2*(k+p)+a) + a.choose 2) *
      qbinom k a * (qbinom (k+p+a) a * qPoch a)^2 *
      qbinom (2*(k+p)+2*a+r) (2*(k+p)+2*a)).coeff r := by
  simp only [finsetSum_coeff]
  let T (a : ℕ) := ((-1:ℤ[X])^a * X^(a*(2*(k+p)+a) + a.choose 2) *
      qbinom k a * (qbinom (k+p+a) a * qPoch a)^2 *
      qbinom (2*(k+p)+2*a+r) (2*(k+p)+2*a)).coeff r
  have far (a : ℕ) (h : L < 2*a) : T a = 0 := by
    have hg : r < a*(2*(k+p)+a) + a.choose 2 := by
      nlinarith [Nat.mul_le_mul_right a hm, Nat.zero_le (a.choose 2)]
    unfold T
    rw [mul_comm ((-1:ℤ[X])^a)]
    simp only [mul_assoc, coeff_X_pow_mul', if_neg (not_le.mpr hg)]
  have sumT : (∑ a ∈ range (k+1), T a) =
      ∑ u ∈ range (L+1), if L-u ≤ u then T (L-u) else 0 := by
    have he : (∑ a ∈ range (k+1), T a) = ∑ a ∈ range (L+1), T a := by
      rcases le_total L k with h|h
      · symm
        apply sum_subset (range_mono (by omega))
        intro a _ ha
        simp only [mem_range] at ha
        exact far a (by omega)
      · apply sum_subset (range_mono (by omega))
        intro a _ ha
        simp only [mem_range] at ha
        simp [T,qzero (show k < a by omega)]
    rw [he, ← sum_range_reflect T]
    apply sum_congr rfl
    intro u hu
    have := mem_range.mp hu
    rw [show L+1-1-u = L-u by omega]
    split_ifs with h
    · rfl
    · exact far _ (by omega)
  rw [sumT]
  apply sum_congr rfl
  intro u hu
  have huv := mem_range.mp hu
  split_ifs with h
  · rw [sum_eq_single (L-u)]
    · by_cases hk : L-u ≤ k
      · exact on_boundary k p L u (L-u) r h (by omega) hk hm hr
      · simp [T, qzero (show k < L-u by omega)]
    · intro a ha ne
      have := mem_range.mp ha
      by_cases hk : a ≤ k
      · apply coeff_eq_zero_of_natDegree_lt
        have := off_boundary k p L u a (by omega) (by omega) hk hm
        omega
      · simp [qzero (show k < a by omega)]
    · simp only [mem_range]
      omega
  · apply sum_eq_zero
    intro a ha
    have := mem_range.mp ha
    by_cases hk : a ≤ k
    · apply coeff_eq_zero_of_natDegree_lt
      have := off_boundary k p L u a (by omega) (by omega) hk hm
      omega
    · simp [qzero (show k < a by omega)]

/-- The zero-shift identity. This proof follows the rank and Vandermonde
argument of @dogaozden for mo-85863.R1.H1, PR 214128. -/
theorem zero_shift : OMA.R_mo_85863_R1.H1 := by
  intro n k
  unfold U
  apply sum_congr rfl
  intro j hj
  have hn := mem_range.mp hj
  simp only [add_zero]
  congr 1
  let V (a : ℕ) := X^(a^2+k*a) * qbinom (n+k-j) a * qbinom (n+k) (j-a)
  let W (a m : ℕ) := X^((n-j-m)*(a-m)) * qbinom a m * (qbinom (n-j) m * qPoch m)
  have f (a : ℕ) (ha : a ≤ j) : (∑ m ∈ range (j+1), W a m) = 1 := by
    refine Eq.trans ?_ (rankMassAll (n-j) a)
    symm
    apply sum_subset (range_mono (by omega))
    intro m _ hm
    simp only [mem_range] at hm
    simp [qzero (show a < m by omega)]
  have vv : (∑ a ∈ range (j+1), V a) =
      ∑ m ∈ range (j+1), ∑ a ∈ range (j+1), V a * W a m := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [← mul_sum, f a (by have := mem_range.mp ha; omega), mul_one]
  rw [show (∑ a ∈ range (j+1), X^(a^2+k*a)*qbinom (n+k-j) a*
       qbinom (n+k) (j-a)) = _ from vv]
  apply sum_congr rfl
  intro m hm
  have hjm : m ≤ j := by have := mem_range.mp hm; omega
  by_cases h : m ≤ n-j
  swap
  · simp [W, qzero (show n-j < m by omega)]
  let F (a : ℕ) := V a * W a m
  have z : (∑ a ∈ range m, F a) = 0 := by
    exact sum_eq_zero fun a ha => by simp [F, W, qzero (mem_range.mp ha)]
  change _ = ∑ a ∈ range (j+1), F a
  rw [← sum_range_add_sum_Ico F (by omega : m ≤ j+1), z, zero_add, sum_Ico_eq_sum_range,
    show j+1-m=j-m+1 by omega, show 2*n+2*k-j-m=n+k+(n+k-j-m) by omega,
    ← split_gaussian (n+k) (n+k-j-m) (j-m), mul_sum, sum_mul, sum_mul, sum_mul]
  apply sum_congr rfl
  intro b hb
  have := mem_range.mp hb
  have he : (X:ℤ[X])^((m+b)^2+k*(m+b))*X^((n-j-m)*b) =
      X^(m^2+k*m)*X^(b*(n+k-(j-m-b))) := by
    rw [← pow_add, ← pow_add, show n+k-(j-m-b)=k+(n-j-m)+2*m+b by omega]
    congr 1
    ring
  have hf := qFlag (B:=n+k-j) (a:=m+b) (m:=m) (by omega)
  rw [Nat.add_sub_cancel_left] at hf
  unfold F V W
  rw [Nat.add_sub_cancel_left, show j-(m+b)=j-m-b by omega]
  symm
  calc
    _ = (X^((m+b)^2+k*(m+b))*X^((n-j-m)*b)) * (qbinom (n+k-j) (m+b) * qbinom (m+b) m)
        * qbinom (n+k) (j-m-b) * qbinom (n-j) m * qPoch m := by ring
    _ = _ := by rw [he,hf]; ring

/-- A single signed sum at a fixed deficit r, with no row length.
A beta expansion and Pascal identities give a paper proof. -/
def H1 : Prop := ∀ m k r : ℕ, 0 < k → k ≤ m →
    0 ≤ (∑ a ∈ range (k+1), (-1:ℤ[X])^a * X^(a*(2*m+a) + a.choose 2) *
      qbinom k a * (qbinom (m+a) a * qPoch a)^2 *
      qbinom (2*m+2*a+r) (2*m+2*a)).coeff r

/-- The remaining middle of the original polynomial.
In addition to the parent bounds we can discard all deficits through n. -/
def H2 : Prop := ∀ n k i : ℕ, 3 ≤ n → 0 < k → n+5*k < i →
    i+2*k < n*(n+4*k) → i+n < n*(n+4*k) → 0 ≤ (U n k k).coeff i

/-- A nonzero rank has both a lower and an upper cutoff, uniform in L. -/
theorem rank_degree (k p L u a : ℕ) (ha : 0 < a) (hu : a ≤ u) (hl : u+a ≤ L)
    (hk : a ≤ k) :
    ((-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).natDegree + 2*(k+p) < L*(L+4*(k+p)) := by
  let d := L-u-a
  have hd : L = d+u+a := by unfold d; omega
  have h₀ : ((-1:ℤ[X])^a).natDegree ≤ 0 := by simp [natDegree_pow]
  have h₁ := (q_monic hk).natDegree_eq.le
  have h₂ := (q_monic (a:=(k+p)+L-u-a) (b:=k+p) (by omega)).natDegree_eq.le
  have h₃ := (q_monic (a:=(k+p)+L-u) (b:=a) (by omega)).natDegree_eq.le
  have h₄ := (q_monic (a:=L+2*(k+p)) (b:=u-a) (by omega)).natDegree_eq.le
  have h₅ := natDegree_mul_le_of_le h₃ (poch_bound a)
  have he := (natDegree_X_pow (R:=ℤ) (u*(u+2*(k+p))+a*(a+k+2*p)+a.choose 2)).le
  have bound := natDegree_mul_le_of_le
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le h₀ he) h₁) h₂)
        (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h₅))) h₄
  refine lt_of_le_of_lt (Nat.add_le_add_right bound (2*(k+p))) ?_
  rw [show (k+p)+L-u-a-(k+p) = d by omega,
      show (k+p)+L-u-a = k+p+d by omega, show L+2*(k+p)-(u-a)=d+2*a+2*(k+p) by omega]
  have ch : a.choose 2 < a^2 := by
    rw [Nat.choose_two_right, sq]
    have := Nat.mul_le_mul_left a (Nat.sub_le a 1)
    have : 0 < a*a := by positivity
    omega
  have hma := Nat.mul_le_mul_left (k+p) ha
  have hm := Nat.zero_le (d*(L+3*(k+p)))
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
  rw [hd, hv, hs, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rw [hd, hv, hs] at hm
  rw [hs] at hma
  nlinarith only [hm, hma, ch]

theorem outside (k p L i : ℕ)
    (hi : i < 2+3*k+4*p ∨ L*(L+4*(k+p)) ≤ i+2*(k+p) ∨ L < 2) :
    0 ≤ (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff i := by
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro u hu
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro a ha
  simp only [mem_range] at hu ha
  by_cases haz : a = 0
  · subst a
    simp only [pow_zero, one_mul, qbinom, qPoch, show Icc 1 (0:ℕ) = ∅ by simp,
      prod_empty, one_pow, mul_one]
    exact pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _) i
  by_cases hka : k < a
  · simp [qzero hka]
  apply le_of_eq
  symm
  rcases hi with lo|up|small
  · have h₁ := Nat.mul_le_mul_right (1+2*(k+p)) (by omega : 1 ≤ u)
    have h₂ := Nat.mul_le_mul_right (1+k+2*p) (by omega : 1 ≤ a)
    have h₃ := Nat.mul_le_mul_left u (by omega : 1+2*(k+p) ≤ u+2*(k+p))
    have h₄ := Nat.mul_le_mul_left a (by omega : 1+k+2*p ≤ a+k+2*p)
    rw [mul_comm ((-1:ℤ[X])^a)]
    simp only [mul_assoc, coeff_X_pow_mul']
    rw [if_neg (by omega)]
  · apply coeff_eq_zero_of_natDegree_lt
    have := rank_degree k p L u a (by omega) (by omega) (by omega) (by omega)
    omega
  · omega

theorem top_group (h : H1) (k p L i : ℕ) (hk : 0 < k)
    (hi : L*(L+4*(k+p)) ≤ i+L) :
    0 ≤ (∑ u ∈ range (L+1), ∑ a ∈ range (min u (L-u)+1),
        (-1:ℤ[X])^a * X^(u*(u+2*(k+p)) + a*(a+k+2*p) + a.choose 2) *
        qbinom k a * qbinom ((k+p)+L-u-a) (k+p) *
        (qbinom ((k+p)+L-u) a * qPoch a)^2 *
        qbinom (L+2*(k+p)) (u-a)).coeff i := by
  by_cases hd : i ≤ L*(L+4*(k+p))
  swap
  · exact outside k p L i (.inr (.inl (by omega)))
  have g := stable_edge k p L (L*(L+4*(k+p))-i) (by omega) (by omega)
  rw [Nat.sub_sub_self hd] at g
  rw [g]
  exact h (k+p) k _ hk (by omega)

theorem main : H1 → H2 → OMA.R_mo_85863_R1.H2 := by
  intro stable middle n k i hn hk hlo hhi
  dsimp only
  by_cases hu : i+n < n*(n+4*k)
  · have z := zero_shift
    unfold OMA.R_mo_85863_R1.H1 at z
    have e := OMA.R_mo_85863_R1.transfer n k k
    simp_rw [z] at e
    have g := middle n k i hn hk hlo hhi hu
    rw [e] at g
    exact g
  rw [whole_exchange, finsetSum_coeff]
  apply sum_nonneg
  intro p hp
  have hp' := mem_range.mp hp
  let L := n-2*p
  have hn' : n=L+2*p := by unfold L; omega
  rw [coeff_mul]
  apply sum_nonneg
  intro v hv
  have he : v.1 + v.2 = i := HasAntidiagonal.mem_antidiagonal.mp hv
  have deg := natDegree_mul_le_of_le
    (natDegree_X_pow (R:=ℤ) (p*(2*p+3*k))).le
    (q_monic (Nat.le_add_left p k)).natDegree_eq.le
  rw [Nat.add_sub_cancel] at deg
  by_cases h : p*(2*p+3*k)+p*k < v.1
  · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt h), zero_mul]
  refine mul_nonneg (pos_mul (pos_x _) (pos_q _ _) _) (top_group stable k p L v.2 hk ?_)
  rw [hn'] at hu
  nlinarith only [hu, he, h, Nat.mul_le_mul_right p hk, Nat.zero_le (p^2)]

end OMA.R_mo_85863_R1_H2_R1
