import OMAStatements.S_mo_201554
import Mathlib.Algebra.Polynomial.RingDivision

/-!
## The corrected identity of MO 201554 in every commutative ring
Source: https://mathoverflow.net/questions/201554 and issue #168002.
The middle coefficient is 2, as in the existing finite statement.
At n=2 and x=1 the printed version gives -8 instead of 2.
-/
namespace FactorialIdentity
open Finset
variable {R : Type*} [CommRing R] (x : R)

/-- Binomial transform with both complementary indices exposed. -/
def mix (n : ℕ) (f : ℕ → ℕ → R) : R :=
  ∑ i ∈ range (n+1), (n.choose i : R) * f i (n-i)

lemma step (n : ℕ) (f : ℕ → ℕ → R) :
    mix (n+1) f = mix n (fun i k => f (i+1) k + f i (k+1)) := by
  have pas : ∀ i, ((n+1).choose i : R) =
      (n.choose i : R) + (if i = 0 then 0 else (n.choose (i-1) : R)) := by
    rintro (_|i)
    · simp
    · simp [Nat.choose_succ_succ,add_comm]
  unfold mix
  simp_rw [pas, add_mul, mul_add]
  rw [sum_add_distrib, sum_add_distrib, add_comm]
  congr 1
  · rw [sum_range_succ']
    simp
  · rw [sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show n+1-i=n-i+1 by omega]

def g (n a : ℕ) : R :=
  mix n fun i k => ((a+i).factorial : R) * x^k

lemma gsucc (n a : ℕ) : g x (n+1) a = g x n (a+1) + x*g x n a := by
  unfold g
  rw [step]
  unfold mix
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [show a+(i+1)=a+1+i by omega,pow_succ]
  ring

def C (j d : ℕ) : R :=
  mix j fun i k => (d.ascFactorial k : R) * x^(2*i+k)

lemma csucc (j d : ℕ) :
    C x (j+1) d = x^2 * C x j d + x * d * C x j (d+1) := by
  unfold C
  rw [step]
  unfold mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial, Nat.cast_mul, show 2*(i+1)+(j-i) = 2*i+(j-i)+2 by omega,
    show 2*i+(j-i+1) = 2*i+(j-i)+1 by omega, pow_add, pow_succ]
  ring

lemma diff (j d : ℕ) :
    C x (j+1) (d+1) = C x (j+1) d + x * (↑j+1) * C x j (d+1) := by
  induction j generalizing d with
  | zero =>
    simp [csucc,show ∀ t, C x 0 t = 1 by intro t; simp [C,mix]]
    ring
  | succ j ih =>
    rw [csucc (j := j+1), csucc (j := j+1), ih (d+1)]
    have h : C x (j+1) d = C x (j+1) (d+1) - x * (↑j+1) * C x j (d+1) := by
      rw [ih d]; ring
    rw [h, csucc x j (d+1)]
    push_cast
    ring

def q (j a b : ℕ) : R :=
  (a.factorial : R) * b.factorial * C x j (a+b+2)

lemma qsucc (j a b : ℕ) :
    q x (j+1) a b = x^2 * q x j a b + x * (q x j (a+1) b + q x j a (b+1)) := by
  unfold q
  rw [csucc, show a+1+b+2=a+b+2+1 by omega, show a+(b+1)+2=a+b+2+1 by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

lemma expand (m a b : ℕ) : g x m a * g x m b =
    mix m (fun j h => q x j (a+h) (b+h)) := by
  induction m generalizing a b with
  | zero => simp [g, q, C, mix]
  | succ m ih =>
    rw [step, gsucc, gsucc]
    rw [show (g x m (a+1)+x*g x m a)*(g x m (b+1)+x*g x m b) =
      x^2*(g x m a*g x m b) + x*(g x m (a+1)*g x m b + g x m a*g x m (b+1)) +
      g x m (a+1)*g x m (b+1) by ring]
    simp only [ih]
    unfold mix
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [qsucc, show a+1+(m-j)=a+(m-j)+1 by omega, show b+1+(m-j)=b+(m-j)+1 by omega,
      ← Nat.add_assoc a (m-j) 1, ← Nat.add_assoc b (m-j) 1]
    ring

def Z (n : ℕ) : R :=
  ∑ k ∈ range (n+1), (n.descFactorial k : R) * x^(n-k)

lemma Zg (n : ℕ) : Z x n = g x n 0 := by
  unfold Z g mix
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.zero_add,Nat.cast_mul]
  ring

def D (m : ℕ) : R :=
  x^2 * Z x (m+1) * Z x m - 2*x*Z x (m+2)*Z x m + Z x (m+2)*Z x (m+1)

lemma kernel (m : ℕ) :
    D x m = g x m 2 * g x m 1 +
      x * (2 * (g x m 1 * g x m 1) - g x m 2 * g x m 0) := by
  unfold D
  simp only [Zg,gsucc]
  ring

def A (j h : ℕ) : R := q x j (h+2) (h+1)
def B (j h : ℕ) : R := x * (2 * q x j (h+1) (h+1) - q x j (h+2) h)
def W (j h : ℕ) : R :=
  ((h+2).factorial : R) * (h+1).factorial * C x j (2*h+6)

lemma splitD (m : ℕ) : D x m = mix m (A x) + mix m (B x) := by
  rw [kernel,expand,expand,expand]
  unfold mix
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [A,B]
  rw [Nat.zero_add, Nat.add_comm 2 (m-j), Nat.add_comm 1 (m-j)]
  ring

lemma shift (m j : ℕ) (hj : j < m) :
    (m.choose j : R) * B x j (m-j) =
      (m.choose (j+1) : R) * (W x (j+1) (m-(j+1)) - A x (j+1) (m-(j+1))) := by
  let h := m-(j+1)
  have e : m-j = h+1 := by omega
  have c := Nat.choose_succ_right_eq m j
  rw [e] at c
  have cc := congrArg (fun t : ℕ => (t : R)) c
  push_cast at cc
  change _ = _ * (W x (j+1) h - A x (j+1) h)
  rw [e]
  unfold B W A q
  rw [show h+1+1+(h+1+1)+2=2*h+6 by omega,show h+1+2+(h+1)+2=2*h+6 by omega,
    show h+2+(h+1)+2=2*h+5 by omega, show 2*h+6=2*h+5+1 by omega,
    diff x j (2*h+5)]
  rw [show h+1+1=h+2 by omega,show h+1+2=h+2+1 by omega,
    Nat.factorial_succ (h+2), Nat.factorial_succ (h+1)]
  push_cast
  calc
    _ = ((m.choose j : R) * (↑h+1)) *
        (x * (↑h+2) * ((h+1).factorial : R)^2 * C x j (2*h+5+1)) := by ring
    _ = _ := by rw [← cc]; ring

lemma combined (m : ℕ) : D x m = mix m (W x) := by
  rw [splitD, ← eq_sub_iff_add_eq', show mix m (W x) - mix m (A x) =
      ∑ j ∈ range (m+1), (m.choose j : R) * (W x j (m-j) - A x j (m-j)) by
        simp only [mix,mul_sub,sum_sub_distrib]]
  unfold mix
  rw [sum_range_succ, sum_range_succ']
  have b0 : B x m 0 = 0 := by
    simp [B,q,Nat.factorial]
  have a0 : W x 0 m = A x 0 m := by simp [W,A,q,C,mix]
  rw [Nat.sub_self,b0,mul_zero,add_zero,Nat.sub_zero,a0,sub_self,mul_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  exact shift x m j (mem_range.mp hj)

/-- The double sum as written in (1). -/
def rhs (n : ℕ) : R :=
  ∑ j ∈ range (n-1), ∑ i ∈ range (j+1),
    (((n-j).factorial * (n-j-1).factorial * (j-i).factorial *
      (n-2).choose j * j.choose i * (2*n+1-i-j).choose (j-i) : ℕ) : R) * x^(i+j)

theorem all_n (n : ℕ) (hn : 2 ≤ n) :
    x^2 * Z x (n-1) * Z x (n-2) - 2*x*Z x n * Z x (n-2) + Z x n * Z x (n-1) =
      rhs x n := by
  rw [show n-1=n-2+1 by omega]
  have h : n-2+2=n := by omega
  have a := combined x (n-2)
  unfold D at a
  rw [h] at a
  rw [a]
  unfold mix rhs
  rw [show n-1=n-2+1 by omega]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  unfold W C mix
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.ascFactorial_eq_factorial_mul_choose',
    show (2*(n-2-j)+6)+(j-i)-1 = 2*n+1-i-j by omega,
    show n-2-j+2=n-j by omega, show n-2-j+1=n-j-1 by omega,
    show 2*i+(j-i)=i+j by omega]
  push_cast
  ring

end FactorialIdentity

theorem OMA.generalIdentity : OMA.S_mo_201554.GeneralIdentity := by
  intro n hn
  exact FactorialIdentity.all_n (Polynomial.X : Polynomial ℤ) n hn

namespace OMA.S_mo_201554
open Finset Polynomial

noncomputable def DWith (n : ℕ) (c : ℤ) : ℤ[X] :=
  X^2 * Z (n-1) * Z (n-2) - (c : ℤ[X]) * X * Z n * Z (n-2) + Z n * Z (n-1)

lemma Z_constant (n : ℕ) : constantCoeff (Z n) = (n.factorial : ℤ) := by
  have hx : constantCoeff (X : ℤ[X]) = 0 := coeff_X_zero
  unfold Z
  rw [map_sum, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · simp [Nat.descFactorial_self]
  · intro k hk hne
    rw [mem_range] at hk
    rw [map_mul, map_pow, hx, zero_pow (show n-k ≠ 0 by omega), mul_zero]

lemma Z_ne_zero (n : ℕ) : Z n ≠ 0 := by
  intro h
  have a := Z_constant n
  rw [h, map_zero] at a
  exact (Nat.ne_of_gt (Nat.factorial_pos n)) (by exact_mod_cast a.symm)

theorem difference (n : ℕ) (hn : 2 ≤ n) (c : ℤ) :
    DWith n c - R n = (2 - (c : ℤ[X])) * X * Z n * Z (n-2) := by
  rw [← OMA.generalIdentity n hn]
  unfold DWith D
  ring

theorem identity_iff (n : ℕ) (hn : 2 ≤ n) (c : ℤ) :
    DWith n c = R n ↔ c = 2 := by
  rw [← sub_eq_zero, difference n hn c]
  simp only [mul_eq_zero, Z_ne_zero, X_ne_zero, or_false, sub_eq_zero]
  constructor
  · intro h
    have e := congrArg constantCoeff h
    simpa using e.symm
  · rintro rfl
    simp

theorem original_fails (n : ℕ) (hn : 2 ≤ n) :
    DWith n (2 * (n : ℤ)) ≠ R n := by
  intro h
  have he := (identity_iff n hn _).mp h
  omega


end OMA.S_mo_201554

theorem OMA.solution : type_of% @OMA.S_mo_201554.main := by
  intro n hn
  exact OMA.generalIdentity n (Finset.mem_Icc.mp hn).1
