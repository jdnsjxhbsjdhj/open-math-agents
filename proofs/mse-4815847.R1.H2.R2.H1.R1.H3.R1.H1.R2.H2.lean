import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1_H1_R2

-- Credit: @istamenkovic
/-!
Pascal cuts with slope strictly between n/9 and n/7.

Based on the paper and exact computation by @qtyan0721, assisted by OpenAI
Codex (GPT-6), in research/mo-514243/quartic at commit
8096a0baf3c9e9e81fe0513ff32af8a586b1b4ea of qtyan0721/open-math-agents.
The geometric proof at the end adapts that work under Apache 2.0.
The reflected-prefix and two-row arguments also draw on @William7743,
@YOHSUKE-TAKAHASHI, @thejaytang and @Ho2ru.

A balanced cut forces a narrow band for a binomial prefix. For t < 10000
we exclude the band by monotonicity and directed integer bounds. For
larger t, the exact recurrence forces k/t within 17000000000000/t^5
of a fourth-order expansion at the cubic root. We compute the expansion
and an integral quartic from their defining equations. The quartic rules
out t at least 10^19. In between, a signed bound on the linear residual
restricts each dyadic block to finitely many arithmetic progressions.
All finite evaluations and bounds are checked in Lean.
-/

/-!
Computed coefficient arithmetic for α³ = 1 - 3α + 2α².
The representation follows the cubic field used in qtyan0721's certificate.
Every operation is checked by evaluation; no field or solver oracle is assumed.
-/

namespace PascalCubic

structure Coeff where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
deriving DecidableEq, Repr

def zero : Coeff := ⟨0, 0, 0⟩
def one : Coeff := ⟨1, 0, 0⟩
def alpha : Coeff := ⟨0, 1, 0⟩

def add (a b : Coeff) : Coeff := ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2⟩
def neg (a : Coeff) : Coeff := ⟨-a.c0, -a.c1, -a.c2⟩
def sub (a b : Coeff) : Coeff := add a (neg b)
def scale (q : ℚ) (a : Coeff) : Coeff := ⟨q*a.c0, q*a.c1, q*a.c2⟩

def mul (a b : Coeff) : Coeff :=
  let l := a.c1*b.c2+a.c2*b.c1+2*a.c2*b.c2
  ⟨a.c0*b.c0+l,
   a.c0*b.c1+a.c1*b.c0-3*l+a.c2*b.c2,
   a.c0*b.c2+a.c1*b.c1+a.c2*b.c0+2*l-3*a.c2*b.c2⟩

def eval (x : ℝ) (a : Coeff) : ℝ := a.c0+a.c1*x+a.c2*x^2

def bound (a : Coeff) : ℚ := |a.c0|+|a.c1|+|a.c2|

@[simp] theorem eval_zero (x : ℝ) : eval x zero = 0 := by simp [eval, zero]
@[simp] theorem eval_one (x : ℝ) : eval x one = 1 := by simp [eval, one]
@[simp] theorem eval_alpha (x : ℝ) : eval x alpha = x := by simp [eval, alpha]

theorem eval_add (x : ℝ) (a b : Coeff) : eval x (add a b) = eval x a + eval x b := by
  dsimp [eval, add]
  push_cast
  ring

theorem eval_neg (x : ℝ) (a : Coeff) : eval x (neg a) = -eval x a := by
  dsimp [eval, neg]
  push_cast
  ring

theorem eval_sub (x : ℝ) (a b : Coeff) : eval x (sub a b) = eval x a - eval x b := by
  rw [sub, eval_add, eval_neg]
  ring

theorem eval_scale (x : ℝ) (q : ℚ) (a : Coeff) : eval x (scale q a) = q * eval x a := by
  dsimp [eval, scale]
  push_cast
  ring

theorem eval_mul (x : ℝ) (hx : x^3 = 1-3*x+2*x^2) (a b : Coeff) :
    eval x (mul a b) = eval x a * eval x b := by
  have h4 : x^4 = 2-5*x+x^2 := by
    calc
      x^4 = x*x^3 := by ring
      _ = x*(1-3*x+2*x^2) := by rw [hx]
      _ = 2*x^3-3*x^2+x := by ring
      _ = _ := by rw [hx]; ring
  dsimp [eval, mul]
  push_cast
  ring_nf
  simp only [hx, h4]
  ring

theorem bound_nonneg (a : Coeff) : 0 ≤ bound a := by unfold bound; positivity

theorem eval_abs_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (a : Coeff) :
    |eval x a| ≤ (bound a : ℝ) := by
  have hx2 : x^2 ≤ 1 := by nlinarith
  have h1 : |(a.c1 : ℝ)*x| ≤ |(a.c1 : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_of_le_one_right (abs_nonneg _) hx1
  have h2 : |(a.c2 : ℝ)*x^2| ≤ |(a.c2 : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg _) hx2
  calc
    |eval x a| ≤ |(a.c0 : ℝ)+(a.c1 : ℝ)*x|+|(a.c2 : ℝ)*x^2| := abs_add_le _ _
    _ ≤ (|(a.c0 : ℝ)|+|(a.c1 : ℝ)*x|)+|(a.c2 : ℝ)*x^2| :=
      add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ |(a.c0 : ℝ)|+|(a.c1 : ℝ)|+|(a.c2 : ℝ)| := by linarith
    _ = (bound a : ℝ) := by simp [bound]

end PascalCubic

/-!
Dense coefficient computations with checked real evaluation and remainder bounds.
Lists are in increasing degree order and are evaluated by Horner's rule.
-/

namespace PascalDense

abbrev Poly := List PascalCubic.Coeff

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => PascalCubic.add a b :: add p q

def scale (a : PascalCubic.Coeff) : Poly → Poly
  | [] => []
  | b::p => PascalCubic.mul a b :: scale a p

def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => add (scale a q) (PascalCubic.zero :: mul p q)

def pow (p : Poly) : ℕ → Poly
  | 0 => [PascalCubic.one]
  | n+1 => mul p (pow p n)

def coeff (p : Poly) (i : ℕ) : PascalCubic.Coeff := p.getD i PascalCubic.zero

def eval (x h : ℝ) : Poly → ℝ
  | [] => 0
  | a::p => PascalCubic.eval x a + h * eval x h p

def normAt (r : ℚ) : Poly → ℚ
  | [] => 0
  | a::p => PascalCubic.bound a + r * normAt r p

theorem eval_add (x h : ℝ) (p q : Poly) :
    eval x h (add p q) = eval x h p + eval x h q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q =>
      simp only [add, eval, PascalCubic.eval_add, ih]
      ring

theorem eval_scale (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2)
    (a : PascalCubic.Coeff) (p : Poly) :
    eval x h (scale a p) = PascalCubic.eval x a * eval x h p := by
  induction p with
  | nil => simp [scale, eval]
  | cons b p ih =>
    simp only [scale, eval, PascalCubic.eval_mul x hx, ih]
    ring

theorem eval_mul (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (p q : Poly) :
    eval x h (mul p q) = eval x h p * eval x h q := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale x h hx, eval, PascalCubic.eval_zero, ih]
    ring

theorem eval_pow (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (p : Poly) (n : ℕ) :
    eval x h (pow p n) = (eval x h p)^n := by
  induction n with
  | zero => simp [pow, eval]
  | succ n ih =>
    simp only [pow, eval_mul x h hx, ih, pow_succ]
    ring

theorem normAt_nonneg (r : ℚ) (hr : 0 ≤ r) (p : Poly) : 0 ≤ normAt r p := by
  induction p with
  | nil => simp [normAt]
  | cons a p ih =>
    exact add_nonneg (PascalCubic.bound_nonneg a) (mul_nonneg hr ih)

theorem eval_abs_le (x h : ℝ) (r : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : 0 ≤ r) (hh : |h| ≤ (r : ℝ)) (p : Poly) :
    |eval x h p| ≤ (normAt r p : ℝ) := by
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  induction p with
  | nil => simp [eval, normAt]
  | cons a p ih =>
    calc
      |eval x h (a::p)| ≤ |PascalCubic.eval x a|+|h*eval x h p| := abs_add_le _ _
      _ = |PascalCubic.eval x a| + |h| * |eval x h p| := by rw [abs_mul]
      _ ≤ (PascalCubic.bound a : ℝ)+(r : ℝ)*(normAt r p : ℝ) :=
        add_le_add (PascalCubic.eval_abs_le x hx0 hx1 a)
          (mul_le_mul hh ih (abs_nonneg _) hrR)
      _ = (normAt r (a::p) : ℝ) := by simp [normAt]

theorem eval_split (x h : ℝ) (p : Poly) (m : ℕ) :
    eval x h p = eval x h (p.take m) + h^m * eval x h (p.drop m) := by
  induction m generalizing p with
  | zero => simp [eval]
  | succ m ih =>
    cases p with
    | nil => simp [eval]
    | cons a p =>
      simp only [List.take_succ_cons, List.drop_succ_cons, eval]
      rw [ih p, pow_succ]
      ring

theorem eval_take_zero (x h : ℝ) (p : Poly) (m : ℕ)
    (hz : ∀ i < m, coeff p i = PascalCubic.zero) :
    eval x h (p.take m) = 0 := by
  induction m generalizing p with
  | zero => simp [eval]
  | succ m ih =>
    cases p with
    | nil => simp [eval]
    | cons a p =>
      have ha := hz 0 (by omega)
      change a = PascalCubic.zero at ha
      have ht : ∀ i < m, coeff p i = PascalCubic.zero := by
        intro i hi
        have hc := hz (i+1) (by omega)
        change coeff p i = PascalCubic.zero at hc
        exact hc
      simp [List.take, eval, ha, ih p ht]

theorem remainder_bound (x h : ℝ) (r : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : 0 ≤ r) (hh : |h| ≤ (r : ℝ)) (p : Poly) (m : ℕ)
    (hz : ∀ i < m, coeff p i = PascalCubic.zero) :
    |eval x h p| ≤ |h|^m * (normAt r (p.drop m) : ℝ) := by
  rw [eval_split x h p m, eval_take_zero x h p m hz, zero_add, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (eval_abs_le x h r hx0 hx1 hr hh (p.drop m))
    (by positivity)

end PascalDense

/-!
Generate the recurrence approximation and its implicit root coefficients.
The construction follows qtyan0721's quartic argument. No coefficient table
is supplied: all coefficients are obtained by finite rational operations.
-/

namespace PascalGenerated
open PascalCubic PascalDense

abbrev Laurent := List ℚ

def rat (q : ℚ) : Coeff := ⟨q, 0, 0⟩

def firstA : Laurent := List.ofFn fun r : Fin 10 =>
  if r.val=0 then -1/2 else if r.val=1 then 1/2 else 0

/-- The coefficient of X^r in the alternating sum of derivative quotients. -/
def derivativeSum (previous : List Laurent) (r : ℕ) : ℚ :=
  let j := previous.length
  (List.range j).foldl (fun total i =>
    let d := i+1
    if d ≤ r then
      total + (-1 : ℚ)^d * 2^d * ((r-1).choose d : ℚ) *
        ((previous.getD (j-d) []).getD (r-d) 0)
    else total) 0

def nextA (previous : List Laurent) : Laurent := List.ofFn fun r : Fin 10 =>
  let s := derivativeSum previous
  let shifted := if r.val=0 then 0 else s (r.val-1)
  let old := if r.val=0 then 0 else
    (previous.getD (previous.length-1) []).getD (r.val-1) 0
  (shifted-s r.val)/2-old

def makeAs : ℕ → List Laurent
  | 0 => [firstA]
  | n+1 => let previous := makeAs n; previous ++ [nextA previous]

def A (j r : ℕ) : ℚ := ((makeAs 4).getD j []).getD r 0

def H : Poly := [PascalCubic.zero, PascalCubic.one]
def constant (a : Coeff) : Poly := [a]
def polySub (p q : Poly) : Poly := PascalDense.add p (PascalDense.scale (rat (-1)) q)

/-- q^9 A_j(1/q), as a polynomial with computed rational coefficients. -/
def scaledA (j : ℕ) (q : Poly) : Poly :=
  (List.range 10).foldl (fun total r =>
    PascalDense.add total (PascalDense.scale (rat (A j r)) (PascalDense.pow q (9-r)))) []

/-- The denominator-cleared residual of the two-entry implicit equation. -/
def residual (y : Poly) : Poly :=
  let q := polySub (constant PascalCubic.one) (PascalDense.scale (rat 2) y)
  let s := (List.range 5).foldl (fun total j =>
    PascalDense.add total (PascalDense.mul (PascalDense.pow H j) (scaledA j q))) []
  polySub
    (PascalDense.mul
      (PascalDense.mul (PascalDense.add y H)
        (PascalDense.add y (PascalDense.scale (rat 2) H))) s)
    (PascalDense.mul
      (PascalDense.mul (polySub (constant PascalCubic.one) y)
        (PascalDense.add (constant PascalCubic.one) H))
      (PascalDense.pow q 9))

/-- Extract the initial derivative by varying y and subtracting the explicit h term. -/
def initialDerivative : Coeff :=
  PascalCubic.sub (coeff (residual [PascalCubic.alpha, PascalCubic.one]) 1)
    (coeff (residual [PascalCubic.alpha]) 1)

def coordinate (a : Coeff) (i : Fin 3) : ℚ :=
  if i=0 then a.c0 else if i=1 then a.c1 else a.c2

def basis (j : Fin 3) : Coeff :=
  ⟨if j=0 then 1 else 0, if j=1 then 1 else 0, if j=2 then 1 else 0⟩

def multiplicationMatrix (a : Coeff) (i j : Fin 3) : ℚ :=
  coordinate (PascalCubic.mul a (basis j)) i

def determinant (m : Fin 3 → Fin 3 → ℚ) : ℚ :=
  m 0 0*m 1 1*m 2 2 + m 0 1*m 1 2*m 2 0 + m 0 2*m 1 0*m 2 1 -
    m 0 2*m 1 1*m 2 0 - m 0 1*m 1 0*m 2 2 - m 0 0*m 1 2*m 2 1

/-- A computed Cramer solve. Its use below is validated by an exact product check. -/
def inverse (a : Coeff) : Coeff :=
  let m := multiplicationMatrix a
  let d := determinant m
  ⟨(m 1 1*m 2 2-m 1 2*m 2 1)/d,
   (m 1 2*m 2 0-m 1 0*m 2 2)/d,
   (m 1 0*m 2 1-m 1 1*m 2 0)/d⟩

def derivativeInverse : Coeff := inverse initialDerivative

def nextRoot (y : Poly) : Poly :=
  y ++ [PascalCubic.mul (PascalCubic.neg (coeff (residual y) y.length)) derivativeInverse]

def rootSeries : ℕ → Poly
  | 0 => [PascalCubic.alpha]
  | n+1 => nextRoot (rootSeries n)

def Y : Poly := rootSeries 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem derivative_product : PascalCubic.mul initialDerivative derivativeInverse = PascalCubic.one := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem residual_low_coefficients :
    (List.range 5).all (fun i => decide (coeff (residual Y) i = PascalCubic.zero)) = true := by
  decide +kernel

theorem residual_vanishes (i : ℕ) (hi : i < 5) : coeff (residual Y) i = PascalCubic.zero := by
  have h := List.all_eq_true.mp residual_low_coefficients i (List.mem_range.mpr hi)
  exact of_decide_eq_true h

end PascalGenerated

/-! Explicit bounds on the computed coefficients, checked by the kernel. -/

namespace PascalSeriesBounds
open PascalCubic PascalDense PascalGenerated

def derivativeNorm (j d : ℕ) : ℚ :=
  ((List.range 10).map fun r =>
    |A j r| * (2 : ℚ)^d * ((r+d-1).choose d : ℚ) * (9 : ℚ)^(r+d)).sum

def recurrenceError : ℚ :=
  9 * (derivativeNorm 4 0 + (4/9 : ℚ) *
    ((List.range 5).map fun j => derivativeNorm j (5-j)).sum)

def valueCorrection : ℚ :=
  ((List.range 4).map fun j => derivativeNorm (j+1) 0 / (10000 : ℚ)^(j+1)).sum

def slopeCorrection : ℚ :=
  ((List.range 4).map fun j => derivativeNorm (j+1) 1 / (10000 : ℚ)^(j+1)).sum

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem recurrenceError_le : recurrenceError ≤ 15000000000000 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem valueCorrection_le : valueCorrection ≤ 1/10 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem slopeCorrection_le : slopeCorrection ≤ 4 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem Y_length : Y.length = 5 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem Y_head : Y.take 1 = [PascalCubic.alpha] := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem Y_tail_le : normAt (1/10000) (Y.drop 1) ≤ 6 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem Y_second_tail_le : normAt (1/10000) (Y.drop 2) ≤ 491 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem residual_budget :
    (15000000000000 : ℚ)+1+
      normAt (1/10000) ((residual Y).drop 5) * (25/3 : ℚ)^9 ≤
        17000000000000 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem residual_bound (x h : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hh : |h| ≤ (1/10000 : ℝ)) :
    |PascalDense.eval x h (residual Y)| ≤ |h|^5 *
      (normAt (1/10000) ((residual Y).drop 5) : ℝ) := by
  apply PascalDense.remainder_bound x h (1/10000) hx0 hx1 (by norm_num)
    (by norm_num at hh ⊢; exact hh) (residual Y) 5
  exact residual_vanishes

end PascalSeriesBounds

/-! Exact, computed coefficient identities behind the Pascal recurrence approximation. -/

namespace PascalRecurrencePolynomials
open PascalCubic PascalDense PascalGenerated

def aPoly (j : ℕ) : Poly := (List.range 10).map fun r => rat (A j r)
def dPoly (j d : ℕ) : Poly := List.replicate d PascalCubic.zero ++
  (List.range 10).map fun r => rat (A j r * 2^d * ((r+d-1).choose d : ℚ))

def derivativeSumPoly (j : ℕ) : Poly :=
  (List.range j).foldl (fun total i => PascalDense.add total
    (PascalDense.scale (rat ((-1 : ℚ)^(i+1))) (dPoly (j-(i+1)) (i+1)))) []

def factor : Poly := [rat (-1/2), rat (1/2)]
def pad (p : Poly) : Poly := p ++ List.replicate (32-p.length) PascalCubic.zero

def recurrenceLeft (j : ℕ) : Poly := PascalDense.add (aPoly (j+1)) (PascalDense.mul H (aPoly j))
def recurrenceRight (j : ℕ) : Poly := PascalDense.mul factor (derivativeSumPoly (j+1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem initial_identity : pad (aPoly 0) = pad factor := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem derivative_zero_identity :
    (List.range 5).all (fun j => decide (pad (dPoly j 0) = pad (aPoly j))) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem recurrence_identities :
    (List.range 4).all (fun j => decide (pad (recurrenceLeft j) = pad (recurrenceRight j))) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem origin_identities :
    (List.range 5).all (fun j => decide (((List.range 10).map (A j)).sum = 0)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_append (x h : ℝ) (p q : Poly) :
    PascalDense.eval x h (p++q) = PascalDense.eval x h p + h^p.length*PascalDense.eval x h q := by
  induction p with
  | nil => simp [PascalDense.eval]
  | cons a p ih =>
    simp only [List.cons_append, PascalDense.eval, List.length_cons, ih, pow_succ]
    ring

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_replicate_zero (x h : ℝ) (n : ℕ) :
    PascalDense.eval x h (List.replicate n PascalCubic.zero) = 0 := by
  induction n with
  | zero => simp [PascalDense.eval]
  | succ n ih => simp [List.replicate_succ, PascalDense.eval, ih]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_pad (x h : ℝ) (p : Poly) : PascalDense.eval x h (pad p) = PascalDense.eval x h p := by
  simp [pad, eval_append, eval_replicate_zero]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_rat (x : ℝ) (q : ℚ) : PascalCubic.eval x (rat q) = (q : ℝ) := by
  simp [rat, PascalCubic.eval]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_map_range (x h : ℝ) (n : ℕ) (f : ℕ → ℚ) :
    PascalDense.eval x h ((List.range n).map fun r => rat (f r)) =
      ∑ r ∈ Finset.range n, (f r : ℝ)*h^r := by
  induction n with
  | zero => simp [PascalDense.eval]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      eval_append, List.length_map, List.length_range, PascalDense.eval, eval_rat,
      mul_zero, add_zero, ih, Finset.sum_range_succ]
    ring

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_aPoly (x v : ℝ) (j : ℕ) :
    PascalDense.eval x v (aPoly j) = ∑ r ∈ Finset.range 10, (A j r : ℝ)*v^r :=
  eval_map_range x v 10 (A j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_dPoly (x v : ℝ) (j d : ℕ) :
    PascalDense.eval x v (dPoly j d) =
      ∑ r ∈ Finset.range 10, (A j r : ℝ)*2^d*((r+d-1).choose d : ℝ)*v^(r+d) := by
  rw [dPoly, eval_append, eval_replicate_zero, zero_add, List.length_replicate, eval_map_range,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  push_cast
  rw [pow_add]
  ring

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem sum_list_range {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem eval_derivativeSumPoly (x v : ℝ) (hx : x^3 = 1-3*x+2*x^2) (j : ℕ) :
    PascalDense.eval x v (derivativeSumPoly j) =
      ∑ i ∈ Finset.range j, (-1 : ℝ)^(i+1)*PascalDense.eval x v (dPoly (j-(i+1)) (i+1)) := by
  have fold (es : List ℕ) (acc : Poly) :
      PascalDense.eval x v (es.foldl (fun total i => PascalDense.add total
        (PascalDense.scale (rat ((-1 : ℚ)^(i+1))) (dPoly (j-(i+1)) (i+1)))) acc) =
      PascalDense.eval x v acc + (es.map fun i =>
        (-1 : ℝ)^(i+1)*PascalDense.eval x v (dPoly (j-(i+1)) (i+1))).sum := by
    induction es generalizing acc with
    | nil => simp
    | cons i es ih =>
      simp only [List.foldl_cons, ih, PascalDense.eval_add, PascalDense.eval_scale x v hx,
        eval_rat, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, List.map_cons, List.sum_cons]
      ring
  simpa [derivativeSumPoly, PascalDense.eval, sum_list_range] using fold (List.range j) []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem recurrence_evaluated (x v : ℝ) (hx : x^3 = 1-3*x+2*x^2)
    (j : ℕ) (hj : j < 4) :
    PascalDense.eval x v (aPoly (j+1))+v*PascalDense.eval x v (aPoly j) =
      ((v-1)/2)*PascalDense.eval x v (derivativeSumPoly (j+1)) := by
  have hid := of_decide_eq_true (List.all_eq_true.mp recurrence_identities j (List.mem_range.mpr hj))
  have he := congrArg (PascalDense.eval x v) hid
  simp only [eval_pad, recurrenceLeft, recurrenceRight, PascalDense.eval_add,
    PascalDense.eval_mul x v hx] at he
  have hH : PascalDense.eval x v H = v := by simp [H, PascalDense.eval]
  have hf : PascalDense.eval x v factor = (v-1)/2 := by
    simp [factor, PascalDense.eval, eval_rat]
    ring
  rwa [hH, hf] at he

end PascalRecurrencePolynomials

/-!
Algebraic remainder bounds for the reciprocal powers occurring in the
fourth-order Pascal-prefix approximation. The bounds hold for real variables.
The finite parameter cases prove polynomial inequalities for every u ≥ 0;
no sampled values or external certificate data are used.
-/

namespace PascalReciprocal
open Finset

def truncation (r L : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range (L+1), (-1 : ℝ)^i * ((r+i-1).choose i : ℝ) * u^i

def allowance (r L : ℕ) (u : ℝ) : ℝ :=
  ((r+L).choose (L+1) : ℝ) * u^(L+1)

set_option maxHeartbeats 12000000 in
theorem polynomial_bounds (r L : ℕ) (u : ℝ)
    (hr : 1 ≤ r) (hr' : r ≤ 9) (hL : L ≤ 4) (hu : 0 ≤ u) :
    0 ≤ allowance r L u * (1+u)^r + (1-(1+u)^r * truncation r L u) ∧
    0 ≤ allowance r L u * (1+u)^r - (1-(1+u)^r * truncation r L u) := by
  interval_cases r <;> interval_cases L <;> constructor <;>
    norm_num [allowance, truncation, sum_range_succ, Nat.choose] <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem abs_inv_sub_le (x p b : ℝ) (hx : 0 < x)
    (hlo : 0 ≤ b*x + (1-x*p)) (hhi : 0 ≤ b*x - (1-x*p)) :
    |x⁻¹-p| ≤ b := by
  have he : x⁻¹-p = (1-x*p)/x := by field_simp [ne_of_gt hx]
  rw [he, abs_div, abs_of_pos hx]
  apply (div_le_iff₀ hx).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem reciprocal_remainder (r L : ℕ) (u : ℝ)
    (hr : 1 ≤ r) (hr' : r ≤ 9) (hL : L ≤ 4) (hu : 0 ≤ u) :
    |((1+u)^r)⁻¹ - truncation r L u| ≤ allowance r L u := by
  have h := polynomial_bounds r L u hr hr' hL hu
  exact abs_inv_sub_le _ _ _ (pow_pos (by linarith) _) h.1 h.2

end PascalReciprocal

/-! Algebraic Taylor control for each reciprocal-power term in the recurrence. -/

namespace PascalShiftTaylor
open Finset PascalGenerated PascalSeriesBounds

noncomputable def baseTaylor (r L : ℕ) (q h : ℝ) : ℝ :=
  ∑ d ∈ range (L+1), (-1 : ℝ)^d * 2^d * ((r+d-1).choose d : ℝ) * h^d / q^(r+d)

theorem baseTaylor_factor (r L : ℕ) (q h : ℝ) (hq : q ≠ 0) :
    baseTaylor r L q h = (1/q^r)*PascalReciprocal.truncation r L (2*h/q) := by
  unfold baseTaylor PascalReciprocal.truncation
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [pow_add, div_pow, mul_pow]
  field_simp
  <;> ring

theorem baseTaylor_zero (L : ℕ) (q h : ℝ) (hL : L ≤ 4) (hq : q ≠ 0) :
    baseTaylor 0 L q h = 1 := by
  rw [baseTaylor_factor 0 L q h hq]
  interval_cases L <;> norm_num [PascalReciprocal.truncation, sum_range_succ]

theorem base_remainder (r L : ℕ) (q h : ℝ)
    (hr : r ≤ 9) (hL : L ≤ 4) (hq : 1/9 ≤ q) (hh : 0 ≤ h) :
    |1/(q+2*h)^r-baseTaylor r L q h| ≤
      2^(L+1)*((r+L).choose (L+1) : ℝ)*9^(r+L+1)*h^(L+1) := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  by_cases hr0 : r=0
  · subst r
    rw [baseTaylor_zero L q h hL hqne]
    simp
  have hrpos : 1 ≤ r := by omega
  have hb := PascalReciprocal.reciprocal_remainder r L (2*h/q) hrpos hr hL (by positivity)
  have he : q+2*h = q*(1+2*h/q) := by field_simp <;> ring
  have herr : 1/(q+2*h)^r-baseTaylor r L q h =
      (1/q^r)*(((1+2*h/q)^r)⁻¹-PascalReciprocal.truncation r L (2*h/q)) := by
    rw [baseTaylor_factor r L q h hqne, he, mul_pow]
    simp only [one_div, mul_inv_rev]
    ring
  rw [herr, abs_mul, abs_of_pos (by positivity : 0 < 1/q^r)]
  have hrec : 1/q ≤ (9 : ℝ) := by
    apply (div_le_iff₀ hq0).2
    linarith
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1/q) hrec (r+L+1)
  have hfactor : (1/q^r)*PascalReciprocal.allowance r L (2*h/q) =
      (2^(L+1)*((r+L).choose (L+1) : ℝ)*h^(L+1))*(1/q)^(r+L+1) := by
    unfold PascalReciprocal.allowance
    rw [show r+L+1 = r+(L+1) by omega, pow_add]
    simp only [div_pow, mul_pow, one_pow]
    field_simp
    <;> ring
  calc
    _ ≤ (1/q^r)*PascalReciprocal.allowance r L (2*h/q) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := hfactor
    _ ≤ (2^(L+1)*((r+L).choose (L+1) : ℝ)*h^(L+1))*9^(r+L+1) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end PascalShiftTaylor

/-! Integer bisection generates the rational root enclosure used by the certificate. -/

namespace PascalRoot

def denominator : ℕ := 10^185

def bisect : ℕ → ℕ × ℕ
  | 0 => (0, denominator)
  | n+1 =>
      let p := bisect n
      if p.1+1 < p.2 then
        let middle := (p.1+p.2)/2
        if middle^2*denominator < (denominator-middle)^3 then (middle,p.2)
        else (p.1,middle)
      else p

def lower : ℚ := ((bisect 700).1 : ℚ)/denominator
def upper : ℚ := ((bisect 700).2 : ℚ)/denominator

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem order : lower ≤ upper := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem coarse_bounds : (43/100 : ℚ) < lower ∧ upper < 431/1000 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem positive_left : (0 : ℚ) < (1-lower)^3-lower^2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem negative_right : (1-upper)^3-upper^2 < (0 : ℚ) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem width_bound : upper-lower ≤ 1/(10^185 : ℚ) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem exists_root : ∃ x : ℝ, (lower : ℝ) ≤ x ∧ x ≤ (upper : ℝ) ∧
    x^3 = 1-3*x+2*x^2 := by
  have hlo : (0 : ℝ) < (1-(lower : ℝ))^3-(lower : ℝ)^2 := by
    exact_mod_cast positive_left
  have hhi : (1-(upper : ℝ))^3-(upper : ℝ)^2 < (0 : ℝ) := by
    exact_mod_cast negative_right
  have horder : (lower : ℝ) ≤ upper := by exact_mod_cast order
  have hc : ContinuousOn (fun x : ℝ => (1-x)^3-x^2) (Set.Icc (lower : ℝ) upper) := by
    fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' horder hc ⟨hhi.le,hlo.le⟩
  refine ⟨x,hx.1,hx.2,?_⟩
  nlinarith

noncomputable def root : ℝ := Classical.choose exists_root

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem root_mem : (lower : ℝ) ≤ root ∧ root ≤ (upper : ℝ) :=
  ⟨(Classical.choose_spec exists_root).1, (Classical.choose_spec exists_root).2.1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem root_equation : root^3 = 1-3*root+2*root^2 :=
  (Classical.choose_spec exists_root).2.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem root_coarse : (43/100 : ℝ) < root ∧ root < 431/1000 := by
  have hlo : ((43/100 : ℚ) : ℝ) < (lower : ℝ) := by exact_mod_cast coarse_bounds.1
  have hhi : (upper : ℝ) < ((431/1000 : ℚ) : ℝ) := by exact_mod_cast coarse_bounds.2
  norm_num at hlo hhi
  exact ⟨hlo.trans_le root_mem.1, root_mem.2.trans_lt hhi⟩

end PascalRoot

/-! Uniform real estimates for the generated Laurent approximation. -/

namespace PascalSeriesApproximation
open Finset PascalGenerated PascalSeriesBounds PascalRecurrencePolynomials PascalShiftTaylor

noncomputable def a (j : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ range 10, (A j r : ℝ)*(1/(1-2*y))^r

noncomputable def deriv (j d : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ range 10, (A j r : ℝ)*2^d*((r+d-1).choose d : ℝ)*(1/(1-2*y))^(r+d)

noncomputable def taylor (j L : ℕ) (y h : ℝ) : ℝ :=
  ∑ d ∈ range (L+1), (-1 : ℝ)^d*h^d*deriv j d y

noncomputable def series (y h : ℝ) : ℝ := ∑ j ∈ range 5, h^j*a j y
noncomputable def shiftedSeries (y h : ℝ) : ℝ := ∑ j ∈ range 5, h^j*taylor j (4-j) y h

theorem derivativeNorm_real (j d : ℕ) :
    (derivativeNorm j d : ℝ) =
      ∑ r ∈ range 10, |(A j r : ℝ)| * 2^d*((r+d-1).choose d : ℝ)*9^(r+d) := by
  unfold derivativeNorm
  rw [sum_list_range]
  push_cast
  rfl

theorem a_eq_eval (j : ℕ) (y : ℝ) :
    a j y = PascalDense.eval PascalRoot.root (1/(1-2*y)) (aPoly j) := by
  rw [eval_aPoly]
  rfl

theorem deriv_eq_eval (j d : ℕ) (y : ℝ) :
    deriv j d y = PascalDense.eval PascalRoot.root (1/(1-2*y)) (dPoly j d) := by
  rw [eval_dPoly]
  rfl

theorem deriv_zero (j : ℕ) (y : ℝ) : deriv j 0 y = a j y := by
  simp [deriv, a]

theorem inv_bound (y : ℝ) (hy : y ≤ 4/9) :
    0 ≤ 1/(1-2*y) ∧ 1/(1-2*y) ≤ 9 := by
  have hq : 0 < 1-2*y := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ hq).2
    linarith

theorem deriv_bound (j d : ℕ) (y : ℝ) (hy : y ≤ 4/9) :
    |deriv j d y| ≤ (derivativeNorm j d : ℝ) := by
  rw [deriv, derivativeNorm_real]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hr
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^d),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r+d-1).choose d),
    abs_of_nonneg (pow_nonneg (inv_bound y hy).1 _)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_bound y hy).1 (inv_bound y hy).2 _)
    (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _))

theorem a_bound (j : ℕ) (y : ℝ) (hy : y ≤ 4/9) :
    |a j y| ≤ (derivativeNorm j 0 : ℝ) := by
  simpa only [deriv_zero] using deriv_bound j 0 y hy

theorem taylor_sum (j L : ℕ) (y h : ℝ) :
    taylor j L y h = ∑ r ∈ range 10, (A j r : ℝ)*baseTaylor r L (1-2*y) h := by
  unfold taylor deriv baseTaylor
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro d hd
  simp only [div_pow, one_pow]
  ring

theorem a_remainder (j L : ℕ) (y h : ℝ) (hL : L ≤ 4) (hy : y ≤ 4/9) (hh : 0 ≤ h) :
    |a j (y-h)-taylor j L y h| ≤ (derivativeNorm j (L+1) : ℝ)*h^(L+1) := by
  have he : a j (y-h)-taylor j L y h =
      ∑ r ∈ range 10, (A j r : ℝ)*(1/((1-2*y)+2*h)^r-baseTaylor r L (1-2*y) h) := by
    rw [a, taylor_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    have hq : 1-2*(y-h) = (1-2*y)+2*h := by ring
    rw [hq]
    simp only [div_pow, one_pow]
    ring
  rw [he, derivativeNorm_real, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hr
  rw [abs_mul]
  have hb := base_remainder r L (1-2*y) h (by have := mem_range.mp hr; omega)
    hL (by linarith) hh
  calc
    _ ≤ |(A j r : ℝ)| * (2^(L+1)*((r+L).choose (L+1) : ℝ)*9^(r+L+1)*h^(L+1)) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by
      rw [show r+(L+1)-1 = r+L by omega, show r+(L+1) = r+L+1 by omega]
      ring

theorem initial_formula (y : ℝ) (hy : y ≤ 4/9) : (1-2*y)*a 0 y = y := by
  have hq : 1-2*y ≠ 0 := by linarith
  rw [a_eq_eval]
  have he := congrArg (PascalDense.eval PascalRoot.root (1/(1-2*y))) initial_identity
  simp only [eval_pad] at he
  rw [he]
  simp [factor, PascalDense.eval, eval_rat]
  field_simp
  <;> ring

theorem coefficient_recurrence (j : ℕ) (hj : j < 4) (y : ℝ) (hy : y ≤ 4/9) :
    (1-2*y)*a (j+1) y+a j y =
      y*∑ i ∈ range (j+1), (-1 : ℝ)^(i+1)*deriv (j+1-(i+1)) (i+1) y := by
  have he := recurrence_evaluated PascalRoot.root (1/(1-2*y)) PascalRoot.root_equation j hj
  rw [eval_derivativeSumPoly _ _ PascalRoot.root_equation] at he
  simp_rw [← a_eq_eval, ← deriv_eq_eval] at he
  have hq : 1-2*y ≠ 0 := by linarith
  field_simp at he
  nlinarith [he]

end PascalSeriesApproximation

/-! The generated approximation obeys the Pascal recurrence with a uniform fifth-order error. -/

namespace PascalRecurrenceError
open Finset PascalGenerated PascalSeriesBounds PascalSeriesApproximation PascalRecurrencePolynomials

theorem a_origin (j : ℕ) (hj : j < 5) : a j 0 = 0 := by
  have ho := of_decide_eq_true (List.all_eq_true.mp origin_identities j (List.mem_range.mpr hj))
  rw [sum_list_range] at ho
  simp only [a, mul_zero, sub_zero, div_one, one_pow, mul_one]
  exact_mod_cast ho

theorem series_origin (h : ℝ) : series 0 h = 0 := by
  unfold series
  apply sum_eq_zero
  intro j hj
  rw [a_origin j (mem_range.mp hj), mul_zero]

theorem truncated_residual (y h : ℝ) (hy : y ≤ 4/9) :
    (1-y+h)*series y h-y*(1+shiftedSeries y h) = h^5*a 4 y := by
  have h0 := initial_formula y hy
  have h1 := coefficient_recurrence 0 (by omega) y hy
  have h2 := coefficient_recurrence 1 (by omega) y hy
  have h3 := coefficient_recurrence 2 (by omega) y hy
  have h4 := coefficient_recurrence 3 (by omega) y hy
  norm_num [sum_range_succ] at h1 h2 h3 h4
  norm_num [series, shiftedSeries, taylor, sum_range_succ, deriv_zero]
  linear_combination h0 + h*h1 + h^2*h2 + h^3*h3 + h^4*h4

theorem shifted_error (y h : ℝ) (hy : y ≤ 4/9) (hh : 0 ≤ h) :
    |series (y-h) h-shiftedSeries y h| ≤
      (∑ j ∈ range 5, (derivativeNorm j (5-j) : ℝ))*h^5 := by
  have he : series (y-h) h-shiftedSeries y h =
      ∑ j ∈ range 5, h^j*(a j (y-h)-taylor j (4-j) y h) := by
    simp only [series, shiftedSeries, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  rw [he, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  have hj4 : j ≤ 4 := by have := mem_range.mp hj; omega
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh _)]
  have hb := a_remainder j (4-j) y h (by omega) hy hh
  calc
    _ ≤ h^j*((derivativeNorm j (4-j+1) : ℝ)*h^(4-j+1)) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hh _)
    _ = _ := by
      rw [show 4-j+1 = 5-j by omega, mul_left_comm, ← pow_add, show j+(5-j) = 5 by omega]

theorem norm_nonneg (j d : ℕ) : (0 : ℝ) ≤ derivativeNorm j d := by
  rw [derivativeNorm_real]
  positivity

theorem error_real : (recurrenceError : ℝ) =
    9*((derivativeNorm 4 0 : ℝ)+(4/9 : ℝ)*∑ j ∈ range 5, (derivativeNorm j (5-j) : ℝ)) := by
  unfold recurrenceError
  rw [sum_list_range]
  push_cast
  rfl

theorem residual_bound (y h : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 4/9) (hh : 0 ≤ h) :
    |(1-y+h)*series y h-y*(1+series (y-h) h)| ≤ (recurrenceError : ℝ)/9*h^5 := by
  have ht := truncated_residual y h hy
  have he : (1-y+h)*series y h-y*(1+series (y-h) h) =
      h^5*a 4 y+y*(shiftedSeries y h-series (y-h) h) := by linarith
  have hs := shifted_error y h hy hh
  have hs' : |shiftedSeries y h-series (y-h) h| ≤
      (∑ j ∈ range 5, (derivativeNorm j (5-j) : ℝ))*h^5 := by
    rwa [abs_sub_comm] at hs
  have hsum : 0 ≤ (∑ j ∈ range 5, (derivativeNorm j (5-j) : ℝ))*h^5 := by
    exact mul_nonneg (sum_nonneg (fun j _ => norm_nonneg j (5-j))) (pow_nonneg hh _)
  rw [he]
  calc
    _ ≤ |h^5*a 4 y|+|y*(shiftedSeries y h-series (y-h) h)| := abs_add_le _ _
    _ = h^5*|a 4 y|+y*|shiftedSeries y h-series (y-h) h| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh _), abs_of_nonneg hy0]
    _ ≤ h^5*(derivativeNorm 4 0 : ℝ)+(4/9)*
        ((∑ j ∈ range 5, (derivativeNorm j (5-j) : ℝ))*h^5) :=
      add_le_add (mul_le_mul_of_nonneg_left (a_bound 4 y hy) (pow_nonneg hh _))
        (mul_le_mul hy hs' (abs_nonneg _) (by norm_num))
    _ = _ := by rw [error_real]; ring

end PascalRecurrenceError

/-!
Exact normalized Pascal prefixes for the first checked proof of the slope step.
The recurrence and interval method follow qtyan0721's December 23 quartic note.
-/

namespace PascalRatio
open Finset

def binomPrefix (t k : ℕ) : ℕ := ∑ i ∈ range k, t.choose i

def ratio (t k : ℕ) : ℚ := (binomPrefix t k : ℚ) / (t.choose k : ℚ)

theorem prefix_succ (t k : ℕ) : binomPrefix t (k+1) = binomPrefix t k + t.choose k := by
  simp [binomPrefix, sum_range_succ]

@[simp] theorem ratio_zero (t : ℕ) : ratio t 0 = 0 := by simp [ratio, binomPrefix]

theorem ratio_nonneg (t k : ℕ) : 0 ≤ ratio t k := by unfold ratio; positivity

theorem choose_ratio (t k : ℕ) (hk : k < t) :
    (t.choose (k+1) : ℚ) = (t.choose k : ℚ) * ((t : ℚ)-k) / (k+1) := by
  have hp : (k : ℚ)+1 ≠ 0 := by positivity
  apply (eq_div_iff hp).2
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq t k)
  push_cast [Nat.cast_sub hk.le] at h
  exact h

theorem ratio_step (t k : ℕ) (hk : k < t) :
    ratio t (k+1) = ((k : ℚ)+1) / ((t : ℚ)-k) * (1 + ratio t k) := by
  have hc : (t.choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk.le).ne'
  have ht : (t : ℚ)-k ≠ 0 := by
    have h : (k : ℚ) < t := by exact_mod_cast hk
    linarith
  unfold ratio
  rw [prefix_succ, Nat.cast_add, choose_ratio t k hk]
  field_simp [hc, ht] <;> ring

theorem ratio_le_four (t k : ℕ) (hk : 9*k ≤ 4*t) : ratio t k ≤ 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkt : k < t := by omega
    have ih' : ratio t k ≤ 4 := ih (by omega)
    have ht : (0 : ℚ) < (t : ℚ)-k := by
      have h : (k : ℚ) < t := by exact_mod_cast hkt
      linarith
    have hf : ((k : ℚ)+1) / ((t : ℚ)-k) ≤ 4/5 := by
      apply (div_le_iff₀ ht).2
      have h : (9 : ℚ)*(k+1) ≤ 4*t := by exact_mod_cast hk
      linarith
    have hz : (0 : ℚ) ≤ ((k : ℚ)+1) / ((t : ℚ)-k) := by positivity
    rw [ratio_step t k hkt]
    calc
      _ ≤ (((k : ℚ)+1) / ((t : ℚ)-k)) * 5 :=
        mul_le_mul_of_nonneg_left (by linarith) hz
      _ ≤ 4 := by linarith

theorem ratio_le_succ (t : ℕ) : ∀ k, k < t → ratio t k ≤ ratio t (k+1) := by
  intro k
  induction k with
  | zero => intro _; simpa using ratio_nonneg t 1
  | succ k ih =>
    intro hk
    have hkt : k < t := by omega
    have hprev := ih hkt
    have ha : (0 : ℚ) < (t : ℚ)-k := by
      have h : (k : ℚ) < t := by exact_mod_cast hkt
      linarith
    have hb : (0 : ℚ) < (t : ℚ)-(k+1) := by
      have h : (k+1 : ℚ) < t := by exact_mod_cast hk
      linarith
    have hfac : ((k : ℚ)+1) / ((t : ℚ)-k) ≤
        ((k : ℚ)+2) / ((t : ℚ)-(k+1)) := by
      apply (div_le_div_iff₀ ha hb).2
      have : (0 : ℚ) ≤ t := by positivity
      nlinarith
    have hpos : (0 : ℚ) ≤ ((k : ℚ)+2) / ((t : ℚ)-(k+1)) := by positivity
    calc
      ratio t (k+1) = ((k : ℚ)+1) / ((t : ℚ)-k) * (1+ratio t k) :=
        ratio_step t k hkt
      _ ≤ (((k : ℚ)+2) / ((t : ℚ)-(k+1))) * (1+ratio t k) :=
        mul_le_mul_of_nonneg_right hfac (by linarith [ratio_nonneg t k])
      _ ≤ (((k : ℚ)+2) / ((t : ℚ)-(k+1))) * (1+ratio t (k+1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = ratio t (k+1+1) := by
        convert (ratio_step t (k+1) hk).symm using 1 <;> push_cast <;> ring

theorem floor_div_le (u d : ℕ) (hd : 0 < d) :
    ((u / d : ℕ) : ℚ) ≤ (u : ℚ) / d := by
  apply (le_div_iff₀ (show (0 : ℚ) < d by exact_mod_cast hd)).2
  exact_mod_cast Nat.div_mul_le_self u d

theorem div_le_ceil (u d : ℕ) (hd : 0 < d) :
    (u : ℚ) / d ≤ (((u + d - 1) / d : ℕ) : ℚ) := by
  have hm := Nat.mod_lt (u+d-1) hd
  have he := Nat.mod_add_div (u+d-1) d
  have h : u ≤ d * ((u+d-1)/d) := by omega
  apply (div_le_iff₀ (show (0 : ℚ) < d by exact_mod_cast hd)).2
  exact_mod_cast (show u ≤ ((u+d-1)/d)*d by simpa [Nat.mul_comm] using h)

def lowerStep (scale i d lo : ℕ) : ℕ := ((lo+scale)*i)/d

def upperStep (scale i d hi : ℕ) : ℕ := ((hi+scale)*i+d-1)/d

theorem lowerStep_sound (scale i d lo : ℕ) (r : ℚ) (hd : 0 < d)
    (hlo : (lo : ℚ) ≤ scale*r) :
    (lowerStep scale i d lo : ℚ) ≤ scale * ((i : ℚ)/d * (1+r)) := by
  have hdq : (0 : ℚ) ≤ d := by positivity
  have hiq : (0 : ℚ) ≤ i := by positivity
  calc
    _ ≤ (((lo+scale)*i : ℕ) : ℚ) / d := floor_div_le _ _ hd
    _ ≤ (((scale : ℚ)*r+scale)*i)/d := by
      push_cast
      apply div_le_div_of_nonneg_right _ hdq
      exact mul_le_mul_of_nonneg_right (by linarith) hiq
    _ = _ := by ring

theorem upperStep_sound (scale i d hi : ℕ) (r : ℚ) (hd : 0 < d)
    (hhi : scale*r ≤ (hi : ℚ)) :
    scale * ((i : ℚ)/d * (1+r)) ≤ (upperStep scale i d hi : ℚ) := by
  have hdq : (0 : ℚ) ≤ d := by positivity
  have hiq : (0 : ℚ) ≤ i := by positivity
  calc
    _ = (((scale : ℚ)*r+scale)*i)/d := by ring
    _ ≤ (((hi+scale)*i : ℕ) : ℚ) / d := by
      push_cast
      apply div_le_div_of_nonneg_right _ hdq
      exact mul_le_mul_of_nonneg_right (by linarith) hiq
    _ ≤ _ := div_le_ceil _ _ hd

theorem ratio_step_nat (t k : ℕ) (hk : k < t) :
    ratio t (k+1) = ((k+1 : ℕ) : ℚ) / ((t-k : ℕ) : ℚ) * (1+ratio t k) := by
  rw [ratio_step t k hk, Nat.cast_sub hk.le]
  push_cast
  rfl

/-- An integer interval for a terminal segment of the normalized-prefix
recurrence. The unknown earlier prefix is enclosed between zero and four. -/
def interval (scale t start : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 4*scale)
  | j+1 =>
      let q := interval scale t start j
      (lowerStep scale (start+j+1) (t-(start+j)) q.1,
       upperStep scale (start+j+1) (t-(start+j)) q.2)

theorem interval_sound (scale t start steps : ℕ)
    (h : 9*(start+steps) ≤ 4*t) :
    ((interval scale t start steps).1 : ℚ) ≤ scale * ratio t (start+steps) ∧
      scale * ratio t (start+steps) ≤ ((interval scale t start steps).2 : ℚ) := by
  induction steps with
  | zero =>
    simp only [interval, Nat.add_zero, Nat.cast_zero]
    constructor
    · exact mul_nonneg (by positivity) (ratio_nonneg t start)
    · calc
        (scale : ℚ) * ratio t start ≤ scale * 4 :=
          mul_le_mul_of_nonneg_left (ratio_le_four t start h) (by positivity)
        _ = ((4*scale : ℕ) : ℚ) := by push_cast; ring
  | succ j ih =>
    have hj : 9*(start+j) ≤ 4*t := by omega
    have hkt : start+j < t := by omega
    have hd : 0 < t-(start+j) := Nat.sub_pos_of_lt hkt
    obtain ⟨hl, hu⟩ := ih hj
    have hlow := lowerStep_sound scale (start+j+1) (t-(start+j))
      (interval scale t start j).1 (ratio t (start+j)) hd hl
    have hhigh := upperStep_sound scale (start+j+1) (t-(start+j))
      (interval scale t start j).2 (ratio t (start+j)) hd hu
    have heq : (scale : ℚ) *
        (((start+j+1 : ℕ) : ℚ) / ((t-(start+j) : ℕ) : ℚ) * (1+ratio t (start+j))) =
        scale * ratio t (start+(j+1)) := by
      simpa only [Nat.add_assoc] using
        (congrArg (fun x : ℚ => (scale : ℚ)*x) (ratio_step_nat t (start+j) hkt)).symm
    change (lowerStep scale (start+j+1) (t-(start+j))
        (interval scale t start j).1 : ℚ) ≤ scale * ratio t (start+(j+1)) ∧
      scale * ratio t (start+(j+1)) ≤
        (upperStep scale (start+j+1) (t-(start+j)) (interval scale t start j).2 : ℚ)
    exact ⟨hlow.trans_eq heq, heq.symm.trans_le hhigh⟩

def forwardPair (t k : ℕ) : ℚ :=
  ((t : ℚ)-k) * (t+1) / (((k : ℚ)+1) * (k+2))

theorem forwardPair_eq (t k : ℕ) (hk : k+2 ≤ t) :
    ((t.choose (k+1) : ℚ) + (t.choose (k+2) : ℚ)) / (t.choose k : ℚ) =
      forwardPair t k := by
  have h0 : (t.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ t)).ne'
  have h1 : (k : ℚ)+1 ≠ 0 := by positivity
  have h2 : (k : ℚ)+2 ≠ 0 := by positivity
  have c1 := choose_ratio t k (by omega)
  have c2 := choose_ratio t (k+1) (by omega)
  rw [show k+2=k+1+1 by omega, c2, c1]
  unfold forwardPair
  push_cast
  field_simp [h0, h1, h2] <;> ring

theorem ratio_mono (t i j : ℕ) (hij : i ≤ j) (hjt : j ≤ t) :
    ratio t i ≤ ratio t j := by
  have aux : ∀ q, i+q ≤ t → ratio t i ≤ ratio t (i+q) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have h := (ih (by omega)).trans (ratio_le_succ t (i+q) (by omega))
      simpa only [Nat.add_assoc] using h
  have h := aux (j-i) (by omega)
  have he : i+(j-i)=j := by omega
  rwa [he] at h

theorem forwardPair_antitone (t i j : ℕ) (hij : i ≤ j) (hjt : j ≤ t) :
    forwardPair t j ≤ forwardPair t i := by
  have hijq : (i : ℚ) ≤ j := by exact_mod_cast hij
  have hitq : (i : ℚ) ≤ t := by exact_mod_cast hij.trans hjt
  have hnum : ((t : ℚ)-j)*(t+1) ≤ ((t : ℚ)-i)*(t+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hden : ((i : ℚ)+1)*(i+2) ≤ ((j : ℚ)+1)*(j+2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hijq)
      (show (0 : ℚ) ≤ (j : ℚ)+i+3 by positivity)]
  unfold forwardPair
  calc
    _ ≤ (((t : ℚ)-i)*(t+1)) / (((j : ℚ)+1)*(j+2)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hitq) (by positivity)) (by positivity) hden

theorem gap_mono (t i j : ℕ) (hij : i ≤ j) (hjt : j ≤ t) :
    ratio t i - forwardPair t i ≤ ratio t j - forwardPair t j := by
  linarith [ratio_mono t i j hij hjt, forwardPair_antitone t i j hij hjt]

end PascalRatio

/-! Propagation of the fifth-order error along the exact binomial-prefix recurrence. -/

namespace PascalRatioApproximation
open PascalGenerated PascalSeriesBounds PascalSeriesApproximation PascalRecurrenceError

theorem recurrence_real (t k : ℕ) (ht : 0 < t) (hk : k < t) :
    (1-((k+1 : ℕ) : ℝ)/t+1/(t : ℝ))*(PascalRatio.ratio t (k+1) : ℝ) =
      (((k+1 : ℕ) : ℝ)/t)*(1+(PascalRatio.ratio t k : ℝ)) := by
  have hs : (PascalRatio.ratio t (k+1) : ℝ) =
      ((k : ℝ)+1)/((t : ℝ)-k)*(1+(PascalRatio.ratio t k : ℝ)) := by
    exact_mod_cast PascalRatio.ratio_step t k hk
  have htR : (t : ℝ) ≠ 0 := by positivity
  have hkR : (t : ℝ)-(k : ℝ) ≠ 0 := by
    have : (k : ℝ) < t := by exact_mod_cast hk
    linarith
  rw [hs]
  push_cast
  field_simp
  <;> ring

theorem propagated_error (t k : ℕ) (ht : 0 < t) (hk : 9*k ≤ 4*t) :
    |(PascalRatio.ratio t k : ℝ)-series ((k : ℝ)/t) (1/(t : ℝ))| ≤
      (recurrenceError : ℝ)*(1/(t : ℝ))^5 := by
  have htR : (0 : ℝ) < t := by positivity
  have hE : (0 : ℝ) ≤ recurrenceError := by
    rw [error_real]
    exact mul_nonneg (by norm_num)
      (add_nonneg (norm_nonneg 4 0) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => norm_nonneg j (5-j))))
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_div, PascalRatio.ratio_zero, Rat.cast_zero, series_origin,
      sub_self, abs_zero]
    positivity
  | succ k ih =>
    have hkprev : 9*k ≤ 4*t := by omega
    have hkt : k < t := by omega
    have hi := ih hkprev
    let y : ℝ := ((k+1 : ℕ) : ℝ)/t
    let h : ℝ := 1/(t : ℝ)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hh0 : 0 ≤ h := by dsimp [h]; positivity
    have hy : y ≤ 4/9 := by
      dsimp [y]
      apply (div_le_iff₀ htR).2
      have hkR : (9 : ℝ)*(k+1) ≤ 4*t := by exact_mod_cast hk
      push_cast
      linarith
    have hyh : y-h = (k : ℝ)/t := by dsimp [y,h]; push_cast; ring
    have hd : 0 < 1-y+h := by linarith
    have he := residual_bound y h hy0 hy hh0
    rw [hyh] at he
    have hr := recurrence_real t k ht hkt
    change (1-y+h)*(PascalRatio.ratio t (k+1) : ℝ) = y*(1+(PascalRatio.ratio t k : ℝ)) at hr
    have hid : (1-y+h)*((PascalRatio.ratio t (k+1) : ℝ)-series y h) =
        y*((PascalRatio.ratio t k : ℝ)-series ((k : ℝ)/t) h)-
        ((1-y+h)*series y h-y*(1+series ((k : ℝ)/t) h)) := by linarith
    have hm : (1-y+h)*|(PascalRatio.ratio t (k+1) : ℝ)-series y h| ≤
        (y*(recurrenceError : ℝ)+(recurrenceError : ℝ)/9)*h^5 := by
      rw [← abs_of_pos hd, ← abs_mul, hid]
      calc
        _ ≤ |y*((PascalRatio.ratio t k : ℝ)-series ((k : ℝ)/t) h)|+
            |(1-y+h)*series y h-y*(1+series ((k : ℝ)/t) h)| := abs_sub _ _
        _ = y*|(PascalRatio.ratio t k : ℝ)-series ((k : ℝ)/t) h|+
            |(1-y+h)*series y h-y*(1+series ((k : ℝ)/t) h)| := by
          rw [abs_mul, abs_of_nonneg hy0]
        _ ≤ y*((recurrenceError : ℝ)*h^5)+(recurrenceError : ℝ)/9*h^5 :=
          add_le_add (mul_le_mul_of_nonneg_left hi hy0) he
        _ = _ := by ring
    have hfac : y*(recurrenceError : ℝ)+(recurrenceError : ℝ)/9 ≤
        (1-y+h)*(recurrenceError : ℝ) := by nlinarith
    have hm' := hm.trans (mul_le_mul_of_nonneg_right hfac (pow_nonneg hh0 5))
    have hout := (mul_le_mul_iff_right₀ hd).mp (show
      (1-y+h)*|(PascalRatio.ratio t (k+1) : ℝ)-series y h| ≤
        (1-y+h)*((recurrenceError : ℝ)*h^5) by nlinarith [hm'])
    exact hout

theorem approximation (t k : ℕ) (ht : 0 < t) (hk : 9*k ≤ 4*t) :
    |(PascalRatio.ratio t k : ℝ)-series ((k : ℝ)/t) (1/(t : ℝ))| ≤
      15000000000000*(1/(t : ℝ))^5 := by
  have hb : (recurrenceError : ℝ) ≤ 15000000000000 := by exact_mod_cast recurrenceError_le
  exact (propagated_error t k ht hk).trans (mul_le_mul_of_nonneg_right hb (by positivity))

end PascalRatioApproximation

/-! Algebraic monotonicity bounds for the implicit root equation. -/

namespace PascalSeriesMonotonicity
open Finset PascalGenerated PascalSeriesBounds PascalSeriesApproximation PascalRecurrenceError

lemma inverse_difference (u v : ℝ) (hu : u ≤ 4/9) (hv : v ≤ 4/9) :
    |1/(1-2*u)-1/(1-2*v)| ≤ 162*|u-v| := by
  have hune : 1-2*u ≠ 0 := by linarith
  have hvne : 1-2*v ≠ 0 := by linarith
  have hid : 1/(1-2*u)-1/(1-2*v) = 2*(u-v)*(1/(1-2*u))*(1/(1-2*v)) := by
    field_simp
    <;> ring
  have hprod : (1/(1-2*u))*(1/(1-2*v)) ≤ (81 : ℝ) :=
    (mul_le_mul (inv_bound u hu).2 (inv_bound v hv).2 (inv_bound v hv).1 (by norm_num)).trans_eq (by norm_num)
  rw [hid, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (inv_bound u hu).1, abs_of_nonneg (inv_bound v hv).1]
  nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2*|u-v|)]

lemma inverse_power_difference (u v : ℝ) (hu : u ≤ 4/9) (hv : v ≤ 4/9) (r : ℕ) :
    |(1/(1-2*u))^r-(1/(1-2*v))^r| ≤ 2*(r : ℝ)*9^(r+1)*|u-v| := by
  by_cases hr : r=0
  · subst r; simp
  have hrpos : 1 ≤ r := by omega
  have hp := abs_pow_sub_pow_le (1/(1-2*u)) (1/(1-2*v)) r
  have hm : max |1/(1-2*u)| |1/(1-2*v)| ≤ (9 : ℝ) := by
    rw [abs_of_nonneg (inv_bound u hu).1, abs_of_nonneg (inv_bound v hv).1]
    exact max_le (inv_bound u hu).2 (inv_bound v hv).2
  have hmax : 0 ≤ max |1/(1-2*u)| |1/(1-2*v)| := (abs_nonneg _).trans (le_max_left _ _)
  calc
    _ ≤ |1/(1-2*u)-1/(1-2*v)| * (r : ℝ)*max |1/(1-2*u)| |1/(1-2*v)|^(r-1) := hp
    _ ≤ (162*|u-v|)*(r : ℝ)*9^(r-1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (inverse_difference u v hu hv) (by positivity))
        (pow_le_pow_left₀ hmax hm _) (by positivity) (by positivity)
    _ = _ := by rw [show r+1 = (r-1)+2 by omega, pow_add]; norm_num; ring

theorem a_lipschitz (j : ℕ) (u v : ℝ) (hu : u ≤ 4/9) (hv : v ≤ 4/9) :
    |a j u-a j v| ≤ (derivativeNorm j 1 : ℝ)*|u-v| := by
  have he : a j u-a j v = ∑ r ∈ range 10,
      (A j r : ℝ)*((1/(1-2*u))^r-(1/(1-2*v))^r) := by
    rw [a, a, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    ring
  rw [he, derivativeNorm_real, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r hr
  rw [abs_mul]
  calc
    _ ≤ |(A j r : ℝ)| * (2*(r : ℝ)*9^(r+1)*|u-v|) :=
      mul_le_mul_of_nonneg_left (inverse_power_difference u v hu hv r) (abs_nonneg _)
    _ = _ := by simp; ring

noncomputable def correction (y h : ℝ) : ℝ := ∑ j ∈ range 4, h^(j+1)*a (j+1) y

theorem series_split (y h : ℝ) : series y h = a 0 y+correction y h := by
  norm_num [series, correction, sum_range_succ]
  ring

theorem weighted_norm (d : ℕ) (h : ℝ) (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) :
    (∑ j ∈ range 4, h^(j+1)*(derivativeNorm (j+1) d : ℝ)) ≤
      ((((List.range 4).map fun j => derivativeNorm (j+1) d/(10000 : ℚ)^(j+1)).sum : ℚ) : ℝ) := by
  rw [PascalRecurrencePolynomials.sum_list_range]
  push_cast
  apply sum_le_sum
  intro j hj
  calc
    _ ≤ (1/10000 : ℝ)^(j+1)*(derivativeNorm (j+1) d : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh0 hh _) (norm_nonneg _ _)
    _ = _ := by rw [div_pow]; ring

theorem correction_bound (y h : ℝ) (hy : y ≤ 4/9) (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) :
    |correction y h| ≤ 1/10 := by
  have hc : (valueCorrection : ℝ) ≤ ((1/10 : ℚ) : ℝ) := by exact_mod_cast valueCorrection_le
  norm_num at hc
  apply le_trans _ hc
  apply le_trans _ (weighted_norm 0 h hh0 hh)
  unfold correction
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 _)]
  exact mul_le_mul_of_nonneg_left (a_bound (j+1) y hy) (pow_nonneg hh0 _)

theorem correction_lipschitz (u v h : ℝ) (hu : u ≤ 4/9) (hv : v ≤ 4/9)
    (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) :
    |correction u h-correction v h| ≤ 4*|u-v| := by
  have hc : (slopeCorrection : ℝ) ≤ 4 := by exact_mod_cast slopeCorrection_le
  have he : correction u h-correction v h = ∑ j ∈ range 4, h^(j+1)*(a (j+1) u-a (j+1) v) := by
    rw [correction, correction, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  have hn : (∑ j ∈ range 4, h^(j+1)*(derivativeNorm (j+1) 1 : ℝ)) ≤ 4 :=
    (weighted_norm 1 h hh0 hh).trans hc
  calc
    _ = |∑ j ∈ range 4, h^(j+1)*(a (j+1) u-a (j+1) v)| := by rw [he]
    _ ≤ ∑ j ∈ range 4, |h^(j+1)*(a (j+1) u-a (j+1) v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range 4, (h^(j+1)*(derivativeNorm (j+1) 1 : ℝ))*|u-v| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (a_lipschitz (j+1) u v hu hv) (pow_nonneg hh0 _)
    _ = (∑ j ∈ range 4, h^(j+1)*(derivativeNorm (j+1) 1 : ℝ))*|u-v| := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (abs_nonneg _)

end PascalSeriesMonotonicity

/-! A uniform inverse bound for the two-entry implicit equation. -/

namespace PascalImplicitCoercivity
open PascalSeriesApproximation PascalSeriesMonotonicity

theorem a_zero_formula (y : ℝ) (hy : y ≤ 4/9) : a 0 y = y/(1-2*y) := by
  have hq : 1-2*y ≠ 0 := by linarith
  apply (eq_div_iff hq).2
  nlinarith [initial_formula y hy]

theorem initial_increase (u v : ℝ) (hu : 33/100 ≤ u) (hv : v ≤ 4/9) (huv : u ≤ v) :
    8*(v-u) ≤ a 0 v-a 0 u := by
  have hu' : u ≤ 4/9 := huv.trans hv
  have hqu : 0 < 1-2*u := by linarith
  have hqv : 0 < 1-2*v := by linarith
  have hprod : (1-2*u)*(1-2*v) ≤ (1/8 : ℝ) := by
    have hp := mul_le_mul (by linarith : 1-2*u ≤ (17/50 : ℝ))
      (by linarith : 1-2*v ≤ (17/50 : ℝ)) hqv.le (by norm_num)
    linarith
  have he : a 0 v-a 0 u = (v-u)/((1-2*u)*(1-2*v)) := by
    apply (eq_div_iff (mul_ne_zero (ne_of_gt hqu) (ne_of_gt hqv))).2
    linear_combination (1-2*u)*(initial_formula v hv) - (1-2*v)*(initial_formula u hu')
  rw [he]
  apply (le_div_iff₀ (mul_pos hqu hqv)).2
  nlinarith [mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 8*(v-u))]

theorem series_nonneg (y h : ℝ) (hy0 : 33/100 ≤ y) (hy : y ≤ 4/9)
    (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) : 0 ≤ series y h := by
  have ha : y ≤ a 0 y := by
    rw [a_zero_formula y hy]
    apply (le_div_iff₀ (by linarith : 0 < 1-2*y)).2
    nlinarith
  have hc := (abs_le.mp (correction_bound y h hy hh0 hh)).1
  rw [series_split]
  linarith

theorem series_mono (u v h : ℝ) (hu : 33/100 ≤ u) (hv : v ≤ 4/9) (huv : u ≤ v)
    (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) : series u h ≤ series v h := by
  have ha := initial_increase u v hu hv huv
  have hc := correction_lipschitz v u h hv (huv.trans hv) hh0 hh
  rw [abs_of_nonneg (by linarith : 0 ≤ v-u)] at hc
  have hc' := (abs_le.mp hc).1
  rw [series_split, series_split]
  linarith

noncomputable def equation (y h : ℝ) : ℝ :=
  (y+h)*(y+2*h)*series y h-(1-y)*(1+h)

theorem equation_increase (u v h : ℝ) (hu : 33/100 ≤ u) (hv : v ≤ 4/9) (huv : u ≤ v)
    (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) : v-u ≤ equation v h-equation u h := by
  have hsu := series_nonneg u h hu (huv.trans hv) hh0 hh
  have hsv := series_mono u v h hu hv huv hh0 hh
  have hp : (u+h)*(u+2*h) ≤ (v+h)*(v+2*h) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hp' : (u+h)*(u+2*h)*series u h ≤ (v+h)*(v+2*h)*series v h :=
    mul_le_mul hp hsv hsu (mul_nonneg (by linarith) (by linarith))
  unfold equation
  nlinarith [mul_nonneg (by linarith : 0 ≤ v-u) hh0]

theorem inverse_bound (u v h : ℝ) (hu0 : 33/100 ≤ u) (hu : u ≤ 4/9)
    (hv0 : 33/100 ≤ v) (hv : v ≤ 4/9) (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) :
    |u-v| ≤ |equation u h-equation v h| := by
  rcases le_total u v with huv | hvu
  · have hi := equation_increase u v h hu0 hv huv hh0 hh
    rw [abs_sub_comm u v, abs_of_nonneg (by linarith : 0 ≤ v-u), abs_sub_comm (equation u h)]
    exact hi.trans (le_abs_self _)
  · have hi := equation_increase v u h hv0 hu hvu hh0 hh
    rw [abs_of_nonneg (by linarith : 0 ≤ u-v)]
    exact hi.trans (le_abs_self _)

end PascalImplicitCoercivity

/-!
Compute the quartic witness from the cancellation equations.
The rational solve only generates a candidate; the kernel independently
checks its vanishing coefficients and the numerical bounds used later.
-/

namespace PascalQuartic
open PascalCubic PascalDense PascalGenerated

def monomials : List (ℕ × ℕ) :=
  (List.range 4).flatMap fun i => (List.range (5-i)).map fun j => (i,j)

def monomialSeries (ij : ℕ × ℕ) : Poly :=
  PascalDense.mul (PascalDense.pow H ij.1) (PascalDense.pow Y ij.2)

def cancellationRows : List (List ℚ) :=
  (List.range 12).map fun r => monomials.map fun ij =>
    coordinate (coeff (monomialSeries ij) (r/3)) ⟨r%3, Nat.mod_lt _ (by decide)⟩

def augmentedRows : List (List ℚ) :=
  cancellationRows.map fun row => row.take 12 ++ [-row.getD 13 0]

def pivotStep (rows : List (List ℚ)) (k : ℕ) : List (List ℚ) :=
  match (List.range rows.length).find? (fun i =>
      decide (k ≤ i ∧ (rows.getD i []).getD k 0 ≠ 0)) with
  | none => rows
  | some j =>
      let swapped := (rows.set k (rows.getD j [])).set j (rows.getD k [])
      let pivot := swapped.getD k []
      let normal := pivot.map (fun x => x / pivot.getD k 0)
      (List.range swapped.length).map fun i =>
        if i=k then normal
        else
          let row := swapped.getD i []
          row.zipWith (fun x y => x - row.getD k 0 * y) normal

def reducedRows : List (List ℚ) :=
  (List.range 12).foldl pivotStep augmentedRows

def rationalCoefficients : List ℚ :=
  reducedRows.map (fun row => row.getD 12 0) ++ [0,1]

def commonDenominator : ℕ :=
  rationalCoefficients.foldl (fun d q => Nat.lcm d q.den) 1

def unclearedContent : List ℤ :=
  rationalCoefficients.map fun q => q.num * ((commonDenominator/q.den : ℕ) : ℤ)

def content : ℕ := unclearedContent.foldl (fun g z => Nat.gcd g z.natAbs) 0

def coefficients : List ℤ := unclearedContent.map fun z => z / (content : ℤ)

def polynomial (y : Poly) : Poly :=
  (monomials.zip coefficients).foldl (fun total entry =>
    PascalDense.add total
      (PascalDense.scale (rat (entry.2 : ℚ))
        (PascalDense.mul (PascalDense.pow H entry.1.1) (PascalDense.pow y entry.1.2)))) []

def substituted : Poly := polynomial Y

def derivativeBound : ℕ :=
  ((monomials.zip coefficients).map fun entry => entry.1.2 * entry.2.natAbs).sum

def errorBudget : ℚ :=
  17000000000000 * derivativeBound + normAt (1/10000) (substituted.drop 5)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem coefficient_count : coefficients.length = 14 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem low_coefficients :
    (List.range 4).all (fun i => decide (coeff substituted i = PascalCubic.zero)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem vanishes (i : ℕ) (hi : i < 4) : coeff substituted i = PascalCubic.zero := by
  exact of_decide_eq_true
    (List.all_eq_true.mp low_coefficients i (List.mem_range.mpr hi))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem errorBudget_le : errorBudget ≤ 700000000000000000 := by decide +kernel

end PascalQuartic

/-! Rational enclosures for evaluation of computed cubic coefficients. -/

namespace PascalCoeffIntervals
open PascalCubic

def lowerEval (a : Coeff) (l u : ℚ) : ℚ :=
  a.c0 + min (a.c1*l) (a.c1*u) + min (a.c2*l^2) (a.c2*u^2)

def upperEval (a : Coeff) (l u : ℚ) : ℚ :=
  a.c0 + max (a.c1*l) (a.c1*u) + max (a.c2*l^2) (a.c2*u^2)

theorem scalar_interval (c l u x : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (c*l) (c*u) ≤ c*x ∧ c*x ≤ max (c*l) (c*u) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)⟩
  · have hn : c ≤ 0 := by linarith
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hn),
      (mul_le_mul_of_nonpos_left hl hn).trans (le_max_left _ _)⟩

theorem eval_interval (a : Coeff) (l u : ℚ) (x : ℝ)
    (hl0 : 0 ≤ l) (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    (lowerEval a l u : ℝ) ≤ PascalCubic.eval x a ∧
      PascalCubic.eval x a ≤ (upperEval a l u : ℝ) := by
  have hlR : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  have hx : 0 ≤ x := hlR.trans hl
  have huR : (0 : ℝ) ≤ u := hx.trans hu
  have hsq1 : (l : ℝ)^2 ≤ x^2 := by nlinarith
  have hsq2 : x^2 ≤ (u : ℝ)^2 := by nlinarith
  have h1 := scalar_interval (a.c1 : ℝ) (l : ℝ) (u : ℝ) x hl hu
  have h2 := scalar_interval (a.c2 : ℝ) ((l : ℝ)^2) ((u : ℝ)^2) (x^2) hsq1 hsq2
  constructor <;> dsimp [lowerEval, upperEval, PascalCubic.eval] <;> push_cast <;> linarith

theorem integer_gap (m z : ℤ) (x : ℝ)
    (hl : (m : ℝ)+1/10 ≤ x) (hu : x ≤ (m : ℝ)+9/10) :
    (1/10 : ℝ) ≤ |(z : ℝ)-x| := by
  by_cases hz : z ≤ m
  · have hzR : (z : ℝ) ≤ m := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hz' : m+1 ≤ z := by omega
    have hzR : (m : ℝ)+1 ≤ z := by exact_mod_cast hz'
    rw [abs_of_nonneg (by linarith)]
    linarith

end PascalCoeffIntervals

/-! The computed quartic limit stays a positive distance from every integer. -/

namespace PascalLimit
open PascalCubic PascalDense PascalGenerated PascalQuartic PascalCoeffIntervals

def coefficient : Coeff := coeff substituted 4

def lowerValue : ℚ := lowerEval coefficient PascalRoot.lower PascalRoot.upper
def upperValue : ℚ := upperEval coefficient PascalRoot.lower PascalRoot.upper

/-- The integer part is computed from the rational enclosure, not supplied as data. -/
def integerPart : ℤ := lowerValue.num / (lowerValue.den : ℤ)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem lower_margin : (integerPart : ℚ)+1/10 ≤ lowerValue := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem upper_margin : upperValue ≤ (integerPart : ℚ)+9/10 := by decide +kernel

noncomputable def value : ℝ := PascalCubic.eval PascalRoot.root coefficient

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem value_interval : (lowerValue : ℝ) ≤ value ∧ value ≤ (upperValue : ℝ) := by
  have hl : (0 : ℚ) ≤ PascalRoot.lower := by linarith [PascalRoot.coarse_bounds.1]
  exact eval_interval coefficient PascalRoot.lower PascalRoot.upper PascalRoot.root hl
    PascalRoot.root_mem.1 PascalRoot.root_mem.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem distance_from_integer (z : ℤ) : (1/10 : ℝ) ≤ |(z : ℝ)-value| := by
  have hl : (((integerPart : ℚ)+1/10 : ℚ) : ℝ) ≤ (lowerValue : ℝ) := by
    exact_mod_cast lower_margin
  have hu : (upperValue : ℝ) ≤ (((integerPart : ℚ)+9/10 : ℚ) : ℝ) := by
    exact_mod_cast upper_margin
  push_cast at hl hu
  apply integer_gap integerPart z value
  · linarith [value_interval.1]
  · linarith [value_interval.2]

end PascalLimit

/-! Evaluation and Lipschitz control of the computed integer polynomial. -/

namespace PascalWitnessAnalysis
open PascalCubic PascalDense PascalGenerated PascalQuartic

abbrev Entry := (ℕ × ℕ) × ℤ

def entries : List Entry := monomials.zip coefficients

def term (e : Entry) (y h : ℝ) : ℝ := (e.2 : ℝ)*h^e.1.1*y^e.1.2

def evalList (es : List Entry) (y h : ℝ) : ℝ := (es.map fun e => term e y h).sum

def termBudget (e : Entry) : ℕ := e.1.2*e.2.natAbs

def listBudget (es : List Entry) : ℕ := (es.map termBudget).sum

def value (y h : ℝ) : ℝ := evalList entries y h

theorem monomial_degree (ij : ℕ × ℕ) (h : ij ∈ monomials) : ij.1+ij.2 ≤ 4 := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  dsimp
  omega

theorem entry_degree (e : Entry) (h : e ∈ entries) : e.1.1+e.1.2 ≤ 4 := by
  exact monomial_degree e.1 (List.of_mem_zip h).1

theorem power_lipschitz (y z : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (j : ℕ) :
    |y^j-z^j| ≤ (j : ℝ)*|y-z| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : y^(j+1)-z^(j+1) = y*(y^j-z^j)+(y-z)*z^j := by
      rw [pow_succ, pow_succ]
      ring
    have hzpow : |z^j| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hz0 _)]
      exact pow_le_one₀ hz0 hz1
    have hyp : |y| ≤ 1 := by simpa only [abs_of_nonneg hy0] using hy1
    rw [he]
    calc
      _ ≤ |y*(y^j-z^j)|+|(y-z)*z^j| := abs_add_le _ _
      _ = |y| * |y^j-z^j| + |y-z| * |z^j| := by rw [abs_mul, abs_mul]
      _ ≤ 1*((j : ℝ)*|y-z|)+|y-z| * 1 :=
        add_le_add (mul_le_mul hyp ih (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hzpow (abs_nonneg _))
      _ = _ := by push_cast; ring

theorem term_lipschitz (e : Entry) (y z h : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |term e y h-term e z h| ≤ (termBudget e : ℝ)*|y-z| := by
  have hc : |(e.2 : ℝ)| = (e.2.natAbs : ℝ) := by
    have h := congrArg (fun v : ℤ => (v : ℝ)) (Int.natCast_natAbs e.2)
    simp only [Int.cast_natCast, Int.cast_abs] at h
    exact h.symm
  have hh : |h^e.1.1| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hh0 _)]
    exact pow_le_one₀ hh0 hh1
  have hcoef : |(e.2 : ℝ)| * |h^e.1.1| ≤ |(e.2 : ℝ)| :=
    mul_le_of_le_one_right (abs_nonneg _) hh
  have he : term e y h-term e z h = (e.2 : ℝ)*h^e.1.1*(y^e.1.2-z^e.1.2) := by
    unfold term
    ring
  rw [he, abs_mul, abs_mul]
  calc
    _ ≤ |(e.2 : ℝ)| * ((e.1.2 : ℝ)*|y-z|) :=
      mul_le_mul hcoef (power_lipschitz y z hy0 hy1 hz0 hz1 e.1.2)
        (abs_nonneg _) (abs_nonneg _)
    _ = _ := by rw [hc]; unfold termBudget; push_cast; ring

theorem evalList_lipschitz (es : List Entry) (y z h : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |evalList es y h-evalList es z h| ≤ (listBudget es : ℝ)*|y-z| := by
  induction es with
  | nil => simp [evalList, listBudget]
  | cons e es ih =>
    have he : evalList (e::es) y h-evalList (e::es) z h =
        (term e y h-term e z h)+(evalList es y h-evalList es z h) := by
      simp only [evalList, List.map_cons, List.sum_cons]
      ring
    rw [he]
    calc
      _ ≤ |term e y h-term e z h|+|evalList es y h-evalList es z h| := abs_add_le _ _
      _ ≤ (termBudget e : ℝ)*|y-z|+(listBudget es : ℝ)*|y-z| :=
        add_le_add (term_lipschitz e y z h hy0 hy1 hz0 hz1 hh0 hh1) ih
      _ = _ := by simp only [listBudget, List.map_cons, List.sum_cons, Nat.cast_add]; ring

theorem value_lipschitz (y z h : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |value y h-value z h| ≤ (derivativeBound : ℝ)*|y-z| :=
  evalList_lipschitz entries y z h hy0 hy1 hz0 hz1 hh0 hh1

def termPoly (e : Entry) (y : Poly) : Poly :=
  PascalDense.scale (rat (e.2 : ℚ))
    (PascalDense.mul (PascalDense.pow H e.1.1) (PascalDense.pow y e.1.2))

theorem eval_termPoly (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (e : Entry) (y : Poly) :
    PascalDense.eval x h (termPoly e y) = term e (PascalDense.eval x h y) h := by
  have hH : PascalDense.eval x h H = h := by simp [H, PascalDense.eval]
  have hr : PascalCubic.eval x (rat (e.2 : ℚ)) = (e.2 : ℝ) := by simp [rat, PascalCubic.eval]
  simp only [termPoly, PascalDense.eval_scale x h hx, PascalDense.eval_mul x h hx,
    PascalDense.eval_pow x h hx, hH, hr, term]
  ring

theorem eval_polynomial (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (y : Poly) :
    PascalDense.eval x h (polynomial y) = value (PascalDense.eval x h y) h := by
  have fold (es : List Entry) (acc : Poly) :
      PascalDense.eval x h (es.foldl (fun total e => PascalDense.add total (termPoly e y)) acc) =
        PascalDense.eval x h acc + evalList es (PascalDense.eval x h y) h := by
    induction es generalizing acc with
    | nil => simp [evalList]
    | cons e es ih =>
      simp only [List.foldl_cons, ih, PascalDense.eval_add, eval_termPoly x h hx,
        evalList, List.map_cons, List.sum_cons]
      ring
  simpa only [polynomial, termPoly, value, entries, PascalDense.eval, zero_add] using fold entries []

theorem eval_substituted (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) :
    PascalDense.eval x h substituted = value (PascalDense.eval x h Y) h :=
  eval_polynomial x h hx Y

end PascalWitnessAnalysis

/-! The real expansion and uniform remainder for the generated quartic. -/

namespace PascalQuarticRemainder
open PascalCubic PascalDense PascalGenerated PascalQuartic

lemma root_nonneg : 0 ≤ PascalRoot.root := by linarith [PascalRoot.root_coarse.1]
lemma root_le_one : PascalRoot.root ≤ 1 := by linarith [PascalRoot.root_coarse.2]

theorem root_series_close (h : ℝ) (hh : |h| ≤ 1/10000) :
    |PascalDense.eval PascalRoot.root h Y-PascalRoot.root| ≤ 6*|h| := by
  have hb := PascalDense.eval_abs_le PascalRoot.root h (1/10000)
    root_nonneg root_le_one (by norm_num) (by norm_num at hh ⊢; exact hh) (Y.drop 1)
  have hc : (normAt (1/10000) (Y.drop 1) : ℝ) ≤ 6 := by
    exact_mod_cast PascalSeriesBounds.Y_tail_le
  have he := PascalDense.eval_split PascalRoot.root h Y 1
  rw [PascalSeriesBounds.Y_head] at he
  simp only [PascalDense.eval, PascalCubic.eval_alpha, mul_zero, add_zero, pow_one] at he
  rw [he, add_sub_cancel_left, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hb.trans hc) (abs_nonneg h)]

theorem root_series_range (h : ℝ) (hh : |h| ≤ 1/10000) :
    42/100 ≤ PascalDense.eval PascalRoot.root h Y ∧
      PascalDense.eval PascalRoot.root h Y ≤ 44/100 := by
  have hb := abs_le.mp (root_series_close h hh)
  constructor <;> linarith [PascalRoot.root_coarse.1, PascalRoot.root_coarse.2]

theorem eval_drop_step (x h : ℝ) (p : Poly) (m : ℕ) :
    PascalDense.eval x h (p.drop m) = PascalCubic.eval x (coeff p m) +
      h*PascalDense.eval x h (p.drop (m+1)) := by
  induction m generalizing p with
  | zero => cases p <;> simp [coeff, PascalDense.eval]
  | succ m ih =>
    cases p with
    | nil => simp [coeff, PascalDense.eval]
    | cons a p => simpa [coeff] using ih p

theorem expansion (h : ℝ) :
    PascalWitnessAnalysis.value (PascalDense.eval PascalRoot.root h Y) h =
      h^4*PascalLimit.value+h^5*PascalDense.eval PascalRoot.root h (substituted.drop 5) := by
  rw [← PascalWitnessAnalysis.eval_substituted PascalRoot.root h PascalRoot.root_equation]
  rw [PascalDense.eval_split PascalRoot.root h substituted 4,
    PascalDense.eval_take_zero PascalRoot.root h substituted 4 PascalQuartic.vanishes,
    zero_add, eval_drop_step]
  change h^4*(PascalLimit.value+h*PascalDense.eval PascalRoot.root h (substituted.drop 5)) = _
  ring

theorem remainder (h : ℝ) (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) :
    |PascalWitnessAnalysis.value (PascalDense.eval PascalRoot.root h Y) h -
      h^4*PascalLimit.value| ≤ h^5*(normAt (1/10000) (substituted.drop 5) : ℝ) := by
  rw [expansion, add_sub_cancel_left, abs_mul, abs_of_nonneg (pow_nonneg hh0 _)]
  exact mul_le_mul_of_nonneg_left
    (PascalDense.eval_abs_le PascalRoot.root h (1/10000) root_nonneg root_le_one
      (by norm_num) (by rw [abs_of_nonneg hh0]; norm_num at hh ⊢; exact hh) _) (by positivity)

theorem approximation_error (y h : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh : h ≤ 1/10000)
    (happrox : |y-PascalDense.eval PascalRoot.root h Y| ≤ 17000000000000*h^5) :
    |PascalWitnessAnalysis.value y h-h^4*PascalLimit.value| ≤ (errorBudget : ℝ)*h^5 := by
  have hhabs : |h| ≤ 1/10000 := by rwa [abs_of_nonneg hh0]
  have hrange := root_series_range h hhabs
  have hLip := PascalWitnessAnalysis.value_lipschitz y (PascalDense.eval PascalRoot.root h Y) h
    hy0 hy1 (by linarith [hrange.1]) (by linarith [hrange.2]) hh0 (by linarith)
  have hLip' := mul_le_mul_of_nonneg_left happrox (by positivity : 0 ≤ (derivativeBound : ℝ))
  have hrem := remainder h hh0 hh
  calc
    _ ≤ |PascalWitnessAnalysis.value y h-
          PascalWitnessAnalysis.value (PascalDense.eval PascalRoot.root h Y) h| +
        |PascalWitnessAnalysis.value (PascalDense.eval PascalRoot.root h Y) h-h^4*PascalLimit.value| :=
      abs_sub_le _ _ _
    _ ≤ (derivativeBound : ℝ)*(17000000000000*h^5)+
        h^5*(normAt (1/10000) (substituted.drop 5) : ℝ) :=
      add_le_add (hLip.trans hLip') hrem
    _ = _ := by unfold errorBudget; push_cast; ring

end PascalQuarticRemainder

/-! Connect the computed denominator-cleared residual to the real implicit equation. -/

namespace PascalResidualEvaluation
open PascalCubic PascalDense PascalGenerated PascalSeriesApproximation PascalImplicitCoercivity
open PascalRecurrencePolynomials

theorem eval_polySub (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (p q : Poly) :
    PascalDense.eval x h (polySub p q) = PascalDense.eval x h p-PascalDense.eval x h q := by
  simp [polySub, PascalDense.eval_add, PascalDense.eval_scale x h hx, eval_rat]
  ring

theorem eval_fold_sum (x h : ℝ) (n : ℕ) (f : ℕ → Poly) :
    PascalDense.eval x h ((List.range n).foldl (fun total j => PascalDense.add total (f j)) []) =
      ∑ j ∈ Finset.range n, PascalDense.eval x h (f j) := by
  have fold (es : List ℕ) (acc : Poly) :
      PascalDense.eval x h (es.foldl (fun total j => PascalDense.add total (f j)) acc) =
        PascalDense.eval x h acc+(es.map fun j => PascalDense.eval x h (f j)).sum := by
    induction es generalizing acc with
    | nil => simp
    | cons j es ih => simp only [List.foldl_cons, ih, PascalDense.eval_add, List.map_cons, List.sum_cons]; ring
  simpa [PascalDense.eval, sum_list_range] using fold (List.range n) []

theorem eval_scaledA (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (j : ℕ) (q : Poly) :
    PascalDense.eval x h (scaledA j q) =
      ∑ r ∈ Finset.range 10, (A j r : ℝ)*(PascalDense.eval x h q)^(9-r) := by
  rw [scaledA, eval_fold_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PascalDense.eval_scale x h hx, eval_rat, PascalDense.eval_pow x h hx]

theorem scaled_identity (j : ℕ) (y : ℝ) (hy : 1-2*y ≠ 0) :
    (∑ r ∈ Finset.range 10, (A j r : ℝ)*(1-2*y)^(9-r)) = (1-2*y)^9*a j y := by
  unfold a
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr9 : r ≤ 9 := by have := Finset.mem_range.mp hr; omega
  have hp : (1-2*y)^9 = (1-2*y)^(9-r)*(1-2*y)^r := by
    rw [← pow_add, Nat.sub_add_cancel hr9]
  rw [hp, div_pow, one_pow]
  field_simp
  <;> ring

theorem eval_residual (x h : ℝ) (hx : x^3 = 1-3*x+2*x^2) (p : Poly)
    (hp : 1-2*PascalDense.eval x h p ≠ 0) :
    PascalDense.eval x h (residual p) =
      (1-2*PascalDense.eval x h p)^9*equation (PascalDense.eval x h p) h := by
  have hH : PascalDense.eval x h H = h := by simp [H, PascalDense.eval]
  have hone : PascalDense.eval x h (constant PascalCubic.one) = 1 := by
    simp [constant, PascalDense.eval]
  have hq : PascalDense.eval x h
      (polySub (constant PascalCubic.one) (PascalDense.scale (rat 2) p)) =
      1-2*PascalDense.eval x h p := by
    rw [eval_polySub x h hx, hone, PascalDense.eval_scale x h hx, eval_rat]
    norm_num
  unfold PascalGenerated.residual
  simp only [eval_polySub x h hx, PascalDense.eval_mul x h hx, PascalDense.eval_add,
    PascalDense.eval_scale x h hx, PascalDense.eval_pow x h hx, hH, hone, eval_rat,
    eval_fold_sum, eval_scaledA x h hx, hq]
  norm_num only [Rat.cast_ofNat]
  simp_rw [scaled_identity _ _ hp]
  unfold equation series
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem root_residual_bound (h : ℝ) (hh0 : 0 ≤ h) (hh : h ≤ 1/10000) :
    |equation (PascalDense.eval PascalRoot.root h Y) h| ≤
      (normAt (1/10000) ((residual Y).drop 5) : ℝ)*(25/3 : ℝ)^9*h^5 := by
  have hhabs : |h| ≤ 1/10000 := by rwa [abs_of_nonneg hh0]
  have hr := PascalQuarticRemainder.root_series_range h hhabs
  let y := PascalDense.eval PascalRoot.root h Y
  have hq : 3/25 ≤ 1-2*y := by dsimp [y]; linarith [hr.2]
  have hq0 : 0 < 1-2*y := by linarith
  have hb := PascalSeriesBounds.residual_bound PascalRoot.root h
    PascalQuarticRemainder.root_nonneg PascalQuarticRemainder.root_le_one hhabs
  rw [eval_residual _ _ PascalRoot.root_equation Y (ne_of_gt hq0), abs_mul,
    abs_of_nonneg (pow_nonneg hq0.le _), abs_of_nonneg hh0] at hb
  have hqi : 1/(1-2*y) ≤ (25/3 : ℝ) := by
    apply (div_le_iff₀ hq0).2
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(1-2*y)) hqi 9
  have hn : (0 : ℝ) ≤ normAt (1/10000) ((residual Y).drop 5) := by
    exact_mod_cast PascalDense.normAt_nonneg (1/10000) (by norm_num) ((residual Y).drop 5)
  have hd := (le_div_iff₀' (pow_pos hq0 9)).mpr hb
  calc
    _ ≤ (h^5*(normAt (1/10000) ((residual Y).drop 5) : ℝ))/(1-2*y)^9 := hd
    _ = ((normAt (1/10000) ((residual Y).drop 5) : ℝ)*h^5)*(1/(1-2*y))^9 := by rw [div_pow, one_pow]; ring
    _ ≤ ((normAt (1/10000) ((residual Y).drop 5) : ℝ)*h^5)*(25/3 : ℝ)^9 :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hn (pow_nonneg hh0 _))
    _ = _ := by ring

end PascalResidualEvaluation

/-!
Uniform omitted-tail bounds for qtyan0721's Pascal band exclusion.
These are inequalities for every parameter satisfying the displayed bounds.
-/

namespace PascalTail
open Finset PascalRatio

def insidePrefix (t u : ℕ) : ℕ := ∑ i ∈ Ioc 0 u, t.choose i

theorem inside_add_one (t u : ℕ) :
    insidePrefix t u + 1 = binomPrefix t u + t.choose u := by
  have hs : range (u+1) = insert 0 (Ioc 0 u) := by ext i; simp
  have h : binomPrefix t (u+1) = 1 + insidePrefix t u := by
    unfold binomPrefix insidePrefix
    rw [hs, sum_insert (by simp), Nat.choose_zero_right]
  rw [prefix_succ] at h
  omega

theorem choose_step_four_fifths (t j : ℕ) (h : 9*(j+1) ≤ 4*t) :
    (t.choose j : ℚ) ≤ (4/5 : ℚ) * (t.choose (j+1) : ℚ) := by
  have hj : j < t := by omega
  have hjq : (0 : ℚ) < (j : ℚ)+1 := by positivity
  have hn : (9 : ℚ)*(j+1) ≤ 4*t := by exact_mod_cast h
  have hf : (5 : ℚ)*(j+1) ≤ 4*((t : ℚ)-j) := by linarith
  have hc : (0 : ℚ) ≤ t.choose j := by positivity
  have hm := mul_le_mul_of_nonneg_left hf hc
  rw [choose_ratio t j hj, ← mul_div_assoc]
  apply (le_div_iff₀ hjq).2
  nlinarith

theorem choose_geometric (t u k : ℕ) (huk : u ≤ k) (hk : 9*k ≤ 4*t) :
    (t.choose u : ℚ) ≤ (4/5 : ℚ)^(k-u) * (t.choose k : ℚ) := by
  have aux : ∀ s, 9*(u+s) ≤ 4*t →
      (t.choose u : ℚ) ≤ (4/5 : ℚ)^s * (t.choose (u+s) : ℚ) := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hnext := choose_step_four_fifths t (u+s) (by omega)
      calc
        (t.choose u : ℚ) ≤ (4/5 : ℚ)^s * (t.choose (u+s) : ℚ) := hprev
        _ ≤ (4/5 : ℚ)^s * ((4/5 : ℚ) * (t.choose (u+s+1) : ℚ)) :=
          mul_le_mul_of_nonneg_left hnext (by positivity)
        _ = (4/5 : ℚ)^(s+1) * (t.choose (u+(s+1)) : ℚ) := by
          rw [pow_succ]
          simp only [Nat.add_assoc]
          ring
  have he : u+(k-u)=k := by omega
  have h := aux (k-u) (by omega)
  simpa only [he] using h

theorem inside_le_five_choose (t u : ℕ) (hu : 9*u ≤ 4*t) :
    (insidePrefix t u : ℚ) ≤ 5*(t.choose u : ℚ) := by
  have hut : u ≤ t := by omega
  have hc : (0 : ℚ) < t.choose u := by exact_mod_cast Nat.choose_pos hut
  have hF : (binomPrefix t u : ℚ) ≤ 4*(t.choose u : ℚ) :=
    (div_le_iff₀ hc).mp (ratio_le_four t u hu)
  have h : (insidePrefix t u : ℚ)+1 = (binomPrefix t u : ℚ)+(t.choose u : ℚ) := by
    exact_mod_cast inside_add_one t u
  linarith

theorem normalized_tail (t u k : ℕ) (huk : u ≤ k) (hk : 9*k ≤ 4*t) :
    (insidePrefix t u : ℚ)/(t.choose k : ℚ) ≤ 5*(4/5 : ℚ)^(k-u) := by
  have hkt : k ≤ t := by omega
  have hc : (0 : ℚ) < t.choose k := by exact_mod_cast Nat.choose_pos hkt
  apply (div_le_iff₀ hc).2
  calc
    (insidePrefix t u : ℚ) ≤ 5*(t.choose u : ℚ) := inside_le_five_choose t u (by omega)
    _ ≤ 5*((4/5 : ℚ)^(k-u) * (t.choose k : ℚ)) :=
      mul_le_mul_of_nonneg_left (choose_geometric t u k huk hk) (by norm_num)
    _ = _ := by ring

theorem tail_after_gap (t k L : ℕ) (hk : 9*k ≤ 4*t) (hL : 2 ≤ L) :
    (insidePrefix t (k+2-L) : ℚ)/(t.choose k : ℚ) ≤ 5*(4/5 : ℚ)^(L-2) := by
  by_cases h : L ≤ k+2
  · have hu : k+2-L ≤ k := by omega
    have he : k-(k+2-L)=L-2 := by omega
    simpa only [he] using normalized_tail t (k+2-L) k hu hk
  · have he : k+2-L=0 := by omega
    rw [he]
    simp only [insidePrefix, Ioc_self, sum_empty, Nat.cast_zero, zero_div]
    positivity

theorem choose_mono_in_range (t i k : ℕ) (hik : i ≤ k) (hk : 9*k ≤ 4*t) :
    (t.choose i : ℚ) ≤ (t.choose k : ℚ) := by
  have h := choose_geometric t i k hik hk
  have hp : (4/5 : ℚ)^(k-i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact h.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (one_mul _))

theorem endpoint_le_six (t k : ℕ) (hk6 : 6 ≤ k) (hk : 9*k ≤ 4*t) :
    (t : ℚ)/(t.choose k : ℚ) ≤ (t : ℚ)/(t.choose 6 : ℚ) := by
  have h6 : 6 ≤ t := by omega
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast Nat.choose_pos h6) (choose_mono_in_range t 6 k hk6 hk)

def Band (t k : ℕ) : Prop :=
  let F := binomPrefix t k
  let A := t.choose (k+1) + t.choose (k+2) + t
  A ≤ F ∧ F ≤ A + insidePrefix t (k+2-(t+1)/9)

theorem band_gap_bounds (t k : ℕ) (ht : 300 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hband : Band t k) :
    0 ≤ ratio t k - forwardPair t k ∧
      ratio t k - forwardPair t k ≤
        (t : ℚ)/(t.choose 6 : ℚ) + 5*(4/5 : ℚ)^((t+1)/9-2) := by
  have hk : 9*k ≤ 4*t := by omega
  have hkt : k+2 ≤ t := by omega
  have hk6 : 6 ≤ k := by omega
  have hc : (0 : ℚ) < t.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ t)
  have hL : 2 ≤ (t+1)/9 := by omega
  have h1 : (t.choose (k+1) : ℚ)+(t.choose (k+2) : ℚ)+t ≤ (binomPrefix t k : ℚ) := by
    exact_mod_cast hband.1
  have h2 : (binomPrefix t k : ℚ) ≤ (t.choose (k+1) : ℚ)+(t.choose (k+2) : ℚ)+t+
      (insidePrefix t (k+2-(t+1)/9) : ℚ) := by exact_mod_cast hband.2
  have he : ratio t k - forwardPair t k =
      ((binomPrefix t k : ℚ)-((t.choose (k+1) : ℚ)+(t.choose (k+2) : ℚ))) /
        (t.choose k : ℚ) := by
    rw [← forwardPair_eq t k hkt]
    unfold ratio
    ring
  rw [he]
  constructor
  · apply div_nonneg _ hc.le
    have : (0 : ℚ) ≤ t := by positivity
    linarith
  · calc
      _ ≤ ((t : ℚ)+(insidePrefix t (k+2-(t+1)/9) : ℚ))/(t.choose k : ℚ) :=
        div_le_div_of_nonneg_right (by linarith) hc.le
      _ = (t : ℚ)/(t.choose k : ℚ) +
          (insidePrefix t (k+2-(t+1)/9) : ℚ)/(t.choose k : ℚ) := by ring
      _ ≤ _ := add_le_add (endpoint_le_six t k hk6 hk) (tail_after_gap t k _ hk hL)

end PascalTail

/-! Polynomially small endpoint and geometric-tail corrections above t = 10000. -/

namespace PascalSmallTailEstimate
open PascalRatio PascalTail

def decay (m : ℕ) : ℚ := (4/5 : ℚ)^m*((m : ℚ)+3)^5

theorem decay_step (m : ℕ) (hm : 1000 ≤ m) : decay (m+1) ≤ decay m := by
  have hmQ : (1000 : ℚ) ≤ m := by exact_mod_cast hm
  have hs : (m : ℚ)+4 ≤ (1001/1000)*((m : ℚ)+3) := by linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℚ)+4) hs 5
  have hb : (4/5 : ℚ)*(1001/1000)^5 ≤ 1 := by norm_num
  unfold decay
  push_cast
  rw [show (m : ℚ)+1+3 = (m : ℚ)+4 by ring, pow_succ]
  calc
    _ ≤ ((4/5 : ℚ)^m*(4/5))*((1001/1000)*((m : ℚ)+3))^5 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ((4/5 : ℚ)*(1001/1000)^5)*((4/5 : ℚ)^m*((m : ℚ)+3)^5) := by ring
    _ ≤ 1*((4/5 : ℚ)^m*((m : ℚ)+3)^5) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := one_mul _

theorem decay_bound (m : ℕ) (hm : 1000 ≤ m) : decay m ≤ decay 1000 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (decay_step m hm).trans ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem decay_initial : (10*9^5 : ℚ)*decay 1000 ≤ 1 := by decide +kernel

theorem geometric_small (t : ℕ) (ht : 10000 ≤ t) :
    5*(4/5 : ℚ)^((t+1)/9-2) ≤ (1/(t : ℚ))^5/2 := by
  let m := (t+1)/9-2
  have hm : 1000 ≤ m := by dsimp [m]; omega
  have ht0 : (0 : ℚ) < t := by positivity
  have htne : (t : ℚ) ≠ 0 := ne_of_gt ht0
  have htr : t ≤ 9*(m+3) := by
    have hmod := Nat.mod_lt (t+1) (by decide : 0 < 9)
    have hdiv := Nat.mod_add_div (t+1) 9
    dsimp [m]
    omega
  have htQ : (t : ℚ) ≤ 9*((m : ℚ)+3) := by exact_mod_cast htr
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ t) htQ 5
  have hd := (mul_le_mul_of_nonneg_left (decay_bound m hm) (by norm_num : (0 : ℚ) ≤ 10*9^5)).trans decay_initial
  have hs : 10*(4/5 : ℚ)^m*(t : ℚ)^5 ≤ 1 := by
    have hmultiply := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 10*(4/5 : ℚ)^m)
    unfold decay at hd
    nlinarith [hmultiply]
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).2
  rw [show (1/(t : ℚ))^5 = 1/(t : ℚ)^5 by rw [div_pow, one_pow]]
  apply (le_div_iff₀ (pow_pos ht0 5)).2
  nlinarith [hs]

theorem choose_ten_large (t : ℕ) (ht : 10000 ≤ t) : 2*(t : ℚ)^6 ≤ (t.choose 10 : ℚ) := by
  have htQ : (10000 : ℚ) ≤ t := by exact_mod_cast ht
  have hb : (((t+1-10 : ℕ) : ℚ)^10)/(3628800 : ℚ) ≤ (t.choose 10 : ℚ) := by
    simpa [Nat.factorial] using (Nat.pow_le_choose (α := ℚ) 10 t)
  have hcast : ((t+1-10 : ℕ) : ℚ) = (t : ℚ)-9 := by
    rw [Nat.cast_sub (by omega : 10 ≤ t+1)]
    push_cast
    ring
  rw [hcast] at hb
  have hp : ((t : ℚ)/2)^10 ≤ ((t : ℚ)-9)^10 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 10
  have ht4 : (7431782400 : ℚ) ≤ (t : ℚ)^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 10000) htQ 4
    norm_num at h
    linarith
  have hm := mul_le_mul_of_nonneg_left ht4 (by positivity : (0 : ℚ) ≤ (t : ℚ)^6)
  have hs : 2*(t : ℚ)^6 ≤ (((t : ℚ)/2)^10)/(3628800 : ℚ) := by
    rw [div_pow]
    norm_num
    nlinarith [hm]
  exact hs.trans ((div_le_div_of_nonneg_right hp (by norm_num)).trans hb)

theorem endpoint_small (t k : ℕ) (ht : 10000 ≤ t) (hk10 : 10 ≤ k) (hk : 9*k ≤ 4*t) :
    (t : ℚ)/(t.choose k : ℚ) ≤ (1/(t : ℚ))^5/2 := by
  have ht0 : (0 : ℚ) < t := by positivity
  have hten : (0 : ℚ) < t.choose 10 := by exact_mod_cast Nat.choose_pos (by omega : 10 ≤ t)
  have hl : 2*(t : ℚ)^6 ≤ t.choose k :=
    (choose_ten_large t ht).trans (choose_mono_in_range t 10 k hk10 hk)
  calc
    _ ≤ (t : ℚ)/(2*(t : ℚ)^6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ = _ := by field_simp

theorem band_gap_small (t k : ℕ) (ht : 10000 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hband : Band t k) :
    0 ≤ ratio t k-forwardPair t k ∧ ratio t k-forwardPair t k ≤ (1/(t : ℚ))^5 := by
  have hk : 9*k ≤ 4*t := by omega
  have hc : (0 : ℚ) < t.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ t)
  have hup : (binomPrefix t k : ℚ) ≤ (t.choose (k+1) : ℚ)+(t.choose (k+2) : ℚ)+t+
      (insidePrefix t (k+2-(t+1)/9) : ℚ) := by exact_mod_cast hband.2
  have hs : ratio t k-forwardPair t k ≤ (t : ℚ)/(t.choose k : ℚ)+
      (insidePrefix t (k+2-(t+1)/9) : ℚ)/(t.choose k : ℚ) := by
    rw [← forwardPair_eq t k (by omega)]
    unfold ratio
    have hd := div_le_div_of_nonneg_right hup hc.le
    simp only [add_div] at hd ⊢
    linarith
  refine ⟨(band_gap_bounds t k (by omega) hlo hhi hband).1, ?_⟩
  have he := endpoint_small t k ht (by omega) hk
  have hg := (tail_after_gap t k ((t+1)/9) hk (by omega)).trans (geometric_small t ht)
  linarith

end PascalSmallTailEstimate

/-! The original arithmetic band forces the certified cubic-root approximation. -/

namespace PascalBandRootApproximation
open PascalRatio PascalTail PascalGenerated PascalSeriesApproximation PascalImplicitCoercivity
open PascalResidualEvaluation PascalRatioApproximation PascalSmallTailEstimate

lemma parameters (t k : ℕ) (ht : 10000 ≤ t) (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) :
    (33/100 : ℝ) ≤ (k : ℝ)/t ∧ (k : ℝ)/t ≤ 4/9 ∧
      (0 : ℝ) ≤ 1/(t : ℝ) ∧ 1/(t : ℝ) ≤ 1/10000 := by
  have htpos : (0 : ℝ) < t := by positivity
  have hlo' : 33*t ≤ 100*k := by omega
  have hhi' : 9*k ≤ 4*t := by omega
  refine ⟨?_,?_,by positivity,?_⟩
  · apply (le_div_iff₀ htpos).2
    have hb : (33 : ℝ)*t ≤ 100*k := by exact_mod_cast hlo'
    linarith
  · apply (div_le_iff₀ htpos).2
    have hb : (9 : ℝ)*k ≤ 4*t := by exact_mod_cast hhi'
    linarith
  · apply (div_le_div_iff₀ htpos (by norm_num)).2
    simpa using (show (10000 : ℝ) ≤ t by exact_mod_cast ht)

theorem forward_equation (t k : ℕ) (ht : 0 < t) :
    ((k : ℝ)/t+1/(t : ℝ))*((k : ℝ)/t+2*(1/(t : ℝ)))*(forwardPair t k : ℝ) =
      (1-(k : ℝ)/t)*(1+1/(t : ℝ)) := by
  unfold forwardPair
  push_cast
  have htne : (t : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ)+1 ≠ 0 := by positivity
  have hk2 : (k : ℝ)+2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem band_equation_bound (t k : ℕ) (ht : 10000 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hband : Band t k) :
    |equation ((k : ℝ)/t) (1/(t : ℝ))| ≤ (15000000000000+1)*(1/(t : ℝ))^5 := by
  obtain ⟨hy0,hy,hh0,hh⟩ := parameters t k ht hlo hhi
  let y : ℝ := (k : ℝ)/t
  let h : ℝ := 1/(t : ℝ)
  have hgap := band_gap_small t k ht hlo hhi hband
  have hg0 : (0 : ℝ) ≤ (ratio t k : ℝ)-(forwardPair t k : ℝ) := by exact_mod_cast hgap.1
  have hg : ((ratio t k-forwardPair t k : ℚ) : ℝ) ≤ (((1/(t : ℚ))^5 : ℚ) : ℝ) := by
    exact_mod_cast hgap.2
  push_cast at hg
  have hga : |(ratio t k : ℝ)-(forwardPair t k : ℝ)| ≤ h^5 := by rwa [abs_of_nonneg hg0]
  have ha := approximation t k (by omega) (by omega)
  have ha' : |series y h-(ratio t k : ℝ)| ≤ 15000000000000*h^5 := by rwa [abs_sub_comm] at ha
  have hb : |series y h-(forwardPair t k : ℝ)| ≤ (15000000000000+1)*h^5 := by
    have hc := abs_sub_le (series y h) (ratio t k : ℝ) (forwardPair t k : ℝ)
    linarith
  have hp0 : 0 ≤ (y+h)*(y+2*h) := by dsimp [y,h]; positivity
  have hp1 : (y+h)*(y+2*h) ≤ 1 := by
    have hypos : 0 ≤ y := by dsimp [y]; positivity
    have h1 : y+h ≤ 1 := by dsimp [y,h]; linarith
    have h2 : y+2*h ≤ 1 := by dsimp [y,h]; linarith
    exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hf := forward_equation t k (by omega)
  change (y+h)*(y+2*h)*(forwardPair t k : ℝ) = (1-y)*(1+h) at hf
  have he : equation y h = (y+h)*(y+2*h)*(series y h-(forwardPair t k : ℝ)) := by
    unfold equation
    rw [← hf]
    ring
  rw [he, abs_mul, abs_of_nonneg hp0]
  exact (mul_le_mul hp1 hb (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem approximation (t k : ℕ) (ht : 10000 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hband : Band t k) :
    |(k : ℝ)/t-PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y| ≤
      17000000000000*(1/(t : ℝ))^5 := by
  obtain ⟨hy0,hy,hh0,hh⟩ := parameters t k ht hlo hhi
  let h : ℝ := 1/(t : ℝ)
  let z : ℝ := PascalDense.eval PascalRoot.root h Y
  have hz := PascalQuarticRemainder.root_series_range h (by rwa [abs_of_nonneg hh0])
  have hi := inverse_bound ((k : ℝ)/t) z h hy0 hy (by dsimp [z]; linarith [hz.1])
    (by dsimp [z]; linarith [hz.2]) hh0 hh
  have hyb := band_equation_bound t k ht hlo hhi hband
  have hzb := root_residual_bound h hh0 hh
  have hbudget : (((15000000000000 : ℚ)+1+
      PascalDense.normAt (1/10000) ((residual Y).drop 5)*(25/3 : ℚ)^9 : ℚ) : ℝ) ≤
      17000000000000 := by exact_mod_cast PascalSeriesBounds.residual_budget
  push_cast at hbudget
  have ht0 : 0 ≤ h^5 := pow_nonneg hh0 _
  have hfinal := mul_le_mul_of_nonneg_right hbudget ht0
  have habs := abs_sub (equation ((k : ℝ)/t) h) (equation z h)
  calc
    _ ≤ |equation ((k : ℝ)/t) h-equation z h| := hi
    _ ≤ |equation ((k : ℝ)/t) h|+|equation z h| := habs
    _ ≤ _ := by dsimp [h,z] at *; nlinarith

end PascalBandRootApproximation

/-! Every scaled evaluation of the computed quartic at integer row parameters is integral. -/

namespace PascalWitnessIntegrality
open PascalWitnessAnalysis

def integerTerm (e : Entry) (t k : ℕ) : ℤ :=
  e.2 * (t : ℤ)^(4-e.1.1-e.1.2) * (k : ℤ)^e.1.2

def integerValue (t k : ℕ) : ℤ := (entries.map fun e => integerTerm e t k).sum

theorem term_integral (e : Entry) (t k : ℕ) (ht : 0 < t)
    (he : e.1.1+e.1.2 ≤ 4) :
    (t : ℝ)^4 * term e ((k : ℝ)/t) (1/(t : ℝ)) = (integerTerm e t k : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hexp : 4 = (4-e.1.1-e.1.2)+e.1.1+e.1.2 := by omega
  have hp : (t : ℝ)^4 = (t : ℝ)^(4-e.1.1-e.1.2)*(t : ℝ)^e.1.1*(t : ℝ)^e.1.2 := by
    conv_lhs => rw [hexp]
    rw [pow_add, pow_add]
  unfold term integerTerm
  push_cast
  rw [hp, div_pow, div_pow, one_pow]
  field_simp
  <;> ring

theorem list_integral (es : List Entry) (t k : ℕ) (ht : 0 < t)
    (he : ∀ e ∈ es, e.1.1+e.1.2 ≤ 4) :
    (t : ℝ)^4 * evalList es ((k : ℝ)/t) (1/(t : ℝ)) =
      (((es.map fun e => integerTerm e t k).sum : ℤ) : ℝ) := by
  induction es with
  | nil => simp [evalList]
  | cons e es ih =>
    simp only [evalList, List.map_cons, List.sum_cons, mul_add, Int.cast_add]
    rw [term_integral e t k ht (he e (by simp))]
    exact congrArg _ (ih (fun e h => he e (by simp [h])))

theorem value_integral (t k : ℕ) (ht : 0 < t) :
    (t : ℝ)^4 * value ((k : ℝ)/t) (1/(t : ℝ)) = (integerValue t k : ℝ) :=
  list_integral entries t k ht entry_degree

end PascalWitnessIntegrality

/-! The integer obstruction above the explicit cutoff, conditional on the analytic estimate. -/

namespace PascalInfiniteObstruction
open PascalDense PascalGenerated PascalQuartic PascalWitnessAnalysis PascalWitnessIntegrality

theorem distance_bound (t k : ℕ) (ht : 10000 ≤ t) (hk : k ≤ t)
    (happrox : |(k : ℝ)/t-PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y| ≤
      17000000000000*(1/(t : ℝ))^5) :
    |(integerValue t k : ℝ)-PascalLimit.value| ≤ 700000000000000000/(t : ℝ) := by
  have htpos : 0 < t := by omega
  have htR : (10000 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by positivity
  have htne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  have hh : (1/(t : ℝ)) ≤ 1/10000 := by
    apply (div_le_div_iff₀ ht0 (by norm_num)).2
    simpa using htR
  have herr := PascalQuarticRemainder.approximation_error ((k : ℝ)/t) (1/(t : ℝ))
    (by positivity) ((div_le_one ht0).2 (by exact_mod_cast hk)) (by positivity) hh happrox
  have hbudget : (errorBudget : ℝ) ≤ 700000000000000000 := by
    exact_mod_cast errorBudget_le
  have hscaled := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ (t : ℝ)^4)
  have hp : (t : ℝ)^4*(1/(t : ℝ))^5 = 1/(t : ℝ) := by field_simp
  have he : (integerValue t k : ℝ)-PascalLimit.value =
      (t : ℝ)^4*(value ((k : ℝ)/t) (1/(t : ℝ))-(1/(t : ℝ))^4*PascalLimit.value) := by
    rw [← value_integral t k htpos]
    field_simp
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)^4)]
  calc
    _ ≤ (t : ℝ)^4*((errorBudget : ℝ)*(1/(t : ℝ))^5) := hscaled
    _ = (errorBudget : ℝ)/(t : ℝ) := by rw [mul_left_comm, hp]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hbudget ht0.le

theorem impossible (t k : ℕ) (ht : 10000000000000000000 ≤ t) (hk : k ≤ t)
    (happrox : |(k : ℝ)/t-PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y| ≤
      17000000000000*(1/(t : ℝ))^5) : False := by
  have hd := PascalLimit.distance_from_integer (integerValue t k)
  have hb := distance_bound t k (by omega) hk happrox
  have htR : (10000000000000000000 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hsmall : 700000000000000000/(t : ℝ) < 1/10 := by
    apply (div_lt_iff₀ htpos).2
    linarith
  linarith

end PascalInfiniteObstruction

/-! Complete exclusion of the original arithmetic band above the infinite cutoff. -/
namespace PascalInfiniteBand

theorem excludes_band (t k : ℕ) (ht : 10000000000000000000 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) : ¬ PascalTail.Band t k := by
  intro hband
  exact PascalInfiniteObstruction.impossible t k ht (by omega)
    (PascalBandRootApproximation.approximation t k (by omega) hlo hhi hband)

end PascalInfiniteBand

/-! Computed fixed-point coefficient enclosures for the finite cover. -/

namespace PascalRoundedCoefficients
open PascalCubic PascalDense PascalGenerated PascalCoeffIntervals

def scale : ℕ := 10^155
def cutoff : ℕ := 10^19

def lower (i : ℕ) : ℚ := lowerEval (coeff Y i) PascalRoot.lower PascalRoot.upper
def upper (i : ℕ) : ℚ := upperEval (coeff Y i) PascalRoot.lower PascalRoot.upper

def rounded (i : ℕ) : ℤ := ⌊(scale : ℚ)*lower i⌋
noncomputable def coefficient (i : ℕ) : ℝ := PascalCubic.eval PascalRoot.root (coeff Y i)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem scale_pos : 0 < scale := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem enclosure_certificate : (List.range 5).all (fun i => decide
    ((rounded i : ℚ) ≤ (scale : ℚ)*lower i ∧
      (scale : ℚ)*upper i ≤ (rounded i : ℚ)+2)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem alpha_certificate : coeff Y 0 = PascalCubic.alpha := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem scale_for_linear : 2*(cutoff+1)*cutoff ≤ scale := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem scale_for_quartic : cutoff^5 ≤ scale := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem coefficient_interval (i : ℕ) : (lower i : ℝ) ≤ coefficient i ∧ coefficient i ≤ (upper i : ℝ) := by
  apply eval_interval
  · linarith [PascalRoot.coarse_bounds.1]
  · exact PascalRoot.root_mem.1
  · exact PascalRoot.root_mem.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem rounded_interval (i : ℕ) (hi : i < 5) :
    (rounded i : ℝ) ≤ (scale : ℝ)*coefficient i ∧
      (scale : ℝ)*coefficient i ≤ (rounded i : ℝ)+2 := by
  have hc := of_decide_eq_true
    (List.all_eq_true.mp enclosure_certificate i (List.mem_range.mpr hi))
  have hl : (rounded i : ℝ) ≤ (scale : ℝ)*(lower i : ℝ) := by exact_mod_cast hc.1
  have hu : (scale : ℝ)*(upper i : ℝ) ≤ (rounded i : ℝ)+2 := by exact_mod_cast hc.2
  have hs : (0 : ℝ) ≤ scale := by positivity
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left (coefficient_interval i).1 hs),
    (mul_le_mul_of_nonneg_left (coefficient_interval i).2 hs).trans hu⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem rounded_distance (i : ℕ) (hi : i < 5) :
    |(scale : ℝ)*coefficient i-(rounded i : ℝ)| ≤ 2 := by
  obtain ⟨hl,hu⟩ := rounded_interval i hi
  rw [abs_of_nonneg (by linarith)]
  linarith

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
@[simp] theorem coefficient_zero : coefficient 0 = PascalRoot.root := by
  simp [coefficient, alpha_certificate]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem eval_five (x h : ℝ) (p : Poly) (hp : p.length = 5) :
    PascalDense.eval x h p = PascalCubic.eval x (coeff p 0)+
      h*PascalCubic.eval x (coeff p 1)+h^2*PascalCubic.eval x (coeff p 2)+
      h^3*PascalCubic.eval x (coeff p 3)+h^4*PascalCubic.eval x (coeff p 4) := by
  have hend : p.drop 5 = [] := List.drop_eq_nil_iff.mpr (by omega)
  have h0 := PascalQuarticRemainder.eval_drop_step x h p 0
  have h1 := PascalQuarticRemainder.eval_drop_step x h p 1
  have h2 := PascalQuarticRemainder.eval_drop_step x h p 2
  have h3 := PascalQuarticRemainder.eval_drop_step x h p 3
  have h4 := PascalQuarticRemainder.eval_drop_step x h p 4
  simp only [List.drop_zero, hend, PascalDense.eval, mul_zero, add_zero] at h0 h1 h2 h3 h4
  linear_combination h0+h*h1+h^2*h2+h^3*h3+h^4*h4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem root_series_expansion (h : ℝ) : PascalDense.eval PascalRoot.root h Y =
    coefficient 0+h*coefficient 1+h^2*coefficient 2+h^3*coefficient 3+h^4*coefficient 4 :=
  eval_five PascalRoot.root h Y PascalSeriesBounds.Y_length

end PascalRoundedCoefficients

/-! Integer necessary condition obtained by rounding the certified root series. -/

namespace PascalQuarticNecessary
open Finset PascalGenerated PascalRoundedCoefficients

def integerPolynomial (t : ℕ) : ℤ := ∑ i ∈ range 5, rounded i*(t : ℤ)^(5-i)
def quarticResidual (t k : ℕ) : ℤ := (scale : ℤ)*k*(t : ℤ)^4-integerPolynomial t
def quarticTest (t k : ℕ) : Bool :=
  decide (|quarticResidual t k| ≤ (17000000000000+10)*(scale : ℤ))

theorem scaled_root_series (t : ℕ) (ht : 0 < t) :
    (t : ℝ)^5*PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y =
      ∑ i ∈ range 5, coefficient i*(t : ℝ)^(5-i) := by
  have htne : (t : ℝ) ≠ 0 := by positivity
  rw [root_series_expansion]
  norm_num [sum_range_succ]
  field_simp
  <;> ring

theorem rounding_error (t : ℕ) (ht : 0 < t) :
    |(scale : ℝ)*(t : ℝ)^5*PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y-
      (integerPolynomial t : ℝ)| ≤ 10*(t : ℝ)^5 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have he : (scale : ℝ)*(t : ℝ)^5*PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y-
      (integerPolynomial t : ℝ) =
      ∑ i ∈ range 5, ((scale : ℝ)*coefficient i-(rounded i : ℝ))*(t : ℝ)^(5-i) := by
    rw [mul_assoc, scaled_root_series t ht]
    unfold integerPolynomial
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ range 5, |((scale : ℝ)*coefficient i-(rounded i : ℝ))*(t : ℝ)^(5-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range 5, 2*(t : ℝ)^5 := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ)^(5-i))]
      exact mul_le_mul (rounded_distance i (mem_range.mp hi))
        (pow_le_pow_right₀ ht1 (by omega)) (by positivity) (by norm_num)
    _ = _ := by norm_num; ring

theorem quartic_necessary (t k : ℕ) (ht : 10000 ≤ t) (htop : t ≤ cutoff)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hband : PascalTail.Band t k) :
    quarticTest t k = true := by
  have ha := PascalBandRootApproximation.approximation t k ht hlo hhi hband
  have hr := rounding_error t (by omega)
  have htR : (0 : ℝ) < t := by positivity
  have htne : (t : ℝ) ≠ 0 := ne_of_gt htR
  have hsR : (0 : ℝ) ≤ scale := by positivity
  have hpow : (t : ℝ)^5 ≤ scale := by
    have htopR : (t : ℝ) ≤ cutoff := by exact_mod_cast htop
    have hscale : (cutoff : ℝ)^5 ≤ scale := by exact_mod_cast scale_for_quartic
    exact (pow_le_pow_left₀ htR.le htopR 5).trans hscale
  have he : (scale : ℝ)*(k : ℝ)*(t : ℝ)^4-
      (scale : ℝ)*(t : ℝ)^5*PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y =
      ((scale : ℝ)*(t : ℝ)^5)*((k : ℝ)/t-PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y) := by
    field_simp
    <;> ring
  have he_bound : |(scale : ℝ)*(k : ℝ)*(t : ℝ)^4-
      (scale : ℝ)*(t : ℝ)^5*PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y| ≤
      17000000000000*(scale : ℝ) := by
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (scale : ℝ)*(t : ℝ)^5)]
    calc
      _ ≤ ((scale : ℝ)*(t : ℝ)^5)*(17000000000000*(1/(t : ℝ))^5) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by field_simp
  have hsum := abs_sub_le ((scale : ℝ)*(k : ℝ)*(t : ℝ)^4)
    ((scale : ℝ)*(t : ℝ)^5*PascalDense.eval PascalRoot.root (1/(t : ℝ)) Y) (integerPolynomial t : ℝ)
  have hb : |(quarticResidual t k : ℝ)| ≤ (17000000000000+10)*(scale : ℝ) := by
    unfold quarticResidual
    push_cast
    linarith
  unfold quarticTest
  simp only [decide_eq_true_eq]
  exact_mod_cast hb

end PascalQuarticNecessary

/-! Compute convergents and Bezout coefficients; certify the properties needed by each block. -/

namespace PascalContinuedFractionCover
open PascalRoundedCoefficients

structure Approx where
  p : ℕ
  q : ℕ
  r : ℤ
  s : ℤ
  deriving DecidableEq, Repr

def search (T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, p, q, _, _ => (p,q)
  | fuel+1, u, v, p, q, a, b =>
      if v=0 then (p,q)
      else
        let c := u/v
        if T < c*q+b then (p,q)
        else search T fuel v (u-c*v) (c*p+a) (c*q+b) p q

def approximation (T : ℕ) : Approx :=
  let pq := search T 128 scale (rounded 0).toNat 0 1 1 0
  ⟨pq.1,pq.2,Nat.gcdA pq.1 pq.2,Nat.gcdB pq.1 pq.2⟩

def Valid (T : ℕ) (a : Approx) : Prop :=
  0 < a.q ∧ a.q ≤ T ∧
    |rounded 0*(a.q : ℤ)-(scale : ℤ)*a.p| * (T : ℤ) ≤ (scale : ℤ) ∧
    (a.p : ℤ)*a.r+(a.q : ℤ)*a.s=1

instance (T : ℕ) (a : Approx) : Decidable (Valid T a) := by
  unfold Valid
  infer_instance

def validCheck (T : ℕ) (a : Approx) : Bool := decide (Valid T a)

def blockStart (i : ℕ) : ℕ := 10000*2^i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem valid_blocks :
    (List.range 50).all (fun i => validCheck (blockStart i) (approximation (blockStart i))) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem block_valid (i : ℕ) (hi : i < 50) :
    Valid (blockStart i) (approximation (blockStart i)) := by
  exact of_decide_eq_true (List.all_eq_true.mp valid_blocks i (List.mem_range.mpr hi))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem final_endpoint : cutoff ≤ blockStart 50 := by decide +kernel

end PascalContinuedFractionCover

/-! A signed enclosure for the linear residual. Keeping its sign substantially
reduces the number of arithmetic progressions required in each block. -/
namespace PascalSignedBand
open PascalRoundedCoefficients PascalQuarticNecessary

def linear (t k : ℕ) : ℤ := (scale : ℤ)*k-rounded 0*t-rounded 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem coefficient_bounds :
    -181*(scale : ℤ) ≤ rounded 2 ∧ rounded 2 ≤ -180*(scale : ℤ) ∧
    0 ≤ rounded 3 ∧ rounded 3 ≤ 38000*(scale : ℤ) ∧
    -13000000*(scale : ℤ) ≤ rounded 4 ∧ rounded 4 ≤ 0 := by decide +kernel

theorem polynomial_eq (t : ℕ) : integerPolynomial t =
    ((((rounded 0*t+rounded 1)*t+rounded 2)*t+rounded 3)*t+rounded 4)*t := by
  norm_num [integerPolynomial, Finset.sum_range_succ]
  ring

theorem signed (t k : ℕ) (ht : 10000 ≤ t) (hq : quarticTest t k = true) :
    -210*(scale : ℤ) ≤ linear t k*t ∧ linear t k*t ≤ -150*(scale : ℤ) := by
  have hs : (0 : ℤ) < scale := by exact_mod_cast scale_pos
  have ht' : (10000 : ℤ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℤ) < t := by omega
  have ht2 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 10000) ht' 2
  have ht3 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 10000) ht' 3
  have ht4 := mul_le_mul_of_nonneg_right ht2 hs.le
  have ht5 := mul_le_mul_of_nonneg_right ht3 hs.le
  have ht6 := mul_le_mul_of_nonneg_right ht' hs.le
  obtain ⟨hl,hu,hl3,hu3,hl4,hu4⟩ := coefficient_bounds
  have hb : |quarticResidual t k| ≤ (17000000000000+10)*(scale : ℤ) := of_decide_eq_true hq
  have h := abs_le.mp hb
  have he : quarticResidual t k = (linear t k*t-rounded 2)*(t : ℤ)^3-
      rounded 3*(t : ℤ)^2-rounded 4*t := by
    rw [quarticResidual, polynomial_eq, linear]
    ring
  have ht7 := mul_le_mul_of_nonneg_right ht4 ht0.le
  have ht8 := mul_le_mul_of_nonneg_right ht6 (sq_nonneg (t : ℤ))
  have h2 := mul_le_mul_of_nonneg_right hl (pow_nonneg ht0.le 3)
  have h3 := mul_le_mul_of_nonneg_right hu (pow_nonneg ht0.le 3)
  have h4 := mul_le_mul_of_nonneg_right hl3 (sq_nonneg (t : ℤ))
  have h5 := mul_le_mul_of_nonneg_right hu3 (sq_nonneg (t : ℤ))
  have h6 := mul_le_mul_of_nonneg_right hl4 ht0.le
  have h7 := mul_le_mul_of_nonneg_right hu4 ht0.le
  constructor <;> apply (mul_le_mul_iff_left₀ (pow_pos ht0 3)).mp <;>
    linarith only [h.1,h.2,he,h2,h3,h4,h5,h6,h7,ht5,ht7,ht8,hs]

end PascalSignedBand

/-! Every candidate passing the necessary linear test belongs to an enumerated progression. -/

namespace PascalNarrowCover
open PascalRoundedCoefficients PascalContinuedFractionCover PascalSignedBand PascalQuarticNecessary

def shift (a : Approx) : ℤ := ((a.q : ℤ)*rounded 1)/(scale : ℤ)
def offset (a : Approx) (t k : ℕ) : ℤ := (a.q : ℤ)*k-(a.p : ℤ)*t-shift a

def lowerCount (T : ℕ) (a : Approx) : ℕ := 210*a.q/T+3

def count (T : ℕ) (a : Approx) : ℕ := lowerCount T a + 4 - 75*a.q/T

theorem signed_scaled (T t k : ℕ) (a : Approx) (ht : T ≤ t) (htop : t < 2*T)
    (ht0 : 10000 ≤ t) (hl : quarticTest t k = true) :
    -(210*(a.q : ℤ))*scale ≤ ((a.q : ℤ)*linear t k)*T ∧
      ((a.q : ℤ)*linear t k)*T ≤ -(75*(a.q : ℤ))*scale := by
  obtain ⟨h1,h2⟩ := signed t k ht0 hl
  have hs : (0 : ℤ) < scale := by exact_mod_cast scale_pos
  have hlt : (T : ℤ) ≤ t := by exact_mod_cast ht
  have hgt : (t : ℤ) < 2*T := by exact_mod_cast htop
  have hn : linear t k ≤ 0 := by
    by_contra! h
    have := mul_nonneg h.le (Int.natCast_nonneg t)
    linarith
  have h3 := mul_le_mul_of_nonpos_left hlt hn
  have h4 := mul_le_mul_of_nonpos_left hgt.le hn
  have h5 : -210*(scale : ℤ) ≤ linear t k*T := by linarith
  have h6 : linear t k*T ≤ -75*(scale : ℤ) := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg a.q)]
  · linarith only [mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg a.q)]

theorem offset_bound (T t k : ℕ) (a : Approx) (hv : Valid T a)
    (ht : T ≤ t) (htop : t < 2*T) (htmin : 10000 ≤ t) (hl : quarticTest t k = true) :
    0 ≤ offset a t k + lowerCount T a ∧ offset a t k + lowerCount T a < count T a := by
  have hs : (0 : ℤ) < scale := by exact_mod_cast scale_pos
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have ht2 : (t : ℤ) ≤ 2*T := by exact_mod_cast (by omega : t ≤ 2*T)
  have hT : 0 < T := by omega
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hfirst := signed_scaled T t k a ht htop htmin hl
  have hsecond : |rounded 0*(a.q : ℤ)-(scale : ℤ)*a.p| * (t : ℤ) ≤ 2*(scale : ℤ) := by
    have he := hv.2.2.1
    nlinarith [mul_le_mul_of_nonneg_left ht2 (abs_nonneg (rounded 0*(a.q : ℤ)-(scale : ℤ)*a.p))]
  have hrem0 : 0 ≤ (a.q : ℤ)*rounded 1-shift a*(scale : ℤ) := by
    have hm := Int.emod_nonneg ((a.q : ℤ)*rounded 1) (ne_of_gt hs)
    have he := Int.emod_add_mul_ediv ((a.q : ℤ)*rounded 1) (scale : ℤ)
    unfold shift
    nlinarith
  have hrem1 : (a.q : ℤ)*rounded 1-shift a*(scale : ℤ) ≤ (scale : ℤ) := by
    have hm := Int.emod_lt_of_pos ((a.q : ℤ)*rounded 1) hs
    have he := Int.emod_add_mul_ediv ((a.q : ℤ)*rounded 1) (scale : ℤ)
    unfold shift
    nlinarith
  have hid : (scale : ℤ)*offset a t k = (a.q : ℤ)*linear t k+
      (rounded 0*(a.q : ℤ)-(scale : ℤ)*a.p)*(t : ℤ)+
      ((a.q : ℤ)*rounded 1-shift a*(scale : ℤ)) := by
    unfold offset linear
    ring
  have hpair := abs_le.mp (show |(rounded 0*(a.q : ℤ)-(scale : ℤ)*a.p)*(t : ℤ)| ≤ 2*(scale : ℤ) by
    rwa [abs_mul, abs_of_nonneg ht0])
  have hsl : -2*(scale : ℤ) ≤ (scale : ℤ)*offset a t k-(a.q : ℤ)*linear t k := by linarith
  have hsu : (scale : ℤ)*offset a t k-(a.q : ℤ)*linear t k ≤ 3*(scale : ℤ) := by linarith
  have hp : (210 : ℤ)*a.q ≤ ((↑(210*a.q/T : ℕ) : ℤ)+1)*T := by
    exact_mod_cast (Nat.lt_mul_div_succ (210*a.q) hT).le.trans_eq (Nat.mul_comm _ _)
  have hq : (↑(75*a.q/T : ℕ) : ℤ)*T ≤ 75*(a.q : ℤ) := by
    exact_mod_cast Nat.div_mul_le_self (75*a.q) T
  have hlow : 0 ≤ offset a t k + lowerCount T a := by
    apply (mul_le_mul_iff_left₀ (mul_pos hs hT')).mp
    unfold lowerCount
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hp hs.le, hfirst.1, mul_le_mul_of_nonneg_right hsl hT'.le]
  have hhigh : offset a t k + (↑(75*a.q/T : ℕ) : ℤ) ≤ 3 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hs hT')).mp
    linarith only [mul_le_mul_of_nonneg_right hq hs.le, hfirst.2, mul_le_mul_of_nonneg_right hsu hT'.le]
  unfold count
  omega

end PascalNarrowCover

namespace PascalNarrowEnumeration
open PascalRoundedCoefficients PascalContinuedFractionCover PascalQuarticNecessary PascalNarrowCover

def start (T : ℕ) (a : Approx) (j : ℤ) : ℕ :=
  T + ((-a.r*(shift a+j)-(T : ℤ))%(a.q : ℤ)).toNat

def index (a : Approx) (t : ℕ) (j : ℤ) : ℕ :=
  (((a.p : ℤ)*t+shift a+j)/(a.q : ℤ)).toNat

theorem start_eq (T t k : ℕ) (a : Approx) (hv : Valid T a) (ht : T ≤ t) :
    start T a (offset a t k) = T+(t-T)%a.q := by
  have hb := hv.2.2.2
  have he : -a.r*(shift a + offset a t k)-(T : ℤ) =
      ((t-T : ℕ) : ℤ)+(a.q : ℤ)*(-a.s*t-a.r*k) := by
    rw [Nat.cast_sub ht]
    unfold offset
    linear_combination (t : ℤ)*hb
  unfold start
  rw [he, Int.add_mul_emod_self_left, ← Int.natCast_mod, Int.toNat_natCast]

theorem index_eq (T t k : ℕ) (a : Approx) (hv : Valid T a) :
    index a t (offset a t k) = k := by
  have hq : (a.q : ℤ) ≠ 0 := by exact_mod_cast hv.1.ne'
  have he : (a.p : ℤ)*t+shift a+offset a t k = (a.q : ℤ)*k := by unfold offset; ring
  unfold index
  rw [he, Int.mul_ediv_cancel_left _ hq, Int.toNat_natCast]

theorem covers (T t k : ℕ) (a : Approx) (hv : Valid T a) (ht : T ≤ t)
    (htop : t < 2*T) (htmin : 10000 ≤ t) (hl : quarticTest t k = true) :
    ∃ i ∈ List.range (count T a), ∃ n ∈ List.range (T/a.q+1),
      t = start T a ((i : ℤ)-lowerCount T a)+a.q*n ∧ k = index a t ((i : ℤ)-lowerCount T a) := by
  have hb := offset_bound T t k a hv ht htop htmin hl
  let i := (offset a t k+lowerCount T a).toNat
  have hi : (i : ℤ)-lowerCount T a = offset a t k := by dsimp [i]; omega
  refine ⟨i, List.mem_range.mpr (by dsimp [i]; omega), (t-T)/a.q,
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : t-T ≤ T))), ?_⟩
  rw [hi, start_eq T t k a hv ht, index_eq T t k a hv]
  have hdiv := Nat.mod_add_div (t-T) a.q
  omega

end PascalNarrowEnumeration

/-! A computed binomial row and its prefix, with a proof of correctness. -/

namespace PascalFast
open Finset

def row (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k+1 =>
      let p := row t k
      (p.1 * (t-k) / (k+1), p.2+p.1)

theorem row_eq (t k : ℕ) (hk : k ≤ t) :
    row t k = (t.choose k, ∑ i ∈ range k, t.choose i) := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    have hprev := ih (by omega)
    have hc : t.choose k * (t-k) / (k+1) = t.choose (k+1) := by
      rw [← Nat.choose_succ_right_eq]
      simp
    simp only [row, hprev]
    rw [hc, sum_range_succ]

def choose (t k : ℕ) : ℕ := (row t k).1

def before (t k : ℕ) : ℕ := (row t k).2

theorem choose_eq (t k : ℕ) (hk : k ≤ t) : choose t k = t.choose k := by
  simp [choose, row_eq t k hk]

theorem before_eq (t k : ℕ) (hk : k ≤ t) :
    before t k = ∑ i ∈ range k, t.choose i := by
  simp [before, row_eq t k hk]

end PascalFast

/-!
Soundness of the finite interval exclusion test. All certificate values are
computed from the parameters; no list of candidate witnesses is supplied.
-/

namespace PascalClassifier
open PascalRatio PascalTail

def ceilQuot (u d : ℕ) : ℕ := (u+d-1)/d

def tailExponent (t : ℕ) : ℕ := min ((t+1)/9-2) 350

def capUpper (scale t : ℕ) : ℕ :=
  ceilQuot (scale*t) (PascalFast.choose t 6) +
    ceilQuot (5*scale*4^(tailExponent t)) (5^(tailExponent t))

def pairDen (k : ℕ) : ℕ := (k+1)*(k+2)

def pairNum (scale t k : ℕ) : ℕ := scale*(t-k)*(t+1)

def enclosure (scale t k steps : ℕ) : ℕ × ℕ :=
  let count := min k steps
  interval scale t (k-count) count

def excludes (scale t k steps : ℕ) : Bool :=
  let q := enclosure scale t k steps
  decide (q.2 * pairDen k < pairNum scale t k ∨
    pairNum scale t k + capUpper scale t * pairDen k < q.1 * pairDen k)

theorem enclosure_sound (scale t k steps : ℕ) (hk : 9*k ≤ 4*t) :
    ((enclosure scale t k steps).1 : ℚ) ≤ scale*ratio t k ∧
      scale*ratio t k ≤ ((enclosure scale t k steps).2 : ℚ) := by
  have hm : min k steps ≤ k := min_le_left _ _
  have he : k-min k steps+min k steps=k := by omega
  have h := interval_sound scale t (k-min k steps) (min k steps) (by omega)
  simpa only [enclosure, he] using h

theorem pair_scaled (scale t k : ℕ) (hk : k ≤ t) :
    (scale : ℚ)*forwardPair t k = (pairNum scale t k : ℚ)/(pairDen k : ℚ) := by
  unfold forwardPair pairNum pairDen
  push_cast [Nat.cast_sub hk]
  ring

theorem cap_sound (scale t k : ℕ) (ht : 300 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hband : Band t k) :
    (scale : ℚ)*(ratio t k-forwardPair t k) ≤ (capUpper scale t : ℚ) := by
  have h := (band_gap_bounds t k ht hlo hhi hband).2
  have hs : (0 : ℚ) ≤ scale := by positivity
  have hp : (4/5 : ℚ)^((t+1)/9-2) ≤ (4/5 : ℚ)^(tailExponent t) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (min_le_left _ _)
  have hc : 0 < t.choose 6 := Nat.choose_pos (by omega)
  have h1 := div_le_ceil (scale*t) (t.choose 6) hc
  have h2 := div_le_ceil (5*scale*4^(tailExponent t)) (5^(tailExponent t)) (by positivity)
  have endpoint : (scale : ℚ)*((t : ℚ)/(t.choose 6 : ℚ)) ≤
      (ceilQuot (scale*t) (PascalFast.choose t 6) : ℚ) := by
    rw [PascalFast.choose_eq t 6 (by omega)]
    unfold ceilQuot
    convert h1 using 1 <;> push_cast <;> ring
  have tail : (scale : ℚ)*(5*(4/5 : ℚ)^(tailExponent t)) ≤
      (ceilQuot (5*scale*4^(tailExponent t)) (5^(tailExponent t)) : ℚ) := by
    unfold ceilQuot
    convert h2 using 1 <;> push_cast <;> rw [div_pow] <;> ring
  calc
    _ ≤ (scale : ℚ)*((t : ℚ)/(t.choose 6 : ℚ)+5*(4/5 : ℚ)^((t+1)/9-2)) :=
      mul_le_mul_of_nonneg_left h hs
    _ ≤ (scale : ℚ)*((t : ℚ)/(t.choose 6 : ℚ)+5*(4/5 : ℚ)^(tailExponent t)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_refl ((t : ℚ)/(t.choose 6 : ℚ)))
          (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℚ) ≤ 5))) hs
    _ = (scale : ℚ)*((t : ℚ)/(t.choose 6 : ℚ))+
        (scale : ℚ)*(5*(4/5 : ℚ)^(tailExponent t)) := by ring
    _ ≤ _ := by
      simpa only [capUpper, Nat.cast_add] using add_le_add endpoint tail

theorem excludes_sound (scale t k steps : ℕ) (ht : 300 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t)
    (hcheck : excludes scale t k steps = true) : ¬ Band t k := by
  intro hband
  have hk : 9*k ≤ 4*t := by omega
  have hkt : k ≤ t := by omega
  have hden : (0 : ℚ) < pairDen k := by unfold pairDen; positivity
  have hg := (eq_div_iff hden.ne').mp (pair_scaled scale t k hkt)
  obtain ⟨hl, hu⟩ := enclosure_sound scale t k steps hk
  have hcap := cap_sound scale t k ht hlo hhi hband
  have hzero := (band_gap_bounds t k ht hlo hhi hband).1
  have hgr : (scale : ℚ)*forwardPair t k ≤ scale*ratio t k := by
    have h := mul_nonneg (show (0 : ℚ) ≤ scale by positivity) hzero
    nlinarith
  have hgc : ((enclosure scale t k steps).1 : ℚ) ≤
      (scale : ℚ)*forwardPair t k + (capUpper scale t : ℚ) := by nlinarith
  have hc : (enclosure scale t k steps).2 * pairDen k < pairNum scale t k ∨
      pairNum scale t k + capUpper scale t * pairDen k <
        (enclosure scale t k steps).1 * pairDen k := by
    simpa only [excludes, decide_eq_true_eq] using hcheck
  rcases hc with hneg | hpos
  · have h := mul_le_mul_of_nonneg_right (hgr.trans hu) hden.le
    rw [hg] at h
    have hb : ((enclosure scale t k steps).2 : ℚ)*(pairDen k : ℚ) <
        (pairNum scale t k : ℚ) := by exact_mod_cast hneg
    exact (not_lt_of_ge h) hb
  · have h := mul_le_mul_of_nonneg_right hgc hden.le
    rw [add_mul, hg] at h
    have hb : (pairNum scale t k : ℚ)+(capUpper scale t : ℚ)*(pairDen k : ℚ) <
        ((enclosure scale t k steps).1 : ℚ)*(pairDen k : ℚ) := by exact_mod_cast hpos
    exact (not_lt_of_ge h) hb

end PascalClassifier

namespace PascalNarrowSearch
open PascalRoundedCoefficients PascalContinuedFractionCover PascalNarrowCover
open PascalNarrowEnumeration PascalQuarticNecessary

def candidate (t k : ℕ) : Bool :=
  if |(scale : ℤ)*k*(t : ℤ)^4-((((rounded 0*t+rounded 1)*t+rounded 2)*t+rounded 3)*t+rounded 4)*t| ≤ (17000000000000+10)*(scale : ℤ) then
      PascalClassifier.excludes (2^100) t k 350
  else true

def line (T : ℕ) (a : Approx) (j : ℤ) : Bool :=
  (List.range (T/a.q+1)).all (fun n =>
    let t := start T a j + a.q*n
    if t < 2*T then candidate t (index a t j) else true)

def block (i : ℕ) : Bool :=
  let T := blockStart i
  let a := approximation T
  (List.range (count T a)).all (fun r => line T a ((r : ℤ)-lowerCount T a))

theorem block_sound (i t k : ℕ) (hi : i < 50) (ht : 10000 ≤ t) (hu : t < cutoff)
    (hb : blockStart i ≤ t) (he : t < 2*blockStart i)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) (hcheck : block i = true) :
    ¬ PascalTail.Band t k := by
  intro hband
  have hq := quartic_necessary t k ht hu.le hlo hhi hband
  have hv := block_valid i hi
  obtain ⟨r,hr,n,hn,htn,hkn⟩ := covers _ t k _ hv hb he ht hq
  dsimp only [block] at hcheck
  have hline := List.all_eq_true.mp hcheck r hr
  unfold line at hline
  have hc := List.all_eq_true.mp hline n hn
  dsimp only at hc
  rw [← htn, if_pos he, ← hkn] at hc
  have hqt : |(scale : ℤ)*k*(t : ℤ)^4-((((rounded 0*t+rounded 1)*t+rounded 2)*t+rounded 3)*t+rounded 4)*t| ≤ (17000000000000+10)*(scale : ℤ) := by
    rw [← PascalSignedBand.polynomial_eq]
    exact of_decide_eq_true hq
  rw [candidate, if_pos hqt] at hc
  exact PascalClassifier.excludes_sound _ t k _ (by omega) hlo hhi hc hband

theorem block_exists (m t : ℕ) (ht : 10000 ≤ t) (hu : t < blockStart m) :
    ∃ i < m, blockStart i ≤ t ∧ t < 2*blockStart i := by
  induction m with
  | zero => simp [blockStart] at hu; omega
  | succ m ih =>
    by_cases h : t < blockStart m
    · obtain ⟨i,hi,h1,h2⟩ := ih h
      exact ⟨i, by omega, h1, h2⟩
    · have he : blockStart (m+1) = 2*blockStart m := by unfold blockStart; rw [pow_succ]; ring
      exact ⟨m, by omega, by omega, he ▸ hu⟩

end PascalNarrowSearch

namespace PascalFiniteRange
open PascalRoundedCoefficients PascalContinuedFractionCover PascalNarrowSearch

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1200000000 in
theorem all_blocks (i : ℕ) (hi : i < 50) : block i = true := by
  interval_cases i <;> decide +kernel

theorem excludes_band (t k : ℕ) (ht : 10000 ≤ t) (hu : t < cutoff)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) : ¬ PascalTail.Band t k := by
  obtain ⟨i,hi,hb,he⟩ := block_exists 50 t ht (hu.trans_le final_endpoint)
  exact block_sound i t k hi ht hu hb he hlo hhi (all_blocks i hi)

end PascalFiniteRange

/-! A checked sign bracket excludes every column in a row's arithmetic band. -/

namespace PascalBrackets
open PascalRatio PascalTail PascalClassifier

def signAt (scale t k steps : ℕ) : Ordering :=
  let q := enclosure scale t k steps
  if q.2 * pairDen k < pairNum scale t k then .lt
  else if pairNum scale t k + capUpper scale t * pairDen k < q.1 * pairDen k then .gt
  else .eq

theorem negative_gap (scale t k steps : ℕ) (hk : 9*k ≤ 4*t)
    (hcheck : signAt scale t k steps = .lt) :
    (scale : ℚ)*(ratio t k-forwardPair t k) < 0 := by
  have hbad : (enclosure scale t k steps).2 * pairDen k < pairNum scale t k := by
    dsimp only [signAt] at hcheck
    split_ifs at hcheck <;> simp_all
  have hden : (0 : ℚ) < pairDen k := by unfold pairDen; positivity
  have hg := (eq_div_iff hden.ne').mp (pair_scaled scale t k (by omega))
  have hu := (enclosure_sound scale t k steps hk).2
  have hbadq : ((enclosure scale t k steps).2 : ℚ)*(pairDen k : ℚ) <
      (pairNum scale t k : ℚ) := by exact_mod_cast hbad
  have hlt : (scale : ℚ)*ratio t k < scale*forwardPair t k := by
    by_contra! hrev
    have hm := mul_le_mul_of_nonneg_right (hrev.trans hu) hden.le
    rw [hg] at hm
    exact (not_lt_of_ge hm) hbadq
  nlinarith

theorem positive_gap (scale t k steps : ℕ) (hk : 9*k ≤ 4*t)
    (hcheck : signAt scale t k steps = .gt) :
    (capUpper scale t : ℚ) < (scale : ℚ)*(ratio t k-forwardPair t k) := by
  have hbad : pairNum scale t k + capUpper scale t * pairDen k <
      (enclosure scale t k steps).1 * pairDen k := by
    dsimp only [signAt] at hcheck
    split_ifs at hcheck <;> simp_all
  have hden : (0 : ℚ) < pairDen k := by unfold pairDen; positivity
  have hg := (eq_div_iff hden.ne').mp (pair_scaled scale t k (by omega))
  have hl := (enclosure_sound scale t k steps hk).1
  have hbadq : (pairNum scale t k : ℚ)+(capUpper scale t : ℚ)*(pairDen k : ℚ) <
      ((enclosure scale t k steps).1 : ℚ)*(pairDen k : ℚ) := by exact_mod_cast hbad
  have hlt : (scale : ℚ)*forwardPair t k + (capUpper scale t : ℚ) < scale*ratio t k := by
    by_contra! hrev
    have hm := mul_le_mul_of_nonneg_right (hl.trans hrev) hden.le
    rw [add_mul, hg] at hm
    exact (not_lt_of_ge hm) hbadq
  nlinarith

def lowerIndex (t : ℕ) : ℕ := (6*t-29)/14+1

def upperIndex (t : ℕ) : ℕ := (8*t-20)/18

theorem index_iff (t k : ℕ) (ht : 300 ≤ t) :
    (6*t < 14*k+29 ∧ 18*k+19 < 8*t) ↔
      lowerIndex t ≤ k ∧ k ≤ upperIndex t := by
  unfold lowerIndex upperIndex
  omega

end PascalBrackets

/-! A computed search for a sign bracket, with a sound exact fallback. -/

namespace PascalSmall
open Finset PascalRatio PascalTail PascalClassifier PascalBrackets

theorem inside_fast_eq (t u : ℕ) (hu : u+1 ≤ t) :
    PascalFast.before t (u+1)-1 = insidePrefix t u := by
  rw [PascalFast.before_eq t (u+1) hu]
  change binomPrefix t (u+1)-1 = insidePrefix t u
  rw [prefix_succ, ← inside_add_one]
  omega

def exactCheck (t k : ℕ) : Bool :=
  let F := PascalFast.before t k
  let A := PascalFast.choose t (k+1)+PascalFast.choose t (k+2)+t
  let u := k+2-(t+1)/9
  let P := PascalFast.before t (u+1)-1
  decide (¬ (A ≤ F ∧ F ≤ A+P))

theorem exactCheck_sound (t k : ℕ) (ht : 300 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t)
    (hcheck : exactCheck t k = true) : ¬ Band t k := by
  have h0 : PascalFast.before t k = binomPrefix t k :=
    PascalFast.before_eq t k (by omega)
  have h1 := PascalFast.choose_eq t (k+1) (by omega)
  have h2 := PascalFast.choose_eq t (k+2) (by omega)
  have hp := inside_fast_eq t (k+2-(t+1)/9) (by omega)
  simpa only [exactCheck, h0, h1, h2, hp, decide_eq_true_eq, Band] using hcheck

def exactRow (t : ℕ) : Bool :=
  (List.range (upperIndex t+1)).all fun k =>
    if lowerIndex t ≤ k then exactCheck t k else true

theorem exactRow_sound (t : ℕ) (ht : 300 ≤ t) (hcheck : exactRow t = true) :
    ∀ k, 6*t < 14*k+29 → 18*k+19 < 8*t → ¬ Band t k := by
  intro k hlo hhi
  have hidx := (index_iff t k ht).mp ⟨hlo,hhi⟩
  have h := List.all_eq_true.mp hcheck k (List.mem_range.mpr (by omega))
  have he : exactCheck t k = true := by simpa only [if_pos hidx.1] using h
  exact exactCheck_sound t k ht hlo hhi he

end PascalSmall

/-! Adaptive interval lengths retain the same certified sign semantics. -/

namespace PascalAdaptive
open PascalRatio PascalTail PascalClassifier PascalBrackets PascalSmall

def sign (scale t k : ℕ) : Ordering :=
  let first := signAt scale t k 32
  if first = .eq then
    let second := signAt scale t k 128
    if second = .eq then signAt scale t k 350 else second
  else first

theorem sign_eq (scale t k : ℕ) : ∃ steps, sign scale t k = signAt scale t k steps := by
  dsimp only [sign]
  split_ifs <;> first | exact ⟨350, rfl⟩ | exact ⟨128, rfl⟩ | exact ⟨32, rfl⟩

theorem negative (scale t k : ℕ) (hk : 9*k ≤ 4*t) (h : sign scale t k = .lt) :
    (scale : ℚ)*(ratio t k-forwardPair t k) < 0 := by
  obtain ⟨steps, he⟩ := sign_eq scale t k
  exact negative_gap scale t k steps hk (he.symm.trans h)

theorem positive (scale t k : ℕ) (hk : 9*k ≤ 4*t) (h : sign scale t k = .gt) :
    (capUpper scale t : ℚ) < (scale : ℚ)*(ratio t k-forwardPair t k) := by
  obtain ⟨steps, he⟩ := sign_eq scale t k
  exact positive_gap scale t k steps hk (he.symm.trans h)

def bracket (scale t j : ℕ) : Bool :=
  decide (lowerIndex t ≤ j ∧ j ≤ upperIndex t+1 ∧
    (j=lowerIndex t ∨ sign scale t (j-1) = .lt) ∧
    (upperIndex t < j ∨ sign scale t j = .gt))

theorem bracket_sound (scale t j : ℕ) (ht : 300 ≤ t)
    (hcheck : bracket scale t j = true) :
    ∀ k, 6*t < 14*k+29 → 18*k+19 < 8*t → ¬ Band t k := by
  have h : lowerIndex t ≤ j ∧ j ≤ upperIndex t+1 ∧
      (j=lowerIndex t ∨ sign scale t (j-1) = .lt) ∧
      (upperIndex t < j ∨ sign scale t j = .gt) := by
    simpa only [bracket, decide_eq_true_eq] using hcheck
  intro k hlo hhi hband
  have hki := (index_iff t k ht).mp ⟨hlo,hhi⟩
  have hs : (0 : ℚ) ≤ scale := by positivity
  by_cases hkj : k < j
  · have hn : sign scale t (j-1) = .lt := h.2.2.1.resolve_left (by omega)
    have hai : lowerIndex t ≤ j-1 ∧ j-1 ≤ upperIndex t := by omega
    have hab := (index_iff t (j-1) ht).mpr hai
    have hg := negative scale t (j-1) (by omega) hn
    have hm := mul_le_mul_of_nonneg_left
      (gap_mono t k (j-1) (by omega) (by omega)) hs
    have hz := mul_nonneg hs (band_gap_bounds t k ht hlo hhi hband).1
    linarith
  · have hp : sign scale t j = .gt := h.2.2.2.resolve_left (by omega)
    have hai : lowerIndex t ≤ j ∧ j ≤ upperIndex t := by omega
    have hab := (index_iff t j ht).mpr hai
    have hg := positive scale t j (by omega) hp
    have hm := mul_le_mul_of_nonneg_left (gap_mono t j k (by omega) (by omega)) hs
    have hc := cap_sound scale t k ht hlo hhi hband
    linarith

end PascalAdaptive

namespace PascalVerifiedSmall
open PascalBrackets PascalRoot

/-- A dyadic approximation of the limiting slope predicts a sign change.
    Every prediction is checked by the actual integer interval recurrence. -/
def guess (t : ℕ) : ℕ :=
  max (lowerIndex t) (min (upperIndex t + 1) (((bisect 24).1 * (t+5)) / denominator + 1))

def test (t : ℕ) : Bool :=
  PascalAdaptive.bracket (2^32) t (guess t) ||
    PascalAdaptive.bracket (2^32) t (guess t + 1) ||
    PascalAdaptive.bracket (2^32) t (guess t - 1) || PascalSmall.exactRow t

theorem test_sound (t : ℕ) (ht : 300 ≤ t) (h : test t = true) :
    ∀ k, 6*t < 14*k+29 → 18*k+19 < 8*t → ¬ PascalTail.Band t k := by
  simp only [test, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact PascalAdaptive.bracket_sound _ _ _ ht h
  · exact PascalAdaptive.bracket_sound _ _ _ ht h
  · exact PascalAdaptive.bracket_sound _ _ _ ht h
  · exact PascalSmall.exactRow_sound _ ht h

def block (j : ℕ) : Bool := (List.range 100).all fun i => test (300+100*j+i)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem all_blocks (j : ℕ) (hj : j < 97) : block j = true := by
  interval_cases j <;> decide +kernel

theorem checked_row (t : ℕ) (ht : 300 ≤ t) (hu : t < 10000) :
    test t = true := by
  let j := (t-300)/100
  let i := (t-300)%100
  have hj : j < 97 := by dsimp [j]; omega
  have hi : i < 100 := by dsimp [i]; omega
  have hb := all_blocks j hj
  unfold block at hb
  have h := List.all_eq_true.mp hb i (List.mem_range.mpr hi)
  have he : 300+100*j+i=t := by
    have hdiv := Nat.mod_add_div (t-300) 100
    dsimp [j, i]
    omega
  simpa only [he] using h

theorem excludes_band (t k : ℕ) (ht : 300 ≤ t) (hu : t < 10000)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) : ¬ PascalTail.Band t k :=
  test_sound t ht (checked_row t ht hu) k hlo hhi

end PascalVerifiedSmall

namespace PascalComplete

theorem excludes_band (t k : ℕ) (ht : 300 ≤ t)
    (hlo : 6*t < 14*k+29) (hhi : 18*k+19 < 8*t) : ¬ PascalTail.Band t k := by
  by_cases hsmall : t < 10000
  · exact PascalVerifiedSmall.excludes_band t k ht hsmall hlo hhi
  by_cases hlarge : 10000000000000000000 ≤ t
  · exact PascalInfiniteBand.excludes_band t k hlarge hlo hhi
  exact PascalFiniteRange.excludes_band t k (by omega)
    (by unfold PascalRoundedCoefficients.cutoff; norm_num; omega) hlo hhi

end PascalComplete

/-
Geometric argument adapted from @qtyan0721, Pascal cuts (December 2026),
with OpenAI Codex (GPT-6) assistance, under the Apache License 2.0.
Source commit 8096a0baf3c9e9e81fe0513ff32af8a586b1b4ea in
qtyan0721/open-math-agents, research/mo-514243/quartic/lean/BandLocal.lean.
The row decomposition and comparisons follow @William7743 and
@YOHSUKE-TAKAHASHI in the merged parent reductions.

Here the two bounds on the prefix suffice for a contradiction. We apply the
arithmetic exclusion directly, omitting the later rounding-pattern split.
-/

open Finset OMA.S_mse_4815847

set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1_H1_R2.H2 := by
  intro n hn _ a b d ha hb _ _ _ _ _ _ _ _ upperSlope lower eq
  let mass (n : ℕ) (u v d : ℤ) : ℕ :=
    ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

  let total (n : ℕ) := 2^(n+1) - 2*(n+1)

  let row (r : ℕ) (u v d : ℤ) : ℕ :=
    ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

  have mass_rows (n : ℕ) (u v d : ℤ) :
      mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
    unfold mass entries row
    rw [sum_filter, sum_filter, sum_product]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [← he, sum_filter]

  have mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

  have mass_succ (n : ℕ) (u v d : ℤ) :
      mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
    simp only [mass_rows, sum_range_succ _ (n+1)]

  let rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

  have full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
    have h := Nat.sum_range_choose (n+1)
    rw [sum_range_succ] at h
    have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
      have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
      rw [he,
        sum_insert (by simp), Nat.choose_zero_right]
    rw [hh,Nat.choose_self] at h
    omega

  have total_eq (n : ℕ) : mass n 0 0 0 = total n := by
    induction n with
    | zero => simp [mass_zero,total]
    | succ n ih =>
      rw [mass_succ, ih]
      have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
      rw [h]
      have h₁ := full_row n
      have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
      unfold total
      rw [pow_succ 2 (n+1),pow_succ 2 n]
      omega

  have complement (n : ℕ) (u v d : ℤ) :
      mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
    rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    unfold row
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
    split_ifs <;> omega

  let wt (p : ℕ × ℕ) := p.1.choose p.2
  let weightOf (s : Finset (ℕ × ℕ)) := ∑ p ∈ s, wt p
  let tailCols (t J : ℕ) := (entries t).filter (fun p => J ≤ p.2)
  let upper (t : ℕ) (a b d : ℤ) := (entries t).filter (fun p => d < a*(p.1:ℤ)+b*p.2)

  have entry_iff {t : ℕ} {p : ℕ × ℕ} :
      p ∈ entries t ↔ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
    simp only [entries,mem_filter,mem_product,mem_range]
    omega

  have wt_mono {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) : weightOf s ≤ weightOf t :=
    sum_le_sum_of_subset h

  have prefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) :=
    sum_Ioc_succ_top (by omega) _

  /- Sum of an interior column via the hockey-stick identity. -/
  have column_total (t j : ℕ) (hj : 0 < j) (hjt : j ≤ t) :
      weightOf ((entries t).filter (fun p => p.2 = j)) + 1 = (t+1).choose (j+1) := by
    have he : weightOf ((entries t).filter (fun p => p.2 = j)) = ∑ r ∈ Ioc j t, r.choose j := by
      unfold weightOf
      apply sum_nbij' Prod.fst (fun r => (r,j))
      · intro p hp
        obtain ⟨he,hy⟩ := mem_filter.mp hp
        obtain ⟨_,_,_⟩ := entry_iff.mp he
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro r hr
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
        exact mem_filter.mpr ⟨entry_iff.mpr ⟨hi,hj,lo⟩,rfl⟩
      · intro p hp
        exact Prod.ext rfl (mem_filter.mp hp).2.symm
      · intro _ _; rfl
      · intro p hp; simp [wt,(mem_filter.mp hp).2]
    rw [he, ← Nat.sum_Icc_choose t j]
    have hset : Icc j t = insert j (Ioc j t) := by
      ext r; simp only [mem_Icc,mem_insert,mem_Ioc]; omega
    rw [hset,sum_insert (by simp),Nat.choose_self,add_comm]

  /- Compare the tail of the columns with a reflected row prefix. -/
  have tail_prefix (t k : ℕ) (hk : k < t) :
      weightOf (tailCols t (t-k)) + k = rowPrefix (t+1) k := by
    induction k with
    | zero =>
      have he : tailCols t (t-0) = ∅ := by
        ext p; simp only [tailCols,mem_filter,entry_iff,notMem_empty,iff_false]; omega
      rw [he]; simp [weightOf,rowPrefix]
    | succ k ih =>
      let j := t-(k+1)
      have he : weightOf (tailCols t j) = weightOf (tailCols t (t-k)) +
          weightOf ((entries t).filter (fun p => p.2=j)) := by
        unfold weightOf tailCols
        simp only [sum_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        dsimp [j]
        split_ifs <;> omega
      have col := column_total t j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have sym : (t+1).choose (j+1) = (t+1).choose (k+1) :=
        Nat.choose_symm_of_eq_add (by dsimp [j]; omega)
      specialize ih (by omega)
      rw [sym] at col
      rw [prefix_step]
      change weightOf (tailCols t j) + (k+1) = _
      omega

  have prefix_pascal (t k : ℕ) :
      rowPrefix (t+1) (k+1) = rowPrefix t (k+1) + rowPrefix t k + 1 := by
    induction k with
    | zero => simp [rowPrefix]
    | succ k ih =>
      rw [prefix_step (t+1),ih,prefix_step t (k+1),Nat.choose_succ_succ]
      have e := prefix_step t k
      simp only [Nat.succ_eq_add_one]
      omega

  have double_choose (t j : ℕ) (h : 3*j+2 ≤ t) :
      2*t.choose j ≤ t.choose (j+1) := by
    refine Nat.le_of_mul_le_mul_right (c := j+1) ?_ (by omega)
    rw [Nat.choose_succ_right_eq]
    have := Nat.mul_le_mul_left (t.choose j) (show 2*(j+1) ≤ t-j by omega)
    rwa [show 2*t.choose j*(j+1) = t.choose j*(2*(j+1)) by ring]

  have prefix_bound (t k : ℕ) (h : 3*k ≤ t) :
      rowPrefix t k + 1 ≤ 2*t.choose k := by
    induction k with
    | zero => simp [rowPrefix]
    | succ k ih =>
      rw [prefix_step]
      specialize ih (by omega)
      have := double_choose t k (by omega)
      omega

  have two_rows_bound (t k : ℕ) (hk : 3*k ≤ t) :
      rowPrefix (t+1) k ≤ rowPrefix t (k+1) := by
    cases k with
    | zero => simp [rowPrefix]
    | succ k =>
      rw [prefix_pascal,prefix_step t (k+1)]
      have h₁ := prefix_bound t k (by omega)
      have h₂ := double_choose t k (by omega)
      have h₃ : t.choose (k+1) ≤ t.choose (k+1+1) := by
        refine Nat.le_of_mul_le_mul_right (c := k+1+1) ?_ (by omega)
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

  have upper_eq (n : ℕ) (a b d : ℤ) :
      weightOf (upper n a b d) = mass n (-a) (-b) (-d-1) := by
    unfold weightOf upper mass wt
    congr 1
    apply filter_congr
    intro p _
    simp only [neg_mul]
    omega

  have cut_prefix (t : ℕ) (a b d : ℤ) (hb : 0 < b) :
      ∃ k ≤ t, row (t+1) a b d = rowPrefix (t+1) k ∧
        (0 < k → a*((t:ℤ)+1)+b*k ≤ d) ∧
        (k<t → d < a*((t:ℤ)+1)+b*(k+1)) := by
    let s := (Ioc 0 t).filter (fun j : ℕ => a*((t:ℤ)+1)+b*j ≤ d)
    have hr : row (t+1) a b d = ∑ j ∈ s, (t+1).choose j := by
      simp [row,s,sum_filter]
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have hkm : k ∈ s := max'_mem ..
      obtain ⟨hi,hd⟩ := mem_filter.mp hkm
      obtain ⟨_,hkt⟩ := mem_Ioc.mp hi
      have es : s = Ioc 0 k := by
        ext j
        constructor
        · intro hj
          exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
        · intro hj
          have hp := mem_Ioc.mp hj
          have hm : b*(j:ℤ) ≤ b*k := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) hb.le
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1,hp.2.trans hkt⟩,by omega⟩
      refine ⟨k,hkt,by simpa only [es,rowPrefix] using hr,fun _ => hd,?_⟩
      intro h
      by_contra! g
      have hj : k+1 ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by push_cast; exact g⟩
      have := le_max' s (k+1) hj
      change k+1 ≤ k at this
      omega
    · have e := not_nonempty_iff_eq_empty.mp hs
      refine ⟨0,Nat.zero_le _,by simp [hr,e,rowPrefix],by omega,?_⟩
      intro h
      by_contra! g
      apply hs
      exact ⟨1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa using g⟩⟩

  have balance_gap {t k : ℕ} (a b d : ℤ) (hr : row (t+1) a b d = rowPrefix (t+1) k)
      (eq : mass (t+1) a b d = weightOf (upper (t+1) a b d)) :
      rowPrefix (t+1) k = weightOf (upper t a b d) + t := by
    have gap : total (t+1) = 2*total t + 2*t := by
      have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
      unfold total
      rw [pow_succ 2 (t+1),pow_succ 2 t]
      omega
    have cn := complement (t+1) a b d
    have ct := complement t a b d
    rw [upper_eq] at eq ⊢
    rw [← eq,mass_succ,hr,gap] at cn
    omega

  have earlier_anchor {t k : ℕ} (hk : k < t) (a b d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (bal : rowPrefix (t+1) k = weightOf (upper t a b d) + t) :
      d < a*(t:ℤ)+b*((t:ℤ)-k-1) := by
    by_contra! hd
    let U := upper t a b d
    let C := tailCols t (t-k)
    have hsub : U ⊆ C := by
      intro p hp
      obtain ⟨he,hu⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨he,?_⟩
      obtain ⟨hr,_,_⟩ := entry_iff.mp he
      by_contra! he'
      have h₁ : a*(p.1:ℤ) ≤ a*t := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) ha
      have h₂ : b*(p.2:ℤ) ≤ b*((t:ℤ)-k-1) := mul_le_mul_of_nonneg_left (by omega) hb
      omega
    have gap := tail_prefix t k hk
    change weightOf C + k = _ at gap
    change _ = weightOf U + t at bal
    by_cases hrev : C ⊆ U
    · have := wt_mono hrev
      omega
    · obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hrev
      have ins : insert p U ⊆ C := insert_subset hp hsub
      have hi := wt_mono ins
      have hsum : weightOf (insert p U) = wt p + weightOf U := by
        unfold weightOf; rw [sum_insert hp']
      rw [hsum] at hi
      obtain ⟨he,hj⟩ := mem_filter.mp hp
      obtain ⟨hr,hj',hjlt⟩ := entry_iff.mp he
      have hwt : p.1 ≤ wt p := OMA.R_mse_4815847_R1_H2_R2.entry_lower _ _ hj' hjlt
      omega

  have penultimate_bound {t k : ℕ} (hk : k+1 < t) (a b d : ℤ) (hb : 0 ≤ b)
      (hcut : d < a*(t:ℤ)+b*((t:ℤ)-k-1)) :
      rowPrefix t (k+1) ≤ weightOf (upper t a b d) := by
    let f (j : ℕ) : ℕ × ℕ := (t,t-j)
    have sub : (Ioc 0 (k+1)).image f ⊆ upper t a b d := by
      intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      obtain ⟨hjpos,hjle⟩ := mem_Ioc.mp hj
      have hle : b*((t:ℤ)-k-1) ≤ b*((t-j:ℕ):ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) hb
      exact mem_filter.mpr ⟨entry_iff.mpr ⟨le_rfl,by dsimp [f]; omega,by dsimp [f]; omega⟩,
        by dsimp [f]; omega⟩
    have e : weightOf ((Ioc 0 (k+1)).image f) = rowPrefix t (k+1) := by
      unfold weightOf rowPrefix
      rw [sum_image]
      · apply sum_congr rfl
        intro j hj
        change t.choose (t-j) = t.choose j
        exact Nat.choose_symm (by have := mem_Ioc.mp hj; omega)
      · intro j hj l hl hh
        have eq : t-j = t-l := congrArg Prod.snd hh
        have := mem_Ioc.mp hj
        have := mem_Ioc.mp hl
        omega
    exact e ▸ wt_mono sub

  /- A hypothetical balanced positive cut must satisfy both bounds on its last-row prefix. -/
  have balanced_locus (t : ℕ) (ht : 3 ≤ t) (a b d : ℤ) (ha : 0 < a) (hb : 0 < b)
      (bal : mass (t+1) a b d = weightOf (upper (t+1) a b d)) :
      ∃ k : ℕ, t < 3*k ∧ k < t ∧ a*((t:ℤ)+1)+b*k ≤ d ∧
        d < a*(t:ℤ)+b*((t:ℤ)-k-1) ∧ rowPrefix (t+1) k = weightOf (upper t a b d)+t ∧
        d < a*((t:ℤ)+1)+b*(k+1) := by
    obtain ⟨k,hkt,hr,hd,hnxt⟩ := cut_prefix t a b d hb
    have gap := balance_gap a b d hr bal
    have hk0 : 0 < k := by
      by_contra! hz
      have : k=0 := by omega
      simp [this,rowPrefix] at gap
      omega
    have hk : k < t := by
      by_contra! he
      have eqk : k=t := by omega
      have hprev := complement t a b d
      have htot : total t + 2*(t+1) = 2^(t+1) := by
        have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
        unfold total; rw [pow_succ]; omega
      rw [eqk,upper_eq] at gap
      have hrow := full_row t
      omega
    have hc := earlier_anchor hk a b d ha.le hb.le gap
    refine ⟨k,?_,hk,hd hk0,hc,gap,hnxt hk⟩
    by_contra! hsmall
    have h₁ := two_rows_bound t k hsmall
    have h₂ := penultimate_bound (show k+1<t by omega) a b d hb.le hc
    omega

  /- Telescoping adjacent ratios bound a whole prefix using its last coefficient. -/
  have prefix_row_identity (t k : ℕ) (hk : 0 < k) :
      rowPrefix (t+1) k = rowPrefix t k + ∑ j ∈ range k, t.choose j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have he : range (j+1) = insert 0 (Ioc 0 j) := by ext i; simp
    rw [prefix_pascal,he,sum_insert (by simp),Nat.choose_zero_right]
    simp only [rowPrefix,Nat.succ_eq_add_one]
    omega

  -- Translate bounds on the adjacent ratio into integer inequalities on weights.
  have ratio_up (t j u v : ℕ) (hj : j ≤ t) (h : u*(j+1) ≤ v*(t-j)) :
      u*t.choose j ≤ v*t.choose (j+1) := by
    have eq := Nat.choose_succ_right_eq t j
    apply (Nat.mul_le_mul_right_iff (show 0 < j+1 by omega)).mp
    calc
      _ = (u*(j+1))*t.choose j := by ring
      _ ≤ (v*(t-j))*t.choose j := Nat.mul_le_mul_right _ h
      _ = _ := by nlinarith only [congrArg (v * ·) eq]

  have ratio_down (t j u v : ℕ) (hj : j ≤ t) (h : u*(t-j) ≤ v*(j+1)) :
      u*t.choose (j+1) ≤ v*t.choose j := by
    have eq := Nat.choose_succ_right_eq t j
    apply (Nat.mul_le_mul_right_iff (show 0 < j+1 by omega)).mp
    calc
      _ = (u*(t-j))*t.choose j := by nlinarith only [congrArg (u * ·) eq]
      _ ≤ (v*(j+1))*t.choose j := Nat.mul_le_mul_right _ h
      _ = _ := by ring

  have small_prefix (t k : ℕ) (ht : 300 ≤ t) (hk : 38*k+21 ≤ 17*t) :
      (∑ j ∈ range k, t.choose j) ≤ t.choose (k+1)+t.choose (k+2)+t.choose (k+3) := by
    have aux (i : ℕ) (hi : i ≤ k) : 4*(∑ j ∈ range i, t.choose j) ≤ 17*t.choose i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have a := ratio_up t i 21 17 (by omega) (by omega)
        rw [sum_range_succ]
        have := ih (by omega)
        omega
    have a := ratio_up t k 119 100 (by omega) (by omega)
    have b := ratio_up t (k+1) 119 100 (by omega) (by omega)
    have c := ratio_up t (k+2) 119 100 (by omega) (by omega)
    have e := aux k le_rfl
    simp only [Nat.add_assoc,Nat.reduceAdd] at b c
    omega

  have cap_strip (t x L : ℕ) (hl : 1 ≤ L) (ht : 300 ≤ t) (hx : x+L < t) (a b d : ℤ)
      (hb : 0 < b) (ha : (L:ℤ)*b ≤ a)
      (hd : a*(t:ℤ)+b*((t:ℤ)-(x+L)-1) ≤ d) :
      weightOf (upper t a b d) ≤ rowPrefix t (x+L) + rowPrefix t x := by
    let f (j : ℕ) : ℕ × ℕ := (t,t-j)
    let last := (Ioc 0 (x+L)).image f
    let early := tailCols (t-1) ((t-1)-x)
    have incl : upper t a b d ⊆ last ∪ early := by
      intro p hp
      obtain ⟨hent,hu⟩ := mem_filter.mp hp
      obtain ⟨hr,hk,hk'⟩ := entry_iff.mp hent
      by_cases eq : p.1=t
      · apply mem_union_left
        apply mem_image.mpr
        have gr : (t:ℤ)-(x+L)-1 < p.2 := by
          by_contra! h
          have g := mul_le_mul_of_nonneg_left h hb.le
          rw [eq] at hu
          omega
        exact ⟨t-p.2,mem_Ioc.mpr ⟨by omega,by omega⟩,Prod.ext eq.symm (by dsimp [f]; omega)⟩
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨entry_iff.mpr ⟨by omega,hk,hk'⟩,?_⟩
        by_contra! h
        have g1 := mul_le_mul_of_nonneg_left (show (p.1:ℤ) ≤ (t:ℤ)-1 by omega) (show 0 ≤ a from le_trans (mul_nonneg (Int.natCast_nonneg L) hb.le) ha)
        have g2 := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ (t:ℤ)-x-2 by omega) hb.le
        linarith only [hu,hd,g1,g2,ha,hb]
    have we : weightOf early ≤ rowPrefix t x := by
      have c := tail_prefix (t-1) x (by omega)
      rw [show t-1+1=t by omega] at c
      change weightOf early + x = _ at c
      omega
    have wl : weightOf last = rowPrefix t (x+L) := by
      dsimp [last,weightOf,rowPrefix]
      rw [sum_image]
      · apply sum_congr rfl
        intro j hj
        change t.choose (t-j) = t.choose j
        exact Nat.choose_symm (by have := mem_Ioc.mp hj; omega)
      · intro j hj l hl eq
        have g := congrArg Prod.snd eq
        dsimp [f] at g
        have := mem_Ioc.mp hj; have := mem_Ioc.mp hl; omega
    have un : weightOf (last ∪ early) ≤ weightOf last + weightOf early := by
      have u : weightOf (last ∪ early) + weightOf (last ∩ early) = weightOf last + weightOf early := Finset.sum_union_inter
      omega
    have := wt_mono incl
    omega
  have one_short (t x : ℕ) (ht : 300 ≤ t)
      (hk : 6*t < 14*(x+6)+22) (hlt : x+7 < t) :
      rowPrefix t x + t.choose (x+7) + t < ∑ j ∈ range (x+6), t.choose j := by
    have a := ratio_down t (x+6) 5 7 (by omega) (by omega)
    have b := ratio_down t (x+5) 2 3 (by omega) (by omega)
    have c := ratio_down t (x+4) 2 3 (by omega) (by omega)
    have d := ratio_down t (x+3) 2 3 (by omega) (by omega)
    have e := ratio_down t (x+2) 2 3 (by omega) (by omega)
    have reserve := OMA.R_mse_4815847_R1_H2_R2.entry_lower t (x+1) (by omega) (by omega)
    have hx : (∑ j ∈ range (x+1), t.choose j) = 1 + rowPrefix t x := by
      have sets : range (x+1) = insert 0 (Ioc 0 x) := by ext i; simp
      rw [sets,sum_insert (by simp),Nat.choose_zero_right]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, hx]
    simp only [Nat.add_assoc,Nat.reduceAdd] at a b c d e ⊢
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  push_cast at lower upperSlope
  obtain ⟨k,large,hkt,lo,hi,gap,nextCut⟩ := balanced_locus t (by omega) a b d ha hb eq.symm
  have small : 18*k+10 < 8*t := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right (show (9:ℤ)*((t:ℤ)-2*k-1) ≤ t+1 by omega) hb.le
    linarith only [g,lo,hi,lower]
  rw [prefix_row_identity _ _ (by omega)] at gap
  have far : a*(t:ℤ)+b*((t:ℤ)-k-3) ≤ d := by
    by_contra! bad
    have cut : d < a*(t:ℤ)+b*((t:ℤ)-(k+2:ℕ)-1) := by push_cast; linarith only [bad]
    have m := penultimate_bound (k:=k+2) (show k+2+1<t by omega) a b d hb.le cut
    rw [prefix_step,prefix_step,prefix_step] at m
    have := small_prefix t k (by omega) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at m
    omega
  have big : 6*t < 14*k+29 := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right (show (t:ℤ)+1 ≤ 7*((t:ℤ)-2*k-4) by omega) hb.le
    linarith only [far,nextCut,upperSlope,g]
  have close : d < a*(t:ℤ)+b*((t:ℤ)-k-2) := by
    by_contra! bad
    have big' : 6*t < 14*k+22 := by
      by_contra! h
      have g := mul_le_mul_of_nonneg_right (show (t:ℤ)+1 ≤ 7*((t:ℤ)-2*k-3) by omega) hb.le
      linarith only [bad,nextCut,upperSlope,g]
    have seven : 7*b ≤ a := by
      have g := mul_le_mul_of_nonneg_right (show (63:ℤ) ≤ t+1 by omega) hb.le
      linarith only [g,lower]
    obtain ⟨x,hx⟩ : ∃ x, k=x+6 := ⟨k-6,by omega⟩
    subst k
    push_cast at bad
    have g := cap_strip t x 7 (by omega) (by omega) (by omega) a b d hb (by simpa using seven)
      (by push_cast; linarith only [bad])
    rw [show x+7=x+6+1 by omega,prefix_step] at g
    have := one_short t x (by omega) big' (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at g gap
    omega
  have small' : 18*k+19 < 8*t := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right (show (9:ℤ)*((t:ℤ)-2*k-2) ≤ t+1 by omega) hb.le
    linarith only [g,lo,close,lower]
  have lb : t.choose (k+1) + t.choose (k+2) + t ≤ ∑ j ∈ range k, t.choose j := by
    have g := penultimate_bound (k:=k+1) (show k+1+1<t by omega) a b d hb.le
      (by push_cast; linarith only [close])
    rw [prefix_step,prefix_step] at g
    simp only [Nat.add_assoc,Nat.reduceAdd] at g
    omega
  have ub : (∑ j ∈ range k, t.choose j) ≤
      t.choose (k+1) + t.choose (k+2) + t + rowPrefix t (k+2-(t+1)/9) := by
    let L := (t+1)/9
    have e : k+2-L+L=k+2 := by dsimp [L]; omega
    have cut : (L:ℤ)*b ≤ a := by
      have g := mul_le_mul_of_nonneg_right (show 9*(L:ℤ) ≤ t+1 by dsimp [L]; omega) hb.le
      linarith only [lower,g]
    have g := cap_strip t (k+2-L) L (by dsimp [L]; omega) (by omega) (by omega) a b d hb cut
      (by have v := congrArg (fun r : ℕ => (r:ℤ)) e; dsimp at v
          rw [v]; linarith only [far])
    rw [e,show k+2=k+1+1 by omega,prefix_step,prefix_step] at g
    simp only [Nat.add_assoc,Nat.reduceAdd] at g
    change _ ≤ _ + rowPrefix t (k+2-L)
    omega
  exact PascalComplete.excludes_band t k (by omega) big small' ⟨lb, ub⟩
