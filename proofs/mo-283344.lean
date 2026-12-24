import OMAStatements.S_mo_283344

import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
## A strict four-point reversal in through-origin regression (MO 283344)
Source: https://mathoverflow.net/questions/283344 and issue #167666.
All distances and norms in the finite comparison are squared, which preserves
their order. The centred variance uses the uniform distribution on the rows.
-/
namespace FourPointRegression
noncomputable section

abbrev Row := Fin 4
def rows (a b c d : ℝ) (i : Row) : ℝ :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

def y := rows 0 0 1 1
def x := rows (-1) 1 3 5
def z := rows (-7) (-5) 1 3

def total (f : Row → ℝ) : ℝ := f 0 + f 1 + f 2 + f 3
def gram (w : Row → ℝ) := total fun i => w i ^ 2
def slope (w : Row → ℝ) := (total fun i => w i * y i) / gram w
def err (w : Row → ℝ) (i : Row) := slope w * w i - y i
def rss (w : Row → ℝ) := total fun i => err w i ^ 2
def variance (w : Row → ℝ) :=
  (total fun i => (err w i - total (err w) / 4)^2) / 4

theorem distances : ∀ i j : Row,
    (i ≠ j → x i ≠ x j ∧ z i ≠ z j) ∧
    (y i = y j → (x i - x j)^2 = (z i - z j)^2) ∧
    (y i ≠ y j → (x i - x j)^2 < (z i - z j)^2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [x,y,z,rows,Fin.val_ofNat]

theorem fitted :
    gram x = 36 ∧ gram z = 84 ∧ slope x = 2/9 ∧ slope z = 1/21 := by
  norm_num [slope,gram,total,x,y,z,rows,Fin.val_ofNat]

theorem reversal :
    rss x = 2/9 ∧ rss z = 38/21 ∧ rss x < rss z ∧
    variance x = 17/324 ∧ variance z = 173/1764 ∧ variance x < variance z := by
  obtain ⟨_,_,a,b⟩ := fitted
  simp only [variance,rss,err,total,a,b]
  norm_num [x,y,z,rows,Fin.val_ofNat]

end

open OMA.S_mo_283344.Finite

noncomputable def design (w : Row → ℝ) (i : Row) (_ : Fin 1) : ℝ := w i

lemma rank {w : Row → ℝ} (h : w 0 ≠ 0) : FullColumnRank (design w) := by
  intro b d eq
  have t := congrFun eq 0
  simp [fit,design] at t
  funext j
  have r : j = 0 := Subsingleton.elim _ _
  rw [r]
  exact t.resolve_right h

lemma norms (w : Row → ℝ) :
    residualNorm (design w) y (fun _ => slope w) = Real.sqrt (rss w) := by
  simp [residualNorm,design,fit,Fin.sum_univ_four,rss,total,err,mul_comm]

theorem strict : StrictExample (design x) (design z) y (fun _ => slope x) (fun _ => slope z) := by
  obtain ⟨_,_,a,b⟩ := fitted
  refine ⟨?_,?_,?_,?_,rank ?_,rank ?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [y,rows,Fin.val_ofNat]
  · exact ⟨0, 1, 2, 3, by decide, by decide, by norm_num [y,rows,Fin.val_ofNat]⟩
  · intro i j eq
    exact Classical.byContradiction fun ne => ((distances i j).1 ne).1 (congrFun eq 0)
  · intro i j eq
    exact Classical.byContradiction fun ne => ((distances i j).1 ne).2 (congrFun eq 0)
  · norm_num [x,rows]
  · norm_num [z,rows]
  · intro j
    rw [a]
    norm_num [fit,design,Fin.sum_univ_four,x,y,rows,Fin.val_ofNat, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
  · intro j
    rw [b]
    norm_num [fit,design,Fin.sum_univ_four,z,y,rows,Fin.val_ofNat, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
  · intro i j k eq ne
    simp only [pointDistance,design,Fin.sum_univ_one]
    exact ⟨congrArg Real.sqrt ((distances i j).2.1 eq),
      Real.sqrt_lt_sqrt (sq_nonneg _) ((distances i k).2.2 (fun e => ne (eq.symm.trans e)))⟩
  · rw [norms,norms]
    exact Real.sqrt_lt_sqrt (by rw [reversal.1]; norm_num) reversal.2.2.1

end FourPointRegression

/- MO 283344, issue 167666. Uniform iid sampling with replacement.
State a = sum X Y, g = sum X². Each recursive step integrates one
independent training row. The terminal function integrates the fresh test row.
The second moment argument gives a quantitative finite-sample LLN. -/
namespace MO283344Finite
noncomputable section
set_option maxHeartbeats 2000000

structure Design where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ

def ofRows (w : FourPointRegression.Row → ℝ) : Design := ⟨w 0,w 1,w 2,w 3⟩
def x : Design := ⟨-1,1,3,5⟩
def z : Design := ⟨-7,-5,1,3⟩

theorem sameData : x = ofRows FourPointRegression.x ∧ z = ofRows FourPointRegression.z ∧
    ofRows FourPointRegression.y = ⟨0,0,1,1⟩ := by
  norm_num [ofRows,FourPointRegression.x,FourPointRegression.z,FourPointRegression.y,
    FourPointRegression.rows,x,z,Fin.val_ofNat]

abbrev Pay := ℝ → ℝ → ℝ
def E (w : Design) (f : Pay) : ℕ → Pay
  | 0 => f
  | n+1 => fun a g =>
    (E w f n a (g+w.p^2) + E w f n a (g+w.q^2) +
     E w f n (a+w.r) (g+w.r^2) + E w f n (a+w.s) (g+w.s^2))/4

def test (w : Design) (k : ℕ) (b : ℝ) :=
  ((b*w.p)^k + (b*w.q)^k + (b*w.r-1)^k + (b*w.s-1)^k)/4

def variance (w : Design) (n : ℕ) :=
  E w (fun a g => test w 2 (a/g)) n 0 0 -
  (E w (fun a g => test w 1 (a/g)) n 0 0)^2

theorem one : variance x 1 = 227/900 ∧ variance z 1 = 155/36 ∧
    variance x 1 < variance z 1 := by
  norm_num [variance,E,test,x,z]

def Good (w : Design) (b : ℝ) : Prop :=
  1 ≤ w.p^2 ∧ 1 ≤ w.q^2 ∧ 1 ≤ w.r^2 ∧ 1 ≤ w.s^2 ∧
  -b*w.p^2 - b*w.q^2 + (w.r-b*w.r^2) + (w.s-b*w.s^2) = 0 ∧
  ((-b*w.p^2)^2 + (-b*w.q^2)^2 + (w.r-b*w.r^2)^2 + (w.s-b*w.s^2)^2)/4 ≤ 4

theorem gx : Good x (2/9) := by norm_num [Good,x]
theorem gz : Good z (1/21) := by norm_num [Good,z]

def D (b : ℝ) : Pay := fun a g => a/g-b
def Q (b : ℝ) : Pay := fun a g => (D b a g)^2

theorem bound (w : Design) (b : ℝ) (h : Good w b) (N : ℝ) (hp : 0 < N)
    (n : ℕ) (a g : ℝ) (hg : N ≤ g+n) :
    N^2 * E w (Q b) n a g ≤ (a-b*g)^2 + 4*n := by
  obtain ⟨p,q,r,s,u,v⟩ := h
  induction n generalizing a g with
  | zero =>
    simp only [E,Q,D,Nat.cast_zero,mul_zero,add_zero] at *
    have pos : 0 < g := lt_of_lt_of_le hp hg
    calc
      _ ≤ g^2 * (a/g-b)^2 := mul_le_mul_of_nonneg_right
        (by nlinarith) (sq_nonneg _)
      _ = _ := by field_simp
  | succ n ih =>
    rw [E,Nat.cast_succ]
    rw [Nat.cast_succ] at hg
    have t := congrArg (fun y : ℝ => (a-b*g)*y) u
    linarith only [t,v,ih a (g+w.p^2) (by linarith),
      ih a (g+w.q^2) (by linarith),ih (a+w.r) (g+w.r^2) (by linarith),
      ih (a+w.s) (g+w.s^2) (by linarith)]

theorem lift_le (w : Design) (f d q : Pay) (A B C : ℝ)
    (h : ∀ a g, f a g ≤ A + B*d a g + C*q a g)
    (n : ℕ) (a g : ℝ) :
    E w f n a g ≤ A + B*E w d n a g + C*E w q n a g := by
  induction n generalizing a g with
  | zero => exact h a g
  | succ n ih =>
    simp only [E]
    linarith only [ih a (g+w.p^2),ih a (g+w.q^2),
      ih (a+w.r) (g+w.r^2),ih (a+w.s) (g+w.s^2)]

theorem lift_eq (w : Design) (f d q : Pay) (A B C : ℝ)
    (h : ∀ a g, f a g = A + B*d a g + C*q a g)
    (n : ℕ) (a g : ℝ) :
    E w f n a g = A + B*E w d n a g + C*E w q n a g := by
  induction n generalizing a g with
  | zero => exact h a g
  | succ n ih =>
    simp only [E]
    rw [ih,ih,ih,ih]
    ring

theorem moments (w : Design) (b : ℝ) (h : Good w b)
    (n : ℕ) (hn : 40000 ≤ n) :
    (E w (D b) n 0 0)^2 ≤ E w (Q b) n 0 0 ∧
    E w (Q b) n 0 0 ≤ 1/10000 := by
  constructor
  · let m := E w (D b) n 0 0
    have t := lift_le w (D b) (D b) (Q b) (m^2) (1-2*m) 1
      (by intro a g; unfold Q; nlinarith [sq_nonneg (D b a g - m)]) n 0 0
    unfold m at t
    linarith
  · have hn' : (40000 : ℝ) ≤ n := by exact_mod_cast hn
    have t := bound w b h n (by linarith) n 0 0 (by simp)
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^2 by positivity)
    linarith [mul_nonneg (sub_nonneg.mpr hn') (show (0 : ℝ) ≤ n by positivity)]

theorem large (n : ℕ) (hn : 40000 ≤ n) : variance x n < variance z n := by
  have hx := moments x _ gx n hn
  have hz := moments z _ gz n hn
  have mx : (E x (D (2/9)) n 0 0) ≤ 1/100 := by
    nlinarith [hx.1,hx.2]
  have mz : (E z (D (1/21)) n 0 0) ≤ 1/100 := by
    nlinarith [hz.1,hz.2]
  unfold variance
  rw [lift_eq x (fun a g => test x 2 (a/g)) (D (2/9)) (Q (2/9)) (1/18) 0 9
        (by intro a g; simp only [test,x,Q,D]; ring) n 0 0,
      lift_eq x (fun a g => test x 1 (a/g)) (D (2/9)) (Q (2/9)) (-1/18) 2 0
        (by intro a g; simp only [test,x,Q,D]; ring) n 0 0,
      lift_eq z (fun a g => test z 2 (a/g)) (D (1/21)) (Q (1/21)) (19/42) 0 21
        (by intro a g; simp only [test,z,Q,D]; ring) n 0 0,
      lift_eq z (fun a g => test z 1 (a/g)) (D (1/21)) (Q (1/21)) (-25/42) (-2) 0
        (by intro a g; simp only [test,z,Q,D]; ring) n 0 0]
  linarith only [mx,mz,hx.2,hz.1,sq_nonneg (E x (D (2/9)) n 0 0),
    sq_nonneg (E z (D (1/21)) n 0 0)]

end
end MO283344Finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := by
  rintro ⟨h,_⟩
  obtain ⟨labels,_,_,_,rx,rz,nx,nz,dists,rev⟩ := FourPointRegression.strict
  exact (not_lt_of_ge rev.le) (h 4 1 0 1 _ _ _ _ _ labels rx rz nx nz dists)
