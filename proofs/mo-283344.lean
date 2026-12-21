import OMAStatements.S_mo_283344

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := by
  rintro ⟨h,_⟩
  obtain ⟨labels,_,_,_,rx,rz,nx,nz,dists,rev⟩ := FourPointRegression.strict
  exact (not_lt_of_ge rev.le) (h 4 1 0 1 _ _ _ _ _ labels rx rz nx nz dists)
