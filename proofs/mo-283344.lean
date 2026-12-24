import OMAStatements.S_mo_283344

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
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

namespace MO283344Finite
open MeasureTheory OMA.S_mo_283344.Statistical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
abbrev Obs := Observation 1
abbrev S (n : ℕ) := Fin n → Obs
def rowFor (w : Fin 4 → ℝ) (i : Fin 4) : Obs :=
  ((fun _ => w i, fun _ => FourPointRegression.z i),
    FourPointRegression.y i)

section
variable (w : Fin 4 → ℝ)

def lawFor (w : Fin 4 → ℝ) : Measure Obs := (4 : ℝ≥0∞)⁻¹ •
  (Measure.dirac (rowFor w 0) + Measure.dirac (rowFor w 1) +
   Measure.dirac (rowFor w 2) + Measure.dirac (rowFor w 3))

instance : IsProbabilityMeasure (lawFor w) := by
  constructor
  simp only [lawFor,Measure.smul_apply,smul_eq_mul,Measure.add_apply,Measure.dirac_apply_of_mem (Set.mem_univ _)]
  rw [show (1:ℝ≥0∞)+1+1+1 = 4 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

lemma atomic (f : Obs → ℝ) : Integrable f (lawFor w) := by
  unfold lawFor
  apply Integrable.smul_measure _ (by simp)
  repeat' first | apply Integrable.add_measure | exact integrable_dirac (by simp)

lemma avg (f : Obs → ℝ) :
    (∫ t, f t ∂(lawFor w)) = (f (rowFor w 0)+f (rowFor w 1)+f (rowFor w 2)+f (rowFor w 3))/4 := by
  unfold lawFor
  rw [integral_smul_measure]
  have h (i : Fin 4) : Integrable f (Measure.dirac (rowFor w i)) := integrable_dirac (by simp)
  rw [integral_add_measure (((h 0).add_measure (h 1)).add_measure (h 2)) (h 3),
    integral_add_measure ((h 0).add_measure (h 1)) (h 2), integral_add_measure (h 0) (h 1)]
  simp [smul_eq_mul]
  ring

instance prob (n : ℕ) : IsProbabilityMeasure (sampleLaw (lawFor w) n) := by
  unfold sampleLaw
  infer_instance

def split (n : ℕ) : S (n+1) ≃ᵐ Obs × S n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Obs) (Fin.last n)

lemma mp (n : ℕ) : MeasurePreserving (split n) (sampleLaw (lawFor w) (n+1))
    ((lawFor w).prod (sampleLaw (lawFor w) n)) :=
  measurePreserving_piFinSuccAbove (α := fun _ => Obs) (fun _ => (lawFor w)) (Fin.last n)

lemma parts (n : ℕ) (s : S (n+1)) : split n s = (s (Fin.last n),trainingPart s) := by
  simp [split,Fin.insertNthEquiv]
  rfl

lemma allInt (n : ℕ) (f : S n → ℝ) (hf : Measurable f) :
    Integrable f (sampleLaw (lawFor w) n) := by
  induction n with
  | zero =>
    have e : f = fun _ => f default := funext fun s => congrArg f (Subsingleton.elim _ _)
    rw [e]
    exact integrable_const _
  | succ n ih =>
    apply ((mp w n).symm (split n) |>.integrable_comp hf.aestronglyMeasurable).mp
    have hm := hf.comp (split n).symm.measurable
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    exact ⟨Filter.Eventually.of_forall fun t => ih _ (hm.comp measurable_prodMk_left),atomic w _⟩

lemma peel (n : ℕ) (f : Obs × S n → ℝ) (hf : Measurable f) :
    (∫ s, f (s (Fin.last n),trainingPart s) ∂sampleLaw (lawFor w) (n+1)) =
    ∫ s, (∫ t, f (t,s) ∂(lawFor w)) ∂sampleLaw (lawFor w) n := by
  simp_rw [← parts]
  rw [(mp w n).integral_comp' f]
  exact integral_prod_symm f ((integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun t => allInt w n _ (hf.comp measurable_prodMk_left),atomic w _⟩)

def A (X : Obs → Fin 1 → ℝ) {n : ℕ} (s : S n) := ∑ i, X (s i) 0 * response (s i)
def G (X : Obs → Fin 1 → ℝ) {n : ℕ} (s : S n) := ∑ i, X (s i) 0 ^ 2
def beta (X : Obs → Fin 1 → ℝ) (n : ℕ) (s : S n) : Feature 1 := fun _ => A X s / G X s
def coordsFor (w : Fin 4 → ℝ) (X : Obs → Fin 1 → ℝ) := ofRows (fun i => X (rowFor w i) 0)

lemma train (X : Obs → Fin 1 → ℝ) (hx : Measurable X) (f : Pay)
    (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (n : ℕ) (a g : ℝ) :
    (∫ s : S n, f (a+A X s) (g+G X s) ∂sampleLaw (lawFor w) n) =
      E (coordsFor w X) f n a g := by
  induction n generalizing a g with
  | zero => simp [A,G,E,integral_unique]
  | succ n ih =>
    let F : Obs × S n → ℝ := fun p =>
      f (a + X p.1 0 * response p.1 + A X p.2) (g + X p.1 0 ^ 2 + G X p.2)
    have hm : Measurable F := by
      apply hf.comp (f := fun p : Obs × S n =>
        (a + X p.1 0 * response p.1 + A X p.2,g + X p.1 0 ^ 2 + G X p.2))
      unfold A G response
      fun_prop
    have he (s : S (n+1)) : f (a+A X s) (g+G X s) = F (split n s) := by
      rw [parts]
      simp only [F,A,G,Fin.sum_univ_castSucc,trainingPart]
      congr 1 <;> ring
    simp_rw [he]
    rw [(mp w n).integral_comp' F, integral_prod F
      ((integrable_prod_iff hm.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun t => allInt w n _ (hm.comp measurable_prodMk_left),atomic w _⟩),avg w]
    simp only [F,ih,E,coordsFor,ofRows]
    have y0 : response (rowFor w 0) = 0 := by rfl
    have y1 : response (rowFor w 1) = 0 := by rfl
    have y2 : response (rowFor w 2) = 1 := by rfl
    have y3 : response (rowFor w 3) = 1 := by rfl
    simp only [y0,y1,y2,y3,mul_zero,add_zero,mul_one]

lemma moment (X : Obs → Fin 1 → ℝ) (hx : Measurable X) (n k : ℕ) :
    (∫ s, (testResidual X (beta X n) s)^k ∂sampleLaw (lawFor w) (n+1)) =
    E (coordsFor w X) (fun a g => test (coordsFor w X) k (a/g)) n 0 0 := by
  let F : Obs × S n → ℝ := fun p =>
    (X p.1 0 * (A X p.2 / G X p.2) - response p.1)^k
  have hm : Measurable F := by
    unfold F A G response
    fun_prop
  have e (s : S (n+1)) : testResidual X (beta X n) s ^ k =
      F (s (Fin.last n),trainingPart s) := by
    simp [testResidual,F,beta]
  simp_rw [e]
  rw [peel w n F hm, ← train w X hx _ (by unfold test; fun_prop) n 0 0]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  rw [avg w]
  have y0 : response (rowFor w 0) = 0 := by rfl
  have y1 : response (rowFor w 1) = 0 := by rfl
  have y2 : response (rowFor w 2) = 1 := by rfl
  have y3 : response (rowFor w 3) = 1 := by rfl
  simp only [F,test,coordsFor,ofRows,y0,y1,y2,y3,zero_add,sub_zero,mul_comm]

lemma centered {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (h : Integrable f μ) (h2 : Integrable (fun t => f t ^ 2) μ) :
    centralVariance μ f = (∫ t, f t ^ 2 ∂μ) - (∫ t, f t ∂μ)^2 := by
  let m := ∫ t, f t ∂μ
  have eq (t : Ω) : (f t - m)^2 = f t ^ 2 - (2*m)*f t + m^2 := by ring
  change (∫ t, (f t - m)^2 ∂μ) = _
  simp_rw [eq]
  have hi : Integrable (fun t => f t ^ 2 - (2*m)*f t) μ := h2.sub (h.const_mul (2*m))
  rw [integral_add hi (integrable_const (m^2)),
      integral_sub h2 (h.const_mul (2*m)), integral_const_mul, integral_const]
  simp [m]
  ring

theorem bridgeFor (X : Obs → Fin 1 → ℝ) (hx : Measurable X) (n : ℕ) :
    testVariance (lawFor w) X (beta X n) = variance (coordsFor w X) n := by
  have hm : Measurable (testResidual X (beta X n)) := by
    unfold testResidual beta A G response trainingPart
    fun_prop
  have h := moment w X hx n 1
  simp only [pow_one] at h
  unfold testVariance variance
  rw [centered _ _ (allInt w _ _ hm) (allInt w _ _ (hm.pow_const 2)), moment w X hx n 2,h]


end

abbrev law := lawFor FourPointRegression.x
abbrev row := rowFor FourPointRegression.x
abbrev coords := coordsFor FourPointRegression.x

theorem bridge (X : Obs → Fin 1 → ℝ) (hx : Measurable X) (n : ℕ) :
    testVariance law X (beta X n) = variance (coords X) n :=
  bridgeFor FourPointRegression.x X hx n

theorem both (n : ℕ) :
    testVariance law oldFeature (beta oldFeature n) = variance x n ∧
    testVariance law newFeature (beta newFeature n) = variance z n := by
  rw [bridge oldFeature (by unfold oldFeature; fun_prop),
      bridge newFeature (by unfold newFeature; fun_prop)]
  exact ⟨congrArg (fun w => variance w n) sameData.1.symm,
    congrArg (fun w => variance w n) sameData.2.1.symm⟩

theorem reversal_measure (n : ℕ) (hn : n = 1 ∨ 40000 ≤ n) :
    testVariance law oldFeature (beta oldFeature n) <
    testVariance law newFeature (beta newFeature n) := by
  rw [(both n).1,(both n).2]
  rcases hn with rfl | h
  · exact one.2.2
  · exact large n h

/-- The stronger common-label premise in the repository fails for these rows. -/
theorem no_shared : ¬ SharedLabels law := by
  rintro ⟨l,h⟩
  unfold law lawFor at h
  rw [Measure.ae_ennreal_smul_measure_iff (by simp)] at h
  simp only [ae_add_measure_iff,ae_dirac_eq,Filter.eventually_pure] at h
  have a : (0 : ℝ) = l (fun _ => 1) := h.1.1.2.1
  have b : (1 : ℝ) = l (fun _ => 1) := h.1.2.2
  exact zero_ne_one (a.trans b.symm)
end
end MO283344Finite


namespace MO283344Finite
open MeasureTheory Filter OMA.S_mo_283344.Statistical
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- The two classes lie on opposite sides of zero in both designs. -/
def u : Design := ⟨-3,-1,1,3⟩

lemma gu : Good u (1/5) := by norm_num [Good,u]

/-- Mean-square consistency from the finite bound, then convergence of the bias. -/
lemma consistency (w : Design) (b : ℝ) (h : Good w b) :
    Tendsto (fun n : ℕ => E w (D b) n 0 0) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => E w (Q b) n 0 0) atTop (𝓝 0) := by
  have hq : Tendsto (fun n : ℕ => E w (Q b) n 0 0) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 4 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [eventually_ge_atTop 40000] with n hn
      exact (sq_nonneg _).trans (moments w b h n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have t := bound w b h n hn' n 0 0 (by simp)
      apply (le_div_iff₀ hn').mpr
      apply le_of_mul_le_mul_left _ hn'
      linarith
  refine ⟨?_,hq⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop 40000, hq.eventually (gt_mem_nhds (pow_pos hε 2))]
    with n hn he
  rw [Real.dist_eq,sub_zero,abs_lt]
  change E w (Q b) n 0 0 < ε^2 at he
  have t := (moments w b h n hn).1.trans_lt he
  constructor <;> nlinarith

lemma variance_limit (w : Design) (b : ℝ) (h : Good w b) (a c d e : ℝ)
    (h1 : ∀ t, test w 1 t = a + c*(t-b))
    (h2 : ∀ t, test w 2 t = d + e*(t-b)^2) :
    Tendsto (fun n : ℕ => variance w (n+1)) atTop (𝓝 (d-a^2)) := by
  obtain ⟨hd,hq⟩ := consistency w b h
  have eq (n : ℕ) : variance w n =
      d + e * E w (Q b) n 0 0 - (a + c * E w (D b) n 0 0)^2 := by
    unfold variance
    rw [lift_eq w (fun r g => test w 2 (r/g)) (D b) (Q b) d 0 e
          (by intro r g; simp [Q,D,h2]) n 0 0,
        lift_eq w (fun r g => test w 1 (r/g)) (D b) (Q b) a c 0
          (by intro r g; simp [D,h1]) n 0 0]
    ring
  simp_rw [eq]
  have ht := ((tendsto_const_nhds (x := d)).add (hq.const_mul e)).sub
    (((tendsto_const_nhds (x := a)).add (hd.const_mul c)).pow 2)
  simpa [Function.comp_def] using ht.comp (tendsto_add_atTop_nat 1)



def leftRows := FourPointRegression.rows (-3) (-1) 1 3
abbrev joint := lawFor leftRows
abbrev point := rowFor leftRows

lemma support (P : Obs → Prop) :
    (∀ᵐ t ∂joint, P t) ↔ ((P (point 0) ∧ P (point 1)) ∧ P (point 2)) ∧ P (point 3) := by
  unfold joint lawFor
  rw [Measure.ae_ennreal_smul_measure_iff (by simp)]
  simp only [ae_add_measure_iff,ae_dirac_eq,Filter.eventually_pure,point]

lemma class0 (f : Obs → ℝ) :
    (∫ t in {t | response t = 0}, f t ∂joint) = (f (point 0)+f (point 1))/4 := by
  classical
  have h : joint.restrict {t | response t = 0} = (4 : ℝ≥0∞)⁻¹ •
      (Measure.dirac (point 0) + Measure.dirac (point 1)) := by
    norm_num [joint,lawFor,Measure.restrict_smul,Measure.restrict_add,restrict_dirac,
      point,rowFor,response,FourPointRegression.y,FourPointRegression.rows,Fin.val_ofNat]
  rw [h,integral_smul_measure,integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [smul_eq_mul]
  ring

lemma class1 (f : Obs → ℝ) :
    (∫ t in {t | response t = 1}, f t ∂joint) = (f (point 2)+f (point 3))/4 := by
  classical
  have h : joint.restrict {t | response t = 1} = (4 : ℝ≥0∞)⁻¹ •
      (Measure.dirac (point 2) + Measure.dirac (point 3)) := by
    norm_num [joint,lawFor,Measure.restrict_smul,Measure.restrict_add,restrict_dirac,
      point,rowFor,response,FourPointRegression.y,FourPointRegression.rows,Fin.val_ofNat]
  rw [h,integral_smul_measure,integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [smul_eq_mul]
  ring

lemma probs : classProbability joint 0 = 1/2 ∧ classProbability joint 1 = 1/2 := by
  constructor
  · simpa [classProbability,show ((1:ℝ)+1)/4 = 1/2 by norm_num] using class0 (fun _ => 1)
  · simpa [classProbability,show ((1:ℝ)+1)/4 = 1/2 by norm_num] using class1 (fun _ => 1)

lemma conditions : LawConditions joint := by
  refine ⟨(support _).mpr ?_,⟨fun v => if v 0 > 0 then 1 else 0,(support _).mpr ?_⟩,
    by rw [probs.1]; norm_num,by rw [probs.2]; norm_num,?_,?_⟩
  · norm_num [point,rowFor,response,FourPointRegression.y,FourPointRegression.rows,Fin.val_ofNat]
  · norm_num [point,rowFor,response,oldFeature,newFeature,leftRows,FourPointRegression.z,
      FourPointRegression.y,FourPointRegression.rows,Fin.val_ofNat]
  · intro j
    apply (memLp_two_iff_integrable_sq (by unfold oldFeature; fun_prop)).mpr
    exact atomic _ _
  · intro j
    apply (memLp_two_iff_integrable_sq (by unfold newFeature; fun_prop)).mpr
    exact atomic _ _

lemma comparison : ClassComparison joint := by
  constructor
  · unfold meanSeparation
    apply Real.sqrt_lt_sqrt (by positivity)
    norm_num [Fin.sum_univ_one,classMean,probs.1,probs.2,class0,class1,
      point,rowFor,oldFeature,newFeature,leftRows,FourPointRegression.z,
      FourPointRegression.rows,Fin.val_ofNat]
  · intro c
    funext j k
    fin_cases c <;>
      norm_num [classCovariance,classMean,probs.1,probs.2,class0,class1,
        point,rowFor,oldFeature,newFeature,leftRows,FourPointRegression.z,
        FourPointRegression.rows,Fin.val_ofNat]



lemma valid (w : Fin 4 → ℝ) (X : Obs → Fin 1 → ℝ) (hx : Measurable X)
    (hnz : ∀ᵐ t ∂lawFor w, X t 0 ≠ 0) (n : ℕ) :
    AdmissibleEstimator (lawFor w) X (beta X (n+1)) := by
  refine ⟨?_,?_,?_⟩
  · unfold beta A G response
    fun_prop
  · have hs : ∀ᵐ s ∂sampleLaw (lawFor w) (n+1), ∀ i, X (s i) 0 ≠ 0 := by
      apply eventually_all.mpr
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n+1) => lawFor w)
        (i := i)).eventually hnz
    refine hs.mono ?_
    intro s h
    have hg : 0 < G X s :=
      Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (h i)) Finset.univ_nonempty
    constructor
    · intro b d e
      have t := congrFun e 0
      simp only [OMA.S_mo_283344.Finite.fit,design,Fin.sum_univ_one] at t
      funext j
      rw [show j = 0 by exact Subsingleton.elim _ _]
      exact mul_left_cancel₀ (h 0) t
    · intro j
      rw [show j = 0 by exact Subsingleton.elim _ _]
      simp only [OMA.S_mo_283344.Finite.fit,design,responses,beta,Fin.sum_univ_one]
      calc
        _ = G X s * (A X s / G X s) - A X s := by
          unfold G A
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by field_simp; ring
  · have hm : Measurable (testResidual X (beta X (n+1))) := by
      unfold testResidual beta A G response trainingPart
      fun_prop
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (allInt w _ _ (hm.pow_const 2))

lemma valid_pair (n : ℕ) :
    AdmissibleEstimator joint oldFeature (beta oldFeature (n+1)) ∧
    AdmissibleEstimator joint newFeature (beta newFeature (n+1)) := by
  constructor
  · refine valid leftRows oldFeature (by unfold oldFeature; fun_prop) ?_ n
    rw [support]
    norm_num [point,rowFor,oldFeature,leftRows,FourPointRegression.rows,Fin.val_ofNat]
  · refine valid leftRows newFeature (by unfold newFeature; fun_prop) ?_ n
    rw [support]
    norm_num [point,rowFor,newFeature,FourPointRegression.z,FourPointRegression.rows,Fin.val_ofNat]

lemma joint_old (n : ℕ) :
    testVariance joint oldFeature (beta oldFeature n) = variance u n := by
  rw [bridgeFor leftRows oldFeature (by unfold oldFeature; fun_prop)]
  rfl

lemma joint_new (n : ℕ) :
    testVariance joint newFeature (beta newFeature n) = variance z n := by
  rw [bridgeFor leftRows newFeature (by unfold newFeature; fun_prop)]
  rfl

theorem exact_one :
    testVariance joint oldFeature (beta oldFeature 1) = 35/36 ∧
    testVariance joint newFeature (beta newFeature 1) = 155/36 := by
  rw [joint_old,joint_new]
  exact ⟨by norm_num [variance,E,test,u],one.2.1⟩

/-- Part (b). The sample consists of one training observation and a fresh test draw. -/
theorem not_statistical : ¬ statisticalConjecture := by
  intro h
  have bad := h 1 1 joint (beta oldFeature 1) (beta newFeature 1) (by decide)
    conditions comparison (valid_pair 0).1 (valid_pair 0).2
  rw [exact_one.1,exact_one.2] at bad
  norm_num at bad

theorem limits :
    Tendsto (fun n : ℕ => testVariance joint oldFeature (beta oldFeature (n+1)))
      atTop (𝓝 (1/20)) ∧
    Tendsto (fun n : ℕ => testVariance joint newFeature (beta newFeature (n+1)))
      atTop (𝓝 (173/1764)) := by
  simp_rw [joint_old,joint_new]
  constructor
  · rw [show (1:ℝ)/20 = 3/10 - (-1/2)^2 by norm_num]
    exact variance_limit u (1/5) gu (-1/2) 0 (3/10) 5
      (by intro t; simp only [test,u]; ring) (by intro t; simp only [test,u]; ring)
  · rw [show (173:ℝ)/1764 = 19/42 - (-25/42)^2 by norm_num]
    exact variance_limit z (1/21) gz (-25/42) (-2) (19/42) 21
      (by intro t; simp only [test,z]; ring) (by intro t; simp only [test,z]; ring)

/-- Part (c). Both finite-real limits exist, with strict reversal. -/
theorem not_asymptotic : ¬ asymptoticConjecture := by
  intro h
  have bad := h 1 joint (fun n => beta oldFeature (n+1)) (fun n => beta newFeature (n+1))
    conditions comparison (Eventually.of_forall valid_pair) _ _ limits.1 limits.2
  norm_num at bad

end
end MO283344Finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := by
  rintro ⟨h,_⟩
  obtain ⟨labels,_,_,_,rx,rz,nx,nz,dists,rev⟩ := FourPointRegression.strict
  exact (not_lt_of_ge rev.le) (h 4 1 0 1 _ _ _ _ _ labels rx rz nx nz dists)
