import OMAReductions.R_mo_497012_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H2

private abbrev L := LaurentPolynomial ℤ

open LaurentPolynomial (T)

private noncomputable def sign {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (y : M.Group) : L :=
  (-1 : L) ^ M.toCoxeterSystem.length y

private theorem inv_sign {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (y : M.Group) :
    LaurentPolynomial.invert (sign M y) = sign M y := by simp [sign]

private theorem sign_right {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (y : M.Group)
    (s : Fin (r + 1)) : sign M (y * M.simple s) = -sign M y := by
  change (-1 : L) ^ M.toCoxeterSystem.length (y * M.toCoxeterSystem.simple s) =
    -((-1 : L) ^ M.toCoxeterSystem.length y)
  rcases M.toCoxeterSystem.length_mul_simple y s with h | h
  · rw [h, pow_succ, mul_neg_one]
  · rw [← h, pow_succ, mul_neg_one, neg_neg]

private noncomputable def psi {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) :
    (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p => Finsupp.single y (sign M y * LaurentPolynomial.invert p)
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [mul_add]

private theorem psi_single {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (y : M.Group) (p : L) :
    psi M (Finsupp.single y p) = Finsupp.single y (sign M y * LaurentPolynomial.invert p) := by
  classical
  simp [psi, Finsupp.sum_single_index]

private theorem psi_smul {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (p : L)
    (c : M.Group →₀ L) : psi M (p • c) = LaurentPolynomial.invert p • psi M c := by
  change (p • c).sum (fun y a => Finsupp.single y (sign M y * LaurentPolynomial.invert a)) =
    LaurentPolynomial.invert p • c.sum
      (fun y a => Finsupp.single y (sign M y * LaurentPolynomial.invert a))
  rw [Finsupp.sum_smul_index (fun y => by simp)]
  simp only [Finsupp.sum, Finset.smul_sum, map_mul, Finsupp.smul_single, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ring

open Classical in
private noncomputable def stepBasis {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (spherical : Bool) (s : Fin (r + 1)) (y : M.Group) : M.Group →₀ L :=
  let z := y * M.simple s
  if IsDominant M z then
    if M.toCoxeterSystem.length y < M.toCoxeterSystem.length z then
      Finsupp.single z 1 + Finsupp.single y (T 1) - Finsupp.single y (T (-1))
    else Finsupp.single z 1
  else Finsupp.single y (if spherical then T 1 else -T (-1))

private noncomputable def step {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (spherical : Bool) (s : Fin (r + 1)) : (M.Group →₀ L) →ₗ[L] (M.Group →₀ L) :=
  Finsupp.linearCombination L (stepBasis M spherical s)

private theorem psi_stepBasis {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (s : Fin (r + 1)) (y : M.Group) :
    psi M (stepBasis M true s y) = -(sign M y • stepBasis M false s y) := by
  classical
  by_cases h : IsDominant M (y * M.simple s)
  · by_cases hl : M.toCoxeterSystem.length y < M.toCoxeterSystem.length (y * M.simple s)
    · simp only [stepBasis, h, hl, if_true, map_add, map_sub, psi_single,
        map_one, mul_one, LaurentPolynomial.invert_T, neg_neg, sign_right,
        smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul]
      simp only [Finsupp.single_neg]
      abel
    · simp [stepBasis, h, hl, psi_single, sign_right]
  · simp [stepBasis, h, psi_single, Finsupp.smul_single, smul_eq_mul]

private theorem psi_step {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (s : Fin (r + 1)) (c : M.Group →₀ L) :
    psi M (step M true s c) = -step M false s (psi M c) := by
  classical
  rw [step, Finsupp.linearCombination_apply, map_finsuppSum]
  change (c.sum fun y p => psi M (p • stepBasis M true s y)) =
    -step M false s (c.sum fun y p => Finsupp.single y (sign M y * LaurentPolynomial.invert p))
  rw [map_finsuppSum]
  simp only [Finsupp.sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  change psi M (c y • stepBasis M true s y) =
    -step M false s (Finsupp.single y (sign M y * LaurentPolynomial.invert (c y)))
  rw [psi_smul, psi_stepBasis, smul_neg, step, Finsupp.linearCombination_single, smul_smul]
  congr 2
  exact mul_comm _ _

open Classical in
private noncomputable def stepTerms {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (spherical : Bool) (s : Fin (r + 1)) (c : M.Group →₀ L) : M.Group →₀ L :=
  c.sum fun y p =>
    let z := y * M.simple s
    let inc := decide (M.toCoxeterSystem.length y < M.toCoxeterSystem.length z)
    let terms := if spherical ∧ ¬ IsDominant M z then [(y, 1, 1)]
      else inverseSimpleTerms y z (decide (IsDominant M z)) inc
    terms.foldl (fun acc (j, e, a) =>
      acc + Finsupp.single j (p * LaurentPolynomial.C a * T e)) 0

private theorem step_eq {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (b : Bool) (s : Fin (r + 1)) (c : M.Group →₀ L) :
    stepTerms M b s c = step M b s c := by
  classical
  rw [stepTerms, step, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hd : IsDominant M (y * M.simple s)
  · by_cases hl : M.toCoxeterSystem.length y < M.toCoxeterSystem.length (y * M.simple s)
    · simp [hd, hl, inverseSimpleTerms, stepBasis, smul_add, Finsupp.smul_single,
        smul_eq_mul, sub_eq_add_neg, Finsupp.single_neg]
      simp only [← Finsupp.single_neg, ← Finsupp.single_mul, mul_one, mul_neg_one, neg_mul]
    · simp [hd, hl, inverseSimpleTerms, stepBasis, Finsupp.smul_single, smul_eq_mul]
      simp only [← Finsupp.single_mul, mul_one]
  · cases b <;> simp [hd, inverseSimpleTerms, stepBasis, Finsupp.smul_single, smul_eq_mul] <;>
      simp only [← Finsupp.single_neg, ← Finsupp.single_mul, mul_one, mul_neg_one, neg_mul]

private noncomputable def foldStep {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (b : Bool) (w : List (Fin (r + 1))) (c : M.Group →₀ L) : M.Group →₀ L :=
  w.foldl (fun v s => step M b s v) c

private theorem fold_smul {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (b : Bool) (w : List (Fin (r + 1))) (p : L) (c : M.Group →₀ L) :
    foldStep M b w (p • c) = p • foldStep M b w c := by
  induction w generalizing c with
  | nil => rfl
  | cons s w ih =>
    simp only [foldStep, List.foldl_cons, LinearMap.map_smul_of_tower]
    exact ih _

private theorem psi_fold {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) (c : M.Group →₀ L) :
    psi M (foldStep M true w c) =
      (-1 : L) ^ w.length • foldStep M false w (psi M c) := by
  induction w generalizing c with
  | nil => simp [foldStep]
  | cons s w ih =>
    change psi M (foldStep M true w (step M true s c)) =
      (-1 : L) ^ w.length.succ • foldStep M false w (step M false s (psi M c))
    rw [ih, psi_step, ← neg_one_smul L (step M false s (psi M c)), fold_smul, smul_smul, pow_succ]

open Classical in
private noncomputable def sphericalBar {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) : M.Group →₀ L :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := if IsDominant M xs then
        inverseSimpleTerms x xs true (decide (M.toCoxeterSystem.length x <
          M.toCoxeterSystem.length xs))
      else [(x, 1, 1)]
      terms.foldl (fun acc (y, e, a) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C a * T e)) 0)
    (Finsupp.single 1 1)

private theorem spherical_fold {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) :
    sphericalBar M w = foldStep M true w (Finsupp.single 1 1) := by
  classical
  simp only [sphericalBar, foldStep]
  congr 1
  funext c s
  rw [← step_eq, stepTerms]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : IsDominant M (y * M.simple s) <;> simp [h]

private theorem anti_fold {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) :
    barOfWord M w = foldStep M false w (Finsupp.single 1 1) := by
  classical
  simp only [barOfWord, foldStep]
  congr 1
  funext c s
  rw [← step_eq, stepTerms]
  simp

private theorem psi_bar_word {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) :
    psi M (sphericalBar M w) = (-1 : L) ^ w.length • barOfWord M w := by
  rw [spherical_fold, anti_fold, psi_fold, psi_single]
  simp [sign]

private noncomputable def barMap {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) :
    (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p =>
    LaurentPolynomial.invert p •
      barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [add_smul]

private theorem bar_smul {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (p : L)
    (c : M.Group →₀ L) :
    barMap M (p • c) = LaurentPolynomial.invert p • barMap M c := by
  change (p • c).sum (fun y a => LaurentPolynomial.invert a •
    barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) =
      LaurentPolynomial.invert p • c.sum (fun y a => LaurentPolynomial.invert a •
        barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))
  rw [Finsupp.sum_smul_index (fun y => by simp)]
  simp only [Finsupp.sum, map_mul, mul_smul, Finset.smul_sum]

private theorem bar_single {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (y : M.Group) (p : L) :
    barMap M (Finsupp.single y p) = LaurentPolynomial.invert p •
      barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)) := by
  classical
  simp [barMap, Finsupp.sum_single_index]

private theorem conjugate_bars {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (c : M.Group →₀ L) :
    psi M (c.sum fun y p => LaurentPolynomial.invert p •
      sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) =
      barMap M (psi M c) := by
  classical
  rw [map_finsuppSum]
  change _ = barMap M (c.sum fun y p => Finsupp.single y (sign M y * LaurentPolynomial.invert p))
  rw [map_finsuppSum]
  apply Finset.sum_congr rfl
  intro y hy
  change psi M (LaurentPolynomial.invert (c y) •
      sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) =
    barMap M (Finsupp.single y (sign M y * LaurentPolynomial.invert (c y)))
  have hl := (Classical.choose_spec (M.toCoxeterSystem.exists_isReduced y)).1.eq
  rw [← (Classical.choose_spec (M.toCoxeterSystem.exists_isReduced y)).2] at hl
  rw [psi_smul, psi_bar_word, bar_single, map_mul, inv_sign,
    LaurentPolynomial.involutive_invert, smul_smul, ← hl]
  congr 1
  exact mul_comm _ _

private theorem twist_eq {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) :
    (c.sum fun y p => Finsupp.single y ((-1 : L) ^
      (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) *
        LaurentPolynomial.invert p)) = sign M x • psi M c := by
  classical
  simp only [psi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, sign, pow_add, mul_assoc]

theorem spherical_to_anti {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) (hc : c = c.sum fun y p => LaurentPolynomial.invert p •
      sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) :
    IsBarInvariant M (c.sum fun y p => Finsupp.single y ((-1 : L) ^
      (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert p)) := by
  rw [twist_eq]
  change sign M x • psi M c = barMap M (sign M x • psi M c)
  rw [bar_smul, inv_sign]
  exact congrArg (sign M x • ·) ((congrArg (psi M) hc).trans (conjugate_bars M c))

end OMA.P_mo_497012_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1.H2 := by
  intro d M hm x hx c hc
  exact OMA.P_mo_497012_R1_H3_R1_H2.spherical_to_anti M x c hc.2.2
