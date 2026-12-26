import OMAStatements.S_mo_501564
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_501564_R1

open MvPolynomial

/-- The integer values of a finite family of binary rational functions are
bounded below and together meet every sufficiently late interval of some fixed
length. The lower bound excludes common integer zeros of any numerator and its
denominator. -/
def H1 : Prop :=
  ∃ (count : ℕ) (p q : Fin count → MvPolynomial (Fin 2) ℤ) (lower start : ℤ) (gap : ℕ),
    (∀ j, ∀ x y m : ℤ, eval ![x, y] (p j) = m * eval ![x, y] (q j) → lower ≤ m) ∧
    ∀ t : ℤ, start ≤ t →
      ∃ i ∈ Finset.range (gap + 1), ∃ j, ∃ x y : ℤ,
        eval ![x, y] (p j) = (t + (i : ℤ)) * eval ![x, y] (q j)

/-- Finite windows of affine parameter values can be tested by one polynomial. -/
def H2 : Prop :=
  ∀ (f : MvPolynomial (Fin 3) ℤ) (scale start : ℤ) (gap : ℕ),
    ∃ g : MvPolynomial (Fin 3) ℤ, ∀ x y n : ℤ,
      eval ![x, y, n] g = 0 ↔
        ∃ i ∈ Finset.range (gap + 1), eval ![x, y, scale * n + start + (i : ℤ)] f = 0

theorem affineWindow : H2 := by
  classical
  intro f scale start gap
  let sub (i : ℕ) : Fin 3 → MvPolynomial (Fin 3) ℤ :=
    ![X 0, X 1, C scale * X 2 + C start + C (i : ℤ)]
  refine ⟨∏ i ∈ Finset.range (gap + 1), bind₁ (sub i) f, ?_⟩
  intro x y n
  have heval (i : ℕ) :
      eval ![x, y, n] (bind₁ (sub i) f) =
        eval ![x, y, scale * n + start + (i : ℤ)] f := by
    change (eval₂Hom (RingHom.id ℤ) ![x, y, n]) (bind₁ (sub i) f) = _
    rw [eval₂Hom_bind₁]
    change eval (fun j => eval ![x, y, n] (sub i j)) f = _
    have hsub : (fun j => eval ![x, y, n] (sub i j)) =
        ![x, y, scale * n + start + (i : ℤ)] := by
      funext j
      fin_cases j <;> simp [sub]
    rw [hsub]
  rw [map_prod, Finset.prod_eq_zero_iff]
  simp only [heval]

theorem main : H1 → H2 → type_of% @OMA.S_mo_501564.main := by
  rintro ⟨count, p, q, lower, start, gap, hlower, hcover⟩ hwindow
  let factor (j : Fin count) : MvPolynomial (Fin 3) ℤ :=
    rename Fin.castSucc (p j) - X 2 * rename Fin.castSucc (q j)
  let f := ∏ j, factor j
  have hfactor (j : Fin count) (x y m : ℤ) :
      eval ![x, y, m] (factor j) = 0 ↔ eval ![x, y] (p j) = m * eval ![x, y] (q j) := by
    have hcomp : ![x, y, m] ∘ (Fin.castSucc : Fin 2 → Fin 3) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    dsimp only [factor]
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, hcomp, sub_eq_zero]
    rfl
  have hf (x y m : ℤ) :
      eval ![x, y, m] f = 0 ↔ ∃ j, eval ![x, y] (p j) = m * eval ![x, y] (q j) := by
    classical
    dsimp only [f]
    rw [map_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, hfactor]
  let scale : ℤ := max 1 (start + (gap : ℤ) - lower + 1)
  have hs : 0 ≤ scale := le_trans (by norm_num : (0 : ℤ) ≤ 1) (le_max_left ..)
  have hscale : start + (gap : ℤ) - lower + 1 ≤ scale := le_max_right ..
  obtain ⟨g, hg⟩ := hwindow f scale start gap
  refine ⟨g, fun n => ⟨?_, ?_⟩⟩
  · intro hn
    have hstart : start ≤ scale * n + start := by
      have := mul_nonneg hs hn
      omega
    obtain ⟨i, hi, j, x, y, hxy⟩ := hcover (scale * n + start) hstart
    exact ⟨x, y, (hg x y n).mpr ⟨i, hi, (hf x y _).mpr ⟨j, hxy⟩⟩⟩
  · rintro ⟨x, y, hxy⟩
    obtain ⟨i, hi, hroot⟩ := (hg x y n).mp hxy
    obtain ⟨j, hj⟩ := (hf x y _).mp hroot
    have hvalue := hlower j x y _ hj
    have hi' : (i : ℤ) ≤ (gap : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_contra hn
    have hn' : n ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hn' hs
    simp only [mul_neg, mul_one] at hmul
    omega

end OMA.R_mo_501564_R1
