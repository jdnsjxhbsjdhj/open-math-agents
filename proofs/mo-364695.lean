import OMAStatements.S_mo_364695

/-!
# Riemann-Hurwitz numerics for a quotient curve of the same genus

Source: https://mathoverflow.net/questions/364695
Credit: @Kay0k1

Question Q1 asks which finite groups G of automorphisms of a smooth projective curve X of
genus g at least 1 have a quotient X/G of the same genus g. With n the order of G and e the
list of ramification indices over the branch points of X/G (each at least 2 and dividing n),
the Riemann-Hurwitz formula reads 2g - 2 = n (2g - 2) + sum of (n - n / x) over x in e.
Main proves that this equation holds exactly when there is no branch point and either g = 1
or n = 1: for g at least 2 only the trivial group occurs, and for g = 1 exactly the groups
acting without fixed points. Scope: curves, group actions and the Riemann-Hurwitz formula
itself are not formalized; the formula is taken as the hypothesis and only its numerical
consequences are proved. The identification of free actions in genus 1 with groups of
translations, and question Q2 on higher dimensional varieties, are not treated. Medium fit,
flagged for the coordinator.
-/

open OMA.S_mo_364695

theorem rh_sum_nonneg (n : ℕ) (e : List ℕ) (he : ∀ x ∈ e, 2 ≤ x) :
    0 ≤ (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum := by
  induction e with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => he x (List.mem_cons_of_mem a hx)
    have h1 : ((n / a : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.div_le_self n a)
    have h2 := ih ht
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_364695.main := by
  intro g n e hg hn he
  have hpos : ∀ x ∈ e, 2 ≤ x := fun x hx => (he x hx).1
  have hsum := rh_sum_nonneg n e hpos
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := Int.ofNat_le.mpr hg
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
  constructor
  · intro h
    have hprod : (0 : ℤ) ≤ ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2)
        = (n : ℤ) * (2 * (g : ℤ) - 2) - (2 * (g : ℤ) - 2) := by ring
    have hS0 : (e.map (fun x : ℕ => (n : ℤ) - ((n / x : ℕ) : ℤ))).sum = 0 := by linarith
    have hP0 : ((n : ℤ) - 1) * (2 * (g : ℤ) - 2) = 0 := by linarith
    have hnil : e = [] := by
      cases e with
      | nil => rfl
      | cons a t =>
        exfalso
        have ha : 2 ≤ a := hpos a (by simp)
        have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
        have h3 := rh_sum_nonneg n t ht
        have h4 : n / a < n := Nat.div_lt_self (by omega) (by omega)
        have h5 : ((n / a : ℕ) : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr h4
        simp only [List.map_cons, List.sum_cons] at hS0
        linarith
    refine ⟨hnil, ?_⟩
    rcases mul_eq_zero.mp hP0 with h6 | h6
    · right
      omega
    · left
      omega
  · rintro ⟨hnil, h⟩
    subst hnil
    simp only [List.map_nil, List.sum_nil, add_zero]
    rcases h with h | h
    · subst h
      push_cast
      ring
    · subst h
      push_cast
      ring
