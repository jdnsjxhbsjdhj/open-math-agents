import OMAReductions.R_mo_395188_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_395188_R1_H1_R1_H2
open OMA.S_mo_395188 OMA.R_mo_395188_R1_H1_R1

private def stepDNF {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (M : ℤ) (allowed : Set ℚ) : Set ℚ :=
  {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
    ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
      ∃ t : Fin r,
        (∀ i : Fin m, evalAt (Qs t i) q y = 0) ∧
        (∀ l : Fin p, 0 ≤ evalAt (Rs t l) q y))}

private def stepSingle {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) (M : ℤ)
    (allowed : Set ℚ) : Set ℚ :=
  {q | (∃ z : ℤ, 0 ≤ z ∧ z ≤ max 2 M ∧ (z : ℚ) = q) ∨
    ((M : ℚ) < q ∧ ∃ y : Fin k → ℚ, (∀ j, y j ∈ allowed) ∧
      evalAt P q y = 0)}

private def lagIdx (k p : ℕ) (l : Fin p) (c : Fin 4) : Fin (k + p * 4) :=
  Fin.natAdd k (finProdFinEquiv (l, c))

private noncomputable def liftPoly {k p : ℕ} (f : MvPolynomial (Option (Fin k)) ℤ) :
    MvPolynomial (Option (Fin (k + p * 4))) ℤ :=
  MvPolynomial.rename (Option.map (Fin.castAdd (p * 4))) f

private noncomputable def ineqEq {k p : ℕ} (R : MvPolynomial (Option (Fin k)) ℤ) (l : Fin p) :
    MvPolynomial (Option (Fin (k + p * 4))) ℤ :=
  liftPoly R -
    (MvPolynomial.X (some (lagIdx k p l 0)) ^ 2 +
      MvPolynomial.X (some (lagIdx k p l 1)) ^ 2 +
      MvPolynomial.X (some (lagIdx k p l 2)) ^ 2 +
      MvPolynomial.X (some (lagIdx k p l 3)) ^ 2)

private noncomputable def branchPoly {k m p : ℕ}
    (Q : Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (R : Fin p → MvPolynomial (Option (Fin k)) ℤ) :
    MvPolynomial (Option (Fin (k + p * 4))) ℤ :=
  (∑ i : Fin m, (liftPoly (p := p) (Q i)) ^ 2) +
    (∑ l : Fin p, (ineqEq (R l) l) ^ 2)

private noncomputable def compressedPoly {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ) :
    MvPolynomial (Option (Fin (k + p * 4))) ℤ :=
  ∏ t : Fin r, branchPoly (Qs t) (Rs t)

private lemma evalAt_liftPoly {k p : ℕ}
    (f : MvPolynomial (Option (Fin k)) ℤ) (x : ℚ) (y' : Fin (k + p * 4) → ℚ) :
    evalAt (liftPoly f) x y' = evalAt f x (fun j => y' (Fin.castAdd (p * 4) j)) := by
  unfold evalAt liftPoly
  rw [MvPolynomial.eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

private lemma evalAt_X_some {k : ℕ} (j : Fin k) (x : ℚ) (y : Fin k → ℚ) :
    evalAt (MvPolynomial.X (some j)) x y = y j := by
  simp [evalAt]

private lemma evalAt_ineqEq {k p : ℕ}
    (R : MvPolynomial (Option (Fin k)) ℤ) (l : Fin p)
    (x : ℚ) (y' : Fin (k + p * 4) → ℚ) :
    evalAt (ineqEq R l) x y' =
      evalAt R x (fun j => y' (Fin.castAdd (p * 4) j)) -
        (y' (lagIdx k p l 0) ^ 2 + y' (lagIdx k p l 1) ^ 2 +
          y' (lagIdx k p l 2) ^ 2 + y' (lagIdx k p l 3) ^ 2) := by
  have h1 : evalAt (liftPoly (p := p) R) x y' =
      evalAt R x (fun j => y' (Fin.castAdd (p * 4) j)) := evalAt_liftPoly R x y'
  unfold ineqEq
  simp only [evalAt, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  exact congrArg (· - _) h1

private lemma evalAt_branchPoly {k m p : ℕ}
    (Q : Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (R : Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (x : ℚ) (y' : Fin (k + p * 4) → ℚ) :
    evalAt (branchPoly Q R) x y' =
      (∑ i : Fin m, (evalAt (Q i) x (fun j => y' (Fin.castAdd (p * 4) j))) ^ 2) +
        (∑ l : Fin p, (evalAt (ineqEq (R l) l) x y') ^ 2) := by
  unfold branchPoly
  simp only [evalAt, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrArg (· ^ 2) (evalAt_liftPoly (Q i) x y')

private lemma evalAt_compressedPoly {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (x : ℚ) (y' : Fin (k + p * 4) → ℚ) :
    evalAt (compressedPoly Qs Rs) x y' =
      ∏ t : Fin r, evalAt (branchPoly (Qs t) (Rs t)) x y' := by
  unfold compressedPoly
  simp [evalAt]

private lemma evalAt_int_cast {k : ℕ}
    (f : MvPolynomial (Option (Fin k)) ℤ) (x : ℤ) (y : Fin k → ℕ) :
    evalAt f (x : ℚ) (fun j => (y j : ℚ)) =
      ((MvPolynomial.eval (fun v => match v with
        | none => x
        | some j => (y j : ℤ)) f : ℤ) : ℚ) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [evalAt, MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    rw [evalAt, MvPolynomial.eval₂_add, map_add, Int.cast_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p v hp =>
    rw [evalAt, MvPolynomial.eval₂_mul, map_mul, Int.cast_mul,
      MvPolynomial.eval₂_X, MvPolynomial.eval_X]
    cases v with
    | none =>
      exact congrArg (· * (x : ℚ)) hp
    | some j =>
      change evalAt p (x : ℚ) (fun j => (y j : ℚ)) * (y j : ℚ) =
        ((MvPolynomial.eval (fun v => match v with
          | none => x
          | some j => (y j : ℤ)) p : ℤ) : ℚ) * ((y j : ℤ) : ℚ)
      rw [Int.cast_natCast]
      exact congrArg (· * (y j : ℚ)) hp

private lemma stepSingle_sub_stepDNF {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (M : ℤ) (A : Set ℚ) :
    stepSingle (compressedPoly Qs Rs) M A ⊆ stepDNF Qs Rs M A := by
  intro q hq
  rcases hq with hleft | ⟨hM, y', hy', hP⟩
  · exact Or.inl hleft
  · right
    rw [evalAt_compressedPoly, Finset.prod_eq_zero_iff] at hP
    obtain ⟨t, _, ht⟩ := hP
    rw [evalAt_branchPoly] at ht
    have hsum1_nn :
        0 ≤ ∑ i : Fin m, (evalAt (Qs t i) q (fun j => y' (Fin.castAdd (p * 4) j))) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hsum2_nn :
        0 ≤ ∑ l : Fin p, (evalAt (ineqEq (Rs t l) l) q y') ^ 2 :=
      Finset.sum_nonneg (fun l _ => sq_nonneg _)
    have hsum1_zero :
        ∑ i : Fin m, (evalAt (Qs t i) q (fun j => y' (Fin.castAdd (p * 4) j))) ^ 2 = 0 :=
      le_antisymm (by linarith) hsum1_nn
    have hsum2_zero :
        ∑ l : Fin p, (evalAt (ineqEq (Rs t l) l) q y') ^ 2 = 0 :=
      le_antisymm (by linarith) hsum2_nn
    refine ⟨hM, fun j => y' (Fin.castAdd (p * 4) j), fun j => hy' _, t, ?_, ?_⟩
    · intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp
        hsum1_zero i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    · intro l
      have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp
        hsum2_zero l (Finset.mem_univ l)
      have hl0 : evalAt (ineqEq (Rs t l) l) q y' = 0 := sq_eq_zero_iff.mp hl
      rw [evalAt_ineqEq] at hl0
      have hsq :
          0 ≤ y' (lagIdx k p l 0) ^ 2 + y' (lagIdx k p l 1) ^ 2 +
            y' (lagIdx k p l 2) ^ 2 + y' (lagIdx k p l 3) ^ 2 := by
        positivity
      linarith

private lemma stepDNF_mono {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (M : ℤ) : Monotone (stepDNF Qs Rs M) := by
  intro A B hAB q hq
  rcases hq with hleft | ⟨hM, y, hy, t, hQ, hR⟩
  · exact Or.inl hleft
  · exact Or.inr ⟨hM, y, fun j => hAB (hy j), t, hQ, hR⟩

private lemma iterate_sub {k r m p : ℕ}
    (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
    (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)
    (M : ℤ) (n : ℕ) :
    (stepSingle (compressedPoly Qs Rs) M)^[n] Set.univ ⊆
      (stepDNF Qs Rs M)^[n] Set.univ := by
  induction n with
  | zero =>
    exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (stepSingle_sub_stepDNF Qs Rs M _).trans (stepDNF_mono Qs Rs M ih)

end OMA.P_mo_395188_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_395188_R1_H1_R1.H2 := by
  intro k r m p M Qs Rs
  refine ⟨k + p * 4, OMA.P_mo_395188_R1_H1_R1_H2.compressedPoly Qs Rs,
    Nat.le_add_right k (p * 4), ?_, ?_⟩
  · intro hint x hx
    obtain ⟨y, t, hQ, hR⟩ := hint x hx
    have h4 : ∀ l : Fin p, ∃ u : Fin 4 → ℕ,
        ((u 0 : ℚ) ^ 2 + (u 1 : ℚ) ^ 2 + (u 2 : ℚ) ^ 2 + (u 3 : ℚ) ^ 2) =
          OMA.S_mo_395188.evalAt (Rs t l) (x : ℚ) (fun j => (y j : ℚ)) := by
      intro l
      set z : ℤ := MvPolynomial.eval (fun v => match v with
        | none => x
        | some j => (y j : ℤ)) (Rs t l)
      have hz : OMA.S_mo_395188.evalAt (Rs t l) (x : ℚ) (fun j => (y j : ℚ)) = (z : ℚ) :=
        OMA.P_mo_395188_R1_H1_R1_H2.evalAt_int_cast (Rs t l) x y
      have hznn : 0 ≤ z := by
        have hq : (0 : ℚ) ≤ (z : ℚ) := hz ▸ hR l
        exact_mod_cast hq
      obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares z.toNat
      refine ⟨![a, b, c, d], ?_⟩
      rw [hz]
      have hz_nat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznn
      have hcast : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) = (z : ℚ) := by
        rw [habcd, ← hz_nat]
        norm_cast
      simpa using hcast
    choose u hu using h4
    let y' : Fin (k + p * 4) → ℕ :=
      Fin.addCases y (fun idx => u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    refine ⟨y', ?_⟩
    rw [OMA.P_mo_395188_R1_H1_R1_H2.evalAt_compressedPoly]
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    rw [OMA.P_mo_395188_R1_H1_R1_H2.evalAt_branchPoly]
    have hleft : ∀ j : Fin k, y' (Fin.castAdd (p * 4) j) = y j := fun j =>
      Fin.addCases_left j
    have hright : ∀ (l : Fin p) (c : Fin 4),
        y' (OMA.P_mo_395188_R1_H1_R1_H2.lagIdx k p l c) = u l c := by
      intro l c
      change Fin.addCases y
        (fun idx => u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
        (Fin.natAdd k (finProdFinEquiv (l, c))) = u l c
      rw [Fin.addCases_right]
      simp
    have h1 :
        ∑ i : Fin m,
          (OMA.S_mo_395188.evalAt (Qs t i) (x : ℚ)
            (fun j => (y' (Fin.castAdd (p * 4) j) : ℚ))) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hfun : (fun j : Fin k => (y' (Fin.castAdd (p * 4) j) : ℚ)) =
          (fun j : Fin k => (y j : ℚ)) := by
        funext j
        rw [hleft j]
      rw [hfun, hQ i, zero_pow two_ne_zero]
    have h2 :
        ∑ l : Fin p,
          (OMA.S_mo_395188.evalAt (OMA.P_mo_395188_R1_H1_R1_H2.ineqEq (Rs t l) l)
            (x : ℚ) (fun j => (y' j : ℚ))) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun l _ => ?_)
      rw [OMA.P_mo_395188_R1_H1_R1_H2.evalAt_ineqEq]
      have hfun : (fun j : Fin k => (y' (Fin.castAdd (p * 4) j) : ℚ)) =
          (fun j : Fin k => (y j : ℚ)) := by
        funext j
        rw [hleft j]
      rw [hfun, hright l 0, hright l 1, hright l 2, hright l 3, hu l, sub_self,
        zero_pow two_ne_zero]
    rw [h1, h2, add_zero]
  · intro n
    exact OMA.P_mo_395188_R1_H1_R1_H2.iterate_sub Qs Rs M (n + 1)
