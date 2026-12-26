import OMAStatements.S_mo_345286
import Mathlib

open OMA.S_mo_345286

theorem OMA.solution : type_of% @OMA.S_mo_345286.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Weak Morse inequalities and Morse Euler equality
    intro n c z b r hrel hr0 hrL
    refine ⟨fun k => by obtain ⟨h1, h2⟩ := hrel k; omega, ?_⟩
    have hdiff : ∀ k : Fin (n + 1),
        (c k.castSucc : ℤ) - (b k.castSucc : ℤ) = (r k.castSucc : ℤ) + (r k.succ : ℤ) := fun k => by
      obtain ⟨h1, h2⟩ := hrel k
      have h1z : (c k.castSucc : ℤ) = (z k.castSucc : ℤ) + (r k.castSucc : ℤ) := by exact_mod_cast h1
      have h2z : (b k.castSucc : ℤ) + (r k.succ : ℤ) = (z k.castSucc : ℤ) := by exact_mod_cast h2
      linarith
    have hsum_diff : (∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * (c k.castSucc : ℤ)) -
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * (b k.castSucc : ℤ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hrew : (∑ k : Fin (n + 1),
          ((-1 : ℤ) ^ k.val * (c k.castSucc : ℤ) - (-1 : ℤ) ^ k.val * (b k.castSucc : ℤ))) =
          ∑ k : Fin (n + 1), ((-1 : ℤ) ^ k.val * (r k.castSucc : ℤ) -
            (-1 : ℤ) ^ (k.val + 1) * (r k.succ : ℤ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_sub, hdiff k, pow_succ]; ring
      rw [hrew]
      have htel : ∀ (m : ℕ) (f : ℕ → ℤ),
          (∑ k : Fin m, (f k.val - f (k.val + 1))) = f 0 - f m := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]; ring
      have ht := htel (n + 1) (fun i => if h : i < n + 2 then (-1 : ℤ) ^ i * (r ⟨i, h⟩ : ℤ) else 0)
      have heq : (∑ k : Fin (n + 1), ((-1 : ℤ) ^ k.val * (r k.castSucc : ℤ) -
            (-1 : ℤ) ^ (k.val + 1) * (r k.succ : ℤ))) =
          ∑ k : Fin (n + 1),
            ((if h : k.val < n + 2 then (-1 : ℤ) ^ k.val * (r ⟨k.val, h⟩ : ℤ) else 0) -
             (if h : k.val + 1 < n + 2 then (-1 : ℤ) ^ (k.val + 1) * (r ⟨k.val + 1, h⟩ : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : k.val < n + 2 := by omega
        have h2 : k.val + 1 < n + 2 := by omega
        simp [h1, h2, Fin.castSucc, Fin.succ]; rfl
      rw [heq, ht]
      simp [show (0 : ℕ) < n + 2 by omega, show n + 1 < n + 2 by omega,
        show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl,
        show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl, hr0, hrL]
    linarith
  · -- (2) Block-diagonal determinant multiplicativity
    intro R _ n m A B
    exact Matrix.det_fromBlocks_zero₁₂ A 0 B
  · -- (3) Elementary matrix has determinant 1 (zero K_1 torsion)
    intro R _ n i j t hij
    unfold elemMat
    exact Matrix.det_transvection_of_ne (R := R) i j hij t
  · -- (4) Units of Z[Z/2] are trivial (+-1, +-t)
    intro a b h
    rcases h with h1 | h2
    · have hfac : (a - b) * (a + b) = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨u, v⟩ | ⟨u, v⟩
      · left; exact ⟨by omega, by omega⟩
      · right; left; exact ⟨by omega, by omega⟩
    · have hfac : (a - b) * (a + b) = -1 := by linarith
      have : (a - b = 1 ∧ a + b = -1) ∨ (a - b = -1 ∧ a + b = 1) := by
        have habs : |a - b| = 1 := by
          have : |a - b| * |a + b| = 1 := by rw [← abs_mul, hfac]; norm_num
          exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) this
        rcases eq_or_eq_neg_of_abs_eq habs with h' | h'
        · left; exact ⟨h', by rw [h'] at hfac; linarith⟩
        · right; exact ⟨h', by rw [h'] at hfac; linarith⟩
      rcases this with ⟨u, v⟩ | ⟨u, v⟩
      · right; right; right; exact ⟨by omega, by omega⟩
      · right; right; left; exact ⟨by omega, by omega⟩
