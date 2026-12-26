import OMAReductions.R_oeis_a087318_R1_H2_R1
import Mathlib

open OMA.S_oeis_a087318

private lemma sig_sum_eq_finsupp_sum (m : ℕ) :
    (primeSignature m).sum = m.factorization.sum (fun _ e => e) := by
  rfl

private lemma sig_sum_prime {p : ℕ} (hp : p.Prime) : (primeSignature p).sum = 1 := by
  rw [sig_sum_eq_finsupp_sum, hp.factorization, Finsupp.sum_single_index rfl]

private lemma sig_sum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (primeSignature (a * b)).sum = (primeSignature a).sum + (primeSignature b).sum := by
  simp only [sig_sum_eq_finsupp_sum, Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma ne_of_sig_sum_ne {a b : ℕ} (h : (primeSignature a).sum ≠ (primeSignature b).sum) :
    primeSignature a ≠ primeSignature b := fun heq => h (congrArg Multiset.sum heq)

theorem OMA.solution : OMA.R_oeis_a087318_R1_H2_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have p2 : (primeSignature 2).sum = 1 := sig_sum_prime (by norm_num)
  have p3 : (primeSignature 3).sum = 1 := sig_sum_prime (by norm_num)
  have p5 : (primeSignature 5).sum = 1 := sig_sum_prime (by norm_num)
  have p7 : (primeSignature 7).sum = 1 := sig_sum_prime (by norm_num)
  have p11 : (primeSignature 11).sum = 1 := sig_sum_prime (by norm_num)
  have p13 : (primeSignature 13).sum = 1 := sig_sum_prime (by norm_num)
  have p17 : (primeSignature 17).sum = 1 := sig_sum_prime (by norm_num)
  have p19 : (primeSignature 19).sum = 1 := sig_sum_prime (by norm_num)
  have p23 : (primeSignature 23).sum = 1 := sig_sum_prime (by norm_num)
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 12).sum = 3 := by
      change (primeSignature (2 * (2 * 3))).sum = 3
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p3]
    rw [h1, p13]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 20).sum = 3 := by
      change (primeSignature (2 * (2 * 5))).sum = 3
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p5]
    have h2 : (primeSignature 21).sum = 2 := by
      change (primeSignature (3 * 7)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p3, p7]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 24).sum = 4 := by
      change (primeSignature (2 * (2 * (2 * 3)))).sum = 4
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), p2, p3]
    have h2 : (primeSignature 25).sum = 2 := by
      change (primeSignature (5 * 5)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p5]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 28).sum = 3 := by
      change (primeSignature (2 * (2 * 7))).sum = 3
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p7]
    have h2 : (primeSignature 29).sum = 1 := sig_sum_prime (by norm_num)
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 40).sum = 4 := by
      change (primeSignature (2 * (2 * (2 * 5)))).sum = 4
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), p2, p5]
    have h2 : (primeSignature 41).sum = 1 := sig_sum_prime (by norm_num)
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 48).sum = 5 := by
      change (primeSignature (2 * (2 * (2 * (2 * 3))))).sum = 5
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p3]
    have h2 : (primeSignature 49).sum = 2 := by
      change (primeSignature (7 * 7)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p7]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 50).sum = 3 := by
      change (primeSignature (2 * (5 * 5))).sum = 3
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p5]
    have h2 : (primeSignature 51).sum = 2 := by
      change (primeSignature (3 * 17)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p3, p17]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 52).sum = 3 := by
      change (primeSignature (2 * (2 * 13))).sum = 3
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p13]
    have h2 : (primeSignature 53).sum = 1 := sig_sum_prime (by norm_num)
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 54).sum = 4 := by
      change (primeSignature (2 * (3 * (3 * 3)))).sum = 4
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), p2, p3]
    have h2 : (primeSignature 55).sum = 2 := by
      change (primeSignature (5 * 11)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p5, p11]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 55).sum = 2 := by
      change (primeSignature (5 * 11)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p5, p11]
    have h2 : (primeSignature 56).sum = 4 := by
      change (primeSignature (2 * (2 * (2 * 7)))).sum = 4
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), p2, p7]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 56).sum = 4 := by
      change (primeSignature (2 * (2 * (2 * 7)))).sum = 4
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), p2, p7]
    have h2 : (primeSignature 57).sum = 2 := by
      change (primeSignature (3 * 19)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p3, p19]
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 60).sum = 4 := by
      change (primeSignature (2 * (2 * (3 * 5)))).sum = 4
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide),
          sig_sum_mul (by decide) (by decide), p2, p3, p5]
    have h2 : (primeSignature 61).sum = 1 := sig_sum_prime (by norm_num)
    rw [h1, h2]; decide
  · apply ne_of_sig_sum_ne
    have h1 : (primeSignature 68).sum = 3 := by
      change (primeSignature (2 * (2 * 17))).sum = 3
      rw [sig_sum_mul (by decide) (by decide), sig_sum_mul (by decide) (by decide), p2, p17]
    have h2 : (primeSignature 69).sum = 2 := by
      change (primeSignature (3 * 23)).sum = 2
      rw [sig_sum_mul (by decide) (by decide), p3, p23]
    rw [h1, h2]; decide
