import OMAStatements.S_mo_360991

/-!
Source: https://mathoverflow.net/questions/360991
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the flat/once-punctured torus model case. Simple closed curves on the
torus correspond to primitive slopes (p, q); the number of primitive pairs
with 1 <= p, q <= n is proved to satisfy n^2 / 4 <= count <= n^2, i.e. exact
quadratic growth of order L^(6g-6+2n) for g = 1, n = 1. Elementary sieve proof;
the general Mirzakhani asymptotic and its ergodic-theoretic proof on M_(g,n)
are not formalized.
-/

-- Shorter proof by KoaOkano.
open Finset

private def pairBox (n : ℕ) := Ioc 0 n ×ˢ Ioc 0 n

private theorem size (n : ℕ) : (pairBox n).card = n^2 := by
  simp [pairBox, pow_two]

private def loss (n s : ℕ) := ∑ d ∈ Ico 2 (s+1), (n/d)^2

-- A telescoping upper bound, with denominators cleared.
private theorem estimate (n s : ℕ) (hs : 2 ≤ s) :
    4*s*loss n s + 4*n^2 ≤ 3*s*n^2 := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left (show 2*(n/2) ≤ n from Nat.mul_div_le n 2) 2
    have e : loss n 2 = (n/2)^2 := by simp [loss]
    rw [e]
    nlinarith
  | succ s hs ih =>
    have e : loss n (s+1) = loss n s + (n/(s+1))^2 := by
      unfold loss
      rw [sum_Ico_succ_top (by omega : 2 ≤ s+1)]
    have h := Nat.pow_le_pow_left (Nat.mul_div_le n (s+1)) 2
    have aux : 4*loss n s + 4*(s+1)*(n/(s+1))^2 ≤ 3*n^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s)
      nlinarith [mul_nonneg (show 0 ≤ s+1 by omega) (Nat.zero_le ((n/(s+1))^2))]
    rw [e]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_360991.main := by
  intro n
  let good (p : ℕ × ℕ) := p.1.Coprime p.2
  change n^2 ≤ 4 * ((pairBox n).filter good).card ∧ ((pairBox n).filter good).card ≤ n^2
  refine ⟨?_, (card_filter_le _ _).trans_eq (size n)⟩
  let scaled (d : ℕ) := (pairBox (n/d)).image (fun z => (d*z.1,d*z.2))
  have chunk (a d : ℕ) (ha : a ∈ Ioc 0 n) (hd : 0 < d) (h : d ∣ a) :
      a/d ∈ Ioc 0 (n/d) := by
    obtain ⟨pos,le⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos h) hd, Nat.div_le_div_right le⟩
  have sub : ((pairBox n).filter (fun p => ¬good p)) ⊆ (Ico 2 (n+1)).biUnion scaled := by
    rintro ⟨a,b⟩ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h₁
    have pos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (mem_Ioc.mp ha).1
    have da := Nat.gcd_dvd_left a b
    have db := Nat.gcd_dvd_right a b
    have le : a.gcd b ≤ n := (Nat.le_of_dvd (mem_Ioc.mp ha).1 da).trans (mem_Ioc.mp ha).2
    change ¬ a.gcd b = 1 at h₂
    refine mem_biUnion.mpr ⟨a.gcd b,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    exact mem_image.mpr ⟨(a/(a.gcd b),b/(a.gcd b)),
      mem_product.mpr ⟨chunk _ _ ha pos da,chunk _ _ hb pos db⟩,
      Prod.ext (Nat.mul_div_cancel' da) (Nat.mul_div_cancel' db)⟩
  have small : ((pairBox n).filter (fun p => ¬good p)).card ≤ loss n n := by
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro i _
    exact card_image_le.trans_eq (size _)
  have cnt := card_filter_add_card_filter_not (s := pairBox n) good
  rw [size] at cnt
  have aux : 4*loss n n ≤ 3*n^2 := by
    by_cases h : 2 ≤ n
    · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
      nlinarith [estimate n n h]
    · have e : loss n n = 0 := by
        unfold loss
        rw [Ico_eq_empty_of_le (by omega : n+1 ≤ 2),sum_empty]
      simp [e]
  omega
