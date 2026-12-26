import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1

/-!
# A product estimate for the odd case of Erdős 11

Group the positive exponents with 2^l < n into complete blocks of six, starting
at 1. If every shift in a block fails, we can select six odd prime square
divisors, one per shift. The primes are distinct by H1. Even after capping
each prime at 17, their product is at least 3 * 5 * 7 * 11 * 13 * 17 by H2.

H3 asks for a strict upper bound on the geometric mean of these products
over all complete blocks. It allows arbitrary square divisors, including 1.
The cap limits the contribution of an isolated large square factor. This is
a sufficient estimate and may be stronger than the representation conjecture.
We prove H1, H2 and the initial range below. H3 remains open.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H1_R2

open Finset

/-- An odd prime square cannot occur twice within six consecutive shifts. -/
def H1 : Prop :=
  ∀ p i j : ℕ, p.Prime → p ≠ 2 → i < j → j ≤ i + 5 →
    ¬ p * p ∣ 2 ^ j - 2 ^ i

/-- The sharp lower bound for six distinct odd primes with weights capped at 17. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, s.card = 6 → (∀ p ∈ s, p.Prime ∧ p ≠ 2) →
    255255 ≤ ∏ p ∈ s, min p 17

/-- A uniform upper estimate on products of roots of square divisors.
The index i corresponds to the positive exponent i + 1. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 64 < n → ¬ Squarefree (n - 1) →
    let b := Nat.log 2 (n - 1) / 6
    ∀ f : ℕ → ℕ, (∀ i < 6 * b, f i * f i ∣ n - 2 ^ (i + 1)) →
      (∏ i ∈ range (6 * b), min (f i) 17) < 255255 ^ b

/-- A bounded square-divisor test for the two finite computations. -/
theorem small_squarefree (k : ℕ) (hk : 0 < k ∧ k ≤ 64 ∧
    ∀ q : Fin 9, 2 ≤ q.val → ¬ q.val * q.val ∣ k) : Squarefree k := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hle := (Nat.le_of_dvd hk.1 hd).trans hk.2.1
  have hlt : p < 9 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  exact hk.2.2 ⟨p, hlt⟩ hp.two_le hd

theorem spacing : H1 := by
  intro p i j hp hodd hij hgap hd
  have hs : ∀ d : Fin 6, 0 < d.val →
      let k := 2 ^ d.val - 1
      0 < k ∧ k ≤ 64 ∧ ∀ q : Fin 9, 2 ≤ q.val → ¬ q.val * q.val ∣ k := by decide
  have hsf : Squarefree (2 ^ (j - i) - 1 : ℕ) :=
    small_squarefree _ (hs ⟨j - i, by omega⟩ (Nat.sub_pos_of_lt hij))
  apply Nat.squarefree_iff_prime_squarefree.mp hsf p hp
  have hc : Nat.Coprime (p * p) (2 ^ i) :=
    ((hp.odd_of_ne_two hodd).coprime_two_right.mul_left
      (hp.odd_of_ne_two hodd).coprime_two_right).pow_right i
  apply hc.dvd_of_dvd_mul_left
  rwa [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le hij.le]

theorem least_product : H2 := by
  intro s hs hp
  let t : Finset ℕ := {3, 5, 7, 11, 13, 17}
  let w := fun p : ℕ => min p 17
  have ht : t.card = 6 := by decide
  have hcard : (t \ s).card = (s \ t).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (ht.trans hs.symm)
  have hlarge : ∀ p ∈ s \ t, w p = 17 := by
    intro p h
    obtain ⟨hps, hpt⟩ := mem_sdiff.mp h
    apply min_eq_right
    by_contra! hlt
    have small : ∀ q : Fin 17, q.val.Prime → q.val ≠ 2 → q.val ∈ t := by decide
    exact hpt (small ⟨p, hlt⟩ (hp p hps).1 (hp p hps).2)
  have hdiff : (∏ p ∈ t \ s, w p) ≤ ∏ p ∈ s \ t, w p := by
    calc
      _ ≤ ∏ _p ∈ t \ s, (17 : ℕ) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => min_le_right p 17)
      _ = ∏ _p ∈ s \ t, (17 : ℕ) := by rw [prod_const, prod_const, hcard]
      _ = _ := prod_congr rfl (fun p h => (hlarge p h).symm)
  calc
    255255 = ∏ p ∈ t, w p := by decide
    _ = (∏ p ∈ t ∩ s, w p) * ∏ p ∈ t \ s, w p := (prod_inter_mul_prod_sdiff t s w).symm
    _ ≤ (∏ p ∈ s ∩ t, w p) * ∏ p ∈ s \ t, w p := by
      rw [inter_comm t s]
      exact Nat.mul_le_mul_left _ hdiff
    _ = _ := prod_inter_mul_prod_sdiff s t w

/-- Multiply the six-term lower bounds, allowing primes to recur in later blocks. -/
theorem blocks (h2 : H2) (f : ℕ → ℕ) (b : ℕ)
    (hp : ∀ i < 6 * b, (f i).Prime ∧ f i ≠ 2)
    (hsep : ∀ i j : ℕ, i < j → j < 6 * b → j ≤ i + 5 → f i ≠ f j) :
    255255 ^ b ≤ ∏ i ∈ range (6 * b), min (f i) 17 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, prod_range_add, pow_succ]
    apply Nat.mul_le_mul (ih (fun i hi => hp i (by omega))
      (fun i j hij hj => hsep i j hij (by omega)))
    let g := fun i : ℕ => f (6 * b + i)
    have hinj : Set.InjOn g (range 6) := by
      intro i hi j hj heq
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      rcases lt_trichotomy i j with h | h | h
      · exact (hsep (6 * b + i) (6 * b + j) (by omega) (by omega) (by omega) heq).elim
      · exact h
      · exact (hsep (6 * b + j) (6 * b + i) (by omega) (by omega) (by omega) heq.symm).elim
    have hpr : ∀ p ∈ (range 6).image g, p.Prime ∧ p ≠ 2 := by
      intro p h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hi' := mem_range.mp hi
      exact hp (6 * b + i) (by omega)
    have h := h2 _ (by rw [card_image_of_injOn hinj, card_range]) hpr
    rw [prod_image hinj] at h
    exact h

theorem initial (n : ℕ) (hn : Odd n) (hlo : 1 < n) (hhi : n ≤ 64) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have test : ∀ m : Fin 65, m.val % 2 = 1 → 1 < m.val →
      ∃ i : Fin 3, let k := m.val - 2 ^ (i.val + 1)
        0 < k ∧ k ≤ 64 ∧ ∀ q : Fin 9, 2 ≤ q.val → ¬ q.val * q.val ∣ k := by
    decide
  obtain ⟨i, hs⟩ := test ⟨n, by omega⟩ (Nat.odd_iff.mp hn) hlo
  have hi : 0 < n - 2 ^ (i.val + 1) := hs.1
  exact ⟨n - 2 ^ (i.val + 1), i.val + 1, small_squarefree _ hs, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1.H1 := by
  intro h1 h2 h3 n hn hlo
  by_cases hhi : n ≤ 64
  · exact initial n hn hlo hhi
  by_cases hzero : Squarefree (n - 1)
  · exact ⟨n - 1, 0, hzero, by simp; omega⟩
  let b := Nat.log 2 (n - 1) / 6
  have hpow : ∀ i < 6 * b, 2 ^ (i + 1) ≤ n := by
    intro i hi
    have hlog : i + 1 ≤ Nat.log 2 (n - 1) := by unfold b at hi; omega
    exact (Nat.pow_le_of_le_log (by omega) hlog).trans (Nat.sub_le n 1)
  by_contra hfail
  have bad : ∀ i < 6 * b, ∃ p : ℕ, (p.Prime ∧ p ≠ 2) ∧ p * p ∣ n - 2 ^ (i + 1) := by
    intro i hi
    have hns : ¬ Squarefree (n - 2 ^ (i + 1)) :=
      fun hs => hfail ⟨_, i + 1, hs, (Nat.sub_add_cancel (hpow i hi)).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hd⟩ := hns
    refine ⟨p, ⟨hp, ?_⟩, hd⟩
    rintro rfl
    have he : 2 ∣ (2 : ℕ) ^ (i + 1) := dvd_pow_self _ (by omega)
    have hle := hpow i hi
    obtain ⟨k, hk⟩ := hn
    omega
  choose! f hf using bad
  have sep : ∀ i j : ℕ, i < j → j < 6 * b → j ≤ i + 5 → f i ≠ f j := by
    intro i j hij hj hgap heq
    have hi : i < 6 * b := by omega
    have hd := (hf i hi).2
    rw [heq] at hd
    apply h1 (f j) (i + 1) (j + 1) (hf j hj).1.1 (hf j hj).1.2 (by omega) (by omega)
    have hle := hpow j hj
    have hsub := Nat.dvd_sub hd (hf j hj).2
    rwa [show n - 2 ^ (i + 1) - (n - 2 ^ (j + 1)) =
      2 ^ (j + 1) - 2 ^ (i + 1) by omega] at hsub
  exact (not_lt_of_ge (blocks h2 f b (fun i hi => (hf i hi).1) sep))
    (h3 n hn (by omega) hzero f (fun i hi => (hf i hi).2))

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H1_R2
