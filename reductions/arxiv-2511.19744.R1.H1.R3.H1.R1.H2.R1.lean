import OMAReductions.R_arxiv_2511_19744_R1_H1_R3_H1_R1
import Mathlib

namespace OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1_H2_R1

private lemma prime_pow_eq {p k : ℕ} (hp : p.Prime) (hd : p - 1 ∣ k) (a : ZMod p) : a ^ (k + 1) = a := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · subst ha
    have : k + 1 ≠ 0 := by omega
    simp [zero_pow this]
  · have h := ZMod.pow_card_sub_one_eq_one ha
    obtain ⟨t, ht⟩ := hd
    rw [pow_succ, ht, pow_mul, h, one_pow, one_mul]

private lemma prod_pow_eq {m n k : ℕ} (hc : m.Coprime n)
    (hm : ∀ a : ZMod m, a ^ (k + 1) = a) (hn : ∀ a : ZMod n, a ^ (k + 1) = a) :
    ∀ a : ZMod (m * n), a ^ (k + 1) = a := by
  intro a
  let e := ZMod.chineseRemainder hc
  apply e.injective
  have h1 : e (a ^ (k + 1)) = (e a) ^ (k + 1) := map_pow e a (k + 1)
  rw [h1]
  ext
  · simpa using hm (e a).1
  · simpa using hn (e a).2

private lemma wit : ∀ a : ZMod 1265, a ^ (4 * 1265 + 1) = a := by
  have h5 : ∀ a : ZMod 5, a ^ (4 * 1265 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h11 : ∀ a : ZMod 11, a ^ (4 * 1265 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h23 : ∀ a : ZMod 23, a ^ (4 * 1265 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h55 : ∀ a : ZMod (5 * 11), a ^ (4 * 1265 + 1) = a := prod_pow_eq (by norm_num) h5 h11
  have h : ∀ a : ZMod (5 * 11 * 23), a ^ (4 * 1265 + 1) = a := prod_pow_eq (by norm_num) h55 h23
  simpa using h

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B < 1265 → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

def H2 : Prop :=
  ∀ B : ℕ, 1265 ≤ B → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨1265, hhi, by decide, by decide, wit⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt : B < 1265
  · exact h1 B hlo hlt
  · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1_H2_R1
