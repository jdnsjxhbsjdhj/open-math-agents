import OMAReductions.R_oeis_a239546_R1_H2_R1
import Mathlib

namespace OMA.Proof_oeis_a239546_R1_H2_R1_H1

open OMA.S_oeis_a239546

private def sigAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if n % (k + 1) == 0 then k + 1 else 0) + sigAux n k

private def sigFast (n : ℕ) : ℕ :=
  sigAux n n

private def checkAll : ℕ → Bool
  | 0 => true
  | m + 1 => (m % 2 == 0 || sigFast m != 2 * m) && checkAll m

private lemma sigAux_eq (n : ℕ) :
    ∀ k : ℕ, sigAux n k = ((Finset.Icc 1 k).filter (· ∣ n)).sum id
  | 0 => by
    simp [sigAux]
  | k + 1 => by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ (Finset.Icc 1 k).filter (· ∣ n) := by
      simp
    rw [sigAux, sigAux_eq n k, hIcc, Finset.filter_insert]
    split_ifs with h1 h2 h3
    · rw [Finset.sum_insert hnotmem]
      rfl
    · exfalso
      apply h2
      exact Nat.dvd_of_mod_eq_zero (by simpa using h1)
    · exfalso
      apply h1
      simp [Nat.mod_eq_zero_of_dvd h3]
    · simp

private lemma sigFast_eq_divisors_sum {n : ℕ} (hn : 0 < n) :
    sigFast n = (Nat.divisors n).sum id := by
  rw [sigFast, sigAux_eq]
  have hset : (Finset.Icc 1 n).filter (· ∣ n) = Nat.divisors n := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, Nat.ne_of_gt hn⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩, hdvd⟩
  rw [hset]

private lemma checkAll_true : checkAll 301 = true := by
  decide +kernel

private lemma checkAll_spec :
    ∀ N m : ℕ, checkAll N = true → m < N → m % 2 = 0 ∨ sigFast m ≠ 2 * m
  | 0, _, _, hm => by omega
  | N + 1, m, h, hm => by
    simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact checkAll_spec N m h.2 hlt
    · exact h.1

end OMA.Proof_oeis_a239546_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a239546_R1_H2_R1.H1 := by
  intro m hm hperf hodd
  exfalso
  have hcheck := OMA.Proof_oeis_a239546_R1_H2_R1_H1.checkAll_spec 301 m
    OMA.Proof_oeis_a239546_R1_H2_R1_H1.checkAll_true (by omega)
  rcases hcheck with heven | hneq
  · obtain ⟨k, rfl⟩ := hodd
    omega
  · apply hneq
    rw [OMA.Proof_oeis_a239546_R1_H2_R1_H1.sigFast_eq_divisors_sum hperf.1]
    exact hperf.2
