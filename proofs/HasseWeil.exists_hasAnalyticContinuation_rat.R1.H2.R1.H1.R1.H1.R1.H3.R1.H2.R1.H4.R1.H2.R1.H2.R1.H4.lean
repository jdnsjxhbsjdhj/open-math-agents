import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_TaylorWiles_Primes.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.

namespace CharacterPower

private lemma trace_step {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - A.det * (A ^ n).trace := by
  have sq : A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have step : A ^ (n + 2) = A.trace • A ^ (n + 1) - A.det • A ^ n := by
    rw [pow_add, sq, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
  rw [step, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

private lemma powers {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)
    (ht : A.trace = B.trace) (hd : A.det = B.det) (n : ℕ) :
    (A ^ n).trace = (B ^ n).trace := by
  suffices (A ^ n).trace = (B ^ n).trace ∧
      (A ^ (n + 1)).trace = (B ^ (n + 1)).trace from this.1
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (A ^ (n + 2)).trace = (B ^ (n + 2)).trace
    rw [trace_step A n, trace_step B n, ht, hd, ih.2, ih.1]

private lemma trace_conj {G R : Type} [Group G] [CommRing R]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R) {x y : G} (h : IsConj x y) :
    (ρ x).trace = (ρ y).trace := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem recover (G R : Type) [Group G] [Finite G] [CommRing R]
    (ρ τ : G →* Matrix (Fin 2) (Fin 2) R) (S : Set G)
    (hd : ∀ x : G, ∃ y ∈ S, ∃ k : ℕ, k.Coprime (orderOf x) ∧ IsConj (x ^ k) y)
    (he : ∀ y ∈ S, (ρ y).trace = (τ y).trace ∧ (ρ y).det = (τ y).det) :
    ∀ x : G, (ρ x).trace = (τ x).trace := by
  intro x
  obtain ⟨y, hy, k, hk, hc⟩ := hd x
  obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hk
  have h := hc.pow n
  rw [hn] at h
  obtain ⟨ht, hdet⟩ := he y hy
  rw [trace_conj ρ h, trace_conj τ h, map_pow, map_pow]
  exact powers _ _ ht hdet n

end CharacterPower

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 :=
  CharacterPower.recover
